module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Unramified $\mathrm{GL}_n$ Satake Polynomials, Reversed Euler Factors, and Newton Uniqueness

In the representation theory of reductive $p$-adic groups and the arithmetic of Shimura varieties,
an unramified representation of $\mathrm{GL}_n$ over a nonarchimedean local field is parameterized,
via the Satake isomorphism, by an unordered $n$-tuple of Satake parameters
$\alpha = (\alpha_0, \dots, \alpha_{n-1})$ modulo the symmetric Weyl group $S_n$. Its monic
characteristic polynomial
$$P_\alpha(X) = \prod_{i=0}^{n-1} (X - \alpha_i),$$
reversed local Euler polynomial
$$E_\alpha(X) = \prod_{i=0}^{n-1} (1 - \alpha_i X) = \det(I_n - X \mathrm{diag}(\alpha)),$$
and power-sum traces
$$p_j(\alpha) = \sum_{i=0}^{n-1} \alpha_i^j = \mathrm{tr}(\mathrm{diag}(\alpha)^j)$$
govern local $L$-factors, cyclic unramified base change, Rankin--Selberg tensor-product
convolutions, Tate twists, contragredient duality, and the determination of Satake parameters from
Frobenius--Hecke traces in the Kottwitz--Shin trace formula.

This module develops the complete commutative-algebraic theory of unramified $\mathrm{GL}_n$ Satake
polynomials, reversed Euler polynomials, and power sums over arbitrary commutative rings, bridged
directly to `Matrix.charpoly`, `Matrix.charpolyRev`, and `Matrix.mul_coeff_charpolyRev_eq_neg_sum`.

## Main declarations

* `UnramifiedSatakePoly.satakePoly`, `UnramifiedSatakePoly.satakeEulerPoly`,
  `UnramifiedSatakePoly.satakePowerSum`, `UnramifiedSatakePoly.tateShiftedPowerSum`: unramified
  $\mathrm{GL}_n$ Satake polynomial, reversed local Euler factor, power sums, and Tate-shifted
  power sums over any commutative ring.
* `UnramifiedSatakePoly.charpoly_diagonal_eq_satakePoly`,
  `UnramifiedSatakePoly.charpolyRev_diagonal_eq_satakeEulerPoly`,
  `UnramifiedSatakePoly.trace_diagonal_pow_eq_satakePowerSum`: exact bridges to diagonal matrix
  characteristic polynomials, reversed characteristic polynomials, and power traces, together with
  monicity, degree, principal-minor Vieta expansion, root evaluation, and ring-homomorphism
  functoriality.
* `UnramifiedSatakePoly.satakePoly_comp_perm`, `UnramifiedSatakePoly.satakeEulerPoly_comp_perm`,
  `UnramifiedSatakePoly.satakePowerSum_comp_perm`,
  `UnramifiedSatakePoly.satakePoly_eq_iff_exists_perm`: invariance under the Weyl group
  `Equiv.Perm (Fin n)` over arbitrary commutative rings and converse Weyl-orbit uniqueness over
  integral domains.
* `UnramifiedSatakePoly.tateShiftedPowerSum_eq_pow_mul_satakePowerSum`,
  `UnramifiedSatakePoly.satakeEulerPoly_mul_left`: Tate-shift scaling for power sums and polynomial
  variable rescaling of reversed Euler factors.
* `UnramifiedSatakePoly.baseChangeParams`, `UnramifiedSatakePoly.satakePowerSum_baseChangeParams`,
  `UnramifiedSatakePoly.baseChangeParams_mul`, `UnramifiedSatakePoly.baseChangeParams_one`:
  unramified degree-$r$ cyclic base-change parameter map and power-sum identity
  $p_j(\mathrm{BC}_r(\alpha)) = p_{r j}(\alpha)$.
* `UnramifiedSatakePoly.rankinSelbergParams`,
  `UnramifiedSatakePoly.satakePowerSum_rankinSelbergParams`,
  `UnramifiedSatakePoly.satakeEulerPoly_rankinSelbergParams_comm`: Rankin--Selberg tensor-product
  parameter tuple on `Fin (m * n)` via `finProdFinEquiv`, multiplicative power-sum factorization
  $p_j(\alpha \otimes \beta) = p_j(\alpha) p_j(\beta)$, and symmetry/base-change compatibility.
* `UnramifiedSatakePoly.mul_coeff_satakeEulerPoly_eq_neg_sum`,
  `UnramifiedSatakePoly.satakePoly_eq_iff_satakePowerSum_eq`,
  `UnramifiedSatakePoly.exists_perm_iff_satakePowerSum_eq`: Newton recurrence for reversed Euler
  coefficients over any commutative ring and bounded power-sum uniqueness ($1 \le j \le n$) over
  additively torsion-free commutative rings.
* `UnramifiedSatakePoly.unitSatakeParams`, `UnramifiedSatakePoly.contragredientParams`,
  `UnramifiedSatakePoly.satakeCentralChar`,
  `UnramifiedSatakePoly.satakeEulerPoly_unitSatakeParams_eq_mul_satakePoly_contragredient`,
  `UnramifiedSatakePoly.eval_satakeEulerPoly_contragredientParams_unit`: contragredient / dual
  parameter map for invertible Satake parameters `Fin n → Rˣ`, reciprocal polynomial identities,
  and local functional equation.
* `UnramifiedSatakePoly.satakePoly_fin_two_of_hecke`,
  `UnramifiedSatakePoly.satakePowerSum_fin_two_two_of_hecke`,
  `UnramifiedSatakePoly.gl1HeckeParamInt`, `UnramifiedSatakePoly.gl2HeckeParamsInt`,
  `UnramifiedSatakePoly.gl3SatakeParamsInt`, `UnramifiedSatakePoly.gl3SelfDualParamsRat`,
  `UnramifiedSatakePoly.zmod_two_satakePowerSum_eq_and_satakePoly_ne`: explicit $\mathrm{GL}_1$,
  $\mathrm{GL}_2$, and $\mathrm{GL}_3$ Hecke polynomial formulas, concrete ground producers over
  $\mathbb{Z}$ and $\mathbb{Q}$, and positive-characteristic torsion sharpness over `ZMod 2`.

## Source correspondence

Classical references:
* I. Satake, *Theory of spherical functions on reductive algebraic groups over $\mathfrak{p}$-adic
  fields*, Publ. Math. IHÉS **18** (1963), 5--69.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645--1741, Sections 2.2 and 5.3.
-/

@[expose] public section

namespace UnramifiedSatakePoly

open Finset Polynomial

/-! ### Core definitions, diagonal matrix bridges, degree, evaluation, and functoriality -/

section CoreDefinitions

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Monic unramified $\mathrm{GL}_n$ Satake polynomial
$P_\alpha(X) = \prod_{i \in \mathrm{Fin}\,n} (X - \alpha_i)$ associated with a tuple of Satake
parameters $\alpha : \mathrm{Fin}\,n \to R$. -/
noncomputable def satakePoly {n : ℕ} (α : Fin n → R) : R[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))

/-- Reversed local Euler factor polynomial
$E_\alpha(X) = \prod_{i \in \mathrm{Fin}\,n} (1 - \alpha_i X)$ associated with a tuple of Satake
parameters $\alpha : \mathrm{Fin}\,n \to R$. -/
noncomputable def satakeEulerPoly {n : ℕ} (α : Fin n → R) : R[X] :=
  ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)

/-- The $j$-th Satake power-sum trace $p_j(\alpha) = \sum_{i \in \mathrm{Fin}\,n} \alpha_i^j$. -/
def satakePowerSum {n : ℕ} (α : Fin n → R) (j : ℕ) : R :=
  ∑ i : Fin n, (α i) ^ j

/-- Tate-shifted $j$-th Satake power sum
$p_j^{(q)}(\alpha) = \sum_{i \in \mathrm{Fin}\,n} (q \alpha_i)^j$ with scalar shift `qShift`. -/
def tateShiftedPowerSum (qShift : R) {n : ℕ} (α : Fin n → R) (j : ℕ) : R :=
  ∑ i : Fin n, (qShift * α i) ^ j

/-- Defining product formula for `UnramifiedSatakePoly.satakePoly`. -/
theorem satakePoly_def {n : ℕ} (α : Fin n → R) :
    satakePoly α = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := rfl

/-- Defining product formula for `UnramifiedSatakePoly.satakeEulerPoly`. -/
theorem satakeEulerPoly_def {n : ℕ} (α : Fin n → R) :
    satakeEulerPoly α = ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X) := rfl

/-- Defining sum formula for `UnramifiedSatakePoly.satakePowerSum`. -/
theorem satakePowerSum_def {n : ℕ} (α : Fin n → R) (j : ℕ) :
    satakePowerSum α j = ∑ i : Fin n, (α i) ^ j := rfl

/-- Defining sum formula for `UnramifiedSatakePoly.tateShiftedPowerSum`. -/
theorem tateShiftedPowerSum_def (qShift : R) {n : ℕ} (α : Fin n → R) (j : ℕ) :
    tateShiftedPowerSum qShift α j = ∑ i : Fin n, (qShift * α i) ^ j := rfl

/-- In rank zero, `satakePoly` is identically `1`. -/
@[scoped simp] theorem satakePoly_zero_dim (α : Fin 0 → R) : satakePoly α = 1 :=
  Fin.prod_univ_zero _

/-- In rank zero, `satakeEulerPoly` is identically `1`. -/
@[scoped simp] theorem satakeEulerPoly_zero_dim (α : Fin 0 → R) : satakeEulerPoly α = 1 :=
  Fin.prod_univ_zero _

/-- In rank zero, `satakePowerSum` vanishes in every exponent. -/
@[scoped simp] theorem satakePowerSum_zero_dim (α : Fin 0 → R) (j : ℕ) : satakePowerSum α j = 0 :=
  Fin.sum_univ_zero _

/-- In rank zero, `tateShiftedPowerSum` vanishes in every exponent. -/
@[scoped simp] theorem tateShiftedPowerSum_zero_dim (qShift : R) (α : Fin 0 → R) (j : ℕ) :
    tateShiftedPowerSum qShift α j = 0 := Fin.sum_univ_zero _

/-- At exponent `0`, `satakePowerSum α 0` equals the rank `(n : R)`. -/
@[scoped simp] theorem satakePowerSum_zero_right {n : ℕ} (α : Fin n → R) :
    satakePowerSum α 0 = (n : R) := by simp [satakePowerSum_def]

/-- At exponent `0`, `tateShiftedPowerSum qShift α 0` equals the rank `(n : R)`. -/
@[scoped simp] theorem tateShiftedPowerSum_zero_right (qShift : R) {n : ℕ} (α : Fin n → R) :
    tateShiftedPowerSum qShift α 0 = (n : R) := by simp [tateShiftedPowerSum_def]

/-- At exponent `1`, `satakePowerSum α 1` is the sum of the Satake parameters. -/
theorem satakePowerSum_one_right {n : ℕ} (α : Fin n → R) :
    satakePowerSum α 1 = ∑ i : Fin n, α i := by simp [satakePowerSum_def]

/-- For the zero parameter tuple in rank `n`, `satakePoly 0 = X ^ n`. -/
@[scoped simp] theorem satakePoly_zero_params (n : ℕ) :
    satakePoly (0 : Fin n → R) = Polynomial.X ^ n := by simp [satakePoly_def]

/-- For the zero parameter tuple in rank `n`, `satakeEulerPoly 0 = 1`. -/
@[scoped simp] theorem satakeEulerPoly_zero_params (n : ℕ) :
    satakeEulerPoly (0 : Fin n → R) = 1 := by simp [satakeEulerPoly_def]

/-- For the zero parameter tuple in rank `n` and positive exponent `j`,
`satakePowerSum 0 j = 0`. -/
theorem satakePowerSum_zero_params (n : ℕ) {j : ℕ} (hj : 0 < j) :
    satakePowerSum (0 : Fin n → R) j = 0 := by
  rw [satakePowerSum_def]
  exact Finset.sum_eq_zero fun _ _ ↦ zero_pow hj.ne'

/-- **Characteristic polynomial bridge.** The characteristic polynomial of the diagonal matrix
`Matrix.diagonal α` equals `satakePoly α`. -/
theorem charpoly_diagonal_eq_satakePoly {n : ℕ} (α : Fin n → R) :
    (Matrix.diagonal α).charpoly = satakePoly α :=
  Matrix.charpoly_diagonal α

/-- **Reversed characteristic polynomial bridge.** The reversed characteristic polynomial
`Matrix.charpolyRev` of `Matrix.diagonal α` equals `satakeEulerPoly α`. -/
theorem charpolyRev_diagonal_eq_satakeEulerPoly {n : ℕ} (α : Fin n → R) :
    (Matrix.diagonal α).charpolyRev = satakeEulerPoly α :=
  Matrix.charpolyRev_diagonal α

/-- **Power-trace bridge.** For every `j : ℕ`, the matrix trace of `(Matrix.diagonal α) ^ j`
equals `satakePowerSum α j`. -/
theorem trace_diagonal_pow_eq_satakePowerSum {n : ℕ} (α : Fin n → R) (j : ℕ) :
    ((Matrix.diagonal α) ^ j).trace = satakePowerSum α j := by
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

/-- The trace of `Matrix.diagonal α` equals the first power sum `satakePowerSum α 1`. -/
theorem trace_diagonal_eq_satakePowerSum_one {n : ℕ} (α : Fin n → R) :
    (Matrix.diagonal α).trace = satakePowerSum α 1 := by
  simpa using trace_diagonal_pow_eq_satakePowerSum α 1

/-- `satakeEulerPoly α` is the degree-`n` reciprocal reflection `(satakePoly α).reflect n`. -/
theorem satakeEulerPoly_eq_reflect_satakePoly {n : ℕ} (α : Fin n → R) :
    satakeEulerPoly α = (satakePoly α).reflect n := by
  rw [← charpolyRev_diagonal_eq_satakeEulerPoly, ← charpoly_diagonal_eq_satakePoly,
    Matrix.charpolyRev_eq_reflect, Fintype.card_fin]

/-- Reflecting `satakeEulerPoly α` at degree `n` recovers `satakePoly α`. -/
theorem reflect_satakeEulerPoly_eq_satakePoly {n : ℕ} (α : Fin n → R) :
    (satakeEulerPoly α).reflect n = satakePoly α := by
  rw [satakeEulerPoly_eq_reflect_satakePoly, Polynomial.reflect_reflect]

/-- For Satake parameter tuples of the same rank `n`, equality of reversed Euler polynomials is
equivalent to equality of Satake polynomials. -/
theorem satakeEulerPoly_eq_iff_satakePoly_eq {n : ℕ} {α β : Fin n → R} :
    satakeEulerPoly α = satakeEulerPoly β ↔ satakePoly α = satakePoly β := by
  rw [← charpolyRev_diagonal_eq_satakeEulerPoly, ← charpolyRev_diagonal_eq_satakeEulerPoly,
    Matrix.charpolyRev_eq_charpolyRev_iff rfl, charpoly_diagonal_eq_satakePoly,
    charpoly_diagonal_eq_satakePoly]

/-- Every Satake polynomial `satakePoly α` is monic. -/
theorem satakePoly_monic {n : ℕ} (α : Fin n → R) : (satakePoly α).Monic := by
  rw [← charpoly_diagonal_eq_satakePoly]
  exact Matrix.charpoly_monic (Matrix.diagonal α)

/-- Over a nontrivial commutative ring, `satakePoly α` has `natDegree` equal to `n`. -/
theorem satakePoly_natDegree [Nontrivial R] {n : ℕ} (α : Fin n → R) :
    (satakePoly α).natDegree = n := by
  rw [← charpoly_diagonal_eq_satakePoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Over a nontrivial commutative ring, `satakePoly α` has degree `(n : WithBot ℕ)`. -/
theorem satakePoly_degree [Nontrivial R] {n : ℕ} (α : Fin n → R) :
    (satakePoly α).degree = n := by
  rw [← charpoly_diagonal_eq_satakePoly, Matrix.charpoly_degree_eq_dim, Fintype.card_fin]

/-- Over any commutative ring, `(satakePoly α).natDegree ≤ n`. -/
theorem natDegree_satakePoly_le {n : ℕ} (α : Fin n → R) :
    (satakePoly α).natDegree ≤ n := by
  nontriviality R
  exact (satakePoly_natDegree α).le

/-- Over any commutative ring, `(satakeEulerPoly α).natDegree ≤ n`. -/
theorem natDegree_satakeEulerPoly_le {n : ℕ} (α : Fin n → R) :
    (satakeEulerPoly α).natDegree ≤ n := by
  simpa [charpolyRev_diagonal_eq_satakeEulerPoly] using
    Matrix.natDegree_charpolyRev_le (Matrix.diagonal α)

/-- Coefficients of `satakeEulerPoly α` strictly above the rank `n` vanish. -/
theorem coeff_satakeEulerPoly_eq_zero_of_lt {n k : ℕ} (α : Fin n → R) (hk : n < k) :
    (satakeEulerPoly α).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_satakeEulerPoly_le α).trans_lt hk)

/-- The constant coefficient of `satakeEulerPoly α` is `1`. -/
@[scoped simp] theorem coeff_zero_satakeEulerPoly {n : ℕ} (α : Fin n → R) :
    (satakeEulerPoly α).coeff 0 = 1 := by
  rw [← charpolyRev_diagonal_eq_satakeEulerPoly, Matrix.coeff_charpolyRev_zero]

/-- Evaluating `satakeEulerPoly α` at `0` yields `1`. -/
@[scoped simp] theorem eval_zero_satakeEulerPoly {n : ℕ} (α : Fin n → R) :
    (satakeEulerPoly α).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_satakeEulerPoly]

/-- **Vieta's elementary symmetric expansion** for `satakeEulerPoly`: over any commutative ring,
the degree-`k` coefficient of `satakeEulerPoly α` equals `(-1) ^ k` times the sum of products over
all `k`-element subsets of `Fin n`. -/
theorem coeff_satakeEulerPoly {n : ℕ} (α : Fin n → R) (k : ℕ) :
    (satakeEulerPoly α).coeff k =
      (-1) ^ k * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, α i := by
  rw [← charpolyRev_diagonal_eq_satakeEulerPoly, Matrix.coeff_charpolyRev]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsub :
      (Matrix.diagonal α).submatrix (Subtype.val : s → Fin n) Subtype.val =
        Matrix.diagonal (fun x : s ↦ α x.1) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hval : x.1 ≠ y.1 := fun hv ↦ hxy (Subtype.ext hv)
      simp [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hval]
  rw [hsub, Matrix.det_diagonal]
  exact Finset.prod_coe_sort s α

/-- The degree-`n` coefficient of `satakeEulerPoly α` is `(-1) ^ n * ∏ i, α i`. -/
theorem coeff_dim_satakeEulerPoly {n : ℕ} (α : Fin n → R) :
    (satakeEulerPoly α).coeff n = (-1) ^ n * ∏ i : Fin n, α i := by
  simpa [charpolyRev_diagonal_eq_satakeEulerPoly, Matrix.det_diagonal] using
    Matrix.coeff_charpolyRev_card (Matrix.diagonal α)

/-- The constant coefficient of `satakePoly α` is `(-1) ^ n * ∏ i, α i`. -/
theorem coeff_zero_satakePoly {n : ℕ} (α : Fin n → R) :
    (satakePoly α).coeff 0 = (-1) ^ n * ∏ i : Fin n, α i := by
  rw [← Polynomial.coeff_reflect_self (satakePoly α) n, ← satakeEulerPoly_eq_reflect_satakePoly,
    coeff_dim_satakeEulerPoly]

/-- Pointwise evaluation of `satakePoly α` at `x : R`. -/
theorem eval_satakePoly {n : ℕ} (α : Fin n → R) (x : R) :
    (satakePoly α).eval x = ∏ i : Fin n, (x - α i) := by simp [satakePoly_def, Polynomial.eval_prod]

/-- Pointwise evaluation of `satakeEulerPoly α` at `x : R`. -/
theorem eval_satakeEulerPoly {n : ℕ} (α : Fin n → R) (x : R) :
    (satakeEulerPoly α).eval x = ∏ i : Fin n, (1 - α i * x) := by
  simp [satakeEulerPoly_def, Polynomial.eval_prod]

/-- Every Satake parameter `α i` is a root of `satakePoly α`. -/
@[scoped simp] theorem eval_satakePoly_at_param {n : ℕ} (α : Fin n → R) (i : Fin n) :
    (satakePoly α).eval (α i) = 0 := by
  rw [eval_satakePoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (α i))

/-- `Polynomial.IsRoot` form of `eval_satakePoly_at_param`. -/
theorem isRoot_satakePoly_param {n : ℕ} (α : Fin n → R) (i : Fin n) :
    (satakePoly α).IsRoot (α i) := eval_satakePoly_at_param α i

/-- Each linear factor `X - C (α i)` divides `satakePoly α`. -/
theorem X_sub_C_dvd_satakePoly {n : ℕ} (α : Fin n → R) (i : Fin n) :
    Polynomial.X - Polynomial.C (α i) ∣ satakePoly α := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- Each reversed linear factor `1 - C (α i) * X` divides `satakeEulerPoly α`. -/
theorem one_sub_C_mul_X_dvd_satakeEulerPoly {n : ℕ} (α : Fin n → R) (i : Fin n) :
    1 - Polynomial.C (α i) * Polynomial.X ∣ satakeEulerPoly α :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- `satakePoly α` splits over every commutative ring. -/
theorem splits_satakePoly {n : ℕ} (α : Fin n → R) : (satakePoly α).Splits := by
  rw [satakePoly_def]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (α i)

/-- **Ring-homomorphism functoriality** for `satakePoly`. -/
theorem map_satakePoly (f : R →+* S) {n : ℕ} (α : Fin n → R) :
    (satakePoly α).map f = satakePoly (f ∘ α) := by simp [satakePoly_def, Polynomial.map_prod]

/-- **Ring-homomorphism functoriality** for `satakeEulerPoly`. -/
theorem map_satakeEulerPoly (f : R →+* S) {n : ℕ} (α : Fin n → R) :
    (satakeEulerPoly α).map f = satakeEulerPoly (f ∘ α) := by
  simp [satakeEulerPoly_def, Polynomial.map_prod]

/-- **Ring-homomorphism functoriality** for `satakePowerSum`. -/
theorem map_satakePowerSum (f : R →+* S) {n : ℕ} (α : Fin n → R) (j : ℕ) :
    f (satakePowerSum α j) = satakePowerSum (f ∘ α) j := by simp [satakePowerSum_def]

/-- **Ring-homomorphism functoriality** for `tateShiftedPowerSum`. -/
theorem map_tateShiftedPowerSum (f : R →+* S) (qShift : R) {n : ℕ} (α : Fin n → R) (j : ℕ) :
    f (tateShiftedPowerSum qShift α j) = tateShiftedPowerSum (f qShift) (f ∘ α) j := by
  simp [tateShiftedPowerSum_def]

/-- Inductive `Fin.cons` factorization of `satakePoly`. -/
theorem satakePoly_cons {n : ℕ} (a : R) (α : Fin n → R) :
    satakePoly (Fin.cons a α) = (Polynomial.X - Polynomial.C a) * satakePoly α := by
  rw [satakePoly_def, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rfl

/-- Inductive `Fin.cons` factorization of `satakeEulerPoly`. -/
theorem satakeEulerPoly_cons {n : ℕ} (a : R) (α : Fin n → R) :
    satakeEulerPoly (Fin.cons a α) = (1 - Polynomial.C a * Polynomial.X) * satakeEulerPoly α := by
  rw [satakeEulerPoly_def, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rfl

/-- Inductive `Fin.cons` decomposition of `satakePowerSum`. -/
theorem satakePowerSum_cons {n : ℕ} (a : R) (α : Fin n → R) (j : ℕ) :
    satakePowerSum (Fin.cons a α) j = a ^ j + satakePowerSum α j := by
  rw [satakePowerSum_def, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rfl

/-- **Parabolic-induction multiplicativity** of `satakePoly` along `Fin.append`. -/
theorem satakePoly_append {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    satakePoly (Fin.append α β) = satakePoly α * satakePoly β := by
  rw [satakePoly_def, Fin.prod_univ_add]
  simp [satakePoly_def]

/-- **Parabolic-induction multiplicativity** of `satakeEulerPoly` along `Fin.append`. -/
theorem satakeEulerPoly_append {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    satakeEulerPoly (Fin.append α β) = satakeEulerPoly α * satakeEulerPoly β := by
  rw [satakeEulerPoly_def, Fin.prod_univ_add]
  simp [satakeEulerPoly_def]

/-- **Parabolic-induction additivity** of `satakePowerSum` along `Fin.append`. -/
theorem satakePowerSum_append {m n : ℕ} (α : Fin m → R) (β : Fin n → R) (j : ℕ) :
    satakePowerSum (Fin.append α β) j = satakePowerSum α j + satakePowerSum β j := by
  rw [satakePowerSum_def, Fin.sum_univ_add]
  simp [satakePowerSum_def]

end CoreDefinitions

/-! ### Weyl group symmetry and Weyl-orbit uniqueness over integral domains -/

section WeylSymmetry

variable {R : Type*} [CommRing R]

/-- **Weyl group invariance of `satakePoly`.** Permuting the Satake parameters by any element
`σ : Equiv.Perm (Fin n)` of the Weyl group of $\mathrm{GL}_n$ preserves `satakePoly`. -/
theorem satakePoly_comp_perm {n : ℕ} (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    satakePoly (α ∘ σ) = satakePoly α :=
  Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (α i)

/-- **Weyl group invariance of `satakeEulerPoly`.** Permuting the Satake parameters by any element
`σ : Equiv.Perm (Fin n)` preserves `satakeEulerPoly`. -/
theorem satakeEulerPoly_comp_perm {n : ℕ} (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    satakeEulerPoly (α ∘ σ) = satakeEulerPoly α :=
  Equiv.prod_comp σ fun i ↦ 1 - Polynomial.C (α i) * Polynomial.X

/-- **Weyl group invariance of `satakePowerSum`.** Permuting the Satake parameters by any element
`σ : Equiv.Perm (Fin n)` preserves `satakePowerSum` in every degree `j`. -/
theorem satakePowerSum_comp_perm {n : ℕ} (α : Fin n → R) (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    satakePowerSum (α ∘ σ) j = satakePowerSum α j :=
  Equiv.sum_comp σ fun i ↦ (α i) ^ j

/-- **Weyl group invariance of `tateShiftedPowerSum`.** -/
theorem tateShiftedPowerSum_comp_perm (qShift : R) {n : ℕ} (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    tateShiftedPowerSum qShift (α ∘ σ) j = tateShiftedPowerSum qShift α j :=
  Equiv.sum_comp σ fun i ↦ (qShift * α i) ^ j

/-- Helper equating multiset images over `Finset.univ` with `Equiv.Perm (Fin n)` orbits. -/
private theorem multiset_map_univ_eq_iff_exists_perm {M : Type*} :
    ∀ {n : ℕ} {α β : Fin n → M},
      (Finset.univ : Finset (Fin n)).val.map α = (Finset.univ : Finset (Fin n)).val.map β ↔
        ∃ σ : Equiv.Perm (Fin n), α ∘ σ = β
  | 0, α, β =>
    ⟨fun _ ↦ ⟨Equiv.refl (Fin 0), funext fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl⟩
  | n + 1, α, β => by
    constructor
    · intro hmap
      classical
      have hmem : α 0 ∈ (Finset.univ : Finset (Fin (n + 1))).val.map β := by
        rw [← hmap]
        exact Multiset.mem_map_of_mem α (Finset.mem_def.mp (Finset.mem_univ (0 : Fin (n + 1))))
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
      let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
      let β' : Fin (n + 1) → M := β ∘ sw
      have hβ'0 : β' 0 = α 0 := by
        simpa [β', sw] using hj
      have hmap_sw :
          (Finset.univ : Finset (Fin (n + 1))).val.map β' =
            (Finset.univ : Finset (Fin (n + 1))).val.map β := by
        have himg : (Finset.univ : Finset (Fin (n + 1))).val.map sw =
            (Finset.univ : Finset (Fin (n + 1))).val :=
          congrArg Finset.val (Finset.map_univ_equiv sw)
        rw [show β' = β ∘ sw from rfl, ← Multiset.map_map, himg]
      have hmap' :
          (Finset.univ : Finset (Fin (n + 1))).val.map α =
            (Finset.univ : Finset (Fin (n + 1))).val.map β' :=
        hmap.trans hmap_sw.symm
      have huniv :
          (Finset.univ : Finset (Fin (n + 1))).val =
            0 ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ := by
        simpa [Finset.cons_val] using congrArg Finset.val (Fin.univ_succ (n := n))
      rw [huniv, Multiset.map_cons, Multiset.map_cons, Multiset.map_map, Multiset.map_map,
        hβ'0, Multiset.cons_inj_right] at hmap'
      obtain ⟨τ, hτ⟩ := multiset_map_univ_eq_iff_exists_perm.mp hmap'
      let liftτ : Equiv.Perm (Fin (n + 1)) :=
        ((finSuccEquiv n).trans (Equiv.optionCongr τ)).trans (finSuccEquiv n).symm
      have hlift : ∀ u : Fin (n + 1), α (liftτ u) = β' u := by
        refine Fin.cases ?_ ?_
        · simp [liftτ, hβ'0]
        · intro m
          have hsucc : liftτ m.succ = (τ m).succ := by simp [liftτ]
          rw [hsucc]
          exact congrFun hτ m
      refine ⟨sw.symm.trans liftτ, funext fun k ↦ ?_⟩
      change α (liftτ (sw.symm k)) = β k
      rw [hlift (sw.symm k)]
      simp [β']
    · rintro ⟨σ, rfl⟩
      have himg : (Finset.univ : Finset (Fin (n + 1))).val.map σ =
          (Finset.univ : Finset (Fin (n + 1))).val :=
        congrArg Finset.val (Finset.map_univ_equiv σ)
      rw [← Multiset.map_map, himg]

/-- Over an integral domain, the root multiset of `satakePoly α` is `(Finset.univ.val.map α)`. -/
theorem roots_satakePoly [IsDomain R] {n : ℕ} (α : Fin n → R) :
    (satakePoly α).roots = (Finset.univ : Finset (Fin n)).val.map α :=
  Polynomial.roots_prod_X_sub_C_map Finset.univ α

/-- **Weyl-orbit uniqueness of Satake parameters.** Over an integral domain, two Satake parameter
tuples have the same `satakePoly` if and only if they lie in the same `Equiv.Perm (Fin n)` orbit. -/
theorem satakePoly_eq_iff_exists_perm [IsDomain R] {n : ℕ} {α β : Fin n → R} :
    satakePoly α = satakePoly β ↔ ∃ σ : Equiv.Perm (Fin n), α ∘ σ = β := by
  constructor
  · intro h
    have hroots : (satakePoly α).roots = (satakePoly β).roots := congrArg Polynomial.roots h
    rw [roots_satakePoly, roots_satakePoly] at hroots
    exact multiset_map_univ_eq_iff_exists_perm.mp hroots
  · rintro ⟨σ, rfl⟩
    exact (satakePoly_comp_perm α σ).symm

/-- Over an integral domain, two Satake parameter tuples have the same `satakeEulerPoly` if and
only if they lie in the same `Equiv.Perm (Fin n)` orbit. -/
theorem satakeEulerPoly_eq_iff_exists_perm [IsDomain R] {n : ℕ} {α β : Fin n → R} :
    satakeEulerPoly α = satakeEulerPoly β ↔ ∃ σ : Equiv.Perm (Fin n), α ∘ σ = β := by
  rw [satakeEulerPoly_eq_iff_satakePoly_eq, satakePoly_eq_iff_exists_perm]

end WeylSymmetry

/-! ### Tate shifts and character twists -/

section TateShifts

variable {R : Type*} [CommRing R]

/-- `tateShiftedPowerSum qShift α j` coincides with `satakePowerSum` on the scaled tuple
`fun i ↦ qShift * α i`. -/
theorem satakePowerSum_mul_left (qShift : R) {n : ℕ} (α : Fin n → R) (j : ℕ) :
    satakePowerSum (fun i ↦ qShift * α i) j = tateShiftedPowerSum qShift α j := rfl

/-- **Tate-shift power-sum scaling.** Scaling each Satake parameter by `qShift` multiplies the
`j`-th power sum by `qShift ^ j`. -/
theorem tateShiftedPowerSum_eq_pow_mul_satakePowerSum (qShift : R) {n : ℕ} (α : Fin n → R)
    (j : ℕ) : tateShiftedPowerSum qShift α j = qShift ^ j * satakePowerSum α j := by
  rw [tateShiftedPowerSum_def, satakePowerSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_pow qShift (α i) j

/-- At unit shift `qShift = 1`, `tateShiftedPowerSum 1 α j = satakePowerSum α j`. -/
@[scoped simp] theorem tateShiftedPowerSum_one_left {n : ℕ} (α : Fin n → R) (j : ℕ) :
    tateShiftedPowerSum 1 α j = satakePowerSum α j := by
  rw [tateShiftedPowerSum_eq_pow_mul_satakePowerSum, one_pow, one_mul]

/-- Multiplicativity of iterated Tate shifts on power sums. -/
theorem tateShiftedPowerSum_mul_shift (q₁ q₂ : R) {n : ℕ} (α : Fin n → R) (j : ℕ) :
    tateShiftedPowerSum (q₁ * q₂) α j = q₁ ^ j * tateShiftedPowerSum q₂ α j := by
  rw [tateShiftedPowerSum_eq_pow_mul_satakePowerSum,
    tateShiftedPowerSum_eq_pow_mul_satakePowerSum, mul_pow, mul_assoc]

/-- **Tate-shift Euler-factor composition.** Scaling each Satake parameter by `qShift` substitutes
`C qShift * X` for `X` inside `satakeEulerPoly α`. -/
theorem satakeEulerPoly_mul_left (qShift : R) {n : ℕ} (α : Fin n → R) :
    satakeEulerPoly (fun i ↦ qShift * α i) =
      (satakeEulerPoly α).comp (Polynomial.C qShift * Polynomial.X) := by
  rw [satakeEulerPoly_def, satakeEulerPoly_def, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_mul]
  ring

/-- Pointwise evaluation of a Tate-shifted `satakeEulerPoly`. -/
theorem eval_satakeEulerPoly_mul_left (qShift : R) {n : ℕ} (α : Fin n → R) (x : R) :
    (satakeEulerPoly (fun i ↦ qShift * α i)).eval x =
      (satakeEulerPoly α).eval (qShift * x) := by
  rw [satakeEulerPoly_mul_left, Polynomial.eval_comp]
  simp

/-- Degree-`k` coefficient scaling of a Tate-shifted `satakeEulerPoly`. -/
theorem coeff_satakeEulerPoly_mul_left (qShift : R) {n : ℕ} (α : Fin n → R) (k : ℕ) :
    (satakeEulerPoly (fun i ↦ qShift * α i)).coeff k =
      qShift ^ k * (satakeEulerPoly α).coeff k := by
  rw [coeff_satakeEulerPoly, coeff_satakeEulerPoly, mul_left_comm (qShift ^ k)]
  refine congrArg ((-1 : R) ^ k * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : #s = k := (Finset.mem_powersetCard.mp hs).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

/-- Homogeneous evaluation scaling of `satakePoly` under simultaneous scaling by `qShift`. -/
theorem eval_satakePoly_mul_left (qShift : R) {n : ℕ} (α : Fin n → R) (x : R) :
    (satakePoly (fun i ↦ qShift * α i)).eval (qShift * x) =
      qShift ^ n * (satakePoly α).eval x := by
  rw [eval_satakePoly, eval_satakePoly]
  have hfac : (∏ i : Fin n, (qShift * x - qShift * α i)) = ∏ i : Fin n, qShift * (x - α i) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hfac, Finset.prod_mul_distrib, Fin.prod_const]

end TateShifts

/-! ### Unramified cyclic base change (Shin 2011, Lemma 2.4) -/

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Unramified degree-`r` cyclic base-change Satake parameter map
$\mathrm{BC}_r(\alpha)_i = \alpha_i^r$. -/
def baseChangeParams (r : ℕ) {n : ℕ} (α : Fin n → R) : Fin n → R := fun i ↦ (α i) ^ r

/-- Defining formula for `UnramifiedSatakePoly.baseChangeParams`. -/
theorem baseChangeParams_def (r : ℕ) {n : ℕ} (α : Fin n → R) :
    baseChangeParams r α = fun i ↦ (α i) ^ r := rfl

/-- Coordinatewise evaluation of `baseChangeParams`. -/
@[scoped simp] theorem baseChangeParams_apply (r : ℕ) {n : ℕ} (α : Fin n → R) (i : Fin n) :
    baseChangeParams r α i = (α i) ^ r := rfl

/-- Degree-`1` base change is the identity on Satake parameter tuples. -/
@[scoped simp] theorem baseChangeParams_one {n : ℕ} (α : Fin n → R) :
    baseChangeParams 1 α = α := funext fun i ↦ pow_one (α i)

/-- Degree-`0` base change sends every coordinate to `1`. -/
theorem baseChangeParams_zero {n : ℕ} (α : Fin n → R) :
    baseChangeParams 0 α = fun _ ↦ 1 := funext fun i ↦ pow_zero (α i)

/-- **Tower composition of cyclic base change.** Base change of degree `r * s` equals degree-`r`
base change followed by degree-`s` base change. -/
theorem baseChangeParams_mul (r s : ℕ) {n : ℕ} (α : Fin n → R) :
    baseChangeParams (r * s) α = baseChangeParams s (baseChangeParams r α) :=
  funext fun i ↦ pow_mul (α i) r s

/-- Iterated cyclic base-change operators commute. -/
theorem baseChangeParams_comm (r s : ℕ) {n : ℕ} (α : Fin n → R) :
    baseChangeParams s (baseChangeParams r α) = baseChangeParams r (baseChangeParams s α) := by
  rw [← baseChangeParams_mul, mul_comm, baseChangeParams_mul]

/-- **Unramified cyclic base-change power identity** (Shin 2011, Lemma 2.4): the `j`-th power sum
of `baseChangeParams r α` equals the `(r * j)`-th power sum of `α`. -/
theorem satakePowerSum_baseChangeParams (r : ℕ) {n : ℕ} (α : Fin n → R) (j : ℕ) :
    satakePowerSum (baseChangeParams r α) j = satakePowerSum α (r * j) := by
  rw [satakePowerSum_def, satakePowerSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [baseChangeParams_apply, ← pow_mul]

/-- Diagonal matrix bridge for cyclic base change: `diagonal (baseChangeParams r α)` is the `r`-th
matrix power `(diagonal α) ^ r`. -/
theorem diagonal_baseChangeParams (r : ℕ) {n : ℕ} (α : Fin n → R) :
    Matrix.diagonal (baseChangeParams r α) = (Matrix.diagonal α) ^ r := by
  rw [Matrix.diagonal_pow]
  rfl

/-- Characteristic polynomial of `(Matrix.diagonal α) ^ r` equals `satakePoly` of the degree-`r`
base-changed parameters. -/
theorem charpoly_pow_diagonal_eq_satakePoly_baseChangeParams (r : ℕ) {n : ℕ} (α : Fin n → R) :
    ((Matrix.diagonal α) ^ r).charpoly = satakePoly (baseChangeParams r α) := by
  rw [← diagonal_baseChangeParams, charpoly_diagonal_eq_satakePoly]

/-- Reversed characteristic polynomial of `(Matrix.diagonal α) ^ r` equals `satakeEulerPoly` of the
degree-`r` base-changed parameters. -/
theorem charpolyRev_pow_diagonal_eq_satakeEulerPoly_baseChangeParams (r : ℕ) {n : ℕ}
    (α : Fin n → R) :
    ((Matrix.diagonal α) ^ r).charpolyRev = satakeEulerPoly (baseChangeParams r α) := by
  rw [← diagonal_baseChangeParams, charpolyRev_diagonal_eq_satakeEulerPoly]

/-- Ring-homomorphism functoriality of `baseChangeParams`. -/
theorem map_baseChangeParams (f : R →+* S) (r : ℕ) {n : ℕ} (α : Fin n → R) :
    f ∘ baseChangeParams r α = baseChangeParams r (f ∘ α) := funext fun i ↦ map_pow f (α i) r

/-- Weyl-group equivariance of `baseChangeParams`. -/
theorem baseChangeParams_comp_perm (r : ℕ) {n : ℕ} (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    baseChangeParams r (α ∘ σ) = baseChangeParams r α ∘ σ := rfl

/-- Interaction of cyclic base change with Tate shifts: base-changing a `qShift`-scaled tuple
equals Tate-shifting `baseChangeParams r α` by `qShift ^ r`. -/
theorem tateShiftedPowerSum_baseChangeParams (qShift : R) (r : ℕ) {n : ℕ} (α : Fin n → R)
    (j : ℕ) : tateShiftedPowerSum (qShift ^ r) (baseChangeParams r α) j =
      tateShiftedPowerSum qShift α (r * j) := by
  rw [tateShiftedPowerSum_eq_pow_mul_satakePowerSum, satakePowerSum_baseChangeParams,
    ← pow_mul, ← tateShiftedPowerSum_eq_pow_mul_satakePowerSum]

end BaseChange

/-! ### Rankin--Selberg tensor-product convolutions -/

section RankinSelberg

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Unramified Rankin--Selberg tensor-product Satake parameters on `Fin (m * n)` attached to
$\alpha : \mathrm{Fin}\,m \to R$ and $\beta : \mathrm{Fin}\,n \to R$, indexed via
`finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)`. -/
def rankinSelbergParams {m n : ℕ} (α : Fin m → R) (β : Fin n → R) : Fin (m * n) → R :=
  fun k ↦ α (finProdFinEquiv.symm k).1 * β (finProdFinEquiv.symm k).2

/-- Defining formula for `UnramifiedSatakePoly.rankinSelbergParams`. -/
theorem rankinSelbergParams_def {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    rankinSelbergParams α β =
      fun k ↦ α (finProdFinEquiv.symm k).1 * β (finProdFinEquiv.symm k).2 := rfl

/-- Evaluation of `rankinSelbergParams` at `finProdFinEquiv p`. -/
@[scoped simp] theorem rankinSelbergParams_finProdFinEquiv {m n : ℕ} (α : Fin m → R)
    (β : Fin n → R) (p : Fin m × Fin n) :
    rankinSelbergParams α β (finProdFinEquiv p) = α p.1 * β p.2 := by simp [rankinSelbergParams]

/-- **Rankin--Selberg tensor power-sum factorization.** For every `j : ℕ`, the `j`-th Satake power
sum of `rankinSelbergParams α β` factors as `satakePowerSum α j * satakePowerSum β j`. -/
theorem satakePowerSum_rankinSelbergParams {m n : ℕ} (α : Fin m → R) (β : Fin n → R) (j : ℕ) :
    satakePowerSum (rankinSelbergParams α β) j = satakePowerSum α j * satakePowerSum β j := by
  rw [satakePowerSum_def, ← Equiv.sum_comp finProdFinEquiv]
  simp only [rankinSelbergParams_finProdFinEquiv, mul_pow]
  rw [Fintype.sum_prod_type, satakePowerSum_def, satakePowerSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- Product expansion of `satakePoly (rankinSelbergParams α β)` over `Fin m × Fin n`. -/
theorem satakePoly_rankinSelbergParams {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    satakePoly (rankinSelbergParams α β) =
      ∏ p : Fin m × Fin n, (Polynomial.X - Polynomial.C (α p.1 * β p.2)) := by
  rw [satakePoly_def, ← Equiv.prod_comp finProdFinEquiv]
  simp only [rankinSelbergParams_finProdFinEquiv]

/-- Product expansion of `satakeEulerPoly (rankinSelbergParams α β)` over `Fin m × Fin n`. -/
theorem satakeEulerPoly_rankinSelbergParams {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    satakeEulerPoly (rankinSelbergParams α β) =
      ∏ p : Fin m × Fin n, (1 - Polynomial.C (α p.1 * β p.2) * Polynomial.X) := by
  rw [satakeEulerPoly_def, ← Equiv.prod_comp finProdFinEquiv]
  simp only [rankinSelbergParams_finProdFinEquiv]

/-- **Symmetry of the Rankin--Selberg Satake polynomial.** -/
theorem satakePoly_rankinSelbergParams_comm {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    satakePoly (rankinSelbergParams α β) = satakePoly (rankinSelbergParams β α) := by
  rw [satakePoly_rankinSelbergParams, satakePoly_rankinSelbergParams,
    ← Equiv.prod_comp (Equiv.prodComm (Fin m) (Fin n))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [mul_comm]

/-- **Symmetry of the Rankin--Selberg reversed Euler factor.** -/
theorem satakeEulerPoly_rankinSelbergParams_comm {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    satakeEulerPoly (rankinSelbergParams α β) = satakeEulerPoly (rankinSelbergParams β α) := by
  rw [satakeEulerPoly_rankinSelbergParams, satakeEulerPoly_rankinSelbergParams,
    ← Equiv.prod_comp (Equiv.prodComm (Fin m) (Fin n))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [mul_comm]

/-- **Associativity of the Rankin--Selberg Satake polynomial.** -/
theorem satakePoly_rankinSelbergParams_assoc {l m n : ℕ} (α : Fin l → R) (β : Fin m → R)
    (γ : Fin n → R) :
    satakePoly (rankinSelbergParams (rankinSelbergParams α β) γ) =
      satakePoly (rankinSelbergParams α (rankinSelbergParams β γ)) := by
  rw [satakePoly_rankinSelbergParams, satakePoly_rankinSelbergParams,
    ← Equiv.prod_comp (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin n))),
    ← Equiv.prod_comp (Equiv.prodCongr (Equiv.refl (Fin l)) finProdFinEquiv),
    ← Equiv.prod_comp (Equiv.prodAssoc (Fin l) (Fin m) (Fin n))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [mul_assoc]

/-- **Associativity of the Rankin--Selberg reversed Euler factor.** -/
theorem satakeEulerPoly_rankinSelbergParams_assoc {l m n : ℕ} (α : Fin l → R) (β : Fin m → R)
    (γ : Fin n → R) :
    satakeEulerPoly (rankinSelbergParams (rankinSelbergParams α β) γ) =
      satakeEulerPoly (rankinSelbergParams α (rankinSelbergParams β γ)) := by
  rw [satakeEulerPoly_rankinSelbergParams, satakeEulerPoly_rankinSelbergParams,
    ← Equiv.prod_comp (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin n))),
    ← Equiv.prod_comp (Equiv.prodCongr (Equiv.refl (Fin l)) finProdFinEquiv),
    ← Equiv.prod_comp (Equiv.prodAssoc (Fin l) (Fin m) (Fin n))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [mul_assoc]

/-- Cyclic base change distributes over Rankin--Selberg tensor products. -/
theorem baseChangeParams_rankinSelbergParams (r : ℕ) {m n : ℕ} (α : Fin m → R)
    (β : Fin n → R) :
    baseChangeParams r (rankinSelbergParams α β) =
      rankinSelbergParams (baseChangeParams r α) (baseChangeParams r β) := by
  ext k
  simp [rankinSelbergParams, mul_pow]

/-- Ring-homomorphism functoriality of `rankinSelbergParams`. -/
theorem map_rankinSelbergParams (f : R →+* S) {m n : ℕ} (α : Fin m → R) (β : Fin n → R) :
    f ∘ rankinSelbergParams α β = rankinSelbergParams (f ∘ α) (f ∘ β) := by
  ext k
  simp [rankinSelbergParams]

/-- Rankin--Selberg convolution with a $\mathrm{GL}_1$ parameter `![qShift]` recovers the
Tate-shifted reversed Euler polynomial. -/
theorem satakeEulerPoly_rankinSelbergParams_fin_one_left (qShift : R) {n : ℕ} (α : Fin n → R) :
    satakeEulerPoly (rankinSelbergParams ![qShift] α) =
      satakeEulerPoly (fun i ↦ qShift * α i) := by
  rw [satakeEulerPoly_rankinSelbergParams, Fintype.prod_prod_type]
  simp [satakeEulerPoly_def]

end RankinSelberg

/-! ### Newton recurrence and power-sum uniqueness for Satake parameters -/

section NewtonAndUniqueness

variable {R : Type*} [CommRing R]

/-- **Newton's recurrence for Satake Euler polynomials.** Over any commutative ring and in every
degree `r : ℕ`, the coefficients of `satakeEulerPoly α` and the power sums `satakePowerSum α`
satisfy $r c_r = -\sum_{j = 0}^{r - 1} c_{r - (j + 1)} p_{j + 1}(\alpha)$. -/
theorem mul_coeff_satakeEulerPoly_eq_neg_sum {n : ℕ} (α : Fin n → R) (r : ℕ) :
    (r : R) * (satakeEulerPoly α).coeff r =
      -∑ j ∈ Finset.range r,
        (satakeEulerPoly α).coeff (r - (j + 1)) * satakePowerSum α (j + 1) := by
  have h := Matrix.mul_coeff_charpolyRev_eq_neg_sum (Matrix.diagonal α) r
  rw [charpolyRev_diagonal_eq_satakeEulerPoly] at h
  rw [h, neg_inj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_diagonal_pow_eq_satakePowerSum]

/-- The linear coefficient of `satakeEulerPoly α` is `-satakePowerSum α 1`. -/
theorem coeff_one_satakeEulerPoly {n : ℕ} (α : Fin n → R) :
    (satakeEulerPoly α).coeff 1 = -satakePowerSum α 1 := by
  have h := mul_coeff_satakeEulerPoly_eq_neg_sum α 1
  simpa using h

/-- Quadratic Newton relation $2 c_2 = p_1(\alpha)^2 - p_2(\alpha)$ for `satakeEulerPoly α`. -/
theorem two_mul_coeff_two_satakeEulerPoly {n : ℕ} (α : Fin n → R) :
    2 * (satakeEulerPoly α).coeff 2 = satakePowerSum α 1 ^ 2 - satakePowerSum α 2 := by
  have h := mul_coeff_satakeEulerPoly_eq_neg_sum α 2
  rw [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_one,
    show 2 - (0 + 1) = 1 from rfl, show 2 - (1 + 1) = 0 from rfl,
    coeff_one_satakeEulerPoly, coeff_zero_satakeEulerPoly] at h
  linear_combination h

/-- Over any commutative ring, `satakeEulerPoly` determines all positive power sums, even across
tuples of possibly different ranks `m` and `n`. -/
theorem satakePowerSum_eq_of_satakeEulerPoly_eq {m n : ℕ} {α : Fin m → R} {β : Fin n → R}
    (h : satakeEulerPoly α = satakeEulerPoly β) {j : ℕ} (hj : 0 < j) :
    satakePowerSum α j = satakePowerSum β j := by
  rw [← trace_diagonal_pow_eq_satakePowerSum, ← trace_diagonal_pow_eq_satakePowerSum]
  refine Matrix.trace_pow_eq_of_charpolyRev_eq ?_ hj
  rwa [charpolyRev_diagonal_eq_satakeEulerPoly, charpolyRev_diagonal_eq_satakeEulerPoly]

/-- Over any commutative ring, `satakePoly` determines all positive power sums. -/
theorem satakePowerSum_eq_of_satakePoly_eq {n : ℕ} {α β : Fin n → R}
    (h : satakePoly α = satakePoly β) {j : ℕ} (hj : 0 < j) :
    satakePowerSum α j = satakePowerSum β j :=
  satakePowerSum_eq_of_satakeEulerPoly_eq (satakeEulerPoly_eq_iff_satakePoly_eq.mpr h) hj

/-- Over an additively torsion-free commutative ring, equality of `satakePowerSum` for
`0 < j ≤ r` determines the `r`-th coefficient of `satakeEulerPoly`. -/
theorem coeff_satakeEulerPoly_eq_of_satakePowerSum_eq [IsAddTorsionFree R] {m n r : ℕ}
    {α : Fin m → R} {β : Fin n → R}
    (h : ∀ j, 0 < j → j ≤ r → satakePowerSum α j = satakePowerSum β j) :
    (satakeEulerPoly α).coeff r = (satakeEulerPoly β).coeff r := by
  rw [← charpolyRev_diagonal_eq_satakeEulerPoly, ← charpolyRev_diagonal_eq_satakeEulerPoly]
  refine Matrix.coeff_charpolyRev_eq_of_trace_pow_eq fun j hj hjr ↦ ?_
  rw [trace_diagonal_pow_eq_satakePowerSum, trace_diagonal_pow_eq_satakePowerSum]
  exact h j hj hjr

/-- Over an additively torsion-free commutative ring, two Satake parameter tuples (possibly of
different ranks) have the same `satakeEulerPoly` if and only if all positive power sums agree. -/
theorem satakeEulerPoly_eq_iff_forall_satakePowerSum_eq [IsAddTorsionFree R] {m n : ℕ}
    {α : Fin m → R} {β : Fin n → R} :
    satakeEulerPoly α = satakeEulerPoly β ↔
      ∀ j, 0 < j → satakePowerSum α j = satakePowerSum β j := by
  rw [← charpolyRev_diagonal_eq_satakeEulerPoly, ← charpolyRev_diagonal_eq_satakeEulerPoly,
    Matrix.charpolyRev_eq_iff_trace_pow_eq]
  simp only [trace_diagonal_pow_eq_satakePowerSum]

/-- **Bounded Newton power-sum uniqueness for `satakePoly`.** Over an additively torsion-free
commutative ring, `satakePoly α = satakePoly β` if and only if `satakePowerSum α j` and
`satakePowerSum β j` agree for all `1 ≤ j ≤ n`. -/
theorem satakePoly_eq_iff_satakePowerSum_eq [IsAddTorsionFree R] {n : ℕ} {α β : Fin n → R} :
    satakePoly α = satakePoly β ↔
      ∀ j, 0 < j → j ≤ n → satakePowerSum α j = satakePowerSum β j := by
  constructor
  · intro h j hj _
    exact satakePowerSum_eq_of_satakePoly_eq h hj
  · intro h
    rw [← charpoly_diagonal_eq_satakePoly, ← charpoly_diagonal_eq_satakePoly]
    refine Matrix.charpoly_eq_of_trace_pow_eq rfl fun j hj hjn ↦ ?_
    rw [Fintype.card_fin] at hjn
    rw [trace_diagonal_pow_eq_satakePowerSum, trace_diagonal_pow_eq_satakePowerSum]
    exact h j hj hjn

/-- Bounded Newton power-sum uniqueness for `satakeEulerPoly` in fixed rank `n`. -/
theorem satakeEulerPoly_eq_iff_satakePowerSum_eq [IsAddTorsionFree R] {n : ℕ} {α β : Fin n → R} :
    satakeEulerPoly α = satakeEulerPoly β ↔
      ∀ j, 0 < j → j ≤ n → satakePowerSum α j = satakePowerSum β j := by
  rw [satakeEulerPoly_eq_iff_satakePoly_eq, satakePoly_eq_iff_satakePowerSum_eq]

/-- **Tate-shifted bounded power-sum uniqueness.** When the Tate shift `qShift : Rˣ` is a unit over
an additively torsion-free commutative ring, the first `n` Tate-shifted power sums uniquely
determine `satakePoly α`. -/
theorem satakePoly_eq_iff_tateShiftedPowerSum_eq_unit [IsAddTorsionFree R] (qShift : Rˣ) {n : ℕ}
    {α β : Fin n → R} :
    satakePoly α = satakePoly β ↔
      ∀ j, 0 < j → j ≤ n →
        tateShiftedPowerSum (qShift : R) α j = tateShiftedPowerSum (qShift : R) β j := by
  rw [satakePoly_eq_iff_satakePowerSum_eq]
  refine forall₃_congr fun j _ _ ↦ ?_
  rw [tateShiftedPowerSum_eq_pow_mul_satakePowerSum,
    tateShiftedPowerSum_eq_pow_mul_satakePowerSum]
  exact ((qShift.isUnit.pow j).mul_right_inj).symm

/-- **Weyl-orbit determination from bounded power sums.** Over an additively torsion-free integral
domain, two Satake parameter tuples lie in the same `Equiv.Perm (Fin n)` orbit if and only if their
first `n` power sums agree. -/
theorem exists_perm_iff_satakePowerSum_eq [IsDomain R] [IsAddTorsionFree R] {n : ℕ}
    {α β : Fin n → R} :
    (∃ σ : Equiv.Perm (Fin n), α ∘ σ = β) ↔
      ∀ j, 0 < j → j ≤ n → satakePowerSum α j = satakePowerSum β j := by
  rw [← satakePoly_eq_iff_exists_perm, satakePoly_eq_iff_satakePowerSum_eq]

end NewtonAndUniqueness

/-! ### Contragredient / dual formulas for invertible Satake parameters -/

section Contragredient

variable {R : Type*} [CommRing R]

/-- Underlying `R`-valued Satake parameter tuple of a tuple of units `α : Fin n → Rˣ`. -/
def unitSatakeParams {n : ℕ} (α : Fin n → Rˣ) : Fin n → R := fun i ↦ (α i : R)

/-- Contragredient (dual) Satake parameter tuple $\alpha^\vee_i = \alpha_i^{-1} \in R$ associated
with unit parameters `α : Fin n → Rˣ`. -/
def contragredientParams {n : ℕ} (α : Fin n → Rˣ) : Fin n → R := fun i ↦ ((α i)⁻¹ : Rˣ)

/-- Unramified central character value
$\omega(\alpha) = \prod_{i \in \mathrm{Fin}\,n} \alpha_i \in R^\times$ of unit Satake parameters
`α : Fin n → Rˣ`. -/
def satakeCentralChar {n : ℕ} (α : Fin n → Rˣ) : Rˣ := ∏ i : Fin n, α i

/-- Coordinatewise evaluation of `unitSatakeParams`. -/
@[scoped simp] theorem unitSatakeParams_apply {n : ℕ} (α : Fin n → Rˣ) (i : Fin n) :
    unitSatakeParams α i = (α i : R) := rfl

/-- Coordinatewise evaluation of `contragredientParams`. -/
@[scoped simp] theorem contragredientParams_apply {n : ℕ} (α : Fin n → Rˣ) (i : Fin n) :
    contragredientParams α i = (((α i)⁻¹ : Rˣ) : R) := rfl

/-- Defining product formula for `satakeCentralChar`. -/
theorem satakeCentralChar_def {n : ℕ} (α : Fin n → Rˣ) :
    satakeCentralChar α = ∏ i : Fin n, α i := rfl

/-- Coercion of `satakeCentralChar α` to `R` equals `∏ i, (α i : R)`. -/
theorem val_satakeCentralChar {n : ℕ} (α : Fin n → Rˣ) :
    (satakeCentralChar α : R) = ∏ i : Fin n, (α i : R) :=
  map_prod (Units.coeHom R) α Finset.univ

/-- Coercion of `(satakeCentralChar α)⁻¹` to `R` equals `∏ i, ((α i)⁻¹ : Rˣ)`. -/
theorem val_inv_satakeCentralChar {n : ℕ} (α : Fin n → Rˣ) :
    (((satakeCentralChar α)⁻¹ : Rˣ) : R) = ∏ i : Fin n, (((α i)⁻¹ : Rˣ) : R) := by
  rw [satakeCentralChar_def, ← Finset.prod_inv_distrib]
  exact map_prod (Units.coeHom R) (fun i ↦ (α i)⁻¹) Finset.univ

/-- `contragredientParams α` equals `unitSatakeParams α⁻¹`. -/
theorem contragredientParams_eq_unitSatakeParams_inv {n : ℕ} (α : Fin n → Rˣ) :
    contragredientParams α = unitSatakeParams α⁻¹ := rfl

/-- Contragredient involution $\alpha^{\vee\vee} = \alpha$. -/
@[scoped simp] theorem contragredientParams_inv {n : ℕ} (α : Fin n → Rˣ) :
    contragredientParams α⁻¹ = unitSatakeParams α := by
  ext i
  simp

/-- The central character of `α⁻¹` is `(satakeCentralChar α)⁻¹`. -/
@[scoped simp] theorem satakeCentralChar_inv {n : ℕ} (α : Fin n → Rˣ) :
    satakeCentralChar α⁻¹ = (satakeCentralChar α)⁻¹ := by
  rw [satakeCentralChar_def, satakeCentralChar_def, Pi.inv_def, Finset.prod_inv_distrib]

/-- Diagonal matrix inverse identity for contragredient unit Satake parameters. -/
theorem diagonal_contragredientParams_mul_diagonal {n : ℕ} (α : Fin n → Rˣ) :
    Matrix.diagonal (contragredientParams α) * Matrix.diagonal (unitSatakeParams α) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Reciprocal factorization of a single reversed Euler factor `1 - u X` for `u : Rˣ`. -/
private theorem one_sub_C_unit_mul_X (u : Rˣ) :
    (1 : R[X]) - Polynomial.C (u : R) * Polynomial.X =
      Polynomial.C (-(u : R)) * (Polynomial.X - Polynomial.C ((u⁻¹ : Rˣ) : R)) := by
  rw [mul_sub, ← Polynomial.C_mul, neg_mul, Units.mul_inv]
  simp only [Polynomial.C_neg, map_one]
  ring

/-- **Contragredient Euler-to-Satake polynomial formula.** Over any commutative ring, for unit
parameters `α : Fin n → Rˣ`,
$E_\alpha(X) = (-1)^n \omega(\alpha)\, P_{\alpha^\vee}(X)$. -/
theorem satakeEulerPoly_unitSatakeParams_eq_mul_satakePoly_contragredient {n : ℕ}
    (α : Fin n → Rˣ) :
    satakeEulerPoly (unitSatakeParams α) =
      Polynomial.C ((-1 : R) ^ n * (satakeCentralChar α : R)) *
        satakePoly (contragredientParams α) := by
  rw [satakeEulerPoly_def, satakePoly_def]
  have hlin :
      (∏ i : Fin n, (1 - Polynomial.C (unitSatakeParams α i) * Polynomial.X)) =
        ∏ i : Fin n,
          (Polynomial.C (-(α i : R)) *
            (Polynomial.X - Polynomial.C (contragredientParams α i))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact one_sub_C_unit_mul_X (α i)
  rw [hlin, Finset.prod_mul_distrib, ← map_prod]
  congr 2
  have hneg : (∏ i : Fin n, -(α i : R)) = ∏ i : Fin n, (-1 : R) * (α i : R) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hneg, Finset.prod_mul_distrib, Fin.prod_const, val_satakeCentralChar]

/-- **Contragredient Satake-to-Euler polynomial formula.** Over any commutative ring,
$P_{\alpha^\vee}(X) = (-1)^n \omega(\alpha)^{-1}\, E_\alpha(X)$. -/
theorem satakePoly_contragredientParams_eq_mul_satakeEulerPoly {n : ℕ} (α : Fin n → Rˣ) :
    satakePoly (contragredientParams α) =
      Polynomial.C ((-1 : R) ^ n * (((satakeCentralChar α)⁻¹ : Rˣ) : R)) *
        satakeEulerPoly (unitSatakeParams α) := by
  rw [satakeEulerPoly_unitSatakeParams_eq_mul_satakePoly_contragredient, ← mul_assoc,
    ← Polynomial.C_mul]
  have hscalar :
      ((-1 : R) ^ n * (((satakeCentralChar α)⁻¹ : Rˣ) : R)) *
          ((-1 : R) ^ n * (satakeCentralChar α : R)) = 1 := by
    have hsign : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      ((-1 : R) ^ n * (((satakeCentralChar α)⁻¹ : Rˣ) : R)) *
          ((-1 : R) ^ n * (satakeCentralChar α : R))
        = ((-1 : R) ^ n * (-1 : R) ^ n) *
            ((((satakeCentralChar α)⁻¹ : Rˣ) : R) * (satakeCentralChar α : R)) := by ring
      _ = 1 * 1 := by rw [hsign, Units.inv_mul]
      _ = 1 := one_mul 1
  rw [hscalar, map_one, one_mul]

/-- **Contragredient reversed Euler polynomial formula.** Over any commutative ring,
$E_{\alpha^\vee}(X) = (-1)^n \omega(\alpha)^{-1}\, P_\alpha(X)$. -/
theorem satakeEulerPoly_contragredientParams_eq_mul_satakePoly {n : ℕ} (α : Fin n → Rˣ) :
    satakeEulerPoly (contragredientParams α) =
      Polynomial.C ((-1 : R) ^ n * (((satakeCentralChar α)⁻¹ : Rˣ) : R)) *
        satakePoly (unitSatakeParams α) := by
  simpa [contragredientParams_eq_unitSatakeParams_inv] using
    satakeEulerPoly_unitSatakeParams_eq_mul_satakePoly_contragredient α⁻¹

/-- Expressing `satakePoly (contragredientParams α)` via the reciprocal reflection of
`satakePoly (unitSatakeParams α)`. -/
theorem satakePoly_contragredientParams_eq_mul_reflect_satakePoly {n : ℕ} (α : Fin n → Rˣ) :
    satakePoly (contragredientParams α) =
      Polynomial.C ((-1 : R) ^ n * (((satakeCentralChar α)⁻¹ : Rˣ) : R)) *
        (satakePoly (unitSatakeParams α)).reflect n := by
  rw [← satakeEulerPoly_eq_reflect_satakePoly,
    satakePoly_contragredientParams_eq_mul_satakeEulerPoly]

/-- **Local functional equation of the unramified Euler factor.** For unit Satake parameters
`α : Fin n → Rˣ` and any invertible evaluation point `t : Rˣ`,
$(-1)^n \omega(\alpha) E_{\alpha^\vee}(t) = t^n E_\alpha(t^{-1})$. -/
theorem eval_satakeEulerPoly_contragredientParams_unit {n : ℕ} (α : Fin n → Rˣ) (t : Rˣ) :
    (-1 : R) ^ n * (satakeCentralChar α : R) *
        (satakeEulerPoly (contragredientParams α)).eval (t : R) =
      (t : R) ^ n * (satakeEulerPoly (unitSatakeParams α)).eval (((t⁻¹ : Rˣ) : R)) := by
  have hlhs :
      (-1 : R) ^ n * (satakeCentralChar α : R) *
          (satakeEulerPoly (contragredientParams α)).eval (t : R) =
        ∏ i : Fin n, ((t : R) - (α i : R)) := by
    rw [val_satakeCentralChar, eval_satakeEulerPoly]
    have h1 : (-1 : R) ^ n = ∏ _i : Fin n, (-1 : R) := (Fin.prod_const n (-1 : R)).symm
    rw [h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hinv : (α i : R) * (((α i)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (α i)
    calc
      (-1 : R) * (α i : R) * (1 - contragredientParams α i * (t : R))
        = -((α i : R) * 1) + ((α i : R) * (((α i)⁻¹ : Rˣ) : R)) * (t : R) := by
          rw [contragredientParams_apply]
          ring
      _ = (t : R) - (α i : R) := by
        rw [hinv]
        ring
  have hrhs :
      (t : R) ^ n * (satakeEulerPoly (unitSatakeParams α)).eval (((t⁻¹ : Rˣ) : R)) =
        ∏ i : Fin n, ((t : R) - (α i : R)) := by
    rw [eval_satakeEulerPoly]
    have ht : (t : R) ^ n = ∏ _i : Fin n, (t : R) := (Fin.prod_const n (t : R)).symm
    rw [ht, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have htinv : (t : R) * (((t⁻¹ : Rˣ) : R)) = 1 := Units.mul_inv t
    calc
      (t : R) * (1 - unitSatakeParams α i * (((t⁻¹ : Rˣ) : R)))
        = (t : R) - (α i : R) * ((t : R) * (((t⁻¹ : Rˣ) : R))) := by
          rw [unitSatakeParams_apply]
          ring
      _ = (t : R) - (α i : R) := by
        rw [htinv]
        ring
  rw [hlhs, hrhs]

/-- Power-sum formula for contragredient Satake parameters. -/
theorem satakePowerSum_contragredientParams {n : ℕ} (α : Fin n → Rˣ) (j : ℕ) :
    satakePowerSum (contragredientParams α) j =
      ∑ i : Fin n, ((((α i) ^ j)⁻¹ : Rˣ) : R) := by
  rw [satakePowerSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contragredientParams_apply, ← Units.val_pow_eq_pow_val, inv_pow]

/-- Compatibility of `contragredientParams` with cyclic base change. -/
theorem baseChangeParams_contragredientParams (r : ℕ) {n : ℕ} (α : Fin n → Rˣ) :
    baseChangeParams r (contragredientParams α) =
      contragredientParams (fun i ↦ (α i) ^ r) := by
  ext i
  rw [baseChangeParams_apply, contragredientParams_apply, contragredientParams_apply,
    ← Units.val_pow_eq_pow_val, inv_pow]

/-- Over any commutative ring, equality of Satake polynomials is preserved and reflected by passing
to contragredient unit parameters. -/
theorem satakePoly_contragredientParams_eq_iff {n : ℕ} {α β : Fin n → Rˣ} :
    satakePoly (contragredientParams α) = satakePoly (contragredientParams β) ↔
      satakePoly (unitSatakeParams α) = satakePoly (unitSatakeParams β) := by
  have hforward : ∀ {γ δ : Fin n → Rˣ},
      satakePoly (unitSatakeParams γ) = satakePoly (unitSatakeParams δ) →
        satakePoly (contragredientParams γ) = satakePoly (contragredientParams δ) := by
    intro γ δ hγδ
    have hc0 : (satakePoly (unitSatakeParams γ)).coeff 0 =
        (satakePoly (unitSatakeParams δ)).coeff 0 :=
      congrArg (fun p ↦ p.coeff 0) hγδ
    rw [coeff_zero_satakePoly, coeff_zero_satakePoly] at hc0
    simp only [unitSatakeParams_apply] at hc0
    rw [← val_satakeCentralChar, ← val_satakeCentralChar] at hc0
    have hsign_mul :
        (-1 : R) ^ n * ((-1 : R) ^ n * (satakeCentralChar γ : R)) =
          (-1 : R) ^ n * ((-1 : R) ^ n * (satakeCentralChar δ : R)) :=
      congrArg ((-1 : R) ^ n * ·) hc0
    have hsign : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← mul_assoc, ← mul_assoc, hsign, one_mul, one_mul] at hsign_mul
    have hcc : satakeCentralChar γ = satakeCentralChar δ := Units.ext hsign_mul
    have heuler : satakeEulerPoly (unitSatakeParams γ) = satakeEulerPoly (unitSatakeParams δ) :=
      satakeEulerPoly_eq_iff_satakePoly_eq.mpr hγδ
    rw [satakePoly_contragredientParams_eq_mul_satakeEulerPoly,
      satakePoly_contragredientParams_eq_mul_satakeEulerPoly, hcc, heuler]
  refine ⟨fun h ↦ ?_, hforward⟩
  simpa only [contragredientParams_inv] using hforward (γ := α⁻¹) (δ := β⁻¹) h

end Contragredient

/-! ### Explicit $\mathrm{GL}_1$, $\mathrm{GL}_2$, $\mathrm{GL}_3$ formulas, ground producers, and
`ZMod 2` torsion sharpness -/

section LowRankAndWitnesses

variable {R : Type*} [CommRing R]

/-- Explicit $\mathrm{GL}_1$ Satake polynomial $P_\alpha(X) = X - \alpha_0$. -/
theorem satakePoly_fin_one (α : Fin 1 → R) :
    satakePoly α = Polynomial.X - Polynomial.C (α 0) := Fin.prod_univ_one _

/-- Explicit $\mathrm{GL}_1$ reversed Euler factor $E_\alpha(X) = 1 - \alpha_0 X$. -/
theorem satakeEulerPoly_fin_one (α : Fin 1 → R) :
    satakeEulerPoly α = 1 - Polynomial.C (α 0) * Polynomial.X := Fin.prod_univ_one _

/-- Explicit $\mathrm{GL}_1$ power sum $p_j(\alpha) = \alpha_0^j$. -/
theorem satakePowerSum_fin_one (α : Fin 1 → R) (j : ℕ) :
    satakePowerSum α j = (α 0) ^ j := Fin.sum_univ_one _

/-- Explicit $\mathrm{GL}_2$ Satake polynomial
$P_\alpha(X) = X^2 - (\alpha_0 + \alpha_1) X + \alpha_0 \alpha_1$. -/
theorem satakePoly_fin_two (α : Fin 2 → R) :
    satakePoly α = Polynomial.X ^ 2 - Polynomial.C (α 0 + α 1) * Polynomial.X +
      Polynomial.C (α 0 * α 1) := by
  rw [satakePoly_def, Fin.prod_univ_two, map_add, map_mul]
  ring

/-- **Modular $\mathrm{GL}_2$ Hecke polynomial.** When $\alpha_0 + \alpha_1 = a_p$ and
$\alpha_0 \alpha_1 = d_p$, the Satake polynomial equals $X^2 - a_p X + d_p$. -/
theorem satakePoly_fin_two_of_hecke {a_p d_p : R} (α : Fin 2 → R)
    (htr : α 0 + α 1 = a_p) (hdet : α 0 * α 1 = d_p) :
    satakePoly α = Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X + Polynomial.C d_p := by
  rw [satakePoly_fin_two, htr, hdet]

/-- Explicit $\mathrm{GL}_2$ reversed Euler polynomial
$E_\alpha(X) = 1 - (\alpha_0 + \alpha_1) X + \alpha_0 \alpha_1 X^2$. -/
theorem satakeEulerPoly_fin_two (α : Fin 2 → R) :
    satakeEulerPoly α = 1 - Polynomial.C (α 0 + α 1) * Polynomial.X +
      Polynomial.C (α 0 * α 1) * Polynomial.X ^ 2 := by
  rw [satakeEulerPoly_def, Fin.prod_univ_two, map_add, map_mul]
  ring

/-- Modular $\mathrm{GL}_2$ reversed Hecke Euler factor $1 - a_p X + d_p X^2$. -/
theorem satakeEulerPoly_fin_two_of_hecke {a_p d_p : R} (α : Fin 2 → R)
    (htr : α 0 + α 1 = a_p) (hdet : α 0 * α 1 = d_p) :
    satakeEulerPoly α =
      1 - Polynomial.C a_p * Polynomial.X + Polynomial.C d_p * Polynomial.X ^ 2 := by
  rw [satakeEulerPoly_fin_two, htr, hdet]

/-- First $\mathrm{GL}_2$ power sum $p_1(\alpha) = \alpha_0 + \alpha_1$. -/
theorem satakePowerSum_fin_two_one (α : Fin 2 → R) : satakePowerSum α 1 = α 0 + α 1 := by
  rw [satakePowerSum_def, Fin.sum_univ_two, pow_one, pow_one]

/-- Second $\mathrm{GL}_2$ power sum
$p_2(\alpha) = (\alpha_0 + \alpha_1)^2 - 2 \alpha_0 \alpha_1$. -/
theorem satakePowerSum_fin_two_two (α : Fin 2 → R) :
    satakePowerSum α 2 = (α 0 + α 1) ^ 2 - 2 * (α 0 * α 1) := by
  rw [satakePowerSum_def, Fin.sum_univ_two]
  ring

/-- **Modular $\mathrm{GL}_2$ Adams--Hecke trace identity.** When $\alpha_0 + \alpha_1 = a_p$ and
$\alpha_0 \alpha_1 = d_p$, the second power sum equals $a_p^2 - 2 d_p$. -/
theorem satakePowerSum_fin_two_two_of_hecke {a_p d_p : R} (α : Fin 2 → R)
    (htr : α 0 + α 1 = a_p) (hdet : α 0 * α 1 = d_p) :
    satakePowerSum α 2 = a_p ^ 2 - 2 * d_p := by rw [satakePowerSum_fin_two_two, htr, hdet]

/-- Third $\mathrm{GL}_2$ Hecke power sum $p_3(\alpha) = a_p^3 - 3 a_p d_p$. -/
theorem satakePowerSum_fin_two_three_of_hecke {a_p d_p : R} (α : Fin 2 → R)
    (htr : α 0 + α 1 = a_p) (hdet : α 0 * α 1 = d_p) :
    satakePowerSum α 3 = a_p ^ 3 - 3 * a_p * d_p := by
  rw [satakePowerSum_def, Fin.sum_univ_two, ← htr, ← hdet]
  ring

/-- Explicit $\mathrm{GL}_3$ Satake polynomial in elementary symmetric coordinates. -/
theorem satakePoly_fin_three (α : Fin 3 → R) :
    satakePoly α = Polynomial.X ^ 3 - Polynomial.C (α 0 + α 1 + α 2) * Polynomial.X ^ 2 +
      Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * Polynomial.X -
      Polynomial.C (α 0 * α 1 * α 2) := by
  rw [satakePoly_def, Fin.prod_univ_three]
  simp only [map_add, map_mul]
  ring

/-- Explicit $\mathrm{GL}_3$ reversed Euler polynomial in elementary symmetric coordinates. -/
theorem satakeEulerPoly_fin_three (α : Fin 3 → R) :
    satakeEulerPoly α = 1 - Polynomial.C (α 0 + α 1 + α 2) * Polynomial.X +
      Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * Polynomial.X ^ 2 -
      Polynomial.C (α 0 * α 1 * α 2) * Polynomial.X ^ 3 := by
  rw [satakeEulerPoly_def, Fin.prod_univ_three]
  simp only [map_add, map_mul]
  ring

/-- **Ground producer 1 ($\mathrm{GL}_1$ over $\mathbb{Z}$).** Unramified Dirichlet/Hecke parameter
$\alpha = (-3)$ in rank `1`. -/
def gl1HeckeParamInt : Fin 1 → ℤ := ![-3]

/-- Explicit Satake polynomial, reversed Euler factor, and cubic base-change trace for
`gl1HeckeParamInt`. -/
theorem gl1HeckeParamInt_identities :
    satakePoly gl1HeckeParamInt = Polynomial.X + Polynomial.C 3 ∧
      satakeEulerPoly gl1HeckeParamInt = 1 + Polynomial.C 3 * Polynomial.X ∧
      satakePowerSum (baseChangeParams 3 gl1HeckeParamInt) 2 = 729 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satakePoly_fin_one]
    simp only [gl1HeckeParamInt, Matrix.cons_val_zero, map_neg]
    ring
  · rw [satakeEulerPoly_fin_one]
    simp only [gl1HeckeParamInt, Matrix.cons_val_zero, map_neg]
    ring
  · rw [satakePowerSum_baseChangeParams, satakePowerSum_fin_one]
    norm_num [gl1HeckeParamInt]

/-- **Ground producer 2 ($\mathrm{GL}_2$ over $\mathbb{Z}$).** Modular Hecke Satake parameters
$\alpha = (2, 3)$ with Hecke trace $a_p = 5$ and determinant $d_p = 6$. -/
def gl2HeckeParamsInt : Fin 2 → ℤ := ![2, 3]

/-- Explicit modular Hecke polynomial $X^2 - 5 X + 6$, reversed Euler factor $1 - 5 X + 6 X^2$,
and quadratic/cubic power sums for `gl2HeckeParamsInt`. -/
theorem gl2HeckeParamsInt_identities :
    satakePoly gl2HeckeParamsInt =
        Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.X + Polynomial.C 6 ∧
      satakeEulerPoly gl2HeckeParamsInt =
        1 - Polynomial.C 5 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 ∧
      satakePowerSum gl2HeckeParamsInt 2 = 13 ∧ satakePowerSum gl2HeckeParamsInt 3 = 35 := by
  have htr : gl2HeckeParamsInt 0 + gl2HeckeParamsInt 1 = 5 := by norm_num [gl2HeckeParamsInt]
  have hdet : gl2HeckeParamsInt 0 * gl2HeckeParamsInt 1 = 6 := by norm_num [gl2HeckeParamsInt]
  refine ⟨satakePoly_fin_two_of_hecke gl2HeckeParamsInt htr hdet,
    satakeEulerPoly_fin_two_of_hecke gl2HeckeParamsInt htr hdet, ?_, ?_⟩
  · rw [satakePowerSum_fin_two_two_of_hecke gl2HeckeParamsInt htr hdet]
    norm_num
  · rw [satakePowerSum_fin_two_three_of_hecke gl2HeckeParamsInt htr hdet]
    norm_num

/-- **Ground producer 3 ($\mathrm{GL}_3$ over $\mathbb{Z}$).** Unramified geometric-progression
Satake parameters $\alpha = (1, 2, 4)$ in rank `3` (symmetric-square lift of $(1, 2)$). -/
def gl3SatakeParamsInt : Fin 3 → ℤ := ![1, 2, 4]

/-- Explicit $\mathrm{GL}_3$ Satake polynomial $X^3 - 7 X^2 + 14 X - 8$, reversed Euler factor,
and $\mathrm{GL}_2 \times \mathrm{GL}_3$ Rankin--Selberg quadratic power sum $13 \cdot 21 = 273$. -/
theorem gl3SatakeParamsInt_identities :
    satakePoly gl3SatakeParamsInt = Polynomial.X ^ 3 - Polynomial.C 7 * Polynomial.X ^ 2 +
        Polynomial.C 14 * Polynomial.X - Polynomial.C 8 ∧
      satakeEulerPoly gl3SatakeParamsInt = 1 - Polynomial.C 7 * Polynomial.X +
        Polynomial.C 14 * Polynomial.X ^ 2 - Polynomial.C 8 * Polynomial.X ^ 3 ∧
      satakePowerSum gl3SatakeParamsInt 2 = 21 ∧
      satakePowerSum (rankinSelbergParams gl2HeckeParamsInt gl3SatakeParamsInt) 2 = 273 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satakePoly_fin_three]
    norm_num [gl3SatakeParamsInt]
  · rw [satakeEulerPoly_fin_three]
    norm_num [gl3SatakeParamsInt]
  · rw [satakePowerSum_def, Fin.sum_univ_three]
    norm_num [gl3SatakeParamsInt]
  · rw [satakePowerSum_rankinSelbergParams, gl2HeckeParamsInt_identities.2.2.1,
      satakePowerSum_def, Fin.sum_univ_three]
    norm_num [gl3SatakeParamsInt]

/-- **Ground producer 4 (self-contragredient $\mathrm{GL}_3$ unit parameters over $\mathbb{Q}$).**
Invertible Satake parameters $\alpha = (1/2, 1, 2) \in (\mathbb{Q}^\times)^3$. -/
def gl3SelfDualParamsRat : Fin 3 → ℚˣ :=
  ![Units.mk0 (1 / 2 : ℚ) (by norm_num), 1, Units.mk0 (2 : ℚ) (by norm_num)]

/-- `gl3SelfDualParamsRat` has trivial central character `1` and is self-contragredient:
its contragredient tuple is a Weyl transposition of the original tuple, so both share the exact
Satake polynomial $X^3 - \frac{7}{2} X^2 + \frac{7}{2} X - 1$. -/
theorem gl3SelfDualParamsRat_self_contragredient :
    satakeCentralChar gl3SelfDualParamsRat = 1 ∧
      satakePoly (contragredientParams gl3SelfDualParamsRat) =
        satakePoly (unitSatakeParams gl3SelfDualParamsRat) ∧
      satakePoly (unitSatakeParams gl3SelfDualParamsRat) =
        Polynomial.X ^ 3 - Polynomial.C (7 / 2 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (7 / 2 : ℚ) * Polynomial.X - 1 := by
  have hcc : satakeCentralChar gl3SelfDualParamsRat = 1 := by
    apply Units.ext
    rw [val_satakeCentralChar, Fin.prod_univ_three]
    norm_num [gl3SelfDualParamsRat]
  have hpoly : satakePoly (unitSatakeParams gl3SelfDualParamsRat) =
      Polynomial.X ^ 3 - Polynomial.C (7 / 2 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (7 / 2 : ℚ) * Polynomial.X - 1 := by
    rw [satakePoly_fin_three]
    simp only [unitSatakeParams_apply, gl3SelfDualParamsRat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Units.val_mk0, Units.val_one]
    norm_num
  have hcontra : satakePoly (contragredientParams gl3SelfDualParamsRat) =
      Polynomial.X ^ 3 - Polynomial.C (7 / 2 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (7 / 2 : ℚ) * Polynomial.X - 1 := by
    rw [satakePoly_fin_three]
    simp only [contragredientParams_apply, gl3SelfDualParamsRat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
    norm_num
  exact ⟨hcc, hcontra.trans hpoly.symm, hpoly⟩

/-- Over `ZMod 2`, the distinct Satake parameter pairs `(1, 1)` and `(0, 0)` have identical
positive power sums `satakePowerSum` for every `j > 0`. -/
theorem satakePowerSum_zmod_two_ones_eq_zeros {j : ℕ} (hj : 0 < j) :
    satakePowerSum (![1, 1] : Fin 2 → ZMod 2) j =
      satakePowerSum (![0, 0] : Fin 2 → ZMod 2) j := by
  rw [satakePowerSum_def, satakePowerSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, zero_pow hj.ne', add_zero]
  decide

/-- Over `ZMod 2`, the Satake polynomials of `(1, 1)` and `(0, 0)` are distinct. -/
theorem satakePoly_zmod_two_ones_ne_zeros :
    satakePoly (![1, 1] : Fin 2 → ZMod 2) ≠ satakePoly (![0, 0] : Fin 2 → ZMod 2) := by
  intro h
  have heval := congrArg (Polynomial.eval (0 : ZMod 2)) h
  rw [eval_satakePoly, eval_satakePoly, Fin.prod_univ_two, Fin.prod_univ_two] at heval
  revert heval
  decide

/-- Over `ZMod 2`, the reversed Euler polynomials of `(1, 1)` and `(0, 0)` are distinct. -/
theorem satakeEulerPoly_zmod_two_ones_ne_zeros :
    satakeEulerPoly (![1, 1] : Fin 2 → ZMod 2) ≠
      satakeEulerPoly (![0, 0] : Fin 2 → ZMod 2) := by
  rw [ne_eq, satakeEulerPoly_eq_iff_satakePoly_eq]
  exact satakePoly_zmod_two_ones_ne_zeros

/-- **Sharpness of `[IsAddTorsionFree R]` in Newton power-sum uniqueness.** Over `ZMod 2`, the
parameter tuples `![1, 1]` and `![0, 0]` agree on all positive power sums `j ≥ 1`, yet have
distinct Satake polynomials and distinct reversed Euler factors. -/
theorem zmod_two_satakePowerSum_eq_and_satakePoly_ne :
    (∀ j, 0 < j →
        satakePowerSum (![1, 1] : Fin 2 → ZMod 2) j =
          satakePowerSum (![0, 0] : Fin 2 → ZMod 2) j) ∧
      satakePoly (![1, 1] : Fin 2 → ZMod 2) ≠ satakePoly (![0, 0] : Fin 2 → ZMod 2) ∧
      satakeEulerPoly (![1, 1] : Fin 2 → ZMod 2) ≠
        satakeEulerPoly (![0, 0] : Fin 2 → ZMod 2) :=
  ⟨fun _ hj ↦ satakePowerSum_zmod_two_ones_eq_zeros hj,
    satakePoly_zmod_two_ones_ne_zeros,
    satakeEulerPoly_zmod_two_ones_ne_zeros⟩

end LowRankAndWitnesses

end UnramifiedSatakePoly
