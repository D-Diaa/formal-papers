module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Polynomial.Vieta
public import TauCeti.Data.Sym.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Satake Polynomials and Harris--Taylor Tate-Twisted Hecke Eigenvalues

This module develops the algebraic theory of untwisted and weight-$(n - 1)$ Harris--Taylor twisted
unramified Satake polynomials for $\mathrm{GL}_n$, their Vieta expansion in terms of elementary
symmetric polynomials and unitary normalized Hecke eigenvalues, contragredient duality, Weyl-orbit
rigidity over integral domains, and non-domain sharpness, following M. Harris and R. Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties* (Annals of Mathematics Studies 151,
Princeton University Press, 2001), Chapter III, §III.2 and Chapter V, §V.4.

Given a commutative ring $R$, an $n$-tuple of unramified Satake parameters $\alpha : \mathrm{Fin}\,n
\to R$, and a half-modulus scalar $q^{1/2} \in R$ (whose square $q_v = (q^{1/2})^2$ represents the
residue cardinality at an unramified place $v$), the weight-$(n - 1)$ Harris--Taylor Satake
polynomial is
$$
  P_{v,\mathrm{HT}}(X) = \prod_{i=1}^{n} \bigl(X - q_v^{(n-1)/2} \alpha_i\bigr) \in R[X].
$$
Putting $\lambda_k = q_v^{k(n-k)/2} e_k(\alpha_1, \dots, \alpha_n)$ for the unitary normalized
spherical Hecke eigenvalues ($0 \le k \le n$), the fundamental Tate-twist exponent identity
`ht_exponent_identity`
$$
  k(k - 1) + k(n - k) = k(n - 1) \qquad (0 \le k \le n)
$$
yields the exact coefficient law
$$
  [X^{n-k}]\, P_{v,\mathrm{HT}}(X) = (-1)^k (q^{1/2})^{k(k-1)} \lambda_k
  = (-1)^k q_v^{\binom{k}{2}} \lambda_k,
$$
showing that every coefficient of $P_{v,\mathrm{HT}}(X)$ is an integral power of $q_v = (q^{1/2})^2$
times $\lambda_k$ (`two_mul_choose_two`, `even_mul_pred`).

## Main declarations

* Core polynomials and twisted roots: `untwistedSatakePoly`, `twistedSatakeRoots`, `htSatakePoly`,
  `scaleRoots_untwistedSatakePoly`, `monic_htSatakePoly`, `natDegree_htSatakePoly`,
  `eval_htSatakePoly_twistedRoot`, `map_htSatakePoly`, `htSatakePoly_comp_perm`.
* Vieta expansion, quadratic exponent identity, and normalized Hecke eigenvalues:
  `coeff_htSatakePoly_sub`, `ht_exponent_identity`, `two_mul_choose_two`, `even_mul_pred`,
  `normHeckeEig`, `coeff_htSatakePoly_eq_normHeckeEig`, `htSatakePoly_eq_sum_normHeckeEig`,
  `aeval_htSatakePoly_eq_sum`, `htSatakePoly_fin_two`, `htSatakePoly_fin_three`.
* Unramified unit parameters, contragredient duality, and regular semisimplicity:
  `IsUnramifiedUnitTuple`, `isUnramifiedUnitTuple_iff_isUnit_normHeckeEig_top`,
  `normHeckeEig_inv_units_mul_top`, `IsRegularSatakeTuple`, `nodup_roots_htSatakePoly_iff`.
* Multiset and $\mathfrak{S}_n$-orbit rigidity over integral domains: `multiset_ofFn_comp_perm`,
  `multiset_ofFn_eq_iff_exists_perm`, `roots_htSatakePoly`, `htSatakePoly_eq_iff_multiset_eq`,
  `htSatakePoly_eq_iff_exists_perm`, `normHeckeEig_eq_iff_exists_perm`.
* Concrete witnesses over $\mathbb{Q}$ and $\mathbb{C}$ ($n = 2, 3$) and `ZMod 8` sharpness:
  `ratSatakeWitness2`, `ratSatakeWitness3`, `complexSatakeWitness2`, `complexSatakeWitness3`,
  `zmod8Alpha`, `zmod8Beta`, `htSatakePoly_zmod8_eq`, `zmod8_multiset_ne`,
  `zmod8_not_exists_perm`, `zmod8_domain_hypothesis_sharp`.

Corresponds to the companion textbook exposition
(M. Harris & R. Taylor 2001, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
Ann. of Math. Stud. 151, §III.2 & §V.4):
* `\label{def:sv-sp-polynomials}`: `untwistedSatakePoly`, `twistedSatakeRoots`, `htSatakePoly`
  (and unfolding lemmas).
* `\label{prop:sv-sp-basic-properties}`: monicity, exact degree, root vanishing, base change,
  `scaleRoots` compatibility, splitting, and $\mathfrak{S}_n$-Weyl invariance.
* `\label{lem:sv-sp-exponent-identity}`: `ht_exponent_identity`, `two_mul_choose_two`,
  `even_mul_pred`, `qHalf_pow_quad_eq_sq_pow_choose`.
* `\label{def:sv-sp-norm-hecke}`: `normHeckeEig` (and unfolding / invariance lemmas).
* `\label{thm:sv-sp-vieta-expansion}`: `coeff_untwistedSatakePoly_sub`, `coeff_htSatakePoly_sub`,
  `coeff_htSatakePoly_eq_normHeckeEig`, `coeff_htSatakePoly_eq_sq_pow_choose`,
  `htSatakePoly_eq_sum_normHeckeEig`, `aeval_htSatakePoly_eq_sum`, `htSatakePoly_fin_one`,
  `htSatakePoly_fin_two`, `htSatakePoly_fin_three`.
* `\label{def:sv-sp-unit-regular}`: `IsUnramifiedUnitTuple`, `IsRegularSatakeTuple` (and unfolding
  lemmas and unconditional producers).
* `\label{prop:sv-sp-duality-separability}`: `isUnramifiedUnitTuple_iff_isUnit_prod`,
  `isUnramifiedUnitTuple_iff_isUnit_normHeckeEig_top`, `normHeckeEig_inv_units_mul_top`,
  `nodup_roots_htSatakePoly_iff`.
* `\label{thm:sv-sp-orbit-rigidity}`: `multiset_ofFn_comp_perm`, `multiset_ofFn_eq_iff_exists_perm`,
  `roots_untwistedSatakePoly`, `roots_htSatakePoly`, `htSatakePoly_eq_iff_multiset_eq`,
  `htSatakePoly_eq_iff_exists_perm`, `htSatakePoly_eq_iff_exists_perm_of_isUnit`,
  `normHeckeEig_eq_iff_exists_perm`.
* `\label{def:sv-sp-witnesses}`: `ratSatakeWitness2`, `ratSatakeWitness3`, `complexSatakeWitness2`,
  `complexSatakeWitness3`, `zmod8Alpha`, `zmod8Beta`.
* `\label{prop:sv-sp-concrete-witnesses}`: exact polynomial expansions and Hecke eigenvalues over
  $\mathbb{Q}$ and $\mathbb{C}$ in ranks $n = 2$ and $n = 3$.
* `\label{thm:sv-sp-zmod8-sharpness}`: `htSatakePoly_zmod8_eq`, `normHeckeEig_zmod8_eq`,
  `zmod8_multiset_ne`, `zmod8_not_exists_perm`, `zmod8_domain_hypothesis_sharp`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Polynomial

namespace ShimuraVarieties.SatakePolynomial

/-! ### Section 1: Untwisted and Harris--Taylor Weight-$(n - 1)$ Twisted Satake Polynomials -/

section CorePolynomials

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The untwisted unramified Satake polynomial $\prod_{i=1}^{n} (X - \alpha_i) \in R[X]$ attached
to an ordered $n$-tuple of Satake parameters $\alpha : \mathrm{Fin}\,n \to R$. -/
def untwistedSatakePoly {n : ℕ} (α : Fin n → R) : R[X] := ∏ i : Fin n, (X - C (α i))

theorem untwistedSatakePoly_def {n : ℕ} (α : Fin n → R) :
    untwistedSatakePoly α = ∏ i : Fin n, (X - C (α i)) := rfl

@[simp] theorem untwistedSatakePoly_zero (α : Fin 0 → R) : untwistedSatakePoly α = 1 := by
  simp [untwistedSatakePoly_def]

/-- Inductive `Fin.cons` factorization of `untwistedSatakePoly`. -/
@[simp] theorem untwistedSatakePoly_cons {n : ℕ} (a : R) (α : Fin n → R) :
    untwistedSatakePoly (Fin.cons a α) = (X - C a) * untwistedSatakePoly α := by
  rw [untwistedSatakePoly_def, untwistedSatakePoly_def, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem untwistedSatakePoly_fin_one (α : Fin 1 → R) :
    untwistedSatakePoly α = X - C (α 0) := by rw [untwistedSatakePoly_def, Fin.prod_univ_one]

/-- In rank $3$, `untwistedSatakePoly α` is $(X - \alpha_0)(X - \alpha_1)(X - \alpha_2)$. -/
theorem untwistedSatakePoly_fin_three (α : Fin 3 → R) :
    untwistedSatakePoly α = (X - C (α 0)) * (X - C (α 1)) * (X - C (α 2)) := by
  rw [untwistedSatakePoly_def, Fin.prod_univ_three]

/-- The weight-$(n - 1)$ Harris--Taylor twisted Satake root tuple
$i \mapsto (q^{1/2})^{n - 1} \alpha_i$ representing $q_v^{(n-1)/2} \alpha_{v,i}$. -/
def twistedSatakeRoots {n : ℕ} (qHalf : R) (α : Fin n → R) : Fin n → R :=
  fun i ↦ qHalf ^ (n - 1) * α i

theorem twistedSatakeRoots_def {n : ℕ} (qHalf : R) (α : Fin n → R) :
    twistedSatakeRoots qHalf α = fun i ↦ qHalf ^ (n - 1) * α i := rfl

/-- Coordinate evaluation of `twistedSatakeRoots`. -/
@[simp] theorem twistedSatakeRoots_apply {n : ℕ} (qHalf : R) (α : Fin n → R) (i : Fin n) :
    twistedSatakeRoots qHalf α i = qHalf ^ (n - 1) * α i := rfl

@[simp] theorem twistedSatakeRoots_one_left {n : ℕ} (α : Fin n → R) :
    twistedSatakeRoots (1 : R) α = α := by
  ext i
  simp [twistedSatakeRoots_apply]

/-- Equivariance of `twistedSatakeRoots` under $\mathfrak{S}_n$-reindexing. -/
@[simp] theorem twistedSatakeRoots_comp_perm {n : ℕ} (qHalf : R) (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    twistedSatakeRoots qHalf (α ∘ σ) = twistedSatakeRoots qHalf α ∘ σ := by
  ext i
  simp [twistedSatakeRoots_apply]

/-- Functoriality of `twistedSatakeRoots` under a ring homomorphism $\varphi : R \to+* S$. -/
@[simp] theorem twistedSatakeRoots_map (φ : R →+* S) {n : ℕ} (qHalf : R) (α : Fin n → R) :
    φ ∘ twistedSatakeRoots qHalf α = twistedSatakeRoots (φ qHalf) (φ ∘ α) := by
  ext i
  simp [twistedSatakeRoots_apply]

/-- Scaling the Satake parameter tuple $\alpha$ by an unramified character scalar $c \in R$ scales
every entry of `twistedSatakeRoots`. -/
theorem twistedSatakeRoots_mul_scalar {n : ℕ} (qHalf c : R) (α : Fin n → R) :
    twistedSatakeRoots qHalf (fun i ↦ c * α i) =
      fun i ↦ c * twistedSatakeRoots qHalf α i := by
  ext i
  simp only [twistedSatakeRoots_apply]
  ring

/-- The Harris--Taylor weight-$(n - 1)$ twisted unramified Satake polynomial
$\prod_{i=1}^{n} (X - q_v^{(n-1)/2} \alpha_{v,i}) \in R[X]$, written in terms of the half-modulus
scalar `qHalf` representing $q_v^{1/2}$. -/
def htSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) : R[X] :=
  ∏ i : Fin n, (X - C (qHalf ^ (n - 1) * α i))

theorem htSatakePoly_def {n : ℕ} (qHalf : R) (α : Fin n → R) :
    htSatakePoly qHalf α = ∏ i : Fin n, (X - C (qHalf ^ (n - 1) * α i)) := rfl

/-- `htSatakePoly qHalf α` is the untwisted Satake polynomial of `twistedSatakeRoots qHalf α`. -/
theorem htSatakePoly_eq_untwisted {n : ℕ} (qHalf : R) (α : Fin n → R) :
    htSatakePoly qHalf α = untwistedSatakePoly (twistedSatakeRoots qHalf α) := rfl

@[simp] theorem htSatakePoly_zero (qHalf : R) (α : Fin 0 → R) : htSatakePoly qHalf α = 1 := by
  simp [htSatakePoly_def]

@[simp] theorem htSatakePoly_one_left {n : ℕ} (α : Fin n → R) :
    htSatakePoly (1 : R) α = untwistedSatakePoly α := by
  rw [htSatakePoly_eq_untwisted, twistedSatakeRoots_one_left]

/-- Multiset-product presentation of `untwistedSatakePoly`. -/
theorem untwistedSatakePoly_eq_multiset_prod {n : ℕ} (α : Fin n → R) :
    untwistedSatakePoly α = ((List.ofFn α : Multiset R).map fun t ↦ X - C t).prod := by
  rw [untwistedSatakePoly_def, Finset.prod_eq_multiset_prod, ← Fin.univ_val_map α,
    Multiset.map_map]
  rfl

/-- Multiset-product presentation of `htSatakePoly`. -/
theorem htSatakePoly_eq_multiset_prod {n : ℕ} (qHalf : R) (α : Fin n → R) : htSatakePoly qHalf α =
      ((List.ofFn (twistedSatakeRoots qHalf α) : Multiset R).map fun t ↦ X - C t).prod :=
  untwistedSatakePoly_eq_multiset_prod (twistedSatakeRoots qHalf α)

/-- `untwistedSatakePoly α` is monic over every commutative ring $R$. -/
theorem monic_untwistedSatakePoly {n : ℕ} (α : Fin n → R) : (untwistedSatakePoly α).Monic := by
  rw [untwistedSatakePoly_def]
  exact monic_prod_of_monic Finset.univ (fun i ↦ X - C (α i)) fun i _ ↦ monic_X_sub_C (α i)

/-- `htSatakePoly qHalf α` is monic over every commutative ring $R$. -/
theorem monic_htSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).Monic := monic_untwistedSatakePoly (twistedSatakeRoots qHalf α)

@[simp] theorem leadingCoeff_untwistedSatakePoly {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).leadingCoeff = 1 := (monic_untwistedSatakePoly α).leadingCoeff

@[simp] theorem leadingCoeff_htSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).leadingCoeff = 1 := (monic_htSatakePoly qHalf α).leadingCoeff

theorem untwistedSatakePoly_ne_zero [Nontrivial R] {n : ℕ} (α : Fin n → R) :
    untwistedSatakePoly α ≠ 0 := (monic_untwistedSatakePoly α).ne_zero

theorem htSatakePoly_ne_zero [Nontrivial R] {n : ℕ} (qHalf : R) (α : Fin n → R) :
    htSatakePoly qHalf α ≠ 0 := (monic_htSatakePoly qHalf α).ne_zero

/-- Unconditional upper bound `natDegree ≤ n` for `untwistedSatakePoly α`. -/
theorem natDegree_untwistedSatakePoly_le {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).natDegree ≤ n := by
  rw [untwistedSatakePoly_def]
  refine (natDegree_prod_le (Finset.univ : Finset (Fin n)) fun i ↦ X - C (α i)).trans ?_
  have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
    (fun i ↦ (X - C (α i)).natDegree) 1 fun i _ ↦ natDegree_X_sub_C_le (α i)
  rwa [Finset.card_fin, Nat.nsmul_eq_mul, mul_one] at hsum

/-- Unconditional upper bound `natDegree ≤ n` for `htSatakePoly qHalf α`. -/
theorem natDegree_htSatakePoly_le {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).natDegree ≤ n :=
  natDegree_untwistedSatakePoly_le (twistedSatakeRoots qHalf α)

/-- Over `[Nontrivial R]`, `untwistedSatakePoly α` has exact `natDegree` equal to $n$. -/
@[simp] theorem natDegree_untwistedSatakePoly [Nontrivial R] {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).natDegree = n := by
  rw [untwistedSatakePoly_def,
    natDegree_prod_of_monic Finset.univ (fun i ↦ X - C (α i)) fun i _ ↦ monic_X_sub_C (α i)]
  simp

/-- Over `[Nontrivial R]`, `htSatakePoly qHalf α` has exact `natDegree` equal to $n$. -/
@[simp] theorem natDegree_htSatakePoly [Nontrivial R] {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).natDegree = n :=
  natDegree_untwistedSatakePoly (twistedSatakeRoots qHalf α)

@[simp] theorem degree_untwistedSatakePoly [Nontrivial R] {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).degree = n := by
  rw [degree_eq_natDegree (untwistedSatakePoly_ne_zero α), natDegree_untwistedSatakePoly]

@[simp] theorem degree_htSatakePoly [Nontrivial R] {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).degree = n := degree_untwistedSatakePoly (twistedSatakeRoots qHalf α)

/-- Top coefficient `[X^n]` of `untwistedSatakePoly α` over `[Nontrivial R]`. -/
@[simp] theorem coeff_untwistedSatakePoly_self [Nontrivial R] {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).coeff n = 1 := by
  have hc : (untwistedSatakePoly α).coeff (untwistedSatakePoly α).natDegree = 1 :=
    (monic_untwistedSatakePoly α).leadingCoeff
  rwa [natDegree_untwistedSatakePoly α] at hc

/-- Top coefficient `[X^n]` of `htSatakePoly qHalf α` over `[Nontrivial R]`. -/
@[simp] theorem coeff_htSatakePoly_self [Nontrivial R] {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).coeff n = 1 :=
  coeff_untwistedSatakePoly_self (twistedSatakeRoots qHalf α)

/-- Every `untwistedSatakePoly α` splits into monic linear factors over $R$. -/
theorem splits_untwistedSatakePoly {n : ℕ} (α : Fin n → R) : (untwistedSatakePoly α).Splits := by
  rw [untwistedSatakePoly_def]
  refine Submonoid.prod_mem _ fun i _ ↦ ?_
  rw [sub_eq_add_neg, ← map_neg C (α i)]
  exact Splits.X_add_C (-α i)

/-- Every `htSatakePoly qHalf α` splits into monic linear factors over $R$. -/
theorem splits_htSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).Splits := splits_untwistedSatakePoly (twistedSatakeRoots qHalf α)

/-- Pointwise evaluation of `untwistedSatakePoly α` at $x \in R$. -/
theorem eval_untwistedSatakePoly {n : ℕ} (α : Fin n → R) (x : R) :
    (untwistedSatakePoly α).eval x = ∏ i : Fin n, (x - α i) := by
  simp [untwistedSatakePoly_def, eval_prod]

/-- Pointwise evaluation of `htSatakePoly qHalf α` at $x \in R$. -/
theorem eval_htSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) (x : R) :
    (htSatakePoly qHalf α).eval x = ∏ i : Fin n, (x - qHalf ^ (n - 1) * α i) := by
  simp [htSatakePoly_def, eval_prod]

/-- Every Satake parameter $\alpha_i$ is a root of `untwistedSatakePoly α`. -/
@[simp] theorem eval_untwistedSatakePoly_self {n : ℕ} (α : Fin n → R) (i : Fin n) :
    (untwistedSatakePoly α).eval (α i) = 0 := by
  rw [eval_untwistedSatakePoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (α i))

/-- Every twisted Satake root $q_v^{(n-1)/2} \alpha_i$ vanishes in `htSatakePoly qHalf α`. -/
@[simp] theorem eval_htSatakePoly_twistedRoot {n : ℕ} (qHalf : R) (α : Fin n → R) (i : Fin n) :
    (htSatakePoly qHalf α).eval (qHalf ^ (n - 1) * α i) = 0 :=
  eval_untwistedSatakePoly_self (twistedSatakeRoots qHalf α) i

theorem isRoot_untwistedSatakePoly {n : ℕ} (α : Fin n → R) (i : Fin n) :
    (untwistedSatakePoly α).IsRoot (α i) := eval_untwistedSatakePoly_self α i

theorem isRoot_htSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) (i : Fin n) :
    (htSatakePoly qHalf α).IsRoot (qHalf ^ (n - 1) * α i) := eval_htSatakePoly_twistedRoot qHalf α i

/-- Base-change functoriality of `untwistedSatakePoly` along $\varphi : R \to+* S$. -/
@[simp] theorem map_untwistedSatakePoly (φ : R →+* S) {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).map φ = untwistedSatakePoly (φ ∘ α) := by
  simp [untwistedSatakePoly_def, Polynomial.map_prod]

/-- Base-change functoriality of `htSatakePoly` along $\varphi : R \to+* S$. -/
@[simp] theorem map_htSatakePoly (φ : R →+* S) {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).map φ = htSatakePoly (φ qHalf) (φ ∘ α) := by
  simp [htSatakePoly_def, Polynomial.map_prod]

/-- $\mathfrak{S}_n$-Weyl permutation invariance of `untwistedSatakePoly`. -/
@[simp] theorem untwistedSatakePoly_comp_perm {n : ℕ} (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    untwistedSatakePoly (α ∘ σ) = untwistedSatakePoly α := by
  rw [untwistedSatakePoly_def, untwistedSatakePoly_def]
  exact Equiv.prod_comp σ fun i ↦ X - C (α i)

/-- $\mathfrak{S}_n$-Weyl permutation invariance of `htSatakePoly`. -/
@[simp]
theorem htSatakePoly_comp_perm {n : ℕ} (qHalf : R) (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    htSatakePoly qHalf (α ∘ σ) = htSatakePoly qHalf α := by
  rw [htSatakePoly_eq_untwisted, twistedSatakeRoots_comp_perm, untwistedSatakePoly_comp_perm,
    ← htSatakePoly_eq_untwisted]

/-- Algebra-evaluation of `htSatakePoly qHalf α` in a commutative $R$-algebra $A$. -/
theorem aeval_htSatakePoly_eq_prod {A : Type*} [CommRing A] [Algebra R A] {n : ℕ}
    (qHalf : R) (α : Fin n → R) (x : A) :
    Polynomial.aeval x (htSatakePoly qHalf α) =
      ∏ i : Fin n, (x - algebraMap R A (qHalf ^ (n - 1) * α i)) := by
  simp [htSatakePoly_def, map_prod]

end CorePolynomials

/-! ### Section 2: Vieta Expansion, Tate-Twist Exponent Identity & Normalized Hecke Eigenvalues -/

section VietaAndHeckeEigenvalues

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluation of the multivariate elementary symmetric polynomial `MvPolynomial.esymm` on an
ordered $n$-tuple $\alpha : \mathrm{Fin}\,n \to R$ agrees with
`(List.ofFn α : Multiset R).esymm`. -/
theorem aeval_esymm_eq_ofFn_esymm {n : ℕ} (α : Fin n → R) (k : ℕ) :
    MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) R k) =
      (List.ofFn α : Multiset R).esymm k := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map]

/-- Explicit `Finset.powersetCard` sum formula for `(List.ofFn α : Multiset R).esymm k`. -/
theorem ofFn_esymm_eq_powersetCard_sum {n : ℕ} (α : Fin n → R) (k : ℕ) :
    (List.ofFn α : Multiset R).esymm k =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, α i := by
  rw [← Fin.univ_val_map α, Finset.esymm_map_val]

/-- Top degree-$n$ elementary symmetric function of $\alpha : \mathrm{Fin}\,n \to R$. -/
theorem ofFn_esymm_self {n : ℕ} (α : Fin n → R) :
    (List.ofFn α : Multiset R).esymm n = ∏ i : Fin n, α i := by
  have hp : (Finset.univ : Finset (Fin n)).powersetCard #(Finset.univ : Finset (Fin n)) =
      {Finset.univ} := Finset.powersetCard_self Finset.univ
  rw [Finset.card_fin n] at hp
  rw [ofFn_esymm_eq_powersetCard_sum, hp, Finset.sum_singleton]

theorem ofFn_esymm_one {n : ℕ} (α : Fin n → R) :
    (List.ofFn α : Multiset R).esymm 1 = ∑ i : Fin n, α i := by
  rw [← aeval_esymm_eq_ofFn_esymm, MvPolynomial.esymm_one, map_sum]
  simp only [MvPolynomial.aeval_X]

/-- Vanishing of `(List.ofFn α : Multiset R).esymm k` above degree $n$. -/
theorem ofFn_esymm_of_gt {n k : ℕ} (hk : n < k) (α : Fin n → R) :
    (List.ofFn α : Multiset R).esymm k = 0 := by
  apply Multiset.esymm_of_card_lt
  simpa using hk

/-- Permutation invariance of `(List.ofFn α : Multiset R).esymm k`. -/
theorem ofFn_esymm_comp_perm {n : ℕ} (α : Fin n → R) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (List.ofFn (α ∘ σ) : Multiset R).esymm k = (List.ofFn α : Multiset R).esymm k := by
  have h_eq : (List.ofFn (α ∘ σ) : Multiset R) = (List.ofFn α : Multiset R) :=
    Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm α)
  rw [h_eq]

/-- Ring-homomorphism functoriality of `(List.ofFn α : Multiset R).esymm k`. -/
theorem map_ofFn_esymm (φ : R →+* S) {n : ℕ} (α : Fin n → R) (k : ℕ) :
    φ ((List.ofFn α : Multiset R).esymm k) = (List.ofFn (φ ∘ α) : Multiset S).esymm k := by
  rw [ofFn_esymm_eq_powersetCard_sum, ofFn_esymm_eq_powersetCard_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [map_prod]

/-- Homogeneous degree-$k$ scaling of `(List.ofFn α : Multiset R).esymm k` under scalar
multiplication $\alpha_i \mapsto c \alpha_i$. -/
theorem ofFn_esymm_mul_const {n : ℕ} (c : R) (α : Fin n → R) (k : ℕ) :
    (List.ofFn (fun i ↦ c * α i) : Multiset R).esymm k =
      c ^ k * (List.ofFn α : Multiset R).esymm k := by
  have h_map : (List.ofFn (fun i ↦ c * α i) : Multiset R) =
      (List.ofFn α : Multiset R).map (c • ·) := by
    rw [← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.map_map]
    rfl
  rw [h_map, ← Multiset.pow_smul_esymm, smul_eq_mul]

/-- Elementary symmetric functions of `twistedSatakeRoots qHalf α`:
$e_k(q_v^{(n-1)/2} \alpha) = (q^{1/2})^{k(n-1)} e_k(\alpha)$. -/
theorem ofFn_esymm_twistedSatakeRoots {n : ℕ} (qHalf : R) (α : Fin n → R) (k : ℕ) :
    (List.ofFn (twistedSatakeRoots qHalf α) : Multiset R).esymm k =
      qHalf ^ (k * (n - 1)) * (List.ofFn α : Multiset R).esymm k := by
  rw [twistedSatakeRoots_def, ofFn_esymm_mul_const, ← pow_mul, mul_comm (n - 1) k]

/-- Vieta's formula for the untwisted Satake polynomial: for $k \le n$, the coefficient of
$X^{n - k}$ in `untwistedSatakePoly α` is $(-1)^k e_k(\alpha_1, \dots, \alpha_n)$. -/
theorem coeff_untwistedSatakePoly_sub {n k : ℕ} (hk : k ≤ n) (α : Fin n → R) :
    (untwistedSatakePoly α).coeff (n - k) =
      (-1) ^ k * (List.ofFn α : Multiset R).esymm k := by
  let s : Multiset R := List.ofFn α
  have hcard : Multiset.card s = n := by simp [s]
  have hle : n - k ≤ Multiset.card s := by
    rw [hcard]
    exact Nat.sub_le n k
  rw [untwistedSatakePoly_eq_multiset_prod, Multiset.prod_X_sub_C_coeff s hle, hcard,
    Nat.sub_sub_self hk]

/-- Constant term of `untwistedSatakePoly α`:
$[X^0]\prod_i (X - \alpha_i) = (-1)^n \prod_i \alpha_i$. -/
theorem coeff_untwistedSatakePoly_zero {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).coeff 0 = (-1) ^ n * ∏ i : Fin n, α i := by
  simpa [ofFn_esymm_self] using coeff_untwistedSatakePoly_sub (Nat.le_refl n) α

/-- Vieta's formula for the Harris--Taylor twisted Satake polynomial: for all $k \le n$,
`[X^{n-k}] (htSatakePoly qHalf α) = (-1)^k * qHalf ^ (k * (n - 1)) * esymm k`. -/
theorem coeff_htSatakePoly_sub {n k : ℕ} (hk : k ≤ n) (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).coeff (n - k) =
      (-1) ^ k * qHalf ^ (k * (n - 1)) * (List.ofFn α : Multiset R).esymm k := by
  rw [htSatakePoly_eq_untwisted, coeff_untwistedSatakePoly_sub hk,
    ofFn_esymm_twistedSatakeRoots, mul_assoc]

/-- `Polynomial.scaleRoots` bridges `untwistedSatakePoly α` to `htSatakePoly qHalf α` over any
commutative ring $R$. -/
theorem scaleRoots_untwistedSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (untwistedSatakePoly α).scaleRoots (qHalf ^ (n - 1)) = htSatakePoly qHalf α := by
  nontriviality R
  ext i
  rw [coeff_scaleRoots, natDegree_untwistedSatakePoly]
  by_cases hi : i ≤ n
  · have h_sub : n - (n - i) = i := Nat.sub_sub_self hi
    have hk : n - i ≤ n := Nat.sub_le n i
    rw [← h_sub, coeff_untwistedSatakePoly_sub hk, coeff_htSatakePoly_sub hk, h_sub,
      ← pow_mul]
    ring
  · have hgt : n < i := Nat.lt_of_not_ge hi
    have h1 : (untwistedSatakePoly α).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_untwistedSatakePoly_le α).trans_lt hgt)
    have h2 : (htSatakePoly qHalf α).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_htSatakePoly_le qHalf α).trans_lt hgt)
    rw [h1, h2, zero_mul]

/-- **Harris--Taylor / Blasius--Rogawski Tate-twist quadratic exponent identity**:
for every $k \le n$ in $\mathbb{N}$, $k(k - 1) + k(n - k) = k(n - 1)$. -/
theorem ht_exponent_identity {n k : ℕ} (hk : k ≤ n) : k * (k - 1) + k * (n - k) = k * (n - 1) := by
  rcases k with _ | m
  · simp
  · rw [← Nat.mul_add]
    congr 1
    omega

/-- Binomial identity $2 \binom{k}{2} = k(k - 1)$ showing that the quadratic Tate-twist exponent is
always twice the binomial coefficient $\binom{k}{2}$. -/
theorem two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  rcases k with _ | _ | m
  · simp
  · simp
  · simp only [Nat.choose_two_right, Nat.add_sub_cancel]
    have h_even : 2 ∣ (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
    exact Nat.mul_div_cancel' h_even

/-- For every $k \in \mathbb{N}$, the quadratic exponent $k(k - 1)$ is even. -/
theorem even_mul_pred (k : ℕ) : Even (k * (k - 1)) := by
  refine ⟨Nat.choose k 2, ?_⟩
  linarith [two_mul_choose_two k]

/-- Because $k(k - 1) = 2 \binom{k}{2}$, the half-modulus power $(q^{1/2})^{k(k-1)}$ equals the
integral power $q_v^{\binom{k}{2}}$ of the residue cardinality $q_v = (q^{1/2})^2$. -/
theorem qHalf_pow_quad_eq_sq_pow_choose (qHalf : R) (k : ℕ) :
    qHalf ^ (k * (k - 1)) = (qHalf ^ 2) ^ Nat.choose k 2 := by rw [← two_mul_choose_two k, pow_mul]

/-- The $k$-th unitary normalized unramified Hecke eigenvalue
$\lambda_k(q^{1/2}, \alpha) := q_v^{k(n-k)/2} e_k(\alpha_1, \dots, \alpha_n)$ in $R$. -/
def normHeckeEig {n : ℕ} (qHalf : R) (α : Fin n → R) (k : ℕ) : R :=
  qHalf ^ (k * (n - k)) * (List.ofFn α : Multiset R).esymm k

theorem normHeckeEig_def {n : ℕ} (qHalf : R) (α : Fin n → R) (k : ℕ) :
    normHeckeEig qHalf α k = qHalf ^ (k * (n - k)) * (List.ofFn α : Multiset R).esymm k := rfl

@[simp] theorem normHeckeEig_zero {n : ℕ} (qHalf : R) (α : Fin n → R) :
    normHeckeEig qHalf α 0 = 1 := by simp [normHeckeEig_def]

/-- For $k > n$, the normalized Hecke eigenvalue vanishes. -/
@[simp] theorem normHeckeEig_of_gt {n k : ℕ} (hk : n < k) (qHalf : R) (α : Fin n → R) :
    normHeckeEig qHalf α k = 0 := by rw [normHeckeEig_def, ofFn_esymm_of_gt hk, mul_zero]

/-- At top degree $k = n$, `normHeckeEig qHalf α n` equals the central-character product
$\prod_{i=1}^{n} \alpha_i$ (independent of `qHalf` since $n(n - n) = 0$). -/
@[simp] theorem normHeckeEig_top {n : ℕ} (qHalf : R) (α : Fin n → R) :
    normHeckeEig qHalf α n = ∏ i : Fin n, α i := by
  rw [normHeckeEig_def, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, ofFn_esymm_self]

/-- At degree $k = 1$, `normHeckeEig qHalf α 1` is $q_v^{(n-1)/2} \sum_i \alpha_i$, the trace of
the twisted Satake parameters. -/
theorem normHeckeEig_one {n : ℕ} (qHalf : R) (α : Fin n → R) :
    normHeckeEig qHalf α 1 = qHalf ^ (n - 1) * ∑ i : Fin n, α i := by
  rw [normHeckeEig_def, one_mul, ofFn_esymm_one]

@[simp] theorem normHeckeEig_one_left {n : ℕ} (α : Fin n → R) (k : ℕ) :
    normHeckeEig (1 : R) α k = (List.ofFn α : Multiset R).esymm k := by simp [normHeckeEig_def]

/-- $\mathfrak{S}_n$-Weyl permutation invariance of `normHeckeEig`. -/
@[simp] theorem normHeckeEig_comp_perm {n : ℕ} (qHalf : R) (α : Fin n → R) (σ : Equiv.Perm (Fin n))
    (k : ℕ) :
    normHeckeEig qHalf (α ∘ σ) k = normHeckeEig qHalf α k := by
  rw [normHeckeEig_def, normHeckeEig_def, ofFn_esymm_comp_perm]

/-- Base-change functoriality of `normHeckeEig` along $\varphi : R \to+* S$. -/
@[simp] theorem map_normHeckeEig (φ : R →+* S) {n : ℕ} (qHalf : R) (α : Fin n → R) (k : ℕ) :
    φ (normHeckeEig qHalf α k) = normHeckeEig (φ qHalf) (φ ∘ α) k := by
  rw [normHeckeEig_def, normHeckeEig_def, map_mul, map_pow, map_ofFn_esymm]

/-- Homogeneous scaling of `normHeckeEig` under unramified character twist $\alpha_i \mapsto c
\alpha_i$. -/
theorem normHeckeEig_mul_const {n : ℕ} (qHalf c : R) (α : Fin n → R) (k : ℕ) :
    normHeckeEig qHalf (fun i ↦ c * α i) k = c ^ k * normHeckeEig qHalf α k := by
  rw [normHeckeEig_def, normHeckeEig_def, ofFn_esymm_mul_const]
  ring

/-- **Harris--Taylor coefficient-to-Hecke-eigenvalue law**: for every $0 \le k \le n$,
`[X^{n-k}] (htSatakePoly qHalf α) = (-1)^k * qHalf ^ (k * (k - 1)) * normHeckeEig qHalf α k`. -/
theorem coeff_htSatakePoly_eq_normHeckeEig {n k : ℕ} (hk : k ≤ n) (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).coeff (n - k) =
      (-1) ^ k * qHalf ^ (k * (k - 1)) * normHeckeEig qHalf α k := by
  rw [coeff_htSatakePoly_sub hk, normHeckeEig_def, ← ht_exponent_identity hk, pow_add]
  ring

/-- Reformulation of `coeff_htSatakePoly_eq_normHeckeEig` purely in powers of $q_v = (q^{1/2})^2$:
`[X^{n-k}] (htSatakePoly qHalf α) = (-1)^k * (qHalf ^ 2) ^ k.choose 2 * normHeckeEig qHalf α k`. -/
theorem coeff_htSatakePoly_eq_sq_pow_choose {n k : ℕ} (hk : k ≤ n) (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).coeff (n - k) =
      (-1) ^ k * (qHalf ^ 2) ^ Nat.choose k 2 * normHeckeEig qHalf α k := by
  rw [coeff_htSatakePoly_eq_normHeckeEig hk, qHalf_pow_quad_eq_sq_pow_choose]

/-- **Full Harris--Taylor Hecke expansion of the unramified Satake polynomial**:
$$
  \prod_{i=1}^{n} (X - q_v^{(n-1)/2} \alpha_i)
  = \sum_{k=0}^{n} (-1)^k (q^{1/2})^{k(k-1)} \lambda_k X^{n-k}.
$$ -/
theorem htSatakePoly_eq_sum_normHeckeEig {n : ℕ} (qHalf : R) (α : Fin n → R) :
    htSatakePoly qHalf α =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1) ^ k * qHalf ^ (k * (k - 1)) * normHeckeEig qHalf α k) * X ^ (n - k) := by
  let s : Multiset R := List.ofFn (twistedSatakeRoots qHalf α)
  have hcard : Multiset.card s = n := by simp [s]
  rw [htSatakePoly_eq_multiset_prod, Multiset.prod_X_sub_X_eq_sum_esymm s, hcard]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hesymm : s.esymm k = qHalf ^ (k * (k - 1)) * normHeckeEig qHalf α k := by
    rw [ofFn_esymm_twistedSatakeRoots, normHeckeEig_def, ← ht_exponent_identity hle, pow_add,
      mul_assoc]
  have hneg : ((-1 : R[X]) ^ k) = C ((-1 : R) ^ k) := by simp
  rw [hesymm, ← mul_assoc, hneg, ← C_mul, ← mul_assoc]

/-- Operator-valued `aeval` expansion of `htSatakePoly qHalf α` in any (possibly noncommutative)
$R$-algebra $A$ (such as $\mathrm{End}_{\overline{\mathbb{Q}}_\ell}(V)$ for an $\ell$-adic
Galois/cohomology representation $V$). -/
theorem aeval_htSatakePoly_eq_sum {A : Type*} [Ring A] [Algebra R A] {n : ℕ}
    (qHalf : R) (α : Fin n → R) (x : A) :
    Polynomial.aeval x (htSatakePoly qHalf α) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1) ^ k * qHalf ^ (k * (k - 1)) * normHeckeEig qHalf α k) • x ^ (n - k) := by
  rw [htSatakePoly_eq_sum_normHeckeEig, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

theorem htSatakePoly_fin_one (qHalf : R) (α : Fin 1 → R) :
    htSatakePoly qHalf α = X - C (normHeckeEig qHalf α 1) := by
  rw [htSatakePoly_eq_sum_normHeckeEig, Finset.sum_range_succ, Finset.sum_range_one]
  simp [normHeckeEig_zero, sub_eq_add_neg]

/-- Explicit rank-$2$ classical Eichler--Shimura expansion ($2(2-1)/2 = 1$, $q_v = (q^{1/2})^2$):
`htSatakePoly qHalf α = X ^ 2 - C λ_1 * X + C (qHalf ^ 2 * λ_2)`. -/
theorem htSatakePoly_fin_two (qHalf : R) (α : Fin 2 → R) : htSatakePoly qHalf α =
      X ^ 2 - C (normHeckeEig qHalf α 1) * X + C (qHalf ^ 2 * normHeckeEig qHalf α 2) := by
  rw [htSatakePoly_eq_sum_normHeckeEig]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [normHeckeEig_zero]
  ring

/-- Explicit rank-$3$ Harris--Taylor expansion ($2(2-1)/2 = 1$, $3(3-1)/2 = 3$, so
$q_v^1 = \mathrm{qHalf}^2$ and $q_v^3 = \mathrm{qHalf}^6$):
`htSatakePoly qHalf α = X ^ 3 - C λ_1 * X ^ 2 + C (qHalf ^ 2 * λ_2) * X - C (qHalf ^ 6 * λ_3)`. -/
theorem htSatakePoly_fin_three (qHalf : R) (α : Fin 3 → R) : htSatakePoly qHalf α =
      X ^ 3 - C (normHeckeEig qHalf α 1) * X ^ 2 +
        C (qHalf ^ 2 * normHeckeEig qHalf α 2) * X -
        C (qHalf ^ 6 * normHeckeEig qHalf α 3) := by
  rw [htSatakePoly_eq_sum_normHeckeEig]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [normHeckeEig_zero]
  ring

theorem normHeckeEig_fin_two_one (qHalf : R) (α : Fin 2 → R) :
    normHeckeEig qHalf α 1 = qHalf * (α 0 + α 1) := by
  rw [normHeckeEig_one, Fin.sum_univ_two]
  ring

theorem normHeckeEig_fin_two_two (qHalf : R) (α : Fin 2 → R) :
    normHeckeEig qHalf α 2 = α 0 * α 1 := by rw [normHeckeEig_top, Fin.prod_univ_two]

/-- Explicit formula for `normHeckeEig qHalf α 1` in rank $3$:
$(q^{1/2})^2 (\alpha_0 + \alpha_1 + \alpha_2)$. -/
theorem normHeckeEig_fin_three_one (qHalf : R) (α : Fin 3 → R) :
    normHeckeEig qHalf α 1 = qHalf ^ 2 * (α 0 + α 1 + α 2) := by
  rw [normHeckeEig_one, Fin.sum_univ_three]

/-- Explicit formula for `normHeckeEig qHalf α 2` in rank $3$:
$(q^{1/2})^2 (\alpha_0 \alpha_1 + \alpha_0 \alpha_2 + \alpha_1 \alpha_2)$. -/
theorem normHeckeEig_fin_three_two (qHalf : R) (α : Fin 3 → R) :
    normHeckeEig qHalf α 2 = qHalf ^ 2 * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) := by
  have hesymm : (List.ofFn α : Multiset R).esymm 2 = α 0 * α 1 + α 0 * α 2 + α 1 * α 2 := by
    have hcoeff := coeff_untwistedSatakePoly_sub (by decide : 2 ≤ 3) α
    have hexp : untwistedSatakePoly α =
        X ^ 3 - (C (α 0) * X ^ 2 + C (α 1) * X ^ 2 + C (α 2) * X ^ 2) +
          C (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * X -
          C (α 0 * α 1 * α 2) := by
      rw [untwistedSatakePoly_fin_three]
      simp only [map_add, map_mul]
      ring
    rw [hexp] at hcoeff
    simpa using hcoeff.symm
  rw [normHeckeEig_def, hesymm]

theorem normHeckeEig_fin_three_three (qHalf : R) (α : Fin 3 → R) :
    normHeckeEig qHalf α 3 = α 0 * α 1 * α 2 := by rw [normHeckeEig_top, Fin.prod_univ_three]

end VietaAndHeckeEigenvalues

/-! ### Section 3: Unramified Unit Parameters, Contragredient Duality & Regular Semisimplicity -/

section UnitParametersAndDuality

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Predicate asserting that every entry of $\alpha : \mathrm{Fin}\,n \to R$ is a unit in
$R^\times$, corresponding to an unramified Satake parameter in $(\mathbb{C}^\times)^n /
\mathfrak{S}_n$. -/
def IsUnramifiedUnitTuple {n : ℕ} (α : Fin n → R) : Prop := ∀ i : Fin n, IsUnit (α i)

theorem isUnramifiedUnitTuple_def {n : ℕ} (α : Fin n → R) :
    IsUnramifiedUnitTuple α = ∀ i : Fin n, IsUnit (α i) := rfl

@[simp] theorem isUnramifiedUnitTuple_iff {n : ℕ} (α : Fin n → R) :
    IsUnramifiedUnitTuple α ↔ ∀ i : Fin n, IsUnit (α i) := Iff.rfl

/-- Producer 1 for `IsUnramifiedUnitTuple`: coercion of any tuple of units $u : \mathrm{Fin}\,n \to
R^\times$. -/
theorem isUnramifiedUnitTuple_units {n : ℕ} (u : Fin n → Rˣ) :
    IsUnramifiedUnitTuple (fun i ↦ (u i : R)) := fun i ↦ (u i).isUnit

theorem isUnramifiedUnitTuple_one (n : ℕ) :
    IsUnramifiedUnitTuple (fun _ : Fin n ↦ (1 : R)) := fun _ ↦ isUnit_one

theorem isUnramifiedUnitTuple_comp_perm {n : ℕ} {α : Fin n → R} (hα : IsUnramifiedUnitTuple α)
    (σ : Equiv.Perm (Fin n)) : IsUnramifiedUnitTuple (α ∘ σ) :=
  fun i ↦ hα (σ i)

/-- Producer 4 for `IsUnramifiedUnitTuple`: pushforward along any ring homomorphism $\varphi : R
\to+* S$. -/
theorem isUnramifiedUnitTuple_map (φ : R →+* S) {n : ℕ} {α : Fin n → R}
    (hα : IsUnramifiedUnitTuple α) : IsUnramifiedUnitTuple (φ ∘ α) :=
  fun i ↦ (hα i).map φ

theorem isUnramifiedUnitTuple_fin_two {α : Fin 2 → R} (h0 : IsUnit (α 0)) (h1 : IsUnit (α 1)) :
    IsUnramifiedUnitTuple α := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem isUnramifiedUnitTuple_fin_three {α : Fin 3 → R} (h0 : IsUnit (α 0)) (h1 : IsUnit (α 1))
    (h2 : IsUnit (α 2)) : IsUnramifiedUnitTuple α := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- An $n$-tuple $\alpha$ consists of units if and only if its product $\prod_{i=1}^n \alpha_i$ is a
unit in $R$. -/
theorem isUnramifiedUnitTuple_iff_isUnit_prod {n : ℕ} (α : Fin n → R) :
    IsUnramifiedUnitTuple α ↔ IsUnit (∏ i : Fin n, α i) := by
  rw [isUnramifiedUnitTuple_iff, IsUnit.prod_univ_iff]

/-- An $n$-tuple $\alpha$ consists of units if and only if the top normalized Hecke eigenvalue
$\lambda_n = \mathrm{normHeckeEig}\,q^{1/2}\,\alpha\,n$ is a unit in $R$. -/
theorem isUnramifiedUnitTuple_iff_isUnit_normHeckeEig_top {n : ℕ} (qHalf : R) (α : Fin n → R) :
    IsUnramifiedUnitTuple α ↔ IsUnit (normHeckeEig qHalf α n) := by
  rw [normHeckeEig_top, isUnramifiedUnitTuple_iff_isUnit_prod]

/-- Elementary symmetric identity for contragredient unit tuples ($k \le n$):
$e_k(u_1^{-1}, \dots, u_n^{-1}) \cdot \prod_{i=1}^n u_i = e_{n - k}(u_1, \dots, u_n)$. -/
theorem ofFn_esymm_inv_units_mul_prod {n k : ℕ} (hk : k ≤ n) (u : Fin n → Rˣ) :
    (List.ofFn (fun i ↦ ((u i)⁻¹ : Rˣ) : Fin n → R) : Multiset R).esymm k *
        ∏ i : Fin n, (u i : R) =
      (List.ofFn (fun i ↦ (u i : R)) : Multiset R).esymm (n - k) := by
  rw [ofFn_esymm_eq_powersetCard_sum, ofFn_esymm_eq_powersetCard_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.subset_univ sᶜ, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hs.2]
  · intro s₁ _ s₂ _ h_eq
    simpa using congrArg Compl.compl h_eq
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨tᶜ, ?_, compl_compl t⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ tᶜ, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, ht.2, Nat.sub_sub_self hk]
  · intro s _
    have h_split : (∏ i : Fin n, (u i : R)) =
        (∏ i ∈ s, (u i : R)) * ∏ i ∈ sᶜ, (u i : R) := by
      rw [← Finset.prod_mul_prod_compl]
    rw [h_split, ← mul_assoc]
    have h_cancel : (∏ i ∈ s, (((u i)⁻¹ : Rˣ) : R)) * (∏ i ∈ s, (u i : R)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ Units.inv_mul (u i)
    rw [h_cancel, one_mul]

/-- **Contragredient duality for normalized Hecke eigenvalues** (Harris--Taylor §III.2 / §V.4):
because the normalization exponent $k(n - k)$ is invariant under $k \leftrightarrow n - k$, the
normalized Hecke eigenvalues of the inverse Satake parameter $u^{-1}$ satisfy
$\lambda_k(q^{1/2}, u^{-1}) \cdot \lambda_n(q^{1/2}, u) = \lambda_{n-k}(q^{1/2}, u)$ for all
$k \le n$. -/
theorem normHeckeEig_inv_units_mul_top {n k : ℕ} (hk : k ≤ n) (qHalf : R) (u : Fin n → Rˣ) :
    normHeckeEig qHalf (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) k *
        normHeckeEig qHalf (fun i ↦ (u i : R)) n =
      normHeckeEig qHalf (fun i ↦ (u i : R)) (n - k) := by
  have h_exp : k * (n - k) = (n - k) * (n - (n - k)) := by
    rw [Nat.sub_sub_self hk, mul_comm]
  rw [normHeckeEig_def, normHeckeEig_top, normHeckeEig_def, mul_assoc,
    ofFn_esymm_inv_units_mul_prod hk u, h_exp]

/-- Predicate asserting that the Satake parameters $\alpha : \mathrm{Fin}\,n \to R$ are pairwise
distinct (`Function.Injective α`), i.e., regular semisimple. -/
def IsRegularSatakeTuple {T : Type*} {n : ℕ} (α : Fin n → T) : Prop := Function.Injective α

theorem isRegularSatakeTuple_def {T : Type*} {n : ℕ} (α : Fin n → T) :
    IsRegularSatakeTuple α = Function.Injective α := rfl

@[simp] theorem isRegularSatakeTuple_iff {T : Type*} {n : ℕ} (α : Fin n → T) :
    IsRegularSatakeTuple α ↔ Function.Injective α := Iff.rfl

theorem isRegularSatakeTuple_fin_zero {T : Type*} (α : Fin 0 → T) :
    IsRegularSatakeTuple α := fun i ↦ Fin.elim0 i

theorem isRegularSatakeTuple_fin_one {T : Type*} (α : Fin 1 → T) :
    IsRegularSatakeTuple α := fun i j _ ↦ Subsingleton.elim i j

/-- Producer 3 for `IsRegularSatakeTuple`: over any characteristic-zero ring, the canonical tuple
$i \mapsto (i : R)$ is regular in every rank $n \in \mathbb{N}$. -/
theorem isRegularSatakeTuple_natCast [CharZero R] (n : ℕ) :
    IsRegularSatakeTuple (fun i : Fin n ↦ ((i : ℕ) : R)) := by
  intro i j hij
  exact Fin.ext (Nat.cast_injective hij)

theorem isRegularSatakeTuple_comp_perm {T : Type*} {n : ℕ} {α : Fin n → T}
    (hα : IsRegularSatakeTuple α) (σ : Equiv.Perm (Fin n)) :
    IsRegularSatakeTuple (α ∘ σ) :=
  hα.comp σ.injective

theorem isRegularSatakeTuple_fin_two {T : Type*} {α : Fin 2 → T} (h01 : α 0 ≠ α 1) :
    IsRegularSatakeTuple α := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · exact False.elim (h01 hij)
  · fin_cases j
    · exact False.elim (h01 hij.symm)
    · rfl

/-- Rank-$3$ criterion for `IsRegularSatakeTuple` from pairwise inequality of $\alpha_0, \alpha_1,
\alpha_2$. -/
theorem isRegularSatakeTuple_fin_three {T : Type*} {α : Fin 3 → T} (h01 : α 0 ≠ α 1)
    (h02 : α 0 ≠ α 2) (h12 : α 1 ≠ α 2) : IsRegularSatakeTuple α := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · exact False.elim (h01 hij)
    · exact False.elim (h02 hij)
  · fin_cases j
    · exact False.elim (h01 hij.symm)
    · rfl
    · exact False.elim (h12 hij)
  · fin_cases j
    · exact False.elim (h02 hij.symm)
    · exact False.elim (h12 hij.symm)
    · rfl

end UnitParametersAndDuality

/-! ### Section 4: Multiset and $\mathfrak{S}_n$-Orbit Rigidity Over Integral Domains -/

section OrbitRigidity

/-- Reindexing an ordered $n$-tuple by $\sigma \in \mathfrak{S}_n$ preserves its underlying
`Multiset`. -/
@[scoped simp]
theorem multiset_ofFn_comp_perm {T : Type*} {n : ℕ} (α : Fin n → T) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (α ∘ σ) : Multiset T) = (List.ofFn α : Multiset T) :=
  Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm α)

/-- Two ordered $n$-tuples $\alpha, \beta : \mathrm{Fin}\,n \to T$ have equal multisets if and only
if they lie in the same $\mathfrak{S}_n$-orbit ($\exists \sigma \in \mathfrak{S}_n,\; \beta =
\alpha \circ \sigma$). -/
theorem multiset_ofFn_eq_iff_exists_perm {T : Type*} {n : ℕ} {α β : Fin n → T} :
    (List.ofFn α : Multiset T) = (List.ofFn β : Multiset T) ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ := by
  rw [← Sym.coe_ofFn, ← Sym.coe_ofFn, Sym.coe_injective.eq_iff, Sym.ofFn_eq_ofFn_iff]
  exact exists_congr fun _ ↦ eq_comm

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain, the root multiset of `untwistedSatakePoly α` is `(List.ofFn α :
Multiset R)`. -/
@[simp] theorem roots_untwistedSatakePoly {n : ℕ} (α : Fin n → R) :
    (untwistedSatakePoly α).roots = (List.ofFn α : Multiset R) := by
  rw [untwistedSatakePoly_eq_multiset_prod, roots_multiset_prod_X_sub_C]

/-- Over an integral domain, the root multiset of `htSatakePoly qHalf α` is
`(List.ofFn (twistedSatakeRoots qHalf α) : Multiset R)`. -/
@[simp] theorem roots_htSatakePoly {n : ℕ} (qHalf : R) (α : Fin n → R) :
    (htSatakePoly qHalf α).roots = (List.ofFn (twistedSatakeRoots qHalf α) : Multiset R) :=
  roots_untwistedSatakePoly (twistedSatakeRoots qHalf α)

/-- Over an integral domain, `htSatakePoly qHalf α` vanishes at $x \in R$ if and only if $x$ is one
of the twisted Satake roots $q_v^{(n-1)/2} \alpha_i$. -/
theorem eval_htSatakePoly_eq_zero_iff {n : ℕ} (qHalf : R) (α : Fin n → R) (x : R) :
    (htSatakePoly qHalf α).eval x = 0 ↔ ∃ i : Fin n, x = qHalf ^ (n - 1) * α i := by
  rw [← IsRoot.def, ← mem_roots (htSatakePoly_ne_zero qHalf α), roots_htSatakePoly,
    Multiset.mem_coe, List.mem_ofFn]
  exact exists_congr fun i ↦ by rw [twistedSatakeRoots_apply, eq_comm]

/-- Over an integral domain with $q^{1/2} \neq 0$, the roots of `htSatakePoly qHalf α` are pairwise
distinct (`Multiset.Nodup`) if and only if $\alpha$ is regular (`IsRegularSatakeTuple α`). -/
theorem nodup_roots_htSatakePoly_iff {n : ℕ} {qHalf : R} (hq : qHalf ≠ 0) (α : Fin n → R) :
    (htSatakePoly qHalf α).roots.Nodup ↔ IsRegularSatakeTuple α := by
  rw [roots_htSatakePoly, Multiset.coe_nodup, List.nodup_ofFn, isRegularSatakeTuple_iff]
  have h_inj : Function.Injective (fun x : R ↦ qHalf ^ (n - 1) * x) :=
    mul_right_injective₀ (pow_ne_zero (n - 1) hq)
  refine ⟨fun h i j hij ↦ h (by simp [twistedSatakeRoots_apply, hij]), fun h i j hij ↦ ?_⟩
  exact h (h_inj hij)

/-- Multiset rigidity for `untwistedSatakePoly` over an integral domain. -/
theorem untwistedSatakePoly_eq_iff_multiset_eq {n : ℕ} {α β : Fin n → R} :
    untwistedSatakePoly α = untwistedSatakePoly β ↔
      (List.ofFn α : Multiset R) = (List.ofFn β : Multiset R) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hroots := congrArg Polynomial.roots h
    simpa only [roots_untwistedSatakePoly] using hroots
  · rw [untwistedSatakePoly_eq_multiset_prod, untwistedSatakePoly_eq_multiset_prod, h]

/-- $\mathfrak{S}_n$-orbit rigidity for `untwistedSatakePoly` over an integral domain. -/
theorem untwistedSatakePoly_eq_iff_exists_perm {n : ℕ} {α β : Fin n → R} :
    untwistedSatakePoly α = untwistedSatakePoly β ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ :=
  untwistedSatakePoly_eq_iff_multiset_eq.trans multiset_ofFn_eq_iff_exists_perm

/-- **Harris--Taylor Satake multiset rigidity over an integral domain**: when $q^{1/2} \neq 0$ in an
integral domain $R$, `htSatakePoly qHalf α = htSatakePoly qHalf β` holds if and only if $\alpha$ and
$\beta$ define the same multiset of Satake parameters. -/
theorem htSatakePoly_eq_iff_multiset_eq {n : ℕ} {qHalf : R} (hq : qHalf ≠ 0)
    {α β : Fin n → R} :
    htSatakePoly qHalf α = htSatakePoly qHalf β ↔
      (List.ofFn α : Multiset R) = (List.ofFn β : Multiset R) := by
  rw [htSatakePoly_eq_untwisted, htSatakePoly_eq_untwisted, untwistedSatakePoly_eq_iff_multiset_eq]
  have h_map : ∀ γ : Fin n → R,
      (List.ofFn (twistedSatakeRoots qHalf γ) : Multiset R) =
        (List.ofFn γ : Multiset R).map (fun x ↦ qHalf ^ (n - 1) * x) := by
    intro γ
    rw [← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.map_map]
    rfl
  rw [h_map α, h_map β]
  have h_inj : Function.Injective (fun x : R ↦ qHalf ^ (n - 1) * x) :=
    mul_right_injective₀ (pow_ne_zero (n - 1) hq)
  exact ⟨fun h ↦ Multiset.map_injective h_inj h, fun h ↦ congrArg _ h⟩

/-- **Harris--Taylor Satake $\mathfrak{S}_n$-orbit rigidity over an integral domain**: when
$q^{1/2} \neq 0$ in an integral domain $R$, `htSatakePoly qHalf α = htSatakePoly qHalf β` holds if
and only if $\beta = \alpha \circ \sigma$ for some Weyl permutation $\sigma \in \mathfrak{S}_n$. -/
theorem htSatakePoly_eq_iff_exists_perm {n : ℕ} {qHalf : R} (hq : qHalf ≠ 0)
    {α β : Fin n → R} :
    htSatakePoly qHalf α = htSatakePoly qHalf β ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ :=
  (htSatakePoly_eq_iff_multiset_eq hq).trans multiset_ofFn_eq_iff_exists_perm

theorem htSatakePoly_eq_iff_exists_perm_of_isUnit {n : ℕ} {qHalf : R} (hq : IsUnit qHalf)
    {α β : Fin n → R} :
    htSatakePoly qHalf α = htSatakePoly qHalf β ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ :=
  htSatakePoly_eq_iff_exists_perm hq.ne_zero

/-- Over any commutative ring $S$, equality of all normalized Hecke eigenvalues for $1 \le k \le n$
implies equality of Harris--Taylor Satake polynomials. -/
theorem htSatakePoly_eq_of_normHeckeEig_eq {S : Type*} [CommRing S] {n : ℕ} (qHalf : S)
    {α β : Fin n → S}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → normHeckeEig qHalf α k = normHeckeEig qHalf β k) :
    htSatakePoly qHalf α = htSatakePoly qHalf β := by
  rw [htSatakePoly_eq_sum_normHeckeEig, htSatakePoly_eq_sum_normHeckeEig]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases k with _ | m
  · simp [normHeckeEig_zero]
  · rw [h (m + 1) (Nat.succ_pos m) hle]

/-- **Normalized Hecke eigenvalue $\mathfrak{S}_n$-orbit rigidity over an integral domain**: when
$q^{1/2} \neq 0$ in an integral domain $R$, the $n$ normalized Hecke eigenvalues $\lambda_1, \dots,
\lambda_n$ uniquely determine the Satake parameter tuple up to $\mathfrak{S}_n$. -/
theorem normHeckeEig_eq_iff_exists_perm {n : ℕ} {qHalf : R} (hq : qHalf ≠ 0)
    {α β : Fin n → R} :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → normHeckeEig qHalf α k = normHeckeEig qHalf β k) ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact (htSatakePoly_eq_iff_exists_perm hq).mp (htSatakePoly_eq_of_normHeckeEig_eq qHalf h)
  · rintro ⟨σ, rfl⟩ k _ _
    exact (normHeckeEig_comp_perm qHalf α σ k).symm

/-- Multiset form of normalized Hecke eigenvalue rigidity over an integral domain. -/
theorem normHeckeEig_eq_iff_multiset_eq {n : ℕ} {qHalf : R} (hq : qHalf ≠ 0)
    {α β : Fin n → R} :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → normHeckeEig qHalf α k = normHeckeEig qHalf β k) ↔
      (List.ofFn α : Multiset R) = (List.ofFn β : Multiset R) :=
  (normHeckeEig_eq_iff_exists_perm hq).trans multiset_ofFn_eq_iff_exists_perm.symm

end OrbitRigidity

/-! ### Section 5: Concrete Witnesses Over $\mathbb{Q}$ and $\mathbb{C}$ and `ZMod 8` Sharpness -/

section WitnessesAndSharpness

/-- Rank-$2$ rational unramified Satake parameter witness $\alpha = (2, 5) \in \mathbb{Q}^2$. -/
def ratSatakeWitness2 : Fin 2 → ℚ := ![2, 5]

theorem ratSatakeWitness2_def : ratSatakeWitness2 = ![(2 : ℚ), 5] := rfl

@[simp] theorem ratSatakeWitness2_zero : ratSatakeWitness2 0 = 2 := rfl

@[simp] theorem ratSatakeWitness2_one : ratSatakeWitness2 1 = 5 := rfl

theorem isUnramifiedUnitTuple_ratSatakeWitness2 : IsUnramifiedUnitTuple ratSatakeWitness2 :=
  isUnramifiedUnitTuple_fin_two (isUnit_iff_ne_zero.mpr (by norm_num))
    (isUnit_iff_ne_zero.mpr (by norm_num))

theorem isRegularSatakeTuple_ratSatakeWitness2 :
    IsRegularSatakeTuple ratSatakeWitness2 := isRegularSatakeTuple_fin_two (by norm_num)

/-- Exact Harris--Taylor polynomial for `ratSatakeWitness2` at $q^{1/2} = 3$ ($q_v = 9$):
$(X - 6)(X - 15) = X^2 - 21 X + 90$, with $\lambda_1 = 21$ and $\lambda_2 = 10$ ($q_v \lambda_2 =
90$). -/
theorem htSatakePoly_ratSatakeWitness2 :
    htSatakePoly (3 : ℚ) ratSatakeWitness2 = X ^ 2 - C 21 * X + C 90 := by
  rw [htSatakePoly_fin_two, normHeckeEig_fin_two_one, normHeckeEig_fin_two_two,
    ratSatakeWitness2_zero, ratSatakeWitness2_one]
  norm_num

/-- Exact coefficients and Hecke eigenvalues for `ratSatakeWitness2` at $q^{1/2} = 3$. -/
theorem coeff_htSatakePoly_ratSatakeWitness2 : normHeckeEig (3 : ℚ) ratSatakeWitness2 1 = 21 ∧
      normHeckeEig (3 : ℚ) ratSatakeWitness2 2 = 10 ∧
      (htSatakePoly (3 : ℚ) ratSatakeWitness2).coeff 2 = 1 ∧
      (htSatakePoly (3 : ℚ) ratSatakeWitness2).coeff 1 = -21 ∧
      (htSatakePoly (3 : ℚ) ratSatakeWitness2).coeff 0 = 90 := by
  refine ⟨?_, ?_, coeff_htSatakePoly_self (3 : ℚ) ratSatakeWitness2, ?_, ?_⟩
  · rw [normHeckeEig_fin_two_one, ratSatakeWitness2_zero, ratSatakeWitness2_one]
    norm_num
  · rw [normHeckeEig_fin_two_two, ratSatakeWitness2_zero, ratSatakeWitness2_one]
    norm_num
  · simp [htSatakePoly_ratSatakeWitness2]
  · simp [htSatakePoly_ratSatakeWitness2]

/-- Rank-$3$ rational unramified Satake parameter witness $\alpha = (1, 2, 3) \in \mathbb{Q}^3$. -/
def ratSatakeWitness3 : Fin 3 → ℚ := ![1, 2, 3]

theorem ratSatakeWitness3_def : ratSatakeWitness3 = ![(1 : ℚ), 2, 3] := rfl

@[simp] theorem ratSatakeWitness3_zero : ratSatakeWitness3 0 = 1 := rfl

@[simp] theorem ratSatakeWitness3_one : ratSatakeWitness3 1 = 2 := rfl

@[simp] theorem ratSatakeWitness3_two : ratSatakeWitness3 2 = 3 := rfl

theorem isUnramifiedUnitTuple_ratSatakeWitness3 : IsUnramifiedUnitTuple ratSatakeWitness3 :=
  isUnramifiedUnitTuple_fin_three (isUnit_iff_ne_zero.mpr (by norm_num))
    (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num))

theorem isRegularSatakeTuple_ratSatakeWitness3 : IsRegularSatakeTuple ratSatakeWitness3 :=
  isRegularSatakeTuple_fin_three (by norm_num) (by norm_num) (by norm_num)

/-- Exact Harris--Taylor polynomial for `ratSatakeWitness3` at $q^{1/2} = 2$ ($q_v = 4$,
$q_v^3 = 64$): $(X - 4)(X - 8)(X - 12) = X^3 - 24 X^2 + 176 X - 384$, matching $\lambda_1 = 24$,
$\lambda_2 = 44$ ($q_v \lambda_2 = 176$), and $\lambda_3 = 6$ ($q_v^3 \lambda_3 = 384$). -/
theorem htSatakePoly_ratSatakeWitness3 : htSatakePoly (2 : ℚ) ratSatakeWitness3 =
      X ^ 3 - C 24 * X ^ 2 + C 176 * X - C 384 := by
  rw [htSatakePoly_fin_three, normHeckeEig_fin_three_one, normHeckeEig_fin_three_two,
    normHeckeEig_fin_three_three, ratSatakeWitness3_zero, ratSatakeWitness3_one,
    ratSatakeWitness3_two]
  norm_num

/-- Exact Hecke eigenvalues and polynomial coefficients for `ratSatakeWitness3` at $q^{1/2} = 2$. -/
theorem coeff_htSatakePoly_ratSatakeWitness3 : normHeckeEig (2 : ℚ) ratSatakeWitness3 1 = 24 ∧
      normHeckeEig (2 : ℚ) ratSatakeWitness3 2 = 44 ∧
      normHeckeEig (2 : ℚ) ratSatakeWitness3 3 = 6 ∧
      (htSatakePoly (2 : ℚ) ratSatakeWitness3).coeff 2 = -24 ∧
      (htSatakePoly (2 : ℚ) ratSatakeWitness3).coeff 1 = 176 ∧
      (htSatakePoly (2 : ℚ) ratSatakeWitness3).coeff 0 = -384 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normHeckeEig_fin_three_one, ratSatakeWitness3_zero, ratSatakeWitness3_one,
      ratSatakeWitness3_two]
    norm_num
  · rw [normHeckeEig_fin_three_two, ratSatakeWitness3_zero, ratSatakeWitness3_one,
      ratSatakeWitness3_two]
    norm_num
  · rw [normHeckeEig_fin_three_three, ratSatakeWitness3_zero, ratSatakeWitness3_one,
      ratSatakeWitness3_two]
    norm_num
  · simp [htSatakePoly_ratSatakeWitness3]
  · simp [htSatakePoly_ratSatakeWitness3]
  · simp [htSatakePoly_ratSatakeWitness3]

private lemma complex_ne_of_im_ne {z w : ℂ} (h : z.im ≠ w.im) : z ≠ w :=
  fun hzw ↦ h (congrArg Complex.im hzw)

/-- Rank-$2$ complex unit-circle (tempered) Satake parameter witness
$\alpha = (i, -i) \in (\mathbb{C}^\times)^2$. -/
def complexSatakeWitness2 : Fin 2 → ℂ := ![Complex.I, -Complex.I]

theorem complexSatakeWitness2_def : complexSatakeWitness2 = ![Complex.I, -Complex.I] := rfl

@[simp] theorem complexSatakeWitness2_zero : complexSatakeWitness2 0 = Complex.I := rfl

@[simp] theorem complexSatakeWitness2_one : complexSatakeWitness2 1 = -Complex.I := rfl

theorem isUnramifiedUnitTuple_complexSatakeWitness2 : IsUnramifiedUnitTuple complexSatakeWitness2 :=
  isUnramifiedUnitTuple_fin_two (isUnit_iff_ne_zero.mpr Complex.I_ne_zero)
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr Complex.I_ne_zero))

theorem isRegularSatakeTuple_complexSatakeWitness2 : IsRegularSatakeTuple complexSatakeWitness2 :=
  isRegularSatakeTuple_fin_two (complex_ne_of_im_ne (by norm_num))

/-- Exact Harris--Taylor polynomial for `complexSatakeWitness2` at $q^{1/2} = 3$ ($q_v = 9$):
$(X - 3i)(X + 3i) = X^2 + 9$, with $\lambda_1 = 0$ and $\lambda_2 = 1$. -/
theorem htSatakePoly_complexSatakeWitness2 :
    htSatakePoly (3 : ℂ) complexSatakeWitness2 = X ^ 2 + C 9 := by
  have h1 : normHeckeEig (3 : ℂ) complexSatakeWitness2 1 = 0 := by
    rw [normHeckeEig_fin_two_one]
    simp
  have h2 : normHeckeEig (3 : ℂ) complexSatakeWitness2 2 = 1 := by
    rw [normHeckeEig_fin_two_two, complexSatakeWitness2_zero, complexSatakeWitness2_one]
    simp [mul_neg, Complex.I_mul_I]
  rw [htSatakePoly_fin_two, h1, h2]
  simp only [C_0, zero_mul, sub_zero, mul_one]
  norm_num

/-- Exact coefficients for `complexSatakeWitness2` at $q^{1/2} = 3$. -/
theorem coeff_htSatakePoly_complexSatakeWitness2 :
    normHeckeEig (3 : ℂ) complexSatakeWitness2 1 = 0 ∧
      normHeckeEig (3 : ℂ) complexSatakeWitness2 2 = 1 ∧
      (htSatakePoly (3 : ℂ) complexSatakeWitness2).coeff 2 = 1 ∧
      (htSatakePoly (3 : ℂ) complexSatakeWitness2).coeff 1 = 0 ∧
      (htSatakePoly (3 : ℂ) complexSatakeWitness2).coeff 0 = 9 := by
  refine ⟨?_, ?_, coeff_htSatakePoly_self (3 : ℂ) complexSatakeWitness2, ?_, ?_⟩
  · rw [normHeckeEig_fin_two_one]
    simp
  · rw [normHeckeEig_fin_two_two, complexSatakeWitness2_zero, complexSatakeWitness2_one]
    simp [mul_neg, Complex.I_mul_I]
  · simp [htSatakePoly_complexSatakeWitness2]
  · simp [htSatakePoly_complexSatakeWitness2]

/-- Rank-$3$ complex unit-circle (tempered) Satake parameter witness
$\alpha = (1, i, -i) \in (\mathbb{C}^\times)^3$. -/
def complexSatakeWitness3 : Fin 3 → ℂ := ![1, Complex.I, -Complex.I]

theorem complexSatakeWitness3_def : complexSatakeWitness3 = ![(1 : ℂ), Complex.I, -Complex.I] := rfl

@[simp] theorem complexSatakeWitness3_zero : complexSatakeWitness3 0 = 1 := rfl

@[simp] theorem complexSatakeWitness3_one : complexSatakeWitness3 1 = Complex.I := rfl

@[simp] theorem complexSatakeWitness3_two : complexSatakeWitness3 2 = -Complex.I := rfl

theorem isUnramifiedUnitTuple_complexSatakeWitness3 : IsUnramifiedUnitTuple complexSatakeWitness3 :=
  isUnramifiedUnitTuple_fin_three isUnit_one (isUnit_iff_ne_zero.mpr Complex.I_ne_zero)
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr Complex.I_ne_zero))

theorem isRegularSatakeTuple_complexSatakeWitness3 : IsRegularSatakeTuple complexSatakeWitness3 :=
  isRegularSatakeTuple_fin_three (complex_ne_of_im_ne (by norm_num))
    (complex_ne_of_im_ne (by norm_num)) (complex_ne_of_im_ne (by norm_num))

private lemma normHeckeEig_complexSatakeWitness3_vals :
    normHeckeEig (2 : ℂ) complexSatakeWitness3 1 = 4 ∧
      normHeckeEig (2 : ℂ) complexSatakeWitness3 2 = 4 ∧
      normHeckeEig (2 : ℂ) complexSatakeWitness3 3 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [normHeckeEig_fin_three_one, complexSatakeWitness3_zero, complexSatakeWitness3_one,
      complexSatakeWitness3_two]
    norm_num
  · rw [normHeckeEig_fin_three_two, complexSatakeWitness3_zero, complexSatakeWitness3_one,
      complexSatakeWitness3_two]
    have hII : Complex.I * -Complex.I = 1 := by simp [mul_neg, Complex.I_mul_I]
    linear_combination 4 * hII
  · rw [normHeckeEig_fin_three_three, complexSatakeWitness3_zero, complexSatakeWitness3_one,
      complexSatakeWitness3_two]
    simp [mul_neg, Complex.I_mul_I]

/-- Exact Harris--Taylor polynomial for `complexSatakeWitness3` at $q^{1/2} = 2$ ($q_v = 4$,
$q_v^3 = 64$): $(X - 4)(X - 4i)(X + 4i) = X^3 - 4 X^2 + 16 X - 64$, with $\lambda_1 = 4$,
$\lambda_2 = 4$, and $\lambda_3 = 1$. -/
theorem htSatakePoly_complexSatakeWitness3 : htSatakePoly (2 : ℂ) complexSatakeWitness3 =
      X ^ 3 - C 4 * X ^ 2 + C 16 * X - C 64 := by
  obtain ⟨h1, h2, h3⟩ := normHeckeEig_complexSatakeWitness3_vals
  rw [htSatakePoly_fin_three, h1, h2, h3]
  norm_num

/-- Exact Hecke eigenvalues and polynomial coefficients for `complexSatakeWitness3`
at $q^{1/2} = 2$. -/
theorem coeff_htSatakePoly_complexSatakeWitness3 :
    normHeckeEig (2 : ℂ) complexSatakeWitness3 1 = 4 ∧
      normHeckeEig (2 : ℂ) complexSatakeWitness3 2 = 4 ∧
      normHeckeEig (2 : ℂ) complexSatakeWitness3 3 = 1 ∧
      (htSatakePoly (2 : ℂ) complexSatakeWitness3).coeff 2 = -4 ∧
      (htSatakePoly (2 : ℂ) complexSatakeWitness3).coeff 1 = 16 ∧
      (htSatakePoly (2 : ℂ) complexSatakeWitness3).coeff 0 = -64 := by
  obtain ⟨h1, h2, h3⟩ := normHeckeEig_complexSatakeWitness3_vals
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · simp [htSatakePoly_complexSatakeWitness3]
  · simp [htSatakePoly_complexSatakeWitness3]
  · simp [htSatakePoly_complexSatakeWitness3]

/-- First unit Satake parameter pair $\alpha = (1, 3)$ over the non-domain $\mathrm{ZMod}\,8$. -/
def zmod8Alpha : Fin 2 → ZMod 8 := ![1, 3]

theorem zmod8Alpha_def : zmod8Alpha = ![(1 : ZMod 8), 3] := rfl

@[simp] theorem zmod8Alpha_zero : zmod8Alpha 0 = 1 := rfl

@[simp] theorem zmod8Alpha_one : zmod8Alpha 1 = 3 := rfl

/-- Second unit Satake parameter pair $\beta = (5, 7)$ over the non-domain $\mathrm{ZMod}\,8$. -/
def zmod8Beta : Fin 2 → ZMod 8 := ![5, 7]

theorem zmod8Beta_def : zmod8Beta = ![(5 : ZMod 8), 7] := rfl

@[simp] theorem zmod8Beta_zero : zmod8Beta 0 = 5 := rfl

@[simp] theorem zmod8Beta_one : zmod8Beta 1 = 7 := rfl

theorem isUnramifiedUnitTuple_zmod8Alpha : IsUnramifiedUnitTuple zmod8Alpha :=
  isUnramifiedUnitTuple_fin_two isUnit_one ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

theorem isUnramifiedUnitTuple_zmod8Beta : IsUnramifiedUnitTuple zmod8Beta :=
  isUnramifiedUnitTuple_fin_two ⟨⟨5, 5, by decide, by decide⟩, rfl⟩
    ⟨⟨7, 7, by decide, by decide⟩, rfl⟩

theorem isRegularSatakeTuple_zmod8Alpha :
    IsRegularSatakeTuple zmod8Alpha := isRegularSatakeTuple_fin_two (by decide)

theorem isRegularSatakeTuple_zmod8Beta :
    IsRegularSatakeTuple zmod8Beta := isRegularSatakeTuple_fin_two (by decide)

/-- Over $\mathrm{ZMod}\,8$ with unit half-modulus $q^{1/2} = 1$, every normalized Hecke eigenvalue
of `zmod8Alpha` equals that of `zmod8Beta` ($1 + 3 \equiv 4 \equiv 5 + 7$ and $1 \cdot 3 \equiv 3
\equiv 5 \cdot 7 \pmod{8}$). -/
theorem normHeckeEig_zmod8_eq (k : ℕ) :
    normHeckeEig (1 : ZMod 8) zmod8Alpha k = normHeckeEig (1 : ZMod 8) zmod8Beta k := by
  rcases k with _ | _ | _ | m
  · simp
  · rw [normHeckeEig_fin_two_one, normHeckeEig_fin_two_one, zmod8Alpha_zero, zmod8Alpha_one,
      zmod8Beta_zero, zmod8Beta_one]
    decide
  · rw [normHeckeEig_fin_two_two, normHeckeEig_fin_two_two, zmod8Alpha_zero, zmod8Alpha_one,
      zmod8Beta_zero, zmod8Beta_one]
    decide
  · have hgt : 2 < m + 3 := by omega
    rw [normHeckeEig_of_gt hgt, normHeckeEig_of_gt hgt]

/-- Over $\mathrm{ZMod}\,8$ at $q^{1/2} = 1$, `zmod8Alpha = ![1, 3]` and `zmod8Beta = ![5, 7]` yield
the exact same Satake polynomial $(X - 1)(X - 3) = X^2 - 4X + 3 = (X - 5)(X - 7)$. -/
theorem htSatakePoly_zmod8_eq :
    htSatakePoly (1 : ZMod 8) zmod8Alpha = htSatakePoly (1 : ZMod 8) zmod8Beta :=
  htSatakePoly_eq_of_normHeckeEig_eq 1 fun k _ _ ↦ normHeckeEig_zmod8_eq k

/-- Explicit quadratic expansion $X^2 - 4X + 3$ of `htSatakePoly 1 zmod8Alpha` in
$(\mathrm{ZMod}\,8)[X]$. -/
theorem htSatakePoly_zmod8Alpha_explicit :
    htSatakePoly (1 : ZMod 8) zmod8Alpha = X ^ 2 - C 4 * X + C 3 := by
  rw [htSatakePoly_fin_two, normHeckeEig_fin_two_one, normHeckeEig_fin_two_two,
    zmod8Alpha_zero, zmod8Alpha_one]
  have h14 : (1 : ZMod 8) * (1 + 3) = 4 := by decide
  have h13 : (1 : ZMod 8) ^ 2 * (1 * 3) = 3 := by decide
  rw [h14, h13]

/-- Despite having identical Harris--Taylor Satake polynomials and Hecke eigenvalues, `zmod8Alpha`
and `zmod8Beta` define distinct multisets in `Multiset (ZMod 8)`. -/
theorem zmod8_multiset_ne :
    (List.ofFn zmod8Alpha : Multiset (ZMod 8)) ≠ (List.ofFn zmod8Beta : Multiset (ZMod 8)) := by
  intro h
  have h_mem : (1 : ZMod 8) ∈ (List.ofFn zmod8Alpha : Multiset (ZMod 8)) := by
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨0, rfl⟩
  rw [h, Multiset.mem_coe, List.mem_ofFn] at h_mem
  rcases h_mem with ⟨i, hi⟩
  fin_cases i
  · exact (by decide : (5 : ZMod 8) ≠ 1) hi
  · exact (by decide : (7 : ZMod 8) ≠ 1) hi

/-- `zmod8Beta` does not lie in the $\mathfrak{S}_2$-orbit of `zmod8Alpha`. -/
theorem zmod8_not_exists_perm : ¬ ∃ σ : Equiv.Perm (Fin 2), zmod8Beta = zmod8Alpha ∘ σ := by
  rw [← multiset_ofFn_eq_iff_exists_perm]
  exact zmod8_multiset_ne

/-- **Strict sharpness of `[IsDomain R]` for Satake parameter orbit rigidity**: over the commutative
ring $R = \mathrm{ZMod}\,8$, even with unit half-modulus $q^{1/2} = 1 \in (\mathrm{ZMod}\,8)^\times$
and regular unit Satake tuples $\alpha = ![1, 3]$ and $\beta = ![5, 7]$ in
$((\mathrm{ZMod}\,8)^\times)^2$, equality of Harris--Taylor Satake polynomials fails to force
multiset or $\mathfrak{S}_2$-orbit equality. -/
theorem zmod8_domain_hypothesis_sharp : IsUnit (1 : ZMod 8) ∧
      IsUnramifiedUnitTuple zmod8Alpha ∧
      IsUnramifiedUnitTuple zmod8Beta ∧
      htSatakePoly (1 : ZMod 8) zmod8Alpha = htSatakePoly (1 : ZMod 8) zmod8Beta ∧
      (List.ofFn zmod8Alpha : Multiset (ZMod 8)) ≠ (List.ofFn zmod8Beta : Multiset (ZMod 8)) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), zmod8Beta = zmod8Alpha ∘ σ :=
  ⟨isUnit_one,
    isUnramifiedUnitTuple_zmod8Alpha,
    isUnramifiedUnitTuple_zmod8Beta,
    htSatakePoly_zmod8_eq,
    zmod8_multiset_ne,
    zmod8_not_exists_perm⟩

end WitnessesAndSharpness

end ShimuraVarieties.SatakePolynomial
