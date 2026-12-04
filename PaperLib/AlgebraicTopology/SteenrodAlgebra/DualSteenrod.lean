module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.ZMod.Basic

/-!
# Downward Dual Steenrod Homology Operations and Nishida Diagonal Relations

This module formalizes downward-acting dual Steenrod homology operations $P_j = \mathcal{P}_*^j$ on
modules over a commutative semiring $R$, the `Prop`-valued mixin class
`AlgebraicTopology.IsDualSteenrodModule` requiring degree-$0$ normalization $P_0 = \mathrm{id}$ and
local finiteness (unstability), the Steenrod annihilation predicate
(`AlgebraicTopology.IsSteenrodAnnihilated`) and its closure under linear combinations and Cartan
products, concrete canonical realizations on both the divided-polynomial module $\mathbb{N} \to_0 R$
(modeling $H_{2*}(\mathbb{CP}^\infty; R)$ and $H_*(B\Sigma_2; R)$) and the polynomial algebra
$R[X]$, trivial and zero operator models, truncation-free mod-$2$ generalized integer binomial
coefficient representatives $\binom{s-r}{k} \bmod 2$ (`AlgebraicTopology.modTwoGenChoose`), Nishida
binomial coefficients (`AlgebraicTopology.nishidaCoeff`), guarded $\mathbb{N}$-indexed Nishida
summands (`AlgebraicTopology.nishidaSummand`), the $R$-linear Nishida–Steenrod–Epstein diagonal
homomorphism $M \otimes_R (\mathbb{N} \to_0 R) \to N$
(`AlgebraicTopology.nishidaDiagonalMapFinsupp`), and the collapse of both the Nishida diagonal and
the guarded Nishida sum on Steenrod-annihilated classes.

## Main declarations

- `AlgebraicTopology.DualSteenrodOps`, `AlgebraicTopology.IsDualSteenrodModule`: $R$-linear
  downward dual Steenrod operations $P_j : M \to M$ and `Prop`-valued mixin class requiring
  $P_0 = \mathrm{id}$ and local finiteness.
- `AlgebraicTopology.IsSteenrodAnnihilated`: predicate stating that $P_j x = 0$ for all $j > 0$,
  together with closure under linear operations and Cartan products.
- `AlgebraicTopology.finsuppSteenrodP`, `AlgebraicTopology.instDualSteenrodOpsFinsupp`,
  `AlgebraicTopology.instIsDualSteenrodModuleFinsupp`: canonical divided-polynomial dual Steenrod
  operations $P_j(\beta_n) = \binom{n-j}{j} \beta_{n-j}$ on $\mathbb{N} \to_0 R$.
- `AlgebraicTopology.polySteenrodP`, `AlgebraicTopology.instDualSteenrodOpsPolynomial`,
  `AlgebraicTopology.instIsDualSteenrodModulePolynomial`, `AlgebraicTopology.finsuppToPoly`:
  polynomial dual Steenrod operations on $R[X]$ compatible with the divided-polynomial projection
  $\beta_n \mapsto X^n$.
- `AlgebraicTopology.trivialDualSteenrodOps`, `AlgebraicTopology.isDualSteenrodModule_trivial`,
  `AlgebraicTopology.zeroDualSteenrodOps`, `AlgebraicTopology.not_isDualSteenrodModule_zero`:
  trivial and zero dual Steenrod operations on any $R$-module $M$.
- `AlgebraicTopology.modTwoGenChoose`, `AlgebraicTopology.natCast_modTwoGenChoose_succ_left`:
  truncation-free mod-$2$ generalized binomial coefficient representative for $\binom{s-r}{k}$ and
  its Pascal recurrence over $\mathbb{Z}/2\mathbb{Z}$ across positive, zero, and negative upper
  indices.
- `AlgebraicTopology.nishidaCoeff`, `AlgebraicTopology.nishidaCoeff_five_four_two`: Nishida
  binomial coefficients $\binom{s-r}{r-2i} \bmod 2$ and negative-codimension non-truncation witness.
- `AlgebraicTopology.nishidaSummand`, `AlgebraicTopology.nishidaDiagonalMapFinsupp`,
  `AlgebraicTopology.nishidaDiagonalMapFinsupp_tmul_single_of_isSteenrodAnnihilated`,
  `AlgebraicTopology.sum_nishidaCoeff_of_isSteenrodAnnihilated`,
  `AlgebraicTopology.sum_nishidaCoeff_of_isSteenrodAnnihilated_of_le`,
  `AlgebraicTopology.sum_nishidaCoeff_of_isSteenrodAnnihilated_of_lt`: guarded $\mathbb{N}$-indexed
  Nishida summands, the $R$-linear Nishida–Steenrod–Epstein diagonal map
  $M \otimes_R (\mathbb{N} \to_0 R) \to N$, and their collapse on Steenrod-annihilated classes.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Part 1: Downward Dual Steenrod Operations and Annihilated Classes -/

section DualSteenrodOps

/-- A module $M$ over a commutative semiring $R$ equipped with a family of $R$-linear downward dual
Steenrod homology operations $P_j : M \to M$ ($j \in \mathbb{N}$, dual to $\mathrm{Sq}^j$ at
$p = 2$). -/
class DualSteenrodOps (R : Type*) (M : Type*)
    [CommSemiring R] [AddCommMonoid M] [Module R M] where
  /-- The $j$-th $R$-linear downward dual Steenrod operation $P_j : M \to M$. -/
  steenrodP (j : ℕ) : M →ₗ[R] M

export DualSteenrodOps (steenrodP)

/-- Mixin typeclass asserting that `AlgebraicTopology.DualSteenrodOps` satisfies degree-$0$
normalization $P_0 = \mathrm{id}_M$ and local finiteness (unstability): for every $x \in M$, there
exists $N \in \mathbb{N}$ such that $P_j x = 0$ for all $j \ge N$. -/
class IsDualSteenrodModule (R : Type*) (M : Type*)
    [CommSemiring R] [AddCommMonoid M] [Module R M] [DualSteenrodOps R M] : Prop where
  /-- Degree-$0$ normalization $P_0 = \mathrm{id}_M$. -/
  steenrodP_zero : steenrodP (R := R) (M := M) 0 = LinearMap.id
  /-- Local finiteness (unstability): for each $x \in M$, $P_j x = 0$ for all sufficiently large
  $j$. -/
  exists_steenrodP_eq_zero : ∀ x : M, ∃ N : ℕ, ∀ j ≥ N, steenrodP (R := R) j x = 0

variable {R : Type*} {M : Type*}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [DualSteenrodOps R M]

/-- Characterization of `AlgebraicTopology.IsDualSteenrodModule` as the conjunction of degree-$0$
normalization $P_0 = \mathrm{id}_M$ and local finiteness. -/
@[grind =]
theorem isDualSteenrodModule_iff :
    IsDualSteenrodModule R M ↔
      steenrodP (R := R) (M := M) 0 = LinearMap.id ∧
        ∀ x : M, ∃ N : ℕ, ∀ j ≥ N, steenrodP (R := R) j x = 0 :=
  ⟨fun ⟨h0, hN⟩ ↦ ⟨h0, hN⟩, fun ⟨h0, hN⟩ ↦ ⟨h0, hN⟩⟩

/-- Evaluating `AlgebraicTopology.steenrodP` at $0$ on $x \in M$ returns $x$ in any
`AlgebraicTopology.IsDualSteenrodModule`. -/
@[simp, grind =]
theorem steenrodP_zero_apply [IsDualSteenrodModule R M] (x : M) :
    steenrodP (R := R) 0 x = x := by
  rw [IsDualSteenrodModule.steenrodP_zero (R := R) (M := M), LinearMap.id_apply]

/-- Let $M$ be a dual Steenrod $R$-module and let $N$ be an additive commutative monoid. For every
$x \in M$ and every family of additive monoid homomorphisms $Q_j : M \to N$ ($j \in \mathbb{N}$),
the support of $j \mapsto Q_j(P_j x)$ is finite. -/
theorem finite_support_apply_steenrodP [IsDualSteenrodModule R M] {N : Type*} [AddCommMonoid N]
    (Q : ℕ → M →+ N) (x : M) :
    (Function.support fun j : ℕ ↦ Q j (steenrodP (R := R) j x)).Finite := by
  obtain ⟨B, hB⟩ := IsDualSteenrodModule.exists_steenrodP_eq_zero (R := R) x
  refine (Set.finite_lt_nat B).subset fun j hj ↦
    Set.mem_ofPred.mpr <| lt_of_not_ge fun hle ↦ hj ?_
  dsimp only
  rw [hB j hle, map_zero]

/-- Predicate stating that all positive-degree dual Steenrod operations vanish on $x \in M$:
$P_j x = 0$ for all $j > 0$. -/
def IsSteenrodAnnihilated (x : M) : Prop :=
  ∀ j : ℕ, 0 < j → steenrodP (R := R) j x = 0

/-- Unfolding characterization of `AlgebraicTopology.IsSteenrodAnnihilated`. -/
@[grind =]
theorem isSteenrodAnnihilated_iff (x : M) :
    IsSteenrodAnnihilated (R := R) x ↔ ∀ j : ℕ, 0 < j → steenrodP (R := R) j x = 0 :=
  Iff.rfl

/-- If $x \in M$ is Steenrod-annihilated in a dual Steenrod module, then $P_j x$ equals $x$ when
$j = 0$ and $0$ otherwise. -/
theorem steenrodP_of_isSteenrodAnnihilated [IsDualSteenrodModule R M] {x : M}
    (hx : IsSteenrodAnnihilated (R := R) x) (j : ℕ) :
    steenrodP (R := R) j x = if j = 0 then x else 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · exact steenrodP_zero_apply (R := R) x
  · simp [hj, hx j (Nat.pos_of_ne_zero hj)]

/-- Zero is Steenrod-annihilated. -/
theorem IsSteenrodAnnihilated.zero :
    IsSteenrodAnnihilated (R := R) (0 : M) := by
  intro j _
  exact map_zero _

/-- Steenrod-annihilated elements are closed under addition. -/
theorem IsSteenrodAnnihilated.add {x y : M}
    (hx : IsSteenrodAnnihilated (R := R) x) (hy : IsSteenrodAnnihilated (R := R) y) :
    IsSteenrodAnnihilated (R := R) (x + y) := by
  intro j hj
  rw [map_add, hx j hj, hy j hj, add_zero]

/-- Steenrod-annihilated elements are closed under scalar multiplication. -/
theorem IsSteenrodAnnihilated.smul (r : R) {x : M}
    (hx : IsSteenrodAnnihilated (R := R) x) :
    IsSteenrodAnnihilated (R := R) (r • x) := by
  intro j hj
  rw [map_smul, hx j hj, smul_zero]

/-- Steenrod-annihilated elements are closed under finite sums. -/
theorem IsSteenrodAnnihilated.sum {ι : Type*} (s : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ s, IsSteenrodAnnihilated (R := R) (f i)) :
    IsSteenrodAnnihilated (R := R) (∑ i ∈ s, f i) := by
  intro j hj
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi j hj

/-- If the dual Steenrod operations $P_k$ satisfy the Cartan formula
$P_k(x \circ y) = \sum_{i+j=k} P_i(x) \circ P_j(y)$ with respect to an $R$-bilinear product
$\circ : M \times M \to M$, then `AlgebraicTopology.IsSteenrodAnnihilated` is preserved by
$\circ$. -/
theorem IsSteenrodAnnihilated.cMul
    (cMul : M →ₗ[R] M →ₗ[R] M)
    (hCartan : ∀ (k : ℕ) (x y : M),
      steenrodP (R := R) k (cMul x y) =
        ∑ ij ∈ Finset.antidiagonal k,
          cMul (steenrodP (R := R) ij.1 x) (steenrodP (R := R) ij.2 y))
    {x y : M} (hx : IsSteenrodAnnihilated (R := R) x)
    (hy : IsSteenrodAnnihilated (R := R) y) :
    IsSteenrodAnnihilated (R := R) (cMul x y) := by
  intro k hk
  rw [hCartan k x y]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hij
  rcases eq_or_ne ij.1 0 with hij1 | hij1
  · have hij2 : 0 < ij.2 := by omega
    rw [hy ij.2 hij2, map_zero]
  · rw [hx ij.1 (Nat.pos_of_ne_zero hij1), map_zero, LinearMap.zero_apply]

/-- Iterated products of a Steenrod-annihilated element $b$ with a Steenrod-annihilated base
element $x$ remain Steenrod-annihilated under any $R$-bilinear product $\circ : M \times M \to M$
satisfying the Cartan formula. -/
theorem IsSteenrodAnnihilated.cMul_iterate
    (cMul : M →ₗ[R] M →ₗ[R] M)
    (hCartan : ∀ (k : ℕ) (x y : M),
      steenrodP (R := R) k (cMul x y) =
        ∑ ij ∈ Finset.antidiagonal k,
          cMul (steenrodP (R := R) ij.1 x) (steenrodP (R := R) ij.2 y))
    {x b : M} (hx : IsSteenrodAnnihilated (R := R) x) (hb : IsSteenrodAnnihilated (R := R) b)
    (n : ℕ) :
    IsSteenrodAnnihilated (R := R) ((cMul b)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hb.cMul cMul hCartan ih

end DualSteenrodOps

section DualSteenrodGroupClosure

variable {R : Type*} {M : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [DualSteenrodOps R M]

/-- Steenrod-annihilated elements in an $R$-module over a commutative ring are closed under
negation. -/
theorem IsSteenrodAnnihilated.neg {x : M}
    (hx : IsSteenrodAnnihilated (R := R) x) :
    IsSteenrodAnnihilated (R := R) (-x) := by
  intro j hj
  rw [map_neg, hx j hj, neg_zero]

/-- Steenrod-annihilated elements in an $R$-module over a commutative ring are closed under
subtraction. -/
theorem IsSteenrodAnnihilated.sub {x y : M}
    (hx : IsSteenrodAnnihilated (R := R) x) (hy : IsSteenrodAnnihilated (R := R) y) :
    IsSteenrodAnnihilated (R := R) (x - y) := by
  intro j hj
  rw [map_sub, hx j hj, hy j hj, sub_zero]

end DualSteenrodGroupClosure

/-! ### Part 2: Divided-Polynomial, Polynomial, Trivial, and Zero Realizations -/

section FinsuppAndPolynomialModels

variable (R : Type*) [CommSemiring R]

/-- The $R$-linear downward dual Steenrod operation
$P_j : (\mathbb{N} \to_0 R) \to (\mathbb{N} \to_0 R)$ on the free finitely supported $R$-module on
$\mathbb{N}$ (modeling $H_{2*}(\mathbb{CP}^\infty; R)$ or $H_*(B\Sigma_2; R)$) sending the basis
element $\beta_n$ at index $n$ to $\binom{n-j}{j} \beta_{n-j}$ when $j \le n$ and $0$ otherwise. -/
noncomputable def finsuppSteenrodP (j : ℕ) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.lsum R fun n ↦
    LinearMap.toSpanSingleton R (ℕ →₀ R)
      (if j ≤ n then ((n - j).choose j : R) • Finsupp.single (n - j) (1 : R) else 0)

/-- Definitional unfolding of `AlgebraicTopology.finsuppSteenrodP`. -/
theorem finsuppSteenrodP_def (j : ℕ) :
    finsuppSteenrodP R j =
      Finsupp.lsum R fun n ↦
        LinearMap.toSpanSingleton R (ℕ →₀ R)
          (if j ≤ n then ((n - j).choose j : R) • Finsupp.single (n - j) (1 : R) else 0) :=
  rfl

/-- Evaluation of `AlgebraicTopology.finsuppSteenrodP` on a scalar multiple $r \beta_n$ of the
standard basis element at index $n$. -/
@[simp, grind =]
theorem finsuppSteenrodP_single (j n : ℕ) (r : R) :
    finsuppSteenrodP R j (Finsupp.single n r) =
      r • (if j ≤ n then ((n - j).choose j : R) • Finsupp.single (n - j) (1 : R) else 0) := by
  simp [finsuppSteenrodP]

/-- Evaluation of `AlgebraicTopology.finsuppSteenrodP` on the standard basis element $\beta_n$ at
index $n$. -/
@[grind =]
theorem finsuppSteenrodP_single_one (j n : ℕ) :
    finsuppSteenrodP R j (Finsupp.single n (1 : R)) =
      if j ≤ n then ((n - j).choose j : R) • Finsupp.single (n - j) (1 : R) else 0 := by
  simp [finsuppSteenrodP]

/-- Canonical instance of `AlgebraicTopology.DualSteenrodOps` on $\mathbb{N} \to_0 R$. -/
noncomputable scoped instance instDualSteenrodOpsFinsupp : DualSteenrodOps R (ℕ →₀ R) where
  steenrodP := finsuppSteenrodP R

/-- Evaluation of `AlgebraicTopology.steenrodP` at index $j$ on `Finsupp.single n r` in
$\mathbb{N} \to_0 R$. -/
@[simp, grind =]
theorem steenrodP_finsupp_single (j n : ℕ) (r : R) :
    steenrodP (R := R) j (Finsupp.single n r) =
      r • (if j ≤ n then ((n - j).choose j : R) • Finsupp.single (n - j) (1 : R) else 0) :=
  finsuppSteenrodP_single R j n r

/-- Evaluation of `AlgebraicTopology.steenrodP` at index $j$ on `Finsupp.single n 1` in
$\mathbb{N} \to_0 R$. -/
@[grind =]
theorem steenrodP_finsupp_single_one (j n : ℕ) :
    steenrodP (R := R) j (Finsupp.single n (1 : R)) =
      if j ≤ n then ((n - j).choose j : R) • Finsupp.single (n - j) (1 : R) else 0 :=
  finsuppSteenrodP_single_one R j n

/-- The canonical divided-polynomial dual Steenrod action on $\mathbb{N} \to_0 R$ forms an
`AlgebraicTopology.IsDualSteenrodModule`. -/
scoped instance instIsDualSteenrodModuleFinsupp : IsDualSteenrodModule R (ℕ →₀ R) where
  steenrodP_zero := by ext n; simp
  exists_steenrodP_eq_zero x := ⟨x.support.sup id + 1, fun j hj ↦ by
    dsimp only [steenrodP, finsuppSteenrodP]
    rw [Finsupp.lsum_apply, Finsupp.sum, Finset.sum_eq_zero]
    intro n hn
    have hle : n ≤ x.support.sup id := Finset.le_sup (f := id) hn
    simp [show ¬ j ≤ n by omega]⟩

/-- Non-vacuity witness for `AlgebraicTopology.IsSteenrodAnnihilated`: the degree-$1$ basis element
$\beta_1 \in (\mathbb{N} \to_0 R)$ is Steenrod-annihilated because $\binom{1-j}{j} = 0$ for all
$j > 0$. -/
theorem isSteenrodAnnihilated_finsupp_single_one :
    IsSteenrodAnnihilated (R := R) (Finsupp.single 1 (1 : R)) := by
  intro j hj
  rw [steenrodP_finsupp_single_one]
  rcases eq_or_ne j 1 with rfl | hj1
  · simp
  · have hnot : ¬ j ≤ 1 := by omega
    simp [hnot]

/-- The $R$-linear downward dual Steenrod operation $P_j : R[X] \to R[X]$ on the univariate
polynomial algebra $R[X]$, sending $X^n \mapsto \binom{n-j}{j} X^{n-j}$ when $j \le n$ and $0$
otherwise. -/
noncomputable def polySteenrodP (j : ℕ) : Polynomial R →ₗ[R] Polynomial R :=
  Polynomial.lsum fun n ↦
    LinearMap.toSpanSingleton R (Polynomial R)
      (if j ≤ n then Polynomial.monomial (n - j) ((n - j).choose j : R) else 0)

/-- Definitional unfolding of `AlgebraicTopology.polySteenrodP`. -/
theorem polySteenrodP_def (j : ℕ) :
    polySteenrodP R j =
      Polynomial.lsum fun n ↦
        LinearMap.toSpanSingleton R (Polynomial R)
          (if j ≤ n then Polynomial.monomial (n - j) ((n - j).choose j : R) else 0) :=
  rfl

/-- Evaluation of `AlgebraicTopology.polySteenrodP` on a monomial $r X^n$. -/
@[simp, grind =]
theorem polySteenrodP_monomial (j n : ℕ) (r : R) :
    polySteenrodP R j (Polynomial.monomial n r) =
      r • (if j ≤ n then Polynomial.monomial (n - j) ((n - j).choose j : R) else 0) := by
  simp [polySteenrodP]

/-- Evaluation of `AlgebraicTopology.polySteenrodP` on the unit monomial $X^n$. -/
@[grind =]
theorem polySteenrodP_monomial_one (j n : ℕ) :
    polySteenrodP R j (Polynomial.monomial n (1 : R)) =
      if j ≤ n then Polynomial.monomial (n - j) ((n - j).choose j : R) else 0 := by
  simp [polySteenrodP]

/-- Evaluation of `AlgebraicTopology.polySteenrodP` on the power $X^n \in R[X]$. -/
@[simp, grind =]
theorem polySteenrodP_X_pow (j n : ℕ) :
    polySteenrodP R j (Polynomial.X ^ n) =
      if j ≤ n then ((n - j).choose j : R) • Polynomial.X ^ (n - j) else 0 := by
  rw [Polynomial.X_pow_eq_monomial, polySteenrodP_monomial_one]
  split_ifs
  · rw [Polynomial.X_pow_eq_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_one]
  · rfl

/-- Canonical `AlgebraicTopology.DualSteenrodOps` structure on `Polynomial R`. -/
noncomputable scoped instance instDualSteenrodOpsPolynomial : DualSteenrodOps R (Polynomial R) where
  steenrodP := polySteenrodP R

/-- Evaluation of `AlgebraicTopology.steenrodP` at index $j$ on `Polynomial.monomial n r` in
$R[X]$. -/
@[simp, grind =]
theorem steenrodP_polynomial_monomial (j n : ℕ) (r : R) :
    steenrodP (R := R) j (Polynomial.monomial n r) =
      r • (if j ≤ n then Polynomial.monomial (n - j) ((n - j).choose j : R) else 0) :=
  polySteenrodP_monomial R j n r

/-- Evaluation of `AlgebraicTopology.steenrodP` at index $j$ on `Polynomial.monomial n 1` in
$R[X]$. -/
@[grind =]
theorem steenrodP_polynomial_monomial_one (j n : ℕ) :
    steenrodP (R := R) j (Polynomial.monomial n (1 : R)) =
      if j ≤ n then Polynomial.monomial (n - j) ((n - j).choose j : R) else 0 :=
  polySteenrodP_monomial_one R j n

/-- Evaluation of `AlgebraicTopology.steenrodP` at index $j$ on $X^n \in R[X]$. -/
@[simp, grind =]
theorem steenrodP_polynomial_X_pow (j n : ℕ) :
    steenrodP (R := R) j (Polynomial.X ^ n : Polynomial R) =
      if j ≤ n then ((n - j).choose j : R) • (Polynomial.X ^ (n - j) : Polynomial R) else 0 :=
  polySteenrodP_X_pow R j n

/-- `Polynomial R` equipped with `AlgebraicTopology.polySteenrodP` is an
`AlgebraicTopology.IsDualSteenrodModule`. -/
scoped instance instIsDualSteenrodModulePolynomial : IsDualSteenrodModule R (Polynomial R) where
  steenrodP_zero := by ext n; simp
  exists_steenrodP_eq_zero p := ⟨p.natDegree + 1, fun j hj ↦ by
    dsimp only [steenrodP, polySteenrodP]
    rw [Polynomial.lsum_apply, Polynomial.sum, Finset.sum_eq_zero]
    intro n hn
    have hle : n ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
    have hnot : ¬ j ≤ n := by omega
    simp [hnot]⟩

/-- The canonical $R$-linear basis projection $\pi_{\mathrm{poly}} : (\mathbb{N} \to_0 R) \to R[X]$
sending the standard basis element $\beta_n$ to $X^n$. -/
noncomputable def finsuppToPoly : (ℕ →₀ R) →ₗ[R] Polynomial R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap

/-- Definitional unfolding of `AlgebraicTopology.finsuppToPoly`. -/
theorem finsuppToPoly_def :
    finsuppToPoly R = (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap :=
  rfl

/-- On a single basis multiple $r \beta_n$, `AlgebraicTopology.finsuppToPoly` over $R$ evaluates to
the monomial $r X^n$. -/
@[simp, grind =]
theorem finsuppToPoly_single (n : ℕ) (r : R) :
    finsuppToPoly R (Finsupp.single n r) = Polynomial.monomial n r :=
  Polynomial.single_eq_monomial n r

/-- `AlgebraicTopology.finsuppToPoly` intertwines the downward dual Steenrod operations on
$\mathbb{N} \to_0 R$ and $R[X]$. -/
@[simp, grind =]
theorem finsuppToPoly_steenrodP (j : ℕ) (x : ℕ →₀ R) :
    finsuppToPoly R (steenrodP (R := R) j x) =
      steenrodP (R := R) j (finsuppToPoly R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single n r =>
    rw [finsuppToPoly_single, steenrodP_finsupp_single, steenrodP_polynomial_monomial, map_smul]
    congr 1
    split_ifs
    · rw [map_smul, finsuppToPoly_single, Polynomial.smul_monomial, smul_eq_mul, mul_one]
    · rw [map_zero]

end FinsuppAndPolynomialModels

section TrivialAndNontrivialWitnesses

/-- On the degree-$2$ basis element $\beta_2 \in (\mathbb{N} \to_0 R)$ over any nontrivial
commutative semiring $R$, the downward dual Steenrod operation $P_1$ evaluates to $\beta_1$ and is
nonzero. -/
theorem steenrodP_one_finsupp_single_two (R : Type*) [CommSemiring R] [Nontrivial R] :
    steenrodP (R := R) 1 (Finsupp.single 2 (1 : R)) = Finsupp.single 1 (1 : R) ∧
      steenrodP (R := R) 1 (Finsupp.single 2 (1 : R)) ≠ 0 := by
  have heq : steenrodP (R := R) 1 (Finsupp.single 2 (1 : R)) = Finsupp.single 1 (1 : R) := by
    simp
  exact ⟨heq, heq.symm ▸ Finsupp.single_ne_zero.mpr one_ne_zero⟩

/-- On $X^2 \in R[X]$ over any nontrivial commutative semiring $R$, the downward dual Steenrod
operation $P_1$ evaluates to $X$ and is nonzero. -/
theorem steenrodP_one_poly_X_sq (R : Type*) [CommSemiring R] [Nontrivial R] :
    steenrodP (R := R) 1 (Polynomial.X ^ 2 : Polynomial R) = Polynomial.X ∧
      steenrodP (R := R) 1 (Polynomial.X ^ 2 : Polynomial R) ≠ 0 := by
  have heq : steenrodP (R := R) 1 (Polynomial.X ^ 2 : Polynomial R) = Polynomial.X := by
    simp
  exact ⟨heq, heq.symm ▸ Polynomial.X_ne_zero⟩

/-- Non-tautology witness for `AlgebraicTopology.IsSteenrodAnnihilated`: over any nontrivial
commutative semiring $R$, the degree-$2$ basis element $\beta_2 \in (\mathbb{N} \to_0 R)$ is not
Steenrod-annihilated since $P_1(\beta_2) = \beta_1 \neq 0$. -/
theorem not_isSteenrodAnnihilated_finsupp_single_two (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ IsSteenrodAnnihilated (R := R) (Finsupp.single 2 (1 : R)) := fun h ↦
  (steenrodP_one_finsupp_single_two R).2 (h 1 Nat.one_pos)

/-- Trivial `AlgebraicTopology.DualSteenrodOps` structure on any $R$-module $M$ with
$P_0 = \mathrm{id}_M$ and $P_j = 0$ for $j > 0$. -/
@[instance_reducible]
def trivialDualSteenrodOps (R : Type*) (M : Type*)
    [CommSemiring R] [AddCommMonoid M] [Module R M] : DualSteenrodOps R M where
  steenrodP j := if j = 0 then LinearMap.id else 0

/-- Identically zero `AlgebraicTopology.DualSteenrodOps` structure on an $R$-module $M$ with
$P_j = 0$ for all $j \in \mathbb{N}$, serving as a negative witness for
`AlgebraicTopology.IsDualSteenrodModule`. -/
@[instance_reducible]
def zeroDualSteenrodOps (R : Type*) (M : Type*)
    [CommSemiring R] [AddCommMonoid M] [Module R M] : DualSteenrodOps R M where
  steenrodP _ := 0

end TrivialAndNontrivialWitnesses

section TrivialDualSteenrodModule

attribute [local instance] trivialDualSteenrodOps

/-- Under `AlgebraicTopology.trivialDualSteenrodOps`, `AlgebraicTopology.steenrodP` at index $j$ is
`LinearMap.id` for $j = 0$ and $0$ for $j > 0$. -/
@[simp, grind =]
theorem trivialDualSteenrodOps_steenrodP {R : Type*} {M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] (j : ℕ) :
    steenrodP (R := R) (M := M) j = if j = 0 then LinearMap.id else 0 :=
  rfl

/-- On any $R$-module $M$, `AlgebraicTopology.trivialDualSteenrodOps` satisfies
`AlgebraicTopology.IsDualSteenrodModule`. -/
theorem isDualSteenrodModule_trivial (R : Type*) (M : Type*)
    [CommSemiring R] [AddCommMonoid M] [Module R M] :
    IsDualSteenrodModule R M where
  steenrodP_zero := rfl
  exists_steenrodP_eq_zero _ := ⟨1, fun j hj ↦ by simp [Nat.ne_of_gt hj]⟩

end TrivialDualSteenrodModule

section ZeroDualSteenrodOps

attribute [local instance] zeroDualSteenrodOps

/-- Under `AlgebraicTopology.zeroDualSteenrodOps`, `AlgebraicTopology.steenrodP` at any index is
$0$. -/
@[simp, grind =]
theorem zeroDualSteenrodOps_steenrodP {R : Type*} {M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] (j : ℕ) :
    steenrodP (R := R) (M := M) j = 0 :=
  rfl

/-- Non-tautology witness: on any nontrivial $R$-module $M$, the identically zero operator family
`AlgebraicTopology.zeroDualSteenrodOps` does not satisfy
`AlgebraicTopology.IsDualSteenrodModule`. -/
theorem not_isDualSteenrodModule_zero (R : Type*) (M : Type*)
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Nontrivial M] :
    ¬ IsDualSteenrodModule R M := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have h0 := steenrodP_zero_apply (R := R) x
  rw [zeroDualSteenrodOps_steenrodP, LinearMap.zero_apply] at h0
  exact hx h0.symm

end ZeroDualSteenrodOps

/-! ### Part 3: Mod-2 Generalized Binomial Coefficients, Nishida Diagonal, and Sum Collapse -/

section NishidaCoefficients

/-- The mod-$2$ generalized integer binomial coefficient representative in $\mathbb{N}$ for the
upper index $n = (s : \mathbb{Z}) - r$ and lower index $k \in \mathbb{N}$: equal to
$\binom{s - r}{k}$ when $r \le s$, and to the multiset coefficient
$\binom{r - s + k - 1}{k} = \left(\!\binom{r - s}{k}\!\right)$ (representing
$(-1)^k \binom{r - s + k - 1}{k} \equiv \binom{s - r}{k} \pmod 2$) when $s < r$. -/
def modTwoGenChoose (s r k : ℕ) : ℕ :=
  if r ≤ s then (s - r).choose k else (r - s + k - 1).choose k

/-- Definitional unfolding of `AlgebraicTopology.modTwoGenChoose`. -/
theorem modTwoGenChoose_def (s r k : ℕ) :
    modTwoGenChoose s r k = if r ≤ s then (s - r).choose k else (r - s + k - 1).choose k :=
  rfl

/-- At lower index $k = 0$, `AlgebraicTopology.modTwoGenChoose` at $(s, r, 0)$ equals $1$ for all
$s, r \in \mathbb{N}$. -/
@[simp, grind =]
theorem modTwoGenChoose_zero_right (s r : ℕ) : modTwoGenChoose s r 0 = 1 := by
  by_cases h : r ≤ s <;> simp [modTwoGenChoose, h]

/-- When $r \le s$, `AlgebraicTopology.modTwoGenChoose` at $(s, r, k)$ equals the ordinary binomial
coefficient $\binom{s - r}{k}$. -/
@[simp, grind =]
theorem modTwoGenChoose_of_le {s r : ℕ} (hrs : r ≤ s) (k : ℕ) :
    modTwoGenChoose s r k = (s - r).choose k := by
  simp [modTwoGenChoose, hrs]

/-- When $s < r$, `AlgebraicTopology.modTwoGenChoose` at $(s, r, k)$ equals
$\binom{r - s + k - 1}{k}$ with $r - s \ge 1$. -/
theorem modTwoGenChoose_of_lt {s r : ℕ} (hsr : s < r) (k : ℕ) :
    modTwoGenChoose s r k = (r - s + k - 1).choose k := by
  have hnot : ¬ r ≤ s := not_le.mpr hsr
  simp [modTwoGenChoose, hnot]

/-- When $s < r$, `AlgebraicTopology.modTwoGenChoose` at $(s, r, k)$ equals the multiset
coefficient $\left(\!\binom{r - s}{k}\!\right)$ (`Nat.multichoose`). -/
theorem modTwoGenChoose_of_lt_eq_multichoose {s r : ℕ} (hsr : s < r) (k : ℕ) :
    modTwoGenChoose s r k = (r - s).multichoose k := by
  rw [modTwoGenChoose_of_lt hsr, ← Nat.multichoose_eq]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, `AlgebraicTopology.modTwoGenChoose` satisfies Pascal's
recurrence $\binom{s + 1 - r}{k + 1} = \binom{s - r}{k + 1} + \binom{s - r}{k}$ for all
$s, r, k \in \mathbb{N}$, matching the mod-$2$ reduction of the integer binomial coefficient
$\binom{(s : \mathbb{Z}) - r}{k}$ across positive, zero, and negative upper indices. -/
theorem natCast_modTwoGenChoose_succ_left (s r k : ℕ) :
    (modTwoGenChoose (s + 1) r (k + 1) : ZMod 2) =
      (modTwoGenChoose s r (k + 1) : ZMod 2) + (modTwoGenChoose s r k : ZMod 2) := by
  rcases lt_trichotomy r (s + 1) with hlt | rfl | hgt
  · have hrs : r ≤ s := Nat.lt_succ_iff.mp hlt
    have hrs1 : r ≤ s + 1 := Nat.le_succ_of_le hrs
    rw [modTwoGenChoose_of_le hrs1, modTwoGenChoose_of_le hrs, modTwoGenChoose_of_le hrs,
      Nat.succ_sub hrs, Nat.choose_succ_succ, Nat.cast_add, add_comm]
  · have h1 : s + 1 - s = 1 := by omega
    rw [modTwoGenChoose_of_le (le_refl _), Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero,
      modTwoGenChoose_of_lt_eq_multichoose (Nat.lt_succ_self s),
      modTwoGenChoose_of_lt_eq_multichoose (Nat.lt_succ_self s),
      h1, Nat.multichoose_one, Nat.multichoose_one, Nat.cast_one, CharTwo.add_self_eq_zero]
  · have hs : s < r := Nat.lt_of_succ_lt hgt
    rw [modTwoGenChoose_of_lt_eq_multichoose hgt, modTwoGenChoose_of_lt_eq_multichoose hs,
      modTwoGenChoose_of_lt_eq_multichoose hs]
    have hsub : r - s = r - (s + 1) + 1 := by omega
    rw [hsub, Nat.multichoose_succ_succ, Nat.cast_add, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]

/-- The binomial coefficient representative for $\binom{s - r}{r - 2i} \bmod 2$ appearing in the
mod-$2$ Nishida relation $P_r Q^s x = \sum_i \binom{s - r}{r - 2i} Q^{s + i - r} P_i x$, defined
for all $r, s, i \in \mathbb{N}$ via `AlgebraicTopology.modTwoGenChoose` when $2i \le r$ and $0$
when $r < 2i$. -/
def nishidaCoeff (r s i : ℕ) : ℕ :=
  if 2 * i ≤ r then modTwoGenChoose s r (r - 2 * i) else 0

/-- Definitional unfolding of `AlgebraicTopology.nishidaCoeff`. -/
theorem nishidaCoeff_def (r s i : ℕ) :
    nishidaCoeff r s i = if 2 * i ≤ r then modTwoGenChoose s r (r - 2 * i) else 0 :=
  rfl

/-- For $2i \le r$, `AlgebraicTopology.nishidaCoeff` at $(r, s, i)$ unfolds to
`AlgebraicTopology.modTwoGenChoose` at $(s, r, r - 2i)$. -/
@[simp, grind =]
theorem nishidaCoeff_eq_modTwoGenChoose {r s i : ℕ} (h : 2 * i ≤ r) :
    nishidaCoeff r s i = modTwoGenChoose s r (r - 2 * i) := by
  simp [nishidaCoeff, h]

/-- For $2i \le r$ and $r \le s$, `AlgebraicTopology.nishidaCoeff` at $(r, s, i)$ equals
$\binom{s - r}{r - 2i}$. -/
theorem nishidaCoeff_of_le {r s i : ℕ} (hi : 2 * i ≤ r) (hrs : r ≤ s) :
    nishidaCoeff r s i = (s - r).choose (r - 2 * i) := by
  rw [nishidaCoeff_eq_modTwoGenChoose hi, modTwoGenChoose_of_le hrs]

/-- For $2i \le r$ and $s < r$, `AlgebraicTopology.nishidaCoeff` at $(r, s, i)$ equals the
generalized binomial coefficient $\binom{r - s + (r - 2i) - 1}{r - 2i}$. -/
theorem nishidaCoeff_of_lt {r s i : ℕ} (hi : 2 * i ≤ r) (hsr : s < r) :
    nishidaCoeff r s i = (r - s + (r - 2 * i) - 1).choose (r - 2 * i) := by
  rw [nishidaCoeff_eq_modTwoGenChoose hi, modTwoGenChoose_of_lt hsr]

/-- For $r < 2i$, `AlgebraicTopology.nishidaCoeff` at $(r, s, i)$ vanishes. -/
@[simp, grind =]
theorem nishidaCoeff_eq_zero_of_lt {r s i : ℕ} (h : r < 2 * i) : nishidaCoeff r s i = 0 := by
  have hnot : ¬ 2 * i ≤ r := not_le.mpr h
  simp [nishidaCoeff, hnot]

/-- At index $i = 0$, `AlgebraicTopology.nishidaCoeff` at $(r, s, 0)$ equals
`AlgebraicTopology.modTwoGenChoose` at $(s, r, r)$. -/
@[grind =]
theorem nishidaCoeff_zero (r s : ℕ) : nishidaCoeff r s 0 = modTwoGenChoose s r r := by
  rw [nishidaCoeff_eq_modTwoGenChoose (by omega), Nat.mul_zero, Nat.sub_zero]

/-- At index $i = 0$ with $r \le s$, `AlgebraicTopology.nishidaCoeff` at $(r, s, 0)$ equals
$\binom{s - r}{r}$. -/
theorem nishidaCoeff_zero_of_le {r s : ℕ} (hrs : r ≤ s) :
    nishidaCoeff r s 0 = (s - r).choose r := by
  rw [nishidaCoeff_zero, modTwoGenChoose_of_le hrs]

/-- Non-truncation witness in the negative-codimension regime $s < r \le s + i$: at $r = 5$,
$s = 4$, $i = 2$ (corresponding to $P_5 Q^4(\xi_2) = Q^1(P_2 \xi_2)$ in $H_* H\mathbb{F}_2$),
`AlgebraicTopology.nishidaCoeff` evaluates to $1$. -/
@[simp, grind =]
theorem nishidaCoeff_five_four_two : nishidaCoeff 5 4 2 = 1 := by
  decide

end NishidaCoefficients

section NishidaSummands

variable {R : Type*} {M : Type*} {N : Type*}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [DualSteenrodOps R M]
  [AddCommMonoid N] [Module R N]

/-- The guarded $i$-th summand of the $\mathbb{N}$-indexed Nishida sum for $P_r$, $Q^s$, and
$x \in M$: equal to $c_{\mathrm{Nishida}}(r, s, i) \cdot Q^{s + i - r}(P_i x)$
(`AlgebraicTopology.nishidaCoeff`) when $r \le s + i$ and $2i \le r$, and $0$ otherwise (reflecting
$Q^k = 0$ for negative indices $k < 0$). -/
def nishidaSummand (Q : ℕ → M →ₗ[R] N) (r s i : ℕ) (x : M) : N :=
  if r ≤ s + i ∧ 2 * i ≤ r then
    (nishidaCoeff r s i : R) • Q (s + i - r) (steenrodP (R := R) i x)
  else 0

/-- Definitional unfolding of `AlgebraicTopology.nishidaSummand`. -/
theorem nishidaSummand_def (Q : ℕ → M →ₗ[R] N) (r s i : ℕ) (x : M) :
    nishidaSummand Q r s i x =
      if r ≤ s + i ∧ 2 * i ≤ r then
        (nishidaCoeff r s i : R) • Q (s + i - r) (steenrodP (R := R) i x)
      else 0 :=
  rfl

/-- When $r \le s + i$ and $2i \le r$, `AlgebraicTopology.nishidaSummand` evaluates to
$c_{\mathrm{Nishida}}(r, s, i) \cdot Q^{s + i - r}(P_i x)$ (`AlgebraicTopology.nishidaCoeff`). -/
@[simp, grind =]
theorem nishidaSummand_of_le (Q : ℕ → M →ₗ[R] N) {r s i : ℕ}
    (hrs : r ≤ s + i) (hi : 2 * i ≤ r) (x : M) :
    nishidaSummand Q r s i x =
      (nishidaCoeff r s i : R) • Q (s + i - r) (steenrodP (R := R) i x) := by
  simp [nishidaSummand, hrs, hi]

/-- Whenever $r \le s + i$, `AlgebraicTopology.nishidaSummand` agrees with
$c_{\mathrm{Nishida}}(r, s, i) \cdot Q^{s + i - r}(P_i x)$ (since `AlgebraicTopology.nishidaCoeff`
vanishes when $r < 2i$). -/
theorem nishidaSummand_of_le_add (Q : ℕ → M →ₗ[R] N) {r s i : ℕ}
    (hrs : r ≤ s + i) (x : M) :
    nishidaSummand Q r s i x =
      (nishidaCoeff r s i : R) • Q (s + i - r) (steenrodP (R := R) i x) := by
  by_cases hi : 2 * i ≤ r
  · exact nishidaSummand_of_le Q hrs hi x
  · have hlt : r < 2 * i := not_le.mp hi
    simp [nishidaSummand, hi, nishidaCoeff_eq_zero_of_lt hlt]

/-- When $s + i < r$ (so the Dyer–Lashof index $s + i - r$ is negative),
`AlgebraicTopology.nishidaSummand` vanishes. -/
theorem nishidaSummand_eq_zero_of_lt (Q : ℕ → M →ₗ[R] N) {r s i : ℕ}
    (h : s + i < r) (x : M) :
    nishidaSummand Q r s i x = 0 := by
  have hnot : ¬ r ≤ s + i := not_le.mpr h
  simp [nishidaSummand, hnot]

/-- When $r < 2i$, `AlgebraicTopology.nishidaSummand` vanishes. -/
theorem nishidaSummand_eq_zero_of_two_mul_gt (Q : ℕ → M →ₗ[R] N) {r s i : ℕ}
    (h : r < 2 * i) (x : M) :
    nishidaSummand Q r s i x = 0 := by
  have hnot : ¬ 2 * i ≤ r := not_le.mpr h
  simp [nishidaSummand, hnot]

/-- When $s < r$ and $x \in M$ is Steenrod-annihilated, the $\mathbb{N}$-indexed Nishida sum
vanishes identically. -/
theorem sum_nishidaCoeff_of_isSteenrodAnnihilated_of_lt
    (Q : ℕ → M →ₗ[R] N) {r s : ℕ} (hsr : s < r) {x : M}
    (hx : IsSteenrodAnnihilated (R := R) x) :
    ∑ i ∈ Finset.range (r + 1), nishidaSummand Q r s i x = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · exact nishidaSummand_eq_zero_of_lt Q (by omega) x
  · simp [nishidaSummand, hx i (Nat.pos_of_ne_zero hi0)]

end NishidaSummands

section NishidaDiagonalAndCollapse

open TensorProduct

variable {R : Type*} {M : Type*} {N : Type*}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [DualSteenrodOps R M] [IsDualSteenrodModule R M]
  [AddCommMonoid N] [Module R N]

/-- The Nishida–Steenrod–Epstein diagonal map on $M \otimes_R (\mathbb{N} \to_0 R)$:
given a dual Steenrod module $M$ (`AlgebraicTopology.IsDualSteenrodModule R M`) and $R$-linear
power operations $Q^s : M \to N$, the composite $R$-linear diagonal homomorphism
$M \otimes_R (\mathbb{N} \to_0 R) \to N$ sends
$v \otimes \beta_n \mapsto \sum_{j \ge 0} Q^{j+n}(P_j v)$. -/
noncomputable def nishidaDiagonalMapFinsupp (Q : ℕ → M →ₗ[R] N) :
    M ⊗[R] (ℕ →₀ R) →ₗ[R] N :=
  TensorProduct.lift <|
    { toFun v :=
        Finsupp.lsum R fun n ↦
          LinearMap.toSpanSingleton R N
            (∑ᶠ j : ℕ, Q (j + n) (steenrodP (R := R) j v))
      map_add' u v := by
        ext n
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
          Finsupp.lsum_apply, Finsupp.sum_single_index, zero_smul,
          LinearMap.toSpanSingleton_apply, one_smul, map_add]
        exact finsum_add_distrib
          (finite_support_apply_steenrodP (R := R) (fun j ↦ (Q (j + n)).toAddMonoidHom) u)
          (finite_support_apply_steenrodP (R := R) (fun j ↦ (Q (j + n)).toAddMonoidHom) v)
      map_smul' r v := by
        ext n
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply,
          Finsupp.lsum_apply, Finsupp.sum_single_index, zero_smul,
          LinearMap.toSpanSingleton_apply, one_smul, RingHom.id_apply, map_smul]
        exact (map_finsum (DistribSMul.toAddMonoidHom N r)
          (finite_support_apply_steenrodP (R := R) (fun j ↦ (Q (j + n)).toAddMonoidHom) v)).symm }

/-- On pure basis tensors $v \otimes r \beta_n$, `AlgebraicTopology.nishidaDiagonalMapFinsupp`
evaluates to $r \cdot \sum_{j \ge 0} Q^{j+n}(P_j v)$. -/
@[simp, grind =]
theorem nishidaDiagonalMapFinsupp_tmul_single
    (Q : ℕ → M →ₗ[R] N) (v : M) (n : ℕ) (r : R) :
    nishidaDiagonalMapFinsupp Q (v ⊗ₜ[R] Finsupp.single n r) =
      r • ∑ᶠ j : ℕ, Q (j + n) (steenrodP (R := R) j v) := by
  simp [nishidaDiagonalMapFinsupp]

/-- When $v \in M$ is Steenrod-annihilated in a dual Steenrod module,
`AlgebraicTopology.nishidaDiagonalMapFinsupp` on $v \otimes \beta_n$ collapses to the single
operation $Q^n(v)$. -/
theorem nishidaDiagonalMapFinsupp_tmul_single_of_isSteenrodAnnihilated
    (Q : ℕ → M →ₗ[R] N) {v : M}
    (hv : IsSteenrodAnnihilated (R := R) v) (n : ℕ) :
    nishidaDiagonalMapFinsupp Q (v ⊗ₜ[R] Finsupp.single n (1 : R)) = Q n v := by
  rw [nishidaDiagonalMapFinsupp_tmul_single, one_smul, finsum_eq_single _ 0]
  · rw [zero_add, steenrodP_zero_apply (R := R)]
  · intro j hj
    rw [hv j (Nat.pos_of_ne_zero hj), map_zero]

/-- On a Steenrod-annihilated element $x \in M$ in a dual Steenrod module, for all
$r, s \in \mathbb{N}$ and any family of $R$-linear operations $Q^k : M \to N$
($k \in \mathbb{N}$), the guarded Nishida sum over $0 \le i \le r$
(`AlgebraicTopology.nishidaSummand`) collapses to $\binom{s - r}{r} Q^{s - r}(x)$ when $r \le s$
and to $0$ when $s < r$. -/
theorem sum_nishidaCoeff_of_isSteenrodAnnihilated
    (Q : ℕ → M →ₗ[R] N) (r s : ℕ) {x : M} (hx : IsSteenrodAnnihilated (R := R) x) :
    ∑ i ∈ Finset.range (r + 1), nishidaSummand Q r s i x =
      if r ≤ s then ((s - r).choose r : R) • Q (s - r) x else 0 := by
  rw [Finset.sum_eq_single 0]
  · by_cases hrs : r ≤ s
    · simp only [hrs, ↓reduceIte]
      rw [nishidaSummand_of_le Q (by omega) (by omega), nishidaCoeff_zero_of_le hrs,
        Nat.add_zero, steenrodP_zero_apply (R := R)]
    · simp only [hrs, ↓reduceIte]
      exact nishidaSummand_eq_zero_of_lt Q (by omega) x
  · intro i _ hi0
    simp [nishidaSummand, hx i (Nat.pos_of_ne_zero hi0)]
  · intro h0
    exact (h0 (Finset.mem_range.2 (Nat.succ_pos r))).elim

/-- When $r \le s$ and $x \in M$ is Steenrod-annihilated in a dual Steenrod module, every summand
index $s + i - r$ is non-negative and the Nishida sum collapses to
$\binom{s - r}{r} Q^{s - r}(x)$. -/
theorem sum_nishidaCoeff_of_isSteenrodAnnihilated_of_le
    (Q : ℕ → M →ₗ[R] N) {r s : ℕ} (hrs : r ≤ s) {x : M}
    (hx : IsSteenrodAnnihilated (R := R) x) :
    ∑ i ∈ Finset.range (r + 1),
      (nishidaCoeff r s i : R) • Q (s + i - r) (steenrodP (R := R) i x) =
      ((s - r).choose r : R) • Q (s - r) x := by
  have hcongr : ∀ i ∈ Finset.range (r + 1),
      (nishidaCoeff r s i : R) • Q (s + i - r) (steenrodP (R := R) i x) =
        nishidaSummand Q r s i x := fun i _ ↦
    (nishidaSummand_of_le_add Q (by omega) x).symm
  rw [Finset.sum_congr rfl hcongr, sum_nishidaCoeff_of_isSteenrodAnnihilated Q r s hx]
  simp only [hrs, ↓reduceIte]

end NishidaDiagonalAndCollapse

end AlgebraicTopology
