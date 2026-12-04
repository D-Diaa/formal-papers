/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial

/-!
# Diagonal Splitting Pullbacks, $\mathrm{SU}(2)$ Identities, and Parity Reflections

This module develops the formal characteristic-class calculus for diagonal splitting pullbacks
$U(1) \xrightarrow{\Delta} U(1)^n$, universal oriented rational characteristic polynomial
evaluation on monomials, $\mathrm{SU}(2)$ Chern–Pontryagin identities, rational two-torsion
cancellation and Pontryagin degree weights, and Morita parity-reflection linear independence.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicTopology.diagRoots`: constant diagonal splitting root family modeling
  $U(1) \xrightarrow{\Delta} U(1)^n$.
- `PaperLib.AlgebraicTopology.orientedDiagPullback`: universal oriented rational characteristic
  polynomial evaluation $\mathbb{Q}[e, p_1, \dots, p_{n-1}] \to_{\mathbb{Q}} \mathbb{Q}[X]$.
- `PaperLib.AlgebraicTopology.su2SplitRoots`: formal Chern splitting roots `![c, -c]` of an
  $\mathrm{SU}(2)$-bundle.
- `PaperLib.AlgebraicTopology.pontryaginMonomialDeg`: cohomological degree weight $4 \sum_i k_i$
  of a Pontryagin monomial $\prod_i p_{k_i}$.

## Main results

- `PaperLib.AlgebraicTopology.firstChernClass_diagRoots`,
  `PaperLib.AlgebraicTopology.totalChernPoly_diagRoots`,
  `PaperLib.AlgebraicTopology.chernClass_diagRoots`,
  `PaperLib.AlgebraicTopology.topChernClass_diagRoots`,
  `PaperLib.AlgebraicTopology.totalPontryaginPoly_diagRoots`,
  `PaperLib.AlgebraicTopology.pontryaginClass_diagRoots`: binomial Chern and Pontryagin
  evaluations on constant diagonal splitting roots.
- `PaperLib.AlgebraicTopology.orientedDiagPullback_X_none_eq_topChernClass`,
  `PaperLib.AlgebraicTopology.orientedDiagPullback_X_some_eq_pontryaginClass`,
  `PaperLib.AlgebraicTopology.orientedDiagPullback_monomial_eq`,
  `PaperLib.AlgebraicTopology.orientedDiagPullback_monomial`,
  `PaperLib.AlgebraicTopology.orientedDiagPullback_monomial_ne_zero`,
  `PaperLib.AlgebraicTopology.ne_zero_of_algHom_comp_ne_zero`,
  `PaperLib.AlgebraicTopology.ne_zero_of_ringHom_comp_ne_zero`: universal oriented pullback on
  $H^*(BSO(2n); \mathbb{Q})$, positivity and non-vanishing on monomials, and non-kernel propagation
  along homomorphism factorizations.
- $\mathrm{SU}(2)$ Chern–Pontryagin relations and nonzero polynomial powers:
  `HasTrivialFirstChern.pontryaginClass_one_eq_neg_two_mul_chernClass_two`,
  `PaperLib.AlgebraicTopology.topChernClass_su2SplitRoots`,
  `PaperLib.AlgebraicTopology.chernClass_su2SplitRoots_two`,
  `PaperLib.AlgebraicTopology.pontryaginClass_su2SplitRoots_one`,
  `PaperLib.AlgebraicTopology.pow_X_ne_zero`, and
  `PaperLib.AlgebraicTopology.pow_neg_two_smul_X_ne_zero`.
- `PaperLib.AlgebraicTopology.two_smul_eq_zero_iff`,
  `PaperLib.AlgebraicTopology.two_nsmul_eq_zero_iff`,
  `PaperLib.AlgebraicTopology.two_mul_two_mul_lt_pontryaginMonomialDeg_iff`,
  `PaperLib.AlgebraicTopology.algHom_pow_of_map_neg`,
  `PaperLib.AlgebraicTopology.algHom_pow_of_map_neg_of_odd`,
  `PaperLib.AlgebraicTopology.algHom_eq_self_of_mem_adjoin`,
  `PaperLib.AlgebraicTopology.disjoint_eigenspaces_of_ratAlgHom`,
  `PaperLib.AlgebraicTopology.isCompl_eigenspaces_of_involution`,
  `PaperLib.AlgebraicTopology.linearIndependent_pair_of_disjoint`,
  `PaperLib.AlgebraicTopology.linearIndependent_odd_pow_of_parity`: rational two-torsion
  cancellation, Pontryagin degree weights, Morita parity reflection, eigenspace splitting, and
  linear independence of odd Euler powers against invariant subalgebra elements.

## References

- A. Borel and F. Hirzebruch, *Characteristic Classes and Homogeneous Spaces, I*, Amer. J. Math.
  **80** (1958), no. 2, 458–538, DOI: `10.2307/2372795`.
- F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer-Verlag, Berlin, 1966,
  DOI: `10.1007/978-3-662-30697-0`.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies,
  vol. 76, Princeton University Press, 1974, DOI: `10.1515/9781400881826`, ISBN `0-691-08122-0`.
- S. Morita, *Characteristic classes of surface bundles*, Invent. Math. **90** (1987), 551–577,
  DOI: `10.1007/bf01389178`.

## Tags

characteristic classes, Chern classes, Pontryagin classes, diagonal splitting, parity reflection
-/

public section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology Polynomial

section DiagonalSplittingPullback

/-- Constant diagonal splitting root family `diagRoots n t i = t` modeling the diagonal
embedding $U(1) \xrightarrow{\Delta} U(1)^n$. -/
@[expose] def diagRoots {R : Type*} (n : ℕ) (t : R) : Fin n → R := fun _ ↦ t

/-- Definitional expansion of `diagRoots`. -/
lemma diagRoots_def {R : Type*} (n : ℕ) (t : R) : diagRoots n t = fun _ ↦ t := rfl

/-- Evaluation of `diagRoots n t` at any index `i : Fin n`. -/
@[simp, grind =] lemma diagRoots_apply {R : Type*} (n : ℕ) (t : R) (i : Fin n) :
    diagRoots n t i = t := rfl

section CommSemiringDiag

variable {R : Type*} [CommSemiring R]

/-- First Chern class of the diagonal splitting root family: $c_1(\Delta(t)) = n t$. -/
@[simp, grind =] theorem firstChernClass_diagRoots (n : ℕ) (t : R) :
    firstChernClass (diagRoots n t) = (n : R) * t := by
  simp [firstChernClass_def]

/-- Total Chern polynomial of the diagonal splitting root family:
$c_t(\Delta(t)) = (1 + t \cdot X)^n$. -/
theorem totalChernPoly_diagRoots (n : ℕ) (t : R) :
    totalChernPoly (diagRoots n t) = (1 + C t * X) ^ n := by
  simp [totalChernPoly_def, Finset.prod_const]

/-- Binomial Chern class evaluation on the diagonal splitting root family:
$c_k(\Delta(t)) = \binom{n}{k} t^k$. -/
theorem chernClass_diagRoots (n : ℕ) (t : R) (k : ℕ) :
    chernClass (diagRoots n t) k = (n.choose k : R) * t ^ k := by
  rw [chernClass_eq_sum_powersetCard]
  calc ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, diagRoots n t i
      = ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard k, t ^ k :=
        Finset.sum_congr rfl fun _ hs ↦ by
          simp only [diagRoots_apply, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
    _ = (n.choose k : R) * t ^ k := by
        simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- Top Chern class of the diagonal splitting root family: $c_{\mathrm{top}}(\Delta(t)) = t^n$. -/
theorem topChernClass_diagRoots (n : ℕ) (t : R) :
    topChernClass (diagRoots n t) = t ^ n := by
  simp [topChernClass_def, Finset.prod_const]

/-- Total Pontryagin polynomial of the diagonal splitting root family:
$p_t(\Delta(t)) = (1 + t^2 \cdot X^2)^n$. -/
theorem totalPontryaginPoly_diagRoots (n : ℕ) (t : R) :
    totalPontryaginPoly (diagRoots n t) = (1 + C (t ^ 2) * X ^ 2) ^ n := by
  simp [totalPontryaginPoly_def, Finset.prod_const]

/-- Binomial Pontryagin class evaluation on the diagonal splitting root family:
$p_k(\Delta(t)) = \binom{n}{k} t^{2k}$. -/
theorem pontryaginClass_diagRoots (n : ℕ) (t : R) (k : ℕ) :
    pontryaginClass (diagRoots n t) k = (n.choose k : R) * t ^ (2 * k) := by
  rw [pontryaginClass_eq_chernClass_sq]
  have hsq : (fun i : Fin n ↦ diagRoots n t i ^ 2) = diagRoots n (t ^ 2) := rfl
  rw [hsq, chernClass_diagRoots, ← pow_mul]

end CommSemiringDiag

/-- Universal oriented characteristic polynomial evaluation
$\mathbb{Q}[e, p_1, \dots, p_{n-1}] \to_{\mathbb{Q}} \mathbb{Q}[X]$ modeling the diagonal
pullback $U(1) \xrightarrow{\Delta} SO(2n)$ by sending `none` ($e$) to $X^n$ and `some i`
($p_{i+1}$) to $\binom{n}{i+1} X^{2(i+1)}$. -/
@[expose] noncomputable def orientedDiagPullback (n : ℕ) :
    MvPolynomial (Option (Fin (n - 1))) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval fun v ↦ match v with
    | none => X ^ n
    | some i => (n.choose (i.val + 1) : ℚ) • X ^ (2 * (i.val + 1))

/-- Definitional expansion of `orientedDiagPullback`. -/
lemma orientedDiagPullback_def (n : ℕ) :
    orientedDiagPullback n =
      MvPolynomial.aeval fun v ↦ match v with
        | none => X ^ n
        | some i => (n.choose (i.val + 1) : ℚ) • X ^ (2 * (i.val + 1)) := rfl

/-- Evaluation of `orientedDiagPullback n` on the Euler generator `MvPolynomial.X none`. -/
@[simp, grind =] theorem orientedDiagPullback_X_none (n : ℕ) :
    orientedDiagPullback n (MvPolynomial.X none) = X ^ n := by
  simp [orientedDiagPullback_def]

/-- Evaluation of `orientedDiagPullback n` on the Pontryagin generator
`MvPolynomial.X (some i)`. -/
@[simp, grind =] theorem orientedDiagPullback_X_some (n : ℕ) (i : Fin (n - 1)) :
    orientedDiagPullback n (MvPolynomial.X (some i)) =
      (n.choose (i.val + 1) : ℚ) • X ^ (2 * (i.val + 1)) := by
  simp [orientedDiagPullback_def]

/-- `orientedDiagPullback n` sends the Euler generator to `topChernClass (diagRoots n X)`. -/
theorem orientedDiagPullback_X_none_eq_topChernClass (n : ℕ) :
    orientedDiagPullback n (MvPolynomial.X none) =
      topChernClass (diagRoots n (X : Polynomial ℚ)) := by
  rw [orientedDiagPullback_X_none, topChernClass_diagRoots]

/-- `orientedDiagPullback n` sends the $(i+1)$-st Pontryagin generator to
`pontryaginClass (diagRoots n X) (i + 1)`. -/
theorem orientedDiagPullback_X_some_eq_pontryaginClass (n : ℕ) (i : Fin (n - 1)) :
    orientedDiagPullback n (MvPolynomial.X (some i)) =
      pontryaginClass (diagRoots n (X : Polynomial ℚ)) (i.val + 1) := by
  rw [orientedDiagPullback_X_some, pontryaginClass_diagRoots, Algebra.smul_def,
    map_natCast (algebraMap ℚ (Polynomial ℚ))]

/-- Explicit scalar-times-monomial formula for `orientedDiagPullback n` on any monomial
`MvPolynomial.monomial μ 1`. -/
theorem orientedDiagPullback_monomial_eq (n : ℕ) (μ : Option (Fin (n - 1)) →₀ ℕ) :
    orientedDiagPullback n (MvPolynomial.monomial μ 1) =
      (∏ i : Fin (n - 1), (n.choose (i.val + 1) : ℚ) ^ μ (some i)) •
        X ^ (n * μ none + ∑ i : Fin (n - 1), 2 * (i.val + 1) * μ (some i)) := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
    Finsupp.prod_fintype μ _ (fun _ ↦ pow_zero _), map_prod, Fintype.prod_option,
    map_pow, orientedDiagPullback_X_none, ← pow_mul]
  have hprod :
      (∏ i : Fin (n - 1),
        (orientedDiagPullback n (MvPolynomial.X (some i))) ^ μ (some i)) =
      (∏ i : Fin (n - 1), (n.choose (i.val + 1) : ℚ) ^ μ (some i)) •
        X ^ (∑ i : Fin (n - 1), 2 * (i.val + 1) * μ (some i)) := by
    simp only [orientedDiagPullback_X_some, Algebra.smul_def, mul_pow, ← pow_mul,
      Finset.prod_mul_distrib, map_prod, map_pow, Finset.prod_pow_eq_pow_sum]
  simp_rw [map_pow]
  rw [hprod, mul_smul_comm, ← pow_add]

/-- For `n ≥ 1` (`NeZero n`), `orientedDiagPullback n` maps every monomial
`MvPolynomial.monomial μ 1` to `c • X ^ d` with strictly positive `c : ℚ` and explicit degree
`d = n * μ none + ∑ i, 2 * (i.val + 1) * μ (some i)`. -/
theorem orientedDiagPullback_monomial (n : ℕ) [NeZero n] (μ : Option (Fin (n - 1)) →₀ ℕ) :
    ∃ c : ℚ, 0 < c ∧ orientedDiagPullback n (MvPolynomial.monomial μ 1) =
      c • X ^ (n * μ none + ∑ i : Fin (n - 1), 2 * (i.val + 1) * μ (some i)) := by
  refine ⟨∏ i : Fin (n - 1), (n.choose (i.val + 1) : ℚ) ^ μ (some i), ?_,
    orientedDiagPullback_monomial_eq n μ⟩
  refine Finset.prod_pos fun i _ ↦ pow_pos ?_ _
  exact_mod_cast Nat.choose_pos (by have := i.isLt; have := NeZero.pos n; omega)

/-- For `n ≥ 1` (`NeZero n`), every universal monomial in `MvPolynomial (Option (Fin (n - 1))) ℚ`
has nonzero image under `orientedDiagPullback n`. -/
theorem orientedDiagPullback_monomial_ne_zero (n : ℕ) [NeZero n]
    (μ : Option (Fin (n - 1)) →₀ ℕ) :
    orientedDiagPullback n (MvPolynomial.monomial μ 1) ≠ 0 := by
  obtain ⟨c, hc, heq⟩ := orientedDiagPullback_monomial n μ
  rw [heq, Algebra.smul_def]
  exact mul_ne_zero (by simpa using hc.ne') (pow_ne_zero _ X_ne_zero)

/-- Non-kernel preservation along an algebra-homomorphism factorization: if `(g.comp f) x ≠ 0`,
then `f x ≠ 0`. -/
theorem ne_zero_of_algHom_comp_ne_zero {R A B C : Type*}
    [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) {x : A} (hx : (g.comp f) x ≠ 0) :
    f x ≠ 0 :=
  fun h ↦ hx (by simp [h])

/-- Non-kernel preservation along a ring-homomorphism factorization: if `(g.comp f) x ≠ 0`,
then `f x ≠ 0`. -/
theorem ne_zero_of_ringHom_comp_ne_zero {A B C : Type*}
    [NonAssocSemiring A] [NonAssocSemiring B] [NonAssocSemiring C]
    (f : A →+* B) (g : B →+* C) {x : A} (hx : (g.comp f) x ≠ 0) :
    f x ≠ 0 :=
  fun h ↦ hx (by simp [h])

end DiagonalSplittingPullback

section SU2ChernPontryagin

/-- For any root family with trivial first Chern class over a commutative ring,
$p_1(x) = -2\, c_2(x)$. -/
theorem HasTrivialFirstChern.pontryaginClass_one_eq_neg_two_mul_chernClass_two
    {ι R : Type*} [Fintype ι] [CommRing R] {x : ι → R} (hx : HasTrivialFirstChern x) :
    pontryaginClass x 1 = -(2 * chernClass x 2) := by
  rw [pontryaginClass_one_eq_chernCharPow_two]
  linear_combination hx.chernCharPow_two_add_two_mul_chernClass_two_eq_zero

/-- Formal Chern splitting roots `![c, -c]` of an $\mathrm{SU}(2)$-bundle with Euler class
$c_2 = -c^2$ and first Pontryagin class $p_1 = 2 c^2$. -/
@[expose] def su2SplitRoots {R : Type*} [Neg R] (c : R) : Fin 2 → R := ![c, -c]

/-- Definitional expansion of `su2SplitRoots`. -/
lemma su2SplitRoots_def {R : Type*} [Neg R] (c : R) : su2SplitRoots c = ![c, -c] := rfl

/-- First root of `su2SplitRoots c` is `c`. -/
@[simp, grind =] lemma su2SplitRoots_zero {R : Type*} [Neg R] (c : R) :
    su2SplitRoots c 0 = c := rfl

/-- Second root of `su2SplitRoots c` is `-c`. -/
@[simp, grind =] lemma su2SplitRoots_one {R : Type*} [Neg R] (c : R) :
    su2SplitRoots c 1 = -c := rfl

section CommRingSU2

variable {R : Type*} [CommRing R]

/-- The $\mathrm{SU}(2)$ splitting root family `su2SplitRoots c` has trivial first Chern class. -/
theorem hasTrivialFirstChern_su2SplitRoots (c : R) : HasTrivialFirstChern (su2SplitRoots c) :=
  ⟨by simp [firstChernClass_def, Fin.sum_univ_two]⟩

/-- Instance witnessing `HasTrivialFirstChern` for `su2SplitRoots c`. -/
instance instHasTrivialFirstChernSu2SplitRoots (c : R) :
    HasTrivialFirstChern (su2SplitRoots c) := hasTrivialFirstChern_su2SplitRoots c

/-- Top Chern class of `su2SplitRoots c`: $c_{\mathrm{top}}(c, -c) = -c^2$. -/
theorem topChernClass_su2SplitRoots (c : R) : topChernClass (su2SplitRoots c) = -(c ^ 2) := by
  simp [topChernClass_def, Fin.prod_univ_two, sq]

/-- Second Chern class of `su2SplitRoots c`: $c_2(c, -c) = -c^2$. -/
theorem chernClass_su2SplitRoots_two (c : R) : chernClass (su2SplitRoots c) 2 = -(c ^ 2) := by
  have h := chernClass_card (su2SplitRoots c)
  simpa [topChernClass_su2SplitRoots] using h

/-- First Pontryagin class of `su2SplitRoots c`: $p_1(c, -c) = 2 c^2$. -/
theorem pontryaginClass_su2SplitRoots_one (c : R) :
    pontryaginClass (su2SplitRoots c) 1 = 2 * c ^ 2 := by
  simp [pontryaginClass_one, Fin.sum_univ_two, two_mul]

/-- $\mathrm{SU}(2)$ Chern–Pontryagin relation $p_1(c, -c) = -2\, c_2(c, -c)$. -/
theorem pontryaginClass_su2SplitRoots_one_eq_neg_two_mul (c : R) :
    pontryaginClass (su2SplitRoots c) 1 = -(2 * chernClass (su2SplitRoots c) 2) :=
  HasTrivialFirstChern.pontryaginClass_one_eq_neg_two_mul_chernClass_two
    (hasTrivialFirstChern_su2SplitRoots c)

end CommRingSU2

/-- All powers $X^k \in \mathbb{Q}[X]$ ($k \in \mathbb{N}$) are nonzero. -/
theorem pow_X_ne_zero (k : ℕ) : (X : Polynomial ℚ) ^ k ≠ 0 :=
  pow_ne_zero k X_ne_zero

/-- All powers $(-2 \cdot X)^k \in \mathbb{Q}[X]$ ($k \in \mathbb{N}$) are nonzero. -/
theorem pow_neg_two_smul_X_ne_zero (k : ℕ) : (-2 • (X : Polynomial ℚ)) ^ k ≠ 0 := by
  refine pow_ne_zero k ?_
  rw [neg_smul, neg_ne_zero, two_smul, ← two_mul]
  exact mul_ne_zero two_ne_zero X_ne_zero

end SU2ChernPontryagin

section RationalCancellationAndDegreeWeights

/-- Two-torsion cancellation for rational scalar multiplication in any $\mathbb{Q}$-module. -/
theorem two_smul_eq_zero_iff {M : Type*} [AddCommMonoid M] [Module ℚ M] (x : M) :
    (2 : ℚ) • x = 0 ↔ x = 0 := by
  simp

/-- Two-torsion cancellation for natural doubling in any $\mathbb{Q}$-module. -/
theorem two_nsmul_eq_zero_iff {M : Type*} [AddCommMonoid M] [Module ℚ M] (x : M) :
    (2 : ℕ) • x = 0 ↔ x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℚ 2 x]
  simp

/-- Cohomological degree $4 \sum_i k_i$ of a Pontryagin monomial $\prod_i p_{k_i}$. -/
@[expose] def pontryaginMonomialDeg (l : List ℕ) : ℕ := 4 * l.sum

/-- Definitional expansion of `pontryaginMonomialDeg`. -/
lemma pontryaginMonomialDeg_def (l : List ℕ) : pontryaginMonomialDeg l = 4 * l.sum := rfl

/-- Empty Pontryagin monomial has degree $0$. -/
@[simp, grind =] lemma pontryaginMonomialDeg_nil : pontryaginMonomialDeg [] = 0 := rfl

/-- Cons decomposition for `pontryaginMonomialDeg`. -/
@[simp, grind =] lemma pontryaginMonomialDeg_cons (k : ℕ) (l : List ℕ) :
    pontryaginMonomialDeg (k :: l) = 4 * k + pontryaginMonomialDeg l := by
  simp [pontryaginMonomialDeg_def, mul_add]

/-- Append additivity for `pontryaginMonomialDeg`. -/
@[simp, grind =] lemma pontryaginMonomialDeg_append (l₁ l₂ : List ℕ) :
    pontryaginMonomialDeg (l₁ ++ l₂) =
      pontryaginMonomialDeg l₁ + pontryaginMonomialDeg l₂ := by
  simp [pontryaginMonomialDeg_def, mul_add]

/-- Degree comparison for even-codimension ($q = 2n$) Pontryagin Bott vanishing:
$4n < \mathrm{deg}(p_{k_1}\cdots p_{k_r})$ if and only if $n < \sum_i k_i$. -/
theorem two_mul_two_mul_lt_pontryaginMonomialDeg_iff (n : ℕ) (l : List ℕ) :
    2 * (2 * n) < pontryaginMonomialDeg l ↔ n < l.sum := by
  rw [pontryaginMonomialDeg_def]; omega

end RationalCancellationAndDegreeWeights

section MoritaParityReflection

/-- Any $R$-algebra endomorphism $\sigma$ sending $e \mapsto -e$ maps $e^k$ to
$(-1)^k \cdot e^k$. -/
theorem algHom_pow_of_map_neg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ : A →ₐ[R] A) {e : A} (he : σ e = -e) (k : ℕ) :
    σ (e ^ k) = (-1 : R) ^ k • e ^ k := by
  rw [map_pow, he, ← neg_one_smul R e, smul_pow]

/-- Any $R$-algebra endomorphism $\sigma$ sending $e \mapsto -e$ negates odd powers $e^k$. -/
theorem algHom_pow_of_map_neg_of_odd {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ : A →ₐ[R] A) {e : A} (he : σ e = -e) {k : ℕ} (hk : Odd k) :
    σ (e ^ k) = -(e ^ k) := by
  rw [algHom_pow_of_map_neg σ he k, hk.neg_one_pow, neg_one_smul]

/-- Any element of `Algebra.adjoin R S` is fixed by `σ : A →ₐ[R] A` whenever `σ` fixes every
generator in `S`. -/
theorem algHom_eq_self_of_mem_adjoin {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (σ : A →ₐ[R] A) {S : Set A} (hS : ∀ s ∈ S, σ s = s) {m : A}
    (hm : m ∈ Algebra.adjoin R S) : σ m = m := by
  induction hm using Algebra.adjoin_induction with
  | mem s hs => exact hS s hs
  | algebraMap r => exact σ.commutes r
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- Disjointness of the $+1$ and $-1$ eigensubmodules of any $\mathbb{Q}$-algebra endomorphism. -/
theorem disjoint_eigenspaces_of_ratAlgHom {A : Type*} [Ring A] [Algebra ℚ A]
    (σ : A →ₐ[ℚ] A) :
    Disjoint (LinearMap.ker (σ.toLinearMap - LinearMap.id))
      (LinearMap.ker (σ.toLinearMap + LinearMap.id)) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx1
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hx2
  have h2 : (2 : ℚ) • x = 0 := by
    rw [two_smul]
    calc x + x = σ.toLinearMap x + x := by rw [hx1]
      _ = 0 := hx2
  exact (two_smul_eq_zero_iff x).mp h2

/-- For an involution $\sigma : A \to_{\mathbb{Q}} A$ ($\sigma \circ \sigma = \mathrm{id}$), the
$+1$ and $-1$ eigensubmodules form a complementary direct-sum decomposition of $A$. -/
theorem isCompl_eigenspaces_of_involution {A : Type*} [Ring A] [Algebra ℚ A]
    (σ : A →ₐ[ℚ] A) (hσ : σ.comp σ = AlgHom.id ℚ A) :
    IsCompl (LinearMap.ker (σ.toLinearMap - LinearMap.id))
      (LinearMap.ker (σ.toLinearMap + LinearMap.id)) := by
  refine ⟨disjoint_eigenspaces_of_ratAlgHom σ, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  have hσσ : ∀ y : A, σ (σ y) = y := fun y ↦ AlgHom.congr_fun hσ y
  have hxpos : (2⁻¹ : ℚ) • (x + σ x) ∈ LinearMap.ker (σ.toLinearMap - LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    change σ ((2⁻¹ : ℚ) • (x + σ x)) = (2⁻¹ : ℚ) • (x + σ x)
    rw [map_smul, map_add, hσσ, add_comm]
  have hxneg : (2⁻¹ : ℚ) • (x - σ x) ∈ LinearMap.ker (σ.toLinearMap + LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    change σ ((2⁻¹ : ℚ) • (x - σ x)) + (2⁻¹ : ℚ) • (x - σ x) = 0
    rw [map_smul, map_sub, hσσ, ← smul_add]
    have hzero : (σ x - x) + (x - σ x) = 0 := by abel
    rw [hzero, smul_zero]
  have hsum : (2⁻¹ : ℚ) • (x + σ x) + (2⁻¹ : ℚ) • (x - σ x) = x := by
    rw [← smul_add, show (x + σ x) + (x - σ x) = (2 : ℚ) • x by rw [two_smul]; abel,
      smul_smul]
    norm_num
  rw [← hsum]
  exact Submodule.add_mem_sup hxpos hxneg

/-- Nonzero elements lying in disjoint submodules of a $\mathbb{Q}$-module are
$\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_pair_of_disjoint {M : Type*} [AddCommGroup M] [Module ℚ M]
    {S₁ S₂ : Submodule ℚ M} (hdisj : Disjoint S₁ S₂) {u v : M}
    (huS : u ∈ S₁) (hvS : v ∈ S₂) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    LinearIndependent ℚ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h1 : g 0 • u ∈ S₁ := S₁.smul_mem (g 0) huS
  have h2 : g 0 • u ∈ S₂ := by
    have heq : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hg
    rw [heq]
    exact S₂.neg_mem (S₂.smul_mem (g 1) hvS)
  have hz0 : g 0 • u = 0 := (Submodule.disjoint_def.mp hdisj) (g 0 • u) h1 h2
  have hg0 : g 0 = 0 := (smul_eq_zero.mp hz0).resolve_right hu0
  have hz1 : g 1 • v = 0 := by simpa [hg0] using hg
  have hg1 : g 1 = 0 := (smul_eq_zero.mp hz1).resolve_right hv0
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Morita parity separation theorem: if $\sigma : A \to_{\mathbb{Q}} A$ sends $e \mapsto -e$ and
fixes every generator in $S$, then for any odd $k$ with $e^k \ne 0$ and any nonzero
$m \in \mathbb{Q}[S]$, the pair $(e^k, m)$ is $\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_odd_pow_of_parity {A : Type*} [Ring A] [Algebra ℚ A]
    (σ : A →ₐ[ℚ] A) {e m : A} {S : Set A} {k : ℕ} (hk : Odd k)
    (he : σ e = -e) (hek : e ^ k ≠ 0) (hm : m ∈ Algebra.adjoin ℚ S) (hm0 : m ≠ 0)
    (hS : ∀ s ∈ S, σ s = s) : LinearIndependent ℚ ![e ^ k, m] := by
  have hmem_neg : e ^ k ∈ LinearMap.ker (σ.toLinearMap + LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    change σ (e ^ k) + e ^ k = 0
    rw [algHom_pow_of_map_neg_of_odd σ he hk, neg_add_cancel]
  have hmem_pos : m ∈ LinearMap.ker (σ.toLinearMap - LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact algHom_eq_self_of_mem_adjoin σ hS hm
  exact linearIndependent_pair_of_disjoint (disjoint_eigenspaces_of_ratAlgHom σ).symm
    hmem_neg hmem_pos hek hm0

end MoritaParityReflection

section SplittingPullbackWitnesses

/-- Concrete evaluation of `orientedDiagPullback 2` on $e \cdot p_1$ gives $2 X^4$. -/
theorem orientedDiagPullback_two_mul_eq :
    orientedDiagPullback 2
      (MvPolynomial.X (none : Option (Fin (2 - 1))) * MvPolynomial.X (some 0)) =
      (2 : ℚ) • (X : Polynomial ℚ) ^ 4 := by
  rw [map_mul, orientedDiagPullback_X_none, orientedDiagPullback_X_some]
  norm_num [Algebra.smul_def]
  ring

/-- Non-vanishing witness for `orientedDiagPullback 2` on the mixed monomial $e \cdot p_1$. -/
theorem orientedDiagPullback_two_mul_ne_zero :
    orientedDiagPullback 2
      (MvPolynomial.X (none : Option (Fin (2 - 1))) * MvPolynomial.X (some 0)) ≠ 0 := by
  rw [orientedDiagPullback_two_mul_eq, Algebra.smul_def]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 X_ne_zero)

/-- Linear independence witness over $\mathbb{Q}[X]$ under the parity reflection $X \mapsto -X$:
$(X, 1)$ is $\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_X_one_rat : LinearIndependent ℚ ![(X : Polynomial ℚ), 1] := by
  let σ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (-X)
  have he : σ X = -X := by simp [σ]
  have h1 : (1 : Polynomial ℚ) ∈ Algebra.adjoin ℚ (∅ : Set (Polynomial ℚ)) :=
    (Algebra.adjoin ℚ (∅ : Set (Polynomial ℚ))).one_mem
  have h := linearIndependent_odd_pow_of_parity σ odd_one he
    (pow_ne_zero 1 X_ne_zero) h1 one_ne_zero (fun _ hs ↦ False.elim hs)
  simpa using h

/-- Positive rational two-torsion cancellation witness: $2 \cdot X \ne 0$ in $\mathbb{Q}[X]$. -/
theorem two_smul_X_rat_ne_zero : (2 : ℚ) • (X : Polynomial ℚ) ≠ 0 :=
  mt (two_smul_eq_zero_iff (X : Polynomial ℚ)).mp X_ne_zero

/-- Characteristic-$2$ failure witness showing why rational coefficients are needed for
two-torsion cancellation: $2 \cdot 1 = 0$ in $\mathbb{Z}/2\mathbb{Z}$ while $1 \ne 0$. -/
theorem two_nsmul_one_zmod_two_eq_zero : (2 : ℕ) • (1 : ZMod 2) = 0 ∧ (1 : ZMod 2) ≠ 0 := by
  decide

end SplittingPullbackWitnesses

end PaperLib.AlgebraicTopology
