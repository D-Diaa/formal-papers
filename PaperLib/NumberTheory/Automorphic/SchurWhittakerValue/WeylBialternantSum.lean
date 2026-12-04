/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Weyl Character Sums, Jacobi Bialternants, and the Casselman–Shalika Root Factorization

This module develops the algebraic core of the Casselman–Shalika formula for unramified spherical
Whittaker functions on $\mathrm{GL}_n$, proved under standard Lean axioms. Expanding the spherical
vector in the Iwasawa intertwining basis indexed by $w \in S_n$ produces a Weyl-group sum whose
local factors arise from the Gindikin–Karpelevich intertwining operator on inversions of $w$ and
from the unipotent Jacquet integral on non-inversions of $w$. Reindexing positive root pairs
across inversions and non-inversions extracts the $w$-independent normalizing factor
$\prod_{0 \le p < r < n} (1 - q^{-1} \alpha_p / \alpha_r)$ and reduces the normalized $S_n$-sum to
Jacobi's bialternant quotient, identifying it with the Laurent Schur function on the regular Satake
locus and establishing unique polynomial continuation across all singular root hyperplanes.

## Main declarations

- `IsRegularSatake`, `vandermondeProd`, `weylDenominator`: regular Satake predicate,
  positive-root Vandermonde product, and Weyl denominator.
- `alternant_staircase_eq_vandermonde`, `eval_alternant_staircase_eq_prod`,
  `prod_sub_comp_perm`, `prod_one_sub_div_eq_inv_mul_vandermonde`: staircase alternant
  evaluation, Weyl sign transformation, and Weyl denominator factorization.
- `laurentSchur`, `weylCharacterSum`, `weylCharacterSum_diagram_eq_eval_schur`,
  `weylCharacterSum_eq_laurentSchur`: Laurent Schur evaluation and equality with the Weyl
  character sum on dominant coweights.
- `eq_diagramSchurPoly_of_eval_eq_weylCharacterSum`,
  `laurentSchur_one_diagram_eq_card_boundedSSYT`: unique polynomial continuation across root
  hyperplanes and specialization at $(1, \dots, 1)$.
- `csNormalizingFactor`, `csUnnormalizedWeylSum`, `prod_nonInvPairs_mul_prod_invPairs`,
  `csUnnormalizedWeylSum_eq_mul_laurentSchur`, `csUnnormalizedWeylSum_zero`: positive-root pair
  bijection, Casselman–Shalika factorization, and spherical evaluation at $0$.
- `weylCharacterSum_two_three_sym2`, `weylCharacterSum_one_two_four_adj`,
  `weylCharacterSum_not_eq_laurentSchur_of_not_injective`,
  `csUnnormalizedWeylSum_steinberg_six_three`: concrete rank-$2$ and rank-$3$ witnesses and
  sharpness on root collisions and Steinberg loci.

## References

- W. Casselman and J. Shalika (1980), *The unramified principal series of $p$-adic groups II:
  The Whittaker function*, Compos. Math. 41, 207–231 (Theorem 5.4).
- D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press, §§4.6–4.7.
- I. G. Macdonald (1995), *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University
  Press, Ch. I, §3.
-/

public section

namespace PaperLib.Automorphic.WeylBialternantSum

open Finset MvPolynomial

/-! ### 1. Regular Satake Tuples and Staircase Vandermonde Alternants -/

section RegularAndVandermonde

/-- A tuple `alpha : Fin n → K` over a field `K` is **regular Satake** if its entries are
pairwise distinct and all nonzero, placing `diag(alpha)` in the regular torus locus away from
all root hyperplanes `alpha i = alpha j`. -/
@[expose] def IsRegularSatake {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K) : Prop :=
  Function.Injective alpha ∧ ∀ i : Fin n, alpha i ≠ 0

theorem isRegularSatake_iff {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K) :
    IsRegularSatake alpha ↔ Function.Injective alpha ∧ ∀ i : Fin n, alpha i ≠ 0 :=
  Iff.rfl

/-- A regular Satake tuple has pairwise distinct coordinates. -/
theorem IsRegularSatake.injective {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h : IsRegularSatake alpha) : Function.Injective alpha :=
  h.1

/-- Every coordinate of a regular Satake tuple is nonzero. -/
theorem IsRegularSatake.ne_zero {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h : IsRegularSatake alpha) (i : Fin n) : alpha i ≠ 0 :=
  h.2 i

/-- Permuting a regular Satake tuple by an element of the Weyl group preserves regularity. -/
theorem IsRegularSatake.comp_perm {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h : IsRegularSatake alpha) (w : Equiv.Perm (Fin n)) :
    IsRegularSatake (alpha ∘ w) :=
  ⟨h.1.comp w.injective, fun i ↦ h.2 (w i)⟩

/-- The determinant character value `∏ i, alpha i` of a regular Satake tuple is nonzero. -/
theorem IsRegularSatake.prod_ne_zero {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h : IsRegularSatake alpha) : (∏ i : Fin n, alpha i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ h.2 i

/-- Every empty Satake tuple on `Fin 0` is regular. -/
theorem isRegularSatake_zero {K : Type*} [Field K] (alpha : Fin 0 → K) :
    IsRegularSatake alpha :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- On `Fin 1`, a Satake tuple is regular if and only if its single entry is nonzero. -/
theorem isRegularSatake_one_iff {K : Type*} [Field K] (alpha : Fin 1 → K) :
    IsRegularSatake alpha ↔ alpha 0 ≠ 0 := by
  refine ⟨fun h ↦ h.2 0, fun h0 ↦ ⟨fun i j _ ↦ Subsingleton.elim i j, fun i ↦ ?_⟩⟩
  rw [Subsingleton.elim i 0]
  exact h0

/-- The finite set of ordered positive root pairs `{(i, j) : Fin n × Fin n | i < j}`. -/
@[expose] def posRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2

@[simp]
theorem mem_posRootPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ posRootPairs n ↔ p.1 < p.2 := by
  simp only [posRootPairs, mem_filter, mem_univ, true_and]

/-- Reindexing a product over `posRootPairs n` as an iterated upper-triangular product. -/
theorem prod_posRootPairs_eq_prod_Ioi {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin n → Fin n → M) :
    (∏ p ∈ posRootPairs n, f p.1 p.2) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [posRootPairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_Ioi]

/-- The **positive-root Vandermonde product** `∏_{0 ≤ i < j < n} (alpha i - alpha j)`. -/
@[expose] def vandermondeProd {n : ℕ} {R : Type*} [CommRing R] (alpha : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (alpha i - alpha j)

/-- Unfolding formula for `vandermondeProd`. -/
theorem vandermondeProd_def {n : ℕ} {R : Type*} [CommRing R] (alpha : Fin n → R) :
    vandermondeProd alpha = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (alpha i - alpha j) :=
  rfl

/-- Any upper-triangular product on `Fin 1` is `1`. -/
private theorem prod_Ioi_fin_one {M : Type*} [CommMonoid M] (f : Fin 1 → Fin 1 → M) :
    (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, f i j) = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  exact absurd (Subsingleton.elim i j) hj.ne

/-- Any upper-triangular product on `Fin 2` reduces to the `(0, 1)` entry. -/
private theorem prod_Ioi_fin_two {M : Type*} [CommMonoid M] (f : Fin 2 → Fin 2 → M) :
    (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, f i j) = f 0 1 := by
  have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by ext j; fin_cases j <;> simp
  have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by ext j; fin_cases j <;> simp
  rw [Fin.prod_univ_two, h0, h1, prod_singleton, prod_empty, mul_one]

@[simp]
theorem vandermondeProd_zero {R : Type*} [CommRing R] (alpha : Fin 0 → R) :
    vandermondeProd alpha = 1 :=
  rfl

@[simp]
theorem vandermondeProd_one {R : Type*} [CommRing R] (alpha : Fin 1 → R) :
    vandermondeProd alpha = 1 :=
  prod_Ioi_fin_one _

/-- Explicit positive-root Vandermonde difference on `Fin 2`. -/
theorem vandermondeProd_two {R : Type*} [CommRing R] (alpha : Fin 2 → R) :
    vandermondeProd alpha = alpha 0 - alpha 1 :=
  prod_Ioi_fin_two _

/-- Reindexing an upper-triangular product along `Fin.rev` reverses the pair ordering. -/
private theorem prod_Ioi_rev_swap {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j.rev i.rev) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [← prod_posRootPairs_eq_prod_Ioi, ← prod_posRootPairs_eq_prod_Ioi]
  refine Finset.prod_nbij' (fun p ↦ (p.2.rev, p.1.rev)) (fun p ↦ (p.2.rev, p.1.rev))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun p _ ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
    (fun p _ ↦ Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2))
    (fun _ _ ↦ rfl)
  · rw [mem_posRootPairs] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · rw [mem_posRootPairs] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp

/-- **Staircase Vandermonde identity**: the staircase alternant `det (X_i ^ (n - 1 - j))` equals
the positive-root Vandermonde product `∏_{0 ≤ i < j < n} (X_i - X_j)`. -/
theorem alternant_staircase_eq_vandermonde (n : ℕ) (R : Type*) [CommRing R] :
    TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j) := by
  have hexp : (fun j : Fin n ↦ n - 1 - (j : ℕ)) = (fun j : Fin n ↦ (j : ℕ)) ∘ Fin.revPerm := by
    funext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hexp, TauCeti.alternant_comp_perm, ← TauCeti.rename_alternant,
    TauCeti.alternant_fin_val_eq_vandermonde]
  simp only [map_prod, map_sub, rename_X, Fin.revPerm_apply]
  exact prod_Ioi_rev_swap fun i j ↦ (X i : MvPolynomial (Fin n) R) - X j

/-- Evaluating the staircase alternant at `alpha` produces the positive-root Vandermonde product
`∏_{0 ≤ i < j < n} (alpha i - alpha j)`. -/
theorem eval_alternant_staircase_eq_prod {n : ℕ} {R : Type*} [CommRing R] (alpha : Fin n → R) :
    MvPolynomial.eval alpha (TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (alpha i - alpha j) := by
  rw [alternant_staircase_eq_vandermonde]
  simp only [map_prod, map_sub, eval_X]

/-- Evaluating the staircase alternant at `alpha` equals `vandermondeProd alpha`. -/
theorem eval_alternant_staircase {n : ℕ} {R : Type*} [CommRing R] (alpha : Fin n → R) :
    MvPolynomial.eval alpha (TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) =
      vandermondeProd alpha :=
  eval_alternant_staircase_eq_prod alpha

/-- **Weyl-group sign law for the positive-root Vandermonde product**, deduced directly from
antisymmetry of the staircase alternant (`TauCeti.rename_alternant`). -/
theorem prod_sub_comp_perm {n : ℕ} {R : Type*} [CommRing R] (alpha : Fin n → R)
    (w : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (alpha (w i) - alpha (w j))) =
      ((Equiv.Perm.sign w : ℤ) : R) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (alpha i - alpha j) := by
  have hw := eval_alternant_staircase_eq_prod (alpha ∘ w)
  simp only [Function.comp_apply] at hw
  rw [← hw, ← eval_alternant_staircase_eq_prod alpha, ← MvPolynomial.eval_rename,
    TauCeti.rename_alternant, Units.smul_def, zsmul_eq_mul,
    ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin n) R), map_mul, eval_C]

/-- Permutation sign law for `vandermondeProd`. -/
theorem vandermondeProd_comp_perm {n : ℕ} {R : Type*} [CommRing R] (alpha : Fin n → R)
    (w : Equiv.Perm (Fin n)) :
    vandermondeProd (alpha ∘ w) = ((Equiv.Perm.sign w : ℤ) : R) * vandermondeProd alpha :=
  prod_sub_comp_perm alpha w

/-- Over a domain, the positive-root Vandermonde product is nonzero if and only if `alpha` is
injective. -/
theorem prod_sub_ne_zero_iff_injective {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (alpha : Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (alpha i - alpha j)) ≠ 0 ↔ Function.Injective alpha := by
  rw [Finset.prod_ne_zero_iff]
  simp_rw [Finset.prod_ne_zero_iff, mem_univ, forall_true_left, mem_Ioi, sub_ne_zero]
  refine ⟨fun h i j hij ↦ ?_, fun hinj i j hij ↦ fun heq ↦ hij.ne (hinj heq)⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h i j hlt)
  · rfl
  · exact absurd hij.symm (h j i hgt)

/-- Over a domain, `vandermondeProd alpha ≠ 0` is equivalent to injectivity of `alpha`. -/
theorem vandermondeProd_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (alpha : Fin n → R) :
    vandermondeProd alpha ≠ 0 ↔ Function.Injective alpha :=
  prod_sub_ne_zero_iff_injective alpha

/-- The **Weyl denominator** `∏_{0 ≤ i < j < n} (1 - alpha j / alpha i)`. -/
@[expose] noncomputable def weylDenominator {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha j / alpha i)

/-- Unfolding formula for `weylDenominator`. -/
theorem weylDenominator_def {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K) :
    weylDenominator alpha = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha j / alpha i) :=
  rfl

@[simp]
theorem weylDenominator_zero {K : Type*} [Field K] (alpha : Fin 0 → K) :
    weylDenominator alpha = 1 :=
  rfl

@[simp]
theorem weylDenominator_one {K : Type*} [Field K] (alpha : Fin 1 → K) :
    weylDenominator alpha = 1 :=
  prod_Ioi_fin_one _

/-- **Weyl denominator factorization**: when every `alpha i` is nonzero, factoring `alpha i⁻¹`
out of the `n - 1 - i` factors `1 - alpha j / alpha i` expresses the Weyl denominator in terms
of the positive-root Vandermonde product. -/
theorem prod_one_sub_div_eq_inv_mul_vandermonde {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (h0 : ∀ i : Fin n, alpha i ≠ 0) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha j / alpha i)) =
      (∏ i : Fin n, alpha i ^ (n - 1 - (i : ℕ)))⁻¹ *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (alpha i - alpha j) := by
  have hinner : ∀ i : Fin n,
      (∏ j ∈ Finset.Ioi i, (1 - alpha j / alpha i)) =
        (alpha i ^ (n - 1 - (i : ℕ)))⁻¹ * ∏ j ∈ Finset.Ioi i, (alpha i - alpha j) := by
    intro i
    have hterm : ∀ j ∈ Finset.Ioi i,
        (1 - alpha j / alpha i) = (alpha i)⁻¹ * (alpha i - alpha j) := by
      intro j _
      have hi : alpha i ≠ 0 := h0 i
      field_simp [hi]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ioi,
      inv_pow]
  simp_rw [hinner]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- Factorization of `weylDenominator` via `vandermondeProd` for nonzero Satake tuples. -/
theorem weylDenominator_eq_inv_mul_vandermondeProd {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (h0 : ∀ i : Fin n, alpha i ≠ 0) :
    weylDenominator alpha =
      (∏ i : Fin n, alpha i ^ (n - 1 - (i : ℕ)))⁻¹ * vandermondeProd alpha :=
  prod_one_sub_div_eq_inv_mul_vandermonde h0

/-- For nonzero coordinates, `weylDenominator alpha ≠ 0` holds iff `alpha` is injective. -/
theorem weylDenominator_ne_zero_iff {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h0 : ∀ i : Fin n, alpha i ≠ 0) :
    weylDenominator alpha ≠ 0 ↔ Function.Injective alpha := by
  rw [weylDenominator_eq_inv_mul_vandermondeProd h0]
  have hpow : (∏ i : Fin n, alpha i ^ (n - 1 - (i : ℕ)))⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (h0 i))
  rw [mul_ne_zero_iff, and_iff_right hpow, vandermondeProd_ne_zero_iff]

/-- The Weyl denominator is nonvanishing on every regular Satake tuple. -/
theorem IsRegularSatake.weylDenominator_ne_zero {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (h : IsRegularSatake alpha) :
    weylDenominator alpha ≠ 0 :=
  (weylDenominator_ne_zero_iff h.2).mpr h.1

end RegularAndVandermonde

/-! ### 2. Dominant Coweight Shifts and Laurent Schur Evaluations -/

section LaurentSchur

/-- Minimum-entry shift `m(lam)` of a coweight `lam : Fin n → ℤ`: equal to `lam (n - 1)` when
`0 < n` and `0` when `n = 0`. -/
@[expose] def coweightShift {n : ℕ} (lam : Fin n → ℤ) : ℤ :=
  if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0

@[simp]
theorem coweightShift_zero_rank (lam : Fin 0 → ℤ) : coweightShift lam = 0 :=
  rfl

@[simp]
theorem coweightShift_zero_coweight (n : ℕ) : coweightShift (0 : Fin n → ℤ) = 0 := by
  simp only [coweightShift, Pi.zero_apply, dite_eq_ite, ite_self]

/-- Adding a constant integer `d` to every entry of `lam` shifts `coweightShift` by `d` when
`0 < n`. -/
theorem coweightShift_add_const {n : ℕ} (hn : 0 < n) (lam : Fin n → ℤ) (d : ℤ) :
    coweightShift (fun k ↦ d + lam k) = d + coweightShift lam := by
  simp only [coweightShift, hn, ↓reduceDIte]

/-- For an antitone coweight `lam`, `coweightShift lam` bounds every coordinate from below. -/
theorem coweightShift_le_of_antitone {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam)
    (k : Fin n) : coweightShift lam ≤ lam k := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [coweightShift, hn, ↓reduceDIte]
  exact hlam (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))

/-- Nonnegative shifted row-length coordinates `(lam k - coweightShift lam).toNat`. -/
@[expose] def shiftedRowLen {n : ℕ} (lam : Fin n → ℤ) (k : Fin n) : ℕ :=
  (lam k - coweightShift lam).toNat

@[simp]
theorem shiftedRowLen_zero_coweight (n : ℕ) (k : Fin n) :
    shiftedRowLen (0 : Fin n → ℤ) k = 0 := by
  simp only [shiftedRowLen, Pi.zero_apply, coweightShift_zero_coweight, sub_self, Int.toNat_zero]

/-- Shifting a coweight by a constant integer leaves `shiftedRowLen` invariant. -/
theorem shiftedRowLen_add_const {n : ℕ} (lam : Fin n → ℤ) (d : ℤ) :
    shiftedRowLen (fun k ↦ d + lam k) = shiftedRowLen lam := by
  funext k
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [shiftedRowLen, coweightShift_add_const hn]
  congr 1
  ring

/-- When `lam` is antitone, its shifted natural coordinates `shiftedRowLen lam` are antitone. -/
theorem antitone_shiftedRowLen_of_antitone {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    Antitone (shiftedRowLen lam) := by
  intro i j hij
  simp only [shiftedRowLen]
  exact Int.toNat_le_toNat (sub_le_sub_right (hlam hij) _)

/-- Associated Young diagram of at most `n` rows attached to a coweight `lam : Fin n → ℤ`. -/
@[expose] def coweightDiagram {n : ℕ} (lam : Fin n → ℤ) : YoungDiagram :=
  if h : ∀ i j : Fin n, i ≤ j → shiftedRowLen lam j ≤ shiftedRowLen lam i then
    YoungDiagram.ofRowLensFin (shiftedRowLen lam) (fun ⦃i j⦄ hij ↦ h i j hij)
  else
    ⊥

/-- `coweightDiagram lam` always has at most `n` rows. -/
theorem colLen_zero_coweightDiagram_le {n : ℕ} (lam : Fin n → ℤ) :
    (coweightDiagram lam).colLen 0 ≤ n := by
  rw [coweightDiagram]
  split_ifs with h
  · exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  · have hbot : (⊥ : YoungDiagram).colLen 0 = 0 :=
      Nat.eq_zero_of_not_pos fun hp ↦
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr hp)
    rw [hbot]
    exact Nat.zero_le n

/-- For an antitone coweight `lam`, row `k` of `coweightDiagram lam` is `shiftedRowLen lam k`. -/
theorem rowLen_coweightDiagram_of_antitone {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam)
    (k : Fin n) :
    (coweightDiagram lam).rowLen k = shiftedRowLen lam k := by
  rw [coweightDiagram]
  split_ifs with h
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ k
  · exact absurd (fun i j hij ↦ antitone_shiftedRowLen_of_antitone hlam hij) h

/-- Decomposition of an antitone coweight `lam` into its scalar shift plus Young diagram rows. -/
theorem coweight_eq_shift_add_rowLen {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam)
    (k : Fin n) :
    lam k = coweightShift lam + ((coweightDiagram lam).rowLen k : ℤ) := by
  rw [rowLen_coweightDiagram_of_antitone hlam k, shiftedRowLen]
  have hle : 0 ≤ lam k - coweightShift lam := sub_nonneg.mpr (coweightShift_le_of_antitone hlam k)
  rw [Int.toNat_of_nonneg hle]
  ring

@[simp]
theorem coweightDiagram_zero (n : ℕ) : coweightDiagram (0 : Fin n → ℤ) = ⊥ := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have hbot : (⊥ : YoungDiagram).rowLen i = 0 :=
    Nat.eq_zero_of_not_pos fun hp ↦
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
  rw [hbot]
  by_cases hi : i < n
  · have hk := rowLen_coweightDiagram_of_antitone (n := n) (lam := 0)
      (fun _ _ _ ↦ le_rfl) ⟨i, hi⟩
    simpa only [shiftedRowLen_zero_coweight] using hk
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le
      ((colLen_zero_coweightDiagram_le (0 : Fin n → ℤ)).trans (Nat.not_lt.mp hi))

/-- Shifting a coweight by an integer `d` leaves `coweightDiagram` unchanged. -/
theorem coweightDiagram_add_const {n : ℕ} (lam : Fin n → ℤ) (d : ℤ) :
    coweightDiagram (fun k ↦ d + lam k) = coweightDiagram lam := by
  simp only [coweightDiagram, shiftedRowLen_add_const]

/-- **Laurent Schur evaluation** `s_lam(alpha) = (∏ i, alpha i)^m(lam) * s_{μ(lam)}(alpha)`
extending polynomial Schur functions to dominant integer coweights `lam : Fin n → ℤ`. -/
@[expose] noncomputable def laurentSchur {n : ℕ} {K : Type*} [Field K]
    (alpha : Fin n → K) (lam : Fin n → ℤ) : K :=
  (∏ i : Fin n, alpha i) ^ coweightShift lam *
    MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K (coweightDiagram lam))

/-- Unfolding formula for `laurentSchur`. -/
theorem laurentSchur_def {n : ℕ} {K : Type*} [Field K]
    (alpha : Fin n → K) (lam : Fin n → ℤ) :
    laurentSchur alpha lam =
      (∏ i : Fin n, alpha i) ^ coweightShift lam *
        MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K (coweightDiagram lam)) :=
  rfl

@[simp]
theorem laurentSchur_zero_rank {K : Type*} [Field K] (alpha : Fin 0 → K) (lam : Fin 0 → ℤ) :
    laurentSchur alpha lam = 1 := by
  have hbot : coweightDiagram lam = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    have hb : (⊥ : YoungDiagram).rowLen i = 0 :=
      Nat.eq_zero_of_not_pos fun hp ↦
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
    rw [hb]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le
      ((colLen_zero_coweightDiagram_le lam).trans (Nat.zero_le i))
  simp only [laurentSchur, coweightShift_zero_rank, zpow_zero, hbot, TauCeti.diagramSchurPoly_bot,
    map_one, mul_one]

@[simp]
theorem laurentSchur_zero_coweight {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K) :
    laurentSchur alpha 0 = 1 := by
  simp only [laurentSchur, coweightShift_zero_coweight, zpow_zero, coweightDiagram_zero,
    TauCeti.diagramSchurPoly_bot, map_one, mul_one]

/-- `laurentSchur` is symmetric under permuting the Satake parameters `alpha` by `S_n`. -/
theorem laurentSchur_comp_perm {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K)
    (lam : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    laurentSchur (alpha ∘ w) lam = laurentSchur alpha lam := by
  rw [laurentSchur, laurentSchur]
  have hprod : (∏ i : Fin n, (alpha ∘ w) i) = ∏ i : Fin n, alpha i :=
    Equiv.prod_comp w alpha
  have heval : MvPolynomial.eval (alpha ∘ w)
      (TauCeti.diagramSchurPoly n K (coweightDiagram lam)) =
      MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K (coweightDiagram lam)) := by
    rw [← MvPolynomial.eval_rename,
      TauCeti.isSymmetric_diagramSchurPoly n K (coweightDiagram lam) w]
  rw [hprod, heval]

/-- Determinant-twist shift equivariance of `laurentSchur` for nonzero Satake tuples. -/
theorem laurentSchur_add_const {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h0 : ∀ i : Fin n, alpha i ≠ 0) (lam : Fin n → ℤ) (d : ℤ) :
    laurentSchur alpha (fun k ↦ d + lam k) =
      (∏ i : Fin n, alpha i) ^ d * laurentSchur alpha lam := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [laurentSchur_zero_rank, Finset.univ_eq_empty, prod_empty, one_zpow, mul_one]
  · simp only [laurentSchur, coweightShift_add_const hn, coweightDiagram_add_const]
    have hp : (∏ i : Fin n, alpha i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ h0 i
    rw [zpow_add₀ hp, mul_assoc]

/-- For EVERY `alpha : Fin n → K` (including singular tuples with repeated or zero entries) and
every Young diagram `μ` with `μ.colLen 0 ≤ n`, `laurentSchur` on `k ↦ (μ.rowLen k : ℤ)` agrees
with evaluating the polynomial `TauCeti.diagramSchurPoly n K μ`. -/
theorem laurentSchur_diagram_eq_eval_schur {n : ℕ} {K : Type*} [Field K]
    (alpha : Fin n → K) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    laurentSchur alpha (fun k : Fin n ↦ (μ.rowLen k : ℤ)) =
      MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K μ) := by
  set lam : Fin n → ℤ := fun k ↦ (μ.rowLen k : ℤ)
  have hlam : Antitone lam := fun i j hij ↦ Int.ofNat_le.mpr (μ.rowLen_anti i j hij)
  set c : ℕ := if 0 < n then μ.rowLen (n - 1) else 0
  have hshift : coweightShift lam = (c : ℤ) := by
    dsimp only [coweightShift, c, lam]
    split_ifs with hn
    · rfl
    · rfl
  have hrow : ∀ j < n, μ.rowLen j = (coweightDiagram lam).rowLen j + c := by
    intro j hj
    have h1 := coweight_eq_shift_add_rowLen hlam ⟨j, hj⟩
    rw [hshift] at h1
    change (μ.rowLen j : ℤ) = (c : ℤ) + ((coweightDiagram lam).rowLen j : ℤ) at h1
    omega
  have hpoly := TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add K
    (colLen_zero_coweightDiagram_le lam) hμ hrow
  rw [laurentSchur, hshift, zpow_natCast, hpoly, map_mul, map_pow, map_prod]
  simp only [eval_X]

/-- For nonzero coordinates, `laurentSchur` on a shifted Young diagram `m + μ.rowLen k` equals
`(∏ i, alpha i)^m` times `eval alpha (diagramSchurPoly n K μ)`. -/
theorem laurentSchur_shift_diagram_eq {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h0 : ∀ i : Fin n, alpha i ≠ 0) (m : ℤ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    laurentSchur alpha (fun k : Fin n ↦ m + (μ.rowLen k : ℤ)) =
      (∏ i : Fin n, alpha i) ^ m *
        MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K μ) := by
  rw [laurentSchur_add_const h0, laurentSchur_diagram_eq_eval_schur alpha μ hμ]

end LaurentSchur

/-! ### 3. Weyl Character Sums, Jacobi Bialternants, and Removable Singularities -/

section WeylCharacterSum

/-- **Weyl character sum** over `w ∈ S_n` on integer coweights `lam : Fin n → ℤ`:
`∑_{w ∈ S_n} (∏_k alpha(w k)^{lam k}) / ∏_{i < j} (1 - alpha(w j) / alpha(w i))`. -/
@[expose] noncomputable def weylCharacterSum {n : ℕ} {K : Type*} [Field K]
    (alpha : Fin n → K) (lam : Fin n → ℤ) : K :=
  ∑ w : Equiv.Perm (Fin n),
    (∏ k : Fin n, alpha (w k) ^ (lam k)) /
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i)))

/-- Unfolding formula for `weylCharacterSum`. -/
theorem weylCharacterSum_def {n : ℕ} {K : Type*} [Field K]
    (alpha : Fin n → K) (lam : Fin n → ℤ) :
    weylCharacterSum alpha lam =
      ∑ w : Equiv.Perm (Fin n),
        (∏ k : Fin n, alpha (w k) ^ (lam k)) /
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i))) :=
  rfl

@[simp]
theorem weylCharacterSum_zero_rank {K : Type*} [Field K] (alpha : Fin 0 → K) (lam : Fin 0 → ℤ) :
    weylCharacterSum alpha lam = 1 := by
  rw [weylCharacterSum, Finset.univ_unique, sum_singleton]
  have hnum : (∏ k : Fin 0, alpha ((default : Equiv.Perm (Fin 0)) k) ^ lam k) = 1 := rfl
  have hden : (∏ i : Fin 0, ∏ j ∈ Finset.Ioi i,
      (1 - alpha ((default : Equiv.Perm (Fin 0)) j) /
        alpha ((default : Equiv.Perm (Fin 0)) i))) = 1 := rfl
  rw [hnum, hden, div_one]

/-- Rank-`1` evaluation of `weylCharacterSum`. -/
theorem weylCharacterSum_one_rank {K : Type*} [Field K] (alpha : Fin 1 → K) (lam : Fin 1 → ℤ) :
    weylCharacterSum alpha lam = alpha 0 ^ lam 0 := by
  rw [weylCharacterSum, Finset.univ_unique, sum_singleton]
  have hden : (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i,
      (1 - alpha ((default : Equiv.Perm (Fin 1)) j) /
        alpha ((default : Equiv.Perm (Fin 1)) i))) = 1 :=
    prod_Ioi_fin_one _
  rw [hden, div_one, Fin.prod_univ_one, Subsingleton.elim ((default : Equiv.Perm (Fin 1)) 0) 0]

/-- Permuting `alpha` by an element of `S_n` leaves `weylCharacterSum` invariant. -/
theorem weylCharacterSum_comp_perm {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K)
    (lam : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    weylCharacterSum (alpha ∘ σ) lam = weylCharacterSum alpha lam := by
  rw [weylCharacterSum, weylCharacterSum]
  refine Equiv.sum_comp (Equiv.mulLeft σ) fun u ↦
    (∏ k : Fin n, alpha (u k) ^ (lam k)) /
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (u j) / alpha (u i)))

/-- Determinant-twist shift equivariance of `weylCharacterSum` for nonzero Satake tuples. -/
theorem weylCharacterSum_add_const {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (h0 : ∀ i : Fin n, alpha i ≠ 0) (lam : Fin n → ℤ) (m : ℤ) :
    weylCharacterSum alpha (fun k ↦ m + lam k) =
      (∏ i : Fin n, alpha i) ^ m * weylCharacterSum alpha lam := by
  rw [weylCharacterSum, weylCharacterSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hnum : (∏ k : Fin n, alpha (w k) ^ (m + lam k)) =
      (∏ i : Fin n, alpha i) ^ m * ∏ k : Fin n, alpha (w k) ^ lam k := by
    have hpow : ∀ k : Fin n, alpha (w k) ^ (m + lam k) =
        alpha (w k) ^ m * alpha (w k) ^ lam k :=
      fun k ↦ zpow_add₀ (h0 (w k)) m (lam k)
    simp_rw [hpow, Finset.prod_mul_distrib]
    congr 1
    rw [Equiv.prod_comp w fun i ↦ alpha i ^ m, Finset.prod_zpow]
  rw [hnum, mul_div_assoc]

/-- Square of a cast permutation sign in any commutative ring is `1`. -/
private theorem intCast_sign_mul_self {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (w : Equiv.Perm σ) :
    ((Equiv.Perm.sign w : ℤ) : R) * ((Equiv.Perm.sign w : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- **Single-chamber summand reduction**: for a regular Satake tuple `alpha`, clearing the
staircase powers in the `w`-denominator rewrites the `w`-summand of `weylCharacterSum alpha lam`
with common Vandermonde denominator `eval alpha (alternant staircase)`. -/
theorem weylCharacterSum_term_eq {n : ℕ} {K : Type*} [Field K] {alpha : Fin n → K}
    (hreg : IsRegularSatake alpha) (lam : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    (∏ k : Fin n, alpha (w k) ^ (lam k)) /
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i))) =
      ((Equiv.Perm.sign w : ℤ) : K) *
        (∏ k : Fin n, alpha (w k) ^ (lam k + ((n - 1 - (k : ℕ) : ℕ) : ℤ))) /
        MvPolynomial.eval alpha
          (TauCeti.alternant (Fin n) K (fun j : Fin n ↦ n - 1 - (j : ℕ))) := by
  have hw0 : ∀ k : Fin n, (alpha ∘ w) k ≠ 0 := fun k ↦ hreg.2 (w k)
  have hden0 := prod_one_sub_div_eq_inv_mul_vandermonde (alpha := alpha ∘ w) hw0
  simp only [Function.comp_apply] at hden0
  rw [hden0, prod_sub_comp_perm alpha w, ← eval_alternant_staircase_eq_prod alpha]
  set Δ : K := MvPolynomial.eval alpha
    (TauCeti.alternant (Fin n) K (fun j : Fin n ↦ n - 1 - (j : ℕ))) with hΔ_def
  set P : K := ∏ k : Fin n, alpha (w k) ^ (n - 1 - (k : ℕ))
  set N : K := ∏ k : Fin n, alpha (w k) ^ lam k
  set s : K := ((Equiv.Perm.sign w : ℤ) : K)
  have hΔ : Δ ≠ 0 := by
    rw [hΔ_def, eval_alternant_staircase]
    exact (vandermondeProd_ne_zero_iff alpha).mpr hreg.1
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hreg.2 (w k))
  have hs : s * s = 1 := intCast_sign_mul_self w
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hs
    exact zero_ne_one hs
  have hNP : N * P = ∏ k : Fin n, alpha (w k) ^ (lam k + ((n - 1 - (k : ℕ) : ℕ) : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [zpow_add₀ (hreg.2 (w k)), zpow_natCast]
  rw [← hNP]
  have hden : P⁻¹ * (s * Δ) ≠ 0 := mul_ne_zero (inv_ne_zero hP) (mul_ne_zero hs_ne hΔ)
  rw [div_eq_iff hden, div_mul_eq_mul_div, eq_div_iff hΔ]
  have hPinv : P * P⁻¹ = 1 := mul_inv_cancel₀ hP
  linear_combination -(N * Δ) * hPinv - N * P * P⁻¹ * Δ * hs

/-- **Weyl character sum = Schur polynomial on Young diagrams**: for regular Satake `alpha` and
any Young diagram `μ` with `μ.colLen 0 ≤ n`, `weylCharacterSum` on the row lengths of `μ` equals
`eval alpha (TauCeti.diagramSchurPoly n K μ)`. -/
theorem weylCharacterSum_diagram_eq_eval_schur {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (hreg : IsRegularSatake alpha)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    weylCharacterSum alpha (fun k : Fin n ↦ (μ.rowLen k : ℤ)) =
      MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K μ) := by
  rw [weylCharacterSum]
  have hterms : ∀ w : Equiv.Perm (Fin n),
      (∏ k : Fin n, alpha (w k) ^ (μ.rowLen k : ℤ)) /
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i))) =
        ((Equiv.Perm.sign w : ℤ) : K) *
          (∏ k : Fin n, alpha (w k) ^ (μ.betaNumber n k)) *
          (MvPolynomial.eval alpha
            (TauCeti.alternant (Fin n) K (fun j : Fin n ↦ n - 1 - (j : ℕ))))⁻¹ := by
    intro w
    rw [weylCharacterSum_term_eq hreg _ w, div_eq_mul_inv]
    congr 2
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hbeta : ((μ.rowLen k : ℤ) + ((n - 1 - (k : ℕ) : ℕ) : ℤ)) =
        (μ.betaNumber n k : ℤ) := by
      rw [YoungDiagram.betaNumber_def, Nat.cast_add]
    rw [hbeta, zpow_natCast]
  simp_rw [hterms, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hnum : (∑ w : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign w : ℤ) : K) * ∏ k : Fin n, alpha (w k) ^ (μ.betaNumber n k)) =
      MvPolynomial.eval alpha (TauCeti.alternant (Fin n) K fun j ↦ μ.betaNumber n j) := by
    rw [TauCeti.alternant_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul,
      ← map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin n) K), map_mul, eval_C, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_pow, eval_X]
  have hbialt := congrArg (MvPolynomial.eval alpha)
    (TauCeti.diagramSchurPoly_mul_alternant (R := K) n μ hμ)
  rw [map_mul] at hbialt
  have hΔ : MvPolynomial.eval alpha
      (TauCeti.alternant (Fin n) K (fun j : Fin n ↦ n - 1 - (j : ℕ))) ≠ 0 := by
    rw [eval_alternant_staircase]
    exact (vandermondeProd_ne_zero_iff alpha).mpr hreg.1
  rw [hnum, ← hbialt, mul_div_cancel_right₀ _ hΔ]

/-- **Weyl character sum on shifted Young diagrams**: for regular Satake `alpha`, integer `m`,
and `μ.colLen 0 ≤ n`, shifting row lengths by `m` multiplies the Schur value by
`(∏ i, alpha i)^m`. -/
theorem weylCharacterSum_shift_diagram_eq {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (hreg : IsRegularSatake alpha) (m : ℤ)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    weylCharacterSum alpha (fun k : Fin n ↦ m + (μ.rowLen k : ℤ)) =
      (∏ i : Fin n, alpha i) ^ m *
        MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K μ) := by
  rw [weylCharacterSum_add_const hreg.2, weylCharacterSum_diagram_eq_eval_schur hreg μ hμ]

/-- **Main Weyl–Bialternant Identity**: for every regular Satake tuple `alpha` and every dominant
(antitone) integer coweight `lam : Fin n → ℤ`, the Weyl character sum equals `laurentSchur`. -/
theorem weylCharacterSum_eq_laurentSchur {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (hreg : IsRegularSatake alpha)
    {lam : Fin n → ℤ} (hlam : Antitone lam) :
    weylCharacterSum alpha lam = laurentSchur alpha lam := by
  have hdecomp : lam = fun k : Fin n ↦
      coweightShift lam + ((coweightDiagram lam).rowLen k : ℤ) :=
    funext (coweight_eq_shift_add_rowLen hlam)
  conv_lhs => rw [hdecomp]
  rw [weylCharacterSum_shift_diagram_eq hreg (coweightShift lam) (coweightDiagram lam)
    (colLen_zero_coweightDiagram_le lam), ← laurentSchur_def]

/-- **Weyl denominator sum identity**: on regular Satake tuples, `weylCharacterSum alpha 0 = 1`. -/
theorem weylCharacterSum_zero {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (hreg : IsRegularSatake alpha) :
    weylCharacterSum alpha 0 = 1 := by
  rw [weylCharacterSum_eq_laurentSchur hreg (fun _ _ _ ↦ le_rfl), laurentSchur_zero_coweight]

/-- **Removable singularity and unique polynomial continuation**: over an infinite field `K`,
`TauCeti.diagramSchurPoly n K μ` is the unique multivariate polynomial agreeing with
`weylCharacterSum` on the Zariski-open regular Satake locus `IsRegularSatake`. -/
theorem eq_diagramSchurPoly_of_eval_eq_weylCharacterSum {n : ℕ} {K : Type*} [Field K]
    [Infinite K] {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {P : MvPolynomial (Fin n) K}
    (hP : ∀ alpha : Fin n → K, IsRegularSatake alpha →
      MvPolynomial.eval alpha P = weylCharacterSum alpha (fun k : Fin n ↦ (μ.rowLen k : ℤ))) :
    P = TauCeti.diagramSchurPoly n K μ := by
  set F : MvPolynomial (Fin n) K :=
    (∏ i : Fin n, X i) * TauCeti.alternant (Fin n) K (fun j : Fin n ↦ n - 1 - (j : ℕ))
  have hF_ne : F ≠ 0 := by
    refine mul_ne_zero ?_ (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase n))
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i
  have hprod_zero : (P - TauCeti.diagramSchurPoly n K μ) * F = 0 := by
    refine MvPolynomial.funext fun alpha ↦ ?_
    rw [map_zero]
    by_cases hreg : IsRegularSatake alpha
    · rw [map_mul, map_sub, hP alpha hreg,
        weylCharacterSum_diagram_eq_eval_schur hreg μ hμ, sub_self, zero_mul]
    · rw [isRegularSatake_iff, not_and_or] at hreg
      rw [map_mul]
      rcases hreg with hnotinj | hnotne
      · have hv : MvPolynomial.eval alpha
            (TauCeti.alternant (Fin n) K (fun j : Fin n ↦ n - 1 - (j : ℕ))) = 0 := by
          rw [eval_alternant_staircase]
          exact not_ne_iff.mp ((vandermondeProd_ne_zero_iff alpha).not.mpr hnotinj)
        simp only [F, map_mul, hv, mul_zero]
      · push Not at hnotne
        obtain ⟨i₀, hi₀⟩ := hnotne
        have hp0 : MvPolynomial.eval alpha (∏ i : Fin n, (X i : MvPolynomial (Fin n) K)) = 0 := by
          rw [map_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [eval_X, hi₀])
        simp only [F, map_mul, hp0, zero_mul, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_right hF_ne)

/-- **Weyl dimension specialization at `(1, …, 1)`**: evaluating the removable-singularity
continuation `laurentSchur` of a Young diagram `μ` (`μ.colLen 0 ≤ n`) at the singular all-ones
point counts bounded semistandard tableaux `TauCeti.BoundedSSYT n μ`. -/
theorem laurentSchur_one_diagram_eq_card_boundedSSYT {n : ℕ} {K : Type*} [Field K]
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    laurentSchur (fun _ : Fin n ↦ (1 : K)) (fun k : Fin n ↦ (μ.rowLen k : ℤ)) =
      (Nat.card (TauCeti.BoundedSSYT n μ) : K) := by
  rw [laurentSchur_diagram_eq_eval_schur _ μ hμ,
    TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT]

end WeylCharacterSum

/-! ### 4. Casselman–Shalika Positive-Root Bijection and Unnormalized Spherical Weyl Sum -/

section CasselmanShalika

/-- Positive root pairs `(i, j)` (`i < j`) that are **non-inversions** of `w` (`w i < w j`). -/
@[expose] def nonInvPairs {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (posRootPairs n).filter fun p ↦ w p.1 < w p.2

@[simp]
theorem mem_nonInvPairs {n : ℕ} {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ nonInvPairs w ↔ p.1 < p.2 ∧ w p.1 < w p.2 := by
  simp only [nonInvPairs, mem_filter, mem_posRootPairs]

/-- Positive root pairs `(i, j)` (`i < j`) that are **inversions** of `w` (`w j < w i`). -/
@[expose] def invPairs {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (posRootPairs n).filter fun p ↦ w p.2 < w p.1

@[simp]
theorem mem_invPairs {n : ℕ} {w : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ invPairs w ↔ p.1 < p.2 ∧ w p.2 < w p.1 := by
  simp only [invPairs, mem_filter, mem_posRootPairs]

/-- Non-inversions and inversions of `w` are disjoint. -/
theorem disjoint_nonInvPairs_invPairs {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Disjoint (nonInvPairs w) (invPairs w) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_nonInvPairs] at hp₁
  rw [mem_invPairs] at hp₂
  exact lt_asymm hp₁.2 hp₂.2

/-- Every positive root pair is either a non-inversion or an inversion of `w`. -/
theorem nonInvPairs_union_invPairs {n : ℕ} (w : Equiv.Perm (Fin n)) :
    nonInvPairs w ∪ invPairs w = posRootPairs n := by
  ext p
  simp only [mem_union, mem_nonInvPairs, mem_invPairs, mem_posRootPairs]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hlt ↦ ?_⟩
  have hne : w p.1 ≠ w p.2 := fun heq ↦ hlt.ne (w.injective heq)
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact Or.inl ⟨hlt, h1⟩
  · exact Or.inr ⟨hlt, h2⟩

/-- **Positive-root pair bijection**: mapping `(i, j) ∈ posRootPairs n` to
`(min (w i) (w j), max (w i) (w j))` bijects `nonInvPairs w ⊔ invPairs w` onto `posRootPairs n`,
combining non-inversion and inversion products into the full `w`-independent upper-triangular
product. -/
theorem prod_nonInvPairs_mul_prod_invPairs {n : ℕ} {M : Type*} [CommMonoid M]
    (g : Fin n → Fin n → M) (w : Equiv.Perm (Fin n)) :
    (∏ x ∈ nonInvPairs w, g (w x.1) (w x.2)) * (∏ x ∈ invPairs w, g (w x.2) (w x.1)) =
      ∏ p : Fin n, ∏ r ∈ Finset.Ioi p, g p r := by
  have hnon : (∏ x ∈ nonInvPairs w, g (w x.1) (w x.2)) =
      ∏ x ∈ nonInvPairs w, g (min (w x.1) (w x.2)) (max (w x.1) (w x.2)) := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hlt := (mem_nonInvPairs.mp hx).2
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
  have hinv : (∏ x ∈ invPairs w, g (w x.2) (w x.1)) =
      ∏ x ∈ invPairs w, g (min (w x.1) (w x.2)) (max (w x.1) (w x.2)) := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hlt := (mem_invPairs.mp hx).2
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
  rw [hnon, hinv, ← Finset.prod_union (disjoint_nonInvPairs_invPairs w),
    nonInvPairs_union_invPairs w, ← prod_posRootPairs_eq_prod_Ioi]
  refine Finset.prod_nbij'
    (fun x ↦ (min (w x.1) (w x.2), max (w x.1) (w x.2)))
    (fun y ↦ (min (w.symm y.1) (w.symm y.2), max (w.symm y.1) (w.symm y.2)))
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_posRootPairs] at hx ⊢
    have hne : w x.1 ≠ w x.2 := fun h ↦ hx.ne (w.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · rwa [min_eq_left h1.le, max_eq_right h1.le]
    · rwa [min_eq_right h2.le, max_eq_left h2.le]
  · rw [mem_posRootPairs] at hy ⊢
    have hne : w.symm y.1 ≠ w.symm y.2 := fun h ↦ hy.ne (w.symm.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · rwa [min_eq_left h1.le, max_eq_right h1.le]
    · rwa [min_eq_right h2.le, max_eq_left h2.le]
  · rw [mem_posRootPairs] at hx
    have hne : w x.1 ≠ w x.2 := fun h ↦ hx.ne (w.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · simp only [min_eq_left h1.le, max_eq_right h1.le, Equiv.symm_apply_apply,
        min_eq_left hx.le, max_eq_right hx.le]
    · simp only [min_eq_right h2.le, max_eq_left h2.le, Equiv.symm_apply_apply,
        min_eq_right hx.le, max_eq_left hx.le]
  · rw [mem_posRootPairs] at hy
    have hne : w.symm y.1 ≠ w.symm y.2 := fun h ↦ hy.ne (w.symm.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · simp only [min_eq_left h1.le, max_eq_right h1.le, Equiv.apply_symm_apply,
        min_eq_left hy.le, max_eq_right hy.le]
    · simp only [min_eq_right h2.le, max_eq_left h2.le, Equiv.apply_symm_apply,
        min_eq_right hy.le, max_eq_left hy.le]

/-- **Casselman–Shalika spherical normalizing factor**
`∏_{0 ≤ p < r < n} (1 - qInv * alpha p / alpha r)`, equal to the unnormalized spherical
Whittaker value $W^\circ(1)$ on regular Satake parameters. -/
@[expose] noncomputable def csNormalizingFactor {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) : K :=
  ∏ p : Fin n, ∏ r ∈ Finset.Ioi p, (1 - qInv * alpha p / alpha r)

/-- Unfolding formula for `csNormalizingFactor`. -/
theorem csNormalizingFactor_def {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) :
    csNormalizingFactor qInv alpha =
      ∏ p : Fin n, ∏ r ∈ Finset.Ioi p, (1 - qInv * alpha p / alpha r) :=
  rfl

@[simp]
theorem csNormalizingFactor_zero_rank {K : Type*} [Field K] (qInv : K) (alpha : Fin 0 → K) :
    csNormalizingFactor qInv alpha = 1 :=
  rfl

@[simp]
theorem csNormalizingFactor_one_rank {K : Type*} [Field K] (qInv : K) (alpha : Fin 1 → K) :
    csNormalizingFactor qInv alpha = 1 :=
  prod_Ioi_fin_one _

@[simp]
theorem csNormalizingFactor_zero_qInv {n : ℕ} {K : Type*} [Field K] (alpha : Fin n → K) :
    csNormalizingFactor 0 alpha = 1 := by
  simp only [csNormalizingFactor, zero_mul, zero_div, sub_zero, prod_const_one]

/-- Explicit rank-`2` formula for `csNormalizingFactor`. -/
theorem csNormalizingFactor_two_rank {K : Type*} [Field K] (qInv : K) (alpha : Fin 2 → K) :
    csNormalizingFactor qInv alpha = 1 - qInv * alpha 0 / alpha 1 :=
  prod_Ioi_fin_two _

/-- Local Casselman–Shalika factor over non-inversions `(i, j) ∈ nonInvPairs w`:
`∏_{i < j, w i < w j} (1 - qInv * alpha (w i) / alpha (w j)) / (1 - alpha (w j) / alpha (w i))`. -/
@[expose] noncomputable def csNonInversionFactor {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) (w : Equiv.Perm (Fin n)) : K :=
  ∏ x ∈ nonInvPairs w,
    (1 - qInv * alpha (w x.1) / alpha (w x.2)) / (1 - alpha (w x.2) / alpha (w x.1))

/-- Local Gindikin–Karpelevich intertwining factor over inversions `(i, j) ∈ invPairs w`:
`∏_{i < j, w j < w i} (1 - qInv * alpha (w j) / alpha (w i)) / (1 - alpha (w j) / alpha (w i))`. -/
@[expose] noncomputable def csInversionFactor {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) (w : Equiv.Perm (Fin n)) : K :=
  ∏ x ∈ invPairs w,
    (1 - qInv * alpha (w x.2) / alpha (w x.1)) / (1 - alpha (w x.2) / alpha (w x.1))

/-- Unfolding formula for `csInversionFactor`. -/
theorem csInversionFactor_def {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) (w : Equiv.Perm (Fin n)) :
    csInversionFactor qInv alpha w =
      ∏ x ∈ invPairs w,
        (1 - qInv * alpha (w x.2) / alpha (w x.1)) / (1 - alpha (w x.2) / alpha (w x.1)) :=
  rfl

/-- **Weyl-independent numerator collapse**: for every `w ∈ S_n`, multiplying the non-inversion
and inversion local factors produces `csNormalizingFactor qInv alpha` divided by the `w`-permuted
Weyl denominator, unconditionally over any field `K`. -/
theorem csLocalFactor_mul_eq {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) (w : Equiv.Perm (Fin n)) :
    csNonInversionFactor qInv alpha w * csInversionFactor qInv alpha w =
      csNormalizingFactor qInv alpha /
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i))) := by
  rw [csNonInversionFactor, csInversionFactor, Finset.prod_div_distrib, Finset.prod_div_distrib,
    div_mul_div_comm]
  have hnum := prod_nonInvPairs_mul_prod_invPairs
    (fun p r : Fin n ↦ 1 - qInv * alpha p / alpha r) w
  have hden :
      (∏ x ∈ nonInvPairs w, (1 - alpha (w x.2) / alpha (w x.1))) *
        (∏ x ∈ invPairs w, (1 - alpha (w x.2) / alpha (w x.1))) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i)) := by
    rw [← Finset.prod_union (disjoint_nonInvPairs_invPairs w), nonInvPairs_union_invPairs w]
    exact prod_posRootPairs_eq_prod_Ioi fun i j ↦ 1 - alpha (w j) / alpha (w i)
  rw [hnum, hden, ← csNormalizingFactor_def]

/-- Equivalent three-product Iwasawa–Jacquet form of `csLocalFactor_mul_eq` separating the
non-inversion Whittaker numerator, Gindikin–Karpelevich inversion ratio, and non-inversion
denominator. -/
theorem csThreeProduct_eq {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) (w : Equiv.Perm (Fin n)) :
    (∏ x ∈ nonInvPairs w, (1 - qInv * alpha (w x.1) / alpha (w x.2))) *
      (∏ x ∈ invPairs w,
        (1 - qInv * alpha (w x.2) / alpha (w x.1)) / (1 - alpha (w x.2) / alpha (w x.1))) *
      (∏ x ∈ nonInvPairs w, (1 - alpha (w x.2) / alpha (w x.1)))⁻¹ =
      csNormalizingFactor qInv alpha /
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i))) := by
  rw [← csLocalFactor_mul_eq qInv alpha w, ← csInversionFactor_def, csNonInversionFactor,
    Finset.prod_div_distrib, div_eq_mul_inv]
  ring

/-- **Unnormalized Casselman–Shalika spherical Weyl sum** summing the local non-inversion and
inversion factors weighted by `∏_k alpha (w k) ^ (lam k)` over `w ∈ S_n`. -/
@[expose] noncomputable def csUnnormalizedWeylSum {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) (lam : Fin n → ℤ) : K :=
  ∑ w : Equiv.Perm (Fin n),
    csNonInversionFactor qInv alpha w * csInversionFactor qInv alpha w *
      (∏ k : Fin n, alpha (w k) ^ (lam k))

/-- At `qInv = 0`, `csUnnormalizedWeylSum` specializes directly to `weylCharacterSum`. -/
theorem csUnnormalizedWeylSum_zero_qInv {n : ℕ} {K : Type*} [Field K]
    (alpha : Fin n → K) (lam : Fin n → ℤ) :
    csUnnormalizedWeylSum 0 alpha lam = weylCharacterSum alpha lam := by
  rw [csUnnormalizedWeylSum, weylCharacterSum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [csLocalFactor_mul_eq, csNormalizingFactor_zero_qInv, one_div_mul_eq_div]

/-- **Unconditional Casselman–Shalika factorization**: `csNormalizingFactor qInv alpha` factors
out of `csUnnormalizedWeylSum` across all `w ∈ S_n` without regularity assumptions. -/
theorem csUnnormalizedWeylSum_eq_mul_weylCharacterSum {n : ℕ} {K : Type*} [Field K]
    (qInv : K) (alpha : Fin n → K) (lam : Fin n → ℤ) :
    csUnnormalizedWeylSum qInv alpha lam =
      csNormalizingFactor qInv alpha * weylCharacterSum alpha lam := by
  rw [csUnnormalizedWeylSum, weylCharacterSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [csLocalFactor_mul_eq, div_mul_eq_mul_div, mul_div_assoc]

/-- **Casselman–Shalika Bialternant Theorem**: for regular Satake `alpha` and antitone coweight
`lam`, the unnormalized spherical Weyl sum equals `csNormalizingFactor qInv alpha` times the
Laurent Schur evaluation `laurentSchur alpha lam`. -/
theorem csUnnormalizedWeylSum_eq_mul_laurentSchur {n : ℕ} {K : Type*} [Field K]
    (qInv : K) {alpha : Fin n → K} (hreg : IsRegularSatake alpha)
    {lam : Fin n → ℤ} (hlam : Antitone lam) :
    csUnnormalizedWeylSum qInv alpha lam =
      csNormalizingFactor qInv alpha * laurentSchur alpha lam := by
  rw [csUnnormalizedWeylSum_eq_mul_weylCharacterSum, weylCharacterSum_eq_laurentSchur hreg hlam]

/-- Young-diagram specialization of the Casselman–Shalika bialternant theorem. -/
theorem csUnnormalizedWeylSum_diagram_eq {n : ℕ} {K : Type*} [Field K]
    (qInv : K) {alpha : Fin n → K} (hreg : IsRegularSatake alpha)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    csUnnormalizedWeylSum qInv alpha (fun k : Fin n ↦ (μ.rowLen k : ℤ)) =
      csNormalizingFactor qInv alpha *
        MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n K μ) := by
  rw [csUnnormalizedWeylSum_eq_mul_weylCharacterSum,
    weylCharacterSum_diagram_eq_eval_schur hreg μ hμ]

/-- **Evaluation of $W^\circ(1)$**: on regular Satake parameters, `csUnnormalizedWeylSum` at the
zero coweight `lam = 0` equals `∏_{0 ≤ p < r < n} (1 - qInv * alpha p / alpha r)`. -/
theorem csUnnormalizedWeylSum_zero {n : ℕ} {K : Type*} [Field K]
    (qInv : K) {alpha : Fin n → K} (hreg : IsRegularSatake alpha) :
    csUnnormalizedWeylSum qInv alpha 0 = csNormalizingFactor qInv alpha := by
  rw [csUnnormalizedWeylSum_eq_mul_weylCharacterSum, weylCharacterSum_zero hreg, mul_one]

/-- **Normalized Casselman–Shalika Schur formula**: whenever `csNormalizingFactor qInv alpha ≠ 0`
and `alpha` is regular Satake, dividing `csUnnormalizedWeylSum` by `csNormalizingFactor` yields
`laurentSchur alpha lam` on every dominant coweight `lam`. -/
theorem csNormalized_eq_laurentSchur {n : ℕ} {K : Type*} [Field K]
    {qInv : K} {alpha : Fin n → K} (hreg : IsRegularSatake alpha)
    (hnorm : csNormalizingFactor qInv alpha ≠ 0)
    {lam : Fin n → ℤ} (hlam : Antitone lam) :
    csUnnormalizedWeylSum qInv alpha lam / csNormalizingFactor qInv alpha =
      laurentSchur alpha lam := by
  rw [csUnnormalizedWeylSum_eq_mul_laurentSchur qInv hreg hlam, mul_div_cancel_left₀ _ hnorm]

/-- At `lam = 0`, the normalized Whittaker sum equals `1` whenever `csNormalizingFactor ≠ 0`. -/
theorem csNormalized_zero {n : ℕ} {K : Type*} [Field K]
    {qInv : K} {alpha : Fin n → K} (hreg : IsRegularSatake alpha)
    (hnorm : csNormalizingFactor qInv alpha ≠ 0) :
    csUnnormalizedWeylSum qInv alpha 0 / csNormalizingFactor qInv alpha = 1 := by
  rw [csNormalized_eq_laurentSchur hreg hnorm (fun _ _ _ ↦ le_rfl), laurentSchur_zero_coweight]

end CasselmanShalika

/-! ### 5. Concrete Rank-`2` and Rank-`3` Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Over any characteristic-zero field, `(1, 2, …, n)` is a regular Satake `n`-tuple. -/
theorem isRegularSatake_succCast (n : ℕ) {K : Type*} [Field K] [CharZero K] :
    IsRegularSatake (fun i : Fin n ↦ ((i : ℕ) + 1 : K)) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hcast : (((i : ℕ) + 1 : ℕ) : K) = (((j : ℕ) + 1 : ℕ) : K) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hij
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective hcast))
  · exact Nat.cast_add_one_ne_zero (i : ℕ)

/-- Criterion for injectivity of `![a, b]` on `Fin 2`. -/
private theorem injective_pair {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → α) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · exact absurd hij hab
  · fin_cases j
    · exact absurd hij.symm hab
    · rfl

/-- Criterion for `IsRegularSatake ![a, b]` on `Fin 2`. -/
private theorem isRegularSatake_pair {K : Type*} [Field K] {a b : K}
    (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsRegularSatake (![a, b] : Fin 2 → K) := by
  refine ⟨injective_pair hab, fun i ↦ ?_⟩
  fin_cases i
  · exact ha
  · exact hb

/-- Criterion for `IsRegularSatake ![a, b, c]` on `Fin 3`. -/
private theorem isRegularSatake_triple {K : Type*} [Field K] {a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsRegularSatake (![a, b, c] : Fin 3 → K) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · fin_cases j
      · rfl
      · exact absurd hij hab
      · exact absurd hij hac
    · fin_cases j
      · exact absurd hij.symm hab
      · rfl
      · exact absurd hij hbc
    · fin_cases j
      · exact absurd hij.symm hac
      · exact absurd hij.symm hbc
      · rfl
  · fin_cases i
    · exact ha
    · exact hb
    · exact hc

/-- Rank-`2` regular Satake witness `(2, 3)` over `ℚ`. -/
theorem isRegularSatake_two_three_rat : IsRegularSatake (![2, 3] : Fin 2 → ℚ) :=
  isRegularSatake_pair (by norm_num) (by norm_num) (by norm_num)

/-- Rank-`2` regular Satake witness `(2, 3)` over `ℂ`. -/
theorem isRegularSatake_two_three_complex : IsRegularSatake (![2, 3] : Fin 2 → ℂ) :=
  isRegularSatake_pair (by norm_num) (by norm_num) (by norm_num)

/-- Rank-`3` regular Satake witness `(1, 2, 4)` over `ℚ`. -/
theorem isRegularSatake_one_two_four_rat : IsRegularSatake (![1, 2, 4] : Fin 3 → ℚ) :=
  isRegularSatake_triple (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Rank-`3` regular Satake witness `(1, 2, 4)` over `ℂ`. -/
theorem isRegularSatake_one_two_four_complex : IsRegularSatake (![1, 2, 4] : Fin 3 → ℂ) :=
  isRegularSatake_triple (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Explicit two-chamber expansion of `weylCharacterSum` on `Fin 2`. -/
theorem weylCharacterSum_fin_two {K : Type*} [Field K] (alpha : Fin 2 → K) (lam : Fin 2 → ℤ) :
    weylCharacterSum alpha lam =
      (alpha 0 ^ lam 0 * alpha 1 ^ lam 1) / (1 - alpha 1 / alpha 0) +
        (alpha 1 ^ lam 0 * alpha 0 ^ lam 1) / (1 - alpha 0 / alpha 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 := (σ 0).isLt
    have h1 := (σ 1).isLt
    have hne : (σ 0).val ≠ (σ 1).val := fun h ↦ Fin.zero_ne_one (σ.injective (Fin.ext h))
    by_cases h00 : (σ 0).val = 0
    · left
      ext i
      fin_cases i
      · exact h00
      · change (σ 1).val = 1; omega
    · right
      ext i
      fin_cases i
      · change (σ 0).val = 1; omega
      · change (σ 1).val = 0; omega
  have hne_perm : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have h0 := Equiv.congr_fun h 0
    simp at h0
  rw [weylCharacterSum, huniv, Finset.sum_pair hne_perm]
  simp_rw [prod_Ioi_fin_two]
  simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right]

/-- Explicit rank-`2` symmetric-square evaluation `weylCharacterSum ![2, 3] ![2, 0] = 19`. -/
theorem weylCharacterSum_two_three_sym2 :
    weylCharacterSum (![2, 3] : Fin 2 → ℚ) ![2, 0] = 19 := by
  rw [weylCharacterSum_fin_two]
  norm_num

/-- Explicit rank-`2` Casselman–Shalika evaluation at `qInv = 1 / 5`, `alpha = ![2, 3]`,
and `lam = ![2, 0]`. -/
theorem csUnnormalizedWeylSum_two_three_sym2 :
    csUnnormalizedWeylSum (1 / 5 : ℚ) (![2, 3] : Fin 2 → ℚ) ![2, 0] = 247 / 15 := by
  rw [csUnnormalizedWeylSum_eq_mul_weylCharacterSum, csNormalizingFactor_two_rank,
    weylCharacterSum_two_three_sym2]
  norm_num

/-- Explicit rank-`3` mixed-sign adjoint coweight evaluation
`weylCharacterSum ![1, 2, 4] ![1, 0, -1] = 45 / 4`, testing genuine negative entries in `ℤ^3`. -/
theorem weylCharacterSum_one_two_four_adj :
    weylCharacterSum (![1, 2, 4] : Fin 3 → ℚ) ![1, 0, -1] = 45 / 4 := by
  set alpha : Fin 3 → ℚ := ![1, 2, 4]
  set lam : Fin 3 → ℤ := ![1, 0, -1]
  have hreg : IsRegularSatake alpha := isRegularSatake_one_two_four_rat
  have hanti : Antitone lam := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · norm_num [lam]
      · norm_num [lam]
      · norm_num [lam]
    · fin_cases j
      · exact absurd hij (by simp)
      · norm_num [lam]
      · norm_num [lam]
    · fin_cases j
      · exact absurd hij (by simp)
      · exact absurd hij (by simp)
      · norm_num [lam]
  have hshift : coweightShift lam = -1 := rfl
  set μ : YoungDiagram := coweightDiagram lam
  have hμ_le : μ.colLen 0 ≤ 3 := colLen_zero_coweightDiagram_le lam
  have hβ0 : μ.betaNumber 3 (0 : Fin 3) = 4 := by
    rw [YoungDiagram.betaNumber_def, rowLen_coweightDiagram_of_antitone hanti 0]
    rfl
  have hβ1 : μ.betaNumber 3 (1 : Fin 3) = 2 := by
    rw [YoungDiagram.betaNumber_def, rowLen_coweightDiagram_of_antitone hanti 1]
    rfl
  have hβ2 : μ.betaNumber 3 (2 : Fin 3) = 0 := by
    rw [YoungDiagram.betaNumber_def, rowLen_coweightDiagram_of_antitone hanti 2]
    rfl
  have hbialt := congrArg (MvPolynomial.eval alpha)
    (TauCeti.diagramSchurPoly_mul_alternant (R := ℚ) 3 μ hμ_le)
  rw [map_mul, eval_alternant_staircase_eq_prod] at hbialt
  have hvan : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (alpha i - alpha j)) = -6 := by
    have hI0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by ext j; fin_cases j <;> simp
    have hI1 : (Finset.Ioi (1 : Fin 3)) = {2} := by ext j; fin_cases j <;> simp
    have hI2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by ext j; fin_cases j <;> simp
    rw [Fin.prod_univ_three, hI0, hI1, hI2, Finset.prod_pair (by simp), prod_singleton,
      prod_empty]
    norm_num [alpha]
  have halt : MvPolynomial.eval alpha (TauCeti.alternant (Fin 3) ℚ fun j ↦ μ.betaNumber 3 j) =
      -540 := by
    rw [TauCeti.alternant_def, RingHom.map_det, Matrix.det_fin_three]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow, eval_X,
      hβ0, hβ1, hβ2]
    norm_num [alpha]
  have hschur : MvPolynomial.eval alpha (TauCeti.diagramSchurPoly 3 ℚ μ) = 90 := by
    rw [hvan, halt] at hbialt
    linarith
  have hprod : (∏ i : Fin 3, alpha i) = 8 := by
    rw [Fin.prod_univ_three]
    norm_num [alpha]
  rw [weylCharacterSum_eq_laurentSchur hreg hanti, laurentSchur, hshift, hprod, hschur]
  norm_num

/-- **Sharpness on root-collision hyperplanes**: if `alpha` has nonzero coordinates and is not
injective, then every chamber denominator in `weylCharacterSum alpha lam` vanishes, forcing
`weylCharacterSum alpha lam = 0`. -/
theorem weylCharacterSum_eq_zero_of_not_injective {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (h0 : ∀ i : Fin n, alpha i ≠ 0) (hnot : ¬ Function.Injective alpha)
    (lam : Fin n → ℤ) :
    weylCharacterSum alpha lam = 0 := by
  rw [weylCharacterSum]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hw0 : ∀ i : Fin n, (alpha ∘ w) i ≠ 0 := fun i ↦ h0 (w i)
  have hwnot : ¬ Function.Injective (alpha ∘ w) := fun hinj ↦
    hnot (by
      intro a b hab
      have h1 : (alpha ∘ w) (w.symm a) = (alpha ∘ w) (w.symm b) := by
        simp only [Function.comp_apply, Equiv.apply_symm_apply, hab]
      exact w.symm.injective (hinj h1))
  have hden0 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - alpha (w j) / alpha (w i))) = 0 :=
    not_ne_iff.mp ((weylDenominator_ne_zero_iff hw0).not.mpr hwnot)
  rw [hden0, div_zero]

/-- **Failure of the uncontinued Weyl sum on root collisions**: when `alpha` has nonzero
coordinates and a repeated entry, `weylCharacterSum alpha 0 = 0 ≠ 1 = laurentSchur alpha 0`. -/
theorem weylCharacterSum_not_eq_laurentSchur_of_not_injective {n : ℕ} {K : Type*} [Field K]
    {alpha : Fin n → K} (h0 : ∀ i : Fin n, alpha i ≠ 0) (hnot : ¬ Function.Injective alpha) :
    weylCharacterSum alpha 0 ≠ laurentSchur alpha 0 := by
  rw [weylCharacterSum_eq_zero_of_not_injective h0 hnot 0, laurentSchur_zero_coweight]
  exact zero_ne_one

/-- **Sharpness of the nonzero-coordinate condition in `IsRegularSatake`**: the injective tuple
`alpha = ![0, 1]` on `Fin 2` has `weylCharacterSum ![0, 1] 0 = 2 ≠ 1 = laurentSchur ![0, 1] 0`. -/
theorem weylCharacterSum_zero_coord_counterexample :
    Function.Injective (![0, 1] : Fin 2 → ℚ) ∧
      weylCharacterSum (![0, 1] : Fin 2 → ℚ) 0 = 2 ∧
      weylCharacterSum (![0, 1] : Fin 2 → ℚ) 0 ≠ laurentSchur (![0, 1] : Fin 2 → ℚ) 0 := by
  refine ⟨injective_pair (by norm_num), ?_, ?_⟩
  · rw [weylCharacterSum_fin_two]
    norm_num
  · rw [weylCharacterSum_fin_two, laurentSchur_zero_coweight]
    norm_num

/-- **Steinberg reducibility vanishing**: when `n ≥ 2`, `alpha 1 ≠ 0`, and `qInv * alpha 0 =
alpha 1`, the `(0, 1)` factor of `csNormalizingFactor qInv alpha` vanishes, annihilating both
`csNormalizingFactor` and `csUnnormalizedWeylSum` for every coweight `lam`. -/
theorem csNormalizingFactor_eq_zero_of_steinberg {n : ℕ} {K : Type*} [Field K]
    (hn : 2 ≤ n) {qInv : K} {alpha : Fin n → K}
    (h1 : alpha ⟨1, hn⟩ ≠ 0)
    (hst : qInv * alpha ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = alpha ⟨1, hn⟩) :
    csNormalizingFactor qInv alpha = 0 ∧
      ∀ lam : Fin n → ℤ, csUnnormalizedWeylSum qInv alpha lam = 0 := by
  set i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
  set i1 : Fin n := ⟨1, hn⟩
  have hlt : i0 < i1 := Fin.lt_def.mpr Nat.zero_lt_one
  have hnorm0 : csNormalizingFactor qInv alpha = 0 := by
    rw [csNormalizingFactor]
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
    rw [hst, div_self h1, sub_self]
  refine ⟨hnorm0, fun lam ↦ ?_⟩
  rw [csUnnormalizedWeylSum_eq_mul_weylCharacterSum, hnorm0, zero_mul]

/-- **Concrete Steinberg sharpness witness**: `alpha = ![6, 3]` over `ℚ` is regular Satake, yet at
`qInv = 1 / 2` (`alpha 0 = 2 * alpha 1`) its normalizing factor and all unnormalized Weyl sums
vanish, so no scalar multiple normalizes the identity value to `1`. -/
theorem csUnnormalizedWeylSum_steinberg_six_three :
    IsRegularSatake (![6, 3] : Fin 2 → ℚ) ∧
      csNormalizingFactor (1 / 2 : ℚ) (![6, 3] : Fin 2 → ℚ) = 0 ∧
      (∀ lam : Fin 2 → ℤ,
        csUnnormalizedWeylSum (1 / 2 : ℚ) (![6, 3] : Fin 2 → ℚ) lam = 0) ∧
      ¬ ∃ c : ℚ, c * csUnnormalizedWeylSum (1 / 2 : ℚ) (![6, 3] : Fin 2 → ℚ) 0 = 1 := by
  have hreg : IsRegularSatake (![6, 3] : Fin 2 → ℚ) :=
    isRegularSatake_pair (by norm_num) (by norm_num) (by norm_num)
  have hst := csNormalizingFactor_eq_zero_of_steinberg (n := 2) le_rfl
    (qInv := (1 / 2 : ℚ)) (alpha := (![6, 3] : Fin 2 → ℚ)) (by norm_num) (by norm_num)
  refine ⟨hreg, hst.1, hst.2, ?_⟩
  rintro ⟨c, hc⟩
  rw [hst.2 0, mul_zero] at hc
  exact zero_ne_one hc

end WitnessesAndSharpness

end PaperLib.Automorphic.WeylBialternantSum
