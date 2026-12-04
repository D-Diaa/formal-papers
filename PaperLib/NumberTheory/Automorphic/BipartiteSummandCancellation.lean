/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Unitary Isobaric Sums, Reciprocal Euler Polynomials, and Summand-Count Induction

Algebraic and analytic foundations of general-rank unitary isobaric Strong Multiplicity One across
arbitrary positive-rank partitions $(n_1, \dots, n_{r_1})$ and $(m_1, \dots, m_{r_2})$, proved
under standard Lean axioms following Langlands' isobaric sum formalism (1979) and Jacquet and
Shalika's Euler-product classification of automorphic representations of $\mathrm{GL}_n$ (1981):

* **Reciprocal Euler polynomials over commutative rings and fields**:
  `PaperLib.NumberTheory.Automorphic.satakeEulerPoly` maps a finite multiset $A$ over any
  commutative ring $R$ to $\prod_{\alpha \in A} (1 - \alpha X) \in R[X]$, with non-vanishing over
  nontrivial rings, factor cancellation over integral domains, and degree $|A|$ and root-inversion
  recovery over fields when $0 \notin A$.
* **Positive-rank cuspidal families and isobaric sums**:
  `PaperLib.NumberTheory.Automorphic.CuspidalSatakeFamily`, `isobaricRank`, `rankPartition`,
  `isobaricEulerPoly`, and total rank equality $\sum_i n_i = \sum_j m_j$ from cofinite prime
  agreement via Euclid's infinitude of primes.
* **Rankin–Selberg Euler products, boundary pole order, and summand-count induction**:
  `PaperLib.NumberTheory.Automorphic.rankinSelbergDenom`, `HasRealPoleOrderAtOne`,
  `IsRankinSelbergCuspidalSystem`, `isobaricPartialL`, convergent isobaric Euler products
  (`hasProd_isobaricPartialL`), exact real pole orders at $s = 1$, bipartite constituent matching,
  and `isobaricSum_eq_of_cofinite_satake_eq_by_summand_induction` proving $P_1 = P_2$,
  $r_1 = r_2$, and partition equality by strong induction on $r_1 + r_2$.
* **Concrete non-vacuity via Dirichlet characters**:
  unconditional verification of `CuspidalSatakeFamily` and `IsRankinSelbergCuspidalSystem` for
  Dirichlet characters modulo $N$ via Mathlib's Euler product, residue at $s = 1$, and
  non-vanishing on $\mathrm{Re}(s) \ge 1$.

## Main definitions

- `PaperLib.NumberTheory.Automorphic.satakeEulerPoly`
- `PaperLib.NumberTheory.Automorphic.CuspidalSatakeFamily`, `localEulerPoly`, `isobaricRank`,
  `rankPartition`, `isobaricRamifiedPrimes`, `isobaricSatakeParams`, `isobaricEulerPoly`,
  `CofiniteSatakeEq`, `CofiniteEulerPolyEq`
- `PaperLib.NumberTheory.Automorphic.rankinSelbergDenom`, `HasRealPoleOrderAtOne`,
  `IsRankinSelbergCuspidalSystem`, `isobaricPartialL`, `indexedIsobaricSum`

## Main results

- `PaperLib.NumberTheory.Automorphic.satakeEulerPoly_ne_zero`, `satakeEulerPoly_cancel_left`,
  `degree_satakeEulerPoly`, `roots_satakeEulerPoly`, `inv_roots_satakeEulerPoly`,
  `satakeEulerPoly_eq_iff`
- `PaperLib.NumberTheory.Automorphic.isobaricRank_eq_of_cofiniteSatakeEq`,
  `isobaricRank_eq_of_cofiniteEulerPolyEq`
- `PaperLib.NumberTheory.Automorphic.hasProd_isobaricPartialL`,
  `isobaricPartialL_eq_of_cofiniteSatakeEq`,
  `hasRealPoleOrderAtOne_isobaricPartialL_singleton_right`,
  `hasRealPoleOrderAtOne_isobaricPartialL`, `count_eq_of_cofiniteSatakeEq`,
  `mem_right_of_mem_left_of_cofiniteSatakeEq`,
  `isobaricSum_eq_of_cofinite_satake_eq_by_summand_induction`,
  `isobaricSum_eq_of_cofiniteEulerPolyEq`, `rankPartition_eq_of_cofiniteSatakeEq`,
  `exists_fin_equiv_of_cofiniteEulerPolyEq`

## References

* H. Jacquet and J. A. Shalika, "On Euler Products and the Classification of Automorphic Forms II",
  *American Journal of Mathematics* **103** (1981), 777–815, doi:10.2307/2374050.
* R. P. Langlands, "On the notion of an automorphic representation. A supplement to the preceding
  paper", in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33,
  Part 1, AMS (1979), 203–207, doi:10.1090/pspum/033.1/9811.
* I. I. Piatetski-Shapiro, "Multiplicity one theorems", in *Automorphic Forms, Representations
  and L-Functions*, Proc. Sympos. Pure Math. 33, Part 1, AMS (1979), 209–212,
  doi:10.1090/pspum/033.1/546599.
-/

public section

namespace PaperLib.NumberTheory.Automorphic

open Polynomial
open scoped Topology

/-! ### Local reciprocal Euler polynomials over commutative rings and fields -/

section SatakeEulerPoly

section CommRing

variable {R : Type*} [CommRing R]

/-- Reciprocal Euler polynomial $P(A, X) = \prod_{\alpha \in A} (1 - \alpha X) \in R[X]$
attached to a finite multiset $A$ over a commutative ring $R$
(`\label{def:satake-euler-poly}`). -/
@[expose] noncomputable def satakeEulerPoly (A : Multiset R) : Polynomial R :=
  (A.map (fun α : R => 1 - C α * X)).prod

/-- Empty multiset has reciprocal Euler polynomial $1$ (`\label{def:satake-euler-poly}`). -/
@[scoped simp] theorem satakeEulerPoly_zero : satakeEulerPoly (0 : Multiset R) = 1 := by
  simp [satakeEulerPoly]

/-- Adjoining $\alpha$ multiplies $P(A, X)$ by $1 - \alpha X$ (`\label{def:satake-euler-poly}`). -/
@[scoped simp] theorem satakeEulerPoly_cons (α : R) (A : Multiset R) :
    satakeEulerPoly (α ::ₘ A) = (1 - C α * X) * satakeEulerPoly A := by
  simp [satakeEulerPoly]

/-- Singleton $\{\alpha\}$ has reciprocal Euler polynomial $1 - \alpha X$
(`\label{def:satake-euler-poly}`). -/
@[scoped simp] theorem satakeEulerPoly_singleton (α : R) :
    satakeEulerPoly ({α} : Multiset R) = 1 - C α * X := by
  simp [satakeEulerPoly]

/-- Multiset addition maps to polynomial multiplication (`\label{def:satake-euler-poly}`). -/
@[scoped simp] theorem satakeEulerPoly_add (A B : Multiset R) :
    satakeEulerPoly (A + B) = satakeEulerPoly A * satakeEulerPoly B := by
  simp [satakeEulerPoly, Multiset.map_add, Multiset.prod_add]

/-- Constant term of $P(A, X)$ equals $1$ (`\label{prop:satake-euler-poly-recovery}`). -/
@[scoped simp] theorem coeff_zero_satakeEulerPoly (A : Multiset R) :
    (satakeEulerPoly A).coeff 0 = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [satakeEulerPoly_zero]
  | @cons α A' ih =>
    have hc : (1 - C α * X : Polynomial R).coeff 0 = 1 := by simp
    rw [satakeEulerPoly_cons, mul_coeff_zero, hc, ih, mul_one]

/-- Non-vanishing $P(A, X) \ne 0$ in $R[X]$ over any nontrivial commutative ring
(`\label{prop:satake-euler-poly-recovery}`). -/
theorem satakeEulerPoly_ne_zero [Nontrivial R] (A : Multiset R) : satakeEulerPoly A ≠ 0 := by
  intro hzero
  have h0 : (satakeEulerPoly A).coeff 0 = 0 := by rw [hzero, coeff_zero]
  rw [coeff_zero_satakeEulerPoly] at h0
  exact one_ne_zero h0

/-- Left factor cancellation in $R[X]$ over any integral domain
(`\label{prop:satake-euler-poly-recovery}`). -/
theorem satakeEulerPoly_cancel_left [IsDomain R] (C₀ A B : Multiset R)
    (h : satakeEulerPoly (C₀ + A) = satakeEulerPoly (C₀ + B)) :
    satakeEulerPoly A = satakeEulerPoly B := by
  rw [satakeEulerPoly_add, satakeEulerPoly_add] at h
  exact mul_left_cancel₀ (satakeEulerPoly_ne_zero C₀) h

end CommRing

section Field

variable {K : Type*} [Field K]

private lemma linear_euler_factor_eq (α : K) (hα : α ≠ 0) :
    (1 - C α * X : Polynomial K) = C (-α) * (X - C α⁻¹) := by
  simp only [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hα, map_neg, map_one]
  ring

/-- When $0 \notin A$, $\deg P(A, X) = |A|$ (`\label{prop:satake-euler-poly-recovery}`). -/
theorem degree_satakeEulerPoly {A : Multiset K} (hA : (0 : K) ∉ A) :
    (satakeEulerPoly A).degree = (A.card : WithBot ℕ) := by
  induction A using Multiset.induction_on with
  | empty => simp [satakeEulerPoly_zero]
  | @cons α A' ih =>
    have hα : α ≠ 0 := fun h0 => hA (h0 ▸ Multiset.mem_cons_self 0 A')
    have hA' : (0 : K) ∉ A' := fun hm => hA (Multiset.mem_cons_of_mem hm)
    have hdeg1 : (1 - C α * X : Polynomial K).degree = 1 := by
      rw [linear_euler_factor_eq α hα, degree_C_mul (neg_ne_zero.mpr hα), degree_X_sub_C]
    rw [satakeEulerPoly_cons, degree_mul, hdeg1, ih hA', Multiset.card_cons]
    norm_cast
    rw [add_comm]

/-- Root multiset $\{\alpha^{-1} : \alpha \in A\}$ (`\label{prop:satake-euler-poly-recovery}`). -/
theorem roots_satakeEulerPoly {A : Multiset K} (hA : (0 : K) ∉ A) :
    (satakeEulerPoly A).roots = A.map Inv.inv := by
  induction A using Multiset.induction_on with
  | empty => simp [satakeEulerPoly_zero]
  | @cons α A' ih =>
    have hα : α ≠ 0 := fun h0 => hA (h0 ▸ Multiset.mem_cons_self 0 A')
    have hA' : (0 : K) ∉ A' := fun hm => hA (Multiset.mem_cons_of_mem hm)
    have hfac_ne : (1 - C α * X : Polynomial K) ≠ 0 := by
      simpa [satakeEulerPoly_singleton] using satakeEulerPoly_ne_zero ({α} : Multiset K)
    have hmul_ne : (1 - C α * X) * satakeEulerPoly A' ≠ 0 :=
      mul_ne_zero hfac_ne (satakeEulerPoly_ne_zero A')
    have hroots1 : (1 - C α * X : Polynomial K).roots = {α⁻¹} := by
      rw [linear_euler_factor_eq α hα, roots_C_mul (X - C α⁻¹) (neg_ne_zero.mpr hα), roots_X_sub_C]
    rw [satakeEulerPoly_cons, roots_mul hmul_ne, hroots1, ih hA']
    simp

/-- Root-inversion recovery of $A$ (`\label{prop:satake-euler-poly-recovery}`). -/
theorem inv_roots_satakeEulerPoly {A : Multiset K} (hA : (0 : K) ∉ A) :
    (satakeEulerPoly A).roots.map Inv.inv = A := by
  rw [roots_satakeEulerPoly hA, Multiset.map_map]
  have hcomp : (Inv.inv ∘ Inv.inv : K → K) = id := funext inv_inv
  rw [hcomp, Multiset.map_id]

/-- Injectivity $P(A, X) = P(B, X) \iff A = B$ (`\label{prop:satake-euler-poly-recovery}`). -/
theorem satakeEulerPoly_eq_iff {A B : Multiset K} (hA : (0 : K) ∉ A) (hB : (0 : K) ∉ B) :
    satakeEulerPoly A = satakeEulerPoly B ↔ A = B :=
  ⟨fun heq => by rw [← inv_roots_satakeEulerPoly hA, ← inv_roots_satakeEulerPoly hB, heq],
    fun hab => by rw [hab]⟩

end Field

end SatakeEulerPoly

/-! ### Positive-rank unitary cuspidal Satake families and isobaric sums -/

/-- A positive-rank cuspidal Satake family equips each constituent $\pi \in \kappa$ with a
positive integer rank, a finite ramified prime set, and non-zero Satake multisets of cardinality
$\mathrm{rank}(\pi)$ at unramified primes (`\label{def:cuspidal-satake-isobaric}`). -/
class CuspidalSatakeFamily (κ : Type*) where
  /-- Positive GL-rank $\mathrm{rank}(\pi) \ge 1$ of a cuspidal representation $\pi$. -/
  rank : κ → ℕ
  /-- Every cuspidal constituent has strictly positive rank. -/
  rank_pos : ∀ π : κ, 0 < rank π
  /-- Finite set of primes at which $\pi$ is ramified. -/
  ramifiedPrimes : κ → Finset ℕ
  /-- Local Satake parameter multiset $\alpha_p(\pi)$ in $\mathbb{C}$ at prime $p$. -/
  satakeParams : κ → ℕ → Multiset ℂ
  /-- At every unramified prime $p$, $|\alpha_p(\pi)| = \mathrm{rank}(\pi)$. -/
  card_satakeParams :
    ∀ (π : κ) {p : ℕ}, Nat.Prime p → p ∉ ramifiedPrimes π → (satakeParams π p).card = rank π
  /-- At every unramified prime $p$, all Satake parameters of $\pi$ are non-zero. -/
  zero_notMem_satakeParams :
    ∀ (π : κ) {p : ℕ}, Nat.Prime p → p ∉ ramifiedPrimes π → (0 : ℂ) ∉ satakeParams π p

section IsobaricOperations

variable {κ : Type*} [CuspidalSatakeFamily κ]

/-- Local reciprocal Euler polynomial $P_p(\pi, X) \in \mathbb{C}[X]$ of a cuspidal constituent
(`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] noncomputable def localEulerPoly (π : κ) (p : ℕ) : Polynomial ℂ :=
  satakeEulerPoly (CuspidalSatakeFamily.satakeParams π p)

/-- Total GL-rank $\sum_{\pi \in P} \mathrm{rank}(\pi)$ of a unitary isobaric sum $P$
(`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] def isobaricRank (P : Multiset κ) : ℕ := (P.map CuspidalSatakeFamily.rank).sum

/-- Positive-integer partition multiset $\{\mathrm{rank}(\pi) : \pi \in P\}$ of an isobaric sum
(`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] def rankPartition (P : Multiset κ) : Multiset ℕ := P.map CuspidalSatakeFamily.rank

/-- Combined finite ramified prime set $\bigcup_{\pi \in P} S_{\mathrm{ram}}(\pi)$ of an isobaric
sum (`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] def isobaricRamifiedPrimes (P : Multiset κ) : Finset ℕ :=
  (P.map CuspidalSatakeFamily.ramifiedPrimes).sup

/-- Combined Satake parameter multiset $\alpha_p(P) = \sum_{\pi \in P} \alpha_p(\pi)$
(`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] def isobaricSatakeParams (P : Multiset κ) (p : ℕ) : Multiset ℂ :=
  (P.map (fun π => CuspidalSatakeFamily.satakeParams π p)).sum

/-- Local reciprocal Euler polynomial $P_p(P, X) = P(\alpha_p(P), X) \in \mathbb{C}[X]$ of a
unitary isobaric sum (`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] noncomputable def isobaricEulerPoly (P : Multiset κ) (p : ℕ) : Polynomial ℂ :=
  satakeEulerPoly (isobaricSatakeParams P p)

/-- Cofinite Satake multiset agreement of two unitary isobaric sums outside a finite set $S$
(`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] def CofiniteSatakeEq (S : Finset ℕ) (P₁ P₂ : Multiset κ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∉ S → isobaricSatakeParams P₁ p = isobaricSatakeParams P₂ p

/-- Cofinite local Euler-polynomial agreement outside a finite set $S$
(`\label{def:cuspidal-satake-isobaric}`). -/
@[expose] def CofiniteEulerPolyEq (S : Finset ℕ) (P₁ P₂ : Multiset κ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∉ S → isobaricEulerPoly P₁ p = isobaricEulerPoly P₂ p

/-- Empty unitary isobaric sum has total rank $0$ (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricRank_zero : isobaricRank (0 : Multiset κ) = 0 := by
  simp [isobaricRank]

/-- Rank of `π ::ₘ P` adds `rank π` (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricRank_cons (π : κ) (P : Multiset κ) :
    isobaricRank (π ::ₘ P) = CuspidalSatakeFamily.rank π + isobaricRank P := by
  simp [isobaricRank]

/-- Rank of a singleton isobaric sum `{π}` (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricRank_singleton (π : κ) :
    isobaricRank ({π} : Multiset κ) = CuspidalSatakeFamily.rank π := by
  simp [isobaricRank]

/-- Additivity of total rank across $P_1 \boxplus P_2$ (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricRank_add (P₁ P₂ : Multiset κ) :
    isobaricRank (P₁ + P₂) = isobaricRank P₁ + isobaricRank P₂ := by
  simp [isobaricRank, Multiset.map_add, Multiset.sum_add]

/-- Non-degeneracy $\mathrm{rank}(P) = 0 \iff P = 0$ (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricRank_eq_zero_iff (P : Multiset κ) :
    isobaricRank P = 0 ↔ P = 0 := by
  induction P using Multiset.induction_on with
  | empty => simp [isobaricRank_zero]
  | @cons π P' _ =>
    rw [isobaricRank_cons]
    have hpos : 0 < CuspidalSatakeFamily.rank π := CuspidalSatakeFamily.rank_pos π
    exact ⟨fun _ => by omega, fun hnil => absurd hnil Multiset.cons_ne_zero⟩

/-- Summand bound $|P| \le \mathrm{rank}(P)$ (`\label{lem:isobaric-total-rank-eq}`). -/
theorem card_le_isobaricRank (P : Multiset κ) : P.card ≤ isobaricRank P := by
  induction P using Multiset.induction_on with
  | empty => simp [isobaricRank_zero]
  | @cons π P' ih =>
    rw [Multiset.card_cons, isobaricRank_cons]
    have hpos : 1 ≤ CuspidalSatakeFamily.rank π := CuspidalSatakeFamily.rank_pos π
    omega

/-- Equality $|P| = \mathrm{rank}(P)$ iff rank $1$ (`\label{lem:isobaric-total-rank-eq}`). -/
theorem card_eq_isobaricRank_iff_forall_rank_one (P : Multiset κ) :
    P.card = isobaricRank P ↔ ∀ π ∈ P, CuspidalSatakeFamily.rank π = 1 := by
  induction P using Multiset.induction_on with
  | empty => simp [isobaricRank_zero]
  | @cons π₀ P' ih =>
    rw [Multiset.card_cons, isobaricRank_cons]
    have hpos : 1 ≤ CuspidalSatakeFamily.rank π₀ := CuspidalSatakeFamily.rank_pos π₀
    have hle : P'.card ≤ isobaricRank P' := card_le_isobaricRank P'
    constructor
    · intro heq π hmem
      have h1 : CuspidalSatakeFamily.rank π₀ = 1 := by omega
      rcases Multiset.mem_cons.mp hmem with rfl | hmem'
      · exact h1
      · exact (ih.mp (by omega)) π hmem'
    · intro hall
      have h1 : CuspidalSatakeFamily.rank π₀ = 1 := hall π₀ (Multiset.mem_cons_self π₀ P')
      have hrest : P'.card = isobaricRank P' :=
        ih.mpr (fun π hmem => hall π (Multiset.mem_cons_of_mem hmem))
      omega

/-- Satake multiset of empty isobaric sum (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricSatakeParams_zero (p : ℕ) :
    isobaricSatakeParams (0 : Multiset κ) p = 0 := by
  simp [isobaricSatakeParams]

/-- Satake multiset of `π ::ₘ P` (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricSatakeParams_cons (π : κ) (P : Multiset κ) (p : ℕ) :
    isobaricSatakeParams (π ::ₘ P) p =
      CuspidalSatakeFamily.satakeParams π p + isobaricSatakeParams P p := by
  simp [isobaricSatakeParams]

/-- Satake multiset of `{π}` (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricSatakeParams_singleton (π : κ) (p : ℕ) :
    isobaricSatakeParams ({π} : Multiset κ) p = CuspidalSatakeFamily.satakeParams π p := by
  simp [isobaricSatakeParams]

/-- Additivity of Satake multisets on isobaric sums (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricSatakeParams_add (P₁ P₂ : Multiset κ) (p : ℕ) :
    isobaricSatakeParams (P₁ + P₂) p =
      isobaricSatakeParams P₁ p + isobaricSatakeParams P₂ p := by
  simp [isobaricSatakeParams, Multiset.map_add, Multiset.sum_add]

/-- Local Euler polynomial of empty isobaric sum (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricEulerPoly_zero (p : ℕ) :
    isobaricEulerPoly (0 : Multiset κ) p = 1 := by
  simp [isobaricEulerPoly]

/-- Local Euler polynomial of `{π}` (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricEulerPoly_singleton (π : κ) (p : ℕ) :
    isobaricEulerPoly ({π} : Multiset κ) p = localEulerPoly π p := by
  simp [isobaricEulerPoly, localEulerPoly]

/-- Local Euler polynomial of `π ::ₘ P` (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricEulerPoly_cons (π : κ) (P : Multiset κ) (p : ℕ) :
    isobaricEulerPoly (π ::ₘ P) p = localEulerPoly π p * isobaricEulerPoly P p := by
  simp [isobaricEulerPoly, localEulerPoly]

/-- Multiplicativity across isobaric sums (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricEulerPoly_add (P₁ P₂ : Multiset κ) (p : ℕ) :
    isobaricEulerPoly (P₁ + P₂) p = isobaricEulerPoly P₁ p * isobaricEulerPoly P₂ p := by
  simp [isobaricEulerPoly]

/-- Ramified primes of empty isobaric sum (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricRamifiedPrimes_zero :
    isobaricRamifiedPrimes (0 : Multiset κ) = ∅ := by
  simp [isobaricRamifiedPrimes]

/-- Ramified primes of `π ::ₘ P` (`\label{lem:isobaric-total-rank-eq}`). -/
@[scoped simp] theorem isobaricRamifiedPrimes_cons (π : κ) (P : Multiset κ) :
    isobaricRamifiedPrimes (π ::ₘ P) =
      CuspidalSatakeFamily.ramifiedPrimes π ∪ isobaricRamifiedPrimes P := by
  simp [isobaricRamifiedPrimes]

/-- Constituent ramified primes lie inside `isobaricRamifiedPrimes P`
(`\label{lem:isobaric-total-rank-eq}`). -/
theorem ramifiedPrimes_subset_isobaricRamifiedPrimes {π : κ} {P : Multiset κ} (hπ : π ∈ P) :
    CuspidalSatakeFamily.ramifiedPrimes π ⊆ isobaricRamifiedPrimes P := by
  change CuspidalSatakeFamily.ramifiedPrimes π ≤ (P.map CuspidalSatakeFamily.ramifiedPrimes).sup
  exact Multiset.le_sup (Multiset.mem_map_of_mem CuspidalSatakeFamily.ramifiedPrimes hπ)

private lemma isobaricRamifiedPrimes_tail_subset (π : κ) (P : Multiset κ) :
    isobaricRamifiedPrimes P ⊆ isobaricRamifiedPrimes (π ::ₘ P) := fun _ hp => by
  rw [isobaricRamifiedPrimes_cons]
  exact Finset.mem_union_right _ hp

/-- At an unramified prime, $|\alpha_p(P)| = \mathrm{rank}(P)$
(`\label{lem:isobaric-total-rank-eq}`). -/
theorem card_isobaricSatakeParams {P : Multiset κ} {p : ℕ} (hp : Nat.Prime p)
    (hunram : p ∉ isobaricRamifiedPrimes P) :
    (isobaricSatakeParams P p).card = isobaricRank P := by
  induction P using Multiset.induction_on with
  | empty => simp [isobaricSatakeParams_zero, isobaricRank_zero]
  | @cons π P' ih =>
    have hp_π : p ∉ CuspidalSatakeFamily.ramifiedPrimes π := fun hm =>
      hunram (ramifiedPrimes_subset_isobaricRamifiedPrimes (Multiset.mem_cons_self π P') hm)
    have hp_rest : p ∉ isobaricRamifiedPrimes P' :=
      fun hm => hunram (isobaricRamifiedPrimes_tail_subset π P' hm)
    rw [isobaricSatakeParams_cons, Multiset.card_add, isobaricRank_cons]
    rw [CuspidalSatakeFamily.card_satakeParams π hp hp_π, ih hp_rest]

/-- At an unramified prime, $0 \notin \alpha_p(P)$ (`\label{lem:isobaric-total-rank-eq}`). -/
theorem zero_notMem_isobaricSatakeParams {P : Multiset κ} {p : ℕ} (hp : Nat.Prime p)
    (hunram : p ∉ isobaricRamifiedPrimes P) :
    (0 : ℂ) ∉ isobaricSatakeParams P p := by
  induction P using Multiset.induction_on with
  | empty => simp [isobaricSatakeParams_zero]
  | @cons π P' ih =>
    have hp_π : p ∉ CuspidalSatakeFamily.ramifiedPrimes π := fun hm =>
      hunram (ramifiedPrimes_subset_isobaricRamifiedPrimes (Multiset.mem_cons_self π P') hm)
    have hp_rest : p ∉ isobaricRamifiedPrimes P' :=
      fun hm => hunram (isobaricRamifiedPrimes_tail_subset π P' hm)
    rw [isobaricSatakeParams_cons, Multiset.mem_add]
    rintro (h1 | h2)
    · exact CuspidalSatakeFamily.zero_notMem_satakeParams π hp hp_π h1
    · exact ih hp_rest h2

/-- Equivalence of cofinite Euler-polynomial and Satake equality outside $S$
(`\label{lem:isobaric-total-rank-eq}`). -/
theorem cofiniteEulerPolyEq_iff_cofiniteSatakeEq {S : Finset ℕ} {P₁ P₂ : Multiset κ}
    (hS₁ : isobaricRamifiedPrimes P₁ ⊆ S) (hS₂ : isobaricRamifiedPrimes P₂ ⊆ S) :
    CofiniteEulerPolyEq S P₁ P₂ ↔ CofiniteSatakeEq S P₁ P₂ := by
  constructor
  · intro heul p hp hpS
    have h0₁ := zero_notMem_isobaricSatakeParams hp (fun hm => hpS (hS₁ hm))
    have h0₂ := zero_notMem_isobaricSatakeParams hp (fun hm => hpS (hS₂ hm))
    exact (satakeEulerPoly_eq_iff h0₁ h0₂).mp (heul p hp hpS)
  · exact fun hsat p hp hpS => by simp only [isobaricEulerPoly, hsat p hp hpS]

/-- Monotonicity of `CofiniteSatakeEq` in the excluded finite set
(`\label{lem:isobaric-total-rank-eq}`). -/
theorem cofiniteSatakeEq_mono {S T : Finset ℕ} {P₁ P₂ : Multiset κ} (hST : S ⊆ T)
    (h : CofiniteSatakeEq S P₁ P₂) :
    CofiniteSatakeEq T P₁ P₂ :=
  fun p hp hpT => h p hp (fun hpS => hpT (hST hpS))

/-- Enlarging $S$ by ramified primes converts `CofiniteEulerPolyEq` to `CofiniteSatakeEq`
(`\label{lem:isobaric-total-rank-eq}`). -/
theorem cofiniteSatakeEq_of_cofiniteEulerPolyEq_enlarged {S : Finset ℕ} {P₁ P₂ : Multiset κ}
    (h : CofiniteEulerPolyEq S P₁ P₂) :
    CofiniteSatakeEq (S ∪ isobaricRamifiedPrimes P₁ ∪ isobaricRamifiedPrimes P₂) P₁ P₂ := by
  let S' := S ∪ isobaricRamifiedPrimes P₁ ∪ isobaricRamifiedPrimes P₂
  have hS₁ : isobaricRamifiedPrimes P₁ ⊆ S' := fun p hp => by simp [S', hp]
  have hS₂ : isobaricRamifiedPrimes P₂ ⊆ S' := fun p hp => by simp [S', hp]
  apply (cofiniteEulerPolyEq_iff_cofiniteSatakeEq hS₁ hS₂).mp
  intro p hp hpS'
  exact h p hp (fun hpS => hpS' (by simp [S', hpS]))

private lemma exists_prime_notMem (S : Finset ℕ) : ∃ p : ℕ, Nat.Prime p ∧ p ∉ S := by
  rcases Nat.exists_infinite_primes (S.sup id + 1) with ⟨p, hge, hp⟩
  refine ⟨p, hp, fun hpS => ?_⟩
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hpS
  omega

/-- Cofinite Satake multiset agreement outside any finite set $S$ forces equality of total ranks
$\sum_{i=1}^{r_1} n_i = \sum_{j=1}^{r_2} m_j$ (`\label{lem:isobaric-total-rank-eq}`). -/
theorem isobaricRank_eq_of_cofiniteSatakeEq {S : Finset ℕ} {P₁ P₂ : Multiset κ}
    (h : CofiniteSatakeEq S P₁ P₂) :
    isobaricRank P₁ = isobaricRank P₂ := by
  let S' := S ∪ isobaricRamifiedPrimes P₁ ∪ isobaricRamifiedPrimes P₂
  rcases exists_prime_notMem S' with ⟨p, hp, hpS'⟩
  have hpS : p ∉ S := fun hm => hpS' (by simp [S', hm])
  have hp₁ : p ∉ isobaricRamifiedPrimes P₁ := fun hm => hpS' (by simp [S', hm])
  have hp₂ : p ∉ isobaricRamifiedPrimes P₂ := fun hm => hpS' (by simp [S', hm])
  rw [← card_isobaricSatakeParams hp hp₁, ← card_isobaricSatakeParams hp hp₂, h p hp hpS]

/-- Cofinite local Euler-polynomial agreement outside any finite set $S$ forces equality of total
ranks (`\label{lem:isobaric-total-rank-eq}`). -/
theorem isobaricRank_eq_of_cofiniteEulerPolyEq {S : Finset ℕ} {P₁ P₂ : Multiset κ}
    (h : CofiniteEulerPolyEq S P₁ P₂) :
    isobaricRank P₁ = isobaricRank P₂ :=
  isobaricRank_eq_of_cofiniteSatakeEq (cofiniteSatakeEq_of_cofiniteEulerPolyEq_enlarged h)

/-- Single-constituent cancellation: erasing a common constituent $\pi \in P_1 \cap P_2$ preserves
cofinite Satake agreement outside $S$ while decreasing $r_1 + r_2$ by $2$
(`\label{thm:bipartite-summand-induction-smo}`). -/
theorem cofiniteSatakeEq_erase_of_mem [DecidableEq κ] {S : Finset ℕ} {P₁ P₂ : Multiset κ} {π : κ}
    (h₁ : π ∈ P₁) (h₂ : π ∈ P₂) (hsat : CofiniteSatakeEq S P₁ P₂) :
    CofiniteSatakeEq S (P₁.erase π) (P₂.erase π) := by
  intro p hp hpS
  have heq := hsat p hp hpS
  have hsplit₁ : P₁ = π ::ₘ P₁.erase π := (Multiset.cons_erase h₁).symm
  have hsplit₂ : P₂ = π ::ₘ P₂.erase π := (Multiset.cons_erase h₂).symm
  rw [hsplit₁, hsplit₂, isobaricSatakeParams_cons, isobaricSatakeParams_cons] at heq
  exact add_left_cancel heq

end IsobaricOperations

/-! ### Rankin–Selberg denominators, real pole orders, and cuspidal L-function systems -/

/-- Local Rankin–Selberg denominator $\prod_{(\alpha, \beta) \in A \times B} (1 - \alpha \beta X)$
attached to two Satake parameter multisets $A, B$ in $\mathbb{C}$
(`\label{def:rankin-selberg-denom-pole}`). -/
@[expose] noncomputable def rankinSelbergDenom (A B : Multiset ℂ) (X : ℂ) : ℂ :=
  ((A ×ˢ B).map fun z : ℂ × ℂ => 1 - z.fst * z.snd * X).prod

/-- Empty left multiset yields Rankin–Selberg denominator $1$
(`\label{def:rankin-selberg-denom-pole}`). -/
@[scoped simp] theorem rankinSelbergDenom_zero_left (B : Multiset ℂ) (X : ℂ) :
    rankinSelbergDenom 0 B X = 1 := by
  simp [rankinSelbergDenom]

/-- Singleton left multiset $\{\alpha\}$ gives $\prod_{\beta \in B} (1 - \alpha \beta X)$
(`\label{def:rankin-selberg-denom-pole}`). -/
theorem rankinSelbergDenom_singleton_left (α : ℂ) (B : Multiset ℂ) (X : ℂ) :
    rankinSelbergDenom {α} B X = (B.map fun β => 1 - α * β * X).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [rankinSelbergDenom]
  | @cons β B' ih =>
    have hprod :
        ({α} : Multiset ℂ) ×ˢ (β ::ₘ B') = {(α, β)} + ({α} : Multiset ℂ) ×ˢ B' := by
      rw [← Multiset.singleton_add β B', Multiset.product_add, Multiset.product_singleton]
    rw [rankinSelbergDenom, hprod, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton,
      Multiset.prod_singleton, ← rankinSelbergDenom, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Left additivity of `rankinSelbergDenom` (`\label{def:rankin-selberg-denom-pole}`). -/
@[scoped simp] theorem rankinSelbergDenom_add_left (A₁ A₂ B : Multiset ℂ) (X : ℂ) :
    rankinSelbergDenom (A₁ + A₂) B X =
      rankinSelbergDenom A₁ B X * rankinSelbergDenom A₂ B X := by
  simp [rankinSelbergDenom, Multiset.add_product, Multiset.map_add, Multiset.prod_add]

/-- Scaling the left Satake multiset by $c \in \mathbb{C}$ substitutes $X \mapsto c X$
(`\label{def:rankin-selberg-denom-pole}`). -/
theorem rankinSelbergDenom_scale_left (c : ℂ) (A B : Multiset ℂ) (X : ℂ) :
    rankinSelbergDenom (A.map (c * ·)) B X = rankinSelbergDenom A B (c * X) := by
  induction A using Multiset.induction_on with
  | empty => simp [rankinSelbergDenom]
  | @cons α A' ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add (c * α), rankinSelbergDenom_add_left,
      rankinSelbergDenom_singleton_left, ih, ← Multiset.singleton_add α A',
      rankinSelbergDenom_add_left, rankinSelbergDenom_singleton_left]
    congr 1
    congr 1
    exact Multiset.map_congr rfl fun β _ => by ring

private lemma rankinSelbergDenom_zero_right (A : Multiset ℂ) (X : ℂ) :
    rankinSelbergDenom A 0 X = 1 := by
  simp [rankinSelbergDenom]

private lemma rankinSelbergDenom_add_right (A B₁ B₂ : Multiset ℂ) (X : ℂ) :
    rankinSelbergDenom A (B₁ + B₂) X =
      rankinSelbergDenom A B₁ X * rankinSelbergDenom A B₂ X := by
  simp [rankinSelbergDenom, Multiset.product_add, Multiset.map_add, Multiset.prod_add]

/-- Real pole order $k \in \mathbb{Z}$ at $s = 1$: existence of a non-zero limit
$\lim_{\sigma \to 1^+} (\sigma - 1)^k L(\sigma) \in \mathbb{C} \setminus \{0\}$
(`\label{def:rankin-selberg-denom-pole}`). -/
@[expose] def HasRealPoleOrderAtOne (L : ℂ → ℂ) (k : ℤ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧
    Filter.Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) ^ k * L (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 c)

private lemma tendsto_sub_one_zpow_zero_of_pos {d : ℕ} (hd : 0 < d) :
    Filter.Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) ^ d) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
  have hsub : Filter.Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
    have hcont : Continuous (fun σ : ℝ => (σ : ℂ) - 1) :=
      Complex.continuous_ofReal.sub continuous_const
    have h1 : Filter.Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℂ) - 1)) :=
      hcont.continuousAt.tendsto
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hpow : Filter.Tendsto (fun z : ℂ => z ^ d) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow hd.ne'] using ((continuous_pow d).continuousAt (x := (0 : ℂ))).tendsto
  exact hpow.comp hsub

private lemma not_lt_of_hasRealPoleOrderAtOne {L : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasRealPoleOrderAtOne L k₁) (h₂ : HasRealPoleOrderAtOne L k₂) : ¬ k₁ < k₂ := by
  intro hlt
  rcases h₁ with ⟨c₁, _, ht₁⟩
  rcases h₂ with ⟨c₂, hc₂, ht₂⟩
  let d : ℕ := (k₂ - k₁).toNat
  have hd_pos : 0 < d := by omega
  have hd_eq : (d : ℤ) + k₁ = k₂ := by omega
  have hprod : Filter.Tendsto
      (fun σ : ℝ => ((σ : ℂ) - 1) ^ d * (((σ : ℂ) - 1) ^ k₁ * L (σ : ℂ)))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (0 * c₁)) :=
    (tendsto_sub_one_zpow_zero_of_pos hd_pos).mul ht₁
  rw [zero_mul] at hprod
  have hcongr :
      (fun σ : ℝ => ((σ : ℂ) - 1) ^ d * (((σ : ℂ) - 1) ^ k₁ * L (σ : ℂ))) =ᶠ[
        nhdsWithin 1 (Set.Ioi 1)]
      (fun σ : ℝ => ((σ : ℂ) - 1) ^ k₂ * L (σ : ℂ)) := by
    refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
    have hσ1 : (1 : ℝ) < σ := hσ
    have hne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ1.ne')
    dsimp only
    rw [← mul_assoc, ← zpow_natCast ((σ : ℂ) - 1) d, ← zpow_add₀ hne, hd_eq]
  have ht0 := hprod.congr' hcongr
  have : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hc₂ (tendsto_nhds_unique ht₂ ht0)

/-- Uniqueness of the real pole order at $s = 1$ (`\label{def:rankin-selberg-denom-pole}`). -/
theorem HasRealPoleOrderAtOne.unique {L : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasRealPoleOrderAtOne L k₁) (h₂ : HasRealPoleOrderAtOne L k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd hlt (not_lt_of_hasRealPoleOrderAtOne h₁ h₂)
  · rfl
  · exact absurd hgt (not_lt_of_hasRealPoleOrderAtOne h₂ h₁)

/-- Congruence of `HasRealPoleOrderAtOne` under eventual equality along $1^+$
(`\label{def:rankin-selberg-denom-pole}`). -/
theorem HasRealPoleOrderAtOne.congr {L₁ L₂ : ℂ → ℂ} {k : ℤ}
    (heq : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1), L₁ (σ : ℂ) = L₂ (σ : ℂ))
    (h : HasRealPoleOrderAtOne L₁ k) : HasRealPoleOrderAtOne L₂ k := by
  rcases h with ⟨c, hc, ht⟩
  refine ⟨c, hc, ht.congr' ?_⟩
  filter_upwards [heq] with σ hσ
  rw [hσ]

/-- Equality of $L_1, L_2$ on $(1, \infty)$ forces equality of their real pole orders at $s = 1$
(`\label{def:rankin-selberg-denom-pole}`). -/
theorem HasRealPoleOrderAtOne.unique_of_eq_on_Ioi {L₁ L₂ : ℂ → ℂ} {k₁ k₂ : ℤ}
    (heq : ∀ σ : ℝ, 1 < σ → L₁ (σ : ℂ) = L₂ (σ : ℂ))
    (h₁ : HasRealPoleOrderAtOne L₁ k₁) (h₂ : HasRealPoleOrderAtOne L₂ k₂) : k₁ = k₂ :=
  (h₁.congr (eventually_nhdsWithin_of_forall heq)).unique h₂

/-- Constant function $1$ has real pole order $0$ at $s = 1$
(`\label{def:rankin-selberg-denom-pole}`). -/
theorem hasRealPoleOrderAtOne_one : HasRealPoleOrderAtOne (fun _ : ℂ => (1 : ℂ)) 0 := by
  refine ⟨1, one_ne_zero, ?_⟩
  simpa only [zpow_zero, mul_one] using
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1 : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 1))

/-- Continuity and non-vanishing at $s = 1$ imply real pole order $0$
(`\label{def:rankin-selberg-denom-pole}`). -/
theorem hasRealPoleOrderAtOne_zero_of_continuousAt {L : ℂ → ℂ}
    (hc : ContinuousAt L 1) (hne : L 1 ≠ 0) : HasRealPoleOrderAtOne L 0 := by
  refine ⟨L 1, hne, ?_⟩
  have ht : Filter.Tendsto (fun σ : ℝ => L (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (L 1)) :=
    (hc.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  simpa only [zpow_zero, one_mul] using ht

/-- Multiplicativity of real pole orders at $s = 1$ (`\label{def:rankin-selberg-denom-pole}`). -/
theorem HasRealPoleOrderAtOne.mul {L₁ L₂ : ℂ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasRealPoleOrderAtOne L₁ k₁) (h₂ : HasRealPoleOrderAtOne L₂ k₂) :
    HasRealPoleOrderAtOne (fun s => L₁ s * L₂ s) (k₁ + k₂) := by
  rcases h₁ with ⟨c₁, hc₁, ht₁⟩
  rcases h₂ with ⟨c₂, hc₂, ht₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, (ht₁.mul ht₂).congr' ?_⟩
  refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
  have hσ1 : (1 : ℝ) < σ := hσ
  have hne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ1.ne')
  calc
    ((σ : ℂ) - 1) ^ k₁ * L₁ (σ : ℂ) * (((σ : ℂ) - 1) ^ k₂ * L₂ (σ : ℂ)) =
        (((σ : ℂ) - 1) ^ k₁ * ((σ : ℂ) - 1) ^ k₂) * (L₁ (σ : ℂ) * L₂ (σ : ℂ)) := by ring
    _ = ((σ : ℂ) - 1) ^ (k₁ + k₂) * (L₁ (σ : ℂ) * L₂ (σ : ℂ)) := by rw [← zpow_add₀ hne]

/-- A Rankin–Selberg cuspidal $L$-function system on a cuspidal Satake family $\kappa$ provides
partial $L$-functions $L^S(s, \pi \times \widetilde{\sigma})$ with convergent unramified Euler
products on $\mathrm{Re}(s) > 1$, simple poles at $s = 1$ on the diagonal $\pi = \sigma$, and
continuity with non-vanishing on $\mathrm{Re}(w) \ge 1$ away from $(\pi = \sigma, w = 1)$
(`\label{def:rankin-selberg-cuspidal-system}`). -/
@[expose] def IsRankinSelbergCuspidalSystem (κ : Type*) [CuspidalSatakeFamily κ]
    (partialL : Finset ℕ → κ → κ → ℂ → ℂ) : Prop :=
  (∀ (S : Finset ℕ) (π σ : κ) {s : ℂ},
    CuspidalSatakeFamily.ramifiedPrimes π ⊆ S →
    CuspidalSatakeFamily.ramifiedPrimes σ ⊆ S →
    1 < s.re →
    HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom
          (CuspidalSatakeFamily.satakeParams π p)
          ((CuspidalSatakeFamily.satakeParams σ p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)))⁻¹)
      (partialL S π σ s)) ∧
  (∀ (S : Finset ℕ) (π : κ),
    CuspidalSatakeFamily.ramifiedPrimes π ⊆ S →
    HasRealPoleOrderAtOne (partialL S π π) 1) ∧
  (∀ (S : Finset ℕ) (π σ : κ) {w : ℂ},
    CuspidalSatakeFamily.ramifiedPrimes π ⊆ S →
    CuspidalSatakeFamily.ramifiedPrimes σ ⊆ S →
    1 ≤ w.re →
    (π ≠ σ ∨ w ≠ 1) →
    ContinuousAt (partialL S π σ) w ∧ partialL S π σ w ≠ 0)

section IsobaricPartialLDefs

variable {κ : Type*}

/-- Isobaric partial Rankin–Selberg $L$-function
$L^S(s, P \times \widetilde{Q}) =
  \prod_{\tau \in Q} \prod_{\pi \in P} L^S(s, \pi \times \widetilde{\tau})$
(`\label{def:rankin-selberg-cuspidal-system}`). -/
@[expose] noncomputable def isobaricPartialL (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (P Q : Multiset κ) (s : ℂ) : ℂ :=
  (Q.map fun τ => (P.map fun π => partialL S π τ s).prod).prod

/-- Empty left multiset gives `isobaricPartialL` equal to $1$
(`\label{def:rankin-selberg-cuspidal-system}`). -/
@[scoped simp] theorem isobaricPartialL_zero_left (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (Q : Multiset κ) (s : ℂ) :
    isobaricPartialL partialL S 0 Q s = 1 := by
  simp [isobaricPartialL, Multiset.prod_eq_one]

/-- Empty right multiset gives `isobaricPartialL` equal to $1$
(`\label{def:rankin-selberg-cuspidal-system}`). -/
@[scoped simp] theorem isobaricPartialL_zero_right (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (P : Multiset κ) (s : ℂ) :
    isobaricPartialL partialL S P 0 s = 1 := by
  simp [isobaricPartialL]

/-- Singleton right multiset $\{\tau\}$ gives
$\prod_{\pi \in P} L^S(s, \pi \times \widetilde{\tau})$
(`\label{def:rankin-selberg-cuspidal-system}`). -/
@[scoped simp] theorem isobaricPartialL_singleton_right (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (P : Multiset κ) (τ : κ) (s : ℂ) :
    isobaricPartialL partialL S P {τ} s = (P.map fun π => partialL S π τ s).prod := by
  simp [isobaricPartialL]

/-- Left multiplicativity of `isobaricPartialL` (`\label{def:rankin-selberg-cuspidal-system}`). -/
@[scoped simp] theorem isobaricPartialL_add_left (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (P₁ P₂ Q : Multiset κ) (s : ℂ) :
    isobaricPartialL partialL S (P₁ + P₂) Q s =
      isobaricPartialL partialL S P₁ Q s * isobaricPartialL partialL S P₂ Q s := by
  simp only [isobaricPartialL, Multiset.map_add, Multiset.prod_add]
  exact Multiset.prod_map_mul

/-- Right multiplicativity of `isobaricPartialL` (`\label{def:rankin-selberg-cuspidal-system}`). -/
@[scoped simp] theorem isobaricPartialL_add_right (partialL : Finset ℕ → κ → κ → ℂ → ℂ)
    (S : Finset ℕ) (P Q₁ Q₂ : Multiset κ) (s : ℂ) :
    isobaricPartialL partialL S P (Q₁ + Q₂) s =
      isobaricPartialL partialL S P Q₁ s * isobaricPartialL partialL S P Q₂ s := by
  simp [isobaricPartialL, Multiset.map_add, Multiset.prod_add]

end IsobaricPartialLDefs

section RankinSelbergIsobaric

variable {κ : Type*} [CuspidalSatakeFamily κ]

private lemma hasProd_isobaricPartialL_singleton_right {partialL : Finset ℕ → κ → κ → ℂ → ℂ}
    (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P : Multiset κ} {τ : κ} {s : ℂ}
    (hP : isobaricRamifiedPrimes P ⊆ S) (hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S)
    (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom
          (isobaricSatakeParams P p)
          ((isobaricSatakeParams {τ} p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)))⁻¹)
      (isobaricPartialL partialL S P {τ} s) := by
  induction P using Multiset.induction_on with
  | empty =>
    simpa only [isobaricSatakeParams_zero, rankinSelbergDenom_zero_left, inv_one, ite_self,
      isobaricPartialL_zero_left] using (hasProd_one : HasProd (fun _ : Nat.Primes => (1 : ℂ)) 1)
  | @cons π P' ih =>
    have hπ : CuspidalSatakeFamily.ramifiedPrimes π ⊆ S :=
      (ramifiedPrimes_subset_isobaricRamifiedPrimes (Multiset.mem_cons_self π P')).trans hP
    have hP' : isobaricRamifiedPrimes P' ⊆ S :=
      (isobaricRamifiedPrimes_tail_subset π P').trans hP
    have hp_π := hsys.left S π τ hπ hτ hs
    have hp_rest := ih hP'
    have hmul := hp_π.mul hp_rest
    have hval : partialL S π τ s * isobaricPartialL partialL S P' {τ} s =
        isobaricPartialL partialL S (π ::ₘ P') {τ} s := by
      simp only [isobaricPartialL_singleton_right, Multiset.map_cons, Multiset.prod_cons]
    rw [hval] at hmul
    refine hmul.congr_fun fun p => ?_
    by_cases hpS : (p : ℕ) ∈ S
    · simp [hpS]
    · simp only [hpS, ↓reduceIte, isobaricSatakeParams_cons, isobaricSatakeParams_singleton,
        rankinSelbergDenom_add_left, mul_inv]

/-- Convergent Euler product of `isobaricPartialL` built solely from `isobaricSatakeParams` on
$\mathrm{Re}(s) > 1$ (`\label{prop:isobaric-partial-l-euler-pole}`). -/
theorem hasProd_isobaricPartialL {partialL : Finset ℕ → κ → κ → ℂ → ℂ}
    (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P Q : Multiset κ} {s : ℂ}
    (hP : isobaricRamifiedPrimes P ⊆ S) (hQ : isobaricRamifiedPrimes Q ⊆ S) (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom
          (isobaricSatakeParams P p)
          ((isobaricSatakeParams Q p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)))⁻¹)
      (isobaricPartialL partialL S P Q s) := by
  induction Q using Multiset.induction_on with
  | empty =>
    simpa only [isobaricSatakeParams_zero, Multiset.map_zero, rankinSelbergDenom_zero_right,
      inv_one, ite_self, isobaricPartialL_zero_right] using
      (hasProd_one : HasProd (fun _ : Nat.Primes => (1 : ℂ)) 1)
  | @cons τ Q' ih =>
    have hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S :=
      (ramifiedPrimes_subset_isobaricRamifiedPrimes (Multiset.mem_cons_self τ Q')).trans hQ
    have hQ' : isobaricRamifiedPrimes Q' ⊆ S :=
      (isobaricRamifiedPrimes_tail_subset τ Q').trans hQ
    have h1 := hasProd_isobaricPartialL_singleton_right hsys hP hτ hs
    have h2 := ih hQ'
    have hmul := h1.mul h2
    have hval : isobaricPartialL partialL S P {τ} s * isobaricPartialL partialL S P Q' s =
        isobaricPartialL partialL S P (τ ::ₘ Q') s := by
      rw [← Multiset.singleton_add τ Q', isobaricPartialL_add_right]
    rw [hval] at hmul
    refine hmul.congr_fun fun p => ?_
    by_cases hpS : (p : ℕ) ∈ S
    · simp [hpS]
    · simp only [hpS, ↓reduceIte, isobaricSatakeParams_singleton, isobaricSatakeParams_cons,
        Multiset.map_add, rankinSelbergDenom_add_right, mul_inv]

/-- Cofinite Satake equality outside $S$ forces equality of isobaric partial $L$-functions on
$\mathrm{Re}(s) > 1$ via `HasProd.unique` (`\label{prop:isobaric-partial-l-euler-pole}`). -/
theorem isobaricPartialL_eq_of_cofiniteSatakeEq {partialL : Finset ℕ → κ → κ → ℂ → ℂ}
    (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P₁ P₂ Q : Multiset κ}
    (hP₁ : isobaricRamifiedPrimes P₁ ⊆ S) (hP₂ : isobaricRamifiedPrimes P₂ ⊆ S)
    (hQ : isobaricRamifiedPrimes Q ⊆ S)
    (hsat : CofiniteSatakeEq S P₁ P₂) {s : ℂ} (hs : 1 < s.re) :
    isobaricPartialL partialL S P₁ Q s = isobaricPartialL partialL S P₂ Q s := by
  have hp₁ := hasProd_isobaricPartialL hsys hP₁ hQ hs
  have hp₂ := hasProd_isobaricPartialL hsys hP₂ hQ hs
  have hp₂' : HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom
          (isobaricSatakeParams P₁ p)
          ((isobaricSatakeParams Q p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)))⁻¹)
      (isobaricPartialL partialL S P₂ Q s) := by
    refine hp₂.congr_fun fun p => ?_
    by_cases hpS : (p : ℕ) ∈ S
    · simp [hpS]
    · simp only [hpS, ↓reduceIte, hsat p p.prop hpS]
  exact hp₁.unique hp₂'

/-- Real pole order at $s = 1$ of `isobaricPartialL` against a singleton cuspidal constituent
$\{\tau\}$ equals the exact multiplicity $\mathrm{mult}(\tau, P)$
(`\label{prop:isobaric-partial-l-euler-pole}`). -/
theorem hasRealPoleOrderAtOne_isobaricPartialL_singleton_right [DecidableEq κ]
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} (P : Multiset κ) (τ : κ)
    (hP : isobaricRamifiedPrimes P ⊆ S) (hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S) :
    HasRealPoleOrderAtOne (isobaricPartialL partialL S P {τ}) (P.count τ : ℤ) := by
  induction P using Multiset.induction_on with
  | empty =>
    have hfn : isobaricPartialL partialL S 0 {τ} = fun _ => 1 := funext fun s =>
      isobaricPartialL_zero_left partialL S {τ} s
    rw [hfn, Multiset.count_zero, Nat.cast_zero]
    exact hasRealPoleOrderAtOne_one
  | @cons π P' ih =>
    have hπ : CuspidalSatakeFamily.ramifiedPrimes π ⊆ S :=
      (ramifiedPrimes_subset_isobaricRamifiedPrimes (Multiset.mem_cons_self π P')).trans hP
    have hP' : isobaricRamifiedPrimes P' ⊆ S :=
      (isobaricRamifiedPrimes_tail_subset π P').trans hP
    have hfn : isobaricPartialL partialL S (π ::ₘ P') {τ} =
        fun s => partialL S π τ s * isobaricPartialL partialL S P' {τ} s := by
      funext s
      simp only [isobaricPartialL_singleton_right, Multiset.map_cons, Multiset.prod_cons]
    rw [hfn]
    by_cases hEq : π = τ
    · subst hEq
      have hp_diag := hsys.right.left S π hπ
      have hmul := hp_diag.mul (ih hP')
      have hcnt : ((π ::ₘ P').count π : ℤ) = 1 + (P'.count π : ℤ) := by
        rw [Multiset.count_cons_self]
        omega
      rwa [hcnt]
    · have hreg := hsys.right.right S π τ (w := 1) hπ hτ (by norm_num) (Or.inl hEq)
      have hp_off := hasRealPoleOrderAtOne_zero_of_continuousAt hreg.left hreg.right
      have hmul := hp_off.mul (ih hP')
      have hcnt : ((π ::ₘ P').count τ : ℤ) = 0 + (P'.count τ : ℤ) := by
        rw [Multiset.count_cons_of_ne (Ne.symm hEq), zero_add]
      rwa [hcnt]

/-- Real pole order at $s = 1$ of `isobaricPartialL partialL S P Q` equals
$\sum_{\tau \in Q} \mathrm{mult}(\tau, P)$ (`\label{prop:isobaric-partial-l-euler-pole}`). -/
theorem hasRealPoleOrderAtOne_isobaricPartialL [DecidableEq κ]
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} (P Q : Multiset κ)
    (hP : isobaricRamifiedPrimes P ⊆ S) (hQ : isobaricRamifiedPrimes Q ⊆ S) :
    HasRealPoleOrderAtOne (isobaricPartialL partialL S P Q)
      (Q.map fun τ => (P.count τ : ℤ)).sum := by
  induction Q using Multiset.induction_on with
  | empty =>
    have hfn : isobaricPartialL partialL S P 0 = fun _ => 1 := funext fun s =>
      isobaricPartialL_zero_right partialL S P s
    rw [hfn, Multiset.map_zero, Multiset.sum_zero]
    exact hasRealPoleOrderAtOne_one
  | @cons τ Q' ih =>
    have hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S :=
      (ramifiedPrimes_subset_isobaricRamifiedPrimes (Multiset.mem_cons_self τ Q')).trans hQ
    have hQ' : isobaricRamifiedPrimes Q' ⊆ S :=
      (isobaricRamifiedPrimes_tail_subset τ Q').trans hQ
    have hfn : isobaricPartialL partialL S P (τ ::ₘ Q') =
        fun s => isobaricPartialL partialL S P {τ} s * isobaricPartialL partialL S P Q' s := by
      funext s
      rw [← Multiset.singleton_add τ Q', isobaricPartialL_add_right]
    rw [hfn, Multiset.map_cons, Multiset.sum_cons]
    exact (hasRealPoleOrderAtOne_isobaricPartialL_singleton_right hsys P τ hP hτ).mul (ih hQ')

/-- Multiplicity extraction: cofinite Satake agreement outside any finite set $S$ forces equal
multiplicities for every cuspidal constituent $\tau \in \kappa$
(`\label{prop:isobaric-partial-l-euler-pole}`). -/
theorem count_eq_of_cofiniteSatakeEq [DecidableEq κ]
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P₁ P₂ : Multiset κ} (hsat : CofiniteSatakeEq S P₁ P₂) (τ : κ) :
    P₁.count τ = P₂.count τ := by
  let S' :=
    S ∪ isobaricRamifiedPrimes P₁ ∪ isobaricRamifiedPrimes P₂ ∪
      CuspidalSatakeFamily.ramifiedPrimes τ
  have hS : S ⊆ S' := fun p hp => by simp [S', hp]
  have hP₁ : isobaricRamifiedPrimes P₁ ⊆ S' := fun p hp => by simp [S', hp]
  have hP₂ : isobaricRamifiedPrimes P₂ ⊆ S' := fun p hp => by simp [S', hp]
  have hτ : CuspidalSatakeFamily.ramifiedPrimes τ ⊆ S' := fun p hp => by simp [S', hp]
  have hτ_iso : isobaricRamifiedPrimes ({τ} : Multiset κ) ⊆ S' := by
    simpa [isobaricRamifiedPrimes] using hτ
  have heq : ∀ σ : ℝ, 1 < σ →
      isobaricPartialL partialL S' P₁ {τ} (σ : ℂ) =
        isobaricPartialL partialL S' P₂ {τ} (σ : ℂ) := fun σ hσ =>
    isobaricPartialL_eq_of_cofiniteSatakeEq hsys hP₁ hP₂ hτ_iso
      (cofiniteSatakeEq_mono hS hsat) (by simpa using hσ)
  have hp₁ := hasRealPoleOrderAtOne_isobaricPartialL_singleton_right hsys P₁ τ hP₁ hτ
  have hp₂ := hasRealPoleOrderAtOne_isobaricPartialL_singleton_right hsys P₂ τ hP₂ hτ
  exact Int.ofNat.inj (HasRealPoleOrderAtOne.unique_of_eq_on_Ioi heq hp₁ hp₂)

/-- Bipartite constituent matching: if $P_1$ and $P_2$ agree on cofinite primes outside $S$, every
constituent $\pi \in P_1$ also occurs in $P_2$
(`\label{prop:isobaric-partial-l-euler-pole}`). -/
theorem mem_right_of_mem_left_of_cofiniteSatakeEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P₁ P₂ : Multiset κ} (h : CofiniteSatakeEq S P₁ P₂)
    {π : κ} (hπ : π ∈ P₁) : π ∈ P₂ := by
  classical
  rw [← Multiset.count_pos] at hπ ⊢
  rw [← count_eq_of_cofiniteSatakeEq hsys h π]
  exact hπ

private lemma summand_induction_aux
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL) :
    ∀ (M : ℕ) {S : Finset ℕ} {P₁ P₂ : Multiset κ},
      P₁.card + P₂.card = M → CofiniteSatakeEq S P₁ P₂ → P₁ = P₂ := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro S P₁ P₂ hcard hsat
    by_cases h0 : P₁ = 0
    · subst h0
      have hrk : isobaricRank P₂ = 0 := by
        simpa [isobaricRank_zero] using (isobaricRank_eq_of_cofiniteSatakeEq hsat).symm
      exact ((isobaricRank_eq_zero_iff P₂).mp hrk).symm
    · rcases Multiset.exists_mem_of_ne_zero h0 with ⟨π₁, hmem₁⟩
      have hmem₂ : π₁ ∈ P₂ := mem_right_of_mem_left_of_cofiniteSatakeEq hsys hsat hmem₁
      have herase_sat : CofiniteSatakeEq S (P₁.erase π₁) (P₂.erase π₁) :=
        cofiniteSatakeEq_erase_of_mem hmem₁ hmem₂ hsat
      have hcard₁ : (P₁.erase π₁).card + 1 = P₁.card := Multiset.card_erase_add_one hmem₁
      have hcard₂ : (P₂.erase π₁).card + 1 = P₂.card := Multiset.card_erase_add_one hmem₂
      have hlt : (P₁.erase π₁).card + (P₂.erase π₁).card < M := by omega
      have heq_erase : P₁.erase π₁ = P₂.erase π₁ :=
        ih ((P₁.erase π₁).card + (P₂.erase π₁).card) hlt rfl herase_sat
      calc
        P₁ = π₁ ::ₘ P₁.erase π₁ := (Multiset.cons_erase hmem₁).symm
        _ = π₁ ::ₘ P₂.erase π₁ := by rw [heq_erase]
        _ = P₂ := Multiset.cons_erase hmem₂

/-- **Unitary Isobaric Strong Multiplicity One by Induction on Total Summand Count**:
if two unitary isobaric sums $P_1 = \boxplus_{i=1}^{r_1} \pi_i$ and
$P_2 = \boxplus_{j=1}^{r_2} \sigma_j$ across arbitrary positive-rank partitions agree on Satake
multisets outside any finite prime set $S$, strong induction on $r_1 + r_2$ proves $P_1 = P_2$
(`\label{thm:bipartite-summand-induction-smo}`). -/
theorem isobaricSum_eq_of_cofinite_satake_eq_by_summand_induction
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P₁ P₂ : Multiset κ} (hsat : CofiniteSatakeEq S P₁ P₂) :
    P₁ = P₂ :=
  summand_induction_aux hsys (P₁.card + P₂.card) rfl hsat

/-- Unitary Isobaric Strong Multiplicity One from cofinite local Euler-polynomial equality
$P_p(P_1, X) = P_p(P_2, X)$ outside an arbitrary finite prime set $S$
(`\label{thm:bipartite-summand-induction-smo}`). -/
theorem isobaricSum_eq_of_cofiniteEulerPolyEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P₁ P₂ : Multiset κ} (heul : CofiniteEulerPolyEq S P₁ P₂) :
    P₁ = P₂ :=
  isobaricSum_eq_of_cofinite_satake_eq_by_summand_induction hsys
    (cofiniteSatakeEq_of_cofiniteEulerPolyEq_enlarged heul)

/-- Cofinite Satake equality recovers exact equality of rank partition multisets
$\{n_1, \dots, n_{r_1}\} = \{m_1, \dots, m_{r_2}\}$
(`\label{thm:bipartite-summand-induction-smo}`). -/
theorem rankPartition_eq_of_cofiniteSatakeEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {S : Finset ℕ} {P₁ P₂ : Multiset κ} (hsat : CofiniteSatakeEq S P₁ P₂) :
    rankPartition P₁ = rankPartition P₂ := by
  rw [isobaricSum_eq_of_cofinite_satake_eq_by_summand_induction hsys hsat]

/-! ### Indexed bipartite permutation equivalence across arbitrary rank partitions -/

/-- Unitary isobaric sum $\boxplus_{i=0}^{r-1} \pi_i$ of a finite indexed tuple of cuspidal
constituents (`\label{cor:indexed-isobaric-perm-equiv}`). -/
@[expose] def indexedIsobaricSum {r : ℕ} (π : Fin r → κ) : Multiset κ :=
  ↑(List.ofFn π)

private def finSuccLiftEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 (fun j => (e j).succ)
  invFun := Fin.cases 0 (fun j => (e.symm j).succ)
  left_inv i := Fin.cases rfl (fun j => by simp) i
  right_inv i := Fin.cases rfl (fun j => by simp) i

private def finSwapZeroOneEquiv (n : ℕ) : Fin (n + 2) ≃ Fin (n + 2) where
  toFun := Fin.cases 1 (Fin.cases 0 (fun k => k.succ.succ))
  invFun := Fin.cases 1 (Fin.cases 0 (fun k => k.succ.succ))
  left_inv i := Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  right_inv i := Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i

private lemma exists_fin_equiv_of_list_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂.get (e i) = l₁.get i
  | _, _, List.Perm.nil => ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
  | _ :: l₁, _ :: l₂, List.Perm.cons _ hperm => by
    rcases exists_fin_equiv_of_list_perm hperm with ⟨e', he'⟩
    exact ⟨finSuccLiftEquiv e', fun i => Fin.cases rfl (fun j => he' j) i⟩
  | _ :: _ :: l, _ :: _ :: _, List.Perm.swap _ _ _ =>
    ⟨finSwapZeroOneEquiv l.length, Fin.cases rfl (Fin.cases rfl (fun _ => rfl))⟩
  | _, _, List.Perm.trans h₁ h₂ => by
    rcases exists_fin_equiv_of_list_perm h₁ with ⟨e₁, he₁⟩
    rcases exists_fin_equiv_of_list_perm h₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => (he₂ (e₁ i)).trans (he₁ i)⟩

/-- Indexed bipartite permutation equivalence: if $\prod_{i=0}^{r_1-1} P_p(\pi_i, X) =
\prod_{j=0}^{r_2-1} P_p(\sigma_j, X)$ for all primes $p \notin S$, then $r_1 = r_2$ and there is a
bijection $e : \mathrm{Fin}\,r_1 \simeq \mathrm{Fin}\,r_2$ matching constituents and ranks
(`\label{cor:indexed-isobaric-perm-equiv}`). -/
theorem exists_fin_equiv_of_cofiniteEulerPolyEq
    {partialL : Finset ℕ → κ → κ → ℂ → ℂ} (hsys : IsRankinSelbergCuspidalSystem κ partialL)
    {r₁ r₂ : ℕ} (π : Fin r₁ → κ) (σ : Fin r₂ → κ) {S : Finset ℕ}
    (heul : CofiniteEulerPolyEq S (indexedIsobaricSum π) (indexedIsobaricSum σ)) :
    r₁ = r₂ ∧
      ∃ e : Fin r₁ ≃ Fin r₂,
        (∀ i : Fin r₁, σ (e i) = π i) ∧
          (∀ i : Fin r₁,
            CuspidalSatakeFamily.rank (σ (e i)) = CuspidalSatakeFamily.rank (π i)) := by
  have hmset : indexedIsobaricSum π = indexedIsobaricSum σ :=
    isobaricSum_eq_of_cofiniteEulerPolyEq hsys heul
  have hperm : (List.ofFn π).Perm (List.ofFn σ) := Multiset.coe_eq_coe.mp hmset
  have hlen : r₁ = r₂ := by simpa [List.length_ofFn] using hperm.length_eq
  rcases exists_fin_equiv_of_list_perm hperm with ⟨e₀, he₀⟩
  let cast₁ : Fin r₁ ≃ Fin (List.ofFn π).length := finCongr (List.length_ofFn).symm
  let cast₂ : Fin (List.ofFn σ).length ≃ Fin r₂ := finCongr List.length_ofFn
  let e : Fin r₁ ≃ Fin r₂ := (cast₁.trans e₀).trans cast₂
  have hmatch : ∀ i : Fin r₁, σ (e i) = π i := by
    intro i
    have hget := he₀ (cast₁ i)
    rw [List.get_ofFn, List.get_ofFn] at hget
    exact hget
  exact ⟨hlen, e, hmatch, fun i => congrArg CuspidalSatakeFamily.rank (hmatch i)⟩

end RankinSelbergIsobaric

/-! ### Non-vacuity witness via Dirichlet characters -/

section DirichletNonVacuity

private local instance instCuspidalSatakeFamilyDirichlet (N : ℕ) [NeZero N] :
    CuspidalSatakeFamily (DirichletCharacter ℂ N) where
  rank _ := 1
  rank_pos _ := Nat.one_pos
  ramifiedPrimes _ := N.primeFactors
  satakeParams χ p := {χ (p : ZMod N)}
  card_satakeParams _ _ _ := by simp
  zero_notMem_satakeParams χ {p} hp hmem := by
    have hndvd : ¬ p ∣ N := fun hd =>
      hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne N⟩)
    have hcop : p.Coprime N := hp.coprime_iff_not_dvd.mpr hndvd
    have hunit : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime p N).mpr hcop
    rcases hunit with ⟨u, hu⟩
    have hnorm : ‖χ (p : ZMod N)‖ = 1 := by
      simpa only [← hu] using DirichletCharacter.unit_norm_eq_one χ u
    intro hzero
    rw [Multiset.mem_singleton] at hzero
    rw [← hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm

private noncomputable def dirichletPartialL (N : ℕ) [NeZero N] (S : Finset ℕ)
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) (p : ZMod N) * (p : ℂ) ^ (-s))) *
    DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s

private lemma dirichlet_euler_factor_ne_zero {N : ℕ} (ψ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : Nat.Prime p) {w : ℂ} (hw : 1 ≤ w.re) :
    1 - ψ (p : ZMod N) * (p : ℂ) ^ (-w) ≠ 0 := by
  have hp_pos : 0 < p := hp.pos
  have h1 : ‖ψ (p : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ (p : ZMod N)
  have h2 : ‖(p : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
    rw [Complex.norm_natCast_cpow_of_pos hp_pos, Complex.neg_re]
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    calc
      (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (neg_le_neg hw)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp_real (by norm_num)
      _ = 1 / 2 := by norm_num
  have hnorm : ‖ψ (p : ZMod N) * (p : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (ψ (p : ZMod N)), norm_nonneg ((p : ℂ) ^ (-w))]
  intro hzero
  have heq : ψ (p : ZMod N) * (p : ℂ) ^ (-w) = 1 := (sub_eq_zero.mp hzero).symm
  rw [heq, norm_one] at hnorm
  norm_num at hnorm

private lemma dirichlet_conj_eq_inv_of_prime_notMem {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : Nat.Prime p) (hpN : p ∉ N.primeFactors) :
    starRingEnd ℂ (χ (p : ZMod N)) = χ⁻¹ (p : ZMod N) := by
  have hndvd : ¬ p ∣ N := fun hd => hpN (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne N⟩)
  have hunit : IsUnit (p : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hndvd)
  rcases hunit with ⟨u, hu⟩
  have hnorm : ‖χ (p : ZMod N)‖ = 1 := by
    simpa only [← hu] using DirichletCharacter.unit_norm_eq_one χ u
  have hsq : χ (p : ZMod N) * starRingEnd ℂ (χ (p : ZMod N)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hinv : χ⁻¹ (p : ZMod N) = (χ (p : ZMod N))⁻¹ := by
    rw [← hu, MulChar.inv_apply, Ring.inverse_unit, ← MulChar.coe_toUnitHom, map_inv,
      Units.val_inv_eq_inv_val, MulChar.coe_toUnitHom]
  have hne : χ (p : ZMod N) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [hinv]
  exact mul_left_cancel₀ hne (hsq.trans (mul_inv_cancel₀ hne).symm)

private lemma dirichlet_euler_hasProd (N : ℕ) [NeZero N] (S : Finset ℕ)
    (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ}
    (hS : N.primeFactors ⊆ S) (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        if (p : ℕ) ∈ S then (1 : ℂ)
        else (rankinSelbergDenom
          (CuspidalSatakeFamily.satakeParams χ₁ p)
          ((CuspidalSatakeFamily.satakeParams χ₂ p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)))⁻¹)
      (dirichletPartialL N S χ₁ χ₂ s) := by
  let ψ := χ₁ * χ₂⁻¹
  have hL := DirichletCharacter.LSeries_eulerProduct_hasProd ψ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ hs] at hL
  let g : Nat.Primes → ℂ := fun p =>
    if (p : ℕ) ∈ S then 1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s) else 1
  let SP : Finset Nat.Primes := (S.filter Nat.Prime).subtype (fun p => Nat.Prime p)
  have hg : HasProd g (∏ p ∈ SP, g p) := by
    have hf := Finset.hasProd SP g
    rw [hasProd_subtype_iff_mulIndicator] at hf
    refine hf.congr_fun fun p => ?_
    by_cases hpSP : p ∈ SP
    · simp [hpSP]
    · have hpS : (p : ℕ) ∉ S := fun hm =>
        hpSP (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hm, p.prop⟩))
      simp [hpSP, g, hpS]
  have hprod_eq : ∏ p ∈ SP, g p =
      ∏ p ∈ S.filter Nat.Prime, (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s)) := by
    calc
      ∏ p ∈ SP, g p = ∏ p ∈ SP, (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s)) :=
        Finset.prod_congr rfl fun p hp => by
          have hpS : (p : ℕ) ∈ S := (Finset.mem_filter.mp (Finset.mem_subtype.mp hp)).1
          simp [g, hpS]
      _ = ∏ p ∈ S.filter Nat.Prime, (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s)) := by
        refine Finset.prod_bij (fun p _ => (p : ℕ)) (fun p hp => Finset.mem_subtype.mp hp)
          (fun _ _ _ _ h => Subtype.ext h) (fun n hn => ?_) (fun _ _ => rfl)
        exact ⟨⟨n, (Finset.mem_filter.mp hn).2⟩, Finset.mem_subtype.mpr hn, rfl⟩
  rw [hprod_eq] at hg
  have hmul := hg.mul hL
  change HasProd _ (dirichletPartialL N S χ₁ χ₂ s) at hmul
  refine hmul.congr_fun fun p => ?_
  by_cases hpS : (p : ℕ) ∈ S
  · have hne := dirichlet_euler_factor_ne_zero ψ p.prop hs.le
    simp [g, hpS, mul_inv_cancel₀ hne]
  · have hpN : (p : ℕ) ∉ N.primeFactors := fun hm => hpS (hS hm)
    have hconj := dirichlet_conj_eq_inv_of_prime_notMem χ₂ p.prop hpN
    have hdenom :
        rankinSelbergDenom
          (CuspidalSatakeFamily.satakeParams χ₁ p)
          ((CuspidalSatakeFamily.satakeParams χ₂ p).map (starRingEnd ℂ))
          ((p : ℂ) ^ (-s)) =
        1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s) := by
      change rankinSelbergDenom {χ₁ (p : ZMod N)}
        (({χ₂ (p : ZMod N)} : Multiset ℂ).map (starRingEnd ℂ)) ((p : ℂ) ^ (-s)) = _
      rw [Multiset.map_singleton, hconj, rankinSelbergDenom_singleton_left, Multiset.map_singleton,
        Multiset.prod_singleton, ← MulChar.mul_apply]
    simp [g, hpS, hdenom]

private lemma continuousAt_dirichlet_prefactor {N : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≠ 0) (ψ : DirichletCharacter ℂ N) (w : ℂ) :
    ContinuousAt (fun z : ℂ => ∏ p ∈ S, (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-z))) w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (continuousAt_const : ContinuousAt (fun _ : ℂ => (1 : ℂ)) w)
  | @insert p S' hpS ih =>
    have hfn : (fun z : ℂ => ∏ q ∈ insert p S', (1 - ψ (q : ZMod N) * (q : ℂ) ^ (-z))) =
        fun z : ℂ =>
          (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-z)) *
            ∏ q ∈ S', (1 - ψ (q : ZMod N) * (q : ℂ) ^ (-z)) := by
      funext z
      exact Finset.prod_insert hpS
    rw [hfn]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S'))
    have hcpow : ContinuousAt (fun z : ℂ => (p : ℂ) ^ (-z)) w :=
      ContinuousAt.const_cpow continuousAt_neg (Or.inl hp0)
    have ih' := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    exact (continuousAt_const.sub (continuousAt_const.mul hcpow)).mul ih'

private lemma isRankinSelbergCuspidalSystem_dirichlet (N : ℕ) [NeZero N] :
    IsRankinSelbergCuspidalSystem (DirichletCharacter ℂ N) (dirichletPartialL N) := by
  refine ⟨fun S χ₁ χ₂ s h₁ _ hs => dirichlet_euler_hasProd N S χ₁ χ₂ h₁ hs, ?_, ?_⟩
  · intro S χ _
    have hfn : dirichletPartialL N S χ χ = fun s : ℂ =>
        (∏ p ∈ S.filter Nat.Prime,
          (1 - (1 : DirichletCharacter ℂ N) (p : ZMod N) * (p : ℂ) ^ (-s))) *
          DirichletCharacter.LFunctionTrivChar N s := by
      funext s
      simp [dirichletPartialL, DirichletCharacter.LFunctionTrivChar]
    rw [hfn]
    let pre : ℂ → ℂ := fun s =>
      ∏ p ∈ S.filter Nat.Prime, (1 - (1 : DirichletCharacter ℂ N) (p : ZMod N) * (p : ℂ) ^ (-s))
    have hpre_cont : ContinuousAt pre 1 :=
      continuousAt_dirichlet_prefactor (S.filter Nat.Prime)
        (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero) (1 : DirichletCharacter ℂ N) 1
    have hpre_ne : pre 1 ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact dirichlet_euler_factor_ne_zero (1 : DirichletCharacter ℂ N)
        (Finset.mem_filter.mp hp).2 le_rfl
    have hres_ne : ∏ p ∈ N.primeFactors, (1 - ((p : ℂ)⁻¹)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hne1 : (p : ℂ) ≠ 1 := by exact_mod_cast hp_prime.ne_one
      intro h0
      have : (p : ℂ)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      exact hne1 (inv_eq_one.mp this)
    have hLres : Filter.Tendsto
        (fun σ : ℝ => ((σ : ℂ) - 1) ^ (1 : ℤ) * DirichletCharacter.LFunctionTrivChar N (σ : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹))) := by
      have htriv := DirichletCharacter.LFunctionTrivChar_residue_one (N := N)
      have hmap : Filter.Tendsto (fun σ : ℝ => (σ : ℂ))
          (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        · refine eventually_nhdsWithin_of_forall fun σ hσ => ?_
          have hσ1 : (1 : ℝ) < σ := hσ
          exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast hσ1.ne')
      exact (htriv.comp hmap).congr fun σ => by simp only [Function.comp_apply, zpow_one]
    have hpre_tend : Filter.Tendsto (fun σ : ℝ => pre (σ : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (pre 1)) :=
      (hpre_cont.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    refine ⟨pre 1 * ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹), mul_ne_zero hpre_ne hres_ne, ?_⟩
    have hmul := hpre_tend.mul hLres
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun σ _ => ?_)
    ring
  · intro S χ₁ χ₂ w _ _ hw hne
    have hpsi : w ≠ 1 ∨ χ₁ * χ₂⁻¹ ≠ 1 := by
      rcases hne with hχ | hw1
      · exact Or.inr fun hmul => hχ (mul_inv_eq_one.mp hmul)
      · exact Or.inl hw1
    have hpsi' : χ₁ * χ₂⁻¹ ≠ 1 ∨ w ≠ 1 := hpsi.symm
    have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (χ₁ * χ₂⁻¹)) w :=
      DirichletCharacter.differentiableAt_LFunction (χ₁ * χ₂⁻¹) w hpsi
    have hLne : DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) w ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ₁ * χ₂⁻¹) hpsi' hw
    have hpre_cont : ContinuousAt
        (fun z : ℂ =>
          ∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) (p : ZMod N) * (p : ℂ) ^ (-z))) w :=
      continuousAt_dirichlet_prefactor (S.filter Nat.Prime)
        (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero) (χ₁ * χ₂⁻¹) w
    have hpre_ne :
        (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) (p : ZMod N) * (p : ℂ) ^ (-w))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact dirichlet_euler_factor_ne_zero (χ₁ * χ₂⁻¹) (Finset.mem_filter.mp hp).2 hw
    exact ⟨hpre_cont.mul hdiff.continuousAt, mul_ne_zero hpre_ne hLne⟩

example :
    ∃ (partialL : Finset ℕ → DirichletCharacter ℂ 3 → DirichletCharacter ℂ 3 → ℂ → ℂ),
      IsRankinSelbergCuspidalSystem (DirichletCharacter ℂ 3) partialL ∧
        ∀ P₂ : Multiset (DirichletCharacter ℂ 3),
          CofiniteEulerPolyEq {3}
            ({1, MulChar.ringHomComp (quadraticChar (ZMod 3)) (Int.castRingHom ℂ)} :
              Multiset (DirichletCharacter ℂ 3)) P₂ →
          ({1, MulChar.ringHomComp (quadraticChar (ZMod 3)) (Int.castRingHom ℂ)} :
            Multiset (DirichletCharacter ℂ 3)) = P₂ := by
  refine ⟨dirichletPartialL 3, isRankinSelbergCuspidalSystem_dirichlet 3, fun P₂ heul => ?_⟩
  exact isobaricSum_eq_of_cofiniteEulerPolyEq (isRankinSelbergCuspidalSystem_dirichlet 3) heul

end DirichletNonVacuity

end PaperLib.NumberTheory.Automorphic
