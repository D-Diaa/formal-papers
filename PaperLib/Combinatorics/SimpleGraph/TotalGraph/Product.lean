/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TotalGraph.Basic

/-!
# Zero-Divisor Support Strata and Twin Structure on Direct-Product Semirings

This module develops coordinate zero-divisor supports, support strata, product cardinality
identities, total-graph adjacency, the sharp twin characterization on direct products of
zero-sum-free semirings with additively closed zero-divisors, and canonical dependent product
flattening semiring equivalences:

1. **Zero-divisor coordinate support and strata (`PaperLib.Semiring.zeroDivisorSupport`,
   `PaperLib.Semiring.zeroDivisorStratum`)**: support set $\{i \in \iota \mid x_i \in Z(S_i)\}$ of
   a tuple $x \in \prod_i S_i$, nonemptiness characterization of product zero-divisors, support
   strata $M_X = \{a \in Z(\prod_i S_i) \mid \mathrm{supp}_Z(a) = X\}$, pairwise disjointness,
   covering of `Set.univ` over nonempty subsets $X \subseteq \iota$, nonemptiness when factors are
   nontrivial, and finite product cardinality formulas (`ncard_zeroDivisors_compl_pi`,
   `ncard_zeroDivisors_pi_add_prod_compl`, `ncard_zeroDivisorStratum`,
   `sum_ncard_zeroDivisorStratum_eq`, `two_pow_le_ncard_zeroDivisors_pi_add_one`).
2. **Product zero-divisor total graph and twin characterization**: coordinatewise adjacency
   criterion `PaperLib.SimpleGraph.zeroDivisorTotalGraph_pi_adj_iff`, unconditional true-twin and
   twin sufficiency for equal zero-divisor support (`pairwise_isTwin_zeroDivisorStratum`), the
   sharp bidirectional characterization `PaperLib.SimpleGraph.isTwin_zeroDivisorTotalGraph_pi_iff`
   outside the $2 \times 2$ Boolean product exception $\mathbb{B} \times \mathbb{B}$, a concrete
   witness showing that $(0, 1)$ and $(1, 0)$ are false twins in
   $\Gamma_1(\mathbb{B} \times \mathbb{B})$, and canonical dependent flattening equivalences
   `PaperLib.RingEquiv.piSumProd` and `PaperLib.RingEquiv.optionPiProd`.

## Main definitions

* `PaperLib.Semiring.zeroDivisorSupport`, `PaperLib.Semiring.zeroDivisorStratum`: coordinate
  zero-divisor support and support strata in a direct product of monoids with zero.
* `PaperLib.RingEquiv.piSumProd`, `PaperLib.RingEquiv.optionPiProd`: canonical dependent product
  flattening semiring equivalences.

## Main results

* `PaperLib.Semiring.nonempty_zeroDivisorSupport_iff`,
  `PaperLib.Semiring.pairwiseDisjoint_zeroDivisorStratum`,
  `PaperLib.Semiring.iUnion_nonempty_zeroDivisorStratum_eq_univ`,
  `PaperLib.Semiring.nonempty_zeroDivisorStratum_of_nonempty`.
* `PaperLib.Semiring.ncard_zeroDivisors_compl_pi`,
  `PaperLib.Semiring.ncard_zeroDivisors_pi_add_prod_compl`,
  `PaperLib.Semiring.ncard_zeroDivisorStratum`,
  `PaperLib.Semiring.sum_ncard_zeroDivisorStratum_eq`,
  `PaperLib.Semiring.two_pow_le_ncard_zeroDivisors_pi_add_one`.
* `PaperLib.SimpleGraph.zeroDivisorTotalGraph_pi_adj_iff`,
  `PaperLib.SimpleGraph.isTrueTwin_zeroDivisorTotalGraph_pi_of_zeroDivisorSupport_eq`,
  `PaperLib.SimpleGraph.isTwin_zeroDivisorTotalGraph_pi_of_iff_mem_zeroDivisors`,
  `PaperLib.SimpleGraph.pairwise_isTwin_zeroDivisorStratum`,
  `PaperLib.SimpleGraph.isTwin_zeroDivisorTotalGraph_pi_iff`,
  `PaperLib.SimpleGraph.isFalseTwin_zeroDivisorTotalGraph_fin_two_boolSemifield`.

## References

* J. S. Golan, *Power Algebras over Semirings*, Springer Netherlands, 1999.
  DOI: `10.1007/978-94-015-9241-3`.
* K. Głazek, *A Guide to the Literature on Semirings and their Applications in Mathematics and
  Information Sciences*, Springer Netherlands, 2002. DOI: `10.1007/978-94-015-9964-1`.
* S. Akbari, D. Kiani, F. Mohammadi, and S. Moradi, *The total graph and regular graph of a
  commutative ring*, J. Pure Appl. Algebra 213 (2009), 2224–2228.
  DOI: `10.1016/j.jpaa.2009.03.013`.
* J. Cáceres, C. Hernando, M. Mora, I. M. Pelayo, M. L. Puertas, C. Seara, and D. R. Wood,
  *On the Metric Dimension of Cartesian Products of Graphs*, SIAM J. Discrete Math. 21 (2007),
  423–441. DOI: `10.1137/050641867`.
-/

public section

/-! ### 1. Zero-Divisor Coordinate Support and Strata -/

namespace PaperLib.Semiring

section SupportAndStrata

variable {ι : Type*}

/-- The coordinate zero-divisor support `{i : ι | x i ∈ PaperLib.Semiring.zeroDivisors (S i)}` of
an element `x : ∀ i, S i`. -/
def zeroDivisorSupport {S : ι → Type*} [∀ i, MonoidWithZero (S i)] (x : ∀ i, S i) : Set ι :=
  {i | x i ∈ PaperLib.Semiring.zeroDivisors (S i)}

/-- Definitional expansion of `PaperLib.Semiring.zeroDivisorSupport`. -/
theorem zeroDivisorSupport_def {S : ι → Type*} [∀ i, MonoidWithZero (S i)] (x : ∀ i, S i) :
    PaperLib.Semiring.zeroDivisorSupport x = {i | x i ∈ PaperLib.Semiring.zeroDivisors (S i)} := by
  rfl

@[simp, grind =]
theorem mem_zeroDivisorSupport_iff {S : ι → Type*} [∀ i, MonoidWithZero (S i)] {x : ∀ i, S i}
    {i : ι} :
    i ∈ PaperLib.Semiring.zeroDivisorSupport x ↔ x i ∈ PaperLib.Semiring.zeroDivisors (S i) := by
  rfl

/-- A tuple `x : ∀ i, S i` has nonempty zero-divisor support if and only if it belongs to
`PaperLib.Semiring.zeroDivisors (∀ i, S i)`. -/
theorem nonempty_zeroDivisorSupport_iff {S : ι → Type*} [∀ i, MonoidWithZero (S i)]
    {x : ∀ i, S i} :
    (PaperLib.Semiring.zeroDivisorSupport x).Nonempty ↔
      x ∈ PaperLib.Semiring.zeroDivisors (∀ i, S i) := by
  rw [Set.nonempty_def, PaperLib.Semiring.mem_zeroDivisors_pi_iff]
  rfl

/-- The support stratum in `PaperLib.Semiring.zeroDivisors (∀ i, S i)` consisting of all product
zero-divisors whose zero-divisor support equals `X`. -/
def zeroDivisorStratum (S : ι → Type*) [∀ i, MonoidWithZero (S i)] (X : Set ι) :
    Set (PaperLib.Semiring.zeroDivisors (∀ i, S i)) :=
  {a | PaperLib.Semiring.zeroDivisorSupport a.1 = X}

/-- Definitional expansion of `PaperLib.Semiring.zeroDivisorStratum`. -/
theorem zeroDivisorStratum_def (S : ι → Type*) [∀ i, MonoidWithZero (S i)] (X : Set ι) :
    PaperLib.Semiring.zeroDivisorStratum S X =
      {a | PaperLib.Semiring.zeroDivisorSupport a.1 = X} := by
  rfl

@[simp, grind =]
theorem mem_zeroDivisorStratum_iff {S : ι → Type*} [∀ i, MonoidWithZero (S i)] {X : Set ι}
    {a : PaperLib.Semiring.zeroDivisors (∀ i, S i)} :
    a ∈ PaperLib.Semiring.zeroDivisorStratum S X ↔
      PaperLib.Semiring.zeroDivisorSupport a.1 = X := by
  rfl

/-- Distinct subsets `X ≠ Y` index disjoint strata `PaperLib.Semiring.zeroDivisorStratum S X` and
`PaperLib.Semiring.zeroDivisorStratum S Y`. -/
theorem disjoint_zeroDivisorStratum_of_ne {S : ι → Type*} [∀ i, MonoidWithZero (S i)]
    {X Y : Set ι} (hXY : X ≠ Y) :
    Disjoint (PaperLib.Semiring.zeroDivisorStratum S X)
      (PaperLib.Semiring.zeroDivisorStratum S Y) :=
  Set.disjoint_left.mpr fun _ haX haY ↦ hXY (haX.symm.trans haY)

/-- The family `PaperLib.Semiring.zeroDivisorStratum S` is pairwise disjoint over `Set.univ`. -/
theorem pairwiseDisjoint_zeroDivisorStratum (S : ι → Type*) [∀ i, MonoidWithZero (S i)] :
    (Set.univ : Set (Set ι)).PairwiseDisjoint (PaperLib.Semiring.zeroDivisorStratum S) :=
  fun _ _ _ _ hXY ↦ disjoint_zeroDivisorStratum_of_ne hXY

/-- The union of `PaperLib.Semiring.zeroDivisorStratum S X` over all nonempty subsets `X : Set ι`
exhausts `PaperLib.Semiring.zeroDivisors (∀ i, S i)`. -/
theorem iUnion_nonempty_zeroDivisorStratum_eq_univ (S : ι → Type*) [∀ i, MonoidWithZero (S i)] :
    (⋃ (X : Set ι) (_ : X.Nonempty), PaperLib.Semiring.zeroDivisorStratum S X) = Set.univ := by
  ext a
  simp only [Set.mem_iUnion, mem_zeroDivisorStratum_iff, Set.mem_univ, iff_true]
  exact ⟨PaperLib.Semiring.zeroDivisorSupport a.1, nonempty_zeroDivisorSupport_iff.mpr a.2, rfl⟩

/-- When every factor `S i` is nontrivial, `PaperLib.Semiring.zeroDivisorStratum S X` is nonempty
for every nonempty `X : Set ι`. -/
theorem nonempty_zeroDivisorStratum_of_nonempty {S : ι → Type*} [∀ i, MonoidWithZero (S i)]
    [∀ i, Nontrivial (S i)] {X : Set ι} (hX : X.Nonempty) :
    (PaperLib.Semiring.zeroDivisorStratum S X).Nonempty := by
  classical
  let f : ∀ i, S i := fun i ↦ if i ∈ X then 0 else 1
  have hsupp : PaperLib.Semiring.zeroDivisorSupport f = X := by
    ext i
    rw [mem_zeroDivisorSupport_iff]
    by_cases hi : i ∈ X
    · simp only [f, hi, ↓reduceIte, iff_true]
      exact PaperLib.Semiring.zero_mem_zeroDivisors
    · simp only [f, hi, ↓reduceIte, iff_false]
      exact PaperLib.Semiring.one_notMem_zeroDivisors
  exact ⟨⟨f, nonempty_zeroDivisorSupport_iff.mp (hsupp.symm ▸ hX)⟩, hsupp⟩

end SupportAndStrata

section ProductCardinalities

/-- In a finite indexed product of monoids with zero, the `Set.ncard` of the regular complement
`(PaperLib.Semiring.zeroDivisors (∀ i, S i))ᶜ` is the product of the factor regular
`Set.ncard`s. -/
theorem ncard_zeroDivisors_compl_pi {ι : Type*} {S : ι → Type*} [Fintype ι]
    [∀ i, MonoidWithZero (S i)] :
    (PaperLib.Semiring.zeroDivisors (∀ i, S i))ᶜ.ncard =
      ∏ i, (PaperLib.Semiring.zeroDivisors (S i))ᶜ.ncard := by
  let e : ↥((PaperLib.Semiring.zeroDivisors (∀ i, S i))ᶜ) ≃
      ∀ i, ↥((PaperLib.Semiring.zeroDivisors (S i))ᶜ) :=
    { toFun := fun f i ↦
        ⟨f.1 i, fun hi ↦ f.2 (PaperLib.Semiring.mem_zeroDivisors_pi_iff.mpr ⟨i, hi⟩)⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun hg ↦ by
        obtain ⟨i, hi⟩ := PaperLib.Semiring.mem_zeroDivisors_pi_iff.mp hg
        exact (g i).2 hi⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Nat.card_coe_set_eq _

/-- Decomposition of `∏ i, Nat.card (S i)` into product zero-divisors and regular tuples. -/
theorem ncard_zeroDivisors_pi_add_prod_compl {ι : Type*} {S : ι → Type*} [Fintype ι]
    [∀ i, MonoidWithZero (S i)] [∀ i, Finite (S i)] :
    (PaperLib.Semiring.zeroDivisors (∀ i, S i)).ncard +
        ∏ i, (PaperLib.Semiring.zeroDivisors (S i))ᶜ.ncard =
      ∏ i, Nat.card (S i) := by
  rw [← ncard_zeroDivisors_compl_pi, Set.ncard_add_ncard_compl, Nat.card_pi]

/-- Exact `Set.ncard` of the support stratum `PaperLib.Semiring.zeroDivisorStratum S (X : Set ι)`
for a nonempty finite index subset `X : Finset ι`. -/
theorem ncard_zeroDivisorStratum {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, MonoidWithZero (S i)] {X : Finset ι} (hX : X.Nonempty) :
    (PaperLib.Semiring.zeroDivisorStratum S (X : Set ι)).ncard =
      (∏ i ∈ X, (PaperLib.Semiring.zeroDivisors (S i)).ncard) *
        (∏ i ∈ Xᶜ, (PaperLib.Semiring.zeroDivisors (S i))ᶜ.ncard) := by
  let M : ∀ i, Set (S i) := fun i ↦
    if i ∈ X then PaperLib.Semiring.zeroDivisors (S i)
    else (PaperLib.Semiring.zeroDivisors (S i))ᶜ
  let e : ↥(PaperLib.Semiring.zeroDivisorStratum S (X : Set ι)) ≃ ∀ i, ↥(M i) :=
    { toFun := fun a i ↦ ⟨a.1.1 i, by
        have hi_iff : a.1.1 i ∈ PaperLib.Semiring.zeroDivisors (S i) ↔ i ∈ X := by
          simpa using Set.ext_iff.mp a.2 i
        by_cases hi : i ∈ X
        · simpa [M, hi] using hi_iff.mpr hi
        · simpa [M, hi] using mt hi_iff.mp hi⟩
      invFun := fun g ↦
        let f : ∀ i, S i := fun i ↦ (g i).1
        have hsupp : PaperLib.Semiring.zeroDivisorSupport f = (X : Set ι) := by
          ext i
          by_cases hi : i ∈ X
          · simpa [f, M, hi] using (g i).2
          · have hnot : f i ∉ PaperLib.Semiring.zeroDivisors (S i) := by
              simpa [f, M, hi] using (g i).2
            simp [hi, hnot]
        have hf : f ∈ PaperLib.Semiring.zeroDivisors (∀ i, S i) :=
          nonempty_zeroDivisorSupport_iff.mp (hsupp.symm ▸ (Finset.coe_nonempty.mpr hX))
        ⟨⟨f, hf⟩, hsupp⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_pi]
  have hprod : (∏ i, Nat.card ↥(M i)) =
      (∏ i ∈ X, (PaperLib.Semiring.zeroDivisors (S i)).ncard) *
        (∏ i ∈ Xᶜ, (PaperLib.Semiring.zeroDivisors (S i))ᶜ.ncard) := by
    have huniv : (Finset.univ : Finset ι) = X ∪ Xᶜ := (Finset.union_compl X).symm
    change (∏ i ∈ Finset.univ, Nat.card ↥(M i)) = _
    rw [huniv, Finset.prod_union disjoint_compl_right]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.card_coe_set_eq]
      simp [M, hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiX : i ∉ X := Finset.mem_compl.mp hi
      rw [Nat.card_coe_set_eq]
      simp [M, hiX]
  exact hprod

/-- Summing stratum cardinalities over all nonempty `X : Finset ι` recovers
`(PaperLib.Semiring.zeroDivisors (∀ i, S i)).ncard`. -/
theorem sum_ncard_zeroDivisorStratum_eq {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, MonoidWithZero (S i)] [∀ i, Finite (S i)] :
    ∑ X ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
        (PaperLib.Semiring.zeroDivisorStratum S (X : Set ι)).ncard =
      (PaperLib.Semiring.zeroDivisors (∀ i, S i)).ncard := by
  classical
  have : Fintype ↥(PaperLib.Semiring.zeroDivisors (∀ i, S i)) := Fintype.ofFinite _
  let F : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).erase ∅
  let part : Finset ι → Finset ↥(PaperLib.Semiring.zeroDivisors (∀ i, S i)) :=
    fun X ↦ (Set.toFinite (PaperLib.Semiring.zeroDivisorStratum S (X : Set ι))).toFinset
  have hdisj : (F : Set (Finset ι)).PairwiseDisjoint part := by
    intro X _ Y _ hXY
    rw [Function.onFun, Finset.disjoint_left]
    intro a haX haY
    rw [Set.Finite.mem_toFinset] at haX haY
    exact Set.disjoint_left.mp
      (disjoint_zeroDivisorStratum_of_ne (Finset.coe_injective.ne hXY)) haX haY
  have hbi : F.biUnion part = Finset.univ := by
    ext a
    simp only [Finset.mem_biUnion, part, Set.Finite.mem_toFinset, mem_zeroDivisorStratum_iff,
      Finset.mem_univ, iff_true, F, Finset.mem_erase, ne_eq]
    let X : Finset ι := (Set.toFinite (PaperLib.Semiring.zeroDivisorSupport a.1)).toFinset
    have hcoe : (X : Set ι) = PaperLib.Semiring.zeroDivisorSupport a.1 := Set.Finite.coe_toFinset _
    have hne : X ≠ ∅ := by
      intro hemp
      have hsup_ne := nonempty_zeroDivisorSupport_iff.mpr a.2
      rw [← hcoe, hemp, Finset.coe_empty] at hsup_ne
      exact Set.not_nonempty_empty hsup_ne
    exact ⟨X, ⟨hne, trivial⟩, hcoe.symm⟩
  calc
    ∑ X ∈ F, (PaperLib.Semiring.zeroDivisorStratum S (X : Set ι)).ncard
      = ∑ X ∈ F, (part X).card := by
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          rw [← Set.ncard_coe_finset (part X), Set.Finite.coe_toFinset]
    _ = (F.biUnion part).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card ↥(PaperLib.Semiring.zeroDivisors (∀ i, S i)) := by rw [hbi, Finset.card_univ]
    _ = (PaperLib.Semiring.zeroDivisors (∀ i, S i)).ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- When every factor `S i` is finite and nontrivial,
`(PaperLib.Semiring.zeroDivisors (∀ i, S i)).ncard` is at least `2 ^ Fintype.card ι - 1`, stated
additively as `2 ^ Fintype.card ι ≤ (PaperLib.Semiring.zeroDivisors (∀ i, S i)).ncard + 1`. -/
theorem two_pow_le_ncard_zeroDivisors_pi_add_one {ι : Type*} {S : ι → Type*} [Fintype ι]
    [∀ i, MonoidWithZero (S i)] [∀ i, Finite (S i)] [∀ i, Nontrivial (S i)] :
    2 ^ Fintype.card ι ≤ (PaperLib.Semiring.zeroDivisors (∀ i, S i)).ncard + 1 := by
  classical
  let F : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).erase ∅
  have hF_card : F.card + 1 = 2 ^ Fintype.card ι := by
    rw [Finset.card_erase_add_one (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset]
  have h1 : ∀ X ∈ F, 1 ≤ (PaperLib.Semiring.zeroDivisorStratum S (X : Set ι)).ncard := by
    intro X hX
    have hX_ne : (X : Set ι).Nonempty :=
      Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hX))
    exact (Set.ncard_pos (Set.toFinite _)).mpr (nonempty_zeroDivisorStratum_of_nonempty hX_ne)
  have hsum_ge : F.card ≤ ∑ X ∈ F, (PaperLib.Semiring.zeroDivisorStratum S (X : Set ι)).ncard := by
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum h1
  rw [sum_ncard_zeroDivisorStratum_eq] at hsum_ge
  omega

end ProductCardinalities

end PaperLib.Semiring

/-! ### 2. Product Zero-Divisor Total Graph and Sharp Twin Characterization -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ProductTwins

/-- In `PaperLib.SimpleGraph.zeroDivisorTotalGraph (∀ i, S i)` over zero-sum-free semirings `S i`
whose zero-divisor sets are closed under addition, `a` and `c` are adjacent if and only if `a ≠ c`
and there exists a coordinate `i` with both `a.1 i` and `c.1 i` in
`PaperLib.Semiring.zeroDivisors (S i)`. -/
theorem zeroDivisorTotalGraph_pi_adj_iff {ι : Type*} {S : ι → Type*} [∀ i, Semiring (S i)]
    [∀ i, IsZeroSumFree (S i)]
    (hZ : ∀ i, ∀ ⦃x y : S i⦄,
      x ∈ PaperLib.Semiring.zeroDivisors (S i) → y ∈ PaperLib.Semiring.zeroDivisors (S i) →
        x + y ∈ PaperLib.Semiring.zeroDivisors (S i))
    {a c : PaperLib.Semiring.zeroDivisors (∀ i, S i)} :
    (zeroDivisorTotalGraph (∀ i, S i)).Adj a c ↔
      a ≠ c ∧
        ∃ i, a.1 i ∈ PaperLib.Semiring.zeroDivisors (S i) ∧
          c.1 i ∈ PaperLib.Semiring.zeroDivisors (S i) := by
  rw [zeroDivisorTotalGraph_adj, PaperLib.Semiring.mem_zeroDivisors_pi_iff]
  exact and_congr_right fun _ ↦
    exists_congr fun i ↦ PaperLib.Semiring.add_mem_zeroDivisors_iff (hZ i)

/-- Distinct product zero-divisors with identical zero-divisor support are true twins in
`PaperLib.SimpleGraph.zeroDivisorTotalGraph (∀ i, S i)`. -/
theorem isTrueTwin_zeroDivisorTotalGraph_pi_of_zeroDivisorSupport_eq {ι : Type*} {S : ι → Type*}
    [∀ i, Semiring (S i)] [∀ i, IsZeroSumFree (S i)]
    (hZ : ∀ i, ∀ ⦃x y : S i⦄,
      x ∈ PaperLib.Semiring.zeroDivisors (S i) → y ∈ PaperLib.Semiring.zeroDivisors (S i) →
        x + y ∈ PaperLib.Semiring.zeroDivisors (S i))
    {a b : PaperLib.Semiring.zeroDivisors (∀ i, S i)} (hab : a ≠ b)
    (hsupp : PaperLib.Semiring.zeroDivisorSupport a.1 = PaperLib.Semiring.zeroDivisorSupport b.1) :
    (zeroDivisorTotalGraph (∀ i, S i)).IsTrueTwin a b := by
  have hiff : ∀ i, a.1 i ∈ PaperLib.Semiring.zeroDivisors (S i) ↔
      b.1 i ∈ PaperLib.Semiring.zeroDivisors (S i) :=
    fun i ↦ by simpa using Set.ext_iff.mp hsupp i
  obtain ⟨i₀, hi₀⟩ := PaperLib.Semiring.mem_zeroDivisors_pi_iff.mp a.2
  have hadj_ab : (zeroDivisorTotalGraph (∀ i, S i)).Adj a b :=
    (zeroDivisorTotalGraph_pi_adj_iff hZ).mpr ⟨hab, i₀, hi₀, (hiff i₀).mp hi₀⟩
  refine ⟨hab, Set.ext fun c ↦ ?_⟩
  rw [mem_closedNeighborSet, mem_closedNeighborSet]
  by_cases hca : c = a
  · subst hca
    exact ⟨fun _ ↦ Or.inr hadj_ab.symm, fun _ ↦ Or.inl rfl⟩
  · by_cases hcb : c = b
    · subst hcb
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr hadj_ab⟩
    · simp only [hca, hcb, false_or, zeroDivisorTotalGraph_pi_adj_iff hZ, ne_eq,
        Ne.symm hca, Ne.symm hcb, not_false_eq_true, true_and]
      exact exists_congr fun i ↦ and_congr_left fun _ ↦ hiff i

/-- Unconditional backward direction of the product twin criterion: any two distinct product
zero-divisors agreeing coordinatewise on zero-divisor membership are twins in
`PaperLib.SimpleGraph.zeroDivisorTotalGraph (∀ i, S i)`. -/
theorem isTwin_zeroDivisorTotalGraph_pi_of_iff_mem_zeroDivisors {ι : Type*} {S : ι → Type*}
    [∀ i, Semiring (S i)] [∀ i, IsZeroSumFree (S i)]
    (hZ : ∀ i, ∀ ⦃x y : S i⦄,
      x ∈ PaperLib.Semiring.zeroDivisors (S i) → y ∈ PaperLib.Semiring.zeroDivisors (S i) →
        x + y ∈ PaperLib.Semiring.zeroDivisors (S i))
    {a b : PaperLib.Semiring.zeroDivisors (∀ i, S i)} (hab : a ≠ b)
    (hiff : ∀ i, a.1 i ∈ PaperLib.Semiring.zeroDivisors (S i) ↔
      b.1 i ∈ PaperLib.Semiring.zeroDivisors (S i)) :
    (zeroDivisorTotalGraph (∀ i, S i)).IsTwin a b :=
  Or.inr (isTrueTwin_zeroDivisorTotalGraph_pi_of_zeroDivisorSupport_eq hZ hab (Set.ext hiff))

/-- Every zero-divisor stratum `PaperLib.Semiring.zeroDivisorStratum S X` is pairwise twin in
`PaperLib.SimpleGraph.zeroDivisorTotalGraph (∀ i, S i)`. -/
theorem pairwise_isTwin_zeroDivisorStratum {ι : Type*} {S : ι → Type*} [∀ i, Semiring (S i)]
    [∀ i, IsZeroSumFree (S i)]
    (hZ : ∀ i, ∀ ⦃x y : S i⦄,
      x ∈ PaperLib.Semiring.zeroDivisors (S i) → y ∈ PaperLib.Semiring.zeroDivisors (S i) →
        x + y ∈ PaperLib.Semiring.zeroDivisors (S i))
    (X : Set ι) :
    (PaperLib.Semiring.zeroDivisorStratum S X).Pairwise
      (zeroDivisorTotalGraph (∀ i, S i)).IsTwin :=
  fun _ ha _ hb hab ↦ isTwin_zeroDivisorTotalGraph_pi_of_iff_mem_zeroDivisors hZ hab
    fun i ↦ by simpa using Set.ext_iff.mp (ha.trans hb.symm) i

private lemma singleton_stratum_of_isTwin_of_mem_notMem {ι : Type*} {S : ι → Type*}
    [∀ i, Semiring (S i)] [∀ i, Nontrivial (S i)] [∀ i, IsZeroSumFree (S i)]
    (hZ : ∀ i, ∀ ⦃x y : S i⦄,
      x ∈ PaperLib.Semiring.zeroDivisors (S i) → y ∈ PaperLib.Semiring.zeroDivisors (S i) →
        x + y ∈ PaperLib.Semiring.zeroDivisors (S i))
    {a b : PaperLib.Semiring.zeroDivisors (∀ i, S i)}
    (htwin : (zeroDivisorTotalGraph (∀ i, S i)).IsTwin a b) {i₀ : ι}
    (ha₀ : a.1 i₀ ∈ PaperLib.Semiring.zeroDivisors (S i₀))
    (hb₀ : b.1 i₀ ∉ PaperLib.Semiring.zeroDivisors (S i₀)) :
    PaperLib.Semiring.zeroDivisorSupport a.1 = {i₀} ∧
      PaperLib.Semiring.zeroDivisors (S i₀) = {0} ∧
      ∀ j, j ≠ i₀ → (PaperLib.Semiring.zeroDivisors (S j))ᶜ = {1} := by
  classical
  obtain ⟨-, hall⟩ := (isTwin_iff_forall_adj_of_ne _ a b).mp htwin
  have huniq : ∀ c ∈ PaperLib.Semiring.zeroDivisorStratum S {i₀}, c = a := by
    intro c hc
    by_contra hca
    have hc_i₀ : c.1 i₀ ∈ PaperLib.Semiring.zeroDivisors (S i₀) := by
      simpa using (Set.ext_iff.mp hc i₀).mpr rfl
    have hcb : c ≠ b := fun hEq ↦ hb₀ (hEq ▸ hc_i₀)
    have hadj_ac : (zeroDivisorTotalGraph (∀ i, S i)).Adj a c :=
      (zeroDivisorTotalGraph_pi_adj_iff hZ).mpr ⟨Ne.symm hca, i₀, ha₀, hc_i₀⟩
    have hadj_bc := (hall c hca hcb).mp hadj_ac
    obtain ⟨_, j, hbj, hcj⟩ := (zeroDivisorTotalGraph_pi_adj_iff hZ).mp hadj_bc
    have hj : j = i₀ := by simpa using (Set.ext_iff.mp hc j).mp hcj
    exact hb₀ (hj ▸ hbj)
  obtain ⟨c₀, hc₀⟩ := PaperLib.Semiring.nonempty_zeroDivisorStratum_of_nonempty (S := S)
    (Set.singleton_nonempty i₀)
  have ha_stratum : a ∈ PaperLib.Semiring.zeroDivisorStratum S {i₀} := huniq c₀ hc₀ ▸ hc₀
  have ha_supp : PaperLib.Semiring.zeroDivisorSupport a.1 = {i₀} := ha_stratum
  refine ⟨ha_supp, ?_, ?_⟩
  · have hz_eq : ∀ z ∈ PaperLib.Semiring.zeroDivisors (S i₀), z = a.1 i₀ := by
      intro z hz
      let f : ∀ i, S i := Function.update a.1 i₀ z
      have hsupp_f : PaperLib.Semiring.zeroDivisorSupport f = {i₀} := by
        ext j
        by_cases hji : j = i₀
        · subst hji; simp [f, hz]
        · simpa [f, hji] using Set.ext_iff.mp ha_supp j
      have hf_mem : f ∈ PaperLib.Semiring.zeroDivisors (∀ i, S i) :=
        PaperLib.Semiring.nonempty_zeroDivisorSupport_iff.mp
          (hsupp_f.symm ▸ Set.singleton_nonempty i₀)
      have hEq := congrFun (congrArg Subtype.val (huniq ⟨f, hf_mem⟩ hsupp_f)) i₀
      simpa [f] using hEq
    have h0_eq : (0 : S i₀) = a.1 i₀ := hz_eq 0 PaperLib.Semiring.zero_mem_zeroDivisors
    ext z
    exact ⟨fun hz ↦ (hz_eq z hz).trans h0_eq.symm,
      fun hz ↦ hz ▸ PaperLib.Semiring.zero_mem_zeroDivisors⟩
  · intro j hj
    have hu_eq : ∀ u ∈ (PaperLib.Semiring.zeroDivisors (S j))ᶜ, u = a.1 j := by
      intro u hu
      let f : ∀ i, S i := Function.update a.1 j u
      have hsupp_f : PaperLib.Semiring.zeroDivisorSupport f = {i₀} := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [f, show u ∉ PaperLib.Semiring.zeroDivisors (S k) from hu, hj]
        · simpa [f, hkj] using Set.ext_iff.mp ha_supp k
      have hf_mem : f ∈ PaperLib.Semiring.zeroDivisors (∀ i, S i) :=
        PaperLib.Semiring.nonempty_zeroDivisorSupport_iff.mp
          (hsupp_f.symm ▸ Set.singleton_nonempty i₀)
      have hEq := congrFun (congrArg Subtype.val (huniq ⟨f, hf_mem⟩ hsupp_f)) j
      simpa [f] using hEq
    have h1_eq : (1 : S j) = a.1 j := hu_eq 1 PaperLib.Semiring.one_notMem_zeroDivisors
    ext u
    exact ⟨fun hu ↦ (hu_eq u hu).trans h1_eq.symm,
      fun hu ↦ hu ▸ PaperLib.Semiring.one_notMem_zeroDivisors⟩

/-- **Sharp Twin Characterization on Product Zero-Divisor Total Graphs**: for a finite product of
finite nontrivial zero-sum-free semirings with additively closed zero-divisor sets, excluding the
$2 \times 2$ Boolean product case `Nat.card ι = 2 ∧ ∀ i, Nat.card (S i) = 2`, two distinct vertices
`a ≠ b` in `PaperLib.SimpleGraph.zeroDivisorTotalGraph (∀ i, S i)` are twins if and only if they
have the same zero-divisor support. -/
theorem isTwin_zeroDivisorTotalGraph_pi_iff {ι : Type*} {S : ι → Type*} [Finite ι]
    [∀ i, Semiring (S i)] [∀ i, Finite (S i)] [∀ i, Nontrivial (S i)]
    [∀ i, IsZeroSumFree (S i)]
    (hZ : ∀ i, ∀ ⦃x y : S i⦄,
      x ∈ PaperLib.Semiring.zeroDivisors (S i) → y ∈ PaperLib.Semiring.zeroDivisors (S i) →
        x + y ∈ PaperLib.Semiring.zeroDivisors (S i))
    (hnotB2 : ¬ (Nat.card ι = 2 ∧ ∀ i, Nat.card (S i) = 2))
    {a b : PaperLib.Semiring.zeroDivisors (∀ i, S i)} (hab : a ≠ b) :
    (zeroDivisorTotalGraph (∀ i, S i)).IsTwin a b ↔
      ∀ i, (a.1 i ∈ PaperLib.Semiring.zeroDivisors (S i) ↔
        b.1 i ∈ PaperLib.Semiring.zeroDivisors (S i)) := by
  refine ⟨fun htwin ↦ ?_, isTwin_zeroDivisorTotalGraph_pi_of_iff_mem_zeroDivisors hZ hab⟩
  by_contra hnot
  push Not at hnot
  have hcase : ∀ {x y : PaperLib.Semiring.zeroDivisors (∀ i, S i)},
      (zeroDivisorTotalGraph (∀ i, S i)).IsTwin x y → ∀ i₀,
        x.1 i₀ ∈ PaperLib.Semiring.zeroDivisors (S i₀) →
        y.1 i₀ ∉ PaperLib.Semiring.zeroDivisors (S i₀) → False := by
    intro x y hxy i₀ hx₀ hy₀
    classical
    obtain ⟨hx_supp, hZ_i₀, hZc_ne_i₀⟩ :=
      singleton_stratum_of_isTwin_of_mem_notMem hZ hxy hx₀ hy₀
    obtain ⟨i₁, hy₁⟩ := PaperLib.Semiring.mem_zeroDivisors_pi_iff.mp y.2
    have hi₁₀ : i₁ ≠ i₀ := fun h ↦ hy₀ (h ▸ hy₁)
    have hx₁ : x.1 i₁ ∉ PaperLib.Semiring.zeroDivisors (S i₁) := by
      intro hmem
      have : i₁ = i₀ := by simpa using (Set.ext_iff.mp hx_supp i₁).mp hmem
      exact hi₁₀ this
    obtain ⟨hy_supp, hZ_i₁, hZc_ne_i₁⟩ :=
      singleton_stratum_of_isTwin_of_mem_notMem hZ hxy.symm hy₁ hx₁
    have hall_two : ∀ k : ι, k = i₀ ∨ k = i₁ := by
      intro k
      by_contra hk
      push Not at hk
      obtain ⟨c, hc⟩ := PaperLib.Semiring.nonempty_zeroDivisorStratum_of_nonempty (S := S)
        (X := {i₀, k}) ⟨i₀, by simp⟩
      have hc_i₀ : c.1 i₀ ∈ PaperLib.Semiring.zeroDivisors (S i₀) := by
        simpa using (Set.ext_iff.mp hc i₀).mpr (by simp)
      have hc_k : c.1 k ∈ PaperLib.Semiring.zeroDivisors (S k) := by
        simpa using (Set.ext_iff.mp hc k).mpr (by simp)
      have hcx : c ≠ x := by
        intro hEq
        have hk_x : k ∈ PaperLib.Semiring.zeroDivisorSupport x.1 := hEq ▸ hc_k
        rw [hx_supp, Set.mem_singleton_iff] at hk_x
        exact hk.1 hk_x
      have hcy : c ≠ y := by
        intro hEq
        have hi₀_y : i₀ ∈ PaperLib.Semiring.zeroDivisorSupport y.1 := hEq ▸ hc_i₀
        rw [hy_supp, Set.mem_singleton_iff] at hi₀_y
        exact hi₁₀ hi₀_y.symm
      have hadj_xc : (zeroDivisorTotalGraph (∀ i, S i)).Adj x c :=
        (zeroDivisorTotalGraph_pi_adj_iff hZ).mpr ⟨hcx.symm, i₀, hx₀, hc_i₀⟩
      have hadj_yc := ((isTwin_iff_forall_adj_of_ne _ x y).mp hxy).2 c hcx hcy |>.mp hadj_xc
      obtain ⟨_, j, hyj, hcj⟩ := (zeroDivisorTotalGraph_pi_adj_iff hZ).mp hadj_yc
      have hj_y : j = i₁ := by simpa using (Set.ext_iff.mp hy_supp j).mp hyj
      have hj_c : j = i₀ ∨ j = k := by simpa using (Set.ext_iff.mp hc j).mp hcj
      rcases hj_c with rfl | rfl
      · exact hi₁₀ hj_y.symm
      · exact hk.2 hj_y
    have : Fintype ι := Fintype.ofFinite ι
    have hcard_ι : Nat.card ι = 2 := by
      have huniv : (Finset.univ : Finset ι) = {i₀, i₁} := by
        ext k
        simp [hall_two k]
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hi₁₀.symm]
    have hcard_S : ∀ i : ι, Nat.card (S i) = 2 := by
      intro i
      have : Fintype (S i) := Fintype.ofFinite (S i)
      have hexh : ∀ s : S i, s = 0 ∨ s = 1 := by
        rcases hall_two i with rfl | rfl
        · intro s
          by_cases hs : s ∈ PaperLib.Semiring.zeroDivisors (S i)
          · exact Or.inl (by simpa [hZ_i₀] using hs)
          · have hs' : s ∈ (PaperLib.Semiring.zeroDivisors (S i))ᶜ := hs
            rw [hZc_ne_i₁ i hi₁₀.symm, Set.mem_singleton_iff] at hs'
            exact Or.inr hs'
        · intro s
          by_cases hs : s ∈ PaperLib.Semiring.zeroDivisors (S i)
          · exact Or.inl (by simpa [hZ_i₁] using hs)
          · have hs' : s ∈ (PaperLib.Semiring.zeroDivisors (S i))ᶜ := hs
            rw [hZc_ne_i₀ i hi₁₀, Set.mem_singleton_iff] at hs'
            exact Or.inr hs'
      have hunivS : (Finset.univ : Finset (S i)) = {0, 1} := by
        ext s
        simp [hexh s]
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hunivS, Finset.card_pair zero_ne_one]
    exact hnotB2 ⟨hcard_ι, hcard_S⟩
  obtain ⟨i₀, hi₀⟩ := hnot
  rcases hi₀ with ⟨ha₀, hb₀⟩ | ⟨ha₀, hb₀⟩
  · exact hcase htwin i₀ ha₀ hb₀
  · exact hcase htwin.symm i₀ hb₀ ha₀

/-- Sharpness witness for `hnotB2` in `isTwin_zeroDivisorTotalGraph_pi_iff`: in
`Fin 2 → BoolSemifield` (`Nat.card (Fin 2) = 2` and `Nat.card BoolSemifield = 2`), the two vertices
`(0, 1)` and `(1, 0)` are false twins in `PaperLib.SimpleGraph.zeroDivisorTotalGraph` despite
having disjoint zero-divisor supports. -/
theorem isFalseTwin_zeroDivisorTotalGraph_fin_two_boolSemifield :
    let u : PaperLib.Semiring.zeroDivisors (Fin 2 → _root_.BoolSemifield) :=
      ⟨fun i ↦ if i = 0 then 0 else 1,
        PaperLib.Semiring.mem_zeroDivisors_pi_iff.mpr ⟨0, by simp⟩⟩
    let v : PaperLib.Semiring.zeroDivisors (Fin 2 → _root_.BoolSemifield) :=
      ⟨fun i ↦ if i = 0 then 1 else 0,
        PaperLib.Semiring.mem_zeroDivisors_pi_iff.mpr ⟨1, by simp⟩⟩
    (zeroDivisorTotalGraph (Fin 2 → _root_.BoolSemifield)).IsFalseTwin u v ∧
      PaperLib.Semiring.zeroDivisorSupport u.1 ≠ PaperLib.Semiring.zeroDivisorSupport v.1 := by
  intro u v
  have hZ_bool : PaperLib.Semiring.zeroDivisors _root_.BoolSemifield = {0} :=
    PaperLib.Semiring.zeroDivisors_eq_singleton_zero
  have huv : u ≠ v := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
  have hZ : ∀ _ : Fin 2, ∀ ⦃x y : _root_.BoolSemifield⦄,
      x ∈ PaperLib.Semiring.zeroDivisors _root_.BoolSemifield →
      y ∈ PaperLib.Semiring.zeroDivisors _root_.BoolSemifield →
        x + y ∈ PaperLib.Semiring.zeroDivisors _root_.BoolSemifield :=
    fun _ _ _ hx hy ↦ PaperLib.Semiring.add_mem_zeroDivisors_of_noZeroDivisors hx hy
  refine ⟨⟨huv, Set.ext fun w ↦ ?_⟩, fun hsupp ↦ ?_⟩
  · rw [mem_neighborSet, mem_neighborSet, zeroDivisorTotalGraph_pi_adj_iff hZ,
      zeroDivisorTotalGraph_pi_adj_iff hZ]
    have hw_zero :
        w = ⟨0, PaperLib.Semiring.zero_mem_zeroDivisors⟩ ↔ w.1 0 = 0 ∧ w.1 1 = 0 := by
      refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
        fun ⟨h0, h1⟩ ↦ Subtype.ext (funext fun i ↦ ?_)⟩
      fin_cases i
      · exact h0
      · exact h1
    constructor
    · rintro ⟨hwu, i, hui, hwi⟩
      rw [hZ_bool, Set.mem_singleton_iff] at hui hwi
      fin_cases i
      · change w.1 0 = 0 at hwi
        have hw1 : w.1 1 = 0 := by
          rcases _root_.BoolSemifield.eq_zero_or_eq_one (w.1 1) with h1 | h1
          · exact h1
          · exfalso; apply hwu; apply Subtype.ext; ext j; fin_cases j <;> simp [u, hwi, h1]
        have hwz := hw_zero.mpr ⟨hwi, hw1⟩
        subst hwz
        exact ⟨fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 0),
          1, by simp [v], by simp⟩
      · simp [u] at hui
    · rintro ⟨hwv, i, hvi, hwi⟩
      rw [hZ_bool, Set.mem_singleton_iff] at hvi hwi
      fin_cases i
      · simp [v] at hvi
      · change w.1 1 = 0 at hwi
        have hw0 : w.1 0 = 0 := by
          rcases _root_.BoolSemifield.eq_zero_or_eq_one (w.1 0) with h0 | h0
          · exact h0
          · exfalso; apply hwv; apply Subtype.ext; ext j; fin_cases j <;> simp [v, h0, hwi]
        have hwz := hw_zero.mpr ⟨hw0, hwi⟩
        subst hwz
        exact ⟨fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 1),
          0, by simp [u], by simp⟩
  · have h0 := Set.ext_iff.mp hsupp 0
    simp [u, v] at h0

end ProductTwins

end PaperLib.SimpleGraph

/-! ### 3. Dependent Product-Flattening Semiring Equivalences -/

namespace PaperLib.SimpleGraph.TotalGraphDependentElim

universe u

/-- Pointwise `Semiring` structure on `Sum.elim A B x`. -/
scoped instance instSemiringSumElim {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, Semiring (A a)] [∀ b, Semiring (B b)] : ∀ x : α ⊕ β, Semiring (Sum.elim A B x)
  | .inl a => (inferInstance : Semiring (A a))
  | .inr b => (inferInstance : Semiring (B b))

/-- Pointwise `CommSemiring` structure on `Sum.elim A B x`, extending `instSemiringSumElim`
definitionally. -/
scoped instance instCommSemiringSumElim {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, CommSemiring (A a)] [∀ b, CommSemiring (B b)] (x : α ⊕ β) :
    CommSemiring (Sum.elim A B x) :=
  { instSemiringSumElim x with
    mul_comm := by
      cases x with
      | inl a => exact @mul_comm (A a) _
      | inr b => exact @mul_comm (B b) _ }

/-- Pointwise `Finite` instance on `Sum.elim A B x`. -/
scoped instance instFiniteSumElim {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, Finite (A a)] [∀ b, Finite (B b)] : ∀ x : α ⊕ β, Finite (Sum.elim A B x)
  | .inl a => (inferInstance : Finite (A a))
  | .inr b => (inferInstance : Finite (B b))

/-- Pointwise `Nontrivial` instance on `Sum.elim A B x`. -/
scoped instance instNontrivialSumElim {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, Nontrivial (A a)] [∀ b, Nontrivial (B b)] : ∀ x : α ⊕ β, Nontrivial (Sum.elim A B x)
  | .inl a => (inferInstance : Nontrivial (A a))
  | .inr b => (inferInstance : Nontrivial (B b))

/-- Pointwise `IsZeroSumFree` instance on `Sum.elim A B x`. -/
scoped instance instIsZeroSumFreeSumElim {α β : Type*} {A : α → Type u} {B : β → Type u}
    [∀ a, Semiring (A a)] [∀ b, Semiring (B b)] [∀ a, IsZeroSumFree (A a)]
    [∀ b, IsZeroSumFree (B b)] : ∀ x : α ⊕ β, IsZeroSumFree (Sum.elim A B x)
  | .inl a => (inferInstance : IsZeroSumFree (A a))
  | .inr b => (inferInstance : IsZeroSumFree (B b))

/-- Pointwise `Semiring` structure on `Option.elim x R B`. -/
scoped instance instSemiringOptionElim {β : Type*} {R : Type u} {B : β → Type u}
    [Semiring R] [∀ b, Semiring (B b)] : ∀ x : Option β, Semiring (Option.elim x R B)
  | none => (inferInstance : Semiring R)
  | some b => (inferInstance : Semiring (B b))

/-- Pointwise `CommSemiring` structure on `Option.elim x R B`, extending `instSemiringOptionElim`
definitionally. -/
scoped instance instCommSemiringOptionElim {β : Type*} {R : Type u} {B : β → Type u}
    [CommSemiring R] [∀ b, CommSemiring (B b)] (x : Option β) :
    CommSemiring (Option.elim x R B) :=
  { instSemiringOptionElim x with
    mul_comm := by
      cases x with
      | none => exact @mul_comm R _
      | some b => exact @mul_comm (B b) _ }

/-- Pointwise `Finite` instance on `Option.elim x R B`. -/
scoped instance instFiniteOptionElim {β : Type*} {R : Type u} {B : β → Type u}
    [Finite R] [∀ b, Finite (B b)] : ∀ x : Option β, Finite (Option.elim x R B)
  | none => (inferInstance : Finite R)
  | some b => (inferInstance : Finite (B b))

/-- Pointwise `Nontrivial` instance on `Option.elim x R B`. -/
scoped instance instNontrivialOptionElim {β : Type*} {R : Type u} {B : β → Type u}
    [Nontrivial R] [∀ b, Nontrivial (B b)] : ∀ x : Option β, Nontrivial (Option.elim x R B)
  | none => (inferInstance : Nontrivial R)
  | some b => (inferInstance : Nontrivial (B b))

/-- Pointwise `IsZeroSumFree` instance on `Option.elim x R B`. -/
scoped instance instIsZeroSumFreeOptionElim {β : Type*} {R : Type u} {B : β → Type u}
    [Semiring R] [∀ b, Semiring (B b)] [IsZeroSumFree R] [∀ b, IsZeroSumFree (B b)] :
    ∀ x : Option β, IsZeroSumFree (Option.elim x R B)
  | none => (inferInstance : IsZeroSumFree R)
  | some b => (inferInstance : IsZeroSumFree (B b))

end PaperLib.SimpleGraph.TotalGraphDependentElim

namespace PaperLib.RingEquiv

open scoped PaperLib.SimpleGraph.TotalGraphDependentElim

universe u

/-- Canonical semiring equivalence splitting a dependent product over `α ⊕ β` into the binary
product `(∀ a, A a) × (∀ b, B b)`. -/
def piSumProd {α β : Type*} (A : α → Type u) (B : β → Type u) [∀ a, Semiring (A a)]
    [∀ b, Semiring (B b)] :
    (∀ x : α ⊕ β, Sum.elim A B x) ≃+* (∀ a, A a) × (∀ b, B b) where
  toFun f := (fun a ↦ f (.inl a), fun b ↦ f (.inr b))
  invFun p := Sum.rec p.1 p.2
  left_inv f := by
    ext (a | b) <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem piSumProd_apply {α β : Type*} (A : α → Type u) (B : β → Type u) [∀ a, Semiring (A a)]
    [∀ b, Semiring (B b)] (f : ∀ x : α ⊕ β, Sum.elim A B x) :
    piSumProd A B f = (fun a ↦ f (.inl a), fun b ↦ f (.inr b)) := by rfl

@[simp]
theorem piSumProd_symm_apply {α β : Type*} (A : α → Type u) (B : β → Type u) [∀ a, Semiring (A a)]
    [∀ b, Semiring (B b)] (p : (∀ a, A a) × (∀ b, B b)) (x : α ⊕ β) :
    (piSumProd A B).symm p x = Sum.rec p.1 p.2 x := by rfl

/-- Canonical semiring equivalence splitting a dependent product over `Option β` into the binary
product `R × (∀ b, B b)`. -/
def optionPiProd {β : Type*} (R : Type u) (B : β → Type u) [Semiring R] [∀ b, Semiring (B b)] :
    (∀ x : Option β, Option.elim x R B) ≃+* R × (∀ b, B b) where
  toFun f := (f none, fun b ↦ f (some b))
  invFun p := Option.rec p.1 p.2
  left_inv f := by
    ext (_ | b) <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem optionPiProd_apply {β : Type*} (R : Type u) (B : β → Type u) [Semiring R]
    [∀ b, Semiring (B b)] (f : ∀ x : Option β, Option.elim x R B) :
    optionPiProd R B f = (f none, fun b ↦ f (some b)) := by rfl

@[simp]
theorem optionPiProd_symm_apply {β : Type*} (R : Type u) (B : β → Type u) [Semiring R]
    [∀ b, Semiring (B b)] (p : R × (∀ b, B b)) (x : Option β) :
    (optionPiProd R B).symm p x = Option.rec p.1 p.2 x := by rfl

end PaperLib.RingEquiv
