/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import PaperLib.RingTheory.StanleyDepth.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Associated Primes of Powers of Cover Ideals of Even Wheel Graphs

This module establishes the associated-prime threshold at `s = 3` for the homogeneous maximal
ideal `MvPolynomial.idealOfVars` in powers of the vertex cover ideal
`(wheelGraph (2 * n - 1)).coverIdeal K` of even wheel graphs `W_{2n}` (`2 ≤ n`), following
Nasernejad, Khashyarmanesh, and Al-Ayyoub (2019).

Specifically, for `2 ≤ n` (`m = 2 * n - 1 ≥ 3`):
1. Every vertex cover of `wheelGraph (2 * n - 1)` has cardinality at least `n + 1`, and at least
   `n` rim vertices when it contains the hub `none` (and all `2 * n - 1` rim vertices otherwise).
2. Over any field `K`, `MvPolynomial.idealOfVars (Option (Fin (2 * n - 1))) K` is not an
   associated prime of `MvPolynomial _ K ⧸ (wheelGraph (2 * n - 1)).coverIdeal K ^ s` for `s = 1`
   or `s = 2`.
3. For every `s ≥ 3`, the explicit corner exponent `SimpleGraph.wheelCoverCornerExp n s`
   (`none ↦ 2`, `some i ↦ s - 1`) satisfies `monomial α 1 ∉ J ^ s` and
   `(J ^ s).colon {monomial α 1} = MvPolynomial.idealOfVars _ K`, constructed via a rim
   `3`-coloring for `X none` and a path `2`-coloring for `X (some r)`. Hence
   `MvPolynomial.idealOfVars` is an associated prime of `MvPolynomial _ K ⧸ J ^ s` for all
   `s ≥ 3`.
4. Explicit boundary witnesses verify sharpness of both `2 ≤ n` (`wheelGraph 0 = ⊥` and
   `wheelGraph 1 = K_2`) and `3 ≤ s` (`wheelGraph 3 = K_4` at `s = 2` vs `s = 3`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `SimpleGraph.wheelCoverCornerExp`: explicit exponent vector `none ↦ 2`, `some i ↦ s - 1`
  witnessing membership of `MvPolynomial.idealOfVars` in `associatedPrimes` for `s ≥ 3`.

## Main results

- `SimpleGraph.isVertexCover_wheelGraph_iff`, `SimpleGraph.card_isVertexCover_wheelGraph_ge`,
  `SimpleGraph.coverIdeal_wheelGraph_ne_idealOfVars`: vertex-cover characterization, cardinality
  and rim bounds, and proper containment of `(wheelGraph (2 * n - 1)).coverIdeal R`.
- `SimpleGraph.idealOfVars_notMem_associatedPrimes_coverIdeal_wheelGraph`,
  `SimpleGraph.idealOfVars_notMem_associatedPrimes_coverIdeal_wheelGraph_sq`: non-membership of
  `MvPolynomial.idealOfVars` in `associatedPrimes` for `s = 1` and `s = 2`.
- `SimpleGraph.wheelCoverCornerExp_notMem_coverIdeal_pow`,
  `SimpleGraph.X_mul_wheelCoverCornerExp_mem_coverIdeal_pow`,
  `SimpleGraph.colon_monomial_wheelCoverCornerExp_eq_idealOfVars`,
  `SimpleGraph.idealOfVars_mem_associatedPrimes_coverIdeal_wheelGraph_pow`: corner-exponent
  non-membership, colon equality, and membership in `associatedPrimes` for all `3 ≤ s`.
- `SimpleGraph.coverIdeal_wheelGraph_one_eq_idealOfVars`,
  `SimpleGraph.idealOfVars_mem_associatedPrimes_coverIdeal_wheelGraph_one_pow`,
  `SimpleGraph.idealOfVars_notMem_associatedPrimes_coverIdeal_wheelGraph_zero_cube`,
  `SimpleGraph.idealOfVars_notMem_sq_and_mem_cube_coverIdeal_wheelGraph_three`: sharpness
  witnesses over `ℚ` and arbitrary fields.

## References

- M. Nasernejad, K. Khashyarmanesh, and I. Al-Ayyoub, *Associated primes of powers of cover
  ideals under graph operations*, Comm. Algebra (2019), `doi:10.1080/00927872.2018.1527920`.
- R. H. Villarreal, *Monomial Algebras*, Pure and Applied Mathematics 238, Marcel Dekker,
  New York (2001), `doi:10.1201/9780824746193`.
- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer,
  London (2011), `doi:10.1007/978-0-85729-106-6`.

## Tags

wheel graph, cover ideal, associated primes, Stanley–Reisner ideal
-/

public section

namespace SimpleGraph

open MvPolynomial

/-! ### 1. Vertex Covers of Wheel Graphs -/

section VertexCovers

/-- A vertex subset `C` of `wheelGraph m` is a vertex cover if and only if either the hub
`none` lies in `C` and the rim trace `{i : Fin m | some i ∈ C}` is a vertex cover of
`cycleGraph m`, or `none ∉ C` and `C` contains every rim vertex `some i`. -/
theorem isVertexCover_wheelGraph_iff {m : ℕ} {C : Set (Option (Fin m))} :
    (wheelGraph m).IsVertexCover C ↔
      (none ∈ C ∧ (cycleGraph m).IsVertexCover {i : Fin m | some i ∈ C}) ∨
        (none ∉ C ∧ ∀ i : Fin m, some i ∈ C) := by
  constructor
  · intro hC
    by_cases hnone : none ∈ C
    · exact Or.inl ⟨hnone, fun i j hij ↦
        hC ((wheelGraph_adj_some_some m i j).mpr hij)⟩
    · exact Or.inr ⟨hnone, fun i ↦
        (hC (wheelGraph_adj_none_some m i)).resolve_left hnone⟩
  · rintro (⟨hnone, hcyc⟩ | ⟨_, hrim⟩) u v huv
    · cases u with
      | none => exact Or.inl hnone
      | some i =>
        cases v with
        | none => exact Or.inr hnone
        | some j => exact hcyc ((wheelGraph_adj_some_some m i j).mp huv)
    · cases u with
      | none =>
        cases v with
        | none => exact (wheelGraph_adj_none_none m huv).elim
        | some j => exact Or.inr (hrim j)
      | some i => exact Or.inl (hrim i)

private lemma two_mul_card_isVertexCover_cycleGraph_ge {m : ℕ} (hm : 3 ≤ m)
    {S : Finset (Fin m)} (hS : (cycleGraph m).IsVertexCover (S : Set (Fin m))) :
    m ≤ 2 * S.card := by
  have : NeZero m := ⟨by omega⟩
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ S ∪ S.image (fun j ↦ j - 1) := by
    intro k _
    have hadj : (cycleGraph m).Adj k (k + 1) := TauCeti.cycleGraph_adj_add_one hm k
    rcases hS hadj with hk | hk1
    · exact Finset.mem_union_left _ hk
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k + 1, hk1, ?_⟩)
      exact add_sub_cancel_right k 1
  calc
    m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ ≤ (S ∪ S.image (fun j ↦ j - 1)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun j ↦ j - 1)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le S.card
    _ = 2 * S.card := (Nat.two_mul S.card).symm

/-- For `2 ≤ n`, every finite vertex cover `C` of `wheelGraph (2 * n - 1)` has cardinality at
least `n + 1`, and its rim slice has cardinality at least `n` if `none ∈ C` and `2 * n - 1`
otherwise. -/
theorem card_isVertexCover_wheelGraph_ge {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Option (Fin (2 * n - 1)))}
    (hC : (wheelGraph (2 * n - 1)).IsVertexCover (C : Set (Option (Fin (2 * n - 1))))) :
    n + 1 ≤ C.card ∧
      (if none ∈ C then n else 2 * n - 1) ≤
        (Finset.univ.filter fun i : Fin (2 * n - 1) ↦ some i ∈ C).card := by
  let R : Finset (Fin (2 * n - 1)) := Finset.univ.filter fun i ↦ some i ∈ C
  have hR_sub : R.image some ⊆ C := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  have hR_card : (R.image some).card = R.card :=
    Finset.card_image_of_injective R (Option.some_injective _)
  rcases isVertexCover_wheelGraph_iff.mp hC with ⟨hnone, hcyc⟩ | ⟨hnone, hrim⟩
  · have hR_set : (R : Set (Fin (2 * n - 1))) = {i : Fin (2 * n - 1) | some i ∈ (C : Set _)} := by
      ext i
      simp [R]
    have htwo : 2 * n - 1 ≤ 2 * R.card :=
      two_mul_card_isVertexCover_cycleGraph_ge (by omega) (hR_set ▸ hcyc)
    have hnR : n ≤ R.card := by omega
    have hnot_mem : (none : Option (Fin (2 * n - 1))) ∉ R.image some := by
      simp
    have hins_sub : insert none (R.image some) ⊆ C := Finset.insert_subset_iff.mpr ⟨hnone, hR_sub⟩
    have hcard_ins : R.card + 1 ≤ C.card := by
      calc
        R.card + 1 = (R.image some).card + 1 := by rw [hR_card]
        _ = (insert none (R.image some)).card := (Finset.card_insert_of_notMem hnot_mem).symm
        _ ≤ C.card := Finset.card_le_card hins_sub
    refine ⟨by omega, ?_⟩
    have hnone' : none ∈ C := hnone
    simp [hnone', R, hnR]
  · have hR_univ : R = Finset.univ := by
      ext i
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hrim i
    have hR_val : R.card = 2 * n - 1 := by
      rw [hR_univ, Finset.card_fin]
    have hC_ge : 2 * n - 1 ≤ C.card := by
      calc
        2 * n - 1 = (R.image some).card := by rw [hR_card, hR_val]
        _ ≤ C.card := Finset.card_le_card hR_sub
    refine ⟨by omega, ?_⟩
    have hnone' : none ∉ C := hnone
    simp [hnone', R, hR_val]

/-- Over any nontrivial commutative semiring `R`, for `2 ≤ n`, the cover ideal
`(wheelGraph (2 * n - 1)).coverIdeal R` is strictly contained in `idealOfVars _ R`. -/
theorem coverIdeal_wheelGraph_ne_idealOfVars (R : Type*) [CommSemiring R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    (wheelGraph (2 * n - 1)).coverIdeal R ≠
      MvPolynomial.idealOfVars (Option (Fin (2 * n - 1))) R := by
  intro heq
  have hX : (X (none : Option (Fin (2 * n - 1))) :
      MvPolynomial (Option (Fin (2 * n - 1))) R) ∈ (wheelGraph (2 * n - 1)).coverIdeal R := by
    rw [heq]
    exact Ideal.subset_span (Set.mem_range_self none)
  have hsq : squarefreeMonomial R ({none} : Finset (Option (Fin (2 * n - 1)))) ∈
      (wheelGraph (2 * n - 1)).coverIdeal R := by
    simpa [squarefreeMonomial_def] using hX
  have hcov := (squarefreeMonomial_mem_coverIdeal_iff R).mp hsq
  have hcard := (card_isVertexCover_wheelGraph_ge hn hcov).1
  simp only [Finset.card_singleton] at hcard
  omega

end VertexCovers

/-! ### 2. Non-Membership of `idealOfVars` for `s = 1` and `s = 2` -/

section SmallPowers

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma sum_single_finset_apply {V : Type*} [DecidableEq V] (S : Finset V) (w : V) :
    (∑ u ∈ S, Finsupp.single u (1 : ℕ)) w = if w ∈ S then 1 else 0 := by
  rw [finsupp_finset_sum_apply]
  by_cases hw : w ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim), Finset.sum_eq_single w]
    · simp
    · intro u _ huw
      simp [huw]
    · intro hnot
      exact False.elim (hnot hw)
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim)]
    exact Finset.sum_eq_zero fun u hu ↦ by
      have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
      simp [huw]

private lemma isSquarefreeMonomialIdeal_coverIdeal (R : Type*) [CommSemiring R] {V : Type*}
    (G : SimpleGraph V) :
    IsSquarefreeMonomialIdeal (G.coverIdeal R) :=
  G.coverIdeal_def R ▸ isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _

private lemma mem_monomialUpperSet_coverIdeal_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {β : V →₀ ℕ} :
    β ∈ monomialUpperSet (G.coverIdeal R) ↔ G.IsVertexCover (β.support : Set V) := by
  classical
  rw [mem_monomialUpperSet_iff, mem_coverIdeal_iff, support_monomial,
    ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim)]
  simp

private lemma card_support_le_sum_univ {V : Type*} [Fintype V] (β : V →₀ ℕ) :
    β.support.card ≤ ∑ v : V, β v := by
  calc
    β.support.card = ∑ _ ∈ β.support, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ v ∈ β.support, β v :=
      Finset.sum_le_sum fun v hv ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = ∑ v : V, β v :=
      Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv

/-- For `2 ≤ n` and any field `K`, the homogeneous maximal ideal `idealOfVars _ K` is not an
associated prime of `MvPolynomial _ K ⧸ (wheelGraph (2 * n - 1)).coverIdeal K`. -/
theorem idealOfVars_notMem_associatedPrimes_coverIdeal_wheelGraph (K : Type*) [Field K]
    {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.idealOfVars (Option (Fin (2 * n - 1))) K ∉
      associatedPrimes (MvPolynomial (Option (Fin (2 * n - 1))) K)
        (MvPolynomial (Option (Fin (2 * n - 1))) K ⧸
          (wheelGraph (2 * n - 1)).coverIdeal K) := by
  intro hmem
  have hJsq : IsSquarefreeMonomialIdeal ((wheelGraph (2 * n - 1)).coverIdeal K) :=
    isSquarefreeMonomialIdeal_coverIdeal K _
  obtain ⟨α, hlt, hcol⟩ := hJsq.isMonomialIdeal.isAssociatedPrime_idealOfVars_iff.mp hmem
  have hα0 : α = 0 := by
    ext v
    have hv1 : iDegree ((wheelGraph (2 * n - 1)).coverIdeal K) v ≤ 1 := by
      simpa [pow_one] using hJsq.iDegree_pow_le 1 v
    have hlt1 : α v < 1 := (hlt v).trans_le hv1
    rw [Finsupp.zero_apply]
    omega
  rw [hα0, monomial_zero'] at hcol
  have hcol_self : ((wheelGraph (2 * n - 1)).coverIdeal K).colon ({(1 : MvPolynomial _ K)} :
      Set _) = (wheelGraph (2 * n - 1)).coverIdeal K := by
    ext f
    simp [Submodule.mem_colon_singleton]
  exact coverIdeal_wheelGraph_ne_idealOfVars K hn (hcol_self.symm.trans hcol)

/-- For `2 ≤ n` and any field `K`, `idealOfVars _ K` is not an associated prime of
`MvPolynomial _ K ⧸ (wheelGraph (2 * n - 1)).coverIdeal K ^ 2`. -/
theorem idealOfVars_notMem_associatedPrimes_coverIdeal_wheelGraph_sq (K : Type*) [Field K]
    {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.idealOfVars (Option (Fin (2 * n - 1))) K ∉
      associatedPrimes (MvPolynomial (Option (Fin (2 * n - 1))) K)
        (MvPolynomial (Option (Fin (2 * n - 1))) K ⧸
          (wheelGraph (2 * n - 1)).coverIdeal K ^ 2) := by
  intro hmem
  have hJsq : IsSquarefreeMonomialIdeal ((wheelGraph (2 * n - 1)).coverIdeal K) :=
    isSquarefreeMonomialIdeal_coverIdeal K _
  obtain ⟨U, hcol⟩ := hJsq.isAssociatedPrime_idealOfVars_sq_iff.mp hmem
  have hX_mem : (X (none : Option (Fin (2 * n - 1))) :
      MvPolynomial (Option (Fin (2 * n - 1))) K) ∈
      ((wheelGraph (2 * n - 1)).coverIdeal K ^ 2).colon
        ({squarefreeMonomial K U} : Set _) := by
    rw [hcol]
    exact Ideal.subset_span (Set.mem_range_self none)
  rw [Submodule.mem_colon_singleton, smul_eq_mul,
    squarefreeMonomial_eq_monomial, X, monomial_mul_monomial, one_mul] at hX_mem
  let δ : Option (Fin (2 * n - 1)) →₀ ℕ :=
    Finsupp.single none 1 + ∑ u ∈ U, Finsupp.single u 1
  have hδ : δ ∈ monomialUpperSet ((wheelGraph (2 * n - 1)).coverIdeal K ^ 2) :=
    mem_monomialUpperSet_iff.mpr hX_mem
  obtain ⟨f, hf, hfle⟩ := hJsq.isMonomialIdeal.mem_monomialUpperSet_pow_iff.mp hδ
  have hdeg_each : ∀ j : Fin 2, n + 1 ≤ ∑ v : Option (Fin (2 * n - 1)), f j v := fun j ↦ by
    have hcov := mem_monomialUpperSet_coverIdeal_iff.mp (hf j)
    exact (card_isVertexCover_wheelGraph_ge hn hcov).1.trans (card_support_le_sum_univ (f j))
  have hsum_ge : 2 * (n + 1) ≤ ∑ v : Option (Fin (2 * n - 1)), δ v := by
    calc
      2 * (n + 1) = ∑ _ : Fin 2, (n + 1) := by simp
      _ ≤ ∑ j : Fin 2, ∑ v : Option (Fin (2 * n - 1)), f j v :=
        Finset.sum_le_sum fun j _ ↦ hdeg_each j
      _ = ∑ v : Option (Fin (2 * n - 1)), ∑ j : Fin 2, f j v := Finset.sum_comm
      _ = ∑ v : Option (Fin (2 * n - 1)), (∑ j : Fin 2, f j) v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        exact (finsupp_finset_sum_apply Finset.univ f v).symm
      _ ≤ ∑ v : Option (Fin (2 * n - 1)), δ v :=
        Finset.sum_le_sum fun v _ ↦ hfle v
  have hδ_le : ∑ v : Option (Fin (2 * n - 1)), δ v ≤ 2 * n + 1 := by
    have hsingle : ∑ v : Option (Fin (2 * n - 1)),
        (Finsupp.single (none : Option (Fin (2 * n - 1))) (1 : ℕ)) v = 1 := by
      simp [Finsupp.single_apply]
    have hsumU : ∑ v : Option (Fin (2 * n - 1)), (∑ u ∈ U, Finsupp.single u (1 : ℕ)) v =
        U.card := by
      simp [sum_single_finset_apply]
    have hUcard : U.card ≤ 2 * n := by
      calc
        U.card ≤ Fintype.card (Option (Fin (2 * n - 1))) := Finset.card_le_univ U
        _ = 2 * n := by
          rw [Fintype.card_option, Fintype.card_fin]
          omega
    calc
      ∑ v : Option (Fin (2 * n - 1)), δ v
        = (∑ v : Option (Fin (2 * n - 1)), (Finsupp.single none (1 : ℕ)) v) +
            ∑ v : Option (Fin (2 * n - 1)), (∑ u ∈ U, Finsupp.single u (1 : ℕ)) v := by
          simp only [δ, Finsupp.add_apply, Finset.sum_add_distrib]
      _ = 1 + U.card := by rw [hsingle, hsumU]
      _ ≤ 2 * n + 1 := by omega
  omega

end SmallPowers

/-! ### 3. Corner Exponent and Membership of `idealOfVars` for All `s ≥ 3` -/

section HighPowers

/-- Exponent vector `none ↦ 2`, `some i ↦ s - 1` on `Option (Fin (2 * n - 1))`, witnessing that
`MvPolynomial.idealOfVars` is an associated prime of `(wheelGraph (2 * n - 1)).coverIdeal K ^ s`
whenever `2 ≤ n` and `3 ≤ s`. -/
noncomputable def wheelCoverCornerExp (n s : ℕ) : Option (Fin (2 * n - 1)) →₀ ℕ :=
  Finsupp.single none 2 + ∑ i : Fin (2 * n - 1), Finsupp.single (some i) (s - 1)

/-- Definitional formula for `SimpleGraph.wheelCoverCornerExp`. -/
lemma wheelCoverCornerExp_def (n s : ℕ) :
    wheelCoverCornerExp n s =
      Finsupp.single none 2 + ∑ i : Fin (2 * n - 1), Finsupp.single (some i) (s - 1) := (rfl)

/-- Hub coordinate evaluation of `wheelCoverCornerExp n s`. -/
@[simp, grind =] theorem wheelCoverCornerExp_apply_none (n s : ℕ) :
    wheelCoverCornerExp n s none = 2 := by
  rw [wheelCoverCornerExp_def, Finsupp.add_apply, Finsupp.single_eq_same]
  have hsum : (∑ i : Fin (2 * n - 1), Finsupp.single (some i) (s - 1)) none = 0 := by
    rw [finsupp_finset_sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hsum, add_zero]

/-- Rim coordinate evaluation of `wheelCoverCornerExp n s`. -/
@[simp, grind =] theorem wheelCoverCornerExp_apply_some (n s : ℕ) (i : Fin (2 * n - 1)) :
    wheelCoverCornerExp n s (some i) = s - 1 := by
  rw [wheelCoverCornerExp_def, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add,
    finsupp_finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

private lemma card_filter_some_le_sum_rim {m : ℕ} (β : Option (Fin m) →₀ ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ some i ∈ β.support).card ≤ ∑ i : Fin m, β (some i) := by
  calc
    (Finset.univ.filter fun i : Fin m ↦ some i ∈ β.support).card
      = ∑ _ ∈ Finset.univ.filter (fun i : Fin m ↦ some i ∈ β.support), 1 :=
        Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ some i ∈ β.support), β (some i) :=
        Finset.sum_le_sum fun i hi ↦
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i : Fin m, β (some i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma rim_degree_lower_bound {n s m : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    (hm2 : m ≤ 2) (hms : m ≤ s) :
    (2 * n - 1) * (s - 1) + 1 ≤ m * n + (s - m) * (2 * n - 1) := by
  by_cases hs1 : s = 1
  · subst hs1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hms with rfl | rfl <;> omega
  · have hs2 : 2 ≤ s := by omega
    have hn_le : n ≤ 2 * n - 1 := by omega
    have hmul_le : (2 - m) * n ≤ (2 - m) * (2 * n - 1) := Nat.mul_le_mul_left _ hn_le
    calc
      (2 * n - 1) * (s - 1) + 1
        = (2 * n - 1) * ((s - 2) + 1) + 1 := by congr 2; omega
      _ = (s - 2) * (2 * n - 1) + 2 * n := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * n - 1) (s - 2)]
        omega
      _ = (s - 2) * (2 * n - 1) + (m * n + (2 - m) * n) := by
        congr 1
        rw [← Nat.add_mul]
        congr 1
        omega
      _ ≤ (s - 2) * (2 * n - 1) + (m * n + (2 - m) * (2 * n - 1)) :=
        Nat.add_le_add_left (Nat.add_le_add_left hmul_le _) _
      _ = m * n + ((s - 2) + (2 - m)) * (2 * n - 1) := by
        rw [Nat.add_mul]
        ac_rfl
      _ = m * n + (s - m) * (2 * n - 1) := by
        congr 2
        omega

/-- For `2 ≤ n`, `1 ≤ s`, and any nontrivial commutative semiring `R`, the corner monomial
`monomial (wheelCoverCornerExp n s) 1` does not belong to
`((wheelGraph (2 * n - 1)).coverIdeal R) ^ s`. -/
theorem wheelCoverCornerExp_notMem_coverIdeal_pow (R : Type*) [CommSemiring R] [Nontrivial R]
    {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) :
    MvPolynomial.monomial (wheelCoverCornerExp n s) (1 : R) ∉
      ((wheelGraph (2 * n - 1)).coverIdeal R) ^ s := by
  intro hmem
  have hJmon : IsMonomialIdeal ((wheelGraph (2 * n - 1)).coverIdeal R) :=
    (isSquarefreeMonomialIdeal_coverIdeal R _).isMonomialIdeal
  obtain ⟨f, hf, hfle⟩ :=
    hJmon.mem_monomialUpperSet_pow_iff.mp (mem_monomialUpperSet_iff.mpr hmem)
  let A : Finset (Fin s) := Finset.univ.filter fun j ↦ none ∈ (f j).support
  have hAs : A.card ≤ s := by
    calc
      A.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := Finset.card_fin s
  have hA2 : A.card ≤ 2 := by
    calc
      A.card = ∑ _ ∈ A, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ j ∈ A, (f j) none :=
        Finset.sum_le_sum fun j hj ↦
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j : Fin s, (f j) none := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (∑ j : Fin s, f j) none := (finsupp_finset_sum_apply Finset.univ f none).symm
      _ ≤ wheelCoverCornerExp n s none := hfle none
      _ = 2 := wheelCoverCornerExp_apply_none n s
  have hrim_each : ∀ j : Fin s,
      (if j ∈ A then n else 2 * n - 1) ≤ ∑ i : Fin (2 * n - 1), f j (some i) := fun j ↦ by
    have hcov := mem_monomialUpperSet_coverIdeal_iff.mp (hf j)
    have hrim := (card_isVertexCover_wheelGraph_ge hn hcov).2
    have hjA : (j ∈ A) ↔ none ∈ (f j).support := by simp [A]
    simp only [hjA]
    exact hrim.trans (card_filter_some_le_sum_rim (f j))
  have hsum_ite : (∑ j : Fin s, if j ∈ A then n else 2 * n - 1) =
      A.card * n + (s - A.card) * (2 * n - 1) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcompl : (Finset.univ.filter (fun j : Fin s ↦ j ∉ A)).card = s - A.card := by
      have hdisj : Disjoint A (Finset.univ.filter (fun j : Fin s ↦ j ∉ A)) :=
        Finset.disjoint_left.mpr fun _ ha hna ↦ (Finset.mem_filter.mp hna).2 ha
      have hunion : A ∪ Finset.univ.filter (fun j : Fin s ↦ j ∉ A) = Finset.univ := by
        ext j
        simp [em]
      have hsum_card := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at hsum_card
      omega
    have hA_filt : (Finset.univ.filter (fun j : Fin s ↦ j ∈ A)).card = A.card := by
      congr 1
      ext j
      simp
    rw [hA_filt, hcompl]
  have hrim_upper : (∑ j : Fin s, ∑ i : Fin (2 * n - 1), f j (some i)) ≤
      (2 * n - 1) * (s - 1) := by
    calc
      ∑ j : Fin s, ∑ i : Fin (2 * n - 1), f j (some i)
        = ∑ i : Fin (2 * n - 1), ∑ j : Fin s, f j (some i) := Finset.sum_comm
      _ = ∑ i : Fin (2 * n - 1), (∑ j : Fin s, f j) (some i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (finsupp_finset_sum_apply Finset.univ f (some i)).symm
      _ ≤ ∑ i : Fin (2 * n - 1), wheelCoverCornerExp n s (some i) :=
        Finset.sum_le_sum fun i _ ↦ hfle (some i)
      _ = ∑ _ : Fin (2 * n - 1), (s - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ wheelCoverCornerExp_apply_some n s i
      _ = (2 * n - 1) * (s - 1) := by simp
  have hrim_lower : A.card * n + (s - A.card) * (2 * n - 1) ≤
      ∑ j : Fin s, ∑ i : Fin (2 * n - 1), f j (some i) := by
    rw [← hsum_ite]
    exact Finset.sum_le_sum fun j _ ↦ hrim_each j
  have hcontra := (rim_degree_lower_bound hn hs hA2 hAs).trans (hrim_lower.trans hrim_upper)
  omega

private lemma squarefreeMonomial_mem_coverIdeal {V R : Type*} [CommSemiring R] {G : SimpleGraph V}
    {C : Finset V} (hC : G.IsVertexCover (C : Set V)) :
    squarefreeMonomial R C ∈ G.coverIdeal R := by
  rw [G.coverIdeal_eq_span_isVertexCover R]
  exact Ideal.subset_span ⟨C, hC, rfl⟩

private lemma wheelCover_fullRim_isVertexCover (m : ℕ) :
    (wheelGraph m).IsVertexCover
      ((Finset.univ.image (some : Fin m → Option (Fin m)) : Finset _) : Set (Option (Fin m))) := by
  rw [isVertexCover_wheelGraph_iff]
  refine Or.inr ⟨?_, fun i ↦ ?_⟩
  · simp
  · simp

private def rimColor (m : ℕ) (j : Fin m) : Fin 3 :=
  if j.val + 1 = m then 2 else ⟨j.val % 2, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

private def rimColorCover (m : ℕ) (k : Fin 3) : Finset (Option (Fin m)) :=
  insert none ((Finset.univ.filter fun j : Fin m ↦ rimColor m j ≠ k).image some)

private lemma rimColor_ne_succ {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    rimColor m i ≠ rimColor m (i + 1) := by
  dsimp [rimColor]
  have hi_lt : i.val < m := i.isLt
  have hval1 : (1 : Fin m).val = 1 := Fin.val_one' m ▸ Nat.mod_eq_of_lt (by omega)
  split_ifs with hi1 hi2 hi2
  · have hi_succ : (i + 1).val = 0 := by
      rw [Fin.val_add, hval1, hi1, Nat.mod_self]
    omega
  · intro h
    have hval := congrArg Fin.val h
    have : (i + 1).val % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp at hval
    omega
  · intro h
    have hval := congrArg Fin.val h
    have : i.val % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp at hval
    omega
  · intro h
    have hi_succ : (i + 1).val = i.val + 1 := by
      rw [Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)]
    have hval := congrArg Fin.val h
    dsimp at hval
    rw [hi_succ] at hval
    omega

private lemma rimColor_isVertexCover {m : ℕ} (hm : 3 ≤ m) (k : Fin 3) :
    (wheelGraph m).IsVertexCover (rimColorCover m k : Set (Option (Fin m))) := by
  have : NeZero m := ⟨by omega⟩
  rw [isVertexCover_wheelGraph_iff]
  refine Or.inl ⟨by simp [rimColorCover], fun i j hij ↦ ?_⟩
  have hne : rimColor m i ≠ rimColor m j := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · exact rimColor_ne_succ hm i
    · exact (rimColor_ne_succ hm j).symm
  by_cases hik : rimColor m i = k
  · right
    have hjk : rimColor m j ≠ k := fun h ↦ hne (hik.trans h.symm)
    simp [rimColorCover, hjk]
  · left
    simp [rimColorCover, hik]

private def pathCoverZero (m : ℕ) (r : Fin m) : Finset (Option (Fin m)) :=
  insert none ((Finset.univ.filter fun i : Fin m ↦ (i - r).val % 2 = 0).image some)

private def pathCoverOne (m : ℕ) (r : Fin m) : Finset (Option (Fin m)) :=
  insert none ((Finset.univ.filter fun i : Fin m ↦ i = r ∨ (i - r).val % 2 = 1).image some)

private lemma pathTwoColor_isVertexCover {n : ℕ} (hn : 2 ≤ n) (r : Fin (2 * n - 1)) :
    (wheelGraph (2 * n - 1)).IsVertexCover (pathCoverZero (2 * n - 1) r : Set _) ∧
      (wheelGraph (2 * n - 1)).IsVertexCover (pathCoverOne (2 * n - 1) r : Set _) := by
  let m := 2 * n - 1
  have hm3 : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hval1 : (1 : Fin m).val = 1 := Fin.val_one' m ▸ Nat.mod_eq_of_lt (by omega)
  have hadj_cover : ∀ i : Fin m,
      ((i - r).val % 2 = 0 ∨ ((i + 1) - r).val % 2 = 0) ∧
        ((i = r ∨ (i - r).val % 2 = 1) ∨ (i + 1 = r ∨ ((i + 1) - r).val % 2 = 1)) := by
    intro i
    have hshift : (i + 1) - r = (i - r) + 1 := add_sub_right_comm i 1 r
    rw [hshift]
    by_cases hwrap : (i - r).val + 1 = m
    · have hm_even : (i - r).val % 2 = 0 := by
        have hm1 : (i - r).val = 2 * n - 2 := by omega
        omega
      have hsucc_zero : (i - r) + 1 = 0 := by
        ext
        rw [Fin.val_add, hval1, hwrap, Nat.mod_self, Fin.val_zero]
      have hsucc_eq_r : i + 1 = r := by
        rw [← sub_eq_zero]
        exact hshift.trans hsucc_zero
      exact ⟨Or.inl hm_even, Or.inr (Or.inl hsucc_eq_r)⟩
    · have hlt : (i - r).val + 1 < m := by
        have := (i - r).isLt
        omega
      have hsucc_val : ((i - r) + 1).val = (i - r).val + 1 := by
        rw [Fin.val_add, hval1, Nat.mod_eq_of_lt hlt]
      rw [hsucc_val]
      rcases Nat.mod_two_eq_zero_or_one (i - r).val with h0 | h1
      · exact ⟨Or.inl h0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨Or.inr (by omega), Or.inl (Or.inr h1)⟩
  constructor
  · rw [isVertexCover_wheelGraph_iff]
    refine Or.inl ⟨by simp [pathCoverZero], fun i j hij ↦ ?_⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · rcases (hadj_cover i).1 with hi | hi1
      · left; simp [pathCoverZero, hi]
      · right; simp [pathCoverZero, hi1]
    · rcases (hadj_cover j).1 with hj | hj1
      · right; simp [pathCoverZero, hj]
      · left; simp [pathCoverZero, hj1]
  · rw [isVertexCover_wheelGraph_iff]
    refine Or.inl ⟨by simp [pathCoverOne], fun i j hij ↦ ?_⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · rcases (hadj_cover i).2 with hi | hi1
      · left; simp [pathCoverOne, hi]
      · right; simp [pathCoverOne, hi1]
    · rcases (hadj_cover j).2 with hj | hj1
      · right; simp [pathCoverOne, hj]
      · left; simp [pathCoverOne, hj1]

private lemma colon_monomial_eq_idealOfVars {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} {α : V →₀ ℕ}
    (hX : ∀ v : V, MvPolynomial.X v * MvPolynomial.monomial α (1 : K) ∈ I)
    (hnot : MvPolynomial.monomial α (1 : K) ∉ I) :
    I.colon ({MvPolynomial.monomial α (1 : K)} : Set _) = MvPolynomial.idealOfVars V K := by
  have hle : MvPolynomial.idealOfVars V K ≤
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set _) := by
    rw [idealOfVars, Ideal.span_le, Set.range_subset_iff]
    intro v
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    exact hX v
  have hne_top : I.colon ({MvPolynomial.monomial α (1 : K)} : Set _) ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial V K) ∈
        I.colon ({MvPolynomial.monomial α (1 : K)} : Set _) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    exact hnot h1
  have hmax : (MvPolynomial.idealOfVars V K).IsMaximal := by
    rw [← coordVarIdeal_univ K]
    exact isMaximal_coordVarIdeal_univ K _
  exact (hmax.eq_of_le hne_top hle).symm

/-- For `2 ≤ n`, `3 ≤ s`, and every commutative semiring `R`, multiplying the corner monomial
`monomial (wheelCoverCornerExp n s) 1` by any coordinate variable `X v` lands in
`((wheelGraph (2 * n - 1)).coverIdeal R) ^ s`. -/
theorem X_mul_wheelCoverCornerExp_mem_coverIdeal_pow (R : Type*) [CommSemiring R]
    {n s : ℕ} (hn : 2 ≤ n) (hs : 3 ≤ s) (v : Option (Fin (2 * n - 1))) :
    MvPolynomial.X v * MvPolynomial.monomial (wheelCoverCornerExp n s) (1 : R) ∈
      ((wheelGraph (2 * n - 1)).coverIdeal R) ^ s := by
  let m := 2 * n - 1
  let J := (wheelGraph m).coverIdeal R
  let F : Finset (Option (Fin m)) := Finset.univ.image some
  have hF_cov : (wheelGraph m).IsVertexCover (F : Set (Option (Fin m))) :=
    wheelCover_fullRim_isVertexCover m
  have hF_mem : squarefreeMonomial R F ∈ J := squarefreeMonomial_mem_coverIdeal hF_cov
  cases v with
  | none =>
    let C := rimColorCover m
    have hC_mem : ∀ k : Fin 3, squarefreeMonomial R (C k) ∈ J := fun k ↦
      squarefreeMonomial_mem_coverIdeal (rimColor_isVertexCover (by omega : 3 ≤ m) k)
    have hprod_mem :
        (squarefreeMonomial R (C 0) * squarefreeMonomial R (C 1) * squarefreeMonomial R (C 2)) *
          squarefreeMonomial R F ^ (s - 3) ∈ J ^ s := by
      have hs_eq : J ^ s = J ^ (3 + (s - 3)) := by congr 1; omega
      rw [hs_eq, pow_add]
      refine Ideal.mul_mem_mul ?_ (Ideal.pow_mem_pow hF_mem (s - 3))
      rw [pow_three, ← mul_assoc]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (hC_mem 0) (hC_mem 1)) (hC_mem 2)
    have hexp :
        Finsupp.single (none : Option (Fin m)) 1 + wheelCoverCornerExp n s =
          (∑ u ∈ C 0, Finsupp.single u 1) + (∑ u ∈ C 1, Finsupp.single u 1) +
            (∑ u ∈ C 2, Finsupp.single u 1) + (s - 3) • ∑ u ∈ F, Finsupp.single u 1 := by
      ext w
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, sum_single_finset_apply]
      cases w with
      | none =>
        have hFnone : none ∉ F := by simp [F]
        have hC0 : none ∈ C 0 := by simp [C, rimColorCover]
        have hC1 : none ∈ C 1 := by simp [C, rimColorCover]
        have hC2 : none ∈ C 2 := by simp [C, rimColorCover]
        rw [wheelCoverCornerExp_apply_none]
        simp [hFnone, hC0, hC1, hC2]
      | some i =>
        have hFi : some i ∈ F := by simp [F]
        have hnone_ne : (some i : Option (Fin m)) ≠ none := by simp
        rw [Finsupp.single_eq_of_ne hnone_ne, zero_add, wheelCoverCornerExp_apply_some,
          ite_eq_left_iff.mpr (fun h ↦ (h hFi).elim)]
        have hC_iff : ∀ k : Fin 3, some i ∈ C k ↔ rimColor m i ≠ k :=
          fun k ↦ by simp [C, rimColorCover]
        simp only [hC_iff]
        rcases rimColor m i with ⟨_ | _ | _ | k, hk⟩
        · simp; omega
        · simp; omega
        · simp; omega
        · omega
    have heq_poly :
        (X (none : Option (Fin m)) * monomial (wheelCoverCornerExp n s) (1 : R)) =
          (squarefreeMonomial R (C 0) * squarefreeMonomial R (C 1) * squarefreeMonomial R (C 2)) *
            squarefreeMonomial R F ^ (s - 3) := by
      simp only [squarefreeMonomial_eq_monomial, X, monomial_mul_monomial, one_mul,
        monomial_pow, one_pow]
      rw [hexp]
    exact heq_poly ▸ hprod_mem
  | some r =>
    let D₀ := pathCoverZero m r
    let D₁ := pathCoverOne m r
    have hD_cov := pathTwoColor_isVertexCover hn r
    have hD0_mem : squarefreeMonomial R D₀ ∈ J := squarefreeMonomial_mem_coverIdeal hD_cov.1
    have hD1_mem : squarefreeMonomial R D₁ ∈ J := squarefreeMonomial_mem_coverIdeal hD_cov.2
    have hprod_mem :
        (squarefreeMonomial R D₀ * squarefreeMonomial R D₁) *
          squarefreeMonomial R F ^ (s - 2) ∈ J ^ s := by
      have hs_eq : J ^ s = J ^ (2 + (s - 2)) := by congr 1; omega
      rw [hs_eq, pow_add, sq]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hD0_mem hD1_mem) (Ideal.pow_mem_pow hF_mem (s - 2))
    have hexp :
        Finsupp.single (some r : Option (Fin m)) 1 + wheelCoverCornerExp n s =
          (∑ u ∈ D₀, Finsupp.single u 1) + (∑ u ∈ D₁, Finsupp.single u 1) +
            (s - 2) • ∑ u ∈ F, Finsupp.single u 1 := by
      ext w
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, sum_single_finset_apply]
      cases w with
      | none =>
        have hFnone : none ∉ F := by simp [F]
        have hD0 : none ∈ D₀ := by simp [D₀, pathCoverZero]
        have hD1 : none ∈ D₁ := by simp [D₁, pathCoverOne]
        rw [wheelCoverCornerExp_apply_none]
        simp [hFnone, hD0, hD1]
      | some i =>
        have hFi : some i ∈ F := by simp [F]
        rw [wheelCoverCornerExp_apply_some, ite_eq_left_iff.mpr (fun h ↦ (h hFi).elim)]
        have hD0_iff : some i ∈ D₀ ↔ (i - r).val % 2 = 0 := by simp [D₀, pathCoverZero]
        have hD1_iff : some i ∈ D₁ ↔ i = r ∨ (i - r).val % 2 = 1 := by simp [D₁, pathCoverOne]
        simp only [hD0_iff, hD1_iff]
        by_cases hir : i = r
        · subst hir
          have : NeZero m := ⟨by omega⟩
          simp [sub_self, show (1 : ℕ) + (s - 1) = 1 + 1 + (s - 2) * 1 by omega]
        · have hne : some i ≠ some r := by simp [hir]
          rw [Finsupp.single_eq_of_ne hne, zero_add]
          rcases Nat.mod_two_eq_zero_or_one (i - r).val with h0 | h1
          · simp [hir, h0]; omega
          · simp [hir, h1]; omega
    have heq_poly :
        (X (some r : Option (Fin m)) * monomial (wheelCoverCornerExp n s) (1 : R)) =
          (squarefreeMonomial R D₀ * squarefreeMonomial R D₁) *
            squarefreeMonomial R F ^ (s - 2) := by
      simp only [squarefreeMonomial_eq_monomial, X, monomial_mul_monomial, one_mul,
        monomial_pow, one_pow]
      rw [hexp]
    exact heq_poly ▸ hprod_mem

/-- For `2 ≤ n`, `3 ≤ s`, and any field `K`, the colon ideal of
`((wheelGraph (2 * n - 1)).coverIdeal K) ^ s` by the corner monomial
`monomial (wheelCoverCornerExp n s) 1` equals `idealOfVars _ K`. -/
theorem colon_monomial_wheelCoverCornerExp_eq_idealOfVars (K : Type*) [Field K]
    {n s : ℕ} (hn : 2 ≤ n) (hs : 3 ≤ s) :
    (((wheelGraph (2 * n - 1)).coverIdeal K) ^ s).colon
        ({MvPolynomial.monomial (wheelCoverCornerExp n s) (1 : K)} : Set _) =
      MvPolynomial.idealOfVars (Option (Fin (2 * n - 1))) K :=
  colon_monomial_eq_idealOfVars
    (fun v ↦ X_mul_wheelCoverCornerExp_mem_coverIdeal_pow K hn hs v)
    (wheelCoverCornerExp_notMem_coverIdeal_pow K hn (by omega))

/-- **Main threshold theorem (Nasernejad–Khashyarmanesh–Al-Ayyoub 2019)**: for `2 ≤ n`, `3 ≤ s`,
and any field `K`, `idealOfVars _ K` is an associated prime of
`MvPolynomial _ K ⧸ (wheelGraph (2 * n - 1)).coverIdeal K ^ s`. -/
theorem idealOfVars_mem_associatedPrimes_coverIdeal_wheelGraph_pow (K : Type*) [Field K]
    {n s : ℕ} (hn : 2 ≤ n) (hs : 3 ≤ s) :
    MvPolynomial.idealOfVars (Option (Fin (2 * n - 1))) K ∈
      associatedPrimes (MvPolynomial (Option (Fin (2 * n - 1))) K)
        (MvPolynomial (Option (Fin (2 * n - 1))) K ⧸
          (wheelGraph (2 * n - 1)).coverIdeal K ^ s) := by
  have hJpow_mon : IsMonomialIdeal (((wheelGraph (2 * n - 1)).coverIdeal K) ^ s) :=
    (isSquarefreeMonomialIdeal_coverIdeal K _).isMonomialIdeal.pow s
  rw [hJpow_mon.isAssociatedPrime_idealOfVars_iff]
  have hcol := colon_monomial_wheelCoverCornerExp_eq_idealOfVars K hn hs
  refine ⟨wheelCoverCornerExp n s, fun v ↦ ?_, hcol⟩
  exact IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal
    (hcol.trans (coordVarIdeal_univ K).symm) (Set.mem_univ v)

end HighPowers

/-! ### 4. Boundary and Sharpness Witnesses -/

section Witnesses

/-- At `n = 1` (`wheelGraph 1 = K_2`), the cover ideal equals `idealOfVars` over any commutative
semiring `R`, showing `2 ≤ n` is sharp in `coverIdeal_wheelGraph_ne_idealOfVars`. -/
theorem coverIdeal_wheelGraph_one_eq_idealOfVars (R : Type*) [CommSemiring R] :
    (wheelGraph 1).coverIdeal R = MvPolynomial.idealOfVars (Option (Fin 1)) R := by
  refine le_antisymm ?_ ?_
  · rw [coverIdeal_eq_span_isVertexCover, Ideal.span_le]
    rintro _ ⟨C, hC, rfl⟩
    have hne : C.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hadj : (wheelGraph 1).Adj none (some 0) := wheelGraph_adj_none_some 1 0
      rcases hC hadj with h | h <;> simp at h
    obtain ⟨v, hv⟩ := hne
    obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset R (Finset.singleton_subset_iff.mpr hv)
    have hXv : squarefreeMonomial R ({v} : Finset (Option (Fin 1))) ∈
        MvPolynomial.idealOfVars (Option (Fin 1)) R := by
      simpa [squarefreeMonomial_def] using Ideal.subset_span (Set.mem_range_self v)
    exact hq ▸ Ideal.mul_mem_right q _ hXv
  · rw [idealOfVars, Ideal.span_le, Set.range_subset_iff]
    intro v
    have hcov : (wheelGraph 1).IsVertexCover (({v} : Finset (Option (Fin 1))) : Set _) := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact (wheelGraph_adj_none_none 1 hxy).elim
        | some j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          cases v with
          | none => simp
          | some k =>
            have hk : k = 0 := Subsingleton.elim k 0
            subst hk
            simp
      | some i =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        cases y with
        | none =>
          cases v with
          | none => simp
          | some k =>
            have hk : k = 0 := Subsingleton.elim k 0
            subst hk
            simp
        | some j => exact (cycleGraph_one_adj ((wheelGraph_adj_some_some 1 0 j).mp hxy)).elim
    simpa [squarefreeMonomial_def] using squarefreeMonomial_mem_coverIdeal (R := R) hcov

/-- At `n = 1` (`wheelGraph 1 = K_2`), for any field `K` and any `1 ≤ s`, `idealOfVars` is
already an associated prime of `MvPolynomial (Option (Fin 1)) K ⧸ (wheelGraph 1).coverIdeal K ^ s`,
showing `2 ≤ n` is sharp for the `s = 1` and `s = 2` non-membership theorems. -/
theorem idealOfVars_mem_associatedPrimes_coverIdeal_wheelGraph_one_pow (K : Type*) [Field K]
    {s : ℕ} (hs : 1 ≤ s) :
    MvPolynomial.idealOfVars (Option (Fin 1)) K ∈
      associatedPrimes (MvPolynomial (Option (Fin 1)) K)
        (MvPolynomial (Option (Fin 1)) K ⧸ (wheelGraph 1).coverIdeal K ^ s) := by
  rw [coverIdeal_wheelGraph_one_eq_idealOfVars]
  have hI_mon : IsMonomialIdeal (MvPolynomial.idealOfVars (Option (Fin 1)) K ^ s) :=
    (coordVarIdeal_univ K (ι := Option (Fin 1)) ▸
      isMonomialIdeal_coordVarIdeal K Set.univ).pow s
  have hmem_iff := hI_mon.isAssociatedPrime_iff_exists_monomial_colon (T := Set.univ)
  rw [coordVarIdeal_univ K] at hmem_iff
  rw [hmem_iff]
  let α : Option (Fin 1) →₀ ℕ := Finsupp.single none (s - 1)
  refine ⟨α, colon_monomial_eq_idealOfVars (fun v ↦ ?_) ?_⟩
  · rw [X, monomial_mul_monomial, one_mul, monomial_mem_pow_idealOfVars_iff s _ one_ne_zero,
      map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega
  · rw [monomial_mem_pow_idealOfVars_iff s _ one_ne_zero, Finsupp.degree_single]
    omega

/-- At `n = 0` (`wheelGraph 0 = ⊥` on `Option (Fin 0)`), `(wheelGraph 0).coverIdeal ℚ = ⊤`, so
`idealOfVars` is not an associated prime of `ℚ[X] ⧸ (wheelGraph 0).coverIdeal ℚ ^ 3`, showing
positivity of `n` is necessary for the `s ≥ 3` theorem. -/
theorem idealOfVars_notMem_associatedPrimes_coverIdeal_wheelGraph_zero_cube :
    MvPolynomial.idealOfVars (Option (Fin 0)) ℚ ∉
      associatedPrimes (MvPolynomial (Option (Fin 0)) ℚ)
        (MvPolynomial (Option (Fin 0)) ℚ ⧸ (wheelGraph 0).coverIdeal ℚ ^ 3) := by
  have hbot : wheelGraph 0 = ⊥ := by
    ext u v
    cases u with
    | none =>
      cases v with
      | none => simp
      | some i => exact i.elim0
    | some i => exact i.elim0
  have htop : (wheelGraph 0).coverIdeal ℚ ^ 3 = ⊤ := by
    rw [hbot, coverIdeal_bot, Ideal.top_pow]
  intro hmem
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff] at hmem
  obtain ⟨hP, g, hg⟩ := hmem
  apply hP.ne_top
  rw [hg, htop, eq_top_iff]
  intro r _
  rw [Submodule.mem_colon_singleton]
  exact Submodule.mem_top

/-- At `n = 2` (`wheelGraph 3 ≃g K_4`), `idealOfVars` is not an associated prime of
`ℚ[X] ⧸ (wheelGraph 3).coverIdeal ℚ ^ 2`, whereas it is an associated prime of
`ℚ[X] ⧸ (wheelGraph 3).coverIdeal ℚ ^ 3`, demonstrating sharpness of the `3 ≤ s` threshold. -/
theorem idealOfVars_notMem_sq_and_mem_cube_coverIdeal_wheelGraph_three :
    MvPolynomial.idealOfVars (Option (Fin 3)) ℚ ∉
        associatedPrimes (MvPolynomial (Option (Fin 3)) ℚ)
          (MvPolynomial (Option (Fin 3)) ℚ ⧸ (wheelGraph 3).coverIdeal ℚ ^ 2) ∧
      MvPolynomial.idealOfVars (Option (Fin 3)) ℚ ∈
        associatedPrimes (MvPolynomial (Option (Fin 3)) ℚ)
          (MvPolynomial (Option (Fin 3)) ℚ ⧸ (wheelGraph 3).coverIdeal ℚ ^ 3) :=
  ⟨idealOfVars_notMem_associatedPrimes_coverIdeal_wheelGraph_sq ℚ (n := 2) (by decide),
    idealOfVars_mem_associatedPrimes_coverIdeal_wheelGraph_pow ℚ (n := 2) (s := 3)
      (by decide) (by decide)⟩

end Witnesses

end SimpleGraph
