/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.LinearIndependent.NatSpan

import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination

/-!
# Free Additive Cones, Weight Dominance Partial Orders, and List Combination Rigidity

This module extends `TauCeti.LinearAlgebra.LinearIndependent.NatSpan` and
`TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination` with the height calculus and simple
generator recovery in free `ℕ`-cones, pointedness and the weight dominance partial order with
order-interval and convolution-fiber finiteness and nonemptiness criteria, characteristic-zero
list-combination rigidity up to multiset permutation, and scalar restriction of linear independence
from `ℤ` to `ℕ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearIndependent.NatSpanLe`: the translation-invariant weight cone dominance relation
  `NatSpanLe hv μ lam` defined by `lam - μ ∈ Submodule.span ℕ (Set.range v)`.
* `PaperLib.LinearIndependent.natSpanPartialOrder`: `PartialOrder M` induced by `NatSpanLe hv`.

## Main results

* `PaperLib.LinearIndependent.natSpanHeight_def`,
  `PaperLib.LinearIndependent.natSpanHeight_nsmul`,
  `PaperLib.LinearIndependent.natSpanHeight_pos_iff`,
  `PaperLib.LinearIndependent.natSpanHeight_ne_zero_iff`,
  `PaperLib.LinearIndependent.one_le_natSpanHeight_iff`: unfolding, `ℕ`-homogeneity, and strict
  positivity criteria for `LinearIndependent.natSpanHeight`.
* `PaperLib.LinearIndependent.repr_apply_le_natSpanHeight`,
  `PaperLib.LinearIndependent.one_le_natSpanHeight_of_repr_apply_ne_zero`,
  `PaperLib.LinearIndependent.card_support_repr_le_natSpanHeight`: coordinate and
  support-cardinality bounds against `LinearIndependent.natSpanHeight`.
* `PaperLib.LinearIndependent.natSpanHeight_eq_one_iff`,
  `PaperLib.LinearIndependent.existsUnique_eq_of_natSpanHeight_eq_one`,
  `PaperLib.LinearIndependent.natSpanHeight_eq_one_iff_existsUnique`,
  `PaperLib.LinearIndependent.bijective_generator_natSpanHeight_one`: recovery of the simple
  generators `v i` as the unique elements of height `1` in `Submodule.span ℕ (Set.range v)`.
* `PaperLib.List.sum_map_mem_span_nat`, `PaperLib.Finset.sum_mem_span_nat`,
  `PaperLib.LinearIndependent.repr_sum_map_list`,
  `PaperLib.LinearIndependent.natSpanHeight_sum_map_list`,
  `PaperLib.LinearIndependent.natSpanHeight_sum_finset`,
  `PaperLib.LinearIndependent.natSpanHeight_sum_fin`,
  `PaperLib.LinearIndependent.exists_list_sum_map_eq_of_natSpanHeight`,
  `PaperLib.LinearIndependent.finite_natSpanHeight_eq`,
  `PaperLib.LinearIndependent.finite_natSpanHeight_lt`: list-word and finite-sequence realizations
  of cone elements, exact sequence-length height formulas, and finiteness of exact-height slices
  and strict height sublevel sets for finite index types.
* `PaperLib.Submodule.mem_span_nat_range_neg_iff`,
  `PaperLib.Submodule.coe_span_nat_range_neg`,
  `PaperLib.LinearIndependent.inf_neg_natSpan_eq_bot`,
  `PaperLib.LinearIndependent.disjoint_natSpan_neg`: negation duality `C(-v) = -C(v)` and
  pointedness of `Submodule.span ℕ (Set.range v)` expressed as lattice disjointness from
  `Submodule.span ℕ (Set.range (-v))`.
* `PaperLib.LinearIndependent.natSpanLe_def`, `PaperLib.LinearIndependent.natSpanLe_iff`,
  `PaperLib.LinearIndependent.natSpanLe_refl`, `PaperLib.LinearIndependent.NatSpanLe.trans`,
  `PaperLib.LinearIndependent.NatSpanLe.antisymm`,
  `PaperLib.LinearIndependent.natSpanPartialOrder_le_def`,
  `PaperLib.LinearIndependent.natSpanLe_add_right_iff`,
  `PaperLib.LinearIndependent.natSpanLe_add_left_iff`,
  `PaperLib.LinearIndependent.natSpanLe_neg_iff`,
  `PaperLib.LinearIndependent.zero_natSpanLe_iff`, `PaperLib.LinearIndependent.natSpanLe_zero_iff`,
  `PaperLib.LinearIndependent.natSpanLe_sub_generator`,
  `PaperLib.LinearIndependent.natSpanLe_add_generator`: basic laws for `NatSpanLe` and
  `natSpanPartialOrder`.
* `PaperLib.LinearIndependent.natSpanHeight_sub_trans`,
  `PaperLib.LinearIndependent.lt_natSpanHeight_sub_of_ne`,
  `PaperLib.LinearIndependent.finite_pairs_natSpanLe`,
  `PaperLib.Submodule.nonempty_pairs_sub_mem_natSpan_iff`,
  `PaperLib.LinearIndependent.nonempty_pairs_natSpanLe_iff`,
  `PaperLib.LinearIndependent.nonempty_pairs_natSpanLe_iff_natSpanLe`,
  `PaperLib.LinearIndependent.finite_natSpanLe_interval`,
  `PaperLib.LinearIndependent.finite_natSpanLe_natSpanHeight_le`: height additivity along
  dominance chains, finiteness and exact nonemptiness criteria for translated negative-cone
  convolution fibers, unconditional finiteness of order intervals for arbitrary index types `ι`,
  and bounded-height lower-set finiteness for finite `ι`.
* `PaperLib.LinearIndependent.to_nat`, `PaperLib.LinearIndependent.sum_map_eq_zero_iff`,
  `PaperLib.LinearIndependent.sum_map_eq_nsmul_iff`,
  `PaperLib.LinearIndependent.sum_map_eq_natCast_smul_iff`,
  `PaperLib.LinearIndependent.sum_map_eq_iff`,
  `PaperLib.LinearIndependent.sum_map_eq_sum_map_iff_perm`,
  `PaperLib.LinearIndependent.inf_closure_range_neg_eq_bot`,
  `PaperLib.LinearIndependent.disjoint_closure_range_neg`,
  `PaperLib.LinearIndependent.neg_notMem_closure_range`,
  `PaperLib.LinearIndependent.nsmul_notMem_addSubmonoidClosure_range_neg`: `ℤ` → `ℕ` restriction
  of linear independence, characteristic-zero list-sum and multiset-permutation rigidity (with
  scoped `@[simp]` lemmas over `ℕ` and `ℤ`), and trivial intersection of positive and negative
  additive submonoid closures.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge University Press (1990),
  §§1.1 and 9.1.
* [N. Bourbaki, *Lie groups and Lie algebras. Chapters 4--6*][bourbaki1968], Springer-Verlag,
  Berlin (2002), Ch. VI, §1, ISBN 3-540-42650-7, MR1890629.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989], Springer-Verlag, Berlin (1998), Ch. II,
  §§1 and 7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [J. E. Humphreys, *Introduction to Lie algebras and representation theory*][humphreys1972],
  Graduate Texts in Mathematics 9, Springer-Verlag (1972), §§10.1 and 13.2, MR323842.

## Tags

linear independence, additive cone, height, weight dominance, partial order, list sum
-/

public section

namespace PaperLib

/-! ### 1. Height calculus and simple generator recovery in free additive cones -/

section SequenceNatSpan

variable {ι M : Type*} [AddCommMonoid M]

namespace List

/-- For any family `v : ι → M` in an additive commutative monoid and any list of indices
`l : List ι`, the list sum `(l.map v).sum` belongs to `Submodule.span ℕ (Set.range v)`. -/
theorem sum_map_mem_span_nat (v : ι → M) (l : List ι) :
    (l.map v).sum ∈ Submodule.span ℕ (Set.range v) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [_root_.List.map_cons, _root_.List.sum_cons]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self i)) ih

end List

namespace Finset

/-- For any family `v : ι → M` in an additive commutative monoid, any finset `s : Finset α`, and
any index assignment `w : α → ι`, the sum `∑ q ∈ s, v (w q)` belongs to
`Submodule.span ℕ (Set.range v)`. -/
theorem sum_mem_span_nat {α : Type*} (v : ι → M) (s : _root_.Finset α) (w : α → ι) :
    (∑ q ∈ s, v (w q)) ∈ Submodule.span ℕ (Set.range v) :=
  Submodule.sum_mem _ fun q _ ↦ Submodule.subset_span (Set.mem_range_self (w q))

end Finset

end SequenceNatSpan

namespace LinearIndependent

section MonoidHeight

variable {ι M : Type*} [AddCommMonoid M] {v : ι → M}

/-- Unfolding theorem expressing `LinearIndependent.natSpanHeight` as the composite of
`Finsupp.degree` with the coordinate isomorphism `hv.repr`. -/
theorem natSpanHeight_def (hv : _root_.LinearIndependent ℕ v) :
    hv.natSpanHeight = Finsupp.degree.comp hv.repr.toAddMonoidHom := by
  ext x
  exact hv.natSpanHeight_apply x

/-- Height on `Submodule.span ℕ (Set.range v)` is homogeneous under `ℕ`-scalar multiplication. -/
theorem natSpanHeight_nsmul (hv : _root_.LinearIndependent ℕ v) (m : ℕ)
    (x : Submodule.span ℕ (Set.range v)) :
    hv.natSpanHeight (m • x) = m * hv.natSpanHeight x := by
  rw [map_nsmul, smul_eq_mul]

/-- Height of an element in `Submodule.span ℕ (Set.range v)` is strictly positive if and only if
the element is nonzero. -/
theorem natSpanHeight_pos_iff (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) :
    0 < hv.natSpanHeight x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, hv.natSpanHeight_eq_zero_iff]

scoped[PaperLib] attribute [simp, grind =] PaperLib.LinearIndependent.natSpanHeight_pos_iff

/-- Height of an element in `Submodule.span ℕ (Set.range v)` is nonzero if and only if the element
is nonzero. -/
theorem natSpanHeight_ne_zero_iff (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) :
    hv.natSpanHeight x ≠ 0 ↔ x ≠ 0 :=
  not_congr (hv.natSpanHeight_eq_zero_iff x)

/-- An element of `Submodule.span ℕ (Set.range v)` has height at least `1` if and only if it is
nonzero. -/
theorem one_le_natSpanHeight_iff (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) :
    1 ≤ hv.natSpanHeight x ↔ x ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, natSpanHeight_ne_zero_iff hv]

/-- Every individual coordinate `hv.repr x i` of a cone element `x` is bounded above by its total
height `hv.natSpanHeight x`. -/
theorem repr_apply_le_natSpanHeight (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) (i : ι) :
    hv.repr x i ≤ hv.natSpanHeight x := by
  rw [hv.natSpanHeight_apply]
  exact Finsupp.le_degree i (hv.repr x)

/-- If the `i`-th coordinate `hv.repr x i` is nonzero, then `x` has height at least `1`. -/
theorem one_le_natSpanHeight_of_repr_apply_ne_zero (hv : _root_.LinearIndependent ℕ v)
    {x : Submodule.span ℕ (Set.range v)} {i : ι} (hi : hv.repr x i ≠ 0) :
    1 ≤ hv.natSpanHeight x :=
  (Nat.one_le_iff_ne_zero.mpr hi).trans (repr_apply_le_natSpanHeight hv x i)

/-- The number of distinct generators appearing with positive coefficient in `hv.repr x` never
exceeds the cone height `hv.natSpanHeight x`. -/
theorem card_support_repr_le_natSpanHeight (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) :
    (hv.repr x).support.card ≤ hv.natSpanHeight x := by
  rw [hv.natSpanHeight_apply, Finsupp.degree_apply, _root_.Finset.card_eq_sum_ones]
  refine _root_.Finset.sum_le_sum fun i hi ↦ ?_
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

/-- An element of `Submodule.span ℕ (Set.range v)` has height `1` if and only if its ambient value
equals one of the generators `v i`. This recovers the simple generators intrinsically from the
additive cone structure and its height grading. -/
theorem natSpanHeight_eq_one_iff (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) :
    hv.natSpanHeight x = 1 ↔ ∃ i : ι, (x : M) = v i := by
  have hmem : (hv.natSpanHeight x = 1) ↔
      hv.repr x ∈ Set.range (fun i : ι ↦ Finsupp.single i 1) := by
    rw [hv.natSpanHeight_apply, Finsupp.range_single_one, Set.mem_ofPred_eq]
  rw [hmem]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hx := hv.linearCombination_repr x
    rw [← hi, Finsupp.linearCombination_single, one_smul] at hx
    exact hx.symm
  · rintro ⟨i, hi⟩
    exact ⟨i, (hv.repr_eq_single i x hi).symm⟩

/-- Every height-one element of `Submodule.span ℕ (Set.range v)` arises from a unique index
`i : ι` with `(x : M) = v i`. -/
theorem existsUnique_eq_of_natSpanHeight_eq_one (hv : _root_.LinearIndependent ℕ v)
    {x : Submodule.span ℕ (Set.range v)} (hx : hv.natSpanHeight x = 1) :
    ∃! i : ι, (x : M) = v i := by
  obtain ⟨i, hi⟩ := (natSpanHeight_eq_one_iff hv x).mp hx
  exact ⟨i, hi, fun j hj ↦ hv.injective (hj.symm.trans hi)⟩

/-- Height `1` characterizes cone elements admitting a unique index representation `(x : M) = v i`.
-/
theorem natSpanHeight_eq_one_iff_existsUnique (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) :
    hv.natSpanHeight x = 1 ↔ ∃! i : ι, (x : M) = v i :=
  ⟨existsUnique_eq_of_natSpanHeight_eq_one hv,
    fun h ↦ (natSpanHeight_eq_one_iff hv x).mpr h.exists⟩

/-- Sending each index `i : ι` to `⟨v i, ...⟩` defines a bijection onto the height-one slice
`{x : Submodule.span ℕ (Set.range v) // hv.natSpanHeight x = 1}`. -/
theorem bijective_generator_natSpanHeight_one (hv : _root_.LinearIndependent ℕ v) :
    Function.Bijective
      (fun i : ι ↦
        (⟨⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩,
          hv.natSpanHeight_generator i⟩ :
          {x : Submodule.span ℕ (Set.range v) // hv.natSpanHeight x = 1})) := by
  constructor
  · intro i j hij
    have hval : v i = v j := congrArg (fun z ↦ (z.1 : M)) hij
    exact hv.injective hval
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := (natSpanHeight_eq_one_iff hv x).mp hx
    refine ⟨i, Subtype.ext (Subtype.ext hi.symm)⟩

/-- For a `ℕ`-linearly independent family `v` and a list `l : List ι`, the coordinate vector
`hv.repr` of `(l.map v).sum` is the sum of unit basis vectors along `l`. -/
theorem repr_sum_map_list (hv : _root_.LinearIndependent ℕ v) (l : _root_.List ι) :
    hv.repr ⟨(l.map v).sum, PaperLib.List.sum_map_mem_span_nat v l⟩ =
      (l.map fun i ↦ Finsupp.single i (1 : ℕ)).sum := by
  apply hv.repr_eq
  exact (_root_.List.sum_map_eq_linearCombination (R := ℕ) l v).symm

/-- The cone height of a list sum `(l.map v).sum` along a `ℕ`-linearly independent family equals
the length `l.length`. -/
theorem natSpanHeight_sum_map_list (hv : _root_.LinearIndependent ℕ v) (l : _root_.List ι) :
    hv.natSpanHeight ⟨(l.map v).sum, PaperLib.List.sum_map_mem_span_nat v l⟩ = l.length := by
  induction l with
  | nil =>
    have h0 : (⟨(([] : _root_.List ι).map v).sum,
        PaperLib.List.sum_map_mem_span_nat v []⟩ : Submodule.span ℕ (Set.range v)) = 0 := by
      ext
      simp
    rw [h0, map_zero, _root_.List.length_nil]
  | cons i l ih =>
    have hsplit : (⟨((i :: l).map v).sum,
        PaperLib.List.sum_map_mem_span_nat v (i :: l)⟩ : Submodule.span ℕ (Set.range v)) =
      ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ +
        ⟨(l.map v).sum, PaperLib.List.sum_map_mem_span_nat v l⟩ := by
      ext
      simp
    rw [hsplit, map_add, hv.natSpanHeight_generator, ih, _root_.List.length_cons, Nat.add_comm]

scoped[PaperLib] attribute [simp, grind =] PaperLib.LinearIndependent.natSpanHeight_sum_map_list

/-- The cone height of a finset-indexed sum `∑ q ∈ s, v (w q)` along a `ℕ`-linearly independent
family equals `s.card`. -/
theorem natSpanHeight_sum_finset {α : Type*} (hv : _root_.LinearIndependent ℕ v)
    (s : _root_.Finset α) (w : α → ι) :
    hv.natSpanHeight ⟨∑ q ∈ s, v (w q), PaperLib.Finset.sum_mem_span_nat v s w⟩ = s.card := by
  classical
  induction s using _root_.Finset.induction with
  | empty =>
    have h0 : (⟨∑ q ∈ (∅ : _root_.Finset α), v (w q),
        PaperLib.Finset.sum_mem_span_nat v ∅ w⟩ : Submodule.span ℕ (Set.range v)) = 0 := by
      ext
      simp
    rw [h0, map_zero, _root_.Finset.card_empty]
  | insert a s ha ih =>
    have hsplit : (⟨∑ q ∈ insert a s, v (w q),
        PaperLib.Finset.sum_mem_span_nat v (insert a s) w⟩ : Submodule.span ℕ (Set.range v)) =
      ⟨v (w a), Submodule.subset_span (Set.mem_range_self (w a))⟩ +
        ⟨∑ q ∈ s, v (w q), PaperLib.Finset.sum_mem_span_nat v s w⟩ := by
      ext
      simp [_root_.Finset.sum_insert ha]
    rw [hsplit, map_add, hv.natSpanHeight_generator, ih, _root_.Finset.card_insert_of_notMem ha,
      Nat.add_comm]

scoped[PaperLib] attribute [simp] PaperLib.LinearIndependent.natSpanHeight_sum_finset

/-- The cone height of a finite-tuple sum `∑ q : Fin r, v (w q)` along a `ℕ`-linearly independent
family equals `r`. -/
theorem natSpanHeight_sum_fin (hv : _root_.LinearIndependent ℕ v) {r : ℕ} (w : Fin r → ι) :
    hv.natSpanHeight ⟨∑ q : Fin r, v (w q),
      PaperLib.Finset.sum_mem_span_nat v _root_.Finset.univ w⟩ = r := by
  rw [natSpanHeight_sum_finset hv _root_.Finset.univ w, _root_.Finset.card_univ, Fintype.card_fin]

/-- Every element `x` of `Submodule.span ℕ (Set.range v)` can be written as `(l.map v).sum` for a
list of indices `l : List ι` whose length equals `hv.natSpanHeight x`. -/
theorem exists_list_sum_map_eq_of_natSpanHeight (hv : _root_.LinearIndependent ℕ v)
    (x : Submodule.span ℕ (Set.range v)) :
    ∃ l : _root_.List ι, (l.map v).sum = (x : M) ∧ l.length = hv.natSpanHeight x := by
  classical
  let l : _root_.List ι := (hv.repr x).toMultiset.toList
  refine ⟨l, ?_, ?_⟩
  · have hcnt : (l.map fun j ↦ Finsupp.single j (1 : ℕ)).sum = hv.repr x := by
      ext a
      rw [_root_.List.sum_map_single_one_apply, Nat.cast_id, ← Multiset.coe_count,
        Multiset.coe_toList, Finsupp.count_toMultiset]
    rw [_root_.List.sum_map_eq_linearCombination (R := ℕ) l v, hcnt, hv.linearCombination_repr]
  · rw [Multiset.length_toList, Finsupp.card_toMultiset_eq_degree, hv.natSpanHeight_apply]

/-- When `ι` is finite, each exact-height slice `{x | hv.natSpanHeight x = n}` of the free additive
cone is finite, with no finiteness assumption on the ambient monoid `M`. -/
theorem finite_natSpanHeight_eq [Finite ι] (hv : _root_.LinearIndependent ℕ v) (n : ℕ) :
    {x : Submodule.span ℕ (Set.range v) | hv.natSpanHeight x = n}.Finite :=
  (hv.finite_natSpanHeight_le n).subset fun _ hx ↦ le_of_eq hx

/-- When `ι` is finite, each strict height sublevel set `{x | hv.natSpanHeight x < n}` of the free
additive cone is finite. -/
theorem finite_natSpanHeight_lt [Finite ι] (hv : _root_.LinearIndependent ℕ v) (n : ℕ) :
    {x : Submodule.span ℕ (Set.range v) | hv.natSpanHeight x < n}.Finite :=
  (hv.finite_natSpanHeight_le n).subset fun _ (hx : hv.natSpanHeight _ < n) ↦ Nat.le_of_lt hx

end MonoidHeight

end LinearIndependent

/-! ### 2. Pointedness, weight cone dominance partial order, and order-interval finiteness -/

section NegConeDuality

variable {ι M : Type*} [AddCommGroup M]

namespace Submodule

/-- An element of an additive commutative group belongs to the `ℕ`-cone generated by `-v` if and
only if its negation belongs to the `ℕ`-cone generated by `v`. -/
theorem mem_span_nat_range_neg_iff (v : ι → M) (x : M) :
    x ∈ _root_.Submodule.span ℕ (Set.range (-v)) ↔
      -x ∈ _root_.Submodule.span ℕ (Set.range v) := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp, Finsupp.mem_span_range_iff_exists_finsupp]
  refine exists_congr fun c ↦ ?_
  simp [Finsupp.sum, neg_eq_iff_eq_neg]

open scoped Pointwise in
/-- As subsets of an additive commutative group `M`, the `ℕ`-cone generated by `-v` coincides with
the pointwise negation of the `ℕ`-cone generated by `v`. -/
theorem coe_span_nat_range_neg (v : ι → M) :
    (_root_.Submodule.span ℕ (Set.range (-v)) : Set M) =
      -(_root_.Submodule.span ℕ (Set.range v) : Set M) := by
  ext x
  exact mem_span_nat_range_neg_iff v x

end Submodule

end NegConeDuality

namespace LinearIndependent

open scoped PaperLib

section GroupConeOrder

variable {ι M : Type*} [AddCommGroup M] {v : ι → M}

/-- In an additive commutative group, the `ℕ`-cone generated by a `ℕ`-linearly independent family
`v` and the `ℕ`-cone generated by `-v` intersect trivially (`= ⊥`). -/
theorem inf_neg_natSpan_eq_bot (hv : _root_.LinearIndependent ℕ v) :
    _root_.Submodule.span ℕ (Set.range v) ⊓ _root_.Submodule.span ℕ (Set.range (-v)) = ⊥ := by
  rw [_root_.Submodule.eq_bot_iff]
  intro x hx
  rw [_root_.Submodule.mem_inf, PaperLib.Submodule.mem_span_nat_range_neg_iff] at hx
  exact hv.eq_zero_of_mem_natSpan_of_neg_mem hx.1 hx.2

/-- Lattice disjointness of the positive `ℕ`-cone `Submodule.span ℕ (Set.range v)` and the negative
`ℕ`-cone `Submodule.span ℕ (Set.range (-v))`. -/
theorem disjoint_natSpan_neg (hv : _root_.LinearIndependent ℕ v) :
    Disjoint (_root_.Submodule.span ℕ (Set.range v))
      (_root_.Submodule.span ℕ (Set.range (-v))) :=
  disjoint_iff.mpr (inf_neg_natSpan_eq_bot hv)

/-- The weight cone dominance relation associated to a `ℕ`-linearly independent family `v`:
`NatSpanLe hv μ lam` holds when `lam - μ` belongs to the positive `ℕ`-cone
`Submodule.span ℕ (Set.range v)`. -/
@[expose]
def NatSpanLe : _root_.LinearIndependent ℕ v → M → M → Prop :=
  fun _ μ lam ↦ lam - μ ∈ _root_.Submodule.span ℕ (Set.range v)

/-- Definitional unfolding of `PaperLib.LinearIndependent.NatSpanLe`. -/
theorem natSpanLe_def (hv : _root_.LinearIndependent ℕ v) (μ lam : M) :
    NatSpanLe hv μ lam = (lam - μ ∈ _root_.Submodule.span ℕ (Set.range v)) :=
  rfl

/-- Characterization of `PaperLib.LinearIndependent.NatSpanLe` by cone membership of the
difference. -/
@[simp, grind =]
theorem natSpanLe_iff (hv : _root_.LinearIndependent ℕ v) {μ lam : M} :
    NatSpanLe hv μ lam ↔ lam - μ ∈ _root_.Submodule.span ℕ (Set.range v) :=
  Iff.rfl

/-- Reflexivity of the weight cone dominance order `PaperLib.LinearIndependent.NatSpanLe`. -/
theorem natSpanLe_refl (hv : _root_.LinearIndependent ℕ v) (lam : M) :
    NatSpanLe hv lam lam := by
  rw [natSpanLe_iff, sub_self]
  exact _root_.Submodule.zero_mem _

namespace NatSpanLe

/-- Transitivity of the weight cone dominance order `PaperLib.LinearIndependent.NatSpanLe`. -/
theorem trans {hv : _root_.LinearIndependent ℕ v} {μ ν lam : M}
    (h₁ : NatSpanLe hv μ ν) (h₂ : NatSpanLe hv ν lam) :
    NatSpanLe hv μ lam := by
  rw [natSpanLe_iff] at h₁ h₂ ⊢
  have hsum : (lam - ν) + (ν - μ) = lam - μ := sub_add_sub_cancel lam ν μ
  rw [← hsum]
  exact _root_.Submodule.add_mem _ h₂ h₁

/-- Antisymmetry of the weight cone dominance order `PaperLib.LinearIndependent.NatSpanLe`,
deduced from pointedness of the free `ℕ`-cone
(`LinearIndependent.eq_of_sub_mem_natSpan_of_sub_mem`). -/
theorem antisymm {hv : _root_.LinearIndependent ℕ v} {μ lam : M}
    (h₁ : NatSpanLe hv μ lam) (h₂ : NatSpanLe hv lam μ) :
    μ = lam :=
  (hv.eq_of_sub_mem_natSpan_of_sub_mem h₁ h₂).symm

end NatSpanLe

/-- The weight cone dominance relation `PaperLib.LinearIndependent.NatSpanLe` packaged as a
`PartialOrder` on `M`. -/
@[expose, instance_reducible]
def natSpanPartialOrder (hv : _root_.LinearIndependent ℕ v) : PartialOrder M where
  le := NatSpanLe hv
  le_refl := natSpanLe_refl hv
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := h₁.antisymm h₂

/-- Unfolding lemma identifying `(natSpanPartialOrder hv).le` with `NatSpanLe hv`. -/
theorem natSpanPartialOrder_le_def (hv : _root_.LinearIndependent ℕ v) :
    (natSpanPartialOrder hv).le = NatSpanLe hv :=
  rfl

/-- Right translation invariance of `PaperLib.LinearIndependent.NatSpanLe`. -/
theorem natSpanLe_add_right_iff (hv : _root_.LinearIndependent ℕ v) (μ lam ξ : M) :
    NatSpanLe hv (μ + ξ) (lam + ξ) ↔ NatSpanLe hv μ lam := by
  rw [natSpanLe_iff, natSpanLe_iff, add_sub_add_right_eq_sub]

/-- Left translation invariance of `PaperLib.LinearIndependent.NatSpanLe`. -/
theorem natSpanLe_add_left_iff (hv : _root_.LinearIndependent ℕ v) (ξ μ lam : M) :
    NatSpanLe hv (ξ + μ) (ξ + lam) ↔ NatSpanLe hv μ lam := by
  rw [natSpanLe_iff, natSpanLe_iff, add_sub_add_left_eq_sub]

/-- Negation reverses the weight cone dominance relation `PaperLib.LinearIndependent.NatSpanLe`. -/
theorem natSpanLe_neg_iff (hv : _root_.LinearIndependent ℕ v) (μ lam : M) :
    NatSpanLe hv (-μ) (-lam) ↔ NatSpanLe hv lam μ := by
  rw [natSpanLe_iff, natSpanLe_iff, neg_sub_neg]

/-- Dominance above `0` under `NatSpanLe hv` is membership in `Submodule.span ℕ (Set.range v)`. -/
theorem zero_natSpanLe_iff (hv : _root_.LinearIndependent ℕ v) (x : M) :
    NatSpanLe hv 0 x ↔ x ∈ _root_.Submodule.span ℕ (Set.range v) := by
  rw [natSpanLe_iff, sub_zero]

/-- Dominance below `0` under `NatSpanLe hv` is membership of `-x` in
`Submodule.span ℕ (Set.range v)`. -/
theorem natSpanLe_zero_iff (hv : _root_.LinearIndependent ℕ v) (x : M) :
    NatSpanLe hv x 0 ↔ -x ∈ _root_.Submodule.span ℕ (Set.range v) := by
  rw [natSpanLe_iff, zero_sub]

/-- Subtracting any generator `v i` from `lam` produces a weight dominated by `lam`. -/
theorem natSpanLe_sub_generator (hv : _root_.LinearIndependent ℕ v) (lam : M) (i : ι) :
    NatSpanLe hv (lam - v i) lam := by
  rw [natSpanLe_iff, sub_sub_cancel]
  exact _root_.Submodule.subset_span (Set.mem_range_self i)

/-- Adding any generator `v i` to `lam` produces a weight dominating `lam`. -/
theorem natSpanLe_add_generator (hv : _root_.LinearIndependent ℕ v) (lam : M) (i : ι) :
    NatSpanLe hv lam (lam + v i) := by
  rw [natSpanLe_iff, add_sub_cancel_left]
  exact _root_.Submodule.subset_span (Set.mem_range_self i)

/-- Height is additive along any three-term dominance chain `μ ≤_v ν ≤_v lam`. -/
theorem natSpanHeight_sub_trans {hv : _root_.LinearIndependent ℕ v} {μ ν lam : M}
    (h₁ : NatSpanLe hv μ ν) (h₂ : NatSpanLe hv ν lam) :
    hv.natSpanHeight ⟨lam - μ, h₁.trans h₂⟩ =
      hv.natSpanHeight ⟨lam - ν, h₂⟩ + hv.natSpanHeight ⟨ν - μ, h₁⟩ := by
  have heq : (⟨lam - μ, h₁.trans h₂⟩ : _root_.Submodule.span ℕ (Set.range v)) =
      ⟨lam - ν, h₂⟩ + ⟨ν - μ, h₁⟩ := by
    ext
    exact (sub_add_sub_cancel lam ν μ).symm
  rw [heq, map_add]

/-- Along a dominance chain `μ ≤_v ν ≤_v lam` with `μ ≠ ν`, the remaining height from `ν` to `lam`
is strictly smaller than the total height from `μ` to `lam`. -/
theorem lt_natSpanHeight_sub_of_ne {hv : _root_.LinearIndependent ℕ v} {μ ν lam : M}
    (h₁ : NatSpanLe hv μ ν) (h₂ : NatSpanLe hv ν lam) (hne : μ ≠ ν) :
    hv.natSpanHeight ⟨lam - ν, h₂⟩ < hv.natSpanHeight ⟨lam - μ, h₁.trans h₂⟩ := by
  rw [natSpanHeight_sub_trans h₁ h₂]
  have hpos : 0 < hv.natSpanHeight ⟨ν - μ, h₁⟩ := by
    rw [natSpanHeight_pos_iff]
    intro h0
    apply hne
    have hsub : ν - μ = 0 := congrArg Subtype.val h0
    exact (sub_eq_zero.mp hsub).symm
  omega

/-- For a `ℕ`-linearly independent family `v` in an additive commutative group, the convolution
fiber `{p : M × M | NatSpanLe hv p.1 lam ∧ NatSpanLe hv p.2 μ ∧ p.1 + p.2 = ξ}` is finite, even
when `ι` is infinite. -/
theorem finite_pairs_natSpanLe (hv : _root_.LinearIndependent ℕ v) (lam μ ξ : M) :
    {p : M × M | NatSpanLe hv p.1 lam ∧ NatSpanLe hv p.2 μ ∧ p.1 + p.2 = ξ}.Finite :=
  hv.finite_pairs_sub_mem_natSpan lam μ ξ

/-- Every closed interval `{ν : M | NatSpanLe hv μ ν ∧ NatSpanLe hv ν lam}` in the weight cone
dominance partial order is finite, even when the indexing family `ι` is infinite, because
`ν ↦ (lam - ν, ν - μ)` embeds the interval into the finite cone antidiagonal of `lam - μ`. -/
theorem finite_natSpanLe_interval (hv : _root_.LinearIndependent ℕ v) (μ lam : M) :
    {ν : M | NatSpanLe hv μ ν ∧ NatSpanLe hv ν lam}.Finite := by
  by_cases hμlam : NatSpanLe hv μ lam
  · let z : _root_.Submodule.span ℕ (Set.range v) := ⟨lam - μ, hμlam⟩
    refine ((hv.finite_natSpan_antidiagonal z).image
      (fun p : _root_.Submodule.span ℕ (Set.range v) ×
        _root_.Submodule.span ℕ (Set.range v) ↦ lam - (p.1 : M))).subset ?_
    intro ν ⟨h₁, h₂⟩
    refine ⟨(⟨lam - ν, h₂⟩, ⟨ν - μ, h₁⟩), ?_, sub_sub_cancel lam ν⟩
    change (⟨lam - ν, h₂⟩ : _root_.Submodule.span ℕ (Set.range v)) + ⟨ν - μ, h₁⟩ = z
    ext
    exact sub_add_sub_cancel lam ν μ
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro ν ⟨h₁, h₂⟩
    exact (hμlam (h₁.trans h₂)).elim

/-- When `ι` is finite, the bounded-height lower set of weights `μ` dominated by `lam` under
`NatSpanLe hv` with `hv.natSpanHeight ⟨lam - μ, h⟩ ≤ n` is finite. -/
theorem finite_natSpanLe_natSpanHeight_le [Finite ι] (hv : _root_.LinearIndependent ℕ v) (lam : M)
    (n : ℕ) :
    {μ : M | ∃ h : NatSpanLe hv μ lam, hv.natSpanHeight ⟨lam - μ, h⟩ ≤ n}.Finite := by
  refine (hv.finite_sub_natSpanHeight_le lam n).subset ?_
  rintro μ ⟨h, hn⟩
  exact ⟨⟨lam - μ, h⟩, (sub_sub_cancel lam μ).symm, hn⟩

end GroupConeOrder

end LinearIndependent

section ConvolutionFiberNonempty

variable {ι M : Type*} [AddCommGroup M]

namespace Submodule

/-- For any family `v : ι → M` in an additive commutative group, the convolution fiber of pairs
`(p₁, p₂)` in the translated negative cones `lam - Submodule.span ℕ (Set.range v)` and
`μ - Submodule.span ℕ (Set.range v)` summing to `ξ` is nonempty if and only if
`lam + μ - ξ ∈ Submodule.span ℕ (Set.range v)`. Complementing
`LinearIndependent.finite_pairs_sub_mem_natSpan`, this characterizes exactly when that finite fiber
is nonempty. -/
theorem nonempty_pairs_sub_mem_natSpan_iff (v : ι → M) (lam μ ξ : M) :
    {p : M × M | lam - p.1 ∈ _root_.Submodule.span ℕ (Set.range v) ∧
      μ - p.2 ∈ _root_.Submodule.span ℕ (Set.range v) ∧ p.1 + p.2 = ξ}.Nonempty ↔
      lam + μ - ξ ∈ _root_.Submodule.span ℕ (Set.range v) := by
  constructor
  · rintro ⟨⟨x, y⟩, hx, hy, hxy⟩
    have hsum : (lam - x) + (μ - y) = lam + μ - ξ := by
      rw [← hxy]
      abel
    rw [← hsum]
    exact _root_.Submodule.add_mem _ hx hy
  · intro hz
    refine ⟨(ξ - μ, μ), ?_, ?_, sub_add_cancel ξ μ⟩
    · have hrew : lam - (ξ - μ) = lam + μ - ξ := by abel
      rwa [hrew]
    · rw [sub_self]
      exact _root_.Submodule.zero_mem _

end Submodule

end ConvolutionFiberNonempty

namespace LinearIndependent

section GroupConvolutionFiber

variable {ι M : Type*} [AddCommGroup M] {v : ι → M}

/-- Exact nonemptiness criterion for the `PaperLib.LinearIndependent.NatSpanLe` convolution fiber:
there exist `p₁` and `p₂` satisfying `NatSpanLe hv p₁ lam`, `NatSpanLe hv p₂ μ`, and
`p₁ + p₂ = ξ` if and only if `lam + μ - ξ ∈ Submodule.span ℕ (Set.range v)`. -/
theorem nonempty_pairs_natSpanLe_iff (hv : _root_.LinearIndependent ℕ v) (lam μ ξ : M) :
    {p : M × M | NatSpanLe hv p.1 lam ∧ NatSpanLe hv p.2 μ ∧ p.1 + p.2 = ξ}.Nonempty ↔
      lam + μ - ξ ∈ _root_.Submodule.span ℕ (Set.range v) := by
  simp only [natSpanLe_iff]
  exact PaperLib.Submodule.nonempty_pairs_sub_mem_natSpan_iff v lam μ ξ

/-- Dominance-order reformulation of `PaperLib.LinearIndependent.nonempty_pairs_natSpanLe_iff`:
the convolution fiber at `(lam, μ, ξ)` is nonempty if and only if `NatSpanLe hv ξ (lam + μ)`. -/
theorem nonempty_pairs_natSpanLe_iff_natSpanLe (hv : _root_.LinearIndependent ℕ v)
    (lam μ ξ : M) :
    {p : M × M | NatSpanLe hv p.1 lam ∧ NatSpanLe hv p.2 μ ∧ p.1 + p.2 = ξ}.Nonempty ↔
      NatSpanLe hv ξ (lam + μ) := by
  rw [nonempty_pairs_natSpanLe_iff hv, natSpanLe_iff]

end GroupConvolutionFiber

/-! ### 3. Nonnegative list combinations, permutation rigidity, and `ℤ` → `ℕ` independence -/

section IntToNat

variable {ι M : Type*} [AddCommGroup M] {v : ι → M}

/-- Scalar restriction of linear independence from `ℤ` to `ℕ`: every `ℤ`-linearly independent
family in an additive commutative group is `ℕ`-linearly independent, making all `natSpanHeight` and
`NatSpanLe` cone results directly applicable to `ℤ`-independent families. -/
theorem to_nat (hv : _root_.LinearIndependent ℤ v) : _root_.LinearIndependent ℕ v :=
  hv.restrict_scalars' ℕ

end IntToNat

section CharZeroList

variable {ι R M : Type*} [Semiring R] [CharZero R] [AddCommMonoid M] [Module R M] {v : ι → M}

/-- Along a family linearly independent over a characteristic-zero semiring `R`, the sum
`(l.map v).sum` vanishes if and only if `l = []`. Note: `R` does not appear in `(l.map v).sum = 0`,
so scoped `@[simp]` is placed on the concrete `ℕ` and `ℤ` specializations below to satisfy
`simpNF`. -/
theorem sum_map_eq_zero_iff (hv : _root_.LinearIndependent R v) {l : _root_.List ι} :
    (l.map v).sum = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons i l' =>
    refine ⟨fun hl ↦ ?_, fun h ↦ by simp [h]⟩
    exact hv.eq_replicate_of_sum_map_eq_nsmul (m := 0) (i := i) (by simpa using hl)

/-- Along a family linearly independent over a characteristic-zero semiring `R`, the list sum
`(l.map v).sum` equals `m • v i` if and only if `l = List.replicate m i`, upgrading
`LinearIndependent.eq_replicate_of_sum_map_eq_nsmul` to an exact equivalence. -/
theorem sum_map_eq_nsmul_iff (hv : _root_.LinearIndependent R v) {l : _root_.List ι} {m : ℕ}
    {i : ι} :
    (l.map v).sum = m • v i ↔ l = _root_.List.replicate m i := by
  refine ⟨hv.eq_replicate_of_sum_map_eq_nsmul, ?_⟩
  rintro rfl
  simp

/-- Along a family linearly independent over a characteristic-zero semiring `R`, the list sum
`(l.map v).sum` equals `(m : R) • v i` if and only if `l = List.replicate m i`. -/
theorem sum_map_eq_natCast_smul_iff (hv : _root_.LinearIndependent R v) {l : _root_.List ι}
    {m : ℕ} {i : ι} :
    (l.map v).sum = (m : R) • v i ↔ l = _root_.List.replicate m i := by
  rw [Nat.cast_smul_eq_nsmul, sum_map_eq_nsmul_iff hv]

/-- Along a family linearly independent over a characteristic-zero semiring `R`, the list sum
`(l.map v).sum` equals a single generator `v i` if and only if `l = [i]`. -/
theorem sum_map_eq_iff (hv : _root_.LinearIndependent R v) {l : _root_.List ι} {i : ι} :
    (l.map v).sum = v i ↔ l = [i] := by
  simpa using sum_map_eq_nsmul_iff hv (l := l) (m := 1) (i := i)

/-- Multiset-permutation rigidity of list sums along a family linearly independent over any
characteristic-zero semiring `R`: two lists of indices have equal vector sums `(l₁.map v).sum =
(l₂.map v).sum` if and only if `l₁` is a permutation of `l₂`. -/
theorem sum_map_eq_sum_map_iff_perm (hv : _root_.LinearIndependent R v) {l₁ l₂ : _root_.List ι} :
    (l₁.map v).sum = (l₂.map v).sum ↔ l₁.Perm l₂ := by
  refine ⟨fun hsum ↦ ?_, fun hp ↦ (hp.map v).sum_eq⟩
  classical
  have hlin :
      Finsupp.linearCombination R v (l₁.map fun j ↦ Finsupp.single j (1 : R)).sum =
        Finsupp.linearCombination R v (l₂.map fun j ↦ Finsupp.single j (1 : R)).sum := by
    rw [← _root_.List.sum_map_eq_linearCombination, ← _root_.List.sum_map_eq_linearCombination,
      hsum]
  have hcnt := hv.finsuppLinearCombination_injective hlin
  rw [_root_.List.perm_iff_count]
  intro a
  have ha :
      (l₁.map fun j ↦ Finsupp.single j (1 : R)).sum a =
        (l₂.map fun j ↦ Finsupp.single j (1 : R)).sum a :=
    congrArg (fun f : ι →₀ R ↦ f a) hcnt
  rw [_root_.List.sum_map_single_one_apply, _root_.List.sum_map_single_one_apply, Nat.cast_inj]
    at ha
  exact ha

end CharZeroList

section NatAndIntListSimp

variable {ι : Type*}

/-- Over `ℕ`, a list sum along an independent family vanishes if and only if the list is empty. -/
theorem sum_map_eq_zero_iff_of_nat {M : Type*} [AddCommMonoid M] {v : ι → M}
    (hv : _root_.LinearIndependent ℕ v) {l : _root_.List ι} :
    (l.map v).sum = 0 ↔ l = [] :=
  sum_map_eq_zero_iff hv

scoped[PaperLib] attribute [simp] PaperLib.LinearIndependent.sum_map_eq_zero_iff_of_nat

/-- Over `ℕ`, a list sum along an independent family equals `m • v i` if and only if the list is
`List.replicate m i`. -/
theorem sum_map_eq_nsmul_iff_of_nat {M : Type*} [AddCommMonoid M] {v : ι → M}
    (hv : _root_.LinearIndependent ℕ v) {l : _root_.List ι} {m : ℕ} {i : ι} :
    (l.map v).sum = m • v i ↔ l = _root_.List.replicate m i :=
  sum_map_eq_nsmul_iff hv

scoped[PaperLib] attribute [simp] PaperLib.LinearIndependent.sum_map_eq_nsmul_iff_of_nat

/-- Over `ℕ`, a list sum along an independent family equals `v i` if and only if the list is
`[i]`. -/
theorem sum_map_eq_iff_of_nat {M : Type*} [AddCommMonoid M] {v : ι → M}
    (hv : _root_.LinearIndependent ℕ v) {l : _root_.List ι} {i : ι} :
    (l.map v).sum = v i ↔ l = [i] :=
  sum_map_eq_iff hv

scoped[PaperLib] attribute [simp] PaperLib.LinearIndependent.sum_map_eq_iff_of_nat

/-- Over `ℤ`, a list sum along an independent family vanishes if and only if the list is empty. -/
theorem sum_map_eq_zero_iff_of_int {M : Type*} [AddCommGroup M] {v : ι → M}
    (hv : _root_.LinearIndependent ℤ v) {l : _root_.List ι} :
    (l.map v).sum = 0 ↔ l = [] :=
  sum_map_eq_zero_iff hv

scoped[PaperLib] attribute [simp] PaperLib.LinearIndependent.sum_map_eq_zero_iff_of_int

/-- Over `ℤ`, a list sum along an independent family equals `m • v i` if and only if the list is
`List.replicate m i`. -/
theorem sum_map_eq_nsmul_iff_of_int {M : Type*} [AddCommGroup M] {v : ι → M}
    (hv : _root_.LinearIndependent ℤ v) {l : _root_.List ι} {m : ℕ} {i : ι} :
    (l.map v).sum = m • v i ↔ l = _root_.List.replicate m i :=
  sum_map_eq_nsmul_iff hv

scoped[PaperLib] attribute [simp] PaperLib.LinearIndependent.sum_map_eq_nsmul_iff_of_int

/-- Over `ℤ`, a list sum along an independent family equals `v i` if and only if the list is
`[i]`. -/
theorem sum_map_eq_iff_of_int {M : Type*} [AddCommGroup M] {v : ι → M}
    (hv : _root_.LinearIndependent ℤ v) {l : _root_.List ι} {i : ι} :
    (l.map v).sum = v i ↔ l = [i] :=
  sum_map_eq_iff hv

scoped[PaperLib] attribute [simp] PaperLib.LinearIndependent.sum_map_eq_iff_of_int

end NatAndIntListSimp

section IntClosureSeparation

variable {ι M : Type*} [AddCommGroup M] {v : ι → M}

/-- For a family linearly independent over `ℤ`, the additive submonoid closures of `Set.range v`
and `Set.range (-v)` are lattice-disjoint (intersecting only at `0`). -/
theorem disjoint_closure_range_neg (hv : _root_.LinearIndependent ℤ v) :
    Disjoint (AddSubmonoid.closure (Set.range v)) (AddSubmonoid.closure (Set.range (-v))) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  rcases hx with ⟨hx₁, hx₂⟩
  have hspan : _root_.Submodule.span ℕ (Set.range v) ⊓
      _root_.Submodule.span ℕ (Set.range (-v)) = ⊥ :=
    inf_neg_natSpan_eq_bot (to_nat hv)
  have hmem₁ : x ∈ _root_.Submodule.span ℕ (Set.range v) := by
    rwa [← _root_.Submodule.mem_toAddSubmonoid, _root_.Submodule.span_nat_eq_addSubmonoidClosure]
  have hmem₂ : x ∈ _root_.Submodule.span ℕ (Set.range (-v)) := by
    rwa [← _root_.Submodule.mem_toAddSubmonoid, _root_.Submodule.span_nat_eq_addSubmonoidClosure]
  have hbot : x ∈ (⊥ : _root_.Submodule ℕ M) := by
    rw [← hspan]
    exact _root_.Submodule.mem_inf.mpr ⟨hmem₁, hmem₂⟩
  exact (_root_.Submodule.mem_bot ℕ).mp hbot

/-- For a family linearly independent over `ℤ`, the additive submonoid closures of `Set.range v`
and `Set.range (-v)` intersect trivially (`= ⊥`). -/
theorem inf_closure_range_neg_eq_bot (hv : _root_.LinearIndependent ℤ v) :
    AddSubmonoid.closure (Set.range v) ⊓ AddSubmonoid.closure (Set.range (-v)) = ⊥ :=
  disjoint_iff.mp (disjoint_closure_range_neg hv)

/-- For a family linearly independent over `ℤ`, no negated member `-v i` belongs to the additive
submonoid generated by `Set.range v`. -/
theorem neg_notMem_closure_range (hv : _root_.LinearIndependent ℤ v) (i : ι) :
    -v i ∉ AddSubmonoid.closure (Set.range v) := by
  intro hmem
  have hneg : -v i ∈ AddSubmonoid.closure (Set.range (-v)) :=
    AddSubmonoid.subset_closure ⟨i, rfl⟩
  have h0 : -v i = 0 :=
    disjoint_iff_inf_le.mp (disjoint_closure_range_neg hv) ⟨hmem, hneg⟩
  exact hv.ne_zero i (neg_eq_zero.mp h0)

/-- Strengthening `LinearIndependent.nsmul_notMem_closure_range_neg` from `AddSubsemigroup.closure`
to `AddSubmonoid.closure`: for `hv : LinearIndependent ℤ v` and `m ≠ 0`, `m • v i` does not belong
to `AddSubmonoid.closure (Set.range (-v))`. -/
theorem nsmul_notMem_addSubmonoidClosure_range_neg (hv : _root_.LinearIndependent ℤ v) (i : ι)
    {m : ℕ} (hm : m ≠ 0) :
    m • v i ∉ AddSubmonoid.closure (Set.range (-v)) := by
  intro hmem
  have hpos : m • v i ∈ AddSubmonoid.closure (Set.range v) :=
    nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) m
  have h0 : m • v i = 0 :=
    disjoint_iff_inf_le.mp (disjoint_closure_range_neg hv) ⟨hpos, hmem⟩
  have h0z : (m : ℤ) • v i = 0 := by simpa [natCast_zsmul] using h0
  have hm0 : (m : ℤ) = 0 := hv.smul_left_injective i (h0z.trans (zero_smul ℤ (v i)).symm)
  exact hm (Nat.cast_eq_zero.mp hm0)

end IntClosureSeparation

/-! ### 4. Concrete `[Nontrivial]` non-vacuity and sharpness examples -/

section ConcreteWitnesses

private def stdBasisFinTwoInt : Fin 2 → Fin 2 → ℤ :=
  fun i ↦ Pi.single i 1

private lemma stdBasisFinTwoInt_apply (i j : Fin 2) :
    stdBasisFinTwoInt i j = if j = i then 1 else 0 := by
  simp [stdBasisFinTwoInt, Pi.single_apply]

private lemma linearIndependent_int_stdBasisFinTwoInt :
    _root_.LinearIndependent ℤ stdBasisFinTwoInt :=
  Pi.linearIndependent_single_one (Fin 2) ℤ

private lemma linearIndependent_nat_stdBasisFinTwoInt :
    _root_.LinearIndependent ℕ stdBasisFinTwoInt :=
  to_nat linearIndependent_int_stdBasisFinTwoInt

private lemma mem_natSpan_stdBasisFinTwoInt_iff (x : Fin 2 → ℤ) :
    x ∈ _root_.Submodule.span ℕ (Set.range stdBasisFinTwoInt) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · intro hx
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, rfl⟩
    have hsum := Finsupp.sum_fintype c (fun i a ↦ a • stdBasisFinTwoInt i)
      (fun _ ↦ zero_smul ℕ _)
    rw [hsum, Fin.sum_univ_two]
    constructor <;> simp [stdBasisFinTwoInt_apply]
  · rintro ⟨hx0, hx1⟩
    have hdecomp :
        x = (x 0).toNat • stdBasisFinTwoInt 0 + (x 1).toNat • stdBasisFinTwoInt 1 := by
      ext j
      fin_cases j
      · simp [stdBasisFinTwoInt_apply, Int.toNat_of_nonneg hx0]
      · simp [stdBasisFinTwoInt_apply, Int.toNat_of_nonneg hx1]
    rw [hdecomp]
    exact _root_.Submodule.add_mem _
      (_root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (Set.mem_range_self 0)))
      (_root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (Set.mem_range_self 1)))

-- Positive non-vacuity and negative non-totality checks for `NatSpanLe` on `Fin 2 → ℤ`.
example :
    Nontrivial (Fin 2 → ℤ) ∧
      (∃ μ lam : Fin 2 → ℤ,
        μ ≠ lam ∧ NatSpanLe linearIndependent_nat_stdBasisFinTwoInt μ lam) ∧
      (∃ μ lam : Fin 2 → ℤ,
        ¬ NatSpanLe linearIndependent_nat_stdBasisFinTwoInt μ lam ∧
          ¬ NatSpanLe linearIndependent_nat_stdBasisFinTwoInt lam μ) := by
  refine ⟨inferInstance, ⟨0, ![2, 3], ?_, ?_⟩,
    ⟨stdBasisFinTwoInt 0, stdBasisFinTwoInt 1, ?_, ?_⟩⟩
  · intro h0
    have h2 : (0 : Fin 2 → ℤ) 0 = (![(2 : ℤ), 3] : Fin 2 → ℤ) 0 := congrFun h0 0
    simp at h2
  · rw [zero_natSpanLe_iff linearIndependent_nat_stdBasisFinTwoInt,
      mem_natSpan_stdBasisFinTwoInt_iff]
    simp
  · rw [natSpanLe_iff, mem_natSpan_stdBasisFinTwoInt_iff]
    simp [stdBasisFinTwoInt_apply]
  · rw [natSpanLe_iff, mem_natSpan_stdBasisFinTwoInt_iff]
    simp [stdBasisFinTwoInt_apply]

-- List-permutation rigidity and cone height on `Fin 2 → ℤ`.
example :
    ([0, 1, 0] : _root_.List (Fin 2)) ≠ [1, 0, 0] ∧
      (([0, 1, 0] : _root_.List (Fin 2)).map stdBasisFinTwoInt).sum =
        (([1, 0, 0] : _root_.List (Fin 2)).map stdBasisFinTwoInt).sum ∧
      linearIndependent_nat_stdBasisFinTwoInt.natSpanHeight
        ⟨(([0, 1, 0] : _root_.List (Fin 2)).map stdBasisFinTwoInt).sum,
          PaperLib.List.sum_map_mem_span_nat stdBasisFinTwoInt [0, 1, 0]⟩ = 3 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [sum_map_eq_sum_map_iff_perm linearIndependent_int_stdBasisFinTwoInt]
    decide
  · rw [natSpanHeight_sum_map_list linearIndependent_nat_stdBasisFinTwoInt]
    rfl

-- Negative sharpness check on `ℤ`: opposite pairs fail `ℕ`-linear independence and pointedness.
example :
    Nontrivial ℤ ∧
      ¬ _root_.LinearIndependent ℕ (![(1 : ℤ), -1] : Fin 2 → ℤ) ∧
      ((([0, 1] : _root_.List (Fin 2)).map (![(1 : ℤ), -1] : Fin 2 → ℤ)).sum = 0) ∧
      _root_.Submodule.span ℕ (Set.range (![(1 : ℤ), -1] : Fin 2 → ℤ)) = ⊤ := by
  refine ⟨inferInstance, ?_, by simp, ?_⟩
  · rw [Fintype.not_linearIndependent_iffₛ]
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, ?_, 0, one_ne_zero⟩
    simp [Fin.sum_univ_two]
  · rw [_root_.Submodule.eq_top_iff']
    intro z
    by_cases hz : 0 ≤ z
    · have h1 : (1 : ℤ) ∈ _root_.Submodule.span ℕ (Set.range (![(1 : ℤ), -1] : Fin 2 → ℤ)) :=
        _root_.Submodule.subset_span ⟨0, rfl⟩
      have heq : z.toNat • (1 : ℤ) = z := by
        rw [nsmul_one, Int.toNat_of_nonneg hz]
      rw [← heq]
      exact _root_.Submodule.smul_mem _ z.toNat h1
    · have hneg1 : (-1 : ℤ) ∈
          _root_.Submodule.span ℕ (Set.range (![(1 : ℤ), -1] : Fin 2 → ℤ)) :=
        _root_.Submodule.subset_span ⟨1, rfl⟩
      have hnz : 0 ≤ -z := by omega
      have heq : (-z).toNat • (-1 : ℤ) = z := by
        rw [nsmul_eq_mul, Int.toNat_of_nonneg hnz]
        ring
      rw [← heq]
      exact _root_.Submodule.smul_mem _ (-z).toNat hneg1

-- Negative sharpness check on `Fin 2 → ℤ`: opposite pairs fail both `ℕ`- and `ℤ`-independence.
example :
    Nontrivial (Fin 2 → ℤ) ∧
      ¬ _root_.LinearIndependent ℕ
        (fun i : Fin 2 ↦ if i = 0 then stdBasisFinTwoInt 0 else -stdBasisFinTwoInt 0) ∧
      ¬ _root_.LinearIndependent ℤ
        (fun i : Fin 2 ↦ if i = 0 then stdBasisFinTwoInt 0 else -stdBasisFinTwoInt 0) := by
  have hnot_nat :
      ¬ _root_.LinearIndependent ℕ
        (fun i : Fin 2 ↦ if i = 0 then stdBasisFinTwoInt 0 else -stdBasisFinTwoInt 0) := by
    rw [Fintype.not_linearIndependent_iffₛ]
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, ?_, 0, one_ne_zero⟩
    simp [Fin.sum_univ_two]
  exact ⟨inferInstance, hnot_nat, fun hz ↦ hnot_nat (to_nat hz)⟩

end ConcreteWitnesses

end LinearIndependent

end PaperLib
