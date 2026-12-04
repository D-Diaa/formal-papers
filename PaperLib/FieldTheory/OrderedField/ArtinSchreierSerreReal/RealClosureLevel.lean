/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsRealClosed.RealClosure
public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel

import TauCeti.Algebra.Order.Ring.Ordering.Map
import TauCeti.FieldTheory.RealClosure.QuadraticExtension

/-!
# Formally Real Fields, Artin's Sum-of-Squares Theorem, Real Closures, and Pfister's Level Theorem

This module develops the Artin–Schreier–Lam–Pfister theory of formally real fields, total positive
ordering cones, odd-degree and quadratic ordering extensions, real-closed fields, real closures,
and Pfister's power-of-two level (Stufe) theorem under standard Lean axioms, building directly on
the canonical carriers `IsFormallyReal`, `Subsemiring.IsPreordering`, `Subsemiring.IsOrdering`,
`IsRealClosed`, `RealClosure`, `IsRealClosure`, `Ring.stufe`, `Ring.sumSqBounded`,
`IsPythagorean`, and `TauCeti.pfisterForm`.

## Main results

* **Formally real fields and Artin–Schreier ordering existence**:
  * `PaperLib.FieldTheory.OrderedField.isFormallyReal_iff_exists_linearOrder`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_iff_exists_isOrdering`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_iff_exists_isPreordering`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_iff_negOne_notSumSq`, and
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_tfae`: equivalence of `IsFormallyReal K`
    with existence of a strict ordered-ring linear order, existence of a total positive ring
    ordering `O : Subsemiring K`, existence of a quadratic preordering `P`, `¬ IsSumSq (-1 : K)`,
    `IsSemireal K`, and `Ring.stufe K = ⊤`.
  * `PaperLib.FieldTheory.OrderedField.isFormallyReal_charZero`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_of_linearOrder`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_of_isOrdering`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_of_ringHom`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_congr`, and
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_of_intermediateField`: characteristic-zero
    and functorial inheritance lemmas for `IsFormallyReal`.
* **Zorn preordering extension, Artin's sum-of-squares theorem, and quadratic extensions**:
  * `PaperLib.FieldTheory.OrderedField.mem_preordering_iff_forall_ordering` and
    `PaperLib.FieldTheory.OrderedField.preordering_eq_iInter_orderings`.
  * `PaperLib.FieldTheory.OrderedField.artin_positiveCone_iff_sumOfSquares`,
    `PaperLib.FieldTheory.OrderedField.artin_linearOrder_nonneg_iff_sumOfSquares`,
    `PaperLib.FieldTheory.OrderedField.artin_sumSq_eq_iInter_orderings`,
    `PaperLib.FieldTheory.OrderedField.artin_positiveCone_iff_sumOfSquares_of_two_ne_zero`, and
    `PaperLib.FieldTheory.OrderedField.exists_ordering_separating_nonSumSq`: Artin's
    positive-cone characterization of sums of squares and separation.
  * `PaperLib.FieldTheory.OrderedField.ordering_quadratic_extension_exists_pair`,
    `PaperLib.FieldTheory.OrderedField.ordering_extends_to_quadraticAlgebra_iff`, and
    `PaperLib.FieldTheory.OrderedField.quadraticAlgebra_isFormallyReal_iff`: quadratic ordering
    extension criteria.
* **Odd-degree extensions preserve formal reality and orderings**:
  * `PaperLib.FieldTheory.OrderedField.ordering_exists_extension_of_odd_finrank`,
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_of_odd_finrank`, and
    `PaperLib.FieldTheory.OrderedField.isFormallyReal_iff_of_odd_finrank`.
* **Artin–Schreier characterization of real-closed fields and real closures**:
  * `PaperLib.FieldTheory.OrderedField.isPythagorean_of_isFormallyReal_of_sq_or_neg_sq`,
    `PaperLib.FieldTheory.OrderedField.isRealClosed_iff_squares_union_neg_squares_and_odd_root`,
    `PaperLib.FieldTheory.OrderedField.isRealClosed_iff_quadraticAlgebra_negOne_isAlgClosed`,
    `PaperLib.FieldTheory.OrderedField.isRealClosed_iff_exists_quadraticAlgebra_negOne_isAlgClosed`,
    `PaperLib.FieldTheory.OrderedField.isRealClosed_iff_maximal_formallyReal_algebraic`,
    `PaperLib.FieldTheory.OrderedField.isRealClosed_unique_ordering_and_pythagorean`, and
    universe-polymorphic `PaperLib.FieldTheory.OrderedField.realClosure_exists_and_unique`.
* **Pfister's Level (Stufe) Theorem, Pfister multiplicative forms, and finite-field level bounds**:
  * `PaperLib.FieldTheory.OrderedField.pfister_stufeLevel_isPowerOfTwo`,
    `PaperLib.FieldTheory.OrderedField.pfister_stufeLevel_minimal`,
    `PaperLib.FieldTheory.OrderedField.pfister_sumSq_twoPow_inv_closed`,
    `PaperLib.FieldTheory.OrderedField.pfister_sumSq_twoPow_div_closed`,
    `PaperLib.FieldTheory.OrderedField.pfisterForm_const_neg_one_eq_one`,
    `PaperLib.FieldTheory.OrderedField.mem_sumSqBounded_twoPow_iff_represents_pfisterForm`,
    `PaperLib.FieldTheory.OrderedField.pfister_stufe_eq_one_of_charTwo`,
    `PaperLib.FieldTheory.OrderedField.pfister_stufe_le_two_of_finite`, and
    `PaperLib.FieldTheory.OrderedField.pfister_stufe_eq_one_or_two_of_finite`.

## References

* [T. Y. Lam, *An introduction to real algebra*][lam_1984] (1984), Rocky Mountain Journal of
  Mathematics 14(4), 767--814, doi:10.1216/rmj-1984-14-4-767.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics 211,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*][elman-karpenko-merkurjev-2008] (2008), AMS Colloquium Publications 56,
  doi:10.1090/coll/056, ISBN 978-0-8218-4329-1, MR2427530.

## Tags

formally real field, Artin--Schreier theorem, real closure, positive cone, preordering, Pfister
level, Stufe, finite field
-/

public section

namespace PaperLib.FieldTheory.OrderedField

open Polynomial QuadraticAlgebra

universe u v

/-! ### Private Helpers on `Subsemiring.IsOrdering` -/

section PrivateHelpers

private theorem isOrdering_nonneg {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : (Subsemiring.nonneg K).IsOrdering :=
  (Subsemiring.IsPreordering.of_sumSq_le (Subsemiring.IsSpanning.nonneg K).sumSq_le
    (by simp)).isOrdering_of_isSpanning (Subsemiring.IsSpanning.nonneg K)

@[instance_reducible]
private noncomputable def linearOrderOfIsOrdering {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) : LinearOrder K :=
  LinearOrder.ofAddSubmonoid hO.isPreordering.isPointed hO.isSpanning (dec := Classical.decPred _)

private theorem isStrictOrderedRing_of_isOrdering {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) :
    @IsStrictOrderedRing K _ (linearOrderOfIsOrdering hO).toPartialOrder := by
  let _ : LinearOrder K := linearOrderOfIsOrdering hO
  have _ : IsOrderedRing K := IsOrderedRing.ofSubsemiring hO.isPreordering.isPointed
  infer_instance

private theorem linearOrderOfIsOrdering_nonneg_iff {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) {x : K} :
    (linearOrderOfIsOrdering hO).le 0 x ↔ x ∈ O := by
  change (PartialOrder.ofAddSubmonoid hO.isPreordering.isPointed).le 0 x ↔ x ∈ O
  rw [PartialOrder.ofAddSubmonoid_le_iff, sub_zero]
  rfl

private theorem notMem_isOrdering_iff {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) {x : K} :
    x ∉ O ↔ -x ∈ O ∧ x ≠ 0 := by
  constructor
  · intro hx
    rcases Subsemiring.isSpanning_def.mp hO.isSpanning x with h | h
    · exact absurd h hx
    · exact ⟨h, fun h0 ↦ hx (h0 ▸ O.zero_mem)⟩
  · rintro ⟨hnx, hx0⟩ hx
    exact hx0 (hO.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem hx hnx)

end PrivateHelpers

/-! ### 1. Formally Real Fields and Artin–Schreier Ordering Existence -/

section FormallyReal

/-- `IsFormallyReal K` holds iff `K` admits a strict ordered-ring linear order. -/
theorem isFormallyReal_iff_exists_linearOrder (K : Type u) [Field K] :
    IsFormallyReal K ↔ ∃ o : LinearOrder K, @IsStrictOrderedRing K _ o.toPartialOrder := by
  rw [Field.isFormallyReal_iff_isSemireal]
  constructor
  · intro hS
    have _ : IsSemireal K := hS
    exact IsSemireal.exists_linearOrder
  · rintro ⟨o, ho⟩
    let _ : LinearOrder K := o
    have _ : IsStrictOrderedRing K := ho
    infer_instance

/-- `IsFormallyReal K` holds iff `K` admits a total positive ring ordering. -/
theorem isFormallyReal_iff_exists_isOrdering (K : Type u) [Field K] :
    IsFormallyReal K ↔ ∃ O : Subsemiring K, O.IsOrdering := by
  rw [isFormallyReal_iff_exists_linearOrder]
  constructor
  · rintro ⟨o, ho⟩
    let _ : LinearOrder K := o
    have _ : IsStrictOrderedRing K := ho
    exact ⟨Subsemiring.nonneg K, isOrdering_nonneg⟩
  · rintro ⟨O, hO⟩
    exact ⟨linearOrderOfIsOrdering hO, isStrictOrderedRing_of_isOrdering hO⟩

/-- `IsFormallyReal K` holds iff `K` admits a quadratic ring preordering. -/
theorem isFormallyReal_iff_exists_isPreordering (K : Type u) [Field K] :
    IsFormallyReal K ↔ ∃ P : Subsemiring K, P.IsPreordering := by
  rw [isFormallyReal_iff_exists_isOrdering]
  constructor
  · rintro ⟨O, hO⟩
    exact ⟨O, hO.isPreordering⟩
  · rintro ⟨P, hP⟩
    rcases hP.exists_le_isOrdering with ⟨O, _, hO⟩
    exact ⟨O, hO⟩

/-- **Artin–Schreier Ordering Existence Theorem**: a field `K` is formally real (admits a field
ordering) if and only if `-1` is not a sum of squares in `K`. -/
theorem isFormallyReal_iff_negOne_notSumSq (K : Type u) [Field K] :
    IsFormallyReal K ↔ ¬ IsSumSq (-1 : K) := by
  rw [Field.isFormallyReal_iff_isSemireal, isSemireal_iff_not_isSumSq_neg_one]

/-- Comprehensive Artin–Schreier TFAE for formally real fields. -/
theorem isFormallyReal_tfae (K : Type u) [Field K] :
    List.TFAE
      [ IsFormallyReal K
      , ∃ o : LinearOrder K, @IsStrictOrderedRing K _ o.toPartialOrder
      , ∃ O : Subsemiring K, O.IsOrdering
      , ∃ P : Subsemiring K, P.IsPreordering
      , ¬ IsSumSq (-1 : K)
      , IsSemireal K
      , Ring.stufe K = ⊤ ] := by
  tfae_have 1 ↔ 2 := isFormallyReal_iff_exists_linearOrder K
  tfae_have 1 ↔ 3 := isFormallyReal_iff_exists_isOrdering K
  tfae_have 1 ↔ 4 := isFormallyReal_iff_exists_isPreordering K
  tfae_have 1 ↔ 5 := isFormallyReal_iff_negOne_notSumSq K
  tfae_have 1 ↔ 6 := Field.isFormallyReal_iff_isSemireal
  tfae_have 1 ↔ 7 := Field.stufe_eq_top_iff_isFormallyReal.symm
  tfae_finish

/-- Every formally real field has characteristic zero. -/
theorem isFormallyReal_charZero (K : Type u) [Field K] [IsFormallyReal K] :
    CharZero K := by
  have _ : IsSemireal K := (Field.isFormallyReal_iff_isSemireal (K := K)).mp inferInstance
  infer_instance

/-- Any field with an explicit strict ordered-ring linear order is formally real. -/
theorem isFormallyReal_of_linearOrder (K : Type u) [Field K]
    [o : LinearOrder K] [ho : IsStrictOrderedRing K] :
    IsFormallyReal K :=
  (isFormallyReal_iff_exists_linearOrder K).mpr ⟨o, ho⟩

/-- Any field with an explicit positive ring ordering is formally real. -/
theorem isFormallyReal_of_isOrdering {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) :
    IsFormallyReal K :=
  (isFormallyReal_iff_exists_isOrdering K).mpr ⟨O, hO⟩

/-- Formal reality pulls back along any ring homomorphism between fields. -/
theorem isFormallyReal_of_ringHom {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (hL : IsFormallyReal L) : IsFormallyReal K := by
  rw [isFormallyReal_iff_negOne_notSumSq] at hL ⊢
  intro hK
  have hmap : IsSumSq (f (-1 : K)) := hK.map f
  rw [map_neg, map_one] at hmap
  exact hL hmap

/-- Formal reality is invariant under ring isomorphism. -/
theorem isFormallyReal_congr {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K ≃+* L) : IsFormallyReal K ↔ IsFormallyReal L :=
  ⟨fun hK ↦ isFormallyReal_of_ringHom e.symm.toRingHom hK,
    fun hL ↦ isFormallyReal_of_ringHom e.toRingHom hL⟩

/-- Every intermediate field of a formally real extension is formally real. -/
theorem isFormallyReal_of_intermediateField {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    (hL : IsFormallyReal L) : IsFormallyReal E :=
  isFormallyReal_of_ringHom E.val.toRingHom hL

end FormallyReal

/-! ### 2. Zorn Preordering Extension, Artin's Theorem, and Quadratic Ordering Extensions -/

section ArtinPositiveCone

/-- Pointwise form of the preordering intersection theorem: `a ∈ P` iff `a ∈ O` for every total
ring ordering `O` extending `P`. -/
theorem mem_preordering_iff_forall_ordering {K : Type u} [Field K]
    {P : Subsemiring K} (hP : P.IsPreordering) (a : K) :
    a ∈ P ↔ ∀ O : Subsemiring K, P ≤ O → O.IsOrdering → a ∈ O := by
  constructor
  · intro ha O hPO _
    exact hPO ha
  · intro hall
    by_contra ha
    have hna : -(-a) ∉ P := by rwa [neg_neg]
    rcases hP.exists_le_isOrdering_mem hna with ⟨O, hPO, hO, hneg_mem⟩
    have haO : a ∈ O := hall O hPO hO
    have ha0 : a = 0 := hO.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem haO hneg_mem
    exact ha (ha0 ▸ P.zero_mem)

/-- Every quadratic preordering `P` equals the intersection of all total positive ring orderings
extending `P`. -/
theorem preordering_eq_iInter_orderings {K : Type u} [Field K]
    {P : Subsemiring K} (hP : P.IsPreordering) :
    (P : Set K) = ⋂ (O : Subsemiring K) (_ : P ≤ O) (_ : O.IsOrdering), (O : Set K) := by
  ext a
  simp only [SetLike.mem_coe, Set.mem_iInter]
  exact mem_preordering_iff_forall_ordering hP a

/-- **Artin's Positive-Cone Sum-of-Squares Theorem**: in a formally real field `K`, an element
`a ∈ K` lies in every positive ring ordering `O` of `K` if and only if `a` is a sum of squares
in `K`. -/
theorem artin_positiveCone_iff_sumOfSquares (K : Type u) [Field K] [IsFormallyReal K]
    (a : K) :
    (∀ O : Subsemiring K, O.IsOrdering → a ∈ O) ↔ IsSumSq a := by
  have _ : IsSemireal K := (Field.isFormallyReal_iff_isSemireal (K := K)).mp inferInstance
  have hP : (Subsemiring.sumSq K).IsPreordering := Subsemiring.IsPreordering.sumSq
  rw [← Subsemiring.mem_sumSq, mem_preordering_iff_forall_ordering hP a]
  exact ⟨fun h O _ hO ↦ h O hO, fun h O hO ↦ h O hO.isPreordering.sumSq_le hO⟩

/-- Linear-order formulation of Artin's theorem: in a formally real field `K`, `a` is nonnegative
in every strict ordered-ring linear order on `K` iff `a` is a sum of squares in `K`. -/
theorem artin_linearOrder_nonneg_iff_sumOfSquares (K : Type u) [Field K] [IsFormallyReal K]
    (a : K) :
    (∀ (o : LinearOrder K), @IsStrictOrderedRing K _ o.toPartialOrder → o.le 0 a) ↔
      IsSumSq a := by
  constructor
  · intro hall
    rw [← artin_positiveCone_iff_sumOfSquares K a]
    intro O hO
    exact (linearOrderOfIsOrdering_nonneg_iff hO).mp
      (hall (linearOrderOfIsOrdering hO) (isStrictOrderedRing_of_isOrdering hO))
  · intro ha o ho
    let _ : LinearOrder K := o
    have _ : IsStrictOrderedRing K := ho
    exact Subsemiring.mem_nonneg.mp (isOrdering_nonneg.isPreordering.mem_of_isSumSq ha)

/-- Set-intersection formulation of Artin's theorem: in a formally real field `K`, the
sum-of-squares subsemiring equals the intersection of all positive ring orderings of `K`. -/
theorem artin_sumSq_eq_iInter_orderings (K : Type u) [Field K] [IsFormallyReal K] :
    (Subsemiring.sumSq K : Set K) = ⋂ (O : Subsemiring K) (_ : O.IsOrdering), (O : Set K) := by
  ext a
  simp only [SetLike.mem_coe, Subsemiring.mem_sumSq, Set.mem_iInter]
  exact (artin_positiveCone_iff_sumOfSquares K a).symm

/-- Characteristic-`≠ 2` version of Artin's theorem (valid even when `K` is not formally real,
since every element is a sum of squares when `-1` is a sum of squares and `2 ≠ 0`). -/
theorem artin_positiveCone_iff_sumOfSquares_of_two_ne_zero {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (a : K) :
    (∀ O : Subsemiring K, O.IsOrdering → a ∈ O) ↔ IsSumSq a := by
  by_cases hK : IsFormallyReal K
  · exact artin_positiveCone_iff_sumOfSquares K a
  · have hneg1 : IsSumSq (-1 : K) := by
      rwa [isFormallyReal_iff_negOne_notSumSq, not_not] at hK
    have hall_sq : IsSumSq a := by
      have hid : a = ((a + 1) / 2) * ((a + 1) / 2) +
          (-1 : K) * (((a - 1) / 2) * ((a - 1) / 2)) := by
        field_simp [h2]
        ring
      rw [hid]
      exact (IsSumSq.mul_self ((a + 1) / 2)).add
        (hneg1.mul (IsSumSq.mul_self ((a - 1) / 2)))
    exact ⟨fun _ ↦ hall_sq, fun _ O hO ↦ hO.isPreordering.mem_of_isSumSq hall_sq⟩

/-- Separation corollary of Artin's theorem: if `a` is not a sum of squares in a formally real
field `K`, there exists a positive ring ordering `O` on `K` in which `a` is strictly negative
(`-a ∈ O` and `a ≠ 0`). -/
theorem exists_ordering_separating_nonSumSq (K : Type u) [Field K] [IsFormallyReal K]
    {a : K} (ha : ¬ IsSumSq a) :
    ∃ O : Subsemiring K, O.IsOrdering ∧ -a ∈ O ∧ a ≠ 0 := by
  have hnot : ¬ ∀ O : Subsemiring K, O.IsOrdering → a ∈ O := by
    rwa [artin_positiveCone_iff_sumOfSquares K a]
  push Not at hnot
  rcases hnot with ⟨O, hO, haO⟩
  exact ⟨O, hO, ((notMem_isOrdering_iff hO).mp haO).1, ((notMem_isOrdering_iff hO).mp haO).2⟩

/-- **Quadratic Ordering Extension Theorem**: let `O` be a positive ring ordering on `K`, and let
`a ∈ O` be a non-square in `K`. Then `QuadraticAlgebra K a 0` is a field, and `O` extends to two
distinct positive ring orderings `O₁ ≠ O₂` on `QuadraticAlgebra K a 0` such that `ω ∈ O₁` and
`-ω ∈ O₂` (and hence `ω ∉ O₂`). -/
theorem ordering_quadratic_extension_exists_pair {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) {a : K} (haO : a ∈ O) [Fact (¬ IsSquare a)] :
    ∃ O₁ O₂ : Subsemiring (QuadraticAlgebra K a 0),
      O₁.IsOrdering ∧ O₂.IsOrdering ∧
      O₁.comap (algebraMap K (QuadraticAlgebra K a 0)) = O ∧
      O₂.comap (algebraMap K (QuadraticAlgebra K a 0)) = O ∧
      (ω : QuadraticAlgebra K a 0) ∈ O₁ ∧
      -(ω : QuadraticAlgebra K a 0) ∈ O₂ ∧
      O₁ ≠ O₂ := by
  let _ : LinearOrder K := linearOrderOfIsOrdering hO
  have _ : IsStrictOrderedRing K := isStrictOrderedRing_of_isOrdering hO
  have ha0 : (0 : K) ≤ a := (linearOrderOfIsOrdering_nonneg_iff hO).mpr haO
  let R := RealClosure K
  have hsq_nonneg : ∀ {y : R}, (0 : R) ≤ y → IsSquare y := by
    intro y hy
    simpa [sub_zero] using (IsRealClosed.le_iff_isSquare_sub (x := (0 : R)) (y := y)).mp hy
  have hmap_nonneg : (0 : R) ≤ algebraMap K R a := by
    have hmono := RealClosure.algebraMap_strictMono (K := K)
    simpa only [map_zero] using hmono.monotone ha0
  rcases hsq_nonneg hmap_nonneg with ⟨s, hs⟩
  have hs_sq : s * s = a • (1 : R) + (0 : K) • s := by
    rw [← hs, Algebra.smul_def, mul_one, zero_smul, add_zero]
  have hns_sq : (-s) * (-s) = a • (1 : R) + (0 : K) • (-s) := by
    rw [neg_mul_neg, hs_sq, zero_smul, zero_smul]
  let φ₁ : QuadraticAlgebra K a 0 →ₐ[K] R := QuadraticAlgebra.lift ⟨s, hs_sq⟩
  let φ₂ : QuadraticAlgebra K a 0 →ₐ[K] R := QuadraticAlgebra.lift ⟨-s, hns_sq⟩
  have hφ₁ω : φ₁ ω = s := by simp [φ₁]
  have hφ₂ω : φ₂ ω = -s := by simp [φ₂]
  have hRC_ord : (Subsemiring.sumSq R).IsOrdering := IsRealClosed.isOrdering_sumSq
  have hO_comap : ∀ (φ : QuadraticAlgebra K a 0 →ₐ[K] R),
      ((Subsemiring.sumSq R).comap φ.toRingHom).comap
        (algebraMap K (QuadraticAlgebra K a 0)) = O := by
    intro φ
    ext x
    change φ (algebraMap K (QuadraticAlgebra K a 0) x) ∈ Subsemiring.sumSq R ↔ x ∈ O
    rw [φ.commutes, IsRealClosed.mem_sumSq_iff_isSquare]
    have hiff : IsSquare (algebraMap K R x) ↔ (0 : R) ≤ algebraMap K R x := by
      simpa [sub_zero] using
        (IsRealClosed.le_iff_isSquare_sub (x := (0 : R)) (y := algebraMap K R x)).symm
    rw [hiff, ← map_zero (algebraMap K R),
      (RealClosure.algebraMap_strictMono (K := K)).le_iff_le]
    exact linearOrderOfIsOrdering_nonneg_iff hO
  have hneq_of_sep : ∀ {O₁ O₂ : Subsemiring (QuadraticAlgebra K a 0)},
      O₁.IsOrdering → (ω : QuadraticAlgebra K a 0) ∈ O₁ →
      -(ω : QuadraticAlgebra K a 0) ∈ O₂ → O₁ ≠ O₂ := by
    intro O₁ O₂ hO₁ h1 h2 heq
    rw [← heq] at h2
    have hω0 : (ω : QuadraticAlgebra K a 0) = 0 :=
      hO₁.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem h1 h2
    have h0 : (0 : K) = 1 := by
      have := congrArg QuadraticAlgebra.im hω0
      simpa using this.symm
    exact zero_ne_one h0
  have hpair : ∀ {ψ₁ ψ₂ : QuadraticAlgebra K a 0 →ₐ[K] R},
      (0 : R) ≤ ψ₁ ω → (0 : R) ≤ -(ψ₂ ω) →
      ∃ O₁ O₂ : Subsemiring (QuadraticAlgebra K a 0),
        O₁.IsOrdering ∧ O₂.IsOrdering ∧
        O₁.comap (algebraMap K (QuadraticAlgebra K a 0)) = O ∧
        O₂.comap (algebraMap K (QuadraticAlgebra K a 0)) = O ∧
        (ω : QuadraticAlgebra K a 0) ∈ O₁ ∧
        -(ω : QuadraticAlgebra K a 0) ∈ O₂ ∧
        O₁ ≠ O₂ := by
    intro ψ₁ ψ₂ hpos₁ hpos₂
    have hO₁ : ((Subsemiring.sumSq R).comap ψ₁.toRingHom).IsOrdering :=
      hRC_ord.comap ψ₁.toRingHom
    have hO₂ : ((Subsemiring.sumSq R).comap ψ₂.toRingHom).IsOrdering :=
      hRC_ord.comap ψ₂.toRingHom
    have h1 : (ω : QuadraticAlgebra K a 0) ∈ (Subsemiring.sumSq R).comap ψ₁.toRingHom := by
      change ψ₁ ω ∈ Subsemiring.sumSq R
      rw [IsRealClosed.mem_sumSq_iff_isSquare]
      exact hsq_nonneg hpos₁
    have h2 : -(ω : QuadraticAlgebra K a 0) ∈ (Subsemiring.sumSq R).comap ψ₂.toRingHom := by
      change ψ₂ (-ω) ∈ Subsemiring.sumSq R
      rw [map_neg, IsRealClosed.mem_sumSq_iff_isSquare]
      exact hsq_nonneg hpos₂
    exact ⟨_, _, hO₁, hO₂, hO_comap ψ₁, hO_comap ψ₂, h1, h2, hneq_of_sep hO₁ h1 h2⟩
  rcases le_total (0 : R) s with hs_pos | hs_neg
  · exact hpair (by rwa [hφ₁ω]) (by rw [hφ₂ω, neg_neg]; exact hs_pos)
  · exact hpair (by rw [hφ₂ω]; exact neg_nonneg.mpr hs_neg)
      (by rw [hφ₁ω]; exact neg_nonneg.mpr hs_neg)

/-- A ring ordering `O` on `K` extends to `QuadraticAlgebra K a 0` (for non-square `a`) if and
only if `a ∈ O`. -/
theorem ordering_extends_to_quadraticAlgebra_iff {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) {a : K} [Fact (¬ IsSquare a)] :
    (∃ O' : Subsemiring (QuadraticAlgebra K a 0),
      O'.IsOrdering ∧ O'.comap (algebraMap K (QuadraticAlgebra K a 0)) = O) ↔ a ∈ O := by
  constructor
  · rintro ⟨O', hO', hcomap⟩
    rw [← hcomap, Subsemiring.mem_comap]
    have hsq : algebraMap K (QuadraticAlgebra K a 0) a = (ω : QuadraticAlgebra K a 0) ^ 2 := by
      rw [QuadraticAlgebra.omega_pow_two_eq_add, Algebra.smul_def, mul_one, zero_smul, add_zero]
    rw [hsq]
    exact hO'.isPreordering.pow_two_mem ω
  · intro haO
    rcases ordering_quadratic_extension_exists_pair hO haO with ⟨O₁, _, hO₁, _, hcomap, _, _, _, _⟩
    exact ⟨O₁, hO₁, hcomap⟩

/-- For a non-square `a` in a formally real field `K`, the quadratic extension
`QuadraticAlgebra K a 0` is formally real if and only if `-a` is not a sum of squares in `K`. -/
theorem quadraticAlgebra_isFormallyReal_iff (K : Type u) [Field K] [IsFormallyReal K]
    {a : K} (ha : ¬ IsSquare a) :
    let : Fact (¬ IsSquare a) := ⟨ha⟩
    IsFormallyReal (QuadraticAlgebra K a 0) ↔ ¬ IsSumSq (-a) := by
  let _ : Fact (¬ IsSquare a) := ⟨ha⟩
  constructor
  · intro hQ hneg
    rcases (isFormallyReal_iff_exists_isOrdering (QuadraticAlgebra K a 0)).mp hQ with ⟨O', hO'⟩
    let O := O'.comap (algebraMap K (QuadraticAlgebra K a 0))
    have hO : O.IsOrdering := hO'.comap (algebraMap K (QuadraticAlgebra K a 0))
    have haO : a ∈ O := (ordering_extends_to_quadraticAlgebra_iff hO).mp ⟨O', hO', rfl⟩
    have hnaO : -a ∈ O := hO.isPreordering.mem_of_isSumSq hneg
    have ha0 : a = 0 := hO.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem haO hnaO
    exact ha (ha0 ▸ IsSquare.zero)
  · intro hnot
    rcases exists_ordering_separating_nonSumSq K hnot with ⟨O, hO, hna, _⟩
    rw [neg_neg] at hna
    rcases (ordering_extends_to_quadraticAlgebra_iff hO).mpr hna with ⟨O', hO', _⟩
    exact isFormallyReal_of_isOrdering hO'

end ArtinPositiveCone

/-! ### 3. Odd-Degree Extensions Preserve Formal Reality and Orderings -/

section OddDegreeExtensions

/-- **Artin–Schreier Ordering Extension Theorem for Odd-Degree Extensions**: every positive ring
ordering `O` on `K` extends to at least one positive ring ordering `O'` on any finite extension
`L / K` of odd degree. -/
theorem ordering_exists_extension_of_odd_finrank {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    {O : Subsemiring K} (hO : O.IsOrdering) (hodd : Odd (Module.finrank K L)) :
    ∃ O' : Subsemiring L, O'.IsOrdering ∧ O'.comap (algebraMap K L) = O := by
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos hodd.pos
  let _ : LinearOrder K := linearOrderOfIsOrdering hO
  have _ : IsStrictOrderedRing K := isStrictOrderedRing_of_isOrdering hO
  rcases TauCeti.RealClosure.exists_linearOrder_of_odd_finrank (K := K) (L := L) hodd with
    ⟨oL, hoL, hmono⟩
  let _ : LinearOrder L := oL
  have _ : IsStrictOrderedRing L := hoL
  refine ⟨Subsemiring.nonneg L, isOrdering_nonneg, ?_⟩
  ext x
  simp only [Subsemiring.mem_comap, Subsemiring.mem_nonneg]
  rw [← map_zero (algebraMap K L), hmono.le_iff_le]
  exact linearOrderOfIsOrdering_nonneg_iff hO

/-- **Odd-degree extensions preserve formal reality**: if `K` is formally real and `[L : K]` is
odd, then `L` is formally real. -/
theorem isFormallyReal_of_odd_finrank (K : Type u) {L : Type v}
    [Field K] [Field L] [Algebra K L] [IsFormallyReal K]
    (hodd : Odd (Module.finrank K L)) :
    IsFormallyReal L := by
  rcases (isFormallyReal_iff_exists_isOrdering K).mp inferInstance with ⟨O, hO⟩
  rcases ordering_exists_extension_of_odd_finrank hO hodd with ⟨O', hO', _⟩
  exact isFormallyReal_of_isOrdering hO'

/-- For any odd-degree field extension `L / K`, `L` is formally real if and only if `K`
is formally real. -/
theorem isFormallyReal_iff_of_odd_finrank (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L]
    (hodd : Odd (Module.finrank K L)) :
    IsFormallyReal L ↔ IsFormallyReal K :=
  ⟨fun hL ↦ isFormallyReal_of_ringHom (algebraMap K L) hL,
    fun hK ↦ let _ := hK; isFormallyReal_of_odd_finrank K hodd⟩

end OddDegreeExtensions

/-! ### 4. Artin–Schreier Characterization of Real-Closed Fields and Real Closures -/

section RealClosedFields

/-- A formally real field in which `K² ∪ (-K²) = K` is automatically Pythagorean (every sum of
two squares is a square). -/
theorem isPythagorean_of_isFormallyReal_of_sq_or_neg_sq (K : Type u) [Field K] [IsFormallyReal K]
    (hsq : ∀ x : K, IsSquare x ∨ IsSquare (-x)) :
    IsPythagorean K := by
  rw [isPythagorean_iff]
  intro a b
  rcases hsq (a ^ 2 + b ^ 2) with h | hneg
  · exact h
  · have hsum : IsSumSq (a ^ 2 + b ^ 2) := (IsSquare.sq a).isSumSq.add (IsSquare.sq b).isSumSq
    have hnsum : IsSumSq (-(a ^ 2 + b ^ 2)) := hneg.isSumSq
    rcases (isFormallyReal_iff_exists_isOrdering K).mp inferInstance with ⟨O, hO⟩
    have hzero : a ^ 2 + b ^ 2 = 0 :=
      hO.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem
        (hO.isPreordering.mem_of_isSumSq hsum) (hO.isPreordering.mem_of_isSumSq hnsum)
    rw [hzero]
    exact IsSquare.zero

/-- **Artin–Schreier Characterization of Real-Closed Fields (Algebraic Form)**: a field `K` is
real-closed if and only if `K` is formally real, every element is a square or the negative of a
square (`K² ∪ (-K²) = K`), and every odd-degree polynomial over `K` has a root in `K`. -/
theorem isRealClosed_iff_squares_union_neg_squares_and_odd_root (K : Type u) [Field K] :
    IsRealClosed K ↔
      IsFormallyReal K ∧
      (∀ x : K, IsSquare x ∨ IsSquare (-x)) ∧
      (∀ f : K[X], Odd f.natDegree → ∃ x : K, f.IsRoot x) := by
  constructor
  · intro _
    have _ : IsSemireal K := inferInstance
    exact ⟨(Field.isFormallyReal_iff_isSemireal (K := K)).mpr inferInstance,
      IsRealClosed.isSquare_or_isSquare_neg,
      fun _ hf ↦ IsRealClosed.exists_isRoot_of_odd_natDegree hf⟩
  · rintro ⟨hK, hsq, hodd⟩
    have _ : IsSemireal K := (Field.isFormallyReal_iff_isSemireal (K := K)).mp hK
    exact
      { isSquare_or_isSquare_neg := hsq
        exists_isRoot_of_odd_natDegree := fun hf ↦ hodd _ hf }

/-- **Artin–Schreier Complexification Theorem (Fixed Non-Square `-1`)**: when `-1` is not a square
in `K`, `K` is real-closed if and only if `K(√-1) = QuadraticAlgebra K (-1) 0` is algebraically
closed. -/
theorem isRealClosed_iff_quadraticAlgebra_negOne_isAlgClosed (K : Type u) [Field K]
    (h : ¬ IsSquare (-1 : K)) :
    let : Fact (¬ IsSquare (-1 : K)) := ⟨h⟩
    IsRealClosed K ↔ IsAlgClosed (QuadraticAlgebra K (-1) 0) := by
  let _ : Fact (¬ IsSquare (-1 : K)) := ⟨h⟩
  have _ : Algebra.IsQuadraticExtension K (QuadraticAlgebra K (-1) 0) :=
    { finrank_eq_two' := QuadraticAlgebra.finrank_eq_two _ _ }
  exact TauCeti.RealClosure.isRealClosed_iff_isAlgClosed_of_isQuadraticExtension

/-- **Artin–Schreier Complexification Theorem (Unconditional Form)**: a field `K` is real-closed if
and only if `-1` is not a square in `K` and `QuadraticAlgebra K (-1) 0` is algebraically closed. -/
theorem isRealClosed_iff_exists_quadraticAlgebra_negOne_isAlgClosed (K : Type u) [Field K] :
    IsRealClosed K ↔
      ∃ h : ¬ IsSquare (-1 : K),
        let : Fact (¬ IsSquare (-1 : K)) := ⟨h⟩
        IsAlgClosed (QuadraticAlgebra K (-1) 0) := by
  constructor
  · intro hRC
    have hns : ¬ IsSquare (-1 : K) := IsRealClosed.not_isSquare_neg_one
    exact ⟨hns, (isRealClosed_iff_quadraticAlgebra_negOne_isAlgClosed K hns).mp hRC⟩
  · rintro ⟨hns, hAC⟩
    exact (isRealClosed_iff_quadraticAlgebra_negOne_isAlgClosed K hns).mpr hAC

/-- Real-closed fields are precisely the maximal formally real algebraic extensions inside their
algebraic closure. -/
theorem isRealClosed_iff_maximal_formallyReal_algebraic (K : Type u) [Field K] :
    IsRealClosed K ↔
      IsFormallyReal K ∧
      ∀ F : IntermediateField K (AlgebraicClosure K), IsFormallyReal F → F = ⊥ := by
  have h := (IsRealClosed.tfae K).out 1 2
  rw [h, ← Field.isFormallyReal_iff_isSemireal]
  constructor
  · rintro ⟨hK, hmax⟩
    exact ⟨hK, fun F hF ↦ hmax F ((Field.isFormallyReal_iff_isSemireal (K := F)).mp hF)⟩
  · rintro ⟨hK, hmax⟩
    exact ⟨hK, fun F hF ↦ hmax F ((Field.isFormallyReal_iff_isSemireal (K := F)).mpr hF)⟩

/-- Every real-closed field is formally real, Pythagorean, and admits a unique positive ring
ordering (namely `Subsemiring.sumSq K`, consisting precisely of the squares). -/
theorem isRealClosed_unique_ordering_and_pythagorean (K : Type u) [Field K] [IsRealClosed K] :
    IsFormallyReal K ∧
    IsPythagorean K ∧
    Nonempty (Unique {O : Subsemiring K // O.IsOrdering}) ∧
    (∀ x : K, x ∈ Subsemiring.sumSq K ↔ IsSquare x) :=
  ⟨(Field.isFormallyReal_iff_isSemireal (K := K)).mpr inferInstance,
    inferInstance,
    ⟨IsRealClosed.instUniqueSubtypeIsOrdering⟩,
    fun _ ↦ IsRealClosed.mem_sumSq_iff_isSquare⟩

/-- **Existence and Uniqueness of Real Closures**: every field `K : Type u` equipped with a positive
ring ordering `O` admits an algebraic real-closed extension `R : Type u` whose unique ordering
restricts to `O`, and for any strict linear order `o` on `K` compatible with `O`, any two real
closures `R' : Type v` of `(K, o)` are uniquely `K`-algebra isomorphic. -/
theorem realClosure_exists_and_unique {K : Type u} [Field K]
    {O : Subsemiring K} (hO : O.IsOrdering) :
    ∃ (R : Type u) (_ : Field R) (_ : Algebra K R) (_ : IsRealClosed R),
      Algebra.IsAlgebraic K R ∧
      (Subsemiring.sumSq R).comap (algebraMap K R) = O ∧
      ∀ (o : LinearOrder K) (ho : @IsStrictOrderedRing K _ o.toPartialOrder),
        (∀ x : K, o.le 0 x ↔ x ∈ O) →
        ∀ (R' : Type v) [Field R'] [Algebra K R'],
          @IsRealClosure K R' _ o ho _ _ →
            Nonempty (Unique (R ≃ₐ[K] R')) := by
  let o₀ : LinearOrder K := linearOrderOfIsOrdering hO
  have ho₀ : @IsStrictOrderedRing K _ o₀.toPartialOrder := isStrictOrderedRing_of_isOrdering hO
  let _ : LinearOrder K := o₀
  have _ : IsStrictOrderedRing K := ho₀
  refine ⟨RealClosure K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · ext x
    change algebraMap K (RealClosure K) x ∈ Subsemiring.sumSq (RealClosure K) ↔ x ∈ O
    rw [IsRealClosed.mem_sumSq_iff_isSquare]
    have hiff : IsSquare (algebraMap K (RealClosure K) x) ↔
        (0 : RealClosure K) ≤ algebraMap K (RealClosure K) x := by
      simpa [sub_zero] using
        (IsRealClosed.le_iff_isSquare_sub
          (x := (0 : RealClosure K)) (y := algebraMap K (RealClosure K) x)).symm
    rw [hiff, ← map_zero (algebraMap K (RealClosure K)),
      (RealClosure.algebraMap_strictMono (K := K)).le_iff_le]
    exact linearOrderOfIsOrdering_nonneg_iff hO
  · intro o ho hcompat R' _ _ hR'
    have ho_eq : o = o₀ := by
      apply LinearOrder.toPartialOrder_injective
      ext x y
      let _ : LinearOrder K := o
      have _ : IsStrictOrderedRing K := ho
      have h1 : o.le x y ↔ y - x ∈ O := by
        rw [← hcompat (y - x)]
        exact sub_nonneg.symm
      have h2 : o₀.le x y ↔ y - x ∈ O := by
        let _ : LinearOrder K := o₀
        have _ : IsStrictOrderedRing K := ho₀
        rw [← linearOrderOfIsOrdering_nonneg_iff hO (x := y - x)]
        exact sub_nonneg.symm
      exact h1.trans h2.symm
    subst ho_eq
    have _ : IsRealClosure K R' := hR'
    exact ⟨IsRealClosure.instUniqueAlgEquiv (K := K) (R₁ := RealClosure K) (R₂ := R')⟩

end RealClosedFields

/-! ### 5. Pfister's Level (Stufe) Theorem, Pfister Multiplicative Forms, and Finite Fields -/

section PfisterLevel

/-- **Pfister's Level (Stufe) Theorem**: in every non-formally-real field `K`, the minimal number
`s = Ring.stufe K` of squares summing to `-1` is a power of `2` (for a unique exponent `k : ℕ`). -/
theorem pfister_stufeLevel_isPowerOfTwo {K : Type u} [Field K]
    (hnot : ¬ IsFormallyReal K) :
    ∃! k : ℕ, Ring.stufe K = (2 ^ k : ℕ∞) := by
  have hfin : Ring.stufe K ≠ ⊤ := fun htop ↦
    hnot (Field.stufe_eq_top_iff_isFormallyReal.mp htop)
  exact Field.existsUnique_two_pow_eq_stufe hfin

/-- Minimal-representation form of Pfister's Level Theorem: in every non-formally-real field `K`,
there exists `k : ℕ` such that `Ring.stufe K = 2 ^ k`, `-1` is a sum of `2 ^ k` squares in `K`, and
`-1` cannot be written as a sum of fewer than `2 ^ k` positive-count squares in `K`. -/
theorem pfister_stufeLevel_minimal {K : Type u} [Field K]
    (hnot : ¬ IsFormallyReal K) :
    ∃ k : ℕ,
      Ring.stufe K = (2 ^ k : ℕ∞) ∧
      (-1 : K) ∈ Ring.sumSqBounded K (2 ^ k) ∧
      ∀ m : ℕ, 1 ≤ m → m < 2 ^ k → (-1 : K) ∉ Ring.sumSqBounded K m := by
  rcases (pfister_stufeLevel_isPowerOfTwo hnot).exists with ⟨k, hk⟩
  have hiff := (Ring.stufe_eq_nat_iff (R := K) (n := 2 ^ k)).mp (by simpa using hk)
  exact ⟨k, hk, hiff.2.1, hiff.2.2⟩

/-- The set of sums of `2 ^ k` squares in any field `K` is closed under multiplicative inversion. -/
theorem pfister_sumSq_twoPow_inv_closed {K : Type u} [Field K] {k : ℕ} {x : K}
    (hx : x ∈ Ring.sumSqBounded K (2 ^ k)) :
    x⁻¹ ∈ Ring.sumSqBounded K (2 ^ k) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [inv_zero]
    exact Ring.zero_mem_sumSqBounded (R := K) (2 ^ k)
  · have hmul : x * (x⁻¹) ^ 2 ∈ Ring.sumSqBounded K (2 ^ k) :=
      Ring.mul_sq_mem_sumSqBounded hx x⁻¹
    have heq : x * (x⁻¹) ^ 2 = x⁻¹ := by field_simp [hx0]
    rwa [heq] at hmul

/-- The set of sums of `2 ^ k` squares in any field `K` is closed under division. -/
theorem pfister_sumSq_twoPow_div_closed {K : Type u} [Field K] {k : ℕ} {x y : K}
    (hx : x ∈ Ring.sumSqBounded K (2 ^ k)) (hy : y ∈ Ring.sumSqBounded K (2 ^ k)) :
    x / y ∈ Ring.sumSqBounded K (2 ^ k) := by
  rw [div_eq_mul_inv]
  exact Ring.mul_mem_sumSqBounded_two_pow hx (pfister_sumSq_twoPow_inv_closed hy)

/-- The `k`-fold Pfister form `⟨⟨-1, …, -1⟩⟩` (`TauCeti.pfisterForm (fun _ : Fin k ↦ (-1 : Kˣ))`)
has every diagonal coefficient equal to `1 : Kˣ`. -/
theorem pfisterForm_const_neg_one_eq_one (K : Type u) [Field K] (k : ℕ) :
    TauCeti.pfisterForm (fun _ : Fin k ↦ (-1 : Kˣ)) = fun _ : Fin (2 ^ k) ↦ (1 : Kˣ) := by
  induction k with
  | zero =>
    exact TauCeti.pfisterForm_zero (fun _ : Fin 0 ↦ (-1 : Kˣ))
  | succ k ih =>
    have hcons := TauCeti.pfisterPresentation_cons (fun _ : Fin (k + 1) ↦ (-1 : Kˣ))
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ (-1 : Kˣ)) = fun _ : Fin k ↦ (-1 : Kˣ) := rfl
    rw [htail, ih] at hcons
    let p : TauCeti.RegularFormPresentation K := ⟨2 ^ k, fun _ : Fin (2 ^ k) ↦ (1 : Kˣ)⟩
    let q : TauCeti.RegularFormPresentation K := ⟨2, ![1, -(-1 : Kˣ)]⟩
    have htmul_one : ∀ x : Fin (p.tmul q).1, (p.tmul q).2 x = 1 := by
      intro x
      rcases finProdFinEquiv.surjective
        (Fin.cast (TauCeti.RegularFormPresentation.fst_tmul p q) x) with ⟨⟨i, j⟩, hij⟩
      have hx : x = Fin.cast (TauCeti.RegularFormPresentation.fst_tmul p q).symm
          (finProdFinEquiv (i, j)) := by
        rw [hij]
        simp
      rw [hx, TauCeti.RegularFormPresentation.tmul_apply]
      fin_cases j <;> simp [p, q]
    have hsigma : ∀ (p₁ p₂ : Sigma (fun d ↦ Fin d → Kˣ)),
        p₁ = p₂ → (∀ y : Fin p₂.1, p₂.2 y = 1) → ∀ x : Fin p₁.1, p₁.2 x = 1 := by
      rintro p₁ _ rfl hg x
      exact hg x
    funext x
    exact hsigma _ _ hcons htmul_one x

/-- Direct bridge between the canonical `k`-fold Pfister form `⟨⟨-1, …, -1⟩⟩` in `TauCeti` and
`2 ^ k`-fold sums of squares: `x ∈ Ring.sumSqBounded K (2 ^ k)` iff `x` is represented by
`QuadraticMap.weightedSumSquares K (fun i ↦ (TauCeti.pfisterForm (fun _ : Fin k ↦ -1) i : K))`. -/
theorem mem_sumSqBounded_twoPow_iff_represents_pfisterForm {K : Type u} [Field K]
    (k : ℕ) (x : K) :
    x ∈ Ring.sumSqBounded K (2 ^ k) ↔
      (QuadraticMap.weightedSumSquares K
        (fun i : Fin (2 ^ k) ↦
          (TauCeti.pfisterForm (fun _ : Fin k ↦ (-1 : Kˣ)) i : K))).Represents x := by
  rw [pfisterForm_const_neg_one_eq_one]
  simpa using
    Ring.mem_sumSqBounded_iff_represents_weightedSumSquares (R := K) (n := 2 ^ k) (x := x)

/-- Every field of characteristic `2` has level (Stufe) equal to `1` (since `-1 = 1 = 1 ^ 2`). -/
theorem pfister_stufe_eq_one_of_charTwo (K : Type u) [Field K] [CharP K 2] :
    Ring.stufe K = 1 := by
  rw [Ring.stufe_eq_one_iff_isSquare_neg_one]
  refine ⟨1, ?_⟩
  rw [mul_one, CharTwo.neg_eq]

/-- **Finite-Field Level Bound**: every finite field `K` has level `Ring.stufe K ≤ 2` (hence
`Ring.stufe K = 1` or `Ring.stufe K = 2`, by the pigeonhole principle on `{x²}` and
`{-1 - y²}`). -/
theorem pfister_stufe_le_two_of_finite (K : Type u) [Field K] [Finite K] :
    Ring.stufe K ≤ 2 := by
  classical
  have _ : Fintype K := Fintype.ofFinite K
  by_cases h2 : (2 : K) = 0
  · -- Step 1: Characteristic 2 gives `-1 = 1^2`, so `stufe K = 1 ≤ 2`.
    have hneg1 : (-1 : K) = 1 := by
      have h11 : (1 : K) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
      exact add_eq_zero_iff_neg_eq.mp h11
    have h1 : Ring.stufe K = 1 :=
      Ring.stufe_eq_one_iff_isSquare_neg_one.mpr ⟨1, by rw [mul_one, hneg1]⟩
    rw [h1]
    norm_num
  · -- Step 2: Count squares `S = {x²}` and translates `T = {-1 - y²}` in odd characteristic.
    let S : Finset K := Finset.univ.image (fun x : K ↦ x ^ 2)
    let T : Finset K := Finset.univ.image (fun y : K ↦ -1 - y ^ 2)
    have hcard_S : Fintype.card K < 2 * S.card := by
      have hfib : ∀ z ∈ S, (Finset.univ.filter (fun x : K ↦ x ^ 2 = z)).card ≤ 2 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x₀, _, rfl⟩
        have hsub :
            Finset.univ.filter (fun x : K ↦ x ^ 2 = x₀ ^ 2) ⊆ ({x₀, -x₀} : Finset K) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hfib0 : (Finset.univ.filter (fun x : K ↦ x ^ 2 = (0 : K))).card = 1 := by
        have heq : Finset.univ.filter (fun x : K ↦ x ^ 2 = (0 : K)) = {0} := by
          ext x
          simp
        rw [heq, Finset.card_singleton]
      have h0S : (0 : K) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      have hsum : Fintype.card K =
          ∑ z ∈ S, (Finset.univ.filter (fun x : K ↦ x ^ 2 = z)).card := by
        rw [← Finset.card_univ,
          ← Finset.card_eq_sum_card_image (f := fun x : K ↦ x ^ 2) Finset.univ]
      rw [hsum, ← Finset.add_sum_erase _ _ h0S, hfib0]
      have hbound : ∑ z ∈ S.erase 0, (Finset.univ.filter (fun x : K ↦ x ^ 2 = z)).card ≤
          ∑ _z ∈ S.erase 0, 2 :=
        Finset.sum_le_sum (fun z hz ↦ hfib z (Finset.mem_of_mem_erase hz))
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0S] at hbound
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      omega
    have hcard_T : T.card = S.card := by
      have hT : T = S.image (fun z : K ↦ -1 - z) := by
        ext w
        simp only [T, S, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, rfl⟩; exact ⟨y ^ 2, ⟨y, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, rfl⟩
      rw [hT, Finset.card_image_of_injective]
      intro a b hab
      exact sub_right_inj.mp hab
    -- Step 3: Pigeonhole forces `S ∩ T ≠ ∅`, giving `-1 = x^2 + y^2`.
    have hnot_disj : ¬ Disjoint S T := by
      intro hdisj
      have hle : (S ∪ T).card ≤ Fintype.card K := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, hcard_T] at hle
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨z, hzS, hzT⟩
    rcases Finset.mem_image.mp hzS with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hzT with ⟨y, _, hy⟩
    have hneg1 : (-1 : K) = x ^ 2 + y ^ 2 := by
      have : -1 - y ^ 2 = x ^ 2 := hy
      calc (-1 : K) = (-1 - y ^ 2) + y ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [this]
    have hmem : (-1 : K) ∈ Ring.sumSqBounded K 2 := by
      rw [Ring.mem_sumSqBounded_iff]
      refine ⟨![x, y], ?_⟩
      simpa [Fin.sum_univ_two] using hneg1
    exact (Ring.stufe_le_nat_iff (R := K) (m := 2) (by decide)).mpr hmem

/-- Every finite field has level `1` or `2`. -/
theorem pfister_stufe_eq_one_or_two_of_finite (K : Type u) [Field K] [Finite K] :
    Ring.stufe K = 1 ∨ Ring.stufe K = 2 := by
  have hle : Ring.stufe K ≤ 2 := pfister_stufe_le_two_of_finite K
  have hne : Ring.stufe K ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle
    exact absurd hle (by decide)
  rcases (Field.existsUnique_two_pow_eq_stufe hne).exists with ⟨k, hk⟩
  rw [hk] at hle
  have hpow : 2 ^ k ≤ 2 := by exact_mod_cast hle
  have hk_le : k ≤ 1 := by
    by_contra h
    push Not at h
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
    omega
  interval_cases k
  · left; simpa using hk
  · right; simpa using hk

end PfisterLevel

/-! ### 6. Concrete Non-Vacuity Examples -/

section Examples

-- Concrete example for `ℚ`: formally real, infinite level (`⊤`), Pythagoras number `4`,
-- not Pythagorean, and not real-closed.
example :
    IsFormallyReal ℚ ∧
    Ring.stufe ℚ = ⊤ ∧
    Ring.pythagorasNumber ℚ = 4 ∧
    ¬ IsPythagorean ℚ ∧
    ¬ IsRealClosed ℚ :=
  ⟨inferInstance,
    Ring.stufe_rat,
    Ring.pythagorasNumber_rat,
    Ring.not_isPythagorean_rat,
    IsRealClosed.rat_isSemireal_and_not_isRealClosed.2⟩

-- Concrete example for `ℝ`: formally real, real-closed, Pythagorean, infinite level (`⊤`),
-- and Pythagoras number `1`.
example :
    IsFormallyReal ℝ ∧
    IsRealClosed ℝ ∧
    IsPythagorean ℝ ∧
    Ring.stufe ℝ = ⊤ ∧
    Ring.pythagorasNumber ℝ = 1 :=
  ⟨inferInstance,
    inferInstance,
    inferInstance,
    Ring.stufe_real,
    Ring.pythagorasNumber_real⟩

-- Concrete example for `ℂ`: not formally real, level `1 = 2 ^ 0`, Pythagorean, and not
-- real-closed.
example :
    ¬ IsFormallyReal ℂ ∧
    Ring.stufe ℂ = (2 ^ 0 : ℕ∞) ∧
    IsPythagorean ℂ ∧
    ¬ IsRealClosed ℂ :=
  ⟨fun h ↦ by
      have htop := Field.stufe_eq_top_iff_isFormallyReal.mpr h
      rw [Ring.stufe_complex] at htop
      exact absurd htop (by decide),
    by simp [Ring.stufe_complex],
    inferInstance,
    IsRealClosed.complex_odd_roots_and_not_isRealClosed.2⟩

-- Concrete finite-field level examples: `s(𝔽_2) = 1 = 2^0`, `s(𝔽_3) = 2 = 2^1`,
-- `s(𝔽_5) = 1 = 2^0`, and `s(𝔽_7) = 2 = 2^1`.
example :
    Ring.stufe (ZMod 2) = (2 ^ 0 : ℕ∞) ∧
    Ring.stufe (ZMod 3) = (2 ^ 1 : ℕ∞) ∧
    Ring.stufe (ZMod 5) = (2 ^ 0 : ℕ∞) ∧
    Ring.stufe (ZMod 7) = (2 ^ 1 : ℕ∞) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (pfister_stufe_eq_one_of_charTwo (ZMod 2))
  · simp [Ring.stufe_zmod_three]
  · simp [Ring.stufe_zmod_five]
  · have hfalse : ∀ y : ZMod 7, (-1 : ZMod 7) ≠ y * y := by decide
    have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hne1 : Ring.stufe (ZMod 7) ≠ 1 := by
      intro h1
      have hsq : IsSquare (-1 : ZMod 7) := Ring.stufe_eq_one_iff_isSquare_neg_one.mp h1
      rcases hsq with ⟨x, hx⟩
      exact hfalse x hx
    rcases pfister_stufe_eq_one_or_two_of_finite (ZMod 7) with h1 | h2
    · exact absurd h1 hne1
    · simpa using h2

-- Concrete Artin-separation example in `ℚ(√2)`: `QuadraticAlgebra ℚ 2 0` admits two distinct
-- ring orderings separating `ω`, witnessing that `ω` is not a sum of squares.
example :
    ∃ (O₁ O₂ : Subsemiring (QuadraticAlgebra ℚ 2 0)),
      O₁.IsOrdering ∧ O₂.IsOrdering ∧
      O₁ ≠ O₂ ∧
      (ω : QuadraticAlgebra ℚ 2 0) ^ 2 = 2 ∧
      (ω : QuadraticAlgebra ℚ 2 0) ∈ O₁ ∧
      (ω : QuadraticAlgebra ℚ 2 0) ∉ O₂ ∧
      ¬ IsSumSq (ω : QuadraticAlgebra ℚ 2 0) := by
  have _ : Fact (¬ IsSquare (2 : ℚ)) := ⟨QuadraticForm.not_isSquare_two_rat⟩
  have hO : (Subsemiring.nonneg ℚ).IsOrdering := isOrdering_nonneg
  have h2O : (2 : ℚ) ∈ Subsemiring.nonneg ℚ := by
    rw [Subsemiring.mem_nonneg]
    norm_num
  rcases ordering_quadratic_extension_exists_pair hO h2O with
    ⟨O₁, O₂, hO₁, hO₂, _, _, hω1, hnegω2, hne⟩
  have hω_sq : (ω : QuadraticAlgebra ℚ 2 0) ^ 2 = 2 := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    ext <;> simp
  have hω_ne : (ω : QuadraticAlgebra ℚ 2 0) ≠ 0 := by
    intro h0
    have := congrArg QuadraticAlgebra.im h0
    simp at this
  have hω_not2 : (ω : QuadraticAlgebra ℚ 2 0) ∉ O₂ :=
    (notMem_isOrdering_iff hO₂).mpr ⟨hnegω2, hω_ne⟩
  have hω_notSumSq : ¬ IsSumSq (ω : QuadraticAlgebra ℚ 2 0) := fun hsum ↦
    hω_not2 (hO₂.isPreordering.mem_of_isSumSq hsum)
  exact ⟨O₁, O₂, hO₁, hO₂, hne, hω_sq, hω1, hω_not2, hω_notSumSq⟩

end Examples

end PaperLib.FieldTheory.OrderedField

end
