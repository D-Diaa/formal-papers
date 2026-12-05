/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Gorenstein.Linkage
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Shift
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.Ideal.Colon
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Regular
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Homology.Curved.Duplex
import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import TauCeti.CommutativeAlgebra.MatrixFactorization.Biproduct
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Matrix Factorizations, Knörrer Splitting, and Peskine–Szpiro Linkage Duality

This module bridges finite-projective matrix factorizations (`TauCeti.MatrixFactorization`),
Peskine–Szpiro algebraic linkage (`Ideal.IsLinkedMod`), complete-intersection regular sequences
(`RingTheory.Sequence.IsWeaklyRegular`), and Cohen–Macaulay hypersurface quotients
(`TauCeti.Ring.IsCohenMacaulay`).

## Main declarations

- **Rank-one linkage**: `isLinkedMod_mul_le`, `selfLinked_sq_le`,
  `rankOneFactorization_linkedIdeals`, `rankOneFactorization_colon_left`,
  `rankOneFactorization_colon_right`, and `rankOneFactorization_parityShift_linkage`.
- **Regular-sequence linkage**: `isLinkedMod_iff_map_mk_of_le`,
  `isLinkedMod_symm_of_regularSequence`, `isLinkedMod_inf_symm_of_regularSequence`, and
  `isLinkedMod_quadric_section_of_regularSequence`.
- **Knörrer splitting**: `knorrerEvenSplit`, `knorrerEvenSplitFunctor`,
  `knorrerEvenSplitParityShiftIso`, `knorrerEvenSplitBiproductIso`, and
  `knorrerEvenSplit_biproduct_compat`.
- **Adjugate & `2 × 2` quadric factorizations**: `adjugateMatrixFactorization`,
  `twoByTwoQuadricFactorization`, `twoByTwoQuadricFactorization_det`,
  `knorrerEvenSplitRankOneIsoTwoByTwoQuadric`, `twoByTwoQuadricEvenForm`,
  `twoByTwoQuadricOddForm`, and exact ideal presentations
  `twoByTwoQuadricFactorization_exact_{even,odd}Form_of_regularSequence`.
- **Witnesses**: `quadricThreefold_factorization_linked_witness`,
  `nodalPowerSeries_isCohenMacaulay_and_linked`, `zmod4_selfLinked_and_sq_bot`, and
  `int_not_isLinkedMod_span_four_span_two_span_four`.
-/

public section

universe u

namespace RingTheory.MatrixFactorizationInterop

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

/-! ### Section 1: Rank-one matrix factorizations and linked ideals -/

section RankOneLinkage

/-- If `J` and `K` are algebraically linked modulo `G`, then `J * K ≤ G`. -/
theorem isLinkedMod_mul_le {S : Type*} [CommSemiring S] {G J K : Ideal S}
    (h : G.IsLinkedMod J K) : J * K ≤ G := by
  rw [h.eq_colon_left]; exact Ideal.mul_colon_set_le G J

/-- Modulo `G`, linked ideals `J` and `K` mutually annihilate each other. -/
theorem isLinkedMod_map_mul_eq_bot {S : Type*} [CommRing S] {G J K : Ideal S}
    (h : G.IsLinkedMod J K) :
    Ideal.map (Ideal.Quotient.mk G) J * Ideal.map (Ideal.Quotient.mk G) K = ⊥ := by
  rw [← Ideal.map_mul, eq_bot_iff]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
  exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (isLinkedMod_mul_le h hy))

/-- If `J` is self-linked modulo `G`, then `J ^ 2 ≤ G`. -/
theorem selfLinked_sq_le {S : Type*} [CommSemiring S] {G J : Ideal S}
    (h : G.IsLinkedMod J J) : J ^ 2 ≤ G := by
  rw [sq]; exact isLinkedMod_mul_le h

/-- If `J` is self-linked modulo `G`, then the image of `J` in `S ⧸ G` has square zero. -/
theorem selfLinked_map_sq_eq_bot {S : Type*} [CommRing S] {G J : Ideal S}
    (h : G.IsLinkedMod J J) :
    (Ideal.map (Ideal.Quotient.mk G) J) ^ 2 = ⊥ := by
  rw [sq]; exact isLinkedMod_map_mul_eq_bot h

/-- A scalar factorization `a * b = w` yields `(a) * (b) = (w)`. -/
@[simp]
theorem rankOneFactorization_mul_eq_span {S : Type*} [CommSemiring S] {a b w : S}
    (h : a * b = w) :
    Ideal.span ({a} : Set S) * Ideal.span ({b} : Set S) = Ideal.span ({w} : Set S) := by
  rw [Ideal.span_singleton_mul_span_singleton, h]

private theorem mem_nonZeroDivisors_left_of_mul {S : Type*} [CommRing S] {a b w : S}
    (h : a * b = w) (hw : w ∈ nonZeroDivisors S) : a ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff_right] at hw ⊢
  exact fun z hz ↦ hw z (by rw [← h, ← mul_assoc, hz, zero_mul])

/-- For a factorization `a * b = w` of a non-zero-divisor `w`, `(w) : (a) = (b)`. -/
theorem rankOneFactorization_colon_left {S : Type*} [CommRing S] {a b w : S}
    (h : a * b = w) (hw : w ∈ nonZeroDivisors S) :
    (Ideal.span ({w} : Set S)).colon (Ideal.span ({a} : Set S)) = Ideal.span ({b} : Set S) := by
  have ha := mem_nonZeroDivisors_left_of_mul h hw
  ext x; rw [Ideal.mem_colon_set_iff]
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hx a (Ideal.subset_span rfl))
    rw [Ideal.mem_span_singleton]
    refine ⟨r, sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp ha) (x - b * r) ?_)⟩
    calc (x - b * r) * a = x * a - (a * b) * r := by ring
      _ = w * r - w * r := by rw [hr, h]
      _ = 0 := sub_self _
  · intro hx y hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact Ideal.mem_span_singleton.mpr ⟨r * s, by rw [← h]; ring⟩

/-- For a factorization `a * b = w` of a non-zero-divisor `w`, `(w) : (b) = (a)`. -/
theorem rankOneFactorization_colon_right {S : Type*} [CommRing S] {a b w : S}
    (h : a * b = w) (hw : w ∈ nonZeroDivisors S) :
    (Ideal.span ({w} : Set S)).colon (Ideal.span ({b} : Set S)) = Ideal.span ({a} : Set S) :=
  rankOneFactorization_colon_left (by rw [mul_comm, h]) hw

/-- A rank-one factorization `a * b = w` of a non-zero-divisor `w` links `(a)` and `(b)`
modulo `(w)`. -/
theorem rankOneFactorization_linkedIdeals {S : Type*} [CommRing S] {a b w : S}
    (h : a * b = w) (hw : w ∈ nonZeroDivisors S) :
    (Ideal.span ({w} : Set S)).IsLinkedMod
      (Ideal.span ({a} : Set S)) (Ideal.span ({b} : Set S)) := by
  rw [Ideal.isLinkedMod_iff]
  refine ⟨?_, ?_, (rankOneFactorization_colon_left h hw).symm,
    (rankOneFactorization_colon_right h hw).symm⟩
  · rw [Ideal.span_singleton_le_span_singleton, ← h]; exact dvd_mul_right a b
  · rw [Ideal.span_singleton_le_span_singleton, ← h]; exact dvd_mul_left b a

/-- The image of the even differential of `rankOne a b h` is the principal ideal `(a)`. -/
theorem rankOneFactorization_range_d₀ {S : Type u} [CommRing S] {a b w : S} (h : a * b = w) :
    LinearMap.range (TauCeti.MatrixFactorization.rankOne a b h).obj.d₀.hom.hom =
      Ideal.span ({a} : Set S) := by
  ext x
  change x ∈ LinearMap.range (a • 𝟙 (FGModuleCat.of S S)).hom.hom ↔ x ∈ Ideal.span ({a} : Set S)
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

/-- The image of the odd differential of `rankOne a b h` is the principal ideal `(b)`. -/
theorem rankOneFactorization_range_d₁ {S : Type u} [CommRing S] {a b w : S} (h : a * b = w) :
    LinearMap.range (TauCeti.MatrixFactorization.rankOne a b h).obj.d₁.hom.hom =
      Ideal.span ({b} : Set S) := by
  ext x
  change x ∈ LinearMap.range (b • 𝟙 (FGModuleCat.of S S)).hom.hom ↔ x ∈ Ideal.span ({b} : Set S)
  rw [LinearMap.mem_range, Ideal.mem_span_singleton]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

/-- Parity shift and homotopy suspension `⟦1⟧` on `rankOne a b h` correspond to symmetry of
Peskine–Szpiro linkage between `(a)` and `(b)` modulo `(w)`. -/
theorem rankOneFactorization_parityShift_linkage {S : Type u} [CommRing S] {a b w : S}
    (h : a * b = w) (hw : w ∈ nonZeroDivisors S) :
    Nonempty ((TauCeti.MatrixFactorization.parityShift (S := S) (w := w)).obj
        (TauCeti.MatrixFactorization.rankOne a b h) ≅
      TauCeti.MatrixFactorization.rankOne b a (by rw [mul_comm, h])) ∧
    Nonempty (((TauCeti.MatrixFactorization.nullHomotopic (S := S) (w := w)).quotientFunctor.obj
        (TauCeti.MatrixFactorization.rankOne a b h))⟦(1 : ℤ)⟧ ≅
      (TauCeti.MatrixFactorization.nullHomotopic (S := S) (w := w)).quotientFunctor.obj
        (TauCeti.MatrixFactorization.rankOne b a (by rw [mul_comm, h]))) ∧
    (Ideal.span ({w} : Set S)).IsLinkedMod
      (Ideal.span ({b} : Set S)) (Ideal.span ({a} : Set S)) :=
  ⟨⟨TauCeti.MatrixFactorization.parityShiftRankOneIso a b h⟩,
   ⟨TauCeti.MatrixFactorization.shiftRankOneIso a b h⟩,
   (rankOneFactorization_linkedIdeals h hw).symm⟩

end RankOneLinkage

/-! ### Section 2: Complete-intersection regular-sequence linkage -/

section RegularSequenceLinkage

private theorem ideal_smul_top_eq_self {S : Type*} [CommRing S] (I : Ideal S) :
    (I • (⊤ : Submodule S S)) = I := by
  change I * (⊤ : Ideal S) = I; exact Ideal.mul_top I

private theorem colon_map_mk_of_le {S : Type*} [CommRing S] {I G J : Ideal S} (hIG : I ≤ G) :
    (Ideal.map (Ideal.Quotient.mk I) G).colon (Ideal.map (Ideal.Quotient.mk I) J) =
      Ideal.map (Ideal.Quotient.mk I) (G.colon J) := by
  ext q; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.mem_colon_set_iff, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro hx
    refine ⟨x, Ideal.mem_colon_set_iff.mpr fun j hj ↦ ?_, rfl⟩
    have hmem : Ideal.Quotient.mk I (x * j) ∈ Ideal.map (Ideal.Quotient.mk I) G := by
      rw [map_mul]; exact hx (Ideal.Quotient.mk I j) (Ideal.mem_map_of_mem _ hj)
    have hc : x * j ∈ Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) G) := hmem
    rwa [Ideal.comap_map_mk_of_le hIG] at hc
  · rintro ⟨y, hy, hxy⟩ z hz
    obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    rw [← hxy, ← map_mul]; exact Ideal.mem_map_of_mem _ (Ideal.mem_colon_set_iff.mp hy j hj)

/-- Algebraic linkage modulo `G` descends and lifts faithfully across the quotient by any
subideal `I ≤ G`. -/
theorem isLinkedMod_iff_map_mk_of_le {S : Type*} [CommRing S] {I G J K : Ideal S}
    (hIG : I ≤ G) :
    G.IsLinkedMod J K ↔
      I ≤ J ∧ I ≤ K ∧
        (Ideal.map (Ideal.Quotient.mk I) G).IsLinkedMod
          (Ideal.map (Ideal.Quotient.mk I) J) (Ideal.map (Ideal.Quotient.mk I) K) := by
  rw [Ideal.isLinkedMod_iff, Ideal.isLinkedMod_iff]
  constructor
  · rintro ⟨hGJ, hGK, hK, hJ⟩
    exact ⟨hIG.trans hGJ, hIG.trans hGK, Ideal.map_mono hGJ, Ideal.map_mono hGK,
      by rw [colon_map_mk_of_le hIG, ← hK], by rw [colon_map_mk_of_le hIG, ← hJ]⟩
  · rintro ⟨hIJ, hIK, hGJ', hGK', hK', hJ'⟩
    have hGJ : G ≤ J := by
      rw [← Ideal.comap_map_mk_of_le hIG,
        ← Ideal.comap_map_mk_of_le hIJ]; exact Ideal.comap_mono hGJ'
    have hGK : G ≤ K := by
      rw [← Ideal.comap_map_mk_of_le hIG,
        ← Ideal.comap_map_mk_of_le hIK]; exact Ideal.comap_mono hGK'
    have hIGJ : I ≤ G.colon J := hIG.trans fun _ hx ↦
      Ideal.mem_colon_set_iff.mpr fun j _ ↦ G.mul_mem_right j hx
    have hIGK : I ≤ G.colon K := hIG.trans fun _ hx ↦
      Ideal.mem_colon_set_iff.mpr fun k _ ↦ G.mul_mem_right k hx
    rw [colon_map_mk_of_le hIG] at hK' hJ'
    exact ⟨hGJ, hGK, by rw [← Ideal.comap_map_mk_of_le hIK, hK', Ideal.comap_map_mk_of_le hIGJ],
      by rw [← Ideal.comap_map_mk_of_le hIJ, hJ', Ideal.comap_map_mk_of_le hIGK]⟩

private theorem isSMulRegular_quotient_of_append_singleton {S : Type*} [CommRing S]
    (rs : List S) {c : S} (hreg : RingTheory.Sequence.IsWeaklyRegular S (rs ++ [c])) :
    IsSMulRegular (S ⧸ Ideal.ofList rs) c := by
  have h2 := (RingTheory.Sequence.isWeaklyRegular_append_iff S rs [c]).mp hreg |>.2
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff] at h2
  exact (ideal_smul_top_eq_self (Ideal.ofList rs)) ▸ h2

private theorem mk_mem_nonZeroDivisors_of_isSMulRegular {S : Type*} [CommRing S]
    {I : Ideal S} {c : S} (hreg : IsSMulRegular (S ⧸ I) c) :
    Ideal.Quotient.mk I c ∈ nonZeroDivisors (S ⧸ I) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro q hq; obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hcz : c * z ∈ I := by rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_comm]; exact hq
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.isSMulRegular_quotient_iff.mp hreg) z hcz)

/-- Complete-intersection regular-sequence linkage and symmetry: if `rs ++ [a * c]` is weakly
regular in `S`, then `Ideal.ofList (rs ++ [a])` and `Ideal.ofList (rs ++ [c])` are mutually
linked modulo `Ideal.ofList (rs ++ [a * c])`. -/
theorem isLinkedMod_symm_of_regularSequence {S : Type*} [CommRing S]
    (rs : List S) {a c : S}
    (hreg : RingTheory.Sequence.IsWeaklyRegular S (rs ++ [a * c])) :
    (Ideal.ofList (rs ++ [a * c])).IsLinkedMod
      (Ideal.ofList (rs ++ [a])) (Ideal.ofList (rs ++ [c])) ∧
    (Ideal.ofList (rs ++ [a * c])).IsLinkedMod
      (Ideal.ofList (rs ++ [c])) (Ideal.ofList (rs ++ [a])) := by
  have hnz := mk_mem_nonZeroDivisors_of_isSMulRegular
    (isSMulRegular_quotient_of_append_singleton rs hreg)
  have hlink_q := rankOneFactorization_linkedIdeals
    (map_mul (Ideal.Quotient.mk (Ideal.ofList rs)) a c).symm hnz
  have hIG : Ideal.ofList rs ≤ Ideal.ofList (rs ++ [a * c]) := by
    rw [Ideal.ofList_append]; exact le_sup_left
  have hlink : (Ideal.ofList (rs ++ [a * c])).IsLinkedMod
      (Ideal.ofList (rs ++ [a])) (Ideal.ofList (rs ++ [c])) := by
    rw [isLinkedMod_iff_map_mk_of_le hIG]
    refine ⟨by rw [Ideal.ofList_append]; exact le_sup_left,
      by rw [Ideal.ofList_append]; exact le_sup_left, ?_⟩
    simpa only [Ideal.ofList_append, Ideal.ofList_singleton,
      Ideal.map_mk_sup_span_eq_span_singleton] using hlink_q
  exact ⟨hlink, hlink.symm⟩

/-- Specialization of regular-sequence linkage to `RingTheory.Sequence.IsRegular`. -/
theorem isLinkedMod_of_isRegular_append_mul {S : Type*} [CommRing S]
    (rs : List S) {a c : S}
    (hreg : RingTheory.Sequence.IsRegular S (rs ++ [a * c])) :
    (Ideal.ofList (rs ++ [a * c])).IsLinkedMod
      (Ideal.ofList (rs ++ [a])) (Ideal.ofList (rs ++ [c])) :=
  (isLinkedMod_symm_of_regularSequence rs hreg.toIsWeaklyRegular).1

/-- Unmixed colon invariance along a regular sequence: intersecting either linked ideal with
an ideal containing a quotient-regular element `c` leaves the colon modulo `Ideal.ofList rs`
unchanged. -/
theorem isLinkedMod_inf_symm_of_regularSequence {S : Type*} [CommRing S]
    (rs : List S) {J K I : Ideal S} {c : S}
    (hlink : (Ideal.ofList rs).IsLinkedMod J K)
    (hreg : RingTheory.Sequence.IsWeaklyRegular S (rs ++ [c]))
    (hcI : c ∈ I) :
    (Ideal.ofList rs).colon (J ⊓ I) = K ∧
    (Ideal.ofList rs).colon (K ⊓ I) = J ∧
    (Ideal.ofList rs).IsLinkedMod K J := by
  have hsmul := isSMulRegular_quotient_of_append_singleton rs hreg
  exact ⟨by rw [Ideal.colon_inf_eq_colon_of_isSMulRegular hcI hsmul, ← hlink.eq_colon_left],
    by rw [Ideal.colon_inf_eq_colon_of_isSMulRegular hcI hsmul, ← hlink.eq_colon_right],
    hlink.symm⟩

private theorem span_quadric_pair_eq {S : Type*} [CommRing S] (a b u v : S) :
    Ideal.span ({a * b + u * v, u} : Set S) = Ideal.span ({a * b, u} : Set S) := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro x (rfl | rfl)
  · exact SetLike.mem_coe.mpr (Ideal.add_mem _ (Ideal.subset_span (by simp))
      (Ideal.mul_mem_right v _ (Ideal.subset_span (by simp))))
  · exact SetLike.mem_coe.mpr (Ideal.subset_span (by simp))
  · have hsub : (a * b + u * v) - u * v ∈ Ideal.span ({a * b + u * v, u} : Set S) :=
      Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right v _ (Ideal.subset_span (by simp)))
    exact SetLike.mem_coe.mpr (by simpa only [add_sub_cancel_right] using hsub)
  · exact SetLike.mem_coe.mpr (Ideal.subset_span (by simp))

private theorem ofList_pair_eq_span {S : Type*} [CommRing S] (x y : S) :
    Ideal.ofList [x, y] = Ideal.span ({y, x} : Set S) := by
  rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.span_union]
  congr 1; ext z; simp [or_comm]

/-- Hyperplane section of a quadric `w = a * b + u * v`: when `[u, a * b]` is weakly regular,
`(w, u) = (a * b, u)` links `(a, u)` to `(b, u)` and `(a, u) * (b, u) ≤ (w, u)`. -/
theorem isLinkedMod_quadric_section_of_regularSequence {S : Type*} [CommRing S]
    {a b u v w : S} (hw : w = a * b + u * v)
    (hreg : RingTheory.Sequence.IsWeaklyRegular S [u, a * b]) :
    Ideal.span ({w, u} : Set S) = Ideal.span ({a * b, u} : Set S) ∧
    (Ideal.span ({w, u} : Set S)).IsLinkedMod
      (Ideal.span ({a, u} : Set S)) (Ideal.span ({b, u} : Set S)) ∧
    Ideal.span ({a, u} : Set S) * Ideal.span ({b, u} : Set S) ≤
      Ideal.span ({w, u} : Set S) := by
  subst hw
  have hspan := span_quadric_pair_eq a b u v
  have hlink := (isLinkedMod_symm_of_regularSequence [u] (a := a) (c := b) hreg).1
  change (Ideal.ofList [u, a * b]).IsLinkedMod (Ideal.ofList [u, a]) (Ideal.ofList [u, b])
    at hlink
  rw [ofList_pair_eq_span u (a * b), ofList_pair_eq_span u a, ofList_pair_eq_span u b, ← hspan]
    at hlink
  exact ⟨hspan, hlink, isLinkedMod_mul_le hlink⟩

end RegularSequenceLinkage

/-! ### Section 3: Knörrer periodicity even-split construction -/

section KnorrerEvenSplit

variable {S : Type u} [CommRing S] {w : S}

/-- The Knörrer periodicity even-split construction: given a matrix factorization `X` of `w`
and scalars `u, v : S`, produces a matrix factorization of `w + u * v` on `X₀ ⊞ X₁` and
`X₁ ⊞ X₀` with block differentials `[[d₀, u], [v, -d₁]]` and `[[d₁, u], [v, -d₀]]`. -/
@[expose] noncomputable def knorrerEvenSplit (u v : S) (X : TauCeti.MatrixFactorization S w) :
    TauCeti.MatrixFactorization S (w + u * v) :=
  TauCeti.MatrixFactorization.ofCurvedDuplex
    { X₀ := X.obj.X₀ ⊞ X.obj.X₁
      X₁ := X.obj.X₁ ⊞ X.obj.X₀
      d₀ := biprod.desc (biprod.lift X.obj.d₀ (v • 𝟙 X.obj.X₀))
        (biprod.lift (u • 𝟙 X.obj.X₁) (-X.obj.d₁))
      d₁ := biprod.desc (biprod.lift X.obj.d₁ (v • 𝟙 X.obj.X₁))
        (biprod.lift (u • 𝟙 X.obj.X₀) (-X.obj.d₀))
      d₀_comp_d₁ := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [X.obj.d₀_comp_d₁, X.obj.d₁_comp_d₀, smul_smul, add_smul, Preadditive.comp_add,
            smul_neg, mul_comm u v, add_comm]
      d₁_comp_d₀ := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [X.obj.d₀_comp_d₁, X.obj.d₁_comp_d₀, smul_smul, add_smul, Preadditive.comp_add,
            smul_neg, mul_comm u v, add_comm] }
    (FGModuleCat.projective_biprod S X.obj.X₀ X.obj.X₁)
    (FGModuleCat.projective_biprod S X.obj.X₁ X.obj.X₀)

@[simp] theorem knorrerEvenSplit_X₀ (u v : S) (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplit u v X).obj.X₀ = (X.obj.X₀ ⊞ X.obj.X₁) := rfl

@[simp] theorem knorrerEvenSplit_X₁ (u v : S) (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplit u v X).obj.X₁ = (X.obj.X₁ ⊞ X.obj.X₀) := rfl

@[simp] theorem knorrerEvenSplit_d₀ (u v : S) (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplit u v X).obj.d₀ =
      biprod.desc (biprod.lift X.obj.d₀ (v • 𝟙 X.obj.X₀))
        (biprod.lift (u • 𝟙 X.obj.X₁) (-X.obj.d₁)) := rfl

@[simp] theorem knorrerEvenSplit_d₁ (u v : S) (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplit u v X).obj.d₁ =
      biprod.desc (biprod.lift X.obj.d₁ (v • 𝟙 X.obj.X₁))
        (biprod.lift (u • 𝟙 X.obj.X₀) (-X.obj.d₀)) := rfl

/-- Action of `knorrerEvenSplit` on morphisms of matrix factorizations. -/
noncomputable def knorrerEvenSplitMap (u v : S) {X Y : TauCeti.MatrixFactorization S w}
    (f : X ⟶ Y) : knorrerEvenSplit u v X ⟶ knorrerEvenSplit u v Y :=
  ⟨{ f₀ := biprod.map f.hom.f₀ f.hom.f₁, f₁ := biprod.map f.hom.f₁ f.hom.f₀
     comm₀ := by
       apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
         simp [knorrerEvenSplit_d₀, Preadditive.comp_neg, Preadditive.neg_comp,
           f.hom.comm₀, f.hom.comm₁]
     comm₁ := by
       apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
         simp [knorrerEvenSplit_d₁, Preadditive.comp_neg, Preadditive.neg_comp,
           f.hom.comm₀, f.hom.comm₁] }⟩

@[simp] theorem knorrerEvenSplitMap_f₀ (u v : S) {X Y : TauCeti.MatrixFactorization S w}
    (f : X ⟶ Y) : (knorrerEvenSplitMap u v f).hom.f₀ = biprod.map f.hom.f₀ f.hom.f₁ := by rfl

@[simp] theorem knorrerEvenSplitMap_f₁ (u v : S) {X Y : TauCeti.MatrixFactorization S w}
    (f : X ⟶ Y) : (knorrerEvenSplitMap u v f).hom.f₁ = biprod.map f.hom.f₁ f.hom.f₀ := by rfl

@[simp] theorem knorrerEvenSplitMap_id (u v : S) (X : TauCeti.MatrixFactorization S w) :
    knorrerEvenSplitMap u v (𝟙 X) = 𝟙 (knorrerEvenSplit u v X) := by
  apply ObjectProperty.hom_ext
  apply TauCeti.CurvedDuplex.Hom.ext <;> (apply biprod.hom_ext' <;> simp)

@[simp] theorem knorrerEvenSplitMap_comp (u v : S)
    {X Y Z : TauCeti.MatrixFactorization S w} (f : X ⟶ Y) (g : Y ⟶ Z) :
    knorrerEvenSplitMap u v (f ≫ g) =
      knorrerEvenSplitMap u v f ≫ knorrerEvenSplitMap u v g := by
  apply ObjectProperty.hom_ext
  apply TauCeti.CurvedDuplex.Hom.ext <;> (apply biprod.hom_ext' <;> simp)

/-- The Knörrer periodicity even-split functor
`MatrixFactorization S w ⥤ MatrixFactorization S (w + u * v)`. -/
@[expose] noncomputable def knorrerEvenSplitFunctor (u v : S) :
    TauCeti.MatrixFactorization S w ⥤ TauCeti.MatrixFactorization S (w + u * v) where
  obj := knorrerEvenSplit u v
  map := knorrerEvenSplitMap u v
  map_id := knorrerEvenSplitMap_id u v
  map_comp := knorrerEvenSplitMap_comp u v

@[simp] theorem knorrerEvenSplitFunctor_obj (u v : S) (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitFunctor (w := w) u v).obj X = knorrerEvenSplit u v X := rfl

@[simp] theorem knorrerEvenSplitFunctor_map (u v : S) {X Y : TauCeti.MatrixFactorization S w}
    (f : X ⟶ Y) :
    (knorrerEvenSplitFunctor (w := w) u v).map f = knorrerEvenSplitMap u v f := rfl

private theorem knorrerParity_comm {A B : FGModuleCat.{u} S} (u v : S) (f : A ⟶ B) (g : B ⟶ A) :
    biprod.map (𝟙 A) (-𝟙 B) ≫
        biprod.desc (biprod.lift (-f) (v • 𝟙 A)) (biprod.lift (u • 𝟙 B) (-(-g))) =
      (-biprod.desc (biprod.lift f (v • 𝟙 A)) (biprod.lift (u • 𝟙 B) (-g))) ≫
        biprod.map (𝟙 B) (-𝟙 A) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [Preadditive.comp_neg, Preadditive.neg_comp]

private theorem knorrerParity_comm_symm {A B : FGModuleCat.{u} S} (u v : S)
    (f : A ⟶ B) (g : B ⟶ A) :
    biprod.map (𝟙 A) (-𝟙 B) ≫
        (-biprod.desc (biprod.lift f (v • 𝟙 A)) (biprod.lift (u • 𝟙 B) (-g))) =
      biprod.desc (biprod.lift (-f) (v • 𝟙 A)) (biprod.lift (u • 𝟙 B) (-(-g))) ≫
        biprod.map (𝟙 B) (-𝟙 A) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [Preadditive.comp_neg, Preadditive.neg_comp]

/-- Compatibility of `knorrerEvenSplit` with the parity shift functor via the sign diagonal
`biprod.map (𝟙 _) (-𝟙 _)`. -/
noncomputable def knorrerEvenSplitParityShiftIso (u v : S)
    (X : TauCeti.MatrixFactorization S w) :
    (TauCeti.MatrixFactorization.parityShift (S := S) (w := w + u * v)).obj
        (knorrerEvenSplit u v X) ≅
      knorrerEvenSplit u v
        ((TauCeti.MatrixFactorization.parityShift (S := S) (w := w)).obj X) :=
  { hom := ⟨{ f₀ := biprod.map (𝟙 X.obj.X₁) (-𝟙 X.obj.X₀),
              f₁ := biprod.map (𝟙 X.obj.X₀) (-𝟙 X.obj.X₁),
              comm₀ := knorrerParity_comm u v X.obj.d₁ X.obj.d₀,
              comm₁ := knorrerParity_comm u v X.obj.d₀ X.obj.d₁ }⟩
    inv := ⟨{ f₀ := biprod.map (𝟙 X.obj.X₁) (-𝟙 X.obj.X₀),
              f₁ := biprod.map (𝟙 X.obj.X₀) (-𝟙 X.obj.X₁),
              comm₀ := knorrerParity_comm_symm u v X.obj.d₁ X.obj.d₀,
              comm₁ := knorrerParity_comm_symm u v X.obj.d₀ X.obj.d₁ }⟩
    hom_inv_id := by
      apply ObjectProperty.hom_ext
      apply TauCeti.CurvedDuplex.Hom.ext <;> (apply biprod.hom_ext' <;> simp)
    inv_hom_id := by
      apply ObjectProperty.hom_ext
      apply TauCeti.CurvedDuplex.Hom.ext <;> (apply biprod.hom_ext' <;> simp) }

@[simp] theorem knorrerEvenSplitParityShiftIso_hom_f₀ (u v : S)
    (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitParityShiftIso u v X).hom.hom.f₀ =
      biprod.map (𝟙 X.obj.X₁) (-𝟙 X.obj.X₀) := by rfl

@[simp] theorem knorrerEvenSplitParityShiftIso_hom_f₁ (u v : S)
    (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitParityShiftIso u v X).hom.hom.f₁ =
      biprod.map (𝟙 X.obj.X₀) (-𝟙 X.obj.X₁) := by rfl

@[simp] theorem knorrerEvenSplitParityShiftIso_inv_f₀ (u v : S)
    (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitParityShiftIso u v X).inv.hom.f₀ =
      biprod.map (𝟙 X.obj.X₁) (-𝟙 X.obj.X₀) := by rfl

@[simp] theorem knorrerEvenSplitParityShiftIso_inv_f₁ (u v : S)
    (X : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitParityShiftIso u v X).inv.hom.f₁ =
      biprod.map (𝟙 X.obj.X₀) (-𝟙 X.obj.X₁) := by rfl

private noncomputable def biprodFourSwap {A B C D : FGModuleCat.{u} S} :
    ((A ⊞ B) ⊞ (C ⊞ D)) ⟶ ((A ⊞ C) ⊞ (B ⊞ D)) :=
  biprod.desc (biprod.map biprod.inl biprod.inl) (biprod.map biprod.inr biprod.inr)

private theorem biprodFourSwap_comp_self {A B C D : FGModuleCat.{u} S} :
    biprodFourSwap (A := A) (B := B) (C := C) (D := D) ≫
      biprodFourSwap (A := A) (B := C) (C := B) (D := D) = 𝟙 ((A ⊞ B) ⊞ (C ⊞ D)) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [biprodFourSwap]

private theorem biprodFourSwap_fst {A B C D : FGModuleCat.{u} S} :
    biprodFourSwap (A := A) (B := B) (C := C) (D := D) ≫ biprod.fst =
      biprod.map biprod.fst biprod.fst := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [biprodFourSwap]

private theorem biprodFourSwap_snd {A B C D : FGModuleCat.{u} S} :
    biprodFourSwap (A := A) (B := B) (C := C) (D := D) ≫ biprod.snd =
      biprod.map biprod.snd biprod.snd := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [biprodFourSwap]

private theorem biprodFourSwap_comm_knorrer {A₀ A₁ B₀ B₁ : FGModuleCat.{u} S}
    (u v : S) (fA : A₀ ⟶ A₁) (gA : A₁ ⟶ A₀) (fB : B₀ ⟶ B₁) (gB : B₁ ⟶ B₀) :
    biprodFourSwap (A := A₀) (B := B₀) (C := A₁) (D := B₁) ≫
      biprod.map (biprod.desc (biprod.lift fA (v • 𝟙 A₀)) (biprod.lift (u • 𝟙 A₁) (-gA)))
        (biprod.desc (biprod.lift fB (v • 𝟙 B₀)) (biprod.lift (u • 𝟙 B₁) (-gB))) =
      biprod.desc (biprod.lift (biprod.map fA fB) (v • 𝟙 (A₀ ⊞ B₀)))
        (biprod.lift (u • 𝟙 (A₁ ⊞ B₁)) (-(biprod.map gA gB))) ≫
        biprodFourSwap (A := A₁) (B := B₁) (C := A₀) (D := B₀) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    apply biprod.hom_ext <;> simp [biprodFourSwap, Preadditive.comp_neg, Preadditive.neg_comp]

private theorem biprodFourSwap_comm_knorrer_symm {A₀ A₁ B₀ B₁ : FGModuleCat.{u} S}
    (u v : S) (fA : A₀ ⟶ A₁) (gA : A₁ ⟶ A₀) (fB : B₀ ⟶ B₁) (gB : B₁ ⟶ B₀) :
    biprodFourSwap (A := A₀) (B := A₁) (C := B₀) (D := B₁) ≫
      biprod.desc (biprod.lift (biprod.map fA fB) (v • 𝟙 (A₀ ⊞ B₀)))
        (biprod.lift (u • 𝟙 (A₁ ⊞ B₁)) (-(biprod.map gA gB))) =
      biprod.map (biprod.desc (biprod.lift fA (v • 𝟙 A₀)) (biprod.lift (u • 𝟙 A₁) (-gA)))
        (biprod.desc (biprod.lift fB (v • 𝟙 B₀)) (biprod.lift (u • 𝟙 B₁) (-gB))) ≫
        biprodFourSwap (A := A₁) (B := A₀) (C := B₁) (D := B₀) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    apply biprod.hom_ext <;> simp [biprodFourSwap, Preadditive.comp_neg, Preadditive.neg_comp]

/-- Explicit biproduct compatibility isomorphism for the Knörrer even-split construction:
`knorrerEvenSplit u v (biprod X Y) ≅ biprod (knorrerEvenSplit u v X) (knorrerEvenSplit u v Y)`. -/
noncomputable def knorrerEvenSplitBiproductIso (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    knorrerEvenSplit u v (TauCeti.MatrixFactorization.biprod X Y) ≅
      TauCeti.MatrixFactorization.biprod (knorrerEvenSplit u v X) (knorrerEvenSplit u v Y) :=
  { hom := ⟨{ f₀ := biprodFourSwap, f₁ := biprodFourSwap,
              comm₀ := biprodFourSwap_comm_knorrer u v X.obj.d₀ X.obj.d₁ Y.obj.d₀ Y.obj.d₁,
              comm₁ := biprodFourSwap_comm_knorrer u v X.obj.d₁ X.obj.d₀ Y.obj.d₁ Y.obj.d₀ }⟩
    inv := ⟨{ f₀ := biprodFourSwap, f₁ := biprodFourSwap,
              comm₀ := biprodFourSwap_comm_knorrer_symm u v X.obj.d₀ X.obj.d₁ Y.obj.d₀ Y.obj.d₁,
              comm₁ := biprodFourSwap_comm_knorrer_symm u v X.obj.d₁ X.obj.d₀ Y.obj.d₁ Y.obj.d₀ }⟩
    hom_inv_id := ObjectProperty.hom_ext _
      (TauCeti.CurvedDuplex.Hom.ext biprodFourSwap_comp_self biprodFourSwap_comp_self)
    inv_hom_id := ObjectProperty.hom_ext _
      (TauCeti.CurvedDuplex.Hom.ext biprodFourSwap_comp_self biprodFourSwap_comp_self) }

@[simp] theorem knorrerEvenSplitBiproductIso_hom_f₀ (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitBiproductIso u v X Y).hom.hom.f₀ =
      biprod.desc (biprod.map biprod.inl biprod.inl) (biprod.map biprod.inr biprod.inr) := by rfl

@[simp] theorem knorrerEvenSplitBiproductIso_hom_f₁ (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitBiproductIso u v X Y).hom.hom.f₁ =
      biprod.desc (biprod.map biprod.inl biprod.inl) (biprod.map biprod.inr biprod.inr) := by rfl

@[simp] theorem knorrerEvenSplitBiproductIso_inv_f₀ (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitBiproductIso u v X Y).inv.hom.f₀ =
      biprod.desc (biprod.map biprod.inl biprod.inl) (biprod.map biprod.inr biprod.inr) := by rfl

@[simp] theorem knorrerEvenSplitBiproductIso_inv_f₁ (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitBiproductIso u v X Y).inv.hom.f₁ =
      biprod.desc (biprod.map biprod.inl biprod.inl) (biprod.map biprod.inr biprod.inr) := by rfl

/-- Compatibility of `knorrerEvenSplitBiproductIso` with the first biproduct projection. -/
theorem knorrerEvenSplitBiproductIso_fst (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitBiproductIso u v X Y).hom ≫
        TauCeti.MatrixFactorization.biprodFst (knorrerEvenSplit u v X) (knorrerEvenSplit u v Y) =
      knorrerEvenSplitMap u v (TauCeti.MatrixFactorization.biprodFst X Y) := by
  apply ObjectProperty.hom_ext; apply TauCeti.CurvedDuplex.Hom.ext
  · change (knorrerEvenSplitBiproductIso u v X Y).hom.hom.f₀ ≫ _ = _
    rw [knorrerEvenSplitBiproductIso_hom_f₀, TauCeti.MatrixFactorization.biprodFst_hom_f₀,
      knorrerEvenSplitMap_f₀, TauCeti.MatrixFactorization.biprodFst_hom_f₀,
      TauCeti.MatrixFactorization.biprodFst_hom_f₁]; exact biprodFourSwap_fst
  · change (knorrerEvenSplitBiproductIso u v X Y).hom.hom.f₁ ≫ _ = _
    rw [knorrerEvenSplitBiproductIso_hom_f₁, TauCeti.MatrixFactorization.biprodFst_hom_f₁,
      knorrerEvenSplitMap_f₁, TauCeti.MatrixFactorization.biprodFst_hom_f₁,
      TauCeti.MatrixFactorization.biprodFst_hom_f₀]; exact biprodFourSwap_fst

/-- Compatibility of `knorrerEvenSplitBiproductIso` with the second biproduct projection. -/
theorem knorrerEvenSplitBiproductIso_snd (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    (knorrerEvenSplitBiproductIso u v X Y).hom ≫
        TauCeti.MatrixFactorization.biprodSnd (knorrerEvenSplit u v X) (knorrerEvenSplit u v Y) =
      knorrerEvenSplitMap u v (TauCeti.MatrixFactorization.biprodSnd X Y) := by
  apply ObjectProperty.hom_ext; apply TauCeti.CurvedDuplex.Hom.ext
  · change (knorrerEvenSplitBiproductIso u v X Y).hom.hom.f₀ ≫ _ = _
    rw [knorrerEvenSplitBiproductIso_hom_f₀, TauCeti.MatrixFactorization.biprodSnd_hom_f₀,
      knorrerEvenSplitMap_f₀, TauCeti.MatrixFactorization.biprodSnd_hom_f₀,
      TauCeti.MatrixFactorization.biprodSnd_hom_f₁]; exact biprodFourSwap_snd
  · change (knorrerEvenSplitBiproductIso u v X Y).hom.hom.f₁ ≫ _ = _
    rw [knorrerEvenSplitBiproductIso_hom_f₁, TauCeti.MatrixFactorization.biprodSnd_hom_f₁,
      knorrerEvenSplitMap_f₁, TauCeti.MatrixFactorization.biprodSnd_hom_f₁,
      TauCeti.MatrixFactorization.biprodSnd_hom_f₀]; exact biprodFourSwap_snd

/-- Biproduct compatibility theorem for the Knörrer even-split construction: there is a canonical
isomorphism commuting with both biproduct projections. -/
theorem knorrerEvenSplit_biproduct_compat (u v : S)
    (X Y : TauCeti.MatrixFactorization S w) :
    ∃ e : knorrerEvenSplit u v (TauCeti.MatrixFactorization.biprod X Y) ≅
        TauCeti.MatrixFactorization.biprod (knorrerEvenSplit u v X) (knorrerEvenSplit u v Y),
      e.hom ≫ TauCeti.MatrixFactorization.biprodFst
          (knorrerEvenSplit u v X) (knorrerEvenSplit u v Y) =
        knorrerEvenSplitMap u v (TauCeti.MatrixFactorization.biprodFst X Y) ∧
      e.hom ≫ TauCeti.MatrixFactorization.biprodSnd
          (knorrerEvenSplit u v X) (knorrerEvenSplit u v Y) =
        knorrerEvenSplitMap u v (TauCeti.MatrixFactorization.biprodSnd X Y) :=
  ⟨knorrerEvenSplitBiproductIso u v X Y,
    knorrerEvenSplitBiproductIso_fst u v X Y,
    knorrerEvenSplitBiproductIso_snd u v X Y⟩

end KnorrerEvenSplit

/-! ### Section 4: Adjugate and `2 × 2` quadric matrix factorizations -/

section AdjugateAndQuadric

variable {S : Type u} [CommRing S]

/-- The determinant-adjoint matrix factorization of `A.det` associated to any `n × n` matrix
`A` over `S`, with differentials given by `A` and `A.adjugate`. -/
@[expose] noncomputable def adjugateMatrixFactorization {n : ℕ} (A : Matrix (Fin n) (Fin n) S) :
    TauCeti.MatrixFactorization S A.det :=
  TauCeti.MatrixFactorization.ofCurvedDuplex
    { X₀ := FGModuleCat.of S (Fin n → S), X₁ := FGModuleCat.of S (Fin n → S)
      d₀ := FGModuleCat.ofHom A.mulVecLin, d₁ := FGModuleCat.ofHom A.adjugate.mulVecLin
      d₀_comp_d₁ := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v
        change (A.adjugate.mulVecLin ∘ₗ A.mulVecLin) v = A.det • v
        rw [← Matrix.mulVecLin_mul, Matrix.adjugate_mul, Matrix.mulVecLin_apply,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      d₁_comp_d₀ := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v
        change (A.mulVecLin ∘ₗ A.adjugate.mulVecLin) v = A.det • v
        rw [← Matrix.mulVecLin_mul, Matrix.mul_adjugate, Matrix.mulVecLin_apply,
          Matrix.smul_mulVec, Matrix.one_mulVec] }
    Module.Projective.of_free Module.Projective.of_free

@[simp] theorem adjugateMatrixFactorization_X₀ {n : ℕ} (A : Matrix (Fin n) (Fin n) S) :
    (adjugateMatrixFactorization A).obj.X₀ = FGModuleCat.of S (Fin n → S) := rfl

@[simp] theorem adjugateMatrixFactorization_X₁ {n : ℕ} (A : Matrix (Fin n) (Fin n) S) :
    (adjugateMatrixFactorization A).obj.X₁ = FGModuleCat.of S (Fin n → S) := rfl

theorem adjugateMatrixFactorization_d₀_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S) :
    (adjugateMatrixFactorization A).obj.d₀.hom.hom v = A.mulVec v := rfl

theorem adjugateMatrixFactorization_d₁_apply {n : ℕ}
    (A : Matrix (Fin n) (Fin n) S) (v : Fin n → S) :
    (adjugateMatrixFactorization A).obj.d₁.hom.hom v = A.adjugate.mulVec v := rfl

/-- The determinant of `!![a, -u; v, b]` equals `a * b + u * v`. -/
theorem twoByTwoQuadricFactorization_det (a b u v : S) :
    (!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).det = a * b + u * v := by
  rw [Matrix.det_fin_two_of]; ring

/-- The adjugate of `!![a, -u; v, b]` equals `!![b, u; -v, a]`. -/
theorem twoByTwoQuadricFactorization_adjugate (a b u v : S) :
    (!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).adjugate = !![b, u; -v, a] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two_of]

/-- The canonical `2 × 2` matrix factorization of `a * b + u * v` with differentials
`!![a, -u; v, b]` and `!![b, u; -v, a]`. -/
@[expose] noncomputable def twoByTwoQuadricFactorization (a b u v : S) :
    TauCeti.MatrixFactorization S (a * b + u * v) :=
  TauCeti.MatrixFactorization.ofCurvedDuplex
    { X₀ := FGModuleCat.of S (Fin 2 → S), X₁ := FGModuleCat.of S (Fin 2 → S)
      d₀ := FGModuleCat.ofHom (!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).mulVecLin
      d₁ := FGModuleCat.ofHom (!![b, u; -v, a] : Matrix (Fin 2) (Fin 2) S).mulVecLin
      d₀_comp_d₁ := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; ext i
        change ((!![b, u; -v, a] : Matrix (Fin 2) (Fin 2) S).mulVec
          ((!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).mulVec x)) i = (a * b + u * v) * x i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      d₁_comp_d₀ := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; ext i
        change ((!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).mulVec
          ((!![b, u; -v, a] : Matrix (Fin 2) (Fin 2) S).mulVec x)) i = (a * b + u * v) * x i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring }
    Module.Projective.of_free Module.Projective.of_free

@[simp] theorem twoByTwoQuadricFactorization_X₀ (a b u v : S) :
    (twoByTwoQuadricFactorization a b u v).obj.X₀ = FGModuleCat.of S (Fin 2 → S) := rfl

@[simp] theorem twoByTwoQuadricFactorization_X₁ (a b u v : S) :
    (twoByTwoQuadricFactorization a b u v).obj.X₁ = FGModuleCat.of S (Fin 2 → S) := rfl

theorem twoByTwoQuadricFactorization_d₀_apply (a b u v : S) (x : Fin 2 → S) :
    (twoByTwoQuadricFactorization a b u v).obj.d₀.hom.hom x =
      (!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).mulVec x := rfl

theorem twoByTwoQuadricFactorization_d₁_apply (a b u v : S) (x : Fin 2 → S) :
    (twoByTwoQuadricFactorization a b u v).obj.d₁.hom.hom x =
      (!![b, u; -v, a] : Matrix (Fin 2) (Fin 2) S).mulVec x := rfl

private theorem ofCurvedDuplex_heq_of_eq {w₁ w₂ : S} (hw : w₁ = w₂)
    {M N M' N' : Matrix (Fin 2) (Fin 2) S} (hM : M = M') (hN : N = N')
    (h₁ : FGModuleCat.ofHom M.mulVecLin ≫ FGModuleCat.ofHom N.mulVecLin =
      w₁ • 𝟙 (FGModuleCat.of S (Fin 2 → S)))
    (h₂ : FGModuleCat.ofHom N.mulVecLin ≫ FGModuleCat.ofHom M.mulVecLin =
      w₁ • 𝟙 (FGModuleCat.of S (Fin 2 → S)))
    (h₁' : FGModuleCat.ofHom M'.mulVecLin ≫ FGModuleCat.ofHom N'.mulVecLin =
      w₂ • 𝟙 (FGModuleCat.of S (Fin 2 → S)))
    (h₂' : FGModuleCat.ofHom N'.mulVecLin ≫ FGModuleCat.ofHom M'.mulVecLin =
      w₂ • 𝟙 (FGModuleCat.of S (Fin 2 → S))) :
    HEq (TauCeti.MatrixFactorization.ofCurvedDuplex
          { X₀ := FGModuleCat.of S (Fin 2 → S), X₁ := FGModuleCat.of S (Fin 2 → S),
            d₀ := FGModuleCat.ofHom M.mulVecLin, d₁ := FGModuleCat.ofHom N.mulVecLin,
            d₀_comp_d₁ := h₁, d₁_comp_d₀ := h₂ }
          Module.Projective.of_free Module.Projective.of_free)
      (TauCeti.MatrixFactorization.ofCurvedDuplex
          { X₀ := FGModuleCat.of S (Fin 2 → S), X₁ := FGModuleCat.of S (Fin 2 → S),
            d₀ := FGModuleCat.ofHom M'.mulVecLin, d₁ := FGModuleCat.ofHom N'.mulVecLin,
            d₀_comp_d₁ := h₁', d₁_comp_d₀ := h₂' }
          Module.Projective.of_free Module.Projective.of_free) := by
  subst hw; subst hM; subst hN; exact HEq.rfl

/-- Transporting `adjugateMatrixFactorization !![a, -u; v, b]` along
`twoByTwoQuadricFactorization_det` yields `twoByTwoQuadricFactorization a b u v`. -/
theorem twoByTwoQuadricFactorization_eq_adjugate (a b u v : S) :
    (twoByTwoQuadricFactorization_det a b u v) ▸
        adjugateMatrixFactorization (!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S) =
      twoByTwoQuadricFactorization a b u v :=
  eq_of_heq ((eqRec_heq (twoByTwoQuadricFactorization_det a b u v) _).trans
    (ofCurvedDuplex_heq_of_eq (twoByTwoQuadricFactorization_det a b u v) rfl
      (twoByTwoQuadricFactorization_adjugate a b u v) _ _ _ _))

private def stdIn0 : FGModuleCat.of S S ⟶ FGModuleCat.of S (Fin 2 → S) :=
  FGModuleCat.ofHom
    { toFun := fun x ↦ ![x, 0], map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp,
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private def stdIn1 : FGModuleCat.of S S ⟶ FGModuleCat.of S (Fin 2 → S) :=
  FGModuleCat.ofHom
    { toFun := fun x ↦ ![0, x], map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp,
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private def stdPr0 : FGModuleCat.of S (Fin 2 → S) ⟶ FGModuleCat.of S S :=
  FGModuleCat.ofHom { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def stdPr1 : FGModuleCat.of S (Fin 2 → S) ⟶ FGModuleCat.of S S :=
  FGModuleCat.ofHom { toFun := fun x ↦ x 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem stdIn_pr_comp_neg :
    biprod.desc (stdIn0 (S := S)) (-stdIn1) ≫ biprod.lift stdPr0 (-stdPr1) = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    (apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; simp [stdIn0, stdIn1, stdPr0, stdPr1])

private theorem stdIn_pr_comp_pos :
    biprod.desc (stdIn0 (S := S)) stdIn1 ≫ biprod.lift stdPr0 stdPr1 = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    (apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; simp [stdIn0, stdIn1, stdPr0, stdPr1])

private theorem stdPr_in_comp_neg :
    biprod.lift (stdPr0 (S := S)) (-stdPr1) ≫ biprod.desc stdIn0 (-stdIn1) = 𝟙 _ := by
  rw [biprod.lift_desc]; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; ext i
  fin_cases i <;> simp [stdIn0, stdIn1, stdPr0, stdPr1]

private theorem stdPr_in_comp_pos :
    biprod.lift (stdPr0 (S := S)) stdPr1 ≫ biprod.desc stdIn0 stdIn1 = 𝟙 _ := by
  rw [biprod.lift_desc]; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; ext i
  fin_cases i <;> simp [stdIn0, stdIn1, stdPr0, stdPr1]

private theorem rankOne_quadric_comm₀ (a b u v : S) :
    biprod.desc (stdIn0 (S := S)) (-stdIn1) ≫
        FGModuleCat.ofHom (!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).mulVecLin =
      biprod.desc (biprod.lift (a • 𝟙 (FGModuleCat.of S S)) (v • 𝟙 (FGModuleCat.of S S)))
        (biprod.lift (u • 𝟙 (FGModuleCat.of S S)) (-(b • 𝟙 (FGModuleCat.of S S)))) ≫
        biprod.desc stdIn0 stdIn1 := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, biprod.lift_desc]
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdIn0, stdIn1]
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, biprod.lift_desc]
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; ext i
    fin_cases i <;> (simp [stdIn0, stdIn1]; ring)

private theorem rankOne_quadric_comm₁ (a b u v : S) :
    biprod.desc (stdIn0 (S := S)) stdIn1 ≫
        FGModuleCat.ofHom (!![b, u; -v, a] : Matrix (Fin 2) (Fin 2) S).mulVecLin =
      biprod.desc (biprod.lift (b • 𝟙 (FGModuleCat.of S S)) (v • 𝟙 (FGModuleCat.of S S)))
        (biprod.lift (u • 𝟙 (FGModuleCat.of S S)) (-(a • 𝟙 (FGModuleCat.of S S)))) ≫
        biprod.desc stdIn0 (-stdIn1) := by
  apply biprod.hom_ext' <;>
    (first | rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, biprod.lift_desc]
           | rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, biprod.lift_desc]
     apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; ext i
     fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdIn0, stdIn1])

/-- Explicit isomorphism identifying the Knörrer even-split of `rankOne a b rfl` with
`twoByTwoQuadricFactorization a b u v`. -/
noncomputable def knorrerEvenSplitRankOneIsoTwoByTwoQuadric (a b u v : S) :
    knorrerEvenSplit u v (TauCeti.MatrixFactorization.rankOne a b rfl) ≅
      twoByTwoQuadricFactorization a b u v :=
  { hom := ⟨{ f₀ := biprod.desc stdIn0 (-stdIn1), f₁ := biprod.desc stdIn0 stdIn1,
              comm₀ := rankOne_quadric_comm₀ a b u v, comm₁ := rankOne_quadric_comm₁ a b u v }⟩
    inv := ⟨{ f₀ := biprod.lift stdPr0 (-stdPr1), f₁ := biprod.lift stdPr0 stdPr1
              comm₀ := by
                have h := congrArg (fun k ↦ biprod.lift stdPr0 (-stdPr1) ≫ k ≫
                  biprod.lift stdPr0 stdPr1) (rankOne_quadric_comm₀ a b u v)
                rw [Category.assoc, Category.assoc, stdIn_pr_comp_pos, Category.comp_id,
                  ← Category.assoc, ← Category.assoc, stdPr_in_comp_neg, Category.id_comp] at h
                exact h.symm
              comm₁ := by
                have h := congrArg (fun k ↦ biprod.lift stdPr0 stdPr1 ≫ k ≫
                  biprod.lift stdPr0 (-stdPr1)) (rankOne_quadric_comm₁ a b u v)
                rw [Category.assoc, Category.assoc, stdIn_pr_comp_neg, Category.comp_id,
                  ← Category.assoc, ← Category.assoc, stdPr_in_comp_pos, Category.id_comp] at h
                exact h.symm }⟩
    hom_inv_id := ObjectProperty.hom_ext _
      (TauCeti.CurvedDuplex.Hom.ext stdIn_pr_comp_neg stdIn_pr_comp_pos)
    inv_hom_id := ObjectProperty.hom_ext _
      (TauCeti.CurvedDuplex.Hom.ext stdPr_in_comp_neg stdPr_in_comp_pos) }

/-- Even forward component of `knorrerEvenSplitRankOneIsoTwoByTwoQuadric`. -/
theorem knorrerEvenSplitRankOneIsoTwoByTwoQuadric_hom_f₀ (a b u v : S) (x : S) :
    (biprod.inl ≫ (knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).hom.hom.f₀).hom.hom x =
      ![x, 0] ∧
    (biprod.inr ≫ (knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).hom.hom.f₀).hom.hom x =
      ![0, -x] :=
  ⟨by change (biprod.inl ≫ biprod.desc stdIn0 (-stdIn1)).hom.hom x = ![x, 0]
      rw [biprod.inl_desc]; rfl,
   by change (biprod.inr ≫ biprod.desc stdIn0 (-stdIn1)).hom.hom x = ![0, -x]
      rw [biprod.inr_desc]; ext i; fin_cases i <;> simp [stdIn1]⟩

/-- Odd forward component of `knorrerEvenSplitRankOneIsoTwoByTwoQuadric`. -/
theorem knorrerEvenSplitRankOneIsoTwoByTwoQuadric_hom_f₁ (a b u v : S) (x : S) :
    (biprod.inl ≫ (knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).hom.hom.f₁).hom.hom x =
      ![x, 0] ∧
    (biprod.inr ≫ (knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).hom.hom.f₁).hom.hom x =
      ![0, x] :=
  ⟨by change (biprod.inl ≫ biprod.desc stdIn0 stdIn1).hom.hom x = ![x, 0]
      rw [biprod.inl_desc]; rfl,
   by change (biprod.inr ≫ biprod.desc stdIn0 stdIn1).hom.hom x = ![0, x]
      rw [biprod.inr_desc]; rfl⟩

/-- Even inverse component of `knorrerEvenSplitRankOneIsoTwoByTwoQuadric`. -/
theorem knorrerEvenSplitRankOneIsoTwoByTwoQuadric_inv_f₀ (a b u v : S) (x : Fin 2 → S) :
    ((knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).inv.hom.f₀ ≫ biprod.fst).hom.hom x =
      x 0 ∧
    ((knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).inv.hom.f₀ ≫ biprod.snd).hom.hom x =
      -x 1 :=
  ⟨by change (biprod.lift stdPr0 (-stdPr1) ≫ biprod.fst).hom.hom x = x 0
      rw [biprod.lift_fst]; rfl,
   by change (biprod.lift stdPr0 (-stdPr1) ≫ biprod.snd).hom.hom x = -x 1
      rw [biprod.lift_snd]; rfl⟩

/-- Odd inverse component of `knorrerEvenSplitRankOneIsoTwoByTwoQuadric`. -/
theorem knorrerEvenSplitRankOneIsoTwoByTwoQuadric_inv_f₁ (a b u v : S) (x : Fin 2 → S) :
    ((knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).inv.hom.f₁ ≫ biprod.fst).hom.hom x =
      x 0 ∧
    ((knorrerEvenSplitRankOneIsoTwoByTwoQuadric a b u v).inv.hom.f₁ ≫ biprod.snd).hom.hom x =
      x 1 :=
  ⟨by change (biprod.lift stdPr0 stdPr1 ≫ biprod.fst).hom.hom x = x 0
      rw [biprod.lift_fst]; rfl,
   by change (biprod.lift stdPr0 stdPr1 ≫ biprod.snd).hom.hom x = x 1
      rw [biprod.lift_snd]; rfl⟩

/-- The linear form `(s, t) ↦ b * s + u * t` mapping `S²` onto `(b, u)`. -/
def twoByTwoQuadricEvenForm (b u : S) : (Fin 2 → S) →ₗ[S] S where
  toFun x := b * x 0 + u * x 1
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The linear form `(s, t) ↦ a * s - u * t` mapping `S²` onto `(a, u)`. -/
def twoByTwoQuadricOddForm (a u : S) : (Fin 2 → S) →ₗ[S] S where
  toFun x := a * x 0 - u * x 1
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem twoByTwoQuadricEvenForm_apply (b u : S) (x : Fin 2 → S) :
    twoByTwoQuadricEvenForm b u x = b * x 0 + u * x 1 := by rfl

@[simp] theorem twoByTwoQuadricOddForm_apply (a u : S) (x : Fin 2 → S) :
    twoByTwoQuadricOddForm a u x = a * x 0 - u * x 1 := by rfl

/-- Annihilation identity: `evenForm b u (d₀ x) = (a * b + u * v) * x 0`. -/
theorem twoByTwoQuadricFactorization_evenForm_comp_d₀ (a b u v : S) (x : Fin 2 → S) :
    twoByTwoQuadricEvenForm b u
      ((twoByTwoQuadricFactorization a b u v).obj.d₀.hom.hom x) = (a * b + u * v) * x 0 := by
  simp only [twoByTwoQuadricFactorization_d₀_apply, twoByTwoQuadricEvenForm_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Annihilation identity: `oddForm a u (d₁ x) = (a * b + u * v) * x 0`. -/
theorem twoByTwoQuadricFactorization_oddForm_comp_d₁ (a b u v : S) (x : Fin 2 → S) :
    twoByTwoQuadricOddForm a u
      ((twoByTwoQuadricFactorization a b u v).obj.d₁.hom.hom x) = (a * b + u * v) * x 0 := by
  simp only [twoByTwoQuadricFactorization_d₁_apply, twoByTwoQuadricOddForm_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- The range of `twoByTwoQuadricEvenForm b u` is the ideal `(b, u)`. -/
theorem twoByTwoQuadricFactorization_range_evenForm (b u : S) :
    LinearMap.range (twoByTwoQuadricEvenForm b u) =
      Ideal.span ({b, u} : Set S) := by
  ext r; rw [LinearMap.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ Ideal.add_mem _
    (Ideal.mul_mem_right (x 0) _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right (x 1) _ (Ideal.subset_span (by simp))), fun hr ↦ ?_⟩
  obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hr
  exact ⟨![s, t], by simp [mul_comm]⟩

/-- The range of `twoByTwoQuadricOddForm a u` is the ideal `(a, u)`. -/
theorem twoByTwoQuadricFactorization_range_oddForm (a u : S) :
    LinearMap.range (twoByTwoQuadricOddForm a u) =
      Ideal.span ({a, u} : Set S) := by
  ext r; rw [LinearMap.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ Ideal.sub_mem _
    (Ideal.mul_mem_right (x 0) _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right (x 1) _ (Ideal.subset_span (by simp))), fun hr ↦ ?_⟩
  obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.mp hr
  exact ⟨![s, -t], by simp; ring⟩

private theorem isSMulRegular_pair_components {u a b : S}
    (hreg : RingTheory.Sequence.IsWeaklyRegular S [u, a * b]) :
    IsSMulRegular S u ∧
    (∀ z : S, a * z ∈ Ideal.span ({u} : Set S) → z ∈ Ideal.span ({u} : Set S)) ∧
    (∀ z : S, b * z ∈ Ideal.span ({u} : Set S) → z ∈ Ideal.span ({u} : Set S)) := by
  have hu : IsSMulRegular S u :=
    (RingTheory.Sequence.isWeaklyRegular_cons_iff S u [a * b]).mp hreg |>.1
  have hab_smul : IsSMulRegular (S ⧸ Ideal.ofList [u]) (a * b) :=
    isSMulRegular_quotient_of_append_singleton [u] hreg
  rw [Ideal.ofList_singleton] at hab_smul
  have hab := Ideal.isSMulRegular_quotient_iff.mp hab_smul
  refine ⟨hu, fun z hz ↦ hab z ?_, fun z hz ↦ hab z ?_⟩
  · simpa only [mul_assoc, mul_left_comm] using Ideal.mul_mem_left _ b hz
  · simpa only [mul_assoc] using Ideal.mul_mem_left _ a hz

/-- Ideal-presentation exactness for the even differential of `twoByTwoQuadricFactorization`:
when `[u, a * b]` is weakly regular, `S² --d₀--> S² --evenForm mod (w)--> S / (w)` is exact. -/
theorem twoByTwoQuadricFactorization_exact_evenForm_of_regularSequence
    {a b u v : S} (hreg : RingTheory.Sequence.IsWeaklyRegular S [u, a * b]) :
    Function.Exact
      (twoByTwoQuadricFactorization a b u v).obj.d₀.hom.hom
      ((Ideal.span ({a * b + u * v} : Set S)).mkQ.comp
        (twoByTwoQuadricEvenForm b u)) := by
  obtain ⟨hu, _, hb⟩ := isSMulRegular_pair_components hreg
  intro (y : Fin 2 → S)
  constructor
  · intro hy
    change (Ideal.span ({a * b + u * v} : Set S)).mkQ
      (twoByTwoQuadricEvenForm b u y) = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hy
    obtain ⟨x₀, hx₀⟩ := hy
    have hrel : b * (y 0 - a * x₀) = u * (v * x₀ - y 1) := by
      have h1 : b * y 0 + u * y 1 = (a * b + u * v) * x₀ := hx₀; linear_combination h1
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
      (hb _ (by rw [hrel, Ideal.mem_span_singleton]; exact ⟨v * x₀ - y 1, rfl⟩))
    have hy0 : y 0 = a * x₀ - u * (-k) := by linear_combination hk
    have hy1 : y 1 = v * x₀ + b * (-k) :=
      (hu (show u * (v * x₀ + b * (-k)) = u * y 1 by linear_combination -hrel + b * hk)).symm
    refine ⟨![x₀, -k], funext fun i ↦ ?_⟩
    change ((!![a, -u; v, b] : Matrix (Fin 2) (Fin 2) S).mulVec ![x₀, -k]) i = y i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hy0
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hy1
  · rintro ⟨(x : Fin 2 → S), rfl⟩
    change (Ideal.span ({a * b + u * v} : Set S)).mkQ
      (twoByTwoQuadricEvenForm b u
        ((twoByTwoQuadricFactorization a b u v).obj.d₀.hom.hom x)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      twoByTwoQuadricFactorization_evenForm_comp_d₀, Ideal.mem_span_singleton]
    exact ⟨x 0, rfl⟩

/-- Ideal-presentation exactness for the odd differential of `twoByTwoQuadricFactorization`:
when `[u, a * b]` is weakly regular, `S² --d₁--> S² --oddForm mod (w)--> S / (w)` is exact. -/
theorem twoByTwoQuadricFactorization_exact_oddForm_of_regularSequence
    {a b u v : S} (hreg : RingTheory.Sequence.IsWeaklyRegular S [u, a * b]) :
    Function.Exact
      (twoByTwoQuadricFactorization a b u v).obj.d₁.hom.hom
      ((Ideal.span ({a * b + u * v} : Set S)).mkQ.comp
        (twoByTwoQuadricOddForm a u)) := by
  obtain ⟨hu, ha, _⟩ := isSMulRegular_pair_components hreg
  intro (y : Fin 2 → S)
  constructor
  · intro hy
    change (Ideal.span ({a * b + u * v} : Set S)).mkQ
      (twoByTwoQuadricOddForm a u y) = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hy
    obtain ⟨x₀, hx₀⟩ := hy
    have hrel : a * (y 0 - b * x₀) = u * (v * x₀ + y 1) := by
      have h1 : a * y 0 - u * y 1 = (a * b + u * v) * x₀ := hx₀; linear_combination h1
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
      (ha _ (by rw [hrel, Ideal.mem_span_singleton]; exact ⟨v * x₀ + y 1, rfl⟩))
    have hy0 : y 0 = b * x₀ + u * k := by linear_combination hk
    have hy1 : y 1 = -v * x₀ + a * k :=
      (hu (show u * (-v * x₀ + a * k) = u * y 1 by linear_combination hrel - a * hk)).symm
    refine ⟨![x₀, k], funext fun i ↦ ?_⟩
    change ((!![b, u; -v, a] : Matrix (Fin 2) (Fin 2) S).mulVec ![x₀, k]) i = y i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hy0
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hy1
  · rintro ⟨(x : Fin 2 → S), rfl⟩
    change (Ideal.span ({a * b + u * v} : Set S)).mkQ
      (twoByTwoQuadricOddForm a u
        ((twoByTwoQuadricFactorization a b u v).obj.d₁.hom.hom x)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      twoByTwoQuadricFactorization_oddForm_comp_d₁, Ideal.mem_span_singleton]
    exact ⟨x 0, rfl⟩

end AdjugateAndQuadric

/-! ### Section 5: Concrete quadratic hypersurface and linkage witnesses -/

section ConcreteWitnesses

private noncomputable def killVar2 : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.aeval (fun i : Fin 4 ↦ if i = 2 then 0 else MvPolynomial.X i)

private theorem sub_killVar2_mem_span (p : MvPolynomial (Fin 4) ℤ) :
    p - killVar2 p ∈ Ideal.span ({MvPolynomial.X (2 : Fin 4)} : Set (MvPolynomial (Fin 4) ℤ)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [killVar2]
  | add p q hp hq =>
    simpa only [map_add, add_sub_add_comm] using Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    by_cases hi : i = 2
    · subst hi; simp only [map_mul, killVar2, MvPolynomial.aeval_X, ↓reduceIte, mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
    · have hkx : killVar2 (MvPolynomial.X i) = MvPolynomial.X i := by simp [killVar2, hi]
      simpa only [map_mul, hkx, sub_mul] using Ideal.mul_mem_right _ _ hp

/-- The sequence `[X 2, X 0 * X 1]` is weakly regular in `ℤ[X₀, X₁, X₂, X₃]`. -/
theorem quadricThreefold_isWeaklyRegular :
    RingTheory.Sequence.IsWeaklyRegular (R := MvPolynomial (Fin 4) ℤ) (MvPolynomial (Fin 4) ℤ)
      [MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 1] := by
  rw [show ([MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 1] : List (MvPolynomial (Fin 4) ℤ))
      = [MvPolynomial.X 2] ++ [MvPolynomial.X 0 * MvPolynomial.X 1] from rfl,
    RingTheory.Sequence.isWeaklyRegular_append_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨fun _ _ hxy ↦ mul_left_cancel₀ (MvPolynomial.X_ne_zero (2 : Fin 4)) hxy, ?_⟩
  rw [Ideal.ofList_singleton, ideal_smul_top_eq_self, Ideal.isSMulRegular_quotient_iff]
  intro p hp
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
  have h0 : killVar2 ((MvPolynomial.X 0 * MvPolynomial.X 1) * p) = 0 := by
    rw [hq, map_mul]; simp [killVar2]
  have h1 : (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X (1 : Fin 4)) * killVar2 p = 0 := by
    simpa [killVar2] using h0
  have hkp : killVar2 p = 0 := (mul_eq_zero.mp h1).resolve_left
    (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
  simpa only [hkp, sub_zero] using sub_killVar2_mem_span p

/-- Over the 3-fold quadric ordinary double point `w = X₀ X₁ + X₂ X₃` in `ℤ[X₀, X₁, X₂, X₃]`,
the planes `(X₀, X₂)` and `(X₁, X₂)` are algebraically linked modulo `(w, X₂)`. -/
theorem quadricThreefold_linkedIdeals :
    (Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3,
        MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ))).IsLinkedMod
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ)))
      (Ideal.span ({MvPolynomial.X 1, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ))) :=
  (isLinkedMod_quadric_section_of_regularSequence rfl quadricThreefold_isWeaklyRegular).2.1

/-- Combined positive witness on the 3-fold ordinary double point `w = X₀ X₁ + X₂ X₃`. -/
theorem quadricThreefold_factorization_linked_witness :
    let w : MvPolynomial (Fin 4) ℤ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3
    let M := twoByTwoQuadricFactorization
      (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℤ)
      (MvPolynomial.X (1 : Fin 4)) (MvPolynomial.X (2 : Fin 4)) (MvPolynomial.X (3 : Fin 4))
    (M.obj.d₀ ≫ M.obj.d₁ = w • 𝟙 M.obj.X₀) ∧
    (Ideal.span ({w, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ))).IsLinkedMod
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ)))
      (Ideal.span ({MvPolynomial.X 1, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ))) ∧
    Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ)) ≠
      Ideal.span ({MvPolynomial.X 1, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ)) := by
  refine ⟨(twoByTwoQuadricFactorization (S := MvPolynomial (Fin 4) ℤ) _ _ _ _).obj.d₀_comp_d₁,
    quadricThreefold_linkedIdeals, ?_⟩
  intro heq
  have hmem : MvPolynomial.X (1 : Fin 4) ∈
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 2} : Set (MvPolynomial (Fin 4) ℤ)) := by
    rw [heq]; exact Ideal.subset_span (by simp)
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hmem
  have heval := congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → ℤ)) hpq
  simp only [map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero] at heval
  omega

open scoped Pointwise in
private theorem isCohenMacaulay_quotient_span_singleton {T : Type*} [CommRing T]
    [IsRegularLocalRing T] (f : T) [IsLocalRing (T ⧸ Ideal.span {f})] :
    TauCeti.Ring.IsCohenMacaulay (T ⧸ Ideal.span {f}) := by
  have hf : ¬ IsUnit f := fun hu ↦ by
    have htop : Ideal.span {f} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
    have : Subsingleton (T ⧸ Ideal.span {f}) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact false_of_nontrivial_of_subsingleton (T ⧸ Ideal.span {f})
  have hcmT : Module.IsCohenMacaulay T T := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hself : Module.IsCohenMacaulay (T ⧸ Ideal.span {f}) (T ⧸ Ideal.span {f}) := by
    by_cases hf0 : f = 0
    · subst hf0
      let e0 : T ≃+* (T ⧸ Ideal.span {(0 : T)}) :=
        ((Ideal.quotEquivOfEq (Ideal.span_singleton_eq_bot.mpr rfl)).trans
          (RingEquiv.quotientBot T)).symm
      exact e0.isCohenMacaulay_self_iff.mp hcmT
    · have hreg : IsSMulRegular T f := IsSMulRegular.of_ne_zero hf0
      have hf_max : f ∈ IsLocalRing.maximalIdeal T :=
        (IsLocalRing.mem_maximalIdeal f).mpr (mem_nonunits_iff.mpr hf)
      have hquot : Module.IsCohenMacaulay T (QuotSMulTop f T) :=
        (Module.isCohenMacaulay_quotSMulTop_iff hreg hf_max).mpr hcmT
      have hspan : f • (⊤ : Submodule T T) = Ideal.span {f} := by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
      have hmodT : Module.IsCohenMacaulay T (T ⧸ Ideal.span {f}) :=
        (Submodule.quotEquivOfEq _ _ hspan).isCohenMacaulay_iff.mp hquot
      exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        Ideal.Quotient.mk_surjective).mp hmodT
  exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hself

private theorem isRegularLocalRing_mvPowerSeries_fin_two_rat :
    IsRegularLocalRing (MvPowerSeries (Fin 2) ℚ) := by
  have : IsRegularLocalRing (MvPowerSeries (Fin 0) ℚ) :=
    IsRegularLocalRing.of_ringEquiv
      (MvPowerSeries.isEmptyEquiv (Fin 0) ℚ).toRingEquiv.symm
  have : IsRegularLocalRing (MvPowerSeries (Fin 1) ℚ) :=
    IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv ℚ 0).toRingEquiv.symm
  exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv ℚ 1).toRingEquiv.symm

private theorem nodalQuotient_isCohenMacaulay_rat :
    TauCeti.Ring.IsCohenMacaulay
      (MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span ({MvPowerSeries.X 0 * MvPowerSeries.X 1} :
          Set (MvPowerSeries (Fin 2) ℚ))) := by
  have : IsRegularLocalRing (MvPowerSeries (Fin 2) ℚ) :=
    isRegularLocalRing_mvPowerSeries_fin_two_rat
  let w : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * MvPowerSeries.X 1
  have hnot : ¬ IsUnit w := fun hu ↦ by
    have h0 : MvPowerSeries.constantCoeff w = 0 := by
      simp [w, MvPowerSeries.constantCoeff_X]
    have hu0 : IsUnit (MvPowerSeries.constantCoeff w) :=
      hu.map (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ))
    rw [h0] at hu0
    exact not_isUnit_zero hu0
  have hne : Ideal.span {w} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hnot
  have : Nontrivial (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w}) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {w}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {w})) Ideal.Quotient.mk_surjective
  exact isCohenMacaulay_quotient_span_singleton w

/-- Nodal formal power series hypersurface witness over `ℚ⟦X₀, X₁⟧`: the nodal quotient is
Cohen–Macaulay, `(X₀)` and `(X₁)` are linked modulo `(X₀ X₁)`, and `(X₀) ≠ (X₁)`. -/
theorem nodalPowerSeries_isCohenMacaulay_and_linked :
    TauCeti.Ring.IsCohenMacaulay
      (MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span ({MvPowerSeries.X 0 * MvPowerSeries.X 1} :
          Set (MvPowerSeries (Fin 2) ℚ))) ∧
    (Ideal.span ({MvPowerSeries.X 0 * MvPowerSeries.X 1} :
        Set (MvPowerSeries (Fin 2) ℚ))).IsLinkedMod
      (Ideal.span ({MvPowerSeries.X 0} : Set (MvPowerSeries (Fin 2) ℚ)))
      (Ideal.span ({MvPowerSeries.X 1} : Set (MvPowerSeries (Fin 2) ℚ))) ∧
    Ideal.span ({MvPowerSeries.X 0} : Set (MvPowerSeries (Fin 2) ℚ)) ≠
      Ideal.span ({MvPowerSeries.X 1} : Set (MvPowerSeries (Fin 2) ℚ)) := by
  have hx_ne : ∀ i : Fin 2, (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) ≠ 0 := fun i h ↦ by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
    simp [MvPowerSeries.coeff_X] at hc
  have hnz : (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2) :
      MvPowerSeries (Fin 2) ℚ) ∈ nonZeroDivisors (MvPowerSeries (Fin 2) ℚ) :=
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (hx_ne 0) (hx_ne 1))
  refine ⟨nodalQuotient_isCohenMacaulay_rat,
    rankOneFactorization_linkedIdeals rfl hnz, ?_⟩
  intro heq
  have hmem : (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ) ∈
      Ideal.span ({MvPowerSeries.X 0} : Set (MvPowerSeries (Fin 2) ℚ)) := by
    rw [heq]; exact Ideal.subset_span rfl
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp hmem
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)) hf
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_mul] at hc
  have hsum : ∑ p ∈ Finset.antidiagonal (Finsupp.single (1 : Fin 2) 1),
      MvPowerSeries.coeff p.1 (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) *
      MvPowerSeries.coeff p.2 f = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ Finsupp.single (0 : Fin 2) 1 := fun hEq ↦ by
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) hp; rw [hEq] at h0; simp at h0
    simp [MvPowerSeries.coeff_X, hp1]
  rw [hsum] at hc; norm_num at hc

/-- Artinian Gorenstein self-linkage witness on `ZMod 4`: `(2)` is self-linked modulo `⊥` and
satisfies `(2)^2 = ⊥`. -/
theorem zmod4_selfLinked_and_sq_bot :
    (⊥ : Ideal (ZMod 4)).IsLinkedMod
      (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))
      (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) ∧
    (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) ^ 2 = ⊥ :=
  ⟨ZMod.isLinkedMod_bot_span_two_zmod4,
   le_bot_iff.mp (selfLinked_sq_le ZMod.isLinkedMod_bot_span_two_zmod4)⟩

/-- Negative sharpness witness over `ℤ`: `(4)` does not link `(2)` to `(4)`. -/
theorem int_not_isLinkedMod_span_four_span_two_span_four :
    ¬ (Ideal.span ({(4 : ℤ)} : Set ℤ)).IsLinkedMod
      (Ideal.span ({(2 : ℤ)} : Set ℤ)) (Ideal.span ({(4 : ℤ)} : Set ℤ)) := by
  intro hlink
  have h2 : (2 : ℤ) ∈ (Ideal.span ({(4 : ℤ)} : Set ℤ)).colon
      (Ideal.span ({(2 : ℤ)} : Set ℤ)) :=
    Ideal.mem_colon_set_iff.mpr fun y hy ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hy
      exact Ideal.mem_span_singleton.mpr ⟨k, by ring⟩
  rw [← hlink.eq_colon_left] at h2
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2
  omega

end ConcreteWitnesses

end RingTheory.MatrixFactorizationInterop
