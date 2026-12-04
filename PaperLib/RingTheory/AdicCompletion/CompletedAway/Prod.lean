/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.AdicCompletion.CompletedAway.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# Binary Products and Closed/Clopen Idempotent Completed Localizations

For complete adic rings `A` and `B` (`TauCeti.IsAdicRing`), this module develops the topology of
principal ideals `(1 - e) A` attached to idempotents `e ∈ A` (always closed, and clopen iff
`A ⧸ (1 - e) A` is discrete), the homeomorphic `A`-algebra isomorphism
`CompletedAway A e ≃ₐ[A] A ⧸ Ideal.span {1 - e}`
(`PaperLib.AdicRing.CompletedAway.idempotentAlgEquiv`), the binary product distributivity
homeomorphic `(A × B)`-algebra isomorphism
`CompletedAway (A × B) (f, g) ≃ₐ[A × B] CompletedAway A f × CompletedAway B g`
(`PaperLib.AdicRing.CompletedAway.prodAlgEquiv`), and the `ℤ_[2]` counterexample showing that
`(1 - e) A` need not be open
(`PaperLib.AdicRing.CompletedAway.not_isOpen_span_one_sub_one_padicInt_two`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AdicRing.CompletedAway.idempotentAlgEquiv`: canonical homeomorphic `A`-algebra
  isomorphism `CompletedAway A e ≃ₐ[A] A ⧸ Ideal.span {1 - e}` for an idempotent `e ∈ A`.
* `PaperLib.AdicRing.CompletedAway.instIsAdicRingProd`: scoped complete adic ring structure on
  the binary direct product `A × B`.
* `PaperLib.AdicRing.CompletedAway.prodAlgEquiv`: canonical homeomorphic `(A × B)`-algebra
  isomorphism `CompletedAway (A × B) (f, g) ≃ₐ[A × B] CompletedAway A f × CompletedAway B g`.

## Main results

* `PaperLib.AdicRing.CompletedAway.isClosed_span_one_sub_of_isIdempotentElem`,
  `PaperLib.AdicRing.CompletedAway.isOpen_span_one_sub_iff_isClopen`,
  `PaperLib.AdicRing.CompletedAway.isClopen_span_one_sub_iff_discreteTopology_quotient`,
  `PaperLib.AdicRing.CompletedAway.isClopen_span_one_sub_iff_of_isIdempotentElem`,
  `PaperLib.AdicRing.CompletedAway.isClopen_span_one_sub_iff_exists_pow_le`,
  `PaperLib.AdicRing.CompletedAway.isClopen_span_one_sub_iff_le_of_isReduced`: topological
  characterizations of closed and clopen idempotent ideals `(1 - e) A`.
* `PaperLib.AdicRing.CompletedAway.idempotentAlgEquiv_algebraMap`,
  `PaperLib.AdicRing.CompletedAway.idempotentAlgEquiv_symm_mk`,
  `PaperLib.AdicRing.CompletedAway.isHomeomorph_idempotentAlgEquiv`: evaluation formulas and
  homeomorphism property of `idempotentAlgEquiv`.
* `PaperLib.AdicRing.CompletedAway.prodAlgEquiv_def`,
  `PaperLib.AdicRing.CompletedAway.prodAlgEquiv_algebraMap`,
  `PaperLib.AdicRing.CompletedAway.prodAlgEquiv_symm_algebraMap`,
  `PaperLib.AdicRing.CompletedAway.isHomeomorph_prodAlgEquiv`: universal-lift characterization,
  evaluation formulas, and homeomorphism property of `prodAlgEquiv`.
* `PaperLib.AdicRing.CompletedAway.not_isOpen_span_one_sub_one_padicInt_two`: counterexample on
  `ℤ_[2]` separating closedness of `(1 - e) A` from openness.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. 0,
  §7.6; Ch. I, §10.1, ISBN 978-3-540-05113-8.
* [N. Bourbaki, *Commutative Algebra, Chapters 1--7*][bourbaki1989b] (1989), Elements of
  Mathematics, Springer-Verlag, Berlin, Ch. III, §2, ISBN 3-540-19371-5.

## Tags

adic ring, completed localization, idempotent, direct product, formal spectrum
-/

public section

open Filter Topology TauCeti
open scoped _root_.AdicRing.CompletedAway
open TauCeti.AdicRing (CompletedAway)
open TauCeti.AdicRing.CompletedAway
open _root_.AdicRing.CompletedAway (algebraMap_prod_apply continuous_liftAdic
  continuous_mapOfIsUnit liftAdic liftAdic_algebraMap mapOfIsUnit mapOfIsUnit_algebraMap)

namespace PaperLib.AdicRing.CompletedAway

/-! ### 1. Binary direct products and closed/clopen idempotent localizations -/
section IdempotentAndProd

/-- In any Hausdorff topological commutative ring `A`, the principal ideal `(1 - e) A` attached to
an idempotent `e ∈ A` is closed, being the kernel of multiplication by `e`. -/
theorem isClosed_span_one_sub_of_isIdempotentElem {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] {e : A} (he : IsIdempotentElem e) :
    IsClosed ((Ideal.span {1 - e} : Ideal A) : Set A) := by
  rw [← he.ker_toSpanSingleton_eq_span]
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const)

section IdempotentAdic
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- For an idempotent `e ∈ A` of a complete adic ring `A`, `(1 - e) A` is open iff it is clopen. -/
theorem isOpen_span_one_sub_iff_isClopen {e : A} (he : IsIdempotentElem e) :
    IsOpen ((Ideal.span {1 - e} : Ideal A) : Set A) ↔
      IsClopen ((Ideal.span {1 - e} : Ideal A) : Set A) :=
  ⟨fun h ↦ ⟨isClosed_span_one_sub_of_isIdempotentElem he, h⟩, IsClopen.isOpen⟩

/-- For an idempotent `e ∈ A`, `(1 - e) A` is clopen iff `A ⧸ Ideal.span {1 - e}` is discrete. -/
theorem isClopen_span_one_sub_iff_discreteTopology_quotient {e : A} (he : IsIdempotentElem e) :
    IsClopen ((Ideal.span {1 - e} : Ideal A) : Set A) ↔
      DiscreteTopology (A ⧸ Ideal.span {1 - e}) :=
  ⟨fun h ↦ QuotientAddGroup.discreteTopology_iff.mpr h.2,
    fun h ↦ ⟨isClosed_span_one_sub_of_isIdempotentElem he,
      QuotientAddGroup.discreteTopology_iff.mp h⟩⟩

/-- For an idempotent `e ∈ A`, `(1 - e) A` is clopen iff
`IsAdicRing.ideal A ≤ (Ideal.span {1 - e}).radical`. -/
theorem isClopen_span_one_sub_iff_of_isIdempotentElem {e : A} (he : IsIdempotentElem e) :
    IsClopen ((Ideal.span {1 - e} : Ideal A) : Set A) ↔
      IsAdicRing.ideal A ≤ (Ideal.span {1 - e}).radical := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨isClosed_span_one_sub_of_isIdempotentElem he, ?_⟩⟩
  · obtain ⟨n, -, hn⟩ := (IsAdicRing.ideal_spec A).2.1.hasBasis_nhds_zero.mem_iff.mp
      (h.2.mem_nhds (zero_mem _))
    exact fun x hx ↦ ⟨n, hn (Ideal.pow_mem_pow hx n)⟩
  · obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsAdicRing.ideal_spec A).1
    exact AddSubgroup.isOpen_mono (H₁ := (IsAdicRing.ideal A ^ n).toAddSubgroup)
      (H₂ := (Ideal.span {1 - e}).toAddSubgroup) hn ((IsAdicRing.ideal_spec A).2.1.isOpen_pow n)

/-- For an idempotent `e ∈ A`, `(1 - e) A` is clopen iff some positive power
`IsAdicRing.ideal A ^ n` (`n ≥ 1`) lies in `Ideal.span {1 - e}`. -/
theorem isClopen_span_one_sub_iff_exists_pow_le {e : A} (he : IsIdempotentElem e) :
    IsClopen ((Ideal.span {1 - e} : Ideal A) : Set A) ↔
      ∃ n ≥ 1, IsAdicRing.ideal A ^ n ≤ Ideal.span {1 - e} := by
  rw [isClopen_span_one_sub_iff_of_isIdempotentElem he]
  refine ⟨fun h ↦ ?_, fun ⟨n, _, hn⟩ x hx ↦ ⟨n, hn (Ideal.pow_mem_pow hx n)⟩⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsAdicRing.ideal_spec A).1
  exact ⟨k + 1, Nat.le_add_left 1 k, (Ideal.pow_le_pow_right k.le_succ).trans hk⟩

/-- Over a reduced complete adic ring `A`, `(1 - e) A` is clopen iff
`IsAdicRing.ideal A ≤ Ideal.span {1 - e}`. -/
theorem isClopen_span_one_sub_iff_le_of_isReduced [IsReduced A] {e : A}
    (he : IsIdempotentElem e) :
    IsClopen ((Ideal.span {1 - e} : Ideal A) : Set A) ↔
      IsAdicRing.ideal A ≤ Ideal.span {1 - e} := by
  have hrad : (Ideal.span {1 - e}).radical = Ideal.span {1 - e} := by
    refine le_antisymm (fun a ⟨n, hn⟩ ↦ ?_) Ideal.le_radical
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hn
    have hea : e * a = 0 := IsNilpotent.eq_zero ⟨n + 1, by
      calc (e * a) ^ (n + 1) = e ^ (n + 1) * (a ^ n * a) := by ring
        _ = e * ((1 - e) * b * a) := by rw [he.pow_succ_eq, hb]
        _ = (e - e * e) * (b * a) := by ring
        _ = 0 := by rw [he.eq, sub_self, zero_mul]⟩
    exact Ideal.mem_span_singleton.mpr ⟨a, by calc a = (1 - e) * a + e * a := by ring
      _ = (1 - e) * a := by rw [hea, add_zero]⟩
  rw [isClopen_span_one_sub_iff_of_isIdempotentElem he, hrad]

private noncomputable def idempotentToAlg {e : A} (he : IsIdempotentElem e) :
    CompletedAway A e →ₐ[A] A ⧸ Ideal.span {1 - e} :=
  have _ : IsClosed ((Ideal.span {1 - e} : Ideal A) : Set A) :=
    isClosed_span_one_sub_of_isIdempotentElem he
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {1 - e}) e) :=
    (TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self e).symm ▸ isUnit_one
  { toRingHom := liftAdic (Ideal.Quotient.mk _) continuous_quotient_mk' hu
    commutes' := liftAdic_algebraMap _ _ _ }

private theorem continuous_idempotentToAlg {e : A} (he : IsIdempotentElem e) :
    Continuous (idempotentToAlg he) :=
  have _ : IsClosed ((Ideal.span {1 - e} : Ideal A) : Set A) :=
    isClosed_span_one_sub_of_isIdempotentElem he
  continuous_liftAdic (Ideal.Quotient.mk _) continuous_quotient_mk' _

private noncomputable def idempotentInvAlg {e : A} (he : IsIdempotentElem e) :
    A ⧸ Ideal.span {1 - e} →ₐ[A] CompletedAway A e :=
  Ideal.Quotient.liftₐ (Ideal.span {1 - e}) (Algebra.ofId A (CompletedAway A e)) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have h1e : algebraMap A (CompletedAway A e) (1 - e) = 0 :=
      (isUnit_algebraMap_self A e).mul_left_cancel
        (by rw [mul_zero, ← RingHom.map_mul, mul_sub, mul_one, he.eq, sub_self, map_zero])
    rw [Algebra.ofId_apply, map_mul, h1e, zero_mul]

private theorem continuous_idempotentInvAlg {e : A} (he : IsIdempotentElem e) :
    Continuous (idempotentInvAlg he) :=
  continuous_coinduced_dom.mpr (continuous_algebraMap A e)

section IdemEquivAPI
variable {e : A} (he : IsIdempotentElem e)

/-- For any idempotent `e ∈ A`, `CompletedAway A e` is homeomorphically `A`-algebra isomorphic to
`A ⧸ Ideal.span {1 - e}`. -/
noncomputable def idempotentAlgEquiv : CompletedAway A e ≃ₐ[A] A ⧸ Ideal.span {1 - e} := by
  have _ : IsClosed ((Ideal.span {1 - e} : Ideal A) : Set A) :=
    isClosed_span_one_sub_of_isIdempotentElem he
  have _ : T2Space (CompletedAway A e) := IsAdicRing.t2Space (A := CompletedAway A e)
  exact AlgEquiv.ofAlgHom (idempotentToAlg he) (idempotentInvAlg he)
    (Ideal.Quotient.algHom_ext A (AlgHom.ext fun a ↦ (idempotentToAlg he).commutes a))
    (algHom_ext ((continuous_idempotentInvAlg he).comp (continuous_idempotentToAlg he))
      continuous_id)

/-- `idempotentAlgEquiv he` sends `algebraMap A (CompletedAway A e) a` to
`Ideal.Quotient.mk _ a`. -/
@[grind =] theorem idempotentAlgEquiv_algebraMap (a : A) :
    idempotentAlgEquiv he (algebraMap A (CompletedAway A e) a) =
      Ideal.Quotient.mk (Ideal.span {1 - e}) a :=
  (idempotentAlgEquiv he).commutes a

/-- `(idempotentAlgEquiv he).symm` sends `Ideal.Quotient.mk _ a` to the image of `a` in
`CompletedAway A e`. -/
@[simp, grind =] theorem idempotentAlgEquiv_symm_mk (a : A) :
    (idempotentAlgEquiv he).symm (Ideal.Quotient.mk (Ideal.span {1 - e}) a) =
      algebraMap A (CompletedAway A e) a := by
  rfl

/-- The idempotent completed-localization equivalence `idempotentAlgEquiv he` is a homeomorphism. -/
theorem isHomeomorph_idempotentAlgEquiv : IsHomeomorph (idempotentAlgEquiv he) :=
  (idempotentAlgEquiv he).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_idempotentToAlg he, continuous_idempotentInvAlg he⟩
end IdemEquivAPI
end IdempotentAdic

section ProdCompletedAway
private theorem ideal_prod_mul_prod {R S : Type*} [Semiring R] [Semiring S]
    (I₁ I₂ : Ideal R) (J₁ J₂ : Ideal S) :
    I₁.prod J₁ * I₂.prod J₂ = (I₁ * I₂).prod (J₁ * J₂) := by
  refine le_antisymm (Ideal.mul_le.mpr fun x hx y hy ↦
    ⟨Ideal.mul_mem_mul ((Ideal.mem_prod _ _).mp hx).1 ((Ideal.mem_prod _ _).mp hy).1,
      Ideal.mul_mem_mul ((Ideal.mem_prod _ _).mp hx).2 ((Ideal.mem_prod _ _).mp hy).2⟩) ?_
  rintro ⟨r, s⟩ hp
  obtain ⟨hr, hs⟩ := (Ideal.mem_prod _ _).mp hp
  rw [show ((r, s) : R × S) = (r, 0) + (0, s) by ext <;> simp]
  refine add_mem ?_ ?_
  · refine Submodule.mul_induction_on
      (C := fun x ↦ ((x, (0 : S)) : R × S) ∈ I₁.prod J₁ * I₂.prod J₂) hr
      (fun a₁ ha₁ a₂ ha₂ ↦ ?_) fun x y hx hy ↦ ?_
    · rw [show ((a₁ * a₂, (0 : S)) : R × S) = (a₁, 0) * (a₂, 0) by ext <;> simp]
      exact Ideal.mul_mem_mul ⟨ha₁, J₁.zero_mem⟩ ⟨ha₂, J₂.zero_mem⟩
    · rw [show ((x + y, (0 : S)) : R × S) = (x, 0) + (y, 0) by ext <;> simp]
      exact add_mem hx hy
  · refine Submodule.mul_induction_on
      (C := fun y ↦ (((0 : R), y) : R × S) ∈ I₁.prod J₁ * I₂.prod J₂) hs
      (fun b₁ hb₁ b₂ hb₂ ↦ ?_) fun x y hx hy ↦ ?_
    · rw [show (((0 : R), b₁ * b₂) : R × S) = (0, b₁) * (0, b₂) by ext <;> simp]
      exact Ideal.mul_mem_mul ⟨I₁.zero_mem, hb₁⟩ ⟨I₂.zero_mem, hb₂⟩
    · rw [show (((0 : R), x + y) : R × S) = (0, x) + (0, y) by ext <;> simp]
      exact add_mem hx hy

private theorem ideal_prod_pow {R S : Type*} [CommSemiring R] [CommSemiring S]
    (I : Ideal R) (J : Ideal S) (n : ℕ) :
    I.prod J ^ n = (I ^ n).prod (J ^ n) := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, ideal_prod_mul_prod]

private theorem ideal_fg_prod {R S : Type*} [CommSemiring R] [CommSemiring S]
    {I : Ideal R} {J : Ideal S} (hI : I.FG) (hJ : J.FG) : (I.prod J).FG := by
  classical
  obtain ⟨G₁, rfl⟩ := hI
  obtain ⟨G₂, rfl⟩ := hJ
  let G : Finset (R × S) := G₁.image (·, (0 : S)) ∪ G₂.image ((0 : R), ·)
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h₁ | h₂
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h₁
      exact (Ideal.mem_prod _ _).mpr ⟨Ideal.subset_span hr, zero_mem _⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h₂
      exact (Ideal.mem_prod _ _).mpr ⟨zero_mem _, Ideal.subset_span hs⟩
  · rintro ⟨r, s⟩ hp
    obtain ⟨hr, hs⟩ := (Ideal.mem_prod _ _).mp hp
    rw [show ((r, s) : R × S) = (r, 0) + (0, s) by ext <;> simp]
    refine add_mem ?_ ?_
    · refine Submodule.span_induction
        (p := fun x _ ↦ ((x, (0 : S)) : R × S) ∈ Ideal.span (G : Set (R × S)))
        (fun a ha ↦ Ideal.subset_span <| Finset.mem_coe.mpr <|
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
        (zero_mem _)
        (fun a b _ _ ha hb ↦ by
          rw [show ((a + b, (0 : S)) : R × S) = (a, 0) + (b, 0) by ext <;> simp]
          exact add_mem ha hb)
        (fun c a _ ha ↦ by
          rw [show ((c • a, (0 : S)) : R × S) = (c, 0) * (a, 0) by ext <;> simp]
          exact Ideal.mul_mem_left _ (c, 0) ha) hr
    · refine Submodule.span_induction
        (p := fun y _ ↦ (((0 : R), y) : R × S) ∈ Ideal.span (G : Set (R × S)))
        (fun b hb ↦ Ideal.subset_span <| Finset.mem_coe.mpr <|
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
        (zero_mem _)
        (fun a b _ _ ha hb ↦ by
          rw [show (((0 : R), a + b) : R × S) = (0, a) + (0, b) by ext <;> simp]
          exact add_mem ha hb)
        (fun c b _ hb ↦ by
          rw [show (((0 : R), c • b) : R × S) = (0, c) * (0, b) by ext <;> simp]
          exact Ideal.mul_mem_left _ (0, c) hb) hs

private theorem isAdic_prod {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S]
    {I : Ideal R} {J : Ideal S} (hI : IsAdic I) (hJ : IsAdic J) :
    IsAdic (I.prod J) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := hJ ▸ J.nonarchimedean.toIsTopologicalRing
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun W hW ↦ ?_⟩
  · rw [ideal_prod_pow, Ideal.coe_prod]
    exact (hI.isOpen_pow n).prod (hJ.isOpen_pow n)
  · rw [nhds_prod_eq] at hW
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hW
    obtain ⟨m, -, hm⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hU
    obtain ⟨k, -, hk⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp hV
    refine ⟨max m k, ?_⟩
    rw [ideal_prod_pow, Ideal.coe_prod]
    exact (Set.prod_mono
      (Set.Subset.trans (Ideal.pow_le_pow_right (le_max_left m k)) hm)
      (Set.Subset.trans (Ideal.pow_le_pow_right (le_max_right m k)) hk)).trans hUV

private theorem isAdicComplete_prod {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (hA : IsAdicComplete I A) (hB : IsAdicComplete J B) :
    IsAdicComplete (I.prod J) (A × B) := by
  refine (isAdicComplete_iff (I.prod J) (A × B)).mpr ⟨?_, ?_⟩
  · have hHA := isHausdorff_iff.mp hA.toIsHausdorff
    have hHB := isHausdorff_iff.mp hB.toIsHausdorff
    simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hHA hHB
    rw [isHausdorff_iff]
    simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, ideal_prod_pow, Ideal.mem_prod]
    exact fun ⟨a, b⟩ hab ↦ Prod.ext (hHA a fun n ↦ (hab n).1) (hHB b fun n ↦ (hab n).2)
  · have hPA := isPrecomplete_iff.mp hA.toIsPrecomplete
    have hPB := isPrecomplete_iff.mp hB.toIsPrecomplete
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hPA hPB
    rw [isPrecomplete_iff]
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ideal_prod_pow, Ideal.mem_prod]
    intro fg hfg
    obtain ⟨LA, hLA⟩ := hPA (fun n ↦ (fg n).1) fun hmn ↦ (hfg hmn).1
    obtain ⟨LB, hLB⟩ := hPB (fun n ↦ (fg n).2) fun hmn ↦ (hfg hmn).2
    exact ⟨(LA, LB), fun n ↦ ⟨hLA n, hLB n⟩⟩

/-- Binary direct product `A × B` of complete adic rings is a complete adic ring. -/
scoped instance (priority := 90) instIsAdicRingProd
    {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B] :
    IsAdicRing (A × B) :=
  ⟨(IsAdicRing.ideal A).prod (IsAdicRing.ideal B),
    ideal_fg_prod (IsAdicRing.ideal_spec A).1 (IsAdicRing.ideal_spec B).1,
    isAdic_prod (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec B).2.1,
    isAdicComplete_prod (IsAdicRing.ideal_spec A).2.2 (IsAdicRing.ideal_spec B).2.2⟩

section LeftFactor
variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

private noncomputable abbrev sndIdemIdeal (f : A) (g : B) :
    Ideal (CompletedAway (A × B) (f, g)) :=
  Ideal.span {algebraMap (A × B) (CompletedAway (A × B) (f, g)) (0, 1)}

private theorem isClosed_sndIdemIdeal (f : A) (g : B) :
    IsClosed (sndIdemIdeal f g : Set (CompletedAway (A × B) (f, g))) := by
  let C := CompletedAway (A × B) (f, g); have _ : T2Space C := IsAdicRing.t2Space (A := C)
  have he1 : IsIdempotentElem (algebraMap (A × B) C (1, 0)) := by
    change _ * _ = _; rw [← map_mul]; congr 1; exact Prod.ext (one_mul 1) (zero_mul 0)
  have he2 : 1 - algebraMap (A × B) C (1, 0) = algebraMap (A × B) C (0, 1) := by
    rw [← map_one (algebraMap (A × B) C), ← map_sub]; congr 1; exact Prod.ext (sub_self 1) (by simp)
  change IsClosed ((Ideal.span {algebraMap (A × B) C (0, 1)} : Ideal C) : Set C)
  rw [← he2]; exact isClosed_span_one_sub_of_isIdempotentElem he1

attribute [local instance] isClosed_sndIdemIdeal

private noncomputable def leftQuotientLift (f : A) (g : B) :
    CompletedAway A f →+* CompletedAway (A × B) (f, g) ⧸ sndIdemIdeal f g :=
  let C := CompletedAway (A × B) (f, g)
  let j1 : A →+* C ⧸ sndIdemIdeal f g :=
    { toFun := fun a ↦ Ideal.Quotient.mk _ (algebraMap (A × B) C (a, 0))
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, ← map_one (algebraMap (A × B) C),
          ← map_sub, show ((1, (0 : B)) : A × B) - 1 = -(0, 1) from Prod.ext (by simp) (by simp),
          map_neg]; exact neg_mem (Ideal.mem_span_singleton_self _)
      map_mul' := fun _ _ ↦ by rw [← map_mul, ← map_mul]; congr 2; exact Prod.ext rfl (by simp)
      map_zero' := by rw [show ((0 : A), (0 : B)) = 0 from rfl, map_zero, map_zero]
      map_add' := fun _ _ ↦ by rw [← map_add, ← map_add]; congr 2; exact Prod.ext rfl (by simp) }
  have hj1_cont : Continuous j1 := continuous_quotient_mk'.comp
    ((continuous_algebraMap (A × B) (f, g)).comp (continuous_id.prodMk continuous_const))
  have hj1_unit : IsUnit (j1 f) := (Ideal.Quotient.eq.mpr (by
    rw [← map_sub, show ((f, (0 : B)) : A × B) - (f, g) = (0, -g) * (0, 1) from
      Prod.ext (by simp) (by simp), map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) :
      j1 f = Ideal.Quotient.mk _ (algebraMap (A × B) C (f, g))) ▸
    (isUnit_algebraMap_self (A × B) (f, g)).map _
  liftAdic j1 hj1_cont hj1_unit

private theorem continuous_leftQuotientLift (f : A) (g : B) : Continuous (leftQuotientLift f g) :=
  continuous_liftAdic _ _ _

private theorem leftQuotientLift_algebraMap (f : A) (g : B) (a : A) :
    leftQuotientLift f g (algebraMap A (CompletedAway A f) a) =
      Ideal.Quotient.mk _ (algebraMap (A × B) (CompletedAway (A × B) (f, g)) (a, 0)) :=
  liftAdic_algebraMap _ _ _ a

private noncomputable def leftFactorSection (f : A) (g : B) :
    CompletedAway (A × B) (f, g) ⧸ sndIdemIdeal f g → CompletedAway (A × B) (f, g) :=
  let C := CompletedAway (A × B) (f, g)
  have he12_mul : algebraMap (A × B) C (1, 0) * algebraMap (A × B) C (0, 1) = 0 := by
    rw [← map_mul, show ((1 : A), (0 : B)) * (0, 1) = 0 from Prod.ext (by simp) (by simp), map_zero]
  Quotient.lift (algebraMap (A × B) C (1, 0) * ·) fun x y hxy ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hxy)
    exact sub_eq_zero.mp (by rw [← mul_sub, hc, ← mul_assoc, he12_mul, zero_mul])

private noncomputable def leftFactorLift (f : A) (g : B) :
    CompletedAway A f →ₙ+* CompletedAway (A × B) (f, g) where
  toFun x := leftFactorSection f g (leftQuotientLift f g x)
  map_mul' x y := by
    let e1 := algebraMap (A × B) (CompletedAway (A × B) (f, g)) (1, 0)
    have he1 : e1 * e1 = e1 := by rw [← map_mul]; congr 1; exact Prod.ext (one_mul 1) (zero_mul 0)
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (leftQuotientLift f g x)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (leftQuotientLift f g y)
    rw [map_mul, ← hu, ← hv, ← map_mul]; change e1 * (u * v) = (e1 * u) * (e1 * v)
    calc e1 * (u * v) = (e1 * e1) * (u * v) := by rw [he1]
      _ = (e1 * u) * (e1 * v) := by ring
  map_zero' := by rw [map_zero]; exact mul_zero _
  map_add' x y := by
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (leftQuotientLift f g x)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (leftQuotientLift f g y)
    rw [map_add, ← hu, ← hv, ← map_add]; exact mul_add _ u v

private theorem continuous_leftFactorLift (f : A) (g : B) : Continuous (leftFactorLift f g) :=
  (show Continuous (leftFactorSection f g) from
    continuous_coinduced_dom.mpr (continuous_const.mul continuous_id)).comp
    (continuous_leftQuotientLift f g)

private theorem leftFactorLift_one (f : A) (g : B) :
    leftFactorLift f g 1 = algebraMap (A × B) (CompletedAway (A × B) (f, g)) (1, 0) := by
  change leftFactorSection f g (leftQuotientLift f g 1) = _; rw [map_one]; exact mul_one _

private theorem leftFactorLift_algebraMap (f : A) (g : B) (a : A) :
    leftFactorLift f g (algebraMap A (CompletedAway A f) a) =
      algebraMap (A × B) (CompletedAway (A × B) (f, g)) (a, 0) := by
  change leftFactorSection f g (leftQuotientLift f g (algebraMap A _ a)) = _
  rw [leftQuotientLift_algebraMap]; change _ * _ = _; rw [← map_mul]
  exact congrArg (algebraMap (A × B) _) (Prod.ext (one_mul a) (zero_mul 0))

private theorem sndIdem_mul_leftFactorLift (f : A) (g : B) (x : CompletedAway A f) :
    algebraMap (A × B) (CompletedAway (A × B) (f, g)) (0, 1) * leftFactorLift f g x = 0 := by
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (leftQuotientLift f g x)
  change _ * leftFactorSection f g (leftQuotientLift f g x) = 0; rw [← hu]
  change _ * (_ * u) = 0; rw [← mul_assoc, ← map_mul,
    show ((0 : A), (1 : B)) * (1, 0) = 0 from Prod.ext (by simp) (by simp), map_zero, zero_mul]

private theorem proj_leftFactorLift (f : A) (g : B)
    (π1 : CompletedAway (A × B) (f, g) →+* CompletedAway A f) (hπ1 : Continuous π1)
    (hπ1_alg : ∀ a b, π1 (algebraMap (A × B) _ (a, b)) = algebraMap A _ a)
    (x : CompletedAway A f) : π1 (leftFactorLift f g x) = x := by
  have _ : T2Space (CompletedAway A f) := IsAdicRing.t2Space (A := CompletedAway A f)
  let φ1 : CompletedAway (A × B) (f, g) ⧸ sndIdemIdeal f g →+* CompletedAway A f :=
    Ideal.Quotient.lift _ π1 fun z hz ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [map_mul, hπ1_alg 0 1, map_zero, zero_mul]
  have hφ1_c : Continuous φ1 := continuous_coinduced_dom.mpr hπ1
  have hφ1_ψ1 : φ1.comp (leftQuotientLift f g) = RingHom.id _ :=
    ringHom_ext A f (hφ1_c.comp (continuous_leftQuotientLift f g))
      continuous_id <| RingHom.ext fun a ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, leftQuotientLift_algebraMap]
        exact hπ1_alg a 0
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (leftQuotientLift f g x)
  change π1 (leftFactorSection f g (leftQuotientLift f g x)) = x
  rw [← hu]; change π1 (algebraMap (A × B) _ (1, 0) * u) = x
  rw [map_mul, hπ1_alg 1 0, map_one, one_mul]
  have h1 := DFunLike.congr_fun hφ1_ψ1 x
  rw [RingHom.comp_apply, RingHom.id_apply, ← hu] at h1; exact h1
end LeftFactor

variable {A B : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

private noncomputable def prodToAlg (f : A) (g : B) :
    CompletedAway (A × B) (f, g) →ₐ[A × B] CompletedAway A f × CompletedAway B g :=
  have hcont : Continuous (algebraMap (A × B) (CompletedAway A f × CompletedAway B g)) := by
    rw [show ⇑(algebraMap (A × B) (CompletedAway A f × CompletedAway B g)) =
        Prod.map (algebraMap A (CompletedAway A f)) (algebraMap B (CompletedAway B g)) from
      funext (algebraMap_prod_apply f g)]
    exact (continuous_algebraMap A f).prodMap (continuous_algebraMap B g)
  have hu : IsUnit (algebraMap (A × B) (CompletedAway A f × CompletedAway B g) (f, g)) := by
    rw [algebraMap_prod_apply]
    exact Prod.isUnit_iff.mpr ⟨isUnit_algebraMap_self A f, isUnit_algebraMap_self B g⟩
  { toRingHom := lift (algebraMap (A × B) (CompletedAway A f × CompletedAway B g)) hcont hu
    commutes' := fun x ↦ lift_algebraMap _ _ _ x }

private theorem continuous_prodToAlg (f : A) (g : B) : Continuous (prodToAlg f g) :=
  continuous_lift _ _ _

private noncomputable def swapAwayHom (f : A) (g : B) :
    CompletedAway (B × A) (g, f) →+* CompletedAway (A × B) (f, g) :=
  mapOfIsUnit (RingEquiv.prodComm : B × A ≃+* A × B).toRingHom
    (show Continuous (RingEquiv.prodComm : B × A ≃+* A × B).toRingHom from continuous_swap)
    (g, f) (f, g) (isUnit_algebraMap_self (A × B) (f, g))

private theorem continuous_swapAwayHom (f : A) (g : B) : Continuous (swapAwayHom f g) :=
  continuous_mapOfIsUnit _ _ (g, f) (f, g) _

private theorem swapAwayHom_algebraMap (f : A) (g : B) (b : B) (a : A) :
    swapAwayHom f g (algebraMap (B × A) (CompletedAway (B × A) (g, f)) (b, a)) =
      algebraMap (A × B) (CompletedAway (A × B) (f, g)) (a, b) :=
  mapOfIsUnit_algebraMap _ _ (g, f) (f, g) _ (b, a)

private noncomputable def rightFactorLift (f : A) (g : B) :
    CompletedAway B g →ₙ+* CompletedAway (A × B) (f, g) :=
  (swapAwayHom f g : CompletedAway (B × A) (g, f) →ₙ+* _).comp (leftFactorLift g f)

private theorem continuous_rightFactorLift (f : A) (g : B) : Continuous (rightFactorLift f g) :=
  (continuous_swapAwayHom f g).comp (continuous_leftFactorLift g f)

private theorem rightFactorLift_one (f : A) (g : B) :
    rightFactorLift f g 1 = algebraMap (A × B) (CompletedAway (A × B) (f, g)) (0, 1) := by
  change swapAwayHom f g (leftFactorLift g f 1) = _; rw [leftFactorLift_one, swapAwayHom_algebraMap]

private theorem rightFactorLift_algebraMap (f : A) (g : B) (b : B) :
    rightFactorLift f g (algebraMap B (CompletedAway B g) b) =
      algebraMap (A × B) (CompletedAway (A × B) (f, g)) (0, b) := by
  change swapAwayHom f g (leftFactorLift g f _) = _
  rw [leftFactorLift_algebraMap, swapAwayHom_algebraMap]

private theorem leftFactorLift_mul_rightFactorLift (f : A) (g : B)
    (x : CompletedAway A f) (y : CompletedAway B g) :
    leftFactorLift f g x * rightFactorLift f g y = 0 := by
  have h1 : leftFactorLift f g x = algebraMap (A × B) _ (1, 0) * leftFactorLift f g x := by
    rw [← leftFactorLift_one f g, ← map_mul, one_mul]
  have h2 : algebraMap (A × B) _ (1, 0) * rightFactorLift f g y = 0 := by
    change algebraMap (A × B) _ (1, 0) * swapAwayHom f g (leftFactorLift g f y) = 0
    rw [← swapAwayHom_algebraMap f g 0 1, ← map_mul, sndIdem_mul_leftFactorLift g f y, map_zero]
  rw [h1, mul_comm (algebraMap (A × B) _ (1, 0)), mul_assoc, h2, mul_zero]

private noncomputable def prodInvAlg (f : A) (g : B) :
    CompletedAway A f × CompletedAway B g →ₐ[A × B] CompletedAway (A × B) (f, g) where
  toFun p := leftFactorLift f g p.1 + rightFactorLift f g p.2
  map_one' := by
    change leftFactorLift f g 1 + rightFactorLift f g 1 = 1
    rw [leftFactorLift_one, rightFactorLift_one, ← map_add]
    exact (congrArg (algebraMap (A × B) _)
      (Prod.ext (add_zero (1 : A)) (zero_add (1 : B)))).trans (map_one _)
  map_mul' p q := by
    change leftFactorLift f g (p.1 * q.1) + rightFactorLift f g (p.2 * q.2) =
      (leftFactorLift f g p.1 + rightFactorLift f g p.2) *
        (leftFactorLift f g q.1 + rightFactorLift f g q.2)
    rw [map_mul, map_mul, add_mul, mul_add, mul_add,
      leftFactorLift_mul_rightFactorLift f g p.1 q.2,
      mul_comm (rightFactorLift f g p.2) (leftFactorLift f g q.1),
      leftFactorLift_mul_rightFactorLift f g q.1 p.2, add_zero, zero_add]
  map_zero' := by
    change leftFactorLift f g 0 + rightFactorLift f g 0 = 0
    rw [map_zero, map_zero, add_zero]
  map_add' p q := by
    change leftFactorLift f g (p.1 + q.1) + rightFactorLift f g (p.2 + q.2) = _
    rw [map_add, map_add]; ring
  commutes' := fun ⟨a, b⟩ ↦ by
    rw [algebraMap_prod_apply]
    change leftFactorLift f g (algebraMap A _ a) + rightFactorLift f g (algebraMap B _ b) = _
    rw [leftFactorLift_algebraMap, rightFactorLift_algebraMap, ← map_add]
    exact congrArg (algebraMap (A × B) _) (Prod.ext (add_zero a) (zero_add b))

private theorem continuous_prodInvAlg (f : A) (g : B) : Continuous (prodInvAlg f g) :=
  ((continuous_leftFactorLift f g).comp continuous_fst).add
    ((continuous_rightFactorLift f g).comp continuous_snd)

private theorem prodToAlg_comp_prodInvAlg (f : A) (g : B) :
    (prodToAlg f g).comp (prodInvAlg f g) = AlgHom.id (A × B) _ := by
  refine AlgHom.ext fun p ↦ Prod.ext ?_ ?_
  · change (prodToAlg f g (leftFactorLift f g p.1 + rightFactorLift f g p.2)).1 = p.1
    have hy : rightFactorLift f g p.2 =
        algebraMap (A × B) _ (0, 1) * rightFactorLift f g p.2 := by
      rw [← rightFactorLift_one f g, ← map_mul, one_mul]
    rw [map_add, Prod.fst_add, hy, map_mul, (prodToAlg f g).commutes (0, 1),
      algebraMap_prod_apply, Prod.fst_mul, map_zero, zero_mul, add_zero]
    exact proj_leftFactorLift f g ((RingHom.fst _ _).comp (prodToAlg f g).toRingHom)
      (continuous_fst.comp (continuous_prodToAlg f g))
      (fun a b ↦ congrArg Prod.fst
        (((prodToAlg f g).commutes (a, b)).trans (algebraMap_prod_apply f g (a, b))))
      p.1
  · change (prodToAlg f g (leftFactorLift f g p.1 + rightFactorLift f g p.2)).2 = p.2
    have hx : (prodToAlg f g (leftFactorLift f g p.1)).2 = 0 := by
      have h1 : leftFactorLift f g p.1 =
          algebraMap (A × B) _ (1, 0) * leftFactorLift f g p.1 := by
        rw [← leftFactorLift_one f g, ← map_mul, one_mul]
      rw [h1, map_mul, (prodToAlg f g).commutes (1, 0), algebraMap_prod_apply,
        Prod.snd_mul, map_zero, zero_mul]
    rw [map_add, Prod.snd_add, hx, zero_add]
    exact proj_leftFactorLift g f
      (((RingHom.snd _ _).comp (prodToAlg f g).toRingHom).comp (swapAwayHom f g))
      ((continuous_snd.comp (continuous_prodToAlg f g)).comp (continuous_swapAwayHom f g))
      (fun b a ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, swapAwayHom_algebraMap]
        exact congrArg Prod.snd
          (((prodToAlg f g).commutes (a, b)).trans (algebraMap_prod_apply f g (a, b))))
      p.2

section ProdEquivAPI
variable (f : A) (g : B)

/-- Canonical `(A × B)`-algebra isomorphism
`CompletedAway (A × B) (f, g) ≃ₐ[A × B] CompletedAway A f × CompletedAway B g`. -/
noncomputable def prodAlgEquiv :
    CompletedAway (A × B) (f, g) ≃ₐ[A × B] CompletedAway A f × CompletedAway B g :=
  have _ : T2Space (CompletedAway (A × B) (f, g)) :=
    IsAdicRing.t2Space (A := CompletedAway (A × B) (f, g))
  AlgEquiv.ofAlgHom (prodToAlg f g) (prodInvAlg f g)
    (prodToAlg_comp_prodInvAlg f g)
    (algHom_ext ((continuous_prodInvAlg f g).comp (continuous_prodToAlg f g)) continuous_id)

/-- Unfolding characterization of `(prodAlgEquiv f g).toRingHom` via the universal lift. -/
theorem prodAlgEquiv_def :
    (prodAlgEquiv f g).toRingHom =
      lift (f := (f, g)) (algebraMap (A × B) (CompletedAway A f × CompletedAway B g))
        (by
          rw [show ⇑(algebraMap (A × B) (CompletedAway A f × CompletedAway B g)) =
              Prod.map (algebraMap A (CompletedAway A f)) (algebraMap B (CompletedAway B g)) from
            funext (algebraMap_prod_apply f g)]
          exact (continuous_algebraMap A f).prodMap (continuous_algebraMap B g))
        (by
          rw [algebraMap_prod_apply]
          exact Prod.isUnit_iff.mpr ⟨isUnit_algebraMap_self A f, isUnit_algebraMap_self B g⟩) := by
  rfl

/-- `prodAlgEquiv f g` sends `algebraMap (A × B) (CompletedAway (A × B) (f, g)) x` to the pair of
coordinate images `(algebraMap A _ x.1, algebraMap B _ x.2)`. -/
@[grind =] theorem prodAlgEquiv_algebraMap (x : A × B) :
    prodAlgEquiv f g (algebraMap (A × B) (CompletedAway (A × B) (f, g)) x) =
      (algebraMap A (CompletedAway A f) x.1, algebraMap B (CompletedAway B g) x.2) :=
  ((prodAlgEquiv f g).commutes x).trans (algebraMap_prod_apply f g x)

/-- `(prodAlgEquiv f g).symm` sends `(algebraMap A _ a, algebraMap B _ b)` to the image of `(a, b)`
in `CompletedAway (A × B) (f, g)`. -/
@[simp, grind =] theorem prodAlgEquiv_symm_algebraMap (a : A) (b : B) :
    (prodAlgEquiv f g).symm
        (algebraMap A (CompletedAway A f) a, algebraMap B (CompletedAway B g) b) =
      algebraMap (A × B) (CompletedAway (A × B) (f, g)) (a, b) := by
  apply (prodAlgEquiv f g).injective
  rw [(prodAlgEquiv f g).apply_symm_apply, prodAlgEquiv_algebraMap]

/-- The binary product equivalence `prodAlgEquiv f g` is a homeomorphism. -/
theorem isHomeomorph_prodAlgEquiv : IsHomeomorph (prodAlgEquiv f g) :=
  (prodAlgEquiv f g).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_prodToAlg f g, continuous_prodInvAlg f g⟩
end ProdEquivAPI
end ProdCompletedAway
end IdempotentAndProd

/-! ### 2. Counterexample on `ℤ_[2]` -/
section Witnesses

/-- Counterexample on `ℤ_[2]`: for the idempotent `e = 1`, the closed ideal
`(1 - e) ℤ_[2] = 0` is not open in `ℤ_[2]`, separating `isClosed_span_one_sub_of_isIdempotentElem`
from clopenness. -/
theorem not_isOpen_span_one_sub_one_padicInt_two :
    ¬ IsOpen ((Ideal.span {1 - (1 : ℤ_[2])} : Ideal ℤ_[2]) : Set ℤ_[2]) := by
  rw [sub_self, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.bot_coe]
  intro hopen
  obtain ⟨n, -, hn⟩ :=
    (TauCeti.Huber.PadicInt.isAdic_maximalIdeal (p := 2)).hasBasis_nhds_zero.mem_iff.mp
      (hopen.mem_nhds rfl)
  have hmem : ((2 : ℤ_[2]) ^ n) ∈ (IsLocalRing.maximalIdeal ℤ_[2] ^ n : Ideal ℤ_[2]) := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
  exact pow_ne_zero n (by norm_num : (2 : ℤ_[2]) ≠ 0) (Set.mem_singleton_iff.mp (hn hmem))
end Witnesses

end PaperLib.AdicRing.CompletedAway
end
