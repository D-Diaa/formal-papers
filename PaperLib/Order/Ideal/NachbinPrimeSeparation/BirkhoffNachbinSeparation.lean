/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.PrimeLattice.Basic
public import Mathlib.Order.PrimeIdeal

import Mathlib.Order.PrimeSeparator

/-!
# Order Ideals, Prime Separation, and Nachbin's Theorem

This module develops the lattice-theoretic foundations of order ideals and prime filters on
lattices and distributive lattices inside `namespace PaperLib.Order.Ideal`, culminating in the
algebraic frame structure of `Order.Ideal L`, Stone–Birkhoff prime filter separation and order
recovery (reusing `DistribLattice.prime_ideal_of_disjoint_filter_ideal` from
`Mathlib.Order.PrimeSeparator`), prime ideal / prime filter complementation duality, Nachbin's
characterization of Boolean algebras among bounded distributive lattices, and non-distributive /
non-Boolean separation counterexamples on `Fin 3` and `PaperLib.Order.DiamondM3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Order.Ideal.idealDistribLattice`: explicit `DistribLattice (Order.Ideal L)`
  structure for any distributive lattice `L`, extending the canonical lattice instance.
* `PaperLib.Order.Ideal.idealFrame`: explicit `Order.Frame (Order.Ideal L)` structure for any
  distributive lattice `L` with bottom, extending the canonical complete lattice instance.
* `PaperLib.Order.Ideal.primeIdealOrderIsoDualPrimeFilter`: order isomorphism between prime
  order ideals and the order dual of prime order filters on any preorder.

## Main results

* `PaperLib.Order.Ideal.isIdeal_sUnion_of_isChain`,
  `PaperLib.Order.Ideal.coe_sSup_of_isChain`,
  `PaperLib.Order.Ideal.mem_ideal_sSup_iff`: chain unions and finite-join membership for
  arbitrary suprema in `Order.Ideal L`.
* `PaperLib.Order.Ideal.ideal_inf_sup_eq`, `PaperLib.Order.Ideal.ideal_inf_sSup_eq`,
  `PaperLib.Order.Ideal.idealDistribLattice_toLattice`,
  `PaperLib.Order.Ideal.idealFrame_toCompleteLattice`,
  `PaperLib.Order.Ideal.isCompact_principal_ideal`,
  `PaperLib.Order.Ideal.ideal_eq_iSup_principal`: binary and infinite frame distributivity,
  compactness of principal ideals, and principal generation in `Order.Ideal L`.
* `PaperLib.Order.Ideal.birkhoffStone_distributive_primeFilterSeparation`,
  `PaperLib.Order.Ideal.exists_primeIdeal_separating_of_not_le`,
  `PaperLib.Order.Ideal.le_iff_forall_primeIdeal_mem`: prime filter separation, element
  separation, and Stone order recovery on distributive lattices.
* `PaperLib.Order.Ideal.isPrime_ideal_iff_compl_isPrime_pfilter`,
  `PaperLib.Order.Ideal.isPrime_pfilter_iff_compl_isPrime_ideal`: set-theoretic complementation
  duality between prime ideals and prime filters on preorders.
* `PaperLib.Order.Ideal.nachbin_boundedDistribLattice_isBoolean_iff_prime_eq_maximal`,
  `PaperLib.Order.Ideal.nachbin_exists_booleanAlgebra_iff_prime_eq_maximal`: Nachbin's
  characterization that a bounded distributive lattice is complemented (equivalently, admits a
  compatible `BooleanAlgebra` structure) if and only if every prime order ideal is maximal.
* `PaperLib.Order.Ideal.not_complementedLattice_fin3`,
  `PaperLib.Order.Ideal.diamondM3_not_ideal_inf_sup_eq`,
  `PaperLib.Order.Ideal.diamondM3_no_primeIdeal`,
  `PaperLib.Order.Ideal.diamondM3_no_primeIdeal_separating`: sharpness counterexamples on the
  three-element chain `Fin 3` and the five-element diamond lattice `PaperLib.Order.DiamondM3`.

## References

* [M. H. Stone, *Topological representations of distributive lattices and Brouwerian logics*]
  [Stone1938] (1938), Časopis pro pěstování matematiky a fysiky **67**(1).
* L. Nachbin, *Une propriété caractéristique des algèbres booléiennes* (1947),
  Portugaliae Mathematica **6**, 115–118.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley]
  (2002), 2nd ed., Cambridge University Press, Ch. 10–11, doi:10.1017/CBO9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. II,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.

## Tags

order ideal, prime ideal, prime filter, Stone–Birkhoff separation, Nachbin theorem, algebraic frame
-/

public section

namespace PaperLib.Order.Ideal

open _root_.Order

/-! ### Section 1: Ideal Lattice Operations and Algebraic Frame Structure -/

section IdealFrame

/-- The union of a nonempty chain of order ideals in a preorder is an order ideal. -/
theorem isIdeal_sUnion_of_isChain {L : Type*} [Preorder L] {C : Set (Ideal L)}
    (hC : IsChain (· ≤ ·) C) (hNe : C.Nonempty) :
    IsIdeal (⋃ I ∈ C, (I : Set L)) := by
  rw [← Set.sUnion_image]
  refine _root_.Order.isIdeal_sUnion_of_isChain ?_ ?_ (hNe.image _)
  · rintro _ ⟨I, _, rfl⟩
    exact I.isIdeal
  · rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩ hne
    have hIJ : I ≠ J := fun h ↦ hne (congrArg (fun K : Ideal L ↦ (K : Set L)) h)
    exact (hC hI hJ hIJ).imp Ideal.coe_subset_coe.mpr Ideal.coe_subset_coe.mpr

/-- In a lattice with bottom, the underlying set of the supremum of a nonempty chain of order
ideals is the union of their underlying sets. -/
theorem coe_sSup_of_isChain {L : Type*} [Lattice L] [OrderBot L] {C : Set (Ideal L)}
    (hC : IsChain (· ≤ ·) C) (hNe : C.Nonempty) :
    ((sSup C : Ideal L) : Set L) = ⋃ I ∈ C, (I : Set L) := by
  let U : Ideal L := (isIdeal_sUnion_of_isChain hC hNe).toIdeal
  have hEq : sSup C = U := by
    apply le_antisymm
    · refine sSup_le fun I hI ↦ ?_
      rw [Ideal.le_toIdeal]
      exact Set.subset_biUnion_of_mem hI
    · rw [Ideal.toIdeal_le]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
      exact Ideal.mem_of_mem_of_le hxI (le_sSup hI)
  rw [hEq, Ideal.coe_toIdeal]

/-- In a lattice with bottom, an element lies in `sSup S` for a set `S` of order ideals if and
only if it lies below the finite join of some finite subset of elements drawn from ideals in
`S`. -/
theorem mem_ideal_sSup_iff {L : Type*} [Lattice L] [OrderBot L] {S : Set (Ideal L)} {x : L} :
    x ∈ sSup S ↔ ∃ F : Finset L, (∀ y ∈ F, ∃ I ∈ S, y ∈ I) ∧ x ≤ F.sup id := by
  classical
  constructor
  · intro hx
    let A : Set L := {z | ∃ F : Finset L, (∀ y ∈ F, ∃ I ∈ S, y ∈ I) ∧ z ≤ F.sup id}
    have hA : IsIdeal A := by
      refine ⟨?_, ?_, ?_⟩
      · rintro z₁ z₂ hle ⟨F, hF, hz₁⟩
        exact ⟨F, hF, hle.trans hz₁⟩
      · refine ⟨⊥, ∅, ?_, by simp⟩
        intro y hy
        exact absurd hy (Finset.notMem_empty y)
      · rintro z₁ ⟨F₁, hF₁, hz₁⟩ z₂ ⟨F₂, hF₂, hz₂⟩
        refine ⟨(F₁ ∪ F₂).sup id, ⟨F₁ ∪ F₂, ?_, le_rfl⟩, ?_, ?_⟩
        · intro y hy
          exact (Finset.mem_union.mp hy).elim (hF₁ y) (hF₂ y)
        · rw [Finset.sup_union]
          exact hz₁.trans le_sup_left
        · rw [Finset.sup_union]
          exact hz₂.trans le_sup_right
    have hle : sSup S ≤ hA.toIdeal := by
      refine sSup_le fun I hI ↦ ?_
      rw [Ideal.le_toIdeal]
      intro y hy
      refine ⟨{y}, ?_, by simp⟩
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact ⟨I, hI, hy⟩
    exact Ideal.mem_of_mem_of_le hx hle
  · rintro ⟨F, hF, hx⟩
    have hFmem : F.sup id ∈ sSup S := by
      rw [Ideal.finsetSup_mem_iff]
      intro y hy
      rcases hF y hy with ⟨I, hI, hyI⟩
      exact Ideal.mem_of_mem_of_le hyI (le_sSup hI)
    exact (sSup S).lower hx hFmem

/-- Binary distributivity of meet over join for order ideals of a distributive lattice. -/
theorem ideal_inf_sup_eq {L : Type*} [DistribLattice L] (I J K : Ideal L) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  apply le_antisymm
  · intro x hx
    have hxI : x ∈ I := (Ideal.mem_inf.mp hx).1
    have hxJK : x ∈ J ⊔ K := (Ideal.mem_inf.mp hx).2
    rw [Ideal.mem_sup] at hxJK ⊢
    rcases hxJK with ⟨j, hj, k, hk, hle⟩
    refine ⟨x ⊓ j, ⟨I.lower inf_le_left hxI, J.lower inf_le_right hj⟩,
      x ⊓ k, ⟨I.lower inf_le_left hxI, K.lower inf_le_right hk⟩, ?_⟩
    rw [← inf_sup_left]
    exact le_inf le_rfl hle
  · exact sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right)

/-- Infinite distributivity (frame law) for order ideals of a distributive lattice with bottom. -/
theorem ideal_inf_sSup_eq {L : Type*} [DistribLattice L] [OrderBot L]
    (I : Ideal L) (S : Set (Ideal L)) :
    I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J := by
  apply le_antisymm
  · intro x hx
    have hxI : x ∈ I := (Ideal.mem_inf.mp hx).1
    have hxS : x ∈ sSup S := (Ideal.mem_inf.mp hx).2
    rw [mem_ideal_sSup_iff] at hxS
    rcases hxS with ⟨F, hF, hle⟩
    have hxEq : x = F.sup (fun y ↦ x ⊓ y) := calc
      x = x ⊓ F.sup id := (inf_eq_left.mpr hle).symm
      _ = F.sup (fun y ↦ x ⊓ y) := F.sup_inf_distrib_left id x
    rw [hxEq, Ideal.finsetSup_mem_iff]
    intro y hy
    rcases hF y hy with ⟨J, hJS, hyJ⟩
    have hxy : x ⊓ y ∈ I ⊓ J := ⟨I.lower inf_le_left hxI, J.lower inf_le_right hyJ⟩
    exact Ideal.mem_of_mem_of_le hxy (le_iSup₂ (f := fun J (_ : J ∈ S) ↦ I ⊓ J) J hJS)
  · exact iSup₂_le fun J hJ ↦ inf_le_inf_left I (le_sSup hJ)

/-- Explicit distributive lattice structure on `Order.Ideal L` for a distributive lattice `L`,
avoiding orphan global typeclass instances. -/
@[expose, instance_reducible]
def idealDistribLattice (L : Type*) [DistribLattice L] : DistribLattice (Ideal L) :=
  DistribLattice.ofInfSupLe fun I J K ↦ (ideal_inf_sup_eq I J K).le

/-- The underlying `Lattice` of `idealDistribLattice L` agrees definitionally with Mathlib's
canonical lattice structure on `Order.Ideal L`. -/
theorem idealDistribLattice_toLattice (L : Type*) [DistribLattice L] :
    (idealDistribLattice L).toLattice = (inferInstance : Lattice (Ideal L)) :=
  rfl

/-- Explicit frame (complete Heyting algebra) structure on `Order.Ideal L` for a distributive
lattice `L` with bottom, avoiding orphan global typeclass instances. -/
@[expose, instance_reducible]
noncomputable def idealFrame (L : Type*) [DistribLattice L] [OrderBot L] :
    Frame (Ideal L) :=
  Frame.ofMinimalAxioms ⟨fun I S ↦ (ideal_inf_sSup_eq I S).le⟩

/-- The underlying `CompleteLattice` of `idealFrame L` agrees definitionally with Mathlib's
canonical complete lattice structure on `Order.Ideal L`. -/
theorem idealFrame_toCompleteLattice (L : Type*) [DistribLattice L] [OrderBot L] :
    (idealFrame L).toCompleteLattice = (inferInstance : CompleteLattice (Ideal L)) :=
  rfl

private lemma exists_finset_subcover_of_forall_mem {L : Type*} [Lattice L] [OrderBot L]
    {S : Set (Ideal L)} (G : Finset L) (hG : ∀ y ∈ G, ∃ I ∈ S, y ∈ I) :
    ∃ T : Finset (Ideal L), (↑T : Set (Ideal L)) ⊆ S ∧ G.sup id ∈ T.sup id := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, ?_⟩
    simp [Ideal.bot_mem]
  | @insert b G' _ ih =>
    rcases hG b (Finset.mem_insert_self b G') with ⟨I, hIS, hbI⟩
    rcases ih (fun y hy ↦ hG y (Finset.mem_insert_of_mem hy)) with ⟨T, hTS, hG'T⟩
    refine ⟨insert I T, ?_, ?_⟩
    · intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJT
      · exact hIS
      · exact hTS hJT
    · rw [Finset.sup_insert, Finset.sup_insert]
      exact (I ⊔ T.sup id).sup_mem
        (Ideal.mem_of_mem_of_le hbI le_sup_left)
        (Ideal.mem_of_mem_of_le hG'T le_sup_right)

/-- Every principal ideal in a lattice with bottom is compact in the complete lattice
`Order.Ideal L`. -/
theorem isCompact_principal_ideal {L : Type*} [Lattice L] [OrderBot L]
    (a : L) (S : Set (Ideal L)) (hS : Ideal.principal a ≤ sSup S) :
    ∃ T : Finset (Ideal L),
      (↑T : Set (Ideal L)) ⊆ S ∧ Ideal.principal a ≤ T.sup id := by
  have ha : a ∈ sSup S := Ideal.principal_le_iff.mp hS
  rw [mem_ideal_sSup_iff] at ha
  rcases ha with ⟨F, hF, hle⟩
  rcases exists_finset_subcover_of_forall_mem F hF with ⟨T, hTS, hFT⟩
  exact ⟨T, hTS, Ideal.principal_le_iff.mpr ((T.sup id).lower hle hFT)⟩

/-- Every order ideal in a lattice with bottom is the supremum of its principal subideals. -/
theorem ideal_eq_iSup_principal {L : Type*} [Lattice L] [OrderBot L] (I : Ideal L) :
    I = ⨆ a ∈ I, Ideal.principal a := by
  apply le_antisymm
  · intro a ha
    exact Ideal.principal_le_iff.mp
      (le_iSup₂ (f := fun b (_ : b ∈ I) ↦ Ideal.principal b) a ha)
  · exact iSup₂_le fun _ ha ↦ Ideal.principal_le_iff.mpr ha

end IdealFrame

/-! ### Section 2: Stone–Birkhoff Prime Separation Consequences -/

section PrimeSeparation

/-- Dual **Stone–Birkhoff Prime Filter Separation Theorem**: any disjoint order ideal `I` and
order filter `F` in a distributive lattice can be separated by a prime filter `G` extending `F`. -/
theorem birkhoffStone_distributive_primeFilterSeparation {L : Type*} [DistribLattice L]
    (I : Ideal L) (F : PFilter L) (hdisj : Disjoint (I : Set L) (F : Set L)) :
    ∃ G : PFilter L, G.IsPrime ∧ F ≤ G ∧ Disjoint (I : Set L) (G : Set L) := by
  obtain ⟨P, hP, hIP, hPF⟩ :=
    DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj.symm
  let IF := hP.toPrimePair
  refine ⟨IF.F, IF.F_isPrime, ?_, ?_⟩
  · rw [← SetLike.coe_subset_coe, ← IF.compl_I_eq_F]
    exact hPF.subset_compl_right
  · rw [← IF.compl_I_eq_F]
    exact Disjoint.mono_left (Ideal.coe_subset_coe.mpr hIP) disjoint_compl_right

/-- Element separation in a distributive lattice: if `¬ a ≤ b`, then there exists a prime ideal
containing `b` and omitting `a`. -/
theorem exists_primeIdeal_separating_of_not_le {L : Type*} [DistribLattice L] {a b : L}
    (hab : ¬ a ≤ b) :
    ∃ P : Ideal L, P.IsPrime ∧ b ∈ P ∧ a ∉ P := by
  have hdisj : Disjoint (PFilter.principal a : Set L) (Ideal.principal b : Set L) := by
    rw [Set.disjoint_left]
    intro x hxF hxI
    rw [SetLike.mem_coe, PFilter.mem_principal] at hxF
    rw [SetLike.mem_coe, Ideal.mem_principal] at hxI
    exact hab (hxF.trans hxI)
  obtain ⟨P, hP, hbP, hPdisj⟩ :=
    DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  refine ⟨P, hP, Ideal.principal_le_iff.mp hbP, ?_⟩
  intro haP
  exact Set.disjoint_left.mp hPdisj (PFilter.mem_principal.mpr le_rfl) haP

/-- **Stone Order Recovery**: in a distributive lattice, `a ≤ b` holds if and only if every prime
ideal containing `b` also contains `a`. -/
theorem le_iff_forall_primeIdeal_mem {L : Type*} [DistribLattice L] (a b : L) :
    a ≤ b ↔ ∀ P : Ideal L, P.IsPrime → b ∈ P → a ∈ P := by
  constructor
  · intro hab P _ hb
    exact P.lower hab hb
  · intro h
    by_contra hab
    obtain ⟨P, hP, hb, ha⟩ := exists_primeIdeal_separating_of_not_le hab
    exact ha (h P hP hb)

end PrimeSeparation

/-! ### Section 3: Prime Ideal / Prime Filter Complementation Duality -/

section PrimeDuality

/-- An order ideal in a preorder is prime if and only if its set-theoretic complement is the
underlying set of a prime order filter. -/
theorem isPrime_ideal_iff_compl_isPrime_pfilter {L : Type*} [Preorder L] (I : Ideal L) :
    I.IsPrime ↔ ∃ F : PFilter L, F.IsPrime ∧ (F : Set L) = (I : Set L)ᶜ := by
  constructor
  · intro hI
    let IF := hI.toPrimePair
    exact ⟨IF.F, IF.F_isPrime, IF.compl_I_eq_F.symm⟩
  · rintro ⟨F, _, hFeq⟩
    have hIproper : I.IsProper := by
      rcases F.nonempty with ⟨x, hx⟩
      have hx' : x ∈ (I : Set L)ᶜ := hFeq ▸ hx
      exact Ideal.isProper_of_notMem hx'
    exact { hIproper with compl_filter := hFeq ▸ F.isPFilter }

/-- An order filter in a preorder is prime if and only if its set-theoretic complement is the
underlying set of a prime order ideal. -/
theorem isPrime_pfilter_iff_compl_isPrime_ideal {L : Type*} [Preorder L] (F : PFilter L) :
    F.IsPrime ↔ ∃ I : Ideal L, I.IsPrime ∧ (I : Set L) = (F : Set L)ᶜ := by
  constructor
  · intro hF
    let IF := hF.toPrimePair
    exact ⟨IF.I, IF.I_isPrime, IF.compl_F_eq_I.symm⟩
  · rintro ⟨I, _, hIeq⟩
    exact { compl_ideal := hIeq ▸ I.isIdeal }

/-- Set-theoretic complementation induces an order isomorphism between the poset of prime ideals
of a preorder `L` and the order dual of the poset of prime filters of `L`. -/
def primeIdealOrderIsoDualPrimeFilter (L : Type*) [Preorder L] :
    {P : Ideal L // P.IsPrime} ≃o ({F : PFilter L // F.IsPrime})ᵒᵈ where
  toFun P := OrderDual.toDual ⟨P.2.toPrimePair.F, P.2.toPrimePair.F_isPrime⟩
  invFun F :=
    let F' := OrderDual.ofDual F
    ⟨F'.2.toPrimePair.I, F'.2.toPrimePair.I_isPrime⟩
  left_inv P := by
    ext x
    change x ∈ (P.1 : Set L)ᶜᶜ ↔ x ∈ P.1
    rw [compl_compl]
    rfl
  right_inv F := by
    apply OrderDual.ofDual.injective
    ext x
    change x ∈ ((OrderDual.ofDual F).1 : Set L)ᶜᶜ ↔ x ∈ (OrderDual.ofDual F).1
    rw [compl_compl]
    rfl
  map_rel_iff' {P Q} := by
    change ((Q.2.toPrimePair.F : PFilter L) : Set L) ⊆
      ((P.2.toPrimePair.F : PFilter L) : Set L) ↔ P.1 ≤ Q.1
    rw [← Q.2.toPrimePair.compl_I_eq_F, ← P.2.toPrimePair.compl_I_eq_F,
      Set.compl_subset_compl, Ideal.coe_subset_coe]
    rfl

/-- The underlying set of the prime filter paired with a prime ideal under
`primeIdealOrderIsoDualPrimeFilter` is the complement of the prime ideal. -/
@[simp]
theorem coe_primeIdealOrderIsoDualPrimeFilter_apply {L : Type*} [Preorder L]
    (P : {P : Ideal L // P.IsPrime}) :
    ((OrderDual.ofDual (primeIdealOrderIsoDualPrimeFilter L P)).1 : Set L) = (P.1 : Set L)ᶜ :=
  P.2.toPrimePair.compl_I_eq_F.symm

/-- Membership in the prime filter paired with a prime ideal under
`primeIdealOrderIsoDualPrimeFilter` is non-membership in the prime ideal. -/
@[simp]
theorem mem_primeIdealOrderIsoDualPrimeFilter_apply {L : Type*} [Preorder L]
    (P : {P : Ideal L // P.IsPrime}) (x : L) :
    x ∈ (OrderDual.ofDual (primeIdealOrderIsoDualPrimeFilter L P)).1 ↔ x ∉ P.1 := by
  rw [← SetLike.mem_coe, coe_primeIdealOrderIsoDualPrimeFilter_apply]
  rfl

/-- The underlying set of the prime ideal paired with a prime filter under
`(primeIdealOrderIsoDualPrimeFilter L).symm` is the complement of the prime filter. -/
@[simp]
theorem coe_primeIdealOrderIsoDualPrimeFilter_symm_apply {L : Type*} [Preorder L]
    (F : ({F : PFilter L // F.IsPrime})ᵒᵈ) :
    (((primeIdealOrderIsoDualPrimeFilter L).symm F).1 : Set L) =
      ((OrderDual.ofDual F).1 : Set L)ᶜ :=
  (OrderDual.ofDual F).2.toPrimePair.compl_F_eq_I.symm

/-- Membership in the prime ideal paired with a prime filter under
`(primeIdealOrderIsoDualPrimeFilter L).symm` is non-membership in the prime filter. -/
@[simp]
theorem mem_primeIdealOrderIsoDualPrimeFilter_symm_apply {L : Type*} [Preorder L]
    (F : ({F : PFilter L // F.IsPrime})ᵒᵈ) (x : L) :
    x ∈ ((primeIdealOrderIsoDualPrimeFilter L).symm F).1 ↔ x ∉ (OrderDual.ofDual F).1 := by
  rw [← SetLike.mem_coe, coe_primeIdealOrderIsoDualPrimeFilter_symm_apply]
  rfl

end PrimeDuality

/-! ### Section 4: Nachbin's Theorem (1947) -/

section NachbinTheorem

private def annihilatorIdeal {L : Type*} [DistribLattice L] [OrderBot L] (a : L) : Ideal L :=
  let hI : IsIdeal {x : L | x ⊓ a = ⊥} := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hle hx
      exact le_bot_iff.mp ((inf_le_inf_right a hle).trans (le_of_eq hx))
    · exact ⟨⊥, bot_inf_eq a⟩
    · intro x hx y hy
      refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
      change (x ⊔ y) ⊓ a = ⊥
      rw [inf_sup_right, hx, hy, bot_sup_eq]
  hI.toIdeal

private lemma mem_annihilatorIdeal {L : Type*} [DistribLattice L] [OrderBot L] (a x : L) :
    x ∈ annihilatorIdeal a ↔ x ⊓ a = ⊥ :=
  Iff.rfl

private def lowerShiftFilter {L : Type*} [DistribLattice L] [BoundedOrder L]
    (Q : Ideal L) (hQ : Q.IsPrime) (a : L) (htopQ : (⊤ : L) ∉ Q) : PFilter L :=
  let hG : IsPFilter {y : L | ∃ x : L, x ∉ Q ∧ x ⊓ a ≤ y} := by
    refine IsPFilter.of_def ?_ ?_ ?_
    · exact ⟨a, ⊤, htopQ, inf_le_right⟩
    · rintro y₁ ⟨x₁, hx₁, hle₁⟩ y₂ ⟨x₂, hx₂, hle₂⟩
      have hx12 : x₁ ⊓ x₂ ∉ Q := fun h ↦ (hQ.mem_or_mem h).elim hx₁ hx₂
      exact ⟨(x₁ ⊓ x₂) ⊓ a, ⟨x₁ ⊓ x₂, hx12, le_rfl⟩,
        (inf_le_inf_right a inf_le_left).trans hle₁,
        (inf_le_inf_right a inf_le_right).trans hle₂⟩
    · rintro y z hyz ⟨x, hx, hle⟩
      exact ⟨x, hx, hle.trans hyz⟩
  hG.toPFilter

private lemma lowerShiftFilter_disjoint_bot {L : Type*} [DistribLattice L] [BoundedOrder L]
    {Q : Ideal L} (hQ : Q.IsPrime) {a : L} (htopQ : (⊤ : L) ∉ Q)
    (hIaQ : annihilatorIdeal a ≤ Q) :
    Disjoint (lowerShiftFilter Q hQ a htopQ : Set L) (Ideal.principal (⊥ : L) : Set L) := by
  rw [Set.disjoint_left]
  intro y hyG hyI
  rw [SetLike.mem_coe, Ideal.mem_principal, le_bot_iff] at hyI
  rcases hyG with ⟨x, hxQ, hle⟩
  change x ⊓ a ≤ y at hle
  rw [hyI, le_bot_iff] at hle
  exact hxQ (hIaQ ((mem_annihilatorIdeal a x).mpr hle))

/-- **Nachbin's Theorem (1947)**: a bounded distributive lattice is complemented (in the sense of
`ComplementedLattice`) if and only if every prime order ideal is maximal. -/
theorem nachbin_boundedDistribLattice_isBoolean_iff_prime_eq_maximal
    (L : Type*) [DistribLattice L] [BoundedOrder L] :
    ComplementedLattice L ↔ ∀ P : Ideal L, P.IsPrime → P.IsMaximal := by
  constructor
  · intro hL P hP
    let _ := DistribLattice.booleanAlgebraOfComplemented L
    exact Ideal.IsPrime.isMaximal
  · intro hmax
    rw [complementedLattice_iff]
    intro a
    let Ia : Ideal L := annihilatorIdeal a
    let J : Ideal L := Ia ⊔ Ideal.principal a
    -- Step 1: Show `⊤ ∈ annihilatorIdeal a ⊔ Ideal.principal a` by contradiction.
    have htopJ : (⊤ : L) ∈ J := by
      by_contra hntop
      have hJdisj : Disjoint (PFilter.principal (⊤ : L) : Set L) (J : Set L) := by
        rw [Set.disjoint_left]
        intro x hxF hxJ
        rw [SetLike.mem_coe, PFilter.mem_principal, top_le_iff] at hxF
        exact hntop (hxF ▸ hxJ)
      obtain ⟨Q, hQ, hJQ, hQdisj⟩ :=
        DistribLattice.prime_ideal_of_disjoint_filter_ideal hJdisj
      have htopQ : (⊤ : L) ∉ Q := fun h ↦
        Set.disjoint_left.mp hQdisj (PFilter.mem_principal.mpr le_rfl) h
      have haQ : a ∈ Q := Ideal.mem_of_mem_of_le
        (Ideal.mem_of_mem_of_le Ideal.mem_principal_self le_sup_right) hJQ
      -- Step 2: Separate `↓ ⊥` from `lowerShiftFilter Q hQ a htopQ` to get `P < Q`.
      let G := lowerShiftFilter Q hQ a htopQ
      have hGdisj := lowerShiftFilter_disjoint_bot hQ htopQ (le_sup_left.trans hJQ)
      obtain ⟨P, hP, _, hPdisj⟩ :=
        DistribLattice.prime_ideal_of_disjoint_filter_ideal hGdisj
      have hPQ : P ≤ Q := by
        intro x hxP
        by_contra hxQ
        have hxG : x ∈ G := ⟨x, hxQ, inf_le_left⟩
        exact Set.disjoint_left.mp hPdisj hxG hxP
      have haP : a ∉ P := fun h ↦
        Set.disjoint_left.mp hPdisj ⟨⊤, htopQ, inf_le_right⟩ h
      have hPltQ : P < Q := lt_of_le_of_ne hPQ (fun h ↦ haP (h ▸ haQ))
      have hQuniv : (Q : Set L) = Set.univ := (hmax P hP).maximal_proper hPltQ
      exact htopQ (show (⊤ : L) ∈ (Q : Set L) by rw [hQuniv]; trivial)
    -- Step 3: Extract a complement `b ∈ annihilatorIdeal a` from `⊤ ∈ J`.
    rw [Lattice.mem_ideal_sup_principal] at htopJ
    rcases htopJ with ⟨b, hbIa, htop⟩
    have hba : b ⊓ a = ⊥ := (mem_annihilatorIdeal a b).mp hbIa
    refine ⟨b, isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩⟩
    · rw [inf_comm, hba]
    · rw [sup_comm]
      exact top_le_iff.mp htop

private theorem complementedLattice_of_booleanAlgebra_eq_distribLattice
    {L : Type*} (B : BooleanAlgebra L) (instDL : DistribLattice L)
    (instBO : @BoundedOrder L instDL.toLE) (hDL : B.toDistribLattice = instDL) :
    @ComplementedLattice L instDL.toLattice instBO := by
  subst hDL
  obtain rfl := Subsingleton.elim instBO B.toBoundedOrder
  exact inferInstance

/-- Equivalent reformulation of **Nachbin's Theorem**: a bounded distributive lattice admits a
compatible `BooleanAlgebra` structure extending its given distributive lattice structure if and
only if every prime ideal is maximal. -/
theorem nachbin_exists_booleanAlgebra_iff_prime_eq_maximal
    (L : Type*) [instDL : DistribLattice L] [instBO : BoundedOrder L] :
    Nonempty { B : BooleanAlgebra L // B.toDistribLattice = instDL } ↔
      ∀ P : Ideal L, P.IsPrime → P.IsMaximal := by
  rw [← nachbin_boundedDistribLattice_isBoolean_iff_prime_eq_maximal L]
  constructor
  · rintro ⟨⟨B, hDL⟩⟩
    exact complementedLattice_of_booleanAlgebra_eq_distribLattice B instDL instBO hDL
  · intro hL
    exact ⟨⟨DistribLattice.booleanAlgebraOfComplemented L, rfl⟩⟩

end NachbinTheorem

/-! ### Section 5: Non-Vacuity Examples and Sharpness Counterexamples -/

section Counterexamples

-- Positive Boolean sanity check: `Bool` is complemented and `Ideal.principal false` is prime
-- and maximal.
example :
    ComplementedLattice Bool ∧
      (∀ P : Ideal Bool, P.IsPrime → P.IsMaximal) ∧
      (Ideal.principal false).IsPrime ∧
      (Ideal.principal false).IsMaximal := by
  have hprime : (Ideal.principal false).IsPrime := by
    have hprop : (Ideal.principal false).IsProper :=
      Ideal.isProper_principal_iff.mpr (by decide)
    refine Ideal.IsPrime.of_mem_or_mem ?_
    intro x y hxy
    cases x <;> cases y <;> simp_all [Ideal.mem_principal]
  exact ⟨inferInstance, fun _ _ ↦ Ideal.IsPrime.isMaximal, hprime, Ideal.IsPrime.isMaximal⟩

private lemma isPrime_principal_zero_fin3 : (Ideal.principal (0 : Fin 3)).IsPrime := by
  have hprop : (Ideal.principal (0 : Fin 3)).IsProper :=
    Ideal.isProper_principal_iff.mpr (by decide)
  refine Ideal.IsPrime.of_mem_or_mem ?_
  intro x y hxy
  rcases min_choice x y with hmin | hmin
  · exact Or.inl (hmin ▸ hxy)
  · exact Or.inr (hmin ▸ hxy)

private lemma not_isMaximal_principal_zero_fin3 :
    ¬ (Ideal.principal (0 : Fin 3)).IsMaximal := by
  intro hmax
  have hlt : Ideal.principal (0 : Fin 3) < Ideal.principal (1 : Fin 3) := by
    rw [← Ideal.coe_ssubset_coe]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [SetLike.mem_coe, Ideal.mem_principal] at hx ⊢
      exact hx.trans (by decide)
    · intro hsub
      have h1 : (1 : Fin 3) ∈ Ideal.principal (0 : Fin 3) :=
        hsub Ideal.mem_principal_self
      rw [Ideal.mem_principal] at h1
      exact absurd h1 (by decide)
  have huniv : (Ideal.principal (1 : Fin 3) : Set (Fin 3)) = Set.univ :=
    hmax.maximal_proper hlt
  have h2 : (2 : Fin 3) ∈ Ideal.principal (1 : Fin 3) :=
    show (2 : Fin 3) ∈ (Ideal.principal (1 : Fin 3) : Set (Fin 3)) by rw [huniv]; trivial
  rw [Ideal.mem_principal] at h2
  exact absurd h2 (by decide)

/-- Negative distributive witness: the three-element chain `Fin 3` is not complemented, deduced via
Nachbin's theorem from the non-maximal prime ideal `Order.Ideal.principal (0 : Fin 3)`. -/
theorem not_complementedLattice_fin3 : ¬ ComplementedLattice (Fin 3) := by
  rw [nachbin_boundedDistribLattice_isBoolean_iff_prime_eq_maximal]
  push Not
  exact ⟨Ideal.principal (0 : Fin 3),
    isPrime_principal_zero_fin3, not_isMaximal_principal_zero_fin3⟩

private lemma diamondM3_le_atom_iff {x : DiamondM3} {i : Fin 3} :
    x ≤ DiamondM3.atom i ↔ x = DiamondM3.bot ∨ x = DiamondM3.atom i := by
  rw [DiamondM3.le_def]
  simp only [reduceCtorEq, false_or]

private lemma diamondM3_atom_le_iff {i : Fin 3} {x : DiamondM3} :
    DiamondM3.atom i ≤ x ↔ x = DiamondM3.top ∨ x = DiamondM3.atom i := by
  rw [DiamondM3.le_def]
  simp only [reduceCtorEq, false_or]
  exact or_congr_right eq_comm

/-- Non-distributive sharpness counterexample: ideal meet fails to distribute over ideal join in
`PaperLib.Order.DiamondM3`. -/
theorem diamondM3_not_ideal_inf_sup_eq :
    Ideal.principal (DiamondM3.atom 0) ⊓
        (Ideal.principal (DiamondM3.atom 1) ⊔ Ideal.principal (DiamondM3.atom 2)) ≠
      (Ideal.principal (DiamondM3.atom 0) ⊓ Ideal.principal (DiamondM3.atom 1)) ⊔
        (Ideal.principal (DiamondM3.atom 0) ⊓ Ideal.principal (DiamondM3.atom 2)) := by
  intro heq
  have h12 : DiamondM3.atom 1 ⊔ DiamondM3.atom 2 = DiamondM3.top :=
    DiamondM3.atom_sup_atom_of_ne (by decide)
  have haL : DiamondM3.atom 0 ∈ Ideal.principal (DiamondM3.atom 0) ⊓
      (Ideal.principal (DiamondM3.atom 1) ⊔ Ideal.principal (DiamondM3.atom 2)) := by
    rw [Ideal.mem_inf]
    refine ⟨Ideal.mem_principal_self, ?_⟩
    rw [Ideal.mem_sup]
    refine ⟨DiamondM3.atom 1, Ideal.mem_principal_self,
      DiamondM3.atom 2, Ideal.mem_principal_self, ?_⟩
    rw [h12]
    exact le_top
  rw [heq, Ideal.mem_sup] at haL
  rcases haL with ⟨i, hi, j, hj, hle⟩
  rw [Ideal.mem_inf, Ideal.mem_principal, Ideal.mem_principal,
    diamondM3_le_atom_iff, diamondM3_le_atom_iff] at hi hj
  have hi_bot : i = DiamondM3.bot := by
    rcases hi with ⟨rfl | rfl, hi1⟩
    · rfl
    · rcases hi1 with h | h <;> simp at h
  have hj_bot : j = DiamondM3.bot := by
    rcases hj with ⟨rfl | rfl, hj2⟩
    · rfl
    · rcases hj2 with h | h <;> simp at h
  rw [hi_bot, hj_bot, sup_idem, DiamondM3.le_def] at hle
  rcases hle with h | h | h <;> simp at h

/-- Non-distributive sharpness counterexample: `PaperLib.Order.DiamondM3` has no prime order ideal
at all. -/
theorem diamondM3_no_primeIdeal : ¬ ∃ P : Ideal DiamondM3, P.IsPrime := by
  rintro ⟨P, hP⟩
  have htop : DiamondM3.top ∉ P := by
    rw [← DiamondM3.top_eq]
    exact Ideal.isProper_iff_top_notMem.mp hP.toIsProper
  have hbot : DiamondM3.bot ∈ P := by
    rw [← DiamondM3.bot_eq]
    exact Ideal.bot_mem P
  have hor01 : DiamondM3.atom 0 ∈ P ∨ DiamondM3.atom 1 ∈ P :=
    hP.mem_or_mem ((DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 1)).symm ▸ hbot)
  have hor12 : DiamondM3.atom 1 ∈ P ∨ DiamondM3.atom 2 ∈ P :=
    hP.mem_or_mem ((DiamondM3.atom_inf_atom_of_ne (by decide : (1 : Fin 3) ≠ 2)).symm ▸ hbot)
  have hor02 : DiamondM3.atom 0 ∈ P ∨ DiamondM3.atom 2 ∈ P :=
    hP.mem_or_mem ((DiamondM3.atom_inf_atom_of_ne (by decide : (0 : Fin 3) ≠ 2)).symm ▸ hbot)
  have hs01 : DiamondM3.atom 0 ⊔ DiamondM3.atom 1 = DiamondM3.top :=
    DiamondM3.atom_sup_atom_of_ne (by decide)
  have hs02 : DiamondM3.atom 0 ⊔ DiamondM3.atom 2 = DiamondM3.top :=
    DiamondM3.atom_sup_atom_of_ne (by decide)
  have hs12 : DiamondM3.atom 1 ⊔ DiamondM3.atom 2 = DiamondM3.top :=
    DiamondM3.atom_sup_atom_of_ne (by decide)
  rcases hor01 with h0 | h1
  · rcases hor12 with h1 | h2
    · exact htop (hs01 ▸ P.sup_mem h0 h1)
    · exact htop (hs02 ▸ P.sup_mem h0 h2)
  · rcases hor02 with h0 | h2
    · exact htop (hs01 ▸ P.sup_mem h0 h1)
    · exact htop (hs12 ▸ P.sup_mem h1 h2)

/-- Non-distributive sharpness counterexample: in `PaperLib.Order.DiamondM3`, the principal ideal
generated by `atom 0` and the principal filter generated by `atom 1` are disjoint, yet no prime
ideal separates them. -/
theorem diamondM3_no_primeIdeal_separating :
    Disjoint (Ideal.principal (DiamondM3.atom 0) : Set DiamondM3)
      (PFilter.principal (DiamondM3.atom 1) : Set DiamondM3) ∧
    ¬ ∃ P : Ideal DiamondM3, P.IsPrime ∧
      Ideal.principal (DiamondM3.atom 0) ≤ P ∧
      Disjoint (P : Set DiamondM3)
        (PFilter.principal (DiamondM3.atom 1) : Set DiamondM3) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxI hxF
    rw [SetLike.mem_coe, Ideal.mem_principal, diamondM3_le_atom_iff] at hxI
    rw [SetLike.mem_coe, PFilter.mem_principal, diamondM3_atom_le_iff] at hxF
    rcases hxI with rfl | rfl <;> rcases hxF with h | h <;> simp at h
  · rintro ⟨P, hP, _, _⟩
    exact diamondM3_no_primeIdeal ⟨P, hP⟩

end Counterexamples

end PaperLib.Order.Ideal
