module

public import PaperLib.Order.BooleanAlgebra.CanonicalExtension
public import PaperLib.Order.CompleteLattice.CanonicalExtension
public import PaperLib.Order.Lattice.CanonicalExtension.Basic

import PaperLib.Order.CompleteLattice.CompletePrime
import PaperLib.Order.Lattice.FilterIdeal
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PrimeIdeal
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.UpperLower.Basic

/-!
# Triple-Silo Unification of Canonical Lattice and Boolean Algebra Extensions

This module unifies the three canonical extension formulations across `PaperLib.Order`:
1. The concept-lattice filter–ideal construction `Order.CanonicalExtension A`
   (`PaperLib.Order.Lattice.CanonicalExtension.Basic`),
2. The Jónsson–Tarski Boolean algebra predicate `BooleanAlgebra.IsCanonicalExtension` and Stone
   power-set realization `StoneSpectrum.canonicalExtensionEmb`
   (`PaperLib.Order.BooleanAlgebra.CanonicalExtension`), and
3. The Gehrke–Jónsson–Harding poset/lattice predicate `Order.IsCanonicalExtension` and
   formal-context realization `Order.CanonicalExt A`
   (`PaperLib.Order.CompleteLattice.CanonicalExtension`).

## Main declarations

- `Order.CanonicalExtSiloInterop.isDownDirected_iff`,
  `Order.CanonicalExtSiloInterop.isUpDirected_iff`,
  `Order.CanonicalExtSiloInterop.closedOpenElem_siloEquivalence_iff`,
  `Order.CanonicalExtSiloInterop.isClosed_iff_isClosedElem`,
  `Order.CanonicalExtSiloInterop.isOpen_iff_isOpenElem`,
  `Order.CanonicalExtSiloInterop.isClosedElem_iff_exists_pfilter_sInf`,
  `Order.CanonicalExtSiloInterop.isOpenElem_iff_exists_ideal_sSup`:
  bidirectional equivalence of closed (filter-meet) and open (ideal-join) element predicates across
  all three silos.
- `Order.CanonicalExtSiloInterop.canonicalExtension_isLatticeCanonicalExt`,
  `Order.CanonicalExtSiloInterop.canonicalExtensionOrderIsoCanonicalExt`:
  proof that `Order.CanonicalExtension A` satisfies `Order.IsCanonicalExtension` and is uniquely
  order-isomorphic to `Order.CanonicalExt A` fixing `A`.
- `Order.CanonicalExtSiloInterop.booleanCanonicalExt_isLatticeCanonicalExt`,
  `Order.CanonicalExtSiloInterop.latticeCanonicalExt_isBooleanCanonicalExt`,
  `Order.CanonicalExtSiloInterop.booleanCanonicalExt_iff_latticeCanonicalExt`,
  `Order.CanonicalExtSiloInterop.stoneSpectrum_isLatticeCanonicalExt`,
  `Order.CanonicalExtSiloInterop.canonicalExtensionOrderIsoStoneSpectrumSet`,
  `Order.CanonicalExtSiloInterop.canonicalExtOrderIsoStoneSpectrumSet`:
  bidirectional equivalence of `BooleanAlgebra.IsCanonicalExtension` and
  `Order.IsCanonicalExtension` on Boolean algebras, Stone spectrum transport, and
  ultrafilter-atom closedness.
- `Order.CanonicalExtSiloInterop.isClosedElem_map_orderIso`,
  `Order.CanonicalExtSiloInterop.isOpenElem_map_orderIso`,
  `Order.CanonicalExtSiloInterop.isCanonicalExtension_transfer_orderIso`,
  `Order.CanonicalExtSiloInterop.canonicalExtension_uniqueUpToOrderIso`,
  `Order.CanonicalExtSiloInterop.canonicalExtension_unique_orderIso_toCompleteLatticeHom`,
  `Order.CanonicalExtSiloInterop.distributiveCanonicalExtension_completelyDistrib`:
  density/compactness transport, essential uniqueness of `L^δ` up to unique `A`-fixing `OrderIso`,
  and complete distributivity transport for distributive lattices.
- `Order.CanonicalExtSiloInterop.finiteLattice_selfIsCanonicalExtension`,
  `Order.CanonicalExtSiloInterop.finiteBooleanAlgebra_selfIsCanonicalExtension`,
  `Order.CanonicalExtSiloInterop.finiteLatticeOrderIsoCanonicalExtension`:
  self-canonical-extension theorems for finite complete lattices and finite Boolean algebras.
- `Order.CanonicalExtSiloInterop.natCofiniteBoolean_tripleSilo_witness`,
  `Order.CanonicalExtSiloInterop.boolProd_finiteSelfCanonicalExt_witness`:
  infinite and finite non-degenerate triple-silo witnesses under standard Lean axioms.
-/

public section

universe u v w

open Set

namespace Order.CanonicalExtSiloInterop

/-! ### Private directedness and finite-bound helpers -/

private lemma exists_le_of_finset_subset_directed {A : Type*} [Preorder A] {D : Set A}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≥ ·) D) (s : Finset A)
    (hs : (↑s : Set A) ⊆ D) : ∃ a ∈ D, ∀ x ∈ s, a ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := hDne
    exact ⟨a, ha, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | @insert b s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨a, haD, has⟩ := ih hs.2
    obtain ⟨c, hcD, hca, hcb⟩ := hDdir a haD b hs.1
    refine ⟨c, hcD, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hcb
    · exact hca.trans (has x hxs)

private lemma exists_ge_of_finset_subset_directed {A : Type*} [Preorder A] {U : Set A}
    (hUne : U.Nonempty) (hUdir : DirectedOn (· ≤ ·) U) (s : Finset A)
    (hs : (↑s : Set A) ⊆ U) : ∃ b ∈ U, ∀ y ∈ s, y ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb⟩ := hUne
    exact ⟨b, hb, fun _ hy ↦ False.elim (Finset.notMem_empty _ hy)⟩
  | @insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨b, hbU, hbs⟩ := ih hs.2
    obtain ⟨c, hcU, hbc, hac⟩ := hUdir b hbU a hs.1
    refine ⟨c, hcU, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hys
    · exact hac
    · exact (hbs y hys).trans hbc

private lemma sInf_image_finset_inf_set {A C : Type*} [Lattice A] [BoundedOrder A]
    [CompleteLattice C] (e : BoundedLatticeHom A C) (S : Set A) :
    let D : Set A := {x : A | ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ x = s.inf id}
    D.Nonempty ∧ DirectedOn (· ≥ ·) D ∧ sInf (OrderHom.ofClass e '' D) = ⨅ a ∈ S, e a := by
  classical
  let D : Set A := {x : A | ∃ s : Finset A, (↑s : Set A) ⊆ S ∧ x = s.inf id}
  refine ⟨⟨⊤, ∅, by simp, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    refine ⟨(s₁ ∪ s₂).inf id, ⟨s₁ ∪ s₂, ?_, rfl⟩,
      Finset.inf_mono Finset.subset_union_left, Finset.inf_mono Finset.subset_union_right⟩
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₁ | hx₂
    · exact hs₁ hx₁
    · exact hs₂ hx₂
  · rw [sInf_image]
    refine le_antisymm (le_iInf₂ fun a haS ↦ ?_) (le_iInf₂ ?_)
    · exact iInf₂_le a ⟨{a}, by simpa using haS, by simp⟩
    · rintro _ ⟨s, hs, rfl⟩
      have hmap : e (s.inf id) = s.inf e := map_finset_inf e s id
      change _ ≤ e (s.inf id)
      rw [hmap, Finset.inf_eq_iInf]
      exact le_iInf₂ fun a ha ↦ iInf₂_le a (hs ha)

private lemma sSup_image_finset_sup_set {A C : Type*} [Lattice A] [BoundedOrder A]
    [CompleteLattice C] (e : BoundedLatticeHom A C) (T : Set A) :
    let U : Set A := {y : A | ∃ t : Finset A, (↑t : Set A) ⊆ T ∧ y = t.sup id}
    U.Nonempty ∧ DirectedOn (· ≤ ·) U ∧ sSup (OrderHom.ofClass e '' U) = ⨆ b ∈ T, e b := by
  classical
  let U : Set A := {y : A | ∃ t : Finset A, (↑t : Set A) ⊆ T ∧ y = t.sup id}
  refine ⟨⟨⊥, ∅, by simp, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    refine ⟨(t₁ ∪ t₂).sup id, ⟨t₁ ∪ t₂, ?_, rfl⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
    intro y hy
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy₁ | hy₂
    · exact ht₁ hy₁
    · exact ht₂ hy₂
  · rw [sSup_image]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun b hbT ↦ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      have hmap : e (t.sup id) = t.sup e := map_finset_sup e t id
      change _ ≤ ⨆ b ∈ T, e b
      rw [show (OrderHom.ofClass e) (t.sup id) = e (t.sup id) from rfl, hmap, Finset.sup_eq_iSup]
      exact iSup₂_le fun b hb ↦ le_iSup_of_le b (le_iSup_of_le (ht hb) le_rfl)
    · exact le_iSup_of_le b (le_iSup_of_le ⟨{b}, by simpa using hbT, by simp⟩ le_rfl)

/-! ### Silo 1 (`Order.CanonicalExtension`) ↔ Silo 3 (`Order.IsCanonicalExtension`) -/

section Silo1To3

/-- Equivalence between `Order.CanonicalExtension.IsDownDirected` and the `Order.IsClosedElem`
directedness condition. -/
@[simp, grind =]
theorem isDownDirected_iff {A : Type u} [Preorder A] (D : Set A) :
    Order.CanonicalExtension.IsDownDirected D ↔ D.Nonempty ∧ DirectedOn (· ≥ ·) D :=
  Iff.rfl

/-- Equivalence between `Order.CanonicalExtension.IsUpDirected` and the `Order.IsOpenElem`
directedness condition. -/
@[simp, grind =]
theorem isUpDirected_iff {A : Type u} [Preorder A] (U : Set A) :
    Order.CanonicalExtension.IsUpDirected U ↔ U.Nonempty ∧ DirectedOn (· ≤ ·) U :=
  Iff.rfl

/-- Equivalence between `Order.CanonicalExtension.IsClosed` and `Order.IsClosedElem` on
`Order.CanonicalExtension A`. -/
@[simp, grind =]
theorem isClosed_iff_isClosedElem {A : Type u} [PartialOrder A]
    (x : Order.CanonicalExtension A) :
    Order.CanonicalExtension.IsClosed x ↔
      Order.IsClosedElem (Order.CanonicalExtension.emb (A := A)).toOrderHom x := by
  rw [Order.CanonicalExtension.isClosed_iff_exists_directed, Order.isClosedElem_iff]
  constructor
  · rintro ⟨D, hDne, hDdir, rfl⟩
    refine ⟨D, hDne, hDdir, ?_⟩
    rw [sInf_image]
    rfl
  · rintro ⟨F, hFne, hFdir, rfl⟩
    refine ⟨F, hFne, hFdir, ?_⟩
    rw [sInf_image]
    rfl

/-- Equivalence between `Order.CanonicalExtension.IsOpen` and `Order.IsOpenElem` on
`Order.CanonicalExtension A`. -/
@[simp, grind =]
theorem isOpen_iff_isOpenElem {A : Type u} [PartialOrder A]
    (x : Order.CanonicalExtension A) :
    Order.CanonicalExtension.IsOpen x ↔
      Order.IsOpenElem (Order.CanonicalExtension.emb (A := A)).toOrderHom x := by
  rw [Order.CanonicalExtension.isOpen_iff_exists_directed, Order.isOpenElem_iff]
  constructor
  · rintro ⟨U, hUne, hUdir, rfl⟩
    refine ⟨U, hUne, hUdir, ?_⟩
    rw [sSup_image]
    rfl
  · rintro ⟨I, hIne, hIdir, rfl⟩
    refine ⟨I, hIne, hIdir, ?_⟩
    rw [sSup_image]
    rfl

/-- Simultaneous bidirectional equivalence of closed (`IsClosed` ↔ `IsClosedElem`) and open
(`IsOpen` ↔ `IsOpenElem`) element predicates across Silo 1 and Silo 3. -/
theorem closedOpenElem_siloEquivalence_iff {A : Type u} [PartialOrder A]
    (x : Order.CanonicalExtension A) :
    (Order.CanonicalExtension.IsClosed x ↔
      Order.IsClosedElem (Order.CanonicalExtension.emb (A := A)).toOrderHom x) ∧
    (Order.CanonicalExtension.IsOpen x ↔
      Order.IsOpenElem (Order.CanonicalExtension.emb (A := A)).toOrderHom x) :=
  ⟨isClosed_iff_isClosedElem x, isOpen_iff_isOpenElem x⟩

/-- Equivalence between `Order.CanonicalExtension.IsClosed` and `Order.IsClosedElem` relative to
`Order.CanonicalExtension.boundedLatticeHom A`. -/
theorem isClosed_iff_isClosedElem_boundedLatticeHom {A : Type u} [Lattice A] [BoundedOrder A]
    (x : Order.CanonicalExtension A) :
    Order.CanonicalExtension.IsClosed x ↔
      Order.IsClosedElem (OrderHom.ofClass (Order.CanonicalExtension.boundedLatticeHom A)) x := by
  have heq : OrderHom.ofClass (Order.CanonicalExtension.boundedLatticeHom A) =
      (Order.CanonicalExtension.emb (A := A)).toOrderHom := by
    ext a; rfl
  rw [heq]
  exact isClosed_iff_isClosedElem x

/-- Equivalence between `Order.CanonicalExtension.IsOpen` and `Order.IsOpenElem` relative to
`Order.CanonicalExtension.boundedLatticeHom A`. -/
theorem isOpen_iff_isOpenElem_boundedLatticeHom {A : Type u} [Lattice A] [BoundedOrder A]
    (x : Order.CanonicalExtension A) :
    Order.CanonicalExtension.IsOpen x ↔
      Order.IsOpenElem (OrderHom.ofClass (Order.CanonicalExtension.boundedLatticeHom A)) x := by
  have heq : OrderHom.ofClass (Order.CanonicalExtension.boundedLatticeHom A) =
      (Order.CanonicalExtension.emb (A := A)).toOrderHom := by
    ext a; rfl
  rw [heq]
  exact isOpen_iff_isOpenElem x

/-- In any complete lattice `L` with `e : A →o L`, an element is `Order.IsClosedElem e` if and
only if it is the meet `sInf (e '' (F : Set A))` of a lattice filter `F : Order.PFilter A`. -/
theorem isClosedElem_iff_exists_pfilter_sInf {A : Type u} {L : Type v}
    [PartialOrder A] [CompleteLattice L] (e : A →o L) (k : L) :
    Order.IsClosedElem e k ↔ ∃ F : Order.PFilter A, k = sInf (e '' (F : Set A)) := by
  rw [Order.isClosedElem_iff]
  constructor
  · rintro ⟨F, hFne, hFdir, rfl⟩
    obtain ⟨heq, hPFne, hPFdir⟩ := Order.sInf_image_upperClosure hFne hFdir e
    let P : Order.PFilter A := Order.IsPFilter.toPFilter
      (Order.IsPFilter.of_def hPFne hPFdir fun hab ha ↦ (upperClosure F).upper hab ha)
    exact ⟨P, heq.symm⟩
  · rintro ⟨F, rfl⟩
    exact ⟨(F : Set A), F.nonempty, F.directed, rfl⟩

/-- In any complete lattice `L` with `e : A →o L`, an element is `Order.IsOpenElem e` if and only
if it is the join `sSup (e '' (I : Set A))` of a lattice ideal `I : Order.Ideal A`. -/
theorem isOpenElem_iff_exists_ideal_sSup {A : Type u} {L : Type v}
    [PartialOrder A] [CompleteLattice L] (e : A →o L) (o : L) :
    Order.IsOpenElem e o ↔ ∃ I : Order.Ideal A, o = sSup (e '' (I : Set A)) := by
  rw [Order.isOpenElem_iff]
  constructor
  · rintro ⟨I, hIne, hIdir, rfl⟩
    obtain ⟨heq, hJIne, hJIdir⟩ := Order.sSup_image_lowerClosure hIne hIdir e
    let J : Order.Ideal A := Order.IsIdeal.toIdeal
      { IsLowerSet := (lowerClosure I).lower
        Nonempty := hJIne
        Directed := hJIdir }
    exact ⟨J, heq.symm⟩
  · rintro ⟨I, rfl⟩
    exact ⟨(I : Set A), I.nonempty, I.directed, rfl⟩

/-- `Order.CanonicalExtension A` together with `Order.CanonicalExtension.emb` satisfies
`Order.IsCanonicalExtension`. -/
theorem canonicalExtension_isLatticeCanonicalExt {A : Type u} [PartialOrder A] :
    Order.IsCanonicalExtension (Order.CanonicalExtension.emb (A := A)).toOrderHom where
  sSup_closed_le x := by
    have hset : {k : Order.CanonicalExtension A |
        Order.IsClosedElem (Order.CanonicalExtension.emb (A := A)).toOrderHom k ∧ k ≤ x} =
        {k : Order.CanonicalExtension A | Order.CanonicalExtension.IsClosed k ∧ k ≤ x} := by
      ext k
      simp [isClosed_iff_isClosedElem]
    rw [hset]
    exact (Order.CanonicalExtension.eq_sSup_isClosed x).symm
  sInf_open_ge x := by
    have hset : {o : Order.CanonicalExtension A |
        Order.IsOpenElem (Order.CanonicalExtension.emb (A := A)).toOrderHom o ∧ x ≤ o} =
        {o : Order.CanonicalExtension A | Order.CanonicalExtension.IsOpen o ∧ x ≤ o} := by
      ext o
      simp [isOpen_iff_isOpenElem]
    rw [hset]
    exact (Order.CanonicalExtension.eq_sInf_isOpen x).symm
  compact F I hFne hFdir hIne hIdir hle := by
    rw [sInf_image, sSup_image] at hle
    exact (Order.CanonicalExtension.iInf_le_iSup_of_directed hFne hFdir hIne hIdir).mp hle

/-- For any bounded lattice `A`, `Order.CanonicalExtension.boundedLatticeHom A` satisfies
`Order.IsCanonicalExtension`. -/
theorem canonicalExtension_boundedLatticeHom_isLatticeCanonicalExt {A : Type u} [Lattice A]
    [BoundedOrder A] :
    Order.IsCanonicalExtension
      (OrderHom.ofClass (Order.CanonicalExtension.boundedLatticeHom A)) := by
  have heq : OrderHom.ofClass (Order.CanonicalExtension.boundedLatticeHom A) =
      (Order.CanonicalExtension.emb (A := A)).toOrderHom := by
    ext a; rfl
  rw [heq]
  exact canonicalExtension_isLatticeCanonicalExt

/-- Canonical `A`-fixing order isomorphism `Order.CanonicalExtension A ≃o Order.CanonicalExt A`
between Silo 1 and Silo 3. -/
noncomputable def canonicalExtensionOrderIsoCanonicalExt (A : Type u) [PartialOrder A] :
    Order.CanonicalExtension A ≃o Order.CanonicalExt A :=
  Order.IsCanonicalExtension.orderIso canonicalExtension_isLatticeCanonicalExt
    (Order.CanonicalExt.isCanonicalExtension A)

/-- `canonicalExtensionOrderIsoCanonicalExt A` maps `toCE a` to `CanonicalExt.emb A a`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIsoCanonicalExt_apply_toCE {A : Type u} [PartialOrder A] (a : A) :
    canonicalExtensionOrderIsoCanonicalExt A (Order.CanonicalExtension.toCE a) =
      Order.CanonicalExt.emb A a :=
  Order.IsCanonicalExtension.orderIso_apply_emb canonicalExtension_isLatticeCanonicalExt
    (Order.CanonicalExt.isCanonicalExtension A) a

/-- `(canonicalExtensionOrderIsoCanonicalExt A).symm` maps `CanonicalExt.emb A a` to `toCE a`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIsoCanonicalExt_symm_emb {A : Type u} [PartialOrder A] (a : A) :
    (canonicalExtensionOrderIsoCanonicalExt A).symm (Order.CanonicalExt.emb A a) =
      Order.CanonicalExtension.toCE a :=
  Order.IsCanonicalExtension.orderIso_symm_apply_emb canonicalExtension_isLatticeCanonicalExt
    (Order.CanonicalExt.isCanonicalExtension A) a

end Silo1To3

/-! ### Silo 2 (`BooleanAlgebra.IsCanonicalExtension`) ↔ Silo 3 (`Order.IsCanonicalExtension`) -/

section Silo2To3

/-- **Boolean-to-lattice canonical extension bridge**: every Jónsson–Tarski Boolean canonical
extension `BooleanAlgebra.IsCanonicalExtension e` is an `Order.IsCanonicalExtension`. -/
theorem booleanCanonicalExt_isLatticeCanonicalExt {A C : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra C] {e : BoundedLatticeHom A C}
    (he : BooleanAlgebra.IsCanonicalExtension e) :
    Order.IsCanonicalExtension (OrderHom.ofClass e) where
  sSup_closed_le x := by
    refine le_antisymm (sSup_le fun _ hk ↦ hk.2) ?_
    obtain ⟨S, hx⟩ := he.dense x
    conv_lhs => rw [hx]
    refine iSup₂_le fun T hTS ↦ ?_
    obtain ⟨hDne, hDdir, hDeq⟩ := sInf_image_finset_inf_set e T
    refine le_sSup ⟨(Order.isClosedElem_iff).mpr ⟨_, hDne, hDdir, hDeq.symm⟩, ?_⟩
    rw [hx]
    exact le_iSup_of_le T (le_iSup_of_le hTS le_rfl)
  sInf_open_ge x := by
    refine le_antisymm ?_ (le_sInf fun _ ho ↦ ho.2)
    obtain ⟨S, hxc⟩ := he.dense xᶜ
    have hx : x = ⨅ T ∈ S, ⨆ a ∈ T, e aᶜ := by
      have h1 : x = xᶜᶜ := (compl_compl x).symm
      rw [h1, hxc, compl_iSup]
      refine iInf_congr fun T ↦ ?_
      rw [compl_iSup]
      refine iInf_congr fun _ ↦ ?_
      rw [compl_iInf]
      refine iSup_congr fun a ↦ ?_
      rw [compl_iInf]
      exact iSup_congr fun _ ↦ (map_compl' e a).symm
    conv_rhs => rw [hx]
    refine le_iInf₂ fun T hTS ↦ ?_
    obtain ⟨hUne, hUdir, hUeq⟩ := sSup_image_finset_sup_set e (compl '' T)
    have hUeq' : sSup (OrderHom.ofClass e '' {y : A | ∃ t : Finset A,
        (↑t : Set A) ⊆ compl '' T ∧ y = t.sup id}) = ⨆ a ∈ T, e aᶜ := by
      rw [hUeq]
      refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun a haT ↦ ?_)
      · rintro _ ⟨a, haT, rfl⟩
        exact le_iSup_of_le a (le_iSup_of_le haT le_rfl)
      · exact le_iSup_of_le aᶜ (le_iSup_of_le (mem_image_of_mem compl haT) le_rfl)
    refine sInf_le ⟨(Order.isOpenElem_iff).mpr ⟨_, hUne, hUdir, hUeq'.symm⟩, ?_⟩
    rw [hx]
    exact iInf₂_le T hTS
  compact F I hFne hFdir hIne hIdir hle := by
    rw [sInf_image, sSup_image] at hle
    obtain ⟨S₀, T₀, hS₀, hT₀, hfin⟩ := he.compact F I hle
    obtain ⟨a, haF, haS₀⟩ := exists_le_of_finset_subset_directed hFne hFdir S₀ hS₀
    obtain ⟨b, hbI, hbT₀⟩ := exists_ge_of_finset_subset_directed hIne hIdir T₀ hT₀
    have ha_le : e a ≤ ⨅ x ∈ S₀, e x := le_iInf₂ fun x hx ↦ OrderHomClass.mono e (haS₀ x hx)
    have hb_ge : (⨆ y ∈ T₀, e y) ≤ e b := iSup₂_le fun y hy ↦ OrderHomClass.mono e (hbT₀ y hy)
    exact ⟨a, haF, b, hbI, he.map_le_map_iff.mp ((ha_le.trans hfin).trans hb_ge)⟩

/-- Converse bridge: every `Order.IsCanonicalExtension` of a Boolean algebra into a complete
Boolean algebra via a `BoundedLatticeHom` satisfies `BooleanAlgebra.IsCanonicalExtension`. -/
theorem latticeCanonicalExt_isBooleanCanonicalExt {A C : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra C] {e : BoundedLatticeHom A C}
    (he : Order.IsCanonicalExtension (OrderHom.ofClass e)) :
    BooleanAlgebra.IsCanonicalExtension e where
  injective a b hab :=
    le_antisymm (he.le_iff_le.mp hab.le) (he.le_iff_le.mp hab.ge)
  dense x := by
    refine ⟨{F : Set A | F.Nonempty ∧ DirectedOn (· ≥ ·) F ∧
        sInf (OrderHom.ofClass e '' F) ≤ x}, ?_⟩
    refine le_antisymm ?_ (iSup₂_le fun F hF ↦ (sInf_image (α := C)).symm ▸ hF.2.2)
    conv_lhs => rw [← he.sSup_closed_le x]
    refine sSup_le ?_
    rintro k ⟨hk, hkx⟩
    obtain ⟨F, hFne, hFdir, rfl⟩ := (Order.isClosedElem_iff).mp hk
    rw [sInf_image]
    exact le_iSup_of_le F (le_iSup_of_le ⟨hFne, hFdir, hkx⟩ le_rfl)
  compact S T hle := by
    classical
    obtain ⟨hDne, hDdir, hDeq⟩ := sInf_image_finset_inf_set e S
    obtain ⟨hUne, hUdir, hUeq⟩ := sSup_image_finset_sup_set e T
    have hle' : sInf (OrderHom.ofClass e '' {x : A | ∃ s : Finset A,
          (↑s : Set A) ⊆ S ∧ x = s.inf id}) ≤
        sSup (OrderHom.ofClass e '' {y : A | ∃ t : Finset A,
          (↑t : Set A) ⊆ T ∧ y = t.sup id}) := by
      rw [hDeq, hUeq]
      exact hle
    obtain ⟨_, ⟨S₀, hS₀, rfl⟩, _, ⟨T₀, hT₀, rfl⟩, hfin⟩ :=
      he.compact _ _ hDne hDdir hUne hUdir hle'
    refine ⟨S₀, T₀, hS₀, hT₀, ?_⟩
    have h1 : (⨅ a ∈ S₀, e a) = e (S₀.inf id) := by
      rw [← Finset.inf_eq_iInf, ← show e (S₀.inf id) = S₀.inf e from map_finset_inf e S₀ id]
    have h2 : (⨆ b ∈ T₀, e b) = e (T₀.sup id) := by
      rw [← Finset.sup_eq_iSup, ← show e (T₀.sup id) = T₀.sup e from map_finset_sup e T₀ id]
    rw [h1, h2]
    exact OrderHomClass.mono e hfin

/-- Exact bidirectional equivalence of `BooleanAlgebra.IsCanonicalExtension` and
`Order.IsCanonicalExtension` for Boolean algebra embeddings. -/
theorem booleanCanonicalExt_iff_latticeCanonicalExt {A C : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra C] (e : BoundedLatticeHom A C) :
    BooleanAlgebra.IsCanonicalExtension e ↔ Order.IsCanonicalExtension (OrderHom.ofClass e) :=
  ⟨booleanCanonicalExt_isLatticeCanonicalExt, latticeCanonicalExt_isBooleanCanonicalExt⟩

/-- The Stone power-set embedding `StoneSpectrum.canonicalExtensionEmb A` satisfies
`Order.IsCanonicalExtension`. -/
theorem stoneSpectrum_isLatticeCanonicalExt (A : Type*) [BooleanAlgebra A] :
    Order.IsCanonicalExtension (OrderHom.ofClass (StoneSpectrum.canonicalExtensionEmb A)) :=
  booleanCanonicalExt_isLatticeCanonicalExt
    (StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb A)

/-- Every ultrafilter meet `he.ultrafilterAtom U` in a Boolean canonical extension is closed in
the sense of `Order.IsClosedElem`. -/
theorem booleanCanonicalExt_ultrafilterAtom_isClosedElem {A C : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra C] {e : BoundedLatticeHom A C}
    (he : BooleanAlgebra.IsCanonicalExtension e) (U : StoneSpectrum A) :
    Order.IsClosedElem (OrderHom.ofClass e) (he.ultrafilterAtom U) := by
  rw [Order.isClosedElem_iff]
  refine ⟨(U : Set A), U.toPFilter.nonempty, U.toPFilter.directed, ?_⟩
  rw [sInf_image, he.ultrafilterAtom_def]
  rfl

/-- In a Boolean canonical extension `(C, e)`, `Order.IsClosedElem (OrderHom.ofClass e) k` holds
iff `k` is the meet `⨅ a ∈ (F : Set A), e a` for some `F : Order.PFilter A`. -/
theorem booleanCanonicalExt_isClosedElem_iff_exists_pfilter {A C : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra C] (e : BoundedLatticeHom A C) (k : C) :
    Order.IsClosedElem (OrderHom.ofClass e) k ↔
      ∃ F : Order.PFilter A, k = ⨅ a ∈ (F : Set A), e a := by
  rw [isClosedElem_iff_exists_pfilter_sInf]
  exact exists_congr fun F ↦ by rw [sInf_image]; rfl

/-- In a Boolean canonical extension `(C, e)`, `Order.IsOpenElem (OrderHom.ofClass e) o` holds iff
`o` is the join `⨆ a ∈ (I : Set A), e a` for some `I : Order.Ideal A`. -/
theorem booleanCanonicalExt_isOpenElem_iff_exists_ideal {A C : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra C] (e : BoundedLatticeHom A C) (o : C) :
    Order.IsOpenElem (OrderHom.ofClass e) o ↔
      ∃ I : Order.Ideal A, o = ⨆ a ∈ (I : Set A), e a := by
  rw [isOpenElem_iff_exists_ideal_sSup]
  exact exists_congr fun I ↦ by rw [sSup_image]; rfl

/-- `he.orderIsoStoneSpectrumSet` coincides with the general `Order.IsCanonicalExtension.orderIso`
between `Set (StoneSpectrum A)` and `C`. -/
theorem booleanCanonicalExt_orderIsoStoneSpectrumSet_eq_orderIso {A C : Type*} [BooleanAlgebra A]
    [CompleteBooleanAlgebra C] {e : BoundedLatticeHom A C}
    (he : BooleanAlgebra.IsCanonicalExtension e) :
    he.orderIsoStoneSpectrumSet =
      Order.IsCanonicalExtension.orderIso (stoneSpectrum_isLatticeCanonicalExt A)
        (booleanCanonicalExt_isLatticeCanonicalExt he) := by
  refine Order.IsCanonicalExtension.orderIso_unique (stoneSpectrum_isLatticeCanonicalExt A)
    (booleanCanonicalExt_isLatticeCanonicalExt he) he.orderIsoStoneSpectrumSet fun a ↦ ?_
  exact he.orderIsoStoneSpectrumSet_canonicalExtensionEmb a

/-- Canonical `A`-fixing order isomorphism `Order.CanonicalExtension A ≃o Set (StoneSpectrum A)` for
any Boolean algebra `A`. -/
noncomputable def canonicalExtensionOrderIsoStoneSpectrumSet (A : Type u) [BooleanAlgebra A] :
    Order.CanonicalExtension A ≃o Set (StoneSpectrum A) :=
  Order.IsCanonicalExtension.orderIso canonicalExtension_isLatticeCanonicalExt
    (stoneSpectrum_isLatticeCanonicalExt A)

/-- `canonicalExtensionOrderIsoStoneSpectrumSet A` sends `toCE a` to the Stone embedding of `a`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIsoStoneSpectrumSet_apply_toCE (A : Type u) [BooleanAlgebra A]
    (a : A) :
    canonicalExtensionOrderIsoStoneSpectrumSet A (Order.CanonicalExtension.toCE a) =
      StoneSpectrum.canonicalExtensionEmb A a :=
  Order.IsCanonicalExtension.orderIso_apply_emb canonicalExtension_isLatticeCanonicalExt
    (stoneSpectrum_isLatticeCanonicalExt A) a

/-- `(canonicalExtensionOrderIsoStoneSpectrumSet A).symm` sends `StoneSpectrum.basicSet a` to
`toCE a`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIsoStoneSpectrumSet_symm_basicSet (A : Type u) [BooleanAlgebra A]
    (a : A) :
    (canonicalExtensionOrderIsoStoneSpectrumSet A).symm (StoneSpectrum.basicSet a) =
      Order.CanonicalExtension.toCE a :=
  Order.IsCanonicalExtension.orderIso_symm_apply_emb canonicalExtension_isLatticeCanonicalExt
    (stoneSpectrum_isLatticeCanonicalExt A) a

/-- `(canonicalExtensionOrderIsoStoneSpectrumSet A).symm` sends the Stone embedding of `a` to
`toCE a`. -/
theorem canonicalExtensionOrderIsoStoneSpectrumSet_symm_emb (A : Type u) [BooleanAlgebra A]
    (a : A) :
    (canonicalExtensionOrderIsoStoneSpectrumSet A).symm (StoneSpectrum.canonicalExtensionEmb A a) =
      Order.CanonicalExtension.toCE a :=
  canonicalExtensionOrderIsoStoneSpectrumSet_symm_basicSet A a

/-- Canonical `A`-fixing order isomorphism `Order.CanonicalExt A ≃o Set (StoneSpectrum A)` for any
Boolean algebra `A`. -/
noncomputable def canonicalExtOrderIsoStoneSpectrumSet (A : Type u) [BooleanAlgebra A] :
    Order.CanonicalExt A ≃o Set (StoneSpectrum A) :=
  Order.IsCanonicalExtension.orderIso (Order.CanonicalExt.isCanonicalExtension A)
    (stoneSpectrum_isLatticeCanonicalExt A)

/-- `canonicalExtOrderIsoStoneSpectrumSet A` sends `CanonicalExt.emb A a` to the Stone embedding
of `a`. -/
@[simp, grind =]
theorem canonicalExtOrderIsoStoneSpectrumSet_apply_emb (A : Type u) [BooleanAlgebra A] (a : A) :
    canonicalExtOrderIsoStoneSpectrumSet A (Order.CanonicalExt.emb A a) =
      StoneSpectrum.canonicalExtensionEmb A a :=
  Order.IsCanonicalExtension.orderIso_apply_emb (Order.CanonicalExt.isCanonicalExtension A)
    (stoneSpectrum_isLatticeCanonicalExt A) a

/-- `(canonicalExtOrderIsoStoneSpectrumSet A).symm` sends `StoneSpectrum.basicSet a` to
`CanonicalExt.emb A a`. -/
@[simp, grind =]
theorem canonicalExtOrderIsoStoneSpectrumSet_symm_basicSet (A : Type u) [BooleanAlgebra A]
    (a : A) :
    (canonicalExtOrderIsoStoneSpectrumSet A).symm (StoneSpectrum.basicSet a) =
      Order.CanonicalExt.emb A a :=
  Order.IsCanonicalExtension.orderIso_symm_apply_emb (Order.CanonicalExt.isCanonicalExtension A)
    (stoneSpectrum_isLatticeCanonicalExt A) a

/-- `(canonicalExtOrderIsoStoneSpectrumSet A).symm` sends the Stone embedding of `a` to
`CanonicalExt.emb A a`. -/
theorem canonicalExtOrderIsoStoneSpectrumSet_symm_emb (A : Type u) [BooleanAlgebra A] (a : A) :
    (canonicalExtOrderIsoStoneSpectrumSet A).symm (StoneSpectrum.canonicalExtensionEmb A a) =
      Order.CanonicalExt.emb A a :=
  canonicalExtOrderIsoStoneSpectrumSet_symm_basicSet A a

end Silo2To3

/-! ### Transport, Essential Uniqueness, Complete Distributivity, and Finite Self-Extension -/

section TransportUniquenessFinite

/-- An `A`-fixing order isomorphism transports `Order.IsClosedElem`. -/
theorem isClosedElem_map_orderIso {A : Type u} {L₁ : Type v} {L₂ : Type w}
    [PartialOrder A] [CompleteLattice L₁] [CompleteLattice L₂]
    {e₁ : A →o L₁} {e₂ : A →o L₂} (φ : L₁ ≃o L₂) (hφ : ∀ a : A, φ (e₁ a) = e₂ a)
    (k : L₁) :
    Order.IsClosedElem e₁ k ↔ Order.IsClosedElem e₂ (φ k) := by
  have himg : ∀ F : Set A, φ '' (e₁ '' F) = e₂ '' F := fun F ↦ by
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hya⟩ ↦ ⟨a, ha, (hφ a).symm.trans hya⟩,
      fun ⟨a, ha, hya⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, (hφ a).trans hya⟩⟩
  rw [Order.isClosedElem_iff, Order.isClosedElem_iff]
  constructor
  · rintro ⟨F, hFne, hFdir, rfl⟩
    refine ⟨F, hFne, hFdir, ?_⟩
    rw [map_sInf, himg]
  · rintro ⟨F, hFne, hFdir, hk⟩
    refine ⟨F, hFne, hFdir, φ.injective ?_⟩
    rw [hk, map_sInf, himg]

/-- An `A`-fixing order isomorphism transports `Order.IsOpenElem`. -/
theorem isOpenElem_map_orderIso {A : Type u} {L₁ : Type v} {L₂ : Type w}
    [PartialOrder A] [CompleteLattice L₁] [CompleteLattice L₂]
    {e₁ : A →o L₁} {e₂ : A →o L₂} (φ : L₁ ≃o L₂) (hφ : ∀ a : A, φ (e₁ a) = e₂ a)
    (o : L₁) :
    Order.IsOpenElem e₁ o ↔ Order.IsOpenElem e₂ (φ o) := by
  have himg : ∀ I : Set A, φ '' (e₁ '' I) = e₂ '' I := fun I ↦ by
    ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hya⟩ ↦ ⟨a, ha, (hφ a).symm.trans hya⟩,
      fun ⟨a, ha, hya⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, (hφ a).trans hya⟩⟩
  rw [Order.isOpenElem_iff, Order.isOpenElem_iff]
  constructor
  · rintro ⟨I, hIne, hIdir, rfl⟩
    refine ⟨I, hIne, hIdir, ?_⟩
    rw [map_sSup, himg]
  · rintro ⟨I, hIne, hIdir, ho⟩
    refine ⟨I, hIne, hIdir, φ.injective ?_⟩
    rw [ho, map_sSup, himg]

/-- Density and compactness transport along any `A`-fixing order isomorphism: if `(L₁, e₁)` is a
canonical extension of `A` and `φ : L₁ ≃o L₂` satisfies `φ ∘ e₁ = e₂`, then `(L₂, e₂)` is also a
canonical extension of `A`. -/
theorem isCanonicalExtension_transfer_orderIso {A : Type u} {L₁ : Type v} {L₂ : Type w}
    [PartialOrder A] [CompleteLattice L₁] [CompleteLattice L₂]
    {e₁ : A →o L₁} {e₂ : A →o L₂} (he₁ : Order.IsCanonicalExtension e₁)
    (φ : L₁ ≃o L₂) (hφ : ∀ a : A, φ (e₁ a) = e₂ a) :
    Order.IsCanonicalExtension e₂ where
  sSup_closed_le y := by
    let x : L₁ := φ.symm y
    have hset : {k₂ : L₂ | Order.IsClosedElem e₂ k₂ ∧ k₂ ≤ y} =
        φ '' {k₁ : L₁ | Order.IsClosedElem e₁ k₁ ∧ k₁ ≤ x} := by
      ext k₂
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hk₂, hky⟩
        refine ⟨φ.symm k₂, ⟨?_, ?_⟩, φ.apply_symm_apply k₂⟩
        · exact (isClosedElem_map_orderIso φ hφ (φ.symm k₂)).mpr (by simpa using hk₂)
        · exact φ.symm.monotone hky
      · rintro ⟨k₁, ⟨hk₁, hkx⟩, rfl⟩
        exact ⟨(isClosedElem_map_orderIso φ hφ k₁).mp hk₁,
          by simpa [x] using φ.monotone hkx⟩
    rw [hset, ← map_sSup φ, he₁.sSup_closed_le x]
    exact φ.apply_symm_apply y
  sInf_open_ge y := by
    let x : L₁ := φ.symm y
    have hset : {o₂ : L₂ | Order.IsOpenElem e₂ o₂ ∧ y ≤ o₂} =
        φ '' {o₁ : L₁ | Order.IsOpenElem e₁ o₁ ∧ x ≤ o₁} := by
      ext o₂
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨ho₂, hyo⟩
        refine ⟨φ.symm o₂, ⟨?_, ?_⟩, φ.apply_symm_apply o₂⟩
        · exact (isOpenElem_map_orderIso φ hφ (φ.symm o₂)).mpr (by simpa using ho₂)
        · exact φ.symm.monotone hyo
      · rintro ⟨o₁, ⟨ho₁, hxo⟩, rfl⟩
        exact ⟨(isOpenElem_map_orderIso φ hφ o₁).mp ho₁,
          by simpa [x] using φ.monotone hxo⟩
    rw [hset, ← map_sInf φ, he₁.sInf_open_ge x]
    exact φ.apply_symm_apply y
  compact F I hFne hFdir hIne hIdir hle := by
    have himgF : φ '' (e₁ '' F) = e₂ '' F := by
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hya⟩ ↦ ⟨a, ha, (hφ a).symm.trans hya⟩,
        fun ⟨a, ha, hya⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, (hφ a).trans hya⟩⟩
    have himgI : φ '' (e₁ '' I) = e₂ '' I := by
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hya⟩ ↦ ⟨a, ha, (hφ a).symm.trans hya⟩,
        fun ⟨a, ha, hya⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, (hφ a).trans hya⟩⟩
    have hle' : φ (sInf (e₁ '' F)) ≤ φ (sSup (e₁ '' I)) := by
      rw [map_sInf, map_sSup, himgF, himgI]
      exact hle
    exact he₁.compact F I hFne hFdir hIne hIdir (φ.map_rel_iff.mp hle')

/-- **Essential uniqueness of canonical extensions**: any two `Order.IsCanonicalExtension`s
`(L₁, e₁)` and `(L₂, e₂)` of the same poset `A` admit a unique `A`-fixing order isomorphism
`φ : L₁ ≃o L₂`. -/
theorem canonicalExtension_uniqueUpToOrderIso {A : Type u} {L₁ : Type v} {L₂ : Type w}
    [PartialOrder A] [CompleteLattice L₁] [CompleteLattice L₂]
    {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : Order.IsCanonicalExtension e₁) (he₂ : Order.IsCanonicalExtension e₂) :
    ∃! φ : L₁ ≃o L₂, ∀ a : A, φ (e₁ a) = e₂ a :=
  ⟨Order.IsCanonicalExtension.orderIso he₁ he₂,
    Order.IsCanonicalExtension.orderIso_apply_emb he₁ he₂,
    fun φ hφ ↦ Order.IsCanonicalExtension.orderIso_unique he₁ he₂ φ hφ⟩

/-- The unique `A`-fixing order isomorphism between two canonical extensions lifts uniquely to a
`CompleteLatticeHom L₁ L₂`. -/
theorem canonicalExtension_unique_orderIso_toCompleteLatticeHom {A : Type u} {L₁ : Type v}
    {L₂ : Type w} [PartialOrder A] [CompleteLattice L₁] [CompleteLattice L₂]
    {e₁ : A →o L₁} {e₂ : A →o L₂}
    (he₁ : Order.IsCanonicalExtension e₁) (he₂ : Order.IsCanonicalExtension e₂) :
    ∃ (φ : CompleteLatticeHom L₁ L₂),
      Function.Bijective φ ∧
      ⇑φ = ⇑(Order.IsCanonicalExtension.orderIso he₁ he₂) ∧
      (∀ a : A, φ (e₁ a) = e₂ a) :=
  ⟨(Order.IsCanonicalExtension.orderIso he₁ he₂ : CompleteLatticeHom L₁ L₂),
    (Order.IsCanonicalExtension.orderIso he₁ he₂).bijective,
    rfl,
    Order.IsCanonicalExtension.orderIso_apply_emb he₁ he₂⟩

/-- Every canonical extension `(L, e)` of a distributive lattice `A` satisfies complete
distributivity (`iInf_iSup_eq`). -/
theorem distributiveCanonicalExtension_completelyDistrib {A : Type u} {L : Type v}
    [DistribLattice A] [CompleteLattice L] {e : A →o L}
    (he : Order.IsCanonicalExtension e) :
    ∀ {ι : Sort*} {κ : ι → Sort*} (f : ∀ a, κ a → L),
      (⨅ i, ⨆ j, f i j) = ⨆ g : ∀ i, κ i, ⨅ i, f i (g i) := by
  intro ι κ f
  let instCD : CompletelyDistribLattice L :=
    Order.completelyDistribLatticeOfIsSupDenseCompleteSupPrime he.isSupDense_completeSupPrime
  exact @iInf_iSup_eq L ι κ instCD f

/-- **Self-canonical extension for finite complete lattices**: every finite complete lattice `A` is
its own canonical extension via `OrderHom.id`. -/
theorem finiteLattice_selfIsCanonicalExtension {A : Type u} [CompleteLattice A] [Finite A] :
    Order.IsCanonicalExtension (OrderHom.id : A →o A) where
  sSup_closed_le x := by
    refine le_antisymm (sSup_le fun _ hk ↦ hk.2) ?_
    exact le_sSup ⟨Order.isClosedElem_emb OrderHom.id x, le_rfl⟩
  sInf_open_ge x := by
    refine le_antisymm ?_ (le_sInf fun _ ho ↦ ho.2)
    exact sInf_le ⟨Order.isOpenElem_emb OrderHom.id x, le_rfl⟩
  compact F I hFne hFdir hIne hIdir hle := by
    have hFfin : F.Finite := Set.toFinite F
    have hIfin : I.Finite := Set.toFinite I
    obtain ⟨a, haF, ha_min⟩ := exists_le_of_finset_subset_directed hFne hFdir hFfin.toFinset
      (fun x hx ↦ hFfin.mem_toFinset.mp hx)
    obtain ⟨b, hbI, hb_max⟩ := exists_ge_of_finset_subset_directed hIne hIdir hIfin.toFinset
      (fun y hy ↦ hIfin.mem_toFinset.mp hy)
    have ha_eq : sInf (OrderHom.id '' F) = a := by
      rw [show (⇑(OrderHom.id : A →o A) '' F) = F from Set.image_id F]
      exact le_antisymm (sInf_le haF) (le_sInf fun x hx ↦ ha_min x (hFfin.mem_toFinset.mpr hx))
    have hb_eq : sSup (OrderHom.id '' I) = b := by
      rw [show (⇑(OrderHom.id : A →o A) '' I) = I from Set.image_id I]
      exact le_antisymm (sSup_le fun y hy ↦ hb_max y (hIfin.mem_toFinset.mpr hy)) (le_sSup hbI)
    rw [ha_eq, hb_eq] at hle
    exact ⟨a, haF, b, hbI, hle⟩

/-- **Self-canonical extension for finite Boolean algebras**: every finite complete Boolean algebra
is a Jónsson–Tarski canonical extension of itself via `BoundedLatticeHom.id`. -/
theorem finiteBooleanAlgebra_selfIsCanonicalExtension {A : Type u} [CompleteBooleanAlgebra A]
    [Finite A] :
    BooleanAlgebra.IsCanonicalExtension (BoundedLatticeHom.id A) := by
  rw [booleanCanonicalExt_iff_latticeCanonicalExt]
  change Order.IsCanonicalExtension (OrderHom.id : A →o A)
  exact finiteLattice_selfIsCanonicalExtension

/-- Any finite complete lattice `A` is canonically order-isomorphic to `Order.CanonicalExtension A`
fixing `A` (so `Order.CanonicalExtension.toCE` is surjective). -/
noncomputable def finiteLatticeOrderIsoCanonicalExtension (A : Type u) [CompleteLattice A]
    [Finite A] :
    A ≃o Order.CanonicalExtension A :=
  Order.IsCanonicalExtension.orderIso finiteLattice_selfIsCanonicalExtension
    canonicalExtension_isLatticeCanonicalExt

/-- `finiteLatticeOrderIsoCanonicalExtension A` agrees with `Order.CanonicalExtension.toCE`. -/
@[simp, grind =]
theorem finiteLatticeOrderIsoCanonicalExtension_apply {A : Type u} [CompleteLattice A]
    [Finite A] (a : A) :
    finiteLatticeOrderIsoCanonicalExtension A a = Order.CanonicalExtension.toCE a :=
  Order.IsCanonicalExtension.orderIso_apply_emb finiteLattice_selfIsCanonicalExtension
    canonicalExtension_isLatticeCanonicalExt a

/-- `(finiteLatticeOrderIsoCanonicalExtension A).symm` sends `toCE a` back to `a`. -/
@[simp, grind =]
theorem finiteLatticeOrderIsoCanonicalExtension_symm_toCE {A : Type u} [CompleteLattice A]
    [Finite A] (a : A) :
    (finiteLatticeOrderIsoCanonicalExtension A).symm (Order.CanonicalExtension.toCE a) = a :=
  Order.IsCanonicalExtension.orderIso_symm_apply_emb finiteLattice_selfIsCanonicalExtension
    canonicalExtension_isLatticeCanonicalExt a

end TransportUniquenessFinite

/-! ### Non-Degenerate Infinite and Finite Triple-Silo Witnesses -/

section Witnesses

/-- **Infinite triple-silo witness**: the finite–cofinite Boolean subalgebra of `Set ℕ` is an
infinite incomplete Boolean algebra with infinitely many atoms whose Stone canonical extension
satisfies both `BooleanAlgebra.IsCanonicalExtension` and `Order.IsCanonicalExtension`, and whose
three canonical extension realizations (`Order.CanonicalExtension B`, `Order.CanonicalExt B`, and
`Set (StoneSpectrum B)`) are pairwise canonically order-isomorphic fixing `B`. -/
theorem natCofiniteBoolean_tripleSilo_witness :
    ∃ (B : Type) (_ : BooleanAlgebra B),
      Infinite B ∧
      Infinite {p : B // IsAtom p} ∧
      (∃ 𝒜 : Set B, ¬ ∃ s : B, IsLUB 𝒜 s) ∧
      BooleanAlgebra.IsCanonicalExtension (StoneSpectrum.canonicalExtensionEmb B) ∧
      Order.IsCanonicalExtension (OrderHom.ofClass (StoneSpectrum.canonicalExtensionEmb B)) ∧
      Order.IsCanonicalExtension (Order.CanonicalExtension.emb (A := B)).toOrderHom ∧
      Order.IsCanonicalExtension (Order.CanonicalExt.emb B) ∧
      Nonempty (Order.CanonicalExtension B ≃o Set (StoneSpectrum B)) ∧
      Nonempty (Order.CanonicalExt B ≃o Set (StoneSpectrum B)) ∧
      Nonempty (Order.CanonicalExtension B ≃o Order.CanonicalExt B) := by
  let B_lat : Sublattice (Set ℕ) :=
    { carrier := {S : Set ℕ | S.Finite ∨ Sᶜ.Finite}
      supClosed' := fun _ hS _ hT ↦ by
        rcases hS with hS | hSc
        · rcases hT with hT | hTc
          · exact Or.inl (hS.union hT)
          · exact Or.inr (hTc.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
        · exact Or.inr (hSc.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
      infClosed' := fun _ hS _ hT ↦ by
        rcases hS with hS | hSc
        · exact Or.inl (hS.subset Set.inter_subset_left)
        · rcases hT with hT | hTc
          · exact Or.inl (hT.subset Set.inter_subset_right)
          · exact Or.inr (by rw [Set.compl_inter]; exact hSc.union hTc) }
  let B_sub : BooleanSubalgebra (Set ℕ) :=
    { toSublattice := B_lat
      compl_mem' := fun {S} hS ↦ by
        rcases hS with hS | hSc
        · exact Or.inr (by simpa using hS)
        · exact Or.inl hSc
      bot_mem' := Or.inl Set.finite_empty }
  let sing : ℕ → ↥B_sub := fun n ↦ ⟨{n}, Or.inl (Set.finite_singleton n)⟩
  have hsing_inj : Function.Injective sing := fun m n hmn ↦
    Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val hmn)
  have hsing_atom : ∀ n : ℕ, IsAtom (sing n) := fun n ↦ by
    refine ⟨fun hbot ↦ ?_, fun y hy ↦ ?_⟩
    · have hmem : n ∈ (sing n : Set ℕ) := rfl
      have hbot_coe : ((⊥ : ↥B_sub) : Set ℕ) = ∅ := rfl
      rw [hbot, hbot_coe] at hmem
      exact hmem
    · by_contra hybot
      have hne : (y : Set ℕ).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hempty
        exact hybot (Subtype.ext hempty)
      obtain ⟨k, hk⟩ := hne
      have hkn : k ∈ ({n} : Set ℕ) := hy.le hk
      rw [Set.mem_singleton_iff] at hkn
      subst hkn
      exact hy.not_ge (fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hk)
  let 𝒜 : Set ↥B_sub := Set.range (fun n : ℕ ↦ sing (2 * n))
  have hno_lub : ∃ 𝒜' : Set ↥B_sub, ¬ ∃ s : ↥B_sub, IsLUB 𝒜' s := by
    refine ⟨𝒜, ?_⟩
    rintro ⟨s, hs⟩
    have hinf_even : ∀ n : ℕ, 2 * n ∈ (s : Set ℕ) := fun n ↦
      (hs.1 ⟨n, rfl⟩) (Set.mem_singleton (2 * n))
    have hnot_fin : ¬ (s : Set ℕ).Finite := fun hs_fin ↦ by
      have himg_fin : (Set.range (fun n : ℕ ↦ 2 * n)).Finite :=
        hs_fin.subset (by rintro _ ⟨n, rfl⟩; exact hinf_even n)
      exact Set.infinite_range_of_injective (fun a b h ↦ by omega) himg_fin
    have hcompl_fin : (s : Set ℕ)ᶜ.Finite := s.2.resolve_left hnot_fin
    let m : ℕ := hcompl_fin.toFinset.sup id + 1
    let k : ℕ := 2 * m + 1
    have hk_not_compl : k ∉ (s : Set ℕ)ᶜ := fun hk_c ↦ by
      have hk_le : k ≤ hcompl_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hcompl_fin.mem_toFinset.mpr hk_c)
      omega
    have hk_in_s : k ∈ (s : Set ℕ) := not_not.mp hk_not_compl
    have hs'_mem : ((s : Set ℕ) \ {k}) ∈ B_sub := Or.inr <| by
      rw [show ((s : Set ℕ) \ {k})ᶜ = (s : Set ℕ)ᶜ ∪ {k} by
        ext z; by_cases hz : z ∈ (s : Set ℕ) <;> simp [hz, or_comm]]
      exact hcompl_fin.union (Set.finite_singleton k)
    let s' : ↥B_sub := ⟨(s : Set ℕ) \ {k}, hs'_mem⟩
    have hs'_ub : s' ∈ upperBounds 𝒜 := by
      rintro _ ⟨n, rfl⟩ z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨hinf_even n, ?_⟩
      intro hEq
      rw [Set.mem_singleton_iff] at hEq
      omega
    have hle : s ≤ s' := hs.2 hs'_ub
    exact (hle hk_in_s).2 rfl
  refine ⟨↥B_sub, inferInstance, Infinite.of_injective sing hsing_inj,
    Infinite.of_injective (fun n ↦ ⟨sing n, hsing_atom n⟩)
      (fun m n hmn ↦ hsing_inj (congrArg Subtype.val hmn)),
    hno_lub,
    StoneSpectrum.isCanonicalExtension_canonicalExtensionEmb _,
    stoneSpectrum_isLatticeCanonicalExt _,
    canonicalExtension_isLatticeCanonicalExt,
    Order.CanonicalExt.isCanonicalExtension _,
    ⟨canonicalExtensionOrderIsoStoneSpectrumSet _⟩,
    ⟨canonicalExtOrderIsoStoneSpectrumSet _⟩,
    ⟨canonicalExtensionOrderIsoCanonicalExt _⟩⟩

/-- **Finite non-chain self-extension witness**: the 4-element Boolean algebra `Set Bool`
satisfies both finite self-canonical-extension theorems and is order-isomorphic to
`Order.CanonicalExtension (Set Bool)`. -/
theorem boolProd_finiteSelfCanonicalExt_witness :
    Nontrivial (Set Bool) ∧
    Order.IsCanonicalExtension (OrderHom.id : Set Bool →o Set Bool) ∧
    BooleanAlgebra.IsCanonicalExtension (BoundedLatticeHom.id (Set Bool)) ∧
    Function.Surjective (Order.CanonicalExtension.toCE :
      Set Bool → Order.CanonicalExtension (Set Bool)) := by
  refine ⟨inferInstance, finiteLattice_selfIsCanonicalExtension,
    finiteBooleanAlgebra_selfIsCanonicalExtension, ?_⟩
  intro x
  refine ⟨(finiteLatticeOrderIsoCanonicalExtension (Set Bool)).symm x, ?_⟩
  rw [← finiteLatticeOrderIsoCanonicalExtension_apply]
  exact (finiteLatticeOrderIsoCanonicalExtension (Set Bool)).apply_symm_apply x

end Witnesses

end Order.CanonicalExtSiloInterop
