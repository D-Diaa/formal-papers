module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Specialization

import Mathlib.SetTheory.Cardinal.Basic

/-!
# $\kappa$-Meets, $\kappa$-Web Spaces, and $\kappa$-Meet-Subsemilattice Bases

This module defines the order-theoretic and topological primitives for $\kappa$-web spaces and
neighborhood bases of $\kappa$-meet-subsemilattices, following Ern\'e's cardinal-parameterized
distributivity and web-space framework:

- `PaperLib.Order.HasKappaMeets`: existence of greatest lower bounds for all subsets of cardinality
  strictly smaller than $\kappa : \mathrm{WithTop}\ \mathrm{Cardinal}$, together with downward
  monotonicity in $\kappa$ (`PaperLib.Order.hasKappaMeets_of_le`) and sufficiency of a greatest
  element and binary meets for all $\kappa \le \aleph_0$
  (`PaperLib.Order.hasKappaMeets_of_isTop_of_binary`).
- `PaperLib.TopologicalSpace.specLowerBounds`: the specialization lower-bound locus $A^\downarrow$
  of all points $y \in Y$ specializing below every $a \in A$ in `Specialization Y`.
- `PaperLib.TopologicalSpace.IsKappaWebSpace`: $\kappa$-web spaces, where every neighborhood $U$ of
  $x$ admits a subneighborhood $V$ such that every subset $A$ with $x \in A \subseteq V$ and
  $|A| < \kappa$ has a specialization lower bound in $U$, together with downward monotonicity
  (`PaperLib.TopologicalSpace.IsKappaWebSpace.of_le`) and the universal $2$-web property
  (`PaperLib.TopologicalSpace.isKappaWebSpace_two`).
- `PaperLib.TopologicalSpace.IsWideWebSpace`: wide web spaces, defined as $\aleph_0$-web spaces,
  together with the finite-subset characterization (`PaperLib.TopologicalSpace.isWideWebSpace_iff`).
- `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice` and
  `PaperLib.TopologicalSpace.HasKappaMeetSubsemilatticeBasis`: subsets closed under meets of
  $< \kappa$ elements in the ambient specialization preorder, closure under binary and nonempty
  finite meets for $3 \le \kappa$
  (`PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice.closed_binary_meet`,
  `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice.closed_finset_meet`), and neighborhood bases
  thereof.

## Main declarations

- `PaperLib.Order.HasKappaMeets`, `PaperLib.Order.hasKappaMeets_def`,
  `PaperLib.Order.hasKappaMeets_iff`, `PaperLib.Order.hasKappaMeets_of_le`,
  `PaperLib.Order.hasKappaMeets_of_isTop_of_binary`
- `PaperLib.TopologicalSpace.specLowerBounds`, `PaperLib.TopologicalSpace.specLowerBounds_def`,
  `PaperLib.TopologicalSpace.mem_specLowerBounds_iff`,
  `PaperLib.TopologicalSpace.specLowerBounds_antitone`,
  `PaperLib.TopologicalSpace.mem_specLowerBounds_singleton`
- `PaperLib.TopologicalSpace.IsKappaWebSpace`, `PaperLib.TopologicalSpace.isKappaWebSpace_iff`,
  `PaperLib.TopologicalSpace.IsKappaWebSpace.of_le`,
  `PaperLib.TopologicalSpace.isKappaWebSpace_two`
- `PaperLib.TopologicalSpace.IsWideWebSpace`,
  `PaperLib.TopologicalSpace.instIsKappaWebSpaceAleph0`,
  `PaperLib.TopologicalSpace.isWideWebSpace_iff`,
  `PaperLib.TopologicalSpace.isWideWebSpace_iff_isKappaWebSpace_aleph0`
- `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice`,
  `PaperLib.TopologicalSpace.isKappaMeetSubsemilattice_def`,
  `PaperLib.TopologicalSpace.isKappaMeetSubsemilattice_iff`,
  `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice.of_le`,
  `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice.closed_binary_meet`,
  `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice.closed_finset_meet`
- `PaperLib.TopologicalSpace.HasKappaMeetSubsemilatticeBasis`,
  `PaperLib.TopologicalSpace.hasKappaMeetSubsemilatticeBasis_iff`,
  `PaperLib.TopologicalSpace.HasKappaMeetSubsemilatticeBasis.of_le`
-/

public section

universe u

open scoped Cardinal

private lemma isGLB_insert_of_isGLB {P : Type*} [Preorder P] {S : Set P} {x m₀ m : P}
    (hm₀ : IsGLB S m₀) (hm : IsGLB {x, m₀} m) : IsGLB (insert x S) m := by
  refine ⟨fun z hz ↦ ?_, fun b hb ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · exact hm.1 (Set.mem_insert _ _)
    · exact (hm.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))).trans (hm₀.1 hzS)
  · refine hm.2 fun z hz ↦ ?_
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact hb (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hz']
      exact hm₀.2 fun y hyS ↦ hb (Set.mem_insert_of_mem _ hyS)

namespace PaperLib.Order

open Set

/-- A preorder `P` has $\kappa$-meets if every subset $F \subseteq P$ of cardinality strictly
smaller than $\kappa$ (possibly $\infty = \top$) admits a greatest lower bound in `P`. -/
@[expose] def HasKappaMeets (P : Type u) [Preorder P] (κ : WithTop Cardinal.{u}) : Prop :=
  ∀ F : Set P, (#F : WithTop Cardinal.{u}) < κ → ∃ m : P, IsGLB F m

/-- Definitional unfolding of `PaperLib.Order.HasKappaMeets`. -/
theorem hasKappaMeets_def (P : Type u) [Preorder P] (κ : WithTop Cardinal.{u}) :
    HasKappaMeets P κ =
      (∀ F : Set P, (#F : WithTop Cardinal.{u}) < κ → ∃ m : P, IsGLB F m) :=
  rfl

/-- Characterization of `PaperLib.Order.HasKappaMeets` via greatest lower bounds of $\kappa$-small
sets. -/
@[grind =]
theorem hasKappaMeets_iff {P : Type u} [Preorder P] {κ : WithTop Cardinal.{u}} :
    HasKappaMeets P κ ↔
      ∀ F : Set P, (#F : WithTop Cardinal.{u}) < κ → ∃ m : P, IsGLB F m :=
  Iff.rfl

/-- Having $\kappa$-meets is antitone in the cardinal bound $\kappa$. -/
theorem hasKappaMeets_of_le {P : Type u} [Preorder P] {κ₁ κ₂ : WithTop Cardinal.{u}}
    (hP : HasKappaMeets P κ₂) (hκ : κ₁ ≤ κ₂) : HasKappaMeets P κ₁ :=
  fun F hF ↦ hP F (hF.trans_le hκ)

/-- Any preorder with a greatest element and all binary meets has $\kappa$-meets for every
$\kappa \le \aleph_0$. -/
theorem hasKappaMeets_of_isTop_of_binary {P : Type u} [Preorder P]
    (htop : ∃ t : P, IsTop t) (hbin : ∀ x y : P, ∃ m : P, IsGLB {x, y} m)
    {κ : WithTop Cardinal.{u}} (hκ : κ ≤ (Cardinal.aleph0 : WithTop Cardinal.{u})) :
    HasKappaMeets P κ := by
  classical
  intro F hF
  have hFfin : F.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, ← WithTop.coe_lt_coe]
    exact hF.trans_le hκ
  obtain ⟨t, ht⟩ := htop
  have hfin : ∀ s : Finset P, ∃ m : P, IsGLB (s : Set P) m := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨t, by simpa using ht⟩
    | insert a s _ ih =>
      obtain ⟨m₀, hm₀⟩ := ih
      obtain ⟨m, hm⟩ := hbin a m₀
      exact ⟨m, Finset.coe_insert a s ▸ isGLB_insert_of_isGLB hm₀ hm⟩
  lift F to Finset P using hFfin
  exact hfin F

end PaperLib.Order

namespace PaperLib.TopologicalSpace

open Set _root_.TopologicalSpace
open scoped Topology

section SpecLowerBounds

variable {Y : Type*} [TopologicalSpace Y]

/-- The set $A^\downarrow$ of all common lower bounds of $A \subseteq Y$ in the specialization
preorder of $Y$. -/
@[expose] def specLowerBounds (A : Set Y) : Set Y :=
  {y : Y | ∀ a ∈ A, Specialization.toEquiv y ≤ Specialization.toEquiv a}

/-- Explicit set-builder formula for `PaperLib.TopologicalSpace.specLowerBounds`. -/
theorem specLowerBounds_def (A : Set Y) :
    specLowerBounds A = {y : Y | ∀ a ∈ A, Specialization.toEquiv y ≤ Specialization.toEquiv a} :=
  rfl

/-- A point $y$ lies in `PaperLib.TopologicalSpace.specLowerBounds A` if and only if every $a \in A$
specializes to $y$. -/
@[grind =]
theorem mem_specLowerBounds_iff {A : Set Y} {y : Y} :
    y ∈ specLowerBounds A ↔ ∀ a ∈ A, a ⤳ y :=
  Iff.rfl

/-- Taking specialization lower bounds is antitone with respect to set inclusion. -/
theorem specLowerBounds_antitone : Antitone (specLowerBounds : Set Y → Set Y) :=
  fun _ _ h _ hy a ha ↦ hy a (h ha)

/-- Membership in `PaperLib.TopologicalSpace.specLowerBounds {x}` is equivalent to specialization
from `x`. -/
theorem mem_specLowerBounds_singleton {x y : Y} :
    y ∈ specLowerBounds ({x} : Set Y) ↔ x ⤳ y := by
  simp [mem_specLowerBounds_iff]

end SpecLowerBounds

section WebSpace

/-- A topological space $Y$ is a *$\kappa$-web space* if every neighborhood $U$ of $x \in Y$
contains a neighborhood $V$ of $x$ such that every subset $A$ with $x \in A \subseteq V$ and
$|A| < \kappa$ admits a common specialization lower bound in $U$. -/
class IsKappaWebSpace (Y : Type u) [TopologicalSpace Y] (κ : WithTop Cardinal.{u}) : Prop where
  /-- Local specialization lower-bound witness for $\kappa$-small subsets around any point. -/
  exists_nhds_specLowerBounds_inter_nonempty :
    ∀ (x : Y) (U : Set Y), U ∈ 𝓝 x →
      ∃ V ∈ 𝓝 x, ∀ A : Set Y, x ∈ A → A ⊆ V → (#A : WithTop Cardinal.{u}) < κ →
        (specLowerBounds A ∩ U).Nonempty

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.IsKappaWebSpace`. -/
@[grind =]
theorem isKappaWebSpace_iff {Y : Type u} [TopologicalSpace Y] {κ : WithTop Cardinal.{u}} :
    IsKappaWebSpace Y κ ↔
      ∀ (x : Y) (U : Set Y), U ∈ 𝓝 x →
        ∃ V ∈ 𝓝 x, ∀ A : Set Y, x ∈ A → A ⊆ V → (#A : WithTop Cardinal.{u}) < κ →
          (specLowerBounds A ∩ U).Nonempty :=
  ⟨fun h ↦ h.exists_nhds_specLowerBounds_inter_nonempty, fun h ↦ ⟨h⟩⟩

/-- Being a $\kappa$-web space is antitone in the cardinal bound $\kappa$. -/
theorem IsKappaWebSpace.of_le {Y : Type u} [TopologicalSpace Y] {κ₁ κ₂ : WithTop Cardinal.{u}}
    [hY : IsKappaWebSpace Y κ₂] (hκ : κ₁ ≤ κ₂) : IsKappaWebSpace Y κ₁ :=
  ⟨fun x U hU ↦
    let ⟨V, hV, hAV⟩ := hY.exists_nhds_specLowerBounds_inter_nonempty x U hU
    ⟨V, hV, fun A hxA hsub hcard ↦ hAV A hxA hsub (hcard.trans_le hκ)⟩⟩

/-- Every topological space is a $2$-web space. -/
theorem isKappaWebSpace_two (Y : Type u) [TopologicalSpace Y] :
    IsKappaWebSpace Y (2 : WithTop Cardinal.{u}) := by
  refine ⟨fun x U hU ↦ ⟨U, hU, fun A hxA hAU hcard ↦ ?_⟩⟩
  have hcard2 : #A < (2 : Cardinal.{u}) := by
    rw [← WithTop.coe_ofNat 2, WithTop.coe_lt_coe] at hcard
    exact hcard
  have hle1 : #A ≤ 1 := by
    rw [← one_add_one_eq_two, ← Nat.cast_one] at hcard2
    exact Cardinal.lt_natCast_add_one_iff.mp hcard2
  have hsub : A.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp hle1
  refine ⟨x, ?_, hAU hxA⟩
  rw [mem_specLowerBounds_iff]
  intro a ha
  rw [hsub ha hxA]

/-- A topological space $Y$ is a *wide web space* if it is an $\aleph_0$-web space. -/
class IsWideWebSpace (Y : Type u) [TopologicalSpace Y] : Prop where
  /-- Every wide web space is an $\aleph_0$-web space. -/
  isKappaWebSpace_aleph0 : IsKappaWebSpace Y (Cardinal.aleph0 : WithTop Cardinal.{u})

/-- Every wide web space is an $\aleph_0$-web space as a typeclass instance. -/
instance instIsKappaWebSpaceAleph0 {Y : Type u} [TopologicalSpace Y] [IsWideWebSpace Y] :
    IsKappaWebSpace Y (Cardinal.aleph0 : WithTop Cardinal.{u}) :=
  IsWideWebSpace.isKappaWebSpace_aleph0

/-- Equivalence between `PaperLib.TopologicalSpace.IsWideWebSpace Y` and
`PaperLib.TopologicalSpace.IsKappaWebSpace Y (Cardinal.aleph0 : WithTop Cardinal.{u})`. -/
theorem isWideWebSpace_iff_isKappaWebSpace_aleph0 {Y : Type u} [TopologicalSpace Y] :
    IsWideWebSpace Y ↔ IsKappaWebSpace Y (Cardinal.aleph0 : WithTop Cardinal.{u}) :=
  ⟨fun h ↦ h.isKappaWebSpace_aleph0, fun h ↦ ⟨h⟩⟩

/-- Finite-subset characterization of `PaperLib.TopologicalSpace.IsWideWebSpace`. -/
@[grind =]
theorem isWideWebSpace_iff {Y : Type u} [TopologicalSpace Y] :
    IsWideWebSpace Y ↔
      ∀ (x : Y) (U : Set Y), U ∈ 𝓝 x →
        ∃ V ∈ 𝓝 x, ∀ A : Set Y, x ∈ A → A ⊆ V → A.Finite →
          (specLowerBounds A ∩ U).Nonempty := by
  simp only [isWideWebSpace_iff_isKappaWebSpace_aleph0, isKappaWebSpace_iff,
    WithTop.coe_lt_coe, Cardinal.lt_aleph0_iff_set_finite]

end WebSpace

section MeetSubsemilattice

/-- A subset $N \subseteq Y$ is a *$\kappa$-meet-subsemilattice* if every subset $F \subseteq N$
of cardinality strictly smaller than $\kappa$ admits a greatest lower bound in the specialization
preorder of $Y$ that belongs to $N$. -/
@[expose] def IsKappaMeetSubsemilattice {Y : Type u} [TopologicalSpace Y]
    (κ : WithTop Cardinal.{u}) (N : Set Y) : Prop :=
  ∀ F : Set Y, F ⊆ N → (#F : WithTop Cardinal.{u}) < κ →
    ∃ m ∈ N, IsGLB (Specialization.toEquiv '' F) (Specialization.toEquiv m)

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice`. -/
theorem isKappaMeetSubsemilattice_def {Y : Type u} [TopologicalSpace Y]
    (κ : WithTop Cardinal.{u}) (N : Set Y) :
    IsKappaMeetSubsemilattice κ N =
      (∀ F : Set Y, F ⊆ N → (#F : WithTop Cardinal.{u}) < κ →
        ∃ m ∈ N, IsGLB (Specialization.toEquiv '' F) (Specialization.toEquiv m)) :=
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsKappaMeetSubsemilattice` via ambient
specialization greatest lower bounds in $N$. -/
@[grind =]
theorem isKappaMeetSubsemilattice_iff {Y : Type u} [TopologicalSpace Y]
    {κ : WithTop Cardinal.{u}} {N : Set Y} :
    IsKappaMeetSubsemilattice κ N ↔
      ∀ F : Set Y, F ⊆ N → (#F : WithTop Cardinal.{u}) < κ →
        ∃ m ∈ N, IsGLB (Specialization.toEquiv '' F) (Specialization.toEquiv m) :=
  Iff.rfl

/-- Being a $\kappa$-meet-subsemilattice is antitone in the cardinal bound $\kappa$. -/
theorem IsKappaMeetSubsemilattice.of_le {Y : Type u} [TopologicalSpace Y]
    {κ₁ κ₂ : WithTop Cardinal.{u}} {N : Set Y} (hN : IsKappaMeetSubsemilattice κ₂ N)
    (hκ : κ₁ ≤ κ₂) : IsKappaMeetSubsemilattice κ₁ N :=
  fun F hFN hcard ↦ hN F hFN (hcard.trans_le hκ)

/-- For $3 \le \kappa$, every $\kappa$-meet-subsemilattice $N \subseteq Y$ is closed under binary
meets in the specialization preorder. -/
theorem IsKappaMeetSubsemilattice.closed_binary_meet {Y : Type u} [TopologicalSpace Y]
    {κ : WithTop Cardinal.{u}} {N : Set Y} (hN : IsKappaMeetSubsemilattice κ N)
    (hκ : (3 : WithTop Cardinal.{u}) ≤ κ) {x y : Y} (hx : x ∈ N) (hy : y ∈ N) :
    ∃ m ∈ N, IsGLB ({Specialization.toEquiv x, Specialization.toEquiv y} : Set (Specialization Y))
      (Specialization.toEquiv m) := by
  have hsub : ({x, y} : Set Y) ⊆ N :=
    Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩
  have hcard : (#({x, y} : Set Y) : WithTop Cardinal.{u}) < κ := by
    have hle : #({x, y} : Set Y) ≤ (2 : Cardinal.{u}) := by
      calc
        #(insert x ({y} : Set Y) : Set Y) ≤ #({y} : Set Y) + 1 := Cardinal.mk_insert_le
        _ = 1 + 1 := by rw [Cardinal.mk_singleton]
        _ = 2 := one_add_one_eq_two
    have hlt : (#({x, y} : Set Y) : WithTop Cardinal.{u}) < (3 : WithTop Cardinal.{u}) := by
      rw [← WithTop.coe_ofNat 3, WithTop.coe_lt_coe]
      exact hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self 2))
    exact hlt.trans_le hκ
  obtain ⟨m, hmN, hm⟩ := hN {x, y} hsub hcard
  exact ⟨m, hmN, Set.image_pair Specialization.toEquiv x y ▸ hm⟩

/-- For $3 \le \kappa$, every $\kappa$-meet-subsemilattice $N \subseteq Y$ contains a greatest
lower bound for every nonempty finite subset of $N$. -/
theorem IsKappaMeetSubsemilattice.closed_finset_meet {Y : Type u} [TopologicalSpace Y]
    {κ : WithTop Cardinal.{u}} {N : Set Y} (hN : IsKappaMeetSubsemilattice κ N)
    (hκ : (3 : WithTop Cardinal.{u}) ≤ κ) {s : Finset Y} (hsne : s.Nonempty)
    (hsN : (s : Set Y) ⊆ N) :
    ∃ m ∈ N, IsGLB (Specialization.toEquiv '' (s : Set Y)) (Specialization.toEquiv m) := by
  classical
  revert hsne hsN
  induction s using Finset.induction_on with
  | empty =>
    intro hsne _
    exact absurd hsne Finset.not_nonempty_empty
  | insert a s _ ih =>
    intro _ hsN
    have haN : a ∈ N := hsN (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    rcases s.eq_empty_or_nonempty with rfl | hsne'
    · refine ⟨a, haN, ?_⟩
      simp [isGLB_singleton]
    · have hsN' : (s : Set Y) ⊆ N := fun x hx ↦
        hsN (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      obtain ⟨m₀, hm₀N, hm₀⟩ := ih hsne' hsN'
      obtain ⟨m, hmN, hm⟩ := hN.closed_binary_meet hκ haN hm₀N
      refine ⟨m, hmN, ?_⟩
      rw [Finset.coe_insert, Set.image_insert_eq]
      exact isGLB_insert_of_isGLB hm₀ hm

/-- A topological space $Y$ has a *neighborhood basis of $\kappa$-meet-subsemilattices* if every
neighborhood of any point $x \in Y$ contains a neighborhood of $x$ that is a
$\kappa$-meet-subsemilattice. -/
class HasKappaMeetSubsemilatticeBasis (Y : Type u) [TopologicalSpace Y]
    (κ : WithTop Cardinal.{u}) : Prop where
  /-- Existence of a $\kappa$-meet-subsemilattice neighborhood inside any given neighborhood. -/
  exists_nhds_isKappaMeetSubsemilattice :
    ∀ (x : Y) (U : Set Y), U ∈ 𝓝 x → ∃ N ∈ 𝓝 x, N ⊆ U ∧ IsKappaMeetSubsemilattice κ N

/-- Unfolding equivalence for `PaperLib.TopologicalSpace.HasKappaMeetSubsemilatticeBasis`. -/
@[grind =]
theorem hasKappaMeetSubsemilatticeBasis_iff {Y : Type u} [TopologicalSpace Y]
    {κ : WithTop Cardinal.{u}} :
    HasKappaMeetSubsemilatticeBasis Y κ ↔
      ∀ (x : Y) (U : Set Y), U ∈ 𝓝 x → ∃ N ∈ 𝓝 x, N ⊆ U ∧ IsKappaMeetSubsemilattice κ N :=
  ⟨fun h ↦ h.exists_nhds_isKappaMeetSubsemilattice, fun h ↦ ⟨h⟩⟩

/-- Having a neighborhood basis of $\kappa$-meet-subsemilattices is antitone in $\kappa$. -/
theorem HasKappaMeetSubsemilatticeBasis.of_le {Y : Type u} [TopologicalSpace Y]
    {κ₁ κ₂ : WithTop Cardinal.{u}} [hY : HasKappaMeetSubsemilatticeBasis Y κ₂] (hκ : κ₁ ≤ κ₂) :
    HasKappaMeetSubsemilatticeBasis Y κ₁ :=
  ⟨fun x U hU ↦
    let ⟨N, hNx, hNU, hN⟩ := hY.exists_nhds_isKappaMeetSubsemilattice x U hU
    ⟨N, hNx, hNU, hN.of_le hκ⟩⟩

end MeetSubsemilattice

end PaperLib.TopologicalSpace
