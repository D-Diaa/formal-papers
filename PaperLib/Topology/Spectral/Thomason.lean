module

public import PaperLib.Topology.Sets.SpecializationClosure.Defs
public import PaperLib.Topology.Sets.SpecializationClosure.Thomason
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Poset Non-Generization Sets, the Frame of Thomason Subsets, and Prime Spectra

This module develops three foundational components connecting order-theoretic specialization,
Thomason subsets of spectral and Noetherian spaces, and the Zariski prime spectrum:

1. **Poset non-generization upper sets and one-point support isolation**: on any type $(P, \le)$,
   `Order.nonGenerizationSet p` is $\{q \in P \mid \neg(q \le p)\}$. On a partial order, removing
   `Order.nonGenerizationSet p` from `Set.Ici p` isolates $\{p\}$
   (`Set.Ici_sdiff_nonGenerizationSet`), supplying Benson–Iyengar–Krause one-point support
   isolation alongside covariant bridges to `PaperLib.TopologicalSpace.specializationClosure`
   and `PaperLib.TopologicalSpace.nonGenerizationLocus`.
2. **The complete frame of Thomason subsets**: for any topological space $X$,
   `TopologicalSpace.ThomasonSubset X` bundles subsets satisfying
   `PaperLib.TopologicalSpace.IsThomasonSubset` into an `Order.Frame` with contravariant
   functoriality along `SpectralMap`, complement duality with generalization-stable
   pro-constructible subsets on compact, quasi-sober, quasi-separated prespectral spaces, and
   order isomorphisms with specialization-stable and upper sets on Noetherian spaces.
3. **Prime spectra of commutative and Noetherian semirings**: on `PrimeSpectrum R`, stability under
   specialization coincides with `IsUpperSet` and Zariski-cone containment, removing
   `PaperLib.TopologicalSpace.nonGenerizationLocus p` from `PrimeSpectrum.zeroLocus p.asIdeal`
   isolates $\{p\}$, every Zariski-closed subset $V(I)$ over a Noetherian ring decomposes as a
   finite union over minimal primes of $I$, and Thomason subsets coincide with upper sets,
   witnessed concretely on $\mathrm{Spec}(\mathbb{Z})$ and $\mathrm{Fin}\,2$.

## Main declarations

- `Order.nonGenerizationSet`, `Order.isUpperSet_nonGenerizationSet`,
  `Order.nonGenerizationSet_subset_iff`, `Order.nonGenerizationSet_inj`.
- `Set.Ici_sdiff_nonGenerizationSet`, `Set.sdiff_eq_singleton_iff`.
- `TopologicalSpace.stableUnderSpecialization_iff_isUpperSet_of_forall_specializes`,
  `TopologicalSpace.specializationClosure_eq_upperClosure_of_forall_specializes`,
  `TopologicalSpace.closure_singleton_eq_Ici_of_forall_specializes`,
  `TopologicalSpace.nonGenerizationLocus_eq_nonGenerizationSet_of_forall_specializes`.
- `TopologicalSpace.isThomasonSubset_iff_exists_isOpen_isCompact_biUnion_compl`,
  `TopologicalSpace.ThomasonSubset`, `TopologicalSpace.ThomasonSubset.comap`,
  `TopologicalSpace.ThomasonSubset.comapOrderIso`,
  `TopologicalSpace.ThomasonSubset.complProConstructibleOrderIso`,
  `TopologicalSpace.ThomasonSubset.orderIsoStableUnderSpecialization`,
  `TopologicalSpace.ThomasonSubset.orderIsoUpperSetDual`.
- `PrimeSpectrum.stableUnderSpecialization_iff_isUpperSet`,
  `PrimeSpectrum.stableUnderSpecialization_iff_zeroLocus_subset`,
  `PrimeSpectrum.isUpperSet_iff_zeroLocus_subset`,
  `PrimeSpectrum.zeroLocus_sdiff_nonGenerizationLocus`,
  `PrimeSpectrum.exists_finset_minimalPrimes_zeroLocus_eq_biUnion`,
  `PrimeSpectrum.isThomasonSubset_iff_isUpperSet`,
  `PrimeSpectrum.thomasonSubsetOrderIsoUpperSetDual`.
-/

@[expose] public section

open Set Topology

/-! ### Poset non-generization upper sets and one-point support isolation -/

namespace Order

section LE

variable {P : Type*} [LE P]

/-- The poset non-generization set $\{q \in P \mid \neg(q \le p)\}$ of a point $p \in P$,
consisting of all elements of $P$ that do not lie below $p$. -/
def nonGenerizationSet (p : P) : Set P := {q : P | ¬ q ≤ p}

/-- Explicit set-builder formula for `Order.nonGenerizationSet`. -/
theorem nonGenerizationSet_def (p : P) : nonGenerizationSet p = {q : P | ¬ q ≤ p} := rfl

/-- An element $q$ belongs to `Order.nonGenerizationSet p` if and only if $\neg(q \le p)$. -/
@[simp, grind =]
theorem mem_nonGenerizationSet_iff {p q : P} : q ∈ nonGenerizationSet p ↔ ¬ q ≤ p := Iff.rfl

end LE

section Preorder

variable {P : Type*} [Preorder P]

/-- In a preorder, no element belongs to its own non-generization set. -/
theorem self_notMem_nonGenerizationSet (p : P) : p ∉ nonGenerizationSet p :=
  not_not.mpr le_rfl

/-- In a preorder, `Order.nonGenerizationSet p` is the complement of `Set.Iic p`. -/
theorem nonGenerizationSet_eq_compl_Iic (p : P) : nonGenerizationSet p = (Set.Iic p)ᶜ := rfl

/-- In a preorder, the complement of `Order.nonGenerizationSet p` is `Set.Iic p`. -/
@[simp]
theorem compl_nonGenerizationSet (p : P) : (nonGenerizationSet p)ᶜ = Set.Iic p :=
  compl_compl (Set.Iic p)

/-- In a preorder, `Order.nonGenerizationSet p` is an upper set. -/
theorem isUpperSet_nonGenerizationSet (p : P) : IsUpperSet (nonGenerizationSet p) :=
  fun _ _ hqr hqp hsp ↦ hqp (hqr.trans hsp)

/-- Inclusion of poset non-generization sets reverses the order:
`Order.nonGenerizationSet q ⊆ Order.nonGenerizationSet p` holds if and only if $p \le q$. -/
@[simp]
theorem nonGenerizationSet_subset_iff {p q : P} :
    nonGenerizationSet q ⊆ nonGenerizationSet p ↔ p ≤ q := by
  rw [nonGenerizationSet_eq_compl_Iic, nonGenerizationSet_eq_compl_Iic, compl_subset_compl,
    Iic_subset_Iic]

/-- Two elements of a preorder have equal non-generization sets if and only if each is less than or
equal to the other. -/
theorem nonGenerizationSet_eq_iff_le_and_le {p q : P} :
    nonGenerizationSet p = nonGenerizationSet q ↔ p ≤ q ∧ q ≤ p := by
  rw [Subset.antisymm_iff, nonGenerizationSet_subset_iff, nonGenerizationSet_subset_iff, and_comm]

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- In a partial order, `Order.nonGenerizationSet` is injective. -/
@[simp]
theorem nonGenerizationSet_inj {p q : P} :
    nonGenerizationSet p = nonGenerizationSet q ↔ p = q := by
  rw [nonGenerizationSet_eq_iff_le_and_le, le_antisymm_iff]

end PartialOrder

end Order

namespace Set

/-- Benson–Iyengar–Krause one-point support isolation on a partial order: removing
`Order.nonGenerizationSet p` from the principal upper cone `Set.Ici p` isolates $\{p\}$. -/
@[simp]
theorem Ici_sdiff_nonGenerizationSet {P : Type*} [PartialOrder P] (p : P) :
    Set.Ici p \ Order.nonGenerizationSet p = {p} := by
  ext q
  simp only [mem_sdiff, mem_Ici, Order.mem_nonGenerizationSet_iff, not_not, mem_singleton_iff]
  exact ⟨fun ⟨hpq, hqp⟩ ↦ le_antisymm hqp hpq, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Removing the trace `Order.nonGenerizationSet p ∩ Set.Ici p` from `Set.Ici p` on a partial order
likewise isolates $\{p\}$. -/
theorem Ici_sdiff_nonGenerizationSet_inter {P : Type*} [PartialOrder P] (p : P) :
    Set.Ici p \ (Order.nonGenerizationSet p ∩ Set.Ici p) = {p} := by
  rw [inter_comm, sdiff_self_inter, Ici_sdiff_nonGenerizationSet]

/-- Set-theoretic characterization of singleton isolation: for any $p \in V$, the set difference
$V \setminus Z$ equals $\{p\}$ if and only if $V \not\subseteq Z$ and $V \subseteq Z \cup \{p\}$.
-/
theorem sdiff_eq_singleton_iff {α : Type*} {V Z : Set α} {p : α} (hp : p ∈ V) :
    V \ Z = {p} ↔ ¬ V ⊆ Z ∧ V ⊆ Z ∪ {p} := by
  constructor
  · intro h
    have hp_mem : p ∈ V \ Z := h.symm ▸ mem_singleton p
    refine ⟨fun hsub ↦ hp_mem.2 (hsub hp), fun q hqV ↦ ?_⟩
    by_cases hqZ : q ∈ Z
    · exact Or.inl hqZ
    · have hq_diff : q ∈ V \ Z := ⟨hqV, hqZ⟩
      rw [h] at hq_diff
      exact Or.inr hq_diff
  · rintro ⟨hnot, hsub⟩
    ext q
    simp only [mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨hqV, hqZ⟩
      rcases hsub hqV with hqZ' | hqp
      · exact False.elim (hqZ hqZ')
      · exact hqp
    · rintro rfl
      refine ⟨hp, fun hpZ ↦ hnot fun x hxV ↦ ?_⟩
      rcases hsub hxV with hxZ | rfl
      · exact hxZ
      · exact hpZ

end Set

/-! ### Covariant topological-specialization bridges -/

namespace TopologicalSpace

section SpecializationBridgesLE

variable {X : Type*} [TopologicalSpace X] [LE X]

/-- When the relation $\le$ on a topological space $X$ agrees covariantly with specialization
($\forall x\,y \in X,\; x \le y \iff x \leadsto y$), stability under specialization coincides with
`IsUpperSet`. -/
theorem stableUnderSpecialization_iff_isUpperSet_of_forall_specializes
    (hspec : ∀ x y : X, x ≤ y ↔ x ⤳ y) {W : Set X} :
    StableUnderSpecialization W ↔ IsUpperSet W :=
  ⟨fun hW x y hxy hx ↦ hW ((hspec x y).mp hxy) hx,
    fun hW x y hxy hx ↦ hW ((hspec x y).mpr hxy) hx⟩

/-- When $\le$ on $X$ agrees covariantly with specialization,
`PaperLib.TopologicalSpace.nonGenerizationLocus` coincides with `Order.nonGenerizationSet`. -/
theorem nonGenerizationLocus_eq_nonGenerizationSet_of_forall_specializes
    (hspec : ∀ x y : X, x ≤ y ↔ x ⤳ y) (x : X) :
    PaperLib.TopologicalSpace.nonGenerizationLocus x = Order.nonGenerizationSet x := by
  ext y
  rw [PaperLib.TopologicalSpace.mem_nonGenerizationLocus_iff_not_specializes,
    Order.mem_nonGenerizationSet_iff, hspec y x]

end SpecializationBridgesLE

section SpecializationBridgesPreorder

variable {X : Type*} [TopologicalSpace X] [Preorder X]

/-- When the preorder $\le$ on $X$ agrees covariantly with specialization,
`PaperLib.TopologicalSpace.specializationClosure` coincides with the underlying set of
`upperClosure`. -/
theorem specializationClosure_eq_upperClosure_of_forall_specializes
    (hspec : ∀ x y : X, x ≤ y ↔ x ⤳ y) (s : Set X) :
    PaperLib.TopologicalSpace.specializationClosure s = (upperClosure s : Set X) := by
  ext y
  simp only [PaperLib.TopologicalSpace.mem_specializationClosure_iff,
    SetLike.mem_coe, mem_upperClosure]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ (hspec x y).symm

/-- When the preorder $\le$ on $X$ agrees covariantly with specialization, the topological closure
of $\{x\}$ equals the principal upper cone `Set.Ici x`. -/
theorem closure_singleton_eq_Ici_of_forall_specializes
    (hspec : ∀ x y : X, x ≤ y ↔ x ⤳ y) (x : X) :
    closure ({x} : Set X) = Set.Ici x := by
  ext y
  rw [← specializes_iff_mem_closure, mem_Ici, hspec x y]

end SpecializationBridgesPreorder

/-! ### The complete frame of Thomason subsets -/

section ThomasonSubsetFrame

variable {X : Type*} [TopologicalSpace X]

/-- A subset $W \subseteq X$ is a Thomason subset if and only if it can be expressed as a union of
complements of quasi-compact open subsets of $X$. -/
theorem isThomasonSubset_iff_exists_isOpen_isCompact_biUnion_compl {W : Set X} :
    PaperLib.TopologicalSpace.IsThomasonSubset W ↔
      ∃ S : Set (Set X), (∀ u ∈ S, IsOpen u ∧ IsCompact u) ∧ W = ⋃ u ∈ S, uᶜ := by
  rw [PaperLib.TopologicalSpace.isThomasonSubset_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨compl '' S, ?_, ?_⟩
    · rintro _ ⟨V, hVS, rfl⟩
      exact ⟨(hS V hVS).1.isOpen_compl, (hS V hVS).2⟩
    · ext x
      simp
  · rintro ⟨S, hS, rfl⟩
    refine ⟨compl '' S, ?_, ?_⟩
    · rintro _ ⟨u, huS, rfl⟩
      exact ⟨(hS u huS).1.isClosed_compl, (compl_compl u).symm ▸ (hS u huS).2⟩
    · ext x
      simp

variable (X) in
/-- The bundled frame of Thomason subsets of a topological space $X$, ordered by inclusion. -/
def ThomasonSubset : Type _ := {W : Set X // PaperLib.TopologicalSpace.IsThomasonSubset W}

namespace ThomasonSubset

/-- `TopologicalSpace.ThomasonSubset X` embeds into `Set X` via its underlying subset. -/
instance instSetLike : SetLike (ThomasonSubset X) X where
  coe W := W.1
  coe_injective _ _ h := Subtype.ext h

/-- Thomason subsets of $X$ are partially ordered by subset inclusion. -/
instance instPartialOrder : PartialOrder (ThomasonSubset X) :=
  .ofSetLike (ThomasonSubset X)

/-- Construct an element of `TopologicalSpace.ThomasonSubset X` from $W \subseteq X$ and a proof of
`PaperLib.TopologicalSpace.IsThomasonSubset W`. -/
def mk (W : Set X) (hW : PaperLib.TopologicalSpace.IsThomasonSubset W) :
    ThomasonSubset X := ⟨W, hW⟩

/-- Coercing `ThomasonSubset.mk W hW` to `Set X` returns $W$. -/
@[simp]
theorem coe_mk (W : Set X) (hW : PaperLib.TopologicalSpace.IsThomasonSubset W) :
    ((mk W hW : ThomasonSubset X) : Set X) = W :=
  rfl

/-- Membership in `ThomasonSubset.mk W hW` coincides with membership in $W$. -/
@[simp]
theorem mem_mk {W : Set X} {hW : PaperLib.TopologicalSpace.IsThomasonSubset W} {x : X} :
    x ∈ mk W hW ↔ x ∈ W := Iff.rfl

/-- Two bundled Thomason subsets are equal if and only if they contain the same points. -/
@[ext]
theorem ext {W₁ W₂ : ThomasonSubset X} (h : ∀ x, x ∈ W₁ ↔ x ∈ W₂) : W₁ = W₂ := SetLike.ext h

/-- Every element of `TopologicalSpace.ThomasonSubset X` is a Thomason subset of $X$. -/
theorem isThomasonSubset (W : ThomasonSubset X) :
    PaperLib.TopologicalSpace.IsThomasonSubset (W : Set X) := W.2

/-- Re-bundling the underlying subset of a `ThomasonSubset` recovers the original element. -/
@[simp]
theorem mk_coe (W : ThomasonSubset X) : mk (W : Set X) W.isThomasonSubset = W := rfl

/-- Every bundled Thomason subset of $X$ is stable under specialization. -/
theorem stableUnderSpecialization (W : ThomasonSubset X) : StableUnderSpecialization (W : Set X) :=
  W.isThomasonSubset.stableUnderSpecialization

/-- Every bundled Thomason subset of $X$ is open in `constructibleTopology X`. -/
theorem isOpen_constructibleTopology (W : ThomasonSubset X) :
    IsOpen[constructibleTopology X] (W : Set X) :=
  W.isThomasonSubset.isOpen_constructibleTopology

/-- The complement of every bundled Thomason subset of $X$ is pro-constructible. -/
theorem isProConstructible_compl (W : ThomasonSubset X) :
    TauCeti.IsProConstructible (W : Set X)ᶜ :=
  W.isThomasonSubset.isProConstructible_compl

/-- `TopologicalSpace.ThomasonSubset X` forms a complete lattice in which arbitrary suprema and
finite infima are computed directly as set-theoretic unions and intersections, while arbitrary
infima are the unions of all Thomason subsets contained in every member of the family. -/
instance instCompleteLattice : CompleteLattice (ThomasonSubset X) where
  __ := instPartialOrder
  sup W₁ W₂ := mk (W₁ ∪ W₂) (W₁.isThomasonSubset.union W₂.isThomasonSubset)
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf W₁ W₂ := mk (W₁ ∩ W₂) (W₁.isThomasonSubset.inter W₂.isThomasonSubset)
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  top := mk Set.univ PaperLib.TopologicalSpace.isThomasonSubset_univ
  le_top _ := subset_univ _
  bot := mk ∅ PaperLib.TopologicalSpace.isThomasonSubset_empty
  bot_le _ := empty_subset _
  sSup S := mk (⋃ W ∈ S, (W : Set X))
    (PaperLib.TopologicalSpace.isThomasonSubset_biUnion fun W _ ↦ W.isThomasonSubset)
  isLUB_sSup _ :=
    ⟨fun _ hW ↦ subset_biUnion_of_mem (u := fun W : ThomasonSubset X ↦ (W : Set X)) hW,
      fun _ h ↦ iUnion₂_subset h⟩
  sInf S := mk (⋃₀ {V : Set X | PaperLib.TopologicalSpace.IsThomasonSubset V ∧ ∀ W ∈ S, V ⊆ W})
    (PaperLib.TopologicalSpace.isThomasonSubset_sUnion fun _ h ↦ h.1)
  isGLB_sInf _ :=
    ⟨fun W hW ↦ sUnion_subset fun _ hV ↦ hV.2 W hW,
      fun U hU ↦ subset_sUnion_of_mem ⟨U.isThomasonSubset, fun _ hW ↦ hU hW⟩⟩

/-- The underlying subset of `⊥ : ThomasonSubset X` is `∅`. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : ThomasonSubset X) : Set X) = ∅ := rfl

/-- No point belongs to `⊥ : ThomasonSubset X`. -/
@[simp]
theorem mem_bot {x : X} : x ∈ (⊥ : ThomasonSubset X) ↔ False := Iff.rfl

/-- The underlying subset of `⊤ : ThomasonSubset X` is `Set.univ`. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : ThomasonSubset X) : Set X) = Set.univ := rfl

/-- Every point of $X$ belongs to `⊤ : ThomasonSubset X`. -/
@[simp]
theorem mem_top (x : X) : x ∈ (⊤ : ThomasonSubset X) := trivial

/-- Coercing a binary join of Thomason subsets to `Set X` yields the union. -/
@[simp, norm_cast]
theorem coe_sup (W₁ W₂ : ThomasonSubset X) : (↑(W₁ ⊔ W₂) : Set X) = (W₁ : Set X) ∪ W₂ := rfl

/-- A point belongs to `W₁ ⊔ W₂` if and only if it belongs to `W₁` or `W₂`. -/
@[simp]
theorem mem_sup {W₁ W₂ : ThomasonSubset X} {x : X} : x ∈ W₁ ⊔ W₂ ↔ x ∈ W₁ ∨ x ∈ W₂ := Iff.rfl

/-- Coercing a binary meet of Thomason subsets to `Set X` yields the intersection. -/
@[simp, norm_cast]
theorem coe_inf (W₁ W₂ : ThomasonSubset X) : (↑(W₁ ⊓ W₂) : Set X) = (W₁ : Set X) ∩ W₂ := rfl

/-- A point belongs to `W₁ ⊓ W₂` if and only if it belongs to both `W₁` and `W₂`. -/
@[simp]
theorem mem_inf {W₁ W₂ : ThomasonSubset X} {x : X} : x ∈ W₁ ⊓ W₂ ↔ x ∈ W₁ ∧ x ∈ W₂ := Iff.rfl

/-- Coercing `sSup S` of a family of Thomason subsets to `Set X` yields the union of `S`. -/
@[simp, norm_cast]
theorem coe_sSup (S : Set (ThomasonSubset X)) : (↑(sSup S) : Set X) = ⋃ W ∈ S, (W : Set X) := rfl

/-- Coercing an indexed supremum `⨆ i, W i` of Thomason subsets to `Set X` yields the union. -/
@[simp, norm_cast]
theorem coe_iSup {ι : Sort*} (W : ι → ThomasonSubset X) :
    (↑(⨆ i, W i) : Set X) = ⋃ i, (W i : Set X) := by
  simp [iSup]

/-- Coercing a bounded indexed supremum of Thomason subsets to `Set X` yields the corresponding
bounded union. -/
theorem coe_biSup {ι : Sort*} {p : ι → Prop} (W : ∀ i, p i → ThomasonSubset X) :
    (↑(⨆ i, ⨆ hi, W i hi) : Set X) = ⋃ i, ⋃ hi, (W i hi : Set X) := by
  simp only [coe_iSup]

/-- A point belongs to `⨆ i, W i` if and only if it belongs to `W i` for some index `i`. -/
@[simp]
theorem mem_iSup {ι : Sort*} {W : ι → ThomasonSubset X} {x : X} :
    x ∈ ⨆ i, W i ↔ ∃ i, x ∈ W i := by
  rw [← SetLike.mem_coe, coe_iSup, mem_iUnion]
  rfl

/-- A point belongs to `sSup S` if and only if it belongs to some `W ∈ S`. -/
@[simp]
theorem mem_sSup {S : Set (ThomasonSubset X)} {x : X} : x ∈ sSup S ↔ ∃ W ∈ S, x ∈ W := by
  simp only [← SetLike.mem_coe, coe_sSup, mem_iUnion₂, exists_prop]

/-- Coercing a `Finset.sup` of Thomason subsets to `Set X` yields the corresponding finite union. -/
@[simp, norm_cast]
theorem coe_finsetSup {ι : Type*} (s : Finset ι) (W : ι → ThomasonSubset X) :
    (↑(s.sup W) : Set X) = ⋃ i ∈ s, (W i : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => rw [Finset.sup_insert, coe_sup, ih, Finset.set_biUnion_insert]

/-- Coercing a `Finset.inf` of Thomason subsets to `Set X` yields the corresponding finite
intersection. -/
@[simp, norm_cast]
theorem coe_finsetInf {ι : Type*} (s : Finset ι) (W : ι → ThomasonSubset X) :
    (↑(s.inf W) : Set X) = ⋂ i ∈ s, (W i : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => rw [Finset.inf_insert, coe_inf, ih, Finset.set_biInter_insert]

/-- Coercing a finite indexed infimum of Thomason subsets to `Set X` yields the intersection of the
underlying subsets. -/
theorem coe_iInf {ι : Type*} [Finite ι] (W : ι → ThomasonSubset X) :
    (↑(⨅ i, W i) : Set X) = ⋂ i, (W i : Set X) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => rw [← e.iInf_comp, ← e.surjective.iInter_comp, ih]
  | h_empty => rw [iInf_of_empty, coe_top, iInter_of_empty]
  | h_option ih => rw [iInf_option, iInter_option, coe_inf, ih]

/-- `TopologicalSpace.ThomasonSubset X` is inhabited by $\bot = \emptyset$. -/
instance instInhabited : Inhabited (ThomasonSubset X) := ⟨⊥⟩

/-- On an empty space, `TopologicalSpace.ThomasonSubset X` has a unique element. -/
instance instUnique [IsEmpty X] : Unique (ThomasonSubset X) where
  uniq W := ext fun x ↦ IsEmpty.elim ‹IsEmpty X› x

/-- On any nonempty topological space, `TopologicalSpace.ThomasonSubset X` is nontrivial, witnessed
by $\bot \ne \top$. -/
instance instNontrivial [Nonempty X] : Nontrivial (ThomasonSubset X) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ empty_ne_univ (congr_arg ((↑) : ThomasonSubset X → Set X) h)⟩

/-- `TopologicalSpace.ThomasonSubset X` is an `Order.Frame`: binary intersections distribute over
arbitrary unions of Thomason subsets. -/
instance instFrame : Order.Frame (ThomasonSubset X) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun W S ↦ by
        rw [← SetLike.coe_subset_coe]
        simp only [coe_inf, coe_sSup, coe_iSup, inter_iUnion₂]
        exact Subset.rfl }

variable (X) in
/-- The coercion from `TopologicalSpace.ThomasonSubset X` to `Set X`, bundled as a `FrameHom`. -/
def coeFrameHom : FrameHom (ThomasonSubset X) (Set X) where
  toFun W := W
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by simp

/-- Evaluating `ThomasonSubset.coeFrameHom X` at `W` returns the underlying subset `(W : Set X)`. -/
@[simp]
theorem coeFrameHom_apply (W : ThomasonSubset X) : coeFrameHom X W = (W : Set X) := rfl

/-! ### Contravariant spectral functoriality -/

section Functoriality

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Preimage along a `SpectralMap` $f : X \to Y$ induces a contravariant frame homomorphism
`ThomasonSubset Y → FrameHom → ThomasonSubset X`. -/
def comap (f : SpectralMap X Y) : FrameHom (ThomasonSubset Y) (ThomasonSubset X) where
  toFun W := mk (f ⁻¹' W) (W.isThomasonSubset.preimage_of_isSpectralMap (map_spectral f))
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := ext fun x ↦ by simp

/-- Coercing `ThomasonSubset.comap f W` to `Set X` yields the preimage `f ⁻¹' W`. -/
@[simp]
theorem coe_comap_apply (f : SpectralMap X Y) (W : ThomasonSubset Y) :
    (↑(comap f W) : Set X) = f ⁻¹' W := rfl

/-- Membership in `ThomasonSubset.comap f W` holds if and only if `f x ∈ W`. -/
@[simp]
theorem mem_comap_apply_iff {f : SpectralMap X Y} {W : ThomasonSubset Y} {x : X} :
    x ∈ comap f W ↔ f x ∈ W := Iff.rfl

/-- Pulling back Thomason subsets along `SpectralMap.id X` is the identity frame homomorphism. -/
@[simp]
theorem comap_id : comap (SpectralMap.id X) = FrameHom.id (ThomasonSubset X) :=
  FrameHom.ext fun _ ↦ ext fun _ ↦ Iff.rfl

/-- Contravariant composition law for `TopologicalSpace.ThomasonSubset.comap` along composable
spectral maps. -/
theorem comap_comp (g : SpectralMap Y Z) (f : SpectralMap X Y) :
    comap (g.comp f) = (comap f).comp (comap g) := rfl

/-- Iterated pullback `comap f (comap g W)` equals `comap (g.comp f) W`. -/
@[simp]
theorem comap_comap (g : SpectralMap Y Z) (f : SpectralMap X Y) (W : ThomasonSubset Z) :
    comap f (comap g W) = comap (g.comp f) W := rfl

/-- Pulling back Thomason subsets along a homeomorphism $e : X \simeq_t Y$ induces an order
isomorphism `ThomasonSubset Y ≃o ThomasonSubset X`. -/
def comapOrderIso (e : X ≃ₜ Y) : ThomasonSubset Y ≃o ThomasonSubset X where
  toFun W := mk (e ⁻¹' W)
    ((PaperLib.TopologicalSpace.Homeomorph.isThomasonSubset_preimage_iff e).mpr
      W.isThomasonSubset)
  invFun W := mk (e.symm ⁻¹' W)
    ((PaperLib.TopologicalSpace.Homeomorph.isThomasonSubset_preimage_iff e.symm).mpr
      W.isThomasonSubset)
  left_inv W := ext fun x ↦ by simp
  right_inv W := ext fun y ↦ by simp
  map_rel_iff' := e.surjective.preimage_subset_preimage_iff

/-- Coercing `comapOrderIso e W` to `Set X` yields `e ⁻¹' W`. -/
@[simp]
theorem coe_comapOrderIso_apply (e : X ≃ₜ Y) (W : ThomasonSubset Y) :
    (↑(comapOrderIso e W) : Set X) = e ⁻¹' W := rfl

/-- Coercing `(comapOrderIso e).symm W` to `Set Y` yields `e.symm ⁻¹' W`. -/
@[simp]
theorem coe_comapOrderIso_symm_apply (e : X ≃ₜ Y) (W : ThomasonSubset X) :
    (↑((comapOrderIso e).symm W) : Set Y) = e.symm ⁻¹' W := rfl

/-- Membership in `comapOrderIso e W` holds if and only if `e x ∈ W`. -/
@[simp]
theorem mem_comapOrderIso_apply_iff {e : X ≃ₜ Y} {W : ThomasonSubset Y} {x : X} :
    x ∈ comapOrderIso e W ↔ e x ∈ W := Iff.rfl

/-- Membership in `(comapOrderIso e).symm W` holds if and only if `e.symm y ∈ W`. -/
@[simp]
theorem mem_comapOrderIso_symm_apply_iff {e : X ≃ₜ Y} {W : ThomasonSubset X} {y : Y} :
    y ∈ (comapOrderIso e).symm W ↔ e.symm y ∈ W := Iff.rfl

/-- Pulling back along `Homeomorph.refl X` yields the identity order isomorphism on
`ThomasonSubset X`. -/
@[simp]
theorem comapOrderIso_refl :
    comapOrderIso (Homeomorph.refl X) = OrderIso.refl (ThomasonSubset X) := OrderIso.ext rfl

/-- Contravariant composition law for `TopologicalSpace.ThomasonSubset.comapOrderIso` along
homeomorphisms. -/
theorem comapOrderIso_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    comapOrderIso (e₁.trans e₂) = (comapOrderIso e₂).trans (comapOrderIso e₁) := OrderIso.ext rfl

end Functoriality

/-! ### Pro-constructible complement duality and Noetherian order isomorphisms -/

section SpectralDuality

variable [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]

/-- On a compact, quasi-sober, quasi-separated prespectral space (in particular on any spectral
space), taking set-theoretic complements yields an order isomorphism between
`TopologicalSpace.ThomasonSubset X` and the order dual of generalization-stable pro-constructible
subsets of $X$. -/
def complProConstructibleOrderIso :
    ThomasonSubset X ≃o {Z : Set X // TauCeti.IsProConstructible Z ∧ StableUnderGeneralization Z}ᵒᵈ
    where
  toFun W := OrderDual.toDual
    ⟨(W : Set X)ᶜ, W.isProConstructible_compl, W.isThomasonSubset.stableUnderGeneralization_compl⟩
  invFun Z := open PaperLib.TopologicalSpace in mk ((OrderDual.ofDual Z).1)ᶜ
    (isThomasonSubset_iff_isProConstructible_compl_and_stableUnderGeneralization_compl.mpr
      (by simpa only [compl_compl] using (OrderDual.ofDual Z).2))
  left_inv W := Subtype.ext (compl_compl (W : Set X))
  right_inv Z := Subtype.ext (compl_compl (OrderDual.ofDual Z).1)
  map_rel_iff' := compl_subset_compl

/-- The underlying subset of `complProConstructibleOrderIso W` is `(W : Set X)ᶜ`. -/
@[simp]
theorem coe_ofDual_complProConstructibleOrderIso_apply (W : ThomasonSubset X) :
    ((OrderDual.ofDual (complProConstructibleOrderIso W)).1 : Set X) = (W : Set X)ᶜ := rfl

/-- The underlying subset of `complProConstructibleOrderIso.symm Z` is the complement of `Z`. -/
@[simp]
theorem coe_complProConstructibleOrderIso_symm_apply
    (Z : {Z : Set X // TauCeti.IsProConstructible Z ∧ StableUnderGeneralization Z}ᵒᵈ) :
    (↑(complProConstructibleOrderIso.symm Z) : Set X) = ((OrderDual.ofDual Z).1)ᶜ := rfl

end SpectralDuality

section NoetherianOrderIso

variable [NoetherianSpace X]

/-- On a Noetherian topological space $X$, the identity on underlying sets is an order isomorphism
between `TopologicalSpace.ThomasonSubset X` and the poset of subsets stable under specialization. -/
def orderIsoStableUnderSpecialization :
    ThomasonSubset X ≃o {W : Set X // StableUnderSpecialization W} where
  toFun W := ⟨(W : Set X), W.stableUnderSpecialization⟩
  invFun W := mk W.1
    (PaperLib.TopologicalSpace.isThomasonSubset_iff_stableUnderSpecialization.mpr W.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Coercing `orderIsoStableUnderSpecialization W` to `Set X` yields `W`. -/
@[simp]
theorem coe_orderIsoStableUnderSpecialization_apply (W : ThomasonSubset X) :
    ((orderIsoStableUnderSpecialization W).1 : Set X) = W := rfl

/-- Coercing `orderIsoStableUnderSpecialization.symm W` to `Set X` yields `W.1`. -/
@[simp]
theorem coe_orderIsoStableUnderSpecialization_symm_apply
    (W : {W : Set X // StableUnderSpecialization W}) :
    (↑(orderIsoStableUnderSpecialization.symm W) : Set X) = W.1 := rfl

/-- On a Noetherian topological space $X$ equipped with a relation $\le$ that agrees covariantly
with specialization ($\forall x\,y \in X,\; x \le y \iff x \leadsto y$), the identity on underlying
sets is an order isomorphism between `TopologicalSpace.ThomasonSubset X` (ordered by inclusion) and
`(UpperSet X)ᵒᵈ` (since `UpperSet X` is ordered by reverse inclusion). -/
def orderIsoUpperSetDual [LE X] (hspec : ∀ x y : X, x ≤ y ↔ x ⤳ y) :
    ThomasonSubset X ≃o (UpperSet X)ᵒᵈ where
  toFun W := OrderDual.toDual ⟨(W : Set X),
    (stableUnderSpecialization_iff_isUpperSet_of_forall_specializes hspec).mp
      W.stableUnderSpecialization⟩
  invFun U := mk ((OrderDual.ofDual U : UpperSet X) : Set X)
    (PaperLib.TopologicalSpace.isThomasonSubset_iff_stableUnderSpecialization.mpr
      ((stableUnderSpecialization_iff_isUpperSet_of_forall_specializes hspec).mpr
        (OrderDual.ofDual U).upper))
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Coercing `orderIsoUpperSetDual hspec W` to `Set X` yields `W`. -/
@[simp]
theorem coe_ofDual_orderIsoUpperSetDual_apply [LE X] (hspec : ∀ x y : X, x ≤ y ↔ x ⤳ y)
    (W : ThomasonSubset X) :
    ((OrderDual.ofDual (orderIsoUpperSetDual hspec W) : UpperSet X) : Set X) = W := rfl

/-- Coercing `(orderIsoUpperSetDual hspec).symm U` to `Set X` yields the underlying set of `U`. -/
@[simp]
theorem coe_orderIsoUpperSetDual_symm_apply [LE X] (hspec : ∀ x y : X, x ≤ y ↔ x ⤳ y)
    (U : (UpperSet X)ᵒᵈ) :
    (↑((orderIsoUpperSetDual hspec).symm U) : Set X) =
      ((OrderDual.ofDual U : UpperSet X) : Set X) := rfl

end NoetherianOrderIso

end ThomasonSubset

end ThomasonSubsetFrame

end TopologicalSpace

/-! ### Specialization, one-point isolation, and Thomason subsets on `PrimeSpectrum` -/

namespace PrimeSpectrum

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- On `PrimeSpectrum R`, topological stability under specialization coincides with `IsUpperSet`
for the ideal-inclusion order. -/
@[simp, grind =]
theorem stableUnderSpecialization_iff_isUpperSet {W : Set (PrimeSpectrum R)} :
    StableUnderSpecialization W ↔ IsUpperSet W :=
  TopologicalSpace.stableUnderSpecialization_iff_isUpperSet_of_forall_specializes le_iff_specializes

/-- A subset $W \subseteq \mathrm{Spec}(R)$ is stable under specialization if and only if for every
prime $\mathfrak{p} \in W$, `PrimeSpectrum.zeroLocus` of $\mathfrak{p}$ is contained in $W$. -/
theorem stableUnderSpecialization_iff_zeroLocus_subset {W : Set (PrimeSpectrum R)} :
    StableUnderSpecialization W ↔ ∀ p ∈ W, zeroLocus (p.asIdeal : Set R) ⊆ W := by
  rw [PaperLib.TopologicalSpace.stableUnderSpecialization_iff_closure_singleton_subset]
  simp only [closure_singleton]

/-- A subset $W \subseteq \mathrm{Spec}(R)$ is an upper set if and only if for every prime
$\mathfrak{p} \in W$, `PrimeSpectrum.zeroLocus` of $\mathfrak{p}$ is contained in $W$. -/
theorem isUpperSet_iff_zeroLocus_subset {W : Set (PrimeSpectrum R)} :
    IsUpperSet W ↔ ∀ p ∈ W, zeroLocus (p.asIdeal : Set R) ⊆ W := by
  rw [← stableUnderSpecialization_iff_isUpperSet, stableUnderSpecialization_iff_zeroLocus_subset]

/-- On `PrimeSpectrum R`, `PaperLib.TopologicalSpace.specializationClosure` coincides with the
underlying set of `upperClosure`. -/
theorem specializationClosure_eq_upperClosure (s : Set (PrimeSpectrum R)) :
    PaperLib.TopologicalSpace.specializationClosure s =
      (upperClosure s : Set (PrimeSpectrum R)) :=
  TopologicalSpace.specializationClosure_eq_upperClosure_of_forall_specializes le_iff_specializes s

/-- On `PrimeSpectrum R`, the Zariski closure of $\{\mathfrak{p}\}$ equals `Set.Ici p`. -/
theorem closure_singleton_eq_Ici (p : PrimeSpectrum R) :
    closure ({p} : Set (PrimeSpectrum R)) = Set.Ici p :=
  TopologicalSpace.closure_singleton_eq_Ici_of_forall_specializes le_iff_specializes p

/-- On `PrimeSpectrum R`, the Zariski zero locus of $\mathfrak{p}$ equals `Set.Ici p`. -/
theorem zeroLocus_asIdeal_eq_Ici (p : PrimeSpectrum R) :
    zeroLocus (p.asIdeal : Set R) = Set.Ici p := by
  rw [← closure_singleton, closure_singleton_eq_Ici]

/-- On `PrimeSpectrum R`, the topological non-generization locus coincides with
`Order.nonGenerizationSet`. -/
theorem nonGenerizationLocus_eq_nonGenerizationSet (p : PrimeSpectrum R) :
    PaperLib.TopologicalSpace.nonGenerizationLocus p = Order.nonGenerizationSet p :=
  TopologicalSpace.nonGenerizationLocus_eq_nonGenerizationSet_of_forall_specializes
    le_iff_specializes p

/-- One-point Zariski isolation on `PrimeSpectrum R`: removing
`PaperLib.TopologicalSpace.nonGenerizationLocus p` from `PrimeSpectrum.zeroLocus p.asIdeal` isolates
$\{p\}$. -/
@[simp]
theorem zeroLocus_sdiff_nonGenerizationLocus (p : PrimeSpectrum R) :
    zeroLocus (p.asIdeal : Set R) \ PaperLib.TopologicalSpace.nonGenerizationLocus p = {p} := by
  rw [← closure_singleton,
    PaperLib.TopologicalSpace.closure_singleton_sdiff_nonGenerizationLocus]

end CommSemiring

section IsNoetherianRing

variable {R : Type*} [CommSemiring R] [IsNoetherianRing R]

/-- Over a Noetherian commutative semiring $R$, every Zariski-closed subset $V(I)$ decomposes as a
finite union of irreducible prime cones $V(\mathfrak{p})$ indexed by a `Finset` of minimal primes of
$I$. -/
theorem exists_finset_minimalPrimes_zeroLocus_eq_biUnion (I : Ideal R) :
    ∃ s : Finset (PrimeSpectrum R),
      (∀ p ∈ s, p.asIdeal ∈ I.minimalPrimes) ∧
        zeroLocus (I : Set R) = ⋃ p ∈ s, zeroLocus (p.asIdeal : Set R) := by
  have hfin : {p : PrimeSpectrum R | p.asIdeal ∈ I.minimalPrimes}.Finite := by
    have hinj : Function.Injective (asIdeal (R := R)) := @PrimeSpectrum.ext _ _
    refine Set.Finite.of_finite_image (f := asIdeal) ?_ hinj.injOn
    exact (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).subset (image_preimage_subset _ _)
  refine ⟨hfin.toFinset, fun p hp ↦ hfin.mem_toFinset.mp hp, ?_⟩
  ext q
  simp only [mem_zeroLocus, SetLike.coe_subset_coe, mem_iUnion, Set.Finite.mem_toFinset,
    mem_ofPred_eq]
  refine ⟨fun hIq ↦ ?_, fun ⟨p, hp, hpq⟩ ↦ hp.1.2.trans hpq⟩
  obtain ⟨P, hPmin, hPq⟩ := Ideal.exists_minimalPrimes_le hIq
  exact ⟨⟨P, hPmin.isPrime⟩, hPmin, hPq⟩

/-- On `PrimeSpectrum R` over a Noetherian commutative semiring $R$, a subset is a Thomason subset
if and only if it is an upper set under ideal inclusion. -/
@[simp, grind =]
theorem isThomasonSubset_iff_isUpperSet {W : Set (PrimeSpectrum R)} :
    PaperLib.TopologicalSpace.IsThomasonSubset W ↔ IsUpperSet W :=
  PaperLib.TopologicalSpace.isThomasonSubset_iff_stableUnderSpecialization.trans
    stableUnderSpecialization_iff_isUpperSet

variable (R) in
/-- Over a Noetherian commutative semiring $R$, `TopologicalSpace.ThomasonSubset (PrimeSpectrum R)`
is canonically order-isomorphic to `(UpperSet (PrimeSpectrum R))ᵒᵈ` via the identity on underlying
sets. -/
def thomasonSubsetOrderIsoUpperSetDual :
    TopologicalSpace.ThomasonSubset (PrimeSpectrum R) ≃o (UpperSet (PrimeSpectrum R))ᵒᵈ where
  toFun W := OrderDual.toDual ⟨(W : Set (PrimeSpectrum R)),
    stableUnderSpecialization_iff_isUpperSet.mp W.stableUnderSpecialization⟩
  invFun U := TopologicalSpace.ThomasonSubset.mk
    ((OrderDual.ofDual U : UpperSet (PrimeSpectrum R)) : Set (PrimeSpectrum R))
    (isThomasonSubset_iff_isUpperSet.mpr (OrderDual.ofDual U).upper)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Coercing `thomasonSubsetOrderIsoUpperSetDual R W` to `Set (PrimeSpectrum R)` yields `W`. -/
@[simp]
theorem coe_ofDual_thomasonSubsetOrderIsoUpperSetDual_apply
    (W : TopologicalSpace.ThomasonSubset (PrimeSpectrum R)) :
    ((OrderDual.ofDual (thomasonSubsetOrderIsoUpperSetDual R W) : UpperSet (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)) = W := rfl

/-- Coercing `(thomasonSubsetOrderIsoUpperSetDual R).symm U` to `Set (PrimeSpectrum R)` yields
the underlying set of `U`. -/
@[simp]
theorem coe_thomasonSubsetOrderIsoUpperSetDual_symm_apply
    (U : (UpperSet (PrimeSpectrum R))ᵒᵈ) :
    (↑((thomasonSubsetOrderIsoUpperSetDual R).symm U) : Set (PrimeSpectrum R)) =
      ((OrderDual.ofDual U : UpperSet (PrimeSpectrum R)) : Set (PrimeSpectrum R)) := rfl

end IsNoetherianRing

end PrimeSpectrum

/-! ### Concrete non-vacuity and separation witnesses -/

namespace Order

/-- On the two-element chain `Fin 2`, the non-generization set of $0$ is $\{1\}$. -/
theorem nonGenerizationSet_zero_fin_two : nonGenerizationSet (0 : Fin 2) = {1} := by
  ext x
  simp only [mem_nonGenerizationSet_iff, mem_singleton_iff]
  fin_cases x <;> decide

/-- On the two-element chain `Fin 2`, the non-generization set of $1$ is empty. -/
theorem nonGenerizationSet_one_fin_two : nonGenerizationSet (1 : Fin 2) = ∅ := by
  ext x
  simp only [mem_nonGenerizationSet_iff, mem_empty_iff_false]
  fin_cases x <;> decide

/-- Positive witness on `Fin 2`: $\{1\} = Z(0)$ is an upper set. -/
theorem isUpperSet_singleton_one_fin_two : IsUpperSet ({1} : Set (Fin 2)) :=
  nonGenerizationSet_zero_fin_two ▸ isUpperSet_nonGenerizationSet (0 : Fin 2)

/-- Negative witness on `Fin 2`: $\{0\}$ is not an upper set since $0 \le 1$. -/
theorem not_isUpperSet_singleton_zero_fin_two : ¬ IsUpperSet ({0} : Set (Fin 2)) := by
  intro h
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h (by decide : (0 : Fin 2) ≤ 1) (mem_singleton 0)
  exact absurd (mem_singleton_iff.mp h1) (by decide)

/-- Non-vacuity witness for `Order.nonGenerizationSet`: there exists a nontrivial partial order and
an element whose non-generization set is nonempty and proper. -/
theorem exists_nontrivial_nonGenerizationSet_nonempty_ne_univ :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Nontrivial P) (p : P),
      (nonGenerizationSet p).Nonempty ∧ nonGenerizationSet p ≠ Set.univ := by
  refine ⟨Fin 2, inferInstance, inferInstance, 0, ?_, ?_⟩
  · rw [nonGenerizationSet_zero_fin_two]
    exact singleton_nonempty 1
  · intro h
    exact self_notMem_nonGenerizationSet (0 : Fin 2) (h ▸ mem_univ 0)

end Order

namespace PrimeSpectrum

/-- The Zariski-closed locus $V(2)$ in $\mathrm{Spec}(\mathbb{Z})$ is nonempty. -/
theorem zeroLocus_singleton_two_int_nonempty :
    (zeroLocus ({(2 : ℤ)} : Set ℤ)).Nonempty := by
  have hne : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
    intro htop
    rcases Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _) with ⟨c, hc⟩
    omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hne
  refine ⟨⟨m, hm_max.isPrime⟩, ?_⟩
  rw [mem_zeroLocus, singleton_subset_iff]
  exact hm_le (Ideal.mem_span_singleton_self (2 : ℤ))

/-- The generic prime $\langle 0 \rangle$ of $\mathrm{Spec}(\mathbb{Z})$ does not belong to $V(2)$.
-/
theorem bot_notMem_zeroLocus_singleton_two_int :
    (⟨⊥, inferInstance⟩ : PrimeSpectrum ℤ) ∉ zeroLocus ({(2 : ℤ)} : Set ℤ) := by
  rw [mem_zeroLocus, singleton_subset_iff]
  exact fun h ↦ absurd (Ideal.mem_bot.mp h) (by decide)

/-- The Zariski-closed locus $V(2)$ in $\mathrm{Spec}(\mathbb{Z})$ is a proper subset. -/
theorem zeroLocus_singleton_two_int_ne_univ :
    zeroLocus ({(2 : ℤ)} : Set ℤ) ≠ Set.univ :=
  fun h ↦ bot_notMem_zeroLocus_singleton_two_int (h ▸ mem_univ _)

/-- The prime spectrum $\mathrm{Spec}(\mathbb{Z})$ is nontrivial, as witnessed by $V(2)$ and the
generic point $\langle 0 \rangle$. -/
instance instNontrivialInt : Nontrivial (PrimeSpectrum ℤ) := by
  obtain ⟨p, hp⟩ := zeroLocus_singleton_two_int_nonempty
  exact ⟨⟨p, ⟨⊥, inferInstance⟩, fun h ↦ bot_notMem_zeroLocus_singleton_two_int (h ▸ hp)⟩⟩

/-- On $\mathrm{Spec}(\mathbb{Z})$, the closed locus $V(2)$ is an upper set. -/
theorem isUpperSet_zeroLocus_singleton_two_int :
    IsUpperSet (zeroLocus ({(2 : ℤ)} : Set ℤ)) :=
  stableUnderSpecialization_iff_isUpperSet.mp
    (isClosed_zeroLocus ({(2 : ℤ)} : Set ℤ)).stableUnderSpecialization

/-- On $\mathrm{Spec}(\mathbb{Z})$, the closed locus $V(2)$ is a Thomason subset. -/
theorem isThomasonSubset_zeroLocus_singleton_two_int :
    PaperLib.TopologicalSpace.IsThomasonSubset (zeroLocus ({(2 : ℤ)} : Set ℤ)) :=
  isThomasonSubset_iff_isUpperSet.mpr isUpperSet_zeroLocus_singleton_two_int

/-- On $\mathrm{Spec}(\mathbb{Z})$, the generic singleton $\{\langle 0 \rangle\}$ is proper. -/
theorem singleton_bot_int_ne_univ :
    ({⟨⊥, inferInstance⟩} : Set (PrimeSpectrum ℤ)) ≠ Set.univ := by
  intro h
  obtain ⟨p, hp⟩ := zeroLocus_singleton_two_int_nonempty
  exact bot_notMem_zeroLocus_singleton_two_int (mem_singleton_iff.mp (h ▸ mem_univ p) ▸ hp)

/-- On $\mathrm{Spec}(\mathbb{Z})$, the generic singleton $\{\langle 0 \rangle\}$ is not an upper
set because $\langle 0 \rangle$ specializes to primes in $V(2)$. -/
theorem not_isUpperSet_singleton_bot_int :
    ¬ IsUpperSet ({⟨⊥, inferInstance⟩} : Set (PrimeSpectrum ℤ)) := by
  intro h
  obtain ⟨p, hp⟩ := zeroLocus_singleton_two_int_nonempty
  have hp_mem : p ∈ ({⟨⊥, inferInstance⟩} : Set (PrimeSpectrum ℤ)) :=
    h (bot_le : (⟨⊥, inferInstance⟩ : PrimeSpectrum ℤ) ≤ p) (mem_singleton _)
  exact bot_notMem_zeroLocus_singleton_two_int (mem_singleton_iff.mp hp_mem ▸ hp)

/-- On $\mathrm{Spec}(\mathbb{Z})$, $\{\langle 0 \rangle\}$ is not a Thomason subset. -/
theorem not_isThomasonSubset_singleton_bot_int :
    ¬ PaperLib.TopologicalSpace.IsThomasonSubset
      ({⟨⊥, inferInstance⟩} : Set (PrimeSpectrum ℤ)) :=
  mt isThomasonSubset_iff_isUpperSet.mp not_isUpperSet_singleton_bot_int

/-- The Zariski topology on $\mathrm{Spec}(\mathbb{Z})$ is not discrete. -/
theorem not_discreteTopology_int : ¬ DiscreteTopology (PrimeSpectrum ℤ) :=
  fun _ ↦ not_isUpperSet_singleton_bot_int <|
    stableUnderSpecialization_iff_isUpperSet.mp
      (isClosed_discrete ({⟨⊥, inferInstance⟩} : Set (PrimeSpectrum ℤ))).stableUnderSpecialization

/-- The frame `TopologicalSpace.ThomasonSubset (PrimeSpectrum ℤ)` is nontrivial. -/
theorem nontrivial_thomasonSubset_int :
    Nontrivial (TopologicalSpace.ThomasonSubset (PrimeSpectrum ℤ)) :=
  inferInstance

/-- Positive non-vacuity witness on a nontrivial, non-discrete spectral poset:
$\mathrm{Spec}(\mathbb{Z})$ carries a nonempty proper subset $V(2)$ that is both a Thomason subset
and an upper set. -/
theorem exists_nontrivial_not_discreteTopology_isThomasonSubset :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : SpectralSpace X) (_ : PartialOrder X)
      (_ : Nontrivial X),
      ¬ DiscreteTopology X ∧ (∀ x y : X, x ≤ y ↔ x ⤳ y) ∧
        ∃ W : Set X, W.Nonempty ∧ W ≠ Set.univ ∧
          PaperLib.TopologicalSpace.IsThomasonSubset W ∧ IsUpperSet W :=
  ⟨PrimeSpectrum ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_discreteTopology_int, le_iff_specializes, zeroLocus ({(2 : ℤ)} : Set ℤ),
    zeroLocus_singleton_two_int_nonempty, zeroLocus_singleton_two_int_ne_univ,
    isThomasonSubset_zeroLocus_singleton_two_int, isUpperSet_zeroLocus_singleton_two_int⟩

/-- Negative non-tautology witness on a nontrivial, non-discrete spectral poset:
$\mathrm{Spec}(\mathbb{Z})$ carries a nonempty proper subset $\{\langle 0 \rangle\}$ that is neither
a Thomason subset nor an upper set. -/
theorem exists_nontrivial_not_discreteTopology_not_isThomasonSubset :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : SpectralSpace X) (_ : PartialOrder X)
      (_ : Nontrivial X),
      ¬ DiscreteTopology X ∧ (∀ x y : X, x ≤ y ↔ x ⤳ y) ∧
        ∃ W : Set X, W.Nonempty ∧ W ≠ Set.univ ∧
          ¬ PaperLib.TopologicalSpace.IsThomasonSubset W ∧ ¬ IsUpperSet W :=
  ⟨PrimeSpectrum ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_discreteTopology_int, le_iff_specializes, {⟨⊥, inferInstance⟩},
    singleton_nonempty _, singleton_bot_int_ne_univ,
    not_isThomasonSubset_singleton_bot_int, not_isUpperSet_singleton_bot_int⟩

end PrimeSpectrum

end
