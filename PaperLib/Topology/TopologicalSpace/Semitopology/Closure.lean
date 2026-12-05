module

public import PaperLib.Topology.TopologicalSpace.Semitopology.Basic

import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.TFAE

/-!
# Closures, Closed Neighborhoods, Intertwinedness, and Regular Partitions in Semitopologies

This module develops the closed-set and closure theory of **semitopologies**
(`PaperLib.Semitopology`): the neighborhood-intersection closure operator, closed and clopen
sets, complement duality between `PaperLib.Semitopology.interior` and
`PaperLib.Semitopology.closure`, closed neighborhoods and minimal closed neighborhoods,
irreducible closed sets, density, regular open and regular closed sets, frontiers, closure
characterizations of continuity, transitive sets, topens, maximal topens, and intertwined sets,
weak-regularity and regularity characterizations via closed neighborhoods, clopen singletons in
Hausdorff spaces, clopen community partitions of regular semitopological spaces, and finite
witnesses illustrating failure of finite-union closedness and overlapping community frontiers.

## Main definitions

- `PaperLib.Semitopology.closure`, `PaperLib.Semitopology.IsClosed`,
  `PaperLib.Semitopology.closeds`, `PaperLib.Semitopology.IsClopen`, `PaperLib.Semitopology.Dense`,
  `PaperLib.Semitopology.IsRegularOpen`, `PaperLib.Semitopology.IsRegularClosed`,
  `PaperLib.Semitopology.frontier`.
- `PaperLib.Semitopology.IsClosedNbhdOf`, `PaperLib.Semitopology.IsClosedNbhd`,
  `PaperLib.Semitopology.IsMinimalClosedNbhd`, `PaperLib.Semitopology.IsIrreducibleClosed`.

## Main results

- `PaperLib.Semitopology.isClosed_iff_isOpen_compl`,
  `PaperLib.Semitopology.isOpen_iff_isClosed_compl`, `PaperLib.Semitopology.isClosed_sInter`,
  `PaperLib.Semitopology.closure_eq_sInter_isClosed`, `PaperLib.Semitopology.interior_compl`,
  `PaperLib.Semitopology.closure_compl`, `PaperLib.Semitopology.continuous_tfae`,
  `PaperLib.Semitopology.isRegularOpen_interior_closure`,
  `PaperLib.Semitopology.isRegularClosed_closure_interior`.
- `PaperLib.Semitopology.intertwined_iff_forall_mem_closure`,
  `PaperLib.Semitopology.intertwinedSet_eq_sInter_closure_opens`,
  `PaperLib.Semitopology.intertwinedSet_eq_sInter_isClosedNbhdOf`,
  `PaperLib.Semitopology.isClosed_intertwinedSet`,
  `PaperLib.Semitopology.isWeaklyRegularPoint_tfae`,
  `PaperLib.Semitopology.IsWeaklyRegularPoint.closure_community_eq_intertwinedSet`,
  `PaperLib.Semitopology.isRegularPoint_iff_weaklyRegular_and_forall_intertwinedSet_eq`,
  `PaperLib.Semitopology.IsRegularPoint.isMinimalClosedNbhd_intertwinedSet`,
  `PaperLib.Semitopology.isRegularPoint_of_isMinimalClosedNbhd_intertwinedSet_of_quasiregular`,
  `PaperLib.Semitopology.IsRegularPoint.isClopen_singleton_of_t2`.
- `PaperLib.Semitopology.IsTopen.closure_eq_intertwinedSet`,
  `PaperLib.Semitopology.IsTopen.isMaximalTopen_interior_closure`,
  `PaperLib.Semitopology.t1Space_iff_forall_isClosed_singleton`,
  `PaperLib.Semitopology.t0Space_iff_injective_closure_singleton`,
  `PaperLib.Semitopology.IsRegularPoint.not_isRegularPoint_of_mem_frontier_community`,
  `PaperLib.Semitopology.IsRegularSpace.equivalence_intertwined`.

## References

- M. J. Gabbay, *Semitopology: distributed collaborative action via topology, algebra, and logic*,
  2024, arXiv:2402.03253.
- M. J. Gabbay, *Semiframes: the algebra of semitopologies and actionable coalitions*,
  Math. Structures Comput. Sci. (2026), DOI `10.1017/s096012952510042x`.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966, MR0205210.
-/

public section

namespace PaperLib

namespace Semitopology

/-! ### Closure, closed sets, clopen sets, density, regular sets, and closed neighborhoods -/

section Defs

variable {α : Type*} [Semitopology α]

/-- The **closure** of a subset `s` in a semitopology is the set of points every open neighborhood
of which meets `s`. -/
def closure (s : Set α) : Set α := {q | ∀ O, IsOpen O → q ∈ O → (s ∩ O).Nonempty}

theorem closure_def (s : Set α) :
    closure s = {q | ∀ O, IsOpen O → q ∈ O → (s ∩ O).Nonempty} := by rfl

/-- Membership characterization for `Semitopology.closure`. -/
theorem mem_closure_iff {s : Set α} {q : α} :
    q ∈ closure s ↔ ∀ O, IsOpen O → q ∈ O → (s ∩ O).Nonempty := Iff.rfl

/-- A subset `s` of a semitopological space is **closed** if it equals its closure. -/
def IsClosed (s : Set α) : Prop := closure s = s

theorem isClosed_def (s : Set α) : IsClosed s = (closure s = s) := by rfl

theorem isClosed_iff_closure_eq {s : Set α} : IsClosed s ↔ closure s = s := Iff.rfl

variable (α) in
/-- The collection of all closed subsets of `α`. -/
def closeds : Set (Set α) := {c | IsClosed c}

variable (α) in
theorem closeds_def : closeds α = {c | IsClosed c} := by rfl

@[simp, grind =] theorem mem_closeds_iff {c : Set α} : c ∈ closeds α ↔ IsClosed c := Iff.rfl

/-- A subset `s` of a semitopological space is **clopen** if it is both closed and open. -/
def IsClopen (s : Set α) : Prop := IsClosed s ∧ IsOpen s

theorem isClopen_def (s : Set α) : IsClopen s = (IsClosed s ∧ IsOpen s) := by rfl

theorem isClopen_iff {s : Set α} : IsClopen s ↔ IsClosed s ∧ IsOpen s := Iff.rfl

/-- Every clopen subset is closed. -/
theorem IsClopen.isClosed {s : Set α} (hs : IsClopen s) : IsClosed s := hs.1

/-- Every clopen subset is open. -/
theorem IsClopen.isOpen {s : Set α} (hs : IsClopen s) : IsOpen s := hs.2

/-- A subset `c` is a **closed neighborhood of `p`** if `c` is closed and `p ∈ interior c`. -/
def IsClosedNbhdOf (c : Set α) (p : α) : Prop := IsClosed c ∧ p ∈ interior c

theorem isClosedNbhdOf_def (c : Set α) (p : α) :
    IsClosedNbhdOf c p = (IsClosed c ∧ p ∈ interior c) := by rfl

theorem isClosedNbhdOf_iff {c : Set α} {p : α} :
    IsClosedNbhdOf c p ↔ IsClosed c ∧ p ∈ interior c := Iff.rfl

/-- A subset `c` is a **closed neighborhood** if `c` is closed and has nonempty interior. -/
def IsClosedNbhd (c : Set α) : Prop := IsClosed c ∧ (interior c).Nonempty

theorem isClosedNbhd_def (c : Set α) :
    IsClosedNbhd c = (IsClosed c ∧ (interior c).Nonempty) := by rfl

theorem isClosedNbhd_iff {c : Set α} :
    IsClosedNbhd c ↔ IsClosed c ∧ (interior c).Nonempty := Iff.rfl

/-- Every closed neighborhood of a point `p` is a closed neighborhood. -/
theorem IsClosedNbhdOf.isClosedNbhd {c : Set α} {p : α} (hc : IsClosedNbhdOf c p) :
    IsClosedNbhd c := ⟨hc.1, ⟨p, hc.2⟩⟩

/-- Every closed neighborhood of `p` contains `p`. -/
theorem IsClosedNbhdOf.mem {c : Set α} {p : α} (hc : IsClosedNbhdOf c p) : p ∈ c :=
  interior_subset hc.2

/-- A subset `c` is a **minimal closed neighborhood** if it is minimal with respect to inclusion
among all closed neighborhoods. -/
def IsMinimalClosedNbhd (c : Set α) : Prop :=
  IsClosedNbhd c ∧ ∀ c', IsClosedNbhd c' → c' ⊆ c → c' = c

theorem isMinimalClosedNbhd_def (c : Set α) :
    IsMinimalClosedNbhd c = (IsClosedNbhd c ∧ ∀ c', IsClosedNbhd c' → c' ⊆ c → c' = c) := by rfl

theorem isMinimalClosedNbhd_iff {c : Set α} :
    IsMinimalClosedNbhd c ↔ IsClosedNbhd c ∧ ∀ c', IsClosedNbhd c' → c' ⊆ c → c' = c := Iff.rfl

/-- A closed subset `c` is **irreducible** if it is not the union of two proper closed subsets. -/
def IsIrreducibleClosed (c : Set α) : Prop :=
  IsClosed c ∧ ∀ c₁ c₂, IsClosed c₁ → IsClosed c₂ → c₁ ⊂ c → c₂ ⊂ c → c₁ ∪ c₂ ≠ c

theorem isIrreducibleClosed_def (c : Set α) :
    IsIrreducibleClosed c =
      (IsClosed c ∧ ∀ c₁ c₂, IsClosed c₁ → IsClosed c₂ → c₁ ⊂ c → c₂ ⊂ c → c₁ ∪ c₂ ≠ c) := by rfl

theorem isIrreducibleClosed_iff {c : Set α} :
    IsIrreducibleClosed c ↔
      IsClosed c ∧ ∀ c₁ c₂, IsClosed c₁ → IsClosed c₂ → c₁ ⊂ c → c₂ ⊂ c → c₁ ∪ c₂ ≠ c := Iff.rfl

/-- A subset `s` is **dense** in `α` if its closure is `Set.univ`. -/
def Dense (s : Set α) : Prop := closure s = Set.univ

theorem dense_def (s : Set α) : Dense s = (closure s = Set.univ) := by rfl

theorem dense_iff_closure_eq {s : Set α} : Dense s ↔ closure s = Set.univ := Iff.rfl

/-- A subset `s` is dense iff every point of `α` lies in `closure s`. -/
theorem dense_iff_forall_mem_closure {s : Set α} : Dense s ↔ ∀ x : α, x ∈ closure s :=
  Set.eq_univ_iff_forall

/-- A subset `s` is **regular open** if `interior (closure s) = s`. -/
def IsRegularOpen (s : Set α) : Prop := interior (closure s) = s

theorem isRegularOpen_def (s : Set α) : IsRegularOpen s = (interior (closure s) = s) := by rfl

theorem isRegularOpen_iff {s : Set α} : IsRegularOpen s ↔ interior (closure s) = s := Iff.rfl

/-- A subset `s` is **regular closed** if `closure (interior s) = s`. -/
def IsRegularClosed (s : Set α) : Prop := closure (interior s) = s

theorem isRegularClosed_def (s : Set α) : IsRegularClosed s = (closure (interior s) = s) := by rfl

theorem isRegularClosed_iff {s : Set α} : IsRegularClosed s ↔ closure (interior s) = s := Iff.rfl

/-- The **frontier** (boundary) of `s` is `closure s \ interior s`. -/
def frontier (s : Set α) : Set α := closure s \ interior s

theorem frontier_def (s : Set α) : frontier s = closure s \ interior s := by rfl

@[simp, grind =] theorem mem_frontier_iff {s : Set α} {p : α} :
    p ∈ frontier s ↔ p ∈ closure s ∧ p ∉ interior s := Iff.rfl

end Defs

/-! ### Closure operator, closed-set calculus, complement duality, and continuity -/

section ClosureCalculus

variable {α : Type*} [Semitopology α]

/-- Every subset is contained in its closure. -/
theorem subset_closure {s : Set α} : s ⊆ closure s :=
  fun q hqs _ _ hqO ↦ ⟨q, hqs, hqO⟩

/-- Monotonicity of `Semitopology.closure` with respect to inclusion. -/
theorem closure_mono {s t : Set α} (h : s ⊆ t) : closure s ⊆ closure t :=
  fun _ hq O hO hqO ↦ (hq O hO hqO).mono (Set.inter_subset_inter_left O h)

/-- Idempotence of `Semitopology.closure`. -/
@[simp] theorem closure_idem (s : Set α) : closure (closure s) = closure s :=
  Set.Subset.antisymm
    (fun _ hq O hO hqO ↦
      let ⟨_, hrcl, hrO⟩ := hq O hO hqO
      hrcl O hO hrO)
    subset_closure

/-- An open set intersects `closure s` iff it intersects `s`. -/
theorem closure_inter_isOpen_nonempty_iff {s O : Set α} (hO : IsOpen O) :
    (closure s ∩ O).Nonempty ↔ (s ∩ O).Nonempty :=
  ⟨fun ⟨_, hqcl, hqO⟩ ↦ hqcl O hO hqO,
    fun h ↦ h.mono (Set.inter_subset_inter_left O subset_closure)⟩

/-- Symmetric intersection form: `O ∩ closure s` is nonempty iff `O ∩ s` is nonempty for open
`O`. -/
theorem isOpen_inter_closure_nonempty_iff {O s : Set α} (hO : IsOpen O) :
    (O ∩ closure s).Nonempty ↔ (O ∩ s).Nonempty := by
  rw [Set.inter_comm O, Set.inter_comm O, closure_inter_isOpen_nonempty_iff hO]

/-- An open set is disjoint from `closure s` iff it is disjoint from `s`. -/
theorem isOpen_inter_closure_eq_empty_iff {O s : Set α} (hO : IsOpen O) :
    O ∩ closure s = ∅ ↔ O ∩ s = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    isOpen_inter_closure_nonempty_iff hO]

/-- The closure of any subset is closed. -/
@[simp] theorem isClosed_closure {s : Set α} : IsClosed (closure s) := closure_idem s

/-- A closed set equals its closure. -/
theorem IsClosed.closure_eq {s : Set α} (hs : IsClosed s) : closure s = s := hs

/-- Universal property of closure: `closure s ⊆ c` iff `s ⊆ c` when `c` is closed. -/
theorem closure_subset_iff_subset_of_isClosed {s c : Set α} (hc : IsClosed c) :
    closure s ⊆ c ↔ s ⊆ c :=
  ⟨fun h ↦ subset_closure.trans h, fun h ↦ hc ▸ closure_mono h⟩

/-- `closure s` is contained in any closed superset of `s`. -/
theorem closure_minimal {s c : Set α} (hsc : s ⊆ c) (hc : IsClosed c) : closure s ⊆ c :=
  (closure_subset_iff_subset_of_isClosed hc).mpr hsc

/-- Complement duality: `interior sᶜ = (closure s)ᶜ`. -/
theorem interior_compl (s : Set α) : interior sᶜ = (closure s)ᶜ := by
  ext p
  rw [mem_interior_iff, Set.mem_compl_iff, mem_closure_iff]
  push Not
  refine ⟨fun ⟨O, hO, hpO, hOs⟩ ↦ ⟨O, hO, hpO, ?_⟩, fun ⟨O, hO, hpO, hdisj⟩ ↦ ⟨O, hO, hpO, ?_⟩⟩
  · exact Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxO⟩ ↦ hOs hxO hxs
  · intro x hxO hxs
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxs, hxO⟩

/-- Complement duality: `closure sᶜ = (interior s)ᶜ`. -/
theorem closure_compl (s : Set α) : closure sᶜ = (interior s)ᶜ := by
  rw [← compl_compl (closure sᶜ), ← interior_compl, compl_compl]

/-- A subset is closed iff its complement is open. -/
theorem isClosed_iff_isOpen_compl {s : Set α} : IsClosed s ↔ IsOpen sᶜ := by
  rw [isClosed_iff_closure_eq, ← compl_inj_iff, ← interior_compl, interior_eq_iff_isOpen]

/-- A subset is open iff its complement is closed. -/
theorem isOpen_iff_isClosed_compl {s : Set α} : IsOpen s ↔ IsClosed sᶜ := by
  rw [isClosed_iff_isOpen_compl, compl_compl]

/-- The complement of a closed set is open. -/
theorem IsClosed.isOpen_compl {s : Set α} (hs : IsClosed s) : IsOpen sᶜ :=
  isClosed_iff_isOpen_compl.mp hs

/-- The complement of an open set is closed. -/
theorem IsOpen.isClosed_compl {s : Set α} (hs : IsOpen s) : IsClosed sᶜ :=
  isOpen_iff_isClosed_compl.mp hs

/-- The complement of a closed set `c` is the union of all open sets disjoint from `c`. -/
theorem compl_eq_sUnion_disjoint_opens {c : Set α} (hc : IsClosed c) :
    cᶜ = ⋃₀ {O | IsOpen O ∧ Disjoint O c} := by
  ext x
  refine ⟨fun hx ↦ Set.mem_sUnion.mpr ⟨cᶜ, ⟨hc.isOpen_compl, disjoint_compl_left⟩, hx⟩, ?_⟩
  rintro ⟨O, ⟨_, hdisj⟩, hxO⟩
  exact hdisj.subset_compl_right hxO

@[simp] theorem closure_empty : closure (∅ : Set α) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    let ⟨_, hx, _⟩ := hq Set.univ isOpen_univ (Set.mem_univ q)
    hx

@[simp] theorem closure_univ : closure (Set.univ : Set α) = Set.univ :=
  Set.eq_univ_of_subset subset_closure rfl

@[simp] theorem isClosed_empty : IsClosed (∅ : Set α) := closure_empty

@[simp] theorem isClosed_univ : IsClosed (Set.univ : Set α) := closure_univ

/-- The empty set is clopen. -/
theorem isClopen_empty : IsClopen (∅ : Set α) := ⟨isClosed_empty, isOpen_empty⟩

/-- The whole space `Set.univ` is clopen. -/
theorem isClopen_univ : IsClopen (Set.univ : Set α) := ⟨isClosed_univ, isOpen_univ⟩

/-- The complement of a clopen set is clopen. -/
theorem IsClopen.compl {s : Set α} (hs : IsClopen s) : IsClopen sᶜ :=
  ⟨hs.2.isClosed_compl, hs.1.isOpen_compl⟩

@[simp] theorem isClopen_compl_iff {s : Set α} : IsClopen sᶜ ↔ IsClopen s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, IsClopen.compl⟩

/-- Arbitrary intersections of closed sets in a semitopology are closed. -/
theorem isClosed_sInter {S : Set (Set α)} (hS : ∀ c ∈ S, IsClosed c) : IsClosed (⋂₀ S) := by
  rw [isClosed_iff_isOpen_compl, Set.compl_sInter]
  exact isOpen_sUnion _ (Set.forall_mem_image.mpr fun c hc ↦ (hS c hc).isOpen_compl)

/-- Any indexed intersection of closed sets in a semitopology is closed. -/
theorem isClosed_iInter {ι : Sort*} {f : ι → Set α} (hf : ∀ i, IsClosed (f i)) :
    IsClosed (⋂ i, f i) := by
  rw [isClosed_iff_isOpen_compl, Set.compl_iInter]
  exact isOpen_iUnion fun i ↦ (hf i).isOpen_compl

/-- Any bounded indexed intersection of closed sets in a semitopology is closed. -/
theorem isClosed_biInter {ι : Type*} {s : Set ι} {f : ι → Set α}
    (hf : ∀ i ∈ s, IsClosed (f i)) : IsClosed (⋂ i ∈ s, f i) :=
  isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ hf i hi

/-- The binary intersection of two closed sets in a semitopology is closed. -/
theorem isClosed_inter {s t : Set α} (hs : IsClosed s) (ht : IsClosed t) : IsClosed (s ∩ t) := by
  rw [isClosed_iff_isOpen_compl, Set.compl_inter]
  exact isOpen_union hs.isOpen_compl ht.isOpen_compl

/-- The closure of `s` equals the intersection of all closed supersets of `s`. -/
theorem closure_eq_sInter_isClosed (s : Set α) :
    closure s = ⋂₀ {c | IsClosed c ∧ s ⊆ c} :=
  Set.Subset.antisymm (Set.subset_sInter fun _ hc ↦ closure_minimal hc.2 hc.1)
    (Set.sInter_subset_of_mem ⟨isClosed_closure, subset_closure⟩)

/-- Every open set is contained in the interior of its closure. -/
theorem IsOpen.subset_interior_closure {s : Set α} (hs : IsOpen s) :
    s ⊆ interior (closure s) :=
  (subset_interior_iff hs).mpr subset_closure

/-- For any closed set `s`, `closure (interior s) ⊆ s`. -/
theorem IsClosed.closure_interior_subset {s : Set α} (hs : IsClosed s) :
    closure (interior s) ⊆ s :=
  closure_minimal interior_subset hs

/-- Every regular open subset is open. -/
theorem IsRegularOpen.isOpen {s : Set α} (hs : IsRegularOpen s) : IsOpen s :=
  hs ▸ isOpen_interior

/-- Every regular closed subset is closed. -/
theorem IsRegularClosed.isClosed {s : Set α} (hs : IsRegularClosed s) : IsClosed s :=
  hs ▸ isClosed_closure

/-- A subset is regular open iff its complement is regular closed. -/
theorem isRegularOpen_iff_isRegularClosed_compl {s : Set α} :
    IsRegularOpen s ↔ IsRegularClosed sᶜ := by
  rw [isRegularOpen_iff, isRegularClosed_iff, interior_compl, closure_compl, compl_inj_iff]

/-- A subset is regular closed iff its complement is regular open. -/
theorem isRegularClosed_iff_isRegularOpen_compl {s : Set α} :
    IsRegularClosed s ↔ IsRegularOpen sᶜ := by
  rw [isRegularOpen_iff_isRegularClosed_compl, compl_compl]

/-- For every subset `s`, `interior (closure s)` is regular open. -/
theorem isRegularOpen_interior_closure (s : Set α) :
    IsRegularOpen (interior (closure s)) :=
  Set.Subset.antisymm
    (interior_mono (isClosed_closure.closure_interior_subset))
    isOpen_interior.subset_interior_closure

/-- For every subset `s`, `closure (interior s)` is regular closed. -/
theorem isRegularClosed_closure_interior (s : Set α) :
    IsRegularClosed (closure (interior s)) := by
  rw [isRegularClosed_iff_isRegularOpen_compl, ← interior_compl, ← closure_compl]
  exact isRegularOpen_interior_closure sᶜ

/-- Membership in the closure of a singleton `{p}` means every open neighborhood contains `p`. -/
theorem mem_closure_singleton_iff {p q : α} :
    q ∈ closure ({p} : Set α) ↔ ∀ O, IsOpen O → q ∈ O → p ∈ O := by
  rw [mem_closure_iff]
  exact forall₃_congr fun O _ _ ↦ Set.singleton_inter_nonempty

/-- In `ofTopologicalSpace X`, semitopological closedness agrees with `_root_.IsClosed`. -/
@[simp] theorem isClosed_ofTopologicalSpace_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    @IsClosed X (ofTopologicalSpace X) s ↔ _root_.IsClosed s := by
  rw [@isClosed_iff_isOpen_compl X (ofTopologicalSpace X), isOpen_ofTopologicalSpace_iff]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.isOpen_compl⟩

/-- In `ofTopologicalSpace X`, `Semitopology.closure` agrees with `_root_.closure`. -/
theorem closure_ofTopologicalSpace (X : Type*) [TopologicalSpace X] (s : Set X) :
    @closure X (ofTopologicalSpace X) s = _root_.closure s := by
  rw [@closure_eq_sInter_isClosed X (ofTopologicalSpace X)]
  congr 1; ext c
  exact and_congr_left fun _ ↦ isClosed_ofTopologicalSpace_iff

end ClosureCalculus

section ContinuityClosure

variable {α β : Type*} [Semitopology α] [Semitopology β]

/-- Four equivalent characterizations of global continuity via closed sets and closures. -/
theorem continuous_tfae (f : α → β) :
    [Continuous f,
     ∀ c, IsClosed c → IsClosed (f ⁻¹' c),
     ∀ s, f '' closure s ⊆ closure (f '' s),
     ∀ t, closure (f ⁻¹' t) ⊆ f ⁻¹' closure t].TFAE := by
  tfae_have 1 → 2 := fun hf c hc ↦
    isClosed_iff_isOpen_compl.mpr (hf.isOpen_preimage hc.isOpen_compl)
  tfae_have 2 → 3 := by
    intro h s
    rw [Set.image_subset_iff]
    exact closure_minimal
      ((Set.subset_preimage_image f s).trans (Set.preimage_mono subset_closure))
      (h _ isClosed_closure)
  tfae_have 3 → 4 := by
    intro h t
    rw [← Set.image_subset_iff]
    exact (h (f ⁻¹' t)).trans (closure_mono (Set.image_preimage_subset f t))
  tfae_have 4 → 2 := fun h c hc ↦
    Set.Subset.antisymm (by simpa only [hc.closure_eq] using h c) subset_closure
  tfae_have 2 → 1 := by
    rw [continuous_iff]
    intro h s hs
    simpa only [Set.preimage_compl, compl_compl] using (h sᶜ hs.isClosed_compl).isOpen_compl
  tfae_finish

/-- Preimages of closed sets under a continuous map are closed. -/
theorem Continuous.isClosed_preimage {f : α → β} (hf : Continuous f) {c : Set β}
    (hc : IsClosed c) : IsClosed (f ⁻¹' c) := by
  have h := (continuous_tfae f).out 1 2
  exact h.mp hf c hc

/-- A continuous map sends `closure s` into `closure (f '' s)`. -/
theorem Continuous.image_closure_subset {f : α → β} (hf : Continuous f) (s : Set α) :
    f '' closure s ⊆ closure (f '' s) := by
  have h := (continuous_tfae f).out 1 3
  exact h.mp hf s

/-- Preimage inclusion for closure under a continuous map. -/
theorem Continuous.closure_preimage_subset {f : α → β} (hf : Continuous f) (t : Set β) :
    closure (f ⁻¹' t) ⊆ f ⁻¹' closure t := by
  have h := (continuous_tfae f).out 1 4
  exact h.mp hf t

/-- Pointwise continuity at `p` is equivalent to preserving membership in closures. -/
theorem continuousAt_iff_mem_closure_image {f : α → β} {p : α} :
    ContinuousAt f p ↔ ∀ s, p ∈ closure s → f p ∈ closure (f '' s) := by
  rw [continuousAt_def]
  constructor
  · intro hf s hp V hV hfpV
    obtain ⟨O, hO, hpO, hOV⟩ := hf V hV hfpV
    obtain ⟨x, hxs, hxO⟩ := hp O hO hpO
    exact ⟨f x, ⟨x, hxs, rfl⟩, hOV hxO⟩
  · intro h V hV hfpV
    have hnot : p ∉ closure (f ⁻¹' V)ᶜ := fun hpcl ↦ by
      have himg : f p ∈ closure (f '' (f ⁻¹' V)ᶜ) := h _ hpcl
      have hsub : closure (f '' (f ⁻¹' V)ᶜ) ⊆ Vᶜ :=
        closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hx) hV.isClosed_compl
      exact hsub himg hfpV
    have hpint : p ∈ interior (f ⁻¹' V) := by
      rw [← compl_compl (f ⁻¹' V), interior_compl]; exact hnot
    exact mem_interior_iff.mp hpint

end ContinuityClosure

/-! ### Intertwinedness, closed neighborhoods, topen closures, and regularity -/

section IntertwinedAndClosedNbhds

variable {α : Type*} [Semitopology α]

/-- Points `p` and `q` are intertwined iff `q ∈ closure O` for every open neighborhood `O` of
`p`. -/
theorem intertwined_iff_forall_mem_closure {p q : α} :
    Intertwined p q ↔ ∀ O, IsOpen O → p ∈ O → q ∈ closure O := by
  rw [intertwined_def]
  exact ⟨fun h O hO hpO O₂ hO₂ hqO₂ ↦ h O O₂ hO hO₂ hpO hqO₂,
    fun h O₁ O₂ hO₁ hO₂ hpO₁ hqO₂ ↦ h O₁ hO₁ hpO₁ O₂ hO₂ hqO₂⟩

/-- `intertwinedSet p` equals the intersection of `closure O` over all open neighborhoods `O` of
`p`. -/
theorem intertwinedSet_eq_sInter_closure_opens (p : α) :
    intertwinedSet p = ⋂₀ (closure '' {O | IsOpen O ∧ p ∈ O}) := by
  ext q
  simp only [mem_intertwinedSet_iff, intertwined_iff_forall_mem_closure, Set.mem_sInter,
    Set.forall_mem_image, Set.mem_ofPred_eq, and_imp]

/-- Every closed neighborhood of `p` contains `intertwinedSet p`. -/
theorem IsClosedNbhdOf.intertwinedSet_subset {c : Set α} {p : α} (hc : IsClosedNbhdOf c p) :
    intertwinedSet p ⊆ c := by
  intro q hq
  rw [mem_intertwinedSet_iff, intertwined_iff_forall_mem_closure] at hq
  exact hc.1.closure_interior_subset (hq (interior c) isOpen_interior hc.2)

/-- `intertwinedSet p` equals the intersection of all closed neighborhoods of `p`. -/
theorem intertwinedSet_eq_sInter_isClosedNbhdOf (p : α) :
    intertwinedSet p = ⋂₀ {c | IsClosedNbhdOf c p} := by
  refine Set.Subset.antisymm (Set.subset_sInter fun _ hc ↦ hc.intertwinedSet_subset) ?_
  intro q hq
  rw [mem_intertwinedSet_iff, intertwined_iff_forall_mem_closure]
  intro O hO hpO
  exact Set.mem_sInter.mp hq (closure O) ⟨isClosed_closure, hO.subset_interior_closure hpO⟩

/-- The intertwined set of every point is closed. -/
theorem isClosed_intertwinedSet (p : α) : IsClosed (intertwinedSet p) := by
  rw [intertwinedSet_eq_sInter_isClosedNbhdOf]
  exact isClosed_sInter fun _ hc ↦ hc.1

/-- The complement of `intertwinedSet p` is open. -/
theorem isOpen_compl_intertwinedSet (p : α) : IsOpen (intertwinedSet p)ᶜ :=
  (isClosed_intertwinedSet p).isOpen_compl

/-- The complement of `closure {p}` is the union of all open sets avoiding `p`. -/
theorem compl_closure_singleton_eq_sUnion (p : α) :
    (closure ({p} : Set α))ᶜ = ⋃₀ {O | IsOpen O ∧ p ∉ O} := by
  ext q
  simp only [Set.mem_compl_iff, mem_closure_singleton_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
  push Not
  exact ⟨fun ⟨O, hO, hqO, hpO⟩ ↦ ⟨O, ⟨hO, hpO⟩, hqO⟩,
    fun ⟨O, ⟨hO, hpO⟩, hqO⟩ ↦ ⟨O, hO, hqO, hpO⟩⟩

/-- The complement of `intertwinedSet p` is the union of all open sets disjoint from some open
neighborhood of `p`. -/
theorem compl_intertwinedSet_eq_sUnion_disjoint_nbhd (p : α) :
    (intertwinedSet p)ᶜ = ⋃₀ {O' | IsOpen O' ∧ ∃ O, IsOpen O ∧ p ∈ O ∧ Disjoint O' O} := by
  ext q
  simp only [Set.mem_compl_iff, mem_intertwinedSet_iff, intertwined_def, Set.mem_sUnion,
    Set.mem_ofPred_eq]
  push Not
  constructor
  · rintro ⟨O, O', hO, hO', hpO, hqO', hne⟩
    have hdisj : Disjoint O' O :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm O' O ▸ hne)
    exact ⟨O', ⟨hO', O, hO, hpO, hdisj⟩, hqO'⟩
  · rintro ⟨O', ⟨hO', O, hO, hpO, hdisj⟩, hqO'⟩
    refine ⟨O, O', hO, hO', hpO, hqO', ?_⟩
    rw [Set.inter_comm]
    exact Set.disjoint_iff_inter_eq_empty.mp hdisj

/-- The complement of `intertwinedSet p` is the union of complements of all closed neighborhoods
of `p`. -/
theorem compl_intertwinedSet_eq_sUnion_compl_isClosedNbhdOf (p : α) :
    (intertwinedSet p)ᶜ = ⋃₀ (compl '' {c | IsClosedNbhdOf c p}) := by
  rw [intertwinedSet_eq_sInter_isClosedNbhdOf, Set.compl_sInter]

/-- For every point `p`, `closure {p} ⊆ intertwinedSet p`. -/
theorem closure_singleton_subset_intertwinedSet (p : α) :
    closure ({p} : Set α) ⊆ intertwinedSet p := by
  intro q hq
  rw [mem_intertwinedSet_iff, intertwined_def]
  exact fun O₁ O₂ _ hO₂ hpO₁ hqO₂ ↦ ⟨p, hpO₁, mem_closure_singleton_iff.mp hq O₂ hO₂ hqO₂⟩

/-- Four equivalent characterizations of weak regularity via closed neighborhoods of `p`. -/
theorem isWeaklyRegularPoint_tfae (p : α) :
    [IsWeaklyRegularPoint p,
     IsClosedNbhdOf (intertwinedSet p) p,
     ∃ c, IsLeast {c' | IsClosedNbhdOf c' p} c,
     IsLeast {c' | IsClosedNbhdOf c' p} (intertwinedSet p)].TFAE := by
  tfae_have 1 → 2 := fun hp ↦
    ⟨isClosed_intertwinedSet p, community_def p ▸ isWeaklyRegularPoint_def p ▸ hp⟩
  tfae_have 2 → 4 := fun hp ↦ ⟨hp, fun _ hc ↦ hc.intertwinedSet_subset⟩
  tfae_have 4 → 3 := fun hp ↦ ⟨intertwinedSet p, hp⟩
  tfae_have 3 → 4 := by
    rintro ⟨c, hc, hle⟩
    have heq : c = intertwinedSet p :=
      Set.Subset.antisymm
        (by rw [intertwinedSet_eq_sInter_isClosedNbhdOf]; exact Set.subset_sInter fun _ h ↦ hle h)
        hc.intertwinedSet_subset
    exact heq ▸ ⟨hc, hle⟩
  tfae_have 4 → 1 := fun hp ↦ by
    rw [isWeaklyRegularPoint_def, community_def]
    exact hp.1.2
  tfae_finish

/-- For every point `p`, `closure (community p) ⊆ intertwinedSet p`. -/
theorem closure_community_subset_intertwinedSet (p : α) :
    closure (community p) ⊆ intertwinedSet p := by
  rw [community_def]
  exact (isClosed_intertwinedSet p).closure_interior_subset

/-- If `p` is weakly regular, then `closure (community p) = intertwinedSet p`. -/
theorem IsWeaklyRegularPoint.closure_community_eq_intertwinedSet {p : α}
    (hp : IsWeaklyRegularPoint p) : closure (community p) = intertwinedSet p := by
  refine Set.Subset.antisymm (closure_community_subset_intertwinedSet p) ?_
  have hnbhd : IsClosedNbhdOf (closure (community p)) p :=
    ⟨isClosed_closure,
      (isOpen_community p).subset_interior_closure (isWeaklyRegularPoint_def p ▸ hp)⟩
  exact hnbhd.intertwinedSet_subset

/-- If `p` is regular, then `closure (community p) = intertwinedSet p`. -/
theorem IsRegularPoint.closure_community_eq_intertwinedSet {p : α} (hp : IsRegularPoint p) :
    closure (community p) = intertwinedSet p :=
  hp.isWeaklyRegular.closure_community_eq_intertwinedSet

/-- A point `p` is regular iff it is weakly regular and `intertwinedSet q = intertwinedSet p` for
every `q ∈ community p`. -/
theorem isRegularPoint_iff_weaklyRegular_and_forall_intertwinedSet_eq {p : α} :
    IsRegularPoint p ↔
      IsWeaklyRegularPoint p ∧ ∀ q ∈ community p, intertwinedSet q = intertwinedSet p := by
  constructor
  · intro hp
    refine ⟨hp.isWeaklyRegular, fun q hq ↦ ?_⟩
    have hqreg : IsRegularPoint q := hp.of_mem_community hq
    have hKeq : community q = community p :=
      (isRegularPoint_iff_weaklyRegular_and_forall_community_eq.mp hp).2 q hq
    rw [← hqreg.closure_community_eq_intertwinedSet, hKeq, hp.closure_community_eq_intertwinedSet]
  · rintro ⟨hw, heq⟩
    refine isRegularPoint_iff_weaklyRegular_and_forall_community_eq.mpr ⟨hw, fun q hq ↦ ?_⟩
    rw [community_def, community_def, heq q hq]

/-- If `p` is regular, then `intertwinedSet p` is a minimal closed neighborhood. -/
theorem IsRegularPoint.isMinimalClosedNbhd_intertwinedSet {p : α} (hp : IsRegularPoint p) :
    IsMinimalClosedNbhd (intertwinedSet p) := by
  have hpint : p ∈ interior (intertwinedSet p) :=
    community_def p ▸ isWeaklyRegularPoint_def p ▸ hp.isWeaklyRegular
  refine ⟨⟨isClosed_intertwinedSet p, ⟨p, hpint⟩⟩, fun c' hc' hsub ↦ ?_⟩
  obtain ⟨q, hqint⟩ := hc'.2
  have hqK : q ∈ community p := by
    rw [community_def]; exact interior_mono hsub hqint
  have hIeq : intertwinedSet q = intertwinedSet p :=
    (isRegularPoint_iff_weaklyRegular_and_forall_intertwinedSet_eq.mp hp).2 q hqK
  have hIsub : intertwinedSet q ⊆ c' := IsClosedNbhdOf.intertwinedSet_subset ⟨hc'.1, hqint⟩
  exact Set.Subset.antisymm hsub (hIeq ▸ hIsub)

/-- Conversely, if `p` is weakly regular, `intertwinedSet p` is a minimal closed neighborhood, and
every `q ∈ community p` is quasiregular, then `p` is regular. -/
theorem isRegularPoint_of_isMinimalClosedNbhd_intertwinedSet_of_quasiregular {p : α}
    (hw : IsWeaklyRegularPoint p) (hmin : IsMinimalClosedNbhd (intertwinedSet p))
    (hq : ∀ q ∈ community p, IsQuasiregularPoint q) : IsRegularPoint p := by
  refine isRegularPoint_iff_weaklyRegular_and_forall_intertwinedSet_eq.mpr ⟨hw, fun q hqK ↦ ?_⟩
  have hqnbhd : IsClosedNbhdOf (intertwinedSet p) q :=
    ⟨isClosed_intertwinedSet p, community_def p ▸ hqK⟩
  have hqcn : IsClosedNbhd (intertwinedSet q) :=
    ⟨isClosed_intertwinedSet q, community_def q ▸ isQuasiregularPoint_def q ▸ hq q hqK⟩
  exact hmin.2 (intertwinedSet q) hqcn hqnbhd.intertwinedSet_subset

/-- In a Hausdorff ($T_2$) semitopological space, the singleton `{p}` of any regular point `p` is
clopen. -/
theorem IsRegularPoint.isClopen_singleton_of_t2 [T2Space α] {p : α} (hp : IsRegularPoint p) :
    IsClopen ({p} : Set α) := by
  have hIp : intertwinedSet p = {p} :=
    t2Space_iff_forall_intertwinedSet_eq_singleton.mp ‹T2Space α› p
  have hclosed : IsClosed ({p} : Set α) := hIp ▸ isClosed_intertwinedSet p
  have hpint : p ∈ interior ({p} : Set α) :=
    hIp ▸ community_def p ▸ isWeaklyRegularPoint_def p ▸ hp.isWeaklyRegular
  have hopen : IsOpen ({p} : Set α) :=
    Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hpint) ▸ isOpen_interior
  exact ⟨hclosed, hopen⟩

/-- A subset `t` is transitive iff every open set meeting `t` contains `t` in its closure. -/
theorem isTransitive_iff_forall_isOpen_subset_closure {t : Set α} :
    IsTransitive t ↔ ∀ O, IsOpen O → (O ∩ t).Nonempty → t ⊆ closure O := by
  rw [isTransitive_def]
  constructor
  · intro ht O hO hOt q hqt O₂ hO₂ hqO₂
    exact ht O O₂ hO hO₂ hOt ⟨q, hqt, hqO₂⟩
  · intro h O₁ O₂ hO₁ hO₂ hO₁t ⟨q, hqt, hqO₂⟩
    exact h O₁ hO₁ hO₁t hqt O₂ hO₂ hqO₂

/-- `closure t` is transitive iff `t` is transitive. -/
theorem isTransitive_closure_iff {t : Set α} : IsTransitive (closure t) ↔ IsTransitive t := by
  refine ⟨fun h ↦ h.mono subset_closure, fun ht ↦ ?_⟩
  rw [isTransitive_def] at ht ⊢
  intro O₁ O₂ hO₁ hO₂ h₁ h₂
  rw [isOpen_inter_closure_nonempty_iff hO₁] at h₁
  rw [closure_inter_isOpen_nonempty_iff hO₂] at h₂
  exact ht O₁ O₂ hO₁ hO₂ h₁ h₂

/-- If `t` is a topen and `p ∈ t`, then `closure t = intertwinedSet p`. -/
theorem IsTopen.closure_eq_intertwinedSet {t : Set α} (ht : IsTopen t) {p : α} (hp : p ∈ t) :
    closure t = intertwinedSet p := by
  rw [isTopen_def] at ht
  obtain ⟨_, hopen, htrans⟩ := ht
  have hcl_trans : IsTransitive (closure t) := isTransitive_closure_iff.mpr htrans
  refine Set.Subset.antisymm ?_ ?_
  · intro q hq
    exact mem_intertwinedSet_iff.mpr
      (isTransitive_iff_forall_intertwined.mp hcl_trans p (subset_closure hp) q hq)
  · intro q hq
    rw [mem_intertwinedSet_iff, intertwined_iff_forall_mem_closure] at hq
    exact hq t hopen hp

/-- Every topen is contained in `interior (closure t)`. -/
theorem IsTopen.subset_interior_closure {t : Set α} (ht : IsTopen t) :
    t ⊆ interior (closure t) :=
  ((isTopen_def t ▸ ht).2.1).subset_interior_closure

/-- If `t` is a topen and `p ∈ t`, then `interior (closure t) = community p`. -/
theorem IsTopen.interior_closure_eq_community {t : Set α} (ht : IsTopen t) {p : α} (hp : p ∈ t) :
    interior (closure t) = community p := by
  rw [ht.closure_eq_intertwinedSet hp, community_def]

/-- For every topen `t`, `interior (closure t)` is the unique maximal topen containing `t`. -/
theorem IsTopen.isMaximalTopen_interior_closure {t : Set α} (ht : IsTopen t) :
    IsMaximalTopen (interior (closure t)) := by
  have ht' := isTopen_def t ▸ ht
  obtain ⟨⟨p, hp⟩, hopen, htrans⟩ := ht'
  have hsub : t ⊆ interior (closure t) := hopen.subset_interior_closure
  have htopen : IsTopen (interior (closure t)) :=
    isTopen_def (interior (closure t)) ▸ ⟨⟨p, hsub hp⟩, isOpen_interior,
      (isTransitive_closure_iff.mpr htrans).mono interior_subset⟩
  rw [isMaximalTopen_def]
  refine ⟨htopen, fun t' ht'_topen htt' ↦ Set.Subset.antisymm ?_ htt'⟩
  have hpt' : p ∈ t' := htt' (hsub hp)
  have ht'_open : IsOpen t' := (isTopen_def t' ▸ ht'_topen).2.1
  have ht'_sub : t' ⊆ closure t := by
    rw [ht.closure_eq_intertwinedSet hp]
    intro q hq
    exact mem_intertwinedSet_iff.mpr
      ((isTopen_iff_nonempty_isOpen_forall_intertwined.mp ht'_topen).2.2 p hpt' q hq)
  exact (subset_interior_iff ht'_open).mpr ht'_sub

/-- Any maximal topen containing a topen `t` coincides with `interior (closure t)`. -/
theorem IsTopen.eq_interior_closure_of_isMaximalTopen {t m : Set α} (ht : IsTopen t)
    (hm : IsMaximalTopen m) (htm : t ⊆ m) : m = interior (closure t) := by
  obtain ⟨u, _, huniq⟩ := ht.existsUnique_isMaximalTopen
  have hic :=
    huniq (interior (closure t)) ⟨ht.isMaximalTopen_interior_closure, ht.subset_interior_closure⟩
  exact (huniq m ⟨hm, htm⟩).trans hic.symm

end IntertwinedAndClosedNbhds

/-! ### Density, separation, irreducibility, and clopen community partitions -/

section SeparationAndPartitions

variable {α : Type*} [Semitopology α]

/-- A subset `s` is dense iff it meets every nonempty open subset. -/
theorem dense_iff_inter_nonempty {s : Set α} :
    Dense s ↔ ∀ O, IsOpen O → O.Nonempty → (O ∩ s).Nonempty := by
  rw [dense_iff_forall_mem_closure]
  constructor
  · rintro hd O hO ⟨p, hpO⟩
    rw [Set.inter_comm]
    exact hd p O hO hpO
  · intro h p O hO hpO
    rw [Set.inter_comm]
    exact h O hO ⟨p, hpO⟩

/-- Equivalent formulation of `dense_iff_inter_nonempty` quantified over `nonemptyOpens α`. -/
theorem dense_iff_forall_nonemptyOpens_inter {s : Set α} :
    Dense s ↔ ∀ O ∈ nonemptyOpens α, (O ∩ s).Nonempty := by
  rw [dense_iff_inter_nonempty]
  exact ⟨fun h O hO ↦ let ⟨hO₁, hO₂⟩ := mem_nonemptyOpens_iff.mp hO; h O hO₁ hO₂,
    fun h O hO hne ↦ h O (mem_nonemptyOpens_iff.mpr ⟨hO, hne⟩)⟩

/-- On a nonempty semitopological space, `Set.univ` is a topen iff every nonempty open set is
dense. -/
theorem isTopen_univ_iff_forall_nonemptyOpens_dense [Nonempty α] :
    IsTopen (Set.univ : Set α) ↔ ∀ O ∈ nonemptyOpens α, Dense O := by
  rw [isTopen_def]
  refine ⟨fun ⟨_, _, htrans⟩ O hO ↦ ?_, fun h ↦ ⟨Set.univ_nonempty, isOpen_univ, ?_⟩⟩
  · have hO' := mem_nonemptyOpens_iff.mp hO
    have hsub := isTransitive_iff_forall_isOpen_subset_closure.mp htrans O hO'.1
      (by rw [Set.inter_univ]; exact hO'.2)
    exact Set.eq_univ_of_subset hsub rfl
  · refine isTransitive_iff_forall_isOpen_subset_closure.mpr fun O hO hOne ↦ ?_
    have hd : Dense O := h O (mem_nonemptyOpens_iff.mpr ⟨hO, by rwa [Set.inter_univ] at hOne⟩)
    exact (dense_iff_closure_eq.mp hd).symm ▸ Set.Subset.rfl

/-- A semitopological space is $T_1$ iff every singleton is closed. -/
theorem t1Space_iff_forall_isClosed_singleton :
    T1Space α ↔ ∀ p : α, IsClosed ({p} : Set α) := by
  constructor
  · intro _ p
    rw [isClosed_iff_isOpen_compl, isOpen_iff_forall_mem_exists_isOpen]
    intro q hqp
    obtain ⟨O, hO, hqO, hpO⟩ := T1Space.t1 q p hqp
    exact ⟨O, hO, hqO, fun x hxO hxp ↦ hpO (Set.mem_singleton_iff.mp hxp ▸ hxO)⟩
  · intro h
    refine ⟨fun p q hne ↦ ?_⟩
    exact ⟨({q} : Set α)ᶜ, (h q).isOpen_compl, hne, fun hqq ↦ hqq rfl⟩

/-- A semitopological space is $T_1$ iff `closure {p} = {p}` for every `p : α`. -/
theorem t1Space_iff_forall_closure_singleton_eq :
    T1Space α ↔ ∀ p : α, closure ({p} : Set α) = {p} :=
  t1Space_iff_forall_isClosed_singleton

/-- In a $T_1$ semitopological space, every singleton is closed. -/
theorem isClosed_singleton [T1Space α] (p : α) : IsClosed ({p} : Set α) :=
  t1Space_iff_forall_isClosed_singleton.mp ‹T1Space α› p

/-- Two points have equal singleton closures iff they are topologically indistinguishable. -/
theorem closure_singleton_eq_iff_topIndistinguishable {p q : α} :
    closure ({p} : Set α) = closure ({q} : Set α) ↔ TopIndistinguishable p q := by
  rw [topIndistinguishable_def]
  constructor
  · intro heq O hO
    have hpq : p ∈ closure ({q} : Set α) := heq ▸ subset_closure (rfl : p ∈ ({p} : Set α))
    have hqp : q ∈ closure ({p} : Set α) := heq.symm ▸ subset_closure (rfl : q ∈ ({q} : Set α))
    exact ⟨mem_closure_singleton_iff.mp hpq O hO, mem_closure_singleton_iff.mp hqp O hO⟩
  · intro hind
    ext x
    simp only [mem_closure_singleton_iff]
    exact forall₂_congr fun O hO ↦ imp_congr_right fun _ ↦ hind O hO

/-- A semitopological space is $T_0$ iff `p ↦ closure {p}` is injective. -/
theorem t0Space_iff_injective_closure_singleton :
    T0Space α ↔ Function.Injective (fun p : α ↦ closure ({p} : Set α)) :=
  ⟨fun h _ _ heq ↦ h.t0 _ _ (closure_singleton_eq_iff_topIndistinguishable.mp heq),
    fun hinj ↦ ⟨fun _ _ hind ↦ hinj (closure_singleton_eq_iff_topIndistinguishable.mpr hind)⟩⟩

/-- For every point `p`, `closure {p}` is an irreducible closed set. -/
theorem isIrreducibleClosed_closure_singleton (p : α) :
    IsIrreducibleClosed (closure ({p} : Set α)) := by
  refine ⟨isClosed_closure, fun c₁ c₂ hc₁ hc₂ h₁ h₂ hunion ↦ ?_⟩
  have hp : p ∈ c₁ ∪ c₂ := hunion.symm ▸ subset_closure (rfl : p ∈ ({p} : Set α))
  rcases hp with hp₁ | hp₂
  · exact h₁.2 (closure_minimal (Set.singleton_subset_iff.mpr hp₁) hc₁)
  · exact h₂.2 (closure_minimal (Set.singleton_subset_iff.mpr hp₂) hc₂)

/-- Every maximal topen is regular open. -/
theorem IsMaximalTopen.isRegularOpen {m : Set α} (hm : IsMaximalTopen m) : IsRegularOpen m :=
  (((isMaximalTopen_def m ▸ hm).1).eq_interior_closure_of_isMaximalTopen hm Set.Subset.rfl).symm

/-- For a regular point `p`, `community p` is regular open. -/
theorem IsRegularPoint.isRegularOpen_community {p : α} (hp : IsRegularPoint p) :
    IsRegularOpen (community p) :=
  hp.isMaximalTopen_community.isRegularOpen

/-- For a regular point `p`, `intertwinedSet p` is regular closed. -/
theorem IsRegularPoint.isRegularClosed_intertwinedSet {p : α} (hp : IsRegularPoint p) :
    IsRegularClosed (intertwinedSet p) := by
  rw [isRegularClosed_iff, ← community_def, hp.closure_community_eq_intertwinedSet]

/-- For a regular point `r`, `frontier (community r) = intertwinedSet r \ community r`. -/
theorem IsRegularPoint.frontier_community_eq {r : α} (hr : IsRegularPoint r) :
    frontier (community r) = intertwinedSet r \ community r := by
  rw [frontier_def, hr.closure_community_eq_intertwinedSet,
    interior_eq_iff_isOpen.mpr (isOpen_community r)]

/-- No point in the frontier of a regular point's community is itself regular. -/
theorem IsRegularPoint.not_isRegularPoint_of_mem_frontier_community {r q : α}
    (hr : IsRegularPoint r) (hq : q ∈ frontier (community r)) : ¬ IsRegularPoint q := by
  rw [hr.frontier_community_eq] at hq
  obtain ⟨hqI, hqnotK⟩ := hq
  intro hqreg
  have hinter : (community r ∩ community q).Nonempty :=
    (intertwined_def r q ▸ mem_intertwinedSet_iff.mp hqI)
      (community r) (community q) (isOpen_community r) (isOpen_community q)
      (isWeaklyRegularPoint_def r ▸ hr.isWeaklyRegular)
      (isWeaklyRegularPoint_def q ▸ hqreg.isWeaklyRegular)
  have heq : community r = community q := (hr.community_inter_iff_eq hqreg).mp hinter
  exact hqnotK (heq.symm ▸ isWeaklyRegularPoint_def q ▸ hqreg.isWeaklyRegular)

/-- In a regular semitopological space, `community p = intertwinedSet p` for every `p`. -/
theorem IsRegularSpace.community_eq_intertwinedSet (hreg : IsRegularSpace α) (p : α) :
    community p = intertwinedSet p := by
  refine Set.Subset.antisymm (community_subset_intertwinedSet p) fun q hqI ↦ ?_
  by_contra hqnotK
  exact (hreg p).not_isRegularPoint_of_mem_frontier_community
    ((hreg p).frontier_community_eq.symm ▸ ⟨hqI, hqnotK⟩) (hreg q)

/-- In a regular semitopological space, every community is clopen. -/
theorem IsRegularSpace.isClopen_community (hreg : IsRegularSpace α) (p : α) :
    IsClopen (community p) :=
  ⟨hreg.community_eq_intertwinedSet p ▸ isClosed_intertwinedSet p, isOpen_community p⟩

/-- In a regular semitopological space, `Semitopology.Intertwined` is an equivalence relation. -/
theorem IsRegularSpace.equivalence_intertwined (hreg : IsRegularSpace α) :
    Equivalence (Intertwined (α := α)) where
  refl := intertwined_refl
  symm := intertwined_symm
  trans {q p r} hqp hpr := by
    have hu : IsUnconflictedPoint p :=
      (isRegularPoint_iff_isWeaklyRegular_and_isUnconflicted.mp (hreg p)).2
    exact (isUnconflictedPoint_def p ▸ hu) q r hqp hpr

/-- In a regular semitopological space, the communities cover `Set.univ`. -/
theorem IsRegularSpace.iUnion_community_eq_univ (hreg : IsRegularSpace α) :
    ⋃ p : α, community p = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun p ↦
    Set.mem_iUnion.mpr ⟨p, isWeaklyRegularPoint_def p ▸ (hreg p).isWeaklyRegular⟩

/-- In a regular semitopological space, any two communities either coincide or are disjoint. -/
theorem IsRegularSpace.community_eq_or_disjoint (hreg : IsRegularSpace α) (p q : α) :
    community p = community q ∨ Disjoint (community p) (community q) := by
  by_cases hinter : (community p ∩ community q).Nonempty
  · exact Or.inl (((hreg p).community_inter_iff_eq (hreg q)).mp hinter)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter))

end SeparationAndPartitions

/-! ### Finite closure witnesses -/

section Witnesses

/-- In `nonTopologicalSemitopology` on `Fin 3`, `{0}` is closed. -/
theorem isClosed_zero_nonTopologicalSemitopology :
    @IsClosed (Fin 3) nonTopologicalSemitopology ({0} : Set (Fin 3)) := by
  let _ := nonTopologicalSemitopology
  rw [isClosed_iff_isOpen_compl]
  have hcompl : ({0} : Set (Fin 3))ᶜ = {1, 2} := by
    ext ⟨x, hx⟩
    match x with | 0 | 1 | 2 => simp
  rw [hcompl]
  exact isOpen_generateFrom_of_mem (Or.inr rfl)

/-- In `nonTopologicalSemitopology` on `Fin 3`, `{2}` is closed. -/
theorem isClosed_two_nonTopologicalSemitopology :
    @IsClosed (Fin 3) nonTopologicalSemitopology ({2} : Set (Fin 3)) := by
  let _ := nonTopologicalSemitopology
  rw [isClosed_iff_isOpen_compl]
  have hcompl : ({2} : Set (Fin 3))ᶜ = {0, 1} := by
    ext ⟨x, hx⟩
    match x with | 0 | 1 | 2 => simp
  rw [hcompl]
  exact isOpen_generateFrom_of_mem (Or.inl rfl)

/-- In `nonTopologicalSemitopology` on `Fin 3`, the binary union `{0} ∪ {2}` of closed sets is not
closed, witnessing failure of finite-union closure for closed sets. -/
theorem not_isClosed_zero_union_two_nonTopologicalSemitopology :
    ¬ @IsClosed (Fin 3) nonTopologicalSemitopology (({0} : Set (Fin 3)) ∪ {2}) := by
  let _ := nonTopologicalSemitopology
  rw [isClosed_iff_isOpen_compl]
  have hcompl : (({0} : Set (Fin 3)) ∪ {2})ᶜ = {1} := by
    ext ⟨x, hx⟩
    match x with | 0 | 1 | 2 => simp
  rw [hcompl]
  intro h1
  rcases (isOpen_generateFrom_iff _ _).mp h1 with hU | ⟨S, hSg, hSU⟩
  · exact absurd (hU ▸ Set.mem_univ (0 : Fin 3) : (0 : Fin 3) ∈ ({1} : Set (Fin 3))) (by decide)
  · obtain ⟨u, huS, _⟩ := Set.mem_sUnion.mp (hSU ▸ Set.mem_singleton (1 : Fin 3))
    rcases hSg huS with rfl | rfl
    · exact absurd
        (hSU ▸ Set.mem_sUnion.mpr ⟨_, huS, Or.inl rfl⟩ : (0 : Fin 3) ∈ ({1} : Set (Fin 3)))
        (by decide)
    · exact absurd
        (hSU ▸ Set.mem_sUnion.mpr ⟨_, huS, Or.inr rfl⟩ : (2 : Fin 3) ∈ ({1} : Set (Fin 3)))
        (by decide)

/-- In `nonTopologicalSemitopology` on `Fin 3`, closure does not distribute over `{0} ∪ {2}`. -/
theorem closure_zero_union_two_ne_nonTopologicalSemitopology :
    @closure (Fin 3) nonTopologicalSemitopology (({0} : Set (Fin 3)) ∪ {2}) ≠
      @closure (Fin 3) nonTopologicalSemitopology {0} ∪
        @closure (Fin 3) nonTopologicalSemitopology {2} := by
  let _ := nonTopologicalSemitopology
  rw [isClosed_zero_nonTopologicalSemitopology.closure_eq,
    isClosed_two_nonTopologicalSemitopology.closure_eq]
  exact not_isClosed_zero_union_two_nonTopologicalSemitopology

/-- In `conflictedFin3` on `Fin 3`, the conflicted point `0` lies in the frontiers of both regular
communities `community 1` and `community 2`. -/
theorem mem_frontier_community_one_two_conflictedFin3 :
    (0 : Fin 3) ∈ @frontier (Fin 3) conflictedFin3 (@community (Fin 3) conflictedFin3 1) ∧
      (0 : Fin 3) ∈ @frontier (Fin 3) conflictedFin3 (@community (Fin 3) conflictedFin3 2) := by
  let _ := conflictedFin3
  have h0open : ∀ {O : Set (Fin 3)}, IsOpen O → (0 : Fin 3) ∈ O → O = Set.univ := by
    intro O hO h0
    rcases (isOpen_generateFrom_iff _ _).mp hO with rfl | ⟨S, hSg, rfl⟩
    · rfl
    · obtain ⟨u, huS, h0u⟩ := Set.mem_sUnion.mp h0
      rcases hSg huS with rfl | rfl <;> exact False.elim (by simp at h0u)
  have h1open : IsOpen ({1} : Set (Fin 3)) := isOpen_generateFrom_of_mem (Or.inl rfl)
  have h2open : IsOpen ({2} : Set (Fin 3)) := isOpen_generateFrom_of_mem (Or.inr rfl)
  have h1reg : IsRegularPoint (1 : Fin 3) := isRegularPoint_of_isOpen_singleton h1open
  have h2reg : IsRegularPoint (2 : Fin 3) := isRegularPoint_of_isOpen_singleton h2open
  refine ⟨?_, ?_⟩
  · rw [h1reg.frontier_community_eq]
    refine ⟨mem_intertwinedSet_iff.mpr (intertwined_def (1 : Fin 3) 0 ▸
      fun O₁ O₂ _ hO₂ h1 h0 ↦ ⟨1, h1, h0open hO₂ h0 ▸ Set.mem_univ 1⟩), fun h0K ↦ ?_⟩
    exact not_isRegularPoint_zero_conflictedFin3 (h1reg.of_mem_community h0K)
  · rw [h2reg.frontier_community_eq]
    refine ⟨mem_intertwinedSet_iff.mpr (intertwined_def (2 : Fin 3) 0 ▸
      fun O₁ O₂ _ hO₂ h2 h0 ↦ ⟨2, h2, h0open hO₂ h0 ▸ Set.mem_univ 2⟩), fun h0K ↦ ?_⟩
    exact not_isRegularPoint_zero_conflictedFin3 (h2reg.of_mem_community h0K)

end Witnesses

end Semitopology

end PaperLib
