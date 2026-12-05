module

public import PaperLib.Topology.Spectral.UpperVietoris
public import Mathlib.Topology.Specialization

/-!
# Upper-Set Regular Opens, Possibility Frames, and Specialization Duals

This module develops the order-theoretic calculus of upper-set regular opens and possibility frames
on preordered sets together with their topological bridge to specialization posets and upper
Vietoris spaces (`UVSpace`):

1. **Upper-set interior, closure, pseudocomplement, and regular opens on preorders**: for any
   preorder $(X, \le)$ and $U \subseteq X$, `Order.upsetInt U`, `Order.upsetCl U`, and
   `Order.upsetPseudocompl U` model $\mathrm{Int}_\le(U)$, $\mathrm{Cl}_\le(U)$, and $U^*$, and
   `Order.IsUpsetRegularOpen U` expresses $U^{**} = U$. We establish De Morgan duality, double
   pseudocomplement formulas, finite-intersection and pseudocomplement stability, and bridges to
   `Topology.IsUpperSet` and `Topology.WithUpperSet`.
2. **Possibility frames and admissible-proposition Boolean algebras**: `IsPossibilityFrame` and
   the bundled `SetLike` structure `PossibilityFrame X` axiomatize families of upper-set regular
   open subsets containing `Set.univ` and closed under `∩` and `Order.upsetPseudocompl`, ordered by
   inclusion with top element `PossibilityFrame.full X`. Every `F : PossibilityFrame X` carries a
   canonical `BooleanAlgebra F` structure (`PossibilityFrame.instBooleanAlgebra`) with meet `∩`,
   join `Order.upsetInt (Order.upsetCl (U ∪ V))`, and complement `Order.upsetPseudocompl`.
3. **Specialization poset bridges and upper Vietoris possibility frames**: transporting subsets
   between a topological space $X$ and its specialization preorder `Specialization X` intertwines
   `TopologicalSpace.specInt`, `TopologicalSpace.specCl`, `TopologicalSpace.specCompl`, and
   `TopologicalSpace.IsSpecRegularOpen` with `Order.upsetInt`, `Order.upsetCl`,
   `Order.upsetPseudocompl`, and `Order.IsUpsetRegularOpen`. Every upper Vietoris space $X$ induces
   a canonical possibility frame `UVSpace.toPossibilityFrame X` on `Specialization X` together with
   an order isomorphism `UVSpace.coRegOrderIsoPossibilityFrame X` from `TopologicalSpace.CoReg X`.

## Main declarations

- `Order.upsetInt`, `Order.upsetCl`, `Order.upsetPseudocompl`, `Order.IsUpsetRegularOpen`,
  `Order.upsetInt_eq_compl_upsetCl_compl`, `Order.upsetPseudocompl_eq_upsetInt_compl`,
  `Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl`, `Order.IsUpsetRegularOpen.inter`,
  `Order.isUpsetRegularOpen_iff_isUpperSet_and_upsetInt_upsetCl_eq`,
  `Topology.IsUpperSet.interior_eq_upsetInt`, `Topology.IsUpperSet.closure_eq_upsetCl`,
  `Order.upsetInt_eq_preimage_interior_withUpperSet`,
  `Order.upsetCl_eq_preimage_closure_withUpperSet`: upper-set interior, closure, pseudocomplement,
  regular open subsets, and Alexandrov upper-set topology bridges.
- `IsPossibilityFrame`, `isPossibilityFrame_setOf_isUpsetRegularOpen`, `PossibilityFrame`,
  `PossibilityFrame.full`, `PossibilityFrame.imp`, `PossibilityFrame.instBooleanAlgebra`:
  possibility frames on preorders, the top full frame, and the Boolean algebra of admissible
  propositions.
- `TopologicalSpace.ofEquiv_preimage_specInt`, `TopologicalSpace.ofEquiv_preimage_specCl`,
  `TopologicalSpace.ofEquiv_preimage_specCompl`,
  `TopologicalSpace.isUpsetRegularOpen_ofEquiv_preimage_iff`, `UVSpace.toPossibilityFrame`,
  `UVSpace.coRegOrderIsoPossibilityFrame`: specialization-order bridges and the canonical
  possibility frame of an upper Vietoris space.
- `exists_nontrivial_isUpsetRegularOpen`, `exists_nontrivial_not_isUpsetRegularOpen`,
  `exists_nontrivial_isPossibilityFrame`, `exists_nontrivial_not_isPossibilityFrame`: concrete
  nontrivial positive and negative witnesses.
-/

@[expose] public section

namespace Order

section UpsetRegularOpens

variable {X : Type*} [Preorder X]

/-- The upper-set interior $\mathrm{Int}_\le(U) = \{x \in X \mid \forall y,\, x \le y \to y \in U\}$
of a subset $U$ of a preordered set $(X, \le)$. -/
def upsetInt (U : Set X) : Set X := {x : X | ∀ y : X, x ≤ y → y ∈ U}

/-- Definitional expansion of `Order.upsetInt`. -/
lemma upsetInt_def (U : Set X) : upsetInt U = {x : X | ∀ y : X, x ≤ y → y ∈ U} := rfl

/-- Membership in `Order.upsetInt U` holds iff every $y \ge x$ lies in $U$. -/
@[grind =]
lemma mem_upsetInt_iff {U : Set X} {x : X} : x ∈ upsetInt U ↔ ∀ y : X, x ≤ y → y ∈ U := Iff.rfl

/-- The upper-set closure
$\mathrm{Cl}_\le(U) = \{x \in X \mid \exists y,\, x \le y \wedge y \in U\}$ of a subset $U$ of a
preordered set $(X, \le)$. -/
def upsetCl (U : Set X) : Set X := {x : X | ∃ y : X, x ≤ y ∧ y ∈ U}

/-- Definitional expansion of `Order.upsetCl`. -/
lemma upsetCl_def (U : Set X) : upsetCl U = {x : X | ∃ y : X, x ≤ y ∧ y ∈ U} := rfl

/-- Membership in `Order.upsetCl U` holds iff some $y \in U$ satisfies $x \le y$. -/
@[grind =]
lemma mem_upsetCl_iff {U : Set X} {x : X} : x ∈ upsetCl U ↔ ∃ y : X, x ≤ y ∧ y ∈ U := Iff.rfl

/-- The upper-set pseudocomplement $U^* = \{x \in X \mid \forall y,\, x \le y \to y \notin U\}$ of
a subset $U$ of a preordered set $(X, \le)$. -/
def upsetPseudocompl (U : Set X) : Set X := {x : X | ∀ y : X, x ≤ y → y ∉ U}

/-- Definitional expansion of `Order.upsetPseudocompl`. -/
lemma upsetPseudocompl_def (U : Set X) :
    upsetPseudocompl U = {x : X | ∀ y : X, x ≤ y → y ∉ U} := rfl

/-- Membership in `Order.upsetPseudocompl U` holds iff no $y \ge x$ lies in $U$. -/
@[grind =]
lemma mem_upsetPseudocompl_iff {U : Set X} {x : X} :
    x ∈ upsetPseudocompl U ↔ ∀ y : X, x ≤ y → y ∉ U := Iff.rfl

/-- A subset $U \subseteq X$ of a preordered set $(X, \le)$ is upper-set regular open if
$U^{**} = U$. -/
def IsUpsetRegularOpen (U : Set X) : Prop := upsetPseudocompl (upsetPseudocompl U) = U

/-- Unfolding characterization of `Order.IsUpsetRegularOpen`. -/
@[simp, grind =]
lemma isUpsetRegularOpen_iff {U : Set X} :
    IsUpsetRegularOpen U ↔ upsetPseudocompl (upsetPseudocompl U) = U := Iff.rfl

/-- On any preorder $(X, \le)$, $\mathrm{Int}_\le(U) \subseteq U$. -/
theorem upsetInt_subset (U : Set X) : upsetInt U ⊆ U := fun _ hx ↦ hx _ le_rfl

/-- On any preorder $(X, \le)$, $U \subseteq \mathrm{Cl}_\le(U)$. -/
theorem subset_upsetCl (U : Set X) : U ⊆ upsetCl U := fun x hx ↦ ⟨x, le_rfl, hx⟩

/-- Monotonicity of `Order.upsetInt` under subset inclusion. -/
theorem upsetInt_mono {U V : Set X} (hUV : U ⊆ V) : upsetInt U ⊆ upsetInt V :=
  fun _ hx y hxy ↦ hUV (hx y hxy)

/-- Monotonicity of `Order.upsetCl` under subset inclusion. -/
theorem upsetCl_mono {U V : Set X} (hUV : U ⊆ V) : upsetCl U ⊆ upsetCl V :=
  fun _ ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, hUV hy⟩

/-- The upper-set interior of $\emptyset$ is $\emptyset$. -/
@[simp] lemma upsetInt_empty : upsetInt (∅ : Set X) = ∅ :=
  Set.eq_empty_of_subset (upsetInt_subset ∅) rfl

/-- The upper-set interior of `Set.univ` is `Set.univ`. -/
@[simp] lemma upsetInt_univ : upsetInt (Set.univ : Set X) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ ↦ trivial

/-- The upper-set closure of $\emptyset$ is $\emptyset$. -/
@[simp] lemma upsetCl_empty : upsetCl (∅ : Set X) = ∅ := by ext x; simp [mem_upsetCl_iff]

/-- The upper-set closure of `Set.univ` is `Set.univ`. -/
@[simp] lemma upsetCl_univ : upsetCl (Set.univ : Set X) = Set.univ :=
  Set.eq_univ_of_subset (subset_upsetCl Set.univ) rfl

/-- `Order.upsetInt` distributes over binary intersections. -/
theorem upsetInt_inter (U V : Set X) : upsetInt (U ∩ V) = upsetInt U ∩ upsetInt V := by
  ext x; simp only [mem_upsetInt_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hxy ↦ (h y hxy).1, fun y hxy ↦ (h y hxy).2⟩,
    fun h y hxy ↦ ⟨h.1 y hxy, h.2 y hxy⟩⟩

/-- `Order.upsetCl` distributes over binary unions. -/
theorem upsetCl_union (U V : Set X) : upsetCl (U ∪ V) = upsetCl U ∪ upsetCl V := by
  ext x; simp only [mem_upsetCl_iff, Set.mem_union]
  exact ⟨fun ⟨y, hxy, hy⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, hxy, h⟩) (fun h ↦ Or.inr ⟨y, hxy, h⟩),
    fun h ↦ h.elim (fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, Or.inl hy⟩)
      (fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, Or.inr hy⟩)⟩

/-- De Morgan duality $\mathrm{Int}_\le(U) = X \setminus \mathrm{Cl}_\le(X \setminus U)$ on any
preorder $(X, \le)$. -/
theorem upsetInt_eq_compl_upsetCl_compl (U : Set X) : upsetInt U = (upsetCl Uᶜ)ᶜ := by
  ext x; simp only [mem_upsetInt_iff, Set.mem_compl_iff, mem_upsetCl_iff, not_exists, not_and,
    Classical.not_not]

/-- Dual De Morgan identity $\mathrm{Cl}_\le(U) = X \setminus \mathrm{Int}_\le(X \setminus U)$ on
any preorder $(X, \le)$. -/
theorem upsetCl_eq_compl_upsetInt_compl (U : Set X) : upsetCl U = (upsetInt Uᶜ)ᶜ := by
  rw [upsetInt_eq_compl_upsetCl_compl, compl_compl, compl_compl]

/-- Identity $U^* = \mathrm{Int}_\le(X \setminus U)$ on any preorder $(X, \le)$. -/
theorem upsetPseudocompl_eq_upsetInt_compl (U : Set X) : upsetPseudocompl U = upsetInt Uᶜ := rfl

/-- Identity $U^* = X \setminus \mathrm{Cl}_\le(U)$ on any preorder $(X, \le)$. -/
theorem upsetPseudocompl_eq_compl_upsetCl (U : Set X) : upsetPseudocompl U = (upsetCl U)ᶜ := by
  ext x; simp only [mem_upsetPseudocompl_iff, Set.mem_compl_iff, mem_upsetCl_iff, not_exists,
    not_and]

/-- Identity $U^{**} = \mathrm{Int}_\le(\mathrm{Cl}_\le(U))$ on any preorder $(X, \le)$. -/
theorem upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl (U : Set X) :
    upsetPseudocompl (upsetPseudocompl U) = upsetInt (upsetCl U) := by
  rw [upsetPseudocompl_eq_upsetInt_compl, upsetPseudocompl_eq_compl_upsetCl, compl_compl]

/-- De Morgan law $(U \cup V)^* = U^* \cap V^*$ for `Order.upsetPseudocompl`. -/
theorem upsetPseudocompl_union (U V : Set X) :
    upsetPseudocompl (U ∪ V) = upsetPseudocompl U ∩ upsetPseudocompl V := by
  ext x; simp only [mem_upsetPseudocompl_iff, Set.mem_union, not_or, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun y hxy ↦ (h y hxy).1, fun y hxy ↦ (h y hxy).2⟩,
    fun h y hxy ↦ ⟨h.1 y hxy, h.2 y hxy⟩⟩

/-- For every subset $U \subseteq X$, `Order.upsetInt U` is an upper set. -/
theorem isUpperSet_upsetInt (U : Set X) : IsUpperSet (upsetInt U) :=
  fun _ _ hxy hx z hyz ↦ hx z (le_trans hxy hyz)

/-- For every subset $U \subseteq X$, `Order.upsetCl U` is a lower set. -/
theorem isLowerSet_upsetCl (U : Set X) : IsLowerSet (upsetCl U) :=
  fun _ _ hxy ⟨z, hyz, hz⟩ ↦ ⟨z, le_trans hxy hyz, hz⟩

/-- Every upper set equals its `Order.upsetInt`. -/
theorem _root_.IsUpperSet.upsetInt_eq {U : Set X} (hU : IsUpperSet U) : Order.upsetInt U = U :=
  Set.Subset.antisymm (upsetInt_subset U) fun _ hx _ hxy ↦ hU hxy hx

/-- A subset $U \subseteq X$ satisfies $\mathrm{Int}_\le(U) = U$ if and only if $U$ is an upper
set. -/
theorem upsetInt_eq_self_iff {U : Set X} : upsetInt U = U ↔ IsUpperSet U :=
  ⟨fun h ↦ h ▸ isUpperSet_upsetInt U, IsUpperSet.upsetInt_eq⟩

/-- Idempotence of `Order.upsetInt`. -/
@[simp] lemma upsetInt_upsetInt (U : Set X) : upsetInt (upsetInt U) = upsetInt U :=
  (isUpperSet_upsetInt U).upsetInt_eq

/-- Idempotence of `Order.upsetCl`. -/
@[simp] lemma upsetCl_upsetCl (U : Set X) : upsetCl (upsetCl U) = upsetCl U :=
  Set.Subset.antisymm (fun _ ⟨_, hxy, z, hyz, hz⟩ ↦ ⟨z, le_trans hxy hyz, hz⟩)
    (subset_upsetCl (upsetCl U))

/-- For every subset $U \subseteq X$, `Order.upsetPseudocompl U` is an upper set. -/
theorem isUpperSet_upsetPseudocompl (U : Set X) : IsUpperSet (upsetPseudocompl U) :=
  isUpperSet_upsetInt Uᶜ

/-- Every upper-set regular open subset of $(X, \le)$ is an upper set. -/
theorem IsUpsetRegularOpen.isUpperSet {U : Set X} (hU : IsUpsetRegularOpen U) : IsUpperSet U :=
  hU ▸ isUpperSet_upsetPseudocompl (upsetPseudocompl U)

/-- Antitonicity of `Order.upsetPseudocompl` under subset inclusion. -/
theorem upsetPseudocompl_anti {U V : Set X} (hUV : U ⊆ V) :
    upsetPseudocompl V ⊆ upsetPseudocompl U :=
  fun _ hx y hxy hyU ↦ hx y hxy (hUV hyU)

/-- Every upper set $U \subseteq X$ satisfies $U \subseteq U^{**}$. -/
theorem _root_.IsUpperSet.subset_upsetPseudocompl_upsetPseudocompl {U : Set X}
    (hU : IsUpperSet U) : U ⊆ Order.upsetPseudocompl (Order.upsetPseudocompl U) :=
  fun _ hx y hxy hy ↦ hy y le_rfl (hU hxy hx)

/-- For every upper set $U \subseteq X$, its pseudocomplement $U^*$ is upper-set regular open
($U^{***} = U^*$). -/
theorem _root_.IsUpperSet.isUpsetRegularOpen_upsetPseudocompl {U : Set X}
    (hU : IsUpperSet U) : Order.IsUpsetRegularOpen (Order.upsetPseudocompl U) :=
  Set.Subset.antisymm (upsetPseudocompl_anti hU.subset_upsetPseudocompl_upsetPseudocompl)
    (isUpperSet_upsetPseudocompl U).subset_upsetPseudocompl_upsetPseudocompl

/-- The upper-set pseudocomplement of $\emptyset$ is `Set.univ`. -/
@[simp] lemma upsetPseudocompl_empty : upsetPseudocompl (∅ : Set X) = Set.univ := by
  ext x; simp [mem_upsetPseudocompl_iff]

/-- The upper-set pseudocomplement of `Set.univ` is $\emptyset$. -/
@[simp] lemma upsetPseudocompl_univ : upsetPseudocompl (Set.univ : Set X) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx x le_rfl trivial

/-- The empty set $\emptyset$ is upper-set regular open on any preorder $(X, \le)$. -/
theorem isUpsetRegularOpen_empty : IsUpsetRegularOpen (∅ : Set X) := by simp

/-- The ambient set $X$ is upper-set regular open on any preorder $(X, \le)$. -/
theorem isUpsetRegularOpen_univ : IsUpsetRegularOpen (Set.univ : Set X) := by simp

/-- Binary intersections preserve upper-set regular open subsets on any preorder $(X, \le)$. -/
theorem IsUpsetRegularOpen.inter {U V : Set X}
    (hU : IsUpsetRegularOpen U) (hV : IsUpsetRegularOpen V) :
    IsUpsetRegularOpen (U ∩ V) := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨?_, ?_⟩)
    (hU.isUpperSet.inter hV.isUpperSet).subset_upsetPseudocompl_upsetPseudocompl
  · exact hU ▸ upsetPseudocompl_anti (upsetPseudocompl_anti Set.inter_subset_left) hx
  · exact hV ▸ upsetPseudocompl_anti (upsetPseudocompl_anti Set.inter_subset_right) hx

/-- Upper-set pseudocomplementation preserves `Order.IsUpsetRegularOpen`. -/
theorem IsUpsetRegularOpen.upsetPseudocompl {U : Set X} (hU : IsUpsetRegularOpen U) :
    IsUpsetRegularOpen (upsetPseudocompl U) :=
  hU.isUpperSet.isUpsetRegularOpen_upsetPseudocompl

/-- On any preorder $(X, \le)$, a subset $U \subseteq X$ is upper-set regular open ($U^{**} = U$)
if and only if $U$ is an upper set with $\mathrm{Int}_\le(\mathrm{Cl}_\le(U)) = U$. -/
theorem isUpsetRegularOpen_iff_isUpperSet_and_upsetInt_upsetCl_eq {U : Set X} :
    IsUpsetRegularOpen U ↔ IsUpperSet U ∧ upsetInt (upsetCl U) = U := by
  rw [isUpsetRegularOpen_iff, upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl]
  exact ⟨fun h ↦ ⟨h ▸ isUpperSet_upsetInt (upsetCl U), h⟩, fun h ↦ h.2⟩

/-- When a preordered type $X$ carries its Alexandrov upper-set topology (`Topology.IsUpperSet X`),
the topological interior of $U \subseteq X$ coincides with `Order.upsetInt U`. -/
theorem _root_.Topology.IsUpperSet.interior_eq_upsetInt [TopologicalSpace X]
    [Topology.IsUpperSet X] (U : Set X) : interior U = Order.upsetInt U := by
  ext x
  rw [mem_interior_iff_mem_nhds, Topology.IsUpperSet.nhds_eq_principal_Ici, Filter.mem_principal]
  rfl

/-- When a preordered type $X$ carries its Alexandrov upper-set topology (`Topology.IsUpperSet X`),
the topological closure of $U \subseteq X$ coincides with `Order.upsetCl U`. -/
theorem _root_.Topology.IsUpperSet.closure_eq_upsetCl [TopologicalSpace X]
    [Topology.IsUpperSet X] (U : Set X) : closure U = Order.upsetCl U := by
  ext x
  rw [Topology.IsUpperSet.closure_eq_lowerClosure, SetLike.mem_coe, mem_lowerClosure,
    mem_upsetCl_iff]
  exact ⟨fun ⟨y, hyU, hxy⟩ ↦ ⟨y, hxy, hyU⟩, fun ⟨y, hxy, hyU⟩ ↦ ⟨y, hyU, hxy⟩⟩

/-- On any preorder $(X, \le)$, `Order.upsetInt U` equals the topological interior of $U$
transported along `Topology.WithUpperSet`. -/
theorem upsetInt_eq_preimage_interior_withUpperSet (U : Set X) :
    upsetInt U =
      Topology.WithUpperSet.toUpperSet ⁻¹' interior (Topology.WithUpperSet.ofUpperSet ⁻¹' U) := by
  rw [Topology.IsUpperSet.interior_eq_upsetInt (X := Topology.WithUpperSet X)]; rfl

/-- On any preorder $(X, \le)$, `Order.upsetCl U` equals the topological closure of $U$ transported
along `Topology.WithUpperSet`. -/
theorem upsetCl_eq_preimage_closure_withUpperSet (U : Set X) :
    upsetCl U =
      Topology.WithUpperSet.toUpperSet ⁻¹' closure (Topology.WithUpperSet.ofUpperSet ⁻¹' U) := by
  rw [Topology.IsUpperSet.closure_eq_upsetCl (X := Topology.WithUpperSet X)]; rfl

end UpsetRegularOpens

end Order

section PossibilityFrames

/-- A collection $P \subseteq \mathcal{P}(X)$ of subsets of a preordered set $(X, \le)$ is a
possibility frame (`IsPossibilityFrame`) if $X \in P$, every $U \in P$ is upper-set regular open
($U^{**} = U$), and $P$ is closed under binary intersections and `Order.upsetPseudocompl`. -/
def IsPossibilityFrame {X : Type*} [Preorder X] (P : Set (Set X)) : Prop :=
  Set.univ ∈ P ∧
    (∀ ⦃U : Set X⦄, U ∈ P → Order.IsUpsetRegularOpen U) ∧
    (∀ ⦃U V : Set X⦄, U ∈ P → V ∈ P → U ∩ V ∈ P) ∧
    (∀ ⦃U : Set X⦄, U ∈ P → Order.upsetPseudocompl U ∈ P)

/-- Unfolding characterization of `IsPossibilityFrame P`. -/
@[grind =]
lemma isPossibilityFrame_iff {X : Type*} [Preorder X] {P : Set (Set X)} :
    IsPossibilityFrame P ↔
      Set.univ ∈ P ∧
        (∀ ⦃U : Set X⦄, U ∈ P → Order.IsUpsetRegularOpen U) ∧
        (∀ ⦃U V : Set X⦄, U ∈ P → V ∈ P → U ∩ V ∈ P) ∧
        (∀ ⦃U : Set X⦄, U ∈ P → Order.upsetPseudocompl U ∈ P) := Iff.rfl

section IsPossibilityFrameAPI

variable {X : Type*} [Preorder X] {P : Set (Set X)}

/-- Every possibility frame contains the ambient set $X$. -/
theorem IsPossibilityFrame.univ_mem (hP : IsPossibilityFrame P) : (Set.univ : Set X) ∈ P := hP.1

/-- Every possibility frame contains the empty set $\emptyset = X^*$. -/
theorem IsPossibilityFrame.empty_mem (hP : IsPossibilityFrame P) : (∅ : Set X) ∈ P :=
  Order.upsetPseudocompl_univ (X := X) ▸ hP.2.2.2 hP.1

/-- Every admissible proposition of a possibility frame is upper-set regular open. -/
theorem IsPossibilityFrame.isUpsetRegularOpen (hP : IsPossibilityFrame P) {U : Set X}
    (hU : U ∈ P) : Order.IsUpsetRegularOpen U := hP.2.1 hU

/-- Every admissible proposition of a possibility frame is an upper set. -/
theorem IsPossibilityFrame.isUpperSet (hP : IsPossibilityFrame P) {U : Set X} (hU : U ∈ P) :
    IsUpperSet U := (hP.isUpsetRegularOpen hU).isUpperSet

/-- Admissible propositions of a possibility frame are closed under binary intersections. -/
theorem IsPossibilityFrame.inter_mem (hP : IsPossibilityFrame P) {U V : Set X}
    (hU : U ∈ P) (hV : V ∈ P) : U ∩ V ∈ P := hP.2.2.1 hU hV

/-- Admissible propositions of a possibility frame are closed under `Order.upsetPseudocompl`. -/
theorem IsPossibilityFrame.upsetPseudocompl_mem (hP : IsPossibilityFrame P) {U : Set X}
    (hU : U ∈ P) : Order.upsetPseudocompl U ∈ P := hP.2.2.2 hU

/-- Admissible propositions of a possibility frame are closed under the regularized join
$\mathrm{Int}_\le(\mathrm{Cl}_\le(U \cup V))$. -/
theorem IsPossibilityFrame.upsetInt_upsetCl_union_mem (hP : IsPossibilityFrame P) {U V : Set X}
    (hU : U ∈ P) (hV : V ∈ P) : Order.upsetInt (Order.upsetCl (U ∪ V)) ∈ P := by
  rw [← Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl, Order.upsetPseudocompl_union]
  exact hP.upsetPseudocompl_mem
    (hP.inter_mem (hP.upsetPseudocompl_mem hU) (hP.upsetPseudocompl_mem hV))

end IsPossibilityFrameAPI

/-- On any preordered set $(X, \le)$, the family $\{U \subseteq X \mid U^{**} = U\}$ of all
upper-set regular open subsets forms a possibility frame. -/
theorem isPossibilityFrame_setOf_isUpsetRegularOpen (X : Type*) [Preorder X] :
    IsPossibilityFrame {U : Set X | Order.IsUpsetRegularOpen U} :=
  ⟨Order.isUpsetRegularOpen_univ, fun _ hU ↦ hU, fun _ _ hU hV ↦ hU.inter hV,
    fun _ hU ↦ hU.upsetPseudocompl⟩

/-- A possibility frame on a preordered set $(X, \le)$, given by a family
$P \subseteq \mathcal{P}(X)$ of admissible propositions containing $X$, consisting of upper-set
regular open subsets, and closed under binary intersections and `Order.upsetPseudocompl`. -/
structure PossibilityFrame (X : Type*) [Preorder X] where
  /-- The family $P \subseteq \mathcal{P}(X)$ of admissible propositions of the frame. -/
  admissible : Set (Set X)
  /-- The ambient set $X$ is an admissible proposition. -/
  univ_mem' : Set.univ ∈ admissible
  /-- Every admissible proposition is upper-set regular open ($U^{**} = U$). -/
  isUpsetRegularOpen' : ∀ ⦃U : Set X⦄, U ∈ admissible → Order.IsUpsetRegularOpen U
  /-- Admissible propositions are closed under binary intersections. -/
  inter_mem' : ∀ ⦃U V : Set X⦄, U ∈ admissible → V ∈ admissible → U ∩ V ∈ admissible
  /-- Admissible propositions are closed under upper-set pseudocomplements. -/
  upsetPseudocompl_mem' : ∀ ⦃U : Set X⦄, U ∈ admissible → Order.upsetPseudocompl U ∈ admissible

namespace PossibilityFrame

variable {X : Type*} [Preorder X]

/-- `SetLike` instance viewing a `PossibilityFrame X` as a family of subsets of $X$. -/
instance instSetLike : SetLike (PossibilityFrame X) (Set X) where
  coe F := F.admissible
  coe_injective F G h := by cases F; cases G; congr

/-- The field `PossibilityFrame.admissible` coincides with the `SetLike` coercion. -/
@[simp] lemma admissible_eq_coe (F : PossibilityFrame X) : F.admissible = (F : Set (Set X)) := rfl

/-- Two possibility frames on $(X, \le)$ are equal if and only if they have the same admissible
propositions. -/
@[ext]
theorem ext {F G : PossibilityFrame X} (h : ∀ U : Set X, U ∈ F ↔ U ∈ G) : F = G := SetLike.ext h

/-- Membership in a constructed `PossibilityFrame X` reduces to membership in `P`. -/
@[simp, grind =]
lemma mem_mk {P : Set (Set X)} {h1 : Set.univ ∈ P}
    {h2 : ∀ ⦃U : Set X⦄, U ∈ P → Order.IsUpsetRegularOpen U}
    {h3 : ∀ ⦃U V : Set X⦄, U ∈ P → V ∈ P → U ∩ V ∈ P}
    {h4 : ∀ ⦃U : Set X⦄, U ∈ P → Order.upsetPseudocompl U ∈ P} {U : Set X} :
    U ∈ (⟨P, h1, h2, h3, h4⟩ : PossibilityFrame X) ↔ U ∈ P := Iff.rfl

/-- Bundle a family $P \subseteq \mathcal{P}(X)$ satisfying `IsPossibilityFrame` into a
`PossibilityFrame X`. -/
def _root_.IsPossibilityFrame.toPossibilityFrame {P : Set (Set X)} (hP : IsPossibilityFrame P) :
    PossibilityFrame X where
  admissible := P
  univ_mem' := hP.1
  isUpsetRegularOpen' := hP.2.1
  inter_mem' := hP.2.2.1
  upsetPseudocompl_mem' := hP.2.2.2

/-- Definitional expansion of `IsPossibilityFrame.toPossibilityFrame`. -/
lemma _root_.IsPossibilityFrame.toPossibilityFrame_def {P : Set (Set X)}
    (hP : IsPossibilityFrame P) :
    hP.toPossibilityFrame = ⟨P, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩ := rfl

/-- Coercing `hP.toPossibilityFrame` to `Set (Set X)` returns `P`. -/
@[simp]
lemma coe_toPossibilityFrame {P : Set (Set X)} (hP : IsPossibilityFrame P) :
    (hP.toPossibilityFrame : Set (Set X)) = P := rfl

/-- Membership in `hP.toPossibilityFrame` coincides with membership in `P`. -/
@[simp, grind =]
lemma mem_toPossibilityFrame_iff {P : Set (Set X)} (hP : IsPossibilityFrame P) {U : Set X} :
    U ∈ hP.toPossibilityFrame ↔ U ∈ P := Iff.rfl

/-- The underlying family of admissible propositions of any `PossibilityFrame X` satisfies
`IsPossibilityFrame`. -/
theorem isPossibilityFrame (F : PossibilityFrame X) : IsPossibilityFrame (F : Set (Set X)) :=
  ⟨F.univ_mem', F.isUpsetRegularOpen', F.inter_mem', F.upsetPseudocompl_mem'⟩

/-- Every possibility frame contains the ambient set $X$. -/
@[simp] theorem univ_mem (F : PossibilityFrame X) : (Set.univ : Set X) ∈ F := F.univ_mem'

/-- Every possibility frame contains the empty set $\emptyset = X^*$. -/
@[simp] theorem empty_mem (F : PossibilityFrame X) : (∅ : Set X) ∈ F :=
  F.isPossibilityFrame.empty_mem

/-- Every admissible proposition of a possibility frame is upper-set regular open. -/
theorem isUpsetRegularOpen (F : PossibilityFrame X) {U : Set X} (hU : U ∈ F) :
    Order.IsUpsetRegularOpen U := F.isUpsetRegularOpen' hU

/-- Every admissible proposition of a possibility frame is an upper set. -/
theorem isUpperSet (F : PossibilityFrame X) {U : Set X} (hU : U ∈ F) : IsUpperSet U :=
  (F.isUpsetRegularOpen hU).isUpperSet

/-- Admissible propositions of a possibility frame are closed under binary intersections. -/
theorem inter_mem (F : PossibilityFrame X) {U V : Set X} (hU : U ∈ F) (hV : V ∈ F) :
    U ∩ V ∈ F := F.inter_mem' hU hV

/-- Admissible propositions of a possibility frame are closed under `Order.upsetPseudocompl`. -/
theorem upsetPseudocompl_mem (F : PossibilityFrame X) {U : Set X} (hU : U ∈ F) :
    Order.upsetPseudocompl U ∈ F := F.upsetPseudocompl_mem' hU

/-- Admissible propositions of a possibility frame are closed under the regularized join
$\mathrm{Int}_\le(\mathrm{Cl}_\le(U \cup V))$. -/
theorem upsetInt_upsetCl_union_mem (F : PossibilityFrame X) {U V : Set X}
    (hU : U ∈ F) (hV : V ∈ F) : Order.upsetInt (Order.upsetCl (U ∪ V)) ∈ F :=
  F.isPossibilityFrame.upsetInt_upsetCl_union_mem hU hV

variable (X) in
/-- The full possibility frame $P_{\mathrm{full}}(X)$ on a preordered set $(X, \le)$, consisting of
all upper-set regular open subsets of $X$. -/
def full : PossibilityFrame X :=
  (isPossibilityFrame_setOf_isUpsetRegularOpen X).toPossibilityFrame

/-- Definitional expansion of `PossibilityFrame.full`. -/
lemma full_def : full X = (isPossibilityFrame_setOf_isUpsetRegularOpen X).toPossibilityFrame := rfl

/-- Coercing `PossibilityFrame.full X` to `Set (Set X)` gives all upper-set regular opens. -/
@[simp] lemma coe_full : (full X : Set (Set X)) = {U : Set X | Order.IsUpsetRegularOpen U} := rfl

/-- A subset belongs to `PossibilityFrame.full X` iff it is upper-set regular open. -/
@[simp, grind =] lemma mem_full_iff {U : Set X} : U ∈ full X ↔ Order.IsUpsetRegularOpen U := Iff.rfl

/-- Inclusion partial order on possibility frames on $(X, \le)$. -/
instance instPartialOrder : PartialOrder (PossibilityFrame X) :=
  PartialOrder.ofSetLike (PossibilityFrame X)

/-- `PossibilityFrame.full X` is the top possibility frame under inclusion on $(X, \le)$. -/
instance instOrderTop : OrderTop (PossibilityFrame X) where
  top := full X
  le_top F _ hU := F.isUpsetRegularOpen hU

/-- The top element `⊤ : PossibilityFrame X` equals `PossibilityFrame.full X`. -/
@[simp] lemma top_eq_full : (⊤ : PossibilityFrame X) = full X := rfl

/-- Relative pseudocomplement $U \Rightarrow V = (U \cap V^*)^*$ on admissible propositions of a
possibility frame $F$. -/
def imp {F : PossibilityFrame X} (U V : F) : F :=
  ⟨Order.upsetPseudocompl ((U : Set X) ∩ Order.upsetPseudocompl (V : Set X)),
    F.upsetPseudocompl_mem (F.inter_mem U.2 (F.upsetPseudocompl_mem V.2))⟩

/-- Definitional expansion of `PossibilityFrame.imp`. -/
lemma imp_def {F : PossibilityFrame X} (U V : F) :
    imp U V = ⟨Order.upsetPseudocompl ((U : Set X) ∩ Order.upsetPseudocompl (V : Set X)),
      F.upsetPseudocompl_mem (F.inter_mem U.2 (F.upsetPseudocompl_mem V.2))⟩ := rfl

/-- Coercing `PossibilityFrame.imp U V` to `Set X` yields `(U ∩ V^*)^*`. -/
@[simp, grind =]
lemma coe_imp {F : PossibilityFrame X} (U V : F) :
    (imp U V : Set X) =
      Order.upsetPseudocompl ((U : Set X) ∩ Order.upsetPseudocompl (V : Set X)) := rfl

/-- Heyting residuation law $U \cap V \subseteq W \iff U \subseteq (V \Rightarrow W)$ on admissible
propositions of a possibility frame $F$. -/
theorem subset_imp_iff {F : PossibilityFrame X} {U V W : F} :
    (U : Set X) ∩ (V : Set X) ⊆ (W : Set X) ↔ (U : Set X) ⊆ (imp V W : Set X) := by
  refine ⟨fun h x hx y hxy hyVW ↦ ?_, fun h x hxUV ↦ ?_⟩
  · exact hyVW.2 y le_rfl (h ⟨(F.isUpperSet U.2) hxy hx, hyVW.1⟩)
  · rw [← F.isUpsetRegularOpen W.2]
    exact fun y hxy hyW ↦ h hxUV.1 y hxy ⟨(F.isUpperSet V.2) hxy hxUV.2, hyW⟩

/-- Left inclusion `U ⊆ Order.upsetInt (Order.upsetCl (U ∪ V))` for `PossibilityFrame` joins. -/
lemma le_upsetInt_upsetCl_union_left {F : PossibilityFrame X} (U V : F) :
    (U : Set X) ⊆ Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (V : Set X))) := by
  rw [← Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl]
  exact Set.subset_union_left.trans
    ((F.isUpperSet U.2).union (F.isUpperSet V.2)).subset_upsetPseudocompl_upsetPseudocompl

/-- Right inclusion `V ⊆ Order.upsetInt (Order.upsetCl (U ∪ V))` for `PossibilityFrame` joins. -/
lemma le_upsetInt_upsetCl_union_right {F : PossibilityFrame X} (U V : F) :
    (V : Set X) ⊆ Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (V : Set X))) := by
  rw [← Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl]
  exact Set.subset_union_right.trans
    ((F.isUpperSet U.2).union (F.isUpperSet V.2)).subset_upsetPseudocompl_upsetPseudocompl

/-- Least-upper-bound property for `Order.upsetInt (Order.upsetCl (U ∪ V))` in a possibility
frame. -/
lemma upsetInt_upsetCl_union_subset {F : PossibilityFrame X} {U V W : F}
    (hUW : (U : Set X) ⊆ (W : Set X)) (hVW : (V : Set X) ⊆ (W : Set X)) :
    Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (V : Set X))) ⊆ (W : Set X) := by
  rw [← Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl, ← F.isUpsetRegularOpen W.2]
  exact Order.upsetPseudocompl_anti (Order.upsetPseudocompl_anti (Set.union_subset hUW hVW))

/-- For every possibility frame $F$ on a preordered set $(X, \le)$, the poset of admissible
propositions of $F$ ordered by $\subseteq$ is a Boolean algebra with $\bot = \emptyset$,
$\top = X$, $U \sqcap V = U \cap V$, $U \sqcup V = \mathrm{Int}_\le(\mathrm{Cl}_\le(U \cup V))$,
and $U^c = U^*$. -/
instance instBooleanAlgebra (F : PossibilityFrame X) : BooleanAlgebra F where
  __ := (inferInstance : PartialOrder F)
  bot := ⟨∅, F.empty_mem⟩
  bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, F.univ_mem⟩
  le_top _ _ _ := trivial
  inf U V := ⟨(U : Set X) ∩ (V : Set X), F.inter_mem U.2 V.2⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup U V := ⟨Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (V : Set X))),
    F.upsetInt_upsetCl_union_mem U.2 V.2⟩
  le_sup_left U V _ hx := le_upsetInt_upsetCl_union_left U V hx
  le_sup_right U V _ hx := le_upsetInt_upsetCl_union_right U V hx
  sup_le _ _ _ h₁ h₂ _ hx := upsetInt_upsetCl_union_subset h₁ h₂ hx
  compl U := ⟨Order.upsetPseudocompl (U : Set X), F.upsetPseudocompl_mem U.2⟩
  sdiff U V := ⟨(U : Set X) ∩ Order.upsetPseudocompl (V : Set X),
    F.inter_mem U.2 (F.upsetPseudocompl_mem V.2)⟩
  sdiff_eq _ _ := rfl
  himp := imp
  himp_eq U V := by
    have heq : (imp U V : Set X) =
        Order.upsetInt (Order.upsetCl ((V : Set X) ∪ Order.upsetPseudocompl (U : Set X))) := by
      rw [coe_imp, ← Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl,
        Order.upsetPseudocompl_union, F.isUpsetRegularOpen U.2, Set.inter_comm]
    exact Subtype.ext heq
  inf_compl_le_bot _ x hx := hx.2 x le_rfl hx.1
  top_le_sup_compl U := by
    have huniv : (Set.univ : Set X) ⊆
        Order.upsetInt (Order.upsetCl ((U : Set X) ∪ Order.upsetPseudocompl (U : Set X))) := by
      rw [← Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl,
        Order.upsetPseudocompl_union]
      exact fun _ _ y _ hy ↦ hy.2 y le_rfl hy.1
    exact fun _ hx ↦ huniv hx
  le_sup_inf U V W := by
    let VW : F := ⟨(V : Set X) ∩ (W : Set X), F.inter_mem V.2 W.2⟩
    let Z : F := ⟨Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (VW : Set X))),
      F.upsetInt_upsetCl_union_mem U.2 VW.2⟩
    let UV : F := ⟨Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (V : Set X))),
      F.upsetInt_upsetCl_union_mem U.2 V.2⟩
    let UW : F := ⟨Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (W : Set X))),
      F.upsetInt_upsetCl_union_mem U.2 W.2⟩
    have hsub : (UV : Set X) ∩ (UW : Set X) ⊆ (Z : Set X) := by
      refine (subset_imp_iff (U := UV) (V := UW) (W := Z)).mpr
        (upsetInt_upsetCl_union_subset ?_ ?_)
      · exact subset_imp_iff.mp
          (Set.inter_subset_left.trans (le_upsetInt_upsetCl_union_left U VW))
      · rw [← subset_imp_iff, Set.inter_comm, subset_imp_iff]
        exact upsetInt_upsetCl_union_subset
          (subset_imp_iff.mp (Set.inter_subset_left.trans (le_upsetInt_upsetCl_union_left U VW)))
          (subset_imp_iff.mp
            (Set.inter_comm (W : Set X) (V : Set X) ▸ le_upsetInt_upsetCl_union_right U VW))
    exact fun _ hx ↦ hsub hx

/-- Coercing `⊥ : F` to `Set X` yields `∅`. -/
@[simp] lemma coe_bot (F : PossibilityFrame X) : ((⊥ : F) : Set X) = ∅ := rfl

/-- Coercing `⊤ : F` to `Set X` yields `Set.univ`. -/
@[simp] lemma coe_top (F : PossibilityFrame X) : ((⊤ : F) : Set X) = Set.univ := rfl

/-- Coercing `U ⊓ V` in `F` to `Set X` yields `U ∩ V`. -/
@[simp] lemma coe_inf {F : PossibilityFrame X} (U V : F) :
    ((U ⊓ V : F) : Set X) = (U : Set X) ∩ (V : Set X) := rfl

/-- Coercing `U ⊔ V` in `F` to `Set X` yields `Order.upsetInt (Order.upsetCl (U ∪ V))`. -/
@[simp] lemma coe_sup {F : PossibilityFrame X} (U V : F) :
    ((U ⊔ V : F) : Set X) = Order.upsetInt (Order.upsetCl ((U : Set X) ∪ (V : Set X))) := rfl

/-- The Boolean join $U \sqcup V$ in a possibility frame $F$ also equals the double upper-set
pseudocomplement $(U \cup V)^{**}$. -/
theorem coe_sup_eq_upsetPseudocompl {F : PossibilityFrame X} (U V : F) :
    ((U ⊔ V : F) : Set X) =
      Order.upsetPseudocompl (Order.upsetPseudocompl ((U : Set X) ∪ (V : Set X))) :=
  (Order.upsetPseudocompl_upsetPseudocompl_eq_upsetInt_upsetCl ((U : Set X) ∪ (V : Set X))).symm

/-- Coercing `Uᶜ` in `F` to `Set X` yields `Order.upsetPseudocompl U`. -/
@[simp] lemma coe_compl {F : PossibilityFrame X} (U : F) :
    ((Uᶜ : F) : Set X) = Order.upsetPseudocompl (U : Set X) := rfl

/-- Coercing `U \ V` in `F` to `Set X` yields `U ∩ Order.upsetPseudocompl V`. -/
@[simp] lemma coe_sdiff {F : PossibilityFrame X} (U V : F) :
    ((U \ V : F) : Set X) = (U : Set X) ∩ Order.upsetPseudocompl (V : Set X) := rfl

/-- Coercing `U ⇨ V` in `F` to `Set X` yields `Order.upsetPseudocompl (U ∩ V^*)`. -/
@[simp] lemma coe_himp {F : PossibilityFrame X} (U V : F) :
    ((U ⇨ V : F) : Set X) =
      Order.upsetPseudocompl ((U : Set X) ∩ Order.upsetPseudocompl (V : Set X)) := rfl

end PossibilityFrame

end PossibilityFrames

section SpecializationBridges

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Preimage along `Specialization.ofEquiv` intertwines `TopologicalSpace.specInt` on $X$ with
`Order.upsetInt` on `Specialization X`. -/
theorem ofEquiv_preimage_specInt (U : Set X) :
    Specialization.ofEquiv ⁻¹' specInt U = Order.upsetInt (Specialization.ofEquiv ⁻¹' U) := by
  ext a; simp only [Set.mem_preimage, mem_specInt_iff, Order.mem_upsetInt_iff]
  refine ⟨fun h b hab ↦ h (Specialization.ofEquiv b)
      (Specialization.ofEquiv_specializes_ofEquiv.mpr hab), fun h y hyx ↦ ?_⟩
  have hyx' : Specialization.ofEquiv (Specialization.toEquiv y) ⤳ Specialization.ofEquiv a := hyx
  simpa only [Specialization.ofEquiv_toEquiv] using
    h (Specialization.toEquiv y) (Specialization.ofEquiv_specializes_ofEquiv.mp hyx')

/-- Preimage along `Specialization.ofEquiv` intertwines `TopologicalSpace.specCl` on $X$ with
`Order.upsetCl` on `Specialization X`. -/
theorem ofEquiv_preimage_specCl (U : Set X) :
    Specialization.ofEquiv ⁻¹' specCl U = Order.upsetCl (Specialization.ofEquiv ⁻¹' U) := by
  ext a; simp only [Set.mem_preimage, mem_specCl_iff, Order.mem_upsetCl_iff]
  refine ⟨fun ⟨y, hy, hyU⟩ ↦ ⟨Specialization.toEquiv y, ?_, by simpa using hyU⟩,
    fun ⟨b, hab, hbU⟩ ↦ ⟨Specialization.ofEquiv b,
      Specialization.ofEquiv_specializes_ofEquiv.mpr hab, hbU⟩⟩
  have hy' : Specialization.ofEquiv (Specialization.toEquiv y) ⤳ Specialization.ofEquiv a := hy
  exact Specialization.ofEquiv_specializes_ofEquiv.mp hy'

/-- Preimage along `Specialization.ofEquiv` intertwines `TopologicalSpace.specCompl` on $X$ with
`Order.upsetPseudocompl` on `Specialization X`. -/
theorem ofEquiv_preimage_specCompl (U : Set X) :
    Specialization.ofEquiv ⁻¹' specCompl U =
      Order.upsetPseudocompl (Specialization.ofEquiv ⁻¹' U) := by
  rw [specCompl_eq_specInt_compl, ofEquiv_preimage_specInt]; rfl

/-- Preimage along `Specialization.toEquiv` intertwines `Order.upsetInt` on `Specialization X`
with `TopologicalSpace.specInt` on $X$. -/
theorem toEquiv_preimage_upsetInt (V : Set (Specialization X)) :
    Specialization.toEquiv ⁻¹' Order.upsetInt V = specInt (Specialization.toEquiv ⁻¹' V) := by
  have hV : V = Specialization.ofEquiv ⁻¹' (Specialization.toEquiv ⁻¹' V) := by ext; simp
  conv_lhs => rw [hV, ← ofEquiv_preimage_specInt]
  ext; simp

/-- Preimage along `Specialization.toEquiv` intertwines `Order.upsetCl` on `Specialization X`
with `TopologicalSpace.specCl` on $X$. -/
theorem toEquiv_preimage_upsetCl (V : Set (Specialization X)) :
    Specialization.toEquiv ⁻¹' Order.upsetCl V = specCl (Specialization.toEquiv ⁻¹' V) := by
  have hV : V = Specialization.ofEquiv ⁻¹' (Specialization.toEquiv ⁻¹' V) := by ext; simp
  conv_lhs => rw [hV, ← ofEquiv_preimage_specCl]
  ext; simp

/-- Preimage along `Specialization.toEquiv` intertwines `Order.upsetPseudocompl` on
`Specialization X` with `TopologicalSpace.specCompl` on $X$. -/
theorem toEquiv_preimage_upsetPseudocompl (V : Set (Specialization X)) :
    Specialization.toEquiv ⁻¹' Order.upsetPseudocompl V =
      specCompl (Specialization.toEquiv ⁻¹' V) := by
  have hV : V = Specialization.ofEquiv ⁻¹' (Specialization.toEquiv ⁻¹' V) := by ext; simp
  conv_lhs => rw [hV, ← ofEquiv_preimage_specCompl]
  ext; simp

/-- A subset $U \subseteq X$ satisfies `TopologicalSpace.IsSpecRegularOpen U` if and only if its
preimage on `Specialization X` satisfies `Order.IsUpsetRegularOpen`. -/
theorem isUpsetRegularOpen_ofEquiv_preimage_iff {U : Set X} :
    Order.IsUpsetRegularOpen (Specialization.ofEquiv ⁻¹' U) ↔ IsSpecRegularOpen U := by
  rw [Order.isUpsetRegularOpen_iff, ← ofEquiv_preimage_specCompl, ← ofEquiv_preimage_specCompl,
    isSpecRegularOpen_iff]
  refine ⟨fun h ↦ Set.ext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using Set.ext_iff.mp h (Specialization.toEquiv x)

/-- A subset $V \subseteq \mathrm{Specialization}(X)$ satisfies `Order.IsUpsetRegularOpen V` if and
only if its preimage on $X$ satisfies `TopologicalSpace.IsSpecRegularOpen`. -/
theorem isSpecRegularOpen_toEquiv_preimage_iff {V : Set (Specialization X)} :
    IsSpecRegularOpen (Specialization.toEquiv ⁻¹' V) ↔ Order.IsUpsetRegularOpen V := by
  rw [← isUpsetRegularOpen_ofEquiv_preimage_iff]
  have hV : Specialization.ofEquiv ⁻¹' (Specialization.toEquiv ⁻¹' V) = V := by ext; simp
  rw [hV]

end TopologicalSpace

namespace UVSpace

open TopologicalSpace

variable (X : Type*) [TopologicalSpace X] [UVSpace X]

/-- Every upper Vietoris space $X$ induces a canonical possibility frame $P_X$ on its
specialization poset `Specialization X` whose admissible propositions are the subsets whose
preimage on $X$ belongs to `TopologicalSpace.IsCoReg`. -/
def toPossibilityFrame : PossibilityFrame (Specialization X) where
  admissible := {V : Set (Specialization X) | IsCoReg (Specialization.toEquiv ⁻¹' V)}
  univ_mem' := isCoReg_univ
  isUpsetRegularOpen' _ hV := isSpecRegularOpen_toEquiv_preimage_iff.mp hV.2.2
  inter_mem' _ _ hU hV := UVSpace.inter_isCoReg hU hV
  upsetPseudocompl_mem' V hV :=
    Set.mem_ofPred.mpr ((toEquiv_preimage_upsetPseudocompl V).symm ▸ UVSpace.specCompl_isCoReg hV)

/-- Definitional expansion of `UVSpace.toPossibilityFrame`. -/
lemma toPossibilityFrame_def :
    toPossibilityFrame X =
      ⟨{V : Set (Specialization X) | IsCoReg (Specialization.toEquiv ⁻¹' V)},
        isCoReg_univ,
        fun _ hV ↦ isSpecRegularOpen_toEquiv_preimage_iff.mp hV.2.2,
        fun _ _ hU hV ↦ UVSpace.inter_isCoReg hU hV,
        fun V hV ↦ Set.mem_ofPred.mpr
          ((toEquiv_preimage_upsetPseudocompl V).symm ▸ UVSpace.specCompl_isCoReg hV)⟩ := rfl

/-- Coercing `UVSpace.toPossibilityFrame X` to `Set (Set (Specialization X))` yields the subsets
whose preimages on $X$ satisfy `TopologicalSpace.IsCoReg`. -/
@[simp]
lemma coe_toPossibilityFrame :
    (toPossibilityFrame X : Set (Set (Specialization X))) =
      {V : Set (Specialization X) | IsCoReg (Specialization.toEquiv ⁻¹' V)} := rfl

variable {X} in
/-- A subset of `Specialization X` belongs to `UVSpace.toPossibilityFrame X` iff its preimage on
$X$ satisfies `TopologicalSpace.IsCoReg`. -/
@[simp, grind =]
lemma mem_toPossibilityFrame_iff {V : Set (Specialization X)} :
    V ∈ toPossibilityFrame X ↔ IsCoReg (Specialization.toEquiv ⁻¹' V) := Iff.rfl

/-- The admissible propositions of `UVSpace.toPossibilityFrame X` are precisely the images under
`Specialization.ofEquiv ⁻¹'` of compact specialization-regular open subsets `CoReg X`. -/
theorem coe_toPossibilityFrame_eq_range :
    (toPossibilityFrame X : Set (Set (Specialization X))) =
      Set.range (fun U : CoReg X ↦ Specialization.ofEquiv ⁻¹' (U : Set X)) := by
  ext V
  refine ⟨fun hV ↦
    ⟨CoReg.mk (Specialization.toEquiv ⁻¹' V) (mem_toPossibilityFrame_iff.mp hV), ?_⟩, ?_⟩
  · dsimp only; rw [CoReg.coe_mk]; ext; simp
  · rintro ⟨U, rfl⟩
    have hEq :
        Specialization.toEquiv ⁻¹' (Specialization.ofEquiv ⁻¹' (U : Set X)) = (U : Set X) := by
      ext; simp
    exact mem_toPossibilityFrame_iff.mpr (hEq ▸ U.isCoReg)

/-- Canonical order isomorphism (and hence Boolean algebra isomorphism) between
`TopologicalSpace.CoReg X` on an upper Vietoris space $X$ and the admissible-proposition Boolean
algebra of `UVSpace.toPossibilityFrame X` on `Specialization X`. -/
def coRegOrderIsoPossibilityFrame : CoReg X ≃o toPossibilityFrame X where
  toFun U := ⟨Specialization.ofEquiv ⁻¹' (U : Set X), by
    have hEq :
        Specialization.toEquiv ⁻¹' (Specialization.ofEquiv ⁻¹' (U : Set X)) = (U : Set X) := by
      ext; simp
    exact mem_toPossibilityFrame_iff.mpr (hEq ▸ U.isCoReg)⟩
  invFun V := CoReg.mk (Specialization.toEquiv ⁻¹' (V : Set (Specialization X)))
    (mem_toPossibilityFrame_iff.mp V.2)
  left_inv U := CoReg.ext fun x ↦ by dsimp only; rw [CoReg.mem_mk]; simp
  right_inv V := Subtype.ext (by dsimp only; rw [CoReg.coe_mk]; ext; simp)
  map_rel_iff' {U W} := by
    refine ⟨fun h x hx ↦ ?_, fun h a ha ↦ h ha⟩
    have ha : Specialization.toEquiv x ∈ Specialization.ofEquiv ⁻¹' (U : Set X) := by
      simpa using hx
    simpa using h ha

/-- Coercing `coRegOrderIsoPossibilityFrame X U` to `Set (Specialization X)` yields the preimage of
`U` under `Specialization.ofEquiv`. -/
@[simp]
lemma coe_coRegOrderIsoPossibilityFrame_apply (U : CoReg X) :
    ((coRegOrderIsoPossibilityFrame X U : toPossibilityFrame X) : Set (Specialization X)) =
      Specialization.ofEquiv ⁻¹' (U : Set X) := rfl

/-- Coercing `(coRegOrderIsoPossibilityFrame X).symm V` to `Set X` yields the preimage of `V`
under `Specialization.toEquiv`. -/
@[simp]
lemma coe_coRegOrderIsoPossibilityFrame_symm_apply (V : toPossibilityFrame X) :
    ((coRegOrderIsoPossibilityFrame X).symm V : Set X) =
      Specialization.toEquiv ⁻¹' (V : Set (Specialization X)) := rfl

/-- Membership in `(coRegOrderIsoPossibilityFrame X).symm V` holds iff `Specialization.toEquiv x`
belongs to `V`. -/
@[simp, grind =]
lemma mem_coRegOrderIsoPossibilityFrame_symm_apply_iff (V : toPossibilityFrame X) (x : X) :
    x ∈ (coRegOrderIsoPossibilityFrame X).symm V ↔
      Specialization.toEquiv x ∈ (V : Set (Specialization X)) := Iff.rfl

end UVSpace

end SpecializationBridges

section Witnesses

private lemma properSubFin2_ne_univ (i : Fin 2) : ({i} : Set (Fin 2)) ≠ Set.univ := fun h ↦ by
  have hmem : (1 - i) ∈ ({i} : Set (Fin 2)) := h ▸ trivial
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp at hmem

private lemma upsetPseudocompl_hasMem_fin2 (i : Fin 2) :
    Order.upsetPseudocompl {s : {s : Set (Fin 2) // s ≠ Set.univ} | i ∈ s.1} =
      {s : {s : Set (Fin 2) // s ≠ Set.univ} | (1 - i) ∈ s.1} := by
  ext s
  refine ⟨fun hs ↦ ?_, fun hs t hst hti ↦ t.2 (Set.eq_univ_of_forall fun k ↦ ?_)⟩
  · by_contra hni
    have hsle : s.1 ⊆ {i} := fun k hk ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · rfl
      · exact False.elim (hni hk)
      · exact False.elim (hni hk)
      · rfl
    exact hs ⟨{i}, properSubFin2_ne_univ i⟩ hsle rfl
  · have h1 : (1 - i) ∈ t.1 := hst hs
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact hti
    · exact h1
    · exact h1
    · exact hti

/-- Positive non-vacuity witness for `Order.IsUpsetRegularOpen`: on the nontrivial non-discrete
poset of proper subsets of $\mathrm{Fin}\;2$, the set of proper subsets containing $0$ is a
nonempty proper upper-set regular open subset. -/
theorem exists_nontrivial_isUpsetRegularOpen :
    ∃ (X : Type) (_ : PartialOrder X),
      Nontrivial X ∧ (∃ x y : X, x < y) ∧
        ∃ U : Set X, U.Nonempty ∧ U ≠ Set.univ ∧ Order.IsUpsetRegularOpen U := by
  let X := {s : Set (Fin 2) // s ≠ Set.univ}
  let sEmpty : X := ⟨∅, fun h ↦ Set.notMem_empty (0 : Fin 2) (h ▸ trivial)⟩
  let s0 : X := ⟨{(0 : Fin 2)}, properSubFin2_ne_univ 0⟩
  let s1 : X := ⟨{(1 : Fin 2)}, properSubFin2_ne_univ 1⟩
  have hlt : sEmpty < s0 :=
    lt_of_le_of_ne (Set.empty_subset _) fun h ↦ by
      have hEq : (∅ : Set (Fin 2)) = {(0 : Fin 2)} := congrArg Subtype.val h
      exact Set.notMem_empty (0 : Fin 2) (hEq.symm ▸ Set.mem_singleton 0)
  have hnt : Nontrivial X := ⟨⟨sEmpty, s0, hlt.ne⟩⟩
  let U : Set X := {s : X | (0 : Fin 2) ∈ s.1}
  have hUne : U.Nonempty := ⟨s0, Set.mem_singleton (0 : Fin 2)⟩
  have hUuniv : U ≠ Set.univ := fun h ↦ by
    have hs1 : s1 ∈ U := h ▸ trivial; simp [U, s1] at hs1
  have hUreg : Order.IsUpsetRegularOpen U := by
    rw [Order.isUpsetRegularOpen_iff, upsetPseudocompl_hasMem_fin2 0,
      upsetPseudocompl_hasMem_fin2 (1 - 0)]; rfl
  exact ⟨X, inferInstance, hnt, ⟨sEmpty, s0, hlt⟩, U, hUne, hUuniv, hUreg⟩

/-- Negative non-tautology witness for `Order.IsUpsetRegularOpen`: on the two-element chain
$\mathrm{Fin}\;2$, the singleton $\{1\}$ is a nonempty proper upper set failing
`Order.IsUpsetRegularOpen` because $\{1\}^* = \emptyset$ and $\{1\}^{**} = \mathrm{univ}$. -/
theorem exists_nontrivial_not_isUpsetRegularOpen :
    ∃ (X : Type) (_ : PartialOrder X),
      Nontrivial X ∧
        ∃ U : Set X,
          U.Nonempty ∧ U ≠ Set.univ ∧ IsUpperSet U ∧ ¬ Order.IsUpsetRegularOpen U := by
  let U : Set (Fin 2) := {(1 : Fin 2)}
  have hUne : U.Nonempty := ⟨1, rfl⟩
  have hUuniv : U ≠ Set.univ := properSubFin2_ne_univ 1
  have hUup : IsUpperSet U := fun x y hxy hx ↦ by
    have hx1 : x = 1 := Set.mem_singleton_iff.mp hx; subst hx1
    exact Set.mem_singleton_iff.mpr (le_antisymm (Fin.le_last y) hxy)
  have hnotreg : ¬ Order.IsUpsetRegularOpen U := fun hreg ↦ by
    have hc : Order.upsetPseudocompl U = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx 1 (Fin.le_last x) rfl
    rw [Order.isUpsetRegularOpen_iff, hc, Order.upsetPseudocompl_empty] at hreg
    exact hUuniv hreg.symm
  exact ⟨Fin 2, inferInstance, inferInstance, U, hUne, hUuniv, hUup, hnotreg⟩

/-- Positive non-vacuity witness for `IsPossibilityFrame` on the nontrivial poset of proper subsets
of $\mathrm{Fin}\;2$, admitting a nonempty proper admissible proposition. -/
theorem exists_nontrivial_isPossibilityFrame :
    ∃ (X : Type) (_ : PartialOrder X),
      Nontrivial X ∧
        ∃ (P : Set (Set X)) (U : Set X),
          U.Nonempty ∧ U ≠ Set.univ ∧ U ∈ P ∧ IsPossibilityFrame P := by
  let X := {s : Set (Fin 2) // s ≠ Set.univ}
  let s0 : X := ⟨{(0 : Fin 2)}, properSubFin2_ne_univ 0⟩
  let s1 : X := ⟨{(1 : Fin 2)}, properSubFin2_ne_univ 1⟩
  have hnt : Nontrivial X := ⟨⟨s0, s1, fun h ↦ by
    have hEq : ({(0 : Fin 2)} : Set (Fin 2)) = {(1 : Fin 2)} := congrArg Subtype.val h
    have h01 : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Set (Fin 2)) := hEq ▸ Set.mem_singleton (0 : Fin 2)
    simp at h01⟩⟩
  let U : Set X := {s : X | (0 : Fin 2) ∈ s.1}
  have hUne : U.Nonempty := ⟨s0, Set.mem_singleton (0 : Fin 2)⟩
  have hUuniv : U ≠ Set.univ := fun h ↦ by
    have hs1 : s1 ∈ U := h ▸ trivial; simp [U, s1] at hs1
  have hUreg : Order.IsUpsetRegularOpen U := by
    rw [Order.isUpsetRegularOpen_iff, upsetPseudocompl_hasMem_fin2 0,
      upsetPseudocompl_hasMem_fin2 (1 - 0)]; rfl
  exact ⟨X, inferInstance, hnt, {W : Set X | Order.IsUpsetRegularOpen W}, U, hUne, hUuniv, hUreg,
    isPossibilityFrame_setOf_isUpsetRegularOpen X⟩

/-- Negative non-tautology witness for `IsPossibilityFrame`: on $\mathrm{Fin}\;2$, the singleton
family $\{\mathrm{univ}\}$ contains `Set.univ`, consists of upper-set regular open subsets, and is
closed under binary intersections, yet fails closure under `Order.upsetPseudocompl`. -/
theorem exists_nontrivial_not_isPossibilityFrame :
    ∃ (X : Type) (_ : PartialOrder X),
      Nontrivial X ∧
        ∃ P : Set (Set X),
          Set.univ ∈ P ∧
            (∀ ⦃U : Set X⦄, U ∈ P → Order.IsUpsetRegularOpen U) ∧
            (∀ ⦃U V : Set X⦄, U ∈ P → V ∈ P → U ∩ V ∈ P) ∧
            ¬ IsPossibilityFrame P := by
  refine ⟨Fin 2, inferInstance, inferInstance, {(Set.univ : Set (Fin 2))}, Set.mem_singleton _,
    ?_, ?_, fun hP ↦ ?_⟩
  · intro U hU; rw [Set.mem_singleton_iff.mp hU]; exact Order.isUpsetRegularOpen_univ
  · intro U V hU hV
    rw [Set.mem_singleton_iff.mp hU, Set.mem_singleton_iff.mp hV, Set.univ_inter]
    exact Set.mem_singleton _
  · have hempty : (∅ : Set (Fin 2)) = Set.univ := Set.mem_singleton_iff.mp hP.empty_mem
    exact Set.notMem_empty (0 : Fin 2) (hempty ▸ trivial)

end Witnesses
