/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.GroupTheory.GroupAction.FixingSubgroup

/-!
# Action Supports, Rigid Stabilizers, and Higman–Epstein Simplicity

This module develops moved-point sets, closed topological action supports, rigid stabilizers of
subsets under group actions, Higman's double-commutator identity, and the
Anderson–Epstein–Banyaga simplicity criteria for transformation groups via global displacement
and fragmented bases. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MulAction.movedPoints`: the moved-point set $\{x \in X \mid g \cdot x \neq x\}$ of
  an element $g \in G$ acting on $X$.
- `PaperLib.MulAction.closedActionSupport`: the closed topological action support
  $\overline{\{x \in X \mid g \cdot x \neq x\}}$ of $g \in G$ acting on a topological space $X$.
- `PaperLib.MulAction.rigidStabilizer`: the rigid stabilizer subgroup of elements $g \in G$ whose
  moved-point set is contained in $U \subseteq X$.

## Main results

- `PaperLib.MulAction.faithfulSMul_iff_movedPoints_eq_empty`,
  `PaperLib.MulAction.movedPoints_conj`, `PaperLib.MulAction.smul_movedPoints_self`,
  `PaperLib.MulAction.movedPoints_commutator_subset`,
  `PaperLib.MulAction.commute_of_disjoint_movedPoints`,
  `PaperLib.MulAction.isOpen_movedPoints`:
  faithfulness characterization, conjugation and self-translation equivariance, commutator support
  bound, disjoint-support commutativity, and openness on Hausdorff spaces.
- `PaperLib.MulAction.closedActionSupport_eq_empty_iff_movedPoints`,
  `PaperLib.MulAction.closedActionSupport_mul_subset`,
  `PaperLib.MulAction.closedActionSupport_conj`,
  `PaperLib.MulAction.smul_closedActionSupport_self`,
  `PaperLib.MulAction.closedActionSupport_commutator_subset`,
  `PaperLib.MulAction.apply_eq_self_of_notMem_closedActionSupport`,
  `PaperLib.MulAction.commute_of_disjoint_closedActionSupport`:
  product and commutator bounds, conjugation and self-translation equivariance under continuous
  actions, and disjoint-support commutativity for closed topological action supports.
- `PaperLib.MulAction.rigidStabilizer_eq_fixingSubgroup_compl`,
  `PaperLib.MulAction.map_conj_rigidStabilizer`,
  `PaperLib.MulAction.commute_of_mem_rigidStabilizer_of_disjoint`,
  `PaperLib.MulAction.commutator_rigidStabilizer_eq_bot_of_disjoint`:
  identification with `fixingSubgroup G Uᶜ`, conjugation transport, and commutativity over
  disjoint subsets.
- `PaperLib.MulAction.higman_double_commutator`,
  `PaperLib.MulAction.commutator_rigidStabilizer_le_of_disjoint_smul`,
  `PaperLib.MulAction.commutator_rigidStabilizer_le_of_smul_subset_disjoint`,
  `PaperLib.MulAction.exists_disjoint_smul_isOpen_of_t2Space`:
  Higman's double-commutator identity
  $\lbrack\lbrack u, g \rbrack, v\rbrack = \lbrack u, v\rbrack$
  whenever $g \cdot \mathrm{movedPoints}_X(u)$ is disjoint from $\mathrm{movedPoints}_X(v)$,
  absorption of derived rigid stabilizers into normal subgroups displacing a support neighborhood,
  and disjointly displaced open neighborhoods on Hausdorff spaces.
- `PaperLib.MulAction.commutator_le_of_higman_displacement`,
  `PaperLib.MulAction.isSimpleGroup_iff_isPerfect_of_higman_displacement`,
  `PaperLib.MulAction.isPerfect_of_fragmented_basis`,
  `PaperLib.MulAction.nontrivial_iff_exists_not_isMulCommutative_rigidStabilizer`,
  `PaperLib.MulAction.isSimpleGroup_of_fragmented_basis`,
  `PaperLib.MulAction.eq_top_of_normal_of_fragmented_open_compression`,
  `PaperLib.MulAction.isSimpleGroup_iff_nontrivial_of_fragmented_open_compression`,
  `PaperLib.MulAction.isSimpleGroup_iff_exists_not_isMulCommutative_rigidStabilizer`,
  `PaperLib.MulAction.isSimpleGroup_iff_nontrivial_of_isTopologicalBasis`:
  Higman's normal subgroup theorem and simplicity equivalence with perfection, perfection and
  non-abelian rigid-stabilizer characterizations under fragmented derived generation, and
  Anderson–Epstein–Banyaga simplicity under open or topological-basis compression on Hausdorff
  spaces.
- `PaperLib.MulAction.movedPoints_swap`,
  `PaperLib.MulAction.swap_zero_one_mem_rigidStabilizer_int`,
  `PaperLib.MulAction.swap_zero_one_notMem_rigidStabilizer_int`,
  `PaperLib.MulAction.disjoint_addRight_movedPoints_swap_int`,
  `PaperLib.MulAction.higman_double_commutator_swap_int`,
  `PaperLib.MulAction.commutatorElement_swap_zero_one_two_ne_one`:
  concrete non-vacuity and non-tautology witnesses on `Equiv.Perm ℤ`.

## References

- R. D. Anderson, *The Algebraic Simplicity of Certain Groups of Homeomorphisms*, American
  Journal of Mathematics, Vol. 80, No. 4 (1958), 955, doi:10.2307/2372842.
- D. B. A. Epstein, *The simplicity of certain groups of homeomorphisms*, Compositio Mathematica,
  Vol. 22, No. 2 (1970), 165–173.
- John D. Dixon and Brian Mortimer, *Permutation Groups*, Springer New York, 1996,
  doi:10.1007/978-1-4612-0731-3, ISBN 9781461268857.
- Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Springer US, 1997,
  doi:10.1007/978-1-4757-6800-8, ISBN 9781441947741.
- Sang-hyun Kim and Thomas Koberda, *Structure and Regularity of Group Actions on One-Manifolds*,
  Springer International Publishing, 2021, doi:10.1007/978-3-030-89006-3, ISBN 9783030890056.

## Tags

moved points, action support, rigid stabilizer, Higman double commutator, simple group
-/

public section

namespace PaperLib

namespace MulAction

open scoped Pointwise commutatorElement

/-! ### Moved-point sets -/

section MovedPointsSMul

/-- The *moved-point set* of an element $g$ acting on $X$, consisting of all points $x \in X$ such
that $g \cdot x \neq x$. -/
def movedPoints (X : Type*) {G : Type*} [SMul G X] (g : G) : Set X :=
  {x : X | g • x ≠ x}

/-- Explicit set-builder unfolding of `movedPoints`. -/
theorem movedPoints_def (X : Type*) {G : Type*} [SMul G X] (g : G) :
    movedPoints X g = {x : X | g • x ≠ x} := by
  rfl

/-- A point $x \in X$ belongs to `movedPoints X g` if and only if $g \cdot x \neq x$. -/
@[simp, grind =]
theorem mem_movedPoints {X G : Type*} [SMul G X] {g : G} {x : X} :
    x ∈ movedPoints X g ↔ g • x ≠ x :=
  Iff.rfl

/-- A point $x \in X$ does not belong to `movedPoints X g` if and only if $g$ fixes $x$. -/
theorem notMem_movedPoints {X G : Type*} [SMul G X] {g : G} {x : X} :
    x ∉ movedPoints X g ↔ g • x = x :=
  not_ne_iff

end MovedPointsSMul

section MovedPointsMonoid

variable {X G : Type*} [Monoid G] [MulAction G X]

/-- The identity element of a monoid action moves no points. -/
@[simp]
theorem movedPoints_one : movedPoints X (1 : G) = ∅ := by
  ext x
  simp

/-- Under a monoid action, the moved-point set of a product is contained in the union of the
moved-point sets of the factors. -/
theorem movedPoints_mul_subset (g h : G) :
    movedPoints X (g * h) ⊆ movedPoints X g ∪ movedPoints X h := by
  intro x hx
  rw [Set.mem_union]
  by_contra! hmem
  exact hx (by rw [mul_smul, notMem_movedPoints.mp hmem.2, notMem_movedPoints.mp hmem.1])

end MovedPointsMonoid

section MovedPointsFaithfulMonoid

variable {X G : Type*} [Monoid G] [MulAction G X] [FaithfulSMul G X]

/-- For a faithful monoid action, the moved-point set of $g$ is empty if and only if $g = 1$. -/
@[simp]
theorem movedPoints_eq_empty_iff {g : G} : movedPoints X g = ∅ ↔ g = 1 := by
  constructor
  · intro h
    refine eq_of_smul_eq_smul (α := X) fun x ↦ ?_
    rw [one_smul]
    exact notMem_movedPoints.mp (h ▸ Set.notMem_empty x)
  · rintro rfl
    exact movedPoints_one

/-- For a faithful monoid action, the moved-point set of $g$ is nonempty if and only if
$g \neq 1$. -/
theorem movedPoints_nonempty_iff {g : G} : (movedPoints X g).Nonempty ↔ g ≠ 1 :=
  Set.nonempty_iff_ne_empty.trans (movedPoints_eq_empty_iff (X := X)).not

end MovedPointsFaithfulMonoid

section MovedPointsGroup

variable {X G : Type*} [Group G] [MulAction G X]

/-- A group action of $G$ on $X$ is faithful if and only if every $g \in G$ satisfies
`movedPoints X g = ∅ ↔ g = 1`. -/
theorem faithfulSMul_iff_movedPoints_eq_empty :
    FaithfulSMul G X ↔ ∀ g : G, movedPoints X g = ∅ ↔ g = 1 :=
  ⟨fun _ _ ↦ movedPoints_eq_empty_iff, fun h ↦ faithfulSMul_iff.mpr fun g hg ↦
    (h g).mp (Set.eq_empty_iff_forall_notMem.mpr fun x ↦ notMem_movedPoints.mpr (hg x))⟩

/-- Under a group action, $g^{-1}$ and $g$ have the same moved-point set. -/
@[simp]
theorem movedPoints_inv (g : G) : movedPoints X g⁻¹ = movedPoints X g := by
  ext x
  rw [mem_movedPoints, mem_movedPoints, ne_eq, ne_eq, inv_smul_eq_iff, eq_comm]

/-- Under a group action, the moved-point set of $g$ is preserved by the action of $g$. -/
theorem smul_mem_movedPoints {g : G} {x : X} (hx : x ∈ movedPoints X g) :
    g • x ∈ movedPoints X g := by
  rw [mem_movedPoints, ne_eq, smul_left_cancel_iff]
  exact hx

/-- Under a group action, the moved-point set of a conjugate $g h g^{-1}$ is the $g$-translate of
the moved-point set of $h$. -/
@[simp]
theorem movedPoints_conj (g h : G) : movedPoints X (g * h * g⁻¹) = g • movedPoints X h := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_movedPoints, mem_movedPoints, mul_smul, mul_smul,
    ne_eq, smul_eq_iff_eq_inv_smul]

/-- Under a group action, the moved-point set of $g$ is invariant under left translation by $g$. -/
@[simp]
theorem smul_movedPoints_self (g : G) : g • movedPoints X g = movedPoints X g := by
  rw [← movedPoints_conj, mul_inv_cancel_right]

/-- Under a group action, the moved-point set of a commutator $\lbrack g, h \rbrack$ is contained
in $(\mathrm{movedPoints}_X(g) \cup h \cdot \mathrm{movedPoints}_X(g)) \cap
(\mathrm{movedPoints}_X(h) \cup g \cdot \mathrm{movedPoints}_X(h))$. -/
theorem movedPoints_commutator_subset (g h : G) :
    movedPoints X ⁅g, h⁆ ⊆
      (movedPoints X g ∪ h • movedPoints X g) ∩ (movedPoints X h ∪ g • movedPoints X h) := by
  refine Set.subset_inter ?_ ?_
  · have hleft : ⁅g, h⁆ = g * (h * g⁻¹ * h⁻¹) := by simp [commutatorElement_def, mul_assoc]
    simpa only [hleft, movedPoints_conj, movedPoints_inv] using
      movedPoints_mul_subset g (h * g⁻¹ * h⁻¹)
  · have hright : ⁅g, h⁆ = g * h * g⁻¹ * h⁻¹ := commutatorElement_def g h
    simpa only [hright, movedPoints_conj, movedPoints_inv, Set.union_comm] using
      movedPoints_mul_subset (g * h * g⁻¹) h⁻¹

end MovedPointsGroup

section MovedPointsFaithfulGroup

variable {X G : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]

/-- Under a faithful group action, elements with disjoint moved-point sets commute. -/
theorem commute_of_disjoint_movedPoints {g h : G}
    (hdisj : Disjoint (movedPoints X g) (movedPoints X h)) : Commute g h := by
  have hg : h • movedPoints X g ⊆ movedPoints X g := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    rwa [notMem_movedPoints.mp (Set.disjoint_left.mp hdisj hy)]
  have hh : g • movedPoints X h ⊆ movedPoints X h := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    rwa [notMem_movedPoints.mp (Set.disjoint_right.mp hdisj hy)]
  have hempty : movedPoints X ⁅g, h⁆ = ∅ := by
    rw [← Set.subset_empty_iff, ← hdisj.inter_eq]
    exact (movedPoints_commutator_subset g h).trans
      (Set.inter_subset_inter
        (Set.union_subset Set.Subset.rfl hg) (Set.union_subset Set.Subset.rfl hh))
  exact commutatorElement_eq_one_iff_commute.mp ((movedPoints_eq_empty_iff (X := X)).mp hempty)

end MovedPointsFaithfulGroup

section MovedPointsTopology

/-- On a Hausdorff space $X$, if the action of $g$ is continuous, then `movedPoints X g` is open. -/
theorem isOpen_movedPoints {X G : Type*} [TopologicalSpace X] [T2Space X] [SMul G X]
    [ContinuousConstSMul G X] (g : G) : IsOpen (movedPoints X g) :=
  isOpen_ne_fun (continuous_const_smul g) continuous_id

end MovedPointsTopology

/-! ### Closed topological action support -/

section ClosedActionSupportSMul

/-- The *closed topological action support* of an element $g$ acting on a topological space $X$,
defined as the closure $\overline{\{x \in X \mid g \cdot x \neq x\}}$ of `movedPoints X g`. -/
def closedActionSupport (X : Type*) [TopologicalSpace X] {G : Type*} [SMul G X] (g : G) : Set X :=
  closure (movedPoints X g)

/-- Explicit unfolding of `closedActionSupport` as the closure of `movedPoints`. -/
theorem closedActionSupport_def (X : Type*) [TopologicalSpace X] {G : Type*} [SMul G X] (g : G) :
    closedActionSupport X g = closure (movedPoints X g) := by
  rfl

/-- Every moved point of $g$ belongs to `closedActionSupport X g`. -/
theorem subset_closedActionSupport {X G : Type*} [TopologicalSpace X] [SMul G X] (g : G) :
    movedPoints X g ⊆ closedActionSupport X g :=
  subset_closure

/-- The closed topological action support of $g$ is a closed subset of $X$. -/
theorem isClosed_closedActionSupport {X G : Type*} [TopologicalSpace X] [SMul G X] (g : G) :
    IsClosed (closedActionSupport X g) :=
  isClosed_closure

/-- On any topological space, `closedActionSupport X g` is empty if and only if
`movedPoints X g` is empty. -/
theorem closedActionSupport_eq_empty_iff_movedPoints {X G : Type*} [TopologicalSpace X]
    [SMul G X] {g : G} : closedActionSupport X g = ∅ ↔ movedPoints X g = ∅ :=
  closure_empty_iff (movedPoints X g)

/-- Any point outside `closedActionSupport X g` is fixed by $g$. -/
theorem apply_eq_self_of_notMem_closedActionSupport {X G : Type*} [TopologicalSpace X] [SMul G X]
    {g : G} {x : X} (hx : x ∉ closedActionSupport X g) : g • x = x :=
  notMem_movedPoints.mp fun h ↦ hx (subset_closedActionSupport g h)

end ClosedActionSupportSMul

section ClosedActionSupportMonoid

variable {X G : Type*} [TopologicalSpace X] [Monoid G] [MulAction G X]

/-- The identity element of a monoid action has empty closed topological support. -/
@[simp]
theorem closedActionSupport_one : closedActionSupport X (1 : G) = ∅ := by
  rw [closedActionSupport_def, movedPoints_one, closure_empty]

/-- Under a monoid action on a topological space, the closed topological action support of a
product is contained in the union of the closed topological action supports of the factors. -/
theorem closedActionSupport_mul_subset (g h : G) :
    closedActionSupport X (g * h) ⊆ closedActionSupport X g ∪ closedActionSupport X h := by
  simpa only [closedActionSupport_def, closure_union] using
    closure_mono (movedPoints_mul_subset g h)

end ClosedActionSupportMonoid

section ClosedActionSupportFaithfulMonoid

variable {X G : Type*} [TopologicalSpace X] [Monoid G] [MulAction G X] [FaithfulSMul G X]

/-- For a faithful monoid action on a topological space, `closedActionSupport X g` is empty if and
only if $g = 1$. -/
@[simp]
theorem closedActionSupport_eq_empty_iff {g : G} : closedActionSupport X g = ∅ ↔ g = 1 := by
  rw [closedActionSupport_def, closure_empty_iff, movedPoints_eq_empty_iff]

end ClosedActionSupportFaithfulMonoid

section ClosedActionSupportGroup

variable {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]

/-- Under a group action on a topological space, $g^{-1}$ and $g$ have the same closed topological
action support. -/
@[simp]
theorem closedActionSupport_inv (g : G) :
    closedActionSupport X g⁻¹ = closedActionSupport X g := by
  rw [closedActionSupport_def, movedPoints_inv, ← closedActionSupport_def]

end ClosedActionSupportGroup

section ClosedActionSupportContinuousGroup

variable {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- Under a group action by homeomorphisms, the closed topological action support of a conjugate
$g h g^{-1}$ is the $g$-translate of `closedActionSupport X h`. -/
@[simp]
theorem closedActionSupport_conj (g h : G) :
    closedActionSupport X (g * h * g⁻¹) = g • closedActionSupport X h := by
  rw [closedActionSupport_def, movedPoints_conj, closure_smul, ← closedActionSupport_def]

/-- Under a continuous group action on a topological space, `closedActionSupport X g` is invariant
under left translation by $g$. -/
@[simp]
theorem smul_closedActionSupport_self (g : G) :
    g • closedActionSupport X g = closedActionSupport X g := by
  rw [← closedActionSupport_conj, mul_inv_cancel_right]

/-- Under a continuous group action on a topological space, the closed topological action support
of a commutator $\lbrack g, h \rbrack$ is contained in
$(\mathrm{closedActionSupport}_X(g) \cup h \cdot \mathrm{closedActionSupport}_X(g)) \cap
(\mathrm{closedActionSupport}_X(h) \cup g \cdot \mathrm{closedActionSupport}_X(h))$. -/
theorem closedActionSupport_commutator_subset (g h : G) :
    closedActionSupport X ⁅g, h⁆ ⊆
      (closedActionSupport X g ∪ h • closedActionSupport X g) ∩
        (closedActionSupport X h ∪ g • closedActionSupport X h) := by
  refine Set.subset_inter ?_ ?_
  · have hleft : ⁅g, h⁆ = g * (h * g⁻¹ * h⁻¹) := by simp [commutatorElement_def, mul_assoc]
    simpa only [hleft, closedActionSupport_conj, closedActionSupport_inv] using
      closedActionSupport_mul_subset (X := X) g (h * g⁻¹ * h⁻¹)
  · have hright : ⁅g, h⁆ = g * h * g⁻¹ * h⁻¹ := commutatorElement_def g h
    simpa only [hright, closedActionSupport_conj, closedActionSupport_inv, Set.union_comm] using
      closedActionSupport_mul_subset (X := X) (g * h * g⁻¹) h⁻¹

end ClosedActionSupportContinuousGroup

section ClosedActionSupportFaithfulGroup

variable {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [FaithfulSMul G X]

/-- Under a faithful group action on a topological space, elements with disjoint closed topological
action supports commute. -/
theorem commute_of_disjoint_closedActionSupport {g h : G}
    (hdisj : Disjoint (closedActionSupport X g) (closedActionSupport X h)) : Commute g h :=
  commute_of_disjoint_movedPoints
    (hdisj.mono (subset_closedActionSupport g) (subset_closedActionSupport h))

end ClosedActionSupportFaithfulGroup

/-! ### Rigid stabilizers -/

section RigidStabilizer

/-- The *rigid stabilizer* of a subset $U \subseteq X$ under an action of a group $G$ on $X$,
consisting of all $g \in G$ whose moved-point set is contained in $U$ (equivalently, fixing $U^c$
pointwise). -/
def rigidStabilizer (G : Type*) [Group G] {X : Type*} [MulAction G X] (U : Set X) : Subgroup G where
  carrier := {g : G | movedPoints X g ⊆ U}
  one_mem' := (movedPoints_one (X := X) (G := G)).subset.trans (Set.empty_subset U)
  mul_mem' {a b} ha hb := (movedPoints_mul_subset a b).trans (Set.union_subset ha hb)
  inv_mem' {a} ha := (movedPoints_inv a).subset.trans ha

/-- Definitional unfolding of `rigidStabilizer`. -/
theorem rigidStabilizer_def (G : Type*) [Group G] {X : Type*} [MulAction G X] (U : Set X) :
    rigidStabilizer G U =
      { carrier := {g : G | movedPoints X g ⊆ U}
        one_mem' := (movedPoints_one (X := X) (G := G)).subset.trans (Set.empty_subset U)
        mul_mem' := fun {a b} ha hb ↦ (movedPoints_mul_subset a b).trans (Set.union_subset ha hb)
        inv_mem' := fun {a} ha ↦ (movedPoints_inv a).subset.trans ha } := by
  rfl

variable {G X : Type*} [Group G] [MulAction G X]

/-- An element $g \in G$ belongs to `rigidStabilizer G U` if and only if `movedPoints X g ⊆ U`. -/
@[simp, grind =]
theorem mem_rigidStabilizer_iff {U : Set X} {g : G} :
    g ∈ rigidStabilizer G U ↔ movedPoints X g ⊆ U :=
  Iff.rfl

/-- An element $g \in G$ belongs to `rigidStabilizer G U` if and only if $g$ fixes every point
outside $U$. -/
theorem mem_rigidStabilizer_iff_forall {U : Set X} {g : G} :
    g ∈ rigidStabilizer G U ↔ ∀ x, x ∉ U → g • x = x := by
  rw [mem_rigidStabilizer_iff, Set.subset_def]
  refine forall_congr' fun x ↦ ?_
  rw [← not_imp_not, notMem_movedPoints]

/-- The rigid stabilizer of $U \subseteq X$ coincides with the pointwise fixing subgroup
`fixingSubgroup G Uᶜ` of its complement. -/
theorem rigidStabilizer_eq_fixingSubgroup_compl (U : Set X) :
    rigidStabilizer G U = fixingSubgroup G Uᶜ := by
  ext g
  rw [mem_rigidStabilizer_iff_forall, mem_fixingSubgroup_iff]
  rfl

/-- Inclusion of subsets induces inclusion of rigid stabilizers. -/
theorem rigidStabilizer_mono {U V : Set X} (hUV : U ⊆ V) :
    rigidStabilizer G U ≤ rigidStabilizer G V :=
  fun _ hg ↦ (mem_rigidStabilizer_iff.mp hg).trans hUV

/-- The rigid stabilizer of the whole space $X$ is the full group $\top$. -/
@[simp]
theorem rigidStabilizer_univ : rigidStabilizer G (Set.univ : Set X) = ⊤ := by
  rw [rigidStabilizer_eq_fixingSubgroup_compl, Set.compl_univ, fixingSubgroup_empty]

/-- The rigid stabilizer of an intersection of two subsets is the infimum of their rigid
stabilizers. -/
@[simp]
theorem rigidStabilizer_inter (U V : Set X) :
    rigidStabilizer G (U ∩ V) = rigidStabilizer G U ⊓ rigidStabilizer G V := by
  ext g
  simp [Set.subset_inter_iff]

/-- Conjugating `rigidStabilizer G U` by $g \in G$ yields `rigidStabilizer G (g • U)`. -/
theorem map_conj_rigidStabilizer (g : G) (U : Set X) :
    Subgroup.map (MulAut.conj g).toMonoidHom (rigidStabilizer G U) = rigidStabilizer G (g • U) := by
  ext h
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_rigidStabilizer_iff, movedPoints_conj]
    exact Set.smul_set_mono (mem_rigidStabilizer_iff.mp hu)
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, ?_⟩
    · have hconj : movedPoints X (g⁻¹ * h * g) = g⁻¹ • movedPoints X h := by
        simpa using movedPoints_conj g⁻¹ h
      rw [mem_rigidStabilizer_iff, hconj]
      simpa using Set.smul_set_mono (a := g⁻¹) (mem_rigidStabilizer_iff.mp hh)
    · simp [MulAut.conj_apply, mul_assoc]

end RigidStabilizer

section RigidStabilizerFaithful

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]

/-- Under a faithful group action, the rigid stabilizer of the empty set is trivial. -/
@[simp]
theorem rigidStabilizer_empty : rigidStabilizer G (∅ : Set X) = ⊥ := by
  rw [rigidStabilizer_eq_fixingSubgroup_compl, Set.compl_empty, TauCeti.fixingSubgroup_univ]

/-- Under a faithful group action, elements belonging to rigid stabilizers of disjoint subsets
commute. -/
theorem commute_of_mem_rigidStabilizer_of_disjoint {U V : Set X} {g h : G} (hUV : Disjoint U V)
    (hg : g ∈ rigidStabilizer G U) (hh : h ∈ rigidStabilizer G V) : Commute g h :=
  commute_of_disjoint_movedPoints
    (hUV.mono (mem_rigidStabilizer_iff.mp hg) (mem_rigidStabilizer_iff.mp hh))

/-- Under a faithful group action, the commutator of rigid stabilizers of disjoint subsets is the
trivial subgroup. -/
theorem commutator_rigidStabilizer_eq_bot_of_disjoint {U V : Set X} (hUV : Disjoint U V) :
    ⁅rigidStabilizer G U, rigidStabilizer G V⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro g hg h hh
  rw [Subgroup.mem_bot]
  exact (commute_of_mem_rigidStabilizer_of_disjoint hUV hg hh).commutator_eq

end RigidStabilizerFaithful

/-! ### Higman's double-commutator identity and Higman–Epstein–Banyaga simplicity -/

section HigmanSimplicity

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]

/-- **Higman's double-commutator identity**: for a faithful action of a group $G$ on $X$, if
$g \cdot \mathrm{movedPoints}_X(u)$ is disjoint from $\mathrm{movedPoints}_X(v)$, then
$\lbrack\lbrack u, g \rbrack, v\rbrack = \lbrack u, v\rbrack$. -/
theorem higman_double_commutator {u v g : G}
    (h : Disjoint (g • movedPoints X u) (movedPoints X v)) : ⁅⁅u, g⁆, v⁆ = ⁅u, v⁆ := by
  have hwv : Commute (g * u⁻¹ * g⁻¹) v := by
    apply commute_of_disjoint_movedPoints (X := X)
    simpa only [movedPoints_conj, movedPoints_inv] using h
  have hfac : ⁅u, g⁆ = u * (g * u⁻¹ * g⁻¹) := by
    simp [commutatorElement_def, mul_assoc]
  rw [hfac, commutatorElement_mul_left_eq_conj_mul, hwv.commutator_eq, mul_one, mul_inv_cancel,
    one_mul]

/-- If a normal subgroup $N \trianglelefteq G$ contains an element $g$ displacing $V \subseteq X$
disjointly from itself ($g \cdot V \cap V = \emptyset$), then the derived subgroup of
`rigidStabilizer G V` is contained in $N$. -/
theorem commutator_rigidStabilizer_le_of_disjoint_smul {N : Subgroup G} [N.Normal] {g : G}
    (hg : g ∈ N) {V : Set X} (hV : Disjoint (g • V) V) :
    ⁅rigidStabilizer G V, rigidStabilizer G V⁆ ≤ N := by
  rw [Subgroup.commutator_le]
  intro u hu v hv
  have hdisj : Disjoint (g • movedPoints X u) (movedPoints X v) :=
    hV.mono (Set.smul_set_mono (mem_rigidStabilizer_iff.mp hu)) (mem_rigidStabilizer_iff.mp hv)
  rw [← higman_double_commutator hdisj]
  have hug : ⁅u, g⁆ ∈ N :=
    Subgroup.commutator_le_right ⊤ N (Subgroup.commutator_mem_commutator trivial hg)
  exact Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator hug trivial)

/-- If a normal subgroup $N \trianglelefteq G$ contains $g$ with $g \cdot V \cap V = \emptyset$ and
some $f \in G$ compresses $W$ into $V$ ($f \cdot W \subseteq V$), then the derived subgroup of
`rigidStabilizer G W` is contained in $N$. -/
theorem commutator_rigidStabilizer_le_of_smul_subset_disjoint {N : Subgroup G} [N.Normal]
    {g f : G} (hg : g ∈ N) {W V : Set X} (hWV : f • W ⊆ V) (hV : Disjoint (g • V) V) :
    ⁅rigidStabilizer G W, rigidStabilizer G W⁆ ≤ N := by
  have hmap : ⁅rigidStabilizer G W, rigidStabilizer G W⁆.map (MulAut.conj f).toMonoidHom ≤ N := by
    rw [Subgroup.map_commutator, map_conj_rigidStabilizer]
    exact (Subgroup.commutator_mono (rigidStabilizer_mono hWV) (rigidStabilizer_mono hWV)).trans
      (commutator_rigidStabilizer_le_of_disjoint_smul hg hV)
  intro x hx
  have hfx : f * x * f⁻¹ ∈ N := hmap (Subgroup.mem_map_of_mem _ hx)
  simpa [mul_assoc] using ‹N.Normal›.conj_mem _ hfx f⁻¹

/-- **Higman's normal subgroup theorem**: under a faithful group action satisfying simultaneous
conjugate displacement of moved-point sets off nontrivial elements, every nontrivial normal subgroup
contains the commutator subgroup `commutator G`. -/
theorem commutator_le_of_higman_displacement
    (hdisp : ∀ u v g : G, g ≠ 1 →
      ∃ f : G, Disjoint (g • (f • movedPoints X u)) (f • movedPoints X v))
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) : commutator G ≤ N := by
  have ⟨g, hgN, hg1⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra! h
    exact hN ((Subgroup.eq_bot_iff_forall N).mpr h)
  rw [commutator_def, Subgroup.commutator_le]
  intro u _ v _
  obtain ⟨f, hf⟩ := hdisp u v g hg1
  have hdisj : Disjoint (g • movedPoints X (f * u * f⁻¹)) (movedPoints X (f * v * f⁻¹)) := by
    simpa only [movedPoints_conj] using hf
  have hug : ⁅f * u * f⁻¹, g⁆ ∈ N :=
    Subgroup.commutator_le_right ⊤ N (Subgroup.commutator_mem_commutator trivial hgN)
  have hconj : f * ⁅u, v⁆ * f⁻¹ ∈ N := by
    rw [conjugate_commutatorElement, ← higman_double_commutator hdisj]
    exact Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator hug trivial)
  simpa [mul_assoc] using ‹N.Normal›.conj_mem _ hconj f⁻¹

/-- Under a faithful group action satisfying Higman's displacement hypothesis, $G$ is simple if and
only if $G$ is nontrivial and perfect. -/
theorem isSimpleGroup_iff_isPerfect_of_higman_displacement
    (hdisp : ∀ u v g : G, g ≠ 1 →
      ∃ f : G, Disjoint (g • (f • movedPoints X u)) (f • movedPoints X v)) :
    IsSimpleGroup G ↔ Nontrivial G ∧ Group.IsPerfect G := by
  constructor
  · intro hS
    refine ⟨hS.toNontrivial, Group.isPerfect_def.mpr ?_⟩
    rcases hS.eq_bot_or_eq_top_of_normal (commutator G) with hbot | htop
    · exfalso
      obtain ⟨g, hg1⟩ := exists_ne (1 : G)
      obtain ⟨f, hf⟩ := hdisp g g g hg1
      let g' : G := f * g * f⁻¹
      have hg'1 : g' ≠ 1 := by
        intro heq
        apply hg1
        simpa [g', mul_assoc] using congrArg (fun z ↦ f⁻¹ * z * f) heq
      obtain ⟨x, hx⟩ := (movedPoints_nonempty_iff (X := X)).mpr hg'1
      have hdisj : Disjoint (g • movedPoints X g') (movedPoints X g') := by
        simpa only [g', movedPoints_conj] using hf
      have hcomm : g' * g = g * g' := by
        rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot, ← hbot, commutator_def]
        exact Subgroup.commutator_mem_commutator trivial trivial
      have hgx : g • x ∈ movedPoints X g' := by
        rw [mem_movedPoints, ← mul_smul, hcomm, mul_smul, ne_eq, smul_left_cancel_iff]
        exact mem_movedPoints.mp hx
      exact Set.disjoint_left.mp hdisj ⟨x, hx, rfl⟩ hgx
    · exact htop
  · rintro ⟨hnt, hperf⟩
    refine { toNontrivial := hnt, eq_bot_or_eq_top_of_normal := fun N _ ↦ ?_ }
    rw [or_iff_not_imp_left]
    intro hN
    refine top_unique ?_
    rw [← hperf.commutator_eq_top]
    exact commutator_le_of_higman_displacement hdisp hN

end HigmanSimplicity

section TopologicalDisplacement

/-- On a Hausdorff space $X$, any nontrivial element $g \neq 1$ of a faithful continuous group
action admits a nonempty open set $U \subseteq X$ disjoint from its translate $g \cdot U$. -/
theorem exists_disjoint_smul_isOpen_of_t2Space {G X : Type*} [TopologicalSpace X] [T2Space X]
    [Group G] [MulAction G X] [FaithfulSMul G X] [ContinuousConstSMul G X] {g : G} (hg : g ≠ 1) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ Disjoint (g • U) U := by
  obtain ⟨x, hx⟩ := (movedPoints_nonempty_iff (X := X)).mpr hg
  obtain ⟨V₁, V₂, hV₁, hV₂, hgx, hxV₂, hdisj⟩ := t2_separation (mem_movedPoints.mp hx)
  refine ⟨V₂ ∩ g⁻¹ • V₁, hV₂.inter (hV₁.smul g⁻¹),
    ⟨x, hxV₂, Set.mem_inv_smul_set_iff.mpr hgx⟩, ?_⟩
  have hsub : g • (V₂ ∩ g⁻¹ • V₁) ⊆ V₁ := by
    calc
      g • (V₂ ∩ g⁻¹ • V₁) ⊆ g • (g⁻¹ • V₁) := Set.smul_set_mono Set.inter_subset_right
      _ = V₁ := smul_inv_smul g V₁
  exact hdisj.mono hsub Set.inter_subset_left

end TopologicalDisplacement

section FragmentedBasis

/-- If a group $G$ acting on $X$ is generated by the derived subgroups of the rigid stabilizers
over a family $\mathcal{B}$ of subsets of $X$, then $G$ is perfect. -/
theorem isPerfect_of_fragmented_basis {G X : Type*} [Group G] [MulAction G X] {ℬ : Set (Set X)}
    (hgen : (⨆ U ∈ ℬ, ⁅rigidStabilizer G U, rigidStabilizer G U⁆) = ⊤) : Group.IsPerfect G := by
  refine Group.isPerfect_def.mpr (top_unique ?_)
  rw [← hgen, iSup₂_le_iff]
  intro U _
  exact Subgroup.commutator_mono le_top le_top

/-- If a group $G$ acting on $X$ is generated by the derived subgroups of the rigid stabilizers
over a family $\mathcal{B}$ of subsets of $X$, then $G$ is nontrivial if and only if
`rigidStabilizer G W` is non-abelian for at least one $W \in \mathcal{B}$. -/
theorem nontrivial_iff_exists_not_isMulCommutative_rigidStabilizer {G X : Type*} [Group G]
    [MulAction G X] {ℬ : Set (Set X)}
    (hgen : (⨆ W ∈ ℬ, ⁅rigidStabilizer G W, rigidStabilizer G W⁆) = ⊤) :
    Nontrivial G ↔ ∃ W ∈ ℬ, ¬ IsMulCommutative (rigidStabilizer G W) := by
  constructor
  · intro hG
    by_contra! hcomm
    have hbot : (⨆ W ∈ ℬ, ⁅rigidStabilizer G W, rigidStabilizer G W⁆) = ⊥ := by
      rw [iSup_eq_bot]
      intro W
      rw [iSup_eq_bot]
      intro hW
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro u hu v hv
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val ((hcomm W hW).is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    rw [hgen] at hbot
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top g))
  · rintro ⟨W, _, hnc⟩
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnc ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- **Higman–Epstein–Banyaga simplicity criterion**: if a nontrivial group $G$ acts faithfully on
$X$ and $\mathcal{B}$ is a family of subsets of $X$ such that (1) the derived subgroups
$\lbrack R_G(U), R_G(U) \rbrack$ for $U \in \mathcal{B}$ generate $G$, (2) every nontrivial
$g \in G$ disjointly displaces some nonempty $V \in \mathcal{B}$, and (3) every $U \in \mathcal{B}$
can be compressed into every nonempty $V \in \mathcal{B}$ by an element of $G$, then $G$ is a
simple group. -/
theorem isSimpleGroup_of_fragmented_basis {G X : Type*} [Group G] [Nontrivial G] [MulAction G X]
    [FaithfulSMul G X] {ℬ : Set (Set X)}
    (hgen : (⨆ U ∈ ℬ, ⁅rigidStabilizer G U, rigidStabilizer G U⁆) = ⊤)
    (hdisp : ∀ g : G, g ≠ 1 → ∃ V ∈ ℬ, V.Nonempty ∧ Disjoint (g • V) V)
    (hcomp : ∀ U ∈ ℬ, ∀ V ∈ ℬ, V.Nonempty → ∃ f : G, f • U ⊆ V) :
    IsSimpleGroup G where
  eq_bot_or_eq_top_of_normal N _ := by
    rw [or_iff_not_imp_left]
    intro hN
    have ⟨g, hgN, hg1⟩ : ∃ g ∈ N, g ≠ 1 := by
      by_contra! h
      exact hN ((Subgroup.eq_bot_iff_forall N).mpr h)
    obtain ⟨V, hV, hVne, hVdisj⟩ := hdisp g hg1
    refine top_unique ?_
    rw [← hgen, iSup₂_le_iff]
    intro U hU
    obtain ⟨f, hf⟩ := hcomp U hU V hV hVne
    exact commutator_rigidStabilizer_le_of_smul_subset_disjoint hgN hf hVdisj

end FragmentedBasis

section EpsteinBanyagaSimplicity

variable {G X : Type*} [TopologicalSpace X] [T2Space X] [Group G] [MulAction G X]
  [FaithfulSMul G X] [ContinuousConstSMul G X]

/-- **Epstein–Banyaga normal subgroup theorem**: if $G$ acts continuously and faithfully on a
Hausdorff space $X$ and is generated by the derived subgroups of `rigidStabilizer G W` over a
family $\mathcal{B}$ of subsets of $X$ each of which can be compressed into every nonempty open
subset of $X$, then every nontrivial normal subgroup of $G$ equals $\top$. -/
theorem eq_top_of_normal_of_fragmented_open_compression {ℬ : Set (Set X)}
    (hgen : (⨆ W ∈ ℬ, ⁅rigidStabilizer G W, rigidStabilizer G W⁆) = ⊤)
    (hcomp : ∀ W ∈ ℬ, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ f : G, f • W ⊆ U)
    {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) : N = ⊤ := by
  have ⟨g, hgN, hg1⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra! h
    exact hN ((Subgroup.eq_bot_iff_forall N).mpr h)
  obtain ⟨U, hUopen, hUne, hUdisj⟩ := exists_disjoint_smul_isOpen_of_t2Space (X := X) hg1
  refine top_unique ?_
  rw [← hgen, iSup₂_le_iff]
  intro W hW
  obtain ⟨f, hf⟩ := hcomp W hW U hUopen hUne
  exact commutator_rigidStabilizer_le_of_smul_subset_disjoint hgN hf hUdisj

/-- **Epstein–Banyaga simplicity theorem**: under a faithful continuous group action on a
Hausdorff space $X$ with fragmented derived generation over $\mathcal{B}$ and compression into
every nonempty open subset of $X$, the group $G$ is simple if and only if $G$ is nontrivial. -/
theorem isSimpleGroup_iff_nontrivial_of_fragmented_open_compression {ℬ : Set (Set X)}
    (hgen : (⨆ W ∈ ℬ, ⁅rigidStabilizer G W, rigidStabilizer G W⁆) = ⊤)
    (hcomp : ∀ W ∈ ℬ, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ f : G, f • W ⊆ U) :
    IsSimpleGroup G ↔ Nontrivial G :=
  ⟨fun h ↦ h.toNontrivial, fun h ↦
    { toNontrivial := h
      eq_bot_or_eq_top_of_normal := fun _ _ ↦ or_iff_not_imp_left.mpr
        (eq_top_of_normal_of_fragmented_open_compression hgen hcomp) }⟩

/-- Under the Epstein–Banyaga hypotheses of fragmented derived generation over $\mathcal{B}$ and
compression into nonempty open subsets of a Hausdorff space $X$, the group $G$ is simple if and
only if at least one rigid stabilizer `rigidStabilizer G W` ($W \in \mathcal{B}$) is
non-abelian. -/
theorem isSimpleGroup_iff_exists_not_isMulCommutative_rigidStabilizer {ℬ : Set (Set X)}
    (hgen : (⨆ W ∈ ℬ, ⁅rigidStabilizer G W, rigidStabilizer G W⁆) = ⊤)
    (hcomp : ∀ W ∈ ℬ, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ f : G, f • W ⊆ U) :
    IsSimpleGroup G ↔ ∃ W ∈ ℬ, ¬ IsMulCommutative (rigidStabilizer G W) :=
  (isSimpleGroup_iff_nontrivial_of_fragmented_open_compression hgen hcomp).trans
    (nontrivial_iff_exists_not_isMulCommutative_rigidStabilizer hgen)

/-- **Epstein–Banyaga simplicity for a topological basis**: when $\mathcal{B}$ is a topological
basis of a Hausdorff space $X$ on which $G$ acts continuously and faithfully with fragmented
derived generation over $\mathcal{B}$ and compression of every $W \in \mathcal{B}$ into every
nonempty $B \in \mathcal{B}$, the group $G$ is simple if and only if $G$ is nontrivial. -/
theorem isSimpleGroup_iff_nontrivial_of_isTopologicalBasis {ℬ : Set (Set X)}
    (hbasis : TopologicalSpace.IsTopologicalBasis ℬ)
    (hgen : (⨆ W ∈ ℬ, ⁅rigidStabilizer G W, rigidStabilizer G W⁆) = ⊤)
    (hcomp : ∀ W ∈ ℬ, ∀ B ∈ ℬ, B.Nonempty → ∃ f : G, f • W ⊆ B) :
    IsSimpleGroup G ↔ Nontrivial G := by
  refine isSimpleGroup_iff_nontrivial_of_fragmented_open_compression hgen fun W hW U hUo hUne ↦ ?_
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨B, hBℬ, hxB, hBU⟩ := hbasis.exists_subset_of_mem_open hxU hUo
  obtain ⟨f, hf⟩ := hcomp W hW B hBℬ ⟨x, hxB⟩
  exact ⟨f, hf.trans hBU⟩

end EpsteinBanyagaSimplicity

/-! ### Domain-authentic `[Nontrivial]` witnesses on `Equiv.Perm ℤ` -/

section NonVacuityWitnesses

/-- For distinct elements $a \neq b$ of a type $\alpha$ with decidable equality, the moved-point set
of the transposition `Equiv.swap a b` is `{a, b}`. -/
theorem movedPoints_swap {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    movedPoints α (Equiv.swap a b) = {a, b} := by
  ext x
  simp only [mem_movedPoints, Equiv.Perm.smul_def, ne_eq, Equiv.swap_apply_ne_self_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact and_iff_right hab

/-- Concrete positive witness on `Equiv.Perm ℤ`: the transposition swapping $0$ and $1$ belongs to
`rigidStabilizer (Equiv.Perm ℤ) {0, 1, 2}`. -/
theorem swap_zero_one_mem_rigidStabilizer_int :
    Equiv.swap (0 : ℤ) 1 ∈ rigidStabilizer (Equiv.Perm ℤ) ({0, 1, 2} : Set ℤ) := by
  rw [mem_rigidStabilizer_iff, movedPoints_swap (by decide : (0 : ℤ) ≠ 1)]
  intro x hx
  rcases hx with rfl | rfl <;> simp

/-- Concrete negative witness on `Equiv.Perm ℤ`: the transposition swapping $0$ and $1$ does not
belong to `rigidStabilizer (Equiv.Perm ℤ) {2, 3}`. -/
theorem swap_zero_one_notMem_rigidStabilizer_int :
    Equiv.swap (0 : ℤ) 1 ∉ rigidStabilizer (Equiv.Perm ℤ) ({2, 3} : Set ℤ) := by
  rw [mem_rigidStabilizer_iff, movedPoints_swap (by decide : (0 : ℤ) ≠ 1)]
  intro h
  have h0 : (0 : ℤ) ∈ ({2, 3} : Set ℤ) := h (by simp)
  simp at h0

/-- Non-vacuity witness: there exists a nontrivial permutation of $\mathbb{Z}$ belonging to
`rigidStabilizer (Equiv.Perm ℤ) {0, 1, 2}`. -/
example : ∃ g : Equiv.Perm ℤ, Nontrivial (Equiv.Perm ℤ) ∧ g ≠ 1 ∧
    g ∈ rigidStabilizer (Equiv.Perm ℤ) ({0, 1, 2} : Set ℤ) :=
  ⟨Equiv.swap 0 1, inferInstance,
    fun h ↦ by simpa using DFunLike.congr_fun h (0 : ℤ),
    swap_zero_one_mem_rigidStabilizer_int⟩

/-- Non-tautology witness: there exists a permutation of $\mathbb{Z}$ outside
`rigidStabilizer (Equiv.Perm ℤ) {2, 3}`. -/
example : ∃ g : Equiv.Perm ℤ, Nontrivial (Equiv.Perm ℤ) ∧
    g ∉ rigidStabilizer (Equiv.Perm ℤ) ({2, 3} : Set ℤ) :=
  ⟨Equiv.swap 0 1, inferInstance, swap_zero_one_notMem_rigidStabilizer_int⟩

/-- Concrete disjoint-displacement witness on `Equiv.Perm ℤ`: translating `movedPoints ℤ` of
`Equiv.swap 0 1` by `Equiv.addRight 3` yields `{3, 4}`, which is disjoint from `movedPoints ℤ` of
`Equiv.swap 0 2`. -/
theorem disjoint_addRight_movedPoints_swap_int :
    Disjoint (Equiv.addRight (3 : ℤ) • movedPoints ℤ (Equiv.swap (0 : ℤ) 1))
      (movedPoints ℤ (Equiv.swap (0 : ℤ) 2)) := by
  rw [movedPoints_swap (by decide : (0 : ℤ) ≠ 1), movedPoints_swap (by decide : (0 : ℤ) ≠ 2),
    Set.disjoint_left]
  intro y hy hy2
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
  simp only [Equiv.Perm.smul_def, Equiv.coe_addRight, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy2
  omega

/-- Concrete active witness for `higman_double_commutator` on `Equiv.Perm ℤ` with
`u = Equiv.swap 0 1`, `v = Equiv.swap 0 2`, and `g = Equiv.addRight 3`. -/
theorem higman_double_commutator_swap_int :
    ⁅⁅Equiv.swap (0 : ℤ) 1, Equiv.addRight (3 : ℤ)⁆, Equiv.swap (0 : ℤ) 2⁆ =
      ⁅Equiv.swap (0 : ℤ) 1, Equiv.swap (0 : ℤ) 2⁆ :=
  higman_double_commutator disjoint_addRight_movedPoints_swap_int

/-- Non-degeneracy of the concrete Higman witness on `Equiv.Perm ℤ`: the commutator
$\lbrack \mathrm{swap}(0, 1), \mathrm{swap}(0, 2) \rbrack$ is nontrivial. -/
theorem commutatorElement_swap_zero_one_two_ne_one :
    ⁅Equiv.swap (0 : ℤ) 1, Equiv.swap (0 : ℤ) 2⁆ ≠ 1 := by
  intro h
  have h0 := DFunLike.congr_fun h (0 : ℤ)
  simp [commutatorElement_def, Equiv.swap_apply_def] at h0

/-- Combined existential non-vacuity witness for `higman_double_commutator` on `Equiv.Perm ℤ`. -/
example : ∃ u v g : Equiv.Perm ℤ,
    Disjoint (g • movedPoints ℤ u) (movedPoints ℤ v) ∧
      ⁅⁅u, g⁆, v⁆ = ⁅u, v⁆ ∧ ⁅u, v⁆ ≠ 1 :=
  ⟨Equiv.swap 0 1, Equiv.swap 0 2, Equiv.addRight 3,
    disjoint_addRight_movedPoints_swap_int,
    higman_double_commutator_swap_int,
    commutatorElement_swap_zero_one_two_ne_one⟩

end NonVacuityWitnesses

end MulAction

end PaperLib
