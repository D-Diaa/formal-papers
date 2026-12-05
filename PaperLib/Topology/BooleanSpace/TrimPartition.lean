module

public import PaperLib.Topology.BooleanSpace.CountableBoolean
public import PaperLib.Topology.BooleanSpace.PosetSystem
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.DerivedSet

import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Poset-Indexed Partitions, Trim Sets, and Trim-Type Ideals

Theory of partitions of topological and Boolean spaces indexed by partially ordered systems
(`Order.PosetOrder`), following Pierce (1972), Hansoul (1985), and Apps (2023): trim compact-open
neighborhoods, trim, strongly semi-trim, and semi-trim partitions, relabellings, subspace
restrictions, trim-set splitting, trim-type ideals, and ideal realization on second-countable
Boolean spaces.

## Main declarations

Inside `TopologicalSpace` and `TopologicalSpace.PosetPartition`: `PosetPartition`, `support`,
`partUnion`, `label`, `type`, `IsTrimSet`, `trimSets`, `allTrimSets`, `trimIndex`, `trimNhds`,
`trimTypeSet`, `IsClean`, `IsComplete`, `HasTrimBasis`, `IsFull`, `AllClean`, `CleanDense`,
`TrimPartsClean`, `IsTrim`, `IsSemiTrim`, `IsStronglySemiTrim`, `IsPosetHomeomorph`, `relabel`,
`restrict`, `isUpperSet_type`, `part_subset_closure_part_iff`, `IsTrimSet.sup`,
`IsSemiTrim.exists_trimSet_le_and_sdiff`, `semiTrimIdeal`, `trimIdeal`, `isLUB_trimNhds_basis`,
`IsSemiTrim.isLUB_trimTypeSet`, `IsSemiTrim.isClean_iff_exists_principal`,
`IsTrim.trimIdeal_eq_principal_iff`, `IsSemiTrim.isClean_of_mem_irreflexiveSet`,
`countable_trimIndex`, `IsTrim.countable`, `IsSemiTrim.exists_mem_semiTrimIdeal_eq`,
`IsTrim.exists_mem_trimIdeal_eq`.
-/

public section

universe u v w

namespace TopologicalSpace

open PaperLib (IsBooleanSpace)
open scoped PaperLib

/-- A `P`-partition of a topological space `W` indexed by a PO system `P`: a pairwise disjoint
family of nonempty subsets `part p ⊆ W` whose derived-set traces on `⋃ q, part q` match the
strictly lower `<`-cones of `P`. -/
@[ext]
structure PosetPartition (W : Type u) (P : Type v)
    [TopologicalSpace W] [Order.PosetOrder P] where
  /-- The `p`-th part `X_p ⊆ W` of the partition. -/
  part : P → Set W
  /-- Every part `X_p` is nonempty. -/
  nonempty' : ∀ p : P, (part p).Nonempty
  /-- Distinct indices have disjoint parts. -/
  pairwiseDisjoint' : Pairwise (fun p q ↦ Disjoint (part p) (part q))
  /-- On the union of all parts, the derived set `(X_p)'` equals `⋃_{q < p} X_q`. -/
  derivedSet_inter_support' : ∀ p : P,
    derivedSet (part p) ∩ (⋃ q : P, part q) = ⋃ q ∈ {q : P | q < p}, part q

namespace PosetPartition

section CoreDefs

variable {W : Type u} {P : Type v} [TopologicalSpace W] [Order.PosetOrder P]

private lemma mem_derivedSet_iff_forall_open {S : Set W} {x : W} :
    x ∈ derivedSet S ↔ ∀ U : Set W, IsOpen U → x ∈ U → ∃ y ∈ U ∩ S, y ≠ x := by
  rw [mem_derivedSet, accPt_iff_nhds]
  exact ⟨fun h U hU hx ↦ h U (hU.mem_nhds hx), fun h U hU ↦
    let ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    let ⟨y, ⟨hyV, hyS⟩, hne⟩ := h V hVo hxV
    ⟨y, ⟨hVU hyV, hyS⟩, hne⟩⟩

private lemma iso_symm_apply_apply {Q : Type w} [Order.PosetOrder Q]
    (e : Order.PosetOrder.Iso P Q) (p : P) : e.symm (e p) = p :=
  e.toEquiv.symm_apply_apply p

private lemma iso_apply_symm_apply {Q : Type w} [Order.PosetOrder Q]
    (e : Order.PosetOrder.Iso P Q) (q : Q) : e (e.symm q) = q :=
  e.toEquiv.apply_symm_apply q

private lemma iso_injective {Q : Type w} [Order.PosetOrder Q]
    (e : Order.PosetOrder.Iso P Q) : Function.Injective e :=
  fun _ _ h ↦ (iso_symm_apply_apply e _).symm.trans ((congrArg e.symm h).trans
    (iso_symm_apply_apply e _))

private lemma iso_map_le_iff {Q : Type w} [Order.PosetOrder Q]
    (e : Order.PosetOrder.Iso P Q) {a b : P} :
    Order.PosetOrder.le (e a) (e b) ↔ Order.PosetOrder.le a b :=
  ⟨fun h ↦ h.imp e.map_lt_iff.mp (iso_injective e ·),
   fun h ↦ h.imp e.map_lt_iff.mpr (congrArg e)⟩

/-- The union `X_P = ⋃ p, X.part p` of all parts of `X`. -/
def support (X : PosetPartition W P) : Set W := ⋃ p : P, X.part p

/-- Definitional unfolding of `PosetPartition.support`. -/
theorem support_def (X : PosetPartition W P) : X.support = ⋃ p : P, X.part p := by rfl

/-- Membership in `X.support`. -/
@[simp, grind =] theorem mem_support {X : PosetPartition W P} {w : W} :
    w ∈ X.support ↔ ∃ p : P, w ∈ X.part p := Set.mem_iUnion

/-- Every part `X.part p` is contained in `X.support`. -/
theorem part_subset_support (X : PosetPartition W P) (p : P) : X.part p ⊆ X.support :=
  Set.subset_iUnion X.part p

/-- Equal membership in two parts forces equal indices. -/
theorem eq_of_mem_part {X : PosetPartition W P} {p q : P} {w : W}
    (hp : w ∈ X.part p) (hq : w ∈ X.part q) : p = q := by
  by_contra hne; exact Set.disjoint_left.mp (X.pairwiseDisjoint' hne) hp hq

/-- The union `X_Q = ⋃ p ∈ Q, X.part p` of the parts indexed by `Q ⊆ P`. -/
def partUnion (X : PosetPartition W P) (Q : Set P) : Set W := ⋃ p ∈ Q, X.part p

/-- Definitional unfolding of `PosetPartition.partUnion`. -/
theorem partUnion_def (X : PosetPartition W P) (Q : Set P) :
    X.partUnion Q = ⋃ p ∈ Q, X.part p := by rfl

/-- Membership in `X.partUnion Q`. -/
@[simp, grind =] theorem mem_partUnion {X : PosetPartition W P} {Q : Set P} {w : W} :
    w ∈ X.partUnion Q ↔ ∃ p ∈ Q, w ∈ X.part p := by simp [partUnion_def]

/-- `partUnion` of a singleton equals that single part. -/
@[simp] theorem partUnion_singleton (X : PosetPartition W P) (p : P) :
    X.partUnion {p} = X.part p := by simp [partUnion_def]

/-- `partUnion` of `Set.univ` equals `X.support`. -/
@[simp] theorem partUnion_univ (X : PosetPartition W P) :
    X.partUnion Set.univ = X.support := by ext w; simp

/-- The unique index `p : P` whose part contains `w : X.support`. -/
noncomputable def label (X : PosetPartition W P) (w : X.support) : P :=
  Classical.choose (mem_support.mp w.2)

/-- Every `w : X.support` belongs to `X.part (X.label w)`. -/
@[simp] theorem mem_part_label (X : PosetPartition W P) (w : X.support) :
    (w : W) ∈ X.part (X.label w) := Classical.choose_spec (mem_support.mp w.2)

/-- Characterization of `X.label w` from part membership. -/
theorem label_eq_of_mem {X : PosetPartition W P} {w : X.support} {p : P}
    (hw : (w : W) ∈ X.part p) : X.label w = p :=
  X.eq_of_mem_part (X.mem_part_label w) hw

/-- The type set `T_X(Y) = {p : P | (Y ∩ X.part p).Nonempty}` of parts meeting `Y ⊆ W`. -/
def type (X : PosetPartition W P) (Y : Set W) : Set P := {p : P | (Y ∩ X.part p).Nonempty}

/-- Definitional unfolding of `PosetPartition.type`. -/
theorem type_def (X : PosetPartition W P) (Y : Set W) :
    X.type Y = {p : P | (Y ∩ X.part p).Nonempty} := by rfl

/-- Membership in `X.type Y`. -/
@[simp, grind =] theorem mem_type {X : PosetPartition W P} {Y : Set W} {p : P} :
    p ∈ X.type Y ↔ (Y ∩ X.part p).Nonempty := by rfl

/-- Monotonicity of `X.type` with respect to set inclusion. -/
theorem type_mono {X : PosetPartition W P} {Y₁ Y₂ : Set W} (h : Y₁ ⊆ Y₂) :
    X.type Y₁ ⊆ X.type Y₂ := fun _ ⟨w, hwY, hwp⟩ ↦ ⟨w, h hwY, hwp⟩

/-- `X.type` distributes over binary unions. -/
@[simp] theorem type_union (X : PosetPartition W P) (Y₁ Y₂ : Set W) :
    X.type (Y₁ ∪ Y₂) = X.type Y₁ ∪ X.type Y₂ := by
  ext p; simp [Set.union_inter_distrib_right, Set.union_nonempty]

/-- `X.type` distributes over indexed unions. -/
theorem type_iUnion {ι : Sort*} (X : PosetPartition W P) (f : ι → Set W) :
    X.type (⋃ i, f i) = ⋃ i, X.type (f i) := by
  ext p; simp only [mem_type, Set.iUnion_inter, Set.mem_iUnion, Set.Nonempty]
  exact ⟨fun ⟨x, i, hxi, hxp⟩ ↦ ⟨i, x, hxi, hxp⟩, fun ⟨i, x, hxi, hxp⟩ ↦ ⟨x, i, hxi, hxp⟩⟩

/-- `X.type` of the empty set is empty. -/
@[simp] theorem type_empty (X : PosetPartition W P) : X.type ∅ = ∅ := by ext p; simp

/-- A compact open `A` is `p`-trim for `X` if `X.type A = upperClosure {p}` and, whenever `p` is
irreflexive (`¬ p < p`), `A ∩ X.part p` has at most one point (hence exactly one point). -/
def IsTrimSet (X : PosetPartition W P) (p : P) (A : CompactOpens W) : Prop :=
  X.type (A : Set W) = Order.PosetOrder.upperClosure {p} ∧
    (p ∈ Order.PosetOrder.irreflexiveSet P → Set.Subsingleton ((A : Set W) ∩ X.part p))

/-- Definitional unfolding of `PosetPartition.IsTrimSet`. -/
theorem isTrimSet_def (X : PosetPartition W P) (p : P) (A : CompactOpens W) :
    X.IsTrimSet p A = (X.type (A : Set W) = Order.PosetOrder.upperClosure {p} ∧
      (p ∈ Order.PosetOrder.irreflexiveSet P →
        Set.Subsingleton ((A : Set W) ∩ X.part p))) := by rfl

/-- Characterization of `PosetPartition.IsTrimSet`. -/
@[simp, grind =] theorem isTrimSet_iff {X : PosetPartition W P} {p : P} {A : CompactOpens W} :
    X.IsTrimSet p A ↔ X.type (A : Set W) = Order.PosetOrder.upperClosure {p} ∧
      (p ∈ Order.PosetOrder.irreflexiveSet P →
        Set.Subsingleton ((A : Set W) ∩ X.part p)) := by rfl

/-- If `A` is `p`-trim, then `(A : Set W) ∩ X.part p` is nonempty. -/
theorem IsTrimSet.nonempty_inter_part {X : PosetPartition W P} {p : P} {A : CompactOpens W}
    (hA : X.IsTrimSet p A) : ((A : Set W) ∩ X.part p).Nonempty := by
  have hp : p ∈ X.type (A : Set W) := by
    rw [hA.1]; exact ⟨p, rfl, Order.PosetOrder.le_refl p⟩
  exact hp

/-- Unique-witness characterization of `IsTrimSet`. -/
theorem isTrimSet_iff_existsUnique {X : PosetPartition W P} {p : P} {A : CompactOpens W} :
    X.IsTrimSet p A ↔ X.type (A : Set W) = Order.PosetOrder.upperClosure {p} ∧
      (p ∈ Order.PosetOrder.irreflexiveSet P → ∃! w : W, w ∈ (A : Set W) ∧ w ∈ X.part p) := by
  refine ⟨fun hA ↦ ⟨hA.1, fun hp ↦ ?_⟩, fun ⟨ht, hu⟩ ↦ ⟨ht, fun hp x hx y hy ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := hA.nonempty_inter_part
    exact ⟨w, hw, fun y hy ↦ hA.2 hp hy hw⟩
  · obtain ⟨w, _, hw⟩ := hu hp
    exact (hw x hx).trans (hw y hy).symm

/-- Extended-cardinality (`encard = 1`) characterization of `IsTrimSet`. -/
theorem isTrimSet_iff_encard_eq_one {X : PosetPartition W P} {p : P} {A : CompactOpens W} :
    X.IsTrimSet p A ↔ X.type (A : Set W) = Order.PosetOrder.upperClosure {p} ∧
      (p ∈ Order.PosetOrder.irreflexiveSet P → ((A : Set W) ∩ X.part p).encard = 1) := by
  rw [isTrimSet_iff_existsUnique]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [Set.encard_eq_one]
  refine ⟨fun ⟨w, hw, hu⟩ ↦ ⟨w, Set.ext fun y ↦ ⟨fun hy ↦ hu y hy, fun hy ↦ ?_⟩⟩,
    fun ⟨w, hw⟩ ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hy; exact hy ▸ hw
  · have hmem : w ∈ (A : Set W) ∩ X.part p := by rw [hw]; exact Set.mem_singleton w
    exact ⟨w, hmem, fun y hy ↦ Set.mem_singleton_iff.mp (hw ▸ hy)⟩

/-- Natural-cardinality (`ncard = 1`) characterization of `IsTrimSet`. -/
theorem isTrimSet_iff_ncard_eq_one {X : PosetPartition W P} {p : P} {A : CompactOpens W} :
    X.IsTrimSet p A ↔ X.type (A : Set W) = Order.PosetOrder.upperClosure {p} ∧
      (p ∈ Order.PosetOrder.irreflexiveSet P → ((A : Set W) ∩ X.part p).ncard = 1) := by
  rw [isTrimSet_iff_encard_eq_one]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by rw [Set.encard_eq_one, Set.ncard_eq_one]

/-- Trim type uniqueness: if `A` is both `p`-trim and `q`-trim, then `p = q`. -/
theorem IsTrimSet.unique {X : PosetPartition W P} {p q : P} {A : CompactOpens W}
    (hp : X.IsTrimSet p A) (hq : X.IsTrimSet q A) : p = q := by
  have heq := hp.1.symm.trans hq.1
  obtain ⟨_, heq₁, hqp⟩ : p ∈ Order.PosetOrder.upperClosure ({q} : Set P) :=
    heq ▸ ⟨p, rfl, Order.PosetOrder.le_refl p⟩
  obtain ⟨_, heq₂, hpq⟩ : q ∈ Order.PosetOrder.upperClosure ({p} : Set P) :=
    heq.symm ▸ ⟨q, rfl, Order.PosetOrder.le_refl q⟩
  exact Order.PosetOrder.le_antisymm (heq₂ ▸ hpq) (heq₁ ▸ hqp)

/-- The set `Trim_p(X)` of `p`-trim compact-open subsets of `W`. -/
def trimSets (X : PosetPartition W P) (p : P) : Set (CompactOpens W) := {A | X.IsTrimSet p A}

/-- Definitional unfolding of `PosetPartition.trimSets`. -/
theorem trimSets_def (X : PosetPartition W P) (p : P) :
    X.trimSets p = {A | X.IsTrimSet p A} := by rfl

/-- Membership in `X.trimSets p`. -/
@[simp, grind =] theorem mem_trimSets {X : PosetPartition W P} {p : P} {A : CompactOpens W} :
    A ∈ X.trimSets p ↔ X.IsTrimSet p A := by rfl

/-- The set `Trim(X)` of all trim compact-open subsets of `W`. -/
def allTrimSets (X : PosetPartition W P) : Set (CompactOpens W) := {A | ∃ p : P, X.IsTrimSet p A}

/-- Definitional unfolding of `PosetPartition.allTrimSets`. -/
theorem allTrimSets_def (X : PosetPartition W P) :
    X.allTrimSets = {A | ∃ p : P, X.IsTrimSet p A} := by rfl

/-- Membership in `X.allTrimSets`. -/
@[simp, grind =] theorem mem_allTrimSets {X : PosetPartition W P} {A : CompactOpens W} :
    A ∈ X.allTrimSets ↔ ∃ p : P, X.IsTrimSet p A := by rfl

/-- The subset `P̂ = {p : P | (X.trimSets p).Nonempty}` of indices admitting trim sets. -/
def trimIndex (X : PosetPartition W P) : Set P := {p : P | (X.trimSets p).Nonempty}

/-- Definitional unfolding of `PosetPartition.trimIndex`. -/
theorem trimIndex_def (X : PosetPartition W P) :
    X.trimIndex = {p : P | (X.trimSets p).Nonempty} := by rfl

/-- Membership in `X.trimIndex`. -/
@[simp, grind =] theorem mem_trimIndex {X : PosetPartition W P} {p : P} :
    p ∈ X.trimIndex ↔ ∃ A : CompactOpens W, X.IsTrimSet p A := by rfl

/-- Any `p`-trim compact open witnesses `p ∈ X.trimIndex`. -/
theorem IsTrimSet.mem_trimIndex {X : PosetPartition W P} {p : P} {A : CompactOpens W}
    (hA : X.IsTrimSet p A) : p ∈ X.trimIndex := ⟨A, hA⟩

/-- The set `V_w` of trim compact-open neighborhoods of `w : W`. -/
def trimNhds (X : PosetPartition W P) (w : W) : Set (CompactOpens W) :=
  {A | w ∈ A ∧ A ∈ X.allTrimSets}

/-- Definitional unfolding of `PosetPartition.trimNhds`. -/
theorem trimNhds_def (X : PosetPartition W P) (w : W) :
    X.trimNhds w = {A | w ∈ A ∧ A ∈ X.allTrimSets} := by rfl

/-- Membership in `X.trimNhds w`. -/
@[simp, grind =] theorem mem_trimNhds {X : PosetPartition W P} {w : W} {A : CompactOpens W} :
    A ∈ X.trimNhds w ↔ w ∈ A ∧ ∃ p : P, X.IsTrimSet p A := by rfl

/-- The set `I_w` of types `p : P` of trim compact-open neighborhoods of `w : W`. -/
def trimTypeSet (X : PosetPartition W P) (w : W) : Set P :=
  {p : P | ∃ A : CompactOpens W, w ∈ A ∧ X.IsTrimSet p A}

/-- Definitional unfolding of `PosetPartition.trimTypeSet`. -/
theorem trimTypeSet_def (X : PosetPartition W P) (w : W) :
    X.trimTypeSet w = {p : P | ∃ A : CompactOpens W, w ∈ A ∧ X.IsTrimSet p A} := by rfl

/-- Membership in `X.trimTypeSet w`. -/
@[simp, grind =] theorem mem_trimTypeSet {X : PosetPartition W P} {w : W} {p : P} :
    p ∈ X.trimTypeSet w ↔ ∃ A : CompactOpens W, w ∈ A ∧ X.IsTrimSet p A := by rfl

/-- Every element of `X.trimTypeSet w` belongs to `X.trimIndex`. -/
theorem trimTypeSet_subset_trimIndex (X : PosetPartition W P) (w : W) :
    X.trimTypeSet w ⊆ X.trimIndex := fun _ ⟨A, _, hA⟩ ↦ ⟨A, hA⟩

/-- A point `w : W` is clean for `X` if `w ∈ X.part p` and `p ∈ X.trimTypeSet w` for some `p`. -/
def IsClean (X : PosetPartition W P) (w : W) : Prop :=
  ∃ p : P, w ∈ X.part p ∧ p ∈ X.trimTypeSet w

/-- Definitional unfolding of `PosetPartition.IsClean`. -/
theorem isClean_def (X : PosetPartition W P) (w : W) :
    X.IsClean w = (∃ p : P, w ∈ X.part p ∧ p ∈ X.trimTypeSet w) := by rfl

/-- Characterization of `PosetPartition.IsClean`. -/
@[simp, grind =] theorem isClean_iff {X : PosetPartition W P} {w : W} :
    X.IsClean w ↔ ∃ p : P, w ∈ X.part p ∧ p ∈ X.trimTypeSet w := by rfl

/-- For `w ∈ X.part p`, cleanliness reduces to `p ∈ X.trimTypeSet w`. -/
theorem isClean_iff_of_mem_part {X : PosetPartition W P} {p : P} {w : W} (hw : w ∈ X.part p) :
    X.IsClean w ↔ p ∈ X.trimTypeSet w :=
  ⟨fun ⟨_, hwq, hq⟩ ↦ X.eq_of_mem_part hw hwq ▸ hq, fun hp ↦ ⟨p, hw, hp⟩⟩

/-- A `P`-partition `X` is complete if its parts cover `W` (`X.support = Set.univ`). -/
def IsComplete (X : PosetPartition W P) : Prop := X.support = Set.univ

/-- Definitional unfolding of `PosetPartition.IsComplete`. -/
theorem isComplete_def (X : PosetPartition W P) : X.IsComplete = (X.support = Set.univ) := by rfl

/-- Characterization of `PosetPartition.IsComplete`. -/
@[simp, grind =] theorem isComplete_iff {X : PosetPartition W P} :
    X.IsComplete ↔ X.support = Set.univ := by rfl

/-- Trim-basis condition: trim compact-open sets form a neighborhood basis at every point of
`W`. -/
def HasTrimBasis (X : PosetPartition W P) : Prop :=
  ∀ w : W, ∀ U : Set W, IsOpen U → w ∈ U →
    ∃ (p : P) (A : CompactOpens W), w ∈ A ∧ (A : Set W) ⊆ U ∧ X.IsTrimSet p A

/-- Definitional unfolding of `PosetPartition.HasTrimBasis`. -/
theorem hasTrimBasis_def (X : PosetPartition W P) :
    X.HasTrimBasis = (∀ w : W, ∀ U : Set W, IsOpen U → w ∈ U →
      ∃ (p : P) (A : CompactOpens W), w ∈ A ∧ (A : Set W) ⊆ U ∧ X.IsTrimSet p A) := by rfl

/-- Characterization of `PosetPartition.HasTrimBasis`. -/
@[simp, grind =] theorem hasTrimBasis_iff {X : PosetPartition W P} :
    X.HasTrimBasis ↔ ∀ w : W, ∀ U : Set W, IsOpen U → w ∈ U →
      ∃ (p : P) (A : CompactOpens W), w ∈ A ∧ (A : Set W) ⊆ U ∧ X.IsTrimSet p A := by rfl

/-- Fullness condition: any point admitting a `p`-trim neighborhood basis for `p ∈ X.trimIndex`
lies in `X.part p`. -/
def IsFull (X : PosetPartition W P) : Prop :=
  ∀ p ∈ X.trimIndex, ∀ w : W,
    (∀ U : Set W, IsOpen U → w ∈ U →
      ∃ A : CompactOpens W, w ∈ A ∧ (A : Set W) ⊆ U ∧ X.IsTrimSet p A) → w ∈ X.part p

/-- Definitional unfolding of `PosetPartition.IsFull`. -/
theorem isFull_def (X : PosetPartition W P) :
    X.IsFull = (∀ p ∈ X.trimIndex, ∀ w : W,
      (∀ U : Set W, IsOpen U → w ∈ U →
        ∃ A : CompactOpens W, w ∈ A ∧ (A : Set W) ⊆ U ∧ X.IsTrimSet p A) → w ∈ X.part p) := by rfl

/-- Characterization of `PosetPartition.IsFull`. -/
@[simp, grind =] theorem isFull_iff {X : PosetPartition W P} :
    X.IsFull ↔ ∀ p ∈ X.trimIndex, ∀ w : W,
      (∀ U : Set W, IsOpen U → w ∈ U →
        ∃ A : CompactOpens W, w ∈ A ∧ (A : Set W) ⊆ U ∧ X.IsTrimSet p A) → w ∈ X.part p := by rfl

/-- All-points-clean condition: every point in `X.support` is clean. -/
def AllClean (X : PosetPartition W P) : Prop := ∀ w ∈ X.support, X.IsClean w

/-- Definitional unfolding of `PosetPartition.AllClean`. -/
theorem allClean_def (X : PosetPartition W P) :
    X.AllClean = (∀ w ∈ X.support, X.IsClean w) := by rfl

/-- Characterization of `PosetPartition.AllClean`. -/
@[simp, grind =] theorem allClean_iff {X : PosetPartition W P} :
    X.AllClean ↔ ∀ w ∈ X.support, X.IsClean w := by rfl

/-- Clean-density condition: clean points are dense in `X.part p` for every `p ∈ X.trimIndex`. -/
def CleanDense (X : PosetPartition W P) : Prop :=
  ∀ p ∈ X.trimIndex, X.part p ⊆ closure {w ∈ X.part p | X.IsClean w}

/-- Definitional unfolding of `PosetPartition.CleanDense`. -/
theorem cleanDense_def (X : PosetPartition W P) :
    X.CleanDense = (∀ p ∈ X.trimIndex, X.part p ⊆ closure {w ∈ X.part p | X.IsClean w}) := by rfl

/-- Characterization of `PosetPartition.CleanDense`. -/
@[simp, grind =] theorem cleanDense_iff {X : PosetPartition W P} :
    X.CleanDense ↔ ∀ p ∈ X.trimIndex, X.part p ⊆ closure {w ∈ X.part p | X.IsClean w} := by rfl

/-- Trim-parts-clean condition: every point in `X.part p` for `p ∈ X.trimIndex` is clean. -/
def TrimPartsClean (X : PosetPartition W P) : Prop :=
  ∀ p ∈ X.trimIndex, ∀ w ∈ X.part p, X.IsClean w

/-- Definitional unfolding of `PosetPartition.TrimPartsClean`. -/
theorem trimPartsClean_def (X : PosetPartition W P) :
    X.TrimPartsClean = (∀ p ∈ X.trimIndex, ∀ w ∈ X.part p, X.IsClean w) := by rfl

/-- Characterization of `PosetPartition.TrimPartsClean`. -/
@[simp, grind =] theorem trimPartsClean_iff {X : PosetPartition W P} :
    X.TrimPartsClean ↔ ∀ p ∈ X.trimIndex, ∀ w ∈ X.part p, X.IsClean w := by rfl

/-- A `P`-partition is trim if it satisfies `HasTrimBasis`, `IsFull`, and `AllClean`. -/
def IsTrim (X : PosetPartition W P) : Prop := X.HasTrimBasis ∧ X.IsFull ∧ X.AllClean

/-- Definitional unfolding of `PosetPartition.IsTrim`. -/
theorem isTrim_def (X : PosetPartition W P) :
    X.IsTrim = (X.HasTrimBasis ∧ X.IsFull ∧ X.AllClean) := by rfl

/-- Characterization of `PosetPartition.IsTrim`. -/
@[simp, grind =] theorem isTrim_iff {X : PosetPartition W P} :
    X.IsTrim ↔ X.HasTrimBasis ∧ X.IsFull ∧ X.AllClean := by rfl

/-- A `P`-partition is semi-trim if it satisfies `HasTrimBasis`, `IsFull`, and `CleanDense`. -/
def IsSemiTrim (X : PosetPartition W P) : Prop := X.HasTrimBasis ∧ X.IsFull ∧ X.CleanDense

/-- Definitional unfolding of `PosetPartition.IsSemiTrim`. -/
theorem isSemiTrim_def (X : PosetPartition W P) :
    X.IsSemiTrim = (X.HasTrimBasis ∧ X.IsFull ∧ X.CleanDense) := by rfl

/-- Characterization of `PosetPartition.IsSemiTrim`. -/
@[simp, grind =] theorem isSemiTrim_iff {X : PosetPartition W P} :
    X.IsSemiTrim ↔ X.HasTrimBasis ∧ X.IsFull ∧ X.CleanDense := by rfl

/-- A `P`-partition is strongly semi-trim if it satisfies `HasTrimBasis`, `IsFull`, and
`TrimPartsClean`. -/
def IsStronglySemiTrim (X : PosetPartition W P) : Prop :=
  X.HasTrimBasis ∧ X.IsFull ∧ X.TrimPartsClean

/-- Definitional unfolding of `PosetPartition.IsStronglySemiTrim`. -/
theorem isStronglySemiTrim_def (X : PosetPartition W P) :
    X.IsStronglySemiTrim = (X.HasTrimBasis ∧ X.IsFull ∧ X.TrimPartsClean) := by rfl

/-- Characterization of `PosetPartition.IsStronglySemiTrim`. -/
@[simp, grind =] theorem isStronglySemiTrim_iff {X : PosetPartition W P} :
    X.IsStronglySemiTrim ↔ X.HasTrimBasis ∧ X.IsFull ∧ X.TrimPartsClean := by rfl

/-- `AllClean` implies `TrimPartsClean`. -/
theorem AllClean.trimPartsClean {X : PosetPartition W P} (h : X.AllClean) :
    X.TrimPartsClean := fun p _ w hw ↦ h w (X.part_subset_support p hw)

/-- `TrimPartsClean` implies `CleanDense`. -/
theorem TrimPartsClean.cleanDense {X : PosetPartition W P} (h : X.TrimPartsClean) :
    X.CleanDense := fun p hp _ hw ↦ subset_closure ⟨hw, h p hp _ hw⟩

/-- `AllClean` implies `X.trimIndex = Set.univ`. -/
theorem AllClean.trimIndex_eq_univ {X : PosetPartition W P} (h : X.AllClean) :
    X.trimIndex = Set.univ := by
  ext p; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨w, hw⟩ := X.nonempty' p
  exact X.trimTypeSet_subset_trimIndex w ((isClean_iff_of_mem_part hw).mp
    (h w (X.part_subset_support p hw)))

/-- Every trim partition is strongly semi-trim. -/
theorem IsTrim.isStronglySemiTrim {X : PosetPartition W P} (h : X.IsTrim) :
    X.IsStronglySemiTrim := ⟨h.1, h.2.1, h.2.2.trimPartsClean⟩

/-- Every strongly semi-trim partition is semi-trim. -/
theorem IsStronglySemiTrim.isSemiTrim {X : PosetPartition W P} (h : X.IsStronglySemiTrim) :
    X.IsSemiTrim := ⟨h.1, h.2.1, h.2.2.cleanDense⟩

/-- Every trim partition is semi-trim. -/
theorem IsTrim.isSemiTrim {X : PosetPartition W P} (h : X.IsTrim) : X.IsSemiTrim :=
  h.isStronglySemiTrim.isSemiTrim

/-- Every trim partition has `X.trimIndex = Set.univ`. -/
theorem IsTrim.trimIndex_eq_univ {X : PosetPartition W P} (h : X.IsTrim) :
    X.trimIndex = Set.univ := h.2.2.trimIndex_eq_univ

/-- A homeomorphism `e : W ≃ₜ Z` is a `P`-homeomorphism from `X` to `Y` if it maps each part
`X.part p` onto `Y.part p`. -/
def IsPosetHomeomorph {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (Y : PosetPartition Z P) (e : W ≃ₜ Z) : Prop :=
  ∀ p : P, e '' X.part p = Y.part p

/-- Definitional unfolding of `PosetPartition.IsPosetHomeomorph`. -/
theorem isPosetHomeomorph_def {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (Y : PosetPartition Z P) (e : W ≃ₜ Z) :
    X.IsPosetHomeomorph Y e = (∀ p : P, e '' X.part p = Y.part p) := by rfl

/-- Characterization of `PosetPartition.IsPosetHomeomorph`. -/
@[simp, grind =] theorem isPosetHomeomorph_iff {Z : Type w} [TopologicalSpace Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P} {e : W ≃ₜ Z} :
    X.IsPosetHomeomorph Y e ↔ ∀ p : P, e '' X.part p = Y.part p := by rfl

/-- Relabelling a `P`-partition along a PO system isomorphism `e : Iso P Q`. -/
def relabel {Q : Type w} [Order.PosetOrder Q]
    (X : PosetPartition W P) (e : Order.PosetOrder.Iso P Q) : PosetPartition W Q where
  part q := X.part (e.symm q)
  nonempty' q := X.nonempty' (e.symm q)
  pairwiseDisjoint' _ _ hne := X.pairwiseDisjoint' fun h ↦ hne (iso_injective e.symm h)
  derivedSet_inter_support' q := by
    have hsup : (⋃ r : Q, X.part (e.symm r)) = ⋃ p : P, X.part p := by
      ext w; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, hr⟩,
        fun ⟨p, hp⟩ ↦ ⟨e p, (iso_symm_apply_apply e p).symm ▸ hp⟩⟩
    rw [hsup, X.derivedSet_inter_support']
    ext w; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨p, hp, hw⟩ ↦ ⟨e p, ?_, (iso_symm_apply_apply e p).symm ▸ hw⟩,
      fun ⟨r, hr, hw⟩ ↦ ⟨e.symm r, e.symm.map_lt_iff.mpr hr, hw⟩⟩
    exact iso_apply_symm_apply e q ▸ e.map_lt_iff.mpr hp

/-- Part projection of `X.relabel e`. -/
@[simp, grind =] theorem relabel_part {Q : Type w} [Order.PosetOrder Q]
    (X : PosetPartition W P) (e : Order.PosetOrder.Iso P Q) (q : Q) :
    (X.relabel e).part q = X.part (e.symm q) := by rfl

/-- Support of `X.relabel e` equals `X.support`. -/
@[simp] theorem relabel_support {Q : Type w} [Order.PosetOrder Q]
    (X : PosetPartition W P) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).support = X.support := by
  ext w; simp only [mem_support, relabel_part]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, hr⟩,
    fun ⟨p, hp⟩ ↦ ⟨e p, (iso_symm_apply_apply e p).symm ▸ hp⟩⟩

/-- Type set of `X.relabel e` is the image under `e` of `X.type Y`. -/
@[simp] theorem relabel_type {Q : Type w} [Order.PosetOrder Q]
    (X : PosetPartition W P) (e : Order.PosetOrder.Iso P Q) (Y : Set W) :
    (X.relabel e).type Y = e '' X.type Y := by
  ext q; simp only [mem_type, relabel_part, Set.mem_image]
  exact ⟨fun h ↦ ⟨e.symm q, h, iso_apply_symm_apply e q⟩,
    fun ⟨p, hp, hpq⟩ ↦ hpq ▸ (iso_symm_apply_apply e p).symm ▸ hp⟩

/-- Trim sets of `X.relabel e` correspond along `e`. -/
theorem relabel_isTrimSet_iff {Q : Type w} [Order.PosetOrder Q]
    (X : PosetPartition W P) (e : Order.PosetOrder.Iso P Q) (q : Q) (A : CompactOpens W) :
    (X.relabel e).IsTrimSet q A ↔ X.IsTrimSet (e.symm q) A := by
  have hirr : q ∈ Order.PosetOrder.irreflexiveSet Q ↔
      e.symm q ∈ Order.PosetOrder.irreflexiveSet P := not_congr e.symm.map_lt_iff.symm
  simp only [isTrimSet_iff, relabel_type, relabel_part]
  refine and_congr ?_ (imp_congr_left hirr)
  have himg : ∀ p : P, e p ∈ e '' X.type (A : Set W) ↔ p ∈ X.type (A : Set W) :=
    fun p ↦ (iso_injective e).mem_set_image
  constructor <;> intro h
  · ext p
    have hmem : e p ∈ e '' X.type (A : Set W) ↔
        e p ∈ Order.PosetOrder.upperClosure ({q} : Set Q) := by rw [h]
    rw [himg p, Order.PosetOrder.mem_upperClosure] at hmem
    rw [hmem, Order.PosetOrder.mem_upperClosure]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun hle ↦ iso_symm_apply_apply e p ▸ (iso_map_le_iff e.symm).mpr hle,
      fun hle ↦ iso_apply_symm_apply e q ▸ (iso_map_le_iff e).mpr hle⟩
  · ext r
    have hsurj : e (e.symm r) = r := iso_apply_symm_apply e r
    rw [← hsurj, himg (e.symm r), h, Order.PosetOrder.mem_upperClosure,
      Order.PosetOrder.mem_upperClosure]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun hle ↦ iso_apply_symm_apply e q ▸ (iso_map_le_iff e).mpr hle,
      fun hle ↦ iso_symm_apply_apply e (e.symm r) ▸ (iso_map_le_iff e.symm).mpr
        (hsurj.symm ▸ hle)⟩

/-- `trimIndex` of `X.relabel e` is `e '' X.trimIndex`. -/
@[simp] theorem relabel_trimIndex {Q : Type w} [Order.PosetOrder Q]
    (X : PosetPartition W P) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).trimIndex = e '' X.trimIndex := by
  ext q; simp only [mem_trimIndex, relabel_isTrimSet_iff, Set.mem_image]
  refine ⟨fun h ↦ ⟨e.symm q, h, iso_apply_symm_apply e q⟩, ?_⟩
  rintro ⟨p, hp, rfl⟩
  exact (iso_symm_apply_apply e p).symm ▸ hp

/-- Cleanliness is preserved by `relabel`. -/
theorem relabel_isClean_iff {Q : Type w} [Order.PosetOrder Q]
    (X : PosetPartition W P) (e : Order.PosetOrder.Iso P Q) (w : W) :
    (X.relabel e).IsClean w ↔ X.IsClean w := by
  refine ⟨fun ⟨q, hw, A, hwA, hA⟩ ↦ ?_, fun ⟨p, hw, A, hwA, hA⟩ ↦ ?_⟩
  · rw [relabel_part] at hw; rw [relabel_isTrimSet_iff] at hA
    exact ⟨e.symm q, hw, A, hwA, hA⟩
  · refine ⟨e p, ?_, A, hwA, ?_⟩
    · rw [relabel_part, iso_symm_apply_apply]; exact hw
    · rw [relabel_isTrimSet_iff, iso_symm_apply_apply]; exact hA

private lemma relabel_hasTrimBasis {Q : Type w} [Order.PosetOrder Q]
    {X : PosetPartition W P} (h : X.HasTrimBasis) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).HasTrimBasis := fun w U hU hw ↦ by
  obtain ⟨p, A, hwA, hAU, hA⟩ := h w U hU hw
  exact ⟨e p, A, hwA, hAU, by rw [relabel_isTrimSet_iff, iso_symm_apply_apply]; exact hA⟩

private lemma relabel_isFull {Q : Type w} [Order.PosetOrder Q]
    {X : PosetPartition W P} (h : X.IsFull) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).IsFull := fun q hq w hbas ↦ by
  rw [relabel_trimIndex] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [relabel_part, iso_symm_apply_apply]
  refine h p hp w fun U hU hw ↦ ?_
  obtain ⟨A, hwA, hAU, hA⟩ := hbas U hU hw
  rw [relabel_isTrimSet_iff, iso_symm_apply_apply] at hA
  exact ⟨A, hwA, hAU, hA⟩

/-- Completeness is preserved by `relabel`. -/
theorem IsComplete.relabel {Q : Type w} [Order.PosetOrder Q]
    {X : PosetPartition W P} (h : X.IsComplete) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).IsComplete := by rw [isComplete_iff, relabel_support]; exact isComplete_iff.mp h

/-- `IsTrim` is preserved by `relabel`. -/
theorem IsTrim.relabel {Q : Type w} [Order.PosetOrder Q]
    {X : PosetPartition W P} (h : X.IsTrim) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).IsTrim :=
  ⟨relabel_hasTrimBasis h.1 e, relabel_isFull h.2.1 e, fun w hw ↦
    (relabel_isClean_iff X e w).mpr (h.2.2 w (relabel_support X e ▸ hw))⟩

/-- `IsStronglySemiTrim` is preserved by `relabel`. -/
theorem IsStronglySemiTrim.relabel {Q : Type w} [Order.PosetOrder Q]
    {X : PosetPartition W P} (h : X.IsStronglySemiTrim) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).IsStronglySemiTrim := by
  refine ⟨relabel_hasTrimBasis h.1 e, relabel_isFull h.2.1 e, fun q hq w hw ↦ ?_⟩
  rw [relabel_trimIndex] at hq; obtain ⟨p, hp, rfl⟩ := hq
  rw [relabel_part, iso_symm_apply_apply] at hw
  exact (relabel_isClean_iff X e w).mpr (h.2.2 p hp w hw)

/-- `IsSemiTrim` is preserved by `relabel`. -/
theorem IsSemiTrim.relabel {Q : Type w} [Order.PosetOrder Q]
    {X : PosetPartition W P} (h : X.IsSemiTrim) (e : Order.PosetOrder.Iso P Q) :
    (X.relabel e).IsSemiTrim := by
  refine ⟨relabel_hasTrimBasis h.1 e, relabel_isFull h.2.1 e, fun q hq ↦ ?_⟩
  rw [relabel_trimIndex] at hq; obtain ⟨p, hp, rfl⟩ := hq
  rw [relabel_part, iso_symm_apply_apply]
  simpa only [relabel_isClean_iff] using h.2.2 p hp

end CoreDefs

section BasicProperties

variable {W : Type u} {P : Type v} [TopologicalSpace W] [Order.PosetOrder P]

/-- For any open subset `U ⊆ W`, `X.type U` is an upper set of `P`. -/
theorem isUpperSet_type (X : PosetPartition W P) {U : Set W} (hU : IsOpen U) :
    Order.PosetOrder.IsUpperSet (X.type U) := by
  rw [Order.PosetOrder.isUpperSet_iff]
  rintro p q (hlt | rfl) ⟨x, hxU, hxp⟩
  · have hx_mem : x ∈ ⋃ r ∈ {r : P | r < q}, X.part r := Set.mem_biUnion hlt hxp
    rw [← X.derivedSet_inter_support' q] at hx_mem
    obtain ⟨y, hy, _⟩ := mem_derivedSet_iff_forall_open.mp hx_mem.1 U hU hxU
    exact ⟨y, hy⟩
  · exact ⟨x, hxU, hxp⟩

/-- `X.part p ⊆ derivedSet (X.part q)` iff `p < q`. -/
theorem part_subset_derivedSet_part_iff (X : PosetPartition W P) {p q : P} :
    X.part p ⊆ derivedSet (X.part q) ↔ p < q := by
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨w, hwp⟩ := X.nonempty' p
    have hmem : w ∈ derivedSet (X.part q) ∩ ⋃ r : P, X.part r :=
      ⟨h hwp, X.part_subset_support p hwp⟩
    rw [X.derivedSet_inter_support' q] at hmem
    obtain ⟨r, hrq, hwr⟩ := Set.mem_iUnion₂.mp hmem
    exact X.eq_of_mem_part hwp hwr ▸ hrq
  · have hmem : w ∈ ⋃ r ∈ {r : P | r < q}, X.part r := Set.mem_biUnion h hw
    rw [← X.derivedSet_inter_support' q] at hmem; exact hmem.1

/-- If `w ∈ X.part p` and `w ∈ closure (X.part q)`, then `Order.PosetOrder.le p q`. -/
theorem le_of_mem_part_of_mem_closure (X : PosetPartition W P) {p q : P} {w : W}
    (hwp : w ∈ X.part p) (hwq : w ∈ closure (X.part q)) : Order.PosetOrder.le p q := by
  rw [closure_eq_self_union_derivedSet] at hwq
  rcases hwq with hwq | hwd
  · exact Or.inr (X.eq_of_mem_part hwp hwq)
  · have hmem : w ∈ derivedSet (X.part q) ∩ ⋃ r : P, X.part r :=
      ⟨hwd, X.part_subset_support p hwp⟩
    rw [X.derivedSet_inter_support' q] at hmem
    obtain ⟨r, hrq, hwr⟩ := Set.mem_iUnion₂.mp hmem
    exact Or.inl (X.eq_of_mem_part hwp hwr ▸ hrq)

/-- `X.part p ⊆ closure (X.part q)` iff `Order.PosetOrder.le p q`. -/
theorem part_subset_closure_part_iff (X : PosetPartition W P) {p q : P} :
    X.part p ⊆ closure (X.part q) ↔ Order.PosetOrder.le p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hwp⟩ := X.nonempty' p
    exact X.le_of_mem_part_of_mem_closure hwp (h hwp)
  · rcases h with hlt | rfl
    · exact (X.part_subset_derivedSet_part_iff.mpr hlt).trans (derivedSet_subset_closure _)
    · exact subset_closure

/-- Points in an irreflexive part `X.part p` are isolated inside `X.part p`. -/
theorem notMem_derivedSet_self_of_mem_irreflexiveSet (X : PosetPartition W P) {p : P}
    (hp : p ∈ Order.PosetOrder.irreflexiveSet P) {w : W} (hw : w ∈ X.part p) :
    w ∉ derivedSet (X.part p) := fun hwd ↦ by
  have hmem : w ∈ derivedSet (X.part p) ∩ ⋃ r : P, X.part r :=
    ⟨hwd, X.part_subset_support p hw⟩
  rw [X.derivedSet_inter_support' p] at hmem
  obtain ⟨r, hrp, hwr⟩ := Set.mem_iUnion₂.mp hmem
  exact hp (X.eq_of_mem_part hw hwr ▸ hrp)

/-- Sub-compact-open stability: if `A` is `p`-trim and `w ∈ X.part p` belongs to `B ≤ A`, then
`B` is also `p`-trim. -/
theorem IsTrimSet.of_le_of_mem_part {X : PosetPartition W P} {p : P} {A B : CompactOpens W}
    (hA : X.IsTrimSet p A) {w : W} (hw : w ∈ X.part p) (hwB : w ∈ B) (hBA : B ≤ A) :
    X.IsTrimSet p B := by
  refine ⟨Set.Subset.antisymm ((X.type_mono hBA).trans hA.1.subset) ?_,
    fun hp ↦ (hA.2 hp).anti (Set.inter_subset_inter_left _ hBA)⟩
  rintro q ⟨_, rfl, hpq⟩
  exact Order.PosetOrder.isUpperSet_iff.mp (X.isUpperSet_type B.isOpen) hpq ⟨w, hwB, hw⟩

/-- If `A` is `p`-trim with `p ∈ irreflexiveSet P`, then `(A : Set W) ∩ X.part p` is a singleton
`{w}` with `w ∉ derivedSet (X.part p)`. -/
theorem IsTrimSet.eq_singleton_and_notMem_derivedSet {X : PosetPartition W P} {p : P}
    {A : CompactOpens W} (hA : X.IsTrimSet p A) (hp : p ∈ Order.PosetOrder.irreflexiveSet P) :
    ∃ w : W, (A : Set W) ∩ X.part p = {w} ∧ w ∉ derivedSet (X.part p) := by
  obtain ⟨w, hw⟩ := hA.nonempty_inter_part
  exact ⟨w, Set.ext fun y ↦ ⟨fun hy ↦ hA.2 hp hy hw, fun hy ↦ hy ▸ hw⟩,
    X.notMem_derivedSet_self_of_mem_irreflexiveSet hp hw.2⟩

/-- Union absorption: if `A` is `p`-trim and every index in `X.type B` satisfies `p < r` (which for
`p ∈ reflexiveSet P` is equivalent to `le p r`), then `A ⊔ B` is `p`-trim. -/
theorem IsTrimSet.sup {X : PosetPartition W P} {p : P} {A B : CompactOpens W}
    (hA : X.IsTrimSet p A) (hB : X.type (B : Set W) ⊆ {r : P | p < r}) :
    X.IsTrimSet p (A ⊔ B) := by
  refine ⟨?_, fun hp ↦ ?_⟩
  · change X.type ((A : Set W) ∪ (B : Set W)) = Order.PosetOrder.upperClosure {p}
    rw [X.type_union, hA.1, Set.union_eq_left]
    exact fun r hr ↦ ⟨p, rfl, Order.PosetOrder.le_of_lt (hB hr)⟩
  · have hdisj : (B : Set W) ∩ X.part p = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hp (hB ⟨w, hw⟩)
    change Set.Subsingleton (((A : Set W) ∪ (B : Set W)) ∩ X.part p)
    rw [Set.union_inter_distrib_right, hdisj, Set.union_empty]; exact hA.2 hp

/-- Union absorption for reflexive `p`: if `A` is `p`-trim, `p ∈ reflexiveSet P`, and
`X.type B ⊆ upperClosure {p}`, then `A ⊔ B` is `p`-trim. -/
theorem IsTrimSet.sup_of_mem_reflexiveSet {X : PosetPartition W P} {p : P} {A B : CompactOpens W}
    (hA : X.IsTrimSet p A) (hp : p ∈ Order.PosetOrder.reflexiveSet P)
    (hB : X.type (B : Set W) ⊆ Order.PosetOrder.upperClosure {p}) :
    X.IsTrimSet p (A ⊔ B) :=
  hA.sup fun _ hr ↦ let ⟨_, heq, hpr⟩ := hB hr; Order.PosetOrder.lt_of_lt_of_le (heq ▸ hp) hpr

/-- Difference preservation: in a Hausdorff space, if `A` is `p`-trim and `(A \ B) ∩ X.part p` is
nonempty, then `A \ B` is `p`-trim. -/
theorem IsTrimSet.sdiff_of_nonempty [T2Space W] {X : PosetPartition W P} {p : P}
    {A B : CompactOpens W} (hA : X.IsTrimSet p A)
    (hne : (((A \ B : CompactOpens W) : Set W) ∩ X.part p).Nonempty) :
    X.IsTrimSet p (A \ B) := by
  obtain ⟨w, hwAB, hwp⟩ := hne; exact hA.of_le_of_mem_part hwp hwAB sdiff_le

/-- Difference preservation when `p ∉ X.type B`: in a Hausdorff space, if `A` is `p`-trim and
`p ∉ X.type B`, then `A \ B` is `p`-trim. -/
theorem IsTrimSet.sdiff_of_notMem_type [T2Space W] {X : PosetPartition W P} {p : P}
    {A B : CompactOpens W} (hA : X.IsTrimSet p A) (hB : p ∉ X.type (B : Set W)) :
    X.IsTrimSet p (A \ B) := by
  obtain ⟨w, hwA, hwp⟩ := hA.nonempty_inter_part
  exact hA.sdiff_of_nonempty ⟨w, ⟨hwA, fun hwB ↦ hB ⟨w, hwB, hwp⟩⟩, hwp⟩

/-- Trim-set splitting for semi-trim partitions: if `A` is `p`-trim, `p < q`, and `q ∈ X.trimIndex`
in a Boolean space `W`, then there exists `B ≤ A` which is `q`-trim while `A \ B` remains `p`-trim.
-/
theorem IsSemiTrim.exists_trimSet_le_and_sdiff [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) {p q : P} {A : CompactOpens W} (hA : X.IsTrimSet p A) (hpq : p < q)
    (hq : q ∈ X.trimIndex) :
    ∃ B : CompactOpens W, B ≤ A ∧ X.IsTrimSet q B ∧ X.IsTrimSet p (A \ B) := by
  by_cases hne : p = q
  · subst hne
    obtain ⟨x, hxA, hxp⟩ := hA.nonempty_inter_part
    have hxd : x ∈ derivedSet (X.part p) := (X.part_subset_derivedSet_part_iff.mpr hpq) hxp
    obtain ⟨z, ⟨hzA, hzp⟩, hzx⟩ := mem_derivedSet_iff_forall_open.mp hxd A A.isOpen hxA
    have hUo : IsOpen ((A : Set W) \ {x}) := A.isOpen.sdiff isClosed_singleton
    obtain ⟨y, ⟨hyA, hyx⟩, hyp, hyc⟩ :=
      mem_closure_iff.mp (hX.2.2 p hq hzp) ((A : Set W) \ {x}) hUo ⟨hzA, hzx⟩
    obtain ⟨B₀, hyB₀, hB₀⟩ := (isClean_iff_of_mem_part hyp).mp hyc
    obtain ⟨K, hyK, hKU⟩ := IsBooleanSpace.exists_compactOpens_subset hUo ⟨hyA, hyx⟩
    exact ⟨B₀ ⊓ K, inf_le_right.trans fun w hw ↦ (hKU hw).1,
      hB₀.of_le_of_mem_part hyp ⟨hyB₀, hyK⟩ inf_le_left,
      hA.sdiff_of_nonempty ⟨x, ⟨hxA, fun ⟨_, hxK⟩ ↦ (hKU hxK).2 rfl⟩, hxp⟩⟩
  · have hqA : ((A : Set W) ∩ X.part q).Nonempty := by
      have hmem : q ∈ X.type (A : Set W) := by
        rw [hA.1]; exact ⟨p, rfl, Order.PosetOrder.le_of_lt hpq⟩
      exact hmem
    obtain ⟨z, hzA, hzq⟩ := hqA
    obtain ⟨y, hyA, hyq, hyc⟩ := mem_closure_iff.mp (hX.2.2 q hq hzq) (A : Set W) A.isOpen hzA
    obtain ⟨B₀, hyB₀, hB₀⟩ := (isClean_iff_of_mem_part hyq).mp hyc
    have hB : X.IsTrimSet q (B₀ ⊓ A) := hB₀.of_le_of_mem_part hyq ⟨hyB₀, hyA⟩ inf_le_left
    have hp_not : p ∉ X.type ((B₀ ⊓ A : CompactOpens W) : Set W) := by
      rw [hB.1]; rintro ⟨_, rfl, hqp⟩
      exact hne (Order.PosetOrder.le_antisymm (Order.PosetOrder.le_of_lt hpq) hqp)
    exact ⟨B₀ ⊓ A, inf_le_right, hB, hA.sdiff_of_notMem_type hp_not⟩

/-- Trim-set splitting for trim partitions (`q ∈ X.trimIndex` holds automatically). -/
theorem IsTrim.exists_trimSet_le_and_sdiff [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsTrim) {p q : P} {A : CompactOpens W} (hA : X.IsTrimSet p A) (hpq : p < q) :
    ∃ B : CompactOpens W, B ≤ A ∧ X.IsTrimSet q B ∧ X.IsTrimSet p (A \ B) :=
  hX.isSemiTrim.exists_trimSet_le_and_sdiff hA hpq (hX.trimIndex_eq_univ ▸ trivial)

/-- Restriction of a `P`-partition `X` to a compact-open subspace `A : CompactOpens W`, indexed by
the sub-PO system `↥(X.type A)`. -/
def restrict (X : PosetPartition W P) (A : CompactOpens W) :
    PosetPartition (A : Set W) ↥(X.type (A : Set W)) where
  part p := Subtype.val ⁻¹' X.part p.1
  nonempty' p := let ⟨w, hwA, hwp⟩ := p.2; ⟨⟨w, hwA⟩, hwp⟩
  pairwiseDisjoint' _ _ hne := Set.disjoint_left.mpr fun _ hxp hxq ↦
    hne (Subtype.ext (X.eq_of_mem_part hxp hxq))
  derivedSet_inter_support' p := by
    ext x
    have hder : x ∈ derivedSet (Subtype.val ⁻¹' X.part p.1 : Set (A : Set W)) ↔
        x.1 ∈ derivedSet (X.part p.1) := by
      rw [mem_derivedSet_iff_forall_open, mem_derivedSet_iff_forall_open]
      refine ⟨fun h V hV hxV ↦ ?_, fun h U hU hxU ↦ ?_⟩
      · obtain ⟨y, ⟨hyU, hyp⟩, hyx⟩ :=
          h (Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val) hxV
        exact ⟨y.1, ⟨hyU, hyp⟩, fun heq ↦ hyx (Subtype.ext heq)⟩
      · obtain ⟨z, ⟨⟨y, hyU, rfl⟩, hyp⟩, hzx⟩ :=
          h (Subtype.val '' U) (A.isOpen.isOpenMap_subtype_val U hU) ⟨x, hxU, rfl⟩
        exact ⟨y, ⟨hyU, hyp⟩, fun heq ↦ hzx (congrArg Subtype.val heq)⟩
    have hsup : (x ∈ ⋃ q : ↥(X.type (A : Set W)), Subtype.val ⁻¹' X.part q.1) ↔
        x.1 ∈ ⋃ r : P, X.part r := by
      simp only [Set.mem_iUnion, Set.mem_preimage]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, hq⟩, fun ⟨r, hr⟩ ↦ ⟨⟨r, x.1, x.2, hr⟩, hr⟩⟩
    simp only [Set.mem_inter_iff, hder, hsup]
    change x.1 ∈ derivedSet (X.part p.1) ∩ (⋃ r : P, X.part r) ↔ _
    rw [X.derivedSet_inter_support' p.1]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨r, hrp, hxr⟩ ↦ ⟨⟨r, x.1, x.2, hxr⟩, hrp, hxr⟩,
      fun ⟨q, hqp, hxq⟩ ↦ ⟨q.1, hqp, hxq⟩⟩

/-- Part projection of `X.restrict A`. -/
@[simp, grind =] theorem restrict_part (X : PosetPartition W P) (A : CompactOpens W)
    (p : ↥(X.type (A : Set W))) : (X.restrict A).part p = Subtype.val ⁻¹' X.part p.1 := by rfl

/-- Trim sets of `X.restrict A` correspond along `CompactOpens.subspaceCompactOpensOrderIso A`. -/
theorem restrict_isTrimSet_iff (X : PosetPartition W P) (A : CompactOpens W)
    (p : ↥(X.type (A : Set W))) (K : CompactOpens (A : Set W)) :
    (X.restrict A).IsTrimSet p K ↔
      X.IsTrimSet p.1 ((CompactOpens.subspaceCompactOpensOrderIso A).symm K).1 := by
  set B := ((CompactOpens.subspaceCompactOpensOrderIso A).symm K).1
  have hBcoe : (B : Set W) = Subtype.val '' (K : Set (A : Set W)) :=
    CompactOpens.coe_subspaceCompactOpensOrderIso_symm_apply A K
  have hBA : (B : Set W) ⊆ (A : Set W) :=
    ((CompactOpens.subspaceCompactOpensOrderIso A).symm K).2
  have htype : ∀ q : ↥(X.type (A : Set W)),
      q ∈ (X.restrict A).type (K : Set (A : Set W)) ↔ q.1 ∈ X.type (B : Set W) := by
    intro q; simp only [mem_type, restrict_part, hBcoe]
    refine ⟨fun ⟨x, hxK, hxp⟩ ↦ ⟨x.1, ⟨x, hxK, rfl⟩, hxp⟩, ?_⟩
    rintro ⟨_, ⟨x, hxK, rfl⟩, hwp⟩; exact ⟨x, hxK, hwp⟩
  have hsub : Set.Subsingleton ((K : Set (A : Set W)) ∩ (X.restrict A).part p) ↔
      Set.Subsingleton ((B : Set W) ∩ X.part p.1) := by
    rw [restrict_part, hBcoe]
    refine ⟨?_, fun h x₁ ⟨hx₁, hp₁⟩ x₂ ⟨hx₂, hp₂⟩ ↦
      Subtype.ext (h ⟨⟨x₁, hx₁, rfl⟩, hp₁⟩ ⟨⟨x₂, hx₂, rfl⟩, hp₂⟩)⟩
    rintro h _ ⟨⟨x₁, hx₁, rfl⟩, hp₁⟩ _ ⟨⟨x₂, hx₂, rfl⟩, hp₂⟩
    exact congrArg Subtype.val (h ⟨hx₁, hp₁⟩ ⟨hx₂, hp₂⟩)
  rw [isTrimSet_iff, isTrimSet_iff]
  refine and_congr ?_ (imp_congr Iff.rfl hsub)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext r
    by_cases hrA : r ∈ X.type (A : Set W)
    · have hmem : (⟨r, hrA⟩ : ↥(X.type (A : Set W))) ∈ (X.restrict A).type (K : Set (A : Set W)) ↔
          (⟨r, hrA⟩ : ↥(X.type (A : Set W))) ∈ Order.PosetOrder.upperClosure {p} := by rw [h]
      rw [htype ⟨r, hrA⟩, Order.PosetOrder.mem_upperClosure] at hmem
      rw [Order.PosetOrder.mem_upperClosure]
      simpa only [Set.mem_singleton_iff, exists_eq_left, Order.PosetOrder.subtype_le_iff] using hmem
    · refine ⟨fun hrB ↦ (hrA (X.type_mono hBA hrB)).elim, fun hr ↦ ?_⟩
      obtain ⟨_, rfl, hpr⟩ := hr
      exact (hrA (Order.PosetOrder.isUpperSet_iff.mp (X.isUpperSet_type A.isOpen) hpr p.2)).elim
  · ext q
    rw [htype q, h, Order.PosetOrder.mem_upperClosure, Order.PosetOrder.mem_upperClosure]
    simp only [Set.mem_singleton_iff, exists_eq_left, Order.PosetOrder.subtype_le_iff]

/-- `IsTrim` is preserved under restriction to any compact-open subspace in a quasi-separated
space (in particular, any Boolean space). -/
theorem IsTrim.restrict [QuasiSeparatedSpace W] {X : PosetPartition W P} (hX : X.IsTrim)
    (A : CompactOpens W) : (X.restrict A).IsTrim := by
  refine ⟨fun x U hU hxU ↦ ?_, fun p hp x hbas ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨q, B, hxB, hBU, hB⟩ :=
      hX.1 x.1 (Subtype.val '' U) (A.isOpen.isOpenMap_subtype_val U hU) ⟨x, hxU, rfl⟩
    have hBA : B ≤ A := hBU.trans (Subtype.coe_image_subset (A : Set W) U)
    have hqA : q ∈ X.type (A : Set W) := X.type_mono hBA hB.nonempty_inter_part
    refine ⟨⟨q, hqA⟩, CompactOpens.subspaceCompactOpensOrderIso A ⟨B, hBA⟩, hxB, ?_, ?_⟩
    · intro y hyK; obtain ⟨z, hzU, hzy⟩ := hBU hyK; exact Subtype.ext hzy ▸ hzU
    · rw [restrict_isTrimSet_iff, OrderIso.symm_apply_apply]; exact hB
  · obtain ⟨K₀, hK₀⟩ := mem_trimIndex.mp hp
    rw [restrict_isTrimSet_iff] at hK₀
    refine hX.2.1 p.1 ⟨_, hK₀⟩ x.1 fun V hV hxV ↦ ?_
    obtain ⟨K, hxK, hKV, hK⟩ := hbas (Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val) hxV
    rw [restrict_isTrimSet_iff] at hK
    refine ⟨((CompactOpens.subspaceCompactOpensOrderIso A).symm K).1, ⟨x, hxK, rfl⟩, ?_, hK⟩
    rw [CompactOpens.coe_subspaceCompactOpensOrderIso_symm_apply]
    rintro _ ⟨y, hyK, rfl⟩; exact hKV hyK
  · obtain ⟨p, hxp⟩ := mem_support.mp hx
    have hxp' : x.1 ∈ X.part p.1 := hxp
    obtain ⟨B₀, hxB₀, hB₀⟩ :=
      (isClean_iff_of_mem_part hxp').mp (hX.2.2 x.1 (X.part_subset_support p.1 hxp'))
    have hle : B₀ ⊓ A ≤ A := inf_le_right
    have hBA : X.IsTrimSet p.1 (B₀ ⊓ A) := hB₀.of_le_of_mem_part hxp' ⟨hxB₀, x.2⟩ inf_le_left
    refine (isClean_iff_of_mem_part hxp).mpr (mem_trimTypeSet.mpr
      ⟨CompactOpens.subspaceCompactOpensOrderIso A ⟨B₀ ⊓ A, hle⟩, ⟨hxB₀, x.2⟩, ?_⟩)
    rw [restrict_isTrimSet_iff, OrderIso.symm_apply_apply]; exact hBA

end BasicProperties

section IdealsAndRealization

variable {W : Type u} {P : Type v} [TopologicalSpace W] [Order.PosetOrder P]

private def hasTrimBasisIdeal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.HasTrimBasis) (w : W) : Order.PosetOrder.Ideal ↥X.trimIndex where
  carrier := {p : ↥X.trimIndex | p.1 ∈ X.trimTypeSet w}
  nonempty' := by
    obtain ⟨p, A, hwA, _, hA⟩ := hX w Set.univ isOpen_univ (Set.mem_univ w)
    exact ⟨⟨p, A, hA⟩, A, hwA, hA⟩
  lower' p q hpq hq := by
    obtain ⟨A, hwA, hA⟩ := hq
    rcases Order.PosetOrder.subtype_le_iff.mp hpq with hlt | heq
    · obtain ⟨B, hB⟩ := p.2
      exact ⟨B ⊔ A, Or.inr hwA, hB.sup fun r hr ↦ by
        rw [hA.1] at hr; obtain ⟨_, rfl, hqr⟩ := hr
        exact Order.PosetOrder.lt_of_lt_of_le hlt hqr⟩
    · exact ⟨A, hwA, heq ▸ hA⟩
  directed' p₁ hp₁ p₂ hp₂ := by
    obtain ⟨A₁, hw₁, hA₁⟩ := hp₁
    obtain ⟨A₂, hw₂, hA₂⟩ := hp₂
    obtain ⟨r, C, hwC, hCA, hC⟩ :=
      hX w ((A₁ ⊓ A₂ : CompactOpens W) : Set W) (A₁ ⊓ A₂).isOpen ⟨hw₁, hw₂⟩
    have hr₁ : r ∈ X.type (A₁ : Set W) :=
      X.type_mono (hCA.trans Set.inter_subset_left) hC.nonempty_inter_part
    have hr₂ : r ∈ X.type (A₂ : Set W) :=
      X.type_mono (hCA.trans Set.inter_subset_right) hC.nonempty_inter_part
    rw [hA₁.1] at hr₁; obtain ⟨_, rfl, h₁⟩ := hr₁
    rw [hA₂.1] at hr₂; obtain ⟨_, rfl, h₂⟩ := hr₂
    exact ⟨⟨r, C, hC⟩, ⟨C, hwC, hC⟩, Order.PosetOrder.subtype_le_iff.mpr h₁,
      Order.PosetOrder.subtype_le_iff.mpr h₂⟩

/-- For a semi-trim `P`-partition `X` of a Boolean space `W` and `w : W`, `X.trimTypeSet w`
forms an ideal of `↥X.trimIndex`. -/
def semiTrimIdeal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (w : W) : Order.PosetOrder.Ideal ↥X.trimIndex :=
  hasTrimBasisIdeal hX.1 w

/-- Membership in `X.semiTrimIdeal hX w`. -/
@[simp, grind =] theorem mem_semiTrimIdeal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (w : W) {p : ↥X.trimIndex} :
    p ∈ X.semiTrimIdeal hX w ↔ p.1 ∈ X.trimTypeSet w := by rfl

/-- Image of `(X.semiTrimIdeal hX w).carrier` in `P` equals `X.trimTypeSet w`. -/
@[simp] theorem image_coe_semiTrimIdeal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) (w : W) :
    Subtype.val '' (X.semiTrimIdeal hX w).carrier = X.trimTypeSet w := by
  ext p; simp only [Set.mem_image, Order.PosetOrder.Ideal.mem_coe, mem_semiTrimIdeal]
  exact ⟨fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hq,
    fun hp ↦ ⟨⟨p, X.trimTypeSet_subset_trimIndex w hp⟩, hp, rfl⟩⟩

/-- For a trim `P`-partition `X` of a Boolean space `W` and `w : W`, `X.trimTypeSet w` forms an
ideal of `P`. -/
def trimIdeal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsTrim) (w : W) : Order.PosetOrder.Ideal P where
  carrier := X.trimTypeSet w
  nonempty' := by
    obtain ⟨p, hp⟩ := (X.semiTrimIdeal hX.isSemiTrim w).nonempty
    exact ⟨p.1, (mem_semiTrimIdeal hX.isSemiTrim w).mp hp⟩
  lower' p q hpq hq := by
    let p' : ↥X.trimIndex := ⟨p, hX.trimIndex_eq_univ ▸ trivial⟩
    let q' : ↥X.trimIndex := ⟨q, hX.trimIndex_eq_univ ▸ trivial⟩
    exact (mem_semiTrimIdeal hX.isSemiTrim w (p := p')).mp
      ((X.semiTrimIdeal hX.isSemiTrim w).lower (Order.PosetOrder.subtype_le_iff.mpr hpq)
        ((mem_semiTrimIdeal hX.isSemiTrim w (p := q')).mpr hq))
  directed' p₁ hp₁ p₂ hp₂ := by
    let p₁' : ↥X.trimIndex := ⟨p₁, hX.trimIndex_eq_univ ▸ trivial⟩
    let p₂' : ↥X.trimIndex := ⟨p₂, hX.trimIndex_eq_univ ▸ trivial⟩
    obtain ⟨r, hr, hle₁, hle₂⟩ := (X.semiTrimIdeal hX.isSemiTrim w).directed
      ((mem_semiTrimIdeal hX.isSemiTrim w (p := p₁')).mpr hp₁)
      ((mem_semiTrimIdeal hX.isSemiTrim w (p := p₂')).mpr hp₂)
    exact ⟨r.1, (mem_semiTrimIdeal hX.isSemiTrim w).mp hr,
      Order.PosetOrder.subtype_le_iff.mp hle₁, Order.PosetOrder.subtype_le_iff.mp hle₂⟩

/-- Membership in `X.trimIdeal hX w`. -/
@[simp, grind =] theorem mem_trimIdeal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsTrim) (w : W) {p : P} :
    p ∈ X.trimIdeal hX w ↔ p ∈ X.trimTypeSet w := by rfl

/-- Carrier of `X.trimIdeal hX w` equals `X.trimTypeSet w`. -/
@[simp] theorem carrier_trimIdeal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsTrim) (w : W) :
    (X.trimIdeal hX w).carrier = X.trimTypeSet w := by rfl

/-- Neighborhood-basis least-upper-bound property: if `w ∈ X.part p` and `V ⊆ X.trimNhds w` is
a neighborhood basis at `w`, then `p` is the least upper bound of
`{q : P | ∃ A ∈ V, X.IsTrimSet q A}`. -/
theorem isLUB_trimNhds_basis {X : PosetPartition W P} {p : P} {w : W} (hw : w ∈ X.part p)
    {V : Set (CompactOpens W)} (hV : V ⊆ X.trimNhds w)
    (hbas : ∀ U : Set W, IsOpen U → w ∈ U → ∃ A ∈ V, (A : Set W) ⊆ U) :
    Order.PosetOrder.IsLUB {q : P | ∃ A ∈ V, X.IsTrimSet q A} p := by
  rw [Order.PosetOrder.isLUB_iff]
  refine ⟨fun q ⟨A, hAV, hA⟩ ↦ ?_, fun u hu ↦ ?_⟩
  · have hwA : w ∈ A := (mem_trimNhds.mp (hV hAV)).1
    have hpA : p ∈ X.type (A : Set W) := ⟨w, hwA, hw⟩
    rw [hA.1] at hpA; obtain ⟨_, rfl, hqp⟩ := hpA; exact hqp
  · refine X.le_of_mem_part_of_mem_closure hw (mem_closure_iff.mpr fun U hU hwU ↦ ?_)
    obtain ⟨A, hAV, hAU⟩ := hbas U hU hwU
    obtain ⟨_, q, hA⟩ := mem_trimNhds.mp (hV hAV)
    have hqu : Order.PosetOrder.le q u := hu q ⟨A, hAV, hA⟩
    have huA : u ∈ X.type (A : Set W) := by rw [hA.1]; exact ⟨q, rfl, hqu⟩
    exact huA.mono (Set.inter_subset_inter_left _ hAU)

/-- For a semi-trim `P`-partition `X` and `w ∈ X.part p`, `p` is the least upper bound in `P` of
`X.trimTypeSet w`. -/
theorem IsSemiTrim.isLUB_trimTypeSet {X : PosetPartition W P} (hX : X.IsSemiTrim)
    {p : P} {w : W} (hw : w ∈ X.part p) : Order.PosetOrder.IsLUB (X.trimTypeSet w) p := by
  have heq : {q : P | ∃ A ∈ X.trimNhds w, X.IsTrimSet q A} = X.trimTypeSet w := by
    ext q; simp only [Set.mem_ofPred_eq, mem_trimNhds, mem_trimTypeSet]
    exact ⟨fun ⟨A, ⟨hwA, _⟩, hA⟩ ↦ ⟨A, hwA, hA⟩,
      fun ⟨A, hwA, hA⟩ ↦ ⟨A, ⟨hwA, q, hA⟩, hA⟩⟩
  rw [← heq]
  exact X.isLUB_trimNhds_basis hw Set.Subset.rfl fun U hU hwU ↦ by
    obtain ⟨q, A, hwA, hAU, hA⟩ := hX.1 w U hU hwU
    exact ⟨A, mem_trimNhds.mpr ⟨hwA, q, hA⟩, hAU⟩

/-- Least-upper-bound property for `trimTypeSet` in trim partitions. -/
theorem IsTrim.isLUB_trimTypeSet {X : PosetPartition W P} (hX : X.IsTrim)
    {p : P} {w : W} (hw : w ∈ X.part p) : Order.PosetOrder.IsLUB (X.trimTypeSet w) p :=
  hX.isSemiTrim.isLUB_trimTypeSet hw

/-- Principal-ideal characterization on `↥X.trimIndex`: for a semi-trim `P`-partition `X` of a
Boolean space `W` and `p : ↥X.trimIndex`, `X.semiTrimIdeal hX w = Ideal.principal p` iff
`w ∈ X.part p.1` and `X.IsClean w`. -/
theorem IsSemiTrim.semiTrimIdeal_eq_principal_iff [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) {w : W} {p : ↥X.trimIndex} :
    X.semiTrimIdeal hX w = Order.PosetOrder.Ideal.principal p ↔
      w ∈ X.part p.1 ∧ X.IsClean w := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hw, hcl⟩ ↦ ?_⟩
  · have hp_mem : p.1 ∈ X.trimTypeSet w := by
      have : p ∈ X.semiTrimIdeal hX w := by
        rw [hEq]; exact Order.PosetOrder.Ideal.mem_principal.mpr (Order.PosetOrder.le_refl p)
      exact (mem_semiTrimIdeal hX w).mp this
    obtain ⟨B₀, hwB₀, hB₀⟩ := mem_trimTypeSet.mp hp_mem
    have hwp : w ∈ X.part p.1 := hX.2.1 p.1 p.2 w fun U hU hwU ↦ by
      obtain ⟨q, C, hwC, hCU, hC⟩ := hX.1 w (U ∩ B₀) (hU.inter B₀.isOpen) ⟨hwU, hwB₀⟩
      have hq_idx : q ∈ X.trimIndex := ⟨C, hC⟩
      have hqp : Order.PosetOrder.le q p.1 := by
        have hqm : (⟨q, hq_idx⟩ : ↥X.trimIndex) ∈ X.semiTrimIdeal hX w :=
          (mem_semiTrimIdeal hX w).mpr (mem_trimTypeSet.mpr ⟨C, hwC, hC⟩)
        rw [hEq, Order.PosetOrder.Ideal.mem_principal, Order.PosetOrder.subtype_le_iff] at hqm
        exact hqm
      have hpq : Order.PosetOrder.le p.1 q := by
        have hqB₀ : q ∈ X.type (B₀ : Set W) :=
          X.type_mono (hCU.trans Set.inter_subset_right) hC.nonempty_inter_part
        rw [hB₀.1] at hqB₀; obtain ⟨_, rfl, hpq⟩ := hqB₀; exact hpq
      exact ⟨C, hwC, hCU.trans Set.inter_subset_left,
        Order.PosetOrder.le_antisymm hpq hqp ▸ hC⟩
    exact ⟨hwp, (isClean_iff_of_mem_part hwp).mpr hp_mem⟩
  · ext q
    rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe,
      mem_semiTrimIdeal, Order.PosetOrder.Ideal.mem_principal, Order.PosetOrder.subtype_le_iff]
    have hp_mem : p.1 ∈ X.trimTypeSet w := (isClean_iff_of_mem_part hw).mp hcl
    exact ⟨fun hq ↦ (hX.isLUB_trimTypeSet hw).1 q.1 hq, fun hqp ↦
      (mem_semiTrimIdeal hX w).mp ((X.semiTrimIdeal hX w).lower
        (Order.PosetOrder.subtype_le_iff.mpr hqp) ((mem_semiTrimIdeal hX w).mpr hp_mem))⟩

/-- Clean-point ideal characterization: for a semi-trim `P`-partition `X` of a Boolean space
`W`, `w` is clean iff `X.trimTypeSet w = {q ∈ X.trimIndex | le q p}` for some `p ∈ X.trimIndex`. -/
theorem IsSemiTrim.isClean_iff_exists_principal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsSemiTrim) {w : W} :
    X.IsClean w ↔ ∃ p ∈ X.trimIndex,
      X.trimTypeSet w = {q ∈ X.trimIndex | Order.PosetOrder.le q p} := by
  refine ⟨fun hcl ↦ ?_, fun ⟨p, hp, hEq⟩ ↦ ?_⟩
  · obtain ⟨p, hwp, hp_mem⟩ := isClean_iff.mp hcl
    have hp_idx : p ∈ X.trimIndex := X.trimTypeSet_subset_trimIndex w hp_mem
    have hpr := (hX.semiTrimIdeal_eq_principal_iff (p := ⟨p, hp_idx⟩)).mpr ⟨hwp, hcl⟩
    refine ⟨p, hp_idx, ?_⟩
    rw [← image_coe_semiTrimIdeal hX w, hpr]
    ext q
    simp only [Set.mem_image, Order.PosetOrder.Ideal.mem_coe,
      Order.PosetOrder.Ideal.mem_principal, Order.PosetOrder.subtype_le_iff, Set.mem_sep_iff]
    exact ⟨fun ⟨r, hr, hrq⟩ ↦ hrq ▸ ⟨r.2, hr⟩, fun ⟨hq, hqp⟩ ↦ ⟨⟨q, hq⟩, hqp, rfl⟩⟩
  · refine ((hX.semiTrimIdeal_eq_principal_iff (p := ⟨p, hp⟩)).mp ?_).2
    ext q
    rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe,
      mem_semiTrimIdeal, hEq, Order.PosetOrder.Ideal.mem_principal,
      Order.PosetOrder.subtype_le_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨q.2, h⟩⟩

/-- Principal-ideal characterization for trim partitions (`w ∈ X.part p` iff
`X.trimIdeal hX w = Ideal.principal p`). -/
theorem IsTrim.trimIdeal_eq_principal_iff [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsTrim) {w : W} {p : P} :
    X.trimIdeal hX w = Order.PosetOrder.Ideal.principal p ↔ w ∈ X.part p := by
  have hp_idx : p ∈ X.trimIndex := hX.trimIndex_eq_univ ▸ trivial
  have heq : X.trimIdeal hX w = Order.PosetOrder.Ideal.principal p ↔
      X.semiTrimIdeal hX.isSemiTrim w = Order.PosetOrder.Ideal.principal ⟨p, hp_idx⟩ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext q
      rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe, mem_semiTrimIdeal,
        ← mem_trimIdeal hX, h, Order.PosetOrder.Ideal.mem_principal,
        Order.PosetOrder.Ideal.mem_principal, Order.PosetOrder.subtype_le_iff]
    · ext q
      rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe]
      have hq : q ∈ X.trimIndex := hX.trimIndex_eq_univ ▸ trivial
      have hmem : (⟨q, hq⟩ : ↥X.trimIndex) ∈ X.semiTrimIdeal hX.isSemiTrim w ↔
          (⟨q, hq⟩ : ↥X.trimIndex) ∈ Order.PosetOrder.Ideal.principal ⟨p, hp_idx⟩ := by rw [h]
      simpa only [mem_semiTrimIdeal, ← mem_trimIdeal hX, Order.PosetOrder.Ideal.mem_principal,
        Order.PosetOrder.subtype_le_iff] using hmem
  rw [heq, hX.isSemiTrim.semiTrimIdeal_eq_principal_iff]
  exact ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, hX.2.2 w (X.part_subset_support p hw)⟩⟩

/-- Clean-point characterization for trim partitions (`X.IsClean w` iff
`∃ p, X.trimIdeal hX w = Ideal.principal p`). -/
theorem IsTrim.isClean_iff_exists_principal [IsBooleanSpace W] {X : PosetPartition W P}
    (hX : X.IsTrim) {w : W} :
    X.IsClean w ↔ ∃ p : P, X.trimIdeal hX w = Order.PosetOrder.Ideal.principal p := by
  simp only [hX.trimIdeal_eq_principal_iff]
  exact ⟨fun ⟨p, hw, _⟩ ↦ ⟨p, hw⟩, fun ⟨p, hw⟩ ↦ hX.2.2 w (X.part_subset_support p hw)⟩

/-- Automatic cleanliness at irreflexive indices: in a semi-trim `P`-partition `X`, every point
in `X.part p` for an irreflexive index `p ∈ X.trimIndex` is automatically clean. -/
theorem IsSemiTrim.isClean_of_mem_irreflexiveSet {X : PosetPartition W P} (hX : X.IsSemiTrim)
    {p : P} (hp_irr : p ∈ Order.PosetOrder.irreflexiveSet P) (hp_idx : p ∈ X.trimIndex)
    {w : W} (hw : w ∈ X.part p) : X.IsClean w := by
  have hcl : w ∈ closure {z ∈ X.part p | X.IsClean z} := hX.2.2 p hp_idx hw
  rw [closure_eq_self_union_derivedSet] at hcl
  rcases hcl with ⟨_, hcw⟩ | hwd
  · exact hcw
  · exact (X.notMem_derivedSet_self_of_mem_irreflexiveSet hp_irr hw
      (derivedSet_mono {z ∈ X.part p | X.IsClean z} (X.part p) (fun _ hz ↦ hz.1) hwd)).elim

/-- Countability of the trim index: on a second-countable Boolean space `W`, `X.trimIndex` is
countable for every `P`-partition `X`. -/
theorem countable_trimIndex [IsBooleanSpace W] [SecondCountableTopology W]
    (X : PosetPartition W P) : Countable ↥X.trimIndex := by
  classical
  have _ : Countable (CompactOpens W) := _root_.IsBooleanSpace.instCountableCompactOpens W
  let f : ↥X.trimIndex → CompactOpens W := fun p ↦ Classical.choose (mem_trimIndex.mp p.2)
  have hf : ∀ p : ↥X.trimIndex, X.IsTrimSet p.1 (f p) :=
    fun p ↦ Classical.choose_spec (mem_trimIndex.mp p.2)
  have hinj : Function.Injective f := fun p q heq ↦ Subtype.ext ((hf p).unique (heq ▸ hf q))
  exact hinj.countable

/-- Countability of `P` for trim partitions: if `W` is a second-countable Boolean space
admitting a trim `P`-partition, then `P` is countable. -/
theorem IsTrim.countable [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) : Countable P := by
  have : Countable ↥X.trimIndex := X.countable_trimIndex
  have hinj : Function.Injective (fun p : P ↦ (⟨p, hX.trimIndex_eq_univ ▸ trivial⟩ :
      ↥X.trimIndex)) := fun _ _ h ↦ congrArg Subtype.val h
  exact hinj.countable

/-- Ideal realization (semi-trim): on a second-countable Boolean space `W`, for every ideal `J`
of `↥X.trimIndex` and every `q`-trim compact open `B` with `q ∈ J`, there exists `w ∈ B` with
`X.semiTrimIdeal hX w = J`. -/
theorem IsSemiTrim.exists_mem_semiTrimIdeal_eq [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsSemiTrim) (J : Order.PosetOrder.Ideal ↥X.trimIndex)
    {q : ↥X.trimIndex} {B : CompactOpens W} (hB : X.IsTrimSet q.1 B) (hqJ : q ∈ J) :
    ∃ w ∈ (B : Set W), X.semiTrimIdeal hX w = J := by
  classical
  by_cases hmax : ∃ m ∈ J, ∀ x ∈ J, Order.PosetOrder.le x m
  · obtain ⟨m, hmJ, hle⟩ := hmax
    have hJeq : J = Order.PosetOrder.Ideal.principal m := by
      ext x
      rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe,
        Order.PosetOrder.Ideal.mem_principal]
      exact ⟨hle x, fun hxm ↦ J.lower hxm hmJ⟩
    have hmB : m.1 ∈ X.type (B : Set W) := by
      rw [hB.1]; exact ⟨q.1, rfl, Order.PosetOrder.subtype_le_iff.mp (hle q hqJ)⟩
    obtain ⟨z, hzB, hzm⟩ := hmB
    obtain ⟨w, hwB, hwm, hwc⟩ := mem_closure_iff.mp (hX.2.2 m.1 m.2 hzm) (B : Set W) B.isOpen hzB
    exact ⟨w, hwB, hJeq ▸ hX.semiTrimIdeal_eq_principal_iff.mpr ⟨hwm, hwc⟩⟩
  · push Not at hmax
    have hcnt : Countable ↥X.trimIndex := X.countable_trimIndex
    have _ : Countable (CompactOpens W) := _root_.IsBooleanSpace.instCountableCompactOpens W
    have hJne : Nonempty ↥J.carrier := let ⟨x, hx⟩ := J.nonempty; ⟨⟨x, hx⟩⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat ↥J.carrier
    obtain ⟨U, hU⟩ := exists_surjective_nat (CompactOpens W)
    have hstep_p : ∀ (cur : ↥J.carrier) (n : ℕ),
        ∃ nxt : ↥J.carrier, Order.PosetOrder.le (g n).1 nxt.1 ∧ cur.1.1 < nxt.1.1 := by
      intro cur n
      obtain ⟨u, huJ, hcu, hgu⟩ := J.directed cur.2 (g n).2
      obtain ⟨v, hvJ, hnv⟩ := hmax u huJ
      obtain ⟨s, hsJ, hus, hvs⟩ := J.directed huJ hvJ
      have hne : u ≠ s := fun heq ↦ hnv (heq ▸ hvs)
      have hlt : u < s := hus.elim id fun heq ↦ (hne heq).elim
      have hlt' : cur.1 < s := Order.PosetOrder.lt_of_le_of_lt hcu hlt
      exact ⟨⟨s, hsJ⟩, Order.PosetOrder.le_trans hgu hus, hlt'⟩
    choose nxt_p hgp hlt_p using hstep_p
    let p_seq : ℕ → ↥J.carrier := Nat.rec ⟨q, hqJ⟩ fun n cur ↦ nxt_p cur n
    have hstep_A : ∀ (n : ℕ) (A : CompactOpens W), X.IsTrimSet (p_seq n).1.1 A →
        ∃ A' : CompactOpens W, A' ≤ A ∧ X.IsTrimSet (p_seq (n + 1)).1.1 A' ∧
          (A' ≤ U n ∨ Disjoint (A' : Set W) (U n : Set W)) := by
      intro n A hA
      set p₁ := (p_seq (n + 1)).1
      by_cases hhit : p₁.1 ∈ X.type ((A ⊓ U n : CompactOpens W) : Set W)
      · obtain ⟨z, hzD, hzp⟩ := hhit
        obtain ⟨y, hyD, hyp, hyc⟩ :=
          mem_closure_iff.mp (hX.2.2 p₁.1 p₁.2 hzp) _ (A ⊓ U n).isOpen hzD
        obtain ⟨B₀, hyB₀, hB₀⟩ := (isClean_iff_of_mem_part hyp).mp hyc
        exact ⟨B₀ ⊓ (A ⊓ U n), inf_le_right.trans inf_le_left,
          hB₀.of_le_of_mem_part hyp ⟨hyB₀, hyD⟩ inf_le_left,
          Or.inl (inf_le_right.trans inf_le_right)⟩
      · have hpA : p₁.1 ∈ X.type (A : Set W) := by
          rw [hA.1]
          exact ⟨(p_seq n).1.1, rfl, Order.PosetOrder.le_of_lt (hlt_p (p_seq n) n)⟩
        obtain ⟨z, hzA, hzp⟩ := hpA
        have hzE : z ∈ ((A \ U n : CompactOpens W) : Set W) :=
          ⟨hzA, fun hzU ↦ hhit ⟨z, ⟨hzA, hzU⟩, hzp⟩⟩
        obtain ⟨y, hyE, hyp, hyc⟩ :=
          mem_closure_iff.mp (hX.2.2 p₁.1 p₁.2 hzp) _ (A \ U n).isOpen hzE
        obtain ⟨B₀, hyB₀, hB₀⟩ := (isClean_iff_of_mem_part hyp).mp hyc
        exact ⟨B₀ ⊓ (A \ U n), inf_le_right.trans sdiff_le,
          hB₀.of_le_of_mem_part hyp ⟨hyB₀, hyE⟩ inf_le_left,
          Or.inr (Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hw₁.2.2 hw₂)⟩
    let A_seq : (n : ℕ) → {A : CompactOpens W // X.IsTrimSet (p_seq n).1.1 A} :=
      Nat.rec ⟨B, hB⟩ fun n cur ↦
        ⟨Classical.choose (hstep_A n cur.1 cur.2),
         (Classical.choose_spec (hstep_A n cur.1 cur.2)).2.1⟩
    have hspec : ∀ n : ℕ, (A_seq (n + 1)).1 ≤ (A_seq n).1 ∧
        ((A_seq (n + 1)).1 ≤ U n ∨ Disjoint ((A_seq (n + 1)).1 : Set W) (U n : Set W)) :=
      fun n ↦ ⟨(Classical.choose_spec (hstep_A n (A_seq n).1 (A_seq n).2)).1,
        (Classical.choose_spec (hstep_A n (A_seq n).1 (A_seq n).2)).2.2⟩
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ ((A_seq n).1 : Set W)) (fun n ↦ (hspec n).1)
      (fun n ↦ (A_seq n).2.nonempty_inter_part.mono Set.inter_subset_left)
      B.isCompact (fun n ↦ (A_seq n).1.isCompact.isClosed)
    have hwA : ∀ n : ℕ, w ∈ ((A_seq n).1 : Set W) := Set.mem_iInter.mp hw
    refine ⟨w, hwA 0, ?_⟩
    ext r
    rw [Order.PosetOrder.Ideal.mem_coe, Order.PosetOrder.Ideal.mem_coe, mem_semiTrimIdeal]
    refine ⟨fun hrw ↦ ?_, fun hrJ ↦ ?_⟩
    · obtain ⟨C, hwC, hC⟩ := mem_trimTypeSet.mp hrw
      obtain ⟨n, rfl⟩ := hU C
      have hsub : (A_seq (n + 1)).1 ≤ U n :=
        (hspec n).2.resolve_right fun hdisj ↦ Set.disjoint_left.mp hdisj (hwA (n + 1)) hwC
      have hpU : (p_seq (n + 1)).1.1 ∈ X.type (U n : Set W) :=
        X.type_mono hsub (A_seq (n + 1)).2.nonempty_inter_part
      rw [hC.1] at hpU; obtain ⟨_, rfl, hrp⟩ := hpU
      exact J.lower (Order.PosetOrder.subtype_le_iff.mpr hrp) (p_seq (n + 1)).2
    · obtain ⟨n, hn⟩ := hg ⟨r, hrJ⟩
      have hle : Order.PosetOrder.le r (p_seq (n + 1)).1 := by
        have hgn : (g n).1 = r := congrArg Subtype.val hn
        rw [← hgn]; exact hgp (p_seq n) n
      exact (mem_semiTrimIdeal hX w).mp ((X.semiTrimIdeal hX w).lower hle
        ((mem_semiTrimIdeal hX w).mpr (mem_trimTypeSet.mpr
          ⟨(A_seq (n + 1)).1, hwA (n + 1), (A_seq (n + 1)).2⟩)))

/-- Ideal realization (trim): on a second-countable Boolean space `W`, for every ideal `J` of `P`
and every `q`-trim compact open `B` with `q ∈ J`, there exists `w ∈ B` with
`X.trimIdeal hX w = J`. -/
theorem IsTrim.exists_mem_trimIdeal_eq [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim) (J : Order.PosetOrder.Ideal P)
    {q : P} {B : CompactOpens W} (hB : X.IsTrimSet q B) (hqJ : q ∈ J) :
    ∃ w ∈ (B : Set W), X.trimIdeal hX w = J := by
  let J' : Order.PosetOrder.Ideal ↥X.trimIndex :=
    { carrier := {p : ↥X.trimIndex | p.1 ∈ J}
      nonempty' := ⟨⟨q, B, hB⟩, hqJ⟩
      lower' := fun _ _ hxy hy ↦ J.lower (Order.PosetOrder.subtype_le_iff.mp hxy) hy
      directed' := fun _ hx _ hy ↦
        let ⟨z, hz, hxz, hyz⟩ := J.directed hx hy
        ⟨⟨z, hX.trimIndex_eq_univ ▸ trivial⟩, hz,
          Order.PosetOrder.subtype_le_iff.mpr hxz, Order.PosetOrder.subtype_le_iff.mpr hyz⟩ }
  obtain ⟨w, hwB, hwJ⟩ :=
    hX.isSemiTrim.exists_mem_semiTrimIdeal_eq J' (q := ⟨q, B, hB⟩) hB hqJ
  refine ⟨w, hwB, ?_⟩
  ext p
  have hp_idx : p ∈ X.trimIndex := hX.trimIndex_eq_univ ▸ trivial
  have hmem : (⟨p, hp_idx⟩ : ↥X.trimIndex) ∈ X.semiTrimIdeal hX.isSemiTrim w ↔
      (⟨p, hp_idx⟩ : ↥X.trimIndex) ∈ J' := by rw [hwJ]
  exact hmem

end IdealsAndRealization

section Witnesses

open OnePoint

@[instance_reducible]
private def boolChainPosetOrder : Order.PosetOrder Bool where
  lt a b := a = false ∧ b = true
  lt_trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  lt_antisymm h₁ h₂ := by rw [h₁.1, h₂.1]

private lemma secondCountable_onePoint_nat : SecondCountableTopology (OnePoint ℕ) := by
  have : IsBooleanSpace (OnePoint ℕ) := _root_.IsBooleanSpace.of_locallyCompact_zeroDimensional _
  have _ : ZeroDimensionalSpace (OnePoint ℕ) := _root_.IsBooleanSpace.toZeroDimensionalSpace
  rw [← CompactOpens.instCountable_iff_secondCountableTopology]
  let toCode : CompactOpens (OnePoint ℕ) → Bool × Finset ℕ := fun A ↦ by
    classical
    exact if h : (∞ : OnePoint ℕ) ∈ (A : Set (OnePoint ℕ)) then
      (true, (((OnePoint.isOpen_iff_of_mem h).mp A.isOpen).2.finite_of_discrete).toFinset)
    else
      (false, (((OnePoint.isOpen_iff_of_mem (Set.mem_compl h)).mp
        A.isCompact.isClosed.isOpen_compl).2.finite_of_discrete).toFinset)
  have hinj : Function.Injective toCode := fun A₁ A₂ heq ↦ by
    classical
    ext x
    have hf : (toCode A₁).1 = (toCode A₂).1 := congrArg Prod.fst heq
    have hs : ((toCode A₁).2 : Set ℕ) = ((toCode A₂).2 : Set ℕ) :=
      congrArg (fun p : Bool × Finset ℕ ↦ (p.2 : Set ℕ)) heq
    by_cases h₁ : (∞ : OnePoint ℕ) ∈ (A₁ : Set (OnePoint ℕ)) <;>
      by_cases h₂ : (∞ : OnePoint ℕ) ∈ (A₂ : Set (OnePoint ℕ))
    · simp only [toCode, h₁, h₂, ↓reduceDIte, Set.Finite.coe_toFinset] at hs
      cases x with
      | infty => exact ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
      | coe n => exact Set.ext_iff.mp (compl_inj_iff.mp hs) n
    · simp only [toCode, h₁, h₂, ↓reduceDIte] at hf; exact (Bool.noConfusion hf)
    · simp only [toCode, h₁, h₂, ↓reduceDIte] at hf; exact (Bool.noConfusion hf)
    · simp only [toCode, h₁, h₂, ↓reduceDIte, Set.Finite.coe_toFinset] at hs
      cases x with
      | infty => exact ⟨fun h ↦ (h₁ h).elim, fun h ↦ (h₂ h).elim⟩
      | coe n =>
        have hmem := Set.ext_iff.mp (compl_inj_iff.mp hs) n
        exact not_iff_not.mp hmem
  exact hinj.countable

/-- Positive witness: there exist a compact second-countable Boolean space `W` (namely
`OnePoint ℕ`), a non-discrete PO system `P`, and a complete trim `P`-partition of `W` with a
genuine limit part (`false < true`). -/
theorem exists_nontrivial_complete_isTrim :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : IsBooleanSpace W)
      (_ : SecondCountableTopology W) (P : Type) (instP : Order.PosetOrder P)
      (X : @PosetPartition W P _ instP),
      (∃ p q : P, @LT.lt P instP.toLT p q) ∧
        @IsComplete W P _ instP X ∧ @IsTrim W P _ instP X := by
  let _ : Order.PosetOrder Bool := boolChainPosetOrder
  have hBool : IsBooleanSpace (OnePoint ℕ) :=
    _root_.IsBooleanSpace.of_locallyCompact_zeroDimensional (OnePoint ℕ)
  let X : PosetPartition (OnePoint ℕ) Bool :=
    { part := fun b ↦ if b then Set.range ((↑) : ℕ → OnePoint ℕ) else {(∞ : OnePoint ℕ)}
      nonempty' := fun b ↦ by
        cases b
        · exact ⟨∞, rfl⟩
        · exact ⟨(0 : ℕ), ⟨0, rfl⟩⟩
      pairwiseDisjoint' := fun a b hne ↦ by
        cases a <;> cases b
        · exact (hne rfl).elim
        · simp
        · simp [Set.disjoint_left]
        · exact (hne rfl).elim
      derivedSet_inter_support' := fun b ↦ by
        have hsup :
            (⋃ q : Bool, if q then Set.range ((↑) : ℕ → OnePoint ℕ) else {(∞ : OnePoint ℕ)}) =
            Set.univ := by ext x; cases x <;> simp
        rw [hsup, Set.inter_univ]
        cases b
        · ext x
          refine ⟨fun hxd ↦ ?_, fun h ↦ ?_⟩
          · obtain ⟨y, ⟨_, hy⟩, hne⟩ :=
              mem_derivedSet_iff_forall_open.mp hxd Set.univ isOpen_univ trivial
            by_cases hx : x = ∞
            · exact (hne ((hy : y = ∞).trans hx.symm)).elim
            · obtain ⟨y', ⟨hy'1, hy'2⟩, _⟩ := mem_derivedSet_iff_forall_open.mp hxd
                ({(∞ : OnePoint ℕ)}ᶜ) isClosed_singleton.isOpen_compl hx
              exact (hy'1 hy'2).elim
          · obtain ⟨q, hq, _⟩ := Set.mem_iUnion₂.mp h
            exact Bool.noConfusion hq.2
        · simp only [↓reduceIte]; ext x
          have hder : x ∈ derivedSet (Set.range ((↑) : ℕ → OnePoint ℕ)) ↔ x = ∞ := by
            rw [mem_derivedSet_iff_forall_open]
            cases x with
            | infty =>
              refine ⟨fun _ ↦ rfl, fun _ U hU hinf ↦ ?_⟩
              have hfin : ((↑) ⁻¹' U : Set ℕ)ᶜ.Finite :=
                (OnePoint.isOpen_iff_of_mem hinf).mp hU |>.2.finite_of_discrete
              obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hfin).nonempty
              exact ⟨(n : OnePoint ℕ), ⟨by simpa using hn.2, ⟨n, rfl⟩⟩, OnePoint.coe_ne_infty n⟩
            | coe n =>
              simp only [OnePoint.coe_ne_infty, iff_false]; push Not
              exact ⟨{(n : OnePoint ℕ)},
                (OnePoint.isOpen_iff_of_notMem (by simp)).mpr (isOpen_discrete _),
                rfl, fun _ hy ↦ hy.1⟩
          rw [hder]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          refine ⟨fun hx ↦ ⟨false, ⟨rfl, rfl⟩, hx⟩, fun ⟨q, hq, hx⟩ ↦ ?_⟩
          rcases hq with ⟨rfl, _⟩; exact hx }
  have hsingle : ∀ n : ℕ, ∃ A : CompactOpens (OnePoint ℕ),
      (A : Set (OnePoint ℕ)) = {(n : OnePoint ℕ)} ∧ X.IsTrimSet true A := fun n ↦ by
    refine ⟨⟨⟨{(n : OnePoint ℕ)}, isCompact_singleton⟩,
      (OnePoint.isOpen_iff_of_notMem (by simp)).mpr (isOpen_discrete _)⟩, rfl, ?_⟩
    rw [isTrimSet_iff]
    refine ⟨?_, fun _ x hx y hy ↦ (hx.1 : x = n).trans (hy.1 : y = n).symm⟩
    ext b; cases b
    · simp only [mem_type, Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff,
        exists_eq_left, Order.PosetOrder.le_iff]
      exact ⟨fun ⟨x, hxA, hxinf⟩ ↦
        (OnePoint.coe_ne_infty n ((hxA : x = n).symm.trans hxinf)).elim,
        fun h ↦ h.elim (fun h' ↦ Bool.noConfusion h'.1) Bool.noConfusion⟩
    · simp only [mem_type, Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff,
        exists_eq_left, Order.PosetOrder.le_refl, iff_true]
      exact ⟨(n : OnePoint ℕ), rfl, ⟨n, rfl⟩⟩
  refine ⟨OnePoint ℕ, inferInstance, inferInstance, hBool, secondCountable_onePoint_nat,
    Bool, boolChainPosetOrder, X, ⟨false, true, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [isComplete_iff]; ext x; simp only [mem_support, Set.mem_univ, iff_true]
    cases x with
    | infty => exact ⟨false, rfl⟩
    | coe n => exact ⟨true, ⟨n, rfl⟩⟩
  · intro w U hU hwU
    cases w with
    | infty =>
      have hfin : ((↑) ⁻¹' U : Set ℕ)ᶜ.Finite :=
        (OnePoint.isOpen_iff_of_mem hwU).mp hU |>.2.finite_of_discrete
      let S : Set (OnePoint ℕ) := {(∞ : OnePoint ℕ)} ∪ ((↑) '' ((↑) ⁻¹' U : Set ℕ))
      have hSo : IsOpen S := by
        rw [OnePoint.isOpen_iff_of_mem (Or.inl rfl)]
        have hpre : ((↑) ⁻¹' S : Set ℕ) = ((↑) ⁻¹' U : Set ℕ) := by
          ext n; simp [S, OnePoint.coe_ne_infty]
        rw [hpre]; exact ⟨isClosed_discrete _, hfin.isCompact⟩
      have hSc : IsCompact S :=
        (isOpen_compl_iff.mp ((OnePoint.isOpen_iff_of_notMem (by simp [S])).mpr
          (isOpen_discrete _))).isCompact
      refine ⟨false, ⟨⟨S, hSc⟩, hSo⟩, Or.inl rfl, ?_, ?_⟩
      · rintro x (rfl | ⟨_, hn, rfl⟩) <;> assumption
      · rw [isTrimSet_iff]
        refine ⟨?_, fun _ x hx y hy ↦ (hx.2 : x = ∞).trans (hy.2 : y = ∞).symm⟩
        ext b; cases b
        · simp only [mem_type, Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff,
            exists_eq_left, Order.PosetOrder.le_refl, iff_true]
          exact ⟨∞, Or.inl rfl, rfl⟩
        · simp only [mem_type, Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff,
            exists_eq_left, Order.PosetOrder.le_iff]
          refine ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ ?_⟩
          obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hfin).nonempty
          exact ⟨(n : OnePoint ℕ), Or.inr ⟨n, by simpa using hn.2, rfl⟩, ⟨n, rfl⟩⟩
    | coe n =>
      obtain ⟨A, hAcoe, hA⟩ := hsingle n
      refine ⟨true, A, ?_, by rw [hAcoe]; exact Set.singleton_subset_iff.mpr hwU, hA⟩
      change (n : OnePoint ℕ) ∈ (A : Set (OnePoint ℕ)); rw [hAcoe]; rfl
  · intro b _ w hbas; cases b <;> cases w
    · exact rfl
    · rename_i n
      obtain ⟨A, _, hAsub, hA⟩ := hbas {(n : OnePoint ℕ)}
        ((OnePoint.isOpen_iff_of_notMem (by simp)).mpr (isOpen_discrete _)) rfl
      obtain ⟨x, hxA, hxinf⟩ := hA.nonempty_inter_part
      exact (OnePoint.coe_ne_infty n ((hAsub hxA : x = n).symm.trans hxinf)).elim
    · obtain ⟨A, hinfA, _, hA⟩ := hbas Set.univ isOpen_univ trivial
      have hfalse : false ∈ X.type (A : Set (OnePoint ℕ)) := ⟨∞, hinfA, rfl⟩
      rw [hA.1] at hfalse; obtain ⟨_, heq, hle⟩ := hfalse
      exact ((heq ▸ hle : Order.PosetOrder.le true false).elim
        (fun h ↦ Bool.noConfusion h.1) Bool.noConfusion)
    · rename_i n; exact ⟨n, rfl⟩
  · intro w _; cases w with
    | infty =>
      refine ⟨false, rfl, ⟨⟨Set.univ, isCompact_univ⟩, isOpen_univ⟩, trivial, ?_,
        fun _ x hx y hy ↦ (hx.2 : x = ∞).trans (hy.2 : y = ∞).symm⟩
      ext b; cases b
      · simp only [mem_type, Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff,
          exists_eq_left, Order.PosetOrder.le_refl, iff_true]; exact ⟨∞, trivial, rfl⟩
      · simp only [mem_type, Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff,
          exists_eq_left, Order.PosetOrder.le_iff]
        exact ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ ⟨(0 : ℕ), trivial, ⟨0, rfl⟩⟩⟩
    | coe n =>
      obtain ⟨A, hAcoe, hA⟩ := hsingle n
      refine ⟨true, ⟨n, rfl⟩, A, ?_, hA⟩
      change (n : OnePoint ℕ) ∈ (A : Set (OnePoint ℕ)); rw [hAcoe]; rfl

/-- Negative witness: there exist a compact Boolean space `W` and a `PosetPartition` of `W` that
is neither complete nor semi-trim. -/
theorem exists_posetPartition_not_isSemiTrim :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : IsBooleanSpace W)
      (P : Type) (instP : Order.PosetOrder P) (X : @PosetPartition W P _ instP),
      ¬ @IsSemiTrim W P _ instP X ∧ ¬ @IsComplete W P _ instP X := by
  let instP : Order.PosetOrder PUnit := Order.PartialOrder.toPosetOrder PUnit
  let _ : Order.PosetOrder PUnit := instP
  let X : PosetPartition (OnePoint ℕ) PUnit :=
    { part := fun _ ↦ Set.range ((↑) : ℕ → OnePoint ℕ)
      nonempty' := fun _ ↦ ⟨(0 : ℕ), ⟨0, rfl⟩⟩
      pairwiseDisjoint' := fun a b hne ↦ (hne (Subsingleton.elim a b)).elim
      derivedSet_inter_support' := fun _ ↦ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hxd, _, n, hn⟩ ↦ ?_, fun ⟨_, hlt, _⟩ ↦ (lt_irrefl _ hlt).elim⟩
        subst hn
        obtain ⟨y, ⟨hy, _⟩, hne⟩ := mem_derivedSet_iff_forall_open.mp hxd {(n : OnePoint ℕ)}
          ((OnePoint.isOpen_iff_of_notMem (by simp)).mpr (isOpen_discrete _)) rfl
        exact (hne hy).elim }
  refine ⟨OnePoint ℕ, inferInstance, inferInstance,
    _root_.IsBooleanSpace.of_locallyCompact_zeroDimensional (OnePoint ℕ), PUnit, instP, X,
    fun hst ↦ ?_, fun hcomp ↦ ?_⟩
  · obtain ⟨p, A, hinfA, _, hA⟩ := hst.1 (∞ : OnePoint ℕ) Set.univ isOpen_univ trivial
    have hfin : ((↑) ⁻¹' (A : Set (OnePoint ℕ)) : Set ℕ)ᶜ.Finite :=
      (OnePoint.isOpen_iff_of_mem hinfA).mp A.isOpen |>.2.finite_of_discrete
    obtain ⟨m, hm⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have hmA : (m : OnePoint ℕ) ∈ (A : Set (OnePoint ℕ)) := by
      by_contra hnot; exact hm.2 hnot
    obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff (hfin.insert m)).nonempty
    have hnA : (n : OnePoint ℕ) ∈ (A : Set (OnePoint ℕ)) := by
      by_contra hnot; exact hn.2 (Set.mem_insert_of_mem m hnot)
    have hnm : n ≠ m := fun heq ↦ hn.2 (Set.mem_insert_iff.mpr (Or.inl heq))
    exact hnm (OnePoint.coe_injective (hA.2 (lt_irrefl p) ⟨hnA, ⟨n, rfl⟩⟩ ⟨hmA, ⟨m, rfl⟩⟩))
  · rw [isComplete_iff] at hcomp
    have hinf : (∞ : OnePoint ℕ) ∈ X.support := hcomp ▸ trivial
    obtain ⟨_, n, hn⟩ := mem_support.mp hinf
    exact OnePoint.coe_ne_infty n hn

end Witnesses

end PosetPartition

end TopologicalSpace
