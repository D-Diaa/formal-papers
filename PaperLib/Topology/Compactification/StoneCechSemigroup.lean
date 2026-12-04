module

public import PaperLib.Algebra.Group.Pointwise.Set.CompleteSyndetic
public import PaperLib.Topology.Algebra.RightTopologicalIdeal
public import PaperLib.Topology.Compactification.StoneCechChar
public import Mathlib.Combinatorics.Hindman

import Mathlib.Data.Fintype.Basic

/-!
# Semigroup Structure and Right Ideals on the Stone–Čech Compactification of a Discrete Group

This module endows the Stone–Čech compactification `StoneCech G` ($\beta G$) of any discrete
semigroup, monoid, additive semigroup, additive monoid, or group `G` with its canonical compact
Hausdorff right topological semigroup structure (scoped under `StoneCechSemigroup` to avoid orphan
global instances) via the homeomorphism
`TopologicalSpace.compactificationEquivStoneCechOfDiscrete : Ultrafilter G ≃ₜ StoneCech G` and
ultrafilter multiplication `Ultrafilter.mul` (`@[to_additive]`):

1. **Stone–Čech ultrafilter isomorphism and scoped algebraic operations** (`StoneCechSemigroup`):
   `TopologicalSpace.stoneCechEquivUltrafilter : StoneCech G ≃ₜ Ultrafilter G`,
   `StoneCech.instMul`/`StoneCech.instAdd`, `StoneCech.instSemigroup`/`StoneCech.instAddSemigroup`,
   `StoneCech.instOne`/`StoneCech.instZero`, `StoneCech.instMonoid`/`StoneCech.instAddMonoid`,
   `StoneCech.instIsRightTopologicalSemigroup`, `StoneCech.instIsRightTopologicalAdd`,
   `StoneCech.stoneCechUnitMulHom`, `StoneCech.stoneCechUnitAddHom`, and continuity of left
   translation by `stoneCechUnit g` (`stoneCechUnit_mem_topologicalCentre`).
2. **Clopen closures of subsets and ultrafilter membership**:
   `StoneCech.mem_closure_stoneCechUnit_image_iff_mem_ultrafilter`,
   `StoneCech.isOpen_closure_stoneCechUnit_image`,
   `StoneCech.isClopen_closure_stoneCechUnit_image`,
   `StoneCech.closure_stoneCechUnit_image_eq_univ_iff`,
   `StoneCech.disjoint_closure_stoneCechUnit_image_iff`, and the ultrafilter product formula
   `StoneCech.mem_toUltrafilter_mul_iff` (`@[to_additive]`).
3. **Subgroup Stone–Čech embeddings and finite-index coset partitions**:
   multiplicative preservation `StoneCech.coe_stoneCechClosedSubspaceHomeomorph_mul` identifying
   `StoneCech H` with the closed submonoid `StoneCech.subgroupSubmonoid H` on
   `closure (stoneCechUnit '' (H : Set G))`, together with left and right coset partitions of
   `StoneCech G`.
4. **Characterization of completely syndetic sets via right ideals of `StoneCech G`**:
   `Set.isCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure`,
   `Set.isCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure`, and their
   additive counterparts (`Set.isAddCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure`,
   `Set.isAddCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure`).
5. **`[Nontrivial]` separation witnesses** on `ℤ`.

## Main declarations

- `TopologicalSpace.stoneCechEquivUltrafilter`, `StoneCech.instMul`, `StoneCech.instAdd`,
  `StoneCech.instSemigroup`, `StoneCech.instAddSemigroup`, `StoneCech.instOne`,
  `StoneCech.instZero`, `StoneCech.instMonoid`, `StoneCech.instAddMonoid`,
  `StoneCech.instIsRightTopologicalSemigroup`, `StoneCech.instIsRightTopologicalAdd`,
  `StoneCech.stoneCechUnit_mul`, `StoneCech.stoneCechUnit_add`,
  `StoneCech.stoneCechUnit_one`, `StoneCech.stoneCechUnit_zero`,
  `StoneCech.stoneCechUnitMulHom`, `StoneCech.stoneCechUnitAddHom`,
  `StoneCech.continuous_stoneCechUnit_mul`, `StoneCech.stoneCechUnit_mem_topologicalCentre`.
- `StoneCech.mem_closure_stoneCechUnit_image_iff_mem_ultrafilter`,
  `StoneCech.isOpen_closure_stoneCechUnit_image`,
  `StoneCech.isClopen_closure_stoneCechUnit_image`,
  `StoneCech.closure_stoneCechUnit_image_eq_univ_iff`,
  `StoneCech.disjoint_closure_stoneCechUnit_image_iff`,
  `StoneCech.mem_toUltrafilter_mul_iff`, `StoneCech.mem_toUltrafilter_add_iff`.
- `StoneCech.subgroupSubmonoid`, `StoneCech.subgroupClosedSubspaceMulEquiv`,
  `StoneCech.continuous_subgroupClosedSubspaceMulEquiv`,
  `StoneCech.continuous_subgroupClosedSubspaceMulEquiv_symm`,
  `StoneCech.coe_stoneCechClosedSubspaceHomeomorph_mul`,
  `StoneCech.biUnion_left_coset_closure`, `StoneCech.biUnion_right_coset_closure`.
- `Set.isCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure`,
  `Set.isCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure`,
  `Set.isAddCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure`,
  `Set.isAddCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure`.
- `StoneCech.exists_nontrivial_stoneCechSemigroup_witnesses`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped Pointwise

/-! ### 1. Equivalence with `Ultrafilter G` and Semigroup/Monoid Operations -/

namespace TopologicalSpace

/-- Canonical homeomorphism `StoneCech G ≃ₜ Ultrafilter G` for a discrete topological space `G`. -/
noncomputable def stoneCechEquivUltrafilter (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    StoneCech G ≃ₜ Ultrafilter G :=
  (compactificationEquivStoneCechOfDiscrete (I := G)).symm.toHomeomorph

/-- Definitional unfolding of `TopologicalSpace.stoneCechEquivUltrafilter`. -/
theorem stoneCechEquivUltrafilter_def (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    stoneCechEquivUltrafilter G =
      (compactificationEquivStoneCechOfDiscrete (I := G)).symm.toHomeomorph := rfl

@[simp, grind =]
theorem stoneCechEquivUltrafilter_stoneCechUnit {G : Type*} [TopologicalSpace G]
    [DiscreteTopology G] (g : G) :
    stoneCechEquivUltrafilter G (stoneCechUnit g) = pure g :=
  (compactificationEquivStoneCechOfDiscrete (I := G)).symm.apply_iota g

@[simp, grind =]
theorem stoneCechEquivUltrafilter_symm_pure {G : Type*} [TopologicalSpace G]
    [DiscreteTopology G] (g : G) :
    (stoneCechEquivUltrafilter G).symm (pure g) = stoneCechUnit g :=
  (compactificationEquivStoneCechOfDiscrete (I := G)).apply_iota g

end TopologicalSpace

namespace StoneCech

section AlgebraicInstances

attribute [local instance] Ultrafilter.mul Ultrafilter.add

@[to_additive]
private lemma ultrafilter_mul_pure_pure {G : Type*} [Mul G] (a b : G) :
    (pure a : Ultrafilter G) * pure b = pure (a * b) := by
  ext s
  exact (Ultrafilter.eventually_mul (pure a) (pure b) (· ∈ s)).trans (by simp)

@[to_additive]
private lemma ultrafilter_continuous_pure_mul {G : Type*} [Mul G] (g : G) :
    Continuous (fun u : Ultrafilter G ↦ (pure g : Ultrafilter G) * u) := by
  refine ultrafilterBasis_is_basis.continuous_iff.2 (Set.forall_mem_range.mpr fun s ↦ ?_)
  have heq : (fun u : Ultrafilter G ↦ (pure g : Ultrafilter G) * u) ⁻¹'
      {u : Ultrafilter G | s ∈ u} = {u : Ultrafilter G | {h : G | g * h ∈ s} ∈ u} := by
    ext u
    exact (Ultrafilter.eventually_mul (pure g) u (· ∈ s)).trans (by simp; rfl)
  rw [heq]
  exact ultrafilter_isOpen_basic _

@[to_additive]
private lemma ultrafilter_one_mul {G : Type*} [MulOneClass G] (u : Ultrafilter G) :
    (pure 1 : Ultrafilter G) * u = u := by
  ext s
  exact (Ultrafilter.eventually_mul (pure 1) u (· ∈ s)).trans (by simp)

@[to_additive]
private lemma ultrafilter_mul_one {G : Type*} [MulOneClass G] (u : Ultrafilter G) :
    u * (pure 1 : Ultrafilter G) = u := by
  ext s
  exact (Ultrafilter.eventually_mul u (pure 1) (· ∈ s)).trans (by simp)

private lemma ultrafilter_map_mul {H G : Type*} [Mul H] [Mul G] (φ : H →ₙ* G)
    (u v : Ultrafilter H) :
    Ultrafilter.map φ (u * v) = Ultrafilter.map φ u * Ultrafilter.map φ v := by
  ext A
  refine (Ultrafilter.eventually_mul u v (fun m ↦ φ m ∈ A)).trans ?_
  symm
  exact (Ultrafilter.eventually_mul (Ultrafilter.map φ u) (Ultrafilter.map φ v) (· ∈ A)).trans
    (by simp [Filter.eventually_map])

variable {G : Type*} [TopologicalSpace G] [DiscreteTopology G]

/-- Canonical multiplication on `StoneCech G` for a discrete multiplicative type `G`,
transported from `Ultrafilter.mul` along `TopologicalSpace.stoneCechEquivUltrafilter`. -/
@[to_additive (attr := instance_reducible)
  /-- Canonical addition on `StoneCech G` for a discrete additive type `G`, transported from
  `Ultrafilter.add` along `TopologicalSpace.stoneCechEquivUltrafilter`. -/]
noncomputable def instMul [Mul G] : Mul (StoneCech G) where
  mul x y := (stoneCechEquivUltrafilter G).symm
    (stoneCechEquivUltrafilter G x * stoneCechEquivUltrafilter G y)

scoped[StoneCechSemigroup] attribute [instance] StoneCech.instMul StoneCech.instAdd

section
open scoped StoneCechSemigroup

/-- Evaluation of `stoneCechEquivUltrafilter` on a product in `StoneCech G`. -/
@[to_additive (attr := simp, grind =) /-- Evaluation of `stoneCechEquivUltrafilter` on a sum in
`StoneCech G`. -/]
theorem stoneCechEquivUltrafilter_mul [Mul G] (x y : StoneCech G) :
    stoneCechEquivUltrafilter G (x * y) =
      stoneCechEquivUltrafilter G x * stoneCechEquivUltrafilter G y :=
  (stoneCechEquivUltrafilter G).apply_symm_apply _

/-- Canonical identity element `stoneCechUnit 1` on `StoneCech G`. -/
@[to_additive (attr := instance_reducible)
  /-- Canonical zero element `stoneCechUnit 0` on `StoneCech G`. -/]
noncomputable def instOne [One G] : One (StoneCech G) where
  one := stoneCechUnit 1

scoped[StoneCechSemigroup] attribute [instance] StoneCech.instOne StoneCech.instZero

/-- Canonical semigroup instance on `StoneCech G` for a discrete semigroup `G`. -/
@[to_additive (attr := instance_reducible)
  /-- Canonical additive semigroup instance on `StoneCech G` for a discrete additive semigroup
  `G`. -/]
noncomputable def instSemigroup [Semigroup G] : Semigroup (StoneCech G) :=
  { StoneCech.instMul with
    mul_assoc := fun x y z ↦ (stoneCechEquivUltrafilter G).injective <| by
      simp only [stoneCechEquivUltrafilter_mul]
      exact (@Ultrafilter.semigroup G _).mul_assoc _ _ _ }

scoped[StoneCechSemigroup] attribute [instance] StoneCech.instSemigroup StoneCech.instAddSemigroup

/-- Canonical monoid instance on `StoneCech G` for a discrete monoid `G`. -/
@[to_additive (attr := instance_reducible)
  /-- Canonical additive monoid instance on `StoneCech G` for a discrete additive monoid `G`. -/]
noncomputable def instMonoid [Monoid G] : Monoid (StoneCech G) :=
  { StoneCech.instSemigroup, StoneCech.instOne with
    one_mul := fun x ↦ (stoneCechEquivUltrafilter G).injective <| by
      change stoneCechEquivUltrafilter G ((1 : StoneCech G) * x) = _
      rw [stoneCechEquivUltrafilter_mul]
      change stoneCechEquivUltrafilter G (stoneCechUnit 1) * stoneCechEquivUltrafilter G x = _
      rw [stoneCechEquivUltrafilter_stoneCechUnit, ultrafilter_one_mul]
    mul_one := fun x ↦ (stoneCechEquivUltrafilter G).injective <| by
      change stoneCechEquivUltrafilter G (x * (1 : StoneCech G)) = _
      rw [stoneCechEquivUltrafilter_mul]
      change stoneCechEquivUltrafilter G x * stoneCechEquivUltrafilter G (stoneCechUnit 1) = _
      rw [stoneCechEquivUltrafilter_stoneCechUnit, ultrafilter_mul_one] }

scoped[StoneCechSemigroup] attribute [instance] StoneCech.instMonoid StoneCech.instAddMonoid

/-- `StoneCech G` is a right topological semigroup for any discrete semigroup `G`. -/
theorem instIsRightTopologicalSemigroup [Semigroup G] :
    IsRightTopologicalSemigroup (StoneCech G) :=
  ⟨fun y ↦
    ((stoneCechEquivUltrafilter G).symm.continuous.comp
      ((Ultrafilter.continuous_mul_left (stoneCechEquivUltrafilter G y)).comp
        (stoneCechEquivUltrafilter G).continuous))⟩

/-- `StoneCech G` is a right topological additive semigroup for any discrete additive semigroup
`G`. -/
theorem instIsRightTopologicalAdd [AddSemigroup G] :
    AddSemigroup.IsRightTopological (StoneCech G) :=
  ⟨fun y ↦
    ((stoneCechEquivUltrafilter G).symm.continuous.comp
      ((Ultrafilter.continuous_add_left (stoneCechEquivUltrafilter G y)).comp
        (stoneCechEquivUltrafilter G).continuous))⟩

scoped[StoneCechSemigroup] attribute [instance]
  StoneCech.instIsRightTopologicalSemigroup StoneCech.instIsRightTopologicalAdd

/-- `stoneCechUnit : G → StoneCech G` preserves multiplication. -/
@[to_additive stoneCechUnit_add
  /-- `stoneCechUnit : G → StoneCech G` preserves addition. -/]
theorem stoneCechUnit_mul [Mul G] (a b : G) :
    (stoneCechUnit (a * b) : StoneCech G) = stoneCechUnit a * stoneCechUnit b :=
  (stoneCechEquivUltrafilter G).injective <| by
    simp only [stoneCechEquivUltrafilter_stoneCechUnit, stoneCechEquivUltrafilter_mul,
      ultrafilter_mul_pure_pure]

omit [DiscreteTopology G] in
/-- `stoneCechUnit 1 = 1` in `StoneCech G`. -/
@[to_additive stoneCechUnit_zero
  /-- `stoneCechUnit 0 = 0` in `StoneCech G`. -/]
theorem stoneCechUnit_one [One G] : (stoneCechUnit (1 : G) : StoneCech G) = 1 := rfl

scoped[StoneCechSemigroup] attribute [simp, grind =]
  StoneCech.stoneCechUnit_mul StoneCech.stoneCechUnit_add StoneCech.stoneCechUnit_one
  StoneCech.stoneCechUnit_zero

variable (G) in
/-- The canonical monoid homomorphism `stoneCechUnit : G →* StoneCech G`. -/
@[to_additive stoneCechUnitAddHom /-- The canonical additive monoid homomorphism
`stoneCechUnit : G →+ StoneCech G`. -/]
noncomputable def stoneCechUnitMulHom [Monoid G] : G →* StoneCech G where
  toFun := stoneCechUnit
  map_one' := rfl
  map_mul' := stoneCechUnit_mul

@[to_additive (attr := simp, grind =) coe_stoneCechUnitAddHom]
theorem coe_stoneCechUnitMulHom [Monoid G] :
    (stoneCechUnitMulHom G : G → StoneCech G) = stoneCechUnit := rfl

/-- Left translation `y ↦ stoneCechUnit g * y` is continuous on `StoneCech G`. -/
@[to_additive (attr := continuity, fun_prop) continuous_stoneCechUnit_add
  /-- Left addition `y ↦ stoneCechUnit g + y` is continuous on `StoneCech G`. -/]
theorem continuous_stoneCechUnit_mul [Mul G] (g : G) :
    Continuous (fun y : StoneCech G ↦ stoneCechUnit g * y) := by
  have hcomp : (fun y : StoneCech G ↦ stoneCechUnit g * y) =
      (stoneCechEquivUltrafilter G).symm ∘
        (fun u : Ultrafilter G ↦ (pure g : Ultrafilter G) * u) ∘
        stoneCechEquivUltrafilter G := by
    ext y
    change stoneCechUnit g * y =
      (stoneCechEquivUltrafilter G).symm ((pure g : Ultrafilter G) * stoneCechEquivUltrafilter G y)
    apply (stoneCechEquivUltrafilter G).injective
    simp
  rw [hcomp]
  exact (stoneCechEquivUltrafilter G).symm.continuous.comp
    ((ultrafilter_continuous_pure_mul g).comp (stoneCechEquivUltrafilter G).continuous)

/-- Every embedded element `stoneCechUnit g` lies in `topologicalCentre (StoneCech G)`. -/
theorem stoneCechUnit_mem_topologicalCentre [Semigroup G] (g : G) :
    (stoneCechUnit g : StoneCech G) ∈ topologicalCentre (StoneCech G) :=
  mem_topologicalCentre_iff.mpr (continuous_stoneCechUnit_mul g)

/-- Ultrafilter membership characterization of products in `StoneCech G`. -/
@[to_additive /-- Ultrafilter membership characterization of sums in `StoneCech G`. -/]
theorem mem_toUltrafilter_mul_iff [Mul G] {p q : StoneCech G} {A : Set G} :
    A ∈ stoneCechEquivUltrafilter G (p * q) ↔
      {g : G | {h : G | g * h ∈ A} ∈ stoneCechEquivUltrafilter G q} ∈
        stoneCechEquivUltrafilter G p := by
  rw [stoneCechEquivUltrafilter_mul]
  exact Ultrafilter.eventually_mul (stoneCechEquivUltrafilter G p)
    (stoneCechEquivUltrafilter G q) (· ∈ A)

end

end AlgebraicInstances

/-! ### 2. Clopen Closures of Subsets in `StoneCech G` -/

section ClopenClosures

variable {G : Type*} [TopologicalSpace G] [DiscreteTopology G]

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem closure_pure_image_eq (A : Set G) :
    closure ((pure : G → Ultrafilter G) '' A) = {u : Ultrafilter G | A ∈ u} := by
  refine Subset.antisymm (closure_minimal ?_ (ultrafilter_isClosed_basic A)) fun u huA ↦ ?_
  · rintro _ ⟨a, haA, rfl⟩
    exact Ultrafilter.mem_pure.mpr haA
  · rw [mem_closure_iff]
    intro U hU huU
    obtain ⟨_, ⟨B, rfl⟩, hBu, hBU⟩ :=
      ultrafilterBasis_is_basis.mem_nhds_iff.mp (hU.mem_nhds huU)
    obtain ⟨a, haA, haB⟩ := u.nonempty_of_mem (Filter.inter_mem huA hBu)
    exact ⟨pure a, hBU (Ultrafilter.mem_pure.mpr haB), a, haA, rfl⟩

/-- A point `p : StoneCech G` belongs to `closure (stoneCechUnit '' A)` if and only if
`A ∈ stoneCechEquivUltrafilter G p`. -/
theorem mem_closure_stoneCechUnit_image_iff_mem_ultrafilter {A : Set G} {p : StoneCech G} :
    p ∈ closure (stoneCechUnit '' A) ↔ A ∈ stoneCechEquivUltrafilter G p := by
  have himg : (stoneCechEquivUltrafilter G).symm '' ((pure : G → Ultrafilter G) '' A) =
      stoneCechUnit '' A := by
    rw [← Set.image_comp]
    ext z
    simp
  rw [← himg, ← (stoneCechEquivUltrafilter G).symm.image_closure, closure_pure_image_eq]
  constructor
  · rintro ⟨u, huA, rfl⟩
    simpa using huA
  · intro hpA
    exact ⟨stoneCechEquivUltrafilter G p, hpA, (stoneCechEquivUltrafilter G).symm_apply_apply p⟩

/-- In `StoneCech G` for a discrete space `G`, `closure (stoneCechUnit '' A)` is open. -/
theorem isOpen_closure_stoneCechUnit_image (A : Set G) :
    IsOpen (closure (stoneCechUnit '' A)) := by
  have heq : closure (stoneCechUnit '' A) =
      stoneCechEquivUltrafilter G ⁻¹' {u : Ultrafilter G | A ∈ u} := by
    ext p
    exact mem_closure_stoneCechUnit_image_iff_mem_ultrafilter
  rw [heq]
  exact (ultrafilter_isOpen_basic A).preimage (stoneCechEquivUltrafilter G).continuous

/-- In `StoneCech G` for a discrete space `G`, `closure (stoneCechUnit '' A)` is clopen. -/
theorem isClopen_closure_stoneCechUnit_image (A : Set G) :
    IsClopen (closure (stoneCechUnit '' A)) :=
  ⟨isClosed_closure, isOpen_closure_stoneCechUnit_image A⟩

/-- `closure (stoneCechUnit '' A) = Set.univ` if and only if `A = Set.univ`. -/
theorem closure_stoneCechUnit_image_eq_univ_iff (A : Set G) :
    closure (stoneCechUnit '' A) = Set.univ ↔ A = Set.univ := by
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun g ↦ ?_
    have hg : stoneCechUnit g ∈ closure (stoneCechUnit '' A) := h ▸ Set.mem_univ _
    simpa using mem_closure_stoneCechUnit_image_iff_mem_ultrafilter.mp hg
  · rintro rfl
    rw [Set.image_univ]
    exact denseRange_stoneCechUnit.closure_range

/-- Closures of two subsets `A, B ⊆ G` in `StoneCech G` are disjoint iff `A` and `B` are
disjoint. -/
theorem disjoint_closure_stoneCechUnit_image_iff {A B : Set G} :
    Disjoint (closure (stoneCechUnit '' A)) (closure (stoneCechUnit '' B)) ↔ Disjoint A B := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h a haA haB
    exact h (subset_closure ⟨a, haA, rfl⟩) (subset_closure ⟨a, haB, rfl⟩)
  · intro h p hpA hpB
    rw [mem_closure_stoneCechUnit_image_iff_mem_ultrafilter] at hpA hpB
    obtain ⟨a, haA, haB⟩ :=
      (stoneCechEquivUltrafilter G p).nonempty_of_mem (Filter.inter_mem hpA hpB)
    exact h haA haB

/-- `closure (stoneCechUnit '' A)` covers `closure (stoneCechUnit '' B)` iff `B ⊆ A`. -/
theorem closure_stoneCechUnit_image_subset_iff {A B : Set G} :
    closure (stoneCechUnit '' B) ⊆ closure (stoneCechUnit '' A) ↔ B ⊆ A := by
  refine ⟨fun h b hbB ↦ ?_, fun h ↦ closure_mono (Set.image_mono h)⟩
  have hb : stoneCechUnit b ∈ closure (stoneCechUnit '' A) := h (subset_closure ⟨b, hbB, rfl⟩)
  simpa using mem_closure_stoneCechUnit_image_iff_mem_ultrafilter.mp hb

end ClopenClosures

/-! ### 3. Subgroup Stone–Čech Embeddings and Coset Partitions -/

section SubgroupsAndCosets

open scoped StoneCechSemigroup

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f : Ultrafilter α → Ultrafilter β) := by
  refine ultrafilterBasis_is_basis.continuous_iff.2 (Set.forall_mem_range.mpr fun s ↦ ?_)
  have heq : Ultrafilter.map f ⁻¹' {u : Ultrafilter β | s ∈ u} =
      {u : Ultrafilter α | f ⁻¹' s ∈ u} := by
    ext u
    exact Ultrafilter.mem_map
  rw [heq]
  exact ultrafilter_isOpen_basic _

/-- For any subgroup `H : Subgroup G`, `closure (stoneCechUnit '' (H : Set G))` forms a closed
submonoid of `StoneCech G`. -/
def subgroupSubmonoid (H : Subgroup G) : Submonoid (StoneCech G) where
  carrier := closure (stoneCechUnit '' (H : Set G))
  mul_mem' {x y} hx hy := by
    rw [mem_closure_stoneCechUnit_image_iff_mem_ultrafilter] at hx hy ⊢
    rw [mem_toUltrafilter_mul_iff]
    refine Filter.mem_of_superset hx fun h hh ↦ ?_
    have heq : {k : G | h * k ∈ (H : Set G)} = (H : Set G) := by
      ext k
      exact H.mul_mem_cancel_left hh
    change {k : G | h * k ∈ (H : Set G)} ∈ stoneCechEquivUltrafilter G y
    rw [heq]
    exact hy
  one_mem' := subset_closure ⟨1, H.one_mem, rfl⟩

@[simp, grind =]
theorem coe_subgroupSubmonoid (H : Subgroup G) :
    (subgroupSubmonoid H : Set (StoneCech G)) = closure (stoneCechUnit '' (H : Set G)) := rfl

private theorem stoneCechEquivUltrafilter_stoneCechClosedSubspaceHomeomorph [T4Space G]
    (H : Subgroup G) (x : StoneCech H) :
    stoneCechEquivUltrafilter G
        (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G)) x : StoneCech G) =
      Ultrafilter.map (H.subtype : H → G) (stoneCechEquivUltrafilter H x) := by
  have hcont₁ : Continuous (fun z : StoneCech H ↦ stoneCechEquivUltrafilter G
      (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G)) z : StoneCech G)) :=
    (stoneCechEquivUltrafilter G).continuous.comp
      (continuous_subtype_val.comp
        (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G))).continuous)
  have hcont₂ : Continuous (fun z : StoneCech H ↦
      Ultrafilter.map (H.subtype : H → G) (stoneCechEquivUltrafilter H z)) :=
    (continuous_ultrafilter_map _).comp (stoneCechEquivUltrafilter H).continuous
  refine congrFun (stoneCech_hom_ext hcont₁ hcont₂ (funext fun h ↦ ?_)) x
  dsimp only [Function.comp_apply]
  rw [stoneCechClosedSubspaceHomeomorph_stoneCechUnit_coe, stoneCechEquivUltrafilter_stoneCechUnit,
    stoneCechEquivUltrafilter_stoneCechUnit, Ultrafilter.map_pure]
  rfl

/-- The closed-subspace homeomorphism `stoneCechClosedSubspaceHomeomorph` for a subgroup
`H : Subgroup G` preserves multiplication in `StoneCech`. -/
theorem coe_stoneCechClosedSubspaceHomeomorph_mul [T4Space G] (H : Subgroup G)
    (x y : StoneCech H) :
    (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G)) (x * y) : StoneCech G) =
      (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G)) x : StoneCech G) *
        (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G)) y : StoneCech G) := by
  apply (stoneCechEquivUltrafilter G).injective
  rw [stoneCechEquivUltrafilter_stoneCechClosedSubspaceHomeomorph, stoneCechEquivUltrafilter_mul,
    stoneCechEquivUltrafilter_mul, stoneCechEquivUltrafilter_stoneCechClosedSubspaceHomeomorph,
    stoneCechEquivUltrafilter_stoneCechClosedSubspaceHomeomorph]
  exact ultrafilter_map_mul H.subtype.toMulHom (stoneCechEquivUltrafilter H x)
    (stoneCechEquivUltrafilter H y)

/-- The closed-subspace homeomorphism `stoneCechClosedSubspaceHomeomorph` for a subgroup
`H : Subgroup G` preserves the identity element `1`. -/
theorem coe_stoneCechClosedSubspaceHomeomorph_one [T4Space G] (H : Subgroup G) :
    (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G)) (1 : StoneCech H) :
      StoneCech G) = 1 := by
  change (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G))
    (stoneCechUnit (1 : H)) : StoneCech G) = stoneCechUnit (1 : G)
  rw [stoneCechClosedSubspaceHomeomorph_stoneCechUnit_coe]
  rfl

/-- Canonical multiplicative isomorphism `StoneCech H ≃* subgroupSubmonoid H` induced by
`stoneCechClosedSubspaceHomeomorph`. -/
noncomputable def subgroupClosedSubspaceMulEquiv (H : Subgroup G) :
    StoneCech H ≃* subgroupSubmonoid H :=
  have : NormalSpace G :=
    ⟨fun s t _ _ hst ↦ ⟨s, t, isOpen_discrete s, isOpen_discrete t, Subset.rfl, Subset.rfl, hst⟩⟩
  let : T4Space G := inferInstance
  { toEquiv := (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G))).toEquiv
    map_mul' := fun x y ↦ Subtype.ext (coe_stoneCechClosedSubspaceHomeomorph_mul H x y) }

@[simp, grind =]
theorem coe_subgroupClosedSubspaceMulEquiv [T4Space G] (H : Subgroup G) (x : StoneCech H) :
    (subgroupClosedSubspaceMulEquiv H x : StoneCech G) =
      stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G)) x := rfl

/-- The isomorphism `subgroupClosedSubspaceMulEquiv H` is continuous. -/
@[continuity, fun_prop]
theorem continuous_subgroupClosedSubspaceMulEquiv (H : Subgroup G) :
    Continuous (subgroupClosedSubspaceMulEquiv H) := by
  have : NormalSpace G :=
    ⟨fun s t _ _ hst ↦ ⟨s, t, isOpen_discrete s, isOpen_discrete t, Subset.rfl, Subset.rfl, hst⟩⟩
  let : T4Space G := inferInstance
  exact (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G))).continuous

/-- The inverse of `subgroupClosedSubspaceMulEquiv H` is continuous. -/
@[continuity, fun_prop]
theorem continuous_subgroupClosedSubspaceMulEquiv_symm (H : Subgroup G) :
    Continuous (subgroupClosedSubspaceMulEquiv H).symm := by
  have : NormalSpace G :=
    ⟨fun s t _ _ hst ↦ ⟨s, t, isOpen_discrete s, isOpen_discrete t, Subset.rfl, Subset.rfl, hst⟩⟩
  let : T4Space G := inferInstance
  exact (stoneCechClosedSubspaceHomeomorph (isClosed_discrete (H : Set G))).symm.continuous

/-- Left coset covering of `StoneCech G` along a finite set of left coset representatives `L`. -/
theorem biUnion_left_coset_closure (H : Subgroup G) (L : Finset G)
    (hcov : (⋃ p ∈ L, (p : G) • (H : Set G)) = Set.univ) :
    (⋃ p ∈ L, (stoneCechUnit p * ·) '' closure (stoneCechUnit '' (H : Set G))) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  have hcov' : (⋃ p ∈ (L : Set G), (p : G) • (H : Set G)) = Set.univ := by simpa using hcov
  have hz : (Set.univ : Set G) ∈ stoneCechEquivUltrafilter G z := Filter.univ_mem
  rw [← hcov', Ultrafilter.finite_biUnion_mem_iff L.finite_toSet] at hz
  obtain ⟨p, hpL, hpH⟩ := hz
  refine Set.mem_biUnion (Finset.mem_coe.mp hpL) ⟨stoneCechUnit p⁻¹ * z, ?_, ?_⟩
  · rw [mem_closure_stoneCechUnit_image_iff_mem_ultrafilter]
    rw [mem_toUltrafilter_mul_iff, stoneCechEquivUltrafilter_stoneCechUnit]
    change {h : G | p⁻¹ * h ∈ (H : Set G)} ∈ stoneCechEquivUltrafilter G z
    have heq : {h : G | p⁻¹ * h ∈ (H : Set G)} = p • (H : Set G) := by
      ext h
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    rwa [heq]
  · dsimp only
    rw [← mul_assoc, ← stoneCechUnit_mul, mul_inv_cancel, stoneCechUnit_one, one_mul]

/-- Pairwise disjointness of left coset closures in `StoneCech G`. -/
theorem pairwiseDisjoint_left_coset_closure (H : Subgroup G) (L : Finset G)
    (hdisj : Set.Pairwise (L : Set G) fun p₁ p₂ ↦ Disjoint (p₁ • (H : Set G)) (p₂ • (H : Set G))) :
    Set.Pairwise (L : Set G) fun p₁ p₂ ↦
      Disjoint ((stoneCechUnit p₁ * ·) '' closure (stoneCechUnit '' (H : Set G)))
        ((stoneCechUnit p₂ * ·) '' closure (stoneCechUnit '' (H : Set G))) := by
  intro p₁ hp₁ p₂ hp₂ hne
  have hcl : ∀ p : G, (stoneCechUnit p * ·) '' closure (stoneCechUnit '' (H : Set G)) =
      closure (stoneCechUnit '' (p • (H : Set G))) := fun p ↦ by
    let e : StoneCech G ≃ₜ StoneCech G :=
      { toFun := (stoneCechUnit p * ·)
        invFun := (stoneCechUnit p⁻¹ * ·)
        left_inv := fun y ↦ by
          dsimp only
          rw [← mul_assoc, ← stoneCechUnit_mul, inv_mul_cancel, stoneCechUnit_one, one_mul]
        right_inv := fun y ↦ by
          dsimp only
          rw [← mul_assoc, ← stoneCechUnit_mul, mul_inv_cancel, stoneCechUnit_one, one_mul]
        continuous_toFun := continuous_stoneCechUnit_mul p
        continuous_invFun := continuous_stoneCechUnit_mul p⁻¹ }
    have himg : e '' (stoneCechUnit '' (H : Set G)) =
        stoneCechUnit '' (p • (H : Set G)) := by
      ext z
      dsimp only [e]
      simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hwz⟩ ↦ ⟨p * h, ⟨h, hh, rfl⟩, (stoneCechUnit_mul p h).trans hwz⟩,
        fun ⟨_, ⟨h, hh, rfl⟩, hhz⟩ ↦ ⟨stoneCechUnit h, ⟨h, hh, rfl⟩,
          (stoneCechUnit_mul p h).symm.trans hhz⟩⟩
    change e '' closure (stoneCechUnit '' (H : Set G)) =
      closure (stoneCechUnit '' (p • (H : Set G)))
    rw [e.image_closure, himg]
  rw [hcl p₁, hcl p₂, disjoint_closure_stoneCechUnit_image_iff]
  exact hdisj hp₁ hp₂ hne

/-- Right coset covering of `StoneCech G` along a finite set of right coset representatives
`R`. -/
theorem biUnion_right_coset_closure (H : Subgroup G) (R : Finset G)
    (hcov : (⋃ q ∈ R, (H : Set G) * {q}) = Set.univ) :
    (⋃ q ∈ R, (· * stoneCechUnit q) '' closure (stoneCechUnit '' (H : Set G))) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  have hcov' : (⋃ q ∈ (R : Set G), (H : Set G) * {q}) = Set.univ := by simpa using hcov
  have hz : (Set.univ : Set G) ∈ stoneCechEquivUltrafilter G z := Filter.univ_mem
  rw [← hcov', Ultrafilter.finite_biUnion_mem_iff R.finite_toSet] at hz
  obtain ⟨q, hqR, hHq⟩ := hz
  refine Set.mem_biUnion (Finset.mem_coe.mp hqR) ⟨z * stoneCechUnit q⁻¹, ?_, ?_⟩
  · rw [mem_closure_stoneCechUnit_image_iff_mem_ultrafilter]
    rw [mem_toUltrafilter_mul_iff, stoneCechEquivUltrafilter_stoneCechUnit]
    have heq : {g : G | {h : G | g * h ∈ (H : Set G)} ∈ (pure q⁻¹ : Ultrafilter G)} =
        (H : Set G) * {q} := by
      ext g
      simp only [Set.mem_ofPred_eq, Ultrafilter.mem_pure, Set.mem_mul, Set.mem_singleton_iff]
      exact ⟨fun hmem ↦ ⟨g * q⁻¹, hmem, q, rfl, by simp⟩,
        fun ⟨h, hhH, _, rfl, hq_eq⟩ ↦ by simpa [← hq_eq, mul_assoc] using hhH⟩
    rwa [heq]
  · dsimp only
    rw [mul_assoc, ← stoneCechUnit_mul, inv_mul_cancel, stoneCechUnit_one, mul_one]

/-- Pairwise disjointness of right coset closures in `StoneCech G`. -/
theorem pairwiseDisjoint_right_coset_closure (H : Subgroup G) (R : Finset G)
    (hdisj : Set.Pairwise (R : Set G) fun q₁ q₂ ↦
      Disjoint ((H : Set G) * {q₁}) ((H : Set G) * {q₂})) :
    Set.Pairwise (R : Set G) fun q₁ q₂ ↦
      Disjoint ((· * stoneCechUnit q₁) '' closure (stoneCechUnit '' (H : Set G)))
        ((· * stoneCechUnit q₂) '' closure (stoneCechUnit '' (H : Set G))) := by
  intro q₁ hq₁ q₂ hq₂ hne
  have hcl : ∀ q : G, (· * stoneCechUnit q) '' closure (stoneCechUnit '' (H : Set G)) =
      closure (stoneCechUnit '' ((H : Set G) * {q})) := fun q ↦ by
    let e : StoneCech G ≃ₜ StoneCech G :=
      { toFun := (· * stoneCechUnit q)
        invFun := (· * stoneCechUnit q⁻¹)
        left_inv := fun y ↦ by
          dsimp only
          rw [mul_assoc, ← stoneCechUnit_mul, mul_inv_cancel, stoneCechUnit_one, mul_one]
        right_inv := fun y ↦ by
          dsimp only
          rw [mul_assoc, ← stoneCechUnit_mul, inv_mul_cancel, stoneCechUnit_one, mul_one]
        continuous_toFun := IsRightTopologicalSemigroup.continuous_mul_right _
        continuous_invFun := IsRightTopologicalSemigroup.continuous_mul_right _ }
    have himg : e '' (stoneCechUnit '' (H : Set G)) =
        stoneCechUnit '' ((H : Set G) * {q}) := by
      ext z
      dsimp only [e]
      simp only [Set.mem_image, Set.mem_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hwz⟩ ↦ ⟨h * q, ⟨h, hh, q, rfl, rfl⟩,
          (stoneCechUnit_mul h q).trans hwz⟩,
        fun ⟨_, ⟨h, hh, _, rfl, rfl⟩, hhz⟩ ↦ ⟨stoneCechUnit h, ⟨h, hh, rfl⟩,
          (stoneCechUnit_mul h q).symm.trans hhz⟩⟩
    change e '' closure (stoneCechUnit '' (H : Set G)) =
      closure (stoneCechUnit '' ((H : Set G) * {q}))
    rw [e.image_closure, himg]
  rw [hcl q₁, hcl q₂, disjoint_closure_stoneCechUnit_image_iff]
  exact hdisj hq₁ hq₂ hne

end SubgroupsAndCosets

end StoneCech

/-! ### 4. Complete Syndeticity and Right Ideals of `StoneCech G` -/

section CSAndRightIdeals

open scoped StoneCechSemigroup

private theorem exists_ultrafilter_forall_mem_of_fip {G : Type*}
    (I : Ultrafilter G → Set G)
    (hfip : ∀ (n : ℕ) (q : Fin n → Ultrafilter G), (⋂ i : Fin n, I (q i)).Nonempty) :
    ∃ u : Ultrafilter G, ∀ q : Ultrafilter G, I q ∈ u := by
  classical
  let F : Filter G := Filter.generate (Set.range I)
  have hne : F.NeBot := Filter.generate_neBot_iff.mpr fun t ht hfin ↦ by
    have : Fintype t := hfin.fintype
    let e := Fintype.equivFin t
    let q : Fin (Fintype.card t) → Ultrafilter G := fun i ↦ (ht (e.symm i).2).choose
    have hq : ∀ i : Fin (Fintype.card t), I (q i) = (e.symm i).1 :=
      fun i ↦ (ht (e.symm i).2).choose_spec
    obtain ⟨g, hg⟩ := hfip (Fintype.card t) q
    refine ⟨g, Set.mem_sInter.mpr fun A hAt ↦ ?_⟩
    have hg_i := Set.mem_iInter.mp hg (e ⟨A, hAt⟩)
    rw [hq, e.symm_apply_apply] at hg_i
    exact hg_i
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le F
  exact ⟨u, fun q ↦ hu (Filter.mem_generate_of_mem ⟨q, rfl⟩)⟩

private theorem isCompact_univ_iInter_nonempty {ι α : Type*} [TopologicalSpace α]
    [CompactSpace α] (C : ι → Set α) (hCcl : ∀ i, IsClosed (C i))
    (hfip : ∀ F : Finset ι, (⋂ i ∈ F, C i).Nonempty) : (⋂ i, C i).Nonempty := by
  classical
  have hne : (Set.univ ∩ ⋂ i : ι, C i).Nonempty := by
    refine IsCompact.inter_iInter_nonempty (s := Set.univ) isCompact_univ C hCcl fun F ↦ ?_
    simpa [Set.univ_inter] using hfip F
  simpa [Set.univ_inter] using hne

namespace Set

/-- **Stone–Čech ideal characterization of completely syndetic sets**: in a discrete group `G`,
a subset `A ⊆ G` is completely syndetic (`Set.IsCompleteSyndeticSet`) if and only if its closure
`closure (stoneCechUnit '' A)` in `StoneCech G` contains a right ideal
(`Semigroup.IsRightIdeal`). -/
@[to_additive isAddCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure
  /-- **Stone–Čech ideal characterization of additively completely syndetic sets**: in a discrete
  additive group `G`, a subset `A ⊆ G` is additively completely syndetic
  (`Set.IsAddCompleteSyndeticSet`) if and only if its closure `closure (stoneCechUnit '' A)` in
  `StoneCech G` contains an additive right ideal (`AddSemigroup.IsRightIdeal`). -/]
theorem isCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {A : Set G} :
    Set.IsCompleteSyndeticSet A ↔
      ∃ R : Set (StoneCech G), Semigroup.IsRightIdeal (StoneCech G) R ∧
        R ⊆ closure (stoneCechUnit '' A) := by
  classical
  constructor
  · intro hA
    let I : Ultrafilter G → Set G := fun q ↦ {g : G | Set.leftPreimageSet g A ∈ q}
    have hfip : ∀ (n : ℕ) (q : Fin n → Ultrafilter G), (⋂ i : Fin n, I (q i)).Nonempty := by
      intro n q
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcov : ∀ g : G, ∃ i : Fin n, (Set.leftPreimageSet g A)ᶜ ∈ q i := fun g ↦ by
        by_contra hnone
        push Not at hnone
        have hg : g ∈ ⋂ i : Fin n, I (q i) := Set.mem_iInter.mpr fun i ↦ by
          by_contra hnotmem
          exact hnone i (Ultrafilter.compl_mem_iff_notMem.mpr hnotmem)
        rw [hempty] at hg
        exact hg
      obtain ⟨F, hF⟩ := hA n
      let Fi : Fin n → Finset G := fun i ↦ F.filter fun f ↦ (Set.leftPreimageSet f⁻¹ A)ᶜ ∈ q i
      have hFi_mem : ∀ i : Fin n, (⋂ f ∈ Fi i, (Set.leftPreimageSet f⁻¹ A)ᶜ) ∈ q i :=
        fun i ↦ (Filter.biInter_finset_mem (Fi i)).mpr fun f hf ↦ (Finset.mem_filter.mp hf).2
      let s : Fin n → G := fun i ↦ ((q i).nonempty_of_mem (hFi_mem i)).some
      have hs_mem : ∀ (i : Fin n) (f : G), f ∈ Fi i → s i ∈ (Set.leftPreimageSet f⁻¹ A)ᶜ :=
        fun i f hf ↦ Set.mem_iInter₂.mp ((q i).nonempty_of_mem (hFi_mem i)).some_mem f hf
      let S : Finset G := Finset.univ.image s
      have hS_card : S.card ≤ n := Finset.card_image_le.trans (by simp)
      obtain ⟨f, hfF, hfS⟩ := hF S hS_card
      obtain ⟨i, hi⟩ := hcov f⁻¹
      have hfFi : f ∈ Fi i := Finset.mem_filter.mpr ⟨hfF, hi⟩
      have hsi_in : s i ∈ f • A :=
        hfS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hsi_in
      exact (hs_mem i f hfFi) hsi_in
    obtain ⟨u, hu⟩ := exists_ultrafilter_forall_mem_of_fip I hfip
    let p : StoneCech G := (stoneCechEquivUltrafilter G).symm u
    refine ⟨Semigroup.principalRightIdeal p, Semigroup.isRightIdeal_principalRightIdeal p, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [StoneCech.mem_closure_stoneCechUnit_image_iff_mem_ultrafilter,
      StoneCech.mem_toUltrafilter_mul_iff]
    simpa [p, I, Set.leftPreimageSet_def] using hu (stoneCechEquivUltrafilter G y)
  · rintro ⟨R, hR, hRA⟩ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Set.isNSyndeticSet_zero A
    · obtain ⟨p, hpR⟩ := hR.nonempty
      have hp_mem : ∀ q : Ultrafilter G,
          {g : G | Set.leftPreimageSet g A ∈ q} ∈ stoneCechEquivUltrafilter G p := fun q ↦ by
        have hmul : p * (stoneCechEquivUltrafilter G).symm q ∈ closure (stoneCechUnit '' A) :=
          hRA (hR.mul_mem hpR _)
        rw [StoneCech.mem_closure_stoneCechUnit_image_iff_mem_ultrafilter,
          StoneCech.mem_toUltrafilter_mul_iff, Homeomorph.apply_symm_apply] at hmul
        exact hmul
      by_contra hnot
      let C : G → Set (Fin n → Ultrafilter G) :=
        fun g ↦ {q | ∃ i : Fin n, (Set.leftPreimageSet g A)ᶜ ∈ q i}
      have hC_cl : ∀ g : G, IsClosed (C g) := fun g ↦ by
        have heq : C g = ⋃ i : Fin n,
            (fun q : Fin n → Ultrafilter G ↦ q i) ⁻¹'
              {v : Ultrafilter G | (Set.leftPreimageSet g A)ᶜ ∈ v} := by
          ext q
          simp [C]
        rw [heq]
        exact isClosed_iUnion_of_finite fun i ↦
          (ultrafilter_isClosed_basic _).preimage (continuous_apply i)
      have hfip : ∀ F : Finset G, (⋂ g ∈ F, C g).Nonempty := fun F ↦ by
        let F' : Finset G := insert 1 (F.image Inv.inv)
        have hnot' : ¬ ∀ S : Finset G, S.card ≤ n → ∃ f ∈ F', (S : Set G) ⊆ f • A :=
          fun h ↦ hnot ⟨F', h⟩
        push Not at hnot'
        obtain ⟨S, hScard, hSbad⟩ := hnot'
        have hSne : S.Nonempty := by
          by_contra hSe
          rw [Finset.not_nonempty_iff_eq_empty] at hSe
          subst hSe
          exact (hSbad 1 (Finset.mem_insert_self 1 _)) (by simp)
        obtain ⟨s₀, _⟩ := hSne
        let eS := Fintype.equivFin S
        have hcard_eq : Fintype.card S = S.card := Fintype.card_coe S
        let s : Fin n → G := fun i ↦
          if h : i.1 < Fintype.card S then (eS.symm ⟨i.1, h⟩).1 else s₀
        have hs_range : (S : Set G) ⊆ Set.range s := fun x hxS ↦ by
          have hx_lt : (eS ⟨x, hxS⟩).1 < Fintype.card S := (eS ⟨x, hxS⟩).2
          have hx_n : (eS ⟨x, hxS⟩).1 < n := by
            calc (eS ⟨x, hxS⟩).1 < Fintype.card S := hx_lt
              _ = S.card := hcard_eq
              _ ≤ n := hScard
          refine ⟨⟨(eS ⟨x, hxS⟩).1, hx_n⟩, ?_⟩
          dsimp only [s]
          split_ifs
          have hfin_eq : (⟨(eS ⟨x, hxS⟩).1, hx_lt⟩ : Fin (Fintype.card S)) = eS ⟨x, hxS⟩ :=
            Fin.ext rfl
          rw [hfin_eq, Equiv.symm_apply_apply]
        refine ⟨fun i ↦ pure (s i), Set.mem_iInter₂.mpr fun g hgF ↦ ?_⟩
        have hg_mem : g⁻¹ ∈ F' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hgF)
        obtain ⟨x, hxS, hxn⟩ := Set.not_subset.mp (hSbad g⁻¹ hg_mem)
        obtain ⟨i, rfl⟩ := hs_range hxS
        refine ⟨i, Ultrafilter.mem_pure.mpr fun hmem ↦ hxn ?_⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul]
        exact hmem
      obtain ⟨q, hq⟩ := isCompact_univ_iInter_nonempty C hC_cl hfip
      have hinter_mem : (⋂ i : Fin n, {g : G | Set.leftPreimageSet g A ∈ q i}) ∈
          stoneCechEquivUltrafilter G p :=
        Filter.iInter_mem.mpr fun i ↦ hp_mem (q i)
      obtain ⟨g, hg⟩ := (stoneCechEquivUltrafilter G p).nonempty_of_mem hinter_mem
      obtain ⟨i, hi⟩ := Set.mem_iInter.mp hq g
      exact (Ultrafilter.compl_mem_iff_notMem.mp hi) (Set.mem_iInter.mp hg i)

/-- In a discrete group `G`, a subset `A ⊆ G` is completely syndetic if and only if
`closure (stoneCechUnit '' A)` contains a minimal closed right ideal of `StoneCech G`. -/
theorem isCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure {G : Type*}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] {A : Set G} :
    Set.IsCompleteSyndeticSet A ↔
      ∃ R : Set (StoneCech G), Semigroup.IsMinimalClosedRightIdeal (StoneCech G) R ∧
        R ⊆ closure (stoneCechUnit '' A) := by
  rw [isCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure]
  refine ⟨?_, fun ⟨R, hR, hRA⟩ ↦ ⟨R, hR.isRightIdeal, hRA⟩⟩
  rintro ⟨R, hR, hRA⟩
  obtain ⟨R₀, hR₀sub, hR₀⟩ := Semigroup.exists_isMinimalClosedRightIdeal_subset
    hR.closure isClosed_closure
  exact ⟨R₀, hR₀, hR₀sub.trans (closure_minimal hRA isClosed_closure)⟩

/-- In a discrete additive group `G`, a subset `A ⊆ G` is additively completely syndetic if and
only if `closure (stoneCechUnit '' A)` contains a minimal closed additive right ideal of
`StoneCech G`. -/
theorem isAddCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure {G : Type*}
    [AddGroup G] [TopologicalSpace G] [DiscreteTopology G] {A : Set G} :
    Set.IsAddCompleteSyndeticSet A ↔
      ∃ R : Set (StoneCech G), AddSemigroup.IsMinimalClosedRightIdeal (StoneCech G) R ∧
        R ⊆ closure (stoneCechUnit '' A) := by
  rw [isAddCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure]
  refine ⟨?_, fun ⟨R, hR, hRA⟩ ↦ ⟨R, hR.isRightIdeal, hRA⟩⟩
  rintro ⟨R, hR, hRA⟩
  obtain ⟨R₀, hR₀sub, hR₀⟩ := AddSemigroup.exists_isMinimalClosedRightIdeal_subset
    hR.closure isClosed_closure
  exact ⟨R₀, hR₀, hR₀sub.trans (closure_minimal hRA isClosed_closure)⟩

end Set

end CSAndRightIdeals

/-! ### 5. `[Nontrivial]` Separation Witnesses -/

namespace StoneCech

open scoped StoneCechSemigroup

/-- `[Nontrivial]` positive and negative witnesses for `StoneCech` semigroup ideals and complete
syndeticity: on `ℤ`, `closure (stoneCechUnit '' (ℤ \ {0}))` contains a minimal closed additive
right ideal while `closure (stoneCechUnit '' (2ℤ))` contains no additive right ideal, and
`(ℤ, ·)` admits a minimal closed multiplicative right ideal in `StoneCech ℤ`. -/
theorem exists_nontrivial_stoneCechSemigroup_witnesses :
    (∃ R : Set (StoneCech ℤ),
        AddSemigroup.IsMinimalClosedRightIdeal (StoneCech ℤ) R ∧
          R ⊆ closure (stoneCechUnit '' ({(0 : ℤ)}ᶜ : Set ℤ))) ∧
      (¬ ∃ R : Set (StoneCech ℤ),
        AddSemigroup.IsRightIdeal (StoneCech ℤ) R ∧
          R ⊆ closure (stoneCechUnit '' {z : ℤ | z % 2 = 0})) ∧
      (∃ R : Set (StoneCech ℤ),
        Semigroup.IsMinimalClosedRightIdeal (StoneCech ℤ) R) := by
  classical
  obtain ⟨⟨_, heven_not2⟩, ⟨hcofinZ, -⟩, -⟩ :=
    Set.exists_nontrivial_completeSyndetic_witnesses
  have hpos : ∃ R : Set (StoneCech ℤ),
      AddSemigroup.IsMinimalClosedRightIdeal (StoneCech ℤ) R ∧
        R ⊆ closure (stoneCechUnit '' ({(0 : ℤ)}ᶜ : Set ℤ)) :=
    Set.isAddCompleteSyndeticSet_iff_exists_isMinimalClosedRightIdeal_subset_closure.mp hcofinZ
  have hneg : ¬ ∃ R : Set (StoneCech ℤ),
      AddSemigroup.IsRightIdeal (StoneCech ℤ) R ∧
        R ⊆ closure (stoneCechUnit '' {z : ℤ | z % 2 = 0}) := fun h ↦ by
    have hcs := Set.isAddCompleteSyndeticSet_iff_exists_isRightIdeal_subset_closure.mpr h
    exact heven_not2 (hcs 2)
  obtain ⟨Rm, hRm⟩ := Semigroup.exists_isMinimalClosedRightIdeal (S := StoneCech ℤ)
  exact ⟨hpos, hneg, Rm, hRm⟩

end StoneCech
