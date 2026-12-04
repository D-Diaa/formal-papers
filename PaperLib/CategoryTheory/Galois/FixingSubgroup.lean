module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Subobject.MonoOver
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Topology.Algebra.FilterBasis

import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Automorphism Fixing Subgroups and Subobject Group Filter Bases

This module defines subgroups of categorical automorphisms fixing a morphism or subobject under
postcomposition, proves their contravariant monotonicity under subobject factorization, and
constructs topological group filter bases and group topologies on `Aut L` from upward-directed,
`Aut L`-invariant families of monomorphisms over `L`, illustrated on `Type` by finite-domain
monomorphisms into an arbitrary type `L` (Hausdorff topological group) and subsingleton-domain
monomorphisms into `Fin 3` (downward-directed under pullback intersection, failing the
filter-basis intersection axiom).

## Main definitions

- `PaperLib.CategoryTheory.Aut.hom`, `PaperLib.CategoryTheory.Aut.inv`,
  `PaperLib.CategoryTheory.Aut.fixingSubgroup`: forward/inverse endomorphisms of an automorphism
  and the subgroup of automorphisms fixing a morphism under postcomposition.
- `PaperLib.CategoryTheory.MonoOver.instPreorder`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroup`: factorization preorder on `MonoOver L` and
  subobject fixing subgroups.
- `PaperLib.CategoryTheory.MonoOver.fixingSubgroupFilterBasis`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroupGroupFilterBasis`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroupTopology`: filter basis, group filter basis, and
  automorphism group topology induced by an upward-directed `Aut L`-invariant family of
  monomorphisms.
- `PaperLib.CategoryTheory.MonoOver.unitMonoOver`,
  `PaperLib.CategoryTheory.MonoOver.finiteDomainMonoOver`,
  `PaperLib.CategoryTheory.MonoOver.finiteDomainGroupFilterBasis`,
  `PaperLib.CategoryTheory.MonoOver.finiteDomainTopology`,
  `PaperLib.CategoryTheory.MonoOver.natFiniteGroupFilterBasis`,
  `PaperLib.CategoryTheory.MonoOver.natFiniteTopology`,
  `PaperLib.CategoryTheory.MonoOver.subsingletonMonoOverFinThree`: concrete families and topologies
  in `Type` illustrating Hausdorffness and the necessity of upward-directedness.

## Main results

- `PaperLib.CategoryTheory.Aut.mem_fixingSubgroup_iff`,
  `PaperLib.CategoryTheory.Aut.fixingSubgroup_le_of_factors`,
  `PaperLib.CategoryTheory.Aut.conj_mem_fixingSubgroup_iff`,
  `PaperLib.CategoryTheory.Aut.fixingSubgroup_id`,
  `PaperLib.CategoryTheory.Aut.fixingSubgroup_comp_isIso`,
  `PaperLib.CategoryTheory.Aut.fixingSubgroup_of_iso`
- `PaperLib.CategoryTheory.MonoOver.le_def`, `PaperLib.CategoryTheory.MonoOver.le_iff`,
  `PaperLib.CategoryTheory.MonoOver.mem_fixingSubgroup_iff`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroup_antitone`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroup_eq_of_iso`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroup_mk`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroup_mk_id`,
  `PaperLib.CategoryTheory.MonoOver.mem_fixingSubgroup_map_iff`,
  `PaperLib.CategoryTheory.MonoOver.conj_mem_fixingSubgroup_iff`
- `PaperLib.CategoryTheory.MonoOver.mem_fixingSubgroupFilterBasis_iff`,
  `PaperLib.CategoryTheory.MonoOver.mem_fixingSubgroupGroupFilterBasis_iff`,
  `PaperLib.CategoryTheory.MonoOver.isTopologicalGroup_fixingSubgroupTopology`,
  `PaperLib.CategoryTheory.MonoOver.fixingSubgroup_mem_nhds_one`,
  `PaperLib.CategoryTheory.MonoOver.isOpen_fixingSubgroup`,
  `PaperLib.CategoryTheory.MonoOver.isClosed_fixingSubgroup`,
  `PaperLib.CategoryTheory.MonoOver.t2Space_fixingSubgroupTopology_iff`
- `PaperLib.CategoryTheory.MonoOver.isTopologicalGroup_finiteDomainTopology`,
  `PaperLib.CategoryTheory.MonoOver.t2Space_finiteDomainTopology`,
  `PaperLib.CategoryTheory.MonoOver.isTopologicalGroup_natFiniteTopology`,
  `PaperLib.CategoryTheory.MonoOver.t2Space_natFiniteTopology`,
  `PaperLib.CategoryTheory.MonoOver.exists_nontrivial_mem_pointFixingSubgroup_nat`,
  `PaperLib.CategoryTheory.MonoOver.subsingletonMonoOverFinThree_downward_directed`,
  `PaperLib.CategoryTheory.MonoOver.not_exists_filterBasis_subsingletonMonoOverFinThree`,
  `PaperLib.CategoryTheory.MonoOver.not_upward_directed_subsingletonMonoOverFinThree`

## References

- Peter J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series 152, Cambridge University Press, 1990 (DOI: 10.1017/cbo9780511549809).
- Nicolas Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966 (zbMATH: 0301.54001).
- Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997 (ISBN: 0521587131).
- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, 1998 (DOI: 10.1007/978-1-4757-4721-8).
-/

public section

universe u₁ v₁ u

open CategoryTheory

namespace PaperLib.CategoryTheory

section FixingSubgroup

variable {C : Type u₁} [Category.{v₁} C]

namespace Aut

/-- Forward endomorphism underlying an automorphism `σ : Aut L`. -/
abbrev hom {L : C} (σ : _root_.CategoryTheory.Aut L) : L ⟶ L := σ.asIso.hom

/-- Inverse endomorphism underlying an automorphism `σ : Aut L`. -/
abbrev inv {L : C} (σ : _root_.CategoryTheory.Aut L) : L ⟶ L := σ.asIso.inv

/-- Subgroup `{σ : Aut L | i ≫ Aut.hom σ = i}` of automorphisms of `L` fixing a morphism
`i : E ⟶ L` under postcomposition. -/
@[expose]
def fixingSubgroup {L E : C} (i : E ⟶ L) : Subgroup (_root_.CategoryTheory.Aut L) where
  carrier := {σ : _root_.CategoryTheory.Aut L | i ≫ hom σ = i}
  one_mem' := by change i ≫ (1 : _root_.CategoryTheory.Aut L).asIso.hom = i; simp
  mul_mem' {σ τ} hσ hτ := by
    change i ≫ (σ * τ).asIso.hom = i
    rw [_root_.CategoryTheory.Aut.mul_asIso, Iso.trans_hom, ← Category.assoc, hτ, hσ]
  inv_mem' {σ} hσ := by
    change i ≫ (σ⁻¹).asIso.hom = i
    rw [_root_.CategoryTheory.Aut.inv_asIso, Iso.symm_hom, Iso.comp_inv_eq, hσ]

/-- An automorphism `σ : Aut L` lies in `Aut.fixingSubgroup i` iff `i ≫ Aut.hom σ = i`. -/
@[simp, grind =]
theorem mem_fixingSubgroup_iff {L E : C} (i : E ⟶ L) (σ : _root_.CategoryTheory.Aut L) :
    σ ∈ fixingSubgroup i ↔ i ≫ hom σ = i := Iff.rfl

/-- If `i₁ : E₁ ⟶ L` factors through `i₂ : E₂ ⟶ L` via `f ≫ i₂ = i₁`, then
`Aut.fixingSubgroup i₂ ≤ Aut.fixingSubgroup i₁`. -/
theorem fixingSubgroup_le_of_factors {L E₁ E₂ : C} {i₁ : E₁ ⟶ L} {i₂ : E₂ ⟶ L}
    (f : E₁ ⟶ E₂) (hf : f ≫ i₂ = i₁) :
    fixingSubgroup i₂ ≤ fixingSubgroup i₁ := by
  intro σ hσ
  rw [mem_fixingSubgroup_iff] at hσ ⊢
  rw [← hf, Category.assoc, hσ]

/-- Conjugating `τ` by `σ` fixes `i : E ⟶ L` iff `τ` fixes `i ≫ Aut.inv σ`. -/
theorem conj_mem_fixingSubgroup_iff {L E : C} (i : E ⟶ L)
    (σ τ : _root_.CategoryTheory.Aut L) :
    σ * τ * σ⁻¹ ∈ fixingSubgroup i ↔ τ ∈ fixingSubgroup (i ≫ inv σ) := by
  rw [mem_fixingSubgroup_iff, mem_fixingSubgroup_iff]
  change i ≫ ((σ * τ) * σ⁻¹).asIso.hom = i ↔
    (i ≫ σ.asIso.inv) ≫ τ.asIso.hom = i ≫ σ.asIso.inv
  rw [_root_.CategoryTheory.Aut.mul_asIso, _root_.CategoryTheory.Aut.mul_asIso,
    _root_.CategoryTheory.Aut.inv_asIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, ← Category.assoc]
  exact σ.asIso.symm.comp_inv_eq

/-- Only the identity automorphism fixes `𝟙 L`. -/
@[simp]
theorem fixingSubgroup_id (L : C) : fixingSubgroup (𝟙 L) = ⊥ := by
  ext σ
  rw [mem_fixingSubgroup_iff, Subgroup.mem_bot, Category.id_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext : 2; exact h
  · rw [h]; rfl

/-- Precomposing `i : E₂ ⟶ L` with an isomorphism `f : E₁ ⟶ E₂` leaves `Aut.fixingSubgroup`
unchanged. -/
theorem fixingSubgroup_comp_isIso {L E₁ E₂ : C} (f : E₁ ⟶ E₂) [IsIso f] (i : E₂ ⟶ L) :
    fixingSubgroup (f ≫ i) = fixingSubgroup i :=
  le_antisymm (fixingSubgroup_le_of_factors (_root_.CategoryTheory.inv f) (by simp))
    (fixingSubgroup_le_of_factors f rfl)

/-- Precomposing `i : E₂ ⟶ L` with an isomorphism `e : E₁ ≅ E₂` leaves `Aut.fixingSubgroup`
unchanged. -/
theorem fixingSubgroup_of_iso {L E₁ E₂ : C} (e : E₁ ≅ E₂) (i : E₂ ⟶ L) :
    fixingSubgroup (e.hom ≫ i) = fixingSubgroup i :=
  fixingSubgroup_comp_isIso e.hom i

end Aut

namespace MonoOver

/-- Factorization preorder on `MonoOver L`, where `x ≤ y` means `Nonempty (x ⟶ y)`. -/
scoped instance instPreorder (L : C) : Preorder (_root_.CategoryTheory.MonoOver L) where
  le x y := Nonempty (x ⟶ y)
  le_refl x := ⟨𝟙 x⟩
  le_trans _ _ _ := Nonempty.map2 (· ≫ ·)

/-- Definitional unfolding of the factorization preorder on `MonoOver L`. -/
theorem le_def {L : C} {x y : _root_.CategoryTheory.MonoOver L} :
    (x ≤ y) = Nonempty (x ⟶ y) := rfl

/-- Two monomorphisms `x, y : MonoOver L` satisfy `x ≤ y` iff `Nonempty (x ⟶ y)`. -/
@[simp, grind =]
theorem le_iff {L : C} {x y : _root_.CategoryTheory.MonoOver L} :
    x ≤ y ↔ Nonempty (x ⟶ y) := Iff.rfl

/-- Subgroup of `Aut L` fixing the underlying monomorphism `x.arrow` of `x : MonoOver L`. -/
@[expose]
def fixingSubgroup {L : C} (x : _root_.CategoryTheory.MonoOver L) :
    Subgroup (_root_.CategoryTheory.Aut L) :=
  Aut.fixingSubgroup x.arrow

/-- An automorphism `σ : Aut L` lies in `MonoOver.fixingSubgroup x` iff
`x.arrow ≫ Aut.hom σ = x.arrow`. -/
@[simp, grind =]
theorem mem_fixingSubgroup_iff {L : C} (x : _root_.CategoryTheory.MonoOver L)
    (σ : _root_.CategoryTheory.Aut L) :
    σ ∈ fixingSubgroup x ↔ x.arrow ≫ Aut.hom σ = x.arrow := Iff.rfl

/-- The assignment `x ↦ MonoOver.fixingSubgroup x` on `MonoOver L` is antitone with respect to the
factorization preorder. -/
theorem fixingSubgroup_antitone {L : C} :
    Antitone (fixingSubgroup (L := L)) := by
  intro x y hxy
  rw [le_def] at hxy
  obtain ⟨f⟩ := hxy
  exact Aut.fixingSubgroup_le_of_factors f.hom.left (_root_.CategoryTheory.MonoOver.w f)

/-- Isomorphic objects in `MonoOver L` have equal fixing subgroups in `Aut L`. -/
theorem fixingSubgroup_eq_of_iso {L : C} {x y : _root_.CategoryTheory.MonoOver L} (e : x ≅ y) :
    fixingSubgroup x = fixingSubgroup y :=
  le_antisymm (fixingSubgroup_antitone ⟨e.inv⟩) (fixingSubgroup_antitone ⟨e.hom⟩)

/-- Fixing subgroup of a constructed monomorphism `MonoOver.mk i`. -/
@[simp]
theorem fixingSubgroup_mk {L E : C} (i : E ⟶ L) [Mono i] :
    fixingSubgroup (_root_.CategoryTheory.MonoOver.mk i) = Aut.fixingSubgroup i := rfl

/-- The identity monomorphism `MonoOver.mk (𝟙 L)` has trivial fixing subgroup. -/
theorem fixingSubgroup_mk_id (L : C) :
    fixingSubgroup (_root_.CategoryTheory.MonoOver.mk (𝟙 L)) = ⊥ :=
  Aut.fixingSubgroup_id L

/-- An automorphism `τ` fixes `(MonoOver.map (Aut.hom σ)).obj x` iff `σ⁻¹ * τ * σ` fixes `x`. -/
theorem mem_fixingSubgroup_map_iff {L : C} (x : _root_.CategoryTheory.MonoOver L)
    (σ τ : _root_.CategoryTheory.Aut L) :
    τ ∈ fixingSubgroup ((_root_.CategoryTheory.MonoOver.map (Aut.hom σ)).obj x) ↔
      σ⁻¹ * τ * σ ∈ fixingSubgroup x := by
  rw [mem_fixingSubgroup_iff, mem_fixingSubgroup_iff,
    _root_.CategoryTheory.MonoOver.map_obj_arrow]
  change (x.arrow ≫ σ.asIso.hom) ≫ τ.asIso.hom = x.arrow ≫ σ.asIso.hom ↔
    x.arrow ≫ ((σ⁻¹ * τ) * σ).asIso.hom = x.arrow
  rw [_root_.CategoryTheory.Aut.mul_asIso, _root_.CategoryTheory.Aut.mul_asIso,
    _root_.CategoryTheory.Aut.inv_asIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, ← Category.assoc, σ.asIso.comp_inv_eq, eq_comm]

/-- Conjugating `τ` by `σ` fixes `x : MonoOver L` iff `τ` fixes
`(MonoOver.map (Aut.hom σ⁻¹)).obj x`. -/
theorem conj_mem_fixingSubgroup_iff {L : C} (x : _root_.CategoryTheory.MonoOver L)
    (σ τ : _root_.CategoryTheory.Aut L) :
    σ * τ * σ⁻¹ ∈ fixingSubgroup x ↔
      τ ∈ fixingSubgroup ((_root_.CategoryTheory.MonoOver.map (Aut.hom σ⁻¹)).obj x) := by
  rw [mem_fixingSubgroup_map_iff, inv_inv]

/-- Filter basis on `Aut L` formed by `{fixingSubgroup x | x ∈ S}` for a nonempty
upward-directed family `S : Set (MonoOver L)`. -/
@[expose]
def fixingSubgroupFilterBasis {L : C} (S : Set (_root_.CategoryTheory.MonoOver L))
    (hS : S.Nonempty)
    (hsup : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∃ x ∈ S, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x)) :
    FilterBasis (_root_.CategoryTheory.Aut L) where
  sets := { U : Set (_root_.CategoryTheory.Aut L) |
    ∃ x ∈ S, (fixingSubgroup x : Set (_root_.CategoryTheory.Aut L)) = U }
  nonempty := let ⟨x, hx⟩ := hS; ⟨_, ⟨x, hx, rfl⟩⟩
  inter_sets := by
    rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    obtain ⟨x, hx, h₁, h₂⟩ := hsup x₁ hx₁ x₂ hx₂
    exact ⟨_, ⟨x, hx, rfl⟩,
      Set.subset_inter (fixingSubgroup_antitone h₁) (fixingSubgroup_antitone h₂)⟩

/-- Membership characterization for `MonoOver.fixingSubgroupFilterBasis`. -/
theorem mem_fixingSubgroupFilterBasis_iff {L : C} (S : Set (_root_.CategoryTheory.MonoOver L))
    (hS : S.Nonempty)
    (hsup : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∃ x ∈ S, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x))
    {U : Set (_root_.CategoryTheory.Aut L)} :
    U ∈ fixingSubgroupFilterBasis S hS hsup ↔
      ∃ x ∈ S, (fixingSubgroup x : Set (_root_.CategoryTheory.Aut L)) = U := Iff.rfl

/-- Group filter basis on `Aut L` formed by `{fixingSubgroup x | x ∈ S}` for a nonempty,
upward-directed, `Aut L`-invariant family `S : Set (MonoOver L)`. -/
@[expose, instance_reducible]
def fixingSubgroupGroupFilterBasis {L : C} (S : Set (_root_.CategoryTheory.MonoOver L))
    (hS : S.Nonempty)
    (hsup : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∃ x ∈ S, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x))
    (hact : ∀ x ∈ S, ∀ σ : _root_.CategoryTheory.Aut L,
      (_root_.CategoryTheory.MonoOver.map (Aut.hom σ)).obj x ∈ S) :
    GroupFilterBasis (_root_.CategoryTheory.Aut L) where
  toFilterBasis := fixingSubgroupFilterBasis S hS hsup
  one' := by rintro U ⟨x, _, rfl⟩; exact (fixingSubgroup x).one_mem
  mul' := by
    rintro U ⟨x, hx, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨σ, hσ, τ, hτ, rfl⟩
    exact (fixingSubgroup x).mul_mem hσ hτ
  inv' := by
    rintro U ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, fun σ hσ ↦ (fixingSubgroup x).inv_mem hσ⟩
  conj' := by
    rintro σ U ⟨x, hx, rfl⟩
    exact ⟨_, ⟨(_root_.CategoryTheory.MonoOver.map (Aut.hom σ⁻¹)).obj x, hact x hx σ⁻¹, rfl⟩,
      fun τ hτ ↦ (conj_mem_fixingSubgroup_iff x σ τ).mpr hτ⟩

/-- Membership characterization for `MonoOver.fixingSubgroupGroupFilterBasis`. -/
theorem mem_fixingSubgroupGroupFilterBasis_iff {L : C}
    (S : Set (_root_.CategoryTheory.MonoOver L))
    (hS : S.Nonempty)
    (hsup : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∃ x ∈ S, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x))
    (hact : ∀ x ∈ S, ∀ σ : _root_.CategoryTheory.Aut L,
      (_root_.CategoryTheory.MonoOver.map (Aut.hom σ)).obj x ∈ S)
    {U : Set (_root_.CategoryTheory.Aut L)} :
    U ∈ fixingSubgroupGroupFilterBasis S hS hsup hact ↔
      ∃ x ∈ S, (fixingSubgroup x : Set (_root_.CategoryTheory.Aut L)) = U := Iff.rfl

/-- Topological space structure on `Aut L` whose neighborhood basis of `1` consists of
`{fixingSubgroup x | x ∈ S}`. -/
@[expose, instance_reducible]
def fixingSubgroupTopology {L : C} (S : Set (_root_.CategoryTheory.MonoOver L))
    (hS : S.Nonempty)
    (hsup : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∃ x ∈ S, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x))
    (hact : ∀ x ∈ S, ∀ σ : _root_.CategoryTheory.Aut L,
      (_root_.CategoryTheory.MonoOver.map (Aut.hom σ)).obj x ∈ S) :
    TopologicalSpace (_root_.CategoryTheory.Aut L) :=
  (fixingSubgroupGroupFilterBasis S hS hsup hact).topology

section Topology

variable {L : C} (S : Set (_root_.CategoryTheory.MonoOver L)) (hS : S.Nonempty)
  (hsup : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∃ x ∈ S, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x))
  (hact : ∀ x ∈ S, ∀ σ : _root_.CategoryTheory.Aut L,
    (_root_.CategoryTheory.MonoOver.map (Aut.hom σ)).obj x ∈ S)

/-- The topology `fixingSubgroupTopology S hS hsup hact` makes `Aut L` a topological group. -/
theorem isTopologicalGroup_fixingSubgroupTopology :
    @IsTopologicalGroup (_root_.CategoryTheory.Aut L)
      (fixingSubgroupTopology S hS hsup hact) _ :=
  (fixingSubgroupGroupFilterBasis S hS hsup hact).isTopologicalGroup

/-- Every fixing subgroup `fixingSubgroup x` (`x ∈ S`) is a neighborhood of `1`. -/
theorem fixingSubgroup_mem_nhds_one {x : _root_.CategoryTheory.MonoOver L} (hx : x ∈ S) :
    (fixingSubgroup x : Set (_root_.CategoryTheory.Aut L)) ∈
      @nhds (_root_.CategoryTheory.Aut L) (fixingSubgroupTopology S hS hsup hact) 1 :=
  (fixingSubgroupGroupFilterBasis S hS hsup hact).mem_nhds_one ⟨x, hx, rfl⟩

/-- Every fixing subgroup `fixingSubgroup x` (`x ∈ S`) is open in `fixingSubgroupTopology`. -/
theorem isOpen_fixingSubgroup {x : _root_.CategoryTheory.MonoOver L} (hx : x ∈ S) :
    @IsOpen (_root_.CategoryTheory.Aut L) (fixingSubgroupTopology S hS hsup hact)
      (fixingSubgroup x : Set (_root_.CategoryTheory.Aut L)) := by
  let _ := fixingSubgroupTopology S hS hsup hact
  have := isTopologicalGroup_fixingSubgroupTopology S hS hsup hact
  exact Subgroup.isOpen_of_mem_nhds (fixingSubgroup x)
    (fixingSubgroup_mem_nhds_one S hS hsup hact hx)

/-- Every fixing subgroup `fixingSubgroup x` (`x ∈ S`) is closed in `fixingSubgroupTopology`. -/
theorem isClosed_fixingSubgroup {x : _root_.CategoryTheory.MonoOver L} (hx : x ∈ S) :
    @IsClosed (_root_.CategoryTheory.Aut L) (fixingSubgroupTopology S hS hsup hact)
      (fixingSubgroup x : Set (_root_.CategoryTheory.Aut L)) := by
  let _ := fixingSubgroupTopology S hS hsup hact
  have := isTopologicalGroup_fixingSubgroupTopology S hS hsup hact
  exact Subgroup.isClosed_of_isOpen (fixingSubgroup x)
    (isOpen_fixingSubgroup S hS hsup hact hx)

/-- The topology `fixingSubgroupTopology S hS hsup hact` on `Aut L` is Hausdorff iff
`S` is jointly separating for automorphisms of `L`. -/
theorem t2Space_fixingSubgroupTopology_iff :
    @T2Space (_root_.CategoryTheory.Aut L) (fixingSubgroupTopology S hS hsup hact) ↔
      ∀ σ : _root_.CategoryTheory.Aut L, (∀ x ∈ S, x.arrow ≫ Aut.hom σ = x.arrow) → σ = 1 := by
  let F := fixingSubgroupGroupFilterBasis S hS hsup hact
  rw [@GroupFilterBasis.t2Space_iff_sInter_subset (_root_.CategoryTheory.Aut L) _
    (fixingSubgroupTopology S hS hsup hact) F rfl, Set.subset_singleton_iff]
  simp only [Set.mem_sInter]
  refine ⟨fun h σ hσ ↦ h σ ?_, fun h σ hσ ↦ h σ fun x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (mem_fixingSubgroup_iff x σ).mpr (hσ x hx)
  · exact (mem_fixingSubgroup_iff x σ).mp (hσ _ ⟨x, hx, rfl⟩)

end Topology

end MonoOver

end FixingSubgroup

section Examples

namespace MonoOver

private def emptyMonoOver (L : Type u) : _root_.CategoryTheory.MonoOver L :=
  have : Mono (TypeCat.ofHom (PEmpty.elim : PEmpty.{u + 1} → L)) :=
    (ofHom_mono_iff_injective _).mpr fun a ↦ PEmpty.elim a
  _root_.CategoryTheory.MonoOver.mk (TypeCat.ofHom (PEmpty.elim : PEmpty.{u + 1} → L))

/-- Point monomorphism `PUnit ⟶ L` picking out an element `b : L`. -/
@[expose]
def unitMonoOver {L : Type u} (b : L) : _root_.CategoryTheory.MonoOver L :=
  have : Mono (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ b) :=
    (ofHom_mono_iff_injective _).mpr (Function.injective_of_subsingleton _)
  _root_.CategoryTheory.MonoOver.mk (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ b)

/-- Family of monomorphisms into `L : Type u` whose domain is finite. -/
@[expose]
def finiteDomainMonoOver (L : Type u) : Set (_root_.CategoryTheory.MonoOver L) :=
  { x : _root_.CategoryTheory.MonoOver L | Finite x.obj.left }

/-- Membership characterization for `MonoOver.finiteDomainMonoOver`. -/
@[simp, grind =]
theorem mem_finiteDomainMonoOver_iff {L : Type u} (x : _root_.CategoryTheory.MonoOver L) :
    x ∈ finiteDomainMonoOver L ↔ Finite x.obj.left := Iff.rfl

/-- The family `finiteDomainMonoOver L` is nonempty, witnessed by `emptyMonoOver L`. -/
theorem finiteDomainMonoOver_nonempty (L : Type u) : (finiteDomainMonoOver L).Nonempty :=
  ⟨emptyMonoOver L, show Finite PEmpty.{u + 1} from inferInstance⟩

/-- Finite-domain monomorphisms into `L : Type u` are upward-directed via union of ranges. -/
theorem finiteDomainMonoOver_directed (L : Type u) :
    ∀ x₁ ∈ finiteDomainMonoOver L, ∀ x₂ ∈ finiteDomainMonoOver L,
      ∃ x ∈ finiteDomainMonoOver L, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x) := by
  intro x₁ hx₁ x₂ hx₂
  have _ : Finite x₁.obj.left := hx₁
  have _ : Finite x₂.obj.left := hx₂
  let A : Type u := { b : L // b ∈ Set.range x₁.arrow ∪ Set.range x₂.arrow }
  have hi : Mono (TypeCat.ofHom (Subtype.val : A → L)) :=
    (ofHom_mono_iff_injective Subtype.val).mpr Subtype.val_injective
  let x : _root_.CategoryTheory.MonoOver L :=
    _root_.CategoryTheory.MonoOver.mk (TypeCat.ofHom (Subtype.val : A → L))
  have hx : Finite x.obj.left :=
    Set.Finite.to_subtype ((Set.finite_range x₁.arrow).union (Set.finite_range x₂.arrow))
  let f₁ : x₁.obj.left ⟶ x.obj.left := TypeCat.ofHom fun a ↦ ⟨x₁.arrow a, Or.inl ⟨a, rfl⟩⟩
  let f₂ : x₂.obj.left ⟶ x.obj.left := TypeCat.ofHom fun a ↦ ⟨x₂.arrow a, Or.inr ⟨a, rfl⟩⟩
  exact ⟨x, hx,
    ⟨_root_.CategoryTheory.MonoOver.homMk f₁ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩,
    ⟨_root_.CategoryTheory.MonoOver.homMk f₂ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩⟩

/-- Finite-domain monomorphisms into `L : Type u` are stable under postcomposition by
automorphisms of `L`. -/
theorem finiteDomainMonoOver_map_mem (L : Type u) :
    ∀ x ∈ finiteDomainMonoOver L,
      ∀ σ : _root_.CategoryTheory.Aut L,
        (_root_.CategoryTheory.MonoOver.map (Aut.hom σ)).obj x ∈ finiteDomainMonoOver L :=
  fun _ hx _ ↦ hx

/-- Group filter basis on `Aut L` (`L : Type u`) induced by finite-domain monomorphisms into `L`. -/
@[expose, instance_reducible]
noncomputable def finiteDomainGroupFilterBasis (L : Type u) :
    GroupFilterBasis (_root_.CategoryTheory.Aut L) :=
  fixingSubgroupGroupFilterBasis (finiteDomainMonoOver L) (finiteDomainMonoOver_nonempty L)
    (finiteDomainMonoOver_directed L) (finiteDomainMonoOver_map_mem L)

/-- Permutation topology on `Aut L` (`L : Type u`) generated by finite-domain monomorphisms into
`L`. -/
@[expose, instance_reducible]
noncomputable def finiteDomainTopology (L : Type u) :
    TopologicalSpace (_root_.CategoryTheory.Aut L) :=
  (finiteDomainGroupFilterBasis L).topology

/-- `Aut L` (`L : Type u`) equipped with `finiteDomainTopology L` is a topological group. -/
theorem isTopologicalGroup_finiteDomainTopology (L : Type u) :
    @IsTopologicalGroup (_root_.CategoryTheory.Aut L) (finiteDomainTopology L) _ :=
  (finiteDomainGroupFilterBasis L).isTopologicalGroup

/-- `Aut L` (`L : Type u`) equipped with `finiteDomainTopology L` is Hausdorff. -/
theorem t2Space_finiteDomainTopology (L : Type u) :
    @T2Space (_root_.CategoryTheory.Aut L) (finiteDomainTopology L) := by
  change @T2Space (_root_.CategoryTheory.Aut L) (fixingSubgroupTopology (finiteDomainMonoOver L)
    (finiteDomainMonoOver_nonempty L) (finiteDomainMonoOver_directed L)
    (finiteDomainMonoOver_map_mem L))
  rw [t2Space_fixingSubgroupTopology_iff]
  intro σ hσ
  ext : 2
  refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
  exact ConcreteCategory.congr_hom
    (hσ (unitMonoOver b) (show Finite PUnit.{u + 1} from inferInstance)) PUnit.unit

/-- Group filter basis on `Aut ℕ` induced by finite-domain monomorphisms into `ℕ`. -/
@[expose, instance_reducible]
noncomputable def natFiniteGroupFilterBasis : GroupFilterBasis (_root_.CategoryTheory.Aut ℕ) :=
  finiteDomainGroupFilterBasis ℕ

/-- Permutation topology on `Aut ℕ` generated by finite-domain monomorphisms into `ℕ`. -/
@[expose, instance_reducible]
noncomputable def natFiniteTopology : TopologicalSpace (_root_.CategoryTheory.Aut ℕ) :=
  finiteDomainTopology ℕ

/-- `Aut ℕ` equipped with `natFiniteTopology` is a topological group. -/
theorem isTopologicalGroup_natFiniteTopology :
    @IsTopologicalGroup (_root_.CategoryTheory.Aut ℕ) natFiniteTopology _ :=
  isTopologicalGroup_finiteDomainTopology ℕ

/-- `Aut ℕ` equipped with `natFiniteTopology` is Hausdorff. -/
theorem t2Space_natFiniteTopology :
    @T2Space (_root_.CategoryTheory.Aut ℕ) natFiniteTopology :=
  t2Space_finiteDomainTopology ℕ

/-- `Aut ℕ` is nontrivial and point-fixing subgroups contain non-identity elements. -/
theorem exists_nontrivial_mem_pointFixingSubgroup_nat :
    ∃ σ : _root_.CategoryTheory.Aut ℕ,
      σ ≠ 1 ∧ σ ∈ fixingSubgroup (unitMonoOver (2 : ℕ)) := by
  refine ⟨_root_.CategoryTheory.Aut.of (Equiv.swap 0 1).toIso, ?_, ?_⟩
  · intro h
    exact absurd (ConcreteCategory.congr_hom (congrArg Aut.hom h) 0) (by decide)
  · exact (mem_fixingSubgroup_iff _ _).mpr <|
      ConcreteCategory.hom_ext _ _ fun _ ↦ (by decide : Equiv.swap 0 1 2 = 2)

/-- Family of monomorphisms into `Fin 3` whose domain is a subsingleton (cardinality `≤ 1`). -/
@[expose]
def subsingletonMonoOverFinThree : Set (_root_.CategoryTheory.MonoOver (Fin 3)) :=
  { x : _root_.CategoryTheory.MonoOver (Fin 3) | Subsingleton x.obj.left }

/-- Membership characterization for `MonoOver.subsingletonMonoOverFinThree`. -/
@[simp, grind =]
theorem mem_subsingletonMonoOverFinThree_iff (x : _root_.CategoryTheory.MonoOver (Fin 3)) :
    x ∈ subsingletonMonoOverFinThree ↔ Subsingleton x.obj.left := Iff.rfl

/-- `subsingletonMonoOverFinThree` is nonempty. -/
theorem subsingletonMonoOverFinThree_nonempty : subsingletonMonoOverFinThree.Nonempty :=
  ⟨emptyMonoOver (Fin 3), show Subsingleton PEmpty from inferInstance⟩

/-- `subsingletonMonoOverFinThree` is invariant under postcomposition by `Aut (Fin 3)`. -/
theorem subsingletonMonoOverFinThree_map_mem :
    ∀ x ∈ subsingletonMonoOverFinThree,
      ∀ σ : _root_.CategoryTheory.Aut (Fin 3),
        (_root_.CategoryTheory.MonoOver.map (Aut.hom σ)).obj x ∈ subsingletonMonoOverFinThree :=
  fun _ hx _ ↦ hx

/-- `subsingletonMonoOverFinThree` is downward-directed (closed under pullback intersections). -/
theorem subsingletonMonoOverFinThree_downward_directed :
    ∀ x₁ ∈ subsingletonMonoOverFinThree, ∀ x₂ ∈ subsingletonMonoOverFinThree,
      ∃ x ∈ subsingletonMonoOverFinThree, Nonempty (x ⟶ x₁) ∧ Nonempty (x ⟶ x₂) := by
  intro x₁ hx₁ x₂ hx₂
  have _ : Subsingleton x₁.obj.left := hx₁
  have _ : Subsingleton x₂.obj.left := hx₂
  let P : Type := { p : x₁.obj.left × x₂.obj.left // x₁.arrow p.1 = x₂.arrow p.2 }
  let j : P → Fin 3 := fun p ↦ x₁.arrow p.1.1
  have hj : Mono (TypeCat.ofHom j) :=
    (ofHom_mono_iff_injective j).mpr (Function.injective_of_subsingleton j)
  let x : _root_.CategoryTheory.MonoOver (Fin 3) :=
    _root_.CategoryTheory.MonoOver.mk (TypeCat.ofHom j)
  let g₁ : x.obj.left ⟶ x₁.obj.left := TypeCat.ofHom fun p ↦ p.1.1
  let g₂ : x.obj.left ⟶ x₂.obj.left := TypeCat.ofHom fun p ↦ p.1.2
  exact ⟨x, show Subsingleton P from inferInstance,
    ⟨_root_.CategoryTheory.MonoOver.homMk g₁ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩,
    ⟨_root_.CategoryTheory.MonoOver.homMk g₂ (ConcreteCategory.hom_ext _ _ fun p ↦ p.2.symm)⟩⟩

private lemma fin_three_swap_ne {u v : Fin 3} (x : _root_.CategoryTheory.MonoOver (Fin 3))
    (hu : ¬ ∃ a : x.obj.left, x.arrow a = u) (hv : ¬ ∃ a : x.obj.left, x.arrow a = v) :
    _root_.CategoryTheory.Aut.of (Equiv.swap u v).toIso ∈ fixingSubgroup x :=
  (mem_fixingSubgroup_iff x _).mpr <| ConcreteCategory.hom_ext _ _ fun a ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hu ⟨a, h⟩) (fun h ↦ hv ⟨a, h⟩)

private lemma fin_three_swap_unique {u v w : Fin 3} (huw : u ≠ w) (hvw : v ≠ w)
    (x : _root_.CategoryTheory.MonoOver (Fin 3)) [Subsingleton x.obj.left] {a₀ : x.obj.left}
    (ha₀ : x.arrow a₀ = w) :
    _root_.CategoryTheory.Aut.of (Equiv.swap u v).toIso ∈ fixingSubgroup x :=
  fin_three_swap_ne x (fun ⟨a, ha⟩ ↦ huw (ha.symm.trans (Subsingleton.elim a a₀ ▸ ha₀)))
    (fun ⟨a, ha⟩ ↦ hvw (ha.symm.trans (Subsingleton.elim a a₀ ▸ ha₀)))

private lemma fin_three_swap_not_mem_unit (u v : Fin 3) (huv : u ≠ v) :
    _root_.CategoryTheory.Aut.of (Equiv.swap u v).toIso ∉ fixingSubgroup (unitMonoOver u) := by
  rw [mem_fixingSubgroup_iff]
  intro h
  have heq : Equiv.swap u v u = u := ConcreteCategory.congr_hom h PUnit.unit
  rw [Equiv.swap_apply_left] at heq
  exact huv heq.symm

/-- The fixing subgroups of `subsingletonMonoOverFinThree` fail the filter-basis intersection
axiom (`FilterBasis.inter_sets`), even though `subsingletonMonoOverFinThree` is nonempty,
`Aut (Fin 3)`-invariant, and downward-directed under pullback intersection. -/
theorem not_exists_filterBasis_subsingletonMonoOverFinThree :
    ¬ ∃ B : FilterBasis (_root_.CategoryTheory.Aut (Fin 3)),
      B.sets = { U : Set (_root_.CategoryTheory.Aut (Fin 3)) |
        ∃ x ∈ subsingletonMonoOverFinThree,
          (fixingSubgroup x : Set (_root_.CategoryTheory.Aut (Fin 3))) = U } := by
  rintro ⟨B, hB⟩
  have hp₀ : (fixingSubgroup (unitMonoOver (0 : Fin 3)) :
      Set (_root_.CategoryTheory.Aut (Fin 3))) ∈ B.sets :=
    hB ▸ ⟨unitMonoOver 0, show Subsingleton PUnit from inferInstance, rfl⟩
  have hp₁ : (fixingSubgroup (unitMonoOver (1 : Fin 3)) :
      Set (_root_.CategoryTheory.Aut (Fin 3))) ∈ B.sets :=
    hB ▸ ⟨unitMonoOver 1, show Subsingleton PUnit from inferInstance, rfl⟩
  obtain ⟨U, hU, hsub⟩ := B.inter_sets hp₀ hp₁
  obtain ⟨x, hx, rfl⟩ := hB ▸ hU
  have _ : Subsingleton x.obj.left := hx
  by_cases h0 : ∃ a : x.obj.left, x.arrow a = 0
  · rcases h0 with ⟨a₀, ha₀⟩
    exact fin_three_swap_not_mem_unit 1 2 (by decide)
      (hsub (fin_three_swap_unique (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (2 : Fin 3) ≠ 0) x ha₀)).2
  · by_cases h1 : ∃ a : x.obj.left, x.arrow a = 1
    · rcases h1 with ⟨a₁, ha₁⟩
      exact fin_three_swap_not_mem_unit 0 2 (by decide)
        (hsub (fin_three_swap_unique (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (2 : Fin 3) ≠ 1) x ha₁)).1
    · exact fin_three_swap_not_mem_unit 0 1 (by decide)
        (hsub (fin_three_swap_ne x h0 h1)).1

/-- Consequently, `subsingletonMonoOverFinThree` is not upward-directed. -/
theorem not_upward_directed_subsingletonMonoOverFinThree :
    ¬ (∀ x₁ ∈ subsingletonMonoOverFinThree, ∀ x₂ ∈ subsingletonMonoOverFinThree,
      ∃ x ∈ subsingletonMonoOverFinThree, Nonempty (x₁ ⟶ x) ∧ Nonempty (x₂ ⟶ x)) := by
  intro hsup
  exact not_exists_filterBasis_subsingletonMonoOverFinThree
    ⟨fixingSubgroupFilterBasis subsingletonMonoOverFinThree
      subsingletonMonoOverFinThree_nonempty hsup, rfl⟩

end MonoOver

end Examples

end PaperLib.CategoryTheory
