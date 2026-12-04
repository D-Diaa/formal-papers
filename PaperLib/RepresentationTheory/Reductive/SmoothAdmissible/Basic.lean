module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.RepresentationTheory.Intertwining

import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Smooth Vectors, Smoothness, Admissibility, and Compact-Open Bases

This module develops the basic definitions and structural properties of smooth vectors, smooth and
admissible representations, invariant restriction maps, compact-open subgroup neighborhood bases on
locally compact nonarchimedean groups, and open normal cores inside compact open subgroups.

Given a topological group `G` and a representation `ρ : Representation k G V`, a vector `v : V` is
smooth if it is fixed by an open subgroup of `G`, equivalently if its point stabilizer
`ρ.stabilizerSubgroup v` is open in `G`. Smooth vectors form a `G`-stable submodule
`ρ.smoothSubmodule` carrying the restricted smooth representation `ρ.smoothRep`. When `G` is a
locally compact nonarchimedean group, compact open subgroups form a neighborhood basis at `1 : G`,
so `ρ.smoothSubmodule` is exhausted by the invariants of compact open subgroups.

## Main declarations

* `Representation.stabilizerSubgroup`: point stabilizer subgroup of a vector in a representation.
* `Representation.smoothSubmodule`, `Representation.smoothRep`,
  `Representation.IntertwiningMap.mapSmooth`: submodule of smooth vectors, restricted smooth
  representation, and induced intertwining map on smooth submodules.
* `Representation.IntertwiningMap.invariantsMap`: induced `k`-linear map on `G`-invariants.
* `Representation.IsSmooth`, `Representation.IsAdmissible`, `Representation.Equiv.isSmooth_iff`,
  `Representation.Equiv.isAdmissible_iff`: smoothness and admissibility predicates for
  representations of topological groups and their invariance under representation equivalence.
* `Representation.exists_compact_openSubgroup_subset`,
  `Representation.mem_smoothSubmodule_iff_exists_compact_openSubgroup`,
  `Representation.iSup_invariants_compact_openSubgroup_eq_smoothSubmodule`,
  `Representation.iUnion_invariants_compact_openSubgroup_eq_smoothSubmodule`: compact open subgroup
  neighborhood bases and exhaustion of smooth vectors on locally compact nonarchimedean groups.
* `Representation.finiteIndex_of_isOpen_subgroup`,
  `Representation.isOpen_normalCore_of_isOpen_subgroup`,
  `Representation.finiteIndex_normalCore_of_isOpen_subgroup`: finite-index and open normal core
  properties of open subgroups of compact open subgroups.
-/

public section

open scoped Topology

namespace Representation

/-! ### Point stabilizers, smooth vectors, and smoothness -/

section Stabilizer

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- The point stabilizer subgroup `{g : G | ρ g v = v}` of a vector `v` in a representation `ρ`. -/
@[expose] def stabilizerSubgroup (ρ : Representation k G V) (v : V) : Subgroup G where
  carrier := {g : G | ρ g v = v}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, map_mul, mul_apply_eq_comp, hb, ha]
  one_mem' := by simp
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, ← hg, inv_self_apply, hg]

/-- Definitional unfolding of the carrier of `Representation.stabilizerSubgroup`. -/
theorem stabilizerSubgroup_def (ρ : Representation k G V) (v : V) :
    (ρ.stabilizerSubgroup v : Set G) = {g : G | ρ g v = v} :=
  rfl

/-- Membership characterization for `Representation.stabilizerSubgroup`. -/
@[simp, grind =]
theorem mem_stabilizerSubgroup_iff {ρ : Representation k G V} {v : V} {g : G} :
    g ∈ ρ.stabilizerSubgroup v ↔ ρ g v = v :=
  Iff.rfl

end Stabilizer

section SmoothBasic

variable {k G V W : Type*} [Semiring k] [Group G] [TopologicalSpace G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- The `k`-submodule of smooth vectors of a representation `ρ`, consisting of vectors fixed
pointwise by some open subgroup of `G`. -/
@[expose] def smoothSubmodule (ρ : Representation k G V) : Submodule k V where
  carrier := {v : V | ∃ U : OpenSubgroup G, ∀ g ∈ U, ρ g v = v}
  zero_mem' := ⟨⊤, fun g _ ↦ map_zero (ρ g)⟩
  add_mem' {v₁ v₂} := by
    rintro ⟨U₁, h₁⟩ ⟨U₂, h₂⟩
    exact ⟨U₁ ⊓ U₂, fun g hg ↦ by rw [map_add, h₁ g hg.1, h₂ g hg.2]⟩
  smul_mem' c v := by
    rintro ⟨U, h⟩
    exact ⟨U, fun g hg ↦ by rw [map_smul, h g hg]⟩

/-- Definitional unfolding of the carrier of `Representation.smoothSubmodule`. -/
theorem smoothSubmodule_def (ρ : Representation k G V) :
    (ρ.smoothSubmodule : Set V) = {v : V | ∃ U : OpenSubgroup G, ∀ g ∈ U, ρ g v = v} :=
  rfl

/-- Membership characterization for `Representation.smoothSubmodule`. -/
@[simp, grind =]
theorem mem_smoothSubmodule_iff {ρ : Representation k G V} {v : V} :
    v ∈ ρ.smoothSubmodule ↔ ∃ U : OpenSubgroup G, ∀ g ∈ U, ρ g v = v :=
  Iff.rfl

/-- A representation `ρ` of a topological group `G` is smooth if every vector is fixed by some
open subgroup of `G`. -/
def IsSmooth (ρ : Representation k G V) : Prop :=
  ∀ v : V, ∃ U : OpenSubgroup G, ∀ g ∈ U, ρ g v = v

/-- Defining equivalence for `Representation.IsSmooth`. -/
@[simp, grind =]
theorem isSmooth_iff {ρ : Representation k G V} :
    ρ.IsSmooth ↔ ∀ v : V, ∃ U : OpenSubgroup G, ∀ g ∈ U, ρ g v = v := by
  rfl

/-- A representation is smooth if and only if its smooth submodule is the entire space. -/
theorem isSmooth_iff_smoothSubmodule_eq_top (ρ : Representation k G V) :
    ρ.IsSmooth ↔ ρ.smoothSubmodule = ⊤ := by
  rw [isSmooth_iff, Submodule.eq_top_iff']
  simp only [mem_smoothSubmodule_iff]

/-- The trivial representation of any topological group is smooth. -/
theorem isSmooth_trivial : (trivial k G V).IsSmooth :=
  fun _ ↦ ⟨⊤, fun _ _ ↦ rfl⟩

/-- Every representation of a discrete group is smooth. -/
theorem isSmooth_of_discreteTopology [DiscreteTopology G] (ρ : Representation k G V) :
    ρ.IsSmooth :=
  fun v ↦ ⟨⟨⊥, isOpen_discrete _⟩, fun g hg ↦ by
    have hg1 : g = 1 := Subgroup.mem_bot.mp hg
    rw [hg1, map_one, one_apply_eq_self]⟩

/-- Restricting a smooth representation to any subgroup equipped with the subspace topology yields
a smooth representation. -/
theorem IsSmooth.comp_subtype {ρ : Representation k G V} (hρ : ρ.IsSmooth) (H : Subgroup G) :
    IsSmooth (ρ.comp H.subtype) := by
  intro v
  obtain ⟨U, hU⟩ := hρ v
  exact ⟨U.comap H.subtype continuous_subtype_val, fun g hg ↦ hU g.1 hg⟩

/-- Smoothness descends along injective `G`-equivariant linear maps. -/
theorem IsSmooth.of_injective {ρ₁ : Representation k G V} {ρ₂ : Representation k G W}
    (hρ₂ : ρ₂.IsSmooth) (f : IntertwiningMap ρ₁ ρ₂) (hf : Function.Injective f) :
    ρ₁.IsSmooth := by
  intro v
  obtain ⟨U, hU⟩ := hρ₂ (f v)
  refine ⟨U, fun g hg ↦ hf ?_⟩
  rw [IntertwiningMap.isIntertwining _ _ f, hU g hg]

/-- Smoothness descends along surjective `G`-equivariant linear maps. -/
theorem IsSmooth.of_surjective {ρ₂ : Representation k G V} {ρ₃ : Representation k G W}
    (hρ₂ : ρ₂.IsSmooth) (g : IntertwiningMap ρ₂ ρ₃) (hg : Function.Surjective g) :
    ρ₃.IsSmooth := by
  intro w
  obtain ⟨v, rfl⟩ := hg w
  obtain ⟨U, hU⟩ := hρ₂ v
  refine ⟨U, fun u hu ↦ ?_⟩
  rw [← IntertwiningMap.isIntertwining _ _ g, hU u hu]

/-- Smoothness transfers along equivalences of representations. -/
theorem IsSmooth.of_equiv {ρ : Representation k G V} {σ : Representation k G W}
    (hρ : ρ.IsSmooth) (e : ρ.Equiv σ) : σ.IsSmooth :=
  hρ.of_injective e.symm.toIntertwiningMap e.symm.injective

/-- Equivalent representations are simultaneously smooth. -/
theorem Equiv.isSmooth_iff {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : ρ.IsSmooth ↔ σ.IsSmooth :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Every `G`-equivariant linear map sends smooth vectors into smooth vectors. -/
theorem IntertwiningMap.apply_mem_smoothSubmodule {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) {v : V} (hv : v ∈ ρ.smoothSubmodule) :
    f v ∈ σ.smoothSubmodule := by
  obtain ⟨U, hU⟩ := hv
  refine ⟨U, fun g hg ↦ ?_⟩
  rw [← IntertwiningMap.isIntertwining _ _ f, hU g hg]

/-- Monoid-generality invariant submodule, definitionally equal to `Representation.invariants`
when `k` is a commutative ring and `V` is an additive commutative group. -/
private def fixedSubmodule {H : Type*} [Monoid H]
    (σ : Representation k H V) : Submodule k V where
  carrier := Set.ofPred fun v ↦ ∀ g : H, σ g v = v
  zero_mem' g := by simp only [map_zero]
  add_mem' hv hw g := by simp only [hv g, hw g, map_add]
  smul_mem' r v hv g := by simp only [hv g, map_smulₛₗ, RingHom.id_apply]

/-- A representation `ρ` of a topological group `G` over `k` is admissible if `ρ` is smooth and,
for every compact open subgroup `K` of `G`, the `K`-invariant submodule is finitely generated
over `k`. -/
def IsAdmissible (ρ : Representation k G V) : Prop :=
  ρ.IsSmooth ∧ ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
    Module.Finite k (fixedSubmodule (ρ.comp K.toSubgroup.subtype))

/-- An admissible representation is smooth. -/
theorem IsAdmissible.isSmooth {ρ : Representation k G V} (h : ρ.IsAdmissible) : ρ.IsSmooth :=
  h.1

private def fixedSubmoduleLinearEquiv {H : Type*} [Monoid H]
    {ρ : Representation k H V} {σ : Representation k H W} (e : ρ.Equiv σ) :
    fixedSubmodule ρ ≃ₗ[k] fixedSubmodule σ where
  toFun x := ⟨e x.1, fun g ↦
    (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g x.1).symm.trans
      (congrArg e (x.2 g))⟩
  invFun y := ⟨e.symm y.1, fun g ↦
    (IntertwiningMap.isIntertwining σ ρ e.symm.toIntertwiningMap g y.1).symm.trans
      (congrArg e.symm (y.2 g))⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul e r x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Admissibility transfers along equivalences of representations. -/
theorem IsAdmissible.of_equiv {ρ : Representation k G V} {σ : Representation k G W}
    (hρ : ρ.IsAdmissible) (e : ρ.Equiv σ) : σ.IsAdmissible := by
  refine ⟨hρ.1.of_equiv e, fun K hK ↦ ?_⟩
  have : Module.Finite k (fixedSubmodule (ρ.comp K.toSubgroup.subtype)) := hρ.2 K hK
  exact Module.Finite.equiv (fixedSubmoduleLinearEquiv (e.res K.toSubgroup.subtype))

/-- Equivalent representations are simultaneously admissible. -/
theorem Equiv.isAdmissible_iff {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : ρ.IsAdmissible ↔ σ.IsAdmissible :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end SmoothBasic

section SmoothTopologicalGroup

variable {k G V W : Type*} [Semiring k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- A vector `v` in a representation of a topological group `G` is smooth if and only if its point
stabilizer subgroup is open in `G`. -/
theorem mem_smoothSubmodule_iff_isOpen_stabilizer (ρ : Representation k G V) (v : V) :
    v ∈ ρ.smoothSubmodule ↔ IsOpen (ρ.stabilizerSubgroup v : Set G) := by
  refine ⟨?_, fun h ↦ ⟨⟨ρ.stabilizerSubgroup v, h⟩, fun _ hg ↦ hg⟩⟩
  rintro ⟨U, hU⟩
  exact (ρ.stabilizerSubgroup v).isOpen_of_openSubgroup (U := U) fun g hg ↦ hU g hg

/-- A representation of a topological group `G` is smooth if and only if every vector has an open
point stabilizer subgroup. -/
theorem isSmooth_iff_forall_isOpen_stabilizer (ρ : Representation k G V) :
    ρ.IsSmooth ↔ ∀ v : V, IsOpen (ρ.stabilizerSubgroup v : Set G) := by
  simp only [isSmooth_iff, ← mem_smoothSubmodule_iff, mem_smoothSubmodule_iff_isOpen_stabilizer]

/-- The smooth submodule of a representation of a topological group is invariant under the group
action. -/
theorem apply_mem_smoothSubmodule (ρ : Representation k G V) (g : G) {v : V}
    (hv : v ∈ ρ.smoothSubmodule) : ρ g v ∈ ρ.smoothSubmodule := by
  obtain ⟨U, hU⟩ := hv
  refine ⟨U.comap (MulAut.conj g⁻¹) (IsTopologicalGroup.continuous_conj g⁻¹), fun x hx ↦ ?_⟩
  have hconj : g⁻¹ * x * g ∈ U := by
    change (MulAut.conj g⁻¹ : G →* G) x ∈ U at hx
    simpa [MulAut.conj_apply] using hx
  calc
    ρ x (ρ g v) = ρ (x * g) v := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ (g * (g⁻¹ * x * g)) v := by group
    _ = ρ g (ρ (g⁻¹ * x * g) v) := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ g v := by rw [hU _ hconj]

/-- The restricted representation of `G` on the smooth submodule `ρ.smoothSubmodule`. -/
@[expose] def smoothRep (ρ : Representation k G V) : Representation k G ρ.smoothSubmodule :=
  ρ.subrepresentation ρ.smoothSubmodule fun g _ hv ↦ ρ.apply_mem_smoothSubmodule g hv

/-- Definitional unfolding of `Representation.smoothRep`. -/
theorem smoothRep_def (ρ : Representation k G V) :
    ρ.smoothRep =
      ρ.subrepresentation ρ.smoothSubmodule (fun g _ hv ↦ ρ.apply_mem_smoothSubmodule g hv) :=
  rfl

/-- Coercion of the restricted smooth action `(ρ.smoothRep g v : V)` to `V`. -/
@[simp, grind =]
theorem coe_smoothRep_apply (ρ : Representation k G V) (g : G) (v : ρ.smoothSubmodule) :
    (ρ.smoothRep g v : V) = ρ g v :=
  rfl

/-- The restricted representation on the smooth submodule is always smooth. -/
theorem isSmooth_smoothRep (ρ : Representation k G V) : ρ.smoothRep.IsSmooth := by
  intro v
  obtain ⟨U, hU⟩ := v.2
  exact ⟨U, fun g hg ↦ Subtype.ext (hU g hg)⟩

/-- Restriction of an intertwining map to the smooth subrepresentations. -/
@[expose] def IntertwiningMap.mapSmooth {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) : IntertwiningMap ρ.smoothRep σ.smoothRep where
  toLinearMap := f.toLinearMap.restrict fun _ hv ↦ f.apply_mem_smoothSubmodule hv
  isIntertwining' g := by
    ext v
    exact IntertwiningMap.isIntertwining _ _ f g v.1

/-- Definitional unfolding of the underlying linear map of `IntertwiningMap.mapSmooth`. -/
theorem IntertwiningMap.mapSmooth_def {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) :
    f.mapSmooth.toLinearMap =
      f.toLinearMap.restrict (fun _ hv ↦ f.apply_mem_smoothSubmodule hv) :=
  rfl

/-- Coercion of `IntertwiningMap.mapSmooth` applied to a smooth vector `v`. -/
@[simp, grind =]
theorem IntertwiningMap.coe_mapSmooth_apply {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) (v : ρ.smoothSubmodule) :
    (f.mapSmooth v : W) = f v :=
  rfl

/-- `IntertwiningMap.mapSmooth` preserves the identity intertwining map. -/
@[simp]
theorem IntertwiningMap.mapSmooth_id {ρ : Representation k G V} :
    (IntertwiningMap.id ρ).mapSmooth = IntertwiningMap.id ρ.smoothRep := by
  ext v
  rfl

/-- `IntertwiningMap.mapSmooth` preserves composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.mapSmooth_comp {U : Type*} [AddCommMonoid U] [Module k U]
    {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}
    (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ) :
    (g.comp f).mapSmooth = g.mapSmooth.comp f.mapSmooth := by
  ext v
  rfl

end SmoothTopologicalGroup

/-! ### Invariant restriction maps and admissibility -/

section InvariantsAndAdmissible

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The `k`-linear map induced on `G`-invariants by an intertwining map. -/
@[expose] noncomputable def IntertwiningMap.invariantsMap {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) :
    ρ.invariants →ₗ[k] σ.invariants :=
  f.toLinearMap.restrict fun v hv ↦
    (mem_invariants σ (f v)).mpr fun g ↦
      (IntertwiningMap.isIntertwining _ _ f g v).symm.trans
        (congrArg f ((mem_invariants ρ v).mp hv g))

/-- Definitional unfolding of `IntertwiningMap.invariantsMap`. -/
theorem IntertwiningMap.invariantsMap_def {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) :
    f.invariantsMap =
      f.toLinearMap.restrict fun v hv ↦
        (mem_invariants σ (f v)).mpr fun g ↦
          (IntertwiningMap.isIntertwining _ _ f g v).symm.trans
            (congrArg f ((mem_invariants ρ v).mp hv g)) :=
  rfl

/-- Coercion of `IntertwiningMap.invariantsMap` applied to an invariant vector `v`. -/
@[simp, grind =]
theorem IntertwiningMap.coe_invariantsMap_apply {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) (v : ρ.invariants) :
    (f.invariantsMap v : W) = f v :=
  rfl

/-- `IntertwiningMap.invariantsMap` preserves the identity intertwining map. -/
@[simp]
theorem IntertwiningMap.invariantsMap_id {ρ : Representation k G V} :
    (IntertwiningMap.id ρ).invariantsMap = LinearMap.id := by
  ext v
  rfl

/-- `IntertwiningMap.invariantsMap` preserves composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.invariantsMap_comp {U : Type*} [AddCommGroup U] [Module k U]
    {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}
    (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ) :
    (g.comp f).invariantsMap = g.invariantsMap.comp f.invariantsMap := by
  ext v
  rfl

section Topological

variable [TopologicalSpace G]

/-- Characterization of `Representation.IsAdmissible` in terms of `Representation.invariants`. -/
@[simp, grind =]
theorem isAdmissible_iff {ρ : Representation k G V} :
    ρ.IsAdmissible ↔
      ρ.IsSmooth ∧ ∀ K : OpenSubgroup G, IsCompact (K : Set G) →
        Module.Finite k (invariants (ρ.comp K.toSubgroup.subtype)) := by
  rfl

/-- In an admissible representation, the invariants of every compact open subgroup form a finitely
generated module. -/
theorem IsAdmissible.finite_invariants {ρ : Representation k G V} (h : ρ.IsAdmissible)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Module.Finite k (invariants (ρ.comp K.toSubgroup.subtype)) :=
  h.2 K hK

end Topological

end InvariantsAndAdmissible

/-! ### Compact open subgroup bases in locally compact nonarchimedean groups -/

section NonarchimedeanBase

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [LocallyCompactSpace G] [AddCommGroup V] [Module k V]

/-- Every neighborhood of `1` in a locally compact nonarchimedean topological group contains a
compact open subgroup. -/
theorem exists_compact_openSubgroup_subset {Ω : Set G} (hΩ : Ω ∈ 𝓝 (1 : G)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ Ω := by
  obtain ⟨C, hCnhds, hCsub, hCcomp⟩ := local_compact_nhds hΩ
  obtain ⟨K, hKC⟩ := NonarchimedeanGroup.is_nonarchimedean C hCnhds
  exact ⟨K, hCcomp.of_isClosed_subset K.isClosed hKC, hKC.trans hCsub⟩

/-- On a locally compact nonarchimedean group, a vector is smooth if and only if it is fixed by
some compact open subgroup. -/
theorem mem_smoothSubmodule_iff_exists_compact_openSubgroup (ρ : Representation k G V) (v : V) :
    v ∈ ρ.smoothSubmodule ↔
      ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
        v ∈ invariants (ρ.comp K.toSubgroup.subtype) := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hopen : IsOpen (ρ.stabilizerSubgroup v : Set G) :=
      (ρ.mem_smoothSubmodule_iff_isOpen_stabilizer v).mp hv
    obtain ⟨K, hKcomp, hKsub⟩ :=
      exists_compact_openSubgroup_subset (hopen.mem_nhds (ρ.stabilizerSubgroup v).one_mem)
    exact ⟨K, hKcomp, fun g ↦ hKsub g.2⟩
  · rintro ⟨K, _, hvK⟩
    exact ⟨K, fun g hg ↦ hvK ⟨g, hg⟩⟩

/-- On a locally compact nonarchimedean group, the supremum of `K`-invariant submodules over all
compact open subgroups `K` equals the smooth submodule. -/
theorem iSup_invariants_compact_openSubgroup_eq_smoothSubmodule (ρ : Representation k G V) :
    (⨆ K : {K : OpenSubgroup G // IsCompact (K : Set G)},
      invariants (ρ.comp K.1.toSubgroup.subtype)) = ρ.smoothSubmodule := by
  refine le_antisymm (iSup_le fun K v hv ↦ ⟨K.1, fun g hg ↦ hv ⟨g, hg⟩⟩) fun v hv ↦ ?_
  obtain ⟨K, hKcomp, hvK⟩ := (mem_smoothSubmodule_iff_exists_compact_openSubgroup ρ v).mp hv
  exact Submodule.mem_iSup_of_mem ⟨K, hKcomp⟩ hvK

/-- On a locally compact nonarchimedean group, the set-theoretic union of `K`-invariant subspaces
over all compact open subgroups `K` equals the smooth submodule. -/
theorem iUnion_invariants_compact_openSubgroup_eq_smoothSubmodule (ρ : Representation k G V) :
    (⋃ (K : OpenSubgroup G) (_ : IsCompact (K : Set G)),
      (invariants (ρ.comp K.toSubgroup.subtype) : Set V)) =
      (ρ.smoothSubmodule : Set V) := by
  ext v
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_smoothSubmodule_iff_exists_compact_openSubgroup,
    exists_prop]

end NonarchimedeanBase

/-! ### Open normal cores in compact open subgroups -/

section CompactOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every open subgroup of a compact open subgroup has finite index. -/
theorem finiteIndex_of_isOpen_subgroup {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (H : Subgroup K.toSubgroup) (hH : IsOpen (H : Set K.toSubgroup)) :
    H.FiniteIndex := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
  have : Finite (K.toSubgroup ⧸ H) := H.quotient_finite_of_isOpen hH
  exact H.finiteIndex_of_finite_quotient

/-- The normal core of an open subgroup of a compact open subgroup is open. -/
theorem isOpen_normalCore_of_isOpen_subgroup {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (H : Subgroup K.toSubgroup) (hH : IsOpen (H : Set K.toSubgroup)) :
    IsOpen (H.normalCore : Set K.toSubgroup) := by
  have : H.FiniteIndex := finiteIndex_of_isOpen_subgroup hK H hH
  exact H.normalCore.isOpen_of_isClosed_of_finiteIndex
    (H.normalCore_isClosed (H.isClosed_of_isOpen hH))

/-- The normal core of an open subgroup of a compact open subgroup has finite index. -/
theorem finiteIndex_normalCore_of_isOpen_subgroup {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (H : Subgroup K.toSubgroup)
    (hH : IsOpen (H : Set K.toSubgroup)) :
    H.normalCore.FiniteIndex := by
  have : H.FiniteIndex := finiteIndex_of_isOpen_subgroup hK H hH
  infer_instance

end CompactOpenSubgroup

end Representation
