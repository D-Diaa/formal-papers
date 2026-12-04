module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Group.Graph
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Cut-and-Project Schemes, Regular Windows, and Generic/Singular Model Sets

General topological abelian group theory of cut-and-project schemes, projected lattices, the star
map, model windows, regular windows, window uniqueness, the sharp generic/singular dichotomy for
regular model sets, discrete-physical-space schemes, and concrete irrational-rotation witnesses on
`UnitAddCircle`.

## Main declarations

- `PaperLib.Delone.IsModelWindow`, `PaperLib.Delone.IsRegularWindow`,
  `PaperLib.Delone.interior_eq_of_subset_closure_of_regularOpen`,
  `PaperLib.Delone.frontier_eq_of_subset_closure_of_regularOpen`,
  `PaperLib.Delone.isRegularWindow_of_subset_closure_of_regularOpen`
- `PaperLib.Delone.CutAndProjectScheme`, `PaperLib.Delone.CutAndProjectScheme.projectedLattice`,
  `PaperLib.Delone.CutAndProjectScheme.existsUnique_mem_lattice_of_mem_projectedLattice`,
  `PaperLib.Delone.CutAndProjectScheme.starMap`,
  `PaperLib.Delone.CutAndProjectScheme.dense_range_starMap`,
  `PaperLib.Delone.CutAndProjectScheme.modelSet`,
  `PaperLib.Delone.CutAndProjectScheme.vadd_modelSet`
- `PaperLib.Delone.CutAndProjectScheme.IsModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.IsRegularModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.IsGenericModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.IsSingularModelSet`
- `PaperLib.Delone.CutAndProjectScheme.closure_eq_of_modelSet_eq`,
  `PaperLib.Delone.CutAndProjectScheme.interior_eq_of_isRegularWindow_of_modelSet_eq`,
  `PaperLib.Delone.CutAndProjectScheme.frontier_eq_of_isRegularWindow_of_modelSet_eq`,
  `PaperLib.Delone.CutAndProjectScheme.not_isGenericModelSet_and_isSingularModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.isRegularModelSet_iff_isGeneric_or_isSingular`,
  `PaperLib.Delone.CutAndProjectScheme.isGenericModelSet_iff_isRegular_and_not_isSingular`
- `PaperLib.Delone.CutAndProjectScheme.ofDiscreteHom`,
  `PaperLib.Delone.CutAndProjectScheme.compactSpace_internal_of_discrete_of_projectedLattice_eq_top`
- `PaperLib.Delone.sqrtTwoRotHom`, `PaperLib.Delone.sqrtTwoCircleScheme`,
  `PaperLib.Delone.unitCircleOpenArc`, `PaperLib.Delone.isRegularWindow_unitCircleOpenArc`,
  `PaperLib.Delone.exists_nontrivial_isGenericModelSet`,
  `PaperLib.Delone.exists_nontrivial_isSingularModelSet`

- `\label{def:cps-windows}`: `PaperLib.Delone.IsModelWindow`, `PaperLib.Delone.IsRegularWindow`.
- `\label{prop:cps-regular-window}`: `PaperLib.Delone.closure_eq_of_subset_closure`,
  `PaperLib.Delone.interior_eq_of_subset_closure_of_regularOpen`,
  `PaperLib.Delone.frontier_eq_of_subset_closure_of_regularOpen`,
  `PaperLib.Delone.isRegularWindow_of_subset_closure_of_regularOpen`,
  `PaperLib.Delone.isRegularWindow_of_regularOpen`,
  `PaperLib.Delone.isRegularWindow_closure_of_regularOpen`.
- `\label{def:cps-scheme}`: `PaperLib.Delone.CutAndProjectScheme`,
  `PaperLib.Delone.CutAndProjectScheme.projectedLattice`,
  `PaperLib.Delone.CutAndProjectScheme.starMap`, `PaperLib.Delone.CutAndProjectScheme.modelSet`.
- `\label{prop:cps-star-model-set}`:
  `PaperLib.Delone.CutAndProjectScheme.existsUnique_mem_lattice_of_mem_projectedLattice`,
  `PaperLib.Delone.CutAndProjectScheme.mem_lattice_starMap`,
  `PaperLib.Delone.CutAndProjectScheme.starMap_eq_iff`,
  `PaperLib.Delone.CutAndProjectScheme.range_starMap_eq`,
  `PaperLib.Delone.CutAndProjectScheme.dense_range_starMap`,
  `PaperLib.Delone.CutAndProjectScheme.mem_modelSet_iff_starMap`,
  `PaperLib.Delone.CutAndProjectScheme.coe_mem_modelSet_iff`,
  `PaperLib.Delone.CutAndProjectScheme.modelSet_inter`,
  `PaperLib.Delone.CutAndProjectScheme.vadd_modelSet`.
- `\label{def:cps-model-set-classes}`: `PaperLib.Delone.CutAndProjectScheme.IsModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.IsRegularModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.IsGenericModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.IsSingularModelSet`.
- `\label{thm:cps-window-uniqueness}`:
  `PaperLib.Delone.CutAndProjectScheme.closure_eq_of_modelSet_eq`,
  `PaperLib.Delone.CutAndProjectScheme.interior_eq_of_isRegularWindow_of_modelSet_eq`,
  `PaperLib.Delone.CutAndProjectScheme.frontier_eq_of_isRegularWindow_of_modelSet_eq`.
- `\label{thm:cps-dichotomy}`:
  `PaperLib.Delone.CutAndProjectScheme.not_isGenericModelSet_and_isSingularModelSet`,
  `PaperLib.Delone.CutAndProjectScheme.isRegularModelSet_iff_isGeneric_or_isSingular`,
  `PaperLib.Delone.CutAndProjectScheme.isGenericModelSet_iff_isRegular_and_not_isSingular`,
  `PaperLib.Delone.CutAndProjectScheme.isSingularModelSet_iff_isRegular_and_not_isGeneric`.
- `\label{thm:cps-discrete-physical}`:
  `PaperLib.Delone.CutAndProjectScheme.ofDiscreteHom`,
  `PaperLib.Delone.CutAndProjectScheme.compactSpace_internal_of_discrete_of_projectedLattice_eq_top`
- `\label{prop:cps-circle-witnesses}`: `PaperLib.Delone.sqrtTwoRotHom`,
  `PaperLib.Delone.sqrtTwoCircleScheme`, `PaperLib.Delone.unitCircleOpenArc`,
  `PaperLib.Delone.isRegularWindow_unitCircleOpenArc`,
  `PaperLib.Delone.isGenericModelSet_sqrtTwo_quarter_threeQuarters`,
  `PaperLib.Delone.isSingularModelSet_sqrtTwo_zero_half`,
  `PaperLib.Delone.exists_nontrivial_isGenericModelSet`,
  `PaperLib.Delone.exists_nontrivial_isSingularModelSet`.

## References

- R. V. Moody, *Meyer sets and their duals*, in *The Mathematics of Long-Range Aperiodic Order*
  (NATO ASI Series C, Vol. 489, Kluwer, 1997, pp. 403--441), DOI: 10.1007/978-94-015-8784-6_16.
- M. Schlottmann, *Generalized model sets and dynamical systems*, in *Directions in Mathematical
  Quasicrystals* (CRM Monograph Series, Vol. 13, AMS, 2000, pp. 143--159),
  DOI: 10.1090/crmm/013/05.
- M. Baake and U. Grimm, *Aperiodic Order, Vol. 1: A Mathematical Invitation* (Cambridge
  University Press, 2013, §7.2), DOI: 10.1017/CBO9781139025256.
-/

public section

universe u v

namespace PaperLib.Delone

open scoped Pointwise

/-! ### Model windows and regular windows -/

section Windows

variable {H : Type*} [TopologicalSpace H]

/-- A subset `W` of a topological space `H` is a *model window* if its closure is compact and its
interior is nonempty. -/
def IsModelWindow (W : Set H) : Prop :=
  IsCompact (closure W) ∧ (interior W).Nonempty

theorem isModelWindow_def (W : Set H) :
    IsModelWindow W = (IsCompact (closure W) ∧ (interior W).Nonempty) := by
  rfl

@[simp, grind =]
theorem isModelWindow_iff {W : Set H} :
    IsModelWindow W ↔ IsCompact (closure W) ∧ (interior W).Nonempty :=
  Iff.rfl

/-- The closure of a model window is compact. -/
theorem IsModelWindow.isCompact_closure {W : Set H} (hW : IsModelWindow W) :
    IsCompact (closure W) :=
  hW.1

/-- The interior of a model window is nonempty. -/
theorem IsModelWindow.interior_nonempty {W : Set H} (hW : IsModelWindow W) :
    (interior W).Nonempty :=
  hW.2

/-- Every model window is nonempty. -/
theorem IsModelWindow.nonempty {W : Set H} (hW : IsModelWindow W) : W.Nonempty :=
  hW.2.mono interior_subset

/-- The empty set is never a model window. -/
theorem not_isModelWindow_empty : ¬ IsModelWindow (∅ : Set H) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- If `U ⊆ W ⊆ closure U`, then `W` and `U` have the same closure. -/
theorem closure_eq_of_subset_closure {U W : Set H} (hUW : U ⊆ W) (hWU : W ⊆ closure U) :
    closure W = closure U :=
  subset_antisymm ((closure_mono hWU).trans (by rw [closure_closure])) (closure_mono hUW)

/-- If `U` is regular open (`interior (closure U) = U`) and `U ⊆ W ⊆ closure U`, then
`interior W = U`. -/
theorem interior_eq_of_subset_closure_of_regularOpen {U W : Set H}
    (hU_reg : interior (closure U) = U) (hUW : U ⊆ W) (hWU : W ⊆ closure U) :
    interior W = U := by
  have hU_open : IsOpen U := hU_reg ▸ isOpen_interior
  exact subset_antisymm ((interior_mono hWU).trans hU_reg.le) (interior_maximal hUW hU_open)

/-- If `U` is regular open (`interior (closure U) = U`) and `U ⊆ W ⊆ closure U`, then
`frontier W = frontier U`. -/
theorem frontier_eq_of_subset_closure_of_regularOpen {U W : Set H}
    (hU_reg : interior (closure U) = U) (hUW : U ⊆ W) (hWU : W ⊆ closure U) :
    frontier W = frontier U := by
  have hU_open : IsOpen U := hU_reg ▸ isOpen_interior
  rw [frontier, frontier, closure_eq_of_subset_closure hUW hWU,
    interior_eq_of_subset_closure_of_regularOpen hU_reg hUW hWU, hU_open.interior_eq]

end Windows

section RegularWindows

variable {H : Type*} [TopologicalSpace H] [MeasurableSpace H]

/-- A subset `W` of a topological measurable space `H` equipped with a measure `μ` is a *regular
window* if `W` is a model window, `closure (interior W) = closure W`,
`interior (closure W) = interior W`, and `μ (frontier W) = 0`. -/
def IsRegularWindow (μ : MeasureTheory.Measure H) (W : Set H) : Prop :=
  IsModelWindow W ∧ closure (interior W) = closure W ∧
    interior (closure W) = interior W ∧ μ (frontier W) = 0

theorem isRegularWindow_def (μ : MeasureTheory.Measure H) (W : Set H) :
    IsRegularWindow μ W =
      (IsModelWindow W ∧ closure (interior W) = closure W ∧
        interior (closure W) = interior W ∧ μ (frontier W) = 0) := by
  rfl

@[grind =]
theorem isRegularWindow_iff {μ : MeasureTheory.Measure H} {W : Set H} :
    IsRegularWindow μ W ↔
      IsModelWindow W ∧ closure (interior W) = closure W ∧
        interior (closure W) = interior W ∧ μ (frontier W) = 0 :=
  Iff.rfl

/-- Every regular window is a model window. -/
theorem IsRegularWindow.isModelWindow {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) : IsModelWindow W :=
  hW.1

/-- The closure of a regular window is compact. -/
theorem IsRegularWindow.isCompact_closure {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) : IsCompact (closure W) :=
  hW.1.1

/-- The interior of a regular window is nonempty. -/
theorem IsRegularWindow.interior_nonempty {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) : (interior W).Nonempty :=
  hW.1.2

/-- A regular window is the topological support of its interior: `closure (interior W) = closure W`.
-/
theorem IsRegularWindow.closure_interior_eq {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) : closure (interior W) = closure W :=
  hW.2.1

/-- The interior of a regular window is regular open: `interior (closure W) = interior W`. -/
theorem IsRegularWindow.interior_closure_eq {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) : interior (closure W) = interior W :=
  hW.2.2.1

/-- The boundary of a regular window has `μ`-measure zero. -/
theorem IsRegularWindow.measure_frontier_eq_zero {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) : μ (frontier W) = 0 :=
  hW.2.2.2

/-- The empty set is never a regular window. -/
theorem not_isRegularWindow_empty (μ : MeasureTheory.Measure H) :
    ¬ IsRegularWindow μ (∅ : Set H) :=
  fun h ↦ not_isModelWindow_empty h.isModelWindow

/-- Any set `W` sandwiched between a nonempty regular open set `U` (`interior (closure U) = U`) and
its compact closure `closure U` with `μ (frontier U) = 0` is a `μ`-regular window. -/
theorem isRegularWindow_of_subset_closure_of_regularOpen {μ : MeasureTheory.Measure H}
    {U W : Set H} (hU_reg : interior (closure U) = U) (hU_ne : U.Nonempty)
    (hU_cpt : IsCompact (closure U)) (hU_fr : μ (frontier U) = 0)
    (hUW : U ⊆ W) (hWU : W ⊆ closure U) :
    IsRegularWindow μ W := by
  have hcl : closure W = closure U := closure_eq_of_subset_closure hUW hWU
  have hint : interior W = U := interior_eq_of_subset_closure_of_regularOpen hU_reg hUW hWU
  have hfr : frontier W = frontier U :=
    frontier_eq_of_subset_closure_of_regularOpen hU_reg hUW hWU
  refine ⟨⟨hcl ▸ hU_cpt, hint ▸ hU_ne⟩, ?_, ?_, hfr ▸ hU_fr⟩
  · rw [hint, hcl]
  · rw [hcl, hU_reg, hint]

/-- Every nonempty regular open set `U` with compact closure and `μ`-null frontier is a `μ`-regular
window. -/
theorem isRegularWindow_of_regularOpen {μ : MeasureTheory.Measure H} {U : Set H}
    (hU_reg : interior (closure U) = U) (hU_ne : U.Nonempty)
    (hU_cpt : IsCompact (closure U)) (hU_fr : μ (frontier U) = 0) :
    IsRegularWindow μ U :=
  isRegularWindow_of_subset_closure_of_regularOpen hU_reg hU_ne hU_cpt hU_fr
    Set.Subset.rfl subset_closure

/-- The closure of any nonempty regular open set `U` with compact closure and `μ`-null frontier is a
`μ`-regular window. -/
theorem isRegularWindow_closure_of_regularOpen {μ : MeasureTheory.Measure H} {U : Set H}
    (hU_reg : interior (closure U) = U) (hU_ne : U.Nonempty)
    (hU_cpt : IsCompact (closure U)) (hU_fr : μ (frontier U) = 0) :
    IsRegularWindow μ (closure U) :=
  isRegularWindow_of_subset_closure_of_regularOpen hU_reg hU_ne hU_cpt hU_fr
    subset_closure Set.Subset.rfl

end RegularWindows

/-! ### Cut-and-project schemes, projected lattice, star map, and model sets -/

/-- A *cut-and-project scheme* `(G, H, L)` consists of topological abelian groups `G` (physical
space) and `H` (internal space) together with a discrete, cocompact subgroup `L ≤ G × H` such that
the first projection `G × H → G` is injective on `L` and the second projection `G × H → H` maps `L`
onto a dense subset of `H`. -/
@[ext]
structure CutAndProjectScheme (G : Type u) (H : Type v)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] where
  /-- The underlying discrete cocompact lattice subgroup in `G × H`. -/
  lattice : AddSubgroup (G × H)
  /-- The subspace topology on `lattice` is discrete. -/
  discrete_lattice : DiscreteTopology lattice
  /-- The quotient `(G × H) ⧸ lattice` is compact. -/
  cocompact_lattice : CompactSpace ((G × H) ⧸ lattice)
  /-- The first projection `G × H → G` is injective on `lattice`. -/
  injOn_fst : Set.InjOn Prod.fst (lattice : Set (G × H))
  /-- The image of `lattice` under the second projection `G × H → H` is dense in `H`. -/
  dense_image_snd : Dense (Prod.snd '' (lattice : Set (G × H)))

section Basic

variable {G : Type u} {H : Type v}
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]

/-- Subspace discrete-topology instance on the lattice of a cut-and-project scheme. -/
instance instDiscreteTopologyLattice (S : CutAndProjectScheme G H) :
    DiscreteTopology S.lattice :=
  S.discrete_lattice

/-- Compactness instance on the torus quotient `(G × H) ⧸ S.lattice` of a cut-and-project scheme.
-/
instance instCompactSpaceQuotientLattice (S : CutAndProjectScheme G H) :
    CompactSpace ((G × H) ⧸ S.lattice) :=
  S.cocompact_lattice

/-- The *projected lattice* `L₁ ≤ G` of a cut-and-project scheme `S`, defined as the image of
`S.lattice` under the first projection `G × H →+ G`. -/
def CutAndProjectScheme.projectedLattice (S : CutAndProjectScheme G H) : AddSubgroup G :=
  S.lattice.map (AddMonoidHom.fst G H)

theorem CutAndProjectScheme.projectedLattice_def (S : CutAndProjectScheme G H) :
    S.projectedLattice = S.lattice.map (AddMonoidHom.fst G H) := by
  rfl

@[grind =]
theorem CutAndProjectScheme.mem_projectedLattice_iff {S : CutAndProjectScheme G H} {x : G} :
    x ∈ S.projectedLattice ↔ ∃ y : H, (x, y) ∈ S.lattice := by
  simp [CutAndProjectScheme.projectedLattice, Prod.exists]

/-- If `(x, y)` lies in `S.lattice`, then `x` lies in `S.projectedLattice`. -/
theorem CutAndProjectScheme.mem_projectedLattice_of_mem_lattice {S : CutAndProjectScheme G H}
    {x : G} {y : H} (h : (x, y) ∈ S.lattice) : x ∈ S.projectedLattice :=
  S.mem_projectedLattice_iff.mpr ⟨y, h⟩

/-- On `S.lattice`, the internal coordinate `y : H` is uniquely determined by `x : G`. -/
theorem CutAndProjectScheme.eq_of_mem_lattice {S : CutAndProjectScheme G H} {x : G} {y₁ y₂ : H}
    (h₁ : (x, y₁) ∈ S.lattice) (h₂ : (x, y₂) ∈ S.lattice) : y₁ = y₂ :=
  (Prod.mk.inj (S.injOn_fst h₁ h₂ rfl)).2

/-- Every `x ∈ S.projectedLattice` lifts to a unique `y : H` with `(x, y) ∈ S.lattice`. -/
theorem CutAndProjectScheme.existsUnique_mem_lattice_of_mem_projectedLattice
    {S : CutAndProjectScheme G H} {x : G} (hx : x ∈ S.projectedLattice) :
    ∃! y : H, (x, y) ∈ S.lattice := by
  obtain ⟨y, hy⟩ := S.mem_projectedLattice_iff.mp hx
  exact ⟨y, hy, fun y' hy' ↦ S.eq_of_mem_lattice hy' hy⟩

private theorem mem_lattice_choose (S : CutAndProjectScheme G H) (x : S.projectedLattice) :
    (x.1, (S.mem_projectedLattice_iff.mp x.2).choose) ∈ S.lattice :=
  (S.mem_projectedLattice_iff.mp x.2).choose_spec

/-- The *star map* `x ↦ x⋆` of a cut-and-project scheme `S`, defined as the group homomorphism
`S.projectedLattice →+ H` sending `⟨x, hx⟩` to the unique `y : H` with `(x, y) ∈ S.lattice`. -/
noncomputable def CutAndProjectScheme.starMap (S : CutAndProjectScheme G H) :
    S.projectedLattice →+ H where
  toFun x := (S.mem_projectedLattice_iff.mp x.2).choose
  map_zero' := S.eq_of_mem_lattice (mem_lattice_choose S 0) S.lattice.zero_mem
  map_add' x₁ x₂ :=
    S.eq_of_mem_lattice (mem_lattice_choose S (x₁ + x₂))
      (S.lattice.add_mem (mem_lattice_choose S x₁) (mem_lattice_choose S x₂))

@[simp]
theorem CutAndProjectScheme.mem_lattice_starMap (S : CutAndProjectScheme G H)
    (x : S.projectedLattice) : (x.1, S.starMap x) ∈ S.lattice :=
  mem_lattice_choose S x

/-- Characterization of `S.starMap x`: `S.starMap x = y` if and only if `(x.1, y) ∈ S.lattice`. -/
theorem CutAndProjectScheme.starMap_eq_iff {S : CutAndProjectScheme G H}
    {x : S.projectedLattice} {y : H} :
    S.starMap x = y ↔ (x.1, y) ∈ S.lattice :=
  ⟨fun h ↦ h ▸ S.mem_lattice_starMap x, fun hy ↦ S.eq_of_mem_lattice (S.mem_lattice_starMap x) hy⟩

/-- Evaluating `S.starMap` at the projected coordinate of `(x, y) ∈ S.lattice` recovers `y`. -/
theorem CutAndProjectScheme.starMap_mk_of_mem_lattice {S : CutAndProjectScheme G H} {x : G} {y : H}
    (h : (x, y) ∈ S.lattice) :
    S.starMap ⟨x, S.mem_projectedLattice_of_mem_lattice h⟩ = y :=
  S.starMap_eq_iff.mpr h

/-- The range of `S.starMap` equals the internal projection `Prod.snd '' S.lattice`. -/
theorem CutAndProjectScheme.range_starMap_eq (S : CutAndProjectScheme G H) :
    Set.range S.starMap = Prod.snd '' (S.lattice : Set (G × H)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.1, S.starMap x), S.mem_lattice_starMap x, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨⟨x, S.mem_projectedLattice_of_mem_lattice hxy⟩, S.starMap_mk_of_mem_lattice hxy⟩

/-- The image of `S.projectedLattice` under `S.starMap` is dense in the internal space `H`. -/
theorem CutAndProjectScheme.dense_range_starMap (S : CutAndProjectScheme G H) :
    Dense (Set.range S.starMap) := by
  rw [S.range_starMap_eq]
  exact S.dense_image_snd

/-- The cut-and-project *model set* (or *cut-and-project set*) `Λ(W) ⊆ G` associated with a window
`W ⊆ H` in a cut-and-project scheme `S`. -/
def CutAndProjectScheme.modelSet (S : CutAndProjectScheme G H) (W : Set H) : Set G :=
  {x : G | ∃ y ∈ W, (x, y) ∈ S.lattice}

theorem CutAndProjectScheme.modelSet_def (S : CutAndProjectScheme G H) (W : Set H) :
    S.modelSet W = {x : G | ∃ y ∈ W, (x, y) ∈ S.lattice} := by
  rfl

@[grind =]
theorem CutAndProjectScheme.mem_modelSet_iff {S : CutAndProjectScheme G H} {W : Set H} {x : G} :
    x ∈ S.modelSet W ↔ ∃ y ∈ W, (x, y) ∈ S.lattice :=
  Iff.rfl

/-- Every cut-and-project set `S.modelSet W` is contained in `S.projectedLattice`. -/
theorem CutAndProjectScheme.modelSet_subset_projectedLattice (S : CutAndProjectScheme G H)
    (W : Set H) : S.modelSet W ⊆ (S.projectedLattice : Set G) := by
  rintro x ⟨y, -, hxy⟩
  exact S.mem_projectedLattice_of_mem_lattice hxy

/-- Star-map characterization of membership in `S.modelSet W`. -/
theorem CutAndProjectScheme.mem_modelSet_iff_starMap {S : CutAndProjectScheme G H} {W : Set H}
    {x : G} :
    x ∈ S.modelSet W ↔ ∃ hx : x ∈ S.projectedLattice, S.starMap ⟨x, hx⟩ ∈ W := by
  constructor
  · rintro ⟨y, hyW, hxy⟩
    exact ⟨S.mem_projectedLattice_of_mem_lattice hxy,
      (S.starMap_mk_of_mem_lattice hxy).symm ▸ hyW⟩
  · rintro ⟨hx, hxW⟩
    exact ⟨S.starMap ⟨x, hx⟩, hxW, S.mem_lattice_starMap ⟨x, hx⟩⟩

/-- For `x : S.projectedLattice`, `(x : G) ∈ S.modelSet W` holds iff `S.starMap x ∈ W`. -/
@[grind =]
theorem CutAndProjectScheme.coe_mem_modelSet_iff {S : CutAndProjectScheme G H} {W : Set H}
    (x : S.projectedLattice) : (x : G) ∈ S.modelSet W ↔ S.starMap x ∈ W := by
  rw [S.mem_modelSet_iff_starMap]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩

/-- `S.modelSet` is monotone with respect to window inclusion. -/
@[gcongr]
theorem CutAndProjectScheme.modelSet_mono {S : CutAndProjectScheme G H} {W₁ W₂ : Set H}
    (h : W₁ ⊆ W₂) : S.modelSet W₁ ⊆ S.modelSet W₂ :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, h hy, hxy⟩

@[simp]
theorem CutAndProjectScheme.modelSet_empty (S : CutAndProjectScheme G H) : S.modelSet ∅ = ∅ := by
  ext x
  simp [CutAndProjectScheme.mem_modelSet_iff]

@[simp]
theorem CutAndProjectScheme.modelSet_univ (S : CutAndProjectScheme G H) :
    S.modelSet Set.univ = (S.projectedLattice : Set G) := by
  ext x
  simp [CutAndProjectScheme.mem_modelSet_iff, CutAndProjectScheme.mem_projectedLattice_iff]

@[simp]
theorem CutAndProjectScheme.modelSet_union (S : CutAndProjectScheme G H) (W₁ W₂ : Set H) :
    S.modelSet (W₁ ∪ W₂) = S.modelSet W₁ ∪ S.modelSet W₂ := by
  ext x
  simp [CutAndProjectScheme.mem_modelSet_iff, or_and_right, exists_or]

/-- Because `Prod.fst` is injective on `S.lattice`, `S.modelSet` preserves intersections. -/
@[simp]
theorem CutAndProjectScheme.modelSet_inter (S : CutAndProjectScheme G H) (W₁ W₂ : Set H) :
    S.modelSet (W₁ ∩ W₂) = S.modelSet W₁ ∩ S.modelSet W₂ := by
  ext x
  simp only [Set.mem_inter_iff, S.mem_modelSet_iff_starMap]
  exact ⟨fun ⟨hx, h₁, h₂⟩ ↦ ⟨⟨hx, h₁⟩, ⟨hx, h₂⟩⟩, fun ⟨⟨hx, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hx, h₁, h₂⟩⟩

@[simp]
theorem CutAndProjectScheme.modelSet_diff (S : CutAndProjectScheme G H) (W₁ W₂ : Set H) :
    S.modelSet (W₁ \ W₂) = S.modelSet W₁ \ S.modelSet W₂ := by
  ext x
  simp only [Set.mem_sdiff, S.mem_modelSet_iff_starMap, not_exists]
  exact ⟨fun ⟨hx, h₁, h₂⟩ ↦ ⟨⟨hx, h₁⟩, fun _ ↦ h₂⟩,
    fun ⟨⟨hx, h₁⟩, h₂⟩ ↦ ⟨hx, h₁, h₂ hx⟩⟩

/-- Lattice-shift equivariance of model sets: translating `S.modelSet W` by `g ∈ S.projectedLattice`
corresponds to translating the window `W` by `S.starMap g`. -/
theorem CutAndProjectScheme.vadd_modelSet (S : CutAndProjectScheme G H) (g : S.projectedLattice)
    (W : Set H) :
    (g.1 + ·) '' S.modelSet W = S.modelSet (S.starMap g +ᵥ W) := by
  ext x
  constructor
  · rintro ⟨x₀, ⟨y₀, hy₀W, hx₀y₀⟩, rfl⟩
    refine ⟨S.starMap g + y₀, ⟨y₀, hy₀W, rfl⟩, ?_⟩
    exact S.lattice.add_mem (S.mem_lattice_starMap g) hx₀y₀
  · rintro ⟨y, ⟨y₀, hy₀W, rfl⟩, hxy⟩
    refine ⟨x - g.1, ⟨y₀, hy₀W, ?_⟩, add_sub_cancel g.1 x⟩
    have hsub := S.lattice.sub_mem hxy (S.mem_lattice_starMap g)
    simpa [Prod.mk_sub_mk, add_sub_cancel_left] using hsub

/-- Any window `W` with nonempty interior produces a nonempty cut-and-project set `S.modelSet W`. -/
theorem CutAndProjectScheme.modelSet_nonempty_of_interior_nonempty (S : CutAndProjectScheme G H)
    {W : Set H} (hW : (interior W).Nonempty) : (S.modelSet W).Nonempty := by
  obtain ⟨_, hxW, x, rfl⟩ := S.dense_range_starMap.inter_open_nonempty (interior W)
    isOpen_interior hW
  exact ⟨x.1, (S.coe_mem_modelSet_iff x).mpr (interior_subset hxW)⟩

/-! ### Model sets, regular model sets, generic and singular model sets -/

/-- A subset `Λ ⊆ G` is a *model set* for `S` if `Λ = S.modelSet W` for some model window `W ⊆ H`.
-/
def CutAndProjectScheme.IsModelSet (S : CutAndProjectScheme G H) (Λ : Set G) : Prop :=
  ∃ W : Set H, IsModelWindow W ∧ Λ = S.modelSet W

theorem CutAndProjectScheme.isModelSet_def (S : CutAndProjectScheme G H) (Λ : Set G) :
    S.IsModelSet Λ = (∃ W : Set H, IsModelWindow W ∧ Λ = S.modelSet W) := by
  rfl

@[grind =]
theorem CutAndProjectScheme.isModelSet_iff {S : CutAndProjectScheme G H} {Λ : Set G} :
    S.IsModelSet Λ ↔ ∃ W : Set H, IsModelWindow W ∧ Λ = S.modelSet W :=
  Iff.rfl

/-- Every model set is nonempty. -/
theorem CutAndProjectScheme.IsModelSet.nonempty {S : CutAndProjectScheme G H} {Λ : Set G}
    (hΛ : S.IsModelSet Λ) : Λ.Nonempty := by
  obtain ⟨W, hW, rfl⟩ := hΛ
  exact S.modelSet_nonempty_of_interior_nonempty hW.interior_nonempty

/-- The empty set is never a model set. -/
theorem CutAndProjectScheme.not_isModelSet_empty (S : CutAndProjectScheme G H) :
    ¬ S.IsModelSet ∅ :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- A subset `Λ ⊆ G` is a *`μ`-regular model set* for `S` if `Λ = S.modelSet W` for some
`μ`-regular window `W ⊆ H`. -/
def CutAndProjectScheme.IsRegularModelSet [MeasurableSpace H] (S : CutAndProjectScheme G H)
    (μ : MeasureTheory.Measure H) (Λ : Set G) : Prop :=
  ∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W

theorem CutAndProjectScheme.isRegularModelSet_def [MeasurableSpace H] (S : CutAndProjectScheme G H)
    (μ : MeasureTheory.Measure H) (Λ : Set G) :
    S.IsRegularModelSet μ Λ = (∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W) := by
  rfl

@[grind =]
theorem CutAndProjectScheme.isRegularModelSet_iff [MeasurableSpace H]
    {S : CutAndProjectScheme G H} {μ : MeasureTheory.Measure H} {Λ : Set G} :
    S.IsRegularModelSet μ Λ ↔ ∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W :=
  Iff.rfl

/-- Every `μ`-regular model set is a model set. -/
theorem CutAndProjectScheme.IsRegularModelSet.isModelSet [MeasurableSpace H]
    {S : CutAndProjectScheme G H} {μ : MeasureTheory.Measure H} {Λ : Set G}
    (hΛ : S.IsRegularModelSet μ Λ) : S.IsModelSet Λ := by
  obtain ⟨W, hW, rfl⟩ := hΛ
  exact ⟨W, hW.isModelWindow, rfl⟩

/-- A subset `Λ ⊆ G` is a *generic `μ`-regular model set* for `S` if `Λ = S.modelSet W` for some
`μ`-regular window `W ⊆ H` whose frontier is disjoint from `Set.range S.starMap`. -/
def CutAndProjectScheme.IsGenericModelSet [MeasurableSpace H] (S : CutAndProjectScheme G H)
    (μ : MeasureTheory.Measure H) (Λ : Set G) : Prop :=
  ∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W ∧
    Disjoint (Set.range S.starMap) (frontier W)

theorem CutAndProjectScheme.isGenericModelSet_def [MeasurableSpace H] (S : CutAndProjectScheme G H)
    (μ : MeasureTheory.Measure H) (Λ : Set G) :
    S.IsGenericModelSet μ Λ =
      (∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W ∧
        Disjoint (Set.range S.starMap) (frontier W)) := by
  rfl

@[grind =]
theorem CutAndProjectScheme.isGenericModelSet_iff [MeasurableSpace H]
    {S : CutAndProjectScheme G H} {μ : MeasureTheory.Measure H} {Λ : Set G} :
    S.IsGenericModelSet μ Λ ↔
      ∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W ∧
        Disjoint (Set.range S.starMap) (frontier W) :=
  Iff.rfl

/-- Every generic `μ`-regular model set is a `μ`-regular model set. -/
theorem CutAndProjectScheme.IsGenericModelSet.isRegularModelSet [MeasurableSpace H]
    {S : CutAndProjectScheme G H} {μ : MeasureTheory.Measure H} {Λ : Set G}
    (hΛ : S.IsGenericModelSet μ Λ) : S.IsRegularModelSet μ Λ := by
  obtain ⟨W, hW, rfl, -⟩ := hΛ
  exact ⟨W, hW, rfl⟩

/-- A subset `Λ ⊆ G` is a *singular `μ`-regular model set* for `S` if `Λ = S.modelSet W` for some
`μ`-regular window `W ⊆ H` whose frontier meets `Set.range S.starMap`. -/
def CutAndProjectScheme.IsSingularModelSet [MeasurableSpace H] (S : CutAndProjectScheme G H)
    (μ : MeasureTheory.Measure H) (Λ : Set G) : Prop :=
  ∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W ∧
    (Set.range S.starMap ∩ frontier W).Nonempty

theorem CutAndProjectScheme.isSingularModelSet_def [MeasurableSpace H]
    (S : CutAndProjectScheme G H) (μ : MeasureTheory.Measure H) (Λ : Set G) :
    S.IsSingularModelSet μ Λ =
      (∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W ∧
        (Set.range S.starMap ∩ frontier W).Nonempty) := by
  rfl

@[grind =]
theorem CutAndProjectScheme.isSingularModelSet_iff [MeasurableSpace H]
    {S : CutAndProjectScheme G H} {μ : MeasureTheory.Measure H} {Λ : Set G} :
    S.IsSingularModelSet μ Λ ↔
      ∃ W : Set H, IsRegularWindow μ W ∧ Λ = S.modelSet W ∧
        (Set.range S.starMap ∩ frontier W).Nonempty :=
  Iff.rfl

/-- Every singular `μ`-regular model set is a `μ`-regular model set. -/
theorem CutAndProjectScheme.IsSingularModelSet.isRegularModelSet [MeasurableSpace H]
    {S : CutAndProjectScheme G H} {μ : MeasureTheory.Measure H} {Λ : Set G}
    (hΛ : S.IsSingularModelSet μ Λ) : S.IsRegularModelSet μ Λ := by
  obtain ⟨W, hW, rfl, -⟩ := hΛ
  exact ⟨W, hW, rfl⟩

/-! ### Window uniqueness and generic/singular dichotomy -/

/-- If `closure (interior W₁) = closure W₁` and `S.modelSet W₁ ⊆ S.modelSet W₂`, then density of
`Set.range S.starMap` forces `closure W₁ ⊆ closure W₂`. -/
theorem CutAndProjectScheme.closure_subset_of_modelSet_subset (S : CutAndProjectScheme G H)
    {W₁ W₂ : Set H} (hW₁ : closure (interior W₁) = closure W₁)
    (h_sub : S.modelSet W₁ ⊆ S.modelSet W₂) :
    closure W₁ ⊆ closure W₂ := by
  have hint_sub : interior W₁ ⊆ closure (Set.range S.starMap ∩ interior W₁) := by
    calc
      interior W₁ = Set.univ ∩ interior W₁ := (Set.univ_inter _).symm
      _ = closure (Set.range S.starMap) ∩ interior W₁ := by rw [S.dense_range_starMap.closure_eq]
      _ ⊆ closure (Set.range S.starMap ∩ interior W₁) := isOpen_interior.closure_inter
  have h_inter_sub : Set.range S.starMap ∩ interior W₁ ⊆ W₂ := by
    rintro _ ⟨⟨x, rfl⟩, hxW₁⟩
    have hx_mem : (x : G) ∈ S.modelSet W₁ :=
      (S.coe_mem_modelSet_iff x).mpr (interior_subset hxW₁)
    exact (S.coe_mem_modelSet_iff x).mp (h_sub hx_mem)
  calc
    closure W₁ = closure (interior W₁) := hW₁.symm
    _ ⊆ closure (closure (Set.range S.starMap ∩ interior W₁)) := closure_mono hint_sub
    _ = closure (Set.range S.starMap ∩ interior W₁) := closure_closure
    _ ⊆ closure W₂ := closure_mono h_inter_sub

/-- Window closure uniqueness: two topologically regular-support windows `W₁, W₂ ⊆ H` generating
the same cut-and-project set `S.modelSet W₁ = S.modelSet W₂` have equal closures. -/
theorem CutAndProjectScheme.closure_eq_of_modelSet_eq (S : CutAndProjectScheme G H)
    {W₁ W₂ : Set H} (hW₁ : closure (interior W₁) = closure W₁)
    (hW₂ : closure (interior W₂) = closure W₂)
    (h_eq : S.modelSet W₁ = S.modelSet W₂) :
    closure W₁ = closure W₂ :=
  subset_antisymm (S.closure_subset_of_modelSet_subset hW₁ h_eq.le)
    (S.closure_subset_of_modelSet_subset hW₂ h_eq.ge)

/-- Window interior uniqueness for regular windows: if `W₁` and `W₂` are `μ`-regular windows with
`S.modelSet W₁ = S.modelSet W₂`, then `interior W₁ = interior W₂`. -/
theorem CutAndProjectScheme.interior_eq_of_isRegularWindow_of_modelSet_eq [MeasurableSpace H]
    (S : CutAndProjectScheme G H) {μ : MeasureTheory.Measure H} {W₁ W₂ : Set H}
    (hW₁ : IsRegularWindow μ W₁) (hW₂ : IsRegularWindow μ W₂)
    (h_eq : S.modelSet W₁ = S.modelSet W₂) :
    interior W₁ = interior W₂ := by
  rw [← hW₁.interior_closure_eq, ← hW₂.interior_closure_eq,
    S.closure_eq_of_modelSet_eq hW₁.closure_interior_eq hW₂.closure_interior_eq h_eq]

/-- Window frontier uniqueness for regular windows: if `W₁` and `W₂` are `μ`-regular windows with
`S.modelSet W₁ = S.modelSet W₂`, then `frontier W₁ = frontier W₂`. -/
theorem CutAndProjectScheme.frontier_eq_of_isRegularWindow_of_modelSet_eq [MeasurableSpace H]
    (S : CutAndProjectScheme G H) {μ : MeasureTheory.Measure H} {W₁ W₂ : Set H}
    (hW₁ : IsRegularWindow μ W₁) (hW₂ : IsRegularWindow μ W₂)
    (h_eq : S.modelSet W₁ = S.modelSet W₂) :
    frontier W₁ = frontier W₂ := by
  rw [frontier, frontier,
    S.closure_eq_of_modelSet_eq hW₁.closure_interior_eq hW₂.closure_interior_eq h_eq,
    S.interior_eq_of_isRegularWindow_of_modelSet_eq hW₁ hW₂ h_eq]

/-- For a fixed `μ`-regular window `W`, `S.modelSet W` is generic if and only if
`Set.range S.starMap` is disjoint from `frontier W`. -/
theorem CutAndProjectScheme.isGenericModelSet_modelSet_iff [MeasurableSpace H]
    (S : CutAndProjectScheme G H) {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) :
    S.IsGenericModelSet μ (S.modelSet W) ↔ Disjoint (Set.range S.starMap) (frontier W) := by
  constructor
  · rintro ⟨W', hW', h_eq, hdisj⟩
    rwa [S.frontier_eq_of_isRegularWindow_of_modelSet_eq hW hW' h_eq]
  · exact fun hdisj ↦ ⟨W, hW, rfl, hdisj⟩

/-- For a fixed `μ`-regular window `W`, `S.modelSet W` is singular if and only if
`Set.range S.starMap` meets `frontier W`. -/
theorem CutAndProjectScheme.isSingularModelSet_modelSet_iff [MeasurableSpace H]
    (S : CutAndProjectScheme G H) {μ : MeasureTheory.Measure H} {W : Set H}
    (hW : IsRegularWindow μ W) :
    S.IsSingularModelSet μ (S.modelSet W) ↔ (Set.range S.starMap ∩ frontier W).Nonempty := by
  constructor
  · rintro ⟨W', hW', h_eq, hne⟩
    rwa [S.frontier_eq_of_isRegularWindow_of_modelSet_eq hW hW' h_eq]
  · exact fun hne ↦ ⟨W, hW, rfl, hne⟩

/-- No subset `Λ ⊆ G` can be simultaneously a generic `μ`-regular model set and a singular
`μ`-regular model set for `S`. -/
theorem CutAndProjectScheme.not_isGenericModelSet_and_isSingularModelSet [MeasurableSpace H]
    (S : CutAndProjectScheme G H) (μ : MeasureTheory.Measure H) (Λ : Set G) :
    ¬ (S.IsGenericModelSet μ Λ ∧ S.IsSingularModelSet μ Λ) := by
  rintro ⟨⟨W₁, hW₁, rfl, hdisj⟩, ⟨W₂, hW₂, h_eq, hne⟩⟩
  rw [← S.frontier_eq_of_isRegularWindow_of_modelSet_eq hW₁ hW₂ h_eq,
    Set.disjoint_iff_inter_eq_empty.mp hdisj] at hne
  exact Set.not_nonempty_empty hne

/-- Sharp generic/singular dichotomy: a subset `Λ ⊆ G` is a `μ`-regular model set for `S` if and
only if it is either a generic `μ`-regular model set or a singular `μ`-regular model set. -/
theorem CutAndProjectScheme.isRegularModelSet_iff_isGeneric_or_isSingular [MeasurableSpace H]
    (S : CutAndProjectScheme G H) (μ : MeasureTheory.Measure H) (Λ : Set G) :
    S.IsRegularModelSet μ Λ ↔ S.IsGenericModelSet μ Λ ∨ S.IsSingularModelSet μ Λ := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    rcases Set.eq_empty_or_nonempty (Set.range S.starMap ∩ frontier W) with hemp | hne
    · exact Or.inl ⟨W, hW, rfl, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩
    · exact Or.inr ⟨W, hW, rfl, hne⟩
  · rintro (h | h) <;> exact h.isRegularModelSet

/-- A subset `Λ ⊆ G` is a generic `μ`-regular model set if and only if it is a `μ`-regular model
set and not singular. -/
theorem CutAndProjectScheme.isGenericModelSet_iff_isRegular_and_not_isSingular [MeasurableSpace H]
    (S : CutAndProjectScheme G H) (μ : MeasureTheory.Measure H) (Λ : Set G) :
    S.IsGenericModelSet μ Λ ↔ S.IsRegularModelSet μ Λ ∧ ¬ S.IsSingularModelSet μ Λ := by
  rw [S.isRegularModelSet_iff_isGeneric_or_isSingular]
  exact ⟨fun h ↦ ⟨Or.inl h, fun hs ↦ S.not_isGenericModelSet_and_isSingularModelSet μ Λ ⟨h, hs⟩⟩,
    fun ⟨h, hns⟩ ↦ h.resolve_right hns⟩

/-- A subset `Λ ⊆ G` is a singular `μ`-regular model set if and only if it is a `μ`-regular model
set and not generic. -/
theorem CutAndProjectScheme.isSingularModelSet_iff_isRegular_and_not_isGeneric [MeasurableSpace H]
    (S : CutAndProjectScheme G H) (μ : MeasureTheory.Measure H) (Λ : Set G) :
    S.IsSingularModelSet μ Λ ↔ S.IsRegularModelSet μ Λ ∧ ¬ S.IsGenericModelSet μ Λ := by
  rw [S.isRegularModelSet_iff_isGeneric_or_isSingular]
  exact ⟨fun h ↦ ⟨Or.inr h, fun hg ↦ S.not_isGenericModelSet_and_isSingularModelSet μ Λ ⟨hg, h⟩⟩,
    fun ⟨h, hng⟩ ↦ h.resolve_left hng⟩

end Basic

/-! ### Discrete physical spaces and compactness of the internal space -/

section DiscretePhysical

variable {G : Type u} {H : Type v}
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]

omit [IsTopologicalAddGroup G] [IsTopologicalAddGroup H] in
private theorem discreteTopology_graph [DiscreteTopology G] (ρ : G →+ H) :
    DiscreteTopology ρ.graph := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨⟨g, h⟩, hgh⟩
  have hU : IsOpen (({g} : Set G) ×ˢ (Set.univ : Set H)) :=
    (isOpen_discrete {g}).prod isOpen_univ
  convert hU.preimage continuous_subtype_val
  ext ⟨⟨g', h'⟩, hgh'⟩
  simp only [Set.mem_singleton_iff, Subtype.mk.injEq, Prod.mk.injEq, Set.mem_preimage,
    Set.mem_prod, Set.mem_univ, and_true]
  refine ⟨fun ⟨hg_eq, _⟩ ↦ hg_eq, fun hg_eq ↦ ⟨hg_eq, ?_⟩⟩
  subst hg_eq
  rw [AddMonoidHom.mem_graph] at hgh hgh'
  exact hgh'.symm.trans hgh

omit [IsTopologicalAddGroup G] [IsTopologicalAddGroup H] in
private theorem compactSpace_quotient_graph [CompactSpace H] (ρ : G →+ H) :
    CompactSpace ((G × H) ⧸ ρ.graph) := by
  let φ : H → (G × H) ⧸ ρ.graph := fun h ↦ QuotientAddGroup.mk (0, h)
  have hφ_cont : Continuous φ :=
    QuotientAddGroup.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨g, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨h - ρ g, ?_⟩
    change QuotientAddGroup.mk (0, h - ρ g) = QuotientAddGroup.mk (g, h)
    rw [QuotientAddGroup.eq, AddMonoidHom.mem_graph]
    simp
  exact hφ_surj.compactSpace hφ_cont

/-- Cut-and-project scheme constructed from a discrete abelian group `G`, a compact abelian group
`H`, and an additive homomorphism `ρ : G →+ H` with dense range, taking `lattice := ρ.graph`. -/
def CutAndProjectScheme.ofDiscreteHom [DiscreteTopology G] [CompactSpace H] (ρ : G →+ H)
    (hρ : Dense (Set.range ρ)) : CutAndProjectScheme G H where
  lattice := ρ.graph
  discrete_lattice := discreteTopology_graph ρ
  cocompact_lattice := compactSpace_quotient_graph ρ
  injOn_fst := by
    rintro ⟨g₁, h₁⟩ hg₁ ⟨g₂, h₂⟩ hg₂ (rfl : g₁ = g₂)
    rw [SetLike.mem_coe, AddMonoidHom.mem_graph] at hg₁ hg₂
    exact Prod.ext rfl (hg₁.symm.trans hg₂)
  dense_image_snd := by
    have himg : Prod.snd '' (ρ.graph : Set (G × H)) = Set.range ρ := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, AddMonoidHom.mem_graph, Prod.exists,
        Set.mem_range]
      exact ⟨fun ⟨g, _, hgy, hy⟩ ↦ ⟨g, hgy.trans hy⟩, fun ⟨g, hg⟩ ↦ ⟨g, y, hg, rfl⟩⟩
    rwa [himg]

@[simp]
theorem CutAndProjectScheme.ofDiscreteHom_lattice [DiscreteTopology G] [CompactSpace H]
    (ρ : G →+ H) (hρ : Dense (Set.range ρ)) :
    (CutAndProjectScheme.ofDiscreteHom ρ hρ).lattice = ρ.graph := by
  rfl

theorem CutAndProjectScheme.ofDiscreteHom_def [DiscreteTopology G] [CompactSpace H]
    (ρ : G →+ H) (hρ : Dense (Set.range ρ)) :
    CutAndProjectScheme.ofDiscreteHom ρ hρ =
      ⟨ρ.graph,
        CutAndProjectScheme.ofDiscreteHom_lattice ρ hρ ▸
          (CutAndProjectScheme.ofDiscreteHom ρ hρ).discrete_lattice,
        CutAndProjectScheme.ofDiscreteHom_lattice ρ hρ ▸
          (CutAndProjectScheme.ofDiscreteHom ρ hρ).cocompact_lattice,
        CutAndProjectScheme.ofDiscreteHom_lattice ρ hρ ▸
          (CutAndProjectScheme.ofDiscreteHom ρ hρ).injOn_fst,
        CutAndProjectScheme.ofDiscreteHom_lattice ρ hρ ▸
          (CutAndProjectScheme.ofDiscreteHom ρ hρ).dense_image_snd⟩ := by
  ext1
  rfl

@[simp]
theorem CutAndProjectScheme.projectedLattice_ofDiscreteHom [DiscreteTopology G] [CompactSpace H]
    (ρ : G →+ H) (hρ : Dense (Set.range ρ)) :
    (CutAndProjectScheme.ofDiscreteHom ρ hρ).projectedLattice = ⊤ := by
  ext g
  simp only [CutAndProjectScheme.mem_projectedLattice_iff,
    CutAndProjectScheme.ofDiscreteHom_lattice, AddMonoidHom.mem_graph, AddSubgroup.mem_top,
    iff_true]
  exact ⟨ρ g, rfl⟩

@[simp]
theorem CutAndProjectScheme.starMap_ofDiscreteHom [DiscreteTopology G] [CompactSpace H]
    (ρ : G →+ H) (hρ : Dense (Set.range ρ))
    (x : (CutAndProjectScheme.ofDiscreteHom ρ hρ).projectedLattice) :
    (CutAndProjectScheme.ofDiscreteHom ρ hρ).starMap x = ρ x.1 :=
  (CutAndProjectScheme.ofDiscreteHom ρ hρ).starMap_eq_iff.mpr (AddMonoidHom.mem_graph.mpr rfl)

@[simp]
theorem CutAndProjectScheme.range_starMap_ofDiscreteHom [DiscreteTopology G] [CompactSpace H]
    (ρ : G →+ H) (hρ : Dense (Set.range ρ)) :
    Set.range (CutAndProjectScheme.ofDiscreteHom ρ hρ).starMap = Set.range ρ := by
  ext y
  simp only [Set.mem_range, CutAndProjectScheme.starMap_ofDiscreteHom]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  exact ⟨⟨g, by simp⟩, hg⟩

@[simp]
theorem CutAndProjectScheme.modelSet_ofDiscreteHom [DiscreteTopology G] [CompactSpace H]
    (ρ : G →+ H) (hρ : Dense (Set.range ρ)) (W : Set H) :
    (CutAndProjectScheme.ofDiscreteHom ρ hρ).modelSet W = ρ ⁻¹' W := by
  ext g
  simp only [CutAndProjectScheme.mem_modelSet_iff, CutAndProjectScheme.ofDiscreteHom_lattice,
    AddMonoidHom.mem_graph, Set.mem_preimage]
  exact ⟨fun ⟨_, hyW, hgy⟩ ↦ hgy.symm ▸ hyW, fun hgW ↦ ⟨ρ g, hgW, rfl⟩⟩

/-- If the physical group `G` is discrete and the projected lattice of `S` is all of `G`, then the
internal group `H` is necessarily compact, realized as a continuous homomorphic image of the
compact quotient `(G × H) ⧸ S.lattice` via `(g, h) ↦ h - S.starMap ⟨g, _⟩`. -/
theorem CutAndProjectScheme.compactSpace_internal_of_discrete_of_projectedLattice_eq_top
    [DiscreteTopology G] (S : CutAndProjectScheme G H) (h_top : S.projectedLattice = ⊤) :
    CompactSpace H := by
  have hmem : ∀ g : G, g ∈ S.projectedLattice := fun g ↦ h_top ▸ AddSubgroup.mem_top g
  let σ : G →+ H :=
    { toFun := fun g ↦ S.starMap ⟨g, hmem g⟩
      map_zero' := S.starMap.map_zero
      map_add' := fun g₁ g₂ ↦ S.starMap.map_add ⟨g₁, hmem g₁⟩ ⟨g₂, hmem g₂⟩ }
  let ψ : G × H →+ H := AddMonoidHom.snd G H - σ.comp (AddMonoidHom.fst G H)
  have hψ_ker : S.lattice ≤ ψ.ker := by
    rintro ⟨g, h⟩ hgh
    rw [AddMonoidHom.mem_ker]
    have hstar : σ g = h := S.starMap_eq_iff.mpr hgh
    simp [ψ, hstar]
  let ψBar : (G × H) ⧸ S.lattice →+ H := QuotientAddGroup.lift S.lattice ψ hψ_ker
  have hψ_cont : Continuous ψ :=
    continuous_snd.sub ((continuous_of_discreteTopology (f := σ)).comp continuous_fst)
  have hψBar_cont : Continuous ψBar :=
    (QuotientAddGroup.isQuotientMap_mk S.lattice).continuous_iff.mpr hψ_cont
  have hψBar_surj : Function.Surjective ψBar := by
    intro h
    refine ⟨QuotientAddGroup.mk (0, h), ?_⟩
    simp [ψBar, ψ]
  exact hψBar_surj.compactSpace hψBar_cont

end DiscretePhysical

/-! ### Concrete irrational-rotation cut-and-project witnesses on `UnitAddCircle` -/

/-- Additive homomorphism `ℤ →+ UnitAddCircle` generated by the irrational angle `√2 mod 1`. -/
noncomputable def sqrtTwoRotHom : ℤ →+ UnitAddCircle :=
  zmultiplesHom UnitAddCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle)

theorem sqrtTwoRotHom_def :
    sqrtTwoRotHom = zmultiplesHom UnitAddCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle) := by
  rfl

@[simp]
theorem sqrtTwoRotHom_apply (n : ℤ) :
    sqrtTwoRotHom n = n • ((Real.sqrt 2 : ℝ) : UnitAddCircle) := by
  rfl

/-- By Kronecker's theorem and irrationality of `√2`, `sqrtTwoRotHom` has dense range in
`UnitAddCircle`. -/
theorem dense_range_sqrtTwoRotHom : Dense (Set.range sqrtTwoRotHom) := by
  change DenseRange (fun n : ℤ ↦ n • ((Real.sqrt 2 : ℝ) : UnitAddCircle))
  rw [AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two

/-- The canonical cut-and-project scheme on physical space `ℤ` and internal space `UnitAddCircle`
driven by the irrational rotation `n ↦ n √2 mod 1`. -/
noncomputable def sqrtTwoCircleScheme : CutAndProjectScheme ℤ UnitAddCircle :=
  CutAndProjectScheme.ofDiscreteHom sqrtTwoRotHom dense_range_sqrtTwoRotHom

theorem sqrtTwoCircleScheme_def :
    sqrtTwoCircleScheme =
      CutAndProjectScheme.ofDiscreteHom sqrtTwoRotHom dense_range_sqrtTwoRotHom := by
  rfl

/-- The open arc `(a, b) mod 1` in `UnitAddCircle`, defined as the quotient image of `Set.Ioo a b`.
-/
def unitCircleOpenArc (a b : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b

theorem unitCircleOpenArc_def (a b : ℝ) :
    unitCircleOpenArc a b = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b := by
  rfl

@[grind =]
theorem mem_unitCircleOpenArc_iff {a b : ℝ} {z : UnitAddCircle} :
    z ∈ unitCircleOpenArc a b ↔ ∃ x ∈ Set.Ioo a b, (x : UnitAddCircle) = z :=
  Iff.rfl

private theorem coe_eq_coe_unitAddCircle_iff (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ k : ℤ, x - y = k := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  simp [eq_comm]

private theorem no_int_in_Ioo_zero_one {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (k : ℤ) :
    x ≠ (k : ℝ) := by
  rintro rfl
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hx₀
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hx₁
  omega

private theorem left_endpoint_notMem_unitCircleOpenArc {a b : ℝ} (hba : b - a < 1) :
    (a : UnitAddCircle) ∉ unitCircleOpenArc a b := by
  rintro ⟨y, ⟨hay, hyb⟩, hya⟩
  obtain ⟨k, hk⟩ := (coe_eq_coe_unitAddCircle_iff y a).mp hya
  exact no_int_in_Ioo_zero_one (sub_pos.mpr hay) (by linarith) k hk

private theorem right_endpoint_notMem_unitCircleOpenArc {a b : ℝ} (hba : b - a < 1) :
    (b : UnitAddCircle) ∉ unitCircleOpenArc a b := by
  rintro ⟨y, ⟨hay, hyb⟩, hyb_eq⟩
  obtain ⟨k, hk⟩ := (coe_eq_coe_unitAddCircle_iff b y).mp hyb_eq.symm
  exact no_int_in_Ioo_zero_one (sub_pos.mpr hyb) (by linarith) k hk

/-- For `a < b`, the closure of `unitCircleOpenArc a b` is the image of `Set.Icc a b`. -/
theorem closure_unitCircleOpenArc {a b : ℝ} (hab : a < b) :
    closure (unitCircleOpenArc a b) = ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b := by
  have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.continuous_mk
  have hcpt : IsCompact (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) :=
    isCompact_Icc.image hcont
  refine subset_antisymm
    (closure_minimal (Set.image_mono Set.Ioo_subset_Icc_self) hcpt.isClosed) ?_
  rw [← closure_Ioo hab.ne]
  exact image_closure_subset_closure_image hcont

private theorem left_endpoint_notMem_interior_image_Icc {a b : ℝ} (hba : b - a < 1) :
    (a : UnitAddCircle) ∉ interior (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) := by
  intro ha
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹'
      interior (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) ∈ nhds a :=
    (isOpen_interior.preimage QuotientAddGroup.continuous_mk).mem_nhds ha
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  set δ : ℝ := min (ε / 2) ((1 - (b - a)) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hba))
  have hx_ball : a - δ ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    calc
      |a - δ - a| = δ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := half_lt_self hε
  obtain ⟨y, ⟨hay, hyb⟩, hy_eq⟩ := interior_subset (hball hx_ball)
  obtain ⟨k, hk⟩ := (coe_eq_coe_unitAddCircle_iff y (a - δ)).mp hy_eq
  have hlt1 : y - (a - δ) < 1 := by
    have hδ_bound : δ ≤ (1 - (b - a)) / 2 := min_le_right _ _
    linarith
  exact no_int_in_Ioo_zero_one (by linarith) hlt1 k hk

private theorem right_endpoint_notMem_interior_image_Icc {a b : ℝ} (hba : b - a < 1) :
    (b : UnitAddCircle) ∉ interior (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) := by
  intro hb
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹'
      interior (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) ∈ nhds b :=
    (isOpen_interior.preimage QuotientAddGroup.continuous_mk).mem_nhds hb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  set δ : ℝ := min (ε / 2) ((1 - (b - a)) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hba))
  have hx_ball : b + δ ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    calc
      |b + δ - b| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ_pos]
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := half_lt_self hε
  obtain ⟨y, ⟨hay, hyb⟩, hy_eq⟩ := interior_subset (hball hx_ball)
  obtain ⟨k, hk⟩ := (coe_eq_coe_unitAddCircle_iff (b + δ) y).mp hy_eq.symm
  have hlt1 : b + δ - y < 1 := by
    have hδ_bound : δ ≤ (1 - (b - a)) / 2 := min_le_right _ _
    linarith
  exact no_int_in_Ioo_zero_one (by linarith) hlt1 k hk

private theorem image_Icc_eq_union_endpoints {a b : ℝ} (hab : a ≤ b) :
    ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b =
      unitCircleOpenArc a b ∪ {(a : UnitAddCircle), (b : UnitAddCircle)} := by
  have hIcc : Set.Icc a b = Set.Ioo a b ∪ {a, b} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hax, hxb⟩
      rcases lt_or_eq_of_le hax with hax_lt | rfl
      · rcases lt_or_eq_of_le hxb with hxb_lt | rfl
        · exact Or.inl ⟨hax_lt, hxb_lt⟩
        · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rintro (⟨hax, hxb⟩ | rfl | rfl)
      · exact ⟨hax.le, hxb.le⟩
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hab, le_rfl⟩
  rw [hIcc, Set.image_union, Set.image_insert_eq, Set.image_singleton, unitCircleOpenArc_def]

/-- Every proper open arc `unitCircleOpenArc a b` (`a < b`, `b - a < 1`) is regular open in
`UnitAddCircle`. -/
theorem interior_closure_unitCircleOpenArc {a b : ℝ} (hab : a < b) (hba : b - a < 1) :
    interior (closure (unitCircleOpenArc a b)) = unitCircleOpenArc a b := by
  have hopen : IsOpen (unitCircleOpenArc a b) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  refine subset_antisymm ?_ (interior_maximal subset_closure hopen)
  intro z hz
  rw [closure_unitCircleOpenArc hab] at hz
  have hz_mem : z ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b := interior_subset hz
  rw [image_Icc_eq_union_endpoints hab.le] at hz_mem
  rcases hz_mem with hz_arc | rfl | rfl
  · exact hz_arc
  · exact (left_endpoint_notMem_interior_image_Icc hba hz).elim
  · exact (right_endpoint_notMem_interior_image_Icc hba hz).elim

/-- The frontier of a proper open arc `unitCircleOpenArc a b` (`a < b`, `b - a < 1`) consists of
its two endpoints `{(a : UnitAddCircle), (b : UnitAddCircle)}`. -/
theorem frontier_unitCircleOpenArc {a b : ℝ} (hab : a < b) (hba : b - a < 1) :
    frontier (unitCircleOpenArc a b) = {(a : UnitAddCircle), (b : UnitAddCircle)} := by
  have hopen : IsOpen (unitCircleOpenArc a b) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  rw [frontier, closure_unitCircleOpenArc hab, hopen.interior_eq,
    image_Icc_eq_union_endpoints hab.le]
  ext z
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz | rfl | rfl, hnot⟩
    · exact (hnot hz).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), left_endpoint_notMem_unitCircleOpenArc hba⟩
    · exact ⟨Or.inr (Or.inr rfl), right_endpoint_notMem_unitCircleOpenArc hba⟩

private theorem haarAddCircle_singleton_eq_zero (z : UnitAddCircle) :
    AddCircle.haarAddCircle ({z} : Set UnitAddCircle) = 0 := by
  simp

/-- Every proper open arc `unitCircleOpenArc a b` (`a < b`, `b - a < 1`) is a regular window on
`UnitAddCircle` with respect to `AddCircle.haarAddCircle`. -/
theorem isRegularWindow_unitCircleOpenArc {a b : ℝ} (hab : a < b) (hba : b - a < 1) :
    IsRegularWindow AddCircle.haarAddCircle (unitCircleOpenArc a b) := by
  refine isRegularWindow_of_regularOpen (interior_closure_unitCircleOpenArc hab hba) ?_ ?_ ?_
  · exact ⟨(((a + b) / 2 : ℝ) : UnitAddCircle), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  · rw [closure_unitCircleOpenArc hab]
    exact isCompact_Icc.image QuotientAddGroup.continuous_mk
  · rw [frontier_unitCircleOpenArc hab hba, Set.insert_eq]
    exact MeasureTheory.measure_union_null (haarAddCircle_singleton_eq_zero _)
      (haarAddCircle_singleton_eq_zero _)

private theorem rat_notMem_range_sqrtTwoRotHom {q : ℚ} (hq : ∀ m : ℤ, q ≠ m) :
    ((q : ℝ) : UnitAddCircle) ∉ Set.range sqrtTwoRotHom := by
  rintro ⟨n, hn⟩
  have hcoe : (((n : ℝ) * Real.sqrt 2 : ℝ) : UnitAddCircle) = ((q : ℝ) : UnitAddCircle) := by
    have hsmul : n • ((Real.sqrt 2 : ℝ) : UnitAddCircle) =
        (((n : ℝ) * Real.sqrt 2 : ℝ) : UnitAddCircle) := by simp
    exact hsmul.symm.trans hn
  obtain ⟨k, hk⟩ := (coe_eq_coe_unitAddCircle_iff ((n : ℝ) * Real.sqrt 2) (q : ℝ)).mp hcoe
  rcases eq_or_ne n 0 with rfl | hn0
  · refine hq (-k) ?_
    push_cast at hk
    have hqk : (q : ℝ) = ((-k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hqk
  · have hrat : Real.sqrt 2 = (((q + k : ℚ) / n : ℚ) : ℝ) := by
      have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      push_cast
      rw [eq_div_iff hn_real]
      linarith
    exact irrational_sqrt_two.ne_rat ((q + k) / n) hrat

/-- The cut-and-project set of `unitCircleOpenArc (1 / 4) (3 / 4)` in `sqrtTwoCircleScheme` is a
generic regular model set with respect to `AddCircle.haarAddCircle`. -/
theorem isGenericModelSet_sqrtTwo_quarter_threeQuarters :
    sqrtTwoCircleScheme.IsGenericModelSet AddCircle.haarAddCircle
      (sqrtTwoCircleScheme.modelSet (unitCircleOpenArc (1 / 4) (3 / 4))) := by
  have hreg : IsRegularWindow AddCircle.haarAddCircle (unitCircleOpenArc (1 / 4) (3 / 4)) :=
    isRegularWindow_unitCircleOpenArc (by norm_num) (by norm_num)
  rw [sqrtTwoCircleScheme.isGenericModelSet_modelSet_iff hreg, sqrtTwoCircleScheme_def,
    CutAndProjectScheme.range_starMap_ofDiscreteHom,
    frontier_unitCircleOpenArc (by norm_num) (by norm_num), Set.disjoint_iff_inter_eq_empty]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro hz (rfl | rfl)
  · have hq : ((1 / 4 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [← hq] at hz
    refine rat_notMem_range_sqrtTwoRotHom (q := 1 / 4) (fun m hm ↦ ?_) hz
    have h4 : (1 : ℤ) = 4 * m := by
      have := congr_arg (fun r : ℚ ↦ 4 * r) hm
      norm_num at this
      exact_mod_cast this
    omega
  · have hq : ((3 / 4 : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num
    rw [← hq] at hz
    refine rat_notMem_range_sqrtTwoRotHom (q := 3 / 4) (fun m hm ↦ ?_) hz
    have h4 : (3 : ℤ) = 4 * m := by
      have := congr_arg (fun r : ℚ ↦ 4 * r) hm
      norm_num at this
      exact_mod_cast this
    omega

/-- The cut-and-project set of `unitCircleOpenArc 0 (1 / 2)` in `sqrtTwoCircleScheme` is a singular
regular model set with respect to `AddCircle.haarAddCircle`, since `0` lies on both the star-map
image and the arc frontier. -/
theorem isSingularModelSet_sqrtTwo_zero_half :
    sqrtTwoCircleScheme.IsSingularModelSet AddCircle.haarAddCircle
      (sqrtTwoCircleScheme.modelSet (unitCircleOpenArc 0 (1 / 2))) := by
  have hreg : IsRegularWindow AddCircle.haarAddCircle (unitCircleOpenArc 0 (1 / 2)) :=
    isRegularWindow_unitCircleOpenArc (by norm_num) (by norm_num)
  rw [sqrtTwoCircleScheme.isSingularModelSet_modelSet_iff hreg, sqrtTwoCircleScheme_def,
    CutAndProjectScheme.range_starMap_ofDiscreteHom,
    frontier_unitCircleOpenArc (by norm_num) (by norm_num)]
  exact ⟨0, ⟨0, by simp⟩, by simp⟩

/-- Concrete non-vacuity witness: `sqrtTwoCircleScheme` admits a nonempty, proper generic regular
model set in `ℤ`. -/
theorem exists_nontrivial_isGenericModelSet :
    ∃ Λ : Set ℤ, Λ.Nonempty ∧ Λ ≠ Set.univ ∧
      sqrtTwoCircleScheme.IsGenericModelSet AddCircle.haarAddCircle Λ := by
  refine ⟨sqrtTwoCircleScheme.modelSet (unitCircleOpenArc (1 / 4) (3 / 4)),
    isGenericModelSet_sqrtTwo_quarter_threeQuarters.isRegularModelSet.isModelSet.nonempty,
    ?_, isGenericModelSet_sqrtTwo_quarter_threeQuarters⟩
  intro huniv
  have h0 : (0 : ℤ) ∈ sqrtTwoCircleScheme.modelSet (unitCircleOpenArc (1 / 4) (3 / 4)) :=
    huniv ▸ Set.mem_univ 0
  rw [sqrtTwoCircleScheme_def, CutAndProjectScheme.modelSet_ofDiscreteHom, Set.mem_preimage,
    map_zero] at h0
  obtain ⟨y, ⟨hy1, hy2⟩, hy0⟩ := h0
  obtain ⟨k, hk⟩ := (coe_eq_coe_unitAddCircle_iff y 0).mp hy0
  rw [sub_zero] at hk
  exact no_int_in_Ioo_zero_one (by linarith) (by linarith) k hk

/-- Concrete non-vacuity witness: `sqrtTwoCircleScheme` admits a nonempty, proper singular regular
model set in `ℤ`. -/
theorem exists_nontrivial_isSingularModelSet :
    ∃ Λ : Set ℤ, Λ.Nonempty ∧ Λ ≠ Set.univ ∧
      sqrtTwoCircleScheme.IsSingularModelSet AddCircle.haarAddCircle Λ := by
  refine ⟨sqrtTwoCircleScheme.modelSet (unitCircleOpenArc 0 (1 / 2)),
    isSingularModelSet_sqrtTwo_zero_half.isRegularModelSet.isModelSet.nonempty,
    ?_, isSingularModelSet_sqrtTwo_zero_half⟩
  intro huniv
  have h0 : (0 : ℤ) ∈ sqrtTwoCircleScheme.modelSet (unitCircleOpenArc 0 (1 / 2)) :=
    huniv ▸ Set.mem_univ 0
  rw [sqrtTwoCircleScheme_def, CutAndProjectScheme.modelSet_ofDiscreteHom, Set.mem_preimage,
    map_zero] at h0
  exact left_endpoint_notMem_unitCircleOpenArc (a := 0) (b := 1 / 2) (by norm_num)
    (by simpa using h0)

end PaperLib.Delone
