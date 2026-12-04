module

public import PaperLib.Topology.TopologicalSpace.GeneralizedTopology.Basic
public import PaperLib.Topology.TopologicalSpace.GeneralizedTopology.Base
public import PaperLib.Topology.TopologicalSpace.GeneralizedTopology.Continuity
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Separation.Basic

import Mathlib.Topology.ClusterPt

/-!
# Separation Axioms and Convergence in Generalized Topological Spaces

This module develops separation axioms (`PaperLib.GeneralizedTopology.IsGT0`,
`PaperLib.GeneralizedTopology.IsGT1`, `PaperLib.GeneralizedTopology.IsSeparatedGT0`,
`PaperLib.GeneralizedTopology.IsSeparatedGT1`) and generalized topological filter/sequential
convergence and cluster points (`PaperLib.GeneralizedTopology.GTTendsto`,
`PaperLib.GeneralizedTopology.GTConvergesTo`, `PaperLib.GeneralizedTopology.GTClusterPt`,
`PaperLib.GeneralizedTopology.IsGTClusterPt`) for Császár generalized topologies.

## Main definitions

* `PaperLib.GeneralizedTopology.IsSeparatedGT0`, `PaperLib.GeneralizedTopology.IsSeparatedGT1`:
  unstrong $T_0$ and $T_1$ point-separation predicates.
* `PaperLib.GeneralizedTopology.IsGT0`, `PaperLib.GeneralizedTopology.IsGT1`: strong $\mu$-$T_0$
  and $\mu$-$T_1$ generalized topological spaces.
* `PaperLib.GeneralizedTopology.GTTendsto`, `PaperLib.GeneralizedTopology.GTConvergesTo`: filter
  and sequential convergence in a generalized topology.
* `PaperLib.GeneralizedTopology.GTClusterPt`, `PaperLib.GeneralizedTopology.IsGTClusterPt`: filter
  and sequential cluster points in a generalized topology.

## Main results

* `PaperLib.GeneralizedTopology.IsGT1.isGT0`,
  `PaperLib.GeneralizedTopology.IsGT1.isClosed_singleton`,
  `PaperLib.GeneralizedTopology.isGT1_iff_isStrong_forall_isClosed_singleton`: separation hierarchy
  and closed-singleton characterization of $\mu$-$T_1$ spaces.
* `PaperLib.GeneralizedTopology.isGT0_ofTopologicalSpace_iff`,
  `PaperLib.GeneralizedTopology.isGT1_ofTopologicalSpace_iff`: agreement with `T0Space` and
  `T1Space` on ordinary topologies.
* `PaperLib.GeneralizedTopology.IsGHomeomorph.isGT0`,
  `PaperLib.GeneralizedTopology.IsGHomeomorph.isGT1`: invariance under generalized homeomorphisms.
* `PaperLib.GeneralizedTopology.gtConvergesTo_iff_eventually`,
  `PaperLib.GeneralizedTopology.isGTClusterPt_iff_frequently`,
  `PaperLib.GeneralizedTopology.GTConvergesTo.isGTClusterPt`,
  `PaperLib.GeneralizedTopology.gtConvergesTo_ofTopologicalSpace_iff`,
  `PaperLib.GeneralizedTopology.isGTClusterPt_ofTopologicalSpace_iff`: characterizations,
  continuity preservation, and topological compatibility of generalized convergence and cluster
  points.

## References

* M. S. Sarsak, *New separation axioms in generalized topological spaces*, Acta Mathematica
  Hungarica (2011), DOI `10.1007/s10474-010-0066-y`.
* Á. Császár, *Separation axioms for generalized topologies*, Acta Mathematica Hungarica (2004),
  DOI `10.1023/b:amhu.0000034362.97008.c6`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.
* N. Bourbaki, *Elements of Mathematics. General Topology. Chapters 1–4*, Hermann, Paris;
  Addison-Wesley, Reading, MA, 1966, ISBN `978-3-540-64241-1`.
-/

public section

open Filter Set
open scoped Topology

universe u v

namespace PaperLib.GeneralizedTopology

section Separation

variable {X : Type u} {Y : Type v}

/-- Point separation axiom $T_0$ without requiring `μ.IsStrong`: distinct points $x \ne y$ are
separated by a $\mu$-open set containing exactly one of them. -/
def IsSeparatedGT0 (μ : GeneralizedTopology X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, μ.IsOpen U ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U))

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsSeparatedGT0`. -/
lemma isSeparatedGT0_def (μ : GeneralizedTopology X) :
    IsSeparatedGT0 μ =
      (∀ ⦃x y : X⦄, x ≠ y →
        ∃ U : Set X, μ.IsOpen U ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U))) := by rfl

/-- Characterization of `PaperLib.GeneralizedTopology.IsSeparatedGT0`. -/
lemma isSeparatedGT0_iff (μ : GeneralizedTopology X) :
    IsSeparatedGT0 μ ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ U : Set X, μ.IsOpen U ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)) := by rfl

/-- Point separation axiom $T_1$ without requiring `μ.IsStrong`: distinct points $x \ne y$ satisfy
$\exists U,\ \mu.\mathrm{IsOpen}\ U \wedge x \in U \wedge y \notin U$ (and symmetrically for
$y$). -/
def IsSeparatedGT1 (μ : GeneralizedTopology X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, μ.IsOpen U ∧ x ∈ U ∧ y ∉ U

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsSeparatedGT1`. -/
lemma isSeparatedGT1_def (μ : GeneralizedTopology X) :
    IsSeparatedGT1 μ = (∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, μ.IsOpen U ∧ x ∈ U ∧ y ∉ U) := by rfl

/-- Characterization of `PaperLib.GeneralizedTopology.IsSeparatedGT1`. -/
@[grind =]
lemma isSeparatedGT1_iff (μ : GeneralizedTopology X) :
    IsSeparatedGT1 μ ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, μ.IsOpen U ∧ x ∈ U ∧ y ∉ U := by rfl

/-- A strong generalized topological space $(X, \mu)$ is $\mu$-$T_0$ if $\mu$ is strong and any
two distinct points are separated by a $\mu$-open set containing exactly one of them. -/
def IsGT0 (μ : GeneralizedTopology X) : Prop :=
  μ.IsStrong ∧ IsSeparatedGT0 μ

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsGT0`. -/
lemma isGT0_def (μ : GeneralizedTopology X) : IsGT0 μ = (μ.IsStrong ∧ IsSeparatedGT0 μ) := by rfl

/-- Characterization of `PaperLib.GeneralizedTopology.IsGT0`. -/
@[grind =]
lemma isGT0_iff (μ : GeneralizedTopology X) : IsGT0 μ ↔ μ.IsStrong ∧ IsSeparatedGT0 μ := by rfl

/-- Every $\mu$-$T_0$ generalized topology is strong. -/
lemma IsGT0.isStrong {μ : GeneralizedTopology X} (h : μ.IsGT0) : μ.IsStrong := by exact h.1

/-- Every $\mu$-$T_0$ generalized topology is $T_0$-separated. -/
lemma IsGT0.isSeparatedGT0 {μ : GeneralizedTopology X} (h : μ.IsGT0) : μ.IsSeparatedGT0 := by
  exact h.2

/-- A strong generalized topological space $(X, \mu)$ is $\mu$-$T_1$ if $\mu$ is strong and for any
two distinct points $x \ne y$ there exist $\mu$-open sets $B_1, B_2$ with $x \in B_1, y \notin B_1$
and $y \in B_2, x \notin B_2$. -/
def IsGT1 (μ : GeneralizedTopology X) : Prop :=
  μ.IsStrong ∧ IsSeparatedGT1 μ

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsGT1`. -/
lemma isGT1_def (μ : GeneralizedTopology X) : IsGT1 μ = (μ.IsStrong ∧ IsSeparatedGT1 μ) := by rfl

/-- Characterization of `PaperLib.GeneralizedTopology.IsGT1`. -/
@[grind =]
lemma isGT1_iff (μ : GeneralizedTopology X) : IsGT1 μ ↔ μ.IsStrong ∧ IsSeparatedGT1 μ := by rfl

/-- Every $\mu$-$T_1$ generalized topology is strong. -/
lemma IsGT1.isStrong {μ : GeneralizedTopology X} (h : μ.IsGT1) : μ.IsStrong := by exact h.1

/-- Every $\mu$-$T_1$ generalized topology is $T_1$-separated. -/
lemma IsGT1.isSeparatedGT1 {μ : GeneralizedTopology X} (h : μ.IsGT1) : μ.IsSeparatedGT1 := by
  exact h.2

/-- Symmetric formulation matching the two-neighborhood wording of $\mu$-$T_1$. -/
theorem isGT1_iff_exists_two {μ : GeneralizedTopology X} :
    μ.IsGT1 ↔
      μ.IsStrong ∧
        ∀ ⦃x y : X⦄, x ≠ y →
          ∃ B₁ B₂ : Set X,
            μ.IsOpen B₁ ∧ μ.IsOpen B₂ ∧ x ∈ B₁ ∧ y ∉ B₁ ∧ y ∈ B₂ ∧ x ∉ B₂ := by
  rw [isGT1_iff, isSeparatedGT1_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨B₁, hB₁, hx1, hy1⟩ := h hxy
    obtain ⟨B₂, hB₂, hy2, hx2⟩ := h hxy.symm
    exact ⟨B₁, B₂, hB₁, hB₂, hx1, hy1, hy2, hx2⟩
  · obtain ⟨B₁, _, hB₁, _, hx1, hy1, _⟩ := h hxy
    exact ⟨B₁, hB₁, hx1, hy1⟩

/-- Every $T_1$-separated generalized topology is $T_0$-separated. -/
lemma IsSeparatedGT1.isSeparatedGT0 {μ : GeneralizedTopology X} (h : μ.IsSeparatedGT1) :
    μ.IsSeparatedGT0 := by
  intro _ _ hxy
  obtain ⟨U, hU, hx, hy⟩ := h hxy
  exact ⟨U, hU, Or.inl ⟨hx, hy⟩⟩

/-- Every $\mu$-$T_1$ strong generalized topological space is $\mu$-$T_0$. -/
theorem IsGT1.isGT0 {μ : GeneralizedTopology X} (h : μ.IsGT1) : μ.IsGT0 := by
  exact ⟨h.isStrong, h.isSeparatedGT1.isSeparatedGT0⟩

/-- In a $T_1$-separated generalized topology, every singleton `{x}` is $\mu$-closed. -/
theorem IsSeparatedGT1.isClosed_singleton {μ : GeneralizedTopology X} (h : μ.IsSeparatedGT1)
    (x : X) : μ.IsClosed {x} := by
  rw [isClosed_iff]
  have hcomp : ({x} : Set X)ᶜ =
      ⋃ y : {y : X // y ≠ x}, (h y.2).choose := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hzx
      exact ⟨z, hzx, (h hzx).choose_spec.2.1⟩
    · rintro ⟨y, hyx, hz⟩ rfl
      exact (h hyx).choose_spec.2.2 hz
  rw [hcomp]
  exact μ.isOpen_iUnion fun y ↦ (h y.2).choose_spec.1

/-- Every singleton set in a $\mu$-$T_1$ strong generalized topological space is $\mu$-closed. -/
theorem IsGT1.isClosed_singleton {μ : GeneralizedTopology X} (h : μ.IsGT1) (x : X) :
    μ.IsClosed {x} :=
  h.isSeparatedGT1.isClosed_singleton x

/-- Characterization: `μ` is $T_1$-separated iff every singleton is $\mu$-closed. -/
theorem isSeparatedGT1_iff_forall_isClosed_singleton {μ : GeneralizedTopology X} :
    μ.IsSeparatedGT1 ↔ ∀ x : X, μ.IsClosed {x} := by
  refine ⟨fun h x ↦ h.isClosed_singleton x, fun h x y hxy ↦ ?_⟩
  exact ⟨({y} : Set X)ᶜ, (isClosed_iff μ).mp (h y), by simpa using hxy, by simp⟩

/-- Characterization: `μ` is $\mu$-$T_1$ iff `μ` is strong and every singleton is $\mu$-closed. -/
theorem isGT1_iff_isStrong_forall_isClosed_singleton {μ : GeneralizedTopology X} :
    μ.IsGT1 ↔ μ.IsStrong ∧ ∀ x : X, μ.IsClosed {x} := by
  rw [isGT1_iff, isSeparatedGT1_iff_forall_isClosed_singleton]

/-- On an ordinary topological space, `IsGT0` agrees with `T0Space`. -/
theorem isGT0_ofTopologicalSpace_iff [t : TopologicalSpace X] :
    (ofTopologicalSpace t).IsGT0 ↔ T0Space X := by
  rw [isGT0_iff, isSeparatedGT0_iff, and_iff_right (isStrong_ofTopologicalSpace t),
    t0Space_iff_exists_isOpen_xor_mem]
  simp only [isOpen_ofTopologicalSpace_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨U, hU, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩ := h hxy
    · exact ⟨U, hU, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨U, hU, Or.inr ⟨hy, hx⟩⟩
  · obtain ⟨U, hU, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩ := @h x y hxy
    · exact ⟨U, hU, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨U, hU, Or.inr ⟨hy, hx⟩⟩

/-- On an ordinary topological space, `IsGT1` agrees with `T1Space`. -/
theorem isGT1_ofTopologicalSpace_iff [t : TopologicalSpace X] :
    (ofTopologicalSpace t).IsGT1 ↔ T1Space X := by
  rw [isGT1_iff_isStrong_forall_isClosed_singleton, and_iff_right (isStrong_ofTopologicalSpace t)]
  refine ⟨fun h ↦ ⟨fun x ↦ (isClosed_ofTopologicalSpace_iff t {x}).mp (h x)⟩, fun _ x ↦ ?_⟩
  exact (isClosed_ofTopologicalSpace_iff t {x}).mpr (T1Space.t1 x)

/-- Strongness is invariant under generalized homeomorphism. -/
theorem IsGHomeomorph.isStrong {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : IsGHomeomorph μ₁ μ₂ f) (hμ₁ : μ₁.IsStrong) : μ₂.IsStrong := by
  obtain ⟨hbij, _, hopen⟩ := isGHomeomorph_iff.mp hf
  rw [isStrong_iff, ← hbij.surjective.range_eq, ← Set.image_univ]
  exact hopen Set.univ (μ₁.isOpen_univ_of_isStrong hμ₁)

/-- `IsSeparatedGT0` is invariant under generalized homeomorphism. -/
theorem IsGHomeomorph.isSeparatedGT0 {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : IsGHomeomorph μ₁ μ₂ f) (hμ₁ : μ₁.IsSeparatedGT0) : μ₂.IsSeparatedGT0 := by
  obtain ⟨hbij, _, hopen⟩ := isGHomeomorph_iff.mp hf
  intro y₁ y₂ hy
  obtain ⟨x₁, rfl⟩ := hbij.surjective y₁
  obtain ⟨x₂, rfl⟩ := hbij.surjective y₂
  have hx : x₁ ≠ x₂ := fun h ↦ hy (congrArg f h)
  obtain ⟨U, hU, hsep⟩ := hμ₁ hx
  refine ⟨f '' U, hopen U hU, ?_⟩
  rcases hsep with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact Or.inl ⟨⟨x₁, h1, rfl⟩, fun ⟨x, hxU, hfx⟩ ↦ h2 (hbij.injective hfx ▸ hxU)⟩
  · exact Or.inr ⟨⟨x₂, h2, rfl⟩, fun ⟨x, hxU, hfx⟩ ↦ h1 (hbij.injective hfx ▸ hxU)⟩

/-- `IsSeparatedGT1` is invariant under generalized homeomorphism. -/
theorem IsGHomeomorph.isSeparatedGT1 {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : IsGHomeomorph μ₁ μ₂ f) (hμ₁ : μ₁.IsSeparatedGT1) : μ₂.IsSeparatedGT1 := by
  obtain ⟨hbij, _, hopen⟩ := isGHomeomorph_iff.mp hf
  intro y₁ y₂ hy
  obtain ⟨x₁, rfl⟩ := hbij.surjective y₁
  obtain ⟨x₂, rfl⟩ := hbij.surjective y₂
  have hx : x₁ ≠ x₂ := fun h ↦ hy (congrArg f h)
  obtain ⟨U, hU, hx1, hx2⟩ := hμ₁ hx
  exact ⟨f '' U, hopen U hU, ⟨x₁, hx1, rfl⟩, fun ⟨x, hxU, hfx⟩ ↦ hx2 (hbij.injective hfx ▸ hxU)⟩

/-- `IsGT0` is a $g$-topological invariant. -/
theorem IsGHomeomorph.isGT0 {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : IsGHomeomorph μ₁ μ₂ f) (hμ₁ : μ₁.IsGT0) : μ₂.IsGT0 := by
  exact ⟨hf.isStrong hμ₁.isStrong, hf.isSeparatedGT0 hμ₁.isSeparatedGT0⟩

/-- `IsGT1` is a $g$-topological invariant. -/
theorem IsGHomeomorph.isGT1 {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : IsGHomeomorph μ₁ μ₂ f) (hμ₁ : μ₁.IsGT1) : μ₂.IsGT1 := by
  exact ⟨hf.isStrong hμ₁.isStrong, hf.isSeparatedGT1 hμ₁.isSeparatedGT1⟩

end Separation

section Convergence

variable {X : Type u} {Y : Type v}

/-- A filter `F` on `X` converges to `c : X` with respect to a generalized topology `μ`
(`GTTendsto μ F c`) if every $\mu$-open set `U` containing `c` belongs to `F`. -/
def GTTendsto (μ : GeneralizedTopology X) (F : Filter X) (c : X) : Prop :=
  ∀ U : Set X, μ.IsOpen U → c ∈ U → U ∈ F

/-- Definitional equation for `PaperLib.GeneralizedTopology.GTTendsto`. -/
lemma gtTendsto_def (μ : GeneralizedTopology X) (F : Filter X) (c : X) :
    GTTendsto μ F c = (∀ U : Set X, μ.IsOpen U → c ∈ U → U ∈ F) := by rfl

/-- Characterization of `PaperLib.GeneralizedTopology.GTTendsto`. -/
@[grind =]
lemma gtTendsto_iff {μ : GeneralizedTopology X} {F : Filter X} {c : X} :
    GTTendsto μ F c ↔ ∀ U : Set X, μ.IsOpen U → c ∈ U → U ∈ F := by rfl

/-- A sequence `x : ℕ → X` converges to `c : X` in `(X, μ)` (`GTConvergesTo μ x c`) if
`Filter.map x atTop` converges to `c` in `μ`, i.e. every $\mu$-open set containing `c` contains
`x n` for all sufficiently large `n`. -/
def GTConvergesTo (μ : GeneralizedTopology X) (x : ℕ → X) (c : X) : Prop :=
  GTTendsto μ (Filter.map x Filter.atTop) c

/-- Definitional equation for `PaperLib.GeneralizedTopology.GTConvergesTo`. -/
lemma gtConvergesTo_def (μ : GeneralizedTopology X) (x : ℕ → X) (c : X) :
    GTConvergesTo μ x c = GTTendsto μ (Filter.map x Filter.atTop) c := by rfl

/-- Eventual characterization of sequential convergence `GTConvergesTo`. -/
@[grind =]
theorem gtConvergesTo_iff_eventually {μ : GeneralizedTopology X} {x : ℕ → X} {c : X} :
    GTConvergesTo μ x c ↔ ∀ U : Set X, μ.IsOpen U → c ∈ U → ∃ k : ℕ, ∀ n ≥ k, x n ∈ U := by
  simp only [GTConvergesTo, gtTendsto_iff, Filter.mem_map, Filter.mem_atTop_sets,
    Set.mem_preimage, ge_iff_le]

/-- A point `c : X` is a cluster point of a filter `F` in `(X, μ)` (`GTClusterPt μ F c`) if every
$\mu$-open set containing `c` meets every `V ∈ F`. -/
def GTClusterPt (μ : GeneralizedTopology X) (F : Filter X) (c : X) : Prop :=
  ∀ U : Set X, μ.IsOpen U → c ∈ U → ∀ V ∈ F, (U ∩ V).Nonempty

/-- Definitional equation for `PaperLib.GeneralizedTopology.GTClusterPt`. -/
lemma gtClusterPt_def (μ : GeneralizedTopology X) (F : Filter X) (c : X) :
    GTClusterPt μ F c = (∀ U : Set X, μ.IsOpen U → c ∈ U → ∀ V ∈ F, (U ∩ V).Nonempty) := by rfl

/-- Characterization of `PaperLib.GeneralizedTopology.GTClusterPt`. -/
@[grind =]
lemma gtClusterPt_iff {μ : GeneralizedTopology X} {F : Filter X} {c : X} :
    GTClusterPt μ F c ↔ ∀ U : Set X, μ.IsOpen U → c ∈ U → ∀ V ∈ F, (U ∩ V).Nonempty := by rfl

/-- A point `c : X` is a cluster point of a sequence `x : ℕ → X` in `(X, μ)` (`IsGTClusterPt μ x c`)
if every $\mu$-open set containing `c` contains `x n` for arbitrarily large `n : ℕ`. -/
def IsGTClusterPt (μ : GeneralizedTopology X) (x : ℕ → X) (c : X) : Prop :=
  GTClusterPt μ (Filter.map x Filter.atTop) c

/-- Definitional equation for `PaperLib.GeneralizedTopology.IsGTClusterPt`. -/
lemma isGTClusterPt_def (μ : GeneralizedTopology X) (x : ℕ → X) (c : X) :
    IsGTClusterPt μ x c = GTClusterPt μ (Filter.map x Filter.atTop) c := by rfl

/-- Frequent-membership characterization of sequential cluster points `IsGTClusterPt`. -/
@[grind =]
theorem isGTClusterPt_iff_frequently {μ : GeneralizedTopology X} {x : ℕ → X} {c : X} :
    IsGTClusterPt μ x c ↔ ∀ U : Set X, μ.IsOpen U → c ∈ U → ∀ k : ℕ, ∃ n ≥ k, x n ∈ U := by
  rw [isGTClusterPt_def, gtClusterPt_iff]
  refine forall₃_congr fun U _ _ ↦ ⟨fun h k ↦ ?_, fun h V hV ↦ ?_⟩
  · have hV : x '' {n : ℕ | k ≤ n} ∈ Filter.map x Filter.atTop :=
      Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨k, fun n hn ↦ ⟨n, hn, rfl⟩⟩)
    obtain ⟨_, hyU, n, hn, rfl⟩ := h _ hV
    exact ⟨n, hn, hyU⟩
  · rw [Filter.mem_map, Filter.mem_atTop_sets] at hV
    obtain ⟨k, hk⟩ := hV
    obtain ⟨n, hnk, hxn⟩ := h k
    exact ⟨x n, hxn, hk n hnk⟩

/-- Base characterization of `GTConvergesTo` for `ofBase ℬ`. -/
theorem gtConvergesTo_ofBase_iff {ℬ : Set (Set X)} {x : ℕ → X} {c : X} :
    GTConvergesTo (ofBase ℬ) x c ↔
      ∀ B ∈ ℬ, c ∈ B → ∃ k : ℕ, ∀ n ≥ k, x n ∈ B := by
  rw [gtConvergesTo_iff_eventually]
  refine ⟨fun h B hB hcB ↦ h B (subset_ofBase ℬ hB) hcB, fun h U hU hcU ↦ ?_⟩
  obtain ⟨B, hBℬ, hcB, hBU⟩ := (mem_ofBase_iff).mp hU c hcU
  obtain ⟨k, hk⟩ := h B hBℬ hcB
  exact ⟨k, fun n hn ↦ hBU (hk n hn)⟩

/-- Base characterization of `IsGTClusterPt` for `ofBase ℬ`. -/
theorem isGTClusterPt_ofBase_iff {ℬ : Set (Set X)} {x : ℕ → X} {c : X} :
    IsGTClusterPt (ofBase ℬ) x c ↔
      ∀ B ∈ ℬ, c ∈ B → ∀ k : ℕ, ∃ n ≥ k, x n ∈ B := by
  rw [isGTClusterPt_iff_frequently]
  refine ⟨fun h B hB hcB k ↦ h B (subset_ofBase ℬ hB) hcB k, fun h U hU hcU k ↦ ?_⟩
  obtain ⟨B, hBℬ, hcB, hBU⟩ := (mem_ofBase_iff).mp hU c hcU
  obtain ⟨n, hnk, hxn⟩ := h B hBℬ hcB k
  exact ⟨n, hnk, hBU hxn⟩

/-- Every convergent nontrivial filter clusters at its limit. -/
theorem GTTendsto.gtClusterPt {μ : GeneralizedTopology X} {F : Filter X} [hF : F.NeBot] {c : X}
    (h : GTTendsto μ F c) : GTClusterPt μ F c := by
  intro U hU hcU _ hV
  exact hF.nonempty_of_mem (Filter.inter_mem (h U hU hcU) hV)

/-- Every convergent sequence clusters at its limit in `(X, μ)`. -/
theorem GTConvergesTo.isGTClusterPt {μ : GeneralizedTopology X} {x : ℕ → X} {c : X}
    (h : GTConvergesTo μ x c) : IsGTClusterPt μ x c := by
  exact h.gtClusterPt

/-- Any subsequence of a `μ`-convergent sequence converges to the same limit. -/
theorem GTConvergesTo.subseq {μ : GeneralizedTopology X} {x : ℕ → X} {c : X}
    (hx : GTConvergesTo μ x c) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    GTConvergesTo μ (x ∘ φ) c := by
  rw [gtConvergesTo_iff_eventually] at hx ⊢
  intro U hU hcU
  obtain ⟨k, hk⟩ := hx U hU hcU
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp hφ k).exists_forall_of_atTop
  exact ⟨m, fun n hn ↦ hk (φ n) (hm n hn)⟩

/-- Any subsequence cluster point is a cluster point of the original sequence. -/
theorem IsGTClusterPt.of_subseq {μ : GeneralizedTopology X} {x : ℕ → X} {φ : ℕ → ℕ} {c : X}
    (hsub : IsGTClusterPt μ (x ∘ φ) c) (hφ : Tendsto φ atTop atTop) :
    IsGTClusterPt μ x c := by
  rw [isGTClusterPt_iff_frequently] at hsub ⊢
  intro U hU hcU k
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp hφ k).exists_forall_of_atTop
  obtain ⟨n, hmn, hxn⟩ := hsub U hU hcU m
  exact ⟨φ n, hm n hmn, hxn⟩

/-- Generalized continuity preserves filter convergence. -/
theorem Continuous.gtTendsto {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : μ₁.Continuous μ₂ f) {F : Filter X} {c : X} (hc : GTTendsto μ₁ F c) :
    GTTendsto μ₂ (Filter.map f F) (f c) := by
  intro V hV hfcV
  exact Filter.mem_map.mpr (hc (f ⁻¹' V) ((continuous_iff μ₁ μ₂ f).mp hf V hV) hfcV)

/-- Generalized continuity preserves sequential convergence. -/
theorem Continuous.gtConvergesTo {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : μ₁.Continuous μ₂ f) {x : ℕ → X} {c : X} (hc : GTConvergesTo μ₁ x c) :
    GTConvergesTo μ₂ (f ∘ x) (f c) := by
  simpa [GTConvergesTo, Filter.map_map] using hf.gtTendsto hc

/-- Generalized continuity preserves sequential cluster points. -/
theorem Continuous.isGTClusterPt {μ₁ : GeneralizedTopology X} {μ₂ : GeneralizedTopology Y}
    {f : X → Y} (hf : μ₁.Continuous μ₂ f) {x : ℕ → X} {c : X} (hc : IsGTClusterPt μ₁ x c) :
    IsGTClusterPt μ₂ (f ∘ x) (f c) := by
  rw [isGTClusterPt_iff_frequently] at hc ⊢
  intro V hV hfcV k
  obtain ⟨n, hnk, hxn⟩ := hc (f ⁻¹' V) ((continuous_iff μ₁ μ₂ f).mp hf V hV) hfcV k
  exact ⟨n, hnk, hxn⟩

/-- On an ordinary topological space, `GTConvergesTo` agrees with `Filter.Tendsto x atTop (𝓝 c)`. -/
theorem gtConvergesTo_ofTopologicalSpace_iff [t : TopologicalSpace X] {x : ℕ → X} {c : X} :
    GTConvergesTo (ofTopologicalSpace t) x c ↔ Tendsto x atTop (@nhds X t c) := by
  rw [gtConvergesTo_iff_eventually, tendsto_atTop_nhds]
  simp only [isOpen_ofTopologicalSpace_iff]
  refine ⟨fun h U hcU hU ↦ h U hU hcU, fun h U hU hcU ↦ h U hcU hU⟩

/-- On an ordinary topological space, `IsGTClusterPt` agrees with `MapClusterPt c atTop x`. -/
theorem isGTClusterPt_ofTopologicalSpace_iff [t : TopologicalSpace X] {x : ℕ → X} {c : X} :
    IsGTClusterPt (ofTopologicalSpace t) x c ↔ @MapClusterPt X t ℕ c atTop x := by
  rw [isGTClusterPt_iff_frequently, mapClusterPt_iff_frequently]
  simp only [isOpen_ofTopologicalSpace_iff]
  constructor
  · intro h s hs
    obtain ⟨U, hUsub, hUopen, hcU⟩ := mem_nhds_iff.mp hs
    rw [Filter.frequently_atTop]
    intro k
    obtain ⟨n, hnk, hxn⟩ := h U hUopen hcU k
    exact ⟨n, hnk, hUsub hxn⟩
  · intro h U hU hcU k
    exact Filter.frequently_atTop.mp (h U (_root_.IsOpen.mem_nhds hU hcU)) k

end Convergence

end PaperLib.GeneralizedTopology
