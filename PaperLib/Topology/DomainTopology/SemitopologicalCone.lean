module

public import PaperLib.Topology.DomainTopology.Rudin
public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Order.ScottTopology

import Mathlib.Basic.ENNReal.Inv

/-!
# Cone Convexity, Semitopological Cones, and Almost-Open Addition

This module develops cone-convex sets (`TopologicalSpace.IsConeConvex`), the cone-convex hull
closure operator (`TopologicalSpace.coneConvexHull`), semitopological cones
(`TopologicalSpace.IsSemitopologicalCone`), topological cones
(`TopologicalSpace.IsTopologicalCone`), locally convex cones
(`TopologicalSpace.IsLocallyConvexCone`), locally convex compact cones
(`TopologicalSpace.IsLocallyConvexCompactCone`), and almost-open addition
(`TopologicalSpace.HasAlmostOpenAdd`) over `ℝ≥0`.

## Main declarations

- `TopologicalSpace.IsConeConvex`, `TopologicalSpace.isConeConvex_def`,
  `TopologicalSpace.isConeConvex_iff`: convexity under nonnegative combinations $a x + b y$ with
  $a + b = 1$ in an `ℝ≥0`-module, closed under `univ`, `∅`, `∩`, `⋂₀`, and `⋂`.
- `TopologicalSpace.coneConvexHull`, `TopologicalSpace.coneConvexHull_def`,
  `TopologicalSpace.isConeConvex_coneConvexHull`, `TopologicalSpace.subset_coneConvexHull`,
  `TopologicalSpace.coneConvexHull_minimal`, `TopologicalSpace.mem_coneConvexHull_iff_finset`:
  the smallest cone-convex superset and its `Finset` combination characterization.
- `TopologicalSpace.IsSemitopologicalCone`, `TopologicalSpace.isSemitopologicalCone_iff`,
  `TopologicalSpace.IsTopologicalCone`, `TopologicalSpace.isTopologicalCone_iff`,
  `TopologicalSpace.IsLocallyConvexCone`, `TopologicalSpace.isLocallyConvexCone_iff`,
  `TopologicalSpace.IsLocallyConvexCompactCone`,
  `TopologicalSpace.isLocallyConvexCompactCone_iff`,
  `TopologicalSpace.HasAlmostOpenAdd`, `TopologicalSpace.hasAlmostOpenAdd_iff`,
  `TopologicalSpace.mem_nhdsKer_image2_add_iff`.
- Positive and negative separating witnesses on `ℝ≥0`, `ℝ≥0∞` equipped with the Scott topology,
  and `ℝ`.
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace TopologicalSpace

section ConeConvex

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C]

/-- A subset $S$ of an $\mathbb{R}_{\ge 0}$-module $C$ is *cone-convex* if for all $x, y \in S$
and $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$, one has $a \cdot x + b \cdot y \in S$. -/
@[expose] def IsConeConvex (S : Set C) : Prop :=
  ∀ ⦃x : C⦄, x ∈ S → ∀ ⦃y : C⦄, y ∈ S → ∀ a b : ℝ≥0, a + b = 1 → a • x + b • y ∈ S

/-- Definitional formula for `TopologicalSpace.IsConeConvex`. -/
theorem isConeConvex_def (S : Set C) :
    IsConeConvex S =
      (∀ ⦃x : C⦄, x ∈ S → ∀ ⦃y : C⦄, y ∈ S → ∀ a b : ℝ≥0, a + b = 1 → a • x + b • y ∈ S) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsConeConvex`. -/
@[simp, grind =]
theorem isConeConvex_iff {S : Set C} :
    IsConeConvex S ↔
      ∀ ⦃x : C⦄, x ∈ S → ∀ ⦃y : C⦄, y ∈ S → ∀ a b : ℝ≥0, a + b = 1 → a • x + b • y ∈ S :=
  Iff.rfl

/-- `Set.univ` is cone-convex. -/
theorem isConeConvex_univ : IsConeConvex (Set.univ : Set C) :=
  fun _ _ _ _ _ _ _ ↦ trivial

/-- The empty set is cone-convex. -/
theorem isConeConvex_empty : IsConeConvex (∅ : Set C) :=
  fun _ hx ↦ hx.elim

/-- Any singleton `{x}` is cone-convex. -/
theorem isConeConvex_singleton (x : C) : IsConeConvex ({x} : Set C) := by
  rintro u rfl v rfl a b hab
  rw [mem_singleton_iff, ← add_smul, hab, one_smul]

/-- The intersection of two cone-convex sets is cone-convex. -/
theorem IsConeConvex.inter {S T : Set C} (hS : IsConeConvex S) (hT : IsConeConvex T) :
    IsConeConvex (S ∩ T) :=
  fun _ hx _ hy a b hab ↦ ⟨hS hx.1 hy.1 a b hab, hT hx.2 hy.2 a b hab⟩

/-- The intersection of an arbitrary family of cone-convex sets is cone-convex. -/
theorem isConeConvex_sInter {ℱ : Set (Set C)} (hℱ : ∀ S ∈ ℱ, IsConeConvex S) :
    IsConeConvex (⋂₀ ℱ) :=
  fun _ hx _ hy a b hab S hS ↦ hℱ S hS (hx S hS) (hy S hS) a b hab

/-- The indexed intersection of cone-convex sets is cone-convex. -/
theorem isConeConvex_iInter {ι : Sort*} {S : ι → Set C} (hS : ∀ i, IsConeConvex (S i)) :
    IsConeConvex (⋂ i, S i) :=
  fun _ hx _ hy a b hab ↦ mem_iInter.mpr fun i ↦
    hS i (mem_iInter.mp hx i) (mem_iInter.mp hy i) a b hab

/-- The *cone-convex hull* of a subset $S$ of an $\mathbb{R}_{\ge 0}$-module $C$, defined as the
intersection of all cone-convex supersets of $S$. -/
@[expose] def coneConvexHull (S : Set C) : Set C :=
  ⋂₀ {T : Set C | S ⊆ T ∧ IsConeConvex T}

/-- Definitional formula for `TopologicalSpace.coneConvexHull`. -/
theorem coneConvexHull_def (S : Set C) :
    coneConvexHull S = ⋂₀ {T : Set C | S ⊆ T ∧ IsConeConvex T} :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.coneConvexHull`. -/
@[simp, grind =]
theorem mem_coneConvexHull_iff {S : Set C} {x : C} :
    x ∈ coneConvexHull S ↔ ∀ T : Set C, S ⊆ T → IsConeConvex T → x ∈ T :=
  ⟨fun hx T hST hT ↦ hx T ⟨hST, hT⟩, fun h T hT ↦ h T hT.1 hT.2⟩

/-- Every subset is contained in its cone-convex hull. -/
theorem subset_coneConvexHull (S : Set C) : S ⊆ coneConvexHull S :=
  fun _ hx _ hT ↦ hT.1 hx

/-- The cone-convex hull of any subset is cone-convex. -/
theorem isConeConvex_coneConvexHull (S : Set C) : IsConeConvex (coneConvexHull S) :=
  isConeConvex_sInter fun _ hT ↦ hT.2

/-- The cone-convex hull of $S$ is the smallest cone-convex superset of $S$. -/
theorem coneConvexHull_minimal {S T : Set C} (hST : S ⊆ T) (hT : IsConeConvex T) :
    coneConvexHull S ⊆ T :=
  sInter_subset_of_mem ⟨hST, hT⟩

/-- A cone-convex set equals its own cone-convex hull. -/
theorem IsConeConvex.coneConvexHull_eq {S : Set C} (hS : IsConeConvex S) :
    coneConvexHull S = S :=
  Subset.antisymm (coneConvexHull_minimal Subset.rfl hS) (subset_coneConvexHull S)

/-- `coneConvexHull` is monotone. -/
theorem coneConvexHull_mono {S T : Set C} (hST : S ⊆ T) :
    coneConvexHull S ⊆ coneConvexHull T :=
  coneConvexHull_minimal (hST.trans (subset_coneConvexHull T)) (isConeConvex_coneConvexHull T)

/-- Finite linear combinations with nonnegative weights summing to `1` remain in any cone-convex
set. -/
theorem IsConeConvex.finset_sum_mem {ι : Type*} {S : Set C} (hS : IsConeConvex S)
    (t : Finset ι) {w : ι → ℝ≥0} {z : ι → C} (hw : ∑ i ∈ t, w i = 1)
    (hz : ∀ i ∈ t, z i ∈ S) :
    ∑ i ∈ t, w i • z i ∈ S := by
  classical
  induction t using Finset.induction_on generalizing w with
  | empty =>
    simp at hw
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw ⊢
    by_cases hw_rest : ∑ i ∈ s, w i = 0
    · have hw_i : ∀ i ∈ s, w i = 0 :=
        Finset.sum_eq_zero_iff.mp hw_rest
      have hwa : w a = 1 := by
        simpa [hw_rest] using hw
      have hsum_zero : ∑ i ∈ s, w i • z i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hw_i i hi]
      rw [hwa, one_smul, hsum_zero, add_zero]
      exact hz a (Finset.mem_insert_self a s)
    · let r : ℝ≥0 := ∑ i ∈ s, w i
      let z' : C := ∑ i ∈ s, (w i / r) • z i
      have hz'_mem : z' ∈ S := by
        refine ih (w := fun i ↦ w i / r) ?_ fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hw_rest
      have hcomb : w a • z a + r • z' ∈ S :=
        hS (hz a (Finset.mem_insert_self a s)) hz'_mem (w a) r hw
      have hrz' : r • z' = ∑ i ∈ s, w i • z i := by
        simp only [z', Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_cancel₀ _ hw_rest]
      simpa [hrz'] using hcomb

/-- A point belongs to `coneConvexHull S` if and only if it is a finite nonnegative combination
$\sum_{i \in t} w_i z_i$ with $z_i \in S$ and $\sum_{i \in t} w_i = 1$. -/
theorem mem_coneConvexHull_iff_finset {S : Set C} {x : C} :
    x ∈ coneConvexHull S ↔
      ∃ (t : Finset C), (↑t : Set C) ⊆ S ∧
        ∃ w : C → ℝ≥0, ∑ z ∈ t, w z = 1 ∧ x = ∑ z ∈ t, w z • z := by
  constructor
  · intro hx
    let T : Set C :=
      {y : C | ∃ (t : Finset C), (↑t : Set C) ⊆ S ∧
        ∃ w : C → ℝ≥0, ∑ z ∈ t, w z = 1 ∧ y = ∑ z ∈ t, w z • z}
    have hST : S ⊆ T := fun y hy ↦
      ⟨{y}, by simp [hy], fun _ ↦ 1, by simp, by simp⟩
    have hT : IsConeConvex T := by
      rintro u ⟨t₁, ht₁, w₁, hw₁, rfl⟩ v ⟨t₂, ht₂, w₂, hw₂, rfl⟩ a b hab
      classical
      refine ⟨t₁ ∪ t₂, ?_, fun z ↦
        a * (if z ∈ t₁ then w₁ z else 0) + b * (if z ∈ t₂ then w₂ z else 0), ?_, ?_⟩
      · simpa only [Finset.coe_union, union_subset_iff] using ⟨ht₁, ht₂⟩
      · have hsum1 : (∑ z ∈ t₁ ∪ t₂, if z ∈ t₁ then w₁ z else 0) = 1 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            (Finset.inter_eq_right.mpr Finset.subset_union_left)]
          exact hw₁
        have hsum2 : (∑ z ∈ t₁ ∪ t₂, if z ∈ t₂ then w₂ z else 0) = 1 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            (Finset.inter_eq_right.mpr Finset.subset_union_right)]
          exact hw₂
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hsum2, mul_one]
        exact hab
      · have h1 : (∑ z ∈ t₁ ∪ t₂, (if z ∈ t₁ then w₁ z else 0) • z) =
            ∑ z ∈ t₁, w₁ z • z := by
          have : (∑ z ∈ t₁ ∪ t₂, (if z ∈ t₁ then w₁ z else 0) • z) =
              ∑ z ∈ t₁ ∪ t₂, if z ∈ t₁ then w₁ z • z else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            split_ifs <;> simp
          rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            (Finset.inter_eq_right.mpr Finset.subset_union_left)]
        have h2 : (∑ z ∈ t₁ ∪ t₂, (if z ∈ t₂ then w₂ z else 0) • z) =
            ∑ z ∈ t₂, w₂ z • z := by
          have : (∑ z ∈ t₁ ∪ t₂, (if z ∈ t₂ then w₂ z else 0) • z) =
              ∑ z ∈ t₁ ∪ t₂, if z ∈ t₂ then w₂ z • z else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            split_ifs <;> simp
          rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            (Finset.inter_eq_right.mpr Finset.subset_union_right)]
        simp_rw [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, h1, h2]
    exact hx T ⟨hST, hT⟩
  · rintro ⟨t, htS, w, hw, rfl⟩
    exact (isConeConvex_coneConvexHull S).finset_sum_mem t hw fun z hz ↦
      subset_coneConvexHull S (htS hz)

end ConeConvex

section SemitopologicalCones

/-- A *semitopological cone* is a topological space $C$ equipped with an $\mathbb{R}_{\ge 0}$-module
structure such that addition is separately continuous (`SeparatelyContinuousAdd C`), scalar
multiplication by each fixed $a \in \mathbb{R}_{\ge 0}$ is continuous, and for each $x \in C$ the
orbit map $a \mapsto a \cdot x$ is continuous for the Scott topology on $\mathbb{R}_{\ge 0}$. -/
class IsSemitopologicalCone (C : Type*) [TopologicalSpace C] [AddCommMonoid C]
    [Module ℝ≥0 C] : Prop where
  /-- Addition is separately continuous in both arguments. -/
  separatelyContinuousAdd : SeparatelyContinuousAdd C
  /-- Multiplication by each fixed nonnegative scalar is continuous. -/
  continuous_const_smul : ∀ a : ℝ≥0, Continuous (fun x : C ↦ a • x)
  /-- Each orbit map `a ↦ a • x` is continuous from `Topology.WithScott NNReal`. -/
  continuous_smul_const : ∀ x : C, Continuous (fun a : Topology.WithScott ℝ≥0 ↦ a.ofScott • x)

attribute [instance] IsSemitopologicalCone.separatelyContinuousAdd

/-- Unfolding characterization for `TopologicalSpace.IsSemitopologicalCone`. -/
@[simp, grind =]
theorem isSemitopologicalCone_iff (C : Type*) [TopologicalSpace C] [AddCommMonoid C]
    [Module ℝ≥0 C] :
    IsSemitopologicalCone C ↔
      SeparatelyContinuousAdd C ∧
        (∀ a : ℝ≥0, Continuous (fun x : C ↦ a • x)) ∧
        (∀ x : C, Continuous (fun a : Topology.WithScott ℝ≥0 ↦ a.ofScott • x)) :=
  ⟨fun h ↦ ⟨h.separatelyContinuousAdd, h.continuous_const_smul, h.continuous_smul_const⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A *topological cone* is a topological space $C$ equipped with an $\mathbb{R}_{\ge 0}$-module
structure such that addition $C \times C \to C$ is jointly continuous and scalar multiplication
$\mathrm{WithScott}\,\mathbb{R}_{\ge 0} \times C \to C$ is jointly continuous. -/
class IsTopologicalCone (C : Type*) [TopologicalSpace C] [AddCommMonoid C] [Module ℝ≥0 C] :
    Prop where
  /-- Addition is jointly continuous on `C × C`. -/
  continuousAdd : ContinuousAdd C
  /-- Scalar multiplication is jointly continuous from `Topology.WithScott ℝ≥0 × C`. -/
  continuous_smul : Continuous (fun p : Topology.WithScott ℝ≥0 × C ↦ p.1.ofScott • p.2)

attribute [instance] IsTopologicalCone.continuousAdd

/-- Unfolding characterization for `TopologicalSpace.IsTopologicalCone`. -/
@[simp, grind =]
theorem isTopologicalCone_iff (C : Type*) [TopologicalSpace C] [AddCommMonoid C]
    [Module ℝ≥0 C] :
    IsTopologicalCone C ↔
      ContinuousAdd C ∧
        Continuous (fun p : Topology.WithScott ℝ≥0 × C ↦ p.1.ofScott • p.2) :=
  ⟨fun h ↦ ⟨h.continuousAdd, h.continuous_smul⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every topological cone is a semitopological cone. -/
instance (priority := 100) IsTopologicalCone.toIsSemitopologicalCone (C : Type*)
    [TopologicalSpace C] [AddCommMonoid C] [Module ℝ≥0 C] [IsTopologicalCone C] :
    IsSemitopologicalCone C where
  separatelyContinuousAdd := inferInstance
  continuous_const_smul a :=
    IsTopologicalCone.continuous_smul.comp
      (continuous_const.prodMk continuous_id : Continuous fun x : C ↦ (WithScott.toScott a, x))
  continuous_smul_const x :=
    IsTopologicalCone.continuous_smul.comp
      (continuous_id.prodMk continuous_const : Continuous fun a : Topology.WithScott ℝ≥0 ↦ (a, x))

/-- A *locally convex cone* (topological) is a semitopological cone in which every point admits a
neighborhood basis of open cone-convex neighborhoods. -/
class IsLocallyConvexCone (C : Type*) [TopologicalSpace C] [AddCommMonoid C]
    [Module ℝ≥0 C] : Prop extends IsSemitopologicalCone C where
  /-- Every open neighborhood of a point contains an open cone-convex neighborhood. -/
  exists_open_coneConvex_subset :
    ∀ ⦃x : C⦄ ⦃U : Set C⦄, IsOpen U → x ∈ U →
      ∃ V : Set C, IsOpen V ∧ IsConeConvex V ∧ x ∈ V ∧ V ⊆ U

/-- Unfolding characterization for `TopologicalSpace.IsLocallyConvexCone`. -/
@[simp, grind =]
theorem isLocallyConvexCone_iff (C : Type*) [TopologicalSpace C] [AddCommMonoid C]
    [Module ℝ≥0 C] :
    IsLocallyConvexCone C ↔
      IsSemitopologicalCone C ∧
        (∀ ⦃x : C⦄ ⦃U : Set C⦄, IsOpen U → x ∈ U →
          ∃ V : Set C, IsOpen V ∧ IsConeConvex V ∧ x ∈ V ∧ V ⊆ U) :=
  ⟨fun h ↦ ⟨h.toIsSemitopologicalCone, h.exists_open_coneConvex_subset⟩,
    fun ⟨_, h₂⟩ ↦ ⟨h₂⟩⟩

/-- A *locally convex compact cone* is a locally convex cone that is also locally compact. -/
class IsLocallyConvexCompactCone (C : Type*) [TopologicalSpace C] [AddCommMonoid C]
    [Module ℝ≥0 C] : Prop extends IsLocallyConvexCone C, LocallyCompactSpace C

/-- Unfolding characterization for `TopologicalSpace.IsLocallyConvexCompactCone`. -/
@[simp, grind =]
theorem isLocallyConvexCompactCone_iff (C : Type*) [TopologicalSpace C] [AddCommMonoid C]
    [Module ℝ≥0 C] :
    IsLocallyConvexCompactCone C ↔ IsLocallyConvexCone C ∧ LocallyCompactSpace C :=
  ⟨fun h ↦ ⟨h.toIsLocallyConvexCone, h.toLocallyCompactSpace⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- A topological additive monoid $C$ has *almost-open addition* if for all open sets
$U, V \subseteq C$, the upward saturation $\mathrm{nhdsKer}(U + V)$ of their pointwise sumset
$U + V = \{u + v \mid u \in U,\, v \in V\}$ is open in $C$. -/
class HasAlmostOpenAdd (C : Type*) [TopologicalSpace C] [Add C] : Prop where
  /-- Upward saturation of the sumset of two open sets is open. -/
  isOpen_nhdsKer_add :
    ∀ ⦃U V : Set C⦄, IsOpen U → IsOpen V → IsOpen (nhdsKer (Set.image2 (· + ·) U V))

/-- Unfolding characterization for `TopologicalSpace.HasAlmostOpenAdd`. -/
@[simp, grind =]
theorem hasAlmostOpenAdd_iff (C : Type*) [TopologicalSpace C] [Add C] :
    HasAlmostOpenAdd C ↔
      ∀ ⦃U V : Set C⦄, IsOpen U → IsOpen V → IsOpen (nhdsKer (Set.image2 (· + ·) U V)) :=
  ⟨fun h ↦ h.isOpen_nhdsKer_add, fun h ↦ ⟨h⟩⟩

/-- Pointwise characterization of membership in `nhdsKer (Set.image2 (· + ·) U V)`: a point `z`
belongs to `nhdsKer (U + V)` if and only if it specializes from some sum `u + v` with `u ∈ U` and
`v ∈ V` (in the sense `z ⤳ u + v`). -/
theorem mem_nhdsKer_image2_add_iff {C : Type*} [TopologicalSpace C] [Add C] {U V : Set C}
    {z : C} :
    z ∈ nhdsKer (Set.image2 (· + ·) U V) ↔ ∃ u ∈ U, ∃ v ∈ V, z ⤳ (u + v) := by
  rw [mem_nhdsKer_iff_specializes]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, hzw⟩
    exact ⟨u, hu, v, hv, hzw⟩
  · rintro ⟨u, hu, v, hv, hzw⟩
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, hzw⟩

/-- In a topological space with `HasAlmostOpenAdd`, the specialization-saturated sumset of two open
sets equals its own neighborhood kernel and is open. -/
theorem HasAlmostOpenAdd.isOpen_specialization_add {C : Type*} [TopologicalSpace C] [Add C]
    [HasAlmostOpenAdd C] {U V : Set C} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen {z : C | ∃ u ∈ U, ∃ v ∈ V, z ⤳ (u + v)} := by
  have heq : {z : C | ∃ u ∈ U, ∃ v ∈ V, z ⤳ (u + v)} = nhdsKer (Set.image2 (· + ·) U V) := by
    ext z
    exact mem_nhdsKer_image2_add_iff.symm
  rw [heq]
  exact HasAlmostOpenAdd.isOpen_nhdsKer_add hU hV

end SemitopologicalCones

section Witnesses

private lemma exists_gt_add_of_lt_add_ennreal {r : ℝ≥0} {a b : ℝ≥0∞}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : (r : ℝ≥0∞) < a + b) :
    ∃ r₁ r₂ : ℝ≥0, (r : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) + r₂ ∧ (r₁ : ℝ≥0∞) < a ∧ (r₂ : ℝ≥0∞) < b := by
  by_cases ha_top : a = ⊤
  · subst ha_top
    obtain ⟨r₂, -, hr₂b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hb)
    exact ⟨r, r₂, le_self_add, ENNReal.coe_lt_top, hr₂b⟩
  · by_cases hb_top : b = ⊤
    · subst hb_top
      obtain ⟨r₁, -, hr₁a⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr ha)
      exact ⟨r₁, r, le_add_self, hr₁a, ENNReal.coe_lt_top⟩
    · let a₀ : ℝ≥0 := a.toNNReal
      let b₀ : ℝ≥0 := b.toNNReal
      have haeq : (a₀ : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha_top
      have hbeq : (b₀ : ℝ≥0∞) = b := ENNReal.coe_toNNReal hb_top
      have hrab : r < a₀ + b₀ := by
        have : (r : ℝ≥0∞) < ((a₀ + b₀ : ℝ≥0) : ℝ≥0∞) := by
          simpa [ENNReal.coe_add, haeq, hbeq] using h
        exact ENNReal.coe_lt_coe.mp this
      have ha₀ : a₀ ≠ 0 := fun h0 ↦ ha (by rw [← haeq, h0, ENNReal.coe_zero])
      have hb₀ : b₀ ≠ 0 := fun h0 ↦ hb (by rw [← hbeq, h0, ENNReal.coe_zero])
      let δ : ℝ≥0 := (a₀ + b₀ - r) / 2
      have hδpos : 0 < δ := half_pos (tsub_pos_of_lt hrab)
      let ε₁ : ℝ≥0 := min (a₀ / 2) δ
      let ε₂ : ℝ≥0 := min (b₀ / 2) δ
      have hε₁pos : 0 < ε₁ := lt_min (half_pos (pos_iff_ne_zero.mpr ha₀)) hδpos
      have hε₂pos : 0 < ε₂ := lt_min (half_pos (pos_iff_ne_zero.mpr hb₀)) hδpos
      have hε₁le : ε₁ ≤ a₀ := (min_le_left _ _).trans (div_le_self zero_le (by norm_num))
      have hε₂le : ε₂ ≤ b₀ := (min_le_left _ _).trans (div_le_self zero_le (by norm_num))
      refine ⟨a₀ - ε₁, b₀ - ε₂, ?_, ?_, ?_⟩
      · norm_cast
        have hε₁δ : (ε₁ : ℝ) ≤ δ := NNReal.coe_le_coe.mpr (min_le_right _ _)
        have hε₂δ : (ε₂ : ℝ) ≤ δ := NNReal.coe_le_coe.mpr (min_le_right _ _)
        have h2δ : (δ : ℝ) + δ = (a₀ : ℝ) + b₀ - r := by
          have hsub : ((a₀ + b₀ - r : ℝ≥0) : ℝ) = (a₀ : ℝ) + b₀ - r := by
            rw [NNReal.coe_sub (le_of_lt hrab), NNReal.coe_add]
          have hdiv : (δ : ℝ) = ((a₀ + b₀ - r : ℝ≥0) : ℝ) / 2 := by simp [δ]
          linarith
        rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub hε₁le,
          NNReal.coe_sub hε₂le]
        linarith
      · rw [← haeq]
        exact ENNReal.coe_lt_coe.mpr (tsub_lt_self (pos_iff_ne_zero.mpr ha₀) hε₁pos)
      · rw [← hbeq]
        exact ENNReal.coe_lt_coe.mpr (tsub_lt_self (pos_iff_ne_zero.mpr hb₀) hε₂pos)

private lemma isOpen_Ioi_withScott_nnreal (r : ℝ≥0) :
    IsOpen {a : Topology.WithScott ℝ≥0 | r < a.ofScott} := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
  refine ⟨fun x y hxy hx ↦ lt_of_lt_of_le hx hxy, fun {d} _ _ _ a ha haU ↦ ?_⟩
  have ha' : r < Topology.WithScott.ofScott a := haU
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hnot
  have hle : Topology.WithScott.ofScott a ≤ r := ha.2 fun x hx ↦
    le_of_not_gt fun hx' ↦ hnot x ⟨hx, hx'⟩
  exact not_lt_of_ge hle ha'

/-- With the Scott topology on `ℝ≥0∞`, `ℝ≥0∞` forms a topological cone. -/
theorem isTopologicalCone_scott_ennreal :
    @IsTopologicalCone ℝ≥0∞ (Topology.scott ℝ≥0∞ Set.univ) _ _ := by
  let _ : TopologicalSpace ℝ≥0∞ := Topology.scott ℝ≥0∞ Set.univ
  have hScottENN : Topology.IsScott ℝ≥0∞ Set.univ := ⟨rfl⟩
  refine ⟨⟨?_⟩, ?_⟩
  · rw [continuous_def]
    rintro U hU
    rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ U |>.mp hU with rfl | ⟨c, hc⟩
    · exact isOpen_univ
    · rw [← hc, isOpen_prod_iff]
      intro x y hxy
      change (x + y) ∈ (Iic c)ᶜ at hxy
      rw [mem_compl_iff, mem_Iic, not_le] at hxy
      rcases eq_or_ne c ⊤ with rfl | hc_top
      · exact False.elim (not_top_lt hxy)
      · lift c to ℝ≥0 using hc_top
        by_cases hx0 : x = 0
        · subst hx0
          rw [zero_add] at hxy
          refine ⟨Set.univ, (Iic (c : ℝ≥0∞))ᶜ, isOpen_univ, isClosed_Iic.isOpen_compl,
            trivial, by simpa using hxy, ?_⟩
          rintro ⟨a, b⟩ ⟨-, hb⟩
          simp only [mem_preimage, mem_compl_iff, mem_Iic, not_le] at hb ⊢
          exact lt_of_lt_of_le hb le_add_self
        · by_cases hy0 : y = 0
          · subst hy0
            rw [add_zero] at hxy
            refine ⟨(Iic (c : ℝ≥0∞))ᶜ, Set.univ, isClosed_Iic.isOpen_compl, isOpen_univ,
              by simpa using hxy, trivial, ?_⟩
            rintro ⟨a, b⟩ ⟨ha, -⟩
            simp only [mem_preimage, mem_compl_iff, mem_Iic, not_le] at ha ⊢
            exact lt_of_lt_of_le ha le_self_add
          · obtain ⟨r₁, r₂, hrc, hr₁x, hr₂y⟩ := exists_gt_add_of_lt_add_ennreal hx0 hy0 hxy
            refine ⟨(Iic (r₁ : ℝ≥0∞))ᶜ, (Iic (r₂ : ℝ≥0∞))ᶜ, isClosed_Iic.isOpen_compl,
              isClosed_Iic.isOpen_compl, by simpa using hr₁x, by simpa using hr₂y, ?_⟩
            rintro ⟨a, b⟩ ⟨ha, hb⟩
            simp only [mem_preimage, mem_compl_iff, mem_Iic, not_le] at ha hb ⊢
            exact lt_of_le_of_lt hrc (ENNReal.add_lt_add ha hb)
  · rw [continuous_def]
    rintro U hU
    rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ U |>.mp hU with rfl | ⟨c, hc⟩
    · exact isOpen_univ
    · rw [← hc, isOpen_prod_iff]
      intro a x hax
      change (a.ofScott • x) ∈ (Iic c)ᶜ at hax
      rw [mem_compl_iff, mem_Iic, not_le] at hax
      rcases eq_or_ne c ⊤ with rfl | hc_top
      · exact False.elim (not_top_lt hax)
      · lift c to ℝ≥0 using hc_top
        have hax' : (c : ℝ≥0∞) < (a.ofScott : ℝ≥0∞) * x := by
          simpa [ENNReal.smul_def] using hax
        have ha_pos : 0 < a.ofScott := by
          by_contra ha0
          have ha_eq : a.ofScott = 0 := le_bot_iff.mp (not_lt.mp ha0)
          simp [ha_eq] at hax'
        have hx_pos : 0 < x := by
          by_contra hx0
          have hx_eq : x = 0 := le_bot_iff.mp (not_lt.mp hx0)
          simp [hx_eq] at hax'
        by_cases hc0 : c = 0
        · subst hc0
          refine ⟨{b : Topology.WithScott ℝ≥0 | 0 < b.ofScott}, (Iic (0 : ℝ≥0∞))ᶜ,
            isOpen_Ioi_withScott_nnreal 0, isClosed_Iic.isOpen_compl, ha_pos,
            by simpa using hx_pos, ?_⟩
          rintro ⟨b, y⟩ ⟨hb, hy⟩
          simp only [mem_preimage, mem_compl_iff, mem_Iic, not_le, ENNReal.smul_def,
            smul_eq_mul, ENNReal.coe_zero] at hy ⊢
          exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hb).ne' (ne_of_gt hy)
        · obtain ⟨r, hcr, hrx⟩ :
              ∃ r : ℝ≥0, (c : ℝ≥0∞) < (a.ofScott : ℝ≥0∞) * (r : ℝ≥0∞) ∧ (r : ℝ≥0∞) < x := by
            by_cases hx_top : x = ⊤
            · subst hx_top
              refine ⟨c / a.ofScott + 1, ?_, ENNReal.coe_lt_top⟩
              rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_div ha_pos.ne',
                mul_add, mul_one, ENNReal.mul_div_cancel (ENNReal.coe_pos.mpr ha_pos).ne'
                  ENNReal.coe_ne_top]
              exact ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.coe_pos.mpr ha_pos).ne'
            · have ha_ne0 : (a.ofScott : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr ha_pos).ne'
              have hdiv : (c / a.ofScott : ℝ≥0∞) < x := by
                rwa [ENNReal.div_lt_iff (Or.inl ha_ne0) (Or.inl ENNReal.coe_ne_top), mul_comm]
              obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdiv
              refine ⟨r, ?_, h2⟩
              rwa [ENNReal.div_lt_iff (Or.inl ha_ne0) (Or.inl ENNReal.coe_ne_top), mul_comm] at h1
          have hr_pos : 0 < r := by
            by_contra hr0
            have hreq : r = 0 := le_bot_iff.mp (not_lt.mp hr0)
            simp [hreq] at hcr
          have hc_div : c / r < a.ofScott := by
            rw [div_lt_iff₀ hr_pos, ← ENNReal.coe_lt_coe, ENNReal.coe_mul]
            exact hcr
          refine ⟨{b : Topology.WithScott ℝ≥0 | c / r < b.ofScott}, (Iic (r : ℝ≥0∞))ᶜ,
            isOpen_Ioi_withScott_nnreal (c / r), isClosed_Iic.isOpen_compl, hc_div,
            by simpa using hrx, ?_⟩
          rintro ⟨b, y⟩ ⟨hb, hy⟩
          simp only [mem_preimage, mem_compl_iff, mem_Iic, not_le, ENNReal.smul_def,
            smul_eq_mul] at hy ⊢
          have h1 : (c : ℝ≥0∞) < (b.ofScott : ℝ≥0∞) * r := by
            rw [mem_ofPred_eq, div_lt_iff₀ hr_pos] at hb
            have hcb : (c : ℝ≥0∞) < ((b.ofScott * r : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hb
            simpa [ENNReal.coe_mul] using hcb
          exact lt_of_lt_of_le h1 (mul_le_mul_right (le_of_lt hy) _)

/-- With the Scott topology on `ℝ≥0∞`, `ℝ≥0∞` is a locally convex compact cone. -/
theorem isLocallyConvexCompactCone_scott_ennreal :
    @IsLocallyConvexCompactCone ℝ≥0∞ (Topology.scott ℝ≥0∞ Set.univ) _ _ := by
  let _ : TopologicalSpace ℝ≥0∞ := Topology.scott ℝ≥0∞ Set.univ
  have hScottENN : Topology.IsScott ℝ≥0∞ Set.univ := ⟨rfl⟩
  have hsemi : IsSemitopologicalCone ℝ≥0∞ :=
    @IsTopologicalCone.toIsSemitopologicalCone ℝ≥0∞ (Topology.scott ℝ≥0∞ Set.univ) _ _
      isTopologicalCone_scott_ennreal
  have hlcc : IsLocallyConvexCone ℝ≥0∞ := by
    refine ⟨fun x U hU hxU ↦ ?_⟩
    refine ⟨U, hU, ?_, hxU, Subset.rfl⟩
    rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ U |>.mp hU with rfl | ⟨c, hc⟩
    · exact isConeConvex_univ
    · rw [← hc]
      intro u hu v hv a b hab hle
      simp only [mem_compl_iff, mem_Iic, not_le] at hu hv
      have hmin : c < a • u + b • v := by
        by_cases huv : u ≤ v
        · have hcu : c < u := hu
          have hadd : u ≤ a • u + b • v := by
            calc
              u = (a + b) • u := by rw [hab, one_smul]
              _ = a • u + b • u := add_smul a b u
              _ ≤ a • u + b • v :=
                add_le_add le_rfl (smul_le_smul_of_nonneg_left huv zero_le)
          exact lt_of_lt_of_le hcu hadd
        · have hvu : v ≤ u := le_of_not_ge huv
          have hcv : c < v := hv
          have hadd : v ≤ a • u + b • v := by
            calc
              v = (a + b) • v := by rw [hab, one_smul]
              _ = a • v + b • v := add_smul a b v
              _ ≤ a • u + b • v :=
                add_le_add (smul_le_smul_of_nonneg_left hvu zero_le) le_rfl
          exact lt_of_lt_of_le hcv hadd
      exact hmin.not_ge hle
  have hloc : LocallyCompactSpace ℝ≥0∞ := ⟨fun x N hN ↦ by
    obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
    rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ U |>.mp hUo with rfl | ⟨c, hc⟩
    · refine ⟨Set.univ, univ_mem, hUN, isCompact_of_finite_subcover fun {ι} V hVo hVcov ↦ ?_⟩
      obtain ⟨i₀, h0⟩ := mem_iUnion.mp (hVcov (mem_univ (0 : ℝ≥0∞)))
      rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ (V i₀) |>.mp (hVo i₀) with
        heq | ⟨a, ha⟩
      · exact ⟨{i₀}, fun y _ ↦ mem_biUnion (Finset.mem_singleton_self i₀) (heq ▸ mem_univ y)⟩
      · have h0' : (0 : ℝ≥0∞) ∈ (Iic a)ᶜ := ha ▸ h0
        simp at h0'
    · have hxc : c < x := by
        have hx' : x ∈ (Iic c)ᶜ := hc ▸ hxU
        simpa [mem_compl_iff, mem_Iic, not_le] using hx'
      obtain ⟨r, hcr, hrx⟩ := exists_between hxc
      have hIoi_sub : (Iic r)ᶜ ⊆ Ici r := fun y hy ↦ by
        simp only [mem_compl_iff, mem_Iic, not_le] at hy
        exact hy.le
      have hIci_nhds : Ici r ∈ 𝓝 x :=
        mem_of_superset (isClosed_Iic.isOpen_compl.mem_nhds (by simpa using hrx)) hIoi_sub
      have hIci_sub : Ici r ⊆ N := fun y hy ↦ hUN (by
        rw [← hc]
        simpa [mem_compl_iff, mem_Iic, not_le] using lt_of_lt_of_le hcr hy)
      refine ⟨Ici r, hIci_nhds, hIci_sub, isCompact_of_finite_subcover fun {ι} V hVo hVcov ↦ ?_⟩
      obtain ⟨i₀, hrV⟩ := mem_iUnion.mp (hVcov (self_mem_Ici : r ∈ Ici r))
      refine ⟨{i₀}, fun y hy ↦ mem_biUnion (Finset.mem_singleton_self i₀) ?_⟩
      exact (Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) (hVo i₀)) hy hrV⟩
  exact IsLocallyConvexCompactCone.mk (toIsLocallyConvexCone := hlcc) (toLocallyCompactSpace :=
    hloc)

/-- With the Scott topology on `ℝ≥0∞`, `ℝ≥0∞` has almost-open addition. -/
theorem hasAlmostOpenAdd_scott_ennreal :
    @HasAlmostOpenAdd ℝ≥0∞ (Topology.scott ℝ≥0∞ Set.univ) _ := by
  let _ : TopologicalSpace ℝ≥0∞ := Topology.scott ℝ≥0∞ Set.univ
  have hScottENN : Topology.IsScott ℝ≥0∞ Set.univ := ⟨rfl⟩
  refine ⟨fun U V hU hV ↦ ?_⟩
  have himg : Set.image2 (· + ·) U V = nhdsKer (Set.image2 (· + ·) U V) := by
    refine Subset.antisymm subset_nhdsKer ?_
    intro z hz
    obtain ⟨w, ⟨u, hu, v, hv, rfl⟩, hzw⟩ := mem_nhdsKer_iff_specializes.mp hz
    have hle : u + v ≤ z := by
      rwa [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic] at hzw
    rcases eq_or_ne z ⊤ with rfl | hz_top
    · refine ⟨⊤, Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU le_top hu, v, hv, ?_⟩
      simp
    · have hv_top : v ≠ ⊤ := fun hvtop ↦ by
        rw [hvtop, add_top] at hle
        exact hz_top (top_le_iff.mp hle)
      have huv_eq : (z - v) + v = z := tsub_add_cancel_of_le (le_trans le_add_self hle)
      have hu_le : u ≤ z - v := ENNReal.le_sub_of_add_le_right hv_top hle
      exact ⟨z - v, Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU hu_le hu, v, hv,
        huv_eq⟩
  rw [← himg]
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp
  · rcases V.eq_empty_or_nonempty with rfl | hVne
    · simp
    · rw [Topology.IsScott.isOpen_iff_Iic_compl_or_univ]
      rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ U |>.mp hU with rfl | ⟨a, ha⟩
      · rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ V |>.mp hV with rfl | ⟨b, hb⟩
        · refine Or.inl (eq_univ_of_forall fun z ↦ ⟨z, trivial, 0, trivial, add_zero z⟩)
        · refine Or.inr ⟨b, ?_⟩
          ext z
          simp only [mem_compl_iff, mem_Iic, not_le, mem_image2]
          constructor
          · intro hbz
            obtain ⟨v, hbv, hvb_lt⟩ := exists_between hbz
            have hvV : v ∈ V := by
              rw [← hb]
              simpa [mem_compl_iff, mem_Iic, not_le] using hbv
            rcases eq_or_ne z ⊤ with rfl | hz_top
            · exact ⟨⊤, trivial, v, hvV, top_add v⟩
            · exact ⟨z - v, trivial, v, hvV, tsub_add_cancel_of_le hvb_lt.le⟩
          · rintro ⟨u, -, v, hvV, rfl⟩
            have hbv : b < v := by
              rw [← hb] at hvV
              simpa [mem_compl_iff, mem_Iic, not_le] using hvV
            exact lt_of_lt_of_le hbv le_add_self
      · rcases Topology.IsScott.isOpen_iff_Iic_compl_or_univ V |>.mp hV with rfl | ⟨b, hb⟩
        · refine Or.inr ⟨a, ?_⟩
          ext z
          simp only [mem_compl_iff, mem_Iic, not_le, mem_image2]
          constructor
          · intro haz
            obtain ⟨u, hau, huz⟩ := exists_between haz
            have huU : u ∈ U := by
              rw [← ha]
              simpa [mem_compl_iff, mem_Iic, not_le] using hau
            rcases eq_or_ne z ⊤ with rfl | hz_top
            · exact ⟨u, huU, ⊤, trivial, add_top u⟩
            · exact ⟨u, huU, z - u, trivial, add_tsub_cancel_of_le huz.le⟩
          · rintro ⟨u, huU, v, -, rfl⟩
            have hau : a < u := by
              rw [← ha] at huU
              simpa [mem_compl_iff, mem_Iic, not_le] using huU
            exact lt_of_lt_of_le hau le_self_add
        · by_cases ha_top : a = ⊤
          · subst ha_top
            exfalso
            obtain ⟨u, huU⟩ := hUne
            rw [← ha] at huU
            simp at huU
          · by_cases hb_top : b = ⊤
            · subst hb_top
              exfalso
              obtain ⟨v, hvV⟩ := hVne
              rw [← hb] at hvV
              simp at hvV
            · refine Or.inr ⟨a + b, ?_⟩
              ext z
              simp only [mem_compl_iff, mem_Iic, not_le, mem_image2]
              constructor
              · intro habz
                rcases eq_or_ne z ⊤ with rfl | hz_top
                · obtain ⟨u, huU⟩ := hUne
                  obtain ⟨v, hvV⟩ := hVne
                  exact ⟨⊤, Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU le_top huU,
                    v, hvV, top_add v⟩
                · lift a to ℝ≥0 using ha_top
                  lift b to ℝ≥0 using hb_top
                  lift z to ℝ≥0 using hz_top
                  rw [← ENNReal.coe_add, ENNReal.coe_lt_coe] at habz
                  let δ : ℝ≥0 := (z - (a + b)) / 2
                  have hδpos : 0 < δ := half_pos (tsub_pos_of_lt habz)
                  have hau : a < a + δ := lt_add_of_pos_right a hδpos
                  have hbv : b < b + δ := lt_add_of_pos_right b hδpos
                  have hsum_lt : a + δ + (b + δ) = z := by
                    rw [← NNReal.coe_inj]
                    have h2δ : (δ : ℝ) + δ = (z : ℝ) - ((a : ℝ) + b) := by
                      have hsub : ((z - (a + b) : ℝ≥0) : ℝ) = (z : ℝ) - ((a : ℝ) + b) := by
                        rw [NNReal.coe_sub (le_of_lt habz), NNReal.coe_add]
                      have hdiv : (δ : ℝ) = ((z - (a + b) : ℝ≥0) : ℝ) / 2 := by simp [δ]
                      linarith
                    push_cast
                    linarith
                  refine ⟨((a + δ : ℝ≥0) : ℝ≥0∞), ?_, ((b + δ : ℝ≥0) : ℝ≥0∞), ?_, ?_⟩
                  · rw [← ha]
                    simpa [mem_compl_iff, mem_Iic, not_le] using ENNReal.coe_lt_coe.mpr hau
                  · rw [← hb]
                    simpa [mem_compl_iff, mem_Iic, not_le] using ENNReal.coe_lt_coe.mpr hbv
                  · exact_mod_cast hsum_lt
              · rintro ⟨u, huU, v, hvV, rfl⟩
                have hau : a < u := by
                  rw [← ha] at huU
                  simpa [mem_compl_iff, mem_Iic, not_le] using huU
                have hbv : b < v := by
                  rw [← hb] at hvV
                  simpa [mem_compl_iff, mem_Iic, not_le] using hvV
                exact ENNReal.add_lt_add hau hbv

/-- With the Scott topology on `ℝ≥0`, `ℝ≥0` forms a topological cone. -/
theorem isTopologicalCone_scott_nnreal :
    @IsTopologicalCone ℝ≥0 (Topology.scott ℝ≥0 Set.univ) _ _ := by
  have heq : Topology.scott ℝ≥0 Set.univ =
      TopologicalSpace.induced ((↑) : ℝ≥0 → ℝ≥0∞) (Topology.scott ℝ≥0∞ Set.univ) := by
    let tScottENN : TopologicalSpace ℝ≥0∞ := Topology.scott ℝ≥0∞ Set.univ
    have hIsScottENN : @Topology.IsScott ℝ≥0∞ Set.univ _ tScottENN := ⟨rfl⟩
    let tScottNN : TopologicalSpace ℝ≥0 := Topology.scott ℝ≥0 Set.univ
    have hIsScottNN : @Topology.IsScott ℝ≥0 Set.univ _ tScottNN := ⟨rfl⟩
    let tInf : TopologicalSpace ℝ≥0 :=
      TopologicalSpace.induced ((↑) : ℝ≥0 → ℝ≥0∞) tScottENN
    ext U
    constructor
    · intro hU
      have hU_up : IsUpperSet U :=
        @Topology.IsScott.isUpperSet_of_isOpen ℝ≥0 Set.univ _ tScottNN U hIsScottNN hU
      rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        ℝ≥0 Set.univ _ tScottNN U hIsScottNN] at hU
      change @IsOpen ℝ≥0 tInf U
      rw [@isOpen_induced_iff ℝ≥0 ℝ≥0∞ tScottENN U ((↑) : ℝ≥0 → ℝ≥0∞)]
      rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
      · refine ⟨∅, @isOpen_empty ℝ≥0∞ tScottENN, rfl⟩
      · by_cases hcompl : (Uᶜ : Set ℝ≥0).Nonempty
        · have hbdd : BddAbove Uᶜ := ⟨u₀, fun x hx ↦ le_of_not_ge fun hle ↦ hx (hU_up hle hu₀)⟩
          let a : ℝ≥0 := sSup Uᶜ
          have ha_not : a ∉ U := by
            intro haU
            rcases hU.2 trivial hcompl (isChain_of_trichotomous Uᶜ).directedOn
              (isLUB_csSup hcompl hbdd) haU with ⟨x, hxUc, hxU⟩
            exact hxUc hxU
          have hU_eq : U = Set.Ioi a := by
            ext x
            constructor
            · intro hxU
              exact lt_of_not_ge fun hle ↦ ha_not (hU_up hle hxU)
            · intro hax
              by_contra hxUc
              exact not_lt_of_ge (le_csSup hbdd hxUc) hax
          have hIic_open : @IsOpen ℝ≥0∞ tScottENN (Set.Iic (a : ℝ≥0∞))ᶜ :=
            (@Topology.IsScott.isOpen_iff_Iic_compl_or_univ ℝ≥0∞ _ tScottENN hIsScottENN
              (Set.Iic (a : ℝ≥0∞))ᶜ).mpr (Or.inr ⟨(a : ℝ≥0∞), rfl⟩)
          refine ⟨(Set.Iic (a : ℝ≥0∞))ᶜ, hIic_open, ?_⟩
          ext x
          rw [hU_eq]
          simp
        · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl
          subst hcompl
          exact ⟨Set.univ, @isOpen_univ ℝ≥0∞ tScottENN, rfl⟩
    · intro hU
      change @IsOpen ℝ≥0 tInf U at hU
      rw [@isOpen_induced_iff ℝ≥0 ℝ≥0∞ tScottENN U ((↑) : ℝ≥0 → ℝ≥0∞)] at hU
      obtain ⟨W, hWo, rfl⟩ := hU
      rcases (@Topology.IsScott.isOpen_iff_Iic_compl_or_univ ℝ≥0∞ _ tScottENN hIsScottENN W).mp
          hWo with rfl | ⟨c, hc⟩
      · exact @isOpen_univ ℝ≥0 tScottNN
      · rw [← hc]
        rcases eq_or_ne c ⊤ with rfl | hc_top
        · have hempty : ((↑) : ℝ≥0 → ℝ≥0∞) ⁻¹' (Iic ⊤)ᶜ = ∅ := by
            ext x
            simp
          rw [hempty]
          exact @isOpen_empty ℝ≥0 tScottNN
        · lift c to ℝ≥0 using hc_top
          have hpre : ((↑) : ℝ≥0 → ℝ≥0∞) ⁻¹' (Iic (c : ℝ≥0∞))ᶜ = Set.Ioi c := by
            ext x
            simp
          rw [hpre]
          change @IsOpen ℝ≥0 tScottNN (Set.Ioi c)
          rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
            ℝ≥0 Set.univ _ tScottNN (Set.Ioi c) hIsScottNN]
          refine ⟨fun x y hxy hx ↦ lt_of_lt_of_le hx hxy, fun {d} _ _ _ a ha haU ↦ ?_⟩
          by_contra hnot
          rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hnot
          exact not_lt_of_ge (ha.2 fun x hx ↦ le_of_not_gt fun hx' ↦ hnot x ⟨hx, hx'⟩) haU
  rw [heq]
  have hcone := isTopologicalCone_scott_ennreal
  let tScottENN : TopologicalSpace ℝ≥0∞ := Topology.scott ℝ≥0∞ Set.univ
  have hIsTopologicalConeENN : @IsTopologicalCone ℝ≥0∞ tScottENN _ _ := hcone
  let tInd : TopologicalSpace ℝ≥0 := TopologicalSpace.induced ((↑) : ℝ≥0 → ℝ≥0∞) tScottENN
  have hcontAddENN : @ContinuousAdd ℝ≥0∞ tScottENN _ := hIsTopologicalConeENN.continuousAdd
  refine @IsTopologicalCone.mk ℝ≥0 tInd _ _ ?_ ?_
  · refine @ContinuousAdd.mk ℝ≥0 tInd _ ?_
    rw [@continuous_induced_rng ℝ≥0 ℝ≥0∞ (ℝ≥0 × ℝ≥0)
      ((↑) : ℝ≥0 → ℝ≥0∞) (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2)
      tScottENN (@instTopologicalSpaceProd ℝ≥0 ℝ≥0 tInd tInd)]
    have hcomp : ((↑) : ℝ≥0 → ℝ≥0∞) ∘ (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) =
        fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ≥0∞) + (p.2 : ℝ≥0∞) :=
      funext fun p ↦ ENNReal.coe_add p.1 p.2
    rw [hcomp]
    have hc_dom : @Continuous ℝ≥0 ℝ≥0∞ tInd tScottENN ((↑) : ℝ≥0 → ℝ≥0∞) :=
      @continuous_induced_dom ℝ≥0 ℝ≥0∞ ((↑) : ℝ≥0 → ℝ≥0∞) tScottENN
    have hadd_enn : @Continuous (ℝ≥0∞ × ℝ≥0∞) ℝ≥0∞
        (@instTopologicalSpaceProd ℝ≥0∞ ℝ≥0∞ tScottENN tScottENN) tScottENN
        (fun q : ℝ≥0∞ × ℝ≥0∞ ↦ q.1 + q.2) :=
      @ContinuousAdd.continuous_add ℝ≥0∞ tScottENN _ hcontAddENN
    have hmap_add : @Continuous (ℝ≥0 × ℝ≥0) (ℝ≥0∞ × ℝ≥0∞)
        (@instTopologicalSpaceProd ℝ≥0 ℝ≥0 tInd tInd)
        (@instTopologicalSpaceProd ℝ≥0∞ ℝ≥0∞ tScottENN tScottENN)
        (fun p : ℝ≥0 × ℝ≥0 ↦ ((p.1 : ℝ≥0∞), (p.2 : ℝ≥0∞))) := by
      let _ : TopologicalSpace ℝ≥0 := tInd
      let _ : TopologicalSpace ℝ≥0∞ := tScottENN
      exact Continuous.prodMk
        ((@continuous_induced_dom ℝ≥0 ℝ≥0∞ ((↑) : ℝ≥0 → ℝ≥0∞) tScottENN).comp continuous_fst)
        ((@continuous_induced_dom ℝ≥0 ℝ≥0∞ ((↑) : ℝ≥0 → ℝ≥0∞) tScottENN).comp continuous_snd)
    exact hadd_enn.comp hmap_add
  · change @Continuous (Topology.WithScott ℝ≥0 × ℝ≥0) ℝ≥0
      (@instTopologicalSpaceProd (Topology.WithScott ℝ≥0) ℝ≥0 _ tInd) tInd
      (fun p : Topology.WithScott ℝ≥0 × ℝ≥0 ↦ p.1.ofScott • p.2)
    rw [@continuous_induced_rng ℝ≥0 ℝ≥0∞ (Topology.WithScott ℝ≥0 × ℝ≥0)
      ((↑) : ℝ≥0 → ℝ≥0∞) (fun p : Topology.WithScott ℝ≥0 × ℝ≥0 ↦ p.1.ofScott • p.2)
      tScottENN (@instTopologicalSpaceProd (Topology.WithScott ℝ≥0) ℝ≥0 _ tInd)]
    have hcomp : ((↑) : ℝ≥0 → ℝ≥0∞) ∘ (fun p : Topology.WithScott ℝ≥0 × ℝ≥0 ↦ p.1.ofScott • p.2) =
        fun p : Topology.WithScott ℝ≥0 × ℝ≥0 ↦ p.1.ofScott • (p.2 : ℝ≥0∞) := by
      funext p
      simp [ENNReal.smul_def, smul_eq_mul]
    rw [hcomp]
    have hc_dom : @Continuous ℝ≥0 ℝ≥0∞ tInd tScottENN ((↑) : ℝ≥0 → ℝ≥0∞) :=
      @continuous_induced_dom ℝ≥0 ℝ≥0∞ ((↑) : ℝ≥0 → ℝ≥0∞) tScottENN
    have hsmul_enn : @Continuous (Topology.WithScott ℝ≥0 × ℝ≥0∞) ℝ≥0∞
        (@instTopologicalSpaceProd (Topology.WithScott ℝ≥0) ℝ≥0∞
          Topology.WithScott.instTopologicalSpace tScottENN) tScottENN
        (fun q : Topology.WithScott ℝ≥0 × ℝ≥0∞ ↦ q.1.ofScott • q.2) :=
      @IsTopologicalCone.continuous_smul ℝ≥0∞ tScottENN _ _ hIsTopologicalConeENN
    have hmap_smul : @Continuous (Topology.WithScott ℝ≥0 × ℝ≥0) (Topology.WithScott ℝ≥0 × ℝ≥0∞)
        (@instTopologicalSpaceProd (Topology.WithScott ℝ≥0) ℝ≥0
          Topology.WithScott.instTopologicalSpace tInd)
        (@instTopologicalSpaceProd (Topology.WithScott ℝ≥0) ℝ≥0∞
          Topology.WithScott.instTopologicalSpace tScottENN)
        (fun p : Topology.WithScott ℝ≥0 × ℝ≥0 ↦ (p.1, (p.2 : ℝ≥0∞))) := by
      let _ : TopologicalSpace ℝ≥0 := tInd
      let _ : TopologicalSpace ℝ≥0∞ := tScottENN
      exact Continuous.prodMk continuous_fst (hc_dom.comp continuous_snd)
    exact hsmul_enn.comp hmap_smul

/-- With the Scott topology on `ℝ≥0`, `ℝ≥0` is a locally convex cone. -/
theorem isLocallyConvexCone_scott_nnreal :
    @IsLocallyConvexCone ℝ≥0 (Topology.scott ℝ≥0 Set.univ) _ _ := by
  let _ : TopologicalSpace ℝ≥0 := Topology.scott ℝ≥0 Set.univ
  have hScottNN : Topology.IsScott ℝ≥0 Set.univ := ⟨rfl⟩
  have hsemi : IsSemitopologicalCone ℝ≥0 :=
    @IsTopologicalCone.toIsSemitopologicalCone ℝ≥0 (Topology.scott ℝ≥0 Set.univ) _ _
      isTopologicalCone_scott_nnreal
  refine ⟨fun x U hU hxU ↦ ⟨U, hU, ?_, hxU, Subset.rfl⟩⟩
  intro u hu v hv a b hab
  have hU_up : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU
  by_cases huv : u ≤ v
  · exact hU_up (by
      calc
        u = (a + b) • u := by rw [hab, one_smul]
        _ = a • u + b • u := add_smul a b u
        _ ≤ a • u + b • v := add_le_add le_rfl (smul_le_smul_of_nonneg_left huv zero_le)) hu
  · exact hU_up (by
      calc
        v = (a + b) • v := by rw [hab, one_smul]
        _ = a • v + b • v := add_smul a b v
        _ ≤ a • u + b • v :=
          add_le_add (smul_le_smul_of_nonneg_left (le_of_not_ge huv) zero_le) le_rfl) hv

/-- Negative witness: the two-point subset `{0, 1} ⊆ ℝ≥0` is not cone-convex. -/
theorem not_isConeConvex_pair_nnreal : ¬ IsConeConvex ({(0 : ℝ≥0), 1} : Set ℝ≥0) := by
  intro h
  have hmem := h (x := (0 : ℝ≥0)) (Or.inl rfl) (y := (1 : ℝ≥0)) (Or.inr rfl)
    (1 / 2 : ℝ≥0) (1 / 2 : ℝ≥0) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h0 | h1
  · have : ((1 / 2 : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h0
    norm_num at this
  · have : ((1 / 2 : ℝ≥0) : ℝ) = 1 := congrArg NNReal.toReal h1
    norm_num at this

/-- Negative witness: `ℝ≥0` equipped with the Euclidean topology is not a semitopological cone in
the domain sense because scalar multiplication fails Scott-continuity on `WithScott ℝ≥0`. -/
theorem not_isSemitopologicalCone_euclidean_nnreal : ¬ IsSemitopologicalCone ℝ≥0 := by
  intro h
  have hcont : Continuous (fun a : Topology.WithScott ℝ≥0 ↦ a.ofScott • (1 : ℝ≥0)) :=
    h.continuous_smul_const 1
  have hopen : IsOpen ((fun a : Topology.WithScott ℝ≥0 ↦ a.ofScott • (1 : ℝ≥0)) ⁻¹' Set.Iio 1) :=
    isOpen_Iio.preimage hcont
  have hup : IsUpperSet
      (Topology.WithScott.ofScott ⁻¹'
        ((fun a : Topology.WithScott ℝ≥0 ↦ a.ofScott • (1 : ℝ≥0)) ⁻¹' Set.Iio 1)) :=
    @Topology.IsScott.isUpperSet_of_isOpen (Topology.WithScott ℝ≥0) Set.univ _ _ _ inferInstance
      hopen
  have h0mem : (0 : ℝ≥0) ∈
      Topology.WithScott.ofScott ⁻¹'
        ((fun a : Topology.WithScott ℝ≥0 ↦ a.ofScott • (1 : ℝ≥0)) ⁻¹' Set.Iio 1) := by
    simp only [smul_eq_mul, mul_one]
    exact zero_lt_one
  have h1mem := hup (zero_le : (0 : ℝ≥0) ≤ 1) h0mem
  simp only [smul_eq_mul, mul_one] at h1mem
  exact lt_irrefl (1 : ℝ≥0) h1mem

/-- Negative witness: `ℝ≥0` equipped with the Euclidean topology is not a topological cone. -/
theorem not_isTopologicalCone_euclidean_nnreal : ¬ IsTopologicalCone ℝ≥0 :=
  fun h ↦ not_isSemitopologicalCone_euclidean_nnreal
    (@IsTopologicalCone.toIsSemitopologicalCone ℝ≥0 _ _ _ h)

/-- `ℝ≥0` equipped with the Euclidean topology satisfies almost-open addition. -/
theorem hasAlmostOpenAdd_euclidean_nnreal : HasAlmostOpenAdd ℝ≥0 := by
  refine ⟨fun U V hU hV ↦ ?_⟩
  have hker : nhdsKer (Set.image2 (· + ·) U V) = Set.image2 (· + ·) U V := by
    ext z
    simp [mem_nhdsKer_iff_specializes]
  rw [hker, isOpen_iff_mem_nhds]
  rintro z ⟨u, hu, v, hv, rfl⟩
  rw [mem_nhds_iff]
  rcases eq_or_ne u 0 with rfl | hu0 <;> rcases eq_or_ne v 0 with rfl | hv0
  · obtain ⟨ε₁, hε₁, hUε₁⟩ := Metric.isOpen_iff.mp hU 0 hu
    refine ⟨Set.Iio (Real.toNNReal ε₁), ?_, isOpen_Iio, ?_⟩
    · intro x hx
      refine ⟨x, ?_, 0, hv, add_zero x⟩
      refine hUε₁ ?_
      simp only [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg x)]
      have hx_lt : (x : ℝ) < (Real.toNNReal ε₁ : ℝ) := NNReal.coe_lt_coe.mpr hx
      rwa [Real.coe_toNNReal _ hε₁.le] at hx_lt
    · simpa only [add_zero, mem_Iio] using Real.toNNReal_pos.mpr hε₁
  · obtain ⟨ε, hε, hVε⟩ := Metric.isOpen_iff.mp hV v hv
    refine ⟨{z : ℝ≥0 | dist z (0 + v) < ε}, ?_, Metric.isOpen_ball, by simpa using hε⟩
    intro z hz
    refine ⟨0, hu, z, hVε ?_, zero_add z⟩
    simpa [zero_add] using hz
  · obtain ⟨ε, hε, hUε⟩ := Metric.isOpen_iff.mp hU u hu
    refine ⟨{z : ℝ≥0 | dist z (u + 0) < ε}, ?_, Metric.isOpen_ball, by simpa using hε⟩
    intro z hz
    refine ⟨z, hUε ?_, 0, hv, add_zero z⟩
    simpa [add_zero] using hz
  · obtain ⟨ε, hε, hVε⟩ := Metric.isOpen_iff.mp hV v hv
    refine ⟨{z : ℝ≥0 | dist z (u + v) < min ε (v : ℝ)}, ?_, Metric.isOpen_ball, ?_⟩
    · intro z hz
      have hdist : |(z : ℝ) - ((u : ℝ) + v)| < min ε (v : ℝ) := by
        simpa [NNReal.dist_eq] using hz
      have hz_ge : (u : ℝ) < (z : ℝ) := by
        have : -min ε (v : ℝ) < (z : ℝ) - ((u : ℝ) + v) := (abs_lt.mp hdist).1
        have : -(v : ℝ) ≤ -min ε (v : ℝ) := neg_le_neg (min_le_right _ _)
        linarith
      refine ⟨u, hu, z - u, hVε ?_, add_tsub_cancel_of_le (NNReal.coe_le_coe.mp hz_ge.le)⟩
      rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_sub (NNReal.coe_le_coe.mp hz_ge.le)]
      have h1 : |(z : ℝ) - u - v| = |(z : ℝ) - ((u : ℝ) + v)| := by ring_nf
      rw [h1]
      exact lt_of_lt_of_le hdist (min_le_left _ _)
    · simpa using lt_min hε (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0))

/-- Negative witness: there exists a $T_1$ topology on `ℝ≥0` (obtained by isolating `1` in the
Euclidean topology) that fails almost-open addition, since `{1}` is open whereas
`nhdsKer ({1} + {1}) = {2}` is not open. -/
theorem not_hasAlmostOpenAdd_isolated_one_nnreal :
    ∃ t : TopologicalSpace ℝ≥0, @T1Space ℝ≥0 t ∧ ¬ @HasAlmostOpenAdd ℝ≥0 t _ := by
  let t : TopologicalSpace ℝ≥0 :=
    { IsOpen := fun U ↦ ∀ x ∈ U, x = 1 ∨ U ∈ @nhds ℝ≥0 inferInstance x
      isOpen_univ := fun _ _ ↦ Or.inr univ_mem
      isOpen_inter := fun U V hU hV x ⟨hxU, hxV⟩ ↦ by
        rcases eq_or_ne x 1 with rfl | hx1
        · exact Or.inl rfl
        · exact Or.inr (Filter.inter_mem ((hU x hxU).resolve_left hx1)
            ((hV x hxV).resolve_left hx1))
      isOpen_sUnion := fun 𝒮 h𝒮 x ⟨U, hU𝒮, hxU⟩ ↦ by
        rcases eq_or_ne x 1 with rfl | hx1
        · exact Or.inl rfl
        · exact Or.inr (Filter.mem_of_superset ((h𝒮 U hU𝒮 x hxU).resolve_left hx1)
            (subset_sUnion_of_mem hU𝒮)) }
  have ht1 : @T1Space ℝ≥0 t :=
    ⟨fun x ↦ (@isOpen_compl_iff ℝ≥0 {x} t).mp fun y hy ↦ by
      rcases eq_or_ne y 1 with rfl | hy1
      · exact Or.inl rfl
      · refine Or.inr (Metric.mem_nhds_iff.mpr ⟨dist y x, dist_pos.mpr hy, fun z hz hzx ↦ ?_⟩)
        rw [mem_singleton_iff.mp hzx, Metric.mem_ball, dist_comm] at hz
        exact lt_irrefl _ hz⟩
  refine ⟨t, ht1, fun h ↦ ?_⟩
  have h1o : t.IsOpen ({(1 : ℝ≥0)} : Set ℝ≥0) := fun y hy ↦ Or.inl (mem_singleton_iff.mp hy)
  have hker_open : t.IsOpen (@nhdsKer ℝ≥0 t (Set.image2 (· + ·) {1} {1})) :=
    @HasAlmostOpenAdd.isOpen_nhdsKer_add ℝ≥0 t _ h _ _ h1o h1o
  have hker_eq : @nhdsKer ℝ≥0 t (Set.image2 (· + ·) ({(1 : ℝ≥0)} : Set ℝ≥0) {1}) = {2} := by
    have himg : Set.image2 (· + ·) ({(1 : ℝ≥0)} : Set ℝ≥0) {1} = {2} := by
      ext z
      simp only [mem_image2, mem_singleton_iff, exists_eq_left, one_add_one_eq_two, eq_comm]
    rw [himg]
    ext z
    have := @mem_nhdsKer_singleton ℝ≥0 t z 2
    rw [this, @specializes_iff_eq ℝ≥0 t ht1, mem_singleton_iff]
  rw [hker_eq] at hker_open
  rcases hker_open 2 (mem_singleton 2) with h21 | h2nhds
  · norm_num at h21
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h2nhds
    let x : ℝ≥0 := 2 + Real.toNNReal (ε / 2)
    have hpos : 0 < ε / 2 := half_pos hε
    have hx_ball : x ∈ Metric.ball (2 : ℝ≥0) ε := by
      rw [Metric.mem_ball, NNReal.dist_eq]
      have hcoe : (x : ℝ) = 2 + ε / 2 := by simp [x, Real.coe_toNNReal _ hpos.le]
      rw [hcoe, NNReal.coe_ofNat, add_sub_cancel_left, abs_of_pos hpos]
      linarith
    have hx2 : x = 2 := mem_singleton_iff.mp (hball hx_ball)
    have hcoe : (x : ℝ) = 2 + ε / 2 := by simp [x, Real.coe_toNNReal _ hpos.le]
    have hx2' : (x : ℝ) = 2 := by simpa using congrArg NNReal.toReal hx2
    linarith

end Witnesses

end TopologicalSpace
