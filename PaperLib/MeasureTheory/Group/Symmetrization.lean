module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Topology.Algebra.MulAction

/-!
# Group-Invariant Function Spaces and Symmetrization Operators

This module develops a general measure-theoretic and topological framework for group-invariant
function spaces, topological closure permanence, maximal invariant subgroups, partial
symmetrization operators $S_\rho$, and compact Haar symmetrization projections $S_G$ with
orthogonal $L^2(\mu)$ decompositions.

Given a group action of `G` on `X`, a function `f : X → Y` is pointwise `G`-invariant
(`MeasureTheory.IsGroupInvariantFun G f`) if `f (g • x) = f x` for all `g : G` and `x : X`, and
pointwise `H`-invariant for a subgroup `H : Subgroup G`
(`MeasureTheory.IsSubgroupInvariantFun H f`) if `f (g • x) = f x` for all `g ∈ H` and `x : X`.
Almost-everywhere counterparts (`MeasureTheory.IsAeGroupInvariantFun`,
`MeasureTheory.IsAeSubgroupInvariantFun`) assert agreement $\mu$-almost everywhere with a
pointwise invariant representative. Under a continuous action of a topological group `G` on `X`
and a Hausdorff codomain `Y`, every continuous function invariant under `H` is automatically
invariant under `H.topologicalClosure`, and for an open-positive measure `μ` whose `H`-translates
are quasi-measure-preserving, $\mu$-a.e. `H`-invariance coincides with pointwise
`H.topologicalClosure`-invariance. Every function admits a unique maximal invariant subgroup
`Subgroup.maximalInvariantSubgroup G f`, which is closed whenever `f` is continuous and the action
is continuous.

For a probability measure `ρ` on `G`, the partial symmetrization operator
$(S_\rho f)(x) = \int_G f(g \cdot x) \, d\rho(g)$ (`MeasureTheory.partialSymmetrization`) is
linear, fixes invariant functions, contracts the supremum norm unconditionally, and contracts
$L^2(\mu)$ whenever $\mu$ is $G$-invariant (`SMulInvariantMeasure G X μ`). When `ν` is a
right-invariant Haar probability measure on `G`, the compact symmetrization operator
`MeasureTheory.compactSymmetrization ν` is an idempotent projection onto `G`-invariant functions
that absorbs any left partial symmetrization (`S_G (S_ρ f) = S_G f`, including finite discrete
averages) and yields an orthogonal Pythagorean decomposition
$\int f^2 \, d\mu = \int (S_G f)^2 \, d\mu + \int (f_G^\perp)^2 \, d\mu$ into symmetric and
anti-symmetric components (`MeasureTheory.antiSymmPart`, `MeasureTheory.IsGroupAntiSymmetric`).

## Main declarations

- `MeasureTheory.IsGroupInvariantFun`, `MeasureTheory.IsSubgroupInvariantFun`,
  `MeasureTheory.IsAeGroupInvariantFun`, `MeasureTheory.IsAeSubgroupInvariantFun`,
  `MeasureTheory.invariantFunSet`, `MeasureTheory.aeInvariantFunSet`: pointwise and
  almost-everywhere group- and subgroup-invariance predicates and invariant function subsets.
- `MeasureTheory.isSubgroupInvariantFun_topologicalClosure_iff`,
  `MeasureTheory.isAeSubgroupInvariantFun_iff_isSubgroupInvariantFun`,
  `MeasureTheory.isAeSubgroupInvariantFun_topologicalClosure_iff`: topological closure permanence
  and continuous a.e.-to-pointwise rigidity for open-positive measures.
- `Subgroup.maximalInvariantSubgroup`, `Subgroup.mem_maximalInvariantSubgroup_iff`,
  `Subgroup.isSubgroupInvariantFun_maximalInvariantSubgroup`,
  `Subgroup.le_maximalInvariantSubgroup_iff`, `Subgroup.isClosed_maximalInvariantSubgroup`,
  `Subgroup.maximalInvariantSubgroup_eq_topologicalClosure_sSup`: unique maximal invariant subgroup
  and its closedness under continuous actions.
- `MeasureTheory.partialSymmetrization`, `MeasureTheory.partialSymmetrization_add`,
  `MeasureTheory.partialSymmetrization_smul`, `MeasureTheory.partialSymmetrization_const`,
  `MeasureTheory.partialSymmetrization_eq_self_of_isGroupInvariantFun`,
  `MeasureTheory.abs_partialSymmetrization_le`,
  `MeasureTheory.integral_sq_partialSymmetrization_le`,
  `MeasureTheory.integral_sq_partialSymmetrization_sub_le`: partial symmetrization operator
  $S_\rho$ with linearity, $L^\infty$ contraction, and $L^2(\mu)$ contraction.
- `MeasureTheory.compactSymmetrization`, `MeasureTheory.antiSymmPart`,
  `MeasureTheory.IsGroupAntiSymmetric`, `MeasureTheory.isGroupInvariantFun_compactSymmetrization`,
  `MeasureTheory.compactSymmetrization_idem`,
  `MeasureTheory.compactSymmetrization_partialSymmetrization`,
  `MeasureTheory.compactSymmetrization_discreteAvg`,
  `MeasureTheory.isGroupAntiSymmetric_antiSymmPart`,
  `MeasureTheory.integral_mul_compactSymmetrization_antiSymmPart_eq_zero`,
  `MeasureTheory.integral_sq_eq_integral_sq_compactSymmetrization_add_antiSymmPart`:
  compact Haar symmetrization projection, absorption of partial and discrete averages, and
  orthogonal $L^2(\mu)$ Pythagorean decomposition.
- `MeasureTheory.exists_isGroupInvariantFun_and_not`,
  `MeasureTheory.exists_isSubgroupInvariantFun_and_not`,
  `MeasureTheory.exists_isGroupAntiSymmetric_and_not`: positive and negative separation witnesses
  on the nontrivial carrier `ℤˣ` acting on `ℝ`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MeasureTheory

/-! ### 1. Group- and Subgroup-Invariant Function Predicates -/

section InvariantPredicates

/-- A function `f : X → Y` is pointwise `G`-invariant if `f (g • x) = f x` for all `g : G` and
`x : X`. -/
def IsGroupInvariantFun (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) : Prop :=
  ∀ g : G, ∀ x : X, f (g • x) = f x

lemma isGroupInvariantFun_def (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) :
    IsGroupInvariantFun G f = (∀ g : G, ∀ x : X, f (g • x) = f x) := rfl

@[simp, grind =]
lemma isGroupInvariantFun_iff (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) :
    IsGroupInvariantFun G f ↔ ∀ g : G, ∀ x : X, f (g • x) = f x := Iff.rfl

lemma IsGroupInvariantFun.apply {G X Y : Type*} [SMul G X] {f : X → Y}
    (hf : IsGroupInvariantFun G f) (g : G) (x : X) : f (g • x) = f x :=
  hf g x

lemma isGroupInvariantFun_const (G : Type*) {X Y : Type*} [SMul G X] (c : Y) :
    IsGroupInvariantFun G (fun _ : X ↦ c) :=
  fun _ _ ↦ rfl

lemma IsGroupInvariantFun.comp {G X Y Z : Type*} [SMul G X] {f : X → Y}
    (hf : IsGroupInvariantFun G f) (h : Y → Z) : IsGroupInvariantFun G (h ∘ f) :=
  fun g x ↦ congrArg h (hf g x)

lemma IsGroupInvariantFun.add {G X Y : Type*} [SMul G X] [Add Y] {f₁ f₂ : X → Y}
    (hf₁ : IsGroupInvariantFun G f₁) (hf₂ : IsGroupInvariantFun G f₂) :
    IsGroupInvariantFun G (f₁ + f₂) :=
  fun g x ↦ by simp [Pi.add_apply, hf₁ g x, hf₂ g x]

lemma IsGroupInvariantFun.sub {G X Y : Type*} [SMul G X] [Sub Y] {f₁ f₂ : X → Y}
    (hf₁ : IsGroupInvariantFun G f₁) (hf₂ : IsGroupInvariantFun G f₂) :
    IsGroupInvariantFun G (f₁ - f₂) :=
  fun g x ↦ by simp [Pi.sub_apply, hf₁ g x, hf₂ g x]

lemma IsGroupInvariantFun.neg {G X Y : Type*} [SMul G X] [Neg Y] {f : X → Y}
    (hf : IsGroupInvariantFun G f) : IsGroupInvariantFun G (-f) :=
  fun g x ↦ by simp [Pi.neg_apply, hf g x]

lemma IsGroupInvariantFun.smul {R G X Y : Type*} [SMul G X] [SMul R Y] {f : X → Y}
    (c : R) (hf : IsGroupInvariantFun G f) : IsGroupInvariantFun G (c • f) :=
  fun g x ↦ by simp [Pi.smul_apply, hf g x]

lemma IsGroupInvariantFun.mul {G X Y : Type*} [SMul G X] [Mul Y] {f₁ f₂ : X → Y}
    (hf₁ : IsGroupInvariantFun G f₁) (hf₂ : IsGroupInvariantFun G f₂) :
    IsGroupInvariantFun G (f₁ * f₂) :=
  fun g x ↦ by simp [Pi.mul_apply, hf₁ g x, hf₂ g x]

/-- A function `f : X → Y` is pointwise `H`-invariant for a subgroup `H : Subgroup G` if
`f (g • x) = f x` for all `g ∈ H` and `x : X`. -/
def IsSubgroupInvariantFun {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (f : X → Y) : Prop :=
  ∀ g ∈ H, ∀ x : X, f (g • x) = f x

lemma isSubgroupInvariantFun_def {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (f : X → Y) :
    IsSubgroupInvariantFun H f = (∀ g ∈ H, ∀ x : X, f (g • x) = f x) := rfl

@[simp, grind =]
lemma isSubgroupInvariantFun_iff {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (f : X → Y) :
    IsSubgroupInvariantFun H f ↔ ∀ g ∈ H, ∀ x : X, f (g • x) = f x := Iff.rfl

lemma isSubgroupInvariantFun_iff_isGroupInvariantFun {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (f : X → Y) :
    IsSubgroupInvariantFun H f ↔ IsGroupInvariantFun H f :=
  ⟨fun h g x ↦ h g.1 g.2 x, fun h g hg x ↦ h ⟨g, hg⟩ x⟩

lemma isSubgroupInvariantFun_bot {G X Y : Type*} [Group G] [MulAction G X] (f : X → Y) :
    IsSubgroupInvariantFun (⊥ : Subgroup G) f := by
  intro g hg x
  rw [Subgroup.mem_bot.mp hg, one_smul]

lemma isSubgroupInvariantFun_top_iff {G X Y : Type*} [Group G] [MulAction G X] (f : X → Y) :
    IsSubgroupInvariantFun (⊤ : Subgroup G) f ↔ IsGroupInvariantFun G f :=
  ⟨fun h g x ↦ h g (Subgroup.mem_top g) x, fun h g _ x ↦ h g x⟩

lemma IsSubgroupInvariantFun.mono {G X Y : Type*} [Group G] [MulAction G X]
    {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) {f : X → Y}
    (hf : IsSubgroupInvariantFun H₂ f) : IsSubgroupInvariantFun H₁ f :=
  fun g hg x ↦ hf g (hle hg) x

lemma isSubgroupInvariantFun_const {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (c : Y) : IsSubgroupInvariantFun H (fun _ : X ↦ c) :=
  fun _ _ _ ↦ rfl

lemma IsSubgroupInvariantFun.comp {G X Y Z : Type*} [Group G] [MulAction G X]
    {H : Subgroup G} {f : X → Y} (hf : IsSubgroupInvariantFun H f) (h : Y → Z) :
    IsSubgroupInvariantFun H (h ∘ f) :=
  fun g hg x ↦ congrArg h (hf g hg x)

lemma IsSubgroupInvariantFun.add {G X Y : Type*} [Group G] [MulAction G X] [Add Y]
    {H : Subgroup G} {f₁ f₂ : X → Y}
    (hf₁ : IsSubgroupInvariantFun H f₁) (hf₂ : IsSubgroupInvariantFun H f₂) :
    IsSubgroupInvariantFun H (f₁ + f₂) :=
  fun g hg x ↦ by simp [Pi.add_apply, hf₁ g hg x, hf₂ g hg x]

lemma IsSubgroupInvariantFun.smul {R G X Y : Type*} [Group G] [MulAction G X] [SMul R Y]
    {H : Subgroup G} {f : X → Y} (c : R) (hf : IsSubgroupInvariantFun H f) :
    IsSubgroupInvariantFun H (c • f) :=
  fun g hg x ↦ by simp [Pi.smul_apply, hf g hg x]

/-- A function `f : X → Y` is `μ`-almost-everywhere `G`-invariant if it agrees `μ`-almost
everywhere with some pointwise `G`-invariant function `f₀ : X → Y`. -/
def IsAeGroupInvariantFun (G : Type*) {X Y : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (f : X → Y) : Prop :=
  ∃ f₀ : X → Y, f =ᵐ[μ] f₀ ∧ IsGroupInvariantFun G f₀

lemma isAeGroupInvariantFun_def (G : Type*) {X Y : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (f : X → Y) :
    IsAeGroupInvariantFun G μ f = (∃ f₀ : X → Y, f =ᵐ[μ] f₀ ∧ IsGroupInvariantFun G f₀) := rfl

@[simp, grind =]
lemma isAeGroupInvariantFun_iff (G : Type*) {X Y : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) (f : X → Y) :
    IsAeGroupInvariantFun G μ f ↔ ∃ f₀ : X → Y, f =ᵐ[μ] f₀ ∧ IsGroupInvariantFun G f₀ := Iff.rfl

lemma IsGroupInvariantFun.isAeGroupInvariantFun {G X Y : Type*} [SMul G X] [MeasurableSpace X]
    (μ : Measure X) {f : X → Y} (hf : IsGroupInvariantFun G f) :
    IsAeGroupInvariantFun G μ f :=
  ⟨f, EventuallyEq.rfl, hf⟩

lemma IsAeGroupInvariantFun.congr_ae {G X Y : Type*} [SMul G X] [MeasurableSpace X]
    {μ : Measure X} {f₁ f₂ : X → Y} (h : f₁ =ᵐ[μ] f₂)
    (hf₁ : IsAeGroupInvariantFun G μ f₁) : IsAeGroupInvariantFun G μ f₂ := by
  rcases hf₁ with ⟨f₀, h₁₀, hf₀⟩
  exact ⟨f₀, h.symm.trans h₁₀, hf₀⟩

/-- A function `f : X → Y` is `μ`-almost-everywhere `H`-invariant for a subgroup `H : Subgroup G`
if it agrees `μ`-almost everywhere with some pointwise `H`-invariant function `f₀ : X → Y`. -/
def IsAeSubgroupInvariantFun {G X Y : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (H : Subgroup G) (f : X → Y) : Prop :=
  ∃ f₀ : X → Y, f =ᵐ[μ] f₀ ∧ IsSubgroupInvariantFun H f₀

lemma isAeSubgroupInvariantFun_def {G X Y : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (H : Subgroup G) (f : X → Y) :
    IsAeSubgroupInvariantFun μ H f =
      (∃ f₀ : X → Y, f =ᵐ[μ] f₀ ∧ IsSubgroupInvariantFun H f₀) := rfl

@[simp, grind =]
lemma isAeSubgroupInvariantFun_iff {G X Y : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (H : Subgroup G) (f : X → Y) :
    IsAeSubgroupInvariantFun μ H f ↔
      ∃ f₀ : X → Y, f =ᵐ[μ] f₀ ∧ IsSubgroupInvariantFun H f₀ := Iff.rfl

lemma isAeSubgroupInvariantFun_iff_isAeGroupInvariantFun {G X Y : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (H : Subgroup G) (f : X → Y) :
    IsAeSubgroupInvariantFun μ H f ↔ IsAeGroupInvariantFun H μ f := by
  simp only [isAeSubgroupInvariantFun_iff, isAeGroupInvariantFun_iff,
    isSubgroupInvariantFun_iff_isGroupInvariantFun]

lemma IsSubgroupInvariantFun.isAeSubgroupInvariantFun {G X Y : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) {H : Subgroup G} {f : X → Y}
    (hf : IsSubgroupInvariantFun H f) : IsAeSubgroupInvariantFun μ H f :=
  ⟨f, EventuallyEq.rfl, hf⟩

lemma IsAeSubgroupInvariantFun.mono {G X Y : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] {μ : Measure X} {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂)
    {f : X → Y} (hf : IsAeSubgroupInvariantFun μ H₂ f) :
    IsAeSubgroupInvariantFun μ H₁ f := by
  rcases hf with ⟨f₀, hEq, hf₀⟩
  exact ⟨f₀, hEq, hf₀.mono hle⟩

lemma IsAeSubgroupInvariantFun.congr_ae {G X Y : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] {μ : Measure X} {H : Subgroup G} {f₁ f₂ : X → Y}
    (h : f₁ =ᵐ[μ] f₂) (hf₁ : IsAeSubgroupInvariantFun μ H f₁) :
    IsAeSubgroupInvariantFun μ H f₂ := by
  rcases hf₁ with ⟨f₀, h₁₀, hf₀⟩
  exact ⟨f₀, h.symm.trans h₁₀, hf₀⟩

/-- The subset of pointwise `H`-invariant functions within a function class `ℱ`. -/
def invariantFunSet {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (ℱ : Set (X → Y)) : Set (X → Y) :=
  {f ∈ ℱ | IsSubgroupInvariantFun H f}

lemma invariantFunSet_def {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (ℱ : Set (X → Y)) :
    invariantFunSet H ℱ = {f ∈ ℱ | IsSubgroupInvariantFun H f} := rfl

@[simp, grind =]
lemma mem_invariantFunSet_iff {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (ℱ : Set (X → Y)) (f : X → Y) :
    f ∈ invariantFunSet H ℱ ↔ f ∈ ℱ ∧ IsSubgroupInvariantFun H f := Iff.rfl

/-- The subset of `μ`-almost-everywhere `H`-invariant functions within a function class `ℱ`. -/
def aeInvariantFunSet {G X Y : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (H : Subgroup G) (ℱ : Set (X → Y)) : Set (X → Y) :=
  {f ∈ ℱ | IsAeSubgroupInvariantFun μ H f}

lemma aeInvariantFunSet_def {G X Y : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (H : Subgroup G) (ℱ : Set (X → Y)) :
    aeInvariantFunSet μ H ℱ = {f ∈ ℱ | IsAeSubgroupInvariantFun μ H f} := rfl

@[simp, grind =]
lemma mem_aeInvariantFunSet_iff {G X Y : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (H : Subgroup G) (ℱ : Set (X → Y)) (f : X → Y) :
    f ∈ aeInvariantFunSet μ H ℱ ↔ f ∈ ℱ ∧ IsAeSubgroupInvariantFun μ H f := Iff.rfl

lemma invariantFunSet_subset_aeInvariantFunSet {G X Y : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (H : Subgroup G) (ℱ : Set (X → Y)) :
    invariantFunSet H ℱ ⊆ aeInvariantFunSet μ H ℱ :=
  fun _ hf ↦ ⟨hf.1, hf.2.isAeSubgroupInvariantFun μ⟩

end InvariantPredicates

end MeasureTheory

/-! ### 2. Maximal Invariant Subgroup -/

namespace Subgroup

/-- The unique maximal subgroup of `G` under which `f : X → Y` is pointwise invariant:
`{g : G | ∀ x : X, f (g • x) = f x}`. -/
def maximalInvariantSubgroup (G : Type*) {X Y : Type*} [Group G] [MulAction G X]
    (f : X → Y) : Subgroup G where
  carrier := {g : G | ∀ x : X, f (g • x) = f x}
  mul_mem' {a b} ha hb x := by rw [mul_smul, ha, hb]
  one_mem' x := by rw [one_smul]
  inv_mem' {a} ha x := by
    have h := ha (a⁻¹ • x)
    rw [smul_inv_smul] at h
    exact h.symm

lemma maximalInvariantSubgroup_def (G : Type*) {X Y : Type*} [Group G] [MulAction G X]
    (f : X → Y) :
    (maximalInvariantSubgroup G f : Set G) = {g : G | ∀ x : X, f (g • x) = f x} := rfl

@[simp, grind =]
lemma mem_maximalInvariantSubgroup_iff {G X Y : Type*} [Group G] [MulAction G X]
    (f : X → Y) (g : G) :
    g ∈ maximalInvariantSubgroup G f ↔ ∀ x : X, f (g • x) = f x := Iff.rfl

/-- Every function `f` is pointwise invariant under its `maximalInvariantSubgroup G f`. -/
theorem isSubgroupInvariantFun_maximalInvariantSubgroup (G : Type*) {X Y : Type*}
    [Group G] [MulAction G X] (f : X → Y) :
    MeasureTheory.IsSubgroupInvariantFun (maximalInvariantSubgroup G f) f :=
  fun _ hg x ↦ hg x

/-- A subgroup `H ≤ G` leaves `f` invariant if and only if `H ≤ maximalInvariantSubgroup G f`. -/
@[simp, grind =]
theorem le_maximalInvariantSubgroup_iff {G X Y : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (f : X → Y) :
    H ≤ maximalInvariantSubgroup G f ↔ MeasureTheory.IsSubgroupInvariantFun H f := Iff.rfl

/-- The maximal invariant subgroup equals the supremum of all subgroups leaving `f` invariant. -/
theorem maximalInvariantSubgroup_eq_sSup (G : Type*) {X Y : Type*} [Group G] [MulAction G X]
    (f : X → Y) :
    maximalInvariantSubgroup G f =
      sSup {H : Subgroup G | MeasureTheory.IsSubgroupInvariantFun H f} := by
  apply le_antisymm
  · exact le_sSup (isSubgroupInvariantFun_maximalInvariantSubgroup G f)
  · exact sSup_le fun H hH ↦ (le_maximalInvariantSubgroup_iff H f).mpr hH

/-- Under a continuous action of `G` on `X` and a Hausdorff codomain `Y`, the maximal invariant
subgroup of a continuous function `f : X → Y` is closed in `G`. -/
theorem isClosed_maximalInvariantSubgroup {G X Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousSMul G X]
    {f : X → Y} (hf : Continuous f) :
    IsClosed (maximalInvariantSubgroup G f : Set G) := by
  have hcarrier : (maximalInvariantSubgroup G f : Set G) =
      ⋂ x : X, {g : G | f (g • x) = f x} := by
    ext g
    simp [mem_maximalInvariantSubgroup_iff]
  rw [hcarrier]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
  exact hf.comp (continuous_id.smul continuous_const)

/-- Under a continuous action of a topological group `G` on `X` with Hausdorff codomain `Y`, the
maximal invariant subgroup of a continuous function `f : X → Y` equals the topological closure of
the subgroup generated by all subgroups leaving `f` invariant. -/
theorem maximalInvariantSubgroup_eq_topologicalClosure_sSup {G X Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousSMul G X]
    {f : X → Y} (hf : Continuous f) :
    maximalInvariantSubgroup G f =
      (sSup {H : Subgroup G | MeasureTheory.IsSubgroupInvariantFun H f}).topologicalClosure := by
  rw [← maximalInvariantSubgroup_eq_sSup]
  exact le_antisymm (Subgroup.le_topologicalClosure _)
    (Subgroup.topologicalClosure_minimal _ le_rfl (isClosed_maximalInvariantSubgroup hf))

end Subgroup

/-! ### 3. Closure Invariance and Almost-Everywhere Rigidity -/

namespace MeasureTheory

section ClosureInvariance

/-- Subgroup invariance is preserved under subgroup join (`H₁ ⊔ H₂`). -/
theorem isSubgroupInvariantFun_sup_iff {G X Y : Type*} [Group G] [MulAction G X]
    (H₁ H₂ : Subgroup G) (f : X → Y) :
    IsSubgroupInvariantFun (H₁ ⊔ H₂) f ↔
      IsSubgroupInvariantFun H₁ f ∧ IsSubgroupInvariantFun H₂ f := by
  simp only [← Subgroup.le_maximalInvariantSubgroup_iff, sup_le_iff]

/-- Subgroup invariance is preserved under arbitrary suprema of subgroups. -/
theorem isSubgroupInvariantFun_sSup_iff {G X Y : Type*} [Group G] [MulAction G X]
    (S : Set (Subgroup G)) (f : X → Y) :
    IsSubgroupInvariantFun (sSup S) f ↔ ∀ H ∈ S, IsSubgroupInvariantFun H f := by
  simp only [← Subgroup.le_maximalInvariantSubgroup_iff, sSup_le_iff]

/-- Topological closure permanence of subgroup invariance: under a continuous action of a
topological group `G` on `X` with Hausdorff codomain `Y`, a continuous function `f : X → Y` is
invariant under `H.topologicalClosure` if and only if it is invariant under `H`. -/
theorem isSubgroupInvariantFun_topologicalClosure_iff {G X Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousSMul G X]
    (H : Subgroup G) {f : X → Y} (hf : Continuous f) :
    IsSubgroupInvariantFun H.topologicalClosure f ↔ IsSubgroupInvariantFun H f := by
  constructor
  · exact fun h ↦ h.mono H.le_topologicalClosure
  · intro h
    rw [← Subgroup.le_maximalInvariantSubgroup_iff] at h ⊢
    exact H.topologicalClosure_minimal h (Subgroup.isClosed_maximalInvariantSubgroup hf)

/-- Almost-everywhere to pointwise rigidity for continuous functions: if `G` acts continuously on
`X`, `Y` is Hausdorff, `μ` is open-positive, and every `g ∈ H` acts quasi-measure-preservingly on
`μ`, then a continuous function `f : X → Y` is `μ`-a.e. `H`-invariant if and only if it is
pointwise `H`-invariant. -/
theorem isAeSubgroupInvariantFun_iff_isSubgroupInvariantFun {G X Y : Type*}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousSMul G X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {H : Subgroup G}
    (hqmp : ∀ g ∈ H, QuasiMeasurePreserving (fun x : X ↦ g • x) μ μ)
    {f : X → Y} (hf : Continuous f) :
    IsAeSubgroupInvariantFun μ H f ↔ IsSubgroupInvariantFun H f := by
  refine ⟨fun h g hg ↦ ?_, fun h ↦ h.isAeSubgroupInvariantFun μ⟩
  rcases h with ⟨f₀, hff₀, hf₀⟩
  have hcomp : (fun x : X ↦ f (g • x)) =ᵐ[μ] (fun x : X ↦ f₀ (g • x)) :=
    (hqmp g hg).ae_eq_comp hff₀
  have hinv : (fun x : X ↦ f₀ (g • x)) =ᵐ[μ] f₀ :=
    Filter.Eventually.of_forall fun x ↦ hf₀ g hg x
  have hae : (fun x : X ↦ f (g • x)) =ᵐ[μ] f := (hcomp.trans hinv).trans hff₀.symm
  have hcont : Continuous (fun x : X ↦ f (g • x)) :=
    hf.comp (continuous_const_smul g)
  have heq : (fun x : X ↦ f (g • x)) = f := Measure.eq_of_ae_eq hae hcont hf
  exact fun x ↦ congrFun heq x

/-- Almost-everywhere closure invariance: under a continuous action of a topological group `G` on
`X` with Hausdorff codomain `Y`, open-positive measure `μ`, and quasi-measure-preserving action of
`H` on `μ`, a continuous function `f : X → Y` is `μ`-a.e. `H.topologicalClosure`-invariant if and
only if it is `μ`-a.e. `H`-invariant. -/
theorem isAeSubgroupInvariantFun_topologicalClosure_iff {G X Y : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousSMul G X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {H : Subgroup G}
    (hqmp : ∀ g ∈ H, QuasiMeasurePreserving (fun x : X ↦ g • x) μ μ)
    {f : X → Y} (hf : Continuous f) :
    IsAeSubgroupInvariantFun μ H.topologicalClosure f ↔ IsAeSubgroupInvariantFun μ H f := by
  constructor
  · exact fun h ↦ h.mono H.le_topologicalClosure
  · intro h
    have hpt : IsSubgroupInvariantFun H f :=
      (isAeSubgroupInvariantFun_iff_isSubgroupInvariantFun hqmp hf).mp h
    have hcl : IsSubgroupInvariantFun H.topologicalClosure f :=
      (isSubgroupInvariantFun_topologicalClosure_iff H hf).mpr hpt
    exact hcl.isAeSubgroupInvariantFun μ

end ClosureInvariance

/-! ### 4. Partial Symmetrization Operator $S_\rho$ -/

section PartialSymmetrization

/-- The partial symmetrization operator `(S_ρ f)(x) = ∫ g, f (g • x) ∂ρ` associated with a
measure `ρ` on `G` acting on `X`. -/
noncomputable def partialSymmetrization {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) (f : X → ℝ) (x : X) : ℝ :=
  ∫ g : G, f (g • x) ∂ρ

lemma partialSymmetrization_def {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) (f : X → ℝ) (x : X) :
    partialSymmetrization ρ f x = ∫ g : G, f (g • x) ∂ρ := rfl

@[simp, grind =]
lemma partialSymmetrization_apply {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) (f : X → ℝ) (x : X) :
    partialSymmetrization ρ f x = ∫ g : G, f (g • x) ∂ρ := rfl

lemma partialSymmetrization_zero {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) (x : X) :
    partialSymmetrization ρ (0 : X → ℝ) x = 0 := by
  simp [partialSymmetrization]

/-- Partial symmetrization of a constant function under a probability measure is constant. -/
lemma partialSymmetrization_const {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) [IsProbabilityMeasure ρ] (c : ℝ) (x : X) :
    partialSymmetrization ρ (fun _ : X ↦ c) x = c := by
  simp [partialSymmetrization]

/-- Additivity of `partialSymmetrization` for functions integrable along the orbit of `x`. -/
lemma partialSymmetrization_add {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) {f₁ f₂ : X → ℝ} {x : X}
    (hf₁ : Integrable (fun g : G ↦ f₁ (g • x)) ρ)
    (hf₂ : Integrable (fun g : G ↦ f₂ (g • x)) ρ) :
    partialSymmetrization ρ (f₁ + f₂) x =
      partialSymmetrization ρ f₁ x + partialSymmetrization ρ f₂ x :=
  integral_add hf₁ hf₂

lemma partialSymmetrization_sub {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) {f₁ f₂ : X → ℝ} {x : X}
    (hf₁ : Integrable (fun g : G ↦ f₁ (g • x)) ρ)
    (hf₂ : Integrable (fun g : G ↦ f₂ (g • x)) ρ) :
    partialSymmetrization ρ (f₁ - f₂) x =
      partialSymmetrization ρ f₁ x - partialSymmetrization ρ f₂ x :=
  integral_sub hf₁ hf₂

/-- Homogeneity of `partialSymmetrization` under real scalar multiplication. -/
lemma partialSymmetrization_smul {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) (c : ℝ) (f : X → ℝ) (x : X) :
    partialSymmetrization ρ (c • f) x = c * partialSymmetrization ρ f x :=
  integral_const_mul c (fun g : G ↦ f (g • x))

lemma partialSymmetrization_neg {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) (f : X → ℝ) (x : X) :
    partialSymmetrization ρ (-f) x = -partialSymmetrization ρ f x :=
  integral_neg (fun g : G ↦ f (g • x))

/-- Every pointwise `G`-invariant function is a fixed point of `partialSymmetrization ρ` for any
probability measure `ρ` on `G`. -/
theorem partialSymmetrization_eq_self_of_isGroupInvariantFun {G X : Type*}
    [MeasurableSpace G] [SMul G X] (ρ : Measure G) [IsProbabilityMeasure ρ]
    {f : X → ℝ} (hf : IsGroupInvariantFun G f) (x : X) :
    partialSymmetrization ρ f x = f x := by
  simp only [partialSymmetrization_apply, hf _ x]
  simp

/-- If `f` is pointwise `H`-invariant and `ρ` is a probability measure supported on `H`, then
`partialSymmetrization ρ f x = f x`. -/
theorem partialSymmetrization_eq_self_of_isSubgroupInvariantFun {G X : Type*}
    [Group G] [MeasurableSpace G] [MulAction G X]
    (ρ : Measure G) [IsProbabilityMeasure ρ] {H : Subgroup G}
    (hH : ρ (H : Set G)ᶜ = 0) {f : X → ℝ} (hf : IsSubgroupInvariantFun H f) (x : X) :
    partialSymmetrization ρ f x = f x := by
  have hae : (fun g : G ↦ f (g • x)) =ᵐ[ρ] fun _ : G ↦ f x := by
    filter_upwards [ae_iff.mpr hH] with g hg
    exact hf g (by simpa using hg) x
  rw [partialSymmetrization_apply, integral_congr_ae hae]
  simp

/-- Pointwise / $L^\infty$ contraction of `partialSymmetrization ρ` for a probability measure
`ρ`: if `|f y| ≤ M` for all `y : X` (with `0 ≤ M`), then `|(S_ρ f)(x)| ≤ M`. -/
theorem abs_partialSymmetrization_le {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) [IsProbabilityMeasure ρ] {f : X → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ y : X, |f y| ≤ M) (x : X) :
    |partialSymmetrization ρ f x| ≤ M := by
  by_cases hint : Integrable (fun g : G ↦ f (g • x)) ρ
  · calc
      |partialSymmetrization ρ f x|
          = ‖∫ g : G, f (g • x) ∂ρ‖ := rfl
      _ ≤ ∫ g : G, ‖f (g • x)‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : G, M ∂ρ := integral_mono hint.norm (integrable_const M) fun g ↦ hf (g • x)
      _ = M := by simp
  · rw [partialSymmetrization_apply, integral_undef hint, abs_zero]
    exact hM

/-- Pointwise Jensen inequality for `partialSymmetrization ρ`: for any probability measure `ρ`,
`(S_ρ f)(x)^2 ≤ ∫ g, f (g • x)^2 ∂ρ`. -/
theorem sq_partialSymmetrization_le {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ρ : Measure G) [IsProbabilityMeasure ρ] {f : X → ℝ} {x : X}
    (hf : Integrable (fun g : G ↦ f (g • x)) ρ)
    (hf2 : Integrable (fun g : G ↦ f (g • x) ^ 2) ρ) :
    partialSymmetrization ρ f x ^ 2 ≤ ∫ g : G, f (g • x) ^ 2 ∂ρ := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have hdiff : u * a ^ 2 + v * b ^ 2 - (u * a + v * b) ^ 2 = u * v * (a - b) ^ 2 := by
      have : (u * a + v * b) ^ 2 = (u + v) * (u * a ^ 2 + v * b ^ 2) - u * v * (a - b) ^ 2 := by
        ring
      rw [this, huv, one_mul]
      ring
    have hnn : 0 ≤ u * v * (a - b) ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    simp only [smul_eq_mul]
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2) Set.univ := (continuous_pow 2).continuousOn
  exact hconv.map_integral_le hcont isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    hf hf2

/-- $L^2(\mu)$ contraction of `partialSymmetrization ρ` under a $G$-invariant measure `μ`:
for any probability measure `ρ` on `G` and `SMulInvariantMeasure G X μ`,
`∫ x, (S_ρ f x)^2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ`. -/
theorem integral_sq_partialSymmetrization_le {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (ρ : Measure G) [IsProbabilityMeasure ρ]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {f : X → ℝ}
    (hf_prod : Integrable (Function.uncurry fun (g : G) (x : X) ↦ f (g • x) ^ 2) (ρ.prod μ))
    (hSf_sq : Integrable (fun x : X ↦ partialSymmetrization ρ f x ^ 2) μ) :
    (∫ x : X, partialSymmetrization ρ f x ^ 2 ∂μ) ≤ ∫ x : X, f x ^ 2 ∂μ := by
  have hswap : Integrable (Function.uncurry fun (x : X) (g : G) ↦ f (g • x) ^ 2) (μ.prod ρ) :=
    hf_prod.swap
  have h_ae_sq : ∀ᵐ x ∂μ, Integrable (fun g : G ↦ f (g • x) ^ 2) ρ :=
    hswap.prod_right_ae
  have h_ae_le :
      (fun x : X ↦ partialSymmetrization ρ f x ^ 2) ≤ᵐ[μ]
        (fun x : X ↦ ∫ g : G, f (g • x) ^ 2 ∂ρ) := by
    filter_upwards [h_ae_sq] with x hx_sq
    by_cases hx : Integrable (fun g : G ↦ f (g • x)) ρ
    · exact sq_partialSymmetrization_le ρ hx hx_sq
    · rw [partialSymmetrization_apply, integral_undef hx, zero_pow two_ne_zero]
      exact integral_nonneg fun g ↦ sq_nonneg (f (g • x))
  have h_rhs_int : Integrable (fun x : X ↦ ∫ g : G, f (g • x) ^ 2 ∂ρ) μ :=
    hswap.integral_prod_left
  calc
    (∫ x : X, partialSymmetrization ρ f x ^ 2 ∂μ)
        ≤ ∫ x : X, (∫ g : G, f (g • x) ^ 2 ∂ρ) ∂μ :=
          integral_mono_ae hSf_sq h_rhs_int h_ae_le
    _ = ∫ g : G, (∫ x : X, f (g • x) ^ 2 ∂μ) ∂ρ :=
          (integral_integral_swap hf_prod).symm
    _ = ∫ _ : G, (∫ x : X, f x ^ 2 ∂μ) ∂ρ := by
          refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
          exact MeasureTheory.integral_smul_eq_self (fun x : X ↦ f x ^ 2) (g := g)
    _ = ∫ x : X, f x ^ 2 ∂μ := by simp

/-- $L^2(\mu)$ contraction of `partialSymmetrization ρ` for differences `f - h`:
`∫ x, (S_ρ f x - S_ρ h x)^2 ∂μ ≤ ∫ x, (f x - h x)^2 ∂μ`. -/
theorem integral_sq_partialSymmetrization_sub_le {G X : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (ρ : Measure G) [IsProbabilityMeasure ρ]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {f h : X → ℝ}
    (hf : ∀ x : X, Integrable (fun g : G ↦ f (g • x)) ρ)
    (hh : ∀ x : X, Integrable (fun g : G ↦ h (g • x)) ρ)
    (hprod : Integrable
      (Function.uncurry fun (g : G) (x : X) ↦ (f (g • x) - h (g • x)) ^ 2) (ρ.prod μ))
    (hS2 : Integrable
      (fun x : X ↦ (partialSymmetrization ρ f x - partialSymmetrization ρ h x) ^ 2) μ) :
    (∫ x : X, (partialSymmetrization ρ f x - partialSymmetrization ρ h x) ^ 2 ∂μ) ≤
      ∫ x : X, (f x - h x) ^ 2 ∂μ := by
  have heq : (fun x : X ↦ (partialSymmetrization ρ f x - partialSymmetrization ρ h x) ^ 2) =
      fun x : X ↦ partialSymmetrization ρ (f - h) x ^ 2 := by
    ext x
    rw [partialSymmetrization_sub ρ (hf x) (hh x)]
  rw [heq] at hS2 ⊢
  exact integral_sq_partialSymmetrization_le ρ μ hprod hS2

end PartialSymmetrization

/-! ### 5. Compact Haar Symmetrization Projection and Orthogonal $L^2$ Decomposition -/

section CompactSymmetrization

/-- The compact Haar symmetrization operator `(S_G f)(x) = ∫ g, f (g • x) ∂ν` with respect to a
Haar probability measure `ν` on `G`. -/
noncomputable def compactSymmetrization {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) (x : X) : ℝ :=
  partialSymmetrization ν f x

lemma compactSymmetrization_def {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) (x : X) :
    compactSymmetrization ν f x = partialSymmetrization ν f x := rfl

@[simp, grind =]
lemma compactSymmetrization_apply {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) (x : X) :
    compactSymmetrization ν f x = ∫ g : G, f (g • x) ∂ν := rfl

/-- The anti-symmetric component `f_G^⊥ = f - S_G f` relative to a Haar probability measure `ν`. -/
noncomputable def antiSymmPart {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) (x : X) : ℝ :=
  f x - compactSymmetrization ν f x

lemma antiSymmPart_def {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) (x : X) :
    antiSymmPart ν f x = f x - compactSymmetrization ν f x := rfl

@[simp, grind =]
lemma antiSymmPart_apply {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) (x : X) :
    antiSymmPart ν f x = f x - compactSymmetrization ν f x := rfl

/-- Pointwise decomposition `f x = compactSymmetrization ν f x + antiSymmPart ν f x`. -/
lemma eq_compactSymmetrization_add_antiSymmPart {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) (x : X) :
    f x = compactSymmetrization ν f x + antiSymmPart ν f x := by
  simp [antiSymmPart]

/-- A function `f : X → ℝ` is `G`-anti-symmetric with respect to a Haar probability measure `ν`
if its Haar orbit average `S_G f` vanishes everywhere. -/
def IsGroupAntiSymmetric {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) : Prop :=
  ∀ x : X, compactSymmetrization ν f x = 0

lemma isGroupAntiSymmetric_def {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) :
    IsGroupAntiSymmetric ν f = (∀ x : X, compactSymmetrization ν f x = 0) := rfl

@[simp, grind =]
lemma isGroupAntiSymmetric_iff {G X : Type*} [MeasurableSpace G] [SMul G X]
    (ν : Measure G) (f : X → ℝ) :
    IsGroupAntiSymmetric ν f ↔ ∀ x : X, compactSymmetrization ν f x = 0 := Iff.rfl

/-- Right-invariance of `ν` implies that `compactSymmetrization ν f` is pointwise `G`-invariant. -/
theorem isGroupInvariantFun_compactSymmetrization {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MulAction G X]
    (ν : Measure G) [ν.IsMulRightInvariant] (f : X → ℝ) :
    IsGroupInvariantFun G (compactSymmetrization ν f) := by
  intro h x
  simp only [compactSymmetrization_apply, ← mul_smul]
  exact integral_mul_right_eq_self (fun g : G ↦ f (g • x)) h

/-- Idempotence of the compact Haar symmetrization projection: `S_G (S_G f) = S_G f`. -/
theorem compactSymmetrization_idem {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MulAction G X]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] (f : X → ℝ) (x : X) :
    compactSymmetrization ν (compactSymmetrization ν f) x = compactSymmetrization ν f x :=
  partialSymmetrization_eq_self_of_isGroupInvariantFun ν
    (isGroupInvariantFun_compactSymmetrization ν f) x

/-- Absorption of an arbitrary partial symmetrization by compact Haar symmetrization:
`S_G (S_ρ f) = S_G f` for any probability measure `ρ` on `G` and left-invariant Haar probability
measure `ν` on `G`. -/
theorem compactSymmetrization_partialSymmetrization {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MulAction G X]
    (ν ρ : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [IsProbabilityMeasure ρ]
    {f : X → ℝ} (x : X)
    (hprod : Integrable (Function.uncurry fun (g h : G) ↦ f ((h * g) • x)) (ν.prod ρ)) :
    compactSymmetrization ν (partialSymmetrization ρ f) x = compactSymmetrization ν f x := by
  calc
    compactSymmetrization ν (partialSymmetrization ρ f) x
        = ∫ g : G, (∫ h : G, f ((h * g) • x) ∂ρ) ∂ν := by
          simp only [compactSymmetrization_apply, partialSymmetrization_apply, mul_smul]
    _ = ∫ h : G, (∫ g : G, f ((h * g) • x) ∂ν) ∂ρ := integral_integral_swap hprod
    _ = ∫ _ : G, (∫ g : G, f (g • x) ∂ν) ∂ρ := by
          refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
          exact integral_mul_left_eq_self (fun g : G ↦ f (g • x)) h
    _ = compactSymmetrization ν f x := by
          simp [compactSymmetrization_apply]

/-- Discrete-average absorption by compact Haar symmetrization: for any nonempty finite family
`(g_i)_{i ∈ s}` in `G` and left-invariant `ν`, averaging `f` over `{g_i}` before applying `S_G`
leaves `S_G f` unchanged. -/
theorem compactSymmetrization_discreteAvg {G X ι : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MulAction G X]
    (ν : Measure G) [ν.IsMulLeftInvariant]
    (s : Finset ι) (hs : s.Nonempty) (gs : ι → G) {f : X → ℝ} (x : X)
    (hf : Integrable (fun g : G ↦ f (g • x)) ν) :
    compactSymmetrization ν (fun y : X ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (gs i • y)) x =
      compactSymmetrization ν f x := by
  have hint : ∀ i ∈ s, Integrable (fun g : G ↦ f ((gs i * g) • x)) ν :=
    fun i _ ↦ hf.comp_mul_left (gs i)
  have hsum :
      (∫ g : G, (∑ i ∈ s, f (gs i • (g • x))) ∂ν) =
        ∑ i ∈ s, ∫ g : G, f (gs i • (g • x)) ∂ν := by
    have h1 : ∀ i ∈ s, Integrable (fun g : G ↦ f (gs i • (g • x))) ν := by
      intro i hi
      simpa only [← mul_smul] using hint i hi
    exact integral_finsetSum s h1
  rw [compactSymmetrization_apply, integral_const_mul, hsum]
  have hterm : ∀ i ∈ s, (∫ g : G, f (gs i • (g • x)) ∂ν) = compactSymmetrization ν f x := by
    intro i _
    simp only [compactSymmetrization_apply, ← mul_smul]
    exact integral_mul_left_eq_self (fun g : G ↦ f (g • x)) (gs i)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  exact inv_mul_cancel_left₀ hcard (compactSymmetrization ν f x)

/-- The anti-symmetric component `antiSymmPart ν f` is `G`-anti-symmetric (`S_G (f_G^⊥) = 0`). -/
theorem isGroupAntiSymmetric_antiSymmPart {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MulAction G X]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    {f : X → ℝ} (hf : ∀ x : X, Integrable (fun g : G ↦ f (g • x)) ν) :
    IsGroupAntiSymmetric ν (antiSymmPart ν f) := by
  intro x
  have hsym_int : Integrable (fun g : G ↦ compactSymmetrization ν f (g • x)) ν := by
    have hconst : (fun g : G ↦ compactSymmetrization ν f (g • x)) =
        fun _ : G ↦ compactSymmetrization ν f x := by
      ext g
      exact isGroupInvariantFun_compactSymmetrization ν f g x
    rw [hconst]
    exact integrable_const _
  calc
    compactSymmetrization ν (antiSymmPart ν f) x
        = partialSymmetrization ν (f - compactSymmetrization ν f) x := rfl
    _ = partialSymmetrization ν f x -
          partialSymmetrization ν (compactSymmetrization ν f) x :=
        partialSymmetrization_sub ν (hf x) hsym_int
    _ = compactSymmetrization ν f x -
          compactSymmetrization ν (compactSymmetrization ν f) x := rfl
    _ = compactSymmetrization ν f x - compactSymmetrization ν f x := by
        rw [compactSymmetrization_idem ν f x]
    _ = 0 := sub_self _

/-- $L^2(\mu)$ inner-product identity for compact Haar symmetrization: when `μ` is `G`-invariant
and `ν` is a right-invariant Haar probability measure, `∫ (S_G f) * f dμ = ∫ (S_G f)^2 dμ`. -/
theorem integral_mul_compactSymmetrization_eq_integral_sq {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {f : X → ℝ}
    (hprod : Integrable
      (Function.uncurry fun (g : G) (x : X) ↦ compactSymmetrization ν f x * f (g • x))
      (ν.prod μ)) :
    (∫ x : X, compactSymmetrization ν f x * f x ∂μ) =
      ∫ x : X, compactSymmetrization ν f x ^ 2 ∂μ := by
  have h1 : ∀ g : G,
      (∫ x : X, compactSymmetrization ν f x * f (g • x) ∂μ) =
        ∫ x : X, compactSymmetrization ν f x * f x ∂μ := by
    intro g
    have heq : (fun x : X ↦ compactSymmetrization ν f x * f (g • x)) =
        fun x : X ↦ compactSymmetrization ν f (g • x) * f (g • x) := by
      ext x
      rw [isGroupInvariantFun_compactSymmetrization ν f g x]
    rw [heq]
    exact MeasureTheory.integral_smul_eq_self
      (fun x : X ↦ compactSymmetrization ν f x * f x) (g := g)
  calc
    (∫ x : X, compactSymmetrization ν f x * f x ∂μ)
        = ∫ _ : G, (∫ x : X, compactSymmetrization ν f x * f x ∂μ) ∂ν := by simp
    _ = ∫ g : G, (∫ x : X, compactSymmetrization ν f x * f (g • x) ∂μ) ∂ν := by
          refine integral_congr_ae (Eventually.of_forall fun g ↦ (h1 g).symm)
    _ = ∫ x : X, (∫ g : G, compactSymmetrization ν f x * f (g • x) ∂ν) ∂μ :=
          integral_integral_swap hprod
    _ = ∫ x : X, compactSymmetrization ν f x ^ 2 ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [integral_const_mul, ← compactSymmetrization_apply, sq]

/-- Orthogonality of `S_G f` and `f_G^⊥` in $L^2(\mu)$:
`∫ x, compactSymmetrization ν f x * antiSymmPart ν f x ∂μ = 0`. -/
theorem integral_mul_compactSymmetrization_antiSymmPart_eq_zero {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {f : X → ℝ}
    (hprod : Integrable
      (Function.uncurry fun (g : G) (x : X) ↦ compactSymmetrization ν f x * f (g • x))
      (ν.prod μ))
    (hmul : Integrable (fun x : X ↦ compactSymmetrization ν f x * f x) μ)
    (hsq : Integrable (fun x : X ↦ compactSymmetrization ν f x ^ 2) μ) :
    (∫ x : X, compactSymmetrization ν f x * antiSymmPart ν f x ∂μ) = 0 := by
  have heq : (fun x : X ↦ compactSymmetrization ν f x * antiSymmPart ν f x) =
      fun x : X ↦ compactSymmetrization ν f x * f x - compactSymmetrization ν f x ^ 2 := by
    ext x
    simp only [antiSymmPart_apply]
    ring
  rw [heq, integral_sub hmul hsq,
    integral_mul_compactSymmetrization_eq_integral_sq ν μ hprod, sub_self]

/-- Pythagorean $L^2(\mu)$ decomposition under compact Haar symmetrization:
`∫ x, f x ^ 2 ∂μ = ∫ x, (S_G f x) ^ 2 ∂μ + ∫ x, (f_G^⊥ x) ^ 2 ∂μ`. -/
theorem integral_sq_eq_integral_sq_compactSymmetrization_add_antiSymmPart {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {f : X → ℝ}
    (hf_sq : Integrable (fun x : X ↦ f x ^ 2) μ)
    (hprod : Integrable
      (Function.uncurry fun (g : G) (x : X) ↦ compactSymmetrization ν f x * f (g • x))
      (ν.prod μ))
    (hmul : Integrable (fun x : X ↦ compactSymmetrization ν f x * f x) μ)
    (hsq : Integrable (fun x : X ↦ compactSymmetrization ν f x ^ 2) μ) :
    (∫ x : X, f x ^ 2 ∂μ) =
      (∫ x : X, compactSymmetrization ν f x ^ 2 ∂μ) +
        ∫ x : X, antiSymmPart ν f x ^ 2 ∂μ := by
  have hanti_sq : Integrable (fun x : X ↦ antiSymmPart ν f x ^ 2) μ := by
    have heq : (fun x : X ↦ antiSymmPart ν f x ^ 2) =
        fun x : X ↦ f x ^ 2 - 2 * (compactSymmetrization ν f x * f x) +
          compactSymmetrization ν f x ^ 2 := by
      ext x; simp only [antiSymmPart_apply]; ring
    rw [heq]; exact (hf_sq.sub (hmul.const_mul 2)).add hsq
  have hcross : Integrable
      (fun x : X ↦ 2 * (compactSymmetrization ν f x * antiSymmPart ν f x)) μ := by
    have heq : (fun x : X ↦ 2 * (compactSymmetrization ν f x * antiSymmPart ν f x)) =
        fun x : X ↦ 2 * (compactSymmetrization ν f x * f x) -
          2 * compactSymmetrization ν f x ^ 2 := by
      ext x; simp only [antiSymmPart_apply]; ring
    rw [heq]; exact (hmul.const_mul 2).sub (hsq.const_mul 2)
  have h12 : Integrable (fun x : X ↦ compactSymmetrization ν f x ^ 2 +
      2 * (compactSymmetrization ν f x * antiSymmPart ν f x)) μ := hsq.add hcross
  have hexpand : (fun x : X ↦ f x ^ 2) =
      fun x : X ↦ (compactSymmetrization ν f x ^ 2 +
        2 * (compactSymmetrization ν f x * antiSymmPart ν f x)) + antiSymmPart ν f x ^ 2 := by
    ext x; simp only [antiSymmPart_apply]; ring
  rw [hexpand, integral_add h12 hanti_sq, integral_add hsq hcross, integral_const_mul,
    integral_mul_compactSymmetrization_antiSymmPart_eq_zero ν μ hprod hmul hsq,
    mul_zero, add_zero]

end CompactSymmetrization

/-! ### 6. Non-Vacuity and Non-Tautology Separation Witnesses -/

section Witnesses

private noncomputable def signUniformMeasure : Measure ℤˣ :=
  (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac (-1)

private instance : IsProbabilityMeasure signUniformMeasure where
  measure_univ := by
    simp only [signUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private lemma integral_signUniformMeasure (φ : ℤˣ → ℝ) :
    (∫ g : ℤˣ, φ g ∂signUniformMeasure) = (1 / 2 : ℝ) * φ 1 + (1 / 2 : ℝ) * φ (-1) := by
  have : MeasurableSingletonClass ℤˣ :=
    ⟨fun u ↦ ⟨{(u : ℤ)}, trivial, by ext v; simp [Units.ext_iff]⟩⟩
  have hfin : (1 / 2 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have h1 : Integrable φ ((1 / 2 : ENNReal) • Measure.dirac (1 : ℤˣ)) :=
    (integrable_dirac ENNReal.coe_lt_top).smul_measure hfin
  have h2 : Integrable φ ((1 / 2 : ENNReal) • Measure.dirac (-1 : ℤˣ)) :=
    (integrable_dirac ENNReal.coe_lt_top).smul_measure hfin
  rw [signUniformMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [smul_eq_mul, smul_eq_mul, hhalf]

/-- Positive and negative witnesses for `IsGroupInvariantFun` under the nontrivial sign-flip
action of `ℤˣ` on `ℝ`: `x ↦ x ^ 2` is invariant, while `id` is not. -/
theorem exists_isGroupInvariantFun_and_not :
    (∃ f : ℝ → ℝ, IsGroupInvariantFun ℤˣ f ∧ ∃ x y : ℝ, f x ≠ f y) ∧
      (∃ f : ℝ → ℝ, ¬ IsGroupInvariantFun ℤˣ f) := by
  refine ⟨⟨fun x ↦ x ^ 2, fun g x ↦ ?_, ⟨0, 1, by norm_num⟩⟩, ⟨id, fun h ↦ ?_⟩⟩
  · rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  · have h1 := h (-1) 1
    norm_num at h1

/-- Positive and negative witnesses for `IsSubgroupInvariantFun` for the full subgroup `⊤` of `ℤˣ`
acting on `ℝ`. -/
theorem exists_isSubgroupInvariantFun_and_not :
    (∃ f : ℝ → ℝ, IsSubgroupInvariantFun (⊤ : Subgroup ℤˣ) f ∧ ∃ x y : ℝ, f x ≠ f y) ∧
      (∃ f : ℝ → ℝ, ¬ IsSubgroupInvariantFun (⊤ : Subgroup ℤˣ) f) := by
  rcases exists_isGroupInvariantFun_and_not with ⟨⟨f₁, hf₁, hne⟩, ⟨f₂, hf₂⟩⟩
  exact ⟨⟨f₁, (isSubgroupInvariantFun_top_iff f₁).mpr hf₁, hne⟩,
    ⟨f₂, fun h ↦ hf₂ ((isSubgroupInvariantFun_top_iff f₂).mp h)⟩⟩

/-- Positive and negative witnesses for `IsGroupAntiSymmetric` under the uniform probability
measure on `ℤˣ` acting on `ℝ`: the odd function `id` is anti-symmetric, whereas the constant
function `1` is not. -/
theorem exists_isGroupAntiSymmetric_and_not :
    ∃ (ν : Measure ℤˣ), IsProbabilityMeasure ν ∧
      (∃ f : ℝ → ℝ, IsGroupAntiSymmetric ν f ∧ ∃ x : ℝ, f x ≠ 0) ∧
      (∃ f : ℝ → ℝ, ¬ IsGroupAntiSymmetric ν f) := by
  refine ⟨signUniformMeasure, inferInstance,
    ⟨id, fun x ↦ ?_, ⟨1, one_ne_zero⟩⟩,
    ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  · rw [compactSymmetrization_apply, integral_signUniformMeasure]
    have hneg : ((-1 : ℤˣ) • x) = -x := by simp
    simp only [id_eq, one_smul, hneg]
    ring
  · have h0 := h 0
    rw [compactSymmetrization_apply, integral_signUniformMeasure] at h0
    norm_num at h0

end Witnesses

end MeasureTheory
