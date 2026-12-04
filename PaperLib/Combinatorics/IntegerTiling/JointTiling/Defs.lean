module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Joint Co-tiles, Periodicity Hierarchies, Scaled Sublattices, and Orbit Closures

This module provides the foundational definitions and basic algebraic and topological properties
for translational joint co-tilings of abelian groups and integer lattices $\mathbb{Z}^d$,
including finite convolutions, Boolean configurations, normalized rational independence,
periodicity and piecewise periodicity hierarchies, scaled sublattices, and shift orbit closures.

## Main declarations

* **Tilings, convolution, and Boolean configurations**: `JointTiling.IsJointCotile`,
  `JointTiling.finConv`, `JointTiling.IsBooleanConfig`,
  `JointTiling.isComplement_iff_finConv_indicator`,
  `JointTiling.isJointCotile_iff_finConv_indicator`,
  `JointTiling.IsBooleanConfig.indicator_eq_self`, `JointTiling.IsBooleanConfig.sq_eq_self`,
  `JointTiling.IsBooleanConfig.mem_Icc`, `JointTiling.finConv_add`, `JointTiling.finConv_sub`,
  `JointTiling.finConv_translate`, `JointTiling.IsNormalizedIndependent`,
  `JointTiling.linearIndependent_rat_iff_int`.
* **Periodicity, piecewise periodicity, and scaled sublattices**: `JointTiling.HasPeriodSubgroup`,
  `JointTiling.IsJPeriodic`, `JointTiling.IsCodimOnePeriodic`, `JointTiling.IsFullyPeriodic`,
  `JointTiling.IsPiecewiseJPeriodic`, `JointTiling.IsPiecewiseCodimOnePeriodic`,
  `JointTiling.isFullyPeriodic_iff_exists_scalar_period`, `JointTiling.IsJPeriodic.mono_rank`,
  `JointTiling.IsFullyPeriodic.isCodimOnePeriodic`,
  `JointTiling.IsFullyPeriodic.isPiecewiseCodimOnePeriodic`, `JointTiling.scaleLattice`,
  `JointTiling.finrank_scaleLattice`, `JointTiling.hasPeriodSubgroup_scaleLattice_iff`,
  `JointTiling.scaleLattice_le_of_dvd`.
* **Translation orbit closures**: `JointTiling.shiftOrbitClosure`,
  `JointTiling.shiftOrbitClosure_mono`, `JointTiling.IsBooleanConfig.shiftOrbitClosure`,
  `JointTiling.finConv_eq_one_of_mem_shiftOrbitClosure`,
  `JointTiling.translate_mem_shiftOrbitClosure`.
-/

open Filter Module Topology
open scoped Pointwise

namespace JointTiling

@[expose] public section

/-! ### Section 1: Tilings, Convolution, and Boolean Configurations -/

section TilingsAndConfigs

/-- A subset `A : Set G` is a joint co-tile for an indexed family of finite tiles
`F : ι → Finset G` if `(F i : Set G)` and `A` form complementary sets in `G` (every element
of `G` is uniquely a sum `f + a` with `f ∈ F i` and `a ∈ A`) for every index `i`. -/
def IsJointCotile {G : Type*} [AddCommGroup G] {ι : Type*} (F : ι → Finset G) (A : Set G) :
    Prop :=
  ∀ i, AddSubgroup.IsComplement (F i : Set G) A

/-- Definitional unfolding of `IsJointCotile`. -/
theorem isJointCotile_def {G : Type*} [AddCommGroup G] {ι : Type*} (F : ι → Finset G)
    (A : Set G) : IsJointCotile F A = ∀ i, AddSubgroup.IsComplement (F i : Set G) A := rfl

/-- Characterization of `IsJointCotile`. -/
@[simp, grind =]
theorem isJointCotile_iff {G : Type*} [AddCommGroup G] {ι : Type*} (F : ι → Finset G)
    (A : Set G) : IsJointCotile F A ↔ ∀ i, AddSubgroup.IsComplement (F i : Set G) A := Iff.rfl

/-- Finite convolution `(F * u)(x) = ∑ f ∈ F, u (x - f)` of a finite subset `F : Finset G` with
a function `u : G → E`. -/
def finConv {G E : Type*} [AddCommGroup G] [AddCommMonoid E] (F : Finset G) (u : G → E)
    (x : G) : E := ∑ f ∈ F, u (x - f)

/-- Definitional unfolding of `finConv` as a function. -/
theorem finConv_def {G E : Type*} [AddCommGroup G] [AddCommMonoid E] (F : Finset G)
    (u : G → E) : finConv F u = fun x ↦ ∑ f ∈ F, u (x - f) := rfl

/-- Pointwise evaluation of `finConv`. -/
@[simp, grind =]
theorem finConv_apply {G E : Type*} [AddCommGroup G] [AddCommMonoid E] (F : Finset G)
    (u : G → E) (x : G) : finConv F u x = ∑ f ∈ F, u (x - f) := rfl

@[simp, grind =]
theorem finConv_empty {G E : Type*} [AddCommGroup G] [AddCommMonoid E] (u : G → E) (x : G) :
    finConv ∅ u x = 0 := by simp [finConv_apply]

@[grind =]
theorem finConv_singleton {G E : Type*} [AddCommGroup G] [AddCommMonoid E] (f : G) (u : G → E)
    (x : G) : finConv {f} u x = u (x - f) := by simp [finConv_apply]

/-- `finConv` is additive in the convolved function. -/
theorem finConv_add {G E : Type*} [AddCommGroup G] [AddCommMonoid E] (F : Finset G)
    (u v : G → E) (x : G) : finConv F (u + v) x = finConv F u x + finConv F v x := by
  simp [finConv_apply, Finset.sum_add_distrib]

/-- `finConv` preserves subtraction in an additive commutative group. -/
theorem finConv_sub {G E : Type*} [AddCommGroup G] [AddCommGroup E] (F : Finset G)
    (u v : G → E) (x : G) : finConv F (u - v) x = finConv F u x - finConv F v x := by
  simp [finConv_apply, Finset.sum_sub_distrib]

/-- `finConv` commutes with scalar multiplication. -/
theorem finConv_smul {G R E : Type*} [AddCommGroup G] [AddCommMonoid E] [Monoid R]
    [DistribMulAction R E] (F : Finset G) (c : R) (u : G → E) (x : G) :
    finConv F (c • u) x = c • finConv F u x := by simp [finConv_apply, Finset.smul_sum]

/-- `finConv` commutes with translations of the group. -/
theorem finConv_translate {G E : Type*} [AddCommGroup G] [AddCommMonoid E] (F : Finset G)
    (u : G → E) (z x : G) : finConv F (fun y ↦ u (y + z)) x = finConv F u (x + z) := by
  simp only [finConv_apply]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [sub_add_eq_add_sub]

/-- `finConv` commutes with finite sums of functions. -/
theorem finConv_sum {G E ι : Type*} [AddCommGroup G] [AddCommMonoid E] (F : Finset G)
    (s : Finset ι) (u : ι → G → E) (x : G) :
    finConv F (∑ i ∈ s, u i) x = ∑ i ∈ s, finConv F (u i) x := by
  simp only [finConv_apply, Finset.sum_apply]; rw [Finset.sum_comm]

/-- A real-valued configuration `u : α → ℝ` is Boolean if it takes only the values `0` and `1`. -/
def IsBooleanConfig {α : Type*} (u : α → ℝ) : Prop := ∀ x, u x = 0 ∨ u x = 1

/-- Definitional unfolding of `IsBooleanConfig`. -/
theorem isBooleanConfig_def {α : Type*} (u : α → ℝ) :
    IsBooleanConfig u = ∀ x, u x = 0 ∨ u x = 1 := rfl

/-- Characterization of `IsBooleanConfig`. -/
@[simp, grind =]
theorem isBooleanConfig_iff {α : Type*} (u : α → ℝ) :
    IsBooleanConfig u ↔ ∀ x, u x = 0 ∨ u x = 1 := Iff.rfl

/-- Every indicator of a set taking value `1` is a Boolean configuration. -/
theorem isBooleanConfig_indicator {α : Type*} (A : Set α) :
    IsBooleanConfig (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
  classical
  intro x; by_cases hx : x ∈ A <;> simp [hx]

/-- The `{0, 1}`-indicator of `{x | u x = 1}` recovers any Boolean configuration `u`. -/
theorem IsBooleanConfig.indicator_eq_self {α : Type*} {u : α → ℝ} (hu : IsBooleanConfig u) :
    Set.indicator {x | u x = 1} (fun _ ↦ (1 : ℝ)) = u := by
  classical
  ext x; rcases hu x with h | h <;> simp [Set.mem_ofPred_eq, h]

/-- A Boolean configuration satisfies `u x ^ 2 = u x` everywhere. -/
theorem IsBooleanConfig.sq_eq_self {α : Type*} {u : α → ℝ} (hu : IsBooleanConfig u) (x : α) :
    u x ^ 2 = u x := by rcases hu x with h | h <;> simp [h]

/-- A configuration is Boolean if and only if `u x ^ 2 = u x` for all `x`. -/
theorem isBooleanConfig_iff_sq_eq_self {α : Type*} (u : α → ℝ) :
    IsBooleanConfig u ↔ ∀ x, u x ^ 2 = u x := by
  refine ⟨fun hu x ↦ hu.sq_eq_self x, fun h x ↦ ?_⟩
  have hx : u x * (u x - 1) = 0 := by have := h x; linarith
  rcases mul_eq_zero.mp hx with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Every value of a Boolean configuration lies in `[0, 1]`. -/
theorem IsBooleanConfig.mem_Icc {α : Type*} {u : α → ℝ} (hu : IsBooleanConfig u) (x : α) :
    u x ∈ Set.Icc (0 : ℝ) 1 := by rcases hu x with h | h <;> simp [h]

/-- Every value of a Boolean configuration is bounded in absolute value by `1`. -/
theorem IsBooleanConfig.abs_le_one {α : Type*} {u : α → ℝ} (hu : IsBooleanConfig u) (x : α) :
    |u x| ≤ 1 := by rcases hu x with h | h <;> simp [h]

/-- Translating a Boolean configuration preserves the Boolean property. -/
theorem IsBooleanConfig.translate {G : Type*} [AddCommGroup G] {u : G → ℝ}
    (hu : IsBooleanConfig u) (z : G) :
    IsBooleanConfig (fun x ↦ u (x + z)) := fun x ↦ hu (x + z)

/-- A finite set `F` and a subset `A` form complementary sets in `G` if and only if every `x`
has a unique `f ∈ F` with `x - f ∈ A`. -/
theorem isComplement_iff_existsUnique_sub_mem {G : Type*} [AddCommGroup G] (F : Finset G)
    (A : Set G) : AddSubgroup.IsComplement (F : Set G) A ↔ ∀ x : G, ∃! f, f ∈ F ∧ x - f ∈ A := by
  rw [AddSubgroup.isComplement_iff_existsUnique_neg_add_mem]
  refine forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨⟨f, hf⟩, hfx, huniq⟩
    refine ⟨f, ⟨hf, by simpa [neg_add_eq_sub] using hfx⟩, ?_⟩
    rintro g ⟨hg, hgx⟩
    exact congrArg Subtype.val (huniq ⟨g, hg⟩ (by simpa [neg_add_eq_sub] using hgx))
  · rintro ⟨f, ⟨hf, hfx⟩, huniq⟩
    refine ⟨⟨f, hf⟩, by simpa [neg_add_eq_sub] using hfx, ?_⟩
    rintro ⟨g, hg⟩ hgx
    exact Subtype.ext (huniq g ⟨hg, by simpa [neg_add_eq_sub] using hgx⟩)

private theorem existsUnique_mem_iff_sum_indicator_eq_one {G E : Type*} [AddCommGroup G]
    [Semiring E] [CharZero E] (F : Finset G) (A : Set G) (x : G) :
    (∃! f, f ∈ F ∧ x - f ∈ A) ↔ finConv F (Set.indicator A (fun _ ↦ (1 : E))) x = 1 := by
  classical
  have hsum : finConv F (Set.indicator A (fun _ ↦ (1 : E))) x =
      ((F.filter (fun f ↦ x - f ∈ A)).card : E) := by
    simp only [finConv_apply, Set.indicator_apply, Finset.sum_boole]
  rw [hsum, Nat.cast_eq_one, Finset.card_eq_one]
  constructor
  · rintro ⟨f, ⟨hf, hfx⟩, huniq⟩
    refine ⟨f, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hf, hfx⟩, ?_⟩⟩
    exact fun g hg ↦ huniq g (Finset.mem_filter.mp hg)
  · rintro ⟨f, hsing⟩
    have hmem : f ∈ F.filter (fun g ↦ x - g ∈ A) := by rw [hsing]; exact Finset.mem_singleton_self f
    refine ⟨f, Finset.mem_filter.mp hmem, fun g hg ↦ ?_⟩
    have hg' : g ∈ F.filter (fun g ↦ x - g ∈ A) := Finset.mem_filter.mpr hg
    rw [hsing, Finset.mem_singleton] at hg'
    exact hg'

/-- A finite tile `F : Finset G` and subset `A : Set G` are complements in `G` if and only if
the finite convolution of `F` with the real indicator `1_A` is identically `1`. -/
theorem isComplement_iff_finConv_indicator {G : Type*} [AddCommGroup G] (F : Finset G)
    (A : Set G) :
    AddSubgroup.IsComplement (F : Set G) A ↔
      ∀ x : G, finConv F (Set.indicator A (fun _ ↦ (1 : ℝ))) x = 1 := by
  rw [isComplement_iff_existsUnique_sub_mem]
  exact forall_congr' fun x ↦ existsUnique_mem_iff_sum_indicator_eq_one F A x

/-- Integer-valued convolution characterization of `AddSubgroup.IsComplement`. -/
theorem isComplement_iff_finConv_indicator_int {G : Type*} [AddCommGroup G] (F : Finset G)
    (A : Set G) :
    AddSubgroup.IsComplement (F : Set G) A ↔
      ∀ x : G, finConv F (Set.indicator A (fun _ ↦ (1 : ℤ))) x = 1 := by
  rw [isComplement_iff_existsUnique_sub_mem]
  exact forall_congr' fun x ↦ existsUnique_mem_iff_sum_indicator_eq_one F A x

/-- Natural-number convolution characterization of `AddSubgroup.IsComplement`. -/
theorem isComplement_iff_finConv_indicator_nat {G : Type*} [AddCommGroup G] (F : Finset G)
    (A : Set G) :
    AddSubgroup.IsComplement (F : Set G) A ↔
      ∀ x : G, finConv F (Set.indicator A (fun _ ↦ (1 : ℕ))) x = 1 := by
  rw [isComplement_iff_existsUnique_sub_mem]
  exact forall_congr' fun x ↦ existsUnique_mem_iff_sum_indicator_eq_one F A x

/-- A subset `A : Set G` is a joint co-tile for `F : ι → Finset G` if and only if
`finConv (F i) 1_A = 1` for every `i`. -/
theorem isJointCotile_iff_finConv_indicator {G : Type*} [AddCommGroup G] {ι : Type*}
    (F : ι → Finset G) (A : Set G) :
    IsJointCotile F A ↔ ∀ i (x : G), finConv (F i) (Set.indicator A (fun _ ↦ (1 : ℝ))) x = 1 := by
  simp only [isJointCotile_iff, isComplement_iff_finConv_indicator]

/-- A family of finite tiles `F : Fin k → Finset (Fin d → ℤ)` is normalized and independent if
each `F i` contains `0`, and every selection `v i ∈ F i \ {0}` is `ℚ`-linearly independent. -/
def IsNormalizedIndependent {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ)) : Prop :=
  (∀ i, (0 : Fin d → ℤ) ∈ F i) ∧
    ∀ v : Fin k → (Fin d → ℤ), (∀ i, v i ∈ F i ∧ v i ≠ 0) →
      LinearIndependent ℚ (fun i j ↦ (v i j : ℚ))

/-- Definitional unfolding of `IsNormalizedIndependent`. -/
theorem isNormalizedIndependent_def {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ)) :
    IsNormalizedIndependent F =
      ((∀ i, (0 : Fin d → ℤ) ∈ F i) ∧ ∀ v : Fin k → (Fin d → ℤ),
        (∀ i, v i ∈ F i ∧ v i ≠ 0) → LinearIndependent ℚ (fun i j ↦ (v i j : ℚ))) := rfl

/-- Characterization of `IsNormalizedIndependent`. -/
@[simp, grind =]
theorem isNormalizedIndependent_iff {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ)) :
    IsNormalizedIndependent F ↔
      (∀ i, (0 : Fin d → ℤ) ∈ F i) ∧ ∀ v : Fin k → (Fin d → ℤ),
        (∀ i, v i ∈ F i ∧ v i ≠ 0) → LinearIndependent ℚ (fun i j ↦ (v i j : ℚ)) := Iff.rfl

/-- A family of integer vectors `v : Fin k → (Fin d → ℤ)` is `ℚ`-linearly independent if and
only if it is `ℤ`-linearly independent. -/
theorem linearIndependent_rat_iff_int {d k : ℕ} {v : Fin k → (Fin d → ℤ)} :
    LinearIndependent ℚ (fun i j ↦ (v i j : ℚ)) ↔ LinearIndependent ℤ v := by
  simpa [Function.comp_def] using
    (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ) (v := v))

/-- Equivalent formulation of `IsNormalizedIndependent` using `ℤ`-linear independence. -/
theorem isNormalizedIndependent_iff_int {d k : ℕ} (F : Fin k → Finset (Fin d → ℤ)) :
    IsNormalizedIndependent F ↔
      (∀ i, (0 : Fin d → ℤ) ∈ F i) ∧
        ∀ v : Fin k → (Fin d → ℤ), (∀ i, v i ∈ F i ∧ v i ≠ 0) → LinearIndependent ℤ v := by
  simp only [isNormalizedIndependent_iff, linearIndependent_rat_iff_int]

/-- Every nonzero selection `v i ∈ F i \ {0}` from a normalized independent family is
`ℤ`-linearly independent. -/
theorem IsNormalizedIndependent.linearIndependent_int {d k : ℕ} {F : Fin k → Finset (Fin d → ℤ)}
    (hF : IsNormalizedIndependent F) {v : Fin k → (Fin d → ℤ)}
    (hv : ∀ i, v i ∈ F i ∧ v i ≠ 0) : LinearIndependent ℤ v :=
  linearIndependent_rat_iff_int.mp (hF.2 v hv)

end TilingsAndConfigs

/-! ### Section 2: Periodicity and Piecewise Periodicity -/

section Periodicity

/-- A function `u : G → α` has period subgroup `L : AddSubgroup G` if `u (x + h) = u x` for all
`x : G` and `h ∈ L`. -/
def HasPeriodSubgroup {G α : Type*} [AddCommGroup G] (u : G → α) (L : AddSubgroup G) : Prop :=
  ∀ x, ∀ h ∈ L, u (x + h) = u x

/-- Definitional unfolding of `HasPeriodSubgroup`. -/
theorem hasPeriodSubgroup_def {G α : Type*} [AddCommGroup G] (u : G → α) (L : AddSubgroup G) :
    HasPeriodSubgroup u L = ∀ x, ∀ h ∈ L, u (x + h) = u x := rfl

/-- Characterization of `HasPeriodSubgroup`. -/
@[simp, grind =]
theorem hasPeriodSubgroup_iff {G α : Type*} [AddCommGroup G] (u : G → α) (L : AddSubgroup G) :
    HasPeriodSubgroup u L ↔ ∀ x, ∀ h ∈ L, u (x + h) = u x := Iff.rfl

theorem HasPeriodSubgroup.apply {G α : Type*} [AddCommGroup G] {u : G → α} {L : AddSubgroup G}
    (hu : HasPeriodSubgroup u L) (x : G) {h : G} (hh : h ∈ L) : u (x + h) = u x := hu x h hh

theorem HasPeriodSubgroup.apply_sub {G α : Type*} [AddCommGroup G] {u : G → α}
    {L : AddSubgroup G} (hu : HasPeriodSubgroup u L) (x : G) {h : G} (hh : h ∈ L) :
    u (x - h) = u x := by simpa [sub_eq_add_neg] using hu x (-h) (L.neg_mem hh)

/-- Passing to a smaller period subgroup preserves `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.mono {G α : Type*} [AddCommGroup G] {u : G → α}
    {L₁ L₂ : AddSubgroup G} (hu : HasPeriodSubgroup u L₂) (hle : L₁ ≤ L₂) :
    HasPeriodSubgroup u L₁ := fun x h hh ↦ hu x h (hle hh)

/-- Every function has the trivial period subgroup `⊥`. -/
theorem hasPeriodSubgroup_bot {G α : Type*} [AddCommGroup G] (u : G → α) :
    HasPeriodSubgroup u ⊥ := fun x h hh ↦ by rw [AddSubgroup.mem_bot.mp hh, add_zero]

/-- Every constant function has any period subgroup `L`. -/
theorem hasPeriodSubgroup_const {G α : Type*} [AddCommGroup G] (c : α) (L : AddSubgroup G) :
    HasPeriodSubgroup (fun _ : G ↦ c) L := fun _ _ _ ↦ rfl

/-- If `u` is periodic along both `L₁` and `L₂`, then `u` is periodic along `L₁ ⊔ L₂`. -/
theorem HasPeriodSubgroup.sup {G α : Type*} [AddCommGroup G] {u : G → α}
    {L₁ L₂ : AddSubgroup G} (h₁ : HasPeriodSubgroup u L₁) (h₂ : HasPeriodSubgroup u L₂) :
    HasPeriodSubgroup u (L₁ ⊔ L₂) := by
  intro x h hh
  obtain ⟨h₁', hh₁', h₂', hh₂', rfl⟩ := AddSubgroup.mem_sup.mp hh
  rw [← add_assoc, h₂ _ h₂' hh₂', h₁ _ h₁' hh₁']

/-- Pointwise sum preserves `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.add {G α : Type*} [AddCommGroup G] [Add α] {u v : G → α}
    {L : AddSubgroup G} (hu : HasPeriodSubgroup u L) (hv : HasPeriodSubgroup v L) :
    HasPeriodSubgroup (u + v) L := fun x h hh ↦ by simp [hu x h hh, hv x h hh]

/-- Pointwise negation preserves `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.neg {G α : Type*} [AddCommGroup G] [Neg α] {u : G → α}
    {L : AddSubgroup G} (hu : HasPeriodSubgroup u L) :
    HasPeriodSubgroup (-u) L := fun x h hh ↦ by simp [hu x h hh]

/-- Pointwise subtraction preserves `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.sub {G α : Type*} [AddCommGroup G] [Sub α] {u v : G → α}
    {L : AddSubgroup G} (hu : HasPeriodSubgroup u L) (hv : HasPeriodSubgroup v L) :
    HasPeriodSubgroup (u - v) L := fun x h hh ↦ by simp [hu x h hh, hv x h hh]

/-- Pointwise scalar multiplication preserves `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.smul {G R α : Type*} [AddCommGroup G] [SMul R α] {u : G → α}
    {L : AddSubgroup G} (c : R) (hu : HasPeriodSubgroup u L) :
    HasPeriodSubgroup (c • u) L := fun x h hh ↦ by simp [hu x h hh]

/-- Finite sums preserve `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.sum {G α ι : Type*} [AddCommGroup G] [AddCommMonoid α]
    {s : Finset ι} {f : ι → G → α} {L : AddSubgroup G}
    (hf : ∀ i ∈ s, HasPeriodSubgroup (f i) L) :
    HasPeriodSubgroup (∑ i ∈ s, f i) L := fun x h hh ↦ by
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi x h hh

/-- Group translation preserves `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.translate {G α : Type*} [AddCommGroup G] {u : G → α}
    {L : AddSubgroup G} (hu : HasPeriodSubgroup u L) (z : G) :
    HasPeriodSubgroup (fun x ↦ u (x + z)) L := fun x h hh ↦ by
  simpa [add_right_comm] using hu (x + z) h hh

/-- Finite convolution preserves `HasPeriodSubgroup`. -/
theorem HasPeriodSubgroup.finConv {G E : Type*} [AddCommGroup G] [AddCommMonoid E]
    (F : Finset G) {u : G → E} {L : AddSubgroup G} (hu : HasPeriodSubgroup u L) :
    HasPeriodSubgroup (finConv F u) L := fun x h hh ↦ by
  simp only [finConv_apply]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [add_sub_right_comm]; exact hu (x - f) h hh

/-- A function `u : (Fin d → ℤ) → α` is `j`-periodic if it admits a period sublattice
`L : Submodule ℤ (Fin d → ℤ)` of rank `j`. -/
def IsJPeriodic {d : ℕ} {α : Type*} (j : ℕ) (u : (Fin d → ℤ) → α) : Prop :=
  ∃ L : Submodule ℤ (Fin d → ℤ), Module.finrank ℤ L = j ∧ HasPeriodSubgroup u L.toAddSubgroup

/-- Definitional unfolding of `IsJPeriodic`. -/
theorem isJPeriodic_def {d : ℕ} {α : Type*} (j : ℕ) (u : (Fin d → ℤ) → α) :
    IsJPeriodic j u = ∃ L : Submodule ℤ (Fin d → ℤ),
      Module.finrank ℤ L = j ∧ HasPeriodSubgroup u L.toAddSubgroup := rfl

/-- Characterization of `IsJPeriodic`. -/
@[simp, grind =]
theorem isJPeriodic_iff {d : ℕ} {α : Type*} (j : ℕ) (u : (Fin d → ℤ) → α) :
    IsJPeriodic j u ↔ ∃ L : Submodule ℤ (Fin d → ℤ),
      Module.finrank ℤ L = j ∧ HasPeriodSubgroup u L.toAddSubgroup := Iff.rfl

/-- Translation preserves `j`-periodicity. -/
theorem IsJPeriodic.translate {d : ℕ} {α : Type*} {j : ℕ} {u : (Fin d → ℤ) → α}
    (hu : IsJPeriodic j u) (z : Fin d → ℤ) : IsJPeriodic j (fun x ↦ u (x + z)) := by
  obtain ⟨L, hrank, hper⟩ := hu; exact ⟨L, hrank, hper.translate z⟩

/-- Decreasing the rank parameter preserves `IsJPeriodic`: if `u` is `j`-periodic and `j' ≤ j`,
then `u` is `j'`-periodic. -/
theorem IsJPeriodic.mono_rank {d j j' : ℕ} {α : Type*} {u : (Fin d → ℤ) → α}
    (hu : IsJPeriodic j u) (hj : j' ≤ j) : IsJPeriodic j' u := by
  obtain ⟨L, hrank, hper⟩ := hu
  let b : Module.Basis (Fin j) ℤ L := Module.finBasisOfFinrankEq ℤ L hrank
  let v : Fin j' → (Fin d → ℤ) := fun i ↦ (b (Fin.castLE hj i) : Fin d → ℤ)
  have hv_li : LinearIndependent ℤ v :=
    (b.linearIndependent.comp (Fin.castLE hj) (Fin.castLE_injective hj)).map'
      L.subtype L.ker_subtype
  let L' : Submodule ℤ (Fin d → ℤ) := Submodule.span ℤ (Set.range v)
  have hL'_le : L' ≤ L := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact (b (Fin.castLE hj i)).2)
  refine ⟨L', ?_, hper.mono (fun _ hx ↦ hL'_le hx)⟩
  simpa [L'] using finrank_span_eq_card hv_li

/-- A function on `ℤ^d` is codimension-one periodic if it is `(d - 1)`-periodic. -/
def IsCodimOnePeriodic {d : ℕ} {α : Type*} (u : (Fin d → ℤ) → α) : Prop := IsJPeriodic (d - 1) u

/-- Definitional unfolding of `IsCodimOnePeriodic`. -/
theorem isCodimOnePeriodic_def {d : ℕ} {α : Type*} (u : (Fin d → ℤ) → α) :
    IsCodimOnePeriodic u = IsJPeriodic (d - 1) u := rfl

/-- Characterization of `IsCodimOnePeriodic`. -/
@[simp, grind =]
theorem isCodimOnePeriodic_iff {d : ℕ} {α : Type*} (u : (Fin d → ℤ) → α) :
    IsCodimOnePeriodic u ↔ IsJPeriodic (d - 1) u := Iff.rfl

/-- A function `u : G → α` is fully periodic if it admits a finite-index period subgroup. -/
def IsFullyPeriodic {G α : Type*} [AddCommGroup G] (u : G → α) : Prop :=
  ∃ L : AddSubgroup G, L.FiniteIndex ∧ HasPeriodSubgroup u L

/-- Definitional unfolding of `IsFullyPeriodic`. -/
theorem isFullyPeriodic_def {G α : Type*} [AddCommGroup G] (u : G → α) :
    IsFullyPeriodic u = ∃ L : AddSubgroup G, L.FiniteIndex ∧ HasPeriodSubgroup u L := rfl

/-- Characterization of `IsFullyPeriodic`. -/
@[simp, grind =]
theorem isFullyPeriodic_iff {G α : Type*} [AddCommGroup G] (u : G → α) :
    IsFullyPeriodic u ↔ ∃ L : AddSubgroup G, L.FiniteIndex ∧ HasPeriodSubgroup u L := Iff.rfl

/-- On `ℤ^d`, a function is fully periodic if and only if it is periodic with respect to a
positive scalar lattice `q • ℤ^d`. -/
theorem isFullyPeriodic_iff_exists_scalar_period {d : ℕ} {α : Type*} (u : (Fin d → ℤ) → α) :
    IsFullyPeriodic u ↔ ∃ q : ℕ, 1 ≤ q ∧ ∀ x y, u (x + (q : ℤ) • y) = u x := by
  constructor
  · rintro ⟨L, hfin, hper⟩
    have hne : L.index ≠ 0 := hfin.index_ne_zero
    refine ⟨L.index, Nat.one_le_iff_ne_zero.mpr hne, fun x y ↦ ?_⟩
    exact hper x _ (by simpa [natCast_zsmul] using L.nsmul_index_mem y)
  · rintro ⟨q, hq, hper⟩
    have : NeZero q := ⟨by omega⟩
    let φ : (Fin d → ℤ) →+ (Fin d → ZMod q) :=
      AddMonoidHom.compLeft (Int.castAddHom (ZMod q)) (Fin d)
    have hker_fin : φ.ker.FiniteIndex := by
      let _ : Finite ((Fin d → ℤ) ⧸ φ.ker) :=
        Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange φ).injective
      exact ⟨AddSubgroup.index_ne_zero_of_finite⟩
    refine ⟨φ.ker, hker_fin, fun x h hh ↦ ?_⟩
    have hdvd : ∀ i : Fin d, (q : ℤ) ∣ h i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (h i) q).mp
        (congrFun (AddMonoidHom.mem_ker.mp hh) i)
    choose y hy using hdvd
    have hEq : h = (q : ℤ) • y := by ext i; simpa [smul_eq_mul] using hy i
    rw [hEq]; exact hper x y

/-- A fully periodic function on `ℤ^d` is `d`-periodic. -/
theorem IsFullyPeriodic.isJPeriodic_finrank {d : ℕ} {α : Type*} {u : (Fin d → ℤ) → α}
    (hu : IsFullyPeriodic u) : IsJPeriodic d u := by
  obtain ⟨q, hq, hper⟩ := (isFullyPeriodic_iff_exists_scalar_period u).mp hu
  let f : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) := (q : ℤ) • LinearMap.id
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    ext i; exact mul_left_cancel₀ (by positivity) (congrFun hxy i)
  refine ⟨LinearMap.range f, ?_, fun x h hh ↦ ?_⟩
  · rw [LinearMap.finrank_range_of_inj hfinj, Module.finrank_pi, Fintype.card_fin]
  · obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hh; exact hper x y

/-- Every fully periodic function on `ℤ^d` is codimension-one periodic. -/
theorem IsFullyPeriodic.isCodimOnePeriodic {d : ℕ} {α : Type*} {u : (Fin d → ℤ) → α}
    (hu : IsFullyPeriodic u) : IsCodimOnePeriodic u :=
  hu.isJPeriodic_finrank.mono_rank (Nat.sub_le d 1)

/-- A subset `A ⊆ ℤ^d` is piecewise `j`-periodic if it is a finite disjoint union of subsets
whose indicator functions are `j`-periodic. -/
def IsPiecewiseJPeriodic {d : ℕ} (j : ℕ) (A : Set (Fin d → ℤ)) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set (Fin d → ℤ)),
    Pairwise (Function.onFun Disjoint P) ∧
      (∀ i, IsJPeriodic j (Set.indicator (P i) (fun _ ↦ (1 : ℝ)))) ∧ A = ⋃ i, P i

/-- Definitional unfolding of `IsPiecewiseJPeriodic`. -/
theorem isPiecewiseJPeriodic_def {d : ℕ} (j : ℕ) (A : Set (Fin d → ℤ)) :
    IsPiecewiseJPeriodic j A = ∃ (m : ℕ) (P : Fin m → Set (Fin d → ℤ)),
      Pairwise (Function.onFun Disjoint P) ∧
        (∀ i, IsJPeriodic j (Set.indicator (P i) (fun _ ↦ (1 : ℝ)))) ∧ A = ⋃ i, P i := rfl

/-- Characterization of `IsPiecewiseJPeriodic`. -/
@[simp, grind =]
theorem isPiecewiseJPeriodic_iff {d : ℕ} (j : ℕ) (A : Set (Fin d → ℤ)) :
    IsPiecewiseJPeriodic j A ↔ ∃ (m : ℕ) (P : Fin m → Set (Fin d → ℤ)),
      Pairwise (Function.onFun Disjoint P) ∧
        (∀ i, IsJPeriodic j (Set.indicator (P i) (fun _ ↦ (1 : ℝ)))) ∧ A = ⋃ i, P i := Iff.rfl

/-- Decreasing the rank parameter preserves `IsPiecewiseJPeriodic`. -/
theorem IsPiecewiseJPeriodic.mono_rank {d j j' : ℕ} {A : Set (Fin d → ℤ)}
    (hA : IsPiecewiseJPeriodic j A) (hj : j' ≤ j) : IsPiecewiseJPeriodic j' A := by
  obtain ⟨m, P, hdisj, hper, hU⟩ := hA
  exact ⟨m, P, hdisj, fun i ↦ (hper i).mono_rank hj, hU⟩

/-- A subset whose indicator is `j`-periodic is piecewise `j`-periodic (with one piece). -/
theorem IsJPeriodic.isPiecewiseJPeriodic {d j : ℕ} {A : Set (Fin d → ℤ)}
    (hA : IsJPeriodic j (Set.indicator A (fun _ ↦ (1 : ℝ)))) : IsPiecewiseJPeriodic j A :=
  ⟨1, fun _ ↦ A, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ hA,
    (Set.iUnion_const A).symm⟩

/-- A subset `A ⊆ ℤ^d` is piecewise codimension-one periodic if it is piecewise
`(d - 1)`-periodic. -/
def IsPiecewiseCodimOnePeriodic {d : ℕ} (A : Set (Fin d → ℤ)) : Prop :=
  IsPiecewiseJPeriodic (d - 1) A

/-- Definitional unfolding of `IsPiecewiseCodimOnePeriodic`. -/
theorem isPiecewiseCodimOnePeriodic_def {d : ℕ} (A : Set (Fin d → ℤ)) :
    IsPiecewiseCodimOnePeriodic A = IsPiecewiseJPeriodic (d - 1) A := rfl

/-- Characterization of `IsPiecewiseCodimOnePeriodic`. -/
@[simp, grind =]
theorem isPiecewiseCodimOnePeriodic_iff {d : ℕ} (A : Set (Fin d → ℤ)) :
    IsPiecewiseCodimOnePeriodic A ↔ IsPiecewiseJPeriodic (d - 1) A := Iff.rfl

/-- A subset whose indicator is fully periodic is piecewise codimension-one periodic. -/
theorem IsFullyPeriodic.isPiecewiseCodimOnePeriodic {d : ℕ} {A : Set (Fin d → ℤ)}
    (hA : IsFullyPeriodic (Set.indicator A (fun _ ↦ (1 : ℝ)))) : IsPiecewiseCodimOnePeriodic A :=
  hA.isCodimOnePeriodic.isPiecewiseJPeriodic

end Periodicity

/-! ### Section 3: Translation Orbit Closures -/

section OrbitClosure

/-- The `Γ`-orbit closure of a configuration `a : G → ℝ` in the product topology on `G → ℝ`. -/
def shiftOrbitClosure {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (a : G → ℝ) :
    Set (G → ℝ) :=
  closure (Set.range fun h : Γ ↦ fun x ↦ a (x + h))

/-- Definitional unfolding of `shiftOrbitClosure`. -/
theorem shiftOrbitClosure_def {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (a : G → ℝ) :
    shiftOrbitClosure Γ a = closure (Set.range fun h : Γ ↦ fun x ↦ a (x + h)) :=
  rfl

/-- Membership characterization for `shiftOrbitClosure`. -/
theorem mem_shiftOrbitClosure_iff {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G)
    (a b : G → ℝ) :
    b ∈ shiftOrbitClosure Γ a ↔
      b ∈ closure (Set.range fun h : Γ ↦ fun x ↦ a (x + h)) :=
  Iff.rfl

/-- The base configuration `a` belongs to its own orbit closure. -/
theorem self_mem_shiftOrbitClosure {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G)
    (a : G → ℝ) :
    a ∈ shiftOrbitClosure Γ a :=
  subset_closure ⟨0, by simp⟩

/-- Orbit closures are monotone with respect to subgroup inclusion. -/
theorem shiftOrbitClosure_mono {G : Type*} [AddCommGroup G] {Γ' Γ : AddSubgroup G}
    (hle : Γ' ≤ Γ) (a : G → ℝ) :
    shiftOrbitClosure Γ' a ⊆ shiftOrbitClosure Γ a := by
  refine closure_mono ?_
  rintro _ ⟨⟨h, hh⟩, rfl⟩
  exact ⟨⟨h, hle hh⟩, rfl⟩

/-- Being a Boolean configuration is preserved by taking orbit closures. -/
theorem IsBooleanConfig.shiftOrbitClosure {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G}
    {a b : G → ℝ} (ha : IsBooleanConfig a) (hb : b ∈ shiftOrbitClosure Γ a) :
    IsBooleanConfig b := by
  intro x
  let S : Set (G → ℝ) := (fun u : G → ℝ ↦ u x) ⁻¹' {(0 : ℝ), 1}
  have h01 : IsClosed ({(0 : ℝ), 1} : Set ℝ) := Set.Finite.isClosed (by simp)
  have hS_closed : IsClosed S := h01.preimage (continuous_apply x)
  have hrange : (Set.range fun h : Γ ↦ fun y ↦ a (y + h)) ⊆ S := by
    rintro _ ⟨h, rfl⟩
    exact ha (x + h)
  exact (closure_minimal hrange hS_closed) hb

/-- Pointwise bounds `a x ∈ [l, u]` are preserved by taking orbit closures. -/
theorem mem_Icc_of_mem_shiftOrbitClosure {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G}
    {a b : G → ℝ} {l u : ℝ} (ha : ∀ x, a x ∈ Set.Icc l u)
    (hb : b ∈ shiftOrbitClosure Γ a) :
    ∀ x, b x ∈ Set.Icc l u := by
  intro x
  let S : Set (G → ℝ) := (fun f : G → ℝ ↦ f x) ⁻¹' Set.Icc l u
  have hS_closed : IsClosed S := isClosed_Icc.preimage (continuous_apply x)
  have hrange : (Set.range fun h : Γ ↦ fun y ↦ a (y + h)) ⊆ S := by
    rintro _ ⟨h, rfl⟩
    exact ha (x + h)
  exact (closure_minimal hrange hS_closed) hb

/-- The tiling convolution equation `finConv F b = 1` is preserved under orbit closures. -/
theorem finConv_eq_one_of_mem_shiftOrbitClosure {G : Type*} [AddCommGroup G]
    {Γ : AddSubgroup G} (F : Finset G) {a b : G → ℝ}
    (ha : ∀ x, finConv F a x = 1) (hb : b ∈ shiftOrbitClosure Γ a) :
    ∀ x, finConv F b x = 1 := by
  intro x
  let S : Set (G → ℝ) := {u | finConv F u x = 1}
  have hcont : Continuous fun u : G → ℝ ↦ finConv F u x :=
    continuous_finsetSum _ fun f _ ↦ continuous_apply (x - f)
  have hS_closed : IsClosed S := isClosed_singleton.preimage hcont
  have hrange : (Set.range fun h : Γ ↦ fun y ↦ a (y + h)) ⊆ S := by
    rintro _ ⟨h, rfl⟩
    change finConv F (fun y ↦ a (y + h)) x = 1
    rw [finConv_translate]
    exact ha (x + h)
  exact (closure_minimal hrange hS_closed) hb

/-- Orbit closures are invariant under translation by elements of `Γ`. -/
theorem translate_mem_shiftOrbitClosure {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G}
    {a b : G → ℝ} (hb : b ∈ shiftOrbitClosure Γ a) {h : G} (hh : h ∈ Γ) :
    (fun x ↦ b (x + h)) ∈ shiftOrbitClosure Γ a := by
  let T : (G → ℝ) → (G → ℝ) := fun u x ↦ u (x + h)
  have hT_cont : Continuous T := continuous_pi fun x ↦ continuous_apply (x + h)
  have hT_range :
      T '' (Set.range fun k : Γ ↦ fun y ↦ a (y + k)) ⊆ shiftOrbitClosure Γ a := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine subset_closure ⟨k + ⟨h, hh⟩, ?_⟩
    ext x
    simp [T, add_assoc, add_comm (k : G) h]
  have hcl : T '' shiftOrbitClosure Γ a ⊆ shiftOrbitClosure Γ a :=
    (image_closure_subset_closure_image hT_cont).trans
      ((closure_mono hT_range).trans_eq closure_closure)
  exact hcl (Set.mem_image_of_mem T hb)

end OrbitClosure

end


/-! ### Section 4: Scaled Sublattices -/

@[expose] public section

/-- The scaled sublattice `q • L = {q • h | h ∈ L}` inside `ℤ^d`. -/
def scaleLattice {d : ℕ} (q : ℤ) (L : Submodule ℤ (Fin d → ℤ)) : Submodule ℤ (Fin d → ℤ) :=
  L.map (q • LinearMap.id)

/-- Definitional unfolding of `scaleLattice`. -/
theorem scaleLattice_def {d : ℕ} (q : ℤ) (L : Submodule ℤ (Fin d → ℤ)) :
    scaleLattice q L = L.map (q • LinearMap.id) := rfl

/-- Membership characterization for `scaleLattice`. -/
@[simp, grind =]
theorem mem_scaleLattice_iff {d : ℕ} (q : ℤ) (L : Submodule ℤ (Fin d → ℤ)) (x : Fin d → ℤ) :
    x ∈ scaleLattice q L ↔ ∃ h ∈ L, q • h = x := by
  simp [scaleLattice]

/-- Scaling by a nonzero integer preserves the `ℤ`-rank of a sublattice of `ℤ^d`. -/
theorem finrank_scaleLattice {d : ℕ} {q : ℤ} (hq : q ≠ 0) (L : Submodule ℤ (Fin d → ℤ)) :
    Module.finrank ℤ (scaleLattice q L) = Module.finrank ℤ L := by
  let f : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) := q • LinearMap.id
  have hinj : Function.Injective f := fun x y hxy ↦ by
    ext i; exact mul_left_cancel₀ hq (congrFun hxy i)
  exact (L.equivMapOfInjective f hinj).symm.finrank_eq

/-- Periodicity under `scaleLattice q L` is equivalent to invariance under `q • h` for `h ∈ L`. -/
theorem hasPeriodSubgroup_scaleLattice_iff {d : ℕ} {α : Type*} (q : ℤ)
    (L : Submodule ℤ (Fin d → ℤ)) (u : (Fin d → ℤ) → α) :
    HasPeriodSubgroup u (scaleLattice q L).toAddSubgroup ↔
      ∀ x, ∀ h ∈ L, u (x + q • h) = u x := by
  simp only [hasPeriodSubgroup_iff, Submodule.mem_toAddSubgroup, mem_scaleLattice_iff]
  exact ⟨fun H x h hh ↦ H x (q • h) ⟨h, hh, rfl⟩, by rintro H x _ ⟨h, hh, rfl⟩; exact H x h hh⟩

/-- Divisibility `q₁ ∣ q₂` reverses inclusion of scaled sublattices:
`scaleLattice q₂ L ≤ scaleLattice q₁ L`. -/
theorem scaleLattice_le_of_dvd {d : ℕ} {q₁ q₂ : ℤ} (hdvd : q₁ ∣ q₂)
    (L : Submodule ℤ (Fin d → ℤ)) :
    scaleLattice q₂ L ≤ scaleLattice q₁ L := by
  rintro x ⟨h, hh, rfl⟩
  obtain ⟨k, rfl⟩ := hdvd
  refine ⟨k • h, L.smul_mem k hh, ?_⟩
  simp [mul_smul]

end

end JointTiling
