module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equivariant Periodic Solutions: Symmetries, Invariant Inner Products, and Connectivity

This module provides foundational definitions and topological-algebraic tools for equivariant
autonomous ODEs with finite symmetry groups over finite-dimensional real vector spaces,
formalized under standard Lean axioms.

## Main declarations

### Section 1: Fixed subspaces, singular sets, symmetries, and $H/K$ conditions
* `PaperLib.Dynamics.fixedSubspace`, `PaperLib.Dynamics.fixedSubspaceSet`: the subspace of $K$-fixed
  vectors.
* `PaperLib.Dynamics.singularSet`, `PaperLib.Dynamics.singularSubspace`: points in $\mathrm{Fix}(K)$
  fixed by some element outside $K$.
* `PaperLib.Dynamics.IsIsotropySubgroup`: predicate expressing that $K$ is the full isotropy group
  of some point.
* `PaperLib.Dynamics.IsRepEquivariant`: $\Gamma$-equivariance of a vector field under a
  representation.
* `PaperLib.Dynamics.IsPeriodicODESol`: non-constant $T$-periodic solution of $\dot x = f(x)$.
* `PaperLib.Dynamics.spatialSymmetry`, `PaperLib.Dynamics.spatioTemporalSymmetry`: the spatial and
  spatio-temporal symmetry subgroups $K$ and $H$ of a trajectory.
* `PaperLib.Dynamics.HasEquivariantPeriodicSolution`,
  `PaperLib.Dynamics.HasLocLipEquivariantPeriodicSolution`: existence of smooth (respectively
  locally Lipschitz) $\Gamma$-equivariant vector fields admitting a periodic solution with symmetry
  pair $(K, H)$.
* `PaperLib.Dynamics.HKConditions`: the algebraic and topological $H/K$ conditions for the existence
  of a periodic solution with symmetry pair $(K, H)$, together with
  `PaperLib.Dynamics.fixes_connectedComponentIn_iff`.

### Section 2: Averaged invariant inner product space
* `PaperLib.Dynamics.EquivariantInnerSpace`: a finite-dimensional real inner product space
  continuously linearly isomorphic to $V$ on which $\Gamma$ acts by linear isometries.
* `PaperLib.Dynamics.exists_equivariantInnerSpace`: existence of an invariant inner product space
  via group averaging.
* `PaperLib.Dynamics.hasEquivariantPeriodicSolution_iff_of_continuousLinearEquiv`,
  `PaperLib.Dynamics.hasEquivariantPeriodicSolution_iff_of_linearEquiv`: equivariant transfer of
  periodic ODE solutions across linear equivalences.

### Section 3: Subspace-complement path-connectedness and hyperplane separation
* `PaperLib.Dynamics.isPathConnected_compl_iUnion_subspace_of_codim_ge_two`: the complement of a
  finite union of subspaces of codimension at least $2$ in a finite-dimensional real normed space is
  path-connected.
* `PaperLib.Dynamics.connectedComponentIn_compl_ker_pos`,
  `PaperLib.Dynamics.connectedComponentIn_compl_ker_neg`,
  `PaperLib.Dynamics.not_fixes_connectedComponentIn_of_negates_linearMap`: connected components of
  the complement of a hyperplane and non-invariance under maps negating a defining functional.
-/

public section

namespace PaperLib.Dynamics

section Symmetries

section Algebraic

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℝ V]

/-- The subspace of `V` consisting of vectors fixed pointwise by `K`. -/
noncomputable def fixedSubspace (ρ : Representation ℝ Γ V) (K : Subgroup Γ) : Submodule ℝ V :=
  Representation.invariants (ρ.comp K.subtype)

/-- The underlying set of vectors in `V` fixed pointwise by `K`. -/
@[expose] noncomputable def fixedSubspaceSet (ρ : Representation ℝ Γ V) (K : Subgroup Γ) : Set V :=
  (fixedSubspace ρ K : Set V)

/-- Definitional expansion of `fixedSubspace`. -/
theorem fixedSubspace_def (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    fixedSubspace ρ K = Representation.invariants (ρ.comp K.subtype) := by
  rfl

/-- Definitional expansion of `fixedSubspaceSet`. -/
theorem fixedSubspaceSet_def (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    fixedSubspaceSet ρ K = (fixedSubspace ρ K : Set V) := by
  rfl

/-- Membership characterization for `fixedSubspace`. -/
@[grind =]
theorem mem_fixedSubspace_iff (ρ : Representation ℝ Γ V) (K : Subgroup Γ) (x : V) :
    x ∈ fixedSubspace ρ K ↔ ∀ γ ∈ K, ρ γ x = x := by
  change (∀ γ : K, ρ γ.1 x = x) ↔ ∀ γ ∈ K, ρ γ x = x
  exact Subtype.forall

/-- Membership characterization for `fixedSubspaceSet`. -/
@[grind =]
theorem mem_fixedSubspaceSet_iff (ρ : Representation ℝ Γ V) (K : Subgroup Γ) (x : V) :
    x ∈ fixedSubspaceSet ρ K ↔ ∀ γ ∈ K, ρ γ x = x :=
  mem_fixedSubspace_iff ρ K x

/-- The subspace of `V` fixed by `K` and by `γ`. -/
noncomputable def singularSubspace (ρ : Representation ℝ Γ V) (K : Subgroup Γ) (γ : Γ) :
    Submodule ℝ V :=
  LinearMap.ker (ρ γ - LinearMap.id) ⊓ fixedSubspace ρ K

/-- Definitional expansion of `singularSubspace`. -/
theorem singularSubspace_def (ρ : Representation ℝ Γ V) (K : Subgroup Γ) (γ : Γ) :
    singularSubspace ρ K γ = LinearMap.ker (ρ γ - LinearMap.id) ⊓ fixedSubspace ρ K := by
  rfl

/-- Membership characterization for `singularSubspace`. -/
@[grind =]
theorem mem_singularSubspace_iff (ρ : Representation ℝ Γ V) (K : Subgroup Γ) (γ : Γ) (x : V) :
    x ∈ singularSubspace ρ K γ ↔ ρ γ x = x ∧ ∀ k ∈ K, ρ k x = x := by
  simp [singularSubspace, sub_eq_zero, mem_fixedSubspace_iff]

/-- The singular set of `K`: vectors in `fixedSubspace ρ K` fixed by some element outside `K`. -/
def singularSet (ρ : Representation ℝ Γ V) (K : Subgroup Γ) : Set V :=
  {x | x ∈ fixedSubspace ρ K ∧ ∃ γ : Γ, γ ∉ K ∧ ρ γ x = x}

/-- Definitional expansion of `singularSet`. -/
theorem singularSet_def (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    singularSet ρ K = {x | x ∈ fixedSubspace ρ K ∧ ∃ γ : Γ, γ ∉ K ∧ ρ γ x = x} := by
  rfl

/-- Membership characterization for `singularSet`. -/
@[grind =]
theorem mem_singularSet_iff (ρ : Representation ℝ Γ V) (K : Subgroup Γ) (x : V) :
    x ∈ singularSet ρ K ↔ (∀ k ∈ K, ρ k x = x) ∧ ∃ γ : Γ, γ ∉ K ∧ ρ γ x = x := by
  simp [singularSet, mem_fixedSubspace_iff]

/-- The singular set of `K` is the union of `singularSubspace ρ K γ` over `γ ∉ K`. -/
theorem singularSet_eq_iUnion (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    singularSet ρ K = ⋃ γ : {γ : Γ // γ ∉ K}, (singularSubspace ρ K γ.1 : Set V) := by
  ext x
  simp only [mem_singularSet_iff, Set.mem_iUnion, SetLike.mem_coe, mem_singularSubspace_iff,
    Subtype.exists]
  constructor
  · rintro ⟨hxK, γ, hγ, hxγ⟩
    exact ⟨γ, hγ, hxγ, hxK⟩
  · rintro ⟨γ, hγ, hxγ, hxK⟩
    exact ⟨hxK, γ, hγ, hxγ⟩

/-- `K` is an isotropy subgroup of `ρ` if some vector in `V` has stabilizer exactly `K`. -/
def IsIsotropySubgroup (ρ : Representation ℝ Γ V) (K : Subgroup Γ) : Prop :=
  ∃ x : V, ∀ γ : Γ, ρ γ x = x ↔ γ ∈ K

/-- Definitional expansion of `IsIsotropySubgroup`. -/
theorem isIsotropySubgroup_def (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    IsIsotropySubgroup ρ K ↔ ∃ x : V, ∀ γ : Γ, ρ γ x = x ↔ γ ∈ K :=
  Iff.rfl

/-- `K` is an isotropy subgroup iff `fixedSubspaceSet ρ K \ singularSet ρ K` is nonempty. -/
theorem isIsotropySubgroup_iff (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    IsIsotropySubgroup ρ K ↔ (fixedSubspaceSet ρ K \ singularSet ρ K).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · simp only [mem_fixedSubspaceSet_iff]
      intro γ hγ
      exact (hx γ).2 hγ
    · simp only [mem_singularSet_iff, not_and, not_exists]
      intro _ γ hγ hfix
      exact hγ ((hx γ).1 hfix)
  · rintro ⟨x, hxK, hns⟩
    simp only [mem_fixedSubspaceSet_iff] at hxK
    simp only [mem_singularSet_iff, not_and, not_exists] at hns
    refine ⟨x, fun γ ↦ ⟨fun hfix ↦ ?_, fun hγ ↦ hxK γ hγ⟩⟩
    by_contra hγ
    exact hns hxK γ hγ hfix

/-- A map `f : V → V` is `ρ`-equivariant if it commutes with `ρ γ` for all `γ : Γ`. -/
def IsRepEquivariant (ρ : Representation ℝ Γ V) (f : V → V) : Prop :=
  ∀ γ : Γ, ∀ x : V, f (ρ γ x) = ρ γ (f x)

/-- Definitional expansion of `IsRepEquivariant`. -/
theorem isRepEquivariant_def (ρ : Representation ℝ Γ V) (f : V → V) :
    IsRepEquivariant ρ f ↔ ∀ γ : Γ, ∀ x : V, f (ρ γ x) = ρ γ (f x) :=
  Iff.rfl

/-- Characterization of `IsRepEquivariant`. -/
@[grind =]
theorem isRepEquivariant_iff (ρ : Representation ℝ Γ V) (f : V → V) :
    IsRepEquivariant ρ f ↔ ∀ γ : Γ, ∀ x : V, f (ρ γ x) = ρ γ (f x) :=
  Iff.rfl

/-- Conjugating a `ρ`-equivariant map by an intertwining linear equivalence yields a
`σ`-equivariant map. -/
theorem IsRepEquivariant.congr_linearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ρ : Representation ℝ Γ V} {σ : Representation ℝ Γ W} (e : V ≃ₗ[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = σ γ (e x)) {f : V → V} (hf : IsRepEquivariant ρ f) :
    IsRepEquivariant σ (fun y ↦ e (f (e.symm y))) := by
  intro γ y
  have he' : e.symm (σ γ y) = ρ γ (e.symm y) := by
    apply e.injective
    simp [he]
  dsimp only
  rw [he', hf γ (e.symm y), he]

/-- Equivariance is invariant under conjugation by an intertwining linear equivalence. -/
theorem isRepEquivariant_iff_of_linearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ρ : Representation ℝ Γ V} {σ : Representation ℝ Γ W} (e : V ≃ₗ[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = σ γ (e x)) (f : V → V) :
    IsRepEquivariant ρ f ↔ IsRepEquivariant σ (fun y ↦ e (f (e.symm y))) := by
  refine ⟨fun hf ↦ hf.congr_linearEquiv e he, fun hf γ x ↦ ?_⟩
  have h := hf γ (e x)
  dsimp only at h
  rw [← he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← he] at h
  exact e.injective h

/-- The spatial symmetry subgroup of a trajectory `x : ℝ → V`, consisting of all `γ : Γ` fixing
`x t` for every `t : ℝ`. -/
def spatialSymmetry (ρ : Representation ℝ Γ V) (x : ℝ → V) : Subgroup Γ where
  carrier := {γ | ∀ t : ℝ, ρ γ (x t) = x t}
  one_mem' _ := by simp
  mul_mem' {a b} ha hb t := by rw [map_mul, mul_apply_eq_comp, hb t, ha t]
  inv_mem' {a} ha t := by
    have h := congrArg (ρ a⁻¹) (ha t)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
    exact h.symm

/-- Membership characterization for `spatialSymmetry`. -/
@[grind =]
theorem mem_spatialSymmetry_iff (ρ : Representation ℝ Γ V) (x : ℝ → V) (γ : Γ) :
    γ ∈ spatialSymmetry ρ x ↔ ∀ t : ℝ, ρ γ (x t) = x t :=
  Iff.rfl

/-- The spatio-temporal symmetry subgroup of a trajectory `x : ℝ → V`, consisting of all `γ : Γ`
acting on `x` by a constant time shift `t ↦ t + θ`. -/
def spatioTemporalSymmetry (ρ : Representation ℝ Γ V) (x : ℝ → V) : Subgroup Γ where
  carrier := {γ | ∃ θ : ℝ, ∀ t : ℝ, ρ γ (x t) = x (t + θ)}
  one_mem' := ⟨0, fun t ↦ by simp⟩
  mul_mem' {a b} := by
    rintro ⟨θa, ha⟩ ⟨θb, hb⟩
    refine ⟨θa + θb, fun t ↦ ?_⟩
    rw [map_mul, mul_apply_eq_comp, hb t, ha (t + θb), add_assoc, add_comm θb θa]
  inv_mem' {a} := by
    rintro ⟨θ, ha⟩
    refine ⟨-θ, fun t ↦ ?_⟩
    have h := congrArg (ρ a⁻¹) (ha (t - θ))
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      sub_add_cancel] at h
    simpa [sub_eq_add_neg] using h.symm

/-- Membership characterization for `spatioTemporalSymmetry`. -/
@[grind =]
theorem mem_spatioTemporalSymmetry_iff (ρ : Representation ℝ Γ V) (x : ℝ → V) (γ : Γ) :
    γ ∈ spatioTemporalSymmetry ρ x ↔ ∃ θ : ℝ, ∀ t : ℝ, ρ γ (x t) = x (t + θ) :=
  Iff.rfl

/-- Every spatial symmetry of `x` is a spatio-temporal symmetry (with zero phase shift). -/
theorem spatialSymmetry_le_spatioTemporalSymmetry (ρ : Representation ℝ Γ V) (x : ℝ → V) :
    spatialSymmetry ρ x ≤ spatioTemporalSymmetry ρ x :=
  fun _ hγ ↦ ⟨0, fun t ↦ by simpa using hγ t⟩

end Algebraic

section Analytic

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Predicate expressing that `x : ℝ → V` is a non-constant `T`-periodic solution (`T > 0`) of
the autonomous ODE `x' = f(x)`. -/
def IsPeriodicODESol (f : V → V) (x : ℝ → V) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t : ℝ, HasDerivAt x (f (x t)) t) ∧ Function.Periodic x T ∧ ¬ ∀ t : ℝ, x t = x 0

/-- Definitional expansion of `IsPeriodicODESol`. -/
theorem isPeriodicODESol_def (f : V → V) (x : ℝ → V) (T : ℝ) :
    IsPeriodicODESol f x T ↔
      0 < T ∧ (∀ t : ℝ, HasDerivAt x (f (x t)) t) ∧ Function.Periodic x T ∧ ¬ ∀ t : ℝ, x t = x 0 :=
  Iff.rfl

/-- Characterization of `IsPeriodicODESol`. -/
theorem isPeriodicODESol_iff (f : V → V) (x : ℝ → V) (T : ℝ) :
    IsPeriodicODESol f x T ↔
      0 < T ∧ (∀ t : ℝ, HasDerivAt x (f (x t)) t) ∧ Function.Periodic x T ∧ ¬ ∀ t : ℝ, x t = x 0 :=
  Iff.rfl

/-- Any periodic ODE solution is continuous. -/
theorem IsPeriodicODESol.continuous {f : V → V} {x : ℝ → V} {T : ℝ}
    (hx : IsPeriodicODESol f x T) : Continuous x :=
  Differentiable.continuous fun t ↦ (hx.2.1 t).differentiableAt

/-- Existence of a smooth `ρ`-equivariant vector field admitting a non-constant periodic solution
with spatial symmetry `K` and spatio-temporal symmetry `H`. -/
def HasEquivariantPeriodicSolution (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) : Prop :=
  ∃ (f : V → V) (x : ℝ → V) (T : ℝ),
    ContDiff ℝ (⊤ : ℕ∞) f ∧ IsRepEquivariant ρ f ∧ IsPeriodicODESol f x T ∧
      spatialSymmetry ρ x = K ∧ spatioTemporalSymmetry ρ x = H

/-- Definitional expansion of `HasEquivariantPeriodicSolution`. -/
theorem hasEquivariantPeriodicSolution_def (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HasEquivariantPeriodicSolution ρ K H ↔
      ∃ (f : V → V) (x : ℝ → V) (T : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f ∧ IsRepEquivariant ρ f ∧ IsPeriodicODESol f x T ∧
          spatialSymmetry ρ x = K ∧ spatioTemporalSymmetry ρ x = H :=
  Iff.rfl

/-- Characterization of `HasEquivariantPeriodicSolution`. -/
theorem hasEquivariantPeriodicSolution_iff (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HasEquivariantPeriodicSolution ρ K H ↔
      ∃ (f : V → V) (x : ℝ → V) (T : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) f ∧ IsRepEquivariant ρ f ∧ IsPeriodicODESol f x T ∧
          spatialSymmetry ρ x = K ∧ spatioTemporalSymmetry ρ x = H :=
  Iff.rfl

/-- Existence of a locally Lipschitz `ρ`-equivariant vector field admitting a non-constant
periodic solution with spatial symmetry `K` and spatio-temporal symmetry `H`. -/
def HasLocLipEquivariantPeriodicSolution (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) : Prop :=
  ∃ (f : V → V) (x : ℝ → V) (T : ℝ),
    LocallyLipschitz f ∧ IsRepEquivariant ρ f ∧ IsPeriodicODESol f x T ∧
      spatialSymmetry ρ x = K ∧ spatioTemporalSymmetry ρ x = H

/-- Definitional expansion of `HasLocLipEquivariantPeriodicSolution`. -/
theorem hasLocLipEquivariantPeriodicSolution_def (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HasLocLipEquivariantPeriodicSolution ρ K H ↔
      ∃ (f : V → V) (x : ℝ → V) (T : ℝ),
        LocallyLipschitz f ∧ IsRepEquivariant ρ f ∧ IsPeriodicODESol f x T ∧
          spatialSymmetry ρ x = K ∧ spatioTemporalSymmetry ρ x = H :=
  Iff.rfl

/-- Characterization of `HasLocLipEquivariantPeriodicSolution`. -/
theorem hasLocLipEquivariantPeriodicSolution_iff (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HasLocLipEquivariantPeriodicSolution ρ K H ↔
      ∃ (f : V → V) (x : ℝ → V) (T : ℝ),
        LocallyLipschitz f ∧ IsRepEquivariant ρ f ∧ IsPeriodicODESol f x T ∧
          spatialSymmetry ρ x = K ∧ spatioTemporalSymmetry ρ x = H :=
  Iff.rfl

/-- Every smooth equivariant periodic ODE realization is locally Lipschitz. -/
theorem HasEquivariantPeriodicSolution.toLocLip {ρ : Representation ℝ Γ V} {K H : Subgroup Γ}
    (h : HasEquivariantPeriodicSolution ρ K H) : HasLocLipEquivariantPeriodicSolution ρ K H := by
  obtain ⟨f, x, T, hf, heq, hsol, hK, hH⟩ := h
  exact ⟨f, x, T, (hf.of_le (by simp)).locallyLipschitz, heq, hsol, hK, hH⟩

/-- The `H/K` conditions on `(ρ, K, H)` for the existence of a periodic solution with spatial
symmetry `K` and spatio-temporal symmetry `H`. -/
def HKConditions (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) : Prop :=
  K ≤ H ∧ (∃ _ : (K.subgroupOf H).Normal, IsCyclic (H ⧸ K.subgroupOf H)) ∧
    IsIsotropySubgroup ρ K ∧ 2 ≤ Module.finrank ℝ (fixedSubspace ρ K) ∧
    (Module.finrank ℝ (fixedSubspace ρ K) = 2 → H = K ∨ H = Subgroup.normalizer (K : Set Γ)) ∧
    ∃ x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K,
      ∀ h ∈ H,
        (fun y ↦ ρ h y) ''
          connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
            connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀

/-- Definitional expansion of `HKConditions`. -/
theorem hkConditions_def (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HKConditions ρ K H ↔
      K ≤ H ∧ (∃ _ : (K.subgroupOf H).Normal, IsCyclic (H ⧸ K.subgroupOf H)) ∧
        IsIsotropySubgroup ρ K ∧ 2 ≤ Module.finrank ℝ (fixedSubspace ρ K) ∧
        (Module.finrank ℝ (fixedSubspace ρ K) = 2 → H = K ∨ H = Subgroup.normalizer (K : Set Γ)) ∧
        ∃ x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K,
          ∀ h ∈ H,
            (fun y ↦ ρ h y) ''
              connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
                connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ :=
  Iff.rfl

/-- Characterization of `HKConditions`. -/
theorem hkConditions_iff (ρ : Representation ℝ Γ V) (K H : Subgroup Γ) :
    HKConditions ρ K H ↔
      K ≤ H ∧ (∃ _ : (K.subgroupOf H).Normal, IsCyclic (H ⧸ K.subgroupOf H)) ∧
        IsIsotropySubgroup ρ K ∧ 2 ≤ Module.finrank ℝ (fixedSubspace ρ K) ∧
        (Module.finrank ℝ (fixedSubspace ρ K) = 2 → H = K ∨ H = Subgroup.normalizer (K : Set Γ)) ∧
        ∃ x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K,
          ∀ h ∈ H,
            (fun y ↦ ρ h y) ''
              connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
                connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ :=
  Iff.rfl

/-- Every element in the normalizer of `K` leaves `fixedSubspaceSet ρ K` invariant. -/
theorem rho_mem_fixedSubspaceSet_of_mem_normalizer (ρ : Representation ℝ Γ V)
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ)) {x : V}
    (hx : x ∈ fixedSubspaceSet ρ K) : ρ h x ∈ fixedSubspaceSet ρ K := by
  rw [mem_fixedSubspaceSet_iff] at hx ⊢
  intro k hk
  have hk' : h⁻¹ * k * h ∈ K := (Subgroup.mem_normalizer_iff''.mp hh k).mp hk
  calc
    ρ k (ρ h x) = ρ (k * h) x := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ (h * (h⁻¹ * k * h)) x := by congr 1; group
    _ = ρ h (ρ (h⁻¹ * k * h) x) := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ h x := by rw [hx _ hk']

/-- Every element in the normalizer of `K` leaves `singularSet ρ K` invariant. -/
theorem rho_mem_singularSet_of_mem_normalizer (ρ : Representation ℝ Γ V)
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ)) {x : V}
    (hx : x ∈ singularSet ρ K) : ρ h x ∈ singularSet ρ K := by
  rw [mem_singularSet_iff] at hx ⊢
  rcases hx with ⟨hxK, γ, hγ, hxγ⟩
  refine ⟨fun k hk ↦ ?_, h * γ * h⁻¹, fun hmem ↦ hγ ?_, ?_⟩
  · have hmem := rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hh
      ((mem_fixedSubspaceSet_iff ρ K x).mpr hxK)
    exact (mem_fixedSubspaceSet_iff ρ K _).mp hmem k hk
  · exact (Subgroup.mem_normalizer_iff.mp hh γ).mpr hmem
  · calc
      ρ (h * γ * h⁻¹) (ρ h x) = ρ (h * γ * h⁻¹ * h) x := by
        rw [← mul_apply_eq_comp, ← map_mul]
      _ = ρ (h * γ) x := by congr 1; group
      _ = ρ h (ρ γ x) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ h x := by rw [hxγ]

/-- Every element in the normalizer of `K` preserves the regular locus
`fixedSubspaceSet ρ K \ singularSet ρ K`. -/
theorem rho_mem_reg_iff_of_mem_normalizer (ρ : Representation ℝ Γ V)
    {K : Subgroup Γ} {h : Γ} (hh : h ∈ Subgroup.normalizer (K : Set Γ)) (x : V) :
    ρ h x ∈ fixedSubspaceSet ρ K \ singularSet ρ K ↔
      x ∈ fixedSubspaceSet ρ K \ singularSet ρ K := by
  have hhinv : h⁻¹ ∈ Subgroup.normalizer (K : Set Γ) := (Subgroup.normalizer (K : Set Γ)).inv_mem hh
  constructor
  · rintro ⟨hfix, hns⟩
    have hfix' : x ∈ fixedSubspaceSet ρ K := by
      have h1 := rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hhinv hfix
      rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
    refine ⟨hfix', fun hs ↦ hns (rho_mem_singularSet_of_mem_normalizer ρ hh hs)⟩
  · rintro ⟨hfix, hns⟩
    refine ⟨rho_mem_fixedSubspaceSet_of_mem_normalizer ρ hh hfix, fun hs ↦ hns ?_⟩
    have h1 := rho_mem_singularSet_of_mem_normalizer ρ hhinv hs
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1

/-- For `h` in the normalizer of `K`, `ρ h` maps the regular locus `U = Fix(K) \ Σ_K`
homeomorphically onto itself, so `ρ h` fixes the connected component of `x₀ ∈ U` in `U` if and
only if `ρ h x₀` lies in that connected component. -/
theorem fixes_connectedComponentIn_iff [FiniteDimensional ℝ V]
    (ρ : Representation ℝ Γ V) (K : Subgroup Γ) {h : Γ}
    (hh : h ∈ Subgroup.normalizer (K : Set Γ)) {x₀ : V}
    (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K) :
    (fun y ↦ ρ h y) '' connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ =
        connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ ↔
      ρ h x₀ ∈ connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ := by
  let U : Set V := fixedSubspaceSet ρ K \ singularSet ρ K
  change (fun y ↦ ρ h y) '' connectedComponentIn U x₀ = connectedComponentIn U x₀ ↔
    ρ h x₀ ∈ connectedComponentIn U x₀
  have hx₀U : x₀ ∈ U := hx₀
  have hhinv : h⁻¹ ∈ Subgroup.normalizer (K : Set Γ) := (Subgroup.normalizer (K : Set Γ)).inv_mem hh
  have hcancel₁ : ∀ y : V, ρ h (ρ h⁻¹ y) = y := fun y ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hcancel₂ : ∀ y : V, ρ h⁻¹ (ρ h y) = y := fun y ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have himg : (fun y ↦ ρ h y) '' U = U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (rho_mem_reg_iff_of_mem_normalizer ρ hh x).mpr hx
    · intro hy
      exact ⟨ρ h⁻¹ y, (rho_mem_reg_iff_of_mem_normalizer ρ hhinv y).mpr hy, hcancel₁ y⟩
  have himg_inv : (fun y ↦ ρ h⁻¹ y) '' U = U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (rho_mem_reg_iff_of_mem_normalizer ρ hhinv x).mpr hx
    · intro hy
      exact ⟨ρ h y, (rho_mem_reg_iff_of_mem_normalizer ρ hh y).mpr hy, hcancel₂ y⟩
  constructor
  · intro heq
    rw [← heq]
    exact Set.mem_image_of_mem _ (mem_connectedComponentIn hx₀U)
  · intro hmem
    have hcont : Continuous fun y ↦ ρ h y := (ρ h).continuous_of_finiteDimensional
    have hcont_inv : Continuous fun y ↦ ρ h⁻¹ y := (ρ h⁻¹).continuous_of_finiteDimensional
    have hsub₁ : (fun y ↦ ρ h y) '' connectedComponentIn U x₀ ⊆ connectedComponentIn U x₀ := by
      have h1 := hcont.continuousOn.image_connectedComponentIn_subset hx₀U
      change (fun y ↦ ρ h y) '' connectedComponentIn U x₀ ⊆
        connectedComponentIn ((fun y ↦ ρ h y) '' U) (ρ h x₀) at h1
      rw [himg, ← connectedComponentIn_eq hmem] at h1
      exact h1
    have hsub₂ : connectedComponentIn U x₀ ⊆ (fun y ↦ ρ h y) '' connectedComponentIn U x₀ := by
      have hhx₀ : ρ h x₀ ∈ U := (rho_mem_reg_iff_of_mem_normalizer ρ hh x₀).mpr hx₀U
      have h2 := hcont_inv.continuousOn.image_connectedComponentIn_subset hhx₀
      change (fun y ↦ ρ h⁻¹ y) '' connectedComponentIn U (ρ h x₀) ⊆
        connectedComponentIn ((fun y ↦ ρ h⁻¹ y) '' U) (ρ h⁻¹ (ρ h x₀)) at h2
      rw [himg_inv, hcancel₂ x₀, ← connectedComponentIn_eq hmem] at h2
      intro y hy
      exact ⟨ρ h⁻¹ y, h2 (Set.mem_image_of_mem _ hy), hcancel₁ y⟩
    exact hsub₁.antisymm hsub₂

end Analytic

end Symmetries

section InvariantInnerProduct

universe u

/-- A finite-dimensional real inner product space continuously linearly equivalent to `V` on
which `Γ` acts via `rep` by linear isometries. -/
structure EquivariantInnerSpace {Γ : Type*} {V : Type u} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ : Representation ℝ Γ V) where
  /-- The underlying inner product space carrier type. -/
  Carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup Carrier]
  [innerProductSpace : InnerProductSpace ℝ Carrier]
  [finiteDimensional : FiniteDimensional ℝ Carrier]
  /-- Continuous linear equivalence between `V` and `Carrier`. -/
  equiv : V ≃L[ℝ] Carrier
  /-- The transported representation on `Carrier`. -/
  rep : Representation ℝ Γ Carrier
  /-- Compatibility of `equiv` with the representations `ρ` and `rep`. -/
  equiv_apply : ∀ (γ : Γ) (x : V), equiv (ρ γ x) = rep γ (equiv x)
  /-- Invariance of the inner product on `Carrier` under `rep`. -/
  inner_eq : ∀ (γ : Γ) (x y : Carrier), inner ℝ (rep γ x) (rep γ y) = inner ℝ x y
  /-- Each group element acts by an isometry on `Carrier`. -/
  isometry : ∀ γ : Γ, Isometry (rep γ)

attribute [instance] EquivariantInnerSpace.normedAddCommGroup
attribute [instance] EquivariantInnerSpace.innerProductSpace
attribute [instance] EquivariantInnerSpace.finiteDimensional

private structure InvariantInner {Γ : Type*} {V : Type u} [Monoid Γ] [AddCommGroup V]
    [Module ℝ V] (ρ : Representation ℝ Γ V) : Type u where
  of ::
  val : V

private instance instAddCommGroupInvariantInner {Γ V : Type*} [Monoid Γ] [AddCommGroup V]
    [Module ℝ V] (ρ : Representation ℝ Γ V) : AddCommGroup (InvariantInner ρ) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg InvariantInner.of (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg InvariantInner.of (zero_add x.val)
  add_zero x := congrArg InvariantInner.of (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg InvariantInner.of (zero_nsmul x.val)
  nsmul_succ n x := congrArg InvariantInner.of (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := congrArg InvariantInner.of (sub_eq_add_neg x.val y.val)
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg InvariantInner.of (zero_zsmul x.val)
  zsmul_succ' n x := congrArg InvariantInner.of (by
    change ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg InvariantInner.of (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := congrArg InvariantInner.of (neg_add_cancel x.val)
  add_comm x y := congrArg InvariantInner.of (add_comm x.val y.val)

private instance instModuleInvariantInner {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ Γ V) : Module ℝ (InvariantInner ρ) where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg InvariantInner.of (one_smul ℝ x.val)
  mul_smul r s x := congrArg InvariantInner.of (mul_smul r s x.val)
  smul_zero r := congrArg InvariantInner.of (smul_zero r)
  smul_add r x y := congrArg InvariantInner.of (smul_add r x.val y.val)
  add_smul r s x := congrArg InvariantInner.of (add_smul r s x.val)
  zero_smul x := congrArg InvariantInner.of (zero_smul ℝ x.val)

private def invariantInnerEquiv {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ Γ V) : V ≃ₗ[ℝ] InvariantInner ρ where
  toFun := InvariantInner.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := InvariantInner.val
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def invariantInnerCore {Γ V : Type*} [Group Γ] [Fintype Γ]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ Γ V) :
    InnerProductSpace.Core ℝ (InvariantInner ρ) :=
  let b := Module.finBasis ℝ V
  let toEucl : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ V) → ℝ)).symm
  { inner x y := ∑ g : Γ, inner ℝ (toEucl (ρ g x.val)) (toEucl (ρ g y.val))
    conj_inner_symm x y := by
      simp only [starRingEnd_apply, star_trivial]
      exact Finset.sum_congr rfl fun g _ ↦ real_inner_comm _ _
    re_inner_nonneg x := by
      simp only [RCLike.re_to_real]
      exact Finset.sum_nonneg fun g _ ↦ real_inner_self_nonneg
    definite x hx := by
      have hzero : ∀ g ∈ (Finset.univ : Finset Γ),
          inner ℝ (toEucl (ρ g x.val)) (toEucl (ρ g x.val)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ real_inner_self_nonneg).mp hx
      have h1 : inner ℝ (toEucl x.val) (toEucl x.val) = 0 := by
        simpa using hzero 1 (Finset.mem_univ 1)
      have hx0 : toEucl x.val = 0 := inner_self_eq_zero.mp h1
      cases x
      exact congrArg InvariantInner.of (toEucl.map_eq_zero_iff.mp hx0)
    add_left x y z := by
      change ∑ g : Γ, inner ℝ (toEucl (ρ g (x.val + y.val))) (toEucl (ρ g z.val)) =
        (∑ g : Γ, inner ℝ (toEucl (ρ g x.val)) (toEucl (ρ g z.val))) +
          ∑ g : Γ, inner ℝ (toEucl (ρ g y.val)) (toEucl (ρ g z.val))
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_add, map_add, inner_add_left]
    smul_left x y r := by
      change ∑ g : Γ, inner ℝ (toEucl (ρ g (r • x.val))) (toEucl (ρ g y.val)) =
        starRingEnd ℝ r * ∑ g : Γ, inner ℝ (toEucl (ρ g x.val)) (toEucl (ρ g y.val))
      simp only [starRingEnd_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_smul, map_smul, inner_smul_left, starRingEnd_apply, star_trivial] }

/-- Every finite-dimensional real representation of a finite group admits an
`EquivariantInnerSpace` by averaging a Euclidean inner product over the group. -/
theorem exists_equivariantInnerSpace {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ Γ V) : Nonempty (EquivariantInnerSpace ρ) := by
  have : Fintype Γ := Fintype.ofFinite Γ
  let core : InnerProductSpace.Core ℝ (InvariantInner ρ) := invariantInnerCore ρ
  let _ : NormedAddCommGroup (InvariantInner ρ) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (InvariantInner ρ) _ _ _ core
  let _ : InnerProductSpace ℝ (InvariantInner ρ) := InnerProductSpace.ofCore core.toCore
  let eLin : V ≃ₗ[ℝ] InvariantInner ρ := invariantInnerEquiv ρ
  have : FiniteDimensional ℝ (InvariantInner ρ) := eLin.finiteDimensional
  let e : V ≃L[ℝ] InvariantInner ρ := eLin.toContinuousLinearEquiv
  let rep : Representation ℝ Γ (InvariantInner ρ) :=
    { toFun γ := eLin.toLinearMap.comp ((ρ γ).comp eLin.symm.toLinearMap)
      map_one' := by ext ⟨x⟩; simp [eLin, invariantInnerEquiv]
      map_mul' γ₁ γ₂ := by ext ⟨x⟩; simp [eLin, invariantInnerEquiv, map_mul] }
  have heq : ∀ (γ : Γ) (x : V), e (ρ γ x) = rep γ (e x) := fun γ x ↦ by
    simp [e, rep, eLin, invariantInnerEquiv]
  have hinner : ∀ (γ : Γ) (x y : InvariantInner ρ),
      inner ℝ (rep γ x) (rep γ y) = inner ℝ x y := by
    intro γ ⟨x⟩ ⟨y⟩
    change core.inner (rep γ ⟨x⟩) (rep γ ⟨y⟩) = core.inner ⟨x⟩ ⟨y⟩
    let b := Module.finBasis ℝ V
    let toEucl : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
      b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ V) → ℝ)).symm
    change (∑ g : Γ, inner ℝ (toEucl (ρ g (ρ γ x))) (toEucl (ρ g (ρ γ y)))) =
      ∑ g : Γ, inner ℝ (toEucl (ρ g x)) (toEucl (ρ g y))
    have hmul : ∀ g : Γ, ρ g (ρ γ x) = ρ (g * γ) x ∧ ρ g (ρ γ y) = ρ (g * γ) y :=
      fun g ↦ ⟨by rw [map_mul, mul_apply_eq_comp], by rw [map_mul, mul_apply_eq_comp]⟩
    simp_rw [fun g ↦ (hmul g).1, fun g ↦ (hmul g).2]
    exact Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun g ↦ rfl
  have hisom : ∀ γ : Γ, Isometry (rep γ) := by
    intro γ
    refine AddMonoidHomClass.isometry_of_norm (rep γ) fun x ↦ ?_
    have hsq : ‖rep γ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)]
      simpa [RCLike.re_to_real] using hinner γ x x
    nlinarith [norm_nonneg (rep γ x), norm_nonneg x]
  exact ⟨⟨InvariantInner ρ, e, rep, heq, hinner, hisom⟩⟩

private lemma hasEquivariantPeriodicSolution_of_continuousLinearEquiv {Γ V W : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ Γ V} {σ : Representation ℝ Γ W} (e : V ≃L[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = σ γ (e x)) {K H : Subgroup Γ}
    (h : HasEquivariantPeriodicSolution ρ K H) : HasEquivariantPeriodicSolution σ K H := by
  obtain ⟨f, x, T, hf, heqf, hsol, hK, hH⟩ := h
  let g : W → W := fun y ↦ e (f (e.symm y))
  let y : ℝ → W := fun t ↦ e (x t)
  refine ⟨g, y, T, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.toContinuousLinearMap.contDiff.comp (hf.comp e.symm.toContinuousLinearMap.contDiff)
  · exact heqf.congr_linearEquiv e.toLinearEquiv he
  · refine ⟨hsol.1, fun t ↦ ?_, fun t ↦ ?_, fun hconst ↦ hsol.2.2.2 fun t ↦ ?_⟩
    · change HasDerivAt (e ∘ x) (e (f (e.symm (e (x t))))) t
      simpa using e.hasFDerivAt.comp_hasDerivAt t (hsol.2.1 t)
    · simp [y, hsol.2.2.1 t]
    · exact e.injective (hconst t)
  · rw [← hK]
    ext γ
    simp only [mem_spatialSymmetry_iff, y, ← he]
    exact ⟨fun h t ↦ e.injective (h t), fun h t ↦ by rw [h t]⟩
  · rw [← hH]
    ext γ
    simp only [mem_spatioTemporalSymmetry_iff, y, ← he]
    exact ⟨fun ⟨θ, h⟩ ↦ ⟨θ, fun t ↦ e.injective (h t)⟩,
      fun ⟨θ, h⟩ ↦ ⟨θ, fun t ↦ congrArg e (h t)⟩⟩

/-- Transfer of `HasEquivariantPeriodicSolution` across an intertwining continuous linear
equivalence. -/
theorem hasEquivariantPeriodicSolution_iff_of_continuousLinearEquiv {Γ V W : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ Γ V} {σ : Representation ℝ Γ W} (e : V ≃L[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = σ γ (e x)) (K H : Subgroup Γ) :
    HasEquivariantPeriodicSolution ρ K H ↔ HasEquivariantPeriodicSolution σ K H :=
  ⟨hasEquivariantPeriodicSolution_of_continuousLinearEquiv e he,
    hasEquivariantPeriodicSolution_of_continuousLinearEquiv e.symm fun γ y ↦ by
      apply e.injective
      simp [he]⟩

/-- Transfer of `HasEquivariantPeriodicSolution` across an intertwining linear equivalence
between finite-dimensional real normed spaces. -/
theorem hasEquivariantPeriodicSolution_iff_of_linearEquiv {Γ V W : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ Γ V} {σ : Representation ℝ Γ W} (e : V ≃ₗ[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = σ γ (e x)) (K H : Subgroup Γ) :
    HasEquivariantPeriodicSolution ρ K H ↔ HasEquivariantPeriodicSolution σ K H :=
  hasEquivariantPeriodicSolution_iff_of_continuousLinearEquiv e.toContinuousLinearEquiv he K H

/-- Transfer of `HasEquivariantPeriodicSolution` between `V` and an `EquivariantInnerSpace`. -/
theorem EquivariantInnerSpace.hasEquivariantPeriodicSolution_iff {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Representation ℝ Γ V}
    (m : EquivariantInnerSpace ρ) (K H : Subgroup Γ) :
    HasEquivariantPeriodicSolution ρ K H ↔ HasEquivariantPeriodicSolution m.rep K H :=
  hasEquivariantPeriodicSolution_iff_of_continuousLinearEquiv m.equiv m.equiv_apply K H

private lemma hasLocLipEquivariantPeriodicSolution_of_continuousLinearEquiv {Γ V W : Type*}
    [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ Γ V} {σ : Representation ℝ Γ W} (e : V ≃L[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = σ γ (e x)) {K H : Subgroup Γ}
    (h : HasLocLipEquivariantPeriodicSolution ρ K H) :
    HasLocLipEquivariantPeriodicSolution σ K H := by
  obtain ⟨f, x, T, hf, heqf, hsol, hK, hH⟩ := h
  let g : W → W := fun y ↦ e (f (e.symm y))
  let y : ℝ → W := fun t ↦ e (x t)
  refine ⟨g, y, T, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      (hf.comp e.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  · exact heqf.congr_linearEquiv e.toLinearEquiv he
  · refine ⟨hsol.1, fun t ↦ ?_, fun t ↦ ?_, fun hconst ↦ hsol.2.2.2 fun t ↦ ?_⟩
    · change HasDerivAt (e ∘ x) (e (f (e.symm (e (x t))))) t
      simpa using e.hasFDerivAt.comp_hasDerivAt t (hsol.2.1 t)
    · simp [y, hsol.2.2.1 t]
    · exact e.injective (hconst t)
  · rw [← hK]
    ext γ
    simp only [mem_spatialSymmetry_iff, y, ← he]
    exact ⟨fun h t ↦ e.injective (h t), fun h t ↦ by rw [h t]⟩
  · rw [← hH]
    ext γ
    simp only [mem_spatioTemporalSymmetry_iff, y, ← he]
    exact ⟨fun ⟨θ, h⟩ ↦ ⟨θ, fun t ↦ e.injective (h t)⟩,
      fun ⟨θ, h⟩ ↦ ⟨θ, fun t ↦ congrArg e (h t)⟩⟩

/-- Transfer of `HasLocLipEquivariantPeriodicSolution` across an intertwining continuous linear
equivalence. -/
theorem hasLocLipEquivariantPeriodicSolution_iff_of_continuousLinearEquiv {Γ V W : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : Representation ℝ Γ V} {σ : Representation ℝ Γ W} (e : V ≃L[ℝ] W)
    (he : ∀ (γ : Γ) (x : V), e (ρ γ x) = σ γ (e x)) (K H : Subgroup Γ) :
    HasLocLipEquivariantPeriodicSolution ρ K H ↔ HasLocLipEquivariantPeriodicSolution σ K H :=
  ⟨hasLocLipEquivariantPeriodicSolution_of_continuousLinearEquiv e he,
    hasLocLipEquivariantPeriodicSolution_of_continuousLinearEquiv e.symm fun γ y ↦ by
      apply e.injective
      simp [he]⟩

/-- Transfer of `HasLocLipEquivariantPeriodicSolution` between `V` and an
`EquivariantInnerSpace`. -/
theorem EquivariantInnerSpace.hasLocLipEquivariantPeriodicSolution_iff {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Representation ℝ Γ V}
    (m : EquivariantInnerSpace ρ) (K H : Subgroup Γ) :
    HasLocLipEquivariantPeriodicSolution ρ K H ↔ HasLocLipEquivariantPeriodicSolution m.rep K H :=
  hasLocLipEquivariantPeriodicSolution_iff_of_continuousLinearEquiv m.equiv m.equiv_apply K H

end InvariantInnerProduct

section Connectivity

private lemma segment_subset_compl_of_notMem_sup {W ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : ι → Submodule ℝ W} {u w : W}
    (hu : ∀ i, u ∉ S i) (hw : ∀ i, w ∉ S i ⊔ Submodule.span ℝ {u}) :
    segment ℝ u w ⊆ (⋃ i, (S i : Set W))ᶜ := by
  intro z hz
  rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro i hzi
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    rw [hb0, ha1, one_smul, zero_smul, add_zero] at hzi
    exact hu i hzi
  · let A := S i ⊔ Submodule.span ℝ {u}
    have hzA : a • u + b • w ∈ A := Submodule.mem_sup_left hzi
    have hauA : a • u ∈ A :=
      Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl))
    have hbwA : b • w ∈ A := by
      simpa using A.sub_mem hzA hauA
    exact hw i ((A.smul_mem_iff hb0).mp hbwA)

/-- The complement of a finite union of subspaces of codimension at least `2` in a
finite-dimensional real normed space is path-connected. -/
theorem isPathConnected_compl_iUnion_subspace_of_codim_ge_two {W ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Finite ι]
    {S : ι → Submodule ℝ W} (hcodim : ∀ i, Module.finrank ℝ (S i) + 2 ≤ Module.finrank ℝ W) :
    IsPathConnected (⋃ i, (S i : Set W))ᶜ := by
  have hS_ne_top : ∀ i, S i ≠ ⊤ := by
    intro i htop
    have h := hcodim i
    rw [htop, finrank_top] at h
    omega
  obtain ⟨x₀, hx₀⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S hS_ne_top
  refine ⟨x₀, ?_, fun y hy ↦ ?_⟩
  · simpa [Set.mem_compl_iff, Set.mem_iUnion] using hx₀
  · rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy
    let T : Sum ι ι → Submodule ℝ W :=
      Sum.elim (fun i ↦ S i ⊔ Submodule.span ℝ {x₀}) (fun i ↦ S i ⊔ Submodule.span ℝ {y})
    have hT_ne_top : ∀ j, T j ≠ ⊤ := by
      intro j htop
      have hdim_bound : ∀ (p : Submodule ℝ W) (z : W),
          Module.finrank ℝ ↥(p ⊔ Submodule.span ℝ {z}) ≤ Module.finrank ℝ p + 1 := by
        intro p z
        have hle := Submodule.finrank_sup_add_finrank_inf_eq p (Submodule.span ℝ {z})
        have hz : Module.finrank ℝ (Submodule.span ℝ ({z} : Set W)) ≤ 1 :=
          (finrank_span_le_card ({z} : Set W)).trans (by simp)
        omega
      rcases j with i | i
      · have h1 := hdim_bound (S i) x₀
        have h2 := hcodim i
        simp only [T, Sum.elim_inl] at htop
        rw [htop, finrank_top] at h1
        omega
      · have h1 := hdim_bound (S i) y
        have h2 := hcodim i
        simp only [T, Sum.elim_inr] at htop
        rw [htop, finrank_top] at h1
        omega
    obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T hT_ne_top
    have hx₀w : JoinedIn (⋃ i, (S i : Set W))ᶜ x₀ w :=
      JoinedIn.of_segment_subset <|
        segment_subset_compl_of_notMem_sup hx₀ fun i ↦ hw (Sum.inl i)
    have hyw : JoinedIn (⋃ i, (S i : Set W))ᶜ y w :=
      JoinedIn.of_segment_subset <|
        segment_subset_compl_of_notMem_sup hy fun i ↦ hw (Sum.inr i)
    exact hx₀w.trans hyw.symm

/-- For a continuous linear functional `ℓ : W →L[ℝ] ℝ` and a point `w₀` with `0 < ℓ w₀`, the
connected component of `w₀` in `(ker ℓ)ᶜ` is the open positive half-space `{w | 0 < ℓ w}`. -/
theorem connectedComponentIn_compl_ker_pos {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ℓ : W →L[ℝ] ℝ) {w₀ : W} (h₀ : 0 < ℓ w₀) :
    connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ w₀ = {w : W | 0 < ℓ w} := by
  let U : Set W := (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ
  have hpos_sub : {w : W | 0 < ℓ w} ⊆ U := fun w hw hker ↦ by
    change 0 < ℓ w at hw
    have h0 : ℓ w = 0 := LinearMap.mem_ker.mp hker
    linarith
  have hconv : Convex ℝ {w : W | 0 < ℓ w} := (convex_Ioi (0 : ℝ)).linear_preimage ℓ.toLinearMap
  have hsub₁ : {w : W | 0 < ℓ w} ⊆ connectedComponentIn U w₀ :=
    hconv.isPreconnected.subset_connectedComponentIn h₀ hpos_sub
  have hsub₂ : connectedComponentIn U w₀ ⊆ {w : W | 0 < ℓ w} := by
    intro w hw
    by_contra hle
    replace hle : ℓ w ≤ 0 := not_lt.mp hle
    have hconn : IsPreconnected (ℓ '' connectedComponentIn U w₀) :=
      isPreconnected_connectedComponentIn.image ℓ ℓ.continuous.continuousOn
    have h0mem : (0 : ℝ) ∈ ℓ '' connectedComponentIn U w₀ :=
      hconn.ordConnected.out (Set.mem_image_of_mem ℓ hw)
        (Set.mem_image_of_mem ℓ (mem_connectedComponentIn (hpos_sub h₀))) ⟨hle, h₀.le⟩
    rcases h0mem with ⟨z, hz, hz0⟩
    have hzU : z ∈ U := connectedComponentIn_subset U w₀ hz
    exact hzU hz0
  exact hsub₂.antisymm hsub₁

/-- For a continuous linear functional `ℓ : W →L[ℝ] ℝ` and a point `w₀` with `ℓ w₀ < 0`, the
connected component of `w₀` in `(ker ℓ)ᶜ` is the open negative half-space `{w | ℓ w < 0}`. -/
theorem connectedComponentIn_compl_ker_neg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ℓ : W →L[ℝ] ℝ) {w₀ : W} (h₀ : ℓ w₀ < 0) :
    connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ w₀ = {w : W | ℓ w < 0} := by
  have hker : (LinearMap.ker (-ℓ).toLinearMap : Set W) = (LinearMap.ker ℓ.toLinearMap : Set W) := by
    ext w
    simp
  have h := connectedComponentIn_compl_ker_pos (-ℓ) (by simpa using neg_pos.mpr h₀)
  simpa [hker] using h

/-- Every connected component of `(ker ℓ)ᶜ` for a continuous linear functional `ℓ : W →L[ℝ] ℝ`
is either `{w | 0 < ℓ w}` or `{w | ℓ w < 0}`. -/
theorem connectedComponentIn_compl_ker_eq_pos_or_neg {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ℓ : W →L[ℝ] ℝ) {x₀ : W}
    (hx₀ : x₀ ∈ (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ) :
    connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ x₀ = {w : W | 0 < ℓ w} ∨
      connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ x₀ = {w : W | ℓ w < 0} := by
  have hne : ℓ x₀ ≠ 0 := hx₀
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr (connectedComponentIn_compl_ker_neg ℓ hneg)
  · exact Or.inl (connectedComponentIn_compl_ker_pos ℓ hpos)

/-- Any map `b : W → W` negating a continuous linear functional `ℓ : W →L[ℝ] ℝ` fixes no
connected component of `(ker ℓ)ᶜ`. -/
theorem not_fixes_connectedComponentIn_of_negates_linearMap {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ℓ : W →L[ℝ] ℝ) {x₀ : W}
    (hx₀ : x₀ ∈ (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ) {b : W → W}
    (hb : ∀ w, ℓ (b w) = -ℓ w) :
    b '' connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ x₀ ≠
      connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ x₀ := by
  intro heq
  have hmem : b x₀ ∈ connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ x₀ := by
    rw [← heq]
    exact Set.mem_image_of_mem b (mem_connectedComponentIn hx₀)
  rcases connectedComponentIn_compl_ker_eq_pos_or_neg ℓ hx₀ with hpos | hneg
  · rw [hpos] at hmem
    have hx₀_mem : x₀ ∈ {w : W | 0 < ℓ w} := by
      rw [← hpos]
      exact mem_connectedComponentIn hx₀
    have hb_pos : 0 < ℓ (b x₀) := hmem
    have hx₀_pos : 0 < ℓ x₀ := hx₀_mem
    rw [hb x₀] at hb_pos
    linarith
  · rw [hneg] at hmem
    have hx₀_mem : x₀ ∈ {w : W | ℓ w < 0} := by
      rw [← hneg]
      exact mem_connectedComponentIn hx₀
    have hb_neg : ℓ (b x₀) < 0 := hmem
    have hx₀_neg : ℓ x₀ < 0 := hx₀_mem
    rw [hb x₀] at hb_neg
    linarith

end Connectivity

end PaperLib.Dynamics
