module

public import PaperLib.Analysis.Spectral.CompactPerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Algebra.Module.LinearPMap
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Root Vector Systems and Multiplicities for Bounded and Unbounded Operators

This module develops the theory of root subspaces, geometric and algebraic multiplicities,
and systems of root vectors for both bounded linear operators (`ContinuousLinearMap`) and
unbounded partial linear maps (`LinearPMap`) with nonempty resolvent set or compact resolvent.

## Main definitions

* `ContinuousLinearMap.geomMultiplicity`, `ContinuousLinearMap.rootSubspace`,
  `ContinuousLinearMap.algMultiplicity`: geometric multiplicity, root subspace
  `⨆ k, generalizedEigenspace T μ (k + 1)`, and algebraic multiplicity of a bounded operator `T`.
* `ContinuousLinearMap.IsRootVectorSystem`, `ContinuousLinearMap.IsNormalizedRootVectorSystem`:
  systems (and unit-norm systems) of root vectors associated to the nonzero eigenvalues of `T`.
* `LinearPMap.eigenspace`, `LinearPMap.geomMultiplicity`, `LinearPMap.generalizedEigenspace`,
  `LinearPMap.rootSubspace`, `LinearPMap.resolventRootSubspace`, `LinearPMap.algMultiplicity`:
  direct algebraic eigenspaces, iterated generalized eigenspaces, root subspaces, resolvent
  characterizations, and multiplicities for partial linear maps.
* `LinearPMap.IsRootVectorSystem`, `LinearPMap.IsNormalizedRootVectorSystem`:
  systems (and unit-norm systems) of root vectors for partial linear maps.

## Main results

* `ContinuousLinearMap.rootSubspace_eq_maxGenEigenspace`,
  `ContinuousLinearMap.iSupIndep_rootSubspace`,
  `ContinuousLinearMap.IsRootVectorSystem.linearIndependent`,
  `ContinuousLinearMap.IsRootVectorSystem.span_eq_iSup_rootSubspace`:
  identification with `Module.End.maxGenEigenspace`, linear independence of root subspaces and
  root vector systems, and span characterization.
* `LinearPMap.generalizedEigenspace_eq_resolvent`,
  `LinearPMap.eigenspace_eq_ker_resolvent`,
  `LinearPMap.rootSubspace_eq_resolventRootSubspace`,
  `LinearPMap.resolventRootSubspace_eq_of_mem_resolventSet`:
  spectral mapping for generalized eigenspaces and root subspaces under the resolvent
  `R(λ) = (λ • I - A)⁻¹` and independence of the resolvent parameter `λ ∈ A.resolventSet`.
* `LinearPMap.finiteDimensional_rootSubspace_of_hasCompactResolvent`,
  `LinearPMap.isRootVectorSystem_iff_resolvent`,
  `LinearPMap.isNormalizedRootVectorSystem_iff_resolvent`:
  finite-dimensionality of root subspaces for compact-resolvent operators and exact equivalence
  between root vector systems of `A` and those of its resolvent `A.resolvent λ`.
-/

public section

/-! ### Section 1: Root subspaces and root vector systems for bounded operators -/

namespace ContinuousLinearMap

section Basic

variable {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X] [TopologicalSpace X]
  [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

private lemma sub_smul_one_eq_neg_shiftedCLM (T : X →L[𝕜] X) (μ : 𝕜) :
    T - μ • (1 : X →L[𝕜] X) = -shiftedCLM T μ := by
  ext x
  simp [shiftedCLM_apply]

private lemma sub_smul_one_pow_apply_eq_zero_iff (T : X →L[𝕜] X) (μ : 𝕜) (k : ℕ) (x : X) :
    ((T - μ • (1 : X →L[𝕜] X)) ^ k) x = 0 ↔ (shiftedCLM T μ ^ k) x = 0 := by
  have hpow : (T - μ • (1 : X →L[𝕜] X)) ^ k = ((-1 : 𝕜) ^ k) • shiftedCLM T μ ^ k := by
    rw [sub_smul_one_eq_neg_shiftedCLM, ← neg_one_smul 𝕜 (shiftedCLM T μ), smul_pow]
  rw [hpow, smul_apply]
  constructor
  · intro h
    have hmul : ((-1 : 𝕜) ^ k) • (((-1 : 𝕜) ^ k) • (shiftedCLM T μ ^ k) x) = 0 := by
      rw [h, smul_zero]
    rwa [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at hmul
  · intro h
    rw [h, smul_zero]

/-- The geometric multiplicity `dim ker (T - μ • I)` of a scalar `μ` for a bounded linear
operator `T`. -/
noncomputable def geomMultiplicity (T : X →L[𝕜] X) (μ : 𝕜) : ℕ :=
  Module.finrank 𝕜 (LinearMap.ker ((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X))

/-- Unfolding of `ContinuousLinearMap.geomMultiplicity`. -/
theorem geomMultiplicity_def (T : X →L[𝕜] X) (μ : 𝕜) :
    T.geomMultiplicity μ =
      Module.finrank 𝕜 (LinearMap.ker ((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  rfl

/-- The kernel of `T - μ • 1` equals the first generalized eigenspace
`generalizedEigenspace T μ 1`. -/
theorem ker_sub_smul_eq_generalizedEigenspace_one (T : X →L[𝕜] X) (μ : 𝕜) :
    LinearMap.ker ((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X) =
      T.generalizedEigenspace μ 1 := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe, mem_generalizedEigenspace_iff, pow_one]
  simpa only [pow_one] using sub_smul_one_pow_apply_eq_zero_iff T μ 1 x

/-- Geometric multiplicity equals the dimension of `generalizedEigenspace T μ 1`. -/
theorem geomMultiplicity_eq_finrank_generalizedEigenspace_one (T : X →L[𝕜] X) (μ : 𝕜) :
    T.geomMultiplicity μ = Module.finrank 𝕜 (T.generalizedEigenspace μ 1) := by
  rw [geomMultiplicity_def, ker_sub_smul_eq_generalizedEigenspace_one]

/-- Geometric multiplicity equals the dimension of `Module.End.eigenspace T μ`. -/
theorem geomMultiplicity_eq_finrank_eigenspace (T : X →L[𝕜] X) (μ : 𝕜) :
    T.geomMultiplicity μ = Module.finrank 𝕜 (Module.End.eigenspace (T : X →ₗ[𝕜] X) μ) := by
  rw [geomMultiplicity_eq_finrank_generalizedEigenspace_one,
    generalizedEigenspace_one_eq_eigenspace]

/-- The root subspace `⨆ k, ker ((μ • I - T)^(k + 1))` of a bounded linear operator `T` at `μ`. -/
def rootSubspace (T : X →L[𝕜] X) (μ : 𝕜) : Submodule 𝕜 X :=
  ⨆ k : ℕ, T.generalizedEigenspace μ (k + 1)

/-- Unfolding of `ContinuousLinearMap.rootSubspace`. -/
theorem rootSubspace_def (T : X →L[𝕜] X) (μ : 𝕜) :
    T.rootSubspace μ = ⨆ k : ℕ, T.generalizedEigenspace μ (k + 1) := by
  rfl

/-- `rootSubspace T μ` equals the supremum of all iterated kernels `iteratedKernel T μ k`. -/
theorem rootSubspace_eq_iSup_iteratedKernel (T : X →L[𝕜] X) (μ : 𝕜) :
    T.rootSubspace μ = ⨆ k : ℕ, T.iteratedKernel μ k := by
  refine le_antisymm ?_ ?_
  · rw [rootSubspace_def]
    exact iSup_le fun k => le_iSup_of_le (k + 1) (by rw [generalizedEigenspace_def])
  · refine iSup_le fun k => ?_
    cases k with
    | zero => simp
    | succ m =>
      rw [rootSubspace_def]
      exact le_iSup_of_le m (by rw [generalizedEigenspace_def])

/-- Membership in `T.rootSubspace μ` via `shiftedCLM T μ`. -/
theorem mem_rootSubspace_iff_shiftedCLM {T : X →L[𝕜] X} {μ : 𝕜} {x : X} :
    x ∈ T.rootSubspace μ ↔ ∃ k : ℕ, (shiftedCLM T μ ^ (k + 1)) x = 0 := by
  have hdir : Directed (· ≤ ·) (fun k : ℕ => T.generalizedEigenspace μ (k + 1)) := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · dsimp only
      rw [generalizedEigenspace_def, generalizedEigenspace_def]
      exact iteratedKernel_mono T μ (Nat.succ_le_succ (le_max_left a b))
    · dsimp only
      rw [generalizedEigenspace_def, generalizedEigenspace_def]
      exact iteratedKernel_mono T μ (Nat.succ_le_succ (le_max_right a b))
  rw [rootSubspace_def, Submodule.mem_iSup_of_directed _ hdir]
  simp only [mem_generalizedEigenspace_iff]

/-- A vector belongs to `T.rootSubspace μ` iff it is annihilated by `(T - μ • 1) ^ (k + 1)` for
some `k : ℕ`. -/
theorem mem_rootSubspace_iff {T : X →L[𝕜] X} {μ : 𝕜} {x : X} :
    x ∈ T.rootSubspace μ ↔ ∃ k : ℕ, ((T - μ • (1 : X →L[𝕜] X)) ^ (k + 1)) x = 0 := by
  rw [mem_rootSubspace_iff_shiftedCLM]
  exact exists_congr fun k => (sub_smul_one_pow_apply_eq_zero_iff T μ (k + 1) x).symm

/-- Every generalized eigenspace `generalizedEigenspace T μ k` is contained in
`rootSubspace T μ`. -/
theorem generalizedEigenspace_le_rootSubspace (T : X →L[𝕜] X) (μ : 𝕜) (k : ℕ) :
    T.generalizedEigenspace μ k ≤ T.rootSubspace μ := by
  rw [rootSubspace_eq_iSup_iteratedKernel, generalizedEigenspace_def]
  exact le_iSup (T.iteratedKernel μ) k

/-- The kernel `ker (T - μ • 1)` is contained in `T.rootSubspace μ`. -/
theorem ker_le_rootSubspace (T : X →L[𝕜] X) (μ : 𝕜) :
    LinearMap.ker ((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ T.rootSubspace μ := by
  rw [ker_sub_smul_eq_generalizedEigenspace_one]
  exact generalizedEigenspace_le_rootSubspace T μ 1

/-- The eigenspace `Module.End.eigenspace T μ` is contained in `T.rootSubspace μ`. -/
theorem eigenspace_le_rootSubspace (T : X →L[𝕜] X) (μ : 𝕜) :
    Module.End.eigenspace (T : X →ₗ[𝕜] X) μ ≤ T.rootSubspace μ := by
  rw [← generalizedEigenspace_one_eq_eigenspace]
  exact generalizedEigenspace_le_rootSubspace T μ 1

/-- `T.rootSubspace μ` agrees with `Module.End.maxGenEigenspace (T : X →ₗ[𝕜] X) μ`. -/
theorem rootSubspace_eq_maxGenEigenspace (T : X →L[𝕜] X) (μ : 𝕜) :
    T.rootSubspace μ = Module.End.maxGenEigenspace (T : X →ₗ[𝕜] X) μ := by
  ext x
  rw [mem_rootSubspace_iff, Module.End.mem_maxGenEigenspace]
  have hcoe : ∀ n : ℕ, (((T : X →ₗ[𝕜] X) - μ • (1 : Module.End 𝕜 X)) ^ n) x =
      ((T - μ • (1 : X →L[𝕜] X)) ^ n) x := by
    intro n
    have h1 : ((T : X →ₗ[𝕜] X) - μ • (1 : Module.End 𝕜 X)) =
        ((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
      ext y; simp
    rw [h1, ← toLinearMap_pow]; rfl
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [hcoe]; exact hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hk
      exact ⟨0, by rw [hk, map_zero]⟩
    | succ m =>
      exact ⟨m, by rwa [hcoe] at hk⟩

/-- `T.rootSubspace μ` is `T`-invariant on elements. -/
theorem mapsTo_rootSubspace (T : X →L[𝕜] X) (μ : 𝕜) {x : X} (hx : x ∈ T.rootSubspace μ) :
    T x ∈ T.rootSubspace μ := by
  rw [mem_rootSubspace_iff_shiftedCLM] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, mapsTo_iteratedKernel T μ (k + 1) hk⟩

/-- `T.rootSubspace μ` is `T`-invariant as a submodule. -/
theorem map_rootSubspace_le (T : X →L[𝕜] X) (μ : 𝕜) :
    (T.rootSubspace μ).map (T : X →ₗ[𝕜] X) ≤ T.rootSubspace μ := by
  rintro _ ⟨x, hx, rfl⟩
  exact mapsTo_rootSubspace T μ hx

/-- `T.rootSubspace μ = ⊥` iff `ker (T - μ • 1) = ⊥`. -/
theorem rootSubspace_eq_bot_iff_ker_eq_bot (T : X →L[𝕜] X) (μ : 𝕜) :
    T.rootSubspace μ = ⊥ ↔
      LinearMap.ker ((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X) = ⊥ := by
  constructor
  · intro h
    exact le_bot_iff.mp (h ▸ ker_le_rootSubspace T μ)
  · intro hker
    have hinj : Function.Injective (T - μ • (1 : X →L[𝕜] X)) := by
      intro x y hxy
      have h0 : x - y ∈ LinearMap.ker ((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
        rw [LinearMap.mem_ker, coe_coe, map_sub, hxy, sub_self]
      rw [hker, Submodule.mem_bot] at h0
      exact sub_eq_zero.mp h0
    have hpow_inj : ∀ n : ℕ, Function.Injective ((T - μ • (1 : X →L[𝕜] X)) ^ n) := by
      intro n
      induction n with
      | zero => intro a b hab; simpa only [pow_zero, one_apply_eq_self] using hab
      | succ m ih =>
        intro a b hab
        rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp] at hab
        exact hinj (ih hab)
    rw [eq_bot_iff]
    intro x hx
    rw [mem_rootSubspace_iff] at hx
    obtain ⟨k, hk⟩ := hx
    rw [Submodule.mem_bot]
    exact hpow_inj (k + 1) (by rwa [map_zero])

/-- `T.rootSubspace μ = ⊥` iff `μ` is not an eigenvalue of `T`. -/
theorem rootSubspace_eq_bot_iff_not_hasEigenvalue (T : X →L[𝕜] X) (μ : 𝕜) :
    T.rootSubspace μ = ⊥ ↔ ¬ Module.End.HasEigenvalue (T : X →ₗ[𝕜] X) μ := by
  rw [rootSubspace_eq_bot_iff_ker_eq_bot, ker_sub_smul_eq_generalizedEigenspace_one,
    generalizedEigenspace_one_eq_eigenspace, Module.End.hasEigenvalue_iff, not_not]

/-- If `μ` is not an eigenvalue of `T`, then `T.rootSubspace μ = ⊥`. -/
theorem rootSubspace_eq_zero_of_not_mem_eigenvalues (T : X →L[𝕜] X) {μ : 𝕜}
    (hμ : ¬ Module.End.HasEigenvalue (T : X →ₗ[𝕜] X) μ) : T.rootSubspace μ = ⊥ :=
  (rootSubspace_eq_bot_iff_not_hasEigenvalue T μ).mpr hμ

/-- If `T` is injective, then `T.rootSubspace 0 = ⊥`. -/
theorem rootSubspace_zero_eq_bot_of_injective {T : X →L[𝕜] X} (hT : Function.Injective T) :
    T.rootSubspace 0 = ⊥ := by
  rw [rootSubspace_eq_bot_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  simp only [zero_smul, sub_zero, LinearMap.mem_ker, coe_coe] at hx
  rw [Submodule.mem_bot]
  exact hT (by rwa [map_zero])

/-- If `T` has finite Riesz ascent `α` at `μ`, then
`T.rootSubspace μ = T.generalizedEigenspace μ α`. -/
theorem rootSubspace_eq_generalizedEigenspace_of_hasAscent {T : X →L[𝕜] X} {μ : 𝕜} {α : ℕ}
    (hα : T.HasAscent μ α) : T.rootSubspace μ = T.generalizedEigenspace μ α := by
  refine le_antisymm ?_ (generalizedEigenspace_le_rootSubspace T μ α)
  rw [rootSubspace_def]
  refine iSup_le fun k => ?_
  rw [generalizedEigenspace_def, generalizedEigenspace_def]
  rcases le_total (k + 1) α with hle | hge
  · exact iteratedKernel_mono T μ hle
  · rw [hα.iteratedKernel_eq_of_le hge]

/-- The algebraic multiplicity `dim (T.rootSubspace μ)` of `μ` for a bounded linear operator `T`. -/
noncomputable def algMultiplicity (T : X →L[𝕜] X) (μ : 𝕜) : ℕ :=
  Module.finrank 𝕜 (T.rootSubspace μ)

/-- Unfolding of `ContinuousLinearMap.algMultiplicity`. -/
theorem algMultiplicity_def (T : X →L[𝕜] X) (μ : 𝕜) :
    T.algMultiplicity μ = Module.finrank 𝕜 (T.rootSubspace μ) := by
  rfl

/-- If `T` has ascent `α` at `μ`, then `T.algMultiplicity μ = T.algebraicMultiplicity μ α`. -/
theorem algMultiplicity_eq_algebraicMultiplicity_of_hasAscent {T : X →L[𝕜] X} {μ : 𝕜} {α : ℕ}
    (hα : T.HasAscent μ α) : T.algMultiplicity μ = T.algebraicMultiplicity μ α := by
  rw [algMultiplicity_def, algebraicMultiplicity_def,
    rootSubspace_eq_generalizedEigenspace_of_hasAscent hα, generalizedEigenspace_def]

/-- Root subspaces corresponding to distinct scalars are linearly independent over any integral
domain with torsion-free module. -/
theorem iSupIndep_rootSubspace [IsDomain 𝕜] [Module.IsTorsionFree 𝕜 X] (T : X →L[𝕜] X) :
    iSupIndep T.rootSubspace := by
  have hfun : T.rootSubspace = Module.End.maxGenEigenspace (T : X →ₗ[𝕜] X) := by
    ext μ x
    rw [rootSubspace_eq_maxGenEigenspace]
  rw [hfun]
  exact Module.End.independent_maxGenEigenspace (T : X →ₗ[𝕜] X)

/-- A family `v : ι → X` is a **system of root vectors** of a bounded linear operator `T` if
there is a nonzero eigenvalue assignment `ev : ι → 𝕜` such that `v i ∈ T.rootSubspace (ev i)`
for all `i`, and for every `μ ≠ 0` the fiber `{i // ev i = μ}` maps to a linear basis of
`T.rootSubspace μ`. -/
def IsRootVectorSystem (T : X →L[𝕜] X) {ι : Type*} (v : ι → X) : Prop :=
  ∃ ev : ι → 𝕜,
    (∀ i, ev i ≠ 0 ∧ v i ∈ T.rootSubspace (ev i)) ∧
    (∀ μ : 𝕜, μ ≠ 0 →
      LinearIndependent 𝕜 (fun j : {i : ι // ev i = μ} => v j.1) ∧
      Submodule.span 𝕜 (Set.range (fun j : {i : ι // ev i = μ} => v j.1)) = T.rootSubspace μ)

/-- Unfolding of `ContinuousLinearMap.IsRootVectorSystem`. -/
theorem isRootVectorSystem_def (T : X →L[𝕜] X) {ι : Type*} (v : ι → X) :
    T.IsRootVectorSystem v ↔
      ∃ ev : ι → 𝕜,
        (∀ i, ev i ≠ 0 ∧ v i ∈ T.rootSubspace (ev i)) ∧
        (∀ μ : 𝕜, μ ≠ 0 →
          LinearIndependent 𝕜 (fun j : {i : ι // ev i = μ} => v j.1) ∧
          Submodule.span 𝕜 (Set.range (fun j : {i : ι // ev i = μ} => v j.1)) =
            T.rootSubspace μ) := by
  rfl

/-- Every vector in a root vector system of `T` is nonzero. -/
theorem IsRootVectorSystem.ne_zero [Nontrivial 𝕜] {T : X →L[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : T.IsRootVectorSystem v) (i : ι) : v i ≠ 0 := by
  obtain ⟨ev, hev, hbas⟩ := hv
  have hli := (hbas (ev i) (hev i).1).1
  exact hli.ne_zero (⟨i, rfl⟩ : {j : ι // ev j = ev i})

/-- The linear span of a root vector system of `T` equals the supremum of all root subspaces
associated to nonzero scalars. -/
theorem IsRootVectorSystem.span_eq_iSup_rootSubspace {T : X →L[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : T.IsRootVectorSystem v) :
    Submodule.span 𝕜 (Set.range v) = ⨆ (μ : 𝕜) (_ : μ ≠ 0), T.rootSubspace μ := by
  obtain ⟨ev, hev, hbas⟩ := hv
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (ev i) (Submodule.mem_iSup_of_mem (hev i).1 (hev i).2)
  · refine iSup₂_le fun μ hμ => ?_
    rw [← (hbas μ hμ).2, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.1, rfl⟩

/-- A root vector system of `T` is globally linearly independent over any integral domain with
torsion-free module. -/
theorem IsRootVectorSystem.linearIndependent [IsDomain 𝕜] [Module.IsTorsionFree 𝕜 X]
    {T : X →L[𝕜] X} {ι : Type*} {v : ι → X} (hv : T.IsRootVectorSystem v) :
    LinearIndependent 𝕜 v := by
  classical
  obtain ⟨ev, hev, hbas⟩ := hv
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let μ := ev i
  let fib : 𝕜 → X := fun ν => ∑ j ∈ s.filter (fun k => ev k = ν), g j • v j
  have hfib_sum : ∑ ν ∈ s.image ev, fib ν = 0 := by
    change ∑ ν ∈ s.image ev, ∑ j ∈ s.filter (fun k => ev k = ν), g j • v j = 0
    rw [Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem ev hj), hsum]
  have hmem_fib : ∀ ν : 𝕜, fib ν ∈ T.rootSubspace ν := by
    intro ν
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjeq : ev j = ν := (Finset.mem_filter.mp hj).2
    exact (T.rootSubspace ν).smul_mem (g j) (hjeq ▸ (hev j).2)
  have hμ_mem : μ ∈ s.image ev := Finset.mem_image_of_mem ev hi
  have hsplit : fib μ + ∑ ν ∈ (s.image ev).erase μ, fib ν = 0 := by
    rw [Finset.add_sum_erase (s.image ev) fib hμ_mem, hfib_sum]
  have hrest_mem : (∑ ν ∈ (s.image ev).erase μ, fib ν) ∈
      ⨆ (ν : 𝕜) (_ : ν ≠ μ), T.rootSubspace ν := by
    refine Submodule.sum_mem _ fun ν hν => ?_
    have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
    exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hne (hmem_fib ν))
  have hneg_mem : fib μ ∈ ⨆ (ν : 𝕜) (_ : ν ≠ μ), T.rootSubspace ν := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact Submodule.neg_mem _ hrest_mem
  have hdisj : Disjoint (T.rootSubspace μ) (⨆ (ν : 𝕜) (_ : ν ≠ μ), T.rootSubspace ν) :=
    iSupIndep_rootSubspace T μ
  have hμ_zero : fib μ = 0 :=
    Submodule.disjoint_def.mp hdisj _ (hmem_fib μ) hneg_mem
  let emb : {k : ι // k ∈ s.filter (fun k => ev k = μ)} ↪ {k : ι // ev k = μ} :=
    ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let sμ : Finset {k : ι // ev k = μ} := (s.filter (fun k => ev k = μ)).attach.map emb
  have hsum_sub : ∑ j ∈ sμ, g j.1 • v j.1 = 0 := by
    rw [Finset.sum_map]
    change ∑ x ∈ (s.filter (fun k => ev k = μ)).attach, g x.1 • v x.1 = 0
    rw [Finset.sum_attach (s.filter (fun k => ev k = μ)) (fun k => g k • v k)]
    exact hμ_zero
  have hi_sub : (⟨i, rfl⟩ : {k : ι // ev k = μ}) ∈ sμ := by
    rw [Finset.mem_map]
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
  exact linearIndependent_iff'.mp (hbas μ (hev i).1).1 sμ (fun j => g j.1) hsum_sub ⟨i, rfl⟩ hi_sub

end Basic

section FieldAndCompact

variable {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X] [TopologicalSpace X]
  [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

/-- If `μ` lies outside the spectrum of `T`, then `T.rootSubspace μ = ⊥`. -/
theorem rootSubspace_eq_bot_of_notMem_spectrum {T : X →L[𝕜] X} {μ : 𝕜}
    (hμ : μ ∉ spectrum 𝕜 T) : T.rootSubspace μ = ⊥ := by
  rw [spectrum.notMem_iff] at hμ
  rw [rootSubspace_eq_bot_iff_ker_eq_bot, ker_sub_smul_eq_generalizedEigenspace_one,
    generalizedEigenspace_def, iteratedKernel_one, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, coe_coe] at hx
  obtain ⟨u, hu⟩ := hμ
  have hu_eq : (u : X →L[𝕜] X) = shiftedCLM T μ := by
    rw [hu, shiftedCLM_def, Algebra.algebraMap_eq_smul_one]
  have hux : (u : X →L[𝕜] X) x = 0 := by rwa [hu_eq]
  have hzero : x = 0 := by
    calc x = (((u⁻¹ * u : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)) x := by simp
      _ = ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X) ((u : X →L[𝕜] X) x) := rfl
      _ = 0 := by rw [hux, map_zero]
  rwa [Submodule.mem_bot]

/-- Geometric multiplicity is at most algebraic multiplicity whenever the root subspace is
finite-dimensional. -/
theorem geomMultiplicity_le_algMultiplicity (T : X →L[𝕜] X) (μ : 𝕜)
    [FiniteDimensional 𝕜 (T.rootSubspace μ)] :
    T.geomMultiplicity μ ≤ T.algMultiplicity μ := by
  rw [geomMultiplicity_def, algMultiplicity_def]
  exact Submodule.finrank_mono (ker_le_rootSubspace T μ)

end FieldAndCompact

section Normed

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A **normalized root vector system** of a bounded linear operator `T` is a root vector system
consisting of unit vectors. -/
def IsNormalizedRootVectorSystem (T : X →L[𝕜] X) {ι : Type*} (v : ι → X) : Prop :=
  T.IsRootVectorSystem v ∧ ∀ i, ‖v i‖ = 1

/-- Unfolding of `ContinuousLinearMap.IsNormalizedRootVectorSystem`. -/
theorem isNormalizedRootVectorSystem_iff (T : X →L[𝕜] X) {ι : Type*} (v : ι → X) :
    T.IsNormalizedRootVectorSystem v ↔ T.IsRootVectorSystem v ∧ ∀ i, ‖v i‖ = 1 := by
  rfl

/-- A normalized root vector system is in particular a root vector system. -/
theorem IsNormalizedRootVectorSystem.isRootVectorSystem {T : X →L[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : T.IsNormalizedRootVectorSystem v) : T.IsRootVectorSystem v :=
  hv.1

/-- Every vector in a normalized root vector system has norm `1`. -/
theorem IsNormalizedRootVectorSystem.norm_eq_one {T : X →L[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : T.IsNormalizedRootVectorSystem v) (i : ι) : ‖v i‖ = 1 :=
  hv.2 i

end Normed

section CompactRoot

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- For a compact operator `T` and any `μ ≠ 0`, the root subspace `T.rootSubspace μ` is
finite-dimensional. -/
theorem finiteDimensional_rootSubspace_of_isCompactOperator {T : X →L[𝕜] X}
    (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (T.rootSubspace μ) := by
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hT hμ
  rw [rootSubspace_eq_generalizedEigenspace_of_hasAscent hα, generalizedEigenspace_def]
  exact finiteDimensional_iteratedKernel_of_isCompactOperator hT hμ α

/-- For a compact operator `T` and any `μ ≠ 0`, the geometric multiplicity does not exceed the
algebraic multiplicity. -/
theorem geomMultiplicity_le_algMultiplicity_of_isCompactOperator {T : X →L[𝕜] X}
    (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) :
    T.geomMultiplicity μ ≤ T.algMultiplicity μ := by
  have := finiteDimensional_rootSubspace_of_isCompactOperator hT hμ
  exact geomMultiplicity_le_algMultiplicity T μ

end CompactRoot

end ContinuousLinearMap

/-! ### Section 2: Root subspaces and root vector systems for unbounded operators -/

namespace LinearPMap

section Algebraic

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The eigenspace `{x ∈ A.domain | A x = μ • x}` of a partial linear map `A` at `μ`. -/
def eigenspace (A : X →ₗ.[𝕜] X) (μ : 𝕜) : Submodule 𝕜 X where
  carrier := {x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = μ • x}
  zero_mem' := ⟨A.domain.zero_mem, by
    change A (0 : A.domain) = μ • (0 : X)
    simp⟩
  add_mem' := by
    rintro x y ⟨hx, hAx⟩ ⟨hy, hAy⟩
    refine ⟨A.domain.add_mem hx hy, ?_⟩
    have h : (⟨x + y, A.domain.add_mem hx hy⟩ : A.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add, hAx, hAy, smul_add]
  smul_mem' := by
    rintro c x ⟨hx, hAx⟩
    refine ⟨A.domain.smul_mem c hx, ?_⟩
    have h : (⟨c • x, A.domain.smul_mem c hx⟩ : A.domain) = c • ⟨x, hx⟩ := rfl
    rw [h, map_smul, hAx, smul_comm]

/-- Membership in `A.eigenspace μ`. -/
theorem mem_eigenspace_iff {A : X →ₗ.[𝕜] X} {μ : 𝕜} {x : X} :
    x ∈ A.eigenspace μ ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = μ • x := by
  rfl

/-- Every eigenvector lies in `A.domain`. -/
theorem eigenspace_le_domain (A : X →ₗ.[𝕜] X) (μ : 𝕜) : A.eigenspace μ ≤ A.domain := by
  rintro x ⟨hx, _⟩; exact hx

/-- The geometric multiplicity `dim (A.eigenspace μ)` of a partial linear map `A` at `μ`. -/
noncomputable def geomMultiplicity (A : X →ₗ.[𝕜] X) (μ : 𝕜) : ℕ :=
  Module.finrank 𝕜 (A.eigenspace μ)

/-- Unfolding of `LinearPMap.geomMultiplicity`. -/
theorem geomMultiplicity_def (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    A.geomMultiplicity μ = Module.finrank 𝕜 (A.eigenspace μ) := by
  rfl

/-- The `k`-th algebraic generalized eigenspace `ker ((A - μ • I)^k)` of a partial linear map `A`,
defined recursively by `ker ((A - μ • I)^0) = ⊥` and
`x ∈ ker ((A - μ • I)^(k + 1)) ↔ x ∈ A.domain ∧ A x - μ • x ∈ ker ((A - μ • I)^k)`. -/
def generalizedEigenspace (A : X →ₗ.[𝕜] X) (μ : 𝕜) : ℕ → Submodule 𝕜 X
  | 0 => ⊥
  | k + 1 =>
    { carrier := {x : X | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ - μ • x ∈ A.generalizedEigenspace μ k}
      zero_mem' := ⟨A.domain.zero_mem, by
        have h0 : A ⟨0, A.domain.zero_mem⟩ = 0 := map_zero A
        rw [h0, smul_zero, sub_self]
        exact (A.generalizedEigenspace μ k).zero_mem⟩
      add_mem' := by
        rintro x y ⟨hx, hAx⟩ ⟨hy, hAy⟩
        refine ⟨A.domain.add_mem hx hy, ?_⟩
        have h : (⟨x + y, A.domain.add_mem hx hy⟩ : A.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [h, map_add, smul_add, add_sub_add_comm]
        exact (A.generalizedEigenspace μ k).add_mem hAx hAy
      smul_mem' := by
        rintro c x ⟨hx, hAx⟩
        refine ⟨A.domain.smul_mem c hx, ?_⟩
        have h : (⟨c • x, A.domain.smul_mem c hx⟩ : A.domain) = c • ⟨x, hx⟩ := rfl
        rw [h, map_smul, smul_comm, ← smul_sub]
        exact (A.generalizedEigenspace μ k).smul_mem c hAx }

/-- The `0`-th generalized eigenspace of `A` is `⊥`. -/
@[simp]
theorem generalizedEigenspace_zero (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    A.generalizedEigenspace μ 0 = ⊥ := by
  rfl

/-- Membership in `A.generalizedEigenspace μ (k + 1)`. -/
theorem mem_generalizedEigenspace_succ_iff {A : X →ₗ.[𝕜] X} {μ : 𝕜} {k : ℕ} {x : X} :
    x ∈ A.generalizedEigenspace μ (k + 1) ↔
      ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ - μ • x ∈ A.generalizedEigenspace μ k := by
  rfl

/-- The first generalized eigenspace of `A` equals its eigenspace. -/
theorem generalizedEigenspace_one_eq_eigenspace (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    A.generalizedEigenspace μ 1 = A.eigenspace μ := by
  ext x
  simp [mem_generalizedEigenspace_succ_iff, mem_eigenspace_iff, sub_eq_zero]

/-- The generalized eigenspaces of `A` form an ascending chain. -/
theorem generalizedEigenspace_mono (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    Monotone (A.generalizedEigenspace μ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact bot_le
  | succ m ih =>
    intro x hx
    rw [mem_generalizedEigenspace_succ_iff] at hx ⊢
    obtain ⟨hx_dom, hAx⟩ := hx
    exact ⟨hx_dom, ih hAx⟩

/-- Every generalized eigenspace of `A` is contained in `A.domain`. -/
theorem generalizedEigenspace_le_domain (A : X →ₗ.[𝕜] X) (μ : 𝕜) (k : ℕ) :
    A.generalizedEigenspace μ k ≤ A.domain := by
  cases k with
  | zero => exact bot_le
  | succ m => rintro x ⟨hx, _⟩; exact hx

/-- The `k`-th generalized eigenspace of `A` is contained in `A.domainPow k`. -/
theorem generalizedEigenspace_le_domainPow (A : X →ₗ.[𝕜] X) (μ : 𝕜) (k : ℕ) :
    A.generalizedEigenspace μ k ≤ A.domainPow k := by
  suffices h : ∀ n m, n ≤ m → A.generalizedEigenspace μ m ≤ A.domainPow n from h k k le_rfl
  intro n
  induction n with
  | zero =>
    intro m _
    rw [domainPow_zero]
    exact le_top
  | succ n ih =>
    intro m hnm
    cases m with
    | zero => omega
    | succ j =>
      intro x hx
      have hx_n : x ∈ A.domainPow n := ih (j + 1) (by omega) hx
      rw [mem_generalizedEigenspace_succ_iff] at hx
      obtain ⟨hx_dom, hAx⟩ := hx
      rw [mem_domainPow_succ]
      refine ⟨hx_dom, ?_⟩
      have hsub : A ⟨x, hx_dom⟩ - μ • x ∈ A.domainPow n := ih j (by omega) hAx
      have hsum := (A.domainPow n).add_mem hsub ((A.domainPow n).smul_mem μ hx_n)
      simpa only [sub_add_cancel] using hsum

/-- The direct algebraic root subspace `⨆ k, A.generalizedEigenspace μ (k + 1)` of a partial
linear map `A` at `μ`. -/
def rootSubspace (A : X →ₗ.[𝕜] X) (μ : 𝕜) : Submodule 𝕜 X :=
  ⨆ k : ℕ, A.generalizedEigenspace μ (k + 1)

/-- Unfolding of `LinearPMap.rootSubspace`. -/
theorem rootSubspace_def (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    A.rootSubspace μ = ⨆ k : ℕ, A.generalizedEigenspace μ (k + 1) := by
  rfl

/-- Membership in `A.rootSubspace μ`. -/
theorem mem_rootSubspace_iff {A : X →ₗ.[𝕜] X} {μ : 𝕜} {x : X} :
    x ∈ A.rootSubspace μ ↔ ∃ k : ℕ, x ∈ A.generalizedEigenspace μ (k + 1) := by
  have hdir : Directed (· ≤ ·) (fun k : ℕ => A.generalizedEigenspace μ (k + 1)) := by
    intro a b
    exact ⟨max a b,
      generalizedEigenspace_mono A μ (Nat.succ_le_succ (le_max_left a b)),
      generalizedEigenspace_mono A μ (Nat.succ_le_succ (le_max_right a b))⟩
  rw [rootSubspace_def, Submodule.mem_iSup_of_directed _ hdir]

/-- Every generalized eigenspace `A.generalizedEigenspace μ k` is contained in
`A.rootSubspace μ`. -/
theorem generalizedEigenspace_le_rootSubspace (A : X →ₗ.[𝕜] X) (μ : 𝕜) (k : ℕ) :
    A.generalizedEigenspace μ k ≤ A.rootSubspace μ := by
  cases k with
  | zero => exact bot_le
  | succ m =>
    rw [rootSubspace_def]
    exact le_iSup (fun n => A.generalizedEigenspace μ (n + 1)) m

/-- The eigenspace `A.eigenspace μ` is contained in `A.rootSubspace μ`. -/
theorem eigenspace_le_rootSubspace (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    A.eigenspace μ ≤ A.rootSubspace μ := by
  rw [← generalizedEigenspace_one_eq_eigenspace]
  exact generalizedEigenspace_le_rootSubspace A μ 1

/-- Every root vector of `A` lies in `A.domain`. -/
theorem rootSubspace_le_domain (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    A.rootSubspace μ ≤ A.domain := by
  rw [rootSubspace_def]
  exact iSup_le fun k => generalizedEigenspace_le_domain A μ (k + 1)

/-- `A.rootSubspace μ` is `A`-invariant. -/
theorem mapsTo_rootSubspace (A : X →ₗ.[𝕜] X) (μ : 𝕜) {x : X} (hx : x ∈ A.rootSubspace μ) :
    ∃ hdom : x ∈ A.domain, A ⟨x, hdom⟩ ∈ A.rootSubspace μ := by
  rw [mem_rootSubspace_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [mem_generalizedEigenspace_succ_iff] at hk
  obtain ⟨hdom, hAx⟩ := hk
  refine ⟨hdom, ?_⟩
  have h1 : A ⟨x, hdom⟩ - μ • x ∈ A.rootSubspace μ :=
    generalizedEigenspace_le_rootSubspace A μ k hAx
  have h2 : μ • x ∈ A.rootSubspace μ :=
    (A.rootSubspace μ).smul_mem μ
      (generalizedEigenspace_le_rootSubspace A μ (k + 1)
        (by rw [mem_generalizedEigenspace_succ_iff]; exact ⟨hdom, hAx⟩))
  simpa only [sub_add_cancel] using (A.rootSubspace μ).add_mem h1 h2

/-- The algebraic multiplicity `dim (A.rootSubspace μ)` of `A` at `μ`. -/
noncomputable def algMultiplicity (A : X →ₗ.[𝕜] X) (μ : 𝕜) : ℕ :=
  Module.finrank 𝕜 (A.rootSubspace μ)

/-- Unfolding of `LinearPMap.algMultiplicity`. -/
theorem algMultiplicity_def (A : X →ₗ.[𝕜] X) (μ : 𝕜) :
    A.algMultiplicity μ = Module.finrank 𝕜 (A.rootSubspace μ) := by
  rfl

/-- A family `v : ι → X` is a **system of root vectors** of a partial linear map `A` if there is
an eigenvalue assignment `ev : ι → 𝕜` such that `v i ∈ A.rootSubspace (ev i)` for all `i`, and for
every `μ : 𝕜` the fiber `{i // ev i = μ}` maps to a linear basis of `A.rootSubspace μ`. -/
def IsRootVectorSystem (A : X →ₗ.[𝕜] X) {ι : Type*} (v : ι → X) : Prop :=
  ∃ ev : ι → 𝕜,
    (∀ i, v i ∈ A.rootSubspace (ev i)) ∧
    (∀ μ : 𝕜,
      LinearIndependent 𝕜 (fun j : {i : ι // ev i = μ} => v j.1) ∧
      Submodule.span 𝕜 (Set.range (fun j : {i : ι // ev i = μ} => v j.1)) = A.rootSubspace μ)

/-- Unfolding of `LinearPMap.IsRootVectorSystem`. -/
theorem isRootVectorSystem_def (A : X →ₗ.[𝕜] X) {ι : Type*} (v : ι → X) :
    A.IsRootVectorSystem v ↔
      ∃ ev : ι → 𝕜,
        (∀ i, v i ∈ A.rootSubspace (ev i)) ∧
        (∀ μ : 𝕜,
          LinearIndependent 𝕜 (fun j : {i : ι // ev i = μ} => v j.1) ∧
          Submodule.span 𝕜 (Set.range (fun j : {i : ι // ev i = μ} => v j.1)) =
            A.rootSubspace μ) := by
  rfl

/-- Every vector in a root vector system of `A` is nonzero. -/
theorem IsRootVectorSystem.ne_zero [Nontrivial 𝕜] {A : X →ₗ.[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : A.IsRootVectorSystem v) (i : ι) : v i ≠ 0 := by
  obtain ⟨ev, _, hbas⟩ := hv
  exact (hbas (ev i)).1.ne_zero (⟨i, rfl⟩ : {j : ι // ev j = ev i})

/-- The linear span of a root vector system of `A` equals the supremum of all root subspaces
of `A`. -/
theorem IsRootVectorSystem.span_eq_iSup_rootSubspace {A : X →ₗ.[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : A.IsRootVectorSystem v) :
    Submodule.span 𝕜 (Set.range v) = ⨆ μ : 𝕜, A.rootSubspace μ := by
  obtain ⟨ev, hev, hbas⟩ := hv
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (ev i) (hev i)
  · refine iSup_le fun μ => ?_
    rw [← (hbas μ).2, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.1, rfl⟩

end Algebraic

section FieldAlgebraic

variable {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Geometric multiplicity is at most algebraic multiplicity whenever `A.rootSubspace μ` is
finite-dimensional. -/
theorem geomMultiplicity_le_algMultiplicity (A : X →ₗ.[𝕜] X) (μ : 𝕜)
    [FiniteDimensional 𝕜 (A.rootSubspace μ)] :
    A.geomMultiplicity μ ≤ A.algMultiplicity μ := by
  rw [geomMultiplicity_def, algMultiplicity_def]
  exact Submodule.finrank_mono (eigenspace_le_rootSubspace A μ)

end FieldAlgebraic

section ResolventCharacterization

variable {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [AddCommGroup X] [TopologicalSpace X]
  [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

/-- The resolvent-based root subspace `(A.resolvent lam).rootSubspace ((lam - μ)⁻¹)` of `A` at `μ`
relative to a resolvent parameter `lam`. -/
noncomputable def resolventRootSubspace (A : X →ₗ.[𝕜] X) (lam : 𝕜) (μ : 𝕜) : Submodule 𝕜 X :=
  (A.resolvent lam).rootSubspace ((lam - μ)⁻¹)

/-- Unfolding of `LinearPMap.resolventRootSubspace`. -/
theorem resolventRootSubspace_def (A : X →ₗ.[𝕜] X) (lam : 𝕜) (μ : 𝕜) :
    A.resolventRootSubspace lam μ = (A.resolvent lam).rootSubspace ((lam - μ)⁻¹) := by
  rfl

omit [TopologicalSpace 𝕜] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] in
/-- At every point `lam ∈ A.resolventSet`, the resolvent `A.resolvent lam` is injective. -/
theorem resolvent_injective {A : X →ₗ.[𝕜] X} {lam : 𝕜} (hlam : lam ∈ A.resolventSet) :
    Function.Injective (A.resolvent lam) := by
  intro x y hxy
  have h0 : A.resolvent lam (x - y) = 0 := by
    rw [(A.resolvent lam).map_sub, hxy, sub_self]
  have hsub := smul_sub_apply_resolvent hlam (x - y)
  have hdom0 : (⟨A.resolvent lam (x - y), resolvent_mem_domain hlam (x - y)⟩ : A.domain) = 0 :=
    Subtype.ext h0
  rw [hdom0, h0, smul_zero, map_zero, sub_self] at hsub
  exact sub_eq_zero.mp hsub.symm

omit [TopologicalSpace 𝕜] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] in
private lemma resolvent_apply_sub_smul {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) (μ : 𝕜) {x : X} (hx : x ∈ A.domain) :
    A.resolvent lam (A ⟨x, hx⟩ - μ • x) = (lam - μ) • A.resolvent lam x - x := by
  have hdecomp : A ⟨x, hx⟩ - μ • x = (lam - μ) • x - (lam • x - A ⟨x, hx⟩) := by
    rw [sub_smul]; abel
  rw [hdecomp, (A.resolvent lam).map_sub, (A.resolvent lam).map_smul,
    resolvent_smul_sub_apply hlam ⟨x, hx⟩]

private lemma generalizedEigenspace_zero_eq_bot_of_injective {T : X →L[𝕜] X}
    (hT : Function.Injective T) (k : ℕ) : T.generalizedEigenspace 0 k = ⊥ := by
  induction k with
  | zero =>
    rw [ContinuousLinearMap.generalizedEigenspace_def, ContinuousLinearMap.iteratedKernel_zero]
  | succ m ih =>
    rw [eq_bot_iff]
    intro x hx
    rw [ContinuousLinearMap.mem_generalizedEigenspace_iff, pow_succ, mul_apply_eq_comp] at hx
    have hmem : ContinuousLinearMap.shiftedCLM T 0 x ∈ T.generalizedEigenspace 0 m := by
      rwa [ContinuousLinearMap.mem_generalizedEigenspace_iff]
    rw [ih, Submodule.mem_bot, ContinuousLinearMap.shiftedCLM_apply, zero_smul, zero_sub,
      neg_eq_zero] at hmem
    rw [Submodule.mem_bot]
    exact hT (hmem.trans T.map_zero.symm)

/-- Exact spectral mapping for every iterated generalized eigenspace: for `lam ∈ A.resolventSet`,
`A.generalizedEigenspace μ k = (A.resolvent lam).generalizedEigenspace ((lam - μ)⁻¹) k`. -/
theorem generalizedEigenspace_eq_resolvent {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) (μ : 𝕜) (k : ℕ) :
    A.generalizedEigenspace μ k =
      (A.resolvent lam).generalizedEigenspace ((lam - μ)⁻¹) k := by
  set R := A.resolvent lam
  have hRinj : Function.Injective R := resolvent_injective hlam
  induction k with
  | zero =>
    rw [generalizedEigenspace_zero, ContinuousLinearMap.generalizedEigenspace_def,
      ContinuousLinearMap.iteratedKernel_zero]
  | succ m ih =>
    by_cases hμ : μ = lam
    · subst hμ
      simp only [sub_self, inv_zero] at ih ⊢
      have hbot : R.generalizedEigenspace 0 (m + 1) = ⊥ :=
        generalizedEigenspace_zero_eq_bot_of_injective hRinj (m + 1)
      have hbotm : R.generalizedEigenspace 0 m = ⊥ :=
        generalizedEigenspace_zero_eq_bot_of_injective hRinj m
      rw [hbot, eq_bot_iff]
      intro x hx
      rw [mem_generalizedEigenspace_succ_iff, ih, hbotm] at hx
      obtain ⟨hx_dom, hAx⟩ := hx
      rw [Submodule.mem_bot] at hAx
      have heq : A ⟨x, hx_dom⟩ = μ • x := sub_eq_zero.mp hAx
      have hzero : (⟨x, hx_dom⟩ : A.domain) = 0 :=
        eq_zero_of_apply_eq_smul hlam ⟨x, hx_dom⟩ heq
      rw [Submodule.mem_bot]
      exact congrArg Subtype.val hzero
    · have hsub_ne : lam - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
      set c : 𝕜 := (lam - μ)⁻¹
      have hc : c ≠ 0 := inv_ne_zero hsub_ne
      ext x
      constructor
      · intro hx
        rw [mem_generalizedEigenspace_succ_iff] at hx
        obtain ⟨hx_dom, hAx⟩ := hx
        rw [ih] at hAx
        have hRy : R (A ⟨x, hx_dom⟩ - μ • x) ∈ R.generalizedEigenspace c m := by
          rw [ContinuousLinearMap.generalizedEigenspace_def] at hAx ⊢
          exact ContinuousLinearMap.mapsTo_iteratedKernel R c m hAx
        have hshift : ContinuousLinearMap.shiftedCLM R c x =
            -(c • R (A ⟨x, hx_dom⟩ - μ • x)) := by
          rw [resolvent_apply_sub_smul hlam μ hx_dom, ContinuousLinearMap.shiftedCLM_apply,
            smul_sub, smul_smul, inv_mul_cancel₀ hsub_ne, one_smul, neg_sub]
        have hmem : ContinuousLinearMap.shiftedCLM R c x ∈ R.generalizedEigenspace c m := by
          rw [hshift]
          exact (R.generalizedEigenspace c m).neg_mem
            ((R.generalizedEigenspace c m).smul_mem c hRy)
        rw [ContinuousLinearMap.mem_generalizedEigenspace_iff] at hmem ⊢
        rwa [pow_succ, mul_apply_eq_comp]
      · intro hx
        rw [ContinuousLinearMap.mem_generalizedEigenspace_iff, pow_succ, mul_apply_eq_comp] at hx
        have hz_R : ContinuousLinearMap.shiftedCLM R c x ∈ R.generalizedEigenspace c m := by
          rwa [ContinuousLinearMap.mem_generalizedEigenspace_iff]
        have hz_A : ContinuousLinearMap.shiftedCLM R c x ∈ A.generalizedEigenspace μ m :=
          ih.symm ▸ hz_R
        have hz_dom : ContinuousLinearMap.shiftedCLM R c x ∈ A.domain :=
          generalizedEigenspace_le_domain A μ m hz_A
        have hRx_dom : R x ∈ A.domain := resolvent_mem_domain hlam x
        have hcx_dom : c • x ∈ A.domain := by
          have heq : c • x = ContinuousLinearMap.shiftedCLM R c x + R x := by
            simp [ContinuousLinearMap.shiftedCLM_apply]
          rw [heq]
          exact A.domain.add_mem hz_dom hRx_dom
        have hx_dom : x ∈ A.domain := by
          have heq : x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          rw [heq]
          exact A.domain.smul_mem c⁻¹ hcx_dom
        rw [mem_generalizedEigenspace_succ_iff]
        refine ⟨hx_dom, ?_⟩
        rw [ih, ContinuousLinearMap.mem_generalizedEigenspace_iff]
        have hRw : R (A ⟨x, hx_dom⟩ - μ • x) =
            -(lam - μ) • ContinuousLinearMap.shiftedCLM R c x := by
          rw [resolvent_apply_sub_smul hlam μ hx_dom, ContinuousLinearMap.shiftedCLM_apply,
            neg_smul, smul_sub, smul_smul, mul_inv_cancel₀ hsub_ne, one_smul, neg_sub]
        have hRw_mem : R (A ⟨x, hx_dom⟩ - μ • x) ∈ R.generalizedEigenspace c m := by
          rw [hRw]
          exact (R.generalizedEigenspace c m).smul_mem (-(lam - μ)) hz_R
        rw [ContinuousLinearMap.mem_generalizedEigenspace_iff] at hRw_mem
        have hcomm : Commute (ContinuousLinearMap.shiftedCLM R c) R :=
          ((Commute.one_left R).smul_left c).sub_left (Commute.refl R)
        have hcomm_pow : R ((ContinuousLinearMap.shiftedCLM R c ^ m) (A ⟨x, hx_dom⟩ - μ • x)) =
            (ContinuousLinearMap.shiftedCLM R c ^ m) (R (A ⟨x, hx_dom⟩ - μ • x)) :=
          (DFunLike.congr_fun (hcomm.pow_left m).eq (A ⟨x, hx_dom⟩ - μ • x)).symm
        exact hRinj (hcomm_pow.trans (hRw_mem.trans R.map_zero.symm))

/-- Eigenvalue spectral mapping: for `lam ∈ A.resolventSet` and any `μ : 𝕜`,
`A.eigenspace μ = ker (A.resolvent lam - (lam - μ)⁻¹ • 1)`. -/
theorem eigenspace_eq_ker_resolvent {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) (μ : 𝕜) :
    A.eigenspace μ =
      LinearMap.ker ((A.resolvent lam - (lam - μ)⁻¹ • (1 : X →L[𝕜] X) : X →L[𝕜] X) :
        X →ₗ[𝕜] X) := by
  rw [← generalizedEigenspace_one_eq_eigenspace, generalizedEigenspace_eq_resolvent hlam μ 1,
    ← ContinuousLinearMap.ker_sub_smul_eq_generalizedEigenspace_one]

/-- Resolvent characterization of the root subspace: for every `lam ∈ A.resolventSet` and `μ : 𝕜`,
`A.rootSubspace μ = (A.resolvent lam).rootSubspace ((lam - μ)⁻¹)`. -/
theorem rootSubspace_eq_resolventRootSubspace {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) (μ : 𝕜) :
    A.rootSubspace μ = A.resolventRootSubspace lam μ := by
  rw [rootSubspace_def, resolventRootSubspace_def, ContinuousLinearMap.rootSubspace_def]
  exact iSup_congr fun k => generalizedEigenspace_eq_resolvent hlam μ (k + 1)

/-- Resolvent-parameter independence: `(A.resolvent lam).rootSubspace ((lam - μ)⁻¹)` is
independent of the choice of `lam ∈ A.resolventSet`. -/
theorem resolventRootSubspace_eq_of_mem_resolventSet {A : X →ₗ.[𝕜] X} {lam₁ lam₂ : 𝕜}
    (hlam₁ : lam₁ ∈ A.resolventSet) (hlam₂ : lam₂ ∈ A.resolventSet) (μ : 𝕜) :
    A.resolventRootSubspace lam₁ μ = A.resolventRootSubspace lam₂ μ := by
  rw [← rootSubspace_eq_resolventRootSubspace hlam₁ μ,
    rootSubspace_eq_resolventRootSubspace hlam₂ μ]

/-- At any point of the resolvent set, the root subspace is trivial. -/
theorem rootSubspace_eq_bot_of_mem_resolventSet {A : X →ₗ.[𝕜] X} {μ : 𝕜}
    (hμ : μ ∈ A.resolventSet) : A.rootSubspace μ = ⊥ := by
  rw [rootSubspace_eq_resolventRootSubspace hμ μ, resolventRootSubspace_def, sub_self, inv_zero]
  exact ContinuousLinearMap.rootSubspace_zero_eq_bot_of_injective (resolvent_injective hμ)

/-- Geometric multiplicity is preserved by the resolvent spectral map. -/
theorem geomMultiplicity_eq_resolvent {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) (μ : 𝕜) :
    A.geomMultiplicity μ = (A.resolvent lam).geomMultiplicity ((lam - μ)⁻¹) := by
  rw [geomMultiplicity_def, ContinuousLinearMap.geomMultiplicity_def,
    eigenspace_eq_ker_resolvent hlam μ]

/-- Algebraic multiplicity is preserved by the resolvent spectral map. -/
theorem algMultiplicity_eq_resolvent {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) (μ : 𝕜) :
    A.algMultiplicity μ = (A.resolvent lam).algMultiplicity ((lam - μ)⁻¹) := by
  rw [algMultiplicity_def, ContinuousLinearMap.algMultiplicity_def,
    rootSubspace_eq_resolventRootSubspace hlam μ, resolventRootSubspace_def]

/-- Root subspaces of `A` corresponding to distinct scalars are linearly independent whenever
`A.resolventSet` is nonempty. -/
theorem iSupIndep_rootSubspace {A : X →ₗ.[𝕜] X} (hres : A.resolventSet.Nonempty) :
    iSupIndep A.rootSubspace := by
  obtain ⟨lam, hlam⟩ := hres
  have hfun : A.rootSubspace = fun μ => (A.resolvent lam).rootSubspace ((lam - μ)⁻¹) := by
    ext μ x
    rw [rootSubspace_eq_resolventRootSubspace hlam μ, resolventRootSubspace_def]
  rw [hfun]
  have hinj : Function.Injective (fun μ : 𝕜 => (lam - μ)⁻¹) := fun μ₁ μ₂ h =>
    sub_right_inj.mp (inv_inj.mp h)
  exact (ContinuousLinearMap.iSupIndep_rootSubspace (A.resolvent lam)).comp hinj

/-- For `lam ∈ A.resolventSet`, a family `v` is a root vector system of `A` iff it is a root
vector system of the bounded operator `A.resolvent lam`. -/
theorem isRootVectorSystem_iff_resolvent {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) {ι : Type*} {v : ι → X} :
    A.IsRootVectorSystem v ↔ (A.resolvent lam).IsRootVectorSystem v := by
  constructor
  · rintro ⟨ev, hev, hbas⟩
    have hev_ne : ∀ i, ev i ≠ lam := by
      intro i hEq
      have hv0 : v i ≠ 0 := (hbas (ev i)).1.ne_zero (⟨i, rfl⟩ : {j : ι // ev j = ev i})
      have hmem : v i ∈ A.rootSubspace lam := hEq ▸ hev i
      rw [rootSubspace_eq_bot_of_mem_resolventSet hlam, Submodule.mem_bot] at hmem
      exact hv0 hmem
    refine ⟨fun i => (lam - ev i)⁻¹, ?_, ?_⟩
    · intro i
      refine ⟨inv_ne_zero (sub_ne_zero.mpr (Ne.symm (hev_ne i))), ?_⟩
      rw [← resolventRootSubspace_def, ← rootSubspace_eq_resolventRootSubspace hlam]
      exact hev i
    · intro ν hν
      set μ : 𝕜 := lam - ν⁻¹
      have hroot : (A.resolvent lam).rootSubspace ν = A.rootSubspace μ := by
        rw [rootSubspace_eq_resolventRootSubspace hlam μ, resolventRootSubspace_def]
        have hcalc : (lam - μ)⁻¹ = ν := by simp [μ]
        rw [hcalc]
      have hiff : ∀ i : ι, (lam - ev i)⁻¹ = ν ↔ ev i = μ := by
        intro i
        constructor
        · intro h
          have h1 : lam - ev i = ν⁻¹ := by rw [← h, inv_inv]
          simp only [μ, ← h1, sub_sub_cancel]
        · intro h
          rw [h]
          simp [μ]
      let e : {i : ι // (lam - ev i)⁻¹ = ν} ≃ {i : ι // ev i = μ} :=
        Equiv.subtypeEquivRight hiff
      have hli : LinearIndependent 𝕜 (fun j : {i : ι // (lam - ev i)⁻¹ = ν} => v j.1) :=
        (hbas μ).1.comp e e.injective
      have hspan :
          Submodule.span 𝕜 (Set.range (fun j : {i : ι // (lam - ev i)⁻¹ = ν} => v j.1)) =
            (A.resolvent lam).rootSubspace ν := by
        rw [hroot, ← (hbas μ).2]
        congr 1
        ext x
        simp only [Set.mem_range, Subtype.exists]
        exact exists_congr fun i => ⟨fun ⟨hi, hx⟩ => ⟨(hiff i).mp hi, hx⟩,
          fun ⟨hi, hx⟩ => ⟨(hiff i).mpr hi, hx⟩⟩
      exact ⟨hli, hspan⟩
  · rintro ⟨ev', hev', hbas'⟩
    refine ⟨fun i => lam - (ev' i)⁻¹, ?_, ?_⟩
    · intro i
      rw [rootSubspace_eq_resolventRootSubspace hlam, resolventRootSubspace_def]
      simpa only [sub_sub_cancel, inv_inv] using (hev' i).2
    · intro μ
      by_cases hμ : μ = lam
      · rw [hμ, rootSubspace_eq_bot_of_mem_resolventSet hlam]
        have hempty : IsEmpty {i : ι // lam - (ev' i)⁻¹ = lam} := by
          refine ⟨fun j => ?_⟩
          have h0 : (ev' j.1)⁻¹ = 0 := sub_eq_self.mp j.2
          exact (hev' j.1).1 (inv_eq_zero.mp h0)
        refine ⟨linearIndependent_empty_type, ?_⟩
        rw [Set.range_eq_empty, Submodule.span_empty]
      · set ν : 𝕜 := (lam - μ)⁻¹
        have hν : ν ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm hμ))
        have hroot : A.rootSubspace μ = (A.resolvent lam).rootSubspace ν := by
          rw [rootSubspace_eq_resolventRootSubspace hlam μ, resolventRootSubspace_def]
        have hiff : ∀ i : ι, lam - (ev' i)⁻¹ = μ ↔ ev' i = ν := by
          intro i
          constructor
          · intro h
            have h1 : (ev' i)⁻¹ = lam - μ := by
              rw [← h, sub_sub_cancel]
            rw [← inv_inv (ev' i), h1]
          · intro h
            rw [h]
            simp [ν]
        let e : {i : ι // lam - (ev' i)⁻¹ = μ} ≃ {i : ι // ev' i = ν} :=
          Equiv.subtypeEquivRight hiff
        have hli : LinearIndependent 𝕜 (fun j : {i : ι // lam - (ev' i)⁻¹ = μ} => v j.1) :=
          (hbas' ν hν).1.comp e e.injective
        have hspan :
            Submodule.span 𝕜 (Set.range (fun j : {i : ι // lam - (ev' i)⁻¹ = μ} => v j.1)) =
              A.rootSubspace μ := by
          rw [hroot, ← (hbas' ν hν).2]
          congr 1
          ext x
          simp only [Set.mem_range, Subtype.exists]
          exact exists_congr fun i => ⟨fun ⟨hi, hx⟩ => ⟨(hiff i).mp hi, hx⟩,
            fun ⟨hi, hx⟩ => ⟨(hiff i).mpr hi, hx⟩⟩
        exact ⟨hli, hspan⟩

/-- Every root vector system of an operator with nonempty resolvent set is globally linearly
independent. -/
theorem IsRootVectorSystem.linearIndependent {A : X →ₗ.[𝕜] X} (hres : A.resolventSet.Nonempty)
    {ι : Type*} {v : ι → X} (hv : A.IsRootVectorSystem v) : LinearIndependent 𝕜 v := by
  obtain ⟨lam, hlam⟩ := hres
  exact ContinuousLinearMap.IsRootVectorSystem.linearIndependent
    ((isRootVectorSystem_iff_resolvent hlam).mp hv)

end ResolventCharacterization

section NormedUnbounded

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A **normalized root vector system** of a partial linear map `A` is a root vector system
consisting of unit vectors. -/
def IsNormalizedRootVectorSystem (A : X →ₗ.[𝕜] X) {ι : Type*} (v : ι → X) : Prop :=
  A.IsRootVectorSystem v ∧ ∀ i, ‖v i‖ = 1

/-- Unfolding of `LinearPMap.IsNormalizedRootVectorSystem`. -/
theorem isNormalizedRootVectorSystem_iff (A : X →ₗ.[𝕜] X) {ι : Type*} (v : ι → X) :
    A.IsNormalizedRootVectorSystem v ↔ A.IsRootVectorSystem v ∧ ∀ i, ‖v i‖ = 1 := by
  rfl

/-- A normalized root vector system of `A` is a root vector system of `A`. -/
theorem IsNormalizedRootVectorSystem.isRootVectorSystem {A : X →ₗ.[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : A.IsNormalizedRootVectorSystem v) : A.IsRootVectorSystem v :=
  hv.1

/-- Every vector in a normalized root vector system of `A` has norm `1`. -/
theorem IsNormalizedRootVectorSystem.norm_eq_one {A : X →ₗ.[𝕜] X} {ι : Type*} {v : ι → X}
    (hv : A.IsNormalizedRootVectorSystem v) (i : ι) : ‖v i‖ = 1 :=
  hv.2 i

/-- For `lam ∈ A.resolventSet`, normalized root vector systems of `A` coincide with normalized
root vector systems of `A.resolvent lam`. -/
theorem isNormalizedRootVectorSystem_iff_resolvent {A : X →ₗ.[𝕜] X} {lam : 𝕜}
    (hlam : lam ∈ A.resolventSet) {ι : Type*} {v : ι → X} :
    A.IsNormalizedRootVectorSystem v ↔ (A.resolvent lam).IsNormalizedRootVectorSystem v := by
  rw [isNormalizedRootVectorSystem_iff, ContinuousLinearMap.isNormalizedRootVectorSystem_iff,
    isRootVectorSystem_iff_resolvent hlam]

end NormedUnbounded

section CompactResolvent

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every root subspace of a partial linear map with compact resolvent is finite-dimensional. -/
theorem finiteDimensional_rootSubspace_of_hasCompactResolvent {A : X →ₗ.[𝕜] X}
    (hA : A.HasCompactResolvent) (μ : 𝕜) :
    FiniteDimensional 𝕜 (A.rootSubspace μ) := by
  rw [hasCompactResolvent_def] at hA
  obtain ⟨lam, hlam, hcomp⟩ := hA
  by_cases hμ : μ = lam
  · rw [hμ, rootSubspace_eq_bot_of_mem_resolventSet hlam]
    infer_instance
  · rw [rootSubspace_eq_resolventRootSubspace hlam μ, resolventRootSubspace_def]
    exact ContinuousLinearMap.finiteDimensional_rootSubspace_of_isCompactOperator hcomp
      (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hμ)))

/-- For an operator with compact resolvent, geometric multiplicity is at most algebraic
multiplicity at every scalar `μ`. -/
theorem geomMultiplicity_le_algMultiplicity_of_hasCompactResolvent {A : X →ₗ.[𝕜] X}
    (hA : A.HasCompactResolvent) (μ : 𝕜) :
    A.geomMultiplicity μ ≤ A.algMultiplicity μ := by
  have := finiteDimensional_rootSubspace_of_hasCompactResolvent hA μ
  exact geomMultiplicity_le_algMultiplicity A μ

end CompactResolvent

end LinearPMap

/-! ### Section 3: Concrete non-vacuity witnesses -/

namespace ContinuousLinearMap

section JordanWitness

/-- The `2 × 2` Jordan block `jordanOpFin2 μ` has root subspace `⊤` at `μ`. -/
theorem rootSubspace_jordanOpFin2 (μ : ℝ) : (jordanOpFin2 μ).rootSubspace μ = ⊤ := by
  rw [rootSubspace_eq_generalizedEigenspace_of_hasAscent (hasAscent_jordanOpFin2 μ),
    generalizedEigenspace_def]
  ext x
  simp only [mem_iteratedKernel_iff, shiftedCLM_jordanOpFin2_sq, zero_apply, Submodule.mem_top]

/-- The `2 × 2` Jordan block `jordanOpFin2 μ` has geometric multiplicity `1` at `μ`. -/
theorem geomMultiplicity_jordanOpFin2 (μ : ℝ) : (jordanOpFin2 μ).geomMultiplicity μ = 1 := by
  rw [geomMultiplicity_eq_finrank_generalizedEigenspace_one, generalizedEigenspace_def]
  have h01 : (jordanOpFin2 μ).iteratedKernel μ 0 < (jordanOpFin2 μ).iteratedKernel μ 1 :=
    (hasAscent_jordanOpFin2 μ).2 0 (by omega)
  have h12 : (jordanOpFin2 μ).iteratedKernel μ 1 < (jordanOpFin2 μ).iteratedKernel μ 2 :=
    (hasAscent_jordanOpFin2 μ).2 1 (by omega)
  have hdim0 : Module.finrank ℝ ((jordanOpFin2 μ).iteratedKernel μ 0) = 0 := by
    rw [iteratedKernel_zero, finrank_bot]
  have hker2 : (jordanOpFin2 μ).iteratedKernel μ 2 = ⊤ := by
    ext x; simp [mem_iteratedKernel_iff, shiftedCLM_jordanOpFin2_sq]
  have hdim2 : Module.finrank ℝ ((jordanOpFin2 μ).iteratedKernel μ 2) = 2 := by
    rw [hker2, finrank_top, finrank_euclideanSpace_fin]
  have hlt1 : 0 < Module.finrank ℝ ((jordanOpFin2 μ).iteratedKernel μ 1) :=
    lt_of_eq_of_lt hdim0.symm (Submodule.finrank_lt_finrank_of_lt h01)
  have hlt2 : Module.finrank ℝ ((jordanOpFin2 μ).iteratedKernel μ 1) < 2 :=
    lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt h12) hdim2
  omega

/-- The `2 × 2` Jordan block `jordanOpFin2 μ` has algebraic multiplicity `2` at `μ`. -/
theorem algMultiplicity_jordanOpFin2 (μ : ℝ) : (jordanOpFin2 μ).algMultiplicity μ = 2 := by
  rw [algMultiplicity_def, rootSubspace_jordanOpFin2, finrank_top, finrank_euclideanSpace_fin]

/-- For `μ ≠ 0`, the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)` is a normalized
root vector system of `jordanOpFin2 μ`. -/
theorem isNormalizedRootVectorSystem_jordanOpFin2 {μ : ℝ} (hμ : μ ≠ 0) :
    (jordanOpFin2 μ).IsNormalizedRootVectorSystem
      (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)) := by
  have hbasis_eq : (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i j
    simp [EuclideanSpace.basisFun_apply]
  refine ⟨⟨fun _ => μ, fun i => ⟨hμ, by rw [rootSubspace_jordanOpFin2]; trivial⟩, ?_⟩, ?_⟩
  · intro ν _
    by_cases hν : ν = μ
    · subst hν
      let e : {i : Fin 2 // (fun _ : Fin 2 => ν) i = ν} ≃ Fin 2 :=
        Equiv.subtypeUnivEquiv fun _ => rfl
      have hli_base : LinearIndependent ℝ (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)) := by
        rw [hbasis_eq]
        exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
      have hli : LinearIndependent ℝ
          (fun j : {i : Fin 2 // (fun _ : Fin 2 => ν) i = ν} =>
            EuclideanSpace.single j.1 (1 : ℝ)) :=
        hli_base.comp e e.injective
      have hspan : Submodule.span ℝ
          (Set.range (fun j : {i : Fin 2 // (fun _ : Fin 2 => ν) i = ν} =>
            EuclideanSpace.single j.1 (1 : ℝ))) = (jordanOpFin2 ν).rootSubspace ν := by
        rw [rootSubspace_jordanOpFin2]
        have hrange : Set.range (fun j : {i : Fin 2 // (fun _ : Fin 2 => ν) i = ν} =>
            EuclideanSpace.single j.1 (1 : ℝ)) =
            Set.range (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)) := by
          ext x; simp
        rw [hrange, hbasis_eq]
        exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq
      exact ⟨hli, hspan⟩
    · have hempty : IsEmpty {i : Fin 2 // (fun _ : Fin 2 => μ) i = ν} :=
        ⟨fun j => hν j.2.symm⟩
      have hdisj : Disjoint ((jordanOpFin2 μ).rootSubspace μ) ((jordanOpFin2 μ).rootSubspace ν) :=
        (iSupIndep_rootSubspace (jordanOpFin2 μ)).pairwiseDisjoint (Ne.symm hν)
      rw [rootSubspace_jordanOpFin2, top_disjoint] at hdisj
      rw [hdisj]
      refine ⟨linearIndependent_empty_type, ?_⟩
      rw [Set.range_eq_empty, Submodule.span_empty]
  · intro i
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 i

end JordanWitness

end ContinuousLinearMap

namespace LinearPMap

section DiagWitness

private noncomputable def diagCLMFin2 (a b : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (a • PiLp.proj (p := 2) (fun _ : Fin 2 => ℂ) 0).smulRight (EuclideanSpace.single 0 1) +
    (b • PiLp.proj (p := 2) (fun _ : Fin 2 => ℂ) 1).smulRight (EuclideanSpace.single 1 1)

private lemma diagCLMFin2_apply (a b : ℂ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagCLMFin2 a b x i = if i = 0 then a * x 0 else b * x 1 := by
  fin_cases i <;> simp [diagCLMFin2, EuclideanSpace.single]

/-- Diagonal operator `(x₀, x₁) ↦ (a x₀, b x₁)` on `EuclideanSpace ℂ (Fin 2)` as a partial linear
map with full domain `⊤`. -/
noncomputable def diagOpFin2 (a b : ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((diagCLMFin2 a b : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))).toPMap ⊤

/-- The domain of `diagOpFin2 a b` is `⊤`. -/
@[simp]
theorem diagOpFin2_domain (a b : ℂ) : (diagOpFin2 a b).domain = ⊤ := by
  rfl

/-- Coordinate action of `diagOpFin2 a b`. -/
@[simp]
theorem diagOpFin2_apply (a b : ℂ) (x : (diagOpFin2 a b).domain) (i : Fin 2) :
    diagOpFin2 a b x i = if i = 0 then a * x.1 0 else b * x.1 1 :=
  diagCLMFin2_apply a b x.1 i

/-- Every scalar `lam ∉ {a, b}` lies in the resolvent set of `diagOpFin2 a b`. -/
theorem mem_resolventSet_diagOpFin2 {a b lam : ℂ} (ha : lam ≠ a) (hb : lam ≠ b) :
    lam ∈ (diagOpFin2 a b).resolventSet := by
  have h1 : lam - a ≠ 0 := sub_ne_zero.mpr ha
  have h2 : lam - b ≠ 0 := sub_ne_zero.mpr hb
  have hne : (1 : Fin 2) ≠ 0 := by decide
  refine IsResolventAt.mem_resolventSet (R := diagCLMFin2 (lam - a)⁻¹ (lam - b)⁻¹) ?_
  refine ⟨fun _ => trivial, fun y => ?_, fun x => ?_⟩
  · ext i
    fin_cases i
    · change lam * diagCLMFin2 (lam - a)⁻¹ (lam - b)⁻¹ y 0 -
          diagOpFin2 a b ⟨diagCLMFin2 (lam - a)⁻¹ (lam - b)⁻¹ y, trivial⟩ 0 = y 0
      simp only [diagOpFin2_apply, diagCLMFin2_apply, ↓reduceIte]
      field_simp [h1]
    · change lam * diagCLMFin2 (lam - a)⁻¹ (lam - b)⁻¹ y 1 -
          diagOpFin2 a b ⟨diagCLMFin2 (lam - a)⁻¹ (lam - b)⁻¹ y, trivial⟩ 1 = y 1
      simp only [diagOpFin2_apply, diagCLMFin2_apply, hne, ↓reduceIte]
      field_simp [h2]
  · ext i
    fin_cases i
    · change diagCLMFin2 (lam - a)⁻¹ (lam - b)⁻¹ (lam • x.1 - diagOpFin2 a b x) 0 = x.1 0
      simp only [diagCLMFin2_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        diagOpFin2_apply, ↓reduceIte]
      field_simp [h1]
    · change diagCLMFin2 (lam - a)⁻¹ (lam - b)⁻¹ (lam • x.1 - diagOpFin2 a b x) 1 = x.1 1
      simp only [diagCLMFin2_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        diagOpFin2_apply, hne, ↓reduceIte]
      field_simp [h2]

/-- `diagOpFin2 a b` has compact resolvent for all `a b : ℂ`. -/
theorem hasCompactResolvent_diagOpFin2 (a b : ℂ) :
    (diagOpFin2 a b).HasCompactResolvent := by
  obtain ⟨lam, hlam_not⟩ := Infinite.exists_notMem_finset ({a, b} : Finset ℂ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlam_not
  have hmem : lam ∈ (diagOpFin2 a b).resolventSet :=
    mem_resolventSet_diagOpFin2 hlam_not.1 hlam_not.2
  exact HasCompactResolvent.of_isCompactOperator_resolvent hmem
    ((isCompactOperator_id (E := EuclideanSpace ℂ (Fin 2))).clm_comp _)

private lemma diagOpFin2_rootSubspace_eq_eigenspace (a b μ : ℂ) :
    (diagOpFin2 a b).rootSubspace μ = (diagOpFin2 a b).eigenspace μ := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  refine le_antisymm ?_ (eigenspace_le_rootSubspace _ μ)
  rw [rootSubspace_def]
  refine iSup_le fun k => ?_
  induction k with
  | zero => rw [generalizedEigenspace_one_eq_eigenspace]
  | succ m ih =>
    intro x hx
    rw [mem_generalizedEigenspace_succ_iff] at hx
    obtain ⟨hx_dom, hAx⟩ := hx
    have h1 := ih hAx
    rw [mem_eigenspace_iff] at h1 ⊢
    obtain ⟨_, h2⟩ := h1
    refine ⟨hx_dom, ?_⟩
    ext i
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v i) h2
    fin_cases i
    · change diagOpFin2 a b ⟨x, hx_dom⟩ 0 = μ * x 0
      change diagOpFin2 a b ⟨diagOpFin2 a b ⟨x, hx_dom⟩ - μ • x, _⟩ 0 =
          μ * (diagOpFin2 a b ⟨x, hx_dom⟩ 0 - μ * x 0) at hcoord
      simp only [diagOpFin2_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ↓reduceIte] at hcoord ⊢
      have hsq : (a - μ) * ((a - μ) * x 0) = 0 := by linear_combination hcoord
      rcases mul_eq_zero.mp hsq with h | h
      · linear_combination h * x 0
      · linear_combination h
    · change diagOpFin2 a b ⟨x, hx_dom⟩ 1 = μ * x 1
      change diagOpFin2 a b ⟨diagOpFin2 a b ⟨x, hx_dom⟩ - μ • x, _⟩ 1 =
          μ * (diagOpFin2 a b ⟨x, hx_dom⟩ 1 - μ * x 1) at hcoord
      simp only [diagOpFin2_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        hne, ↓reduceIte] at hcoord ⊢
      have hsq : (b - μ) * ((b - μ) * x 1) = 0 := by linear_combination hcoord
      rcases mul_eq_zero.mp hsq with h | h
      · linear_combination h * x 1
      · linear_combination h

/-- When `a ≠ b`, the eigenspace of `diagOpFin2 a b` at `a` is the span of the first standard
basis vector. -/
theorem eigenspace_diagOpFin2_left {a b : ℂ} (hab : a ≠ b) :
    (diagOpFin2 a b).eigenspace a =
      Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  ext x
  rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, hAx⟩
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hAx
    simp only [diagOpFin2_apply, hne, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at h1
    have hx1 : x 1 = 0 := by
      have : (b - a) * x 1 = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [EuclideanSpace.single, hx1]
  · rintro ⟨c, rfl⟩
    refine ⟨trivial, ?_⟩
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]

/-- When `a ≠ b`, the geometric multiplicity of `a` for `diagOpFin2 a b` is `1`. -/
theorem geomMultiplicity_diagOpFin2_left {a b : ℂ} (hab : a ≠ b) :
    (diagOpFin2 a b).geomMultiplicity a = 1 := by
  rw [geomMultiplicity_def, eigenspace_diagOpFin2_left hab]
  exact finrank_span_singleton (by
    intro h
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
    simp [EuclideanSpace.single] at this)

/-- When `a ≠ b`, the algebraic multiplicity of `a` for `diagOpFin2 a b` is `1`. -/
theorem algMultiplicity_diagOpFin2_left {a b : ℂ} (hab : a ≠ b) :
    (diagOpFin2 a b).algMultiplicity a = 1 := by
  rw [algMultiplicity_def, diagOpFin2_rootSubspace_eq_eigenspace, ← geomMultiplicity_def,
    geomMultiplicity_diagOpFin2_left hab]

/-- The standard orthonormal basis of `EuclideanSpace ℂ (Fin 2)` is a normalized root vector
system of `diagOpFin2 a b`. -/
theorem isNormalizedRootVectorSystem_diagOpFin2 (a b : ℂ) :
    (diagOpFin2 a b).IsNormalizedRootVectorSystem
      (fun i : Fin 2 => EuclideanSpace.single i (1 : ℂ)) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  let ev : Fin 2 → ℂ := fun i => if i = 0 then a else b
  have hbasis_eq : (fun i : Fin 2 => EuclideanSpace.single i (1 : ℂ)) =
      ⇑(EuclideanSpace.basisFun (Fin 2) ℂ).toBasis := by
    ext i j
    simp [EuclideanSpace.basisFun_apply]
  have hli_all : LinearIndependent ℂ (fun i : Fin 2 => EuclideanSpace.single i (1 : ℂ)) := by
    rw [hbasis_eq]
    exact (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.linearIndependent
  refine ⟨⟨ev, ?_, ?_⟩, fun i => (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 i⟩
  · intro i
    rw [diagOpFin2_rootSubspace_eq_eigenspace, mem_eigenspace_iff]
    refine ⟨trivial, ?_⟩
    ext j
    fin_cases i <;> fin_cases j <;> simp [ev, EuclideanSpace.single]
  · intro μ
    refine ⟨hli_all.comp (fun j : {i : Fin 2 // ev i = μ} => j.1) Subtype.val_injective, ?_⟩
    rw [diagOpFin2_rootSubspace_eq_eigenspace]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      change EuclideanSpace.single i (1 : ℂ) ∈ (diagOpFin2 a b).eigenspace μ
      rw [mem_eigenspace_iff]
      refine ⟨trivial, ?_⟩
      ext j
      fin_cases i <;> fin_cases j <;> simp [ev, EuclideanSpace.single] at hi ⊢ <;> simp [hi]
    · intro x hx
      rw [mem_eigenspace_iff] at hx
      obtain ⟨_, hAx⟩ := hx
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) hAx
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) hAx
      simp only [diagOpFin2_apply, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, hne] at h0 h1
      have hx_decomp : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
          x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
        ext j; fin_cases j <;> simp [EuclideanSpace.single]
      rw [hx_decomp]
      refine Submodule.add_mem _ ?_ ?_
      · by_cases ha : a = μ
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp [ev, ha]⟩, rfl⟩)
        · have hx0 : x 0 = 0 := by
            have : (a - μ) * x 0 = 0 := by linear_combination h0
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha)
          rw [hx0, zero_smul]; exact Submodule.zero_mem _
      · by_cases hb : b = μ
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by simp [ev, hb]⟩, rfl⟩)
        · have hx1 : x 1 = 0 := by
            have : (b - μ) * x 1 = 0 := by linear_combination h1
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hb)
          rw [hx1, zero_smul]; exact Submodule.zero_mem _

end DiagWitness

end LinearPMap
