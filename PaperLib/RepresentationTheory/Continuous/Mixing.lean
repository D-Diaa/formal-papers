/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous

import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Mixing Properties of Continuous Representations

This module develops mixing properties for continuous representations (`ContRepresentation`) under
standard Lean axioms: vanishing matrix coefficients at infinity (`IsC0Along`, `IsC0`), strong
mixing on inner product spaces (`IsStronglyMixingAlong`, `IsStronglyMixing`), weak mixing as the
absence of nonzero finite-dimensional invariant subspaces (`IsWeaklyMixing`), and orbit-based
characterizations for Koopman `ℓ²` permutation (`lpPerm`) and quasi-regular (`quasiRegular`)
representations, together with positive, sharpness, and negative witnesses.

## Main definitions

* `ContRepresentation.IsC0Along`, `ContRepresentation.IsC0`: representations whose weak matrix
  coefficients `g ↦ φ (π g ξ)` vanish along a filter `l` or along `Filter.cofinite`.
* `ContRepresentation.IsStronglyMixingAlong`, `ContRepresentation.IsStronglyMixing`: vanishing of
  inner-product matrix coefficients `g ↦ ⟪π g ξ, η⟫_𝕜` along `l` or `Filter.cofinite`.
* `ContRepresentation.IsWeaklyMixing`: absence of nonzero finite-dimensional invariant subspaces.
* `ContRepresentation.quasiRegular`: the unitary quasi-regular representation of `G` on
  `ℓ²(G ⧸ H, 𝕜)`.

## Main results

* `ContRepresentation.IsC0Along.mono`, `ContRepresentation.IsC0Along.restrict`,
  `ContRepresentation.IsC0.restrict_of_injective`, `ContRepresentation.Equiv.isC0Along_iff`,
  `ContRepresentation.IsC0Along.congr`, `ContRepresentation.IsC0Along.restrictScalars_iff`,
  `ContRepresentation.IsC0.restrictScalars_iff`: functoriality, equivalence invariance, and
  real-scalar restriction for `c₀`-representations.
* `ContRepresentation.IsC0Along.isStronglyMixingAlong`,
  `ContRepresentation.isStronglyMixingAlong_iff_isC0Along`,
  `ContRepresentation.isStronglyMixing_iff_isC0`: relation between `c₀` and strong mixing,
  yielding equivalence on complete Hilbert spaces.
* `ContRepresentation.IsWeaklyMixing.invariants_eq_bot`,
  `ContRepresentation.IsStronglyMixing.isWeaklyMixing`: trivial fixed vectors for weakly mixing
  representations, and strong mixing implies weak mixing for unitary representations of infinite
  monoids.
* `ContRepresentation.invariants_lpPerm_eq_bot_iff_forall_infinite_orbit`,
  `ContRepresentation.isWeaklyMixing_lpPerm_iff_forall_infinite_orbit`,
  `ContRepresentation.isWeaklyMixing_lpPerm_iff_invariants_prod_eq_bot`,
  `ContRepresentation.isWeaklyMixing_quasiRegular_iff`,
  `ContRepresentation.isWeaklyMixing_quasiRegular_iff_index_eq_zero`: orbit and index
  characterizations for Koopman permutation and quasi-regular representations.
* `ContRepresentation.isStronglyMixing_lpPerm_regular`,
  `ContRepresentation.isStronglyMixing_lpPerm_int`, `ContRepresentation.isC0_lpPerm_int`,
  `ContRepresentation.isWeaklyMixing_lpPerm_int`,
  `ContRepresentation.not_isWeaklyMixing_trivial`,
  `ContRepresentation.isStronglyMixing_trivial_zmodTwo`,
  `ContRepresentation.not_isWeaklyMixing_trivial_zmodTwo`,
  `ContRepresentation.not_isWeaklyMixing_trivial_int`: positive, sharpness, and negative mixing
  witnesses.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press,
  2008, Chapter 2 and Appendix A, `doi:10.1017/cbo9780511542749`.
* R. J. Zimmer, *Ergodic Theory and Semisimple Groups*, Birkhäuser, 1984, Chapter 2,
  `doi:10.1007/978-1-4684-9488-4`.

## Tags

continuous representation, c0 representation, strong mixing, weak mixing, quasi-regular
representation
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

/-! ### `c₀`-representations along a filter and at infinity -/

section C0General

variable {𝕜 G E F : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Monoid G]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]

/-- A continuous representation `π : ContRepresentation 𝕜 G E` is *`c₀` along a filter `l`* on `G`
if `g ↦ φ (π g ξ)` converges to `0` along `l` for every `ξ : E` and `φ : StrongDual 𝕜 E`. -/
def IsC0Along (π : ContRepresentation 𝕜 G E) (l : Filter G) : Prop :=
  ∀ (ξ : E) (φ : StrongDual 𝕜 E), Tendsto (fun g ↦ φ (π g ξ)) l (𝓝 0)

/-- Definitional unfolding of `ContRepresentation.IsC0Along`. -/
theorem isC0Along_def (π : ContRepresentation 𝕜 G E) (l : Filter G) :
    π.IsC0Along l =
      (∀ (ξ : E) (φ : StrongDual 𝕜 E), Tendsto (fun g ↦ φ (π g ξ)) l (𝓝 0)) := by
  rw [IsC0Along]

/-- Logical characterization of `ContRepresentation.IsC0Along`. -/
@[simp, grind =]
theorem isC0Along_iff (π : ContRepresentation 𝕜 G E) (l : Filter G) :
    π.IsC0Along l ↔
      ∀ (ξ : E) (φ : StrongDual 𝕜 E), Tendsto (fun g ↦ φ (π g ξ)) l (𝓝 0) :=
  Iff.rfl

/-- A continuous representation `π : ContRepresentation 𝕜 G E` is a *`c₀`-representation* if
`g ↦ φ (π g ξ)` vanishes along `Filter.cofinite` for all `ξ : E` and `φ : StrongDual 𝕜 E`. -/
def IsC0 (π : ContRepresentation 𝕜 G E) : Prop :=
  π.IsC0Along cofinite

/-- Definitional unfolding of `ContRepresentation.IsC0`. -/
theorem isC0_def (π : ContRepresentation 𝕜 G E) :
    π.IsC0 = π.IsC0Along cofinite := by
  rw [IsC0]

/-- Logical characterization of `ContRepresentation.IsC0`. -/
@[simp, grind =]
theorem isC0_iff (π : ContRepresentation 𝕜 G E) :
    π.IsC0 ↔
      ∀ (ξ : E) (φ : StrongDual 𝕜 E), Tendsto (fun g ↦ φ (π g ξ)) cofinite (𝓝 0) :=
  Iff.rfl

/-- Monotonicity of `IsC0Along` with respect to filter ordering. -/
theorem IsC0Along.mono {π : ContRepresentation 𝕜 G E} {l₁ l₂ : Filter G}
    (hπ : π.IsC0Along l₂) (hl : l₁ ≤ l₂) : π.IsC0Along l₁ :=
  fun ξ φ ↦ (hπ ξ φ).mono_left hl

/-- Pulling back a `c₀` representation along a monoid homomorphism tending from `l'` to `l`
preserves the `c₀` property along `l'`. -/
theorem IsC0Along.restrict {G' : Type*} [Monoid G'] {π : ContRepresentation 𝕜 G E}
    {l' : Filter G'} {l : Filter G} (hπ : π.IsC0Along l) {φ : G' →* G}
    (hφ : Tendsto φ l' l) : (π.restrict φ).IsC0Along l' :=
  fun ξ ψ ↦ (hπ ξ ψ).comp hφ

/-- Restricting a `c₀`-representation along an injective monoid homomorphism preserves `IsC0`. -/
theorem IsC0.restrict_of_injective {G' : Type*} [Monoid G'] {π : ContRepresentation 𝕜 G E}
    (hπ : π.IsC0) {φ : G' →* G} (hφ : Function.Injective φ) : (π.restrict φ).IsC0 :=
  IsC0Along.restrict hπ hφ.tendsto_cofinite

/-- Transporting `IsC0Along` forward along a continuous linear representation equivalence. -/
theorem Equiv.isC0Along_mp {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
    (e : π.Equiv ρ) {l : Filter G} (hπ : π.IsC0Along l) : ρ.IsC0Along l := by
  intro ξ ψ
  have heq : (fun g ↦ ψ (ρ g ξ)) =
      fun g ↦ (ψ.comp e.toContinuousLinearMap) (π g (e.symm ξ)) := by
    ext g
    have hi := e.toContIntertwiningMap.isIntertwining g (e.symm ξ)
    rw [Equiv.coe_toContIntertwiningMap] at hi
    rw [ContinuousLinearMap.comp_apply, Equiv.coe_toContinuousLinearMap, hi, e.apply_symm_apply]
  rw [heq]
  exact hπ (e.symm ξ) (ψ.comp e.toContinuousLinearMap)

/-- The `c₀` property along a filter is invariant under continuous linear representation
equivalences. -/
theorem Equiv.isC0Along_iff {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
    (e : π.Equiv ρ) (l : Filter G) : π.IsC0Along l ↔ ρ.IsC0Along l :=
  ⟨e.isC0Along_mp, e.symm.isC0Along_mp⟩

/-- The `c₀` property is invariant under continuous linear representation equivalences. -/
theorem Equiv.isC0_iff {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
    (e : π.Equiv ρ) : π.IsC0 ↔ ρ.IsC0 :=
  e.isC0Along_iff cofinite

/-- Every representation of a finite monoid is vacuously `c₀`. -/
theorem isC0_of_finite [Finite G] (π : ContRepresentation 𝕜 G E) : π.IsC0 := by
  rw [isC0_iff, Filter.cofinite_eq_bot]
  intro ξ φ
  exact tendsto_bot

end C0General

section C0CongrAndScalars

/-- Transporting `IsC0Along` along a continuous linear equivalence `e : E ≃L[𝕜] F`. -/
theorem IsC0Along.congr {𝕜 G E F : Type*} [NormedField 𝕜] [Monoid G]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {π : ContRepresentation 𝕜 G E} {l : Filter G} (hπ : π.IsC0Along l) (e : E ≃L[𝕜] F) :
    (ContinuousLinearEquiv.congr e π).IsC0Along l :=
  (π.congrEquiv e).isC0Along_iff l |>.mp hπ

/-- Transporting `IsC0` along a continuous linear equivalence `e : E ≃L[𝕜] F`. -/
theorem IsC0.congr {𝕜 G E F : Type*} [NormedField 𝕜] [Monoid G]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {π : ContRepresentation 𝕜 G E} (hπ : π.IsC0) (e : E ≃L[𝕜] F) :
    (ContinuousLinearEquiv.congr e π).IsC0 :=
  IsC0Along.congr hπ e

/-- Over an `RCLike` field `𝕜`, the `c₀` property along `l` holds against all `𝕜`-linear strong
duals if and only if it holds against all real-linear strong duals `StrongDual ℝ E`. -/
theorem IsC0Along.restrictScalars_iff {𝕜 G E : Type*} [RCLike 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (π : ContRepresentation 𝕜 G E) (l : Filter G) :
    π.IsC0Along l ↔ ∀ (ξ : E) (φ : StrongDual ℝ E), Tendsto (fun g ↦ φ (π g ξ)) l (𝓝 0) := by
  constructor
  · intro h ξ φ
    have hlim : Tendsto (fun g ↦ RCLike.reCLM (K := 𝕜) (φ.extendRCLike (𝕜 := 𝕜) (π g ξ))) l
        (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        (RCLike.reCLM (K := 𝕜)).continuous.tendsto 0 |>.comp (h ξ (φ.extendRCLike (𝕜 := 𝕜)))
    refine hlim.congr fun g ↦ ?_
    rw [RCLike.reCLM_apply, StrongDual.re_extendRCLike_apply]
  · intro h ξ ψ
    let ψr : StrongDual ℝ E := (RCLike.reCLM (K := 𝕜)).comp (ψ.restrictScalars ℝ)
    have hψ : ψr.extendRCLike (𝕜 := 𝕜) = ψ := StrongDual.extendRCLikeₗ.right_inv ψ
    have heq : (fun g ↦ ψ (π g ξ)) = fun g ↦
        ((ψr (π g ξ) : 𝕜) - (RCLike.I : 𝕜) * (ψr (π g ((RCLike.I : 𝕜) • ξ)) : 𝕜)) := by
      ext g
      calc
        ψ (π g ξ) = ψr.extendRCLike (𝕜 := 𝕜) (π g ξ) := by rw [hψ]
        _ = (ψr (π g ξ) : 𝕜) - (RCLike.I : 𝕜) * (ψr ((RCLike.I : 𝕜) • π g ξ) : 𝕜) :=
          StrongDual.extendRCLike_apply ψr (π g ξ)
        _ = (ψr (π g ξ) : 𝕜) - (RCLike.I : 𝕜) * (ψr (π g ((RCLike.I : 𝕜) • ξ)) : 𝕜) := by
          rw [map_smul (π g)]
    rw [heq]
    have h1 : Tendsto (fun g ↦ (ψr (π g ξ) : 𝕜)) l (𝓝 0) := by
      simpa only [Function.comp_def, RCLike.ofReal_zero] using
        (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0 |>.comp (h ξ ψr)
    have h2 : Tendsto (fun g ↦ (RCLike.I : 𝕜) * (ψr (π g ((RCLike.I : 𝕜) • ξ)) : 𝕜)) l (𝓝 0) := by
      have h2' : Tendsto (fun g ↦ (ψr (π g ((RCLike.I : 𝕜) • ξ)) : 𝕜)) l (𝓝 0) := by
        simpa only [Function.comp_def, RCLike.ofReal_zero] using
          (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0 |>.comp (h ((RCLike.I : 𝕜) • ξ) ψr)
      simpa only [mul_zero] using tendsto_const_nhds.mul h2'
    simpa only [sub_zero] using h1.sub h2

/-- Over an `RCLike` field `𝕜`, the `c₀` property holds against `StrongDual 𝕜 E` if and only if
it holds against real continuous linear functionals `StrongDual ℝ E`. -/
theorem IsC0.restrictScalars_iff {𝕜 G E : Type*} [RCLike 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (π : ContRepresentation 𝕜 G E) :
    π.IsC0 ↔
      ∀ (ξ : E) (φ : StrongDual ℝ E), Tendsto (fun g ↦ φ (π g ξ)) cofinite (𝓝 0) :=
  IsC0Along.restrictScalars_iff π cofinite

end C0CongrAndScalars

/-! ### Strongly mixing representations -/

section StronglyMixing

variable {𝕜 G H : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A continuous representation `π : ContRepresentation 𝕜 G H` on an inner product space is
*strongly mixing along a filter `l`* on `G` if every matrix coefficient `g ↦ ⟪π g ξ, η⟫_𝕜`
converges to `0` along `l`. -/
def IsStronglyMixingAlong (π : ContRepresentation 𝕜 G H) (l : Filter G) : Prop :=
  ∀ ξ η : H, Tendsto (fun g ↦ ⟪π g ξ, η⟫_𝕜) l (𝓝 0)

/-- Definitional unfolding of `ContRepresentation.IsStronglyMixingAlong`. -/
theorem isStronglyMixingAlong_def (π : ContRepresentation 𝕜 G H) (l : Filter G) :
    π.IsStronglyMixingAlong l = (∀ ξ η : H, Tendsto (fun g ↦ ⟪π g ξ, η⟫_𝕜) l (𝓝 0)) := by
  rw [IsStronglyMixingAlong]

/-- Logical characterization of `ContRepresentation.IsStronglyMixingAlong`. -/
@[simp, grind =]
theorem isStronglyMixingAlong_iff (π : ContRepresentation 𝕜 G H) (l : Filter G) :
    π.IsStronglyMixingAlong l ↔ ∀ ξ η : H, Tendsto (fun g ↦ ⟪π g ξ, η⟫_𝕜) l (𝓝 0) :=
  Iff.rfl

/-- A continuous representation `π : ContRepresentation 𝕜 G H` on an inner product space is
*strongly mixing* if every matrix coefficient `g ↦ ⟪π g ξ, η⟫_𝕜` vanishes along
`Filter.cofinite`. -/
def IsStronglyMixing (π : ContRepresentation 𝕜 G H) : Prop :=
  π.IsStronglyMixingAlong cofinite

/-- Definitional unfolding of `ContRepresentation.IsStronglyMixing`. -/
theorem isStronglyMixing_def (π : ContRepresentation 𝕜 G H) :
    π.IsStronglyMixing = π.IsStronglyMixingAlong cofinite := by
  rw [IsStronglyMixing]

/-- Logical characterization of `ContRepresentation.IsStronglyMixing`. -/
@[simp, grind =]
theorem isStronglyMixing_iff (π : ContRepresentation 𝕜 G H) :
    π.IsStronglyMixing ↔ ∀ ξ η : H, Tendsto (fun g ↦ ⟪π g ξ, η⟫_𝕜) cofinite (𝓝 0) :=
  Iff.rfl

/-- Monotonicity of `IsStronglyMixingAlong` with respect to filter ordering. -/
theorem IsStronglyMixingAlong.mono {π : ContRepresentation 𝕜 G H} {l₁ l₂ : Filter G}
    (hπ : π.IsStronglyMixingAlong l₂) (hl : l₁ ≤ l₂) : π.IsStronglyMixingAlong l₁ :=
  fun ξ η ↦ (hπ ξ η).mono_left hl

/-- Pulling back a strongly mixing representation along a monoid homomorphism tending from `l'`
to `l` preserves strong mixing along `l'`. -/
theorem IsStronglyMixingAlong.restrict {G' : Type*} [Monoid G'] {π : ContRepresentation 𝕜 G H}
    {l' : Filter G'} {l : Filter G} (hπ : π.IsStronglyMixingAlong l) {φ : G' →* G}
    (hφ : Tendsto φ l' l) : (π.restrict φ).IsStronglyMixingAlong l' :=
  fun ξ η ↦ (hπ ξ η).comp hφ

/-- Restricting a strongly mixing representation along an injective monoid homomorphism preserves
`IsStronglyMixing`. -/
theorem IsStronglyMixing.restrict_of_injective {G' : Type*} [Monoid G']
    {π : ContRepresentation 𝕜 G H} (hπ : π.IsStronglyMixing) {φ : G' →* G}
    (hφ : Function.Injective φ) : (π.restrict φ).IsStronglyMixing :=
  IsStronglyMixingAlong.restrict hπ hφ.tendsto_cofinite

/-- Every `c₀`-representation on an inner product space (without assuming completeness) is
strongly mixing along the same filter. -/
theorem IsC0Along.isStronglyMixingAlong {π : ContRepresentation 𝕜 G H} {l : Filter G}
    (hπ : π.IsC0Along l) : π.IsStronglyMixingAlong l := by
  intro ξ η
  have hdual : Tendsto (fun g ↦ InnerProductSpace.toDualMap 𝕜 H η (π g ξ)) l (𝓝 0) :=
    hπ ξ (InnerProductSpace.toDualMap 𝕜 H η)
  have hstar : Tendsto (fun g ↦ star (InnerProductSpace.toDualMap 𝕜 H η (π g ξ))) l (𝓝 0) := by
    simpa only [Function.comp_def, star_zero] using continuous_star.tendsto 0 |>.comp hdual
  refine hstar.congr fun g ↦ ?_
  rw [InnerProductSpace.toDualMap_apply_apply, ← starRingEnd_apply, inner_conj_symm]

/-- Every `c₀`-representation on an inner product space is strongly mixing. -/
theorem IsC0.isStronglyMixing {π : ContRepresentation 𝕜 G H} (hπ : π.IsC0) :
    π.IsStronglyMixing :=
  IsC0Along.isStronglyMixingAlong hπ

/-- On a complete Hilbert space `H`, `IsStronglyMixingAlong` is equivalent to `IsC0Along`. -/
theorem isStronglyMixingAlong_iff_isC0Along [CompleteSpace H]
    (π : ContRepresentation 𝕜 G H) (l : Filter G) :
    π.IsStronglyMixingAlong l ↔ π.IsC0Along l := by
  refine ⟨fun h ξ φ ↦ ?_, IsC0Along.isStronglyMixingAlong⟩
  let η : H := (InnerProductSpace.toDual 𝕜 H).symm φ
  have hstar : Tendsto (fun g ↦ star ⟪π g ξ, η⟫_𝕜) l (𝓝 0) := by
    simpa only [Function.comp_def, star_zero] using continuous_star.tendsto 0 |>.comp (h ξ η)
  refine hstar.congr fun g ↦ ?_
  rw [← starRingEnd_apply, inner_conj_symm, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- On a complete Hilbert space `H`, strong mixing is equivalent to the `c₀` property. -/
theorem isStronglyMixing_iff_isC0 [CompleteSpace H] (π : ContRepresentation 𝕜 G H) :
    π.IsStronglyMixing ↔ π.IsC0 :=
  isStronglyMixingAlong_iff_isC0Along π cofinite

/-- Every representation of a finite monoid on an inner product space is vacuously strongly
mixing. -/
theorem isStronglyMixing_of_finite [Finite G] (π : ContRepresentation 𝕜 G H) :
    π.IsStronglyMixing :=
  (isC0_of_finite π).isStronglyMixing

end StronglyMixing

/-! ### Weakly mixing representations -/

section WeaklyMixing

section General

variable {𝕜 G E F : Type*} [Field 𝕜] [Monoid G]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]

/-- A continuous representation `π : ContRepresentation 𝕜 G E` over a field `𝕜` is
*weakly mixing* if it has no nonzero finite-dimensional invariant `𝕜`-subspace. -/
def IsWeaklyMixing (π : ContRepresentation 𝕜 G E) : Prop :=
  ∀ W : Submodule 𝕜 E, (∀ g : G, ∀ v ∈ W, π g v ∈ W) → FiniteDimensional 𝕜 W → W = ⊥

/-- Definitional unfolding of `ContRepresentation.IsWeaklyMixing`. -/
theorem isWeaklyMixing_def (π : ContRepresentation 𝕜 G E) :
    π.IsWeaklyMixing =
      (∀ W : Submodule 𝕜 E, (∀ g : G, ∀ v ∈ W, π g v ∈ W) → FiniteDimensional 𝕜 W → W = ⊥) := by
  rw [IsWeaklyMixing]

/-- Logical characterization of `ContRepresentation.IsWeaklyMixing`. -/
@[simp, grind =]
theorem isWeaklyMixing_iff (π : ContRepresentation 𝕜 G E) :
    π.IsWeaklyMixing ↔
      ∀ W : Submodule 𝕜 E, (∀ g : G, ∀ v ∈ W, π g v ∈ W) → FiniteDimensional 𝕜 W → W = ⊥ :=
  Iff.rfl

/-- Every finite-dimensional invariant subspace of a weakly mixing representation is `⊥`. -/
theorem IsWeaklyMixing.eq_bot {π : ContRepresentation 𝕜 G E} (hπ : π.IsWeaklyMixing)
    {W : Submodule 𝕜 E} (hinv : ∀ g : G, ∀ v ∈ W, π g v ∈ W) (hfin : FiniteDimensional 𝕜 W) :
    W = ⊥ :=
  hπ W hinv hfin

/-- A weakly mixing representation has no nonzero `G`-invariant vectors (`π.invariants = ⊥`). -/
theorem IsWeaklyMixing.invariants_eq_bot {π : ContRepresentation 𝕜 G E}
    (hπ : π.IsWeaklyMixing) : π.invariants = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  let W : Submodule 𝕜 E := Submodule.span 𝕜 {v}
  have hinv : ∀ g : G, ∀ w ∈ W, π g w ∈ W := by
    intro g w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [map_smul, (mem_invariants v).mp hv g]
    exact W.smul_mem c (Submodule.subset_span (Set.mem_singleton v))
  have hfin : FiniteDimensional 𝕜 W := inferInstance
  have hbot : W = ⊥ := hπ.eq_bot hinv hfin
  exact (Submodule.mem_bot 𝕜).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton v))

private theorem Equiv.isWeaklyMixing_mp {π : ContRepresentation 𝕜 G E}
    {ρ : ContRepresentation 𝕜 G F} (e : π.Equiv ρ) (hπ : π.IsWeaklyMixing) :
    ρ.IsWeaklyMixing := by
  intro W hW_inv hW_fin
  let W' : Submodule 𝕜 E := W.comap (e.toContinuousLinearEquiv : E →ₗ[𝕜] F)
  have hW'_inv : ∀ g : G, ∀ v ∈ W', π g v ∈ W' := fun g v hv ↦ by
    change e (π g v) ∈ W
    have hi := e.toContIntertwiningMap.isIntertwining g v
    simp only [Equiv.coe_toContIntertwiningMap] at hi
    rw [hi]
    exact hW_inv g (e v) hv
  have hinj : Function.Injective ((e.toContinuousLinearEquiv : E →ₗ[𝕜] F).restrict
      (p := W') (q := W) fun _ hv ↦ hv) := fun a b hab ↦
    Subtype.ext (e.toContinuousLinearEquiv.injective (congrArg Subtype.val hab))
  have hW'_fin : FiniteDimensional 𝕜 W' :=
    FiniteDimensional.of_injective _ hinj
  have hW'_bot : W' = ⊥ := hπ.eq_bot hW'_inv hW'_fin
  have hmap : W'.map (e.toContinuousLinearEquiv : E →ₗ[𝕜] F) = W :=
    Submodule.map_comap_eq_of_surjective e.toContinuousLinearEquiv.surjective W
  rw [← hmap, hW'_bot, Submodule.map_bot]

/-- Weak mixing is invariant under continuous linear representation equivalences. -/
theorem Equiv.isWeaklyMixing_iff {π : ContRepresentation 𝕜 G E}
    {ρ : ContRepresentation 𝕜 G F} (e : π.Equiv ρ) :
    π.IsWeaklyMixing ↔ ρ.IsWeaklyMixing :=
  ⟨e.isWeaklyMixing_mp, e.symm.isWeaklyMixing_mp⟩

end General

section StronglyImpliesWeakly

/-- Every strongly mixing unitary representation of an infinite monoid is weakly mixing, proved
via compactness of the unit sphere on any nonzero finite-dimensional invariant subspace. -/
theorem IsStronglyMixing.isWeaklyMixing {𝕜 G H : Type*} [RCLike 𝕜] [Monoid G] [Infinite G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {π : ContRepresentation 𝕜 G H}
    (hmix : π.IsStronglyMixing) (hunit : π.IsUnitary) : π.IsWeaklyMixing := by
  intro W hW_inv hW_fin
  by_contra hne
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v₀ : W := ⟨(‖v‖⁻¹ : 𝕜) • v, W.smul_mem _ hvW⟩
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [← Submodule.norm_coe]
    exact norm_smul_inv_norm hv0
  let orb : G → W := fun g ↦ ⟨π g (v₀ : H), hW_inv g v₀.1 v₀.2⟩
  have horb_sphere : ∀ g : G, orb g ∈ Metric.sphere (0 : W) 1 := fun g ↦ by
    rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe]
    exact (hunit.norm_map g (v₀ : H)).trans hv₀_norm
  have hle : Filter.map orb cofinite ≤ 𝓟 (Metric.sphere (0 : W) 1) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall horb_sphere)
  have : (Filter.map orb cofinite).NeBot := Filter.cofinite_neBot.map orb
  have hcomp : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere (0 : W) 1
  obtain ⟨η, hηS, hclus⟩ := hcomp.exists_clusterPt hle
  have hη_norm : ‖(η : H)‖ = 1 := by
    rw [Submodule.norm_coe]
    simpa only [Metric.mem_sphere, dist_zero_right] using hηS
  have hfreq : ∃ᶠ g in cofinite, ‖(orb g : H) - (η : H)‖ < 1 / 2 := by
    have hball : Metric.ball η (1 / 2 : ℝ) ∈ 𝓝 η := Metric.ball_mem_nhds η (by norm_num)
    have hfreq' := hclus.frequently hball
    rw [Filter.frequently_map] at hfreq'
    exact hfreq'.mono fun g hg ↦ by
      rw [← Submodule.coe_sub, Submodule.norm_coe]
      simpa only [Metric.mem_ball, dist_eq_norm] using hg
  have hev : ∀ᶠ g in cofinite, ‖⟪π g (v₀ : H), (η : H)⟫_𝕜‖ < 1 / 2 := by
    simpa only [dist_zero_right] using
      Metric.tendsto_nhds.mp (hmix (v₀ : H) (η : H)) (1 / 2) (by norm_num)
  obtain ⟨g, hg_dist, hg_inner⟩ := (hfreq.and_eventually hev).exists
  have h1 : (1 : ℝ) = ‖⟪(η : H), (η : H)⟫_𝕜‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, hη_norm, one_pow]
  have h2 : ‖⟪(η : H), (η : H)⟫_𝕜‖ < 1 := by
    have hsplit : ⟪(η : H), (η : H)⟫_𝕜 =
        ⟪(η : H) - (orb g : H), (η : H)⟫_𝕜 + ⟪(orb g : H), (η : H)⟫_𝕜 := by
      rw [inner_sub_left, sub_add_cancel]
    rw [hsplit]
    calc
      ‖⟪(η : H) - (orb g : H), (η : H)⟫_𝕜 + ⟪(orb g : H), (η : H)⟫_𝕜‖
        ≤ ‖⟪(η : H) - (orb g : H), (η : H)⟫_𝕜‖ + ‖⟪(orb g : H), (η : H)⟫_𝕜‖ :=
          norm_add_le _ _
      _ ≤ ‖(η : H) - (orb g : H)‖ * ‖(η : H)‖ + ‖⟪(orb g : H), (η : H)⟫_𝕜‖ := by
          gcongr; exact norm_inner_le_norm _ _
      _ = ‖(orb g : H) - (η : H)‖ * 1 + ‖⟪π g (v₀ : H), (η : H)⟫_𝕜‖ := by
          rw [norm_sub_rev, hη_norm]
      _ < (1 / 2) * 1 + 1 / 2 := add_lt_add (by simpa only [mul_one] using hg_dist) hg_inner
      _ = 1 := by norm_num
  linarith

end StronglyImpliesWeakly

end WeaklyMixing

/-! ### Quasi-regular and permutation representations -/

section QuasiRegularAndPermutation

/-- The unitary quasi-regular representation of a group `G` on `ℓ²(G ⧸ H, 𝕜)` associated to a
subgroup `H ≤ G`, defined as the Koopman permutation representation `lpPerm 𝕜 G (G ⧸ H)`. -/
noncomputable def quasiRegular (𝕜 G : Type*) [RCLike 𝕜] [Group G] (H : Subgroup G) :
    ContRepresentation 𝕜 G (lp (fun _ : G ⧸ H ↦ 𝕜) 2) :=
  lpPerm 𝕜 G (G ⧸ H)

/-- Definitional unfolding of `ContRepresentation.quasiRegular`. -/
theorem quasiRegular_def (𝕜 G : Type*) [RCLike 𝕜] [Group G] (H : Subgroup G) :
    quasiRegular 𝕜 G H = lpPerm 𝕜 G (G ⧸ H) := by
  rw [quasiRegular]

/-- Evaluation of `ContRepresentation.quasiRegular` at a group element reduces to `lpPerm`. -/
@[simp]
theorem quasiRegular_apply {𝕜 G : Type*} [RCLike 𝕜] [Group G] {H : Subgroup G} (g : G) :
    quasiRegular 𝕜 G H g = lpPerm 𝕜 G (G ⧸ H) g := by
  rw [quasiRegular]

/-- The quasi-regular representation `quasiRegular 𝕜 G H` is unitary. -/
theorem isUnitary_quasiRegular (𝕜 G : Type*) [RCLike 𝕜] [Group G] (H : Subgroup G) :
    (quasiRegular 𝕜 G H).IsUnitary :=
  isUnitary_lpPerm 𝕜 G (G ⧸ H)

/-- Under `quasiRegular 𝕜 G H`, `g` shifts `lp.single 2 q c` to `lp.single 2 (g • q) c`. -/
theorem quasiRegular_single {𝕜 G : Type*} [RCLike 𝕜] [Group G] {H : Subgroup G}
    [DecidableEq (G ⧸ H)] (g : G) (q : G ⧸ H) (c : 𝕜) :
    quasiRegular 𝕜 G H g (lp.single 2 q c) = lp.single 2 (g • q) c := by
  rw [quasiRegular_apply, lpPerm_single]

private lemma two_toReal_eq_two : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp

private lemma lp_norm_sq_eq_tsum {𝕜 α : Type*} [RCLike 𝕜] (f : lp (fun _ : α ↦ 𝕜) 2) :
    ‖f‖ ^ 2 = ∑' a : α, ‖(f : α → 𝕜) a‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos f
  rw [two_toReal_eq_two] at h
  simpa only [Real.rpow_two] using h

private lemma summable_lp_norm_sq {𝕜 α : Type*} [RCLike 𝕜] (f : lp (fun _ : α ↦ 𝕜) 2) :
    Summable fun a : α ↦ ‖(f : α → 𝕜) a‖ ^ 2 := by
  have h := (lp.memℓp f).summable two_toReal_pos
  rw [two_toReal_eq_two] at h
  simpa only [Real.rpow_two] using h

private lemma lp_coeFn_finset_sum_single {𝕜 α : Type*} [RCLike 𝕜] [DecidableEq α]
    (S : Finset α) (x : α) :
    ((∑ a ∈ S, lp.single (E := fun _ : α ↦ 𝕜) 2 a (1 : 𝕜) :
      lp (fun _ : α ↦ 𝕜) 2) : α → 𝕜) x = if x ∈ S then (1 : 𝕜) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_single]
    by_cases hx : x = a
    · subst hx; simp [ha]
    · simp [hx]

private lemma finite_setOf_le_of_tendsto_cofinite_zero {α : Type*} {f : α → ℝ}
    (hf_nonneg : ∀ a, 0 ≤ f a) (hf_tend : Tendsto f cofinite (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    {a : α | c ≤ f a}.Finite := by
  have hev : ∀ᶠ a in cofinite, f a < c := by
    refine (Metric.tendsto_nhds.mp hf_tend c hc).mono fun a ha ↦ ?_
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg a)] at ha
  rw [Filter.eventually_cofinite] at hev
  exact hev.subset fun a ha ↦ by simpa only [Set.mem_ofPred_eq, not_lt] using ha

/-- The permutation representation `lpPerm 𝕜 G α` has no nonzero invariant vectors if and only if
every `G`-orbit in `α` is infinite. -/
theorem invariants_lpPerm_eq_bot_iff_forall_infinite_orbit (𝕜 G α : Type*) [RCLike 𝕜] [Group G]
    [MulAction G α] :
    (lpPerm 𝕜 G α).invariants = ⊥ ↔ ∀ a : α, (MulAction.orbit G a).Infinite := by
  classical
  constructor
  · -- Step 1: A finite orbit supports a nonzero `G`-invariant indicator vector in `ℓ²`.
    intro hbot a
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let S : Finset α := hfin.toFinset
    let f : lp (fun _ : α ↦ 𝕜) 2 := ∑ x ∈ S, lp.single (E := fun _ : α ↦ 𝕜) 2 x (1 : 𝕜)
    have hf_inv : f ∈ (lpPerm 𝕜 G α).invariants := by
      rw [mem_invariants]
      intro g
      ext x
      rw [lpPerm_apply_apply, lp_coeFn_finset_sum_single, lp_coeFn_finset_sum_single]
      have horb : g⁻¹ • x ∈ S ↔ x ∈ S := by
        simp only [S, Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨g * k, by rw [mul_smul, hk, smul_inv_smul]⟩,
          fun ⟨k, hk⟩ ↦ ⟨g⁻¹ * k, by rw [mul_smul, hk]⟩⟩
      simp only [horb]
    have hf0 : f = 0 := (Submodule.mem_bot 𝕜).mp (hbot ▸ hf_inv)
    have ha0 : (f : α → 𝕜) a = 0 := by rw [hf0]; rfl
    rw [lp_coeFn_finset_sum_single] at ha0
    simp [S, MulAction.mem_orbit_self] at ha0
  · -- Step 2: Under infinite orbits, any invariant `ℓ²` vector must vanish pointwise.
    intro hinf
    rw [Submodule.eq_bot_iff]
    intro f hf
    ext a
    by_contra ha0
    let c : ℝ := ‖(f : α → 𝕜) a‖ ^ 2
    have hc : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr ha0)
    have hconst : ∀ b ∈ MulAction.orbit G a, c ≤ ‖(f : α → 𝕜) b‖ ^ 2 := by
      rintro b ⟨g, rfl⟩
      have hfg : lpPerm 𝕜 G α g f = f := (mem_invariants f).mp hf g
      have hval : (f : α → 𝕜) (g • a) = (f : α → 𝕜) a := by
        calc
          (f : α → 𝕜) (g • a) = (lpPerm 𝕜 G α g f : α → 𝕜) (g • a) := by rw [hfg]
          _ = (f : α → 𝕜) (g⁻¹ • (g • a)) := lpPerm_apply_apply g f (g • a)
          _ = (f : α → 𝕜) a := by rw [inv_smul_smul]
      rw [hval]
    have hfin_set : {b : α | c ≤ ‖(f : α → 𝕜) b‖ ^ 2}.Finite :=
      finite_setOf_le_of_tendsto_cofinite_zero (fun _ ↦ sq_nonneg _)
        (summable_lp_norm_sq f).tendsto_cofinite_zero hc
    exact (hinf a) (hfin_set.subset hconst)

/-- The permutation representation `lpPerm 𝕜 G α` is weakly mixing if and only if every `G`-orbit
in `α` is infinite. -/
theorem isWeaklyMixing_lpPerm_iff_forall_infinite_orbit (𝕜 G α : Type*) [RCLike 𝕜] [Group G]
    [MulAction G α] :
    (lpPerm 𝕜 G α).IsWeaklyMixing ↔ ∀ a : α, (MulAction.orbit G a).Infinite := by
  classical
  refine ⟨fun h a ↦ (invariants_lpPerm_eq_bot_iff_forall_infinite_orbit 𝕜 G α).mp
    h.invariants_eq_bot a, fun hinf W hW_inv hW_fin ↦ ?_⟩
  by_contra hne
  -- Step 1: Choose an orthonormal basis `e` of the nonzero finite-dimensional invariant space `W`.
  let n : ℕ := Module.finrank 𝕜 W
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hn : 0 < n := Module.finrank_pos
  let e : OrthonormalBasis (Fin n) 𝕜 W := stdOrthonormalBasis 𝕜 W
  let δ : α → lp (fun _ : α ↦ 𝕜) 2 := fun a ↦ lp.single (E := fun _ : α ↦ 𝕜) 2 a (1 : 𝕜)
  -- Step 2: Define the `G`-invariant Hilbert-Schmidt density `D a = ‖P_W (δ a)‖²`.
  let D : α → ℝ := fun a ↦ ∑ i : Fin n, ‖((e i : W) : lp (fun _ : α ↦ 𝕜) 2) a‖ ^ 2
  have hD_eq : ∀ a : α, ‖W.starProjection (δ a)‖ ^ 2 = D a := fun a ↦ by
    calc
      ‖W.starProjection (δ a)‖ ^ 2
        = ‖W.orthogonalProjectionOnto (δ a)‖ ^ 2 := by
          rw [Submodule.starProjection_apply, Submodule.norm_coe]
      _ = ∑ i : Fin n, ‖⟪e i, W.orthogonalProjectionOnto (δ a)⟫_𝕜‖ ^ 2 :=
          (e.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (δ a))).symm
      _ = ∑ i : Fin n, ‖⟪((e i : W) : lp (fun _ : α ↦ 𝕜) 2), δ a⟫_𝕜‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      _ = D a := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [δ]
          rw [lp.inner_single_right, RCLike.inner_apply, one_mul, RCLike.norm_conj]
  have hD_inv : ∀ (g : G) (a : α), D (g • a) = D a := fun g a ↦ by
    rw [← hD_eq (g • a), ← hD_eq a]
    have hδ : δ (g • a) = lpPerm 𝕜 G α g (δ a) := (lpPerm_single g a (1 : 𝕜)).symm
    rw [hδ, (isUnitary_lpPerm 𝕜 G α).starProjection_apply_comm hW_inv g (δ a),
      (isUnitary_lpPerm 𝕜 G α).norm_map]
  -- Step 3: Show `∑' a, D a = n > 0`, pick `a₀` with `D a₀ > 0`, and bound its orbit.
  have hsum_i : ∀ i : Fin n,
      HasSum (fun a : α ↦ ‖((e i : W) : lp (fun _ : α ↦ 𝕜) 2) a‖ ^ 2) 1 := fun i ↦ by
    have hnorm : ‖((e i : W) : lp (fun _ : α ↦ 𝕜) 2)‖ ^ 2 = 1 := by
      rw [Submodule.norm_coe, e.orthonormal.norm_eq_one, one_pow]
    rw [lp_norm_sq_eq_tsum] at hnorm
    exact hnorm ▸ (summable_lp_norm_sq ((e i : W) : lp (fun _ : α ↦ 𝕜) 2)).hasSum
  have hsum_D : HasSum D (n : ℝ) := by
    have hsum_sum : HasSum (fun a : α ↦ ∑ i : Fin n, ‖((e i : W) : lp (fun _ : α ↦ 𝕜) 2) a‖ ^ 2)
        (∑ _i : Fin n, (1 : ℝ)) := hasSum_sum fun i _ ↦ hsum_i i
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      hsum_sum
  have hD_pos : ∃ a₀ : α, 0 < D a₀ := by
    by_contra hall
    push Not at hall
    have hD_zero : D = fun _ ↦ 0 := funext fun a ↦ le_antisymm (hall a)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hzero : (n : ℝ) = 0 := hsum_D.unique (hD_zero ▸ hasSum_zero)
    exact (Nat.cast_pos.mpr hn).ne' hzero
  obtain ⟨a₀, ha₀⟩ := hD_pos
  have horb_sub : MulAction.orbit G a₀ ⊆ {a : α | D a₀ ≤ D a} := by
    rintro a ⟨g, rfl⟩
    rw [Set.mem_ofPred_eq, hD_inv g a₀]
  have hfin_super : {a : α | D a₀ ≤ D a}.Finite :=
    finite_setOf_le_of_tendsto_cofinite_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      hsum_D.summable.tendsto_cofinite_zero ha₀
  exact (hinf a₀) (hfin_super.subset horb_sub)

/-- The permutation representation `lpPerm 𝕜 G α` is weakly mixing if and only if the diagonal
action on `α × α` has no nonzero `ℓ²`-invariant vectors. -/
theorem isWeaklyMixing_lpPerm_iff_invariants_prod_eq_bot (𝕜 G α : Type*) [RCLike 𝕜] [Group G]
    [MulAction G α] :
    (lpPerm 𝕜 G α).IsWeaklyMixing ↔ (lpPerm 𝕜 G (α × α)).invariants = ⊥ := by
  rw [isWeaklyMixing_lpPerm_iff_forall_infinite_orbit,
    invariants_lpPerm_eq_bot_iff_forall_infinite_orbit]
  constructor
  · intro hinf p
    have himage : Prod.fst '' MulAction.orbit G p = MulAction.orbit G p.1 := by
      ext x
      simp only [Set.mem_image, MulAction.mem_orbit_iff, Prod.smul_def, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨g, hg⟩, rfl⟩
        exact ⟨g, congrArg Prod.fst hg⟩
      · rintro ⟨g, rfl⟩; exact ⟨g • p.1, g • p.2, ⟨g, by rfl⟩, rfl⟩
    intro hfin
    exact (hinf p.1) (himage ▸ hfin.image Prod.fst)
  · intro hinf a hfin
    have hsub : MulAction.orbit G (a, a) ⊆ MulAction.orbit G a ×ˢ MulAction.orbit G a := by
      rintro ⟨x, y⟩ ⟨g, hg⟩
      have hgx : g • a = x := congrArg Prod.fst hg
      have hgy : g • a = y := congrArg Prod.snd hg
      exact ⟨⟨g, hgx⟩, ⟨g, hgy⟩⟩
    exact (hinf (a, a)) ((hfin.prod hfin).subset hsub)

/-- The quasi-regular representation `quasiRegular 𝕜 G H` is weakly mixing if and only if the
coset space `G ⧸ H` is infinite. -/
theorem isWeaklyMixing_quasiRegular_iff (𝕜 G : Type*) [RCLike 𝕜] [Group G] (H : Subgroup G) :
    (quasiRegular 𝕜 G H).IsWeaklyMixing ↔ Infinite (G ⧸ H) := by
  rw [quasiRegular_def, isWeaklyMixing_lpPerm_iff_forall_infinite_orbit]
  have horb : ∀ q : G ⧸ H, MulAction.orbit G q = Set.univ := fun q ↦ by
    rw [Set.eq_univ_iff_forall]
    intro q'
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q'
    refine ⟨y * x⁻¹, ?_⟩
    change ((y * x⁻¹ * x : G) : G ⧸ H) = (y : G ⧸ H)
    rw [inv_mul_cancel_right]
  constructor
  · intro hinf
    exact Set.infinite_univ_iff.mp (horb ((1 : G) : G ⧸ H) ▸ hinf ((1 : G) : G ⧸ H))
  · intro hinf q
    rw [horb q]
    exact Set.infinite_univ

/-- The quasi-regular representation `quasiRegular 𝕜 G H` is weakly mixing if and only if
`H.index = 0` (equivalently, `H` has infinite index in `G`). -/
theorem isWeaklyMixing_quasiRegular_iff_index_eq_zero (𝕜 G : Type*) [RCLike 𝕜] [Group G]
    (H : Subgroup G) :
    (quasiRegular 𝕜 G H).IsWeaklyMixing ↔ H.index = 0 :=
  (isWeaklyMixing_quasiRegular_iff 𝕜 G H).trans Subgroup.index_eq_zero_iff_infinite.symm

end QuasiRegularAndPermutation

/-! ### Positive, sharpness, and negative mixing witnesses -/

section Witnesses

private lemma lp_norm_sub_lt_of_hasSum {𝕜 α : Type*} [RCLike 𝕜] [DecidableEq α]
    (f : lp (fun _ : α ↦ 𝕜) 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset α, ‖f - ∑ i ∈ s, lp.single (E := fun _ : α ↦ 𝕜) 2 i ((f : α → 𝕜) i)‖ < δ := by
  have hmem := Metric.tendsto_nhds.mp (lp.hasSum_single (E := fun _ : α ↦ 𝕜) (p := 2)
    (by norm_num) f) δ hδ
  obtain ⟨s, hs⟩ := hmem.exists
  exact ⟨s, by simpa only [dist_eq_norm, norm_sub_rev] using hs⟩

/-- The regular permutation representation `lpPerm 𝕜 G G` of any group `G` on `ℓ²(G, 𝕜)` is
strongly mixing. -/
theorem isStronglyMixing_lpPerm_regular (𝕜 G : Type*) [RCLike 𝕜] [Group G] :
    (lpPerm 𝕜 G G).IsStronglyMixing := by
  classical
  rw [isStronglyMixing_iff]
  intro ξ η
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: Approximate `ξ` and `η` by finitely supported truncations `ξ₀` and `η₀`.
  let δ₁ : ℝ := ε / (2 * (‖η‖ + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨s, hs⟩ := lp_norm_sub_lt_of_hasSum ξ hδ₁
  let ξ₀ : lp (fun _ : G ↦ 𝕜) 2 := ∑ i ∈ s, lp.single (E := fun _ : G ↦ 𝕜) 2 i ((ξ : G → 𝕜) i)
  let δ₂ : ℝ := ε / (2 * (‖ξ₀‖ + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨t, ht⟩ := lp_norm_sub_lt_of_hasSum η hδ₂
  let η₀ : lp (fun _ : G ↦ 𝕜) 2 := ∑ j ∈ t, lp.single (E := fun _ : G ↦ 𝕜) 2 j ((η : G → 𝕜) j)
  -- Step 2: Outside the finite product set `F = t * s⁻¹`, `π g ξ₀` and `η₀` are orthogonal.
  let F : Finset G := (t ×ˢ s).image fun p ↦ p.1 * p.2⁻¹
  filter_upwards [F.eventually_cofinite_notMem] with g hgF
  have horth : ⟪lpPerm 𝕜 G G g ξ₀, η₀⟫_𝕜 = 0 := by
    dsimp [ξ₀, η₀]
    rw [map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [lpPerm_single, smul_eq_mul, inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : g * i ≠ j := fun heq ↦ hgF (Finset.mem_image.mpr
      ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, by rw [← heq, mul_inv_cancel_right]⟩)
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right]
  -- Step 3: Estimate the remaining error terms by unitarity and Cauchy–Schwarz.
  have hsplit : ⟪lpPerm 𝕜 G G g ξ, η⟫_𝕜 =
      ⟪lpPerm 𝕜 G G g (ξ - ξ₀), η⟫_𝕜 + ⟪lpPerm 𝕜 G G g ξ₀, η - η₀⟫_𝕜 := by
    have hsub : ⟪lpPerm 𝕜 G G g ξ, η⟫_𝕜 -
        (⟪lpPerm 𝕜 G G g (ξ - ξ₀), η⟫_𝕜 + ⟪lpPerm 𝕜 G G g ξ₀, η - η₀⟫_𝕜) =
        ⟪lpPerm 𝕜 G G g ξ₀, η₀⟫_𝕜 := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [horth] at hsub
    exact sub_eq_zero.mp hsub
  rw [dist_zero_right, hsplit]
  have hb1 : ‖⟪lpPerm 𝕜 G G g (ξ - ξ₀), η⟫_𝕜‖ ≤ ‖ξ - ξ₀‖ * ‖η‖ :=
    (isUnitary_lpPerm 𝕜 G G).norm_inner_map_le g (ξ - ξ₀) η
  have hb2 : ‖⟪lpPerm 𝕜 G G g ξ₀, η - η₀⟫_𝕜‖ ≤ ‖ξ₀‖ * ‖η - η₀‖ :=
    (isUnitary_lpPerm 𝕜 G G).norm_inner_map_le g ξ₀ (η - η₀)
  have ht1 : ‖ξ - ξ₀‖ * ‖η‖ < ε / 2 := by
    calc
      ‖ξ - ξ₀‖ * ‖η‖ ≤ ‖ξ - ξ₀‖ * (‖η‖ + 1) := by gcongr; linarith
      _ < δ₁ * (‖η‖ + 1) := by gcongr
      _ = ε / 2 := by dsimp [δ₁]; field_simp
  have ht2 : ‖ξ₀‖ * ‖η - η₀‖ < ε / 2 := by
    calc
      ‖ξ₀‖ * ‖η - η₀‖ ≤ (‖ξ₀‖ + 1) * ‖η - η₀‖ := by gcongr; linarith
      _ < (‖ξ₀‖ + 1) * δ₂ := by gcongr
      _ = ε / 2 := by dsimp [δ₂]; field_simp
  calc
    ‖⟪lpPerm 𝕜 G G g (ξ - ξ₀), η⟫_𝕜 + ⟪lpPerm 𝕜 G G g ξ₀, η - η₀⟫_𝕜‖
      ≤ ‖⟪lpPerm 𝕜 G G g (ξ - ξ₀), η⟫_𝕜‖ + ‖⟪lpPerm 𝕜 G G g ξ₀, η - η₀⟫_𝕜‖ := norm_add_le _ _
    _ ≤ ‖ξ - ξ₀‖ * ‖η‖ + ‖ξ₀‖ * ‖η - η₀‖ := add_le_add hb1 hb2
    _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
    _ = ε := add_halves ε

/-- Positive witness: the regular representation `lpPerm 𝕜 (Multiplicative ℤ) (Multiplicative ℤ)`
is strongly mixing. -/
theorem isStronglyMixing_lpPerm_int (𝕜 : Type*) [RCLike 𝕜] :
    (lpPerm 𝕜 (Multiplicative ℤ) (Multiplicative ℤ)).IsStronglyMixing :=
  isStronglyMixing_lpPerm_regular 𝕜 (Multiplicative ℤ)

/-- Positive witness: `lpPerm 𝕜 (Multiplicative ℤ) (Multiplicative ℤ)` is a
`c₀`-representation. -/
theorem isC0_lpPerm_int (𝕜 : Type*) [RCLike 𝕜] :
    (lpPerm 𝕜 (Multiplicative ℤ) (Multiplicative ℤ)).IsC0 :=
  (isStronglyMixing_iff_isC0 _).mp (isStronglyMixing_lpPerm_int 𝕜)

/-- Positive witness: `lpPerm 𝕜 (Multiplicative ℤ) (Multiplicative ℤ)` is weakly mixing. -/
theorem isWeaklyMixing_lpPerm_int (𝕜 : Type*) [RCLike 𝕜] :
    (lpPerm 𝕜 (Multiplicative ℤ) (Multiplicative ℤ)).IsWeaklyMixing :=
  (isStronglyMixing_lpPerm_int 𝕜).isWeaklyMixing
    (isUnitary_lpPerm 𝕜 (Multiplicative ℤ) (Multiplicative ℤ))

/-- No trivial representation on a nontrivial finite-dimensional space is weakly mixing. -/
theorem not_isWeaklyMixing_trivial (𝕜 G E : Type*) [Field 𝕜] [Monoid G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E] [Nontrivial E]
    [FiniteDimensional 𝕜 E] :
    ¬ (ContRepresentation.trivial 𝕜 G E).IsWeaklyMixing := fun h ↦
  top_ne_bot (h.eq_bot (W := ⊤) (fun _ _ _ ↦ Submodule.mem_top) inferInstance)

/-- Sharpness witness for `[Infinite G]` in `IsStronglyMixing.isWeaklyMixing`: on the finite group
`Multiplicative (ZMod 2)`, the trivial representation on `ℝ` is vacuously strongly mixing. -/
theorem isStronglyMixing_trivial_zmodTwo :
    (ContRepresentation.trivial ℝ (Multiplicative (ZMod 2)) ℝ).IsStronglyMixing :=
  isStronglyMixing_of_finite _

/-- Sharpness witness for `[Infinite G]` in `IsStronglyMixing.isWeaklyMixing`: on the finite group
`Multiplicative (ZMod 2)`, the trivial representation on `ℝ` is not weakly mixing. -/
theorem not_isWeaklyMixing_trivial_zmodTwo :
    ¬ (ContRepresentation.trivial ℝ (Multiplicative (ZMod 2)) ℝ).IsWeaklyMixing :=
  not_isWeaklyMixing_trivial ℝ (Multiplicative (ZMod 2)) ℝ

/-- Negative witness on an infinite group: the trivial representation of `Multiplicative ℤ` on `ℝ`
is not weakly mixing. -/
theorem not_isWeaklyMixing_trivial_int :
    ¬ (ContRepresentation.trivial ℝ (Multiplicative ℤ) ℝ).IsWeaklyMixing :=
  not_isWeaklyMixing_trivial ℝ (Multiplicative ℤ) ℝ

end Witnesses

end ContRepresentation
