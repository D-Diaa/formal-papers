/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.AlgebraicGroup.SplitReductiveParabolic.ParabolicLeviBruhat
public import PaperLib.RepresentationTheory.ModPGeometricSatake.Alcove
public import PaperLib.RepresentationTheory.ReductiveGroup.FlagBorelWeil
public import TauCeti.LinearAlgebra.RootSystem.DominantCone
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Braid
import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Parabolic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Equivariant Flag Line Bundles, Dominant/Ample Cones, and Demazure Operators

This module develops equivariant line bundles `𝓛_{P_I}(λ)` on parabolic flag varieties `G/P_I`
via the parabolic character group `EquivariantFlagLineBundle = parabolicWeightLattice pkg I`,
Picard-lattice exactness `0 → X(P_I) → X → (I → ℤ)`, the parabolic nef (`dominantChamber`) and
ample (`wallIndices = I` / `stabilizer = W_I`) cones, the anticanonical unipotent-root sum `2ρ^I`,
the relative canonical weight `canonicalWeight = -2ρ^I`, Steinberg splitting weights `(p^r - 1)ρ₀`
with the splitting relation `2 · (p^r - 1)ρ₀ = -(p^r - 1) · ω_{G/B}`, Demazure operators
`D_{s_i}` with rank-2 and Coxeter braid relations and parabolic descent, and the Demazure--Weyl
character and `SL_2` costandard-module global-section formulas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.LinearAlgebra.Flag.parabolicWeightLattice`,
  `PaperLib.LinearAlgebra.Flag.simpleCorootRestriction`,
  `PaperLib.LinearAlgebra.Flag.EquivariantFlagLineBundle`,
  `PaperLib.LinearAlgebra.Flag.IsParabolicNef`,
  `PaperLib.LinearAlgebra.Flag.IsParabolicAmple`,
  `PaperLib.LinearAlgebra.Flag.twoRhoUnipotent`,
  `PaperLib.LinearAlgebra.Flag.canonicalWeight`:
  parabolic Picard lattice `X(P_I)`, simple-coroot restriction homomorphism, nef and ample cones,
  unipotent anticanonical weight `2ρ^I`, and relative canonical weight `-2ρ^I`.

## Main results

- `PaperLib.LinearAlgebra.Flag.parabolicWeightLattice_eq_ker_simpleCorootRestriction`,
  `PaperLib.LinearAlgebra.Flag.surjective_simpleCorootRestriction_iff`,
  `PaperLib.LinearAlgebra.Flag.steinbergWeight_canonical_splitting_relation`:
  Picard-lattice exactness `0 → X(P_I) → X → (I → ℤ)` and the Steinberg--canonical splitting
  relation.
- `PaperLib.LinearAlgebra.Flag.equivariantFlagLineBundle_dominantAmp_iff`:
  equivalence between Picard exactness, parabolic nefness/ampleness, dominant/wall cones, Weyl
  stabilizers, `2ρ^I`, `canonicalWeight`, and Steinberg splitting weights.
- `PaperLib.LinearAlgebra.Flag.weylCharacter_eq_demazureWordOperator_longestWeylElement`,
  `PaperLib.LinearAlgebra.Flag.demazureOperator_braidRelation_weylChar`:
  Demazure idempotence, rank-2 (`3, 4, 6`) and Coxeter braid relations, parabolic descent, Weyl
  character/denominator identities, and `SL_2` costandard `H⁰` identification.

## References

- Michel Brion and Shrawan Kumar, *Frobenius Splitting Methods in Geometry and Representation
  Theory*, Progress in Mathematics 231, Birkhäuser, 2005 (`doi:10.1007/b137486`).
- Jens Carsten Jantzen, *Representations of Algebraic Groups*, 2nd ed., Mathematical Surveys and
  Monographs 107, American Mathematical Society, 2007 (`doi:10.1090/surv/107`).
-/

public section

namespace PaperLib.LinearAlgebra.Flag

open RepresentationTheory.SplitReductiveFrobSplit
open RepresentationTheory.ModPGeometricSatake

universe u v w

/-! ### 1. Parabolic Weight Lattice and Equivariant Flag Line Bundles -/

section EquivariantLineBundle

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  (pkg : SplitReductiveRootDatumPkg ι X Y) (I : Set pkg.base.support)

private lemma toLinearMap_eq_zero_of_mem_span_coroot (w : X) {S : Set ι}
    (hw : ∀ i ∈ S, pkg.datum.coroot' i w = 0) {c : Y}
    (hc : c ∈ Submodule.span ℤ (pkg.datum.coroot '' S)) :
    pkg.datum.toLinearMap w c = 0 := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩
    exact hw i hi
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul n x _ hx => rw [map_smul, hx, smul_zero]

/-- The **parabolic character lattice** `X(P_I) ⊆ X` consisting of weights orthogonal to all
simple coroots `{i^∨ | i ∈ I}`. -/
def parabolicWeightLattice : AddSubgroup X where
  carrier := {lam : X | ∀ i ∈ I, pkg.datum.coroot' (i : ι) lam = 0}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := fun {a b} ha hb i hi ↦ by rw [map_add, ha i hi, hb i hi, add_zero]
  neg_mem' := fun {a} ha i hi ↦ by rw [map_neg, ha i hi, neg_zero]

/-- Membership in `parabolicWeightLattice pkg I`. -/
@[grind =] theorem mem_parabolicWeightLattice_iff {lam : X} :
    lam ∈ parabolicWeightLattice pkg I ↔ ∀ i ∈ I, pkg.datum.coroot' (i : ι) lam = 0 := by
  rw [parabolicWeightLattice]; rfl

/-- `λ ∈ X(P_I)` iff `⟨λ, α^∨⟩ = 0` for all Levi roots `α ∈ Φ_I`. -/
theorem mem_parabolicWeightLattice_iff_forall_levi {lam : X} :
    lam ∈ parabolicWeightLattice pkg I ↔
      ∀ α ∈ parabolicLeviRoots pkg I, pkg.datum.coroot' α lam = 0 := by
  constructor
  · intro hlam α hα
    exact toLinearMap_eq_zero_of_mem_span_coroot pkg lam
      (by rintro r ⟨i, hi, rfl⟩; exact (mem_parabolicWeightLattice_iff pkg I).mp hlam i hi)
      (coroot_mem_span_of_mem_parabolicLeviRoots pkg I hα)
  · intro h α hα
    exact h α.1 (simple_mem_parabolicLeviRoots pkg I hα)

/-- Every weight in `X(P_I)` is fixed by the parabolic Weyl subgroup `W_I`. -/
theorem parabolicWeylSubgroup_le_stabilizer_of_mem {lam : X}
    (hlam : lam ∈ parabolicWeightLattice pkg I) :
    parabolicWeylSubgroup pkg I ≤ MulAction.stabilizer pkg.datum.weylGroup lam := by
  rw [parabolicWeylSubgroup_le_iff]
  intro i hi
  rw [MulAction.mem_stabilizer_iff, pkg.simpleReflection_def]
  exact TauCeti.ofIdx_smul_eq_self_of_coroot'_eq_zero
    ((mem_parabolicWeightLattice_iff pkg I).mp hlam i hi)

/-- Membership in `X(P_I)` is equivalent to `I ⊆ wallIndices λ`. -/
theorem mem_parabolicWeightLattice_iff_subset_wallIndices {lam : X} :
    lam ∈ parabolicWeightLattice pkg I ↔ I ⊆ pkg.datum.wallIndices pkg.base lam := by
  simp only [mem_parabolicWeightLattice_iff, Set.subset_def, RootPairing.mem_wallIndices]

/-- The **simple-coroot restriction homomorphism** `X →+ (I → ℤ)` sending `λ ↦ (⟨λ, i^∨⟩)_{i ∈ I}`.
Its kernel is the parabolic character lattice `X(P_I)`. -/
def simpleCorootRestriction : X →+ (I → ℤ) where
  toFun lam i := pkg.datum.coroot' i.1.1 lam
  map_zero' := by ext i; exact map_zero _
  map_add' x y := by ext i; exact map_add _ x y

/-- Definitional formula for `simpleCorootRestriction`. -/
theorem simpleCorootRestriction_def :
    ⇑(simpleCorootRestriction pkg I) = fun lam (i : I) ↦ pkg.datum.coroot' i.1.1 lam := by
  ext lam i
  rw [simpleCorootRestriction]
  rfl

/-- Evaluating `simpleCorootRestriction` at `i ∈ I` returns `⟨λ, i^∨⟩`. -/
@[simp, grind =] theorem simpleCorootRestriction_apply (lam : X) (i : I) :
    simpleCorootRestriction pkg I lam i = pkg.datum.coroot' i.1.1 lam := by
  rw [simpleCorootRestriction]
  rfl

/-- **Picard-lattice left exactness**: `X(P_I) = ker(simpleCorootRestriction pkg I)`, so
`0 → X(P_I) → X → (I → ℤ)` is exact at `X`. -/
theorem parabolicWeightLattice_eq_ker_simpleCorootRestriction :
    parabolicWeightLattice pkg I = (simpleCorootRestriction pkg I).ker := by
  ext lam
  simp only [mem_parabolicWeightLattice_iff, AddMonoidHom.mem_ker, funext_iff,
    simpleCorootRestriction_apply, Pi.zero_apply, Subtype.forall]

/-- **Picard-lattice right exactness (`↔` form)**: `simpleCorootRestriction pkg I : X →+ (I → ℤ)`
is surjective if and only if fundamental weights for `I` exist in `X`. -/
theorem surjective_simpleCorootRestriction_iff :
    Function.Surjective (simpleCorootRestriction pkg I) ↔
      ∀ i : I, ∃ ω : X, pkg.datum.coroot' i.1.1 ω = 1 ∧
        ∀ j : I, j ≠ i → pkg.datum.coroot' j.1.1 ω = 0 := by
  constructor
  · intro hsurj i
    classical
    obtain ⟨ω, hω⟩ := hsurj (Pi.single i (1 : ℤ))
    refine ⟨ω, ?_, fun j hji ↦ ?_⟩
    · have hi := congrFun hω i
      simpa using hi
    · have hj := congrFun hω j
      simpa [hji] using hj
  · intro hex f
    classical
    choose ω hω1 hω0 using hex
    let _ : Fintype I := Fintype.ofFinite I
    refine ⟨∑ j : I, f j • ω j, ?_⟩
    ext i
    simp only [simpleCorootRestriction_apply, map_sum, map_zsmul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [hω1 i, mul_one]
    · intro j _ hji
      rw [hω0 j i hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Whenever global fundamental weights `ω : ι → X` exist for `pkg.base`, the restriction map
`simpleCorootRestriction pkg I : X →+ (I → ℤ)` is surjective, giving the short exact sequence
`0 → X(P_I) → X → (I → ℤ) → 0`. -/
theorem surjective_simpleCorootRestriction_of_fundamentalWeights {ω : ι → X}
    (hω : (∀ i ∈ pkg.base.support, pkg.datum.coroot' i (ω i) = 1) ∧
      ∀ i ∈ pkg.base.support, ∀ j ∈ pkg.base.support, i ≠ j → pkg.datum.coroot' i (ω j) = 0) :
    Function.Surjective (simpleCorootRestriction pkg I) := by
  refine (surjective_simpleCorootRestriction_iff pkg I).mpr fun i ↦ ⟨ω i.1.1, ?_, fun j hji ↦ ?_⟩
  · exact hω.1 i.1.1 i.1.2
  · refine hω.2 j.1.1 j.1.2 i.1.1 i.1.2 fun h ↦ hji ?_
    exact Subtype.ext (Subtype.ext h)

/-- For every simply connected Dynkin-type package `ofDynkinType t ht`, `simpleCorootRestriction`
is surjective onto `I → ℤ`, yielding short exactness `0 → X(P_I) → X → (I → ℤ) → 0`. -/
theorem surjective_simpleCorootRestriction_ofDynkinType (t : TauCeti.DynkinType) (ht : t.Valid)
    (I : Set (SplitReductiveRootDatumPkg.ofDynkinType t ht).base.support) :
    Function.Surjective
      (simpleCorootRestriction (SplitReductiveRootDatumPkg.ofDynkinType t ht) I) := by
  classical
  refine (surjective_simpleCorootRestriction_iff _ I).mpr fun i ↦ ?_
  let r : Fin t.rank :=
    (TauCeti.DynkinType.simpleSupportEquivSimplyConnectedBase t ht).symm i.1
  refine ⟨Pi.single r (1 : ℤ), ?_, fun j hji ↦ ?_⟩
  · change (t.simplyConnectedRootDatum ht).coroot' i.1.1 (Pi.single r 1) = 1
    have hi_eq : i.1.1 = t.simpleIndex ht r :=
      (TauCeti.DynkinType.simpleIndex_simpleSupportEquivSimplyConnectedBase_symm t ht i.1).symm
    rw [hi_eq, TauCeti.DynkinType.coroot'_simpleIndex_apply, Pi.single_eq_same]
  · change (t.simplyConnectedRootDatum ht).coroot' j.1.1 (Pi.single r 1) = 0
    let s : Fin t.rank :=
      (TauCeti.DynkinType.simpleSupportEquivSimplyConnectedBase t ht).symm j.1
    have hj_eq : j.1.1 = t.simpleIndex ht s :=
      (TauCeti.DynkinType.simpleIndex_simpleSupportEquivSimplyConnectedBase_symm t ht j.1).symm
    have hsr : s ≠ r := fun h ↦ hji (Subtype.ext
      ((TauCeti.DynkinType.simpleSupportEquivSimplyConnectedBase t ht).symm.injective h))
    rw [hj_eq, TauCeti.DynkinType.coroot'_simpleIndex_apply, Pi.single_eq_of_ne hsr]

/-- Homogeneous equivariant line bundle `𝓛_{P_I}(λ)` on `G/P_I`, canonically represented by
the parabolic character subgroup `X(P_I) = parabolicWeightLattice pkg I ⊆ X`. -/
abbrev EquivariantFlagLineBundle := parabolicWeightLattice pkg I

namespace EquivariantFlagLineBundle

variable {pkg I}

/-- The trivial equivariant line bundle `𝒪_{G/P_I} = 𝓛_{P_I}(0)`. -/
def trivial : EquivariantFlagLineBundle pkg I := ⟨0, zero_mem _⟩

/-- Tensor product of equivariant line bundles `𝓛_{P_I}(λ) ⊗ 𝓛_{P_I}(μ) = 𝓛_{P_I}(λ + μ)`. -/
def tensor (L₁ L₂ : EquivariantFlagLineBundle pkg I) : EquivariantFlagLineBundle pkg I :=
  ⟨L₁.1 + L₂.1, add_mem L₁.2 L₂.2⟩

/-- Dual equivariant line bundle `𝓛_{P_I}(λ)⁻¹ = 𝓛_{P_I}(-λ)`. -/
def dual (L : EquivariantFlagLineBundle pkg I) : EquivariantFlagLineBundle pkg I :=
  ⟨-L.1, neg_mem L.2⟩

/-- Restriction / pullback of `𝓛_{P_J}(λ)` along `G/P_I → G/P_J` for `I ⊆ J`. -/
def restrict {I J : Set pkg.base.support} (hIJ : I ⊆ J)
    (L : EquivariantFlagLineBundle pkg J) : EquivariantFlagLineBundle pkg I :=
  ⟨L.1, (mem_parabolicWeightLattice_iff pkg I).mpr fun i hi ↦
    ((mem_parabolicWeightLattice_iff pkg J).mp L.2) i (hIJ hi)⟩

/-- Definitional formula for `EquivariantFlagLineBundle.trivial`. -/
theorem trivial_def :
    (trivial (pkg := pkg) (I := I) : EquivariantFlagLineBundle pkg I) = ⟨0, zero_mem _⟩ := by
  rw [trivial]

/-- Definitional formula for `EquivariantFlagLineBundle.tensor`. -/
theorem tensor_def (L₁ L₂ : EquivariantFlagLineBundle pkg I) :
    tensor L₁ L₂ = ⟨L₁.1 + L₂.1, add_mem L₁.2 L₂.2⟩ := by
  rw [tensor]

/-- Definitional formula for `EquivariantFlagLineBundle.dual`. -/
theorem dual_def (L : EquivariantFlagLineBundle pkg I) :
    dual L = ⟨-L.1, neg_mem L.2⟩ := by
  rw [dual]

/-- Definitional formula for `EquivariantFlagLineBundle.restrict`. -/
theorem restrict_def {I J : Set pkg.base.support} (hIJ : I ⊆ J)
    (L : EquivariantFlagLineBundle pkg J) :
    restrict hIJ L =
      ⟨L.1, (mem_parabolicWeightLattice_iff pkg I).mpr fun i hi ↦
        ((mem_parabolicWeightLattice_iff pkg J).mp L.2) i (hIJ hi)⟩ := by
  rw [restrict]

/-- The trivial equivariant line bundle corresponds to `0` in `X(P_I)`. -/
@[simp, grind =] theorem trivial_eq_zero :
    (trivial (pkg := pkg) (I := I) : EquivariantFlagLineBundle pkg I) = 0 := by
  ext; simp [trivial_def]

/-- Tensor product of equivariant line bundles corresponds to addition in `X(P_I)`. -/
@[simp, grind =] theorem tensor_eq_add (L₁ L₂ : EquivariantFlagLineBundle pkg I) :
    tensor L₁ L₂ = L₁ + L₂ := by
  ext; simp [tensor_def]

/-- Dualizing an equivariant line bundle corresponds to negation in `X(P_I)`. -/
@[simp, grind =] theorem dual_eq_neg (L : EquivariantFlagLineBundle pkg I) :
    dual L = -L := by
  ext; simp [dual_def]

/-- Underlying character of the trivial bundle `𝒪_{G/P_I}`. -/
theorem coe_trivial :
    ((trivial (pkg := pkg) (I := I) : EquivariantFlagLineBundle pkg I) : X) = 0 := by
  simp

/-- Underlying character of a tensor product `L₁ ⊗ L₂`. -/
theorem coe_tensor (L₁ L₂ : EquivariantFlagLineBundle pkg I) :
    ((tensor L₁ L₂ : EquivariantFlagLineBundle pkg I) : X) = (L₁ : X) + (L₂ : X) := by
  simp

/-- Underlying character of a dual bundle `L⁻¹`. -/
theorem coe_dual (L : EquivariantFlagLineBundle pkg I) :
    ((dual L : EquivariantFlagLineBundle pkg I) : X) = -(L : X) := by
  simp

/-- Underlying character of a restricted bundle `restrict hIJ L`. -/
@[simp, grind =] theorem coe_restrict {I J : Set pkg.base.support} (hIJ : I ⊆ J)
    (L : EquivariantFlagLineBundle pkg J) :
    ((restrict hIJ L : EquivariantFlagLineBundle pkg I) : X) = (L : X) := by
  rw [restrict_def]

/-- Restricting the trivial bundle yields the trivial bundle. -/
@[simp] theorem restrict_zero {I J : Set pkg.base.support} (hIJ : I ⊆ J) :
    restrict hIJ (0 : EquivariantFlagLineBundle pkg J) = 0 := by
  ext; simp

/-- Restriction of equivariant line bundles commutes with addition (tensor product). -/
@[simp] theorem restrict_add {I J : Set pkg.base.support} (hIJ : I ⊆ J)
    (L₁ L₂ : EquivariantFlagLineBundle pkg J) :
    restrict hIJ (L₁ + L₂) = restrict hIJ L₁ + restrict hIJ L₂ := by
  ext; simp

/-- Restriction of equivariant line bundles commutes with negation (duals). -/
@[simp] theorem restrict_neg {I J : Set pkg.base.support} (hIJ : I ⊆ J)
    (L : EquivariantFlagLineBundle pkg J) :
    restrict hIJ (-L) = -restrict hIJ L := by
  ext; simp

end EquivariantFlagLineBundle

/-- A weight `λ : X` defines a **parabolic nef** line bundle `𝓛_{P_I}(λ)` on `G/P_I` if
`λ ∈ X(P_I)` and `⟨λ, i^∨⟩ ≥ 0` for all `i ∈ Δ \ I`. -/
def IsParabolicNef (lam : X) : Prop :=
  lam ∈ parabolicWeightLattice pkg I ∧ ∀ i : pkg.base.support, i ∉ I → 0 ≤ pkg.datum.coroot' i.1 lam

/-- A weight `λ : X` defines a **parabolic ample** line bundle `𝓛_{P_I}(λ)` on `G/P_I` if
`λ ∈ X(P_I)` and `⟨λ, i^∨⟩ > 0` for all `i ∈ Δ \ I`. -/
def IsParabolicAmple (lam : X) : Prop :=
  lam ∈ parabolicWeightLattice pkg I ∧ ∀ i : pkg.base.support, i ∉ I → 0 < pkg.datum.coroot' i.1 lam

/-- Definitional characterization of `IsParabolicNef`. -/
theorem isParabolicNef_def (lam : X) :
    IsParabolicNef pkg I lam =
      (lam ∈ parabolicWeightLattice pkg I ∧
        ∀ i : pkg.base.support, i ∉ I → 0 ≤ pkg.datum.coroot' i.1 lam) := by
  rw [IsParabolicNef]

/-- Definitional characterization of `IsParabolicAmple`. -/
theorem isParabolicAmple_def (lam : X) :
    IsParabolicAmple pkg I lam =
      (lam ∈ parabolicWeightLattice pkg I ∧
        ∀ i : pkg.base.support, i ∉ I → 0 < pkg.datum.coroot' i.1 lam) := by
  rw [IsParabolicAmple]

/-- Every `P_I`-ample weight is `P_I`-nef. -/
theorem IsParabolicAmple.isParabolicNef {lam : X} (h : IsParabolicAmple pkg I lam) :
    IsParabolicNef pkg I lam :=
  ⟨h.1, fun i hi ↦ le_of_lt (h.2 i hi)⟩

/-- **Nef = dominant chamber inside `X(P_I)`**. -/
theorem isParabolicNef_iff_mem_dominantChamber {lam : X} :
    IsParabolicNef pkg I lam ↔
      lam ∈ parabolicWeightLattice pkg I ∧
        lam ∈ RootPairing.dominantChamber pkg.datum pkg.base := by
  rw [isParabolicNef_def, RootPairing.mem_dominantChamber]
  refine and_congr_right fun hmem ↦ ⟨fun h i hi ↦ ?_, fun h i _ ↦ h i.1 i.2⟩
  by_cases hiI : (⟨i, hi⟩ : pkg.base.support) ∈ I
  · rw [(mem_parabolicWeightLattice_iff pkg I).mp hmem ⟨i, hi⟩ hiI]
  · exact h ⟨i, hi⟩ hiI

/-- **Ample = dominant with exact wall locus `I`**. -/
theorem isParabolicAmple_iff_wallIndices {lam : X} :
    IsParabolicAmple pkg I lam ↔
      lam ∈ RootPairing.dominantChamber pkg.datum pkg.base ∧
        pkg.datum.wallIndices pkg.base lam = I := by
  rw [isParabolicAmple_def, RootPairing.mem_dominantChamber]
  constructor
  · rintro ⟨hmem, hpos⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · by_cases hiI : (⟨i, hi⟩ : pkg.base.support) ∈ I
      · rw [(mem_parabolicWeightLattice_iff pkg I).mp hmem ⟨i, hi⟩ hiI]
      · exact le_of_lt (hpos ⟨i, hi⟩ hiI)
    · ext i
      rw [RootPairing.mem_wallIndices]
      refine ⟨fun h0 ↦ ?_, fun hiI ↦ (mem_parabolicWeightLattice_iff pkg I).mp hmem i hiI⟩
      by_contra hnot
      exact ne_of_gt (hpos i hnot) h0
  · rintro ⟨hdom, hwall⟩
    refine ⟨(mem_parabolicWeightLattice_iff pkg I).mpr fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact (RootPairing.mem_wallIndices.mp (hwall.symm ▸ hi))
    · have hne : pkg.datum.coroot' i.1 lam ≠ 0 := by
        intro h0; exact hi (hwall ▸ RootPairing.mem_wallIndices.mpr h0)
      exact lt_of_le_of_ne (hdom i.1 i.2) hne.symm

/-- For `i ∉ I`, the simple reflection `s_i` cannot lie in `W_I` (since `W_I` keeps `i ∈ Φ⁺ \ Φ_I`
positive while `s_i` sends `i` to a negative root). -/
theorem simpleReflection_notMem_parabolicWeylSubgroup {i : pkg.base.support} (hi : i ∉ I) :
    pkg.simpleReflection i ∉ parabolicWeylSubgroup pkg I := by
  intro hs
  have hunip : (i : ι) ∈ parabolicUnipotentRoots pkg I :=
    (mem_parabolicUnipotentRoots_iff pkg I).mpr
      ⟨pkg.base.isPos_of_mem_support i.2,
        fun h ↦ hi ((simple_mem_parabolicLeviRoots_iff pkg I).mp h)⟩
  have hpos := ((mem_parabolicUnipotentRoots_iff pkg I).mp
    ((weylGroupToPerm_mem_parabolicUnipotentRoots_iff pkg I hs i.1).mpr hunip)).1
  rw [pkg.simpleReflection_def, RootPairing.weylGroupToPerm_ofIdx_apply] at hpos
  have := pkg.finite_idx; have := pkg.reduced
  exact ((TauCeti.mem_negRoots pkg.datum pkg.base i.1).mp
    ((TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots pkg.datum pkg.base i.1).mp
      ((TauCeti.mem_posRoots pkg.datum pkg.base _).mpr hpos)))
    (pkg.base.isPos_of_mem_support i.2)

private lemma coroot'_eq_zero_of_simpleReflection_smul_eq {i : pkg.base.support} {lam : X}
    (hs : pkg.simpleReflection i • lam = lam) :
    pkg.datum.coroot' i.1 lam = 0 := by
  rw [pkg.simpleReflection_def, RootPairing.weylGroup.ofIdx_smul] at hs
  change pkg.datum.reflection i.1 lam = lam at hs
  rw [RootPairing.reflection_apply] at hs
  have hsub0 : pkg.datum.coroot' i.1 lam • pkg.datum.root i.1 = 0 := sub_eq_self.mp hs
  have := pkg.isTorsionFree_weight
  rcases smul_eq_zero.mp hsub0 with h0 | hr0
  · exact h0
  · exact absurd hr0 (pkg.datum.ne_zero i.1)

/-- **Ample = dominant with stabilizer equal to `W_I`**. -/
theorem isParabolicAmple_iff_stabilizer_eq {lam : X} :
    IsParabolicAmple pkg I lam ↔
      lam ∈ RootPairing.dominantChamber pkg.datum pkg.base ∧
        MulAction.stabilizer pkg.datum.weylGroup lam = parabolicWeylSubgroup pkg I := by
  have := pkg.finite_idx; have := pkg.reduced
  have := RootPairing.flip_isReduced pkg.datum
  constructor
  · intro h
    obtain ⟨hdom, hwall⟩ := (isParabolicAmple_iff_wallIndices pkg I).mp h
    refine ⟨hdom, ?_⟩
    rw [← RootPairing.parabolic_wallIndices_eq_stabilizer pkg.datum pkg.base hdom, hwall,
      parabolicWeylSubgroup_def, pkg.coxeterSystem_def]
  · rintro ⟨hdom, hstab⟩
    rw [isParabolicAmple_iff_wallIndices]
    refine ⟨hdom, ?_⟩
    have hsub := RootPairing.parabolic_wallIndices_eq_stabilizer pkg.datum pkg.base hdom
    rw [hstab, parabolicWeylSubgroup_def, pkg.coxeterSystem_def] at hsub
    ext i
    rw [RootPairing.mem_wallIndices]
    constructor
    · intro h0
      by_contra hi
      have hs : pkg.simpleReflection i ∈ parabolicWeylSubgroup pkg I := by
        rw [parabolicWeylSubgroup_def, pkg.coxeterSystem_def, ← hsub,
          pkg.simpleReflection_def, ← TauCeti.weylCoxeterSystem_simple]
        exact CoxeterSystem.simple_mem_parabolic _ (RootPairing.mem_wallIndices.mpr h0)
      exact simpleReflection_notMem_parabolicWeylSubgroup pkg I hi hs
    · intro hi
      have hs : pkg.simpleReflection i ∈ MulAction.stabilizer pkg.datum.weylGroup lam := by
        rw [hstab, parabolicWeylSubgroup_def, ← pkg.coxeterSystem_simple]
        exact CoxeterSystem.simple_mem_parabolic _ hi
      exact coroot'_eq_zero_of_simpleReflection_smul_eq pkg
        (MulAction.mem_stabilizer_iff.mp hs)

/-- For the Borel flag variety (`I = ∅`), `IsParabolicAmple` coincides with
`openDominantChamber`. -/
theorem isParabolicAmple_empty_iff {lam : X} :
    IsParabolicAmple pkg (∅ : Set pkg.base.support) lam ↔
      lam ∈ RootPairing.openDominantChamber pkg.datum pkg.base := by
  rw [isParabolicAmple_def, RootPairing.mem_openDominantChamber]
  constructor
  · rintro ⟨_, h⟩ i hi; exact h ⟨i, hi⟩ (Set.notMem_empty _)
  · intro h
    exact ⟨(mem_parabolicWeightLattice_iff pkg _).mpr fun _ hi ↦ absurd hi (Set.notMem_empty _),
      fun i _ ↦ h i.1 i.2⟩

/-- **Positivity on all unipotent radical coroots**: if `𝓛_{P_I}(λ)` is `P_I`-ample, then
`⟨λ, α^∨⟩ > 0` for every `α ∈ Φ⁺ \ Φ_I`. -/
theorem coroot'_pos_of_isParabolicAmple {lam : X} (h : IsParabolicAmple pkg I lam) {α : ι}
    (hα : α ∈ parabolicUnipotentRoots pkg I) : 0 < pkg.datum.coroot' α lam := by
  have := pkg.finite_idx; have := pkg.reduced; have := RootPairing.flip_isReduced pkg.datum
  -- Step 1: Expand `α^∨` as a nonnegative integer combination of simple coroots.
  have hαpos := (mem_parabolicUnipotentRoots_iff pkg I).mp hα
  have hdualpos : pkg.dual.base.IsPos α := by
    rw [pkg.dual_base]
    exact (RootPairing.Base.isPos_flip_iff (P := pkg.datum) (b := pkg.base) α).mpr hαpos.1
  obtain ⟨f, _, hcor⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots pkg.dual.datum
    pkg.dual.base ((TauCeti.mem_posRoots pkg.dual.datum pkg.dual.base α).mpr hdualpos)
  have hcor' : pkg.datum.coroot α = ∑ j ∈ pkg.base.support, f j • pkg.datum.coroot j := by
    have hsupp := pkg.dual_base_support
    have hmap : ∀ j, pkg.dual.datum.root j = pkg.datum.coroot j := fun j ↦ by
      rw [pkg.dual_datum]; rfl
    have heq : (∑ j ∈ pkg.dual.base.support, f j • pkg.dual.datum.root j) =
        ∑ j ∈ pkg.base.support, f j • pkg.datum.coroot j := by
      have hf_eq : pkg.dual.base.support = pkg.base.support := by
        ext x; simp only [← Finset.mem_coe, hsupp]
      rw [hf_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hmap j]
    rw [← heq, ← hcor, hmap α]
  -- Step 2: At least one simple coroot outside `I` appears with positive coefficient.
  have hex_not : ∃ j : pkg.base.support, j ∉ I ∧ 0 < f j.1 := by
    by_contra hall
    push Not at hall
    have hf0 : ∀ j : pkg.base.support, j ∉ I → f j.1 = 0 :=
      fun j hj ↦ Nat.eq_zero_of_le_zero (hall j hj)
    have hcor_span : pkg.datum.coroot α ∈
        Submodule.span ℤ (pkg.datum.coroot '' (Subtype.val '' I)) := by
      rw [hcor', ← Finset.sum_coe_sort pkg.base.support]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : j ∈ I
      · rw [← natCast_zsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ⟨j, hj, rfl⟩, rfl⟩)
      · rw [hf0 j hj, zero_smul]; exact Submodule.zero_mem _
    let Idual : Set pkg.dual.base.support :=
      {j | (⟨j.1, Finset.mem_coe.mp (pkg.dual_base_support ▸ Finset.mem_coe.mpr j.2)⟩ :
        pkg.base.support) ∈ I}
    have himg_dual : (Subtype.val '' Idual : Set ι) = Subtype.val '' I := by
      ext r; refine ⟨?_, ?_⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j.1, Finset.mem_coe.mp (pkg.dual_base_support ▸ Finset.mem_coe.mpr j.2)⟩, hj, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.1, Finset.mem_coe.mp (pkg.dual_base_support.symm ▸ Finset.mem_coe.mpr i.2)⟩,
          hi, rfl⟩
    have hroot_all : ∀ y, pkg.dual.datum.root y = pkg.datum.coroot y := fun y ↦ by
      rw [pkg.dual_datum]; rfl
    have himgR_dual : (pkg.dual.datum.root '' (Subtype.val '' Idual)) =
        pkg.datum.coroot '' (Subtype.val '' I) := by
      rw [himg_dual]; ext x; simp only [Set.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hroot_all y).symm.trans hyx⟩,
        fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hroot_all y).trans hyx⟩⟩
    have hdual_levi : α ∈ parabolicLeviRoots pkg.dual Idual := by
      rw [mem_parabolicLeviRoots_iff_mem_span, hroot_all α, himgR_dual]; exact hcor_span
    have hroot_span := coroot_mem_span_of_mem_parabolicLeviRoots pkg.dual Idual hdual_levi
    have hcor_all : ∀ y, pkg.dual.datum.coroot y = pkg.datum.root y := fun y ↦ by
      rw [pkg.dual_datum]; rfl
    have himgC_dual : (pkg.dual.datum.coroot '' (Subtype.val '' Idual)) =
        pkg.datum.root '' (Subtype.val '' I) := by
      rw [himg_dual]; ext x; simp only [Set.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hcor_all y).symm.trans hyx⟩,
        fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (hcor_all y).trans hyx⟩⟩
    rw [hcor_all α, himgC_dual] at hroot_span
    exact hαpos.2 ((mem_parabolicLeviRoots_iff_mem_span pkg I).mpr hroot_span)
  -- Step 3: Sum nonnegativity on `Δ` with strict positivity at `j0 ∉ I`.
  obtain ⟨j0, hj0_not, hj0_pos⟩ := hex_not
  have hsum_eval : pkg.datum.coroot' α lam =
      ∑ j ∈ pkg.base.support, (f j : ℤ) * pkg.datum.coroot' j lam := by
    change pkg.datum.toLinearMap lam (pkg.datum.coroot α) = _
    rw [hcor', map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_nsmul, nsmul_eq_mul]; rfl
  rw [hsum_eval, ← Finset.sum_coe_sort pkg.base.support]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset pkg.base.support),
      0 ≤ (f j.1 : ℤ) * pkg.datum.coroot' j.1 lam := fun j _ ↦ by
    have hdom := ((isParabolicAmple_iff_wallIndices pkg I).mp h).1
    exact mul_nonneg (Int.natCast_nonneg _)
      ((RootPairing.mem_dominantChamber pkg.datum pkg.base lam).mp hdom j.1 j.2)
  have hlt : 0 < (f j0.1 : ℤ) * pkg.datum.coroot' j0.1 lam :=
    mul_pos (Int.natCast_pos.mpr hj0_pos) (h.2 j0 hj0_not)
  exact lt_of_lt_of_le hlt
    (Finset.single_le_sum hnonneg (Finset.mem_univ j0))

/-! ### 2. Anticanonical Sum `2ρ^I`, Steinberg Weight, and Main Picard Criterion -/

/-- The **parabolic anticanonical weight** `2ρ^I = ∑_{α ∈ Φ⁺ \ Φ_I} α`. For `I = ∅`, this equals
`TauCeti.twoWeylVector pkg.datum pkg.base` (`2ρ`). -/
noncomputable def twoRhoUnipotent : X :=
  have := pkg.finite_idx
  let _ := Classical.decPred (fun α : ι ↦ α ∉ parabolicLeviRoots pkg I)
  ∑ α ∈ pkg.posRootsFinset.filter (fun α ↦ α ∉ parabolicLeviRoots pkg I), pkg.datum.root α

/-- Definitional formula for `twoRhoUnipotent`. -/
theorem twoRhoUnipotent_def :
    twoRhoUnipotent pkg I =
      (have := pkg.finite_idx
      let _ := Classical.decPred (fun α : ι ↦ α ∉ parabolicLeviRoots pkg I)
      ∑ α ∈ pkg.posRootsFinset.filter (fun α ↦ α ∉ parabolicLeviRoots pkg I),
        pkg.datum.root α) := by
  rw [twoRhoUnipotent]

/-- `twoRhoUnipotent pkg ∅ = 2ρ`. -/
theorem twoRhoUnipotent_empty :
    twoRhoUnipotent pkg (∅ : Set pkg.base.support) =
      (have := pkg.finite_idx; TauCeti.twoWeylVector pkg.datum pkg.base) := by
  classical
  have := pkg.finite_idx
  rw [twoRhoUnipotent_def, TauCeti.twoWeylVector_def,
    ← SplitReductiveRootDatumPkg.posRootsFinset_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext α
  simp [parabolicLeviRoots_empty]

/-- Every `w ∈ W_I` fixes `2ρ^I`. -/
theorem weylGroup_smul_twoRhoUnipotent {w : pkg.datum.weylGroup}
    (hw : w ∈ parabolicWeylSubgroup pkg I) :
    w • twoRhoUnipotent pkg I = twoRhoUnipotent pkg I := by
  classical
  have := pkg.finite_idx
  rw [twoRhoUnipotent_def, Finset.smul_sum]
  refine Finset.sum_bij (fun α _ ↦ pkg.datum.weylGroupToPerm w α) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, SplitReductiveRootDatumPkg.mem_posRootsFinset_iff] at hα ⊢
    have hmem : α ∈ parabolicUnipotentRoots pkg I :=
      (mem_parabolicUnipotentRoots_iff pkg I).mpr hα
    exact (mem_parabolicUnipotentRoots_iff pkg I).mp
      ((weylGroupToPerm_mem_parabolicUnipotentRoots_iff pkg I hw α).mpr hmem)
  · intro α₁ _ α₂ _ h; exact (pkg.datum.weylGroupToPerm w).injective h
  · intro β hβ
    simp only [Finset.mem_filter, SplitReductiveRootDatumPkg.mem_posRootsFinset_iff] at hβ
    have hmem : (pkg.datum.weylGroupToPerm w⁻¹ β) ∈ parabolicUnipotentRoots pkg I :=
      (weylGroupToPerm_mem_parabolicUnipotentRoots_iff pkg I
        ((parabolicWeylSubgroup pkg I).inv_mem hw) β).mpr
          ((mem_parabolicUnipotentRoots_iff pkg I).mpr hβ)
    have hres := (mem_parabolicUnipotentRoots_iff pkg I).mp hmem
    refine ⟨pkg.datum.weylGroupToPerm w⁻¹ β, ?_, ?_⟩
    · simp only [Finset.mem_filter, SplitReductiveRootDatumPkg.mem_posRootsFinset_iff]
      exact hres
    · rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  · intro α _; exact RootPairing.weylGroup_apply_root (P := pkg.datum) w α

/-- `2ρ^I` lies in `X(P_I)` (so it descends to the anticanonical bundle of `G/P_I`). -/
theorem twoRhoUnipotent_mem_parabolicWeightLattice :
    twoRhoUnipotent pkg I ∈ parabolicWeightLattice pkg I := by
  rw [mem_parabolicWeightLattice_iff]
  intro i hi
  have hs : pkg.simpleReflection i ∈ parabolicWeylSubgroup pkg I := by
    rw [parabolicWeylSubgroup_def, ← pkg.coxeterSystem_simple]
    exact CoxeterSystem.simple_mem_parabolic _ hi
  exact coroot'_eq_zero_of_simpleReflection_smul_eq pkg
    (weylGroup_smul_twoRhoUnipotent pkg I hs)

/-- `2ρ^I` is strictly `P_I`-ample on `G/P_I`: `⟨2ρ^I, i^∨⟩ ≥ 2 > 0` for all `i ∈ Δ \ I`. -/
theorem isParabolicAmple_twoRhoUnipotent :
    IsParabolicAmple pkg I (twoRhoUnipotent pkg I) := by
  classical
  have := pkg.finite_idx; have := pkg.reduced
  refine ⟨twoRhoUnipotent_mem_parabolicWeightLattice pkg I, fun i hi ↦ ?_⟩
  -- Step 1: Decompose `2ρ = 2ρ^I + ∑_{α ∈ Φ_I⁺} α` and pair with `i^∨`.
  let S := pkg.posRootsFinset
  let S1 := S.filter (fun α ↦ α ∉ parabolicLeviRoots pkg I)
  let S2 := S.filter (fun α ↦ α ∈ parabolicLeviRoots pkg I)
  have hsum : twoRhoUnipotent pkg I + ∑ α ∈ S2, pkg.datum.root α =
      TauCeti.twoWeylVector pkg.datum pkg.base := by
    rw [twoRhoUnipotent_def, TauCeti.twoWeylVector_def]
    dsimp only
    have hS1 : (∑ α ∈ @Finset.filter ι (fun α ↦ α ∉ parabolicLeviRoots pkg I)
        (Classical.decPred _) pkg.posRootsFinset, pkg.datum.root α) =
        ∑ α ∈ S1, pkg.datum.root α := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext α; simp [S1, S]
    rw [hS1]
    have hEq := Finset.sum_filter_add_sum_filter_not S (fun α ↦ α ∈ parabolicLeviRoots pkg I)
      pkg.datum.root
    rw [add_comm] at hEq
    simpa [S, S1, S2, SplitReductiveRootDatumPkg.posRootsFinset_def] using hEq
  have hcor := congrArg (pkg.datum.coroot' i.1) hsum
  rw [map_add, TauCeti.coroot'_twoWeylVector pkg.datum pkg.base i.2] at hcor
  -- Step 2: Every `α ∈ Φ_I⁺` is a nonnegative combination of `I`-simple roots (`≠ i`),
  -- hence `⟨α, i^∨⟩ ≤ 0`.
  have hle : pkg.datum.coroot' i.1 (∑ α ∈ S2, pkg.datum.root α) ≤ 0 := by
    rw [map_sum]
    refine Finset.sum_nonpos fun α hα ↦ ?_
    simp only [S2, S, Finset.mem_filter, SplitReductiveRootDatumPkg.mem_posRootsFinset_iff] at hα
    obtain ⟨f, _, hfroot⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots pkg.datum pkg.base
      ((TauCeti.mem_posRoots pkg.datum pkg.base α).mpr hα.1)
    have hf0 : ∀ k : pkg.base.support, k ∉ I → f k.1 = 0 := fun k hk ↦ by
      have hz := (mem_parabolicLeviRoots_iff_forall_repr_eq_zero pkg I).mp hα.2 k hk
      rw [repr_toWeightBasisInt_eq_of_natSum pkg hfroot k] at hz
      exact Int.ofNat.inj hz
    change pkg.datum.toLinearMap (pkg.datum.root α) (pkg.datum.coroot i.1) ≤ 0
    rw [hfroot, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonpos fun k hk ↦ ?_
    simp only [map_nsmul, LinearMap.smul_apply, RootPairing.root_coroot_eq_pairing]
    by_cases hkI : (⟨k, hk⟩ : pkg.base.support) ∈ I
    · have hne_sub : (⟨k, hk⟩ : pkg.base.support) ≠ i := fun h ↦ hi (h ▸ hkI)
      have hne : k ≠ i.1 := fun h ↦ hne_sub (Subtype.ext h)
      have hple := pkg.base.pairingIn_le_zero_of_ne hne hk i.2
      have hp_eq : pkg.datum.pairingIn ℤ k i.1 = pkg.datum.pairing k i.1 := by
        simpa using (RootPairing.algebraMap_pairingIn (P := pkg.datum) (S := ℤ) k i.1)
      rw [hp_eq] at hple
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hple
    · rw [hf0 ⟨k, hk⟩ hkI]; simp
  omega

/-- The **relative canonical bundle weight** `ω_{G/P_I} = 𝓛_{P_I}(-2ρ^I)`. -/
noncomputable def canonicalWeight : X :=
  -twoRhoUnipotent pkg I

/-- Definitional formula for `canonicalWeight`. -/
theorem canonicalWeight_def :
    canonicalWeight pkg I = -twoRhoUnipotent pkg I := by
  rw [canonicalWeight]

/-- The canonical weight `-2ρ^I` lies in `X(P_I)`. -/
theorem canonicalWeight_mem_parabolicWeightLattice :
    canonicalWeight pkg I ∈ parabolicWeightLattice pkg I := by
  rw [canonicalWeight_def]
  exact neg_mem (twoRhoUnipotent_mem_parabolicWeightLattice pkg I)

/-- For the Borel flag variety (`I = ∅`), `canonicalWeight pkg ∅ = -2ρ`. -/
theorem canonicalWeight_empty :
    canonicalWeight pkg (∅ : Set pkg.base.support) =
      -(have := pkg.finite_idx; TauCeti.twoWeylVector pkg.datum pkg.base) := by
  rw [canonicalWeight_def, twoRhoUnipotent_empty]

/-- For any `ρ₀ : X` with `⟨ρ₀, i^∨⟩ = 1` on simple roots, evaluating a simple coroot on
`2 • steinbergWeight p r ρ₀` matches evaluating it on `-(p^r - 1) • ω_{G/B}` (where
`ω_{G/B} = canonicalWeight pkg ∅ = -2ρ`). -/
theorem coroot'_two_smul_steinbergWeight_eq (p r : ℕ) {ρ₀ : X}
    (hρ₀ : ∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1)
    {i : ι} (hi : i ∈ pkg.base.support) :
    pkg.datum.coroot' i ((2 : ℤ) • steinbergWeight p r ρ₀) =
      -((p ^ r : ℤ) - 1) * pkg.datum.coroot' i (canonicalWeight pkg ∅) := by
  have := pkg.finite_idx; have := pkg.reduced
  rw [steinbergWeight_def, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul,
    hρ₀ i hi, canonicalWeight_empty, map_neg, TauCeti.coroot'_twoWeylVector pkg.datum pkg.base hi]
  ring

/-- The `r = 1` specialization: `⟨2 • steinbergWeight p 1 ρ₀, i^∨⟩ = (1 - p)⟨ω_{G/B}, i^∨⟩`. -/
theorem coroot'_two_smul_steinbergWeight_one_eq (p : ℕ) {ρ₀ : X}
    (hρ₀ : ∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1)
    {i : ι} (hi : i ∈ pkg.base.support) :
    pkg.datum.coroot' i ((2 : ℤ) • steinbergWeight p 1 ρ₀) =
      (1 - (p : ℤ)) * pkg.datum.coroot' i (canonicalWeight pkg ∅) := by
  simpa [pow_one, neg_sub] using coroot'_two_smul_steinbergWeight_eq pkg p 1 hρ₀ hi

/-- For every simply connected Dynkin-type package `ofDynkinType t ht`, simple coroots separate the
character lattice `X = Fin t.rank → ℤ`. -/
theorem coroot'_sep_ofDynkinType (t : TauCeti.DynkinType) (ht : t.Valid) :
    ∀ x : Fin t.rank → ℤ,
      (∀ i ∈ (SplitReductiveRootDatumPkg.ofDynkinType t ht).base.support,
        (SplitReductiveRootDatumPkg.ofDynkinType t ht).datum.coroot' i x = 0) → x = 0 := by
  intro x hx
  ext r
  have hi_mem : t.simpleIndex ht r ∈ (SplitReductiveRootDatumPkg.ofDynkinType t ht).base.support :=
    (TauCeti.DynkinType.mem_support_simplyConnectedBase t ht).mpr
      (by rw [TauCeti.DynkinType.simpleIndex_val]; exact r.2)
  have hr := hx (t.simpleIndex ht r) hi_mem
  rw [SplitReductiveRootDatumPkg.ofDynkinType_datum,
    TauCeti.DynkinType.coroot'_simpleIndex_apply] at hr
  exact hr

private lemma coroot'_steinberg_canonical_add_eq_zero (p r' : ℕ) {ρ₀ : X}
    (hρ₀ : ∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1) (α : ι) :
    pkg.datum.coroot' α
      ((2 : ℤ) • steinbergWeight p r' ρ₀ +
        ((p ^ r' : ℤ) - 1) • canonicalWeight pkg ∅) = 0 := by
  let Δw : X := (2 : ℤ) • steinbergWeight p r' ρ₀ +
    ((p ^ r' : ℤ) - 1) • canonicalWeight pkg ∅
  have hsimple : ∀ i ∈ (pkg.base.support : Set ι), pkg.datum.coroot' i Δw = 0 := by
    intro i hi
    dsimp only [Δw]
    rw [map_add, coroot'_two_smul_steinbergWeight_eq pkg p r' hρ₀ hi, map_zsmul, smul_eq_mul]
    ring
  exact toLinearMap_eq_zero_of_mem_span_coroot pkg Δw hsimple
    (RootPairing.Base.coroot_mem_span_int pkg.base α)

/-- **Steinberg--Canonical Splitting Relation**: for any `ρ₀ : X` satisfying `⟨ρ₀, i^∨⟩ = 1` on
simple roots `i ∈ Δ`:
1. The weight `2 · (p^r - 1)ρ₀ + (p^r - 1) · ω_{G/B}` (with `ω_{G/B} = -2ρ`) is central, i.e.,
   orthogonal to every coroot `α^∨` (`α ∈ Φ`).
2. Whenever simple coroots separate `X` (as for every semisimple split reductive group),
   `2 · (p^r - 1)ρ₀ = -(p^r - 1) · ω_{G/B}` in `X`, and for `r = 1`:
   `2 · steinbergWeight p 1 ρ₀ = (1 - p) · ω_{G/B}` (`𝓛((p - 1)ρ₀)^{⊗2} ≅ ω_{G/B}^{1 - p}`). -/
theorem steinbergWeight_canonical_splitting_relation (p r : ℕ) {ρ₀ : X}
    (hρ₀ : ∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1) :
    (∀ α : ι, pkg.datum.coroot' α
      ((2 : ℤ) • steinbergWeight p r ρ₀ +
        ((p ^ r : ℤ) - 1) • canonicalWeight pkg ∅) = 0) ∧
    ((∀ x : X, (∀ i ∈ pkg.base.support, pkg.datum.coroot' i x = 0) → x = 0) →
      (2 : ℤ) • steinbergWeight p r ρ₀ =
        -(((p ^ r : ℤ) - 1) • canonicalWeight pkg ∅)) ∧
    ((∀ x : X, (∀ i ∈ pkg.base.support, pkg.datum.coroot' i x = 0) → x = 0) →
      (2 : ℤ) • steinbergWeight p 1 ρ₀ =
        (1 - (p : ℤ)) • canonicalWeight pkg ∅) := by
  have hall := coroot'_steinberg_canonical_add_eq_zero pkg p r hρ₀
  refine ⟨hall, fun hsep ↦ eq_neg_of_add_eq_zero_left (hsep _ fun i _ ↦ hall i), fun hsep ↦ ?_⟩
  have hall1 := coroot'_steinberg_canonical_add_eq_zero pkg p 1 hρ₀
  have heq := eq_neg_of_add_eq_zero_left (hsep _ fun i _ ↦ hall1 i)
  rw [heq, ← neg_smul]
  congr 1
  simp [neg_sub]

/-- Explicit `(p - 1)ρ₀` form of the `r = 1` Steinberg--canonical splitting relation when simple
coroots separate `X`: `2((p - 1)ρ₀) = (1 - p) · ω_{G/B}`. -/
theorem steinbergWeight_one_canonical_splitting_relation (p : ℕ) {ρ₀ : X}
    (hρ₀ : ∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1)
    (hsep : ∀ x : X, (∀ i ∈ pkg.base.support, pkg.datum.coroot' i x = 0) → x = 0) :
    (2 : ℤ) • (((p : ℤ) - 1) • ρ₀) = (1 - (p : ℤ)) • canonicalWeight pkg ∅ := by
  simpa [steinbergWeight_one] using
    (steinbergWeight_canonical_splitting_relation pkg p 1 hρ₀).2.2 hsep

/-- **Equivariant Flag Line-Bundle Dominant & Ample Characterization Theorem**:
for any split reductive root datum `pkg` and parabolic subset `I ⊆ Δ`:
1. Picard-lattice exactness: `X(P_I) = ker(simpleCorootRestriction pkg I)` (with surjectivity
   onto `I → ℤ` iff fundamental weights for `I` exist in `X`), and `λ ∈ X(P_I)` iff
   `⟨λ, α^∨⟩ = 0` for all `α ∈ Φ_I`;
2. `𝓛_{P_I}(λ)` is nef iff `λ ∈ X(P_I) ∩ dominantChamber`;
3. `𝓛_{P_I}(λ)` is ample iff `λ ∈ dominantChamber ∧ wallIndices λ = I` iff
   `λ ∈ dominantChamber ∧ stabilizer_W(λ) = W_I`, and implies `⟨λ, α^∨⟩ > 0` on `Φ⁺ \ Φ_I`;
4. for `I = ∅`, `B`-ampleness equals `openDominantChamber`;
5. `2ρ^I` is `W_I`-invariant, lies in `X(P_I)`, is `P_I`-ample, equals `2ρ` when `I = ∅`, and
   its opposite `ω_{G/P_I} = canonicalWeight pkg I = -2ρ^I` lies in `X(P_I)` (with
   `ω_{G/B} = -2ρ`);
6. any Steinberg weight `σ = (p^r - 1)ρ₀` (with `⟨ρ₀, i^∨⟩ = 1` on `Δ`, `p ≥ 2`, `r ≥ 1`) satisfies
   `IsSteinbergWeight p r σ`, `IsPRestrictedWeight (p^r) σ`, `B`-ampleness, and the Steinberg--
   canonical splitting relation `2 · σ + (p^r - 1) · ω_{G/B}` orthogonal to all coroots (yielding
   `2σ = -(p^r - 1)ω_{G/B}` and `2((p - 1)ρ₀) =
     (1 - p)ω_{G/B}` when simple coroots separate `X`). -/
theorem equivariantFlagLineBundle_dominantAmp_iff :
    (parabolicWeightLattice pkg I = (simpleCorootRestriction pkg I).ker ∧
      (Function.Surjective (simpleCorootRestriction pkg I) ↔
        ∀ i : I, ∃ ω : X, pkg.datum.coroot' i.1.1 ω = 1 ∧
          ∀ j : I, j ≠ i → pkg.datum.coroot' j.1.1 ω = 0)) ∧
    (∀ lam : X, lam ∈ parabolicWeightLattice pkg I ↔
      ∀ α ∈ parabolicLeviRoots pkg I, pkg.datum.coroot' α lam = 0) ∧
    (∀ lam : X, IsParabolicNef pkg I lam ↔
      lam ∈ parabolicWeightLattice pkg I ∧
        lam ∈ RootPairing.dominantChamber pkg.datum pkg.base) ∧
    (∀ lam : X, IsParabolicAmple pkg I lam ↔
      lam ∈ RootPairing.dominantChamber pkg.datum pkg.base ∧
        pkg.datum.wallIndices pkg.base lam = I) ∧
    (∀ lam : X, IsParabolicAmple pkg I lam ↔
      lam ∈ RootPairing.dominantChamber pkg.datum pkg.base ∧
        MulAction.stabilizer pkg.datum.weylGroup lam = parabolicWeylSubgroup pkg I) ∧
    (∀ lam : X, IsParabolicAmple pkg I lam →
      ∀ α ∈ parabolicUnipotentRoots pkg I, 0 < pkg.datum.coroot' α lam) ∧
    (∀ lam : X, IsParabolicAmple pkg ∅ lam ↔
      lam ∈ RootPairing.openDominantChamber pkg.datum pkg.base) ∧
    (twoRhoUnipotent pkg I ∈ parabolicWeightLattice pkg I ∧
      IsParabolicAmple pkg I (twoRhoUnipotent pkg I) ∧
      (∀ w ∈ parabolicWeylSubgroup pkg I, w • twoRhoUnipotent pkg I = twoRhoUnipotent pkg I) ∧
      twoRhoUnipotent pkg ∅ =
        (have := pkg.finite_idx; TauCeti.twoWeylVector pkg.datum pkg.base) ∧
      canonicalWeight pkg I = -twoRhoUnipotent pkg I ∧
      canonicalWeight pkg I ∈ parabolicWeightLattice pkg I ∧
      canonicalWeight pkg ∅ =
        -(have := pkg.finite_idx; TauCeti.twoWeylVector pkg.datum pkg.base)) ∧
    (∀ (p r : ℕ) (ρ₀ : X), 2 ≤ p → 1 ≤ r →
      (∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1) →
      let σ := steinbergWeight p r ρ₀
      IsSteinbergWeight pkg.base p r σ ∧ IsPRestrictedWeight pkg.base (p ^ r) σ ∧
        IsParabolicAmple pkg ∅ σ ∧
        (∀ α : ι, pkg.datum.coroot' α
          ((2 : ℤ) • σ + ((p ^ r : ℤ) - 1) • canonicalWeight pkg ∅) = 0) ∧
        ((∀ x : X, (∀ i ∈ pkg.base.support, pkg.datum.coroot' i x = 0) → x = 0) →
          (2 : ℤ) • σ = -(((p ^ r : ℤ) - 1) • canonicalWeight pkg ∅)) ∧
        ((∀ x : X, (∀ i ∈ pkg.base.support, pkg.datum.coroot' i x = 0) → x = 0) →
          (2 : ℤ) • steinbergWeight p 1 ρ₀ =
            (1 - (p : ℤ)) • canonicalWeight pkg ∅)) := by
  have := pkg.finite_idx; have := pkg.reduced
  refine ⟨⟨parabolicWeightLattice_eq_ker_simpleCorootRestriction pkg I,
      surjective_simpleCorootRestriction_iff pkg I⟩,
    fun _ ↦ mem_parabolicWeightLattice_iff_forall_levi pkg I,
    fun _ ↦ isParabolicNef_iff_mem_dominantChamber pkg I,
    fun _ ↦ isParabolicAmple_iff_wallIndices pkg I,
    fun _ ↦ isParabolicAmple_iff_stabilizer_eq pkg I,
    fun _ h _ hα ↦ coroot'_pos_of_isParabolicAmple pkg I h hα,
    fun _ ↦ isParabolicAmple_empty_iff pkg,
    ⟨twoRhoUnipotent_mem_parabolicWeightLattice pkg I,
      isParabolicAmple_twoRhoUnipotent pkg I,
      fun _ hw ↦ weylGroup_smul_twoRhoUnipotent pkg I hw,
      twoRhoUnipotent_empty pkg,
      canonicalWeight_def pkg I,
      canonicalWeight_mem_parabolicWeightLattice pkg I,
      canonicalWeight_empty pkg⟩,
    fun p r ρ₀ hp hr hρ₀ ↦ ?_⟩
  intro σ
  have hst : IsSteinbergWeight pkg.base p r σ :=
    isSteinbergWeight_steinbergWeight p r hρ₀
  have hpr : IsPRestrictedWeight pkg.base (p ^ r) σ :=
    hst.isPRestrictedWeight_pow (by omega)
  have hopen : σ ∈ RootPairing.openDominantChamber pkg.datum pkg.base := by
    rw [RootPairing.mem_openDominantChamber]
    intro i hi
    have heq := (isSteinbergWeight_iff pkg.base p r σ).mp hst i hi
    have hpow : 2 ≤ p ^ r := hp.trans (Nat.le_self_pow (by omega : r ≠ 0) p)
    have hpowZ : (2 : ℤ) ≤ (p ^ r : ℤ) := Int.ofNat_le.mpr hpow
    omega
  have hrel := steinbergWeight_canonical_splitting_relation pkg p r hρ₀
  exact ⟨hst, hpr, (isParabolicAmple_empty_iff pkg).mpr hopen, hrel.1, hrel.2.1, hrel.2.2⟩

end EquivariantLineBundle

/-! ### 3. Demazure Operators, Braid Relations, Weyl Characters, and Costandard Modules -/

section DemazureWeyl

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  (pkg : SplitReductiveRootDatumPkg ι X Y)

private lemma isLeftRegular_weylDenominator :
    have := pkg.finite_idx
    IsLeftRegular (TauCeti.weylDenominator pkg.datum pkg.base) := by
  intro _
  rw [TauCeti.weylDenominator_def]
  exact Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb ↦ ha.mul hb) isRegular_one.left
    fun i _ ↦ pkg.datum.isLeftRegular_one_sub_single_neg_root i

/-- On any split reductive root datum (without requiring `IsRootSystem`), the formal Weyl
character `weylCharacter` equals `demazureWordOperator` at `longestWeylElement pkg`. -/
theorem weylCharacter_eq_demazureWordOperator_longestWeylElement (lam : X) :
    have := pkg.finite_idx; have := pkg.reduced
    RootPairing.weylCharacter pkg.datum pkg.base lam =
      RootPairing.demazureWordOperator pkg.datum pkg.base (longestWeylElement pkg)
        (AddMonoidAlgebra.single lam 1) := by
  have := pkg.finite_idx; have := pkg.reduced
  have := pkg.finite_weylGroup
  let _ : Fintype pkg.datum.weylGroup := Fintype.ofFinite pkg.datum.weylGroup
  refine isLeftRegular_weylDenominator pkg ?_
  dsimp only
  obtain ⟨ω, hω, hw⟩ :=
    (TauCeti.weylCoxeterSystem pkg.datum pkg.base).exists_isReduced (longestWeylElement pkg)
  have hdesc : ∀ i : pkg.base.support,
      (TauCeti.weylCoxeterSystem pkg.datum pkg.base).IsLeftDescent
        ((TauCeti.weylCoxeterSystem pkg.datum pkg.base).wordProd ω) i := by
    intro i
    rw [← hw, CoxeterSystem.isLeftDescent_iff, ← pkg.coxeterSystem_def]
    have hlen := longestWeylElement_length_spec pkg (pkg.coxeterSystem.simple i)
    rw [CoxeterSystem.length_simple] at hlen
    omega
  rw [RootPairing.weylDenominator_mul_weylCharacter,
    RootPairing.demazureWordOperator_eq_prod_map_of_isReduced pkg.datum pkg.base hω hw.symm,
    RootPairing.weylDenominator_mul_prod_map_demazureOperator_single
      pkg.datum pkg.base hω hdesc lam,
    RootPairing.dotAlternatization_single]

/-- **Demazure Operator, Braid Relations, and Weyl Character Theorem**:
for any split reductive root datum `pkg` and integral weight `λ : X`:
1. Each simple Demazure operator `D_i` fixes `1`, is idempotent (`D_i ∘ D_i = D_i`), fixes
   `f` iff `f` is `s_i`-invariant, and raises weight augmentation by `⟨λ, i^∨⟩ + 1`.
2. Orthogonal simple Demazure operators commute, rank-2 braid relations of lengths `3, 4, 6` and
   general Coxeter `braidWord` relations hold, and reduced-word products equal
   `demazureWordOperator`.
3. Every `w`-Demazure product descends through parabolic Weyl invariance (`f` `W_J`-invariant).
4. `ch(λ) = D_{w₀}(e^λ)` is Weyl-invariant, satisfies
   `weylDenominator * ch(λ) = dotAlternatization(e^λ)`, has strictly positive augmentation
   (`weightAugmentation (ch(λ)) > 0`) for `λ ∈ dominantChamber`, and on `SL_2` matches
   `dim_k H⁰(SL_2/B, 𝓛(m)) = m + 1`. -/
theorem demazureOperator_braidRelation_weylChar :
    (∀ (i : ι) (f : AddMonoidAlgebra ℤ X) (x : X),
      pkg.datum.demazureOperator i 1 = 1 ∧
      pkg.datum.demazureOperator i (pkg.datum.demazureOperator i f) =
        pkg.datum.demazureOperator i f ∧
      (pkg.datum.demazureOperator i f = f ↔
        AddMonoidAlgebra.mapDomainRingEquiv ℤ (pkg.datum.reflection i).toAddEquiv f = f) ∧
      RootPairing.weightAugmentation X
          (pkg.datum.demazureOperator i (AddMonoidAlgebra.single x 1)) =
        pkg.datum.coroot' i x + 1) ∧
    ((∀ i j : ι, pkg.datum.IsOrthogonal i j →
        Commute (pkg.datum.demazureOperator i) (pkg.datum.demazureOperator j)) ∧
      (∀ i j : ι, pkg.datum.pairing i j = -1 → pkg.datum.pairing j i = -1 →
        pkg.datum.demazureOperator i * pkg.datum.demazureOperator j *
          pkg.datum.demazureOperator i =
        pkg.datum.demazureOperator j * pkg.datum.demazureOperator i *
          pkg.datum.demazureOperator j) ∧
      (∀ i j : ι, pkg.datum.pairing i j = -1 → pkg.datum.pairing j i = -2 →
        pkg.datum.demazureOperator i * pkg.datum.demazureOperator j *
          pkg.datum.demazureOperator i * pkg.datum.demazureOperator j =
        pkg.datum.demazureOperator j * pkg.datum.demazureOperator i *
          pkg.datum.demazureOperator j * pkg.datum.demazureOperator i) ∧
      (∀ i j : ι, pkg.datum.pairing i j = -1 → pkg.datum.pairing j i = -3 →
        pkg.datum.demazureOperator i * pkg.datum.demazureOperator j *
          pkg.datum.demazureOperator i * pkg.datum.demazureOperator j *
          pkg.datum.demazureOperator i * pkg.datum.demazureOperator j =
        pkg.datum.demazureOperator j * pkg.datum.demazureOperator i *
          pkg.datum.demazureOperator j * pkg.datum.demazureOperator i *
          pkg.datum.demazureOperator j * pkg.datum.demazureOperator i) ∧
      (have := pkg.finite_idx; have := pkg.reduced
       ∀ k l : pkg.base.support,
        ((CoxeterSystem.braidWord (TauCeti.coxeterMatrixOfBase pkg.datum pkg.base) k l).map
          fun m : pkg.base.support ↦ pkg.datum.demazureOperator m.1).prod =
        ((CoxeterSystem.braidWord (TauCeti.coxeterMatrixOfBase pkg.datum pkg.base) l k).map
          fun m : pkg.base.support ↦ pkg.datum.demazureOperator m.1).prod) ∧
      (have := pkg.finite_idx; have := pkg.reduced
       ∀ (ω : List pkg.base.support) (w : pkg.datum.weylGroup),
        pkg.coxeterSystem.IsReduced ω →
        pkg.coxeterSystem.wordProd ω = w →
        RootPairing.demazureWordOperator pkg.datum pkg.base w =
          (ω.map fun m : pkg.base.support ↦ pkg.datum.demazureOperator m.1).prod)) ∧
    (have := pkg.finite_idx
     ∀ (J : Set pkg.base.support) (f : AddMonoidAlgebra ℤ X) (ν : List pkg.base.support),
      (∀ v ∈ parabolicWeylSubgroup pkg J, ∀ x, f.coeff (v • x) = f.coeff x) →
      pkg.coxeterSystem.IsReduced ν →
      pkg.coxeterSystem.wordProd ν ∈ parabolicWeylSubgroup pkg J →
      (ν.map fun m : pkg.base.support ↦ pkg.datum.demazureOperator m.1).prod f = f) ∧
    (have := pkg.finite_idx; have := pkg.reduced
     have := pkg.finite_weylGroup
     let _ : Fintype pkg.datum.weylGroup := Fintype.ofFinite pkg.datum.weylGroup
     (∀ lam : X,
      RootPairing.weylCharacter pkg.datum pkg.base lam =
        RootPairing.demazureWordOperator pkg.datum pkg.base (longestWeylElement pkg)
          (AddMonoidAlgebra.single lam 1) ∧
      (pkg.datum.IsRootSystem →
        RootPairing.weylCharacter pkg.datum pkg.base lam =
          RootPairing.demazureWordOperator pkg.datum pkg.base
            (TauCeti.longestElement pkg.datum pkg.base) (AddMonoidAlgebra.single lam 1)) ∧
      TauCeti.IsWeylInvariant pkg.datum (RootPairing.weylCharacter pkg.datum pkg.base lam) ∧
      TauCeti.weylDenominator pkg.datum pkg.base *
          RootPairing.weylCharacter pkg.datum pkg.base lam =
        RootPairing.dotAlternatization pkg.datum pkg.base (AddMonoidAlgebra.single lam 1) ∧
      (lam ∈ RootPairing.dominantChamber pkg.datum pkg.base →
        0 < RootPairing.weightAugmentation X
          (RootPairing.weylCharacter pkg.datum pkg.base lam))) ∧
     (∀ (k : Type*) [Field k] (m : ℕ),
      RootPairing.weightAugmentation (Fin 1 → ℤ)
        ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator
          (TauCeti.DynkinType.typeASimpleIndex 1 (0 : Fin 1))
          (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (m : ℤ)) 1)) =
        (Module.finrank k (Bialgebra.costandardModule
          (TauCeti.SpecialLinear.Borel.coordinateMap k).hom
          (Matrix.SpecialLinearGroup.sl2BorelWeight k (m : ℤ))) : ℤ) ∧
      Module.finrank k (Bialgebra.costandardModule
        (TauCeti.SpecialLinear.Borel.coordinateMap k).hom
        (Matrix.SpecialLinearGroup.sl2BorelWeight k (m : ℤ))) = m + 1)) := by
  have := pkg.finite_idx; have := pkg.reduced
  have := pkg.finite_weylGroup
  let _ : Fintype pkg.datum.weylGroup := Fintype.ofFinite pkg.datum.weylGroup
  refine ⟨fun i f x ↦ ⟨pkg.datum.demazureOperator_one i,
      pkg.datum.demazureOperator_demazureOperator i f,
      pkg.datum.demazureOperator_eq_self_iff i,
      RootPairing.augmentation_demazureOperator_single pkg.datum i x⟩,
    ⟨fun _ _ h ↦ pkg.datum.commute_demazureOperator_of_isOrthogonal h,
      fun _ _ h1 h2 ↦ pkg.datum.demazureOperator_braid_three h1 h2,
      fun _ _ h1 h2 ↦ pkg.datum.demazureOperator_braid_four h1 h2,
      fun _ _ h1 h2 ↦ pkg.datum.demazureOperator_braid_six h1 h2,
      fun k l ↦ pkg.datum.prod_map_demazureOperator_braidWord pkg.base k l,
      fun ω w hω hw ↦ by
        rw [pkg.coxeterSystem_def] at hω hw
        exact RootPairing.demazureWordOperator_eq_prod_map_of_isReduced
          pkg.datum pkg.base hω hw⟩,
    fun J f ν hf hν hνJ ↦ by
      rw [pkg.coxeterSystem_def] at hν
      rw [parabolicWeylSubgroup_def, pkg.coxeterSystem_def] at hf hνJ
      exact RootPairing.prod_map_demazureOperator_apply_eq_self_of_mem_parabolic
        pkg.datum pkg.base hf hν hνJ,
    ⟨fun lam ↦ ⟨weylCharacter_eq_demazureWordOperator_longestWeylElement pkg lam,
      fun _ ↦ RootPairing.weylCharacter_eq_demazureWordOperator_longestElement
        pkg.datum pkg.base lam,
      RootPairing.isWeylInvariant_weylCharacter pkg.datum pkg.base lam,
      RootPairing.weylDenominator_mul_weylCharacter pkg.datum pkg.base lam,
      fun hdom ↦ RootPairing.weightAugmentation_weylCharacter_pos_of_mem_dominantChamber
        pkg.datum pkg.base hdom⟩,
    fun k _ m ↦
      ⟨(Matrix.SpecialLinearGroup.typeAOne_demazure_eulerChar_eq_finrank_costandard k m).1,
      Matrix.SpecialLinearGroup.finrank_costandardModule_sl2BorelWeight k m⟩⟩⟩

end DemazureWeyl

/-! ### 4. Concrete Non-Vacuity Witness on `SL_3 / P_I ≅ ℙ²` and `SL_2` -/

section Witnesses

/- **Concrete Parabolic Line-Bundle & Demazure Witness on `SL_3/P_I ≅ ℙ²` (`I = {α₀}`) and
`SL_2`**:
exhibits the fundamental weight `ω₁` and half-sum `ρ₀ = (1, 1)` of `SL_3/P_I ≅ ℙ²`, verifying:
- Picard-lattice exactness `X(P_I) = ker(simpleCorootRestriction)` and surjectivity onto `I → ℤ`;
- `ω₁ ∈ X(P_I)`, strict `P_I`-ampleness of `ω₁` and `2ρ^I`, nefness and non-ampleness of `0`;
- `ω_{G/P_I} = canonicalWeight ∈ X(P_I)` and `2 · steinbergWeight p 1 ρ₀ = (1 - p) · ω_{G/B}`
  for every `p : ℕ`;
- positivity of `ε(χ_{ω₁})` and `ε(D_{s₀}(e^{2ϖ₁})) = 3` on `SL_2`. -/
example :
    let hA2 : (TauCeti.DynkinType.A 2).Valid := TauCeti.DynkinType.valid_A.mpr (by decide)
    let pkg := SplitReductiveRootDatumPkg.ofDynkinType (.A 2) hA2
    let i0 : Fin (TauCeti.DynkinType.A 2).rank := ⟨0, by rw [TauCeti.DynkinType.rank_A]; decide⟩
    let i1 : Fin (TauCeti.DynkinType.A 2).rank := ⟨1, by rw [TauCeti.DynkinType.rank_A]; decide⟩
    let α₀ : pkg.base.support := ⟨(TauCeti.DynkinType.A 2).simpleIndex hA2 i0,
      (TauCeti.DynkinType.mem_support_simplyConnectedBase (.A 2) hA2).mpr
        (by rw [TauCeti.DynkinType.simpleIndex_val]; exact i0.2)⟩
    let I : Set pkg.base.support := {α₀}
    let ω₁ : Fin (TauCeti.DynkinType.A 2).rank → ℤ := fun j ↦ if j = i1 then 1 else 0
    let ρ₀ : Fin (TauCeti.DynkinType.A 2).rank → ℤ := fun _ ↦ 1
    have := pkg.finite_idx; have := pkg.reduced
    parabolicWeightLattice pkg I = (simpleCorootRestriction pkg I).ker ∧
      Function.Surjective (simpleCorootRestriction pkg I) ∧
      ω₁ ∈ parabolicWeightLattice pkg I ∧
      IsParabolicAmple pkg I ω₁ ∧
      IsParabolicNef pkg I 0 ∧
      ¬ IsParabolicAmple pkg I 0 ∧
      IsParabolicAmple pkg I (twoRhoUnipotent pkg I) ∧
      canonicalWeight pkg I ∈ parabolicWeightLattice pkg I ∧
      (∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1) ∧
      (∀ p : ℕ,
        (2 : ℤ) • steinbergWeight p 1 ρ₀ =
          (1 - (p : ℤ)) • canonicalWeight pkg ∅) ∧
      0 < RootPairing.weightAugmentation (Fin (TauCeti.DynkinType.A 2).rank → ℤ)
        (RootPairing.weylCharacter pkg.datum pkg.base ω₁) ∧
      RootPairing.weightAugmentation (Fin 1 → ℤ)
        ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator
          (TauCeti.DynkinType.typeASimpleIndex 1 (0 : Fin 1))
          (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (2 : ℤ)) 1)) = 3 := by
  intro hA2 pkg i0 i1 α₀ I ω₁ ρ₀ _ _
  let α₁ : pkg.base.support := ⟨(TauCeti.DynkinType.A 2).simpleIndex hA2 i1,
    (TauCeti.DynkinType.mem_support_simplyConnectedBase (.A 2) hA2).mpr
      (by rw [TauCeti.DynkinType.simpleIndex_val]; exact i1.2)⟩
  have hne01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; simp [i0, i1] at this
  have hα0_cor : pkg.datum.coroot' α₀.1 ω₁ = 0 := by
    change ((TauCeti.DynkinType.A 2).simplyConnectedRootDatum hA2).coroot'
      ((TauCeti.DynkinType.A 2).simpleIndex hA2 i0) ω₁ = 0
    rw [TauCeti.DynkinType.coroot'_simpleIndex_apply]
    dsimp only [ω₁]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne01
  have hα1_cor0 : pkg.datum.coroot' α₁.1 0 = 0 := map_zero _
  have hmem : ω₁ ∈ parabolicWeightLattice pkg I := by
    rw [mem_parabolicWeightLattice_iff]
    rintro j rfl
    exact hα0_cor
  have hamp : IsParabolicAmple pkg I ω₁ := by
    refine ⟨hmem, fun j hj ↦ ?_⟩
    set r : Fin (TauCeti.DynkinType.A 2).rank :=
      ((TauCeti.DynkinType.A 2).simpleSupportEquivSimplyConnectedBase hA2).symm j
    have hj_eq : j.1 = (TauCeti.DynkinType.A 2).simpleIndex hA2 r :=
      (TauCeti.DynkinType.simpleIndex_simpleSupportEquivSimplyConnectedBase_symm
        (.A 2) hA2 j).symm
    have hri0 : r ≠ i0 := fun h ↦ by
      apply hj
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      rw [hj_eq, h]
    have hrank : (TauCeti.DynkinType.A 2).rank = 2 := TauCeti.DynkinType.rank_A 2
    have hri1 : r = i1 := Fin.ext (by
      have hrlt : r.1 < 2 := Nat.lt_of_lt_of_eq r.2 hrank
      have hne0 : r.1 ≠ 0 := fun h ↦ hri0 (Fin.ext h)
      change r.1 = 1
      omega)
    change ((TauCeti.DynkinType.A 2).simplyConnectedRootDatum hA2).coroot' j.1 ω₁ > 0
    rw [hj_eq, TauCeti.DynkinType.coroot'_simpleIndex_apply, hri1]
    dsimp only [ω₁]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact zero_lt_one
  have hnef0 : IsParabolicNef pkg I 0 :=
    ⟨zero_mem _, fun _ _ ↦ by rw [map_zero]⟩
  have hnamp0 : ¬ IsParabolicAmple pkg I 0 := by
    intro h0
    have hα1_not : α₁ ∉ I := by
      intro hmem1
      have heq := congrArg (fun p : pkg.base.support ↦ (p.1 : ℕ)) (Set.mem_singleton_iff.mp hmem1)
      simp only [α₁, α₀, TauCeti.DynkinType.simpleIndex_val] at heq
      exact hne01 (Fin.ext heq.symm)
    have hpos := h0.2 α₁ hα1_not
    rw [hα1_cor0] at hpos
    exact lt_irrefl 0 hpos
  have hρ₀ : ∀ i ∈ pkg.base.support, pkg.datum.coroot' i ρ₀ = 1 := by
    intro i hi
    set r : Fin (TauCeti.DynkinType.A 2).rank :=
      ((TauCeti.DynkinType.A 2).simpleSupportEquivSimplyConnectedBase hA2).symm ⟨i, hi⟩
    have hi_eq : i = (TauCeti.DynkinType.A 2).simpleIndex hA2 r :=
      (TauCeti.DynkinType.simpleIndex_simpleSupportEquivSimplyConnectedBase_symm
        (.A 2) hA2 ⟨i, hi⟩).symm
    change ((TauCeti.DynkinType.A 2).simplyConnectedRootDatum hA2).coroot' i ρ₀ = 1
    rw [hi_eq, TauCeti.DynkinType.coroot'_simpleIndex_apply]
  have hsplit : ∀ p : ℕ,
      (2 : ℤ) • steinbergWeight p 1 ρ₀ =
        (1 - (p : ℤ)) • canonicalWeight pkg ∅ :=
    fun p ↦ (steinbergWeight_canonical_splitting_relation pkg p 1 hρ₀).2.2
      (coroot'_sep_ofDynkinType (.A 2) hA2)
  have hdom : ω₁ ∈ RootPairing.dominantChamber pkg.datum pkg.base :=
    ((isParabolicNef_iff_mem_dominantChamber pkg I).mp hamp.isParabolicNef).2
  have hchi : 0 < RootPairing.weightAugmentation (Fin (TauCeti.DynkinType.A 2).rank → ℤ)
      (RootPairing.weylCharacter pkg.datum pkg.base ω₁) := by
    have := pkg.finite_idx; have := pkg.reduced
    exact RootPairing.weightAugmentation_weylCharacter_pos_of_mem_dominantChamber
      pkg.datum pkg.base hdom
  have hsl2 : RootPairing.weightAugmentation (Fin 1 → ℤ)
      ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator
        (TauCeti.DynkinType.typeASimpleIndex 1 (0 : Fin 1))
        (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (2 : ℤ)) 1)) = 3 := by
    simpa using Matrix.SpecialLinearGroup.typeAOne_demazure_eulerChar (2 : ℤ)
  exact ⟨parabolicWeightLattice_eq_ker_simpleCorootRestriction pkg I,
    surjective_simpleCorootRestriction_ofDynkinType (.A 2) hA2 I,
    hmem, hamp, hnef0, hnamp0, isParabolicAmple_twoRhoUnipotent pkg I,
    canonicalWeight_mem_parabolicWeightLattice pkg I, hρ₀, hsplit, hchi, hsl2⟩

end Witnesses

end PaperLib.LinearAlgebra.Flag
