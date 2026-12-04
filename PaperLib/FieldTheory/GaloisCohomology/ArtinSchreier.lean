/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ProP
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.ZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Projective

import PaperLib.FieldTheory.GaloisCohomology.Additive
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Inflation
import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.FieldTheory.GaloisCohomology.EmbeddingIndependence
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomFp
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Cohomological Artin–Schreier Theory and Characteristic-`p` Cohomological Dimension

Over a field `K` of prime characteristic `p`, `μ_p(K^sep) = 1`
(`TauCeti.subsingleton_kummerCoeff_of_charP`), so Kummer theory at exponent `p` is replaced by the
Artin–Schreier short exact sequence `0 → ZMod p → SeparableClosure K → SeparableClosure K → 0` of
discrete `AbsoluteGaloisGroup K`-modules via `c ↦ (ZMod.cast c : K^sep)` and `wp(x) = x ^ p - x`.
Combining this sequence with continuous additive vanishing yields, under standard Lean axioms:
(1) invariant identification `K ≃+ H⁰(G_K, K^sep)` and `DiscreteShortExact` models; (2) the
root-displacement cocycle, connecting homomorphism `K →+ H¹(G_K, ZMod p)`, `𝔽_p`-linear cokernel
isomorphisms onto `H¹`, continuous characters, and `cohomFp`, restriction naturality, and
`IsArtinSchreierClosed` criteria; and (3) higher `𝔽_p`-cohomology vanishing on closed subgroups of
`G_K`, the Witt–Serre bound `cd_p(G_K) ≤ 1`, projectivity of `G_K(p)`, and the
`cd_p(G_K(p)) ∈ {0, 1}` dichotomy.

## Main definitions

* `PaperLib.FieldTheory.GaloisCohomology.baseFieldEquivForcedDiscreteInvariants`: canonical
  additive isomorphism `K ≃+ H0 (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K))`.
* `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCoeffIncl`,
  `PaperLib.FieldTheory.GaloisCohomology.artinSchreierSepEnd`: the equivariant prime-field
  inclusion and Artin–Schreier endomorphism on `ForcedDiscrete (SeparableClosure K)`.
* `PaperLib.FieldTheory.GaloisCohomology.artinSchreierShortExact`: the Artin–Schreier short
  exact sequence of discrete `AbsoluteGaloisGroup K`-modules for any trivial `G_K`-action on
  `ZMod p`.
* `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycle`,
  `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycleClass`: the root-displacement
  `1`-cocycle `g ↦ g θ - θ` and its root-independent class in `H1 (AbsoluteGaloisGroup K) (ZMod p)`.
* `PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap`,
  `PaperLib.FieldTheory.GaloisCohomology.artinSchreierClassMap`: the connecting homomorphism
  `K →+ H1 (AbsoluteGaloisGroup K) (ZMod p)` and its quotient descent from
  `Field.ArtinSchreierCoker K p`.
* `PaperLib.FieldTheory.GaloisCohomology.artinSchreierIso`,
  `PaperLib.FieldTheory.GaloisCohomology.artinSchreierContinuousDualIso`,
  `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCohomFpIso`: canonical `ZMod p`-linear
  isomorphisms identifying `Field.ArtinSchreierCoker K p` with
  `H1 (AbsoluteGaloisGroup K) (ZMod p)`, `continuousZModDual p (AbsoluteGaloisGroup K)`, and
  `cohomFp p (AbsoluteGaloisGroup K) 1`.

## Main results

All public declarations live in namespace `PaperLib.FieldTheory.GaloisCohomology`:

* `map_pow_sub_eq_algebraMap`, `explicitMap1_artinSchreierMap`,
  `explicitMap1_artinSchreierIso`, `explicitMap1_absoluteGaloisGroupMap_zmod_eq`:
  root transport, restriction naturality, and embedding independence along characteristic-`p`
  field extensions.
* `isArtinSchreierClosed_iff_subsingleton_artinSchreierCoker`,
  `isArtinSchreierClosed_iff_subsingleton_H1`,
  `isArtinSchreierClosed_iff_subsingleton_cohomFp_one`:
  cohomological characterizations of Artin–Schreier closed fields.
* `subsingleton_cohomFp_succ_succ_of_charP_of_isClosed`,
  `subsingleton_cohomFp_succ_succ_absoluteGaloisGroup_of_charP`,
  `subsingleton_cohomFp_succ_succ_fieldAbsoluteGaloisGroup_of_charP`:
  vanishing of `H^{n+2}_cont(H, 𝔽_p)` for closed subgroups `H ≤ G_K` and for `G_K`.
* `cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP`,
  `cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_le_one_of_charP`:
  the Witt–Serre bound `cd_p(G_K) ≤ 1`.
* `cohomologicalDimensionAt_absoluteGaloisGroupProP_le_one_of_charP`,
  `isProjective_absoluteGaloisGroupProP_of_charP`,
  `cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_zero_iff`,
  `cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_zero_iff_subsingleton`,
  `cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_one_iff`:
  pro-`p` cohomological dimension, projectivity, and the `{0, 1}` Artin–Schreier closedness
  dichotomy for `G_K(p)`.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), 2nd ed., Hermann, Paris, Ch. X, §3, MR354618.
* [J.-P. Serre, *Galois Cohomology*] (1997), Springer-Verlag, Berlin, Ch. II, §2.2, Proposition 3.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. VI, §6,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
-/

public section

namespace PaperLib.FieldTheory.GaloisCohomology

open CategoryTheory Polynomial TauCeti ContCohomology

universe u v w

-- Preferring the ring path keeps a single `AddCommGroup` structure on `ZMod p` matching `H1.ZMod`.
attribute [local instance 2000] Ring.toAddCommGroup

/-! ### 1. Galois Invariants and the Artin–Schreier Short Exact Sequence -/

section Invariants

variable (K : Type u) [Field K]

/-- An element of `ForcedDiscrete (SeparableClosure K)` is fixed by `AbsoluteGaloisGroup K` iff it
lies in the image of `algebraMap K (SeparableClosure K)`. -/
theorem mem_H0_forcedDiscrete_separableClosure_iff {x : ForcedDiscrete (SeparableClosure K)} :
    x ∈ H0 (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K)) ↔
      ∃ a : K, ForcedDiscrete.addEquiv (SeparableClosure K)
        (algebraMap K (SeparableClosure K) a) = x := by
  rw [FixedPoints.mem_addSubgroup]
  obtain ⟨y, rfl⟩ := (ForcedDiscrete.addEquiv (SeparableClosure K)).surjective x
  refine ⟨fun hy ↦ ?_, fun ⟨a, ha⟩ σ ↦ ?_⟩
  · have hfix : ∀ σ : AbsoluteGaloisGroup K, σ y = y := fun σ ↦
      (ForcedDiscrete.addEquiv (SeparableClosure K)).injective
        ((ForcedDiscrete.smul_addEquiv σ y).symm.trans (hy σ))
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2 hfix
    exact ⟨a, congrArg (ForcedDiscrete.addEquiv (SeparableClosure K)) ha⟩
  · rw [← ha, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def, AlgEquiv.commutes]

/-- Canonical additive isomorphism `K ≃+ H⁰(G_K, K^sep)` identifying the base field `K` with the
`AbsoluteGaloisGroup K`-invariants of `ForcedDiscrete (SeparableClosure K)`. -/
noncomputable def baseFieldEquivForcedDiscreteInvariants :
    K ≃+ H0 (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K)) :=
  AddEquiv.ofBijective
    (((ForcedDiscrete.addEquiv (SeparableClosure K)).toAddMonoidHom.comp
      (algebraMap K (SeparableClosure K)).toAddMonoidHom).codRestrict _
        fun a ↦ (mem_H0_forcedDiscrete_separableClosure_iff K).2 ⟨a, rfl⟩)
    ⟨fun a b h ↦ (algebraMap K (SeparableClosure K)).injective <|
        (ForcedDiscrete.addEquiv (SeparableClosure K)).injective <| congrArg Subtype.val h,
      fun u ↦ by
        obtain ⟨a, ha⟩ := (mem_H0_forcedDiscrete_separableClosure_iff K).1 u.2
        exact ⟨a, Subtype.ext ha⟩⟩

/-- Explicit subtype formula for
`PaperLib.FieldTheory.GaloisCohomology.baseFieldEquivForcedDiscreteInvariants`. -/
theorem baseFieldEquivForcedDiscreteInvariants_def (a : K) :
    baseFieldEquivForcedDiscreteInvariants K a =
      ⟨ForcedDiscrete.addEquiv (SeparableClosure K) (algebraMap K (SeparableClosure K) a),
        (mem_H0_forcedDiscrete_separableClosure_iff K).2 ⟨a, rfl⟩⟩ := (rfl)

/-- Underlying element of
`PaperLib.FieldTheory.GaloisCohomology.baseFieldEquivForcedDiscreteInvariants K a`. -/
@[simp, grind =] theorem coe_baseFieldEquivForcedDiscreteInvariants (a : K) :
    (baseFieldEquivForcedDiscreteInvariants K a : ForcedDiscrete (SeparableClosure K)) =
      ForcedDiscrete.addEquiv (SeparableClosure K) (algebraMap K (SeparableClosure K) a) := (rfl)

/-- Inverse of `PaperLib.FieldTheory.GaloisCohomology.baseFieldEquivForcedDiscreteInvariants` on
the image of `a : K`. -/
@[simp, grind =] theorem baseFieldEquivForcedDiscreteInvariants_symm_mk (a : K) (ha) :
    (baseFieldEquivForcedDiscreteInvariants K).symm
      ⟨ForcedDiscrete.addEquiv (SeparableClosure K) (algebraMap K (SeparableClosure K) a), ha⟩ =
      a := by
  apply (baseFieldEquivForcedDiscreteInvariants K).injective; ext; simp

end Invariants

section Sequence

variable (K : Type u) [Field K] (p : ℕ) [CharP K p]

/-- The `AbsoluteGaloisGroup K`-equivariant prime-field additive inclusion
`ZMod p →+ ForcedDiscrete (SeparableClosure K)` sending `c` to
`ForcedDiscrete.addEquiv (SeparableClosure K) (ZMod.cast c)`. -/
noncomputable def artinSchreierCoeffIncl : ZMod p →+ ForcedDiscrete (SeparableClosure K) :=
  (ForcedDiscrete.addEquiv (SeparableClosure K)).toAddMonoidHom.comp
    (ZMod.castHom dvd_rfl (SeparableClosure K)).toAddMonoidHom

/-- Explicit evaluation of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCoeffIncl` via
`ZMod.cast`. -/
theorem artinSchreierCoeffIncl_def (c : ZMod p) :
    artinSchreierCoeffIncl K p c =
      ForcedDiscrete.addEquiv (SeparableClosure K) (ZMod.cast c : SeparableClosure K) := by
  change ForcedDiscrete.addEquiv (SeparableClosure K)
      (ZMod.castHom dvd_rfl (SeparableClosure K) c) =
    ForcedDiscrete.addEquiv (SeparableClosure K) (ZMod.cast c : SeparableClosure K)
  rw [ZMod.castHom_apply]

/-- Unwrapping `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCoeffIncl` recovers the
prime-field cast `ZMod.cast c`. -/
@[simp, grind =] theorem symm_addEquiv_artinSchreierCoeffIncl (c : ZMod p) :
    (ForcedDiscrete.addEquiv (SeparableClosure K)).symm (artinSchreierCoeffIncl K p c) =
      (ZMod.cast c : SeparableClosure K) := by
  rw [artinSchreierCoeffIncl_def, AddEquiv.symm_apply_apply]

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCoeffIncl` is
`AbsoluteGaloisGroup K`-equivariant for the trivial action on `ZMod p`. -/
@[simp, grind =]
theorem smul_artinSchreierCoeffIncl (g : AbsoluteGaloisGroup K) (c : ZMod p) :
    g • artinSchreierCoeffIncl K p c = artinSchreierCoeffIncl K p c := by
  rw [artinSchreierCoeffIncl_def, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def]
  exact congrArg (ForcedDiscrete.addEquiv (SeparableClosure K))
    (RingHom.map_zmodCast (g : SeparableClosure K →+* SeparableClosure K) c)

/-- Equivariance of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCoeffIncl` in
`DiscreteShortExact` orientation, for any trivial `AbsoluteGaloisGroup K`-action on `ZMod p`. -/
theorem artinSchreierCoeffIncl_equivariant
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c)
    (g : AbsoluteGaloisGroup K) (c : ZMod p) :
    artinSchreierCoeffIncl K p (g • c) = g • artinSchreierCoeffIncl K p c := by
  rw [htriv, smul_artinSchreierCoeffIncl]

/-- In characteristic `p`, `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCoeffIncl` is
injective. -/
theorem artinSchreierCoeffIncl_injective :
    Function.Injective (artinSchreierCoeffIncl K p) :=
  (ForcedDiscrete.addEquiv (SeparableClosure K)).injective.comp
    (ZMod.castHom_injective (SeparableClosure K))

variable [Fact p.Prime]

/-- The Artin–Schreier additive endomorphism `x ↦ x ^ p - x` on the discrete Galois module
`ForcedDiscrete (SeparableClosure K)`. -/
noncomputable def artinSchreierSepEnd :
    ForcedDiscrete (SeparableClosure K) →+ ForcedDiscrete (SeparableClosure K) :=
  (ForcedDiscrete.addEquiv (SeparableClosure K)).toAddMonoidHom.comp
    ((ExpChar.artinSchreierHom (SeparableClosure K) p).comp
      (ForcedDiscrete.addEquiv (SeparableClosure K)).symm.toAddMonoidHom)

/-- Explicit formula for `PaperLib.FieldTheory.GaloisCohomology.artinSchreierSepEnd` via
`ExpChar.artinSchreierHom`. -/
theorem artinSchreierSepEnd_def (x : ForcedDiscrete (SeparableClosure K)) :
    artinSchreierSepEnd K p x =
      ForcedDiscrete.addEquiv (SeparableClosure K)
        (ExpChar.artinSchreierHom (SeparableClosure K) p
          ((ForcedDiscrete.addEquiv (SeparableClosure K)).symm x)) := (rfl)

/-- Unwrapping `PaperLib.FieldTheory.GaloisCohomology.artinSchreierSepEnd` evaluates as
`x ^ p - x` in `SeparableClosure K`. -/
@[simp, grind =]
theorem symm_addEquiv_artinSchreierSepEnd (x : ForcedDiscrete (SeparableClosure K)) :
    (ForcedDiscrete.addEquiv (SeparableClosure K)).symm (artinSchreierSepEnd K p x) =
      ((ForcedDiscrete.addEquiv (SeparableClosure K)).symm x) ^ p -
        (ForcedDiscrete.addEquiv (SeparableClosure K)).symm x := (rfl)

/-- Evaluation of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierSepEnd` on
`ForcedDiscrete.addEquiv (SeparableClosure K) x`. Not `@[simp]` because `ForcedDiscrete.addEquiv`
is `@[expose]`-reducible to `AddEquiv.refl`. -/
theorem artinSchreierSepEnd_addEquiv (x : SeparableClosure K) :
    artinSchreierSepEnd K p (ForcedDiscrete.addEquiv (SeparableClosure K) x) =
      ForcedDiscrete.addEquiv (SeparableClosure K) (x ^ p - x) :=
  (ForcedDiscrete.addEquiv (SeparableClosure K)).symm.injective (by simp)

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierSepEnd` commutes with the Galois action of
`AbsoluteGaloisGroup K`. -/
@[simp, grind =] theorem artinSchreierSepEnd_equivariant (g : AbsoluteGaloisGroup K)
    (x : ForcedDiscrete (SeparableClosure K)) :
    artinSchreierSepEnd K p (g • x) = g • artinSchreierSepEnd K p x := by
  obtain ⟨y, rfl⟩ := (ForcedDiscrete.addEquiv (SeparableClosure K)).surjective x
  rw [ForcedDiscrete.smul_addEquiv, artinSchreierSepEnd_addEquiv, artinSchreierSepEnd_addEquiv,
    ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def, AlgEquiv.smul_def]
  congr 1; rw [map_sub, map_pow]

/-- The Artin–Schreier endomorphism `PaperLib.FieldTheory.GaloisCohomology.artinSchreierSepEnd`
is surjective on `SeparableClosure K` because `X ^ p - X - C u` is separable in
characteristic `p`. -/
theorem artinSchreierSepEnd_surjective :
    Function.Surjective (artinSchreierSepEnd K p) := fun y ↦ by
  let u : SeparableClosure K := (ForcedDiscrete.addEquiv (SeparableClosure K)).symm y
  obtain ⟨θ, hθ⟩ :=
    (Field.isArtinSchreierClosed_iff_surjective_artinSchreierHom (SeparableClosure K) p).mp
      (Field.IsArtinSchreierClosed.of_isSepClosed (SeparableClosure K)) u
  exact ⟨ForcedDiscrete.addEquiv (SeparableClosure K) θ,
    (ForcedDiscrete.addEquiv (SeparableClosure K)).symm.injective (by simpa [u] using hθ)⟩

/-- Exactness in the middle of the Artin–Schreier sequence: `x ^ p - x = 0` in `SeparableClosure K`
if and only if `x` lies in the prime subfield `ZMod p`. -/
theorem artinSchreierSequence_exact :
    Function.Exact (artinSchreierCoeffIncl K p) (artinSchreierSepEnd K p) := fun x ↦ by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let y : SeparableClosure K := (ForcedDiscrete.addEquiv (SeparableClosure K)).symm x
    have hy0 : ExpChar.iterateArtinSchreierHom (SeparableClosure K) p 1 y = 0 := by
      rw [ExpChar.iterateArtinSchreierHom_one, ExpChar.artinSchreierHom_apply]
      simpa [y] using congrArg (ForcedDiscrete.addEquiv (SeparableClosure K)).symm hx
    rw [ExpChar.iterateArtinSchreierHom_eq_zero_iff,
      ExpChar.frobeniusFixedSubring_one_eq_range_castHom (SeparableClosure K) p] at hy0
    obtain ⟨c, hc⟩ := hy0
    exact ⟨c, (ForcedDiscrete.addEquiv (SeparableClosure K)).symm.injective <| by
      rw [symm_addEquiv_artinSchreierCoeffIncl, ← ZMod.castHom_apply (h := dvd_rfl), hc]⟩
  · rintro ⟨c, rfl⟩
    apply (ForcedDiscrete.addEquiv (SeparableClosure K)).symm.injective
    rw [symm_addEquiv_artinSchreierSepEnd, symm_addEquiv_artinSchreierCoeffIncl, map_zero]
    have hmem : (ZMod.cast c : SeparableClosure K) ∈
        TauCeti.frobeniusFixedSubring (SeparableClosure K) p 1 := by
      rw [ExpChar.frobeniusFixedSubring_one_eq_range_castHom]; exact ⟨c, ZMod.castHom_apply c⟩
    have hpow : (ZMod.cast c : SeparableClosure K) ^ p = (ZMod.cast c : SeparableClosure K) := by
      simpa using TauCeti.mem_frobeniusFixedSubring.mp hmem
    rw [hpow, sub_self]

section ShortExact

variable [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
  (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c)

/-- **The Artin–Schreier short exact sequence**
`0 → ZMod p → SeparableClosure K → SeparableClosure K → 0` of discrete
`AbsoluteGaloisGroup K`-modules over a field `K` of prime characteristic `p`, for any trivial
`AbsoluteGaloisGroup K`-action on `ZMod p`. -/
noncomputable def artinSchreierShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup K) (ZMod p)
      (ForcedDiscrete (SeparableClosure K)) (ForcedDiscrete (SeparableClosure K)) where
  incl := artinSchreierCoeffIncl K p
  proj := artinSchreierSepEnd K p
  incl_equivariant := artinSchreierCoeffIncl_equivariant K p htriv
  proj_equivariant := artinSchreierSepEnd_equivariant K p
  incl_injective := artinSchreierCoeffIncl_injective K p
  proj_surjective := artinSchreierSepEnd_surjective K p
  exact := artinSchreierSequence_exact K p

/-- The inclusion map of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierShortExact` is
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierCoeffIncl`. -/
@[simp] theorem artinSchreierShortExact_incl :
    (artinSchreierShortExact K p htriv).incl = artinSchreierCoeffIncl K p := (rfl)

/-- The projection map of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierShortExact` is
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierSepEnd`. -/
@[simp] theorem artinSchreierShortExact_proj :
    (artinSchreierShortExact K p htriv).proj = artinSchreierSepEnd K p := (rfl)

end ShortExact

private noncomputable def artinSchreierShortExactULift
    [DistribMulAction (AbsoluteGaloisGroup K) (ULift.{u} (ZMod p))]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ULift.{u} (ZMod p)), g • c = c) :
    DiscreteShortExact (AbsoluteGaloisGroup K) (ULift.{u} (ZMod p))
      (ForcedDiscrete (SeparableClosure K)) (ForcedDiscrete (SeparableClosure K)) where
  incl := (artinSchreierCoeffIncl K p).comp AddEquiv.ulift.toAddMonoidHom
  proj := artinSchreierSepEnd K p
  incl_equivariant g c := by
    rw [htriv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, smul_artinSchreierCoeffIncl]
  proj_equivariant := artinSchreierSepEnd_equivariant K p
  incl_injective := (artinSchreierCoeffIncl_injective K p).comp ULift.down_injective
  proj_surjective := artinSchreierSepEnd_surjective K p
  exact x := by
    rw [artinSchreierSequence_exact K p x]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨ULift.up c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c.down, hc⟩⟩

end Sequence

/-! ### 2. The Cohomological Artin–Schreier Isomorphism and Restriction Functoriality -/

section CocycleAndIso

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {a : K} {θ θ' : SeparableClosure K}

/-- **The Artin–Schreier cocycle** `κ_θ : AbsoluteGaloisGroup K → ZMod p` attached to a root
`θ ∈ SeparableClosure K` of `θ ^ p - θ = a`, characterized by
`(ZMod.cast (κ_θ g) : K^sep) = g θ - θ`. -/
noncomputable def artinSchreierCocycle
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    AbsoluteGaloisGroup K → ZMod p :=
  fun g ↦ Multiplicative.toAdd (TauCeti.ArtinSchreier.translationHom hθ g)

/-- Definitional formula for `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycle`. -/
theorem artinSchreierCocycle_def (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a)
    (g : AbsoluteGaloisGroup K) : artinSchreierCocycle hθ g =
      Multiplicative.toAdd (TauCeti.ArtinSchreier.translationHom hθ g) := (rfl)

/-- Prime-field cast identity `(ZMod.cast (artinSchreierCocycle hθ g) : K^sep) = g θ - θ`. -/
@[simp, grind =] theorem zmodCast_artinSchreierCocycle
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) (g : AbsoluteGaloisGroup K) :
    (ZMod.cast (artinSchreierCocycle hθ g) : SeparableClosure K) = g θ - θ := by
  rw [artinSchreierCocycle_def, eq_sub_iff_add_eq',
    ← TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom hθ g]

/-- Applying `artinSchreierCoeffIncl` to `artinSchreierCocycle hθ` yields the coboundary `d⁰ θ` in
`ForcedDiscrete (SeparableClosure K)`. -/
theorem artinSchreierCoeffIncl_artinSchreierCocycle
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) (g : AbsoluteGaloisGroup K) :
    artinSchreierCoeffIncl K p (artinSchreierCocycle hθ g) =
      g • ForcedDiscrete.addEquiv (SeparableClosure K) θ -
        ForcedDiscrete.addEquiv (SeparableClosure K) θ := by
  apply (ForcedDiscrete.addEquiv (SeparableClosure K)).symm.injective
  rw [symm_addEquiv_artinSchreierCoeffIncl, zmodCast_artinSchreierCocycle, map_sub,
    ForcedDiscrete.smul_addEquiv, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    AlgEquiv.smul_def]

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycle` sends the identity automorphism
`1` to `0`. -/
@[simp, grind =] theorem artinSchreierCocycle_one
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    artinSchreierCocycle hθ 1 = 0 := by simp [artinSchreierCocycle_def]

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycle` is a homomorphism
`AbsoluteGaloisGroup K → ZMod p`. -/
@[simp, grind =] theorem artinSchreierCocycle_mul
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) (g h : AbsoluteGaloisGroup K) :
    artinSchreierCocycle hθ (g * h) = artinSchreierCocycle hθ g + artinSchreierCocycle hθ h := by
  simp [artinSchreierCocycle_def]

/-- `artinSchreierCocycle hθ g` vanishes if and only if `g` fixes the chosen root `θ`. -/
@[simp, grind =] theorem artinSchreierCocycle_eq_zero_iff
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) (g : AbsoluteGaloisGroup K) :
    artinSchreierCocycle hθ g = 0 ↔ g θ = θ := by
  refine ⟨fun h0 ↦ ?_, fun hfix ↦ ?_⟩
  · have hcast := zmodCast_artinSchreierCocycle hθ g
    rw [h0, ← ZMod.castHom_apply (h := dvd_rfl), map_zero] at hcast
    exact sub_eq_zero.mp hcast.symm
  · apply artinSchreierCoeffIncl_injective K p
    rw [artinSchreierCoeffIncl_artinSchreierCocycle, map_zero, ForcedDiscrete.smul_addEquiv,
      AlgEquiv.smul_def, hfix, sub_self]

/-- Because `AbsoluteGaloisGroup K` fixes `ZMod p`, the Artin–Schreier cocycle itself is
independent of the chosen root of `X ^ p - X - C a`. -/
theorem artinSchreierCocycle_congr
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a)
    (hθ' : θ' ^ p - θ' = algebraMap K (SeparableClosure K) a) :
    artinSchreierCocycle hθ = artinSchreierCocycle hθ' := by
  funext g
  simp only [artinSchreierCocycle_def, TauCeti.ArtinSchreier.translationHom_eq_of_same_u hθ hθ']

/-- Every `a : K` admits an Artin–Schreier root `θ ∈ SeparableClosure K` with `θ ^ p - θ = a`. -/
theorem exists_pow_sub_eq_algebraMap_separableClosure (a : K) :
    ∃ θ : SeparableClosure K, θ ^ p - θ = algebraMap K (SeparableClosure K) a :=
  (Field.isArtinSchreierClosed_iff_surjective_artinSchreierHom (SeparableClosure K) p).mp
    (Field.IsArtinSchreierClosed.of_isSepClosed (SeparableClosure K))
    (algebraMap K (SeparableClosure K) a)

/-- **The Artin–Schreier displacement `g ↦ g θ - θ` is a continuous `1`-cocycle** with values in
`ZMod p`, for any trivial `AbsoluteGaloisGroup K`-action on `ZMod p`. -/
theorem artinSchreierCocycle_mem_Z1
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c)
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    artinSchreierCocycle hθ ∈ Z1 (AbsoluteGaloisGroup K) (ZMod p) :=
  ContCohomology.mem_Z1_of_injective_comp_eq_d0
    (artinSchreierCoeffIncl_injective K p)
    (artinSchreierCoeffIncl_equivariant K p htriv)
    (artinSchreierCoeffIncl_artinSchreierCocycle hθ)

/-- On `G_K`-invariants, the projection of
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierShortExact` corresponds via
`PaperLib.FieldTheory.GaloisCohomology.baseFieldEquivForcedDiscreteInvariants` to the
base-field Artin–Schreier operator `ExpChar.artinSchreierHom K p`. -/
theorem explicitCoeff0_baseFieldEquivForcedDiscreteInvariants
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c) (x : K) :
    explicitCoeff0 (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K))
        (artinSchreierShortExact K p htriv).projDistribMulActionHom
        (baseFieldEquivForcedDiscreteInvariants K x) =
      baseFieldEquivForcedDiscreteInvariants K (ExpChar.artinSchreierHom K p x) := by
  apply Subtype.ext
  rw [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
    artinSchreierShortExact_proj, coe_baseFieldEquivForcedDiscreteInvariants,
    coe_baseFieldEquivForcedDiscreteInvariants, artinSchreierSepEnd_addEquiv]
  congr 1; rw [ExpChar.artinSchreierHom_apply, map_sub, map_pow]

section ExplicitAction

variable [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
  [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p)]
  (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c)

include htriv

/-- The cohomology class in `H¹(G_K, ZMod p)` of
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycle hθ`. -/
noncomputable def artinSchreierCocycleClass
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    H1 (AbsoluteGaloisGroup K) (ZMod p) :=
  H1pi (AbsoluteGaloisGroup K) (ZMod p)
    ⟨artinSchreierCocycle hθ, artinSchreierCocycle_mem_Z1 htriv hθ⟩

/-- Definitional equation for `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycleClass`. -/
theorem artinSchreierCocycleClass_def (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    artinSchreierCocycleClass htriv hθ = H1pi (AbsoluteGaloisGroup K) (ZMod p)
      ⟨artinSchreierCocycle hθ, artinSchreierCocycle_mem_Z1 htriv hθ⟩ := (rfl)

/-- **Root-choice independence of**
**`PaperLib.FieldTheory.GaloisCohomology.artinSchreierCocycleClass`**: any two roots `θ, θ'` of
`X ^ p - X - C a` in `SeparableClosure K` define the same class in `H¹(G_K, ZMod p)`. -/
theorem artinSchreierCocycleClass_congr
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a)
    (hθ' : θ' ^ p - θ' = algebraMap K (SeparableClosure K) a) :
    artinSchreierCocycleClass htriv hθ = artinSchreierCocycleClass htriv hθ' := by
  rw [artinSchreierCocycleClass_def, artinSchreierCocycleClass_def]
  exact congrArg (H1pi (AbsoluteGaloisGroup K) (ZMod p))
    (Subtype.ext (artinSchreierCocycle_congr hθ hθ'))

variable (K p)

/-- **The cohomological Artin–Schreier map** `δ_AS : K →+ H¹(G_K, ZMod p)`, defined as the
degree-`0` connecting homomorphism of
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierShortExact` composed with the invariant
identification `PaperLib.FieldTheory.GaloisCohomology.baseFieldEquivForcedDiscreteInvariants`. -/
noncomputable def artinSchreierMap : K →+ H1 (AbsoluteGaloisGroup K) (ZMod p) :=
  (artinSchreierShortExact K p htriv).explicitDelta0.comp
    (baseFieldEquivForcedDiscreteInvariants K).toAddMonoidHom

/-- Definitional composition formula for
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap`. -/
theorem artinSchreierMap_def : artinSchreierMap K p htriv =
    (artinSchreierShortExact K p htriv).explicitDelta0.comp
      (baseFieldEquivForcedDiscreteInvariants K).toAddMonoidHom := (rfl)

/-- Evaluation of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap` via
`DiscreteShortExact.explicitDelta0`. -/
theorem artinSchreierMap_apply (a : K) :
    artinSchreierMap K p htriv a =
      (artinSchreierShortExact K p htriv).explicitDelta0
        (baseFieldEquivForcedDiscreteInvariants K a) := (rfl)

variable {K p}

/-- **Explicit cocycle formula for `PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap`**:
for any root `θ ∈ K^sep` of `θ ^ p - θ = a`, `artinSchreierMap K p htriv a` equals
`artinSchreierCocycleClass htriv hθ`. -/
theorem artinSchreierMap_eq_artinSchreierCocycleClass
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    artinSchreierMap K p htriv a = artinSchreierCocycleClass htriv hθ := by
  rw [artinSchreierMap_apply]
  refine (artinSchreierShortExact K p htriv).explicitDelta0_apply _
    (b := ForcedDiscrete.addEquiv (SeparableClosure K) θ) ?_
    (artinSchreierCoeffIncl_artinSchreierCocycle hθ)
  rw [artinSchreierShortExact_proj, coe_baseFieldEquivForcedDiscreteInvariants,
    artinSchreierSepEnd_addEquiv, hθ]

/-- **Kernel of the Artin–Schreier map**: `(artinSchreierMap K p htriv).ker` is the Artin–Schreier
image `wp(K) = (ExpChar.artinSchreierHom K p).range`. -/
theorem ker_artinSchreierMap :
    (artinSchreierMap K p htriv).ker = (ExpChar.artinSchreierHom K p).range :=
  (artinSchreierShortExact K p htriv).ker_explicitDelta0_comp
    (baseFieldEquivForcedDiscreteInvariants K).injective
    (baseFieldEquivForcedDiscreteInvariants K).surjective
    (explicitCoeff0_baseFieldEquivForcedDiscreteInvariants htriv)

/-- An element `a : K` lies in the kernel of `artinSchreierMap K p htriv` if and only if
`a = x ^ p - x` for some `x : K`. -/
@[grind =] theorem artinSchreierMap_eq_zero_iff (a : K) :
    artinSchreierMap K p htriv a = 0 ↔ ∃ x : K, x ^ p - x = a := by
  rw [← AddMonoidHom.mem_ker, ker_artinSchreierMap, AddMonoidHom.mem_range]
  simp only [ExpChar.artinSchreierHom_apply]

/-- **Surjectivity of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap`**, deduced from
additive Hilbert's Theorem 90 (`TauCeti.subsingleton_H1_forcedDiscrete_separableClosure`). -/
theorem artinSchreierMap_surjective :
    Function.Surjective (artinSchreierMap K p htriv) :=
  (artinSchreierShortExact K p htriv).explicitDelta0_surjective_of_subsingleton.comp
    (baseFieldEquivForcedDiscreteInvariants K).surjective

variable (K p)

/-- Quotient additive homomorphism
`Field.ArtinSchreierCoker K p →+ H1 (AbsoluteGaloisGroup K) (ZMod p)` descended from
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap`. -/
noncomputable def artinSchreierClassMap :
    Field.ArtinSchreierCoker K p →+ H1 (AbsoluteGaloisGroup K) (ZMod p) :=
  QuotientAddGroup.lift (ExpChar.artinSchreierHom K p).range (artinSchreierMap K p htriv)
    (ker_artinSchreierMap htriv).ge

/-- Definitional formula for `PaperLib.FieldTheory.GaloisCohomology.artinSchreierClassMap`. -/
theorem artinSchreierClassMap_def : artinSchreierClassMap K p htriv =
    QuotientAddGroup.lift (ExpChar.artinSchreierHom K p).range (artinSchreierMap K p htriv)
      (ker_artinSchreierMap htriv).ge := (rfl)

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierClassMap` evaluated on a cokernel class
agrees with `PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap`. -/
@[simp, grind =] theorem artinSchreierClassMap_mk (a : K) :
    artinSchreierClassMap K p htriv (Field.artinSchreierCokerMk K p a) =
      artinSchreierMap K p htriv a := (rfl)

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierClassMap` is injective because
`ker (artinSchreierMap K p htriv) = wp(K)`. -/
theorem artinSchreierClassMap_injective :
    Function.Injective (artinSchreierClassMap K p htriv) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2 (ker_artinSchreierMap htriv).symm

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierClassMap` is bijective. -/
theorem artinSchreierClassMap_bijective :
    Function.Bijective (artinSchreierClassMap K p htriv) :=
  ⟨artinSchreierClassMap_injective K p htriv, fun y ↦ by
    obtain ⟨a, rfl⟩ := artinSchreierMap_surjective htriv y
    exact ⟨Field.artinSchreierCokerMk K p a, rfl⟩⟩

/-- **The cohomological Artin–Schreier isomorphism**
`K / wp(K) ≃ₗ[ZMod p] H¹(G_K, ZMod p)` of `𝔽_p`-vector spaces over a field `K` of prime
characteristic `p`, for any trivial `AbsoluteGaloisGroup K`-action on `ZMod p`. -/
noncomputable def artinSchreierIso :
    Field.ArtinSchreierCoker K p ≃ₗ[ZMod p] H1 (AbsoluteGaloisGroup K) (ZMod p) :=
  LinearEquiv.ofBijective
    ((artinSchreierClassMap K p htriv).toZModLinearMap p)
    (artinSchreierClassMap_bijective K p htriv)

/-- Underlying additive action of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierIso`. -/
theorem artinSchreierIso_apply (x : Field.ArtinSchreierCoker K p) :
    artinSchreierIso K p htriv x = artinSchreierClassMap K p htriv x := (rfl)

/-- `PaperLib.FieldTheory.GaloisCohomology.artinSchreierIso` sends a cokernel class
`Field.artinSchreierCokerMk K p a` to
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap K p htriv a`. -/
@[simp, grind =] theorem artinSchreierIso_mk (a : K) :
    artinSchreierIso K p htriv (Field.artinSchreierCokerMk K p a) =
      artinSchreierMap K p htriv a := (rfl)

/-- Inverse of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierIso` on the image of `a : K`
under `PaperLib.FieldTheory.GaloisCohomology.artinSchreierMap`. -/
@[simp, grind =] theorem artinSchreierIso_symm_artinSchreierMap (a : K) :
    (artinSchreierIso K p htriv).symm (artinSchreierMap K p htriv a) =
      Field.artinSchreierCokerMk K p a :=
  (artinSchreierIso K p htriv).symm_apply_eq.2 (artinSchreierIso_mk K p htriv a).symm

end ExplicitAction

variable (K p)

/-- **The continuous-character Artin–Schreier isomorphism**
`K / wp(K) ≃ₗ[ZMod p] Hom_cont(G_K, ZMod p)` identifying `Field.ArtinSchreierCoker K p` with the
continuous `ZMod p`-dual `continuousZModDual p (AbsoluteGaloisGroup K)`. -/
noncomputable def artinSchreierContinuousDualIso :
    Field.ArtinSchreierCoker K p ≃ₗ[ZMod p] continuousZModDual p (AbsoluteGaloisGroup K) :=
  let _ := trivialZModAction p (AbsoluteGaloisGroup K)
  have : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p) := ⟨continuous_snd⟩
  (artinSchreierIso K p fun _ _ ↦ rfl).trans (h1EquivContinuousZModDual fun _ _ ↦ rfl)

section ContinuousDualAPI

variable [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
  [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p)]
  (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c)

/-- Composition formula for
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierContinuousDualIso`, valid for any trivial
`AbsoluteGaloisGroup K`-action on `ZMod p`. -/
theorem artinSchreierContinuousDualIso_def :
    artinSchreierContinuousDualIso K p =
      (artinSchreierIso K p htriv).trans (h1EquivContinuousZModDual htriv) := by
  obtain rfl : ‹DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)› =
      trivialZModAction p (AbsoluteGaloisGroup K) :=
    DistribMulAction.ext (funext fun g ↦ funext fun c ↦ htriv g c)
  rfl

/-- Forward evaluation of
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierContinuousDualIso` through
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierIso`. -/
theorem artinSchreierContinuousDualIso_apply (x : Field.ArtinSchreierCoker K p) :
    artinSchreierContinuousDualIso K p x =
      h1EquivContinuousZModDual htriv (artinSchreierIso K p htriv x) := by
  rw [artinSchreierContinuousDualIso_def K p htriv, LinearEquiv.trans_apply]

/-- Inverse evaluation of
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierContinuousDualIso` through
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierIso`. -/
theorem artinSchreierContinuousDualIso_symm_apply
    (χ : continuousZModDual p (AbsoluteGaloisGroup K)) :
    (artinSchreierContinuousDualIso K p).symm χ =
      (artinSchreierIso K p htriv).symm ((h1EquivContinuousZModDual htriv).symm χ) := by
  rw [artinSchreierContinuousDualIso_def K p htriv, LinearEquiv.symm_trans_apply]

end ContinuousDualAPI

/-- **The canonical-cohomology Artin–Schreier isomorphism**
`K / wp(K) ≃ₗ[ZMod p] cohomFp p (AbsoluteGaloisGroup K) 1` on Mathlib's continuous cohomology with
trivial `𝔽_p`-coefficients. -/
noncomputable def artinSchreierCohomFpIso :
    Field.ArtinSchreierCoker K p ≃ₗ[ZMod p] cohomFp p (AbsoluteGaloisGroup K) 1 :=
  (artinSchreierContinuousDualIso K p).trans
    (cohomFpLinearEquivContinuousZModDual p (AbsoluteGaloisGroup K)).symm

/-- Definitional composition formula for
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierCohomFpIso`. -/
theorem artinSchreierCohomFpIso_def : artinSchreierCohomFpIso K p =
    (artinSchreierContinuousDualIso K p).trans
      (cohomFpLinearEquivContinuousZModDual p (AbsoluteGaloisGroup K)).symm := (rfl)

/-- Forward evaluation of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCohomFpIso` via
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierContinuousDualIso`. -/
@[simp, grind =] theorem artinSchreierCohomFpIso_apply (x : Field.ArtinSchreierCoker K p) :
    artinSchreierCohomFpIso K p x =
      (cohomFpLinearEquivContinuousZModDual p (AbsoluteGaloisGroup K)).symm
        (artinSchreierContinuousDualIso K p x) := by
  rw [artinSchreierCohomFpIso, LinearEquiv.trans_apply]

/-- Inverse evaluation of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierCohomFpIso` via
`PaperLib.FieldTheory.GaloisCohomology.artinSchreierContinuousDualIso`. -/
@[simp, grind =]
theorem artinSchreierCohomFpIso_symm_apply (y : cohomFp p (AbsoluteGaloisGroup K) 1) :
    (artinSchreierCohomFpIso K p).symm y =
      (artinSchreierContinuousDualIso K p).symm
        (cohomFpLinearEquivContinuousZModDual p (AbsoluteGaloisGroup K) y) := by
  rw [artinSchreierCohomFpIso, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]

end CocycleAndIso

section BaseChange

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] (p : ℕ)

/-- Transporting an Artin–Schreier root `θ ∈ SeparableClosure K` of `θ ^ p - θ = a` along a
`K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L` produces a root of
`X ^ p - X - C (algebraMap K L a)` in `SeparableClosure L`. -/
theorem map_pow_sub_eq_algebraMap (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {a : K} {θ : SeparableClosure K}
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    τ θ ^ p - τ θ = algebraMap L (SeparableClosure L) (algebraMap K L a) := by
  rw [← map_pow, ← map_sub, hθ, τ.commutes, IsScalarTower.algebraMap_apply K L (SeparableClosure L)]

variable [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
  [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p)]
  [DistribMulAction (AbsoluteGaloisGroup L) (ZMod p)]
  [ContinuousSMul (AbsoluteGaloisGroup L) (ZMod p)]
  (htK : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c)
  (htL : ∀ (g : AbsoluteGaloisGroup L) (c : ZMod p), g • c = c)

/-- **Embedding independence of restriction on `H¹(-, ZMod p)`**: any two `K`-embeddings
`τ, τ' : SeparableClosure K →ₐ[K] SeparableClosure L` induce the same pullback homomorphism
`H1 (AbsoluteGaloisGroup K) (ZMod p) →+ H1 (AbsoluteGaloisGroup L) (ZMod p)`. -/
theorem explicitMap1_absoluteGaloisGroupMap_zmod_eq
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    explicitMap1 (AbsoluteGaloisGroup K) (ZMod p) (AbsoluteGaloisGroup L) (ZMod p)
        (absoluteGaloisGroupMap τ) (AddMonoidHom.id (ZMod p)) continuous_of_discreteTopology
        (fun g c ↦ (htK (absoluteGaloisGroupMap τ g) c).trans (htL g c).symm) =
      explicitMap1 (AbsoluteGaloisGroup K) (ZMod p) (AbsoluteGaloisGroup L) (ZMod p)
        (absoluteGaloisGroupMap τ') (AddMonoidHom.id (ZMod p)) continuous_of_discreteTopology
        (fun g c ↦ (htK (absoluteGaloisGroupMap τ' g) c).trans (htL g c).symm) :=
  explicitMap1_absoluteGaloisGroupMap_eq (fun _ ↦ AddMonoidHom.id (ZMod p))
    (fun τ g c ↦ (htK (absoluteGaloisGroupMap τ g) c).trans (htL g c).symm)
    (fun _ h c ↦ (htK h c).symm) τ τ'

variable [Fact p.Prime] [CharP K p] [CharP L p] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- Pullback on `H¹(-, ZMod p)` along `τ : SeparableClosure K →ₐ[K] SeparableClosure L` sends the
cocycle class of an Artin–Schreier root `θ` to the cocycle class of `τ θ`. -/
theorem explicitMap1_artinSchreierCocycleClass {a : K} {θ : SeparableClosure K}
    (hθ : θ ^ p - θ = algebraMap K (SeparableClosure K) a) :
    explicitMap1 (AbsoluteGaloisGroup K) (ZMod p) (AbsoluteGaloisGroup L) (ZMod p)
        (absoluteGaloisGroupMap τ) (AddMonoidHom.id (ZMod p)) continuous_of_discreteTopology
        (fun g c ↦ (htK (absoluteGaloisGroupMap τ g) c).trans (htL g c).symm)
        (artinSchreierCocycleClass htK hθ) =
      artinSchreierCocycleClass htL (map_pow_sub_eq_algebraMap p τ hθ) := by
  simp only [artinSchreierCocycleClass_def, H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk]
  congr 1; apply Subtype.ext; funext g
  apply (ZMod.castHom dvd_rfl (SeparableClosure L)).injective
  rw [ZMod.castHom_apply, ZMod.castHom_apply, cocyclesMap1_apply, AddMonoidHom.id_apply,
    zmodCast_artinSchreierCocycle (map_pow_sub_eq_algebraMap p τ hθ) g]
  have hcast : (ZMod.cast (artinSchreierCocycle hθ (absoluteGaloisGroupMap τ g)) :
      SeparableClosure L) =
      τ (ZMod.cast (artinSchreierCocycle hθ (absoluteGaloisGroupMap τ g)) :
        SeparableClosure K) := by
    rw [← ZMod.castHom_apply (h := dvd_rfl), ← ZMod.castHom_apply (h := dvd_rfl)]
    exact RingHom.congr_fun
      (Subsingleton.elim (ZMod.castHom dvd_rfl (SeparableClosure L))
        ((τ : SeparableClosure K →+* SeparableClosure L).comp
          (ZMod.castHom dvd_rfl (SeparableClosure K)))) _
  rw [hcast, zmodCast_artinSchreierCocycle, map_sub, absoluteGaloisGroupMap_commutes]

/-- **Restriction functoriality of the Artin–Schreier map**: along any field extension `L / K` in
characteristic `p` and any `K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`,
pullback on `H¹(-, ZMod p)` carries `artinSchreierMap K p htK a` to
`artinSchreierMap L p htL (algebraMap K L a)`. -/
theorem explicitMap1_artinSchreierMap (a : K) :
    explicitMap1 (AbsoluteGaloisGroup K) (ZMod p) (AbsoluteGaloisGroup L) (ZMod p)
        (absoluteGaloisGroupMap τ) (AddMonoidHom.id (ZMod p)) continuous_of_discreteTopology
        (fun g c ↦ (htK (absoluteGaloisGroupMap τ g) c).trans (htL g c).symm)
        (artinSchreierMap K p htK a) =
      artinSchreierMap L p htL (algebraMap K L a) := by
  obtain ⟨θ, hθ⟩ := exists_pow_sub_eq_algebraMap_separableClosure (p := p) a
  rw [artinSchreierMap_eq_artinSchreierCocycleClass htK hθ,
    explicitMap1_artinSchreierCocycleClass p htK htL τ hθ,
    ← artinSchreierMap_eq_artinSchreierCocycleClass htL (map_pow_sub_eq_algebraMap p τ hθ)]

/-- **Restriction naturality of `PaperLib.FieldTheory.GaloisCohomology.artinSchreierIso`** on
`Field.ArtinSchreierCoker`. -/
theorem explicitMap1_artinSchreierIso (x : Field.ArtinSchreierCoker K p) :
    explicitMap1 (AbsoluteGaloisGroup K) (ZMod p) (AbsoluteGaloisGroup L) (ZMod p)
        (absoluteGaloisGroupMap τ) (AddMonoidHom.id (ZMod p)) continuous_of_discreteTopology
        (fun g c ↦ (htK (absoluteGaloisGroupMap τ g) c).trans (htL g c).symm)
        (artinSchreierIso K p htK x) =
      artinSchreierIso L p htL
        (QuotientAddGroup.map (ExpChar.artinSchreierHom K p).range
          (ExpChar.artinSchreierHom L p).range (algebraMap K L).toAddMonoidHom
          (by
            rintro _ ⟨y, rfl⟩
            exact ⟨algebraMap K L y,
              (ExpChar.map_artinSchreierHom (R := K) (S := L) p (algebraMap K L) y).symm⟩) x) := by
  obtain ⟨a, rfl⟩ := Field.artinSchreierCokerMk_surjective K p x
  change explicitMap1 _ _ _ _ _ _ _ _
      (artinSchreierIso K p htK (Field.artinSchreierCokerMk K p a)) =
    artinSchreierIso L p htL (Field.artinSchreierCokerMk L p (algebraMap K L a))
  rw [artinSchreierIso_mk, artinSchreierIso_mk, explicitMap1_artinSchreierMap]

end BaseChange

section ArtinSchreierClosed

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- A field `K` of prime characteristic `p` is Artin–Schreier closed if and only if its
Artin–Schreier cokernel `Field.ArtinSchreierCoker K p` is trivial. -/
theorem isArtinSchreierClosed_iff_subsingleton_artinSchreierCoker :
    Field.IsArtinSchreierClosed K ↔ Subsingleton (Field.ArtinSchreierCoker K p) := by
  rw [Field.isArtinSchreierClosed_iff_surjective_artinSchreierHom K p,
    Field.artinSchreierCoker_def, QuotientAddGroup.subsingleton_iff, AddMonoidHom.range_eq_top]

/-- **Cohomological criterion for Artin–Schreier closedness (`H1` form)**: a field `K` of prime
characteristic `p` is Artin–Schreier closed if and only if `H1 (AbsoluteGaloisGroup K) (ZMod p)` is
a subsingleton, for any trivial `AbsoluteGaloisGroup K`-action on `ZMod p`. -/
theorem isArtinSchreierClosed_iff_subsingleton_H1
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod p)]
    [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (c : ZMod p), g • c = c) :
    Field.IsArtinSchreierClosed K ↔ Subsingleton (H1 (AbsoluteGaloisGroup K) (ZMod p)) := by
  rw [isArtinSchreierClosed_iff_subsingleton_artinSchreierCoker K p]
  exact (artinSchreierIso K p htriv).toEquiv.subsingleton_congr

/-- **Cohomological criterion for Artin–Schreier closedness (`cohomFp` form)**: a field `K` of
prime characteristic `p` is Artin–Schreier closed if and only if
`cohomFp p (AbsoluteGaloisGroup K) 1` is a subsingleton. -/
theorem isArtinSchreierClosed_iff_subsingleton_cohomFp_one :
    Field.IsArtinSchreierClosed K ↔ Subsingleton (cohomFp p (AbsoluteGaloisGroup K) 1) := by
  rw [isArtinSchreierClosed_iff_subsingleton_artinSchreierCoker K p]
  exact (artinSchreierCohomFpIso K p).toEquiv.subsingleton_congr

end ArtinSchreierClosed

/-! ### 3. Witt–Serre Characteristic-`p` Cohomological Dimension and Pro-`p` Projectivity -/

section WittSerre

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- For every closed subgroup `H ≤ AbsoluteGaloisGroup K` over a field `K` of prime characteristic
`p` and every `n : ℕ`, the continuous cohomology group `cohomFp p H (n + 2)` in degree `n + 2 ≥ 2`
vanishes. -/
theorem subsingleton_cohomFp_succ_succ_of_charP_of_isClosed
    (H : Subgroup (AbsoluteGaloisGroup K)) (hH : IsClosed (H : Set (AbsoluteGaloisGroup K)))
    (n : ℕ) :
    Subsingleton (cohomFp p H (n + 2)) := by
  let _ := trivialZModAction p (AbsoluteGaloisGroup K)
  have : ContinuousSMul (AbsoluteGaloisGroup K) (ULift.{u} (ZMod p)) := ⟨continuous_snd⟩
  have : ContinuousSMul H (ULift.{u} (ZMod p)) := ⟨continuous_snd⟩
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have : Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ H (ForcedDiscrete (SeparableClosure K)))) :=
    subsingleton_continuousCohomology_succ_forcedDiscrete_of_isClosed K H hH n
  have : Subsingleton (continuousCohomology (n + 2)
      (ofDiscreteModule ℤ H (ForcedDiscrete (SeparableClosure K)))) :=
    subsingleton_continuousCohomology_succ_forcedDiscrete_of_isClosed K H hH (n + 1)
  have : IsIso (((artinSchreierShortExactULift K p fun _ _ ↦ rfl).restrict H).delta (n + 1)) :=
    ((artinSchreierShortExactULift K p fun _ _ ↦ rfl).restrict H).isIso_delta (n + 1)
  have hSub : Subsingleton (continuousCohomology (n + 2)
      (ofDiscreteModule ℤ H (ULift.{u} (ZMod p)))) :=
    (asIso (((artinSchreierShortExactULift K p fun _ _ ↦ rfl).restrict H).delta (n + 1)))
      |>.toContinuousLinearEquiv.toEquiv.symm.subsingleton
  have hcard : Nat.card (ULift.{u} (ZMod p)) = p :=
    (Nat.card_congr Equiv.ulift).trans (Nat.card_zmod p)
  exact (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (ULift.{u} (ZMod p)) hcard (fun _ _ ↦ rfl) (n + 2)).1 hSub

/-- For a field `K` of prime characteristic `p` and every `n : ℕ`,
`cohomFp p (AbsoluteGaloisGroup K) (n + 2)` vanishes. -/
theorem subsingleton_cohomFp_succ_succ_absoluteGaloisGroup_of_charP (n : ℕ) :
    Subsingleton (cohomFp p (AbsoluteGaloisGroup K) (n + 2)) := by
  have := subsingleton_cohomFp_succ_succ_of_charP_of_isClosed K p ⊤ isClosed_univ n
  let eTop : (⊤ : Subgroup (AbsoluteGaloisGroup K)) ≃ₜ* AbsoluteGaloisGroup K :=
    { Subgroup.topEquiv with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact (cohomFpLinearEquiv p eTop (n + 2)).toEquiv.symm.subsingleton

/-- For a field `K` of prime characteristic `p` and every `n : ℕ`,
`cohomFp p (Field.absoluteGaloisGroup K) (n + 2)` vanishes. -/
theorem subsingleton_cohomFp_succ_succ_fieldAbsoluteGaloisGroup_of_charP (n : ℕ) :
    Subsingleton (cohomFp p (Field.absoluteGaloisGroup K) (n + 2)) :=
  have := subsingleton_cohomFp_succ_succ_absoluteGaloisGroup_of_charP K p n
  (cohomFpLinearEquiv p (absoluteGaloisGroupRestrictEquiv K) (n + 2)).toEquiv.subsingleton

/-- **Witt–Serre theorem (`AbsoluteGaloisGroup` form)**: for any field `K` of prime characteristic
`p`, the `p`-cohomological dimension of `AbsoluteGaloisGroup K` satisfies `cd_p(G_K) ≤ 1`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP :
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup K) ≤ 1 := by
  obtain ⟨P, hP⟩ := exists_isProPSylow p (AbsoluteGaloisGroup K)
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  rw [hP.cohomologicalDimensionAt_eq]
  exact_mod_cast (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1).2
    (subsingleton_cohomFp_succ_succ_of_charP_of_isClosed K p P hP.isClosed 0)

/-- **Witt–Serre theorem (`Field.absoluteGaloisGroup` form)**: for any field `K` of prime
characteristic `p`, `cohomologicalDimensionAt p (Field.absoluteGaloisGroup K) ≤ 1`. -/
theorem cohomologicalDimensionAt_fieldAbsoluteGaloisGroup_le_one_of_charP :
    cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup K) ≤ 1 := by
  rw [cohomologicalDimensionAt_congr (absoluteGaloisGroupRestrictEquiv K)]
  exact cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP K p

/-- **Maximal pro-`p` Galois cohomological dimension in characteristic `p`**: for any field `K` of
prime characteristic `p`, `cd_p(G_K(p)) ≤ 1`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroupProP_le_one_of_charP :
    cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) ≤ 1 := by
  have := subsingleton_cohomFp_succ_succ_fieldAbsoluteGaloisGroup_of_charP K p 0
  have : Subsingleton (cohomFp p (absoluteGaloisGroupProP p K) 2) :=
    (inflH2AbsoluteGaloisProP_injective p K).subsingleton
  exact_mod_cast
    ((isProP_absoluteGaloisGroupProP p K).cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1).2
      inferInstance

/-- **Pro-`p` projectivity of `G_K(p)` in characteristic `p`**: for any field `K` of prime
characteristic `p`, the maximal pro-`p` Galois quotient `absoluteGaloisGroupProP p K` is projective
in the category of profinite pro-`p` groups across independent universes. -/
theorem isProjective_absoluteGaloisGroupProP_of_charP :
    IsProjective.{u, v, w} p (absoluteGaloisGroupProP p K) :=
  ((cohomologicalDimensionAt_le_iff p (absoluteGaloisGroupProP p K) 1).1
    (by exact_mod_cast cohomologicalDimensionAt_absoluteGaloisGroupProP_le_one_of_charP K p))
      |>.isProjective

/-- Over a field `K` of prime characteristic `p`, the maximal pro-`p` Galois group `G_K(p)` is
trivial if and only if `K` is Artin–Schreier closed. -/
theorem subsingleton_absoluteGaloisGroupProP_iff :
    Subsingleton (absoluteGaloisGroupProP p K) ↔ Field.IsArtinSchreierClosed K := by
  have hProP := isProP_absoluteGaloisGroupProP p K
  rw [← topologicalGeneratorRank_eq_zero_iff, ← IsProP.rank_cohomFp_one hProP,
    rank_zero_iff (R := ZMod p),
    (inflH1AbsoluteGaloisProP p K).toEquiv.subsingleton_congr,
    (cohomFpLinearEquiv p (absoluteGaloisGroupRestrictEquiv K) 1).toEquiv.subsingleton_congr,
    ← isArtinSchreierClosed_iff_subsingleton_cohomFp_one K p]

/-- **Degree-`0` dichotomy for `cd_p(G_K(p))`**: over a field `K` of prime characteristic `p`,
`cd_p(G_K(p)) = 0` if and only if `K` is Artin–Schreier closed. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_zero_iff :
    cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) = 0 ↔
      Field.IsArtinSchreierClosed K := by
  have hProP := isProP_absoluteGaloisGroupProP p K
  have h0 : cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) = 0 ↔
      cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) ≤ (0 : ℕ) := by simp
  rw [h0, hProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 0,
    (inflH1AbsoluteGaloisProP p K).toEquiv.subsingleton_congr,
    (cohomFpLinearEquiv p (absoluteGaloisGroupRestrictEquiv K) 1).toEquiv.subsingleton_congr,
    ← isArtinSchreierClosed_iff_subsingleton_cohomFp_one K p]

/-- Over a field `K` of prime characteristic `p`, `cd_p(G_K(p)) = 0` if and only if `G_K(p)` is
trivial (`Subsingleton`). -/
theorem cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_zero_iff_subsingleton :
    cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) = 0 ↔
      Subsingleton (absoluteGaloisGroupProP p K) :=
  (cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_zero_iff K p).trans
    (subsingleton_absoluteGaloisGroupProP_iff K p).symm

/-- **Degree-`1` dichotomy for `cd_p(G_K(p))`**: over a field `K` of prime characteristic `p`,
`cd_p(G_K(p)) = 1` if and only if `K` is not Artin–Schreier closed. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_one_iff :
    cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) = 1 ↔
      ¬ Field.IsArtinSchreierClosed K := by
  have hle := cohomologicalDimensionAt_absoluteGaloisGroupProP_le_one_of_charP K p
  rw [← cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_zero_iff K p]
  refine ⟨fun h1 h0 ↦ by simp [h0] at h1, fun hne0 ↦ ?_⟩
  induction h : cohomologicalDimensionAt.{u} p (absoluteGaloisGroupProP p K) using
      ENat.recTopCoe with
  | top => rw [h] at hle; exact absurd (top_le_iff.mp hle) ENat.one_ne_top
  | coe n =>
    rw [h] at hle hne0
    have hn1 : n ≤ 1 := Nat.cast_le.mp hle
    have hn0 : n ≠ 0 := fun hn ↦ hne0 (by simp [hn])
    exact congrArg Nat.cast (by omega : n = 1)

end WittSerre

/-! ### 4. Concrete Examples on `𝔽_p` and `𝔽_p^sep` -/

section Examples

variable (p : ℕ) [Fact p.Prime]

/-- Over the prime field `ZMod p`, `H¹(G_{𝔽_p}, 𝔽_p)` is nontrivial because `ZMod p` is not
Artin–Schreier closed (`1 ∉ wp(𝔽_p)`). -/
theorem nontrivial_cohomFp_one_absoluteGaloisGroup_zmod :
    Nontrivial (cohomFp p (AbsoluteGaloisGroup (ZMod p)) 1) := by
  rw [← not_subsingleton_iff_nontrivial,
    ← isArtinSchreierClosed_iff_subsingleton_cohomFp_one (ZMod p) p]
  exact Field.not_isArtinSchreierClosed_zmod p

/-- Over `ZMod p`, the maximal pro-`p` Galois group satisfies `cd_p(G_{𝔽_p}(p)) = 1`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroupProP_zmod :
    cohomologicalDimensionAt.{0} p (absoluteGaloisGroupProP p (ZMod p)) = 1 :=
  (cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_one_iff (ZMod p) p).2
    (Field.not_isArtinSchreierClosed_zmod p)

/-- Over `ZMod p`, the absolute Galois group satisfies `cd_p(G_{𝔽_p}) = 1`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_zmod :
    cohomologicalDimensionAt.{0} p (AbsoluteGaloisGroup (ZMod p)) = 1 :=
  (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP (ZMod p) p).antisymm
    (le_cohomologicalDimensionAt_of_nontrivial_cohomFp
      (nontrivial_cohomFp_one_absoluteGaloisGroup_zmod p))

/-- Over the separable closure `SeparableClosure (ZMod p)`, `cd_p(G_{𝔽_p^sep}) = 0`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_separableClosure_zmod :
    cohomologicalDimensionAt.{0} p (AbsoluteGaloisGroup (SeparableClosure (ZMod p))) = 0 := by
  rw [cohomologicalDimensionAt_eq_zero_iff]
  intro M _ _ _ _ _ _ i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  infer_instance

/-- Over `SeparableClosure (ZMod p)`, the maximal pro-`p` Galois group satisfies
`cd_p(G_{𝔽_p^sep}(p)) = 0`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroupProP_separableClosure_zmod :
    cohomologicalDimensionAt.{0} p (absoluteGaloisGroupProP p (SeparableClosure (ZMod p))) = 0 :=
  (cohomologicalDimensionAt_absoluteGaloisGroupProP_eq_zero_iff (SeparableClosure (ZMod p)) p).2
    (Field.IsArtinSchreierClosed.of_isSepClosed (SeparableClosure (ZMod p)))

end Examples

end PaperLib.FieldTheory.GaloisCohomology
