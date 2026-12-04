/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Selmer.Cocycle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Sah's Lemma, Central Endomorphisms, and Invertible Scalar Homotheties in `H¹(G, M)`

This module formalizes Sah's lemma (following Rubin, *Euler Systems*, 2000, Lemma B.3.1) for
inhomogeneous 1-cocycles and degree-one algebraic and continuous cohomology (`FirstCohomology G M`
and `TauCeti.ContCohomology.H1 G M`) of a monoid or group `G` acting distributively on an additive
commutative group `M`.

We construct the central action `centralSmulCocycle` on `oneCocycleAddSubgroup G M` and its induced
endomorphisms `sahCentralEndomorphism` and `sahCentralLinearEndomorphism` on `FirstCohomology G M`,
establish Sah's coboundary identity `z • c g - c g = principalOneCoboundary G (c z) g` whenever `g`
and `z` commute, deduce that every central element acts as the identity on `FirstCohomology G M`,
and prove the vanishing of `FirstCohomology G M` and `TauCeti.ContCohomology.H1 G M` under bijective
central shift maps `m ↦ z • m - m` as well as under invertible central scalar homotheties
`HasInvertibleCentralHomothety R G M`. We then establish contragredient dual preservation, odd-prime
`ZMod (p ^ k)` specializations for unit groups and general linear groups, and sharpness
counterexamples at `p = 2` on `ZMod 4` and for a non-central involution on `Equiv.Perm (Fin 3)`.

## Main declarations

* `IsOneCocycle.centralSmul`, `centralSmul_principalOneCoboundary`, `centralSmulCocycle`,
  `coe_centralSmulCocycle_apply`, `centralSmulCocycle_apply_apply`,
  `centralSmulCocycle_coboundaryToOneCocycleHom`, `centralSmulCocycleLinearMap`,
  `coe_centralSmulCocycleLinearMap_apply`: action of `z ∈ Submonoid.center G` on 1-cocycles and
  principal 1-coboundaries.
* `IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_commute`,
  `IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_mem_center`,
  `IsOneCocycle.fun_smul_sub_self_eq_principalOneCoboundary_of_mem_center`,
  `centralSmulCocycle_sub_self_eq_coboundaryToOneCocycleHom`: Sah's cocycle identity
  `z • c g - c g = principalOneCoboundary G (c z) g`.
* `sahCentralEndomorphism`, `sahCentralEndomorphism_apply`,
  `firstCohomologyMk_centralSmulCocycle`, `sahCentralEndomorphism_eq_id`,
  `sahCentralEndomorphism_eq_addMonoidHom_id`, `sahCentralEndomorphism_sub_id_apply`,
  `sahCentralLinearEndomorphism`, `sahCentralLinearEndomorphism_toAddMonoidHom`,
  `sahCentralLinearEndomorphism_eq_id`, `sahCentralLinearEndomorphism_eq_linearMap_id`: additive
  and `R`-linear central action endomorphisms on `FirstCohomology G M` and their identity laws.
* `HasInvertibleCentralHomothety`, `hasInvertibleCentralHomothety_def`,
  `hasInvertibleCentralHomothety_iff`: existence of `z ∈ Submonoid.center G` and `u : R` with
  `IsUnit (u - 1)` acting as `z • m = u • m` on `M`.
* `IsOneCocycle.eq_principalOneCoboundary_of_central_smul_sub_eq`,
  `IsOneCocycle.eq_principalOneCoboundary_of_central_smul_sub_bijective`,
  `IsOneCocycle.existsUnique_principalOneCoboundary_of_central_smul_sub_bijective`,
  `oneCoboundaryAddSubgroup_eq_oneCocycleAddSubgroup_of_central_smul_sub_bijective`,
  `firstCohomology_eq_zero_of_central_smul_sub_bijective`,
  `subsingleton_firstCohomology_of_central_smul_sub_bijective`,
  `contCohomology_H1_eq_zero_of_central_smul_sub_bijective`,
  `subsingleton_contCohomology_H1_of_central_smul_sub_bijective`,
  `bijective_smul_sub_self_of_isUnit_sub_one`,
  `oneCoboundaryAddSubgroup_eq_oneCocycleAddSubgroup_of_hasInvertibleCentralHomothety`,
  `firstCohomology_eq_zero_of_hasInvertibleCentralHomothety`,
  `subsingleton_firstCohomology_of_hasInvertibleCentralHomothety`,
  `contCohomology_H1_eq_zero_of_hasInvertibleCentralHomothety`,
  `subsingleton_contCohomology_H1_of_hasInvertibleCentralHomothety`: Sah's vanishing theorems for
  `FirstCohomology G M` and `TauCeti.ContCohomology.H1 G M`.
* `isUnit_inv_sub_one_of_isUnit_sub_one`, `inv_smul_eq_unit_inv_smul_of_smul_eq`,
  `hasInvertibleCentralHomothety_of_contragredient`,
  `subsingleton_firstCohomology_of_contragredient`: preservation under contragredient dual actions
  on `M →ₗ[R] D`.
* `isUnit_two_zmod_pow_of_odd_prime`, `isUnit_neg_two_zmod_pow_of_odd_prime`,
  `hasInvertibleCentralHomothety_neg_one_zmod_pow`,
  `subsingleton_firstCohomology_of_central_neg_smul_zmod_pow`,
  `subsingleton_contCohomology_H1_of_central_neg_smul_zmod_pow`,
  `hasInvertibleCentralHomothety_units_zmod_pow`,
  `subsingleton_firstCohomology_units_zmod_pow`, `hasInvertibleCentralHomothety_units_zmod9`,
  `subsingleton_firstCohomology_units_zmod9`,
  `hasInvertibleCentralHomothety_generalLinearGroup_zmod_pow`,
  `subsingleton_firstCohomology_generalLinearGroup_zmod_pow`,
  `hasInvertibleCentralHomothety_generalLinearGroup_fin2_zmod3`,
  `subsingleton_firstCohomology_generalLinearGroup_fin2_zmod3`,
  `hasInvertibleCentralHomothety_linearGeneralLinearGroup_zmod_pow`,
  `subsingleton_firstCohomology_linearGeneralLinearGroup_zmod_pow`: odd-prime `ZMod (p ^ k)`
  specializations and concrete witnesses.
* `not_isUnit_neg_two_zmod_four`, `NegZModFour`, `negZModFourActionHom`,
  `negZModFourGen_mem_center`, `negZModFourGen_smul`,
  `not_hasInvertibleCentralHomothety_zmod_two_neg_zmod_four`, `negZModFourCocycle`,
  `isOneCocycle_negZModFourCocycle`, `negZModFourCocycle_not_mem_oneCoboundaryAddSubgroup`,
  `nontrivial_firstCohomology_zmod_two_neg_zmod_four`, `SignZModThree`,
  `swap_zero_one_not_mem_center_perm_fin3`, `swap_zero_one_smul_signZModThree`,
  `isUnit_neg_two_zmod_three`, `not_hasInvertibleCentralHomothety_perm_fin3_sign_zmod3`,
  `signZModThreeCocycle`, `isOneCocycle_signZModThreeCocycle`,
  `signZModThreeCocycle_not_mem_oneCoboundaryAddSubgroup`,
  `nontrivial_firstCohomology_perm_fin3_sign_zmod3`: sharpness counterexamples.
-/

public section

open NumberTheory

namespace PaperLib.NumberTheory

section SahCocycleIdentity

section Mul

variable {G M : Type*} [Mul G] [AddCommGroup M] [SMul G M]

/-- Sah's inhomogeneous 1-cocycle identity for commuting elements: if `c : G → M` satisfies
`IsOneCocycle G M c` and `Commute g z`, then `z • c g - c g = principalOneCoboundary G (c z) g`. -/
theorem IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_commute {c : G → M}
    (hc : IsOneCocycle G M c) {g z : G} (hgz : Commute g z) :
    z • c g - c g = principalOneCoboundary G (c z) g := by
  have hmul : c g + g • c z = c z + z • c g := by
    rw [← hc g z, ← hc z g, hgz.eq]
  rw [principalOneCoboundary_apply]
  exact sub_eq_sub_iff_add_eq_add.2 (by simpa [add_comm] using hmul.symm)

end Mul

section CenterIdentity

variable {G M : Type*} [Monoid G] [AddCommGroup M] [SMul G M]

/-- Pointwise Sah cocycle identity for a central element `z ∈ Submonoid.center G`:
`z • c g - c g = principalOneCoboundary G (c z) g` for every `g : G`. -/
theorem IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_mem_center {c : G → M}
    (hc : IsOneCocycle G M c) {z : G} (hz : z ∈ Submonoid.center G) (g : G) :
    z • c g - c g = principalOneCoboundary G (c z) g :=
  IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_commute hc
    (Submonoid.mem_center_iff.1 hz g)

/-- Function-level Sah cocycle identity for `z ∈ Submonoid.center G`: the shifted cochain
`g ↦ z • c g - c g` equals the principal 1-coboundary `principalOneCoboundary G (c z)`. -/
theorem IsOneCocycle.fun_smul_sub_self_eq_principalOneCoboundary_of_mem_center {c : G → M}
    (hc : IsOneCocycle G M c) {z : G} (hz : z ∈ Submonoid.center G) :
    (fun g ↦ z • c g - c g) = principalOneCoboundary G (c z) :=
  funext (IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_mem_center hc hz)

end CenterIdentity

end SahCocycleIdentity

section CentralAction

section Additive

variable {G M : Type*} [Monoid G] [AddCommGroup M] [DistribMulAction G M]

/-- Pointwise left action by a central element `z ∈ Submonoid.center G` preserves inhomogeneous
1-cocycles. -/
theorem IsOneCocycle.centralSmul {c : G → M} (hc : IsOneCocycle G M c)
    {z : G} (hz : z ∈ Submonoid.center G) :
    IsOneCocycle G M (fun g ↦ z • c g) := by
  rw [isOneCocycle_iff]
  intro g h
  have hcomm : z * g = g * z := (Submonoid.mem_center_iff.1 hz g).symm
  rw [hc g h, smul_add, ← mul_smul, hcomm, mul_smul]

/-- Pointwise left action by `z ∈ Submonoid.center G` carries `principalOneCoboundary G m` to
`principalOneCoboundary G (z • m)`. -/
theorem centralSmul_principalOneCoboundary {z : G} (hz : z ∈ Submonoid.center G) (m : M) :
    (fun g ↦ z • principalOneCoboundary G m g) = principalOneCoboundary G (z • m) := by
  funext g
  have hcomm : z * g = g * z := (Submonoid.mem_center_iff.1 hz g).symm
  simp only [principalOneCoboundary_apply, smul_sub, ← mul_smul, hcomm]

variable (G M) in
/-- Additive endomorphism `c ↦ (g ↦ z • c g)` induced on `oneCocycleAddSubgroup G M` by a central
element `z : Submonoid.center G`. -/
@[expose] def centralSmulCocycle (z : Submonoid.center G) :
    oneCocycleAddSubgroup G M →+ oneCocycleAddSubgroup G M where
  toFun c := ⟨fun g ↦ (z : G) • (c : G → M) g, IsOneCocycle.centralSmul c.2 z.2⟩
  map_zero' := by
    ext g
    exact smul_zero (z : G)
  map_add' c₁ c₂ := by
    ext g
    exact smul_add (z : G) ((c₁ : G → M) g) ((c₂ : G → M) g)

/-- Coercing `centralSmulCocycle G M z c` to `G → M` yields `fun g ↦ (z : G) • c g`. -/
@[simp, grind =]
theorem coe_centralSmulCocycle_apply (z : Submonoid.center G) (c : oneCocycleAddSubgroup G M) :
    (centralSmulCocycle G M z c : G → M) = fun g ↦ (z : G) • (c : G → M) g :=
  rfl

/-- Pointwise evaluation of `centralSmulCocycle G M z c` at `g : G`. -/
@[simp, grind =]
theorem centralSmulCocycle_apply_apply (z : Submonoid.center G) (c : oneCocycleAddSubgroup G M)
    (g : G) :
    (centralSmulCocycle G M z c : G → M) g = (z : G) • (c : G → M) g :=
  rfl

/-- `centralSmulCocycle` intertwines `coboundaryToOneCocycleHom` with `(z : G) • ·` on `M`. -/
@[simp]
theorem centralSmulCocycle_coboundaryToOneCocycleHom (z : Submonoid.center G) (m : M) :
    centralSmulCocycle G M z (coboundaryToOneCocycleHom G M m) =
      coboundaryToOneCocycleHom G M ((z : G) • m) := by
  ext g
  simpa only [centralSmulCocycle_apply_apply, coe_coboundaryToOneCocycleHom_apply] using
    congrFun (centralSmul_principalOneCoboundary z.2 m) g

/-- In `oneCocycleAddSubgroup G M`, `centralSmulCocycle G M z c - c` equals the principal
coboundary `coboundaryToOneCocycleHom G M (c z)`. -/
theorem centralSmulCocycle_sub_self_eq_coboundaryToOneCocycleHom (z : Submonoid.center G)
    (c : oneCocycleAddSubgroup G M) :
    centralSmulCocycle G M z c - c = coboundaryToOneCocycleHom G M ((c : G → M) z) := by
  ext g
  simpa only [AddSubgroup.coe_sub, Pi.sub_apply, centralSmulCocycle_apply_apply,
    coe_coboundaryToOneCocycleHom_apply] using
    IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_mem_center c.2 z.2 g

/-- Central action preserves cohomology classes in `FirstCohomology G M`:
`[z ⋆ c] = [c]`. -/
@[simp]
theorem firstCohomologyMk_centralSmulCocycle (z : Submonoid.center G)
    (c : oneCocycleAddSubgroup G M) :
    firstCohomologyMk G M (centralSmulCocycle G M z c) = firstCohomologyMk G M c := by
  rw [firstCohomologyMk_eq_iff, ← AddSubgroup.coe_sub,
    centralSmulCocycle_sub_self_eq_coboundaryToOneCocycleHom,
    coe_coboundaryToOneCocycleHom_apply, mem_oneCoboundaryAddSubgroup_iff]
  exact ⟨(c : G → M) z, rfl⟩

variable (G M) in
/-- Sah's central action additive endomorphism `S_z : FirstCohomology G M →+ FirstCohomology G M`
induced by `centralSmulCocycle G M z` for `z : Submonoid.center G`. -/
@[expose] def sahCentralEndomorphism (z : Submonoid.center G) :
    FirstCohomology G M →+ FirstCohomology G M :=
  QuotientAddGroup.map
    ((oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M))
    ((oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M))
    (centralSmulCocycle G M z)
    (by
      intro c hc
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, coe_centralSmulCocycle_apply,
        mem_oneCoboundaryAddSubgroup_iff]
      rw [AddSubgroup.mem_addSubgroupOf, mem_oneCoboundaryAddSubgroup_iff] at hc
      obtain ⟨m, hm⟩ := hc
      refine ⟨(z : G) • m, ?_⟩
      rw [← centralSmul_principalOneCoboundary z.2 m, hm])

/-- Evaluating `sahCentralEndomorphism G M z` on a cocycle class `firstCohomologyMk G M c` yields
`firstCohomologyMk G M (centralSmulCocycle G M z c)`. -/
theorem sahCentralEndomorphism_apply (z : Submonoid.center G) (c : oneCocycleAddSubgroup G M) :
    sahCentralEndomorphism G M z (firstCohomologyMk G M c) =
      firstCohomologyMk G M (centralSmulCocycle G M z c) :=
  rfl

/-- Every central element `z : Submonoid.center G` acts as the identity on `FirstCohomology G M`. -/
@[simp]
theorem sahCentralEndomorphism_eq_id (z : Submonoid.center G) (x : FirstCohomology G M) :
    sahCentralEndomorphism G M z x = x := by
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective (G := G) (M := M) x
  rw [sahCentralEndomorphism_apply, firstCohomologyMk_centralSmulCocycle]

/-- As an additive group endomorphism of `FirstCohomology G M`, `sahCentralEndomorphism G M z`
equals `AddMonoidHom.id`. -/
theorem sahCentralEndomorphism_eq_addMonoidHom_id (z : Submonoid.center G) :
    sahCentralEndomorphism G M z = AddMonoidHom.id (FirstCohomology G M) := by
  ext x
  exact sahCentralEndomorphism_eq_id z x

/-- Equivalently, `sahCentralEndomorphism G M z - AddMonoidHom.id` annihilates every class in
`FirstCohomology G M`. -/
theorem sahCentralEndomorphism_sub_id_apply (z : Submonoid.center G) (x : FirstCohomology G M) :
    (sahCentralEndomorphism G M z - AddMonoidHom.id (FirstCohomology G M)) x = 0 := by
  simp

end Additive

section SemiringModule

variable (R G M : Type*) [Semiring R] [Monoid G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- `R`-linear central action map on `oneCocycleSubmodule R G M` when the `G`-action commutes with
`R`-scalars. -/
@[expose] def centralSmulCocycleLinearMap (z : Submonoid.center G) :
    oneCocycleSubmodule R G M →ₗ[R] oneCocycleSubmodule R G M where
  toFun c := ⟨fun g ↦ (z : G) • (c : G → M) g, IsOneCocycle.centralSmul c.2 z.2⟩
  map_add' c₁ c₂ := by
    ext g
    exact smul_add (z : G) ((c₁ : G → M) g) ((c₂ : G → M) g)
  map_smul' r c := by
    ext g
    exact smul_comm (z : G) r ((c : G → M) g)

variable {R G M} in
/-- Coercing `centralSmulCocycleLinearMap R G M z c` to `G → M` yields `fun g ↦ (z : G) • c g`. -/
@[simp, grind =]
theorem coe_centralSmulCocycleLinearMap_apply (z : Submonoid.center G)
    (c : oneCocycleSubmodule R G M) :
    (centralSmulCocycleLinearMap R G M z c : G → M) = fun g ↦ (z : G) • (c : G → M) g :=
  rfl

end SemiringModule

section RingModule

variable (R G M : Type*) [Ring R] [Monoid G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]

/-- `R`-linear endomorphism `S_z : FirstCohomology G M →ₗ[R] FirstCohomology G M` induced by a
central element `z : Submonoid.center G` when the `G`-action commutes with `R`-scalars. -/
@[expose] def sahCentralLinearEndomorphism (z : Submonoid.center G) :
    FirstCohomology G M →ₗ[R] FirstCohomology G M where
  toAddHom := (sahCentralEndomorphism G M z).toAddHom
  map_smul' r x := by
    change sahCentralEndomorphism G M z (r • x) = r • sahCentralEndomorphism G M z x
    rw [sahCentralEndomorphism_eq_id, sahCentralEndomorphism_eq_id]

variable {R G M}

/-- The underlying additive homomorphism of `sahCentralLinearEndomorphism R G M z` is
`sahCentralEndomorphism G M z`. -/
theorem sahCentralLinearEndomorphism_toAddMonoidHom (z : Submonoid.center G) :
    (sahCentralLinearEndomorphism R G M z).toAddMonoidHom = sahCentralEndomorphism G M z :=
  rfl

/-- Every central element acts `R`-linearly as the identity on `FirstCohomology G M`. -/
@[simp]
theorem sahCentralLinearEndomorphism_eq_id (z : Submonoid.center G) (x : FirstCohomology G M) :
    sahCentralLinearEndomorphism R G M z x = x :=
  sahCentralEndomorphism_eq_id z x

/-- As an `R`-linear map on `FirstCohomology G M`, `sahCentralLinearEndomorphism R G M z` equals
`LinearMap.id`. -/
theorem sahCentralLinearEndomorphism_eq_linearMap_id (z : Submonoid.center G) :
    sahCentralLinearEndomorphism R G M z = LinearMap.id := by
  ext x
  exact sahCentralLinearEndomorphism_eq_id z x

end RingModule

end CentralAction

section HomothetyAndVanishing

section Definition

variable (R G M : Type*) [CommRing R] [Monoid G] [AddCommGroup M]
  [DistribMulAction G M] [Module R M]

/-- The triple `(R, G, M)` admits an invertible central scalar homothety if there exist a central
element `z ∈ Submonoid.center G` and a scalar `u : R` such that `IsUnit (u - 1)` and
`z • m = u • m` for every `m : M`. -/
@[expose] def HasInvertibleCentralHomothety : Prop :=
  ∃ z ∈ Submonoid.center G, ∃ u : R, IsUnit (u - 1) ∧ ∀ m : M, z • m = u • m

/-- Definitional characterization of `HasInvertibleCentralHomothety R G M`. -/
theorem hasInvertibleCentralHomothety_def :
    HasInvertibleCentralHomothety R G M ↔
      ∃ z ∈ Submonoid.center G, ∃ u : R, IsUnit (u - 1) ∧ ∀ m : M, z • m = u • m :=
  Iff.rfl

variable {R G M} in
/-- Unfolding equivalence for `HasInvertibleCentralHomothety R G M`. -/
@[grind =]
theorem hasInvertibleCentralHomothety_iff :
    HasInvertibleCentralHomothety R G M ↔
      ∃ z ∈ Submonoid.center G, ∃ u : R, IsUnit (u - 1) ∧ ∀ m : M, z • m = u • m :=
  Iff.rfl

end Definition

section BijectiveCentralShift

variable {G M : Type*} [Monoid G] [AddCommGroup M] [DistribMulAction G M]

/-- If `z ∈ Submonoid.center G` has injective shift map `m ↦ z • m - m` and `m₀ : M` satisfies
`z • m₀ - m₀ = c z` for a 1-cocycle `c`, then `c = principalOneCoboundary G m₀`. -/
theorem IsOneCocycle.eq_principalOneCoboundary_of_central_smul_sub_eq {c : G → M}
    (hc : IsOneCocycle G M c) {z : G} (hz : z ∈ Submonoid.center G)
    (hinj : Function.Injective (fun m : M ↦ z • m - m)) {m₀ : M} (hm₀ : z • m₀ - m₀ = c z) :
    c = principalOneCoboundary G m₀ := by
  have hd : IsOneCocycle G M (c - principalOneCoboundary G m₀) :=
    hc.sub (isOneCocycle_principalOneCoboundary m₀)
  have hdz : (c - principalOneCoboundary G m₀) z = 0 := by
    rw [Pi.sub_apply, principalOneCoboundary_apply, hm₀, sub_self]
  funext g
  rw [← sub_eq_zero]
  apply hinj
  dsimp only
  have hshift := IsOneCocycle.smul_sub_self_eq_principalOneCoboundary_of_mem_center hd hz g
  rw [Pi.sub_apply] at hshift
  rw [hshift, hdz, principalOneCoboundary_apply, smul_zero, sub_self, smul_zero, sub_self]

/-- Sah's coboundary theorem under a bijective central shift: if `z ∈ Submonoid.center G` and
`ϕ_z : m ↦ z • m - m` is bijective, then every 1-cocycle `c` equals `principalOneCoboundary G m₀`
for `m₀ = ϕ_z⁻¹ (c z)`. -/
theorem IsOneCocycle.eq_principalOneCoboundary_of_central_smul_sub_bijective
    {c : G → M} (hc : IsOneCocycle G M c) {z : G} (hz : z ∈ Submonoid.center G)
    (hbij : Function.Bijective (fun m : M ↦ z • m - m)) :
    c = principalOneCoboundary G ((Equiv.ofBijective (fun m : M ↦ z • m - m) hbij).symm (c z)) := by
  refine IsOneCocycle.eq_principalOneCoboundary_of_central_smul_sub_eq hc hz hbij.1 ?_
  exact Equiv.ofBijective_apply_symm_apply (fun m : M ↦ z • m - m) hbij (c z)

/-- Unique primitive coboundary witness under a bijective central shift `m ↦ z • m - m`. -/
theorem IsOneCocycle.existsUnique_principalOneCoboundary_of_central_smul_sub_bijective
    {c : G → M} (hc : IsOneCocycle G M c) {z : G} (hz : z ∈ Submonoid.center G)
    (hbij : Function.Bijective (fun m : M ↦ z • m - m)) :
    ∃! m₀ : M, z • m₀ - m₀ = c z ∧ c = principalOneCoboundary G m₀ := by
  obtain ⟨m₀, hm₀⟩ := hbij.2 (c z)
  refine ⟨m₀, ⟨hm₀, IsOneCocycle.eq_principalOneCoboundary_of_central_smul_sub_eq hc hz hbij.1 hm₀⟩,
    ?_⟩
  rintro m₁ ⟨hm₁, -⟩
  exact hbij.1 (hm₁.trans hm₀.symm)

/-- When a central shift `m ↦ z • m - m` is bijective, every 1-cocycle is a principal
1-coboundary: `oneCoboundaryAddSubgroup G M = oneCocycleAddSubgroup G M`. -/
theorem oneCoboundaryAddSubgroup_eq_oneCocycleAddSubgroup_of_central_smul_sub_bijective
    {z : G} (hz : z ∈ Submonoid.center G)
    (hbij : Function.Bijective (fun m : M ↦ z • m - m)) :
    oneCoboundaryAddSubgroup G M = oneCocycleAddSubgroup G M := by
  refine le_antisymm (oneCoboundaryAddSubgroup_le_oneCocycleAddSubgroup G M) ?_
  intro c hc
  rw [mem_oneCocycleAddSubgroup_iff] at hc
  rw [mem_oneCoboundaryAddSubgroup_iff]
  obtain ⟨m₀, hm₀⟩ := hbij.2 (c z)
  exact ⟨m₀, (IsOneCocycle.eq_principalOneCoboundary_of_central_smul_sub_eq hc hz hbij.1 hm₀).symm⟩

/-- Every class in `FirstCohomology G M` vanishes when some `z ∈ Submonoid.center G` induces a
bijective shift `m ↦ z • m - m`. -/
theorem firstCohomology_eq_zero_of_central_smul_sub_bijective
    {z : G} (hz : z ∈ Submonoid.center G)
    (hbij : Function.Bijective (fun m : M ↦ z • m - m))
    (x : FirstCohomology G M) :
    x = 0 := by
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective (G := G) (M := M) x
  rw [firstCohomologyMk_eq_zero_iff,
    oneCoboundaryAddSubgroup_eq_oneCocycleAddSubgroup_of_central_smul_sub_bijective hz hbij]
  exact c.2

/-- Sah's vanishing theorem for `FirstCohomology G M` under a bijective central shift
`m ↦ z • m - m`. -/
theorem subsingleton_firstCohomology_of_central_smul_sub_bijective
    {z : G} (hz : z ∈ Submonoid.center G)
    (hbij : Function.Bijective (fun m : M ↦ z • m - m)) :
    Subsingleton (FirstCohomology G M) :=
  subsingleton_of_forall_eq 0 (firstCohomology_eq_zero_of_central_smul_sub_bijective hz hbij)

end BijectiveCentralShift

section ContCohomologyShift

variable {G M : Type*} [Monoid G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Every continuous cohomology class in `TauCeti.ContCohomology.H1 G M` vanishes when some
`z ∈ Submonoid.center G` induces a bijective shift `m ↦ z • m - m`. -/
theorem contCohomology_H1_eq_zero_of_central_smul_sub_bijective
    {z : G} (hz : z ∈ Submonoid.center G)
    (hbij : Function.Bijective (fun m : M ↦ z • m - m))
    (x : TauCeti.ContCohomology.H1 G M) :
    x = 0 := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [QuotientAddGroup.mk'_apply, TauCeti.ContCohomology.H1pi_eq_zero_iff,
    ← oneCoboundaryAddSubgroup_eq_B1,
    oneCoboundaryAddSubgroup_eq_oneCocycleAddSubgroup_of_central_smul_sub_bijective hz hbij,
    mem_oneCocycleAddSubgroup_iff, isOneCocycle_iff_isCocycle₁]
  exact (TauCeti.ContCohomology.mem_Z1_iff.1 c.2).2

/-- Sah's vanishing theorem for continuous degree-one cohomology `TauCeti.ContCohomology.H1 G M`
under a bijective central shift `m ↦ z • m - m`. -/
theorem subsingleton_contCohomology_H1_of_central_smul_sub_bijective
    {z : G} (hz : z ∈ Submonoid.center G)
    (hbij : Function.Bijective (fun m : M ↦ z • m - m)) :
    Subsingleton (TauCeti.ContCohomology.H1 G M) :=
  subsingleton_of_forall_eq 0 (contCohomology_H1_eq_zero_of_central_smul_sub_bijective hz hbij)

end ContCohomologyShift

section ScalarHomothetyVanishing

variable {R G M : Type*} [CommRing R] [Monoid G] [AddCommGroup M]
  [DistribMulAction G M] [Module R M]

/-- If `z : G` acts on the `R`-module `M` as scalar multiplication by `u : R` with `IsUnit (u - 1)`,
then the shift `m ↦ z • m - m` is bijective with inverse `m ↦ (u - 1)⁻¹ • m`. -/
theorem bijective_smul_sub_self_of_isUnit_sub_one {z : G} {u : R} (hu : IsUnit (u - 1))
    (hzm : ∀ m : M, z • m = u • m) :
    Function.Bijective (fun m : M ↦ z • m - m) := by
  have hshift : ∀ m : M, z • m - m = (u - 1) • m := fun m ↦ by
    rw [hzm m, sub_smul, one_smul]
  have hleft : Function.LeftInverse (fun m : M ↦ (↑hu.unit⁻¹ : R) • m)
      (fun m : M ↦ z • m - m) := fun m ↦ by
    dsimp only
    rw [hshift m, smul_smul, hu.val_inv_mul, one_smul]
  have hright : Function.RightInverse (fun m : M ↦ (↑hu.unit⁻¹ : R) • m)
      (fun m : M ↦ z • m - m) := fun m ↦ by
    dsimp only
    rw [hshift, smul_smul, hu.mul_val_inv, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Under `HasInvertibleCentralHomothety R G M`, every 1-cocycle is a principal 1-coboundary:
`oneCoboundaryAddSubgroup G M = oneCocycleAddSubgroup G M`. -/
theorem oneCoboundaryAddSubgroup_eq_oneCocycleAddSubgroup_of_hasInvertibleCentralHomothety
    (h : HasInvertibleCentralHomothety R G M) :
    oneCoboundaryAddSubgroup G M = oneCocycleAddSubgroup G M := by
  obtain ⟨z, hz, u, hu, hzm⟩ := h
  exact oneCoboundaryAddSubgroup_eq_oneCocycleAddSubgroup_of_central_smul_sub_bijective hz
    (bijective_smul_sub_self_of_isUnit_sub_one hu hzm)

/-- Every class in `FirstCohomology G M` vanishes when `HasInvertibleCentralHomothety R G M`
holds. -/
theorem firstCohomology_eq_zero_of_hasInvertibleCentralHomothety
    (h : HasInvertibleCentralHomothety R G M) (x : FirstCohomology G M) :
    x = 0 := by
  obtain ⟨z, hz, u, hu, hzm⟩ := h
  exact firstCohomology_eq_zero_of_central_smul_sub_bijective hz
    (bijective_smul_sub_self_of_isUnit_sub_one hu hzm) x

/-- Sah's vanishing theorem for `FirstCohomology G M` under `HasInvertibleCentralHomothety R G M`.
-/
theorem subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    (h : HasInvertibleCentralHomothety R G M) :
    Subsingleton (FirstCohomology G M) :=
  subsingleton_of_forall_eq 0 (firstCohomology_eq_zero_of_hasInvertibleCentralHomothety h)

/-- Every continuous cohomology class in `TauCeti.ContCohomology.H1 G M` vanishes when
`HasInvertibleCentralHomothety R G M` holds. -/
theorem contCohomology_H1_eq_zero_of_hasInvertibleCentralHomothety
    [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
    (h : HasInvertibleCentralHomothety R G M) (x : TauCeti.ContCohomology.H1 G M) :
    x = 0 := by
  obtain ⟨z, hz, u, hu, hzm⟩ := h
  exact contCohomology_H1_eq_zero_of_central_smul_sub_bijective hz
    (bijective_smul_sub_self_of_isUnit_sub_one hu hzm) x

/-- Sah's vanishing theorem for continuous degree-one cohomology `TauCeti.ContCohomology.H1 G M`
under `HasInvertibleCentralHomothety R G M`. -/
theorem subsingleton_contCohomology_H1_of_hasInvertibleCentralHomothety
    [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]
    (h : HasInvertibleCentralHomothety R G M) :
    Subsingleton (TauCeti.ContCohomology.H1 G M) :=
  subsingleton_of_forall_eq 0 (contCohomology_H1_eq_zero_of_hasInvertibleCentralHomothety h)

end ScalarHomothetyVanishing

end HomothetyAndVanishing

section ContragredientAndZModPow

section Contragredient

/-- If `u` and `u - 1` are units in a commutative ring `R`, then `u⁻¹ - 1 = -u⁻¹ * (u - 1)` is also
a unit in `R`. -/
theorem isUnit_inv_sub_one_of_isUnit_sub_one {R : Type*} [CommRing R] {u : R}
    (hu : IsUnit u) (hu1 : IsUnit (u - 1)) :
    IsUnit (↑hu.unit⁻¹ - (1 : R)) := by
  have hfac : (↑hu.unit⁻¹ : R) - 1 = -(↑hu.unit⁻¹ : R) * (u - 1) := by
    calc
      (↑hu.unit⁻¹ : R) - 1 = (↑hu.unit⁻¹ : R) - (↑hu.unit⁻¹ : R) * u := by
        rw [hu.val_inv_mul]
      _ = -(↑hu.unit⁻¹ : R) * (u - 1) := by
        ring
  rw [hfac]
  exact (hu.unit⁻¹.isUnit.neg).mul hu1

/-- When a group element `z : G` acts on an `R`-module `M` by a unit scalar `u : R`, its inverse
`z⁻¹` acts by `u⁻¹`. -/
theorem inv_smul_eq_unit_inv_smul_of_smul_eq {R G M : Type*} [CommRing R] [Group G]
    [AddCommGroup M] [DistribMulAction G M] [Module R M] {z : G} {u : R} (hu : IsUnit u)
    (hzm : ∀ m : M, z • m = u • m) (m : M) :
    z⁻¹ • m = (↑hu.unit⁻¹ : R) • m := by
  calc
    z⁻¹ • m = (1 : R) • (z⁻¹ • m) := (one_smul R (z⁻¹ • m)).symm
    _ = ((↑hu.unit⁻¹ : R) * u) • (z⁻¹ • m) := by rw [hu.val_inv_mul]
    _ = (↑hu.unit⁻¹ : R) • (u • (z⁻¹ • m)) := mul_smul (↑hu.unit⁻¹ : R) u (z⁻¹ • m)
    _ = (↑hu.unit⁻¹ : R) • (z • (z⁻¹ • m)) := by rw [← hzm (z⁻¹ • m)]
    _ = (↑hu.unit⁻¹ : R) • m := by rw [smul_inv_smul]

/-- Preservation of `HasInvertibleCentralHomothety` on linear dual modules `M →ₗ[R] D` equipped with
the contragredient action `(g • φ) m = φ (g⁻¹ • m)` whenever `z ∈ Submonoid.center G` acts on `M`
by a unit `u : R` with `IsUnit (u - 1)`. -/
theorem hasInvertibleCentralHomothety_of_contragredient {R G M D : Type*} [CommRing R] [Group G]
    [AddCommGroup M] [AddCommGroup D] [DistribMulAction G M] [Module R M] [Module R D]
    [DistribMulAction G (M →ₗ[R] D)]
    (hcontra : ∀ (g : G) (φ : M →ₗ[R] D) (m : M), (g • φ) m = φ (g⁻¹ • m))
    {z : G} (hz : z ∈ Submonoid.center G) {u : R} (hu : IsUnit u) (hu1 : IsUnit (u - 1))
    (hzm : ∀ m : M, z • m = u • m) :
    HasInvertibleCentralHomothety R G (M →ₗ[R] D) := by
  refine ⟨z, hz, ↑hu.unit⁻¹, isUnit_inv_sub_one_of_isUnit_sub_one hu hu1, fun φ ↦ ?_⟩
  ext m
  rw [hcontra z φ m, inv_smul_eq_unit_inv_smul_of_smul_eq hu hzm m, map_smul, LinearMap.smul_apply]

/-- Vanishing of `FirstCohomology G (M →ₗ[R] D)` under the contragredient action when `z ∈ Z(G)`
acts on `M` by a unit `u : R` with `IsUnit (u - 1)`. -/
theorem subsingleton_firstCohomology_of_contragredient {R G M D : Type*} [CommRing R] [Group G]
    [AddCommGroup M] [AddCommGroup D] [DistribMulAction G M] [Module R M] [Module R D]
    [DistribMulAction G (M →ₗ[R] D)]
    (hcontra : ∀ (g : G) (φ : M →ₗ[R] D) (m : M), (g • φ) m = φ (g⁻¹ • m))
    {z : G} (hz : z ∈ Submonoid.center G) {u : R} (hu : IsUnit u) (hu1 : IsUnit (u - 1))
    (hzm : ∀ m : M, z • m = u • m) :
    Subsingleton (FirstCohomology G (M →ₗ[R] D)) :=
  subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    (hasInvertibleCentralHomothety_of_contragredient hcontra hz hu hu1 hzm)

end Contragredient

section OddPrimeZModPow

/-- For any odd prime `p` (`p ≠ 2`) and natural number `k`, `2` is a unit in `ZMod (p ^ k)`. -/
theorem isUnit_two_zmod_pow_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    IsUnit (2 : ZMod (p ^ k)) := by
  have hcop2p : (2 : ℕ).Coprime p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun hdvd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hdvd).symm
  have hcop : (2 : ℕ).Coprime (p ^ k) := hcop2p.pow_right k
  simpa using (ZMod.isUnit_iff_coprime 2 (p ^ k)).2 hcop

/-- For any odd prime `p` (`p ≠ 2`) and natural number `k`, `(-1 : ZMod (p ^ k)) - 1 = -2` is a
unit in `ZMod (p ^ k)`. -/
theorem isUnit_neg_two_zmod_pow_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    IsUnit ((-1 : ZMod (p ^ k)) - 1) := by
  have hneg : (-1 : ZMod (p ^ k)) - 1 = -(2 : ZMod (p ^ k)) := by ring
  rw [hneg]
  exact (isUnit_two_zmod_pow_of_odd_prime hp hp2 k).neg

/-- Any central element `z ∈ Submonoid.center G` acting by negation `z • m = -m` on a
`ZMod (p ^ k)`-module `M` for an odd prime `p` yields an invertible central scalar homothety. -/
theorem hasInvertibleCentralHomothety_neg_one_zmod_pow {G M : Type*} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) [Module (ZMod (p ^ k)) M]
    {z : G} (hz : z ∈ Submonoid.center G) (hzm : ∀ m : M, z • m = -m) :
    HasInvertibleCentralHomothety (ZMod (p ^ k)) G M :=
  ⟨z, hz, -1, isUnit_neg_two_zmod_pow_of_odd_prime hp hp2 k, fun m ↦ by
    rw [hzm m, neg_one_smul]⟩

/-- Vanishing of `FirstCohomology G M` for any `ZMod (p ^ k)`-module `M` (`p` an odd prime) on which
some central element `z ∈ Submonoid.center G` acts by negation. -/
theorem subsingleton_firstCohomology_of_central_neg_smul_zmod_pow {G M : Type*} [Monoid G]
    [AddCommGroup M] [DistribMulAction G M] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ)
    [Module (ZMod (p ^ k)) M] {z : G} (hz : z ∈ Submonoid.center G)
    (hzm : ∀ m : M, z • m = -m) :
    Subsingleton (FirstCohomology G M) :=
  subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    (hasInvertibleCentralHomothety_neg_one_zmod_pow hp hp2 k hz hzm)

/-- Vanishing of `TauCeti.ContCohomology.H1 G M` for any topological `ZMod (p ^ k)`-module `M`
(`p` an odd prime) on which some central element `z ∈ Submonoid.center G` acts by negation. -/
theorem subsingleton_contCohomology_H1_of_central_neg_smul_zmod_pow {G M : Type*} [Monoid G]
    [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ)
    [Module (ZMod (p ^ k)) M] {z : G} (hz : z ∈ Submonoid.center G)
    (hzm : ∀ m : M, z • m = -m) :
    Subsingleton (TauCeti.ContCohomology.H1 G M) :=
  subsingleton_contCohomology_H1_of_hasInvertibleCentralHomothety
    (hasInvertibleCentralHomothety_neg_one_zmod_pow hp hp2 k hz hzm)

/-- For any odd prime `p` and `k : ℕ`, the unit group `(ZMod (p ^ k))ˣ` acting tautologically on
`ZMod (p ^ k)` admits an invertible central homothety via `-1 ∈ (ZMod (p ^ k))ˣ`. -/
theorem hasInvertibleCentralHomothety_units_zmod_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) :
    HasInvertibleCentralHomothety (ZMod (p ^ k)) (ZMod (p ^ k))ˣ (ZMod (p ^ k)) := by
  refine hasInvertibleCentralHomothety_neg_one_zmod_pow hp hp2 k (z := (-1 : (ZMod (p ^ k))ˣ)) ?_
    fun m ↦ ?_
  · exact Submonoid.mem_center_iff.2 fun g ↦ mul_comm g (-1)
  · simp [Units.smul_def]

/-- Vanishing of `FirstCohomology (ZMod (p ^ k))ˣ (ZMod (p ^ k))` for every odd prime `p` and
`k : ℕ`. -/
theorem subsingleton_firstCohomology_units_zmod_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) :
    Subsingleton (FirstCohomology (ZMod (p ^ k))ˣ (ZMod (p ^ k))) :=
  subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    (hasInvertibleCentralHomothety_units_zmod_pow hp hp2 k)

/-- Unconditional concrete witness: `(ZMod 9)ˣ` acting on `ZMod 9` (`p = 3, k = 2`) satisfies
`HasInvertibleCentralHomothety`. -/
theorem hasInvertibleCentralHomothety_units_zmod9 :
    HasInvertibleCentralHomothety (ZMod 9) (ZMod 9)ˣ (ZMod 9) :=
  hasInvertibleCentralHomothety_units_zmod_pow (p := 3) Nat.prime_three (by omega) 2

/-- Unconditional cohomology vanishing for `(ZMod 9)ˣ` acting on `ZMod 9`. -/
theorem subsingleton_firstCohomology_units_zmod9 :
    Subsingleton (FirstCohomology (ZMod 9)ˣ (ZMod 9)) :=
  subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    hasInvertibleCentralHomothety_units_zmod9

/-- For any dimension `d : ℕ`, odd prime `p`, and `k : ℕ`, `GL_d(ZMod (p ^ k))` acting by matrix
multiplication on column vectors `Matrix (Fin d) Unit (ZMod (p ^ k))` admits an invertible central
homothety via the scalar matrix `-I_d`. -/
theorem hasInvertibleCentralHomothety_generalLinearGroup_zmod_pow (d : ℕ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (k : ℕ) :
    HasInvertibleCentralHomothety (ZMod (p ^ k))
      (Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ k)))
      (Matrix (Fin d) Unit (ZMod (p ^ k))) := by
  refine hasInvertibleCentralHomothety_neg_one_zmod_pow hp hp2 k
    (z := Matrix.GeneralLinearGroup.scalar (Fin d) (-1 : (ZMod (p ^ k))ˣ)) ?_ fun v ↦ ?_
  · exact Submonoid.mem_center_iff.2 fun A ↦
      (Matrix.GeneralLinearGroup.scalar_commute (-1) A).symm
  · ext i j
    simp [Matrix.GeneralLinearGroup.smul_def]

/-- Vanishing of `H¹(GL_d(ZMod (p ^ k)), (ZMod (p ^ k))^d)` for every `d : ℕ`, odd prime `p`, and
`k : ℕ`. -/
theorem subsingleton_firstCohomology_generalLinearGroup_zmod_pow (d : ℕ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (k : ℕ) :
    Subsingleton (FirstCohomology
      (Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ k)))
      (Matrix (Fin d) Unit (ZMod (p ^ k)))) :=
  subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    (hasInvertibleCentralHomothety_generalLinearGroup_zmod_pow d hp hp2 k)

/-- Unconditional concrete witness: `GL_2(ZMod 3)` (`p = 3, d = 2, k = 1`) acting on column vectors
`Matrix (Fin 2) Unit (ZMod 3)` satisfies `HasInvertibleCentralHomothety`. -/
theorem hasInvertibleCentralHomothety_generalLinearGroup_fin2_zmod3 :
    HasInvertibleCentralHomothety (ZMod 3)
      (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
      (Matrix (Fin 2) Unit (ZMod 3)) :=
  hasInvertibleCentralHomothety_generalLinearGroup_zmod_pow 2 (p := 3) Nat.prime_three
    (by omega) 1

/-- Unconditional cohomology vanishing for `GL_2(ZMod 3)` acting on `Matrix (Fin 2) Unit (ZMod 3)`.
-/
theorem subsingleton_firstCohomology_generalLinearGroup_fin2_zmod3 :
    Subsingleton (FirstCohomology
      (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
      (Matrix (Fin 2) Unit (ZMod 3))) :=
  subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    hasInvertibleCentralHomothety_generalLinearGroup_fin2_zmod3

/-- Module-level general linear specialization: for any odd prime `p`, `k : ℕ`, and
`ZMod (p ^ k)`-module `M` (including `Fin d → ZMod (p ^ k)`), `LinearMap.GeneralLinearGroup`
acting on `M` admits an invertible central homothety via `-LinearEquiv.refl`. -/
theorem hasInvertibleCentralHomothety_linearGeneralLinearGroup_zmod_pow {M : Type*}
    [AddCommGroup M] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) [Module (ZMod (p ^ k)) M] :
    HasInvertibleCentralHomothety (ZMod (p ^ k))
      (LinearMap.GeneralLinearGroup (ZMod (p ^ k)) M) M := by
  refine hasInvertibleCentralHomothety_neg_one_zmod_pow hp hp2 k
    (z := (-1 : LinearMap.GeneralLinearGroup (ZMod (p ^ k)) M)) ?_ fun m ↦ ?_
  · rw [Submonoid.mem_center_iff]
    intro g
    ext x
    simp
  · rw [Units.neg_smul, one_smul]

/-- Vanishing of `FirstCohomology (LinearMap.GeneralLinearGroup (ZMod (p ^ k)) M) M` for any odd
prime `p`, `k : ℕ`, and `ZMod (p ^ k)`-module `M`. -/
theorem subsingleton_firstCohomology_linearGeneralLinearGroup_zmod_pow {M : Type*}
    [AddCommGroup M] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) [Module (ZMod (p ^ k)) M] :
    Subsingleton (FirstCohomology (LinearMap.GeneralLinearGroup (ZMod (p ^ k)) M) M) :=
  subsingleton_firstCohomology_of_hasInvertibleCentralHomothety
    (hasInvertibleCentralHomothety_linearGeneralLinearGroup_zmod_pow hp hp2 k)

end OddPrimeZModPow

end ContragredientAndZModPow

section SharpnessCounterexamples

section TwoTorsionNonUnit

/-- At `p = 2, k = 2`, the scalar difference `(-1 : ZMod 4) - 1 = 2` is not a unit in `ZMod 4`. -/
theorem not_isUnit_neg_two_zmod_four : ¬ IsUnit ((-1 : ZMod 4) - 1) := by
  rintro ⟨u, hu⟩
  have h0 : ((-1 : ZMod 4) - 1) * 2 = 0 := rfl
  have h1 := congrArg (fun x : ZMod 4 ↦ (↑u⁻¹ : ZMod 4) * x) h0
  rw [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_zero] at h1
  exact absurd (show (2 : ℕ) = 0 from congrArg ZMod.val h1) (by omega)

/-- Dedicated type alias for `ZMod 4` equipped with the nontrivial negation action of
`Multiplicative (ZMod 2)`. -/
@[expose] def NegZModFour : Type := ZMod 4

/-- Additive commutative group structure on `NegZModFour` inherited from `ZMod 4`. -/
instance instAddCommGroupNegZModFour : AddCommGroup NegZModFour :=
  inferInstanceAs (AddCommGroup (ZMod 4))

/-- `ZMod 4`-module structure on `NegZModFour`. -/
instance instModuleNegZModFour : Module (ZMod 4) NegZModFour :=
  inferInstanceAs (Module (ZMod 4) (ZMod 4))

/-- Finite type structure on `NegZModFour`. -/
instance instFintypeNegZModFour : Fintype NegZModFour :=
  inferInstanceAs (Fintype (ZMod 4))

/-- Decidable equality on `NegZModFour`. -/
instance instDecidableEqNegZModFour : DecidableEq NegZModFour :=
  inferInstanceAs (DecidableEq (ZMod 4))

/-- Monoid homomorphism `Multiplicative (ZMod 2) →* (ZMod 4)ˣ` sending the nontrivial element to
`-1`. -/
@[expose] def negZModFourActionHom : Multiplicative (ZMod 2) →* (ZMod 4)ˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul]
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    fin_cases x <;> fin_cases y <;> rfl

/-- Distributive action of `Multiplicative (ZMod 2)` on `NegZModFour` via `negZModFourActionHom`. -/
instance instDistribMulActionNegZModFour :
    DistribMulAction (Multiplicative (ZMod 2)) NegZModFour where
  smul g m := ((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4) • m
  one_smul m := by
    change ((negZModFourActionHom 1 : (ZMod 4)ˣ) : ZMod 4) • m = m
    rw [map_one, Units.val_one, one_smul]
  mul_smul g h m := by
    change ((negZModFourActionHom (g * h) : (ZMod 4)ˣ) : ZMod 4) • m =
      ((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4) •
        (((negZModFourActionHom h : (ZMod 4)ˣ) : ZMod 4) • m)
    rw [map_mul, Units.val_mul, mul_smul]
  smul_zero g := smul_zero ((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4)
  smul_add g m₁ m₂ := smul_add ((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4) m₁ m₂

/-- `ZMod 4`-linearity of the `Multiplicative (ZMod 2)`-action on `NegZModFour`. -/
instance instSMulCommClassNegZModFour :
    SMulCommClass (Multiplicative (ZMod 2)) (ZMod 4) NegZModFour where
  smul_comm g r m := by
    change ((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4) • (r • m) =
      r • (((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4) • m)
    rw [smul_smul, smul_smul, mul_comm]

/-- The generator `Multiplicative.ofAdd 1` belongs to the center of `Multiplicative (ZMod 2)`. -/
theorem negZModFourGen_mem_center :
    Multiplicative.ofAdd (1 : ZMod 2) ∈ Submonoid.center (Multiplicative (ZMod 2)) :=
  Submonoid.mem_center_iff.2 fun g ↦ mul_comm g (Multiplicative.ofAdd (1 : ZMod 2))

/-- The central generator `Multiplicative.ofAdd 1` acts on `NegZModFour` by scalar multiplication
with `-1 : ZMod 4`. -/
theorem negZModFourGen_smul (m : NegZModFour) :
    Multiplicative.ofAdd (1 : ZMod 2) • m = (-1 : ZMod 4) • m := by
  have hval : ((negZModFourActionHom (Multiplicative.ofAdd (1 : ZMod 2)) : (ZMod 4)ˣ) : ZMod 4) =
      -1 := rfl
  change ((negZModFourActionHom (Multiplicative.ofAdd (1 : ZMod 2)) : (ZMod 4)ˣ) : ZMod 4) • m =
    (-1 : ZMod 4) • m
  rw [hval]

/-- Explicit non-coboundary 1-cocycle `Multiplicative (ZMod 2) → NegZModFour` sending `1 ↦ 0` and
the nontrivial involution `γ ↦ 1`. -/
@[expose] def negZModFourCocycle (g : Multiplicative (ZMod 2)) : NegZModFour :=
  show ZMod 4 from if Multiplicative.toAdd g = 0 then 0 else 1

private theorem negZModFour_cocycle_formula (a b : ZMod 2) :
    (if a + b = 0 then (0 : ZMod 4) else 1) =
      (if a = 0 then (0 : ZMod 4) else 1) +
        (if a = 0 then (1 : ZMod 4) else -1) * (if b = 0 then (0 : ZMod 4) else 1) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- `negZModFourCocycle` satisfies `IsOneCocycle`. -/
theorem isOneCocycle_negZModFourCocycle :
    IsOneCocycle (Multiplicative (ZMod 2)) NegZModFour negZModFourCocycle := by
  rw [isOneCocycle_iff]
  intro g h
  have hunit : ((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4) =
      if Multiplicative.toAdd g = 0 then 1 else -1 := by
    change (↑(if Multiplicative.toAdd g = 0 then (1 : (ZMod 4)ˣ) else -1) : ZMod 4) = _
    split_ifs
    · rfl
    · rfl
  change (if Multiplicative.toAdd (g * h) = 0 then (0 : ZMod 4) else 1) =
    (if Multiplicative.toAdd g = 0 then (0 : ZMod 4) else 1) +
      ((negZModFourActionHom g : (ZMod 4)ˣ) : ZMod 4) *
        (if Multiplicative.toAdd h = 0 then (0 : ZMod 4) else 1)
  rw [toAdd_mul, hunit]
  exact negZModFour_cocycle_formula (Multiplicative.toAdd g) (Multiplicative.toAdd h)

private theorem neg_sub_self_ne_one_zmod_four (x : ZMod 4) : -x - x ≠ 1 := by
  fin_cases x
  · intro h; exact absurd (show (0 : ℕ) = 1 from congrArg ZMod.val h) (by omega)
  · intro h; exact absurd (show (2 : ℕ) = 1 from congrArg ZMod.val h) (by omega)
  · intro h; exact absurd (show (0 : ℕ) = 1 from congrArg ZMod.val h) (by omega)
  · intro h; exact absurd (show (2 : ℕ) = 1 from congrArg ZMod.val h) (by omega)

/-- `negZModFourCocycle` is not a principal 1-coboundary because `(∂ m)(γ) = -2m ∈ {0, 2}` never
equals `1` in `ZMod 4`. -/
theorem negZModFourCocycle_not_mem_oneCoboundaryAddSubgroup :
    negZModFourCocycle ∉ oneCoboundaryAddSubgroup (Multiplicative (ZMod 2)) NegZModFour := by
  rw [mem_oneCoboundaryAddSubgroup_iff]
  rintro ⟨m, hm⟩
  have hval : principalOneCoboundary (Multiplicative (ZMod 2)) m
      (Multiplicative.ofAdd (1 : ZMod 2)) =
      negZModFourCocycle (Multiplicative.ofAdd (1 : ZMod 2)) :=
    congrFun hm (Multiplicative.ofAdd (1 : ZMod 2))
  rw [principalOneCoboundary_apply, negZModFourGen_smul, neg_one_smul] at hval
  have hval' : -(m : ZMod 4) - (m : ZMod 4) = (1 : ZMod 4) := hval
  exact neg_sub_self_ne_one_zmod_four m hval'

/-- Sharpness at `p = 2`: `FirstCohomology (Multiplicative (ZMod 2)) NegZModFour` is nontrivial
even though a central element acts by the non-identity unit `u = -1 ≠ 1` in `ZMod 4` (failing
`IsUnit (u - 1)`). -/
theorem nontrivial_firstCohomology_zmod_two_neg_zmod_four :
    Nontrivial (FirstCohomology (Multiplicative (ZMod 2)) NegZModFour) := by
  refine ⟨firstCohomologyMk (Multiplicative (ZMod 2)) NegZModFour
    ⟨negZModFourCocycle, isOneCocycle_negZModFourCocycle⟩, 0, ?_⟩
  rw [ne_eq, firstCohomologyMk_eq_zero_iff]
  exact negZModFourCocycle_not_mem_oneCoboundaryAddSubgroup

/-- Non-tautology witness: `(ZMod 4, Multiplicative (ZMod 2), NegZModFour)` does not satisfy
`HasInvertibleCentralHomothety`. -/
theorem not_hasInvertibleCentralHomothety_zmod_two_neg_zmod_four :
    ¬ HasInvertibleCentralHomothety (ZMod 4) (Multiplicative (ZMod 2)) NegZModFour := by
  intro h
  obtain ⟨x, y, hxy⟩ := nontrivial_firstCohomology_zmod_two_neg_zmod_four
  exact hxy ((subsingleton_firstCohomology_of_hasInvertibleCentralHomothety h).elim x y)

end TwoTorsionNonUnit

section NonCentralPermFinThree

/-- Dedicated type alias for `ZMod 3` equipped with the sign representation
`σ • m = Equiv.Perm.sign σ • m` of `S₃ = Equiv.Perm (Fin 3)`. -/
@[expose] def SignZModThree : Type := ZMod 3

/-- Additive commutative group structure on `SignZModThree` inherited from `ZMod 3`. -/
instance instAddCommGroupSignZModThree : AddCommGroup SignZModThree :=
  inferInstanceAs (AddCommGroup (ZMod 3))

/-- `ZMod 3`-module structure on `SignZModThree`. -/
instance instModuleSignZModThree : Module (ZMod 3) SignZModThree :=
  inferInstanceAs (Module (ZMod 3) (ZMod 3))

/-- Finite type structure on `SignZModThree`. -/
instance instFintypeSignZModThree : Fintype SignZModThree :=
  inferInstanceAs (Fintype (ZMod 3))

/-- Decidable equality on `SignZModThree`. -/
instance instDecidableEqSignZModThree : DecidableEq SignZModThree :=
  inferInstanceAs (DecidableEq (ZMod 3))

/-- Distributive action of `Equiv.Perm (Fin 3)` on `SignZModThree` via the sign character
`Equiv.Perm.sign`. -/
instance instDistribMulActionSignZModThree :
    DistribMulAction (Equiv.Perm (Fin 3)) SignZModThree where
  smul σ m := (Equiv.Perm.sign σ : ℤ) • (m : ZMod 3)
  one_smul m := by
    change (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) • (m : ZMod 3) = (m : ZMod 3)
    simp
  mul_smul σ τ m := by
    change (Equiv.Perm.sign (σ * τ) : ℤ) • (m : ZMod 3) =
      (Equiv.Perm.sign σ : ℤ) • ((Equiv.Perm.sign τ : ℤ) • (m : ZMod 3))
    rw [map_mul, Units.val_mul, mul_smul]
  smul_zero σ := smul_zero (Equiv.Perm.sign σ : ℤ)
  smul_add σ m₁ m₂ := smul_add (Equiv.Perm.sign σ : ℤ) m₁ m₂

/-- `ZMod 3`-linearity of the sign action of `Equiv.Perm (Fin 3)` on `SignZModThree`. -/
instance instSMulCommClassSignZModThree :
    SMulCommClass (Equiv.Perm (Fin 3)) (ZMod 3) SignZModThree where
  smul_comm σ r m := smul_comm (Equiv.Perm.sign σ : ℤ) r (m : ZMod 3)

/-- The transposition `Equiv.swap 0 1` is not in the center of `Equiv.Perm (Fin 3)`. -/
theorem swap_zero_one_not_mem_center_perm_fin3 :
    Equiv.swap (0 : Fin 3) 1 ∉ Submonoid.center (Equiv.Perm (Fin 3)) := by
  intro hmem
  have hcomm : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 :=
    Submonoid.mem_center_iff.1 hmem (Equiv.swap (1 : Fin 3) 2)
  have h0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ (f 0).val) hcomm
  simp [Equiv.swap_apply_def] at h0

/-- The non-central transposition `Equiv.swap 0 1` acts on `SignZModThree` by scalar multiplication
with `-1 : ZMod 3`. -/
theorem swap_zero_one_smul_signZModThree (x : SignZModThree) :
    Equiv.swap (0 : Fin 3) 1 • x = (-1 : ZMod 3) • x := by
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by simp)
  change (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) • (x : ZMod 3) =
    (-1 : ZMod 3) • (x : ZMod 3)
  rw [hsign, Units.val_neg, Units.val_one, neg_one_smul, neg_one_smul]

/-- In `ZMod 3`, the scalar difference `(-1 : ZMod 3) - 1 = 1` is a unit. -/
theorem isUnit_neg_two_zmod_three : IsUnit ((-1 : ZMod 3) - 1) :=
  isUnit_neg_two_zmod_pow_of_odd_prime (p := 3) Nat.prime_three (by omega) 1

private theorem swap_apply_val_zmod3 {x y : Fin 3} (hxy : x ≠ y) (i : Fin 3) :
    ((Equiv.swap x y i).val : ZMod 3) =
      ((Equiv.swap x y 0).val : ZMod 3) - (i.val : ZMod 3) := by
  fin_cases x <;> fin_cases y <;> fin_cases i <;>
    simp_all [Equiv.swap_apply_def] <;> rfl

private theorem perm_fin3_apply_val_zmod3 (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    ((σ i).val : ZMod 3) =
      ((σ 0).val : ZMod 3) + (Equiv.Perm.sign σ : ℤ) • (i.val : ZMod 3) := by
  refine σ.swap_induction_on ?_ fun π x y hxy ih ↦ ?_
  · simp
  · have hswap_i := swap_apply_val_zmod3 hxy (π i)
    have hswap_0 := swap_apply_val_zmod3 hxy (π 0)
    have hsign : (Equiv.Perm.sign (Equiv.swap x y * π) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one,
        neg_one_mul]
    change ((Equiv.swap x y (π i)).val : ZMod 3) =
      ((Equiv.swap x y (π 0)).val : ZMod 3) +
        (Equiv.Perm.sign (Equiv.swap x y * π) : ℤ) • (i.val : ZMod 3)
    rw [hswap_i, hswap_0, ih, hsign, neg_zsmul]
    abel

/-- Explicit non-coboundary 1-cocycle `Equiv.Perm (Fin 3) → SignZModThree` sending `ρ^i τ^j ↦ i`
for `ρ = (0 1 2)` and `τ = (0 1)`. -/
@[expose] def signZModThreeCocycle (σ : Equiv.Perm (Fin 3)) : SignZModThree :=
  (show SignZModThree from ((σ 0).val : ZMod 3)) -
    principalOneCoboundary (Equiv.Perm (Fin 3)) (show SignZModThree from (1 : ZMod 3)) σ

/-- `signZModThreeCocycle` satisfies `IsOneCocycle`. -/
theorem isOneCocycle_signZModThreeCocycle :
    IsOneCocycle (Equiv.Perm (Fin 3)) SignZModThree signZModThreeCocycle := by
  have hbase : IsOneCocycle (Equiv.Perm (Fin 3)) SignZModThree
      (fun σ : Equiv.Perm (Fin 3) ↦ (show SignZModThree from ((σ 0).val : ZMod 3))) := by
    rw [isOneCocycle_iff]
    intro σ τ
    exact perm_fin3_apply_val_zmod3 σ (τ 0)
  exact hbase.sub (isOneCocycle_principalOneCoboundary (show SignZModThree from (1 : ZMod 3)))

/-- `signZModThreeCocycle` is not a principal 1-coboundary because every coboundary vanishes on the
even 3-cycle `(0 1 2) = swap 0 1 * swap 1 2` whereas `signZModThreeCocycle` evaluates to `1`. -/
theorem signZModThreeCocycle_not_mem_oneCoboundaryAddSubgroup :
    signZModThreeCocycle ∉ oneCoboundaryAddSubgroup (Equiv.Perm (Fin 3)) SignZModThree := by
  rw [mem_oneCoboundaryAddSubgroup_iff]
  rintro ⟨m, hm⟩
  set ρ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2
  have hsign : Equiv.Perm.sign ρ = 1 := by
    rw [map_mul, Equiv.Perm.sign_swap (by simp), Equiv.Perm.sign_swap (by simp)]
    simp
  have hsmul : ∀ x : SignZModThree, ρ • x = x := fun x ↦ by
    change (Equiv.Perm.sign ρ : ℤ) • (x : ZMod 3) = (x : ZMod 3)
    rw [hsign, Units.val_one, one_zsmul]
  have hcob_m : principalOneCoboundary (Equiv.Perm (Fin 3)) m ρ = 0 := by
    rw [principalOneCoboundary_apply, hsmul m, sub_self]
  have hcob_one : principalOneCoboundary (Equiv.Perm (Fin 3))
      (show SignZModThree from (1 : ZMod 3)) ρ = 0 := by
    rw [principalOneCoboundary_apply, hsmul, sub_self]
  have hval : principalOneCoboundary (Equiv.Perm (Fin 3)) m ρ = signZModThreeCocycle ρ :=
    congrFun hm ρ
  have hc_zero : signZModThreeCocycle ρ = 0 := by
    rw [← hval, hcob_m]
  have hc_eq : signZModThreeCocycle ρ = (show SignZModThree from ((ρ 0).val : ZMod 3)) := by
    change (show SignZModThree from ((ρ 0).val : ZMod 3)) -
      principalOneCoboundary (Equiv.Perm (Fin 3)) (show SignZModThree from (1 : ZMod 3)) ρ =
      (show SignZModThree from ((ρ 0).val : ZMod 3))
    rw [hcob_one, sub_zero]
  have hrho0 : (ρ 0).val = 1 := by simp [ρ, Equiv.swap_apply_def]
  have hone_eq_zero : (1 : ZMod 3) = 0 := by
    have hv : (((ρ 0).val : ZMod 3)) = (0 : ZMod 3) :=
      hc_eq.symm.trans hc_zero
    rw [hrho0] at hv
    exact hv
  exact one_ne_zero hone_eq_zero

/-- Sharpness of centrality: `FirstCohomology (Equiv.Perm (Fin 3)) SignZModThree` is nontrivial even
though the non-central element `Equiv.swap 0 1` acts as scalar multiplication by `u = -1 : ZMod 3`
with `IsUnit (u - 1)`. -/
theorem nontrivial_firstCohomology_perm_fin3_sign_zmod3 :
    Nontrivial (FirstCohomology (Equiv.Perm (Fin 3)) SignZModThree) := by
  refine ⟨firstCohomologyMk (Equiv.Perm (Fin 3)) SignZModThree
    ⟨signZModThreeCocycle, isOneCocycle_signZModThreeCocycle⟩, 0, ?_⟩
  rw [ne_eq, firstCohomologyMk_eq_zero_iff]
  exact signZModThreeCocycle_not_mem_oneCoboundaryAddSubgroup

/-- Non-tautology witness: `(ZMod 3, Equiv.Perm (Fin 3), SignZModThree)` does not satisfy
`HasInvertibleCentralHomothety` (indeed `Z(S₃) = 1`). -/
theorem not_hasInvertibleCentralHomothety_perm_fin3_sign_zmod3 :
    ¬ HasInvertibleCentralHomothety (ZMod 3) (Equiv.Perm (Fin 3)) SignZModThree := by
  intro h
  obtain ⟨x, y, hxy⟩ := nontrivial_firstCohomology_perm_fin3_sign_zmod3
  exact hxy ((subsingleton_firstCohomology_of_hasInvertibleCentralHomothety h).elim x y)

end NonCentralPermFinThree

end SharpnessCounterexamples

end PaperLib.NumberTheory
