/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Selmer.Cocycle
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Linear Inflation–Restriction Exactness and Selmer Restriction Injectivity

This module develops the degree-one algebraic and `R`-linear inflation–restriction exact sequence
on `NumberTheory.FirstCohomology`, identifies `FirstCohomology N M` under a trivial `N`-action
with `Additive N →+ M` (and `G`-conjugation invariants with `G`-equivariant homomorphisms),
establishes global Selmer restriction injectivity criteria for `NumberTheory.selmerModule` and
`TauCeti.ContCohomology.SelmerStructure.selmerGroup`, and constructs concrete witnesses on
`Equiv.Perm (Fin 3)` and `Multiplicative (ZMod 4)`.

## Main declarations

* `NumberTheory.instDistribMulActionQuotientFixedPointsSubmodule`,
  `NumberTheory.instSMulCommClassQuotientFixedPointsSubmodule`,
  `NumberTheory.fixedPointsSubmoduleLinearEquivOfTrivial`,
  `NumberTheory.firstCohomologyLinearCongr`,
  `NumberTheory.firstCohomologyFixedPointsSubmoduleAddEquiv`: quotient `G ⧸ N`-action on
  `fixedPointsSubmodule R N M` and `R`-linear cohomology transport equivalences.
* `NumberTheory.inflateOneCocycle`, `NumberTheory.firstCohomologyInflation`,
  `NumberTheory.firstCohomologyInflationLinear`, `NumberTheory.pullbackOneCocycle`,
  `NumberTheory.firstCohomologyPullback`, `NumberTheory.firstCohomologyPullbackLinear`,
  `NumberTheory.restrictOneCocycle`, `NumberTheory.firstCohomologyRestriction`,
  `NumberTheory.firstCohomologyRestrictionLinear`, `NumberTheory.conjOneCocycle`,
  `NumberTheory.conjFirstCohomology`, `NumberTheory.conjFirstCohomologyLinear`,
  `NumberTheory.firstCohomologyConjInvariants`,
  `NumberTheory.firstCohomologyConjInvariantsSubmodule`.
* `NumberTheory.conjFirstCohomology_mem_normal_eq_self`,
  `NumberTheory.firstCohomologyRestriction_mem_conjInvariants`,
  `NumberTheory.firstCohomologyInflation_injective`,
  `NumberTheory.firstCohomologyInflationLinear_injective`,
  `NumberTheory.firstCohomologyRestriction_comp_inflation`,
  `NumberTheory.range_firstCohomologyInflation_eq_ker_restriction`,
  `NumberTheory.range_firstCohomologyInflationLinear_eq_ker_restrictionLinear`,
  `NumberTheory.range_firstCohomologyPullbackLinear_eq_ker_restrictionLinear`.
* `NumberTheory.oneCoboundaryAddSubgroup_eq_bot_of_trivial_action`,
  `NumberTheory.oneCoboundarySubmodule_eq_bot_of_trivial_action`,
  `NumberTheory.firstCohomologyLinearEquivAddHomOfTrivial`,
  `NumberTheory.mem_conjInvariants_iff_equivariant_of_trivial_action`,
  `NumberTheory.firstCohomologyRestrictionLinear_injective_of_subsingleton`,
  `NumberTheory.selmerRestriction_injective_of_disjoint_inflation`,
  `NumberTheory.selmerRestriction_injective_of_subsingleton_quotient`,
  `NumberTheory.selmerRestriction_injective_of_surjective_subsingleton`,
  `NumberTheory.contSelmerGroup_restriction_injective_of_subsingleton`,
  `NumberTheory.exists_nontrivial_selmerRestriction_injective_witness`,
  `NumberTheory.not_injective_firstCohomologyRestriction_zmod4_zmod2`.
-/

public section

open NumberTheory

namespace PaperLib.NumberTheory

section FixedPointsSubmoduleQuotientAction

variable {R G M : Type*} [Semiring R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M] {N : Subgroup G} [N.Normal]

/-- Distributive `G`-action on `fixedPointsSubmodule R N M` for a normal subgroup `N`. -/
scoped instance instDistribMulActionFixedPointsSubmodule :
    DistribMulAction G (fixedPointsSubmodule R N M) where
  smul g m := ⟨g • m.1, mem_fixedPointsSubmodule_iff.2 fun n ↦ by
    have hconj : (n : G) * g = g * (g⁻¹ * (n : G) * g) := by group
    have hmem : g⁻¹ * (n : G) * g ∈ N := ‹N.Normal›.conj_mem' (n : G) n.2 g
    have hfix : (⟨g⁻¹ * (n : G) * g, hmem⟩ : N) • m.1 = m.1 :=
      (mem_fixedPointsSubmodule_iff.1 m.2) ⟨g⁻¹ * (n : G) * g, hmem⟩
    change (n : G) • (g • m.1) = g • m.1
    rw [← mul_smul, hconj, mul_smul]
    exact congrArg (g • ·) hfix⟩
  one_smul m := Subtype.ext (one_smul G m.1)
  mul_smul g₁ g₂ m := Subtype.ext (mul_smul g₁ g₂ m.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g m₁ m₂ := Subtype.ext (smul_add g m₁.1 m₂.1)

/-- The `G`-action on `fixedPointsSubmodule R N M` commutes with `R`-scalars. -/
scoped instance instSMulCommClassFixedPointsSubmodule :
    SMulCommClass G R (fixedPointsSubmodule R N M) where
  smul_comm g r m := Subtype.ext (smul_comm g r m.1)

/-- Coercing `g • m` from `fixedPointsSubmodule R N M` to `M` yields `g • (m : M)`. -/
@[scoped simp]
theorem coe_smul_fixedPointsSubmodule (g : G) (m : fixedPointsSubmodule R N M) :
    ((g • m : fixedPointsSubmodule R N M) : M) = g • (m : M) := rfl

/-- Quotient distributive `G ⧸ N`-action on `fixedPointsSubmodule R N M` modulo `N`. -/
scoped instance instDistribMulActionQuotientFixedPointsSubmodule :
    DistribMulAction (G ⧸ N) (fixedPointsSubmodule R N M) where
  smul q m := Quotient.liftOn' q (fun g ↦ g • m) fun a b hab ↦ Subtype.ext <| by
    have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
    have hfix : (a⁻¹ * b) • m.1 = m.1 := (mem_fixedPointsSubmodule_iff.1 m.2) ⟨a⁻¹ * b, hmem⟩
    calc
      a • m.1 = a • ((a⁻¹ * b) • m.1) := by rw [hfix]
      _ = b • m.1 := by rw [← mul_smul, mul_inv_cancel_left]
  one_smul m := Subtype.ext (one_smul G m.1)
  mul_smul q₁ q₂ m := QuotientGroup.induction_on q₁ fun g₁ ↦
    QuotientGroup.induction_on q₂ fun g₂ ↦ Subtype.ext (mul_smul g₁ g₂ m.1)
  smul_zero q := QuotientGroup.induction_on q fun g ↦ Subtype.ext (smul_zero g)
  smul_add q m₁ m₂ := QuotientGroup.induction_on q fun g ↦ Subtype.ext (smul_add g m₁.1 m₂.1)

/-- The `G ⧸ N`-action on `fixedPointsSubmodule R N M` commutes with `R`-scalars. -/
scoped instance instSMulCommClassQuotientFixedPointsSubmodule :
    SMulCommClass (G ⧸ N) R (fixedPointsSubmodule R N M) where
  smul_comm q r m := QuotientGroup.induction_on q fun g ↦ Subtype.ext (smul_comm g r m.1)

/-- On `(g : G ⧸ N)`, the quotient action on `fixedPointsSubmodule R N M` is `g • m`. -/
@[scoped simp]
theorem quotient_smul_fixedPointsSubmodule_mk (g : G) (m : fixedPointsSubmodule R N M) :
    (g : G ⧸ N) • m = g • m := rfl

/-- Inclusion of `fixedPointsSubmodule R N M` is equivariant along `QuotientGroup.mk' N`. -/
theorem fixedPointsSubmodule_subtype_mk'_smul (g : G) (m : fixedPointsSubmodule R N M) :
    (fixedPointsSubmodule R N M).subtype (QuotientGroup.mk' N g • m) =
      g • (fixedPointsSubmodule R N M).subtype m := rfl

omit [N.Normal] in
/-- When `N` acts trivially on `M`, `fixedPointsSubmodule R N M = ⊤`. -/
theorem fixedPointsSubmodule_eq_top_of_trivial_action
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m) :
    fixedPointsSubmodule R N M = ⊤ := by
  ext m
  simp only [mem_fixedPointsSubmodule_iff, Submodule.mem_top, iff_true]
  exact fun n ↦ hTriv n m

end FixedPointsSubmoduleQuotientAction

/-- `R`-linear equivalence `fixedPointsSubmodule R N M ≃ₗ[R] M` when `N` acts trivially. -/
@[expose]
def fixedPointsSubmoduleLinearEquivOfTrivial (R : Type*) [Semiring R] {G M : Type*} [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] {N : Subgroup G}
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m) :
    fixedPointsSubmodule R N M ≃ₗ[R] M :=
  LinearEquiv.ofTop (fixedPointsSubmodule R N M)
    (fixedPointsSubmodule_eq_top_of_trivial_action hTriv)

/-- Forward evaluation of `fixedPointsSubmoduleLinearEquivOfTrivial` is coercion to `M`. -/
@[simp]
theorem fixedPointsSubmoduleLinearEquivOfTrivial_apply {R G M : Type*} [Semiring R] [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] {N : Subgroup G}
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m) (m : fixedPointsSubmodule R N M) :
    fixedPointsSubmoduleLinearEquivOfTrivial R hTriv m = (m : M) := rfl

section CompatiblePairFunctoriality

variable {G H M M' : Type*} [Monoid G] [Monoid H] [AddCommGroup M] [AddCommGroup M']
  [DistribMulAction G M] [DistribMulAction H M']

/-- Pulling back a 1-cocycle along a compatible pair `(φ : H →* G, f : M →+ M')` yields a
1-cocycle on `H`. -/
theorem IsOneCocycle.comp_compatiblePair {c : G → M} (hc : IsOneCocycle G M c)
    (φ : H →* G) (f : M →+ M') (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    IsOneCocycle H M' (fun h ↦ f (c (φ h))) :=
  isOneCocycle_iff.2 fun h₁ h₂ ↦ by
    rw [map_mul, isOneCocycle_iff.1 hc (φ h₁) (φ h₂), map_add, hf]

/-- Compatible-pair pullback of 1-cocycles `Z¹(G, M) →+ Z¹(H, M')`. -/
@[expose] def mapOneCocycle (φ : H →* G) (f : M →+ M')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    oneCocycleAddSubgroup G M →+ oneCocycleAddSubgroup H M' where
  toFun c := ⟨fun h ↦ f ((c : G → M) (φ h)), IsOneCocycle.comp_compatiblePair c.2 φ f hf⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero f
  map_add' c₁ c₂ := Subtype.ext <| funext fun h ↦
    map_add f ((c₁ : G → M) (φ h)) ((c₂ : G → M) (φ h))

/-- Evaluating `mapOneCocycle φ f hf c` at `h : H` yields `f (c (φ h))`. -/
@[simp]
theorem mapOneCocycle_apply (φ : H →* G) (f : M →+ M')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (c : oneCocycleAddSubgroup G M) (h : H) :
    (mapOneCocycle φ f hf c : H → M') h = f ((c : G → M) (φ h)) := rfl

/-- Compatible-pair pullback sends principal 1-coboundaries to principal 1-coboundaries. -/
theorem mapOneCocycle_coboundary (φ : H →* G) (f : M →+ M')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (m : M) :
    mapOneCocycle φ f hf (coboundaryToOneCocycleHom G M m) =
      coboundaryToOneCocycleHom H M' (f m) := Subtype.ext <| funext fun h ↦ by
  rw [mapOneCocycle_apply, coboundaryToOneCocycleHom_apply_apply,
    coboundaryToOneCocycleHom_apply_apply, map_sub, hf]

/-- Compatible-pair homomorphism `H¹(G, M) →+ H¹(H, M')` induced on `FirstCohomology`. -/
@[expose] def firstCohomologyMap (φ : H →* G) (f : M →+ M')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    FirstCohomology G M →+ FirstCohomology H M' :=
  QuotientAddGroup.lift
    ((oneCoboundaryAddSubgroup G M).addSubgroupOf (oneCocycleAddSubgroup G M))
    ((firstCohomologyMk H M').comp (mapOneCocycle φ f hf)) fun c hc ↦ by
      rw [AddSubgroup.mem_addSubgroupOf, mem_oneCoboundaryAddSubgroup_iff] at hc
      rcases hc with ⟨m, hm⟩
      have hcm : c = coboundaryToOneCocycleHom G M m := Subtype.ext <| funext fun g ↦ by
        rw [coboundaryToOneCocycleHom_apply_apply, ← principalOneCoboundary_apply]
        exact (congrFun hm g).symm
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hcm, mapOneCocycle_coboundary,
        firstCohomologyMk_eq_zero_iff, coe_coboundaryToOneCocycleHom_apply]
      exact mem_oneCoboundaryAddSubgroup_iff.2 ⟨f m, rfl⟩

/-- On `firstCohomologyMk G M c`, `firstCohomologyMap` evaluates to `[mapOneCocycle φ f hf c]`. -/
@[simp]
theorem firstCohomologyMap_mk (φ : H →* G) (f : M →+ M')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (c : oneCocycleAddSubgroup G M) :
    firstCohomologyMap φ f hf (firstCohomologyMk G M c) =
      firstCohomologyMk H M' (mapOneCocycle φ f hf c) := rfl

/-- Functoriality of `firstCohomologyMap` under composition of compatible pairs. -/
theorem firstCohomologyMap_comp {K M'' : Type*} [Monoid K] [AddCommGroup M'']
    [DistribMulAction K M''] (φ : H →* G) (ψ : K →* H) (f : M →+ M') (g : M' →+ M'')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hg : ∀ (k : K) (m' : M'), g (ψ k • m') = k • g m') :
    (firstCohomologyMap ψ g hg).comp (firstCohomologyMap φ f hf) =
      firstCohomologyMap (φ.comp ψ) (g.comp f) (fun k m ↦ by
        simp only [AddMonoidHom.comp_apply, MonoidHom.comp_apply, hf, hg]) := by
  ext x
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rfl

/-- Pullback along the identity compatible pair is the identity on `FirstCohomology`. -/
@[simp]
theorem firstCohomologyMap_id :
    firstCohomologyMap (MonoidHom.id G) (AddMonoidHom.id M) (fun _ _ ↦ rfl) =
      AddMonoidHom.id (FirstCohomology G M) := by
  ext x
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rfl

/-- `R`-linear compatible-pair homomorphism `H¹(G, M) →ₗ[R] H¹(H, M')` on `FirstCohomology`. -/
@[expose] def firstCohomologyMapLinear (R : Type*) [Ring R] [Module R M] [Module R M']
    [SMulCommClass G R M] [SMulCommClass H R M'] (φ : H →* G) (f : M →ₗ[R] M')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    FirstCohomology G M →ₗ[R] FirstCohomology H M' :=
  have hf' : ∀ (h : H) (m : M), f.toAddMonoidHom (φ h • m) = h • f.toAddMonoidHom m := hf
  { toAddHom := (firstCohomologyMap φ f.toAddMonoidHom hf').toAddHom
    map_smul' := fun r x ↦ by
      obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
      have h1 : firstCohomologyMap φ f.toAddMonoidHom hf'
          (firstCohomologyMk G M ⟨r • (c : G → M), c.2.smul r⟩) =
        firstCohomologyMk H M'
          (mapOneCocycle φ f.toAddMonoidHom hf' ⟨r • (c : G → M), c.2.smul r⟩) := rfl
      have h2 : firstCohomologyMap φ f.toAddMonoidHom hf' (firstCohomologyMk G M c) =
        firstCohomologyMk H M' (mapOneCocycle φ f.toAddMonoidHom hf' c) := rfl
      change firstCohomologyMap φ f.toAddMonoidHom hf'
          (firstCohomologyMk G M ⟨r • (c : G → M), c.2.smul r⟩) =
        r • firstCohomologyMap φ f.toAddMonoidHom hf' (firstCohomologyMk G M c)
      rw [h1, h2, smul_firstCohomologyMk]
      exact congrArg (firstCohomologyMk H M')
        (Subtype.ext <| funext fun h ↦ map_smul f r ((c : G → M) (φ h))) }

/-- Pointwise agreement of `firstCohomologyMapLinear` with `firstCohomologyMap`. -/
theorem firstCohomologyMapLinear_apply {R : Type*} [Ring R] [Module R M] [Module R M']
    [SMulCommClass G R M] [SMulCommClass H R M'] (φ : H →* G) (f : M →ₗ[R] M')
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (x : FirstCohomology G M) :
    firstCohomologyMapLinear R φ f hf x =
      firstCohomologyMap φ f.toAddMonoidHom hf x := rfl

/-- `R`-linear equivalence `H¹(G, M) ≃ₗ[R] H¹(H, M')` induced by `e : H ≃* G` and compatible
`f : M ≃ₗ[R] M'`. -/
@[expose] def firstCohomologyLinearCongr (R : Type*) [Ring R] [Module R M] [Module R M']
    [SMulCommClass G R M] [SMulCommClass H R M']
    (e : H ≃* G) (f : M ≃ₗ[R] M') (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m) :
    FirstCohomology G M ≃ₗ[R] FirstCohomology H M' :=
  have hf_inv : ∀ (g : G) (m' : M'), f.symm (e.symm g • m') = g • f.symm m' := fun g m' ↦
    f.injective <| calc
      f (f.symm (e.symm g • m')) = e.symm g • m' := f.apply_symm_apply _
      _ = e.symm g • f (f.symm m') := by rw [f.apply_symm_apply]
      _ = f (e (e.symm g) • f.symm m') := (hf (e.symm g) (f.symm m')).symm
      _ = f (g • f.symm m') := by rw [e.apply_symm_apply]
  { toLinearMap := firstCohomologyMapLinear R e.toMonoidHom f.toLinearMap hf
    invFun := firstCohomologyMapLinear R e.symm.toMonoidHom f.symm.toLinearMap hf_inv
    left_inv := fun x ↦ by
      obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
      refine congrArg (firstCohomologyMk G M) (Subtype.ext <| funext fun g ↦ ?_)
      change f.symm (f ((c : G → M) (e (e.symm g)))) = (c : G → M) g
      rw [f.symm_apply_apply, e.apply_symm_apply]
    right_inv := fun y ↦ by
      obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective y
      refine congrArg (firstCohomologyMk H M') (Subtype.ext <| funext fun h ↦ ?_)
      change f (f.symm ((c : H → M') (e.symm (e h)))) = (c : H → M') h
      rw [f.apply_symm_apply, e.symm_apply_apply] }

/-- Forward evaluation of `firstCohomologyLinearCongr` agrees with `firstCohomologyMapLinear`. -/
@[simp]
theorem firstCohomologyLinearCongr_apply {R : Type*} [Ring R] [Module R M] [Module R M']
    [SMulCommClass G R M] [SMulCommClass H R M'] (e : H ≃* G) (f : M ≃ₗ[R] M')
    (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m) (x : FirstCohomology G M) :
    firstCohomologyLinearCongr R e f hf x =
      firstCohomologyMapLinear R e.toMonoidHom f.toLinearMap hf x := rfl

end CompatiblePairFunctoriality

/-- Additive equivalence `FirstCohomology (G ⧸ N) (fixedPointsSubmodule R N M) ≃+
FirstCohomology (G ⧸ N) (FixedPoints.addSubgroup N M)` comparing invariant carriers. -/
@[expose]
def firstCohomologyFixedPointsSubmoduleAddEquiv (R : Type*) [Ring R] {G M : Type*} [Group G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (N : Subgroup G) [N.Normal] :
    FirstCohomology (G ⧸ N) (fixedPointsSubmodule R N M) ≃+
      FirstCohomology (G ⧸ N) (FixedPoints.addSubgroup N M) :=
  let fwdCoeff : fixedPointsSubmodule R N M →+ FixedPoints.addSubgroup N M :=
    ⟨⟨fun m ↦ ⟨m.1, (FixedPoints.mem_addSubgroup N M m.1).2 (mem_fixedPointsSubmodule_iff.1 m.2)⟩,
      rfl⟩, fun _ _ ↦ rfl⟩
  let invCoeff : FixedPoints.addSubgroup N M →+ fixedPointsSubmodule R N M :=
    ⟨⟨fun m ↦ ⟨m.1, mem_fixedPointsSubmodule_iff.2 ((FixedPoints.mem_addSubgroup N M m.1).1 m.2)⟩,
      rfl⟩, fun _ _ ↦ rfl⟩
  let fwd := firstCohomologyMap (MonoidHom.id (G ⧸ N)) fwdCoeff fun q _ ↦
    QuotientGroup.induction_on q fun _ ↦ rfl
  let inv := firstCohomologyMap (MonoidHom.id (G ⧸ N)) invCoeff fun q _ ↦
    QuotientGroup.induction_on q fun _ ↦ rfl
  { toFun := fwd
    invFun := inv
    left_inv := fun x ↦ by
      change (inv.comp fwd) x = x
      rw [firstCohomologyMap_comp]
      exact DFunLike.congr_fun firstCohomologyMap_id x
    right_inv := fun y ↦ by
      change (fwd.comp inv) y = y
      rw [firstCohomologyMap_comp]
      exact DFunLike.congr_fun firstCohomologyMap_id y
    map_add' := map_add fwd }

section Inflation

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Inflate a 1-cocycle on `G ⧸ N` with values in `FixedPoints.addSubgroup N M` to `G`. -/
@[expose] def inflateOneCocycle (N : Subgroup G) [N.Normal] :
    oneCocycleAddSubgroup (G ⧸ N) (FixedPoints.addSubgroup N M) →+ oneCocycleAddSubgroup G M :=
  mapOneCocycle (QuotientGroup.mk' N) (FixedPoints.addSubgroup N M).subtype
    N.fixedPoints_subtype_mk'_smul

/-- Evaluating `inflateOneCocycle N c` at `g : G` evaluates `c` at `(g : G ⧸ N)`. -/
@[simp]
theorem inflateOneCocycle_apply (N : Subgroup G) [N.Normal]
    (c : oneCocycleAddSubgroup (G ⧸ N) (FixedPoints.addSubgroup N M)) (g : G) :
    (inflateOneCocycle N c : G → M) g =
      ((c : G ⧸ N → FixedPoints.addSubgroup N M) (g : G ⧸ N) : M) := rfl

/-- Degree-one inflation homomorphism `Inf : H¹(G ⧸ N, M^N) →+ H¹(G, M)`. -/
@[expose] def firstCohomologyInflation (N : Subgroup G) [N.Normal] :
    FirstCohomology (G ⧸ N) (FixedPoints.addSubgroup N M) →+ FirstCohomology G M :=
  firstCohomologyMap (QuotientGroup.mk' N) (FixedPoints.addSubgroup N M).subtype
    N.fixedPoints_subtype_mk'_smul

/-- On cocycle classes, `firstCohomologyInflation N` sends `[c]` to `[inflateOneCocycle N c]`. -/
@[simp]
theorem firstCohomologyInflation_mk (N : Subgroup G) [N.Normal]
    (c : oneCocycleAddSubgroup (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    firstCohomologyInflation N (firstCohomologyMk _ _ c) =
      firstCohomologyMk G M (inflateOneCocycle N c) := rfl

/-- `R`-linear degree-one inflation homomorphism `Inf : H¹(G ⧸ N, M^N) →ₗ[R] H¹(G, M)` on
`fixedPointsSubmodule R N M`. -/
@[expose] def firstCohomologyInflationLinear (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M]
    (N : Subgroup G) [N.Normal] :
    FirstCohomology (G ⧸ N) (fixedPointsSubmodule R N M) →ₗ[R] FirstCohomology G M :=
  firstCohomologyMapLinear R (QuotientGroup.mk' N) (fixedPointsSubmodule R N M).subtype
    fixedPointsSubmodule_subtype_mk'_smul

/-- Compatibility of `firstCohomologyInflationLinear` with `firstCohomologyInflation` via
`firstCohomologyFixedPointsSubmoduleAddEquiv`. -/
theorem firstCohomologyInflation_fixedPointsSubmoduleAddEquiv_apply
    (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M] (N : Subgroup G) [N.Normal]
    (x : FirstCohomology (G ⧸ N) (fixedPointsSubmodule R N M)) :
    firstCohomologyInflation N (firstCohomologyFixedPointsSubmoduleAddEquiv R N x) =
      firstCohomologyInflationLinear R N x :=
  QuotientAddGroup.induction_on x fun _ ↦ rfl

end Inflation

section Pullback

variable {G Γ M : Type*} [Monoid G] [Monoid Γ] [AddCommGroup M]
  [DistribMulAction G M] [DistribMulAction Γ M]

/-- Pull back a 1-cocycle on `Γ` along `π : G →* Γ` when `G` acts on `M` via `π`. -/
@[expose] def pullbackOneCocycle (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) :
    oneCocycleAddSubgroup Γ M →+ oneCocycleAddSubgroup G M :=
  mapOneCocycle π (AddMonoidHom.id M) fun g m ↦ (hπ g m).symm

/-- Evaluating `pullbackOneCocycle π hπ c` at `g : G` yields `c (π g)`. -/
@[simp]
theorem pullbackOneCocycle_apply (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m)
    (c : oneCocycleAddSubgroup Γ M) (g : G) :
    (pullbackOneCocycle π hπ c : G → M) g = (c : Γ → M) (π g) := rfl

/-- Pullback/inflation homomorphism `H¹(Γ, M) →+ H¹(G, M)` along `π : G →* Γ`. -/
@[expose] def firstCohomologyPullback (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) :
    FirstCohomology Γ M →+ FirstCohomology G M :=
  firstCohomologyMap π (AddMonoidHom.id M) fun g m ↦ (hπ g m).symm

/-- On cocycle classes, `firstCohomologyPullback` sends `[c]` to `[pullbackOneCocycle π hπ c]`. -/
@[simp]
theorem firstCohomologyPullback_mk (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m)
    (c : oneCocycleAddSubgroup Γ M) :
    firstCohomologyPullback π hπ (firstCohomologyMk Γ M c) =
      firstCohomologyMk G M (pullbackOneCocycle π hπ c) := rfl

/-- `R`-linear pullback/inflation map `H¹(Γ, M) →ₗ[R] H¹(G, M)` along `π : G →* Γ`. -/
@[expose] def firstCohomologyPullbackLinear (R : Type*) [Ring R] [Module R M]
    [SMulCommClass G R M] [SMulCommClass Γ R M]
    (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) :
    FirstCohomology Γ M →ₗ[R] FirstCohomology G M :=
  firstCohomologyMapLinear R π LinearMap.id fun g m ↦ (hπ g m).symm

/-- Pointwise agreement of `firstCohomologyPullbackLinear` and `firstCohomologyPullback`. -/
@[simp]
theorem firstCohomologyPullbackLinear_apply {R : Type*} [Ring R] [Module R M]
    [SMulCommClass G R M] [SMulCommClass Γ R M]
    (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) (x : FirstCohomology Γ M) :
    firstCohomologyPullbackLinear R π hπ x = firstCohomologyPullback π hπ x := rfl

end Pullback

section Restriction

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Restrict a 1-cocycle on `G` to `N : Subgroup G`. -/
@[expose] def restrictOneCocycle (N : Subgroup G) :
    oneCocycleAddSubgroup G M →+ oneCocycleAddSubgroup N M :=
  mapOneCocycle N.subtype (AddMonoidHom.id M) fun _ _ ↦ rfl

/-- Evaluating `restrictOneCocycle N c` at `n : N` yields `c (n : G)`. -/
@[simp]
theorem restrictOneCocycle_apply (N : Subgroup G) (c : oneCocycleAddSubgroup G M) (n : N) :
    (restrictOneCocycle N c : N → M) n = (c : G → M) (n : G) := rfl

/-- Degree-one restriction homomorphism `Res : H¹(G, M) →+ H¹(N, M)`. -/
@[expose] def firstCohomologyRestriction (N : Subgroup G) :
    FirstCohomology G M →+ FirstCohomology N M :=
  firstCohomologyMap N.subtype (AddMonoidHom.id M) fun _ _ ↦ rfl

/-- On cocycle classes, `firstCohomologyRestriction N` sends `[c]` to `[restrictOneCocycle N c]`. -/
@[simp]
theorem firstCohomologyRestriction_mk (N : Subgroup G) (c : oneCocycleAddSubgroup G M) :
    firstCohomologyRestriction N (firstCohomologyMk G M c) =
      firstCohomologyMk N M (restrictOneCocycle N c) := rfl

/-- `R`-linear degree-one restriction homomorphism `Res : H¹(G, M) →ₗ[R] H¹(N, M)`. -/
@[expose]
def firstCohomologyRestrictionLinear (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M]
    (N : Subgroup G) : FirstCohomology G M →ₗ[R] FirstCohomology N M :=
  firstCohomologyMapLinear R N.subtype LinearMap.id fun _ _ ↦ rfl

/-- Pointwise agreement of `firstCohomologyRestrictionLinear` and `firstCohomologyRestriction`. -/
@[simp]
theorem firstCohomologyRestrictionLinear_apply {R : Type*} [Ring R] [Module R M]
    [SMulCommClass G R M] (N : Subgroup G) (x : FirstCohomology G M) :
    firstCohomologyRestrictionLinear R N x = firstCohomologyRestriction N x := rfl

end Restriction

section Conjugation

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Inverse-conjugation group endomorphism `n ↦ g⁻¹ * n * g` on a normal subgroup `N ≤ G`. -/
@[expose] def normalInvConjHom (N : Subgroup G) [N.Normal] (g : G) : N →* N where
  toFun n := ⟨g⁻¹ * (n : G) * g, ‹N.Normal›.conj_mem' (n : G) n.2 g⟩
  map_one' := Subtype.ext <| by simp
  map_mul' n₁ n₂ := Subtype.ext <| by
    simp only [Subgroup.coe_mul]
    group

/-- Compatibility of `normalInvConjHom N g` with `g • ·` on `M`. -/
theorem normalInvConjHom_compatible (N : Subgroup G) [N.Normal] (g : G) (n : N) (m : M) :
    DistribSMul.toAddMonoidHom M g (normalInvConjHom N g n • m) =
      n • DistribSMul.toAddMonoidHom M g m := by
  simp only [DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def, normalInvConjHom,
    MonoidHom.coe_mk, OneHom.coe_mk, ← mul_smul]
  have hmul : g * (g⁻¹ * (n : G) * g) = (n : G) * g := by group
  rw [hmul]

/-- Conjugation action of `g : G` on `oneCocycleAddSubgroup N M`: `(g • d)(n) = g • d(g⁻¹ n g)`. -/
@[expose] def conjOneCocycle (N : Subgroup G) [N.Normal] (g : G) :
    oneCocycleAddSubgroup N M →+ oneCocycleAddSubgroup N M :=
  mapOneCocycle (normalInvConjHom N g) (DistribSMul.toAddMonoidHom M g)
    (normalInvConjHom_compatible N g)

/-- Evaluating `conjOneCocycle N g d` at `n : N` yields `g • d ⟨g⁻¹ * n * g, _⟩`. -/
@[simp]
theorem conjOneCocycle_apply (N : Subgroup G) [N.Normal] (g : G)
    (d : oneCocycleAddSubgroup N M) (n : N) :
    (conjOneCocycle N g d : N → M) n =
      g • (d : N → M) ⟨g⁻¹ * (n : G) * g, ‹N.Normal›.conj_mem' (n : G) n.2 g⟩ := rfl

/-- Conjugation endomorphism `conj_g : H¹(N, M) →+ H¹(N, M)` induced by `g : G`. -/
@[expose] def conjFirstCohomology (N : Subgroup G) [N.Normal] (g : G) :
    FirstCohomology N M →+ FirstCohomology N M :=
  firstCohomologyMap (normalInvConjHom N g) (DistribSMul.toAddMonoidHom M g)
    (normalInvConjHom_compatible N g)

/-- On cocycle classes, `conjFirstCohomology N g` sends `[d]` to `[conjOneCocycle N g d]`. -/
@[simp]
theorem conjFirstCohomology_mk (N : Subgroup G) [N.Normal] (g : G)
    (d : oneCocycleAddSubgroup N M) :
    conjFirstCohomology N g (firstCohomologyMk N M d) =
      firstCohomologyMk N M (conjOneCocycle N g d) := rfl

/-- `R`-linear conjugation endomorphism `conj_g : H¹(N, M) →ₗ[R] H¹(N, M)`. -/
@[expose] def conjFirstCohomologyLinear (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M]
    (N : Subgroup G) [N.Normal] (g : G) : FirstCohomology N M →ₗ[R] FirstCohomology N M :=
  firstCohomologyMapLinear R (normalInvConjHom N g) (DistribSMul.toLinearMap R M g)
    (normalInvConjHom_compatible N g)

/-- Pointwise agreement of `conjFirstCohomologyLinear` and `conjFirstCohomology`. -/
@[simp]
theorem conjFirstCohomologyLinear_apply {R : Type*} [Ring R] [Module R M]
    [SMulCommClass G R M] (N : Subgroup G) [N.Normal] (g : G) (x : FirstCohomology N M) :
    conjFirstCohomologyLinear R N g x = conjFirstCohomology N g x := rfl

/-- Additive subgroup `H¹(N, M)^G ≤ H¹(N, M)` of `G`-conjugation-invariant cohomology classes. -/
@[expose] def firstCohomologyConjInvariants (N : Subgroup G) [N.Normal] :
    AddSubgroup (FirstCohomology N M) where
  carrier := {y | ∀ g : G, conjFirstCohomology N g y = y}
  zero_mem' g := map_zero (conjFirstCohomology N g)
  add_mem' hy₁ hy₂ g := by rw [map_add, hy₁ g, hy₂ g]
  neg_mem' hy g := by rw [map_neg, hy g]

/-- Membership in `firstCohomologyConjInvariants N` means invariance under all `conj_g`. -/
theorem mem_firstCohomologyConjInvariants_iff {N : Subgroup G} [N.Normal]
    {y : FirstCohomology N M} :
    y ∈ firstCohomologyConjInvariants N ↔ ∀ g : G, conjFirstCohomology N g y = y := Iff.rfl

/-- `R`-submodule `H¹(N, M)^G ≤ H¹(N, M)` of `G`-conjugation-invariant cohomology classes. -/
@[expose] def firstCohomologyConjInvariantsSubmodule (R : Type*) [Ring R] [Module R M]
    [SMulCommClass G R M] (N : Subgroup G) [N.Normal] :
    Submodule R (FirstCohomology N M) where
  carrier := {y | ∀ g : G, conjFirstCohomology N g y = y}
  zero_mem' g := map_zero (conjFirstCohomology N g)
  add_mem' hy₁ hy₂ g := by rw [map_add, hy₁ g, hy₂ g]
  smul_mem' r y hy g := by
    rw [← conjFirstCohomologyLinear_apply (R := R), map_smul,
      conjFirstCohomologyLinear_apply, hy g]

/-- Membership in `firstCohomologyConjInvariantsSubmodule` means invariance under all `conj_g`. -/
theorem mem_firstCohomologyConjInvariantsSubmodule_iff {R : Type*} [Ring R] [Module R M]
    [SMulCommClass G R M] {N : Subgroup G} [N.Normal] {y : FirstCohomology N M} :
    y ∈ firstCohomologyConjInvariantsSubmodule R N ↔
      ∀ g : G, conjFirstCohomology N g y = y := Iff.rfl

end Conjugation

section ConjugationProperties

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
  (N : Subgroup G) [N.Normal]

/-- Cochain-level conjugation identity: on a 1-cocycle `c` of `G`, conjugating `c|_N` by `g`
differs from `c|_N` by `principalOneCoboundary N (c g)`. -/
theorem conjOneCocycle_restrictOneCocycle_sub_eq_coboundary
    (c : oneCocycleAddSubgroup G M) (g : G) :
    ((conjOneCocycle N g (restrictOneCocycle N c) - restrictOneCocycle N c :
      oneCocycleAddSubgroup N M) : N → M) =
      principalOneCoboundary N ((c : G → M) g) := by
  funext n
  have h₁ : (c : G → M) ((n : G) * g) = (c : G → M) (n : G) + (n : G) • (c : G → M) g :=
    isOneCocycle_iff.1 c.2 (n : G) g
  have h₂ : (c : G → M) (g * (g⁻¹ * (n : G) * g)) =
      (c : G → M) g + g • (c : G → M) (g⁻¹ * (n : G) * g) :=
    isOneCocycle_iff.1 c.2 g (g⁻¹ * (n : G) * g)
  have hmul : (n : G) * g = g * (g⁻¹ * (n : G) * g) := by group
  rw [hmul] at h₁
  have heq : (c : G → M) (n : G) + (n : G) • (c : G → M) g =
      (c : G → M) g + g • (c : G → M) (g⁻¹ * (n : G) * g) := h₁.symm.trans h₂
  simp only [AddSubgroup.coe_sub, Pi.sub_apply, conjOneCocycle_apply, restrictOneCocycle_apply,
    principalOneCoboundary_apply, Subgroup.smul_def]
  rw [sub_eq_sub_iff_add_eq_add, add_comm (g • _) _, ← heq, add_comm]

variable {N} in
/-- Inner conjugation by any element `n₀ ∈ N` acts trivially on `FirstCohomology N M`. -/
theorem conjFirstCohomology_mem_normal_eq_self {n₀ : G} (hn₀ : n₀ ∈ N)
    (x : FirstCohomology N M) :
    conjFirstCohomology N n₀ x = x := by
  obtain ⟨d, rfl⟩ := firstCohomologyMk_surjective x
  rw [conjFirstCohomology_mk, firstCohomologyMk_eq_iff, mem_oneCoboundaryAddSubgroup_iff]
  let u : N := ⟨n₀, hn₀⟩
  refine ⟨(d : N → M) u, ?_⟩
  funext n
  have h₁ : (d : N → M) (n * u) = (d : N → M) n + n • (d : N → M) u :=
    isOneCocycle_iff.1 d.2 n u
  have h₂ : (d : N → M) (u * (u⁻¹ * n * u)) =
      (d : N → M) u + u • (d : N → M) (u⁻¹ * n * u) :=
    isOneCocycle_iff.1 d.2 u (u⁻¹ * n * u)
  have hmul : n * u = u * (u⁻¹ * n * u) := by group
  rw [hmul] at h₁
  have heq : (d : N → M) n + n • (d : N → M) u =
      (d : N → M) u + u • (d : N → M) (u⁻¹ * n * u) := h₁.symm.trans h₂
  have hsub : (⟨n₀⁻¹ * (n : G) * n₀, ‹N.Normal›.conj_mem' (n : G) n.2 n₀⟩ : N) =
      u⁻¹ * n * u := Subtype.ext rfl
  simp only [Pi.sub_apply, conjOneCocycle_apply, principalOneCoboundary_apply, hsub]
  have hu_smul : n₀ • (d : N → M) (u⁻¹ * n * u) = u • (d : N → M) (u⁻¹ * n * u) := rfl
  rw [hu_smul, sub_eq_sub_iff_add_eq_add, add_comm (n • _) _, heq, add_comm]

/-- Restriction of `x : FirstCohomology G M` to a normal subgroup `N` is `G`-invariant. -/
theorem firstCohomologyRestriction_mem_conjInvariants (x : FirstCohomology G M) :
    firstCohomologyRestriction N x ∈ firstCohomologyConjInvariants N := by
  rw [mem_firstCohomologyConjInvariants_iff]
  intro g
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rw [firstCohomologyRestriction_mk, conjFirstCohomology_mk, firstCohomologyMk_eq_iff,
    mem_oneCoboundaryAddSubgroup_iff]
  exact ⟨(c : G → M) g, (conjOneCocycle_restrictOneCocycle_sub_eq_coboundary N c g).symm⟩

/-- `R`-linear restriction of `x : FirstCohomology G M` lies in
`firstCohomologyConjInvariantsSubmodule R N`. -/
theorem firstCohomologyRestrictionLinear_mem_conjInvariantsSubmodule
    (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M] (x : FirstCohomology G M) :
    firstCohomologyRestrictionLinear R N x ∈ firstCohomologyConjInvariantsSubmodule R N := by
  rw [mem_firstCohomologyConjInvariantsSubmodule_iff, firstCohomologyRestrictionLinear_apply]
  exact mem_firstCohomologyConjInvariants_iff.1 (firstCohomologyRestriction_mem_conjInvariants N x)

end ConjugationProperties

section ExactnessAdditiveAndLinear

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
  (N : Subgroup G) [N.Normal]

/-- Degree-one inflation `H¹(G ⧸ N, M^N) →+ H¹(G, M)` is injective. -/
theorem firstCohomologyInflation_injective :
    Function.Injective (firstCohomologyInflation (M := M) N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rw [firstCohomologyInflation_mk, firstCohomologyMk_eq_zero_iff_exists] at hx
  rcases hx with ⟨m, hm⟩
  have hmN : m ∈ FixedPoints.addSubgroup N M := (FixedPoints.mem_addSubgroup N M m).2 fun n ↦ by
    have hn := hm (n : G)
    have hq : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff (n : G)).2 n.2
    rw [inflateOneCocycle_apply, hq, c.2.map_one, ZeroMemClass.coe_zero] at hn
    exact sub_eq_zero.1 hn.symm
  rw [firstCohomologyMk_eq_zero_iff_exists]
  exact ⟨⟨m, hmN⟩, fun q ↦ QuotientGroup.induction_on q fun g ↦
    Subtype.ext (by simpa [inflateOneCocycle_apply] using hm g)⟩

/-- `R`-linear degree-one inflation `H¹(G ⧸ N, M^N) →ₗ[R] H¹(G, M)` is injective. -/
theorem firstCohomologyInflationLinear_injective
    (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M] :
    Function.Injective (firstCohomologyInflationLinear (M := M) R N) := by
  intro x y hxy
  apply (firstCohomologyFixedPointsSubmoduleAddEquiv R N).injective
  apply firstCohomologyInflation_injective N
  rw [firstCohomologyInflation_fixedPointsSubmoduleAddEquiv_apply,
    firstCohomologyInflation_fixedPointsSubmoduleAddEquiv_apply, hxy]

/-- Restricting an inflated class to `N` yields `0`. -/
@[simp]
theorem firstCohomologyRestriction_inflation_apply
    (x : FirstCohomology (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    firstCohomologyRestriction N (firstCohomologyInflation N x) = 0 := by
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rw [firstCohomologyInflation_mk, firstCohomologyRestriction_mk,
    firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨0, fun n ↦ ?_⟩
  have hq : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff (n : G)).2 n.2
  rw [restrictOneCocycle_apply, inflateOneCocycle_apply, hq, c.2.map_one]
  simp

/-- Composite `Res ∘ Inf : H¹(G ⧸ N, M^N) →+ H¹(N, M)` is zero. -/
@[simp]
theorem firstCohomologyRestriction_comp_inflation :
    (firstCohomologyRestriction (M := M) N).comp (firstCohomologyInflation N) = 0 :=
  AddMonoidHom.ext (firstCohomologyRestriction_inflation_apply N)

/-- Composite `Res ∘ Inf` of `R`-linear restriction and inflation is zero. -/
@[simp]
theorem firstCohomologyRestrictionLinear_comp_inflationLinear
    (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M] :
    (firstCohomologyRestrictionLinear (M := M) R N).comp
      (firstCohomologyInflationLinear R N) = 0 := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, firstCohomologyRestrictionLinear_apply,
    ← firstCohomologyInflation_fixedPointsSubmoduleAddEquiv_apply R N x,
    firstCohomologyRestriction_inflation_apply]

omit [N.Normal] in
private theorem apply_mul_normal_of_vanishing {z : oneCocycleAddSubgroup G M}
    (hz : ∀ n : N, (z : G → M) (n : G) = 0) (g : G) (n : N) :
    (z : G → M) (g * (n : G)) = (z : G → M) g := by
  rw [isOneCocycle_iff.1 z.2 g (n : G), hz n, smul_zero, add_zero]

private theorem smul_apply_eq_self_of_vanishing_normal {z : oneCocycleAddSubgroup G M}
    (hz : ∀ n : N, (z : G → M) (n : G) = 0) (g : G) (n : N) :
    (n : G) • (z : G → M) g = (z : G → M) g := by
  have h := isOneCocycle_iff.1 z.2 (n : G) g
  rw [hz n, zero_add] at h
  have hconj : (n : G) * g = g * (g⁻¹ * (n : G) * g) := by group
  have hmem : g⁻¹ * (n : G) * g ∈ N := ‹N.Normal›.conj_mem' (n : G) n.2 g
  rw [hconj, apply_mul_normal_of_vanishing N hz g ⟨g⁻¹ * (n : G) * g, hmem⟩] at h
  exact h.symm

/-- Exactness of degree-one inflation–restriction for additive groups:
`im(Inf : H¹(G ⧸ N, M^N) →+ H¹(G, M)) = ker(Res : H¹(G, M) →+ H¹(N, M))`. -/
theorem range_firstCohomologyInflation_eq_ker_restriction :
    (firstCohomologyInflation (M := M) N).range =
      (firstCohomologyRestriction (M := M) N).ker := by
  refine le_antisymm
    ((AddMonoidHom.range_le_ker_iff _ _).2 (firstCohomologyRestriction_comp_inflation N))
    fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rw [AddMonoidHom.mem_ker, firstCohomologyRestriction_mk,
    firstCohomologyMk_eq_zero_iff_exists] at hx
  rcases hx with ⟨m₀, hm₀⟩
  let z : oneCocycleAddSubgroup G M := c - coboundaryToOneCocycleHom G M m₀
  have hzc : firstCohomologyMk G M z = firstCohomologyMk G M c := by
    rw [map_sub, sub_eq_self, firstCohomologyMk_eq_zero_iff, coe_coboundaryToOneCocycleHom_apply]
    exact mem_oneCoboundaryAddSubgroup_iff.2 ⟨m₀, rfl⟩
  have hzN : ∀ n : N, (z : G → M) (n : G) = 0 := fun n ↦ by
    have hn : (c : G → M) (n : G) = (n : G) • m₀ - m₀ := hm₀ n
    rw [AddSubgroup.coe_sub, Pi.sub_apply, coboundaryToOneCocycleHom_apply_apply, hn, sub_self]
  let dFun : G ⧸ N → FixedPoints.addSubgroup N M := fun q ↦
    Quotient.liftOn' q
      (fun g ↦ ⟨(z : G → M) g, (FixedPoints.mem_addSubgroup N M _).2
        (smul_apply_eq_self_of_vanishing_normal N hzN g)⟩)
      (fun a b hab ↦ Subtype.ext <| by
        have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
        have hmul : b = a * (a⁻¹ * b) := by group
        calc
          (z : G → M) a = (z : G → M) (a * (⟨a⁻¹ * b, hmem⟩ : N)) :=
            (apply_mul_normal_of_vanishing N hzN a ⟨a⁻¹ * b, hmem⟩).symm
          _ = (z : G → M) b := by rw [← hmul])
  have hd : IsOneCocycle (G ⧸ N) (FixedPoints.addSubgroup N M) dFun :=
    isOneCocycle_iff.2 fun q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun g₁ ↦
      QuotientGroup.induction_on q₂ fun g₂ ↦ Subtype.ext (isOneCocycle_iff.1 z.2 g₁ g₂)
  refine ⟨firstCohomologyMk _ _ ⟨dFun, hd⟩, ?_⟩
  have hinfl : inflateOneCocycle N ⟨dFun, hd⟩ = z := Subtype.ext <| funext fun _ ↦ rfl
  rw [firstCohomologyInflation_mk, hinfl, hzc]

/-- Exactness of `R`-linear degree-one inflation–restriction:
`LinearMap.range (Inf) = LinearMap.ker (Res)`. -/
theorem range_firstCohomologyInflationLinear_eq_ker_restrictionLinear
    (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M] :
    LinearMap.range (firstCohomologyInflationLinear (M := M) R N) =
      LinearMap.ker (firstCohomologyRestrictionLinear (M := M) R N) := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker, firstCohomologyRestrictionLinear_apply,
    ← AddMonoidHom.mem_ker, ← range_firstCohomologyInflation_eq_ker_restriction N,
    AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨firstCohomologyFixedPointsSubmoduleAddEquiv R N y,
      firstCohomologyInflation_fixedPointsSubmoduleAddEquiv_apply R N y⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(firstCohomologyFixedPointsSubmoduleAddEquiv R N).symm y, ?_⟩
    rw [← firstCohomologyInflation_fixedPointsSubmoduleAddEquiv_apply,
      AddEquiv.apply_symm_apply]

end ExactnessAdditiveAndLinear

section SurjectivePullbackExactness

variable {G Γ M : Type*} [Group G] [Group Γ] [AddCommGroup M]
  [DistribMulAction G M] [DistribMulAction Γ M]

/-- When `π : G →* Γ` is surjective and `G` acts on `M` via `π`, `firstCohomologyPullback π hπ`
is injective. -/
theorem firstCohomologyPullback_injective (π : G →* Γ)
    (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π) :
    Function.Injective (firstCohomologyPullback π hπ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rw [firstCohomologyPullback_mk, firstCohomologyMk_eq_zero_iff_exists] at hx
  rcases hx with ⟨m, hm⟩
  rw [firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨m, fun γ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hsurj γ
  have hg := hm g
  rw [pullbackOneCocycle_apply, hπ g m] at hg
  exact hg

/-- `R`-linear pullback `H¹(Γ, M) →ₗ[R] H¹(G, M)` along a surjective `π : G →* Γ` is injective. -/
theorem firstCohomologyPullbackLinear_injective (R : Type*) [Ring R] [Module R M]
    [SMulCommClass G R M] [SMulCommClass Γ R M] (π : G →* Γ)
    (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π) :
    Function.Injective (firstCohomologyPullbackLinear R π hπ) := by
  intro x y hxy
  rw [firstCohomologyPullbackLinear_apply, firstCohomologyPullbackLinear_apply] at hxy
  exact firstCohomologyPullback_injective π hπ hsurj hxy

/-- Restricting a class pulled back along `π : G →* Γ` to `π.ker` yields `0`. -/
@[simp]
theorem firstCohomologyRestriction_comp_pullback (π : G →* Γ)
    (hπ : ∀ (g : G) (m : M), g • m = π g • m) :
    (firstCohomologyRestriction (M := M) π.ker).comp (firstCohomologyPullback π hπ) = 0 := by
  ext x
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
  rw [AddMonoidHom.comp_apply, firstCohomologyPullback_mk, firstCohomologyRestriction_mk,
    AddMonoidHom.zero_apply, firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨0, fun n ↦ ?_⟩
  have hn : π (n : G) = 1 := n.2
  rw [restrictOneCocycle_apply, pullbackOneCocycle_apply, hn, c.2.map_one]
  simp

/-- `R`-linear composite of restriction to `π.ker` with `firstCohomologyPullbackLinear` is `0`. -/
@[simp]
theorem firstCohomologyRestrictionLinear_comp_pullbackLinear (R : Type*) [Ring R] [Module R M]
    [SMulCommClass G R M] [SMulCommClass Γ R M] (π : G →* Γ)
    (hπ : ∀ (g : G) (m : M), g • m = π g • m) :
    (firstCohomologyRestrictionLinear R π.ker).comp
      (firstCohomologyPullbackLinear R π hπ) = 0 := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, firstCohomologyRestrictionLinear_apply,
    firstCohomologyPullbackLinear_apply]
  exact DFunLike.congr_fun (firstCohomologyRestriction_comp_pullback π hπ) x

/-- Exactness of `0 → H¹(Γ, M) → H¹(G, M) → H¹(N, M)` along a surjective homomorphism `π : G →* Γ`
with kernel `N` (`hker : π.ker = N`). -/
theorem range_firstCohomologyPullback_eq_ker_restriction_of_ker_eq (π : G →* Γ)
    (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π)
    {N : Subgroup G} (hker : π.ker = N) :
    (firstCohomologyPullback π hπ).range =
      (firstCohomologyRestriction (M := M) N).ker := by
  subst hker
  refine le_antisymm ?_ ?_
  · rw [AddMonoidHom.range_le_ker_iff]
    exact firstCohomologyRestriction_comp_pullback π hπ
  · intro x hx
    obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
    rw [AddMonoidHom.mem_ker, firstCohomologyRestriction_mk,
      firstCohomologyMk_eq_zero_iff_exists] at hx
    rcases hx with ⟨m₀, hm₀⟩
    have hcKer : ∀ k : G, π k = 1 → (c : G → M) k = 0 := by
      intro k hk
      have hn := hm₀ ⟨k, hk⟩
      rw [restrictOneCocycle_apply] at hn
      change (c : G → M) k = k • m₀ - m₀ at hn
      rw [hn, hπ k m₀, hk, one_smul, sub_self]
    have hcConst : ∀ a b : G, π a = π b → (c : G → M) a = (c : G → M) b := by
      intro a b hab
      have hker_ab : π (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
      have hmul : b = a * (a⁻¹ * b) := by group
      calc
        (c : G → M) a = (c : G → M) a + a • (c : G → M) (a⁻¹ * b) := by
          rw [hcKer (a⁻¹ * b) hker_ab, smul_zero, add_zero]
        _ = (c : G → M) b := by rw [← isOneCocycle_iff.1 c.2 a (a⁻¹ * b), ← hmul]
    let dFun : Γ → M := fun γ ↦ (c : G → M) (Function.surjInv hsurj γ)
    have hd_pi : ∀ g : G, dFun (π g) = (c : G → M) g := fun g ↦
      hcConst (Function.surjInv hsurj (π g)) g (Function.surjInv_eq hsurj (π g))
    have hd : IsOneCocycle Γ M dFun := by
      rw [isOneCocycle_iff]
      intro γ₁ γ₂
      obtain ⟨g₁, rfl⟩ := hsurj γ₁
      obtain ⟨g₂, rfl⟩ := hsurj γ₂
      rw [← map_mul, hd_pi (g₁ * g₂), hd_pi g₁, hd_pi g₂,
        isOneCocycle_iff.1 c.2 g₁ g₂, hπ g₁ ((c : G → M) g₂)]
    refine ⟨firstCohomologyMk Γ M ⟨dFun, hd⟩, ?_⟩
    rw [firstCohomologyPullback_mk]
    exact congrArg (firstCohomologyMk G M) (Subtype.ext <| funext hd_pi)

/-- Exactness of `0 → H¹(Γ, M) →+ H¹(G, M) →+ H¹(π.ker, M)` for surjective `π : G →* Γ`. -/
theorem range_firstCohomologyPullback_eq_ker_restriction (π : G →* Γ)
    (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π) :
    (firstCohomologyPullback π hπ).range =
      (firstCohomologyRestriction (M := M) π.ker).ker :=
  range_firstCohomologyPullback_eq_ker_restriction_of_ker_eq π hπ hsurj rfl

/-- `R`-linear exactness `LinearMap.range (Pullback) = LinearMap.ker (Res)` along surjective
`π : G →* Γ` with `π.ker = N`. -/
theorem range_firstCohomologyPullbackLinear_eq_ker_restrictionLinear_of_ker_eq
    (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M] [SMulCommClass Γ R M]
    (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π)
    {N : Subgroup G} (hker : π.ker = N) :
    LinearMap.range (firstCohomologyPullbackLinear R π hπ) =
      LinearMap.ker (firstCohomologyRestrictionLinear R N) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, firstCohomologyPullbackLinear_apply,
    firstCohomologyRestrictionLinear_apply]
  rw [← AddMonoidHom.mem_ker,
    ← range_firstCohomologyPullback_eq_ker_restriction_of_ker_eq π hπ hsurj hker,
    AddMonoidHom.mem_range]

/-- `R`-linear exactness `LinearMap.range (Pullback) = LinearMap.ker (Res)` at `π.ker` for a
surjective homomorphism `π : G →* Γ`. -/
theorem range_firstCohomologyPullbackLinear_eq_ker_restrictionLinear
    (R : Type*) [Ring R] [Module R M] [SMulCommClass G R M] [SMulCommClass Γ R M]
    (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π) :
    LinearMap.range (firstCohomologyPullbackLinear R π hπ) =
      LinearMap.ker (firstCohomologyRestrictionLinear R π.ker) :=
  range_firstCohomologyPullbackLinear_eq_ker_restrictionLinear_of_ker_eq R π hπ hsurj rfl

end SurjectivePullbackExactness

section TrivialActionEquivariantHom

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {N : Subgroup G}

/-- When `N` acts trivially on `M`, `oneCoboundaryAddSubgroup N M` vanishes. -/
theorem oneCoboundaryAddSubgroup_eq_bot_of_trivial_action
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m) :
    oneCoboundaryAddSubgroup N M = ⊥ :=
  oneCoboundaryAddSubgroup_eq_bot_of_smul_eq_self fun n m ↦ hTriv n m

/-- When `N` acts trivially on `M`, the `R`-submodule `oneCoboundarySubmodule R N M` vanishes. -/
theorem oneCoboundarySubmodule_eq_bot_of_trivial_action
    (R : Type*) [Semiring R] [Module R M] [SMulCommClass G R M]
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m) :
    oneCoboundarySubmodule R N M = ⊥ :=
  oneCoboundarySubmodule_eq_bot_of_smul_eq_self fun n m ↦ hTriv n m

/-- View a 1-cocycle on `N` under a trivial `N`-action as an additive homomorphism
`Additive N →+ M`. -/
@[expose] def oneCocycleToAddHomOfTrivial (hTriv : ∀ (n : N) (m : M), (n : G) • m = m)
    (c : oneCocycleAddSubgroup N M) : Additive N →+ M where
  toFun a := (c : N → M) (Additive.toMul a)
  map_zero' := c.2.map_one
  map_add' a₁ a₂ := by
    change (c : N → M) (Additive.toMul a₁ * Additive.toMul a₂) =
      (c : N → M) (Additive.toMul a₁) + (c : N → M) (Additive.toMul a₂)
    rw [isOneCocycle_iff.1 c.2]
    have hact : Additive.toMul a₁ • (c : N → M) (Additive.toMul a₂) =
        (c : N → M) (Additive.toMul a₂) := hTriv (Additive.toMul a₁) _
    rw [hact]

/-- Every homomorphism `Additive N →+ M` defines a 1-cocycle on `N` when `N` acts trivially. -/
theorem isOneCocycle_of_addHom_of_trivial (hTriv : ∀ (n : N) (m : M), (n : G) • m = m)
    (φ : Additive N →+ M) :
    IsOneCocycle N M (fun n ↦ φ (Additive.ofMul n)) :=
  isOneCocycle_iff.2 fun n₁ n₂ ↦ by
    have hadd : φ (Additive.ofMul (n₁ * n₂)) =
        φ (Additive.ofMul n₁) + φ (Additive.ofMul n₂) :=
      map_add φ (Additive.ofMul n₁) (Additive.ofMul n₂)
    have hact : n₁ • φ (Additive.ofMul n₂) = φ (Additive.ofMul n₂) := hTriv n₁ _
    rw [hadd, hact]

/-- Over a commutative ring `R`, when `N` acts trivially on `M`, `FirstCohomology N M` is
`R`-linearly isomorphic to `Additive N →+ M`. -/
@[expose] def firstCohomologyLinearEquivAddHomOfTrivial (R : Type*) [CommRing R] [Module R M]
    [SMulCommClass G R M] (hTriv : ∀ (n : N) (m : M), (n : G) • m = m) :
    FirstCohomology N M ≃ₗ[R] (Additive N →+ M) :=
  let fwd := QuotientAddGroup.lift
    ((oneCoboundaryAddSubgroup N M).addSubgroupOf (oneCocycleAddSubgroup N M))
    { toFun := oneCocycleToAddHomOfTrivial hTriv
      map_zero' := AddMonoidHom.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ rfl }
    (fun c hc ↦ by
      rw [AddSubgroup.mem_addSubgroupOf] at hc
      have hbot : (c : N → M) ∈ (⊥ : AddSubgroup (N → M)) := by
        rwa [← oneCoboundaryAddSubgroup_eq_bot_of_trivial_action hTriv]
      have hc0 : (c : N → M) = 0 := hbot
      rw [AddMonoidHom.mem_ker]
      ext a
      exact congrFun hc0 (Additive.toMul a))
  { toFun := fwd
    map_add' := map_add fwd
    map_smul' := fun r x ↦ by
      obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
      apply AddMonoidHom.ext
      intro a
      obtain ⟨n, rfl⟩ := Additive.ofMul.surjective a
      rw [RingHom.id_apply, AddMonoidHom.smul_apply, smul_firstCohomologyMk]
      rfl
    invFun := fun φ ↦ firstCohomologyMk N M
      ⟨fun n ↦ φ (Additive.ofMul n), isOneCocycle_of_addHom_of_trivial hTriv φ⟩
    left_inv := fun x ↦ by
      obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
      exact congrArg (firstCohomologyMk N M) (Subtype.ext <| funext fun _ ↦ rfl)
    right_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl }

/-- Evaluating `firstCohomologyLinearEquivAddHomOfTrivial` on `firstCohomologyLinearMk` yields
cocycle evaluation. -/
@[simp]
theorem firstCohomologyLinearEquivAddHomOfTrivial_apply_linearMk
    {R : Type*} [CommRing R] [Module R M] [SMulCommClass G R M]
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m)
    (c : oneCocycleSubmodule R N M) (n : N) :
    firstCohomologyLinearEquivAddHomOfTrivial R hTriv (firstCohomologyLinearMk R N M c)
      (Additive.ofMul n) = (c : N → M) n := rfl

/-- Evaluating `firstCohomologyLinearEquivAddHomOfTrivial` on `firstCohomologyMk` yields cocycle
evaluation. -/
@[simp]
theorem firstCohomologyLinearEquivAddHomOfTrivial_apply_mk
    {R : Type*} [CommRing R] [Module R M] [SMulCommClass G R M]
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m)
    (c : oneCocycleAddSubgroup N M) (n : N) :
    firstCohomologyLinearEquivAddHomOfTrivial R hTriv (firstCohomologyMk N M c)
      (Additive.ofMul n) = (c : N → M) n := rfl

/-- Under a trivial `N`-action on `M`, `y ∈ firstCohomologyConjInvariants N` holds if and only if
`φ := firstCohomologyLinearEquivAddHomOfTrivial R hTriv y` satisfies `φ(g n g⁻¹) = g • φ(n)`. -/
theorem mem_conjInvariants_iff_equivariant_of_trivial_action
    (R : Type*) [CommRing R] [Module R M] [SMulCommClass G R M] [N.Normal]
    (hTriv : ∀ (n : N) (m : M), (n : G) • m = m) {y : FirstCohomology N M} :
    y ∈ firstCohomologyConjInvariants N ↔
      ∀ (g : G) (n : N),
        firstCohomologyLinearEquivAddHomOfTrivial R hTriv y
          (Additive.ofMul ⟨g * (n : G) * g⁻¹, ‹N.Normal›.conj_mem (n : G) n.2 g⟩) =
          g • firstCohomologyLinearEquivAddHomOfTrivial R hTriv y (Additive.ofMul n) := by
  obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective y
  rw [mem_firstCohomologyConjInvariants_iff]
  have hcob : ∀ d₁ d₂ : oneCocycleAddSubgroup N M,
      firstCohomologyMk N M d₁ = firstCohomologyMk N M d₂ ↔
        ∀ n : N, (d₁ : N → M) n = (d₂ : N → M) n := fun d₁ d₂ ↦ by
    rw [firstCohomologyMk_eq_iff, oneCoboundaryAddSubgroup_eq_bot_of_trivial_action hTriv,
      AddSubgroup.mem_bot, sub_eq_zero, funext_iff]
  constructor
  · intro hinv g n
    have hg : (conjOneCocycle N g⁻¹ c : N → M) n = (c : N → M) n := (hcob _ _).1 (hinv g⁻¹) n
    rw [conjOneCocycle_apply] at hg
    have hsub : (⟨(g⁻¹)⁻¹ * (n : G) * g⁻¹, ‹N.Normal›.conj_mem' (n : G) n.2 g⁻¹⟩ : N) =
        ⟨g * (n : G) * g⁻¹, ‹N.Normal›.conj_mem (n : G) n.2 g⟩ := by
      apply Subtype.ext
      change (g⁻¹)⁻¹ * (n : G) * g⁻¹ = g * (n : G) * g⁻¹
      rw [inv_inv]
    rw [hsub] at hg
    have hsmul := congrArg (g • ·) hg
    rw [smul_inv_smul] at hsmul
    exact hsmul
  · intro heq g
    rw [conjFirstCohomology_mk, hcob]
    intro n
    have hg := heq g⁻¹ n
    simp only [firstCohomologyLinearEquivAddHomOfTrivial_apply_mk] at hg
    have hsub : (⟨g⁻¹ * (n : G) * (g⁻¹)⁻¹, ‹N.Normal›.conj_mem (n : G) n.2 g⁻¹⟩ : N) =
        ⟨g⁻¹ * (n : G) * g, ‹N.Normal›.conj_mem' (n : G) n.2 g⟩ := by
      apply Subtype.ext
      change g⁻¹ * (n : G) * (g⁻¹)⁻¹ = g⁻¹ * (n : G) * g
      rw [inv_inv]
    rw [hsub] at hg
    have hsmul := congrArg (g • ·) hg
    rw [smul_inv_smul] at hsmul
    rw [conjOneCocycle_apply]
    exact hsmul

end TrivialActionEquivariantHom

section SelmerRestrictionInjectivity

/-- When `H¹(G ⧸ N, M^N)` is a subsingleton, `R`-linear restriction `H¹(G, M) →ₗ[R] H¹(N, M)` is
globally injective. -/
theorem firstCohomologyRestrictionLinear_injective_of_subsingleton
    (R : Type*) [Ring R] {G M : Type*} [Group G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] (N : Subgroup G) [N.Normal]
    [Subsingleton (FirstCohomology (G ⧸ N) (FixedPoints.addSubgroup N M))] :
    Function.Injective (firstCohomologyRestrictionLinear (M := M) R N) := by
  have hsub : Subsingleton (FirstCohomology (G ⧸ N) (fixedPointsSubmodule R N M)) :=
    (firstCohomologyFixedPointsSubmoduleAddEquiv R N).injective.subsingleton
  rw [← LinearMap.ker_eq_bot, ← range_firstCohomologyInflationLinear_eq_ker_restrictionLinear N R,
    eq_bot_iff]
  rintro x ⟨y, rfl⟩
  rw [Subsingleton.elim y 0, map_zero]
  exact Submodule.zero_mem ⊥

/-- Along a surjective `π : G →* Γ` with `π.ker = N`, if `FirstCohomology Γ M` is a subsingleton,
then `firstCohomologyRestrictionLinear R N` is globally injective. -/
theorem firstCohomologyRestrictionLinear_injective_of_surjective_subsingleton
    (R : Type*) [Ring R] {G Γ M : Type*} [Group G] [Group Γ] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [DistribMulAction Γ M]
    [SMulCommClass G R M] [SMulCommClass Γ R M]
    (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π)
    {N : Subgroup G} (hker : π.ker = N) [Subsingleton (FirstCohomology Γ M)] :
    Function.Injective (firstCohomologyRestrictionLinear (M := M) R N) := by
  rw [← LinearMap.ker_eq_bot,
    ← range_firstCohomologyPullbackLinear_eq_ker_restrictionLinear_of_ker_eq R π hπ hsurj hker,
    eq_bot_iff]
  rintro x ⟨y, rfl⟩
  rw [Subsingleton.elim y 0, map_zero]
  exact Submodule.zero_mem ⊥

section AlgebraicAndLinear

variable {R G M V : Type*} {Hloc : V → Type*} [Ring R] [Group G] [AddCommGroup M]
  [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

/-- If `selmerModule loc F` has trivial intersection with `im(Inf)`, then restricting
`firstCohomologyRestrictionLinear R N` to `selmerModule loc F` is injective. -/
theorem selmerRestriction_injective_of_disjoint_inflation (N : Subgroup G) [N.Normal]
    (loc : ∀ v : V, FirstCohomology G M →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (hdisj : selmerModule loc F ⊓ LinearMap.range (firstCohomologyInflationLinear R N) = ⊥) :
    Function.Injective
      ((firstCohomologyRestrictionLinear R N).domRestrict (selmerModule loc F)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hinf : (x : FirstCohomology G M) ∈ LinearMap.range (firstCohomologyInflationLinear R N) := by
    rw [range_firstCohomologyInflationLinear_eq_ker_restrictionLinear]
    exact LinearMap.mem_ker.1 hx
  have hbot : (x : FirstCohomology G M) ∈ (⊥ : Submodule R (FirstCohomology G M)) :=
    hdisj ▸ ⟨x.2, hinf⟩
  exact (Submodule.mem_bot R).2 (Subtype.ext ((Submodule.mem_bot R).1 hbot))

/-- Surjective-`π` counterpart of `selmerRestriction_injective_of_disjoint_inflation`. -/
theorem selmerRestriction_injective_of_disjoint_pullback
    {Γ : Type*} [Group Γ] [DistribMulAction Γ M] [SMulCommClass Γ R M]
    (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π)
    {N : Subgroup G} (hker : π.ker = N)
    (loc : ∀ v : V, FirstCohomology G M →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (hdisj : selmerModule loc F ⊓ LinearMap.range (firstCohomologyPullbackLinear R π hπ) = ⊥) :
    Function.Injective
      ((firstCohomologyRestrictionLinear R N).domRestrict (selmerModule loc F)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hpb : (x : FirstCohomology G M) ∈
      LinearMap.range (firstCohomologyPullbackLinear R π hπ) := by
    rw [range_firstCohomologyPullbackLinear_eq_ker_restrictionLinear_of_ker_eq R π hπ hsurj hker]
    exact LinearMap.mem_ker.1 hx
  have hbot : (x : FirstCohomology G M) ∈ (⊥ : Submodule R (FirstCohomology G M)) :=
    hdisj ▸ ⟨x.2, hpb⟩
  exact (Submodule.mem_bot R).2 (Subtype.ext ((Submodule.mem_bot R).1 hbot))

/-- When `H¹(G ⧸ N, M^N)` vanishes, restriction on `selmerModule loc F` is injective for every
`loc` and `F`. -/
theorem selmerRestriction_injective_of_subsingleton_quotient (N : Subgroup G) [N.Normal]
    [Subsingleton (FirstCohomology (G ⧸ N) (FixedPoints.addSubgroup N M))]
    (loc : ∀ v : V, FirstCohomology G M →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc) :
    Function.Injective
      ((firstCohomologyRestrictionLinear R N).domRestrict (selmerModule loc F)) :=
  (firstCohomologyRestrictionLinear_injective_of_subsingleton R N).comp
    (Submodule.subtype_injective (selmerModule loc F))

/-- Surjective-`π` Selmer restriction injectivity when `FirstCohomology Γ M` is a subsingleton. -/
theorem selmerRestriction_injective_of_surjective_subsingleton
    {Γ : Type*} [Group Γ] [DistribMulAction Γ M] [SMulCommClass Γ R M]
    (π : G →* Γ) (hπ : ∀ (g : G) (m : M), g • m = π g • m) (hsurj : Function.Surjective π)
    {N : Subgroup G} (hker : π.ker = N) [Subsingleton (FirstCohomology Γ M)]
    (loc : ∀ v : V, FirstCohomology G M →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc) :
    Function.Injective
      ((firstCohomologyRestrictionLinear R N).domRestrict (selmerModule loc F)) :=
  (firstCohomologyRestrictionLinear_injective_of_surjective_subsingleton
    R π hπ hsurj hker).comp (Submodule.subtype_injective (selmerModule loc F))

end AlgebraicAndLinear

/-- Continuous Selmer restriction injectivity when `TauCeti.ContCohomology.H1 (G ⧸ N) (M^N)` is a
subsingleton. -/
theorem contSelmerGroup_restriction_injective_of_subsingleton
    {G M : Type*} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G)
    [N.Normal] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]
    [Subsingleton (TauCeti.ContCohomology.H1 (G ⧸ N) (FixedPoints.addSubgroup N M))]
    {ι : Type*} {H L : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, AddCommGroup (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalAddGroup (L i)]
    [∀ i, DistribMulAction (H i) (L i)] [∀ i, ContinuousSMul (H i) (L i)]
    (𝓕 : TauCeti.ContCohomology.SelmerStructure G M H L) :
    Function.Injective
      ((TauCeti.ContCohomology.explicitRes1 G M N).domRestrict 𝓕.selmerGroup) := by
  have hglob : Function.Injective (TauCeti.ContCohomology.explicitRes1 G M N) := by
    rw [← AddMonoidHom.ker_eq_bot_iff, ← TauCeti.ContCohomology.explicitInfRes_exact G M N,
      eq_bot_iff]
    rintro x ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
    exact AddSubgroup.zero_mem ⊥
  exact hglob.comp (AddSubgroup.subtype_injective 𝓕.selmerGroup)

end SelmerRestrictionInjectivity

section ActionTags

/-- Distributive action of `Equiv.Perm α` on `M` via `Equiv.Perm.sign : Equiv.Perm α →* ℤˣ`,
provided as a `public abbrev` for scoped installation without adding global instances. -/
abbrev permSignDistribMulAction (α M : Type*) [Fintype α] [DecidableEq α] [AddCommGroup M] :
    DistribMulAction (Equiv.Perm α) M :=
  DistribMulAction.compHom M (Equiv.Perm.sign : Equiv.Perm α →* ℤˣ)

attribute [local instance] permSignDistribMulAction in
/-- Commutativity of `permSignDistribMulAction` with `R`-scalar multiplication on `M`. -/
abbrev permSignSMulCommClass (α R M : Type*) [Fintype α] [DecidableEq α]
    [Semiring R] [AddCommGroup M] [Module R M] : SMulCommClass (Equiv.Perm α) R M where
  smul_comm σ r m := smul_comm (Equiv.Perm.sign σ) r m

/-- Trivial distributive action `g • m = m` as a `public abbrev` for scoped installation. -/
abbrev trivialDistribMulAction (G M : Type*) [Monoid G] [AddMonoid M] : DistribMulAction G M where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] trivialDistribMulAction in
/-- Commutativity of `trivialDistribMulAction` with any scalar action of `R` on `M`. -/
abbrev trivialSMulCommClass (G R M : Type*) [Monoid G] [AddMonoid M] [SMul R M] :
    SMulCommClass G R M where
  smul_comm _ _ _ := rfl

end ActionTags

section PermFin3Witness

attribute [local instance] permSignDistribMulAction permSignSMulCommClass

private def permFin3AffineCocycle (σ : Equiv.Perm (Fin 3)) : ZMod 3 := ((σ 0).val : ZMod 3)

private theorem swap_apply_val_zmod3_infl {x y : Fin 3} (hxy : x ≠ y) (i : Fin 3) :
    ((Equiv.swap x y i).val : ZMod 3) =
      ((Equiv.swap x y 0).val : ZMod 3) - (i.val : ZMod 3) := by
  fin_cases x <;> fin_cases y <;> fin_cases i <;>
    simp_all [Equiv.swap_apply_def] <;> rfl

private theorem perm_fin3_apply_val_zmod3_infl (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    ((σ i).val : ZMod 3) =
      ((σ 0).val : ZMod 3) + (Equiv.Perm.sign σ : ℤˣ) • (i.val : ZMod 3) := by
  refine σ.swap_induction_on ?_ fun π x y hxy ih ↦ ?_
  · simp
  · have hswap_i := swap_apply_val_zmod3_infl hxy (π i)
    have hswap_0 := swap_apply_val_zmod3_infl hxy (π 0)
    change ((Equiv.swap x y (π i)).val : ZMod 3) =
      ((Equiv.swap x y (π 0)).val : ZMod 3) +
        (Equiv.Perm.sign (Equiv.swap x y * π) : ℤˣ) • (i.val : ZMod 3)
    rw [hswap_i, hswap_0, ih, map_mul, Equiv.Perm.sign_swap hxy, neg_mul, one_mul,
      Units.neg_smul]
    abel

private theorem isOneCocycle_permFin3AffineCocycle :
    IsOneCocycle (Equiv.Perm (Fin 3)) (ZMod 3) permFin3AffineCocycle := by
  rw [isOneCocycle_iff]
  intro σ τ
  exact perm_fin3_apply_val_zmod3_infl σ (τ 0)

/-- Concrete witness on `G = Equiv.Perm (Fin 3)` acting on `M = ZMod 3` by `Equiv.Perm.sign`: for
the index-`2` alternating subgroup `N = Equiv.Perm.sign.ker`, `H¹(G ⧸ N, M^N)` vanishes while the
global Selmer module is nontrivial and restriction to `N` is injective. -/
private theorem exists_nontrivial_selmerRestriction_injective_witness :
    let N : Subgroup (Equiv.Perm (Fin 3)) := (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker
    ∃ (loc : Unit → FirstCohomology (Equiv.Perm (Fin 3)) (ZMod 3) →ₗ[ZMod 3] ZMod 3)
      (F : LinearSelmerStructure (ZMod 3) (V := Unit) (fun _ ↦ ZMod 3)),
      N.index = 2 ∧
      Subsingleton
        (FirstCohomology (Equiv.Perm (Fin 3) ⧸ N) (FixedPoints.addSubgroup N (ZMod 3))) ∧
      Nontrivial (selmerModule loc F) ∧
      Function.Injective
        ((firstCohomologyRestrictionLinear (ZMod 3) N).domRestrict (selmerModule loc F)) := by
  intro N
  let loc : Unit → FirstCohomology (Equiv.Perm (Fin 3)) (ZMod 3) →ₗ[ZMod 3] ZMod 3 := fun _ ↦ 0
  let F : LinearSelmerStructure (ZMod 3) (V := Unit) (fun _ ↦ ZMod 3) := canonicalSelmerStructure
  have hsub : Subsingleton
      (FirstCohomology (Equiv.Perm (Fin 3) ⧸ N) (FixedPoints.addSubgroup N (ZMod 3))) := by
    refine ⟨fun x y ↦ ?_⟩
    rw [← sub_eq_zero]
    obtain ⟨c, hc⟩ := firstCohomologyMk_surjective (x - y)
    rw [← hc, firstCohomologyMk_eq_zero_iff_exists]
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by simp)
    refine ⟨(c : Equiv.Perm (Fin 3) ⧸ N → FixedPoints.addSubgroup N (ZMod 3)) (τ : _), fun q ↦ ?_⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg1 | hg_neg1
      · have hq1 : (g : Equiv.Perm (Fin 3) ⧸ N) = 1 := (QuotientGroup.eq_one_iff g).2 hg1
        rw [hq1, c.2.map_one, one_smul, sub_self]
      · have hgτ : g⁻¹ * τ ∈ N := by
          change Equiv.Perm.sign (g⁻¹ * τ) = 1
          rw [map_mul, map_inv, hg_neg1, hτ_sign]
          simp
        rw [QuotientGroup.eq.2 hgτ]
        apply Subtype.ext
        let a : ZMod 3 := ((c.1 (τ : _)) : ZMod 3)
        change a = (Equiv.Perm.sign τ : ℤˣ) • a - a
        rw [hτ_sign, Units.neg_smul, one_smul]
        have hzero : (3 : ZMod 3) * a = 0 := by
          have h3 : (3 : ZMod 3) = 0 := rfl
          rw [h3, zero_mul]
        calc
          a = a - (3 : ZMod 3) * a := by rw [hzero, sub_zero]
          _ = -a - a := by ring
  have hN_idx : N.index = 2 := by
    have hsurj_sign : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := fun u ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by simp)⟩
    have hquot : Nat.card (Equiv.Perm (Fin 3) ⧸ N) = Nat.card ℤˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj_sign).toEquiv
    rw [Subgroup.index_eq_card, hquot, Nat.card_eq_fintype_card]
    simp
  have h_nontriv : Nontrivial (selmerModule loc F) := by
    let c₀ : oneCocycleAddSubgroup (Equiv.Perm (Fin 3)) (ZMod 3) :=
      ⟨permFin3AffineCocycle, isOneCocycle_permFin3AffineCocycle⟩
    have hc₀_ne : firstCohomologyMk (Equiv.Perm (Fin 3)) (ZMod 3) c₀ ≠ 0 := by
      rw [ne_eq, firstCohomologyMk_eq_zero_iff_exists]
      rintro ⟨m, hm⟩
      let γ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hγ_sign : Equiv.Perm.sign γ = 1 := by
        rw [map_mul, Equiv.Perm.sign_swap (by simp), Equiv.Perm.sign_swap (by simp)]
        simp
      have hγ_val : permFin3AffineCocycle γ = 1 := by
        simp [permFin3AffineCocycle, γ, Equiv.swap_apply_def]
      have hγ := hm γ
      change permFin3AffineCocycle γ = (Equiv.Perm.sign γ : ℤˣ) • m - m at hγ
      rw [hγ_sign, one_smul, sub_self, hγ_val] at hγ
      exact one_ne_zero hγ
    exact ⟨⟨0, zero_mem _⟩,
      ⟨firstCohomologyMk _ _ c₀, mem_selmerModule_iff.2 fun _ ↦ Submodule.mem_top⟩,
      fun hEq ↦ hc₀_ne (Subtype.mk.inj hEq).symm⟩
  exact ⟨loc, F, hN_idx, hsub, h_nontriv,
    selmerRestriction_injective_of_subsingleton_quotient N loc F⟩

end PermFin3Witness

section ZMod4Sharpness

attribute [local instance] trivialDistribMulAction trivialSMulCommClass

private theorem zmod4_eq_double_of_mod2_eq_zero (b : ZMod 4)
    (hb : ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) b = 0) : ∃ d : ZMod 4, b = d + d := by
  fin_cases b
  · exact ⟨0, rfl⟩
  · exfalso
    have h1 : ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = 0 := hb
    rw [map_one] at h1
    exact one_ne_zero h1
  · exact ⟨1, rfl⟩
  · exfalso
    have h3 : ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 0 := hb
    rw [show (3 : ZMod 4) = 1 + 1 + 1 from rfl, map_add, map_add, map_one] at h3
    exact one_ne_zero h3

/-- Sharpness counterexample on `G = Multiplicative (ZMod 4)` acting trivially on `ZMod 2`: for
the index-`2` subgroup `N = {0, 2}`, `H¹(G ⧸ N, M^N)` is nontrivial while
`FirstCohomology G (ZMod 2)` is nontrivial and `firstCohomologyRestriction N = 0` fails to be
injective. -/
theorem not_injective_firstCohomologyRestriction_zmod4_zmod2 :
    let N : Subgroup (Multiplicative (ZMod 4)) :=
      (AddMonoidHom.toMultiplicative
        (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom).ker
    N.index = 2 ∧
    Nontrivial
      (FirstCohomology (Multiplicative (ZMod 4) ⧸ N) (FixedPoints.addSubgroup N (ZMod 2))) ∧
    Nontrivial (FirstCohomology (Multiplicative (ZMod 4)) (ZMod 2)) ∧
    firstCohomologyRestriction (M := ZMod 2) N = 0 ∧
    ¬ Function.Injective (firstCohomologyRestriction (M := ZMod 2) N) := by
  intro N
  let mod2Hom : ZMod 4 →+ ZMod 2 :=
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let ψ : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative mod2Hom
  have hsurj : Function.Surjective ψ := fun y ↦
    ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod 4),
      Multiplicative.toAdd.injective (by simp [ψ, mod2Hom])⟩
  have hN_idx : N.index = 2 := by
    have hquot : Nat.card (Multiplicative (ZMod 4) ⧸ N) = Nat.card (Multiplicative (ZMod 2)) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
    rw [Subgroup.index_eq_card, hquot, Nat.card_eq_fintype_card]
    simp
  let c₁Fun : Multiplicative (ZMod 4) → ZMod 2 := fun g ↦ mod2Hom (Multiplicative.toAdd g)
  have hc₁ : IsOneCocycle (Multiplicative (ZMod 4)) (ZMod 2) c₁Fun :=
    isOneCocycle_iff.2 fun g₁ g₂ ↦ map_add mod2Hom (Multiplicative.toAdd g₁) _
  let x₁ : FirstCohomology (Multiplicative (ZMod 4)) (ZMod 2) :=
    firstCohomologyMk _ _ ⟨c₁Fun, hc₁⟩
  have hx₁_ne : x₁ ≠ 0 := by
    rw [ne_eq, firstCohomologyMk_eq_zero_iff_exists]
    rintro ⟨m, hm⟩
    have h1 := hm (Multiplicative.ofAdd 1)
    change mod2Hom 1 = m - m at h1
    have hmod1 : mod2Hom 1 = 1 := map_one (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))
    rw [sub_self, hmod1] at h1
    exact one_ne_zero h1
  have hres_zero : firstCohomologyRestriction (M := ZMod 2) N = 0 := by
    ext x
    obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective x
    rw [firstCohomologyRestriction_mk, AddMonoidHom.zero_apply,
      firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨0, fun n ↦ ?_⟩
    rw [restrictOneCocycle_apply, smul_zero, sub_self]
    rcases zmod4_eq_double_of_mod2_eq_zero _ n.2 with ⟨d, hd⟩
    have hmul : (n : Multiplicative (ZMod 4)) =
        Multiplicative.ofAdd d * Multiplicative.ofAdd d := Multiplicative.toAdd.injective hd
    rw [hmul, isOneCocycle_iff.1 c.2 (Multiplicative.ofAdd d) (Multiplicative.ofAdd d)]
    let v : ZMod 2 := (c : Multiplicative (ZMod 4) → ZMod 2) (Multiplicative.ofAdd d)
    change v + v = 0
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      v + v = (2 : ZMod 2) * v := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hx₁_ker : x₁ ∈ (firstCohomologyRestriction (M := ZMod 2) N).ker := by
    rw [AddMonoidHom.mem_ker, hres_zero, AddMonoidHom.zero_apply]
  rw [← range_firstCohomologyInflation_eq_ker_restriction N] at hx₁_ker
  rcases hx₁_ker with ⟨y₁, hy₁⟩
  have hy₁_ne : y₁ ≠ 0 := by
    intro hy0
    rw [hy0, map_zero] at hy₁
    exact hx₁_ne hy₁.symm
  have hnot_inj : ¬ Function.Injective (firstCohomologyRestriction (M := ZMod 2) N) := fun hinj ↦
    hx₁_ne (hinj (by rw [hres_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]))
  exact ⟨hN_idx, ⟨0, y₁, hy₁_ne.symm⟩, ⟨0, x₁, hx₁_ne.symm⟩, hres_zero, hnot_inj⟩

end ZMod4Sharpness

end PaperLib.NumberTheory
