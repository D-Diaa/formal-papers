/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.ModularEulerInduction

import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# Order-Two Cohomology Periodicity and Real-Place Localization Maps

This file develops the archimedean `C₂`-periodicity engine and global-to-real localization maps:
1. Natural two-periodicity `c2PeriodicityIso : H^{n+1}(C, M) ≃+ H^{n+3}(C, M)` and one-step
   periodicity `c2TwoTorsionShiftIso` on `2`-torsion modules for any order-two group `C = ⟨c⟩`,
   together with `natCard_c2_succ_eq_two` for trivial two-element coefficients.
2. Real-place decomposition subgroups `q0RealSubgroup p N U v hv ≤ U` and the global-to-real
   localization homomorphism `q0RealLocMap` together with its coefficient naturality and
   connecting-homomorphism compatibility.

## Main definitions

* `SignTwist`, `signTwistDistribMulAction`, `signTwistShortExact`: sign-twisted `C`-module for
  an order-two group `C = ⟨c⟩` and its coinduced dimension-shifting short exact sequence.
* `c2SignShiftIso`, `c2PeriodicityIso`, `c2TwoTorsionShiftIso`: one-step sign-shift,
  two-periodicity, and `2`-torsion one-step periodicity isomorphisms on `H^{n+1}(C, M)`.
* `q0RealSubgroup`, `q0RealLocMap`: real-place order-two decomposition subgroup of `U ≤ Q₀` and
  the global-to-archimedean localization map `H^q(U, M) →+ ∏_{v real} H^q(C_{2,v}, M)`.

## Main results

* `c2SignShiftIso_naturality`, `c2PeriodicityIso_naturality`: naturality of order-two shift and
  periodicity isomorphisms.
* `natCard_c2_succ_eq_two`: `|H^{n+1}(C, M)| = 2` for trivial two-element `C`-modules `M`.
* `q0RealLocMap_coeffMap`, `q0RealLocMap_delta`: naturality and connecting-map compatibility of
  `q0RealLocMap`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §6 and Chapter VIII, §6.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField IsDedekindDomain Module NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Natural Two-Periodicity for Order-Two Groups -/

section C2Periodicity

/-- Sign-twisted copy of an additive group `M` for an order-two group `C`. -/
structure SignTwist (C M : Type) where
  /-- The underlying element of `M`. -/
  val : M

@[ext]
theorem SignTwist.ext {C M : Type} {x y : SignTwist C M} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance instAddCommGroupSignTwist (C M : Type) [AddCommGroup M] :
    AddCommGroup (SignTwist C M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := SignTwist.ext (add_assoc a.val b.val c.val)
  zero_add a := SignTwist.ext (zero_add a.val)
  add_zero a := SignTwist.ext (add_zero a.val)
  nsmul_zero a := SignTwist.ext (zero_nsmul a.val)
  nsmul_succ n a := SignTwist.ext (succ_nsmul a.val n)
  zsmul_zero' a := SignTwist.ext (zero_zsmul a.val)
  zsmul_succ' n a := SignTwist.ext (by
    change ((n + 1 : ℕ) : ℤ) • a.val = ((n : ℕ) : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := SignTwist.ext (by
    change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := SignTwist.ext (neg_add_cancel a.val)
  add_comm a b := SignTwist.ext (add_comm a.val b.val)

instance instTopologicalSpaceSignTwist (C M : Type) : TopologicalSpace (SignTwist C M) := ⊥

instance instDiscreteTopologySignTwist (C M : Type) : DiscreteTopology (SignTwist C M) := ⟨rfl⟩

/-- Sign-twisted `C`-action on `SignTwist C M` negating the action of `c`. -/
@[instance_reducible]
def signTwistDistribMulAction {C M : Type} [Group C] [AddCommGroup M] [DistribMulAction C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) :
    DistribMulAction C (SignTwist C M) := by
  classical
  let sm : C → SignTwist C M → SignTwist C M :=
    fun g x ↦ if g = 1 then ⟨x.val⟩ else ⟨-(g • x.val)⟩
  refine
    { smul := sm
      one_smul := fun x ↦ SignTwist.ext (by change (sm 1 x).val = x.val; simp [sm])
      mul_smul := fun g₁ g₂ x ↦ SignTwist.ext (by
        change (sm (g₁ * g₂) x).val = (sm g₁ (sm g₂ x)).val
        dsimp only [sm]
        rcases hC g₁ with h1 | h1 <;> rcases hC g₂ with h2 | h2
        · simp [h1, h2]
        · simp [h1, h2, hc1]
        · simp [h1, h2, hc1]
        · simp only [h1, h2, hc, ↓reduceIte, hc1, smul_neg, neg_neg, smul_smul, one_smul])
      smul_zero := fun g ↦ SignTwist.ext (by
        change (sm g ⟨0⟩).val = 0
        dsimp only [sm]
        by_cases hg : g = 1
        · simp [hg]
        · simp [hg, smul_zero, neg_zero])
      smul_add := fun g x y ↦ SignTwist.ext (by
        change (sm g ⟨x.val + y.val⟩).val = (sm g x).val + (sm g y).val
        dsimp only [sm]
        by_cases hg : g = 1
        · simp [hg]
        · simp only [hg, ↓reduceIte]
          rw [smul_add, neg_add]) }

theorem signTwist_smul_one {C M : Type} [Group C] [AddCommGroup M] [DistribMulAction C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) (x : SignTwist C M) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    ((1 : C) • x).val = x.val := by
  intro _
  rw [one_smul]

theorem signTwist_smul_gen {C M : Type} [Group C] [AddCommGroup M] [DistribMulAction C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) (x : SignTwist C M) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    (c • x).val = -(c • x.val) := by
  intro _
  classical
  change (if c = 1 then SignTwist.mk (C := C) x.val else SignTwist.mk (C := C) (-(c • x.val))).val =
    -(c • x.val)
  simp [hc1]

/-- Short exact sequence `0 → M → Coind_1^C M → SignTwist C M → 0` for an order-two group `C`. -/
def signTwistShortExact {C M : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [DiscreteTopology C] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    DiscreteShortExact C M (DiscreteCoind C ⊥ M) (SignTwist C M) := by
  classical
  let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
  refine
    { incl := (DiscreteCoind.unit C ⊥ M).toAddMonoidHom
      proj :=
        { toFun := fun Φ ↦ ⟨Φ 1 - c • Φ c⟩
          map_zero' := SignTwist.ext (by
            change (0 : M) - c • (0 : M) = 0
            rw [smul_zero, sub_zero])
          map_add' := fun Φ Ψ ↦ SignTwist.ext (by
            change (Φ 1 + Ψ 1) - c • (Φ c + Ψ c) = (Φ 1 - c • Φ c) + (Ψ 1 - c • Ψ c)
            rw [smul_add]
            abel) }
      incl_equivariant := fun g m ↦ _root_.map_smul (DiscreteCoind.unit C ⊥ M) g m
      proj_equivariant := fun g Φ ↦ ?_
      incl_injective := DiscreteCoind.unit_injective
      proj_surjective := fun ⟨m⟩ ↦ ?_
      exact := fun Φ ↦ ?_ }
  · rcases hC g with hg | hg
    · rw [hg, one_smul, one_smul]
    · rw [hg]
      apply SignTwist.ext
      rw [signTwist_smul_gen c hc hc1 hC]
      change (c • Φ) 1 - c • (c • Φ) c = -(c • (Φ 1 - c • Φ c))
      rw [DiscreteCoind.coe_smul, DiscreteCoind.coe_smul, one_mul, hc, smul_sub, smul_smul, hc,
        one_smul, neg_sub]
  · let f : C(C, M) := ⟨fun g ↦ if g = 1 then m else 0, continuous_of_discreteTopology⟩
    refine ⟨DiscreteCoind.ofContinuousMap C M f, SignTwist.ext ?_⟩
    change (DiscreteCoind.ofContinuousMap C M f) 1 -
        c • (DiscreteCoind.ofContinuousMap C M f) c = m
    rw [DiscreteCoind.ofContinuousMap_apply, DiscreteCoind.ofContinuousMap_apply]
    simp [f, hc1]
  · constructor
    · intro h0
      have h1 : Φ 1 = c • Φ c := sub_eq_zero.mp (congrArg SignTwist.val h0)
      refine ⟨Φ 1, DiscreteCoind.ext fun g ↦ ?_⟩
      change (DiscreteCoind.unit C ⊥ M (Φ 1)) g = Φ g
      rw [DiscreteCoind.unit_apply]
      rcases hC g with hg | hg
      · rw [hg]
        exact one_smul C (Φ 1)
      · rw [hg, h1, smul_smul, hc, one_smul]
    · rintro ⟨m, rfl⟩
      apply SignTwist.ext
      change (DiscreteCoind.unit C ⊥ M m) 1 - c • (DiscreteCoind.unit C ⊥ M m) c = 0
      rw [DiscreteCoind.unit_apply, DiscreteCoind.unit_apply, one_smul, smul_smul, hc, one_smul,
        sub_self]

private theorem signTwistShortExact_incl {C M : Type} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [DiscreteTopology C] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) (m : M) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    (signTwistShortExact (M := M) c hc hc1 hC).incl m = DiscreteCoind.unit C ⊥ M m := rfl

private theorem signTwistShortExact_proj {C M : Type} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [DiscreteTopology C] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c)
    (Φ : DiscreteCoind C ⊥ M) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    ((signTwistShortExact (M := M) c hc hc1 hC).proj Φ).val = Φ 1 - c • Φ c := rfl

/-- One-step connecting isomorphism `H^{n+1}(C, SignTwist C M) ≃+ H^{n+2}(C, M)` for `C = ⟨c⟩`. -/
def c2SignShiftIso {C M : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [DiscreteTopology C] [CompactSpace C] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) (n : ℕ) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    continuousCohomology (n + 1) (ofDiscreteModule ℤ C (SignTwist C M)) ≃+
      continuousCohomology (n + 2) (ofDiscreteModule ℤ C M) := by
  let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
  let S := signTwistShortExact (M := M) c hc hc1 hC
  have h0 : Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ C (DiscreteCoind C ⊥ M))) :=
    subsingleton_continuousCohomology_discreteCoind_bot_int C M n
  have h1 : Subsingleton (continuousCohomology (n + 2)
      (ofDiscreteModule ℤ C (DiscreteCoind C ⊥ M))) :=
    subsingleton_continuousCohomology_discreteCoind_bot_int C M (n + 1)
  refine AddEquiv.ofBijective (S.delta (n + 1)).hom.toAddMonoidHom ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (S.longExact_exact₃ (n + 1) x).mp hx
    rw [h0.elim y 0, _root_.map_zero]
  · intro z
    exact (S.longExact_exact₁ (n + 1) z).mp (h1.elim _ 0)

private theorem c2SignShiftIso_apply {C M : Type} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [DiscreteTopology C] [CompactSpace C] [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) (n : ℕ)
    (x : continuousCohomology (n + 1)
      (let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
       have _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
       ofDiscreteModule ℤ C (SignTwist C M))) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    have _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
    c2SignShiftIso (M := M) c hc hc1 hC n x =
      ((signTwistShortExact (M := M) c hc hc1 hC).delta (n + 1)).hom x := rfl

theorem c2SignShiftIso_naturality {C M N : Type} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [DiscreteTopology C] [CompactSpace C]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction C M] [ContinuousSMul C M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction C N] [ContinuousSMul C N]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c)
    (f : M →+[C] N) (n : ℕ) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    let _ : DistribMulAction C (SignTwist C N) := signTwistDistribMulAction c hc hc1 hC
    let fS : SignTwist C M →+ SignTwist C N :=
      { toFun := fun x ↦ ⟨f x.val⟩
        map_zero' := SignTwist.ext (_root_.map_zero f)
        map_add' := fun a b ↦ SignTwist.ext (_root_.map_add f a.val b.val) }
    have hfS : ∀ (g : C) (x : SignTwist C M), fS (g • x) = g • fS x := fun g x ↦ by
      rcases hC g with hg | hg
      · rw [hg, one_smul, one_smul]
      · rw [hg]
        apply SignTwist.ext
        change f (c • x).val = (c • fS x).val
        rw [signTwist_smul_gen c hc hc1 hC, signTwist_smul_gen c hc hc1 hC]
        change f (-(c • x.val)) = -(c • f x.val)
        rw [_root_.map_neg, _root_.map_smul]
    ∀ x : continuousCohomology (n + 1) (ofDiscreteModule ℤ C (SignTwist C M)),
      (TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m)
          (n + 2)).hom
        (c2SignShiftIso (M := M) c hc hc1 hC n x) =
      c2SignShiftIso (M := N) c hc hc1 hC n
        ((TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap fS.toIntLinearMap hfS) (n + 1)).hom x) := by
  intro _ _ fS hfS x
  let _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
  let _ : ContinuousSMul C (SignTwist C N) := ⟨continuous_of_discreteTopology⟩
  let fS' : SignTwist C M →+[C] SignTwist C N :=
    { toAddMonoidHom := fS
      map_smul' := hfS }
  let fC : DiscreteCoind C ⊥ M →+[C] DiscreteCoind C ⊥ N :=
    { toAddMonoidHom :=
        (DiscreteCoind.map f.toAddMonoidHom.toIntLinearMap
          (fun u m ↦ by change f ((u : C) • m) = (u : C) • f m; exact _root_.map_smul f (u : C) m)
          ).toAddMonoidHom
      map_smul' := fun g Φ ↦
        DiscreteCoind.map_smul f.toAddMonoidHom.toIntLinearMap
          (fun u m ↦ by change f ((u : C) • m) = (u : C) • f m; exact _root_.map_smul f (u : C) m)
          g Φ }
  have hnat := (signTwistShortExact (M := M) c hc hc1 hC).delta_naturality
    (signTwistShortExact (M := N) c hc hc1 hC) f fC fS'
    (fun m ↦ DiscreteCoind.ext fun g ↦ by
      rw [signTwistShortExact_incl, signTwistShortExact_incl]
      change (DiscreteCoind.map f.toAddMonoidHom.toIntLinearMap _
        (DiscreteCoind.unit C ⊥ M m)) g = (DiscreteCoind.unit C ⊥ N (f m)) g
      rw [DiscreteCoind.map_apply, DiscreteCoind.unit_apply, DiscreteCoind.unit_apply]
      exact _root_.map_smul f g m)
    (fun Φ ↦ SignTwist.ext <| by
      change f ((signTwistShortExact (M := M) c hc hc1 hC).proj Φ).val =
        ((signTwistShortExact (M := N) c hc hc1 hC).proj (fC Φ)).val
      rw [signTwistShortExact_proj, signTwistShortExact_proj]
      have hfC1 : (fC Φ) 1 = f (Φ 1) := DiscreteCoind.map_apply _ _ Φ 1
      have hfCc : (fC Φ) c = f (Φ c) := DiscreteCoind.map_apply _ _ Φ c
      rw [hfC1, hfCc, _root_.map_sub, _root_.map_smul]) (n + 1)
  have hnat' := congrArg (fun φ ↦ φ.hom x) hnat
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hnat'
  rw [c2SignShiftIso_apply, c2SignShiftIso_apply]
  exact hnat'

private def doubleSignTwistEquiv {C M : Type} [Group C] [AddCommGroup M] [DistribMulAction C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    let _ : DistribMulAction C (SignTwist C (SignTwist C M)) :=
      signTwistDistribMulAction c hc hc1 hC
    M ≃+ SignTwist C (SignTwist C M) :=
  { toFun := fun m ↦ ⟨⟨m⟩⟩
    invFun := fun x ↦ x.val.val
    left_inv := fun _ ↦ rfl
    right_inv := fun ⟨⟨_⟩⟩ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

private theorem doubleSignTwistEquiv_smul {C M : Type} [Group C] [AddCommGroup M]
    [DistribMulAction C M] (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c)
    (g : C) (m : M) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    let _ : DistribMulAction C (SignTwist C (SignTwist C M)) :=
      signTwistDistribMulAction c hc hc1 hC
    doubleSignTwistEquiv (M := M) c hc hc1 hC (g • m) =
      g • doubleSignTwistEquiv (M := M) c hc hc1 hC m := by
  intro _ _
  rcases hC g with hg | hg
  · rw [hg, one_smul, one_smul]
  · rw [hg]
    apply SignTwist.ext
    apply SignTwist.ext
    rw [signTwist_smul_gen c hc hc1 hC]
    change c • m = -(c • SignTwist.mk (C := C) m).val
    rw [signTwist_smul_gen c hc hc1 hC, neg_neg]

/-- **Natural two-periodicity** `H^{n+1}(C, M) ≃+ H^{n+3}(C, M)` for any order-two group `C = ⟨c⟩`
and discrete `C`-module `M`. -/
def c2PeriodicityIso {C M : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [DiscreteTopology C] [CompactSpace C] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) (n : ℕ) :
    continuousCohomology (n + 1) (ofDiscreteModule ℤ C M) ≃+
      continuousCohomology (n + 3) (ofDiscreteModule ℤ C M) := by
  let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
  let _ : DistribMulAction C (SignTwist C (SignTwist C M)) :=
    signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C (SignTwist C M)) := ⟨continuous_of_discreteTopology⟩
  let eD := doubleSignTwistEquiv (M := M) c hc hc1 hC
  let fD : ofDiscreteModule ℤ C M ⟶ ofDiscreteModule ℤ C (SignTwist C (SignTwist C M)) :=
    ofDiscreteModuleMap eD.toAddMonoidHom.toIntLinearMap
      (doubleSignTwistEquiv_smul c hc hc1 hC)
  let gD : ofDiscreteModule ℤ C (SignTwist C (SignTwist C M)) ⟶ ofDiscreteModule ℤ C M :=
    ofDiscreteModuleMap eD.symm.toAddMonoidHom.toIntLinearMap (fun g x ↦ by
      apply eD.injective
      change eD (eD.symm (g • x)) = eD (g • eD.symm x)
      rw [doubleSignTwistEquiv_smul c hc hc1 hC, eD.apply_symm_apply, eD.apply_symm_apply])
  have hfg : fD ≫ gD = 𝟙 _ := by
    ext m
    exact eD.symm_apply_apply m
  have hgf : gD ≫ fD = 𝟙 _ := by
    ext x
    exact eD.apply_symm_apply x
  let e0 : continuousCohomology (n + 1) (ofDiscreteModule ℤ C M) ≃+
      continuousCohomology (n + 1) (ofDiscreteModule ℤ C (SignTwist C (SignTwist C M))) :=
    AddEquiv.ofBijective (TauCeti.ContinuousCohomology.coeffMap fD (n + 1)).hom.toAddMonoidHom
      ⟨Function.LeftInverse.injective (g := (TauCeti.ContinuousCohomology.coeffMap gD (n + 1)).hom)
          (fun x ↦ by
            have h1 := congrArg (fun φ ↦ φ.hom x)
              ((TauCeti.ContinuousCohomology.coeffMap_comp fD gD (n + 1)).symm.trans
                (hfg ▸ TauCeti.ContinuousCohomology.coeffMap_id _ (n + 1)))
            simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
              TopModuleCat.hom_id, ContinuousLinearMap.id_apply] at h1
            exact h1),
        Function.RightInverse.surjective
          (g := (TauCeti.ContinuousCohomology.coeffMap gD (n + 1)).hom) (fun y ↦ by
            have h1 := congrArg (fun φ ↦ φ.hom y)
              ((TauCeti.ContinuousCohomology.coeffMap_comp gD fD (n + 1)).symm.trans
                (hgf ▸ TauCeti.ContinuousCohomology.coeffMap_id _ (n + 1)))
            simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
              TopModuleCat.hom_id, ContinuousLinearMap.id_apply] at h1
            exact h1)⟩
  exact (e0.trans (c2SignShiftIso (M := SignTwist C M) c hc hc1 hC n)).trans
    (c2SignShiftIso (M := M) c hc hc1 hC (n + 1))

private theorem c2PeriodicityIso_apply {C M : Type} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [DiscreteTopology C] [CompactSpace C]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c) (n : ℕ)
    (x : continuousCohomology (n + 1) (ofDiscreteModule ℤ C M)) :
    let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
    let _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
    let _ : DistribMulAction C (SignTwist C (SignTwist C M)) :=
      signTwistDistribMulAction c hc hc1 hC
    let _ : ContinuousSMul C (SignTwist C (SignTwist C M)) := ⟨continuous_of_discreteTopology⟩
    let fDM := ofDiscreteModuleMap
      (doubleSignTwistEquiv (M := M) c hc hc1 hC).toAddMonoidHom.toIntLinearMap
      (doubleSignTwistEquiv_smul c hc hc1 hC)
    c2PeriodicityIso (M := M) c hc hc1 hC n x =
      c2SignShiftIso (M := M) c hc hc1 hC (n + 1)
        (c2SignShiftIso (M := SignTwist C M) c hc hc1 hC n
          ((TauCeti.ContinuousCohomology.coeffMap fDM (n + 1)).hom x)) := rfl

theorem c2PeriodicityIso_naturality {C M N : Type} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [DiscreteTopology C] [CompactSpace C]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction C M] [ContinuousSMul C M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction C N] [ContinuousSMul C N]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c)
    (f : M →+[C] N) (n : ℕ) (x : continuousCohomology (n + 1) (ofDiscreteModule ℤ C M)) :
    (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m)
        (n + 3)).hom
      (c2PeriodicityIso (M := M) c hc hc1 hC n x) =
    c2PeriodicityIso (M := N) c hc hc1 hC n
      ((TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m)
        (n + 1)).hom x) := by
  let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
  let _ : DistribMulAction C (SignTwist C N) := signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C N) := ⟨continuous_of_discreteTopology⟩
  let _ : DistribMulAction C (SignTwist C (SignTwist C M)) :=
    signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C (SignTwist C M)) := ⟨continuous_of_discreteTopology⟩
  let _ : DistribMulAction C (SignTwist C (SignTwist C N)) :=
    signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C (SignTwist C N)) := ⟨continuous_of_discreteTopology⟩
  let fS : SignTwist C M →+[C] SignTwist C N :=
    { toFun := fun a ↦ ⟨f a.val⟩
      map_zero' := SignTwist.ext (_root_.map_zero f)
      map_add' := fun a b ↦ SignTwist.ext (_root_.map_add f a.val b.val)
      map_smul' := fun g a ↦ by
        dsimp only [MonoidHom.id_apply]
        rcases hC g with hg | hg
        · rw [hg, one_smul, one_smul]
        · rw [hg]
          apply SignTwist.ext
          change f (c • a).val = (c • (⟨f a.val⟩ : SignTwist C N)).val
          rw [signTwist_smul_gen c hc hc1 hC, signTwist_smul_gen c hc hc1 hC]
          change f (-(c • a.val)) = -(c • f a.val)
          rw [_root_.map_neg, _root_.map_smul] }
  let fSS : SignTwist C (SignTwist C M) →+ SignTwist C (SignTwist C N) :=
    { toFun := fun a ↦ ⟨fS a.val⟩
      map_zero' := SignTwist.ext (_root_.map_zero fS)
      map_add' := fun a b ↦ SignTwist.ext (_root_.map_add fS a.val b.val) }
  have hfSS : ∀ (g : C) (a : SignTwist C (SignTwist C M)), fSS (g • a) = g • fSS a := fun g a ↦ by
    rcases hC g with hg | hg
    · rw [hg, one_smul, one_smul]
    · rw [hg]
      apply SignTwist.ext
      change fS (c • a).val = (c • fSS a).val
      rw [signTwist_smul_gen c hc hc1 hC, signTwist_smul_gen c hc hc1 hC]
      change fS (-(c • a.val)) = -(c • fS a.val)
      rw [_root_.map_neg, _root_.map_smul]
  let fDM := ofDiscreteModuleMap
    (doubleSignTwistEquiv (M := M) c hc hc1 hC).toAddMonoidHom.toIntLinearMap
    (doubleSignTwistEquiv_smul c hc hc1 hC)
  let fDN := ofDiscreteModuleMap
    (doubleSignTwistEquiv (M := N) c hc hc1 hC).toAddMonoidHom.toIntLinearMap
    (doubleSignTwistEquiv_smul c hc hc1 hC)
  have hsq : fDM ≫ ofDiscreteModuleMap fSS.toIntLinearMap hfSS =
      ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap (fun g m ↦ _root_.map_smul f g m) ≫
        fDN := by
    ext m
    rfl
  have h0 : (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap fSS.toIntLinearMap hfSS) (n + 1)).hom
      ((TauCeti.ContinuousCohomology.coeffMap fDM (n + 1)).hom x) =
      (TauCeti.ContinuousCohomology.coeffMap fDN (n + 1)).hom
        ((TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m)
          (n + 1)).hom x) := by
    have hc1' := TauCeti.ContinuousCohomology.coeffMap_comp fDM
      (ofDiscreteModuleMap fSS.toIntLinearMap hfSS) (n + 1)
    have hc2' := TauCeti.ContinuousCohomology.coeffMap_comp
      (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m)
      fDN (n + 1)
    have hEq := congrArg (fun φ ↦ φ.hom x) (hc1'.symm.trans ((congrArg
      (fun ψ ↦ TauCeti.ContinuousCohomology.coeffMap ψ (n + 1)) hsq).trans hc2'))
    simpa only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] using hEq
  rw [c2PeriodicityIso_apply, c2PeriodicityIso_apply]
  rw [c2SignShiftIso_naturality c hc hc1 hC f (n + 1)]
  rw [c2SignShiftIso_naturality c hc hc1 hC fS n]
  rw [h0]

/-- One-step isomorphism `H^{n+1}(C, M) ≃+ H^{n+2}(C, M)` for any `2`-torsion `C`-module `M`. -/
def c2TwoTorsionShiftIso {C M : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [DiscreteTopology C] [CompactSpace C] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c)
    (h2M : ∀ m : M, 2 • m = 0) (n : ℕ) :
    continuousCohomology (n + 1) (ofDiscreteModule ℤ C M) ≃+
      continuousCohomology (n + 2) (ofDiscreteModule ℤ C M) := by
  let _ : DistribMulAction C (SignTwist C M) := signTwistDistribMulAction c hc hc1 hC
  let _ : ContinuousSMul C (SignTwist C M) := ⟨continuous_of_discreteTopology⟩
  have hneg : ∀ m : M, -m = m := fun m ↦ by
    have h := h2M m
    rw [two_nsmul] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  let e : M ≃+ SignTwist C M :=
    { toFun := fun m ↦ ⟨m⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have he : ∀ (g : C) (m : M), e (g • m) = g • e m := fun g m ↦ by
    rcases hC g with hg | hg
    · rw [hg, one_smul, one_smul]
    · rw [hg]
      apply SignTwist.ext
      rw [signTwist_smul_gen c hc hc1 hC]
      exact (hneg (c • m)).symm
  let f : ofDiscreteModule ℤ C M ⟶ ofDiscreteModule ℤ C (SignTwist C M) :=
    ofDiscreteModuleMap e.toAddMonoidHom.toIntLinearMap he
  let g : ofDiscreteModule ℤ C (SignTwist C M) ⟶ ofDiscreteModule ℤ C M :=
    ofDiscreteModuleMap e.symm.toAddMonoidHom.toIntLinearMap (fun h x ↦ by
      apply e.injective
      change e (e.symm (h • x)) = e (h • e.symm x)
      rw [he, e.apply_symm_apply, e.apply_symm_apply])
  have hfg : f ≫ g = 𝟙 _ := by
    ext m
    rfl
  have hgf : g ≫ f = 𝟙 _ := by
    ext x
    rfl
  let e0 : continuousCohomology (n + 1) (ofDiscreteModule ℤ C M) ≃+
      continuousCohomology (n + 1) (ofDiscreteModule ℤ C (SignTwist C M)) :=
    AddEquiv.ofBijective (TauCeti.ContinuousCohomology.coeffMap f (n + 1)).hom.toAddMonoidHom
      ⟨Function.LeftInverse.injective (g := (TauCeti.ContinuousCohomology.coeffMap g (n + 1)).hom)
          (fun x ↦ by
            have h1 := congrArg (fun φ ↦ φ.hom x)
              ((TauCeti.ContinuousCohomology.coeffMap_comp f g (n + 1)).symm.trans
                (hfg ▸ TauCeti.ContinuousCohomology.coeffMap_id _ (n + 1)))
            simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
              TopModuleCat.hom_id, ContinuousLinearMap.id_apply] at h1
            exact h1),
        Function.RightInverse.surjective
          (g := (TauCeti.ContinuousCohomology.coeffMap g (n + 1)).hom) (fun y ↦ by
            have h1 := congrArg (fun φ ↦ φ.hom y)
              ((TauCeti.ContinuousCohomology.coeffMap_comp g f (n + 1)).symm.trans
                (hgf ▸ TauCeti.ContinuousCohomology.coeffMap_id _ (n + 1)))
            simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
              TopModuleCat.hom_id, ContinuousLinearMap.id_apply] at h1
            exact h1)⟩
  exact e0.trans (c2SignShiftIso (M := M) c hc hc1 hC n)

/-- For an order-two group `C = ⟨c⟩` acting trivially on a two-element group `M`, every positive
cohomology group `H^{n+1}(C, M)` has cardinality `2`. -/
theorem natCard_c2_succ_eq_two {C M : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [DiscreteTopology C] [CompactSpace C] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction C M] [ContinuousSMul C M]
    (c : C) (hc : c * c = 1) (hc1 : c ≠ 1) (hC : ∀ g : C, g = 1 ∨ g = c)
    (htriv : ∀ (g : C) (m : M), g • m = m) (hcardM : Nat.card M = 2) (n : ℕ) :
    Nat.card (continuousCohomology (n + 1) (ofDiscreteModule ℤ C M)) = 2 := by
  have _ : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have h2M : ∀ m : M, 2 • m = 0 := fun m ↦ by
    have hdvd : addOrderOf m ∣ Nat.card M := addOrderOf_dvd_natCard m
    rw [hcardM] at hdvd
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd
  induction n with
  | zero =>
    rw [Nat.card_congr (explicitH1AddEquivContinuousCohomology C M).symm.toEquiv]
    have hB1 : B1 C M = ⊥ := by
      ext z
      rw [AddSubgroup.mem_bot, mem_B1_iff]
      constructor
      · rintro ⟨m, hm⟩
        funext g
        rw [← hm g, htriv g m, sub_self]
        rfl
      · rintro rfl
        exact ⟨0, fun g ↦ by rw [smul_zero, sub_self]; rfl⟩
    let ev : H1 C M →+ M :=
      QuotientAddGroup.lift ((B1 C M).addSubgroupOf (Z1 C M))
        { toFun := fun z ↦ z.1 c
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
        (fun z hz ↦ by
          rw [AddSubgroup.mem_addSubgroupOf, hB1, AddSubgroup.mem_bot] at hz
          exact congrFun hz c)
    have hev_bij : Bijective ev := by
      refine ⟨?_, fun m ↦ ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro q hq
        induction q using QuotientAddGroup.induction_on with
        | H z =>
          rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, hB1,
            AddSubgroup.mem_bot]
          funext g
          rcases hC g with hg | hg
          · rw [hg]
            have h1 := (mem_Z1_iff.mp z.2).2 1 1
            rw [mul_one, htriv 1] at h1
            exact add_left_cancel (h1.symm.trans (add_zero (z.1 1)).symm)
          · rw [hg]
            exact hq
      · classical
        let z : Z1 C M :=
          ⟨fun g ↦ if g = 1 then 0 else m, mem_Z1_iff.mpr ⟨continuous_of_discreteTopology,
            fun g₁ g₂ ↦ by
              rcases hC g₁ with h1 | h1 <;> rcases hC g₂ with h2 | h2
              · simp [h1, h2, htriv]
              · simp [h1, h2, hc1, htriv]
              · simp [h1, h2, hc1, htriv]
              · simp only [h1, h2, hc, ↓reduceIte, hc1, htriv]
                rw [← two_nsmul, h2M m]⟩⟩
        exact ⟨QuotientAddGroup.mk z, by change (if c = 1 then 0 else m) = m; simp [hc1]⟩
    rw [Nat.card_congr (AddEquiv.ofBijective ev hev_bij).toEquiv, hcardM]
  | succ n ih =>
    rw [← Nat.card_congr (c2TwoTorsionShiftIso (M := M) c hc hc1 hC h2M n).toEquiv]
    exact ih

end C2Periodicity

/-! ### 2. Real-Place Subgroups and Global-to-Archimedean Localization -/

section RealLocalizationMap

/-- Order-two subgroup `C_{2, v} = ⟨q0RealConj p N U v hv⟩ ≤ U` attached to a real place `v`. -/
@[expose] def q0RealSubgroup (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) : Subgroup U.toSubgroup :=
  Subgroup.zpowers (q0RealConj p N U v hv)

theorem q0RealConj_not_mem_q0PlusOpenSubgroup (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) :
    (q0RealConj p N U v hv).1 ∉ q0PlusOpenSubgroup p N := by
  intro hmem
  let V : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
    U ⊓ q0PlusOpenSubgroup p N
  have htc : IsTotallyComplex (q0FixedField p N V) :=
    isTotallyComplex_of_fixingSubgroup_le_plus p N (q0FixedField p N V) fun g hg ↦ by
      rw [fixingSubgroup_q0FixedField] at hg
      rw [← sepQuotEquivSRamified_mk p N g, ← mem_q0PlusOpenSubgroup_iff]
      exact hg.2
  let ι := q0RealPlaceLift p N U v
  have hfix : sepComplexConj ι ∈ (q0FixedField p N V).fixingSubgroup := by
    rw [fixingSubgroup_q0FixedField]
    have hq : (QuotientGroup.mk (sepComplexConj ι) :
        TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) = (q0RealConj p N U v hv).1 :=
      (q0RealConj_val p N U v hv).symm
    change QuotientGroup.mk (sepComplexConj ι) ∈ U ∧
      QuotientGroup.mk (sepComplexConj ι) ∈ q0PlusOpenSubgroup p N
    rw [hq]
    exact ⟨(q0RealConj p N U v hv).2, hmem⟩
  let φ : q0FixedField p N V →+* ℂ := ι.comp (q0FixedField p N V).val.toRingHom
  have hreal : ComplexEmbedding.IsReal φ :=
    ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦ by
      change starRingEnd ℂ (ι x.1) = ι x.1
      have hx : sepComplexConj ι x.1 = x.1 := by
        rw [IntermediateField.mem_fixingSubgroup_iff] at hfix
        exact hfix x.1 x.2
      rw [← Complex.star_def, ← sepComplexConj_apply ι x.1, hx]
  exact IsTotallyComplex.complexEmbedding_not_isReal φ hreal

theorem q0RealConj_ne_one (p N : ℕ) [Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) :
    q0RealConj p N U v hv ≠ 1 := fun h ↦
  q0RealConj_not_mem_q0PlusOpenSubgroup p N U v hv (by
    have h1 : (q0RealConj p N U v hv).1 = 1 := congrArg Subtype.val h
    rw [h1]
    exact (q0PlusOpenSubgroup p N).one_mem)

theorem eq_one_or_gen_q0RealSubgroup (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (g : q0RealSubgroup p N U v hv) :
    g = 1 ∨ g = ⟨q0RealConj p N U v hv, Subgroup.mem_zpowers _⟩ := by
  rcases g with ⟨x, hx⟩
  rw [q0RealSubgroup, Subgroup.mem_zpowers_iff] at hx
  rcases hx with ⟨k, rfl⟩
  have h2 : q0RealConj p N U v hv ^ (2 : ℤ) = 1 := by
    rw [zpow_two]
    exact q0RealConj_mul_self p N U v hv
  have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  have hrem : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
  rcases hrem with h0 | h1
  · left
    apply Subtype.ext
    change q0RealConj p N U v hv ^ k = 1
    rw [hdiv, h0, add_zero, zpow_mul, h2, one_zpow]
  · right
    apply Subtype.ext
    change q0RealConj p N U v hv ^ k = q0RealConj p N U v hv
    rw [hdiv, h1, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

theorem finite_q0RealSubgroup (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) :
    Finite (q0RealSubgroup p N U v hv) := by
  let f : Bool → q0RealSubgroup p N U v hv :=
    fun b ↦ if b then ⟨q0RealConj p N U v hv, Subgroup.mem_zpowers _⟩ else 1
  refine Finite.of_surjective f fun g ↦ ?_
  rcases eq_one_or_gen_q0RealSubgroup p N U v hv g with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem isClosed_q0RealSubgroup (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal) :
    IsClosed (q0RealSubgroup p N U v hv : Set U.toSubgroup) := by
  have _ : Finite (q0RealSubgroup p N U v hv) := finite_q0RealSubgroup p N U v hv
  exact Set.Finite.isClosed (Set.toFinite _)

/-- Global-to-archimedean localization map
`loc_∞^q(U, M) : H^q(U, M) →+ ∏_{v real} H^q(C_{2, v}, M)`. -/
def q0RealLocMap (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] (q : ℕ) :
    continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup M) →+
      ∀ v : {v : InfinitePlace (q0FixedField p N U) // v.IsReal},
        continuousCohomology q (ofDiscreteModule ℤ (q0RealSubgroup p N U v.1 v.2) M) where
  toFun x v :=
    (TauCeti.ContinuousCohomology.res (q0RealSubgroup p N U v.1 v.2)
      (ofDiscreteModule ℤ U.toSubgroup M) q ≫
      eqToHom (congrArg (continuousCohomology q)
        (res_ofDiscreteModule (R := ℤ) (q0RealSubgroup p N U v.1 v.2)))).hom x
  map_zero' := funext fun _ ↦ _root_.map_zero _
  map_add' x y := funext fun _ ↦ _root_.map_add _ x y

/-- Componentwise unfolding equation for `q0RealLocMap` at a real infinite place `v`. -/
theorem q0RealLocMap_apply (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup M))
    (v : {v : InfinitePlace (q0FixedField p N U) // v.IsReal}) :
    q0RealLocMap p N U M q x v =
      (TauCeti.ContinuousCohomology.res (q0RealSubgroup p N U v.1 v.2)
        (ofDiscreteModule ℤ U.toSubgroup M) q ≫
        eqToHom (congrArg (continuousCohomology q)
          (res_ofDiscreteModule (R := ℤ) (q0RealSubgroup p N U v.1 v.2)))).hom x := by
  rfl

theorem q0RealLocMap_coeffMap (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    {M₁ M₂ : Type} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction U.toSubgroup M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction U.toSubgroup M₂]
    (f : M₁ →+[U.toSubgroup] M₂) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup M₁))
    (v : {v : InfinitePlace (q0FixedField p N U) // v.IsReal}) :
    q0RealLocMap p N U M₂ q
        ((TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m)
          q).hom x) v =
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap (fun g m ↦ by
          change f (g.1 • m) = g.1 • f m; exact _root_.map_smul f g.1 m)) q).hom
        (q0RealLocMap p N U M₁ q x v) := by
  let C := q0RealSubgroup p N U v.1 v.2
  let fU := ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m
  let fC := ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
    (fun (g : C) m ↦ by change f (g.1 • m) = g.1 • f m; exact _root_.map_smul f g.1 m)
  have h1 := TauCeti.ContinuousCohomology.coeffMap_comp_res C fU q
  have h2 : eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) C)) ≫
      TauCeti.ContinuousCohomology.coeffMap fC q =
      (continuousCohomologyFunctor ℤ C q).map ((TopRep.resFunctor C.subtype).map fU) ≫
        eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) C)) := by
    have hmor : (TopRep.resFunctor C.subtype).map fU ≫
        eqToHom (res_ofDiscreteModule (R := ℤ) C) =
      eqToHom (res_ofDiscreteModule (R := ℤ) C) ≫ fC := by
      ext m
      rfl
    have hmap := congrArg (continuousCohomologyFunctor ℤ C q).map hmor
    simp only [Functor.map_comp, eqToHom_map] at hmap
    exact hmap.symm
  have hcomp : TauCeti.ContinuousCohomology.coeffMap fU q ≫
      TauCeti.ContinuousCohomology.res C (ofDiscreteModule ℤ U.toSubgroup M₂) q ≫
      eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) C)) =
      TauCeti.ContinuousCohomology.res C (ofDiscreteModule ℤ U.toSubgroup M₁) q ≫
      eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) C)) ≫
      TauCeti.ContinuousCohomology.coeffMap fC q := by
    calc _ = (TauCeti.ContinuousCohomology.coeffMap fU q ≫
            TauCeti.ContinuousCohomology.res C (ofDiscreteModule ℤ U.toSubgroup M₂) q) ≫
            eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) C)) :=
          (Category.assoc _ _ _).symm
      _ = (TauCeti.ContinuousCohomology.res C (ofDiscreteModule ℤ U.toSubgroup M₁) q ≫
            TauCeti.ContinuousCohomology.coeffMap ((TopRep.resFunctor C.subtype).map fU) q) ≫
            eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) C)) :=
          congrArg (· ≫ _) h1
      _ = TauCeti.ContinuousCohomology.res C (ofDiscreteModule ℤ U.toSubgroup M₁) q ≫
            (TauCeti.ContinuousCohomology.coeffMap ((TopRep.resFunctor C.subtype).map fU) q ≫
            eqToHom (congrArg (continuousCohomology q) (res_ofDiscreteModule (R := ℤ) C))) :=
          Category.assoc _ _ _
      _ = _ := congrArg (_ ≫ ·) h2.symm
  have h3 := congrArg (fun φ ↦ φ.hom x) hcomp
  simpa only [q0RealLocMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TopModuleCat.hom_comp,
    ContinuousLinearMap.comp_apply] using h3

theorem q0RealLocMap_delta (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A] [ContinuousSMul U.toSubgroup A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C] [ContinuousSMul U.toSubgroup C]
    (S : DiscreteShortExact U.toSubgroup A B C) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ U.toSubgroup C))
    (v : {v : InfinitePlace (q0FixedField p N U) // v.IsReal}) :
    have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
    have _ : CompactSpace (q0RealSubgroup p N U v.1 v.2) :=
      isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup p N U v.1 v.2).isCompact
    q0RealLocMap p N U A (q + 1) ((S.delta q).hom x) v =
      ((S.restrict (q0RealSubgroup p N U v.1 v.2)).delta q).hom (q0RealLocMap p N U C q x v) := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : CompactSpace (q0RealSubgroup p N U v.1 v.2) :=
    isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup p N U v.1 v.2).isCompact
  let K := q0RealSubgroup p N U v.1 v.2
  have hnat := S.delta_map (S.restrict K) (ContinuousMonoidHom.subgroupSubtype K)
    (AddMonoidHom.id A) (AddMonoidHom.id B) (AddMonoidHom.id C)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by rw [DiscreteShortExact.restrict_incl]; rfl)
    (fun _ ↦ by rw [DiscreteShortExact.restrict_proj]; rfl) q
  have hres : ∀ {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] (n : ℕ),
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype K)
        (ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* U.toSubgroup)
          (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl)) n =
      TauCeti.ContinuousCohomology.res K (ofDiscreteModule ℤ U.toSubgroup M) n ≫
        eqToHom (congrArg (continuousCohomology n) (res_ofDiscreteModule (R := ℤ) K)) := by
    intro M _ _ _ _ _ n
    rw [TauCeti.ContinuousCohomology.res_def]
    have heq : eqToHom (congrArg (continuousCohomology n)
          (res_ofDiscreteModule (R := ℤ) (M := M) K)) =
        _root_.ContinuousCohomology.map (ContinuousMonoidHom.id K)
          (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) n := by
      have h1 := eqToHom_map (continuousCohomologyFunctor ℤ K n)
        (res_ofDiscreteModule (R := ℤ) (M := M) K)
      rw [continuousCohomologyFunctor_map, TauCeti.ContinuousCohomology.coeffMap_def] at h1
      exact h1.symm
    have hpair : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype K : K →* U.toSubgroup)
        (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl) =
        eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K) := by
      refine TopRep.hom_ext (DFunLike.ext _ _ fun (m : M) ↦ ?_)
      exact ofDiscreteModulePair_hom_apply _ _ _ m
    have hcomp := _root_.ContinuousCohomology.map_comp
      (X := ofDiscreteModule ℤ U.toSubgroup M)
      (Y := TopRep.res (K.subtype : K →* U.toSubgroup) (ofDiscreteModule ℤ U.toSubgroup M))
      (Z := ofDiscreteModule ℤ K M)
      (ContinuousMonoidHom.subgroupSubtype K) (ContinuousMonoidHom.id K)
      (𝟙 _) (eqToHom (res_ofDiscreteModule (R := ℤ) (M := M) K)) n
    rw [heq]
    exact (map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl) (heq_of_eq hpair) n).trans hcomp
  rw [hres (q + 1), hres q] at hnat
  have hnat' := congrArg (fun φ ↦ φ.hom x) hnat
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hnat'
  exact hnat'

end RealLocalizationMap

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
