/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google LLC
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.RealDescent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
import TauCeti.RepresentationTheory.Induction.Artin.Spanning

/-!
# Exact Multiplicativity at `p = 2` and Unconditional Global Euler–Poincaré Formula

This file combines the degree-`3` real-place localization isomorphism from `RealDescent` with `C₂`
two-periodicity from `RealPeriodicity` to prove multiplicativity of `χ(U, M) / χ_∞(U, M)` on short
exact sequences at `p = 2`, deduce the `p = 2` Brauer-induction Euler–Poincaré formula, and unify
all primes `p` into Tate's unconditional global Euler–Poincaré characteristic formula on `Q₀`.

## Main results

* `q0EulerQuot_mul_of_exact_two`: exact multiplicativity of `q0CohomEulerChar / q0ArchEulerFactor`
  on discrete short exact sequences of finite `2`-primary `U`-modules.
* `global_euler_quotInflMod_two`: global Euler–Poincaré formula for `𝔽₂`-modules inflated from
  finite quotients `U ⧸ V` with `V' ≤ Q₀⁺`.
* `global_euler_natCard_two`: global Euler–Poincaré formula for every finite `2`-primary `U`-module.
* `global_euler_natCard_q0`: unconditional Tate global Euler–Poincaré formula for every prime `p`,
  positive integer `N`, open subgroup `U ≤ Q₀`, and finite `p`-primary discrete `U`-module `M`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer (1977), Chapter 17.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField Module NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Exact Multiplicativity at `p = 2` and Unconditional Global Euler–Poincaré Formula -/

section UnconditionalGlobalEuler

private theorem coeffMap_ofDiscreteModuleMap_eq {G A B : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [DistribMulAction G B]
    {f₁ f₂ : A →ₗ[ℤ] B} {hf₁ : ∀ (g : G) (a : A), f₁ (g • a) = g • f₁ a}
    {hf₂ : ∀ (g : G) (a : A), f₂ (g • a) = g • f₂ a} (h : ∀ a, f₁ a = f₂ a) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ G A)) :
    (TauCeti.ContinuousCohomology.coeffMap (ofDiscreteModuleMap f₁ hf₁) q).hom x =
      (TauCeti.ContinuousCohomology.coeffMap (ofDiscreteModuleMap f₂ hf₂) q).hom x := by
  have heq : ofDiscreteModuleMap f₁ hf₁ = ofDiscreteModuleMap f₂ hf₂ :=
    TopRep.hom_ext (DFunLike.ext _ _ fun (a : A) ↦
      (ofDiscreteModuleMap_hom_apply f₁ hf₁ a).trans
        ((h a).trans (ofDiscreteModuleMap_hom_apply f₂ hf₂ a).symm))
  exact congrArg (fun m ↦ (TauCeti.ContinuousCohomology.coeffMap m q).hom x) heq

private theorem natCard_h0_q0RealSubgroup_eq (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (v : InfinitePlace (q0FixedField p N U)) (hv : v.IsReal)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] :
    Nat.card (continuousCohomology 0
      (ofDiscreteModule ℤ (q0RealSubgroup p N U v hv) M)) =
      Nat.card {m : M // q0RealConj p N U v hv • m = m} := by
  let K := q0RealSubgroup p N U v hv
  have _ : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isClosed_q0RealSubgroup p N U v hv).isCompact
  rw [Nat.card_congr (explicitH0IsoContinuousCohomology K M).symm.toContinuousLinearEquiv.toEquiv]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1, (FixedPoints.mem_addSubgroup K M x.1).mp x.2
        ⟨q0RealConj p N U v hv, Subgroup.mem_zpowers _⟩⟩
      invFun := fun x ↦ ⟨x.1, (FixedPoints.mem_addSubgroup K M x.1).mpr fun g ↦ by
        rcases eq_one_or_gen_q0RealSubgroup p N U v hv g with rfl | rfl
        · exact one_smul K x.1
        · exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem prod_subtype_eq_prod_dite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (g : {a : α // p a} → ℚ) :
    ∏ x : {a : α // p a}, g x = ∏ a : α, if ha : p a then g ⟨a, ha⟩ else 1 := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have h1 : ∏ a ∈ Finset.univ.filter (fun a ↦ ¬ p a), (if ha : p a then g ⟨a, ha⟩ else 1) = 1 :=
    Finset.prod_eq_one fun a ha ↦ by
      have hna : ¬ p a := (Finset.mem_filter.mp ha).2
      simp only [hna, ↓reduceDIte]
  rw [h1, mul_one, ← Finset.prod_coe_sort (Finset.univ.filter p)]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun a ↦ by simp) _ _ fun a ↦ ?_
  simp [a.2]

private theorem natCard_exact_four_term {A0 B0 C0 A1 B1 : Type*} [AddCommGroup A0]
    [AddCommGroup B0] [AddCommGroup C0] [AddCommGroup A1] [AddCommGroup B1]
    (f0 : A0 →+ B0) (f1 : B0 →+ C0) (d0 : C0 →+ A1) (i1 : A1 →+ B1)
    (hf0 : Injective f0) (h1 : f1.ker = f0.range) (h2 : d0.ker = f1.range)
    (h3 : d0.range = i1.ker) :
    Nat.card A0 * Nat.card C0 = Nat.card B0 * Nat.card i1.ker := by
  have hcard_B : Nat.card A0 * Nat.card f1.range = Nat.card B0 := by
    have hA0 : Nat.card A0 = Nat.card f0.range :=
      Nat.card_congr (Equiv.ofBijective f0.rangeRestrict
        ⟨fun x y h ↦ hf0 (congrArg Subtype.val h), f0.rangeRestrict_surjective⟩)
    rw [hA0, ← h1]
    exact AddSubgroup.card_ker_mul_card_range f1
  have hcard_C : Nat.card f1.range * Nat.card i1.ker = Nat.card C0 := by
    rw [← h2, ← h3]
    exact AddSubgroup.card_ker_mul_card_range d0
  calc
    Nat.card A0 * Nat.card C0 = Nat.card A0 * (Nat.card f1.range * Nat.card i1.ker) := by
      rw [hcard_C]
    _ = (Nat.card A0 * Nat.card f1.range) * Nat.card i1.ker := by ring
    _ = Nat.card B0 * Nat.card i1.ker := by rw [hcard_B]

private theorem natCard_ker_eq_of_equiv_comm {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup A₂] [AddCommGroup B₂]
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (eA : A₁ ≃+ A₂) (eB : B₁ ≃+ B₂)
    (hcomm : ∀ x, eB (f₁ x) = f₂ (eA x)) :
    Nat.card f₁.ker = Nat.card f₂.ker :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨eA x.1, by
        change f₂ (eA x.1) = 0
        rw [← hcomm x.1, AddMonoidHom.mem_ker.mp x.2, _root_.map_zero]⟩
      invFun := fun y ↦ ⟨eA.symm y.1, by
        change f₁ (eA.symm y.1) = 0
        apply eB.injective
        rw [hcomm, eA.apply_symm_apply, AddMonoidHom.mem_ker.mp y.2, _root_.map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eA.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eA.apply_symm_apply y.1) }

private theorem natCard_ker_incl3_eq_prod_real_ker1 (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A] [ContinuousSMul U.toSubgroup A] [Finite A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B] [Finite B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C]
    (hA : IsAddPGroup 2 A) (hB : IsAddPGroup 2 B)
    (S : DiscreteShortExact U.toSubgroup A B C)
    [Fintype {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}] :
    let incl3U : continuousCohomology 3 (ofDiscreteModule ℤ U.toSubgroup A) →+
        continuousCohomology 3 (ofDiscreteModule ℤ U.toSubgroup B) :=
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3).hom.toAddMonoidHom
    let incl1V (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}) :
        continuousCohomology 1 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) A) →+
        continuousCohomology 1 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) B) :=
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (S.restrict (q0RealSubgroup 2 N U v.1 v.2)).incl.toIntLinearMap
          (S.restrict (q0RealSubgroup 2 N U v.1 v.2)).incl_equivariant) 1).hom.toAddMonoidHom
    Nat.card incl3U.ker =
      ∏ v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}, Nat.card (incl1V v).ker := by
  classical
  intro incl3U incl1V
  let F := q0FixedField 2 N U
  let iM : A →+[U.toSubgroup] B := { S.incl with map_smul' := S.incl_equivariant }
  let incl3V (v : {v : InfinitePlace F // v.IsReal}) :
      continuousCohomology 3 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) A) →+
      continuousCohomology 3 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap iM.toAddMonoidHom.toIntLinearMap
        (fun (g : q0RealSubgroup 2 N U v.1 v.2) m ↦ by
          change iM (g.1 • m) = g.1 • iM m; exact _root_.map_smul iM g.1 m))
      3).hom.toAddMonoidHom
  have hincl3_eq : ∀ x, incl3U x =
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap iM.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul iM g m)
        3).hom x := fun x ↦ coeffMap_ofDiscreteModuleMap_eq (fun _ ↦ rfl) 3 x
  have hlocA := (hasRealLocIso_of_finite_twoPrimary N hN U A hA).2 3 le_rfl
  have hlocB := (hasRealLocIso_of_finite_twoPrimary N hN U B hB).2 3 le_rfl
  let eA := AddEquiv.ofBijective (q0RealLocMap 2 N U A 3) hlocA
  let eB := AddEquiv.ofBijective (q0RealLocMap 2 N U B 3) hlocB
  have hker3_pi : Nat.card incl3U.ker =
      Nat.card (∀ v : {v : InfinitePlace F // v.IsReal}, (incl3V v).ker) := by
    let incl3Pi : (∀ v : {v : InfinitePlace F // v.IsReal},
        continuousCohomology 3 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) A)) →+
        (∀ v : {v : InfinitePlace F // v.IsReal},
        continuousCohomology 3 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) B)) :=
      { toFun := fun g v ↦ incl3V v (g v)
        map_zero' := funext fun v ↦ _root_.map_zero (incl3V v)
        map_add' := fun g₁ g₂ ↦ funext fun v ↦ _root_.map_add (incl3V v) (g₁ v) (g₂ v) }
    have hker_eq1 : Nat.card incl3U.ker = Nat.card incl3Pi.ker :=
      natCard_ker_eq_of_equiv_comm incl3U incl3Pi eA eB fun x ↦ funext fun v ↦
        (congrFun (congrArg (q0RealLocMap 2 N U B 3) (hincl3_eq x)) v).trans
          (q0RealLocMap_coeffMap 2 N U iM 3 x v)
    refine hker_eq1.trans (Nat.card_congr
      { toFun := fun x v ↦ ⟨x.1 v, congrFun x.2 v⟩
        invFun := fun y ↦ ⟨fun v ↦ (y v).1, funext fun v ↦ (y v).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
  rw [hker3_pi, Nat.card_pi]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  let K := q0RealSubgroup 2 N U v.1 v.2
  have _ : Finite K := finite_q0RealSubgroup 2 N U v.1 v.2
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
  let c : K := ⟨q0RealConj 2 N U v.1 v.2, Subgroup.mem_zpowers _⟩
  have hc : c * c = 1 := Subtype.ext (q0RealConj_mul_self 2 N U v.1 v.2)
  have hc1 : c ≠ 1 := fun h ↦ q0RealConj_ne_one 2 N U v.1 v.2 (congrArg Subtype.val h)
  have hK := eq_one_or_gen_q0RealSubgroup 2 N U v.1 v.2
  let pA := c2PeriodicityIso (C := K) (M := A) c hc hc1 hK 0
  let pB := c2PeriodicityIso (C := K) (M := B) c hc hc1 hK 0
  let iK : A →+[K] B := { S.incl with map_smul' := fun g a ↦ S.incl_equivariant g.1 a }
  have h3_eq : ∀ z, incl3V v z =
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap iK.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul iK g m)
        3).hom z := fun z ↦ coeffMap_ofDiscreteModuleMap_eq (fun _ ↦ rfl) 3 z
  have h1_eq : ∀ z, incl1V v z =
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap iK.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul iK g m)
        1).hom z := fun z ↦
    coeffMap_ofDiscreteModuleMap_eq (fun a ↦ congrArg (fun f : A →+ B ↦ f a)
      (DiscreteShortExact.restrict_incl S K)) 1 z
  exact (natCard_ker_eq_of_equiv_comm (incl1V v) (incl3V v) pA pB fun y ↦
    (congrArg pB (h1_eq y)).trans
      ((c2PeriodicityIso_naturality (C := K) c hc hc1 hK iK 0 y).symm.trans
        (h3_eq (pA y)).symm)).symm

private theorem natCard_real_exact_at_place (N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C]
    (S : DiscreteShortExact U.toSubgroup A B C)
    (v : {v : InfinitePlace (q0FixedField 2 N U) // v.IsReal}) :
    let K := q0RealSubgroup 2 N U v.1 v.2
    let incl1V : continuousCohomology 1 (ofDiscreteModule ℤ K A) →+
        continuousCohomology 1 (ofDiscreteModule ℤ K B) :=
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (S.restrict K).incl.toIntLinearMap
          (S.restrict K).incl_equivariant) 1).hom.toAddMonoidHom
    Nat.card {m : A // q0RealConj 2 N U v.1 v.2 • m = m} *
        Nat.card {m : C // q0RealConj 2 N U v.1 v.2 • m = m} =
      Nat.card {m : B // q0RealConj 2 N U v.1 v.2 • m = m} *
        Nat.card incl1V.ker := by
  intro K incl1V
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (isClosed_q0RealSubgroup 2 N U v.1 v.2).isCompact
  rw [← natCard_h0_q0RealSubgroup_eq 2 N U v.1 v.2 A,
    ← natCard_h0_q0RealSubgroup_eq 2 N U v.1 v.2 B,
    ← natCard_h0_q0RealSubgroup_eq 2 N U v.1 v.2 C]
  let SK := S.restrict K
  let f0 : continuousCohomology 0 (ofDiscreteModule ℤ K A) →+
      continuousCohomology 0 (ofDiscreteModule ℤ K B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap SK.incl.toIntLinearMap SK.incl_equivariant) 0).hom.toAddMonoidHom
  let f1 : continuousCohomology 0 (ofDiscreteModule ℤ K B) →+
      continuousCohomology 0 (ofDiscreteModule ℤ K C) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap SK.proj.toIntLinearMap SK.proj_equivariant) 0).hom.toAddMonoidHom
  let d0 : continuousCohomology 0 (ofDiscreteModule ℤ K C) →+
      continuousCohomology 1 (ofDiscreteModule ℤ K A) := (SK.delta 0).hom.toAddMonoidHom
  have hf0_inj : Injective f0 :=
    coeffMap_zero_injective (G := K) { SK.incl with map_smul' := SK.incl_equivariant }
      SK.incl_injective
  have hker1 : f1.ker = f0.range := AddSubgroup.ext fun x ↦ SK.longExact_exact₂ 0 x
  have hkerd : d0.ker = f1.range := AddSubgroup.ext fun x ↦ SK.longExact_exact₃ 0 x
  have hrngd : d0.range = incl1V.ker := AddSubgroup.ext fun x ↦ (SK.longExact_exact₁ 0 x).symm
  exact natCard_exact_four_term f0 f1 d0 incl1V hf0_inj hker1 hkerd hrngd

/-- Exact multiplicativity of the Euler–Poincaré ratio `χ(U, M) / χ_∞(U, M)` on every short exact
sequence `0 → A → B → C → 0` of finite `2`-primary discrete `U`-modules at `p = 2`. -/
theorem q0EulerQuot_mul_of_exact_two (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A] [ContinuousSMul U.toSubgroup A] [Finite A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B] [Finite B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C] [ContinuousSMul U.toSubgroup C] [Finite C]
    (hA : IsAddPGroup 2 A) (hB : IsAddPGroup 2 B) (hC : IsAddPGroup 2 C)
    (S : DiscreteShortExact U.toSubgroup A B C) :
    q0CohomEulerChar 2 N hN U B hB * (q0ArchEulerFactor 2 N U B)⁻¹ =
      (q0CohomEulerChar 2 N hN U A hA * (q0ArchEulerFactor 2 N U A)⁻¹) *
        (q0CohomEulerChar 2 N hN U C hC * (q0ArchEulerFactor 2 N U C)⁻¹) := by
  classical
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup A)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U A hA (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup A)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U A hA (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup A)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U A hA (by omega)
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup B)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U B hB (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup B)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U B hB (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup B)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U B hB (by omega)
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup C)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U C hC (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup C)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U C hC (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup C)) :=
    finite_continuousCohomology_q0_le_two 2 N hN U C hC (by omega)
  let F := q0FixedField 2 N U
  let incl3U : continuousCohomology 3 (ofDiscreteModule ℤ U.toSubgroup A) →+
      continuousCohomology 3 (ofDiscreteModule ℤ U.toSubgroup B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3).hom.toAddMonoidHom
  let incl1V (v : {v : InfinitePlace F // v.IsReal}) :
      continuousCohomology 1 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) A) →+
      continuousCohomology 1 (ofDiscreteModule ℤ (q0RealSubgroup 2 N U v.1 v.2) B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (S.restrict (q0RealSubgroup 2 N U v.1 v.2)).incl.toIntLinearMap
        (S.restrict (q0RealSubgroup 2 N U v.1 v.2)).incl_equivariant) 1).hom.toAddMonoidHom
  have hker_eq : Nat.card incl3U.ker =
      ∏ v : {v : InfinitePlace F // v.IsReal}, Nat.card (incl1V v).ker :=
    natCard_ker_incl3_eq_prod_real_ker1 N hN U hA hB S
  have hcardB : Nat.card B = Nat.card A * Nat.card C := by
    have hker : S.proj.ker = S.incl.range := AddSubgroup.ext fun b ↦ S.exact b
    have hrng : Nat.card S.proj.range = Nat.card C := by
      rw [AddMonoidHom.range_eq_top.mpr S.proj_surjective, AddSubgroup.card_top]
    have hkerA : Nat.card S.proj.ker = Nat.card A := by
      rw [hker]
      exact (Nat.card_congr (Equiv.ofBijective S.incl.rangeRestrict
        ⟨fun x y h ↦ S.incl_injective (congrArg Subtype.val h),
          S.incl.rangeRestrict_surjective⟩)).symm
    rw [← AddSubgroup.card_ker_mul_card_range S.proj, hkerA, hrng]
  have harch_rel : ((q0ArchEulerFactor 2 N U B : ℚˣ) : ℚ) =
      ((q0ArchEulerFactor 2 N U A : ℚˣ) : ℚ) * ((q0ArchEulerFactor 2 N U C : ℚˣ) : ℚ) *
        (Nat.card incl3U.ker : ℚ) := by
    rw [q0ArchEulerFactor_val, q0ArchEulerFactor_val, q0ArchEulerFactor_val,
      ← Finset.prod_mul_distrib, hker_eq, Nat.cast_prod]
    have hprod_real : ∏ v : {v : InfinitePlace F // v.IsReal}, (Nat.card (incl1V v).ker : ℚ) =
        ∏ v : InfinitePlace F,
          if hv : v.IsReal then (Nat.card (incl1V ⟨v, hv⟩).ker : ℚ) else 1 :=
      prod_subtype_eq_prod_dite (fun v : InfinitePlace F ↦ v.IsReal)
        (fun v ↦ (Nat.card (incl1V v).ker : ℚ))
    rw [hprod_real, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v.IsReal
    · simp only [hv, ↓reduceDIte]
      have hexQ : (Nat.card {m : A // q0RealConj 2 N U v hv • m = m} : ℚ) *
            Nat.card {m : C // q0RealConj 2 N U v hv • m = m} =
          Nat.card {m : B // q0RealConj 2 N U v hv • m = m} *
            Nat.card (incl1V ⟨v, hv⟩).ker := by
        exact_mod_cast natCard_real_exact_at_place N U S ⟨v, hv⟩
      have hposA : (Nat.card {m : A // q0RealConj 2 N U v hv • m = m} : ℚ) ≠ 0 := by
        have _ : Nonempty {m : A // q0RealConj 2 N U v hv • m = m} := ⟨⟨0, smul_zero _⟩⟩
        exact (Nat.cast_pos.mpr Nat.card_pos).ne'
      have hposB : (Nat.card {m : B // q0RealConj 2 N U v hv • m = m} : ℚ) ≠ 0 := by
        have _ : Nonempty {m : B // q0RealConj 2 N U v hv • m = m} := ⟨⟨0, smul_zero _⟩⟩
        exact (Nat.cast_pos.mpr Nat.card_pos).ne'
      have hposC : (Nat.card {m : C // q0RealConj 2 N U v hv • m = m} : ℚ) ≠ 0 := by
        have _ : Nonempty {m : C // q0RealConj 2 N U v hv • m = m} := ⟨⟨0, smul_zero _⟩⟩
        exact (Nat.cast_pos.mpr Nat.card_pos).ne'
      rw [hcardB]
      push_cast
      field_simp [hposA, hposB, hposC]
      have hmul := congrArg ((Nat.card A : ℚ) * (Nat.card C : ℚ) * ·) hexQ
      linarith
    · simp only [hv, ↓reduceDIte, mul_one, hcardB]
      push_cast
      rfl
  have hidQ : (Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup A)) : ℚ) *
        Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup C)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup B)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup A)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup C)) =
      Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup B)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup A)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup C)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup B)) *
        Nat.card incl3U.ker := by
    exact_mod_cast natCard_continuousCohomology_identity_with_h3_ker S
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have hcohom_rel : ((q0CohomEulerChar 2 N hN U B hB : ℚˣ) : ℚ) =
      ((q0CohomEulerChar 2 N hN U A hA : ℚˣ) : ℚ) *
        ((q0CohomEulerChar 2 N hN U C hC : ℚˣ) : ℚ) *
        (Nat.card incl3U.ker : ℚ) := by
    rw [q0CohomEulerChar_val, q0CohomEulerChar_val, q0CohomEulerChar_val]
    have hpos : ∀ {T : Type} [AddCommGroup T] [Finite T], (Nat.card T : ℚ) ≠ 0 :=
      fun {_ _ _} ↦ (Nat.cast_pos.mpr Nat.card_pos).ne'
    field_simp [hpos]
    linarith
  have harch_ne : ∀ (T : Type) [AddCommGroup T] [DistribMulAction U.toSubgroup T] [Finite T],
      ((q0ArchEulerFactor 2 N U T : ℚˣ) : ℚ) ≠ 0 := fun T _ _ _ ↦ (q0ArchEulerFactor 2 N U T).2.ne'
  have hker_pos : (Nat.card incl3U.ker : ℚ) ≠ 0 := by
    rw [hker_eq]
    have hpos : 0 < ∏ v : {v : InfinitePlace F // v.IsReal}, Nat.card (incl1V v).ker :=
      Finset.prod_pos fun v _ ↦ by
        have hex := natCard_real_exact_at_place N U S v
        have hA0 : 0 < Nat.card {m : A // q0RealConj 2 N U v.1 v.2 • m = m} := by
          have _ : Nonempty {m : A // q0RealConj 2 N U v.1 v.2 • m = m} := ⟨⟨0, smul_zero _⟩⟩
          exact Nat.card_pos
        have hC0 : 0 < Nat.card {m : C // q0RealConj 2 N U v.1 v.2 • m = m} := by
          have _ : Nonempty {m : C // q0RealConj 2 N U v.1 v.2 • m = m} := ⟨⟨0, smul_zero _⟩⟩
          exact Nat.card_pos
        have hprod : 0 < Nat.card {m : B // q0RealConj 2 N U v.1 v.2 • m = m} *
            Nat.card (incl1V v).ker := hex ▸ Nat.mul_pos hA0 hC0
        exact Nat.pos_of_mul_pos_left hprod
    exact (Nat.cast_pos.mpr hpos).ne'
  rw [hcohom_rel, harch_rel]
  field_simp [harch_ne A, harch_ne C, hker_pos]

private def quotientRepOfKernelTwo {G : Type} [Group G]
    (V : Subgroup G) [V.Normal] (M : Type) [AddCommGroup M] [Module (ZMod 2) M]
    [DistribMulAction G M] [SMulCommClass G (ZMod 2) M]
    (hV : ∀ v ∈ V, ∀ m : M, v • m = m) :
    Representation (ZMod 2) (G ⧸ V) M :=
  QuotientGroup.lift V (Representation.ofDistribMulAction (ZMod 2) G M) fun v hv ↦
    LinearMap.ext fun m ↦ hV v hv m

private theorem natCard_cohom_of_intLinearEquiv_two {G M N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    (e : M ≃ₗ[ℤ] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) (k : ℕ) :
    Nat.card (continuousCohomology k (ofDiscreteModule ℤ G M)) =
      Nat.card (continuousCohomology k (ofDiscreteModule ℤ G N)) :=
  Nat.card_congr (Equiv.ofBijective _
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      (ContinuousMulEquiv.refl G) e he k))

/-- Global Euler–Poincaré formula for `𝔽₂`-modules inflated from finite quotients `U ⧸ V` at
`p = 2` with `V' ≤ Q₀⁺`. -/
theorem global_euler_quotInflMod_two (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup 2 N)
    (M : FDRep (ZMod 2) (U.toSubgroup ⧸ V.toSubgroup)) :
    q0CohomEulerChar 2 N hN U (QuotInflMod M) (isAddPGroup_of_module_zmod 2) =
      q0ArchEulerFactor 2 N U (QuotInflMod M) := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : TotallyDisconnectedSpace U.toSubgroup := Subtype.totallyDisconnectedSpace
  have _ : Finite (U.toSubgroup ⧸ V.toSubgroup) :=
    V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  let Q := U.toSubgroup ⧸ V.toSubgroup
  have hshort : ∀ {S : ShortComplex (FDRep (ZMod 2) Q)}, S.ShortExact →
      Injective S.f.hom ∧ Exact S.f.hom S.g.hom ∧ Surjective S.g.hom := fun {S} hS ↦ by
    have h := hS.map_of_exact (forget₂ (FDRep (ZMod 2) Q) (Rep (ZMod 2) Q) ⋙
      forget₂ (Rep (ZMod 2) Q) (ModuleCat (ZMod 2)))
    exact ⟨h.moduleCat_injective_f,
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact,
      h.moduleCat_surjective_g⟩
  let Φ : ExactK0 (finiteModulesExactStructure (ZMod 2)[Q]) →+
      Additive (Units.posSubgroup ℚ) :=
    liftFDRepK0 (fun X ↦ Additive.ofMul
        (q0CohomEulerChar 2 N hN U (QuotInflMod X) (isAddPGroup_of_module_zmod 2) *
          (q0ArchEulerFactor 2 N U (QuotInflMod X))⁻¹)) fun S hS ↦ by
      obtain ⟨hf, hfg, hg⟩ := hshort hS
      let D : DiscreteShortExact U.toSubgroup (QuotInflMod S.X₁) (QuotInflMod S.X₂)
          (QuotInflMod S.X₃) :=
        { incl := (ConcreteCategory.hom S.f.hom).toAddMonoidHom
          proj := (ConcreteCategory.hom S.g.hom).toAddMonoidHom
          incl_equivariant := fun u x ↦ congrArg (fun φ ↦ φ x) (S.f.comm (QuotientGroup.mk u))
          proj_equivariant := fun u x ↦ congrArg (fun φ ↦ φ x) (S.g.comm (QuotientGroup.mk u))
          incl_injective := hf
          proj_surjective := hg
          exact := hfg }
      exact congrArg Additive.ofMul
        (q0EulerQuot_mul_of_exact_two N hN U (isAddPGroup_of_module_zmod 2)
          (isAddPGroup_of_module_zmod 2) (isAddPGroup_of_module_zmod 2) D)
  have hΦ_zero : Φ = 0 :=
    eq_of_comp_indK0_eq_of_cyclic_coprime 2 fun C hC ↦ hom_ext_fdRep fun B ↦ by
      simp only [AddMonoidHom.comp_apply, indK0_of_indFDRep, Φ, liftFDRepK0_of,
        AddMonoidHom.zero_apply]
      rw [q0CohomEulerChar_indFDRep_eq 2 N hN U V hVplus C hC.2 B, mul_inv_cancel]
      rfl
  have _ : Module.Finite (ZMod 2)[Q] (Representation.asModule M.ρ) :=
    Module.Finite.of_restrictScalars_finite (ZMod 2) (ZMod 2)[Q] _
  have hM0 : Φ (ExactK0.of (FGModuleCat.of (ZMod 2)[Q] (Representation.asModule M.ρ))) =
      Additive.ofMul
        (q0CohomEulerChar 2 N hN U (QuotInflMod M) (isAddPGroup_of_module_zmod 2) *
          (q0ArchEulerFactor 2 N U (QuotInflMod M))⁻¹) :=
    liftFDRepK0_of _ _ M
  exact mul_inv_eq_one.mp (Additive.ofMul.injective (hM0.symm.trans (DFunLike.congr_fun hΦ_zero _)))

private theorem global_euler_natCard_two_of_module_zmod (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
    (hM : IsAddPGroup 2 M) :
    q0CohomEulerChar 2 N hN U M hM = q0ArchEulerFactor 2 N U M := by
  have _ : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  obtain ⟨K₀, hK₀⟩ := (Set.finite_univ (α := M)).exists_openNormalSubgroup_smul_eq_self
    (G := U.toSubgroup)
  let Uplus : OpenNormalSubgroup U.toSubgroup :=
    { toSubgroup := (q0PlusOpenSubgroup 2 N).toSubgroup.comap U.toSubgroup.subtype
      isOpen' := (q0PlusOpenSubgroup 2 N).isOpen.preimage continuous_subtype_val
      isNormal' := Subgroup.Normal.comap (normal_q0PlusOpenSubgroup 2 N) U.toSubgroup.subtype }
  let V : OpenNormalSubgroup U.toSubgroup :=
    { toSubgroup := K₀.toSubgroup ⊓ Uplus.toSubgroup
      isOpen' := K₀.isOpen.inter Uplus.isOpen
      isNormal' := inferInstance }
  have hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup 2 N := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := (mem_openSubgroupMap_iff U V.toOpenSubgroup w).mp hw
    exact hu.2
  have _ : SMulCommClass U.toSubgroup (ZMod 2) M := ⟨fun u r m ↦ by
    rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul, smul_comm]⟩
  let ρQ : Representation (ZMod 2) (U.toSubgroup ⧸ V.toSubgroup) M :=
    quotientRepOfKernelTwo V.toSubgroup M fun v hv m ↦ hK₀ v hv.1 m trivial
  let A : FDRep (ZMod 2) (U.toSubgroup ⧸ V.toSubgroup) := FDRep.of ρQ
  have hA_eq := global_euler_quotInflMod_two N hN U V hVplus A
  have hcohom : q0CohomEulerChar 2 N hN U M hM =
      q0CohomEulerChar 2 N hN U (QuotInflMod A) (isAddPGroup_of_module_zmod 2) := by
    let eMA : M ≃ₗ[ℤ] QuotInflMod A :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hnat : ∀ k : ℕ,
        Nat.card (continuousCohomology k (ofDiscreteModule ℤ U.toSubgroup M)) =
          Nat.card (continuousCohomology k
            (ofDiscreteModule ℤ U.toSubgroup (QuotInflMod A))) := fun k ↦
      natCard_cohom_of_intLinearEquiv_two (G := U.toSubgroup) eMA (fun _ _ ↦ rfl) k
    apply Subtype.ext
    apply Units.ext
    rw [q0CohomEulerChar_val, q0CohomEulerChar_val]
    exact congrArg₂ (· / ·) (congrArg Nat.cast (hnat 1))
      (congrArg₂ (· * ·) (congrArg Nat.cast (hnat 0)) (congrArg Nat.cast (hnat 2)))
  have harch : q0ArchEulerFactor 2 N U M = q0ArchEulerFactor 2 N U (QuotInflMod A) := by
    classical
    apply Subtype.ext
    apply Units.ext
    rw [q0ArchEulerFactor_val, q0ArchEulerFactor_val]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · congr 1
    · rfl
  exact hcohom.trans (hA_eq.trans harch.symm)

/-- Global Euler–Poincaré formula for EVERY finite `2`-primary discrete `U`-module at `p = 2`. -/
theorem global_euler_natCard_two (N : ℕ) (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer 2 N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
    (hM : IsAddPGroup 2 M) :
    q0CohomEulerChar 2 N hN U M hM = q0ArchEulerFactor 2 N U M := by
  have haux : ∀ (n : ℕ) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction U.toSubgroup A] [ContinuousSMul U.toSubgroup A] [Finite A],
      (hA : IsAddPGroup 2 A) → Nat.card A ≤ n →
      q0CohomEulerChar 2 N hN U A hA = q0ArchEulerFactor 2 N U A := by
    intro n
    induction n with
    | zero =>
      intro A _ _ _ _ _ _ _ hle
      exact absurd hle (not_le_of_gt Nat.card_pos)
    | succ n ih =>
      intro A _ _ _ _ _ _ hA hle
      by_cases h2A : ∀ a : A, 2 • a = 0
      · exact @global_euler_natCard_two_of_module_zmod N hN U A _
          (AddCommGroup.zmodModule h2A) _ _ _ _ _ hA
      · push Not at h2A
        obtain ⟨a₀, ha₀⟩ := h2A
        let mul2 : A →+ A := nsmulAddMonoidHom 2
        let K : Type := mul2.ker
        let R : Type := mul2.range
        let _ : TopologicalSpace K := ⊥
        let _ : DiscreteTopology K := ⟨rfl⟩
        let _ : TopologicalSpace R := ⊥
        let _ : DiscreteTopology R := ⟨rfl⟩
        let _ : DistribMulAction U.toSubgroup K :=
          mul2.ker.restrictDistribMulAction fun u x hx ↦ by
            change 2 • (u • x) = 0
            rw [smul_comm, show 2 • x = 0 from hx, smul_zero]
        let _ : DistribMulAction U.toSubgroup R :=
          mul2.range.restrictDistribMulAction fun u y ⟨x, hx⟩ ↦ ⟨u • x, by
            have hx' : 2 • x = y := hx
            change 2 • (u • x) = u • y
            rw [smul_comm, hx']⟩
        have _ : ContinuousSMul U.toSubgroup K :=
          continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
            Subgroup.isOpen_mono (fun u hu ↦ Subtype.ext hu) (stabilizer_isOpen _ x.1)
        have _ : ContinuousSMul U.toSubgroup R :=
          continuousSMul_iff_stabilizer_isOpen.mpr fun y ↦
            Subgroup.isOpen_mono (fun u hu ↦ Subtype.ext hu) (stabilizer_isOpen _ y.1)
        have hK_2 : IsAddPGroup 2 K := fun x ↦ ⟨1, Subtype.ext (by rw [pow_one]; exact x.2)⟩
        have hR_2 : IsAddPGroup 2 R := fun y ↦ by
          obtain ⟨e, he⟩ := hA y.1
          exact ⟨e, Subtype.ext he⟩
        have hR_gt1 : 1 < Nat.card R := by
          have hne : (⟨2 • a₀, ⟨a₀, rfl⟩⟩ : R) ≠ 0 := fun h ↦ ha₀ (congrArg Subtype.val h)
          have _ : Nontrivial R := ⟨⟨_, 0, hne⟩⟩
          exact Finite.one_lt_card
        have hK_gt1 : 1 < Nat.card K := by
          classical
          obtain ⟨e, he⟩ := hA a₀
          have hex : ∃ t : ℕ, 2 ^ t • a₀ ≠ 0 ∧ 2 ^ (t + 1) • a₀ = 0 := by
            have hex0 : ∃ j, 2 ^ j • a₀ = 0 := ⟨e, he⟩
            let j₀ := Nat.find hex0
            have hj0 : 2 ^ j₀ • a₀ = 0 := Nat.find_spec hex0
            have hj0_pos : 0 < j₀ := by
              rcases j₀ with _ | j'
              · rw [pow_zero, one_nsmul] at hj0
                exact absurd (by rw [hj0, smul_zero]) ha₀
              · omega
            refine ⟨j₀ - 1, Nat.find_min hex0 (by omega), ?_⟩
            rwa [Nat.sub_add_cancel hj0_pos]
          obtain ⟨t, ht_ne, ht_zero⟩ := hex
          have hmem : 2 ^ t • a₀ ∈ mul2.ker := by
            change 2 • (2 ^ t • a₀) = 0
            rwa [← mul_nsmul', ← pow_succ']
          have hne : (⟨2 ^ t • a₀, hmem⟩ : K) ≠ 0 := fun h ↦ ht_ne (congrArg Subtype.val h)
          have _ : Nontrivial K := ⟨⟨_, 0, hne⟩⟩
          exact Finite.one_lt_card
        have hcard_mul : Nat.card K * Nat.card R = Nat.card A :=
          AddSubgroup.card_ker_mul_card_range mul2
        have hK_le : Nat.card K ≤ n := by nlinarith
        have hR_le : Nat.card R ≤ n := by nlinarith
        let S : DiscreteShortExact U.toSubgroup K A R :=
          { incl := mul2.ker.subtype
            proj := mul2.rangeRestrict
            incl_equivariant := fun _ _ ↦ rfl
            proj_equivariant := fun u a ↦ Subtype.ext (smul_comm 2 u a)
            incl_injective := Subtype.val_injective
            proj_surjective := mul2.rangeRestrict_surjective
            exact := fun a ↦ by
              change mul2.rangeRestrict a = 0 ↔ a ∈ Set.range mul2.ker.subtype
              rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
              exact ⟨fun ha ↦ ⟨⟨a, ha⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩ }
        have hmul := q0EulerQuot_mul_of_exact_two N hN U hK_2 hA hR_2 S
        rw [ih K hK_2 hK_le, ih R hR_2 hR_le, mul_inv_cancel, mul_inv_cancel, one_mul] at hmul
        exact mul_inv_eq_one.mp hmul
  exact haux (Nat.card M) M hM le_rfl

/-- **Unconditional Global Euler–Poincaré Formula on `Q₀` (all primes `p`, including `p = 2`)**:
for every prime `p`, every positive integer `N`, every open subgroup `U ≤ Q₀`, and every finite
`p`-primary discrete `U`-module `M`,
`|H¹(U, M)| / (|H⁰(U, M)| · |H²(U, M)|) = ∏_{v | ∞} |M| / [v real: |M^{c_v}|]`. -/
theorem global_euler_natCard_q0 (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
    (hM : IsAddPGroup p M) :
    q0CohomEulerChar p N hN U M hM = q0ArchEulerFactor p N U M := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact global_euler_natCard_two N hN U M hM
  · exact global_euler_natCard_of_le_plus_or_odd p N hN U (Or.inr hp2) (Nat.card M) M hM le_rfl

end UnconditionalGlobalEuler

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
