/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.TateEulerFormula
public import TauCeti.Algebra.Order.Ring.Units

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.SingleDegree
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso

/-!
# Global Euler–Poincaré Invariants and Exact Cardinality Identities on `Q₀`

This file defines the multiplicative global Euler–Poincaré invariants on open subgroups `U ≤ Q₀`
and proves their exactness and multiplicativity properties:
1. `cohomologicalDimensionAt_q0OpenSubgroup_le_two` and `subsingleton_h3_q0_of_le_plus_or_odd`:
   `cd_p(U) ≤ 2` and `H³(U, M) = 0` whenever `U ≤ Q₀⁺` or `p ≠ 2`.
2. `q0CohomEulerChar`, `q0ArchEulerFactor`, `archimedeanEulerSum`, and their `p`-power
   identities on finite `𝔽_p`-modules.
3. `natCard_continuousCohomology_identity_with_h3_ker`: the exact ten-term cardinality identity
   retaining the degree-3 kernel defect `|ker(H³(G, A) → H³(G, B))|`, together with
   multiplicativity of `q0CohomEulerChar` (when `H³(U, A) = 0`) and `q0ArchEulerFactor` (when
   `U ≤ Q₀⁺` or `p ≠ 2`).

## Main definitions

* `q0CohomEulerChar`: cohomological Euler–Poincaré ratio `|H¹| / (|H⁰| · |H²|)` in `ℚ^×_{>0}`.
* `q0ArchEulerFactor`: archimedean Euler–Poincaré product `∏_{v | ∞} |M| / [v real: |M^{c_v}|]`.
* `archimedeanEulerSum`: archimedean `𝔽_p`-dimension sum `∑_{v | ∞} (dim M - [v real] dim M^{c_v})`.

## Main results

* `cohomologicalDimensionAt_q0OpenSubgroup_le_two`: `cd_p(U) ≤ 2` when `U ≤ Q₀⁺` or `p ≠ 2`.
* `subsingleton_h3_q0_of_le_plus_or_odd`: `H³(U, M) = 0` for discrete `p`-primary `U`-modules `M`.
* `natCard_continuousCohomology_identity_with_h3_ker`: exact ten-term cardinality identity with
  degree-3 kernel defect along a discrete short exact sequence.
* `q0CohomEulerChar_mul_of_exact_of_subsingleton_h3`: multiplicativity of `q0CohomEulerChar`.
* `q0ArchEulerFactor_mul_of_exact_of_le_plus_or_odd`: multiplicativity of `q0ArchEulerFactor`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField Module NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Cohomological Dimension, Euler Invariants, and Ten-Term Exact Identity -/

section EulerInvariants

/-- Every open subgroup `U ≤ Q₀` with `U ≤ Q₀⁺` or `p ≠ 2` has `cd_p(U) ≤ 2`. -/
theorem cohomologicalDimensionAt_q0OpenSubgroup_le_two (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hUp : U ≤ q0PlusOpenSubgroup p N ∨ p ≠ 2) :
    cohomologicalDimensionAt.{0} p U.toSubgroup ≤ 2 := by
  rcases hUp with hle | hp2
  · let Gplus := (q0PlusOpenSubgroup p N).toSubgroup
    have _ : CompactSpace Gplus := compactSpace_openSubgroup (q0PlusOpenSubgroup p N)
    have _ : TotallyDisconnectedSpace Gplus := Subtype.totallyDisconnectedSpace
    let H : Subgroup Gplus := U.toSubgroup.subgroupOf Gplus
    have hH_closed : IsClosed (H : Set Gplus) := U.isClosed.preimage continuous_subtype_val
    let eUH : U.toSubgroup ≃ₜ* H :=
      { toMulEquiv := (Subgroup.subgroupOfEquivOfLe hle).symm
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    rw [cohomologicalDimensionAt_congr eUH]
    exact (cohomologicalDimensionAt_le_of_isClosed hH_closed).trans
      (cohomologicalDimensionAt_q0Plus_le_two p N hN)
  · have hQ_cd : cohomologicalDimensionAt.{0} p
        (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) ≤ 2 := by
      rw [cohomologicalDimensionAt_congr (sepQuotEquivSRamified p N)]
      exact cohomologicalDimensionAt_sRamifiedGaloisGroup_le_two_of_ne_two p N hp2 hN
    exact (cohomologicalDimensionAt_le_of_isClosed U.isClosed).trans hQ_cd

/-- Vanishing of `H³(U, M)` for any discrete `p`-primary `U`-module `M` when `U ≤ Q₀⁺` or
`p ≠ 2`. -/
theorem subsingleton_h3_q0_of_le_plus_or_odd (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hUp : U ≤ q0PlusOpenSubgroup p N ∨ p ≠ 2)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] (hM : IsAddPGroup p M) :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ U.toSubgroup M)) := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  exact (cohomologicalDimensionAt_le_iff_forall_subsingleton_succ p U.toSubgroup 2).mp
    (cohomologicalDimensionAt_q0OpenSubgroup_le_two p N hN U hUp) M hM

/-- Cohomological Euler–Poincaré ratio `|H¹(U, M)| / (|H⁰(U, M)| · |H²(U, M)|)` in `ℚ^×_{>0}` for
any finite `p`-primary discrete `U`-module `M`. -/
def q0CohomEulerChar (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
    (hM : IsAddPGroup p M) : Units.posSubgroup ℚ :=
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    finite_continuousCohomology_q0_le_two p N hN U M hM (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    finite_continuousCohomology_q0_le_two p N hN U M hM (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    finite_continuousCohomology_q0_le_two p N hN U M hM (by omega)
  let c0 : ℚ := Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M))
  let c1 : ℚ := Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M))
  let c2 : ℚ := Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M))
  have hc0 : 0 < c0 := Nat.cast_pos.mpr Nat.card_pos
  have hc1 : 0 < c1 := Nat.cast_pos.mpr Nat.card_pos
  have hc2 : 0 < c2 := Nat.cast_pos.mpr Nat.card_pos
  ⟨Units.mk0 (c1 / (c0 * c2)) (div_ne_zero hc1.ne' (mul_ne_zero hc0.ne' hc2.ne')),
    div_pos hc1 (mul_pos hc0 hc2)⟩

@[simp]
theorem q0CohomEulerChar_val (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
    (hM : IsAddPGroup p M) :
    ((q0CohomEulerChar p N hN U M hM : ℚˣ) : ℚ) =
      (Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M)) : ℚ) /
        ((Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M)) : ℚ) *
          (Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M)) : ℚ)) := by
  rfl

/-- Archimedean Euler–Poincaré product `∏_{v | ∞} |M| / [v real: |M^{c_v}|]` in `ℚ^×_{>0}` for any
finite `U`-module `M`. -/
def q0ArchEulerFactor (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [DistribMulAction U.toSubgroup M] [Finite M] :
    Units.posSubgroup ℚ :=
  let _ := Classical.decPred (fun v : InfinitePlace (q0FixedField p N U) ↦ v.IsReal)
  ∏ v : InfinitePlace (q0FixedField p N U),
    if hv : v.IsReal then
      have hcM : (0 : ℚ) < Nat.card M := Nat.cast_pos.mpr Nat.card_pos
      have _ : Nonempty {m : M // q0RealConj p N U v hv • m = m} := ⟨⟨0, smul_zero _⟩⟩
      have hcF : (0 : ℚ) < Nat.card {m : M // q0RealConj p N U v hv • m = m} :=
        Nat.cast_pos.mpr Nat.card_pos
      ⟨Units.mk0 ((Nat.card M : ℚ) / Nat.card {m : M // q0RealConj p N U v hv • m = m})
          (div_ne_zero hcM.ne' hcF.ne'),
        div_pos hcM hcF⟩
    else
      have hcM : (0 : ℚ) < Nat.card M := Nat.cast_pos.mpr Nat.card_pos
      ⟨Units.mk0 (Nat.card M : ℚ) hcM.ne', hcM⟩

theorem q0ArchEulerFactor_val (p N : ℕ)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [DistribMulAction U.toSubgroup M] [Finite M] :
    let _ := Classical.decPred (fun v : InfinitePlace (q0FixedField p N U) ↦ v.IsReal)
    ((q0ArchEulerFactor p N U M : ℚˣ) : ℚ) =
      ∏ v : InfinitePlace (q0FixedField p N U),
        if hv : v.IsReal then
          (Nat.card M : ℚ) / (Nat.card {m : M // q0RealConj p N U v hv • m = m} : ℚ)
        else (Nat.card M : ℚ) := by
  classical
  let φ : Units.posSubgroup ℚ →* ℚ :=
    (Units.coeHom ℚ).comp (Units.posSubgroup ℚ).subtype
  change φ (q0ArchEulerFactor p N U M) = _
  unfold q0ArchEulerFactor
  rw [_root_.map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v.IsReal
  · simp [hv, φ]
  · simp [hv, φ]

/-- Archimedean Euler–Poincaré `𝔽_p`-dimension sum `∑_{v | ∞} (dim M - [v real] dim M^{c_v})`. -/
def archimedeanEulerSum (p N : ℕ) [NeZero p]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction U.toSubgroup M] : ℤ :=
  let _ := Classical.decPred (fun v : InfinitePlace (q0FixedField p N U) ↦ v.IsReal)
  ∑ v : InfinitePlace (q0FixedField p N U),
    if hv : v.IsReal then
      (finrank (ZMod p) M : ℤ) - finrank (ZMod p) (q0RealPlaceFixedSubspace p N U v hv M)
    else (finrank (ZMod p) M : ℤ)

/-- Unfolding formula for `archimedeanEulerSum` as a sum over all infinite places of
`q0FixedField p N U`. -/
theorem archimedeanEulerSum_eq (p N : ℕ) [NeZero p]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction U.toSubgroup M] :
    let _ := Classical.decPred (fun v : InfinitePlace (q0FixedField p N U) ↦ v.IsReal)
    archimedeanEulerSum p N U M =
      ∑ v : InfinitePlace (q0FixedField p N U),
        if hv : v.IsReal then
          (finrank (ZMod p) M : ℤ) - finrank (ZMod p) (q0RealPlaceFixedSubspace p N U v hv M)
        else (finrank (ZMod p) M : ℤ) := by
  rfl

theorem isAddPGroup_of_module_zmod (p : ℕ) [Fact p.Prime] {M : Type} [AddCommGroup M]
    [Module (ZMod p) M] : IsAddPGroup p M := fun m ↦
  ⟨1, by rw [pow_one]; exact ZModModule.char_nsmul_eq_zero p m⟩

theorem q0CohomEulerChar_eq_zpow_finrank (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M] :
    let _ : Module (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M)) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 0
    let _ : Module (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M)) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 1
    let _ : Module (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M)) :=
      moduleZModContinuousCohomology p (ZModModule.char_nsmul_eq_zero p) 2
    ((q0CohomEulerChar p N hN U M (isAddPGroup_of_module_zmod p) : ℚˣ) : ℚ) =
      (p : ℚ) ^
        ((finrank (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M)) : ℤ) -
          finrank (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M)) -
          finrank (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M))) := by
  intro _ _ _
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    finite_continuousCohomology_q0_le_two p N hN U M (isAddPGroup_of_module_zmod p) (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    finite_continuousCohomology_q0_le_two p N hN U M (isAddPGroup_of_module_zmod p) (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    finite_continuousCohomology_q0_le_two p N hN U M (isAddPGroup_of_module_zmod p) (by omega)
  have _ : Module.Finite (ZMod p) (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    Module.Finite.of_finite
  have _ : Module.Finite (ZMod p) (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    Module.Finite.of_finite
  have _ : Module.Finite (ZMod p) (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M)) :=
    Module.Finite.of_finite
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [q0CohomEulerChar_val,
    Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup M)),
    Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup M)),
    Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup M)),
    Nat.card_zmod]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, sub_sub, zpow_sub₀ hpq, zpow_add₀ hpq,
    zpow_natCast, zpow_natCast, zpow_natCast]

theorem q0ArchEulerFactor_eq_zpow_sum (p N : ℕ) [hp : Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction U.toSubgroup M] [Finite M] :
    ((q0ArchEulerFactor p N U M : ℚˣ) : ℚ) = (p : ℚ) ^ (archimedeanEulerSum p N U M) := by
  classical
  have _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hprod_zpow : ∀ (s : Finset (InfinitePlace (q0FixedField p N U)))
      (g : InfinitePlace (q0FixedField p N U) → ℤ),
      (p : ℚ) ^ (∑ v ∈ s, g v) = ∏ v ∈ s, (p : ℚ) ^ (g v) := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hpq, ih]
  rw [q0ArchEulerFactor_val, archimedeanEulerSum, hprod_zpow]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v.IsReal
  · simp only [hv, ↓reduceDIte]
    have _ : Module.Finite (ZMod p) (q0RealPlaceFixedSubspace p N U v hv M) :=
      Module.Finite.of_finite
    have hcard_fix : Nat.card {m : M // q0RealConj p N U v hv • m = m} =
        Nat.card (q0RealPlaceFixedSubspace p N U v hv M) :=
      Nat.card_congr
        { toFun := fun m ↦ ⟨m.1, (mem_q0RealPlaceFixedSubspace_iff p N U v hv M m.1).mpr m.2⟩
          invFun := fun m ↦ ⟨m.1, (mem_q0RealPlaceFixedSubspace_iff p N U v hv M m.1).mp m.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_fix, Module.natCard_eq_pow_finrank (K := ZMod p) (V := M),
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := q0RealPlaceFixedSubspace p N U v hv M),
      Nat.card_zmod]
    push_cast
    rw [zpow_sub₀ hpq, zpow_natCast, zpow_natCast]
  · simp only [hv, ↓reduceDIte]
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := M), Nat.card_zmod]
    push_cast
    rw [zpow_natCast]

/-- Exact ten-term cardinality identity along any short exact sequence `0 → A → B → C → 0` of
discrete `G`-modules, retaining the degree-3 kernel defect `|ker(H³(G, A) → H³(G, B))|`. -/
theorem natCard_continuousCohomology_identity_with_h3_ker
    {G A B C : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (S : DiscreteShortExact G A B C) :
    let incl3 : continuousCohomology 3 (ofDiscreteModule ℤ G A) →+
        continuousCohomology 3 (ofDiscreteModule ℤ G B) :=
      (TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3).hom.toAddMonoidHom
    Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G A)) *
        Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G C)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G B)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G A)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G C)) =
      Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G B)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G A)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G C)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G B)) *
        Nat.card incl3.ker := by
  let f0 : continuousCohomology 0 (ofDiscreteModule ℤ G A) →+
      continuousCohomology 0 (ofDiscreteModule ℤ G B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 0).hom.toAddMonoidHom
  let f1 : continuousCohomology 0 (ofDiscreteModule ℤ G B) →+
      continuousCohomology 0 (ofDiscreteModule ℤ G C) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 0).hom.toAddMonoidHom
  let f2 : continuousCohomology 0 (ofDiscreteModule ℤ G C) →+
      continuousCohomology 1 (ofDiscreteModule ℤ G A) := (S.delta 0).hom.toAddMonoidHom
  let f3 : continuousCohomology 1 (ofDiscreteModule ℤ G A) →+
      continuousCohomology 1 (ofDiscreteModule ℤ G B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 1).hom.toAddMonoidHom
  let f4 : continuousCohomology 1 (ofDiscreteModule ℤ G B) →+
      continuousCohomology 1 (ofDiscreteModule ℤ G C) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 1).hom.toAddMonoidHom
  let f5 : continuousCohomology 1 (ofDiscreteModule ℤ G C) →+
      continuousCohomology 2 (ofDiscreteModule ℤ G A) := (S.delta 1).hom.toAddMonoidHom
  let f6 : continuousCohomology 2 (ofDiscreteModule ℤ G A) →+
      continuousCohomology 2 (ofDiscreteModule ℤ G B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 2).hom.toAddMonoidHom
  let f7 : continuousCohomology 2 (ofDiscreteModule ℤ G B) →+
      continuousCohomology 2 (ofDiscreteModule ℤ G C) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2).hom.toAddMonoidHom
  let d2 : continuousCohomology 2 (ofDiscreteModule ℤ G C) →+
      continuousCohomology 3 (ofDiscreteModule ℤ G A) := (S.delta 2).hom.toAddMonoidHom
  let incl3 : continuousCohomology 3 (ofDiscreteModule ℤ G A) →+
      continuousCohomology 3 (ofDiscreteModule ℤ G B) :=
    (TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3).hom.toAddMonoidHom
  have h0 : Injective f0 :=
    coeffMap_zero_injective (G := G) { S.incl with map_smul' := S.incl_equivariant }
      S.incl_injective
  have h1 : f0.range = f1.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₂ 0 x).symm
  have h2 : f1.range = f2.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₃ 0 x).symm
  have h3 : f2.range = f3.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₁ 0 x).symm
  have h4 : f3.range = f4.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₂ 1 x).symm
  have h5 : f4.range = f5.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₃ 1 x).symm
  have h6 : f5.range = f6.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₁ 1 x).symm
  have h7 : f6.range = f7.rangeRestrict.ker := AddSubgroup.ext fun x ↦ by
    change x ∈ f6.range ↔ f7.rangeRestrict x = 0
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact (S.longExact_exact₂ 2 x).symm
  have h9 := AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact
    f0 f1 f2 f3 f4 f5 f6 f7.rangeRestrict h0 h1 h2 h3 h4 h5 h6 h7 f7.rangeRestrict_surjective
  have hf7_ker : f7.range = d2.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₃ 2 x).symm
  have hd2_rng : d2.range = incl3.ker := AddSubgroup.ext fun x ↦ (S.longExact_exact₁ 2 x).symm
  have hcard2C : Nat.card f7.range * Nat.card incl3.ker =
      Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G C)) := by
    rw [hf7_ker, ← hd2_rng]
    exact AddSubgroup.card_ker_mul_card_range d2
  have hmul := congrArg (· * Nat.card incl3.ker) h9
  dsimp only
  calc
    Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G A)) *
        Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G C)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G B)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G A)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G C))
      = Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G A)) *
          Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G C)) *
          Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G B)) *
          Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G A)) *
          (Nat.card f7.range * Nat.card incl3.ker) := by rw [hcard2C]
    _ = Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G A)) *
          Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G C)) *
          Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G B)) *
          Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G A)) *
          Nat.card f7.range * Nat.card incl3.ker := by ring
    _ = Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ G B)) *
          Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G A)) *
          Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ G C)) *
          Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ G B)) *
          Nat.card incl3.ker := hmul

theorem q0CohomEulerChar_mul_of_exact_of_subsingleton_h3 (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U.toSubgroup A] [ContinuousSMul U.toSubgroup A] [Finite A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction U.toSubgroup B] [ContinuousSMul U.toSubgroup B] [Finite B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction U.toSubgroup C] [ContinuousSMul U.toSubgroup C] [Finite C]
    (hA : IsAddPGroup p A) (hB : IsAddPGroup p B) (hC : IsAddPGroup p C)
    (S : DiscreteShortExact U.toSubgroup A B C)
    (hH3 : Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ U.toSubgroup A))) :
    q0CohomEulerChar p N hN U B hB =
      q0CohomEulerChar p N hN U A hA * q0CohomEulerChar p N hN U C hC := by
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup A)) :=
    finite_continuousCohomology_q0_le_two p N hN U A hA (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup A)) :=
    finite_continuousCohomology_q0_le_two p N hN U A hA (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup A)) :=
    finite_continuousCohomology_q0_le_two p N hN U A hA (by omega)
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup B)) :=
    finite_continuousCohomology_q0_le_two p N hN U B hB (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup B)) :=
    finite_continuousCohomology_q0_le_two p N hN U B hB (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup B)) :=
    finite_continuousCohomology_q0_le_two p N hN U B hB (by omega)
  have _ : Finite (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup C)) :=
    finite_continuousCohomology_q0_le_two p N hN U C hC (by omega)
  have _ : Finite (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup C)) :=
    finite_continuousCohomology_q0_le_two p N hN U C hC (by omega)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup C)) :=
    finite_continuousCohomology_q0_le_two p N hN U C hC (by omega)
  have hid := natCard_continuousCohomology_identity_with_h3_ker S
  dsimp only at hid
  have _ : Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ U.toSubgroup A)) := hH3
  have hker1 : Nat.card ((TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3).hom.toAddMonoidHom).ker =
      1 :=
    Nat.card_unique
  rw [hker1, mul_one] at hid
  apply Subtype.ext
  apply Units.ext
  change ((q0CohomEulerChar p N hN U B hB : ℚˣ) : ℚ) =
    ((q0CohomEulerChar p N hN U A hA : ℚˣ) : ℚ) * ((q0CohomEulerChar p N hN U C hC : ℚˣ) : ℚ)
  rw [q0CohomEulerChar_val, q0CohomEulerChar_val, q0CohomEulerChar_val]
  have hpos : ∀ {T : Type} [AddCommGroup T] [Finite T], (Nat.card T : ℚ) ≠ 0 :=
    fun {_ _ _} ↦ (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hidQ : (Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup A)) : ℚ) *
        Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup C)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup B)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup A)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup C)) =
      Nat.card (continuousCohomology 0 (ofDiscreteModule ℤ U.toSubgroup B)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup A)) *
        Nat.card (continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup C)) *
        Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U.toSubgroup B)) := by
    exact_mod_cast hid
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hpos hpos)
    (mul_ne_zero (mul_ne_zero hpos hpos) (mul_ne_zero hpos hpos))]
  linarith

theorem q0ArchEulerFactor_mul_of_exact_of_le_plus_or_odd (p N : ℕ) [hp : Fact p.Prime]
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hUp : U ≤ q0PlusOpenSubgroup p N ∨ p ≠ 2)
    {A B C : Type}
    [AddCommGroup A] [DistribMulAction U.toSubgroup A] [Finite A]
    [AddCommGroup B] [DistribMulAction U.toSubgroup B] [Finite B]
    [AddCommGroup C] [DistribMulAction U.toSubgroup C] [Finite C]
    (_hA : IsAddPGroup p A) (hB : IsAddPGroup p B) (hC : IsAddPGroup p C)
    (f : A →+[U.toSubgroup] B) (g : B →+[U.toSubgroup] C)
    (hf : Injective f) (hfg : Exact f g) (hg : Surjective g) :
    q0ArchEulerFactor p N U B = q0ArchEulerFactor p N U A * q0ArchEulerFactor p N U C := by
  classical
  apply Subtype.ext
  apply Units.ext
  change ((q0ArchEulerFactor p N U B : ℚˣ) : ℚ) =
    ((q0ArchEulerFactor p N U A : ℚˣ) : ℚ) * ((q0ArchEulerFactor p N U C : ℚˣ) : ℚ)
  rw [q0ArchEulerFactor_val, q0ArchEulerFactor_val, q0ArchEulerFactor_val,
    ← Finset.prod_mul_distrib]
  have hcardB : Nat.card B = Nat.card A * Nat.card C := by
    have hker : g.toAddMonoidHom.ker = f.toAddMonoidHom.range := AddSubgroup.ext fun b ↦ hfg b
    have hrng : Nat.card g.toAddMonoidHom.range = Nat.card C := by
      rw [AddMonoidHom.range_eq_top.mpr hg, AddSubgroup.card_top]
    have hkerA : Nat.card g.toAddMonoidHom.ker = Nat.card A := by
      rw [hker]
      exact (Nat.card_congr (Equiv.ofBijective f.toAddMonoidHom.rangeRestrict
        ⟨fun x y h ↦ hf (congrArg Subtype.val h), f.toAddMonoidHom.rangeRestrict_surjective⟩)).symm
    rw [← AddSubgroup.card_ker_mul_card_range g.toAddMonoidHom, hkerA, hrng]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v.IsReal
  · simp only [hv, ↓reduceDIte]
    rcases hUp with hle | hp2
    · exfalso
      exact (InfinitePlace.not_isReal_iff_isComplex.mpr
        ((isTotallyComplex_q0FixedField_of_le_plus p N hle).isComplex v)) hv
    · let c := q0RealConj p N U v hv
      have hc2 : c * c = 1 := q0RealConj_mul_self p N U v hv
      let fixSub (M : Type) [AddCommGroup M] [DistribMulAction U.toSubgroup M] : AddSubgroup M :=
        { carrier := {m | c • m = m}
          zero_mem' := smul_zero c
          add_mem' := fun {x y} hx hy ↦ by
            change c • (x + y) = x + y
            rw [smul_add, hx, hy]
          neg_mem' := fun {x} hx ↦ by
            change c • (-x) = -x
            rw [smul_neg, hx] }
      have hcard_fix : Nat.card {m : B // c • m = m} =
          Nat.card {m : A // c • m = m} * Nat.card {m : C // c • m = m} := by
        let fFix : fixSub A →+ fixSub B :=
          { toFun := fun a ↦ ⟨f a.1, by change c • f a.1 = f a.1; rw [← _root_.map_smul, a.2]⟩
            map_zero' := Subtype.ext (_root_.map_zero f)
            map_add' := fun x y ↦ Subtype.ext (_root_.map_add f x.1 y.1) }
        let gFix : fixSub B →+ fixSub C :=
          { toFun := fun b ↦ ⟨g b.1, by change c • g b.1 = g b.1; rw [← _root_.map_smul, b.2]⟩
            map_zero' := Subtype.ext (_root_.map_zero g)
            map_add' := fun x y ↦ Subtype.ext (_root_.map_add g x.1 y.1) }
        have hfFix_inj : Injective fFix := fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h))
        have hgFix_surj : Surjective gFix := fun ⟨y, hy⟩ ↦ by
          obtain ⟨b, hb⟩ := hg y
          obtain ⟨k, hk⟩ := hB b
          have hodd : Nat.Coprime 2 (p ^ k) :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd ↦
              hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hd).symm).pow_right k
          have hbez : (1 : ℤ) = 2 * Nat.gcdA 2 (p ^ k) + (p ^ k : ℕ) * Nat.gcdB 2 (p ^ k) := by
            have h := Nat.gcd_eq_gcd_ab 2 (p ^ k)
            rw [hodd.gcd_eq_one] at h
            exact_mod_cast h
          let u : ℤ := Nat.gcdA 2 (p ^ k)
          let b' : B := u • (b + c • b)
          have hb'_fix : c • b' = b' := by
            dsimp only [b']
            rw [smul_comm, smul_add, smul_smul, hc2, one_smul, add_comm]
          have hgb' : g b' = y := by
            have h2u : (2 : ℤ) • b' = b + c • b := by
              dsimp only [b']
              rw [smul_smul]
              have hpk : ((p ^ k : ℕ) : ℤ) • (b + c • b) = 0 := by
                rw [natCast_zsmul, smul_add, hk, smul_comm, hk, smul_zero, add_zero]
              have h1 : (1 : ℤ) • (b + c • b) =
                  ((2 : ℤ) * u) • (b + c • b) +
                    ((p ^ k : ℕ) : ℤ) • (Nat.gcdB 2 (p ^ k) • (b + c • b)) := by
                rw [smul_smul, ← add_smul]
                exact congrArg (· • (b + c • b)) hbez
              rw [one_zsmul, smul_comm, hpk, zsmul_zero, add_zero] at h1
              exact h1.symm
            have h2g : 2 • g b' = 2 • y := by
              have h2g' : (2 : ℤ) • g b' = (2 : ℤ) • y := by
                rw [← _root_.map_zsmul, h2u, _root_.map_add, _root_.map_smul, hb, hy, two_zsmul]
              exact_mod_cast h2g'
            have hdiff : 2 • (g b' - y) = 0 := by rw [smul_sub, h2g, sub_self]
            obtain ⟨m, hm⟩ := hC (g b' - y)
            have hcop : Nat.Coprime 2 (p ^ m) :=
              ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd ↦
                hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hd).symm).pow_right m
            have hz : (Nat.gcd 2 (p ^ m)) • (g b' - y) = 0 := by
              have hab : (Nat.gcd 2 (p ^ m) : ℤ) =
                  ((2 : ℕ) : ℤ) * Nat.gcdA 2 (p ^ m) + ((p ^ m : ℕ) : ℤ) * Nat.gcdB 2 (p ^ m) :=
                Nat.gcd_eq_gcd_ab 2 (p ^ m)
              have h1 : (Nat.gcd 2 (p ^ m) : ℤ) • (g b' - y) = 0 := by
                rw [hab, add_zsmul, mul_comm ((2 : ℕ) : ℤ), mul_comm ((p ^ m : ℕ) : ℤ),
                  mul_zsmul, mul_zsmul, natCast_zsmul, hdiff, zsmul_zero,
                  natCast_zsmul, hm, zsmul_zero, add_zero]
              rwa [natCast_zsmul] at h1
            rw [hcop.gcd_eq_one, one_nsmul] at hz
            exact sub_eq_zero.mp hz
          exact ⟨⟨b', hb'_fix⟩, Subtype.ext hgb'⟩
        have hker_eq : gFix.ker = fFix.range := AddSubgroup.ext fun b ↦ by
          rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, Subtype.ext_iff]
          change g b.1 = 0 ↔ ∃ a : fixSub A, fFix a = b
          rw [hfg b.1]
          refine ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, hf (by rw [_root_.map_smul, ha, b.2])⟩, Subtype.ext ha⟩,
            fun ⟨a, ha⟩ ↦ ⟨a.1, congrArg Subtype.val ha⟩⟩
        have hrng : Nat.card gFix.range = Nat.card (fixSub C) := by
          rw [AddMonoidHom.range_eq_top.mpr hgFix_surj, AddSubgroup.card_top]
        have hkerA : Nat.card gFix.ker = Nat.card (fixSub A) := by
          rw [hker_eq]
          exact (Nat.card_congr (Equiv.ofBijective fFix.rangeRestrict
            ⟨fun x y h ↦ hfFix_inj (congrArg Subtype.val h), fFix.rangeRestrict_surjective⟩)).symm
        change Nat.card (fixSub B) = Nat.card (fixSub A) * Nat.card (fixSub C)
        rw [← AddSubgroup.card_ker_mul_card_range gFix, hkerA, hrng]
      rw [hcardB, hcard_fix]
      push_cast
      ring
  · simp only [hv, ↓reduceDIte]
    rw [hcardB]
    push_cast
    rfl

end EulerInvariants

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
