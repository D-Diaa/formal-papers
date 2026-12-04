/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.IsoClass
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair

import Mathlib.Topology.Instances.Shrink
import TauCeti.Topology.Sequences.Small

/-!
# Intrinsic Invariants and Structural Predicates of Analytic Belyi Pairs

This module establishes the universe-polymorphic bridge between analytic ramification partitions
and monodromy cycle types for `TauCeti.AnalyticBelyiPair.{u}`, and defines the intrinsic numerical
invariants and structural predicates lifted from `PaperLib.ConnectedIsoClass`: cycle counts
(`cycleCounts`, `orbitCountZero`, `orbitCountOne`, `orbitCountInf`), Euler characteristic
(`eulerChar`), genus (`genus`), total ramification (`totalRamification`), monodromy order triple
(`orderTriple`), orbifold Euler characteristic (`orbifoldEulerChar`), triangle-group geometry type
(`geometryType`), and the structural predicates `IsRegular`, `IsUniformlyRamified`,
`IsShabatPolynomial`, `IsPlaneTree`, `IsPreclean`, and `IsClean`, together with their
fiber-cardinality and monodromy-triple evaluation lemmas.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.AnalyticBelyiPair.map_localMultiplicity_fiber_zero_univ`,
  `PaperLib.AnalyticBelyiPair.map_localMultiplicity_fiber_one_univ`,
  `PaperLib.AnalyticBelyiPair.map_localMultiplicity_fiber_inf_univ`,
  `PaperLib.AnalyticBelyiPair.monodromyTriple_transport_eq`: universe-polymorphic ramification
  partitions over `0, 1, ∞` and sheet-transport identification of `P.isoClass`.
* `PaperLib.AnalyticBelyiPair.cycleCounts`, `orbitCountZero`, `orbitCountOne`, `orbitCountInf`,
  `orbitCountZero_eq_natCard_fiber`, `orbitCountOne_eq_natCard_fiber`,
  `orbitCountInf_eq_natCard_fiber`: monodromy cycle counts and branch-fiber cardinalities.
* `PaperLib.AnalyticBelyiPair.eulerChar`, `genus`, `totalRamification`, `orderTriple`,
  `orbifoldEulerChar`, `geometryType`: intrinsic topological, ramification, and orbifold invariants
  on `TauCeti.AnalyticBelyiPair.{u}`.
* `PaperLib.AnalyticBelyiPair.IsRegular`, `IsUniformlyRamified`, `IsShabatPolynomial`,
  `IsPlaneTree`, `IsPreclean`, `IsClean`: intrinsic structural predicates and monodromy-triple
  characterizations on `TauCeti.AnalyticBelyiPair.{u}`.

## References

* G. V. Belyi, *On Galois extensions of a maximal cyclotomic field*, Mathematics of the
  USSR-Izvestiya 14 (1980), no. 2, 247–256, DOI 10.1070/im1980v014n02abeh001096.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants* (2011), Cambridge University Press, DOI 10.1017/cbo9781139048910.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004),
  Springer-Verlag, DOI 10.1007/978-3-540-38361-1.

## Tags

Belyi pair, dessin d'enfant, ramification, monodromy, Euler characteristic, genus
-/

public section

open Equiv Equiv.Perm OnePoint Set TopologicalSpace TauCeti

namespace PaperLib

/-! ### Intrinsic invariants and predicates of analytic Belyi pairs -/

namespace AnalyticBelyiPair

open RiemannSurface ThricePuncturedSphere

universe u

section UniverseSmallBridge

private theorem small_topBranchedCover {n : ℕ} (X : TopBranchedCover.{u} n) : Small.{0} X.Z := by
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense X.Z
  have : Countable s := hsc.to_subtype
  have : Small.{0} s := Countable.toSmall s
  have : Small.{0} (closure s) := Set.small_closure s
  rw [hsd.closure_eq] at this
  exact small_univ_iff.mp this

private noncomputable def shrinkTopBranchedCover {n : ℕ} (X : TopBranchedCover.{u} n)
    [Small.{0} X.Z] : TopBranchedCover.{0} n :=
  let e : X.Z ≃ₜ Shrink.{0} X.Z := Shrink.homeomorph X.Z
  { Z := Shrink.{0} X.Z
    instCompactSpace := e.compactSpace
    instConnectedSpace := e.surjective.connectedSpace e.continuous
    instT2Space := e.symm.isEmbedding.t2Space
    π := X.π.comp ⟨e.symm, e.symm.continuous⟩
    isCoveringMapOn := by
      simpa only [ContinuousMap.coe_comp, ContinuousMap.coe_mk] using
        X.isCoveringMapOn.comp_homeomorph e.symm
    natCard_preimage_singleton := fun y hy ↦
      (Nat.card_congr (e.symm.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl)).trans
        (X.natCard_preimage_singleton y hy)
    exists_isLocalPowerAt_of_mem_marked := fun z hz ↦ by
      obtain ⟨k, hk⟩ := X.exists_isLocalPowerAt_of_mem_marked (e.symm z) hz
      exact ⟨k, hk.comp_homeomorph e.symm⟩ }

private noncomputable def shrinkTopBranchedCoverHomeomorph {n : ℕ} (X : TopBranchedCover.{u} n)
    [Small.{0} X.Z] : X.Z ≃ₜ (shrinkTopBranchedCover X).Z := Shrink.homeomorph X.Z

private theorem shrinkTopBranchedCover_π_apply {n : ℕ} (X : TopBranchedCover.{u} n)
    [Small.{0} X.Z] (z : X.Z) :
    (shrinkTopBranchedCover X).π (shrinkTopBranchedCoverHomeomorph X z) = X.π z := by
  change X.π ((Shrink.homeomorph X.Z).symm (Shrink.homeomorph X.Z z)) = X.π z
  rw [Homeomorph.symm_apply_apply]

private theorem exists_topBranchedCover_zero {n : ℕ} (X : TopBranchedCover.{u} n) :
    ∃ (Y : TopBranchedCover.{0} n) (e : X.Z ≃ₜ Y.Z), ∀ z, Y.π (e z) = X.π z := by
  have : Small.{0} X.Z := small_topBranchedCover X
  exact ⟨shrinkTopBranchedCover X, shrinkTopBranchedCoverHomeomorph X,
    shrinkTopBranchedCover_π_apply X⟩

private theorem parts_ramificationPartition_eq_of_homeomorph {n : ℕ} {X : TopBranchedCover.{u} n}
    {Y : TopBranchedCover.{0} n} (e : X.Z ≃ₜ Y.Z) (hπ : ∀ z, Y.π (e z) = X.π z)
    (y : OnePoint ℂ) :
    (X.ramificationPartition y).parts = (Y.ramificationPartition y).parts := by
  have hld (z : X.Z) : Y.localDegree (e z) = X.localDegree z := by
    have h := (Y.isLocalPowerAt_localDegree (e z)).comp_homeomorph e
    have hcomp : (⇑Y.π ∘ ⇑e : X.Z → OnePoint ℂ) = ⇑X.π := funext hπ
    rw [hcomp] at h; exact (X.localDegree_eq_iff.2 h).symm
  have hfin : (Y.finite_preimage_singleton y).toFinset =
      (X.finite_preimage_singleton y).toFinset.map e.toEquiv.toEmbedding := by
    ext z
    simp only [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_map_equiv,
      Homeomorph.coe_symm_toEquiv]
    rw [← hπ (e.symm z), e.apply_symm_apply]
  rw [TopBranchedCover.parts_ramificationPartition, TopBranchedCover.parts_ramificationPartition,
    hfin, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ ↦ (hld z).symm

private theorem exists_topBranchedCover_zero_cycleData_eq (P : TauCeti.AnalyticBelyiPair.{u})
    {n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin n) :
    ∃ (Y : TopBranchedCover.{0} n) (νY : Y.restrict ⁻¹' {basePt} ≃ Fin n),
      (∀ y : OnePoint ℂ,
        (P.β.finite_fiber y).toFinset.val.map (localMultiplicity P.β) =
          (Y.ramificationPartition y).parts) ∧
        (Y.isCoveringMap_restrict.monodromyTriple νY).cycleData =
          (P.isCoveringMap_restrict.monodromyTriple ν).cycleData := by
  have hn : degree P.β = n := P.degree_β_eq_of_restrict_preimage_singleton_equiv ν
  set X := P.toTopBranchedCover hn
  obtain ⟨Y, e, hπ⟩ := exists_topBranchedCover_zero X
  let er : X.π ⁻¹' range toOnePoint ≃ₜ Y.π ⁻¹' range toOnePoint :=
    e.subtype fun z ↦ by rw [mem_preimage, mem_preimage, hπ]
  have her : Y.restrict ∘ er = X.restrict := funext fun z ↦
    isOpenEmbedding_toOnePoint.injective <| by
      rw [Function.comp_apply, toOnePoint_apply, toOnePoint_apply,
        Y.coe_restrict_apply, X.coe_restrict_apply]; exact hπ z.1
  obtain ⟨νX⟩ := X.nonempty_restrict_preimage_singleton_equiv basePt
  obtain ⟨νY⟩ := Y.nonempty_restrict_preimage_singleton_equiv basePt
  have hiso := (X.isCoveringMap_restrict.isoClass_monodromyTriple_eq_of_homeomorph νX
    Y.isCoveringMap_restrict νY er her).trans
    (P.isoClass_monodromyTriple_toTopBranchedCover hn ν νX)
  refine ⟨Y, νY, fun y ↦ ?_,
    TauCeti.PermutationTriple.cycleData_eq_of_equivalent
      (TauCeti.PermutationTriple.IsoClass.mk_eq_mk_iff.1 hiso)⟩
  rw [← P.parts_ramificationPartition_toTopBranchedCover hn,
    parts_ramificationPartition_eq_of_homeomorph e hπ]

/-- Universe-polymorphic ramification partition over `0`. -/
theorem map_localMultiplicity_fiber_zero_univ (P : TauCeti.AnalyticBelyiPair.{u}) {n : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin n) :
    (P.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) =
      fullCycleType (P.isCoveringMap_restrict.monodromyTriple ν).σ0 := by
  obtain ⟨Y, νY, hparts, hcd⟩ := exists_topBranchedCover_zero_cycleData_eq P ν
  rw [hparts, Y.parts_ramificationPartition_zero νY, fullCycleType_def, fullCycleType_def,
    ← TauCeti.PermutationTriple.cycleData_σ0, ← TauCeti.PermutationTriple.cycleData_σ0, hcd]

/-- Universe-polymorphic ramification partition over `1`. -/
theorem map_localMultiplicity_fiber_one_univ (P : TauCeti.AnalyticBelyiPair.{u}) {n : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin n) :
    (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) =
      fullCycleType (P.isCoveringMap_restrict.monodromyTriple ν).σ1 := by
  obtain ⟨Y, νY, hparts, hcd⟩ := exists_topBranchedCover_zero_cycleData_eq P ν
  rw [hparts, Y.parts_ramificationPartition_one νY, fullCycleType_def, fullCycleType_def,
    ← TauCeti.PermutationTriple.cycleData_σ1, ← TauCeti.PermutationTriple.cycleData_σ1, hcd]

/-- Universe-polymorphic ramification partition over `∞`. -/
theorem map_localMultiplicity_fiber_inf_univ (P : TauCeti.AnalyticBelyiPair.{u}) {n : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin n) :
    (P.β.finite_fiber (∞ : OnePoint ℂ)).toFinset.val.map (localMultiplicity P.β) =
      fullCycleType (P.isCoveringMap_restrict.monodromyTriple ν).σinf := by
  obtain ⟨Y, νY, hparts, hcd⟩ := exists_topBranchedCover_zero_cycleData_eq P ν
  rw [hparts, Y.parts_ramificationPartition_inf νY, fullCycleType_def, fullCycleType_def,
    ← TauCeti.PermutationTriple.cycleData_σinf, ← TauCeti.PermutationTriple.cycleData_σinf, hcd]

/-- For any fiber numbering `ν : P.restrict ⁻¹' {basePt} ≃ Fin m`, `degree P.β = m` and
`P.isoClass` is the relabeling class of the transported monodromy triple
`TauCeti.PermutationTriple.transport (finCongr hdeg.symm)
  (P.isCoveringMap_restrict.monodromyTriple ν)`. -/
theorem monodromyTriple_transport_eq (P : TauCeti.AnalyticBelyiPair.{u}) {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    ∃ hdeg : degree P.β = m, P.isoClass =
      .mk (TauCeti.PermutationTriple.transport (finCongr hdeg.symm)
        (P.isCoveringMap_restrict.monodromyTriple ν)) := by
  have hdeg : degree P.β = m := P.degree_β_eq_of_restrict_preimage_singleton_equiv ν
  refine ⟨hdeg, ?_⟩
  rw [P.isoClass_eq (ν.trans (finCongr hdeg.symm))]
  apply congrArg TauCeti.PermutationTriple.IsoClass.mk
  apply TauCeti.PermutationTriple.ext_of_two
  · rw [IsCoveringMap.monodromyTriple_σ0, TauCeti.PermutationTriple.transport_apply_σ0,
      IsCoveringMap.monodromyTriple_σ0]; ext x; simp [Equiv.permCongr_apply]
  · rw [IsCoveringMap.monodromyTriple_σ1, TauCeti.PermutationTriple.transport_apply_σ1,
      IsCoveringMap.monodromyTriple_σ1]; ext x; simp [Equiv.permCongr_apply]

end UniverseSmallBridge

section Definitions

variable (P : TauCeti.AnalyticBelyiPair.{u})

/-- Ordered triple `(c₀(P), c₁(P), c_∞(P))` of monodromy cycle counts of `P` over `0, 1, ∞`. -/
@[expose] noncomputable def cycleCounts : ℕ × ℕ × ℕ :=
  ConnectedIsoClass.cycleCounts P.connectedIsoClass

/-- Defining equation for `PaperLib.AnalyticBelyiPair.cycleCounts`. -/
theorem cycleCounts_def : cycleCounts P = ConnectedIsoClass.cycleCounts P.connectedIsoClass := rfl

/-- `cycleCounts P` agrees with `PermutationTriple.IsoClass.cycleCounts P.isoClass`. -/
theorem cycleCounts_eq_isoClass :
    cycleCounts P = PermutationTriple.IsoClass.cycleCounts P.isoClass := by
  rw [cycleCounts_def, ConnectedIsoClass.cycleCounts_def, P.forget_connectedIsoClass]

/-- `cycleCounts P` agrees with `(monodromyTriple ν).cycleCounts` for any fiber numbering `ν`. -/
theorem cycleCounts_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    cycleCounts P = (P.isCoveringMap_restrict.monodromyTriple ν).cycleCounts := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [cycleCounts_eq_isoClass, hiso, PermutationTriple.IsoClass.cycleCounts_mk,
    TauCeti.PermutationTriple.cycleCounts_transport]

/-- The cycle count `c₀(P)` of the monodromy of `P` around `0` (equivalently `|P.β ⁻¹' {0}|`). -/
@[expose] noncomputable def orbitCountZero : ℕ := (cycleCounts P).1

/-- Defining equation for `PaperLib.AnalyticBelyiPair.orbitCountZero`. -/
theorem orbitCountZero_def : orbitCountZero P = (cycleCounts P).1 := rfl

/-- First projection of `cycleCounts P` equals `orbitCountZero P`. -/
@[simp, grind =] theorem cycleCounts_fst : (cycleCounts P).1 = orbitCountZero P := rfl

/-- `orbitCountZero P` equals `orbitCount (monodromyTriple ν).σ0` for any fiber numbering `ν`. -/
theorem orbitCountZero_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    orbitCountZero P = orbitCount (P.isCoveringMap_restrict.monodromyTriple ν).σ0 := by
  rw [orbitCountZero_def, cycleCounts_eq P ν, TauCeti.PermutationTriple.cycleCounts_σ0]

/-- The cycle count `c₁(P)` of the monodromy of `P` around `1` (equivalently `|P.β ⁻¹' {1}|`). -/
@[expose] noncomputable def orbitCountOne : ℕ := (cycleCounts P).2.1

/-- Defining equation for `PaperLib.AnalyticBelyiPair.orbitCountOne`. -/
theorem orbitCountOne_def : orbitCountOne P = (cycleCounts P).2.1 := rfl

/-- Second-first projection of `cycleCounts P` equals `orbitCountOne P`. -/
@[simp, grind =] theorem cycleCounts_snd_fst : (cycleCounts P).2.1 = orbitCountOne P := rfl

/-- `orbitCountOne P` equals `orbitCount (monodromyTriple ν).σ1` for any fiber numbering `ν`. -/
theorem orbitCountOne_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    orbitCountOne P = orbitCount (P.isCoveringMap_restrict.monodromyTriple ν).σ1 := by
  rw [orbitCountOne_def, cycleCounts_eq P ν, TauCeti.PermutationTriple.cycleCounts_σ1]

/-- The cycle count `c_∞(P)` of the monodromy of `P` around `∞` (equivalently `|P.β ⁻¹' {∞}|`). -/
@[expose] noncomputable def orbitCountInf : ℕ := (cycleCounts P).2.2

/-- Defining equation for `PaperLib.AnalyticBelyiPair.orbitCountInf`. -/
theorem orbitCountInf_def : orbitCountInf P = (cycleCounts P).2.2 := rfl

/-- Second-second projection of `cycleCounts P` equals `orbitCountInf P`. -/
@[simp, grind =] theorem cycleCounts_snd_snd : (cycleCounts P).2.2 = orbitCountInf P := rfl

/-- `orbitCountInf P` equals `orbitCount (monodromyTriple ν).σinf` for any fiber numbering `ν`. -/
theorem orbitCountInf_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    orbitCountInf P = orbitCount (P.isCoveringMap_restrict.monodromyTriple ν).σinf := by
  rw [orbitCountInf_def, cycleCounts_eq P ν, TauCeti.PermutationTriple.cycleCounts_σinf]

/-- Decomposition of `cycleCounts P` into `(orbitCountZero P, orbitCountOne P, orbitCountInf P)`. -/
theorem cycleCounts_eq_orbitCounts :
    cycleCounts P = (orbitCountZero P, orbitCountOne P, orbitCountInf P) := rfl

private theorem natCard_fiber_eq_card_map_localMultiplicity (y : OnePoint ℂ) :
    Nat.card (P.β ⁻¹' {y}) =
      ((P.β.finite_fiber y).toFinset.val.map (localMultiplicity P.β)).card := by
  rw [Multiset.card_map, Finset.card_val, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (P.β.finite_fiber y)]

/-- The cycle count `orbitCountZero P` equals the cardinality of the fiber of `P.β` over `0`. -/
theorem orbitCountZero_eq_natCard_fiber :
    orbitCountZero P = Nat.card (P.β ⁻¹' {((0 : ℂ) : OnePoint ℂ)}) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [natCard_fiber_eq_card_map_localMultiplicity P, map_localMultiplicity_fiber_zero_univ P ν,
    fullCycleType_def, ← orbitCount_eq_card_parts_partition, orbitCountZero_eq P ν]

/-- The cycle count `orbitCountOne P` equals the cardinality of the fiber of `P.β` over `1`. -/
theorem orbitCountOne_eq_natCard_fiber :
    orbitCountOne P = Nat.card (P.β ⁻¹' {((1 : ℂ) : OnePoint ℂ)}) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [natCard_fiber_eq_card_map_localMultiplicity P, map_localMultiplicity_fiber_one_univ P ν,
    fullCycleType_def, ← orbitCount_eq_card_parts_partition, orbitCountOne_eq P ν]

/-- The cycle count `orbitCountInf P` equals the cardinality of the fiber of `P.β` over `∞`. -/
theorem orbitCountInf_eq_natCard_fiber :
    orbitCountInf P = Nat.card (P.β ⁻¹' {(∞ : OnePoint ℂ)}) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [natCard_fiber_eq_card_map_localMultiplicity P, map_localMultiplicity_fiber_inf_univ P ν,
    fullCycleType_def, ← orbitCount_eq_card_parts_partition, orbitCountInf_eq P ν]

/-- The branch-point count `orbitCountZero P` is at most `degree P.β`. -/
theorem orbitCountZero_le_degree : orbitCountZero P ≤ degree P.β := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  simpa only [orbitCountZero_eq P ν, Nat.card_fin] using
    (P.isCoveringMap_restrict.monodromyTriple ν).σ0.orbitCount_le_card

/-- The branch-point count `orbitCountOne P` is at most `degree P.β`. -/
theorem orbitCountOne_le_degree : orbitCountOne P ≤ degree P.β := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  simpa only [orbitCountOne_eq P ν, Nat.card_fin] using
    (P.isCoveringMap_restrict.monodromyTriple ν).σ1.orbitCount_le_card

/-- The branch-point count `orbitCountInf P` is at most `degree P.β`. -/
theorem orbitCountInf_le_degree : orbitCountInf P ≤ degree P.β := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  simpa only [orbitCountInf_eq P ν, Nat.card_fin] using
    (P.isCoveringMap_restrict.monodromyTriple ν).σinf.orbitCount_le_card

/-- The topological Euler characteristic `χ(P) = c₀(P) + c₁(P) + c_∞(P) - deg(P.β) ∈ ℤ` of `P`. -/
@[expose] noncomputable def eulerChar : ℤ := ConnectedIsoClass.eulerChar P.connectedIsoClass

/-- Defining equation for `PaperLib.AnalyticBelyiPair.eulerChar`. -/
theorem eulerChar_def : eulerChar P = ConnectedIsoClass.eulerChar P.connectedIsoClass := rfl

/-- `eulerChar P` agrees with `PermutationTriple.IsoClass.eulerChar P.isoClass`. -/
theorem eulerChar_eq_isoClass : eulerChar P = PermutationTriple.IsoClass.eulerChar P.isoClass := by
  rw [eulerChar_def, ConnectedIsoClass.eulerChar_def, P.forget_connectedIsoClass]

/-- `eulerChar P` agrees with `(monodromyTriple ν).eulerChar` for any fiber numbering `ν`. -/
theorem eulerChar_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    eulerChar P = (P.isCoveringMap_restrict.monodromyTriple ν).eulerChar := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [eulerChar_eq_isoClass, hiso, PermutationTriple.IsoClass.eulerChar_mk,
    TauCeti.PermutationTriple.eulerChar_transport]

/-- `eulerChar P` equals `c₀(P) + c₁(P) + c_∞(P) - deg(P.β)` in `ℤ`. -/
theorem eulerChar_eq_orbitCounts :
    eulerChar P = (orbitCountZero P : ℤ) + orbitCountOne P + orbitCountInf P - degree P.β := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [eulerChar_eq P ν, orbitCountZero_eq P ν, orbitCountOne_eq P ν, orbitCountInf_eq P ν,
    TauCeti.PermutationTriple.eulerChar_def]

/-- The genus `g(P) = (2 - χ(P)) / 2 ∈ ℕ` of the Riemann surface `P.X` of `P`. -/
@[expose] noncomputable def genus : ℕ := ConnectedIsoClass.genus P.connectedIsoClass

/-- Defining equation for `PaperLib.AnalyticBelyiPair.genus`. -/
theorem genus_def : genus P = ConnectedIsoClass.genus P.connectedIsoClass := rfl

/-- `genus P` agrees with `PermutationTriple.IsoClass.genus P.isoClass`. -/
theorem genus_eq_isoClass : genus P = PermutationTriple.IsoClass.genus P.isoClass := by
  rw [genus_def, ConnectedIsoClass.genus_def, P.forget_connectedIsoClass]

/-- `genus P` agrees with `(monodromyTriple ν).genus` for any fiber numbering `ν`. -/
theorem genus_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    genus P = (P.isCoveringMap_restrict.monodromyTriple ν).genus := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [genus_eq_isoClass, hiso, PermutationTriple.IsoClass.genus_mk,
    TauCeti.PermutationTriple.genus_transport]

/-- The total ramification `R(P) = (n - c₀(P)) + (n - c₁(P)) + (n - c_∞(P))` of `P`. -/
@[expose] noncomputable def totalRamification : ℕ :=
  ConnectedIsoClass.totalRamification P.connectedIsoClass

/-- Defining equation for `PaperLib.AnalyticBelyiPair.totalRamification`. -/
theorem totalRamification_def :
    totalRamification P = ConnectedIsoClass.totalRamification P.connectedIsoClass := rfl

/-- `totalRamification P` agrees with `PermutationTriple.IsoClass.totalRamification P.isoClass`. -/
theorem totalRamification_eq_isoClass :
    totalRamification P = PermutationTriple.IsoClass.totalRamification P.isoClass := by
  rw [totalRamification_def, ConnectedIsoClass.totalRamification_def, P.forget_connectedIsoClass]

/-- `totalRamification P` agrees with `(monodromyTriple ν).totalRamification` for any `ν`. -/
theorem totalRamification_eq_monodromyTriple {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    totalRamification P = (P.isCoveringMap_restrict.monodromyTriple ν).totalRamification := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [totalRamification_eq_isoClass, hiso, PermutationTriple.IsoClass.totalRamification_mk,
    TauCeti.PermutationTriple.totalRamification_transport]

/-- `totalRamification P` equals `(deg - c₀) + (deg - c₁) + (deg - c_∞)`. -/
theorem totalRamification_eq_sub_orbitCounts :
    totalRamification P = (degree P.β - orbitCountZero P) + (degree P.β - orbitCountOne P) +
      (degree P.β - orbitCountInf P) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [totalRamification_eq_monodromyTriple P ν, orbitCountZero_eq P ν, orbitCountOne_eq P ν,
    orbitCountInf_eq P ν, TauCeti.PermutationTriple.totalRamification_def,
    Equiv.Perm.reflectionLength_def, Equiv.Perm.reflectionLength_def,
    Equiv.Perm.reflectionLength_def]

/-- The ordered triple `(ord(σ₀), ord(σ₁), ord(σ_∞))` of monodromy orders of `P` over `0, 1, ∞`. -/
@[expose] noncomputable def orderTriple : ℕ × ℕ × ℕ :=
  ConnectedIsoClass.orderTriple P.connectedIsoClass

/-- Defining equation for `PaperLib.AnalyticBelyiPair.orderTriple`. -/
theorem orderTriple_def : orderTriple P = ConnectedIsoClass.orderTriple P.connectedIsoClass := rfl

/-- `orderTriple P` agrees with `PermutationTriple.IsoClass.orderTriple P.isoClass`. -/
theorem orderTriple_eq_isoClass :
    orderTriple P = PermutationTriple.IsoClass.orderTriple P.isoClass := by
  rw [orderTriple_def, ConnectedIsoClass.orderTriple_def, P.forget_connectedIsoClass]

/-- `orderTriple P` agrees with `(monodromyTriple ν).orderTriple` for any fiber numbering `ν`. -/
theorem orderTriple_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    orderTriple P = (P.isCoveringMap_restrict.monodromyTriple ν).orderTriple := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [orderTriple_eq_isoClass, hiso, PermutationTriple.IsoClass.orderTriple_mk,
    TauCeti.PermutationTriple.orderTriple_transport]

/-- The rational orbifold Euler characteristic `1/a + 1/b + 1/c - 1 ∈ ℚ` of `orderTriple P`. -/
@[expose] noncomputable def orbifoldEulerChar : ℚ :=
  ConnectedIsoClass.orbifoldEulerChar P.connectedIsoClass

/-- Defining equation for `PaperLib.AnalyticBelyiPair.orbifoldEulerChar`. -/
theorem orbifoldEulerChar_def :
    orbifoldEulerChar P = ConnectedIsoClass.orbifoldEulerChar P.connectedIsoClass := rfl

/-- `orbifoldEulerChar P` agrees with `PermutationTriple.IsoClass.orbifoldEulerChar P.isoClass`. -/
theorem orbifoldEulerChar_eq_isoClass :
    orbifoldEulerChar P = PermutationTriple.IsoClass.orbifoldEulerChar P.isoClass := by
  rw [orbifoldEulerChar_def, ConnectedIsoClass.orbifoldEulerChar_def, P.forget_connectedIsoClass]

/-- `orbifoldEulerChar P` agrees with `PermutationTriple.orbifoldEulerChar (monodromyTriple ν)`. -/
theorem orbifoldEulerChar_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    orbifoldEulerChar P =
      PermutationTriple.orbifoldEulerChar (P.isCoveringMap_restrict.monodromyTriple ν) := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [orbifoldEulerChar_eq_isoClass, hiso, PermutationTriple.IsoClass.orbifoldEulerChar_mk,
    PermutationTriple.orbifoldEulerChar_transport]

/-- `orbifoldEulerChar P` evaluated directly on the components of `orderTriple P`. -/
theorem orbifoldEulerChar_eq_orderTriple :
    orbifoldEulerChar P =
      TauCeti.orbifoldEulerChar (orderTriple P).1 (orderTriple P).2.1 (orderTriple P).2.2 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [orbifoldEulerChar_eq P ν, orderTriple_eq P ν, PermutationTriple.orbifoldEulerChar_def]

/-- The spherical, Euclidean, or hyperbolic triangle-group geometry type of `P`. -/
@[expose] noncomputable def geometryType : GeometryType :=
  ConnectedIsoClass.geometryType P.connectedIsoClass

/-- Defining equation for `PaperLib.AnalyticBelyiPair.geometryType`. -/
theorem geometryType_def :
    geometryType P = ConnectedIsoClass.geometryType P.connectedIsoClass := rfl

/-- `geometryType P` agrees with `PermutationTriple.IsoClass.geometryType P.isoClass`. -/
theorem geometryType_eq_isoClass :
    geometryType P = PermutationTriple.IsoClass.geometryType P.isoClass := by
  rw [geometryType_def, ConnectedIsoClass.geometryType_def, P.forget_connectedIsoClass]

/-- `geometryType P` agrees with `(monodromyTriple ν).geometryType` for any fiber numbering `ν`. -/
theorem geometryType_eq {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    geometryType P = (P.isCoveringMap_restrict.monodromyTriple ν).geometryType := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [geometryType_eq_isoClass, hiso, PermutationTriple.IsoClass.geometryType_mk,
    TauCeti.PermutationTriple.geometryType_transport]

/-- An analytic Belyi pair `P` is *regular* (or *Galois*) if its monodromy class is regular. -/
def IsRegular : Prop := ConnectedIsoClass.IsRegular P.connectedIsoClass

/-- Characterization of `IsRegular P` via `P.connectedIsoClass`. -/
@[simp, grind =] theorem isRegular_iff :
    IsRegular P ↔ ConnectedIsoClass.IsRegular P.connectedIsoClass := Iff.rfl

/-- `IsRegular P` is equivalent to `PermutationTriple.IsoClass.IsRegular P.isoClass`. -/
theorem isRegular_iff_isoClass : IsRegular P ↔ PermutationTriple.IsoClass.IsRegular P.isoClass := by
  rw [isRegular_iff, ConnectedIsoClass.isRegular_iff, P.forget_connectedIsoClass]

/-- `IsRegular P` is equivalent to `(monodromyTriple ν).IsRegular` for any fiber numbering `ν`. -/
theorem isRegular_iff_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    IsRegular P ↔ (P.isCoveringMap_restrict.monodromyTriple ν).IsRegular := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [isRegular_iff_isoClass, hiso, PermutationTriple.IsoClass.isRegular_mk,
    PermutationTriple.isRegular_transport_iff]

/-- An analytic Belyi pair `P` is *uniformly ramified* if each branch fiber has uniform orders. -/
def IsUniformlyRamified : Prop := ConnectedIsoClass.IsUniformlyRamified P.connectedIsoClass

/-- Characterization of `IsUniformlyRamified P` via `P.connectedIsoClass`. -/
@[simp, grind =] theorem isUniformlyRamified_iff :
    IsUniformlyRamified P ↔ ConnectedIsoClass.IsUniformlyRamified P.connectedIsoClass := Iff.rfl

/-- `IsUniformlyRamified P` is equivalent to
`PermutationTriple.IsoClass.IsUniformlyRamified P.isoClass`. -/
theorem isUniformlyRamified_iff_isoClass :
    IsUniformlyRamified P ↔ PermutationTriple.IsoClass.IsUniformlyRamified P.isoClass := by
  rw [isUniformlyRamified_iff, ConnectedIsoClass.isUniformlyRamified_iff,
    P.forget_connectedIsoClass]

/-- `IsUniformlyRamified P` is equivalent to `(monodromyTriple ν).IsUniformlyRamified`. -/
theorem isUniformlyRamified_iff_monodromyTriple {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    IsUniformlyRamified P ↔ (P.isCoveringMap_restrict.monodromyTriple ν).IsUniformlyRamified := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [isUniformlyRamified_iff_isoClass, hiso, PermutationTriple.IsoClass.isUniformlyRamified_mk,
    TauCeti.PermutationTriple.isUniformlyRamified_transport_iff]

/-- An analytic Belyi pair `P` is a *Shabat polynomial pair* if `orbitCountInf P = 1`. -/
def IsShabatPolynomial : Prop := ConnectedIsoClass.IsPolynomialTriple P.connectedIsoClass

/-- Characterization of `IsShabatPolynomial P` via `P.connectedIsoClass`. -/
@[simp, grind =] theorem isShabatPolynomial_iff :
    IsShabatPolynomial P ↔ ConnectedIsoClass.IsPolynomialTriple P.connectedIsoClass := Iff.rfl

/-- `IsShabatPolynomial P` is equivalent to
`PermutationTriple.IsoClass.IsPolynomialTriple P.isoClass`. -/
theorem isShabatPolynomial_iff_isoClass :
    IsShabatPolynomial P ↔ PermutationTriple.IsoClass.IsPolynomialTriple P.isoClass := by
  rw [isShabatPolynomial_iff, ConnectedIsoClass.isPolynomialTriple_iff, P.forget_connectedIsoClass]

/-- `IsShabatPolynomial P` is equivalent to `(monodromyTriple ν).IsPolynomialTriple`. -/
theorem isShabatPolynomial_iff_monodromyTriple {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    IsShabatPolynomial P ↔ (P.isCoveringMap_restrict.monodromyTriple ν).IsPolynomialTriple := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [isShabatPolynomial_iff_isoClass, hiso, PermutationTriple.IsoClass.isPolynomialTriple_mk,
    TauCeti.PermutationTriple.isPolynomialTriple_transport_iff]

/-- `P` is a Shabat polynomial Belyi pair if and only if `orbitCountInf P = 1`. -/
theorem isShabatPolynomial_iff_orbitCountInf :
    IsShabatPolynomial P ↔ orbitCountInf P = 1 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [isShabatPolynomial_iff_monodromyTriple P ν, TauCeti.PermutationTriple.isPolynomialTriple_iff,
    and_iff_right (degree_pos P.β).ne', orbitCountInf_eq P ν]

/-- An analytic Belyi pair `P` is a *plane tree pair* if `orbitCountInf P = 1` and `genus P = 0`. -/
def IsPlaneTree : Prop := ConnectedIsoClass.IsPlaneTree P.connectedIsoClass

/-- Characterization of `IsPlaneTree P` via `P.connectedIsoClass`. -/
@[simp, grind =] theorem isPlaneTree_iff :
    IsPlaneTree P ↔ ConnectedIsoClass.IsPlaneTree P.connectedIsoClass := Iff.rfl

/-- `IsPlaneTree P` is equivalent to `PermutationTriple.IsoClass.IsPlaneTree P.isoClass`. -/
theorem isPlaneTree_iff_isoClass :
    IsPlaneTree P ↔ PermutationTriple.IsoClass.IsPlaneTree P.isoClass := by
  rw [isPlaneTree_iff, ConnectedIsoClass.isPlaneTree_iff, P.forget_connectedIsoClass]

/-- `IsPlaneTree P` is equivalent to `(monodromyTriple ν).IsPlaneTree` for any `ν`. -/
theorem isPlaneTree_iff_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    IsPlaneTree P ↔ (P.isCoveringMap_restrict.monodromyTriple ν).IsPlaneTree := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [isPlaneTree_iff_isoClass, hiso, PermutationTriple.IsoClass.isPlaneTree_mk,
    TauCeti.PermutationTriple.isPlaneTree_transport_iff]

/-- `P` is a plane tree Belyi pair if and only if `IsShabatPolynomial P` and `genus P = 0`. -/
theorem isPlaneTree_iff_isShabatPolynomial_and_genus :
    IsPlaneTree P ↔ IsShabatPolynomial P ∧ genus P = 0 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [isPlaneTree_iff_monodromyTriple P ν, isShabatPolynomial_iff_monodromyTriple P ν,
    genus_eq P ν, TauCeti.PermutationTriple.isPlaneTree_iff_isPolynomialTriple_and_genus]

/-- Every plane tree Belyi pair is a Shabat polynomial Belyi pair. -/
theorem IsPlaneTree.isShabatPolynomial {P : TauCeti.AnalyticBelyiPair.{u}} (h : IsPlaneTree P) :
    IsShabatPolynomial P := ((isPlaneTree_iff_isShabatPolynomial_and_genus P).mp h).1

/-- Every plane tree Belyi pair has genus `0`. -/
theorem IsPlaneTree.genus_eq_zero {P : TauCeti.AnalyticBelyiPair.{u}} (h : IsPlaneTree P) :
    genus P = 0 :=
  ((isPlaneTree_iff_isShabatPolynomial_and_genus P).mp h).2

/-- An analytic Belyi pair `P` is *pre-clean* if `σ₁² = 1` in its monodromy triple. -/
def IsPreclean : Prop := ConnectedIsoClass.IsPreclean P.connectedIsoClass

/-- Characterization of `IsPreclean P` via `P.connectedIsoClass`. -/
@[simp, grind =] theorem isPreclean_iff :
    IsPreclean P ↔ ConnectedIsoClass.IsPreclean P.connectedIsoClass := Iff.rfl

/-- `IsPreclean P` is equivalent to `PermutationTriple.IsoClass.IsPreclean P.isoClass`. -/
theorem isPreclean_iff_isoClass :
    IsPreclean P ↔ PermutationTriple.IsoClass.IsPreclean P.isoClass := by
  rw [isPreclean_iff, ConnectedIsoClass.isPreclean_iff, P.forget_connectedIsoClass]

/-- `IsPreclean P` is equivalent to `(monodromyTriple ν).IsPreclean` for any `ν`. -/
theorem isPreclean_iff_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    IsPreclean P ↔ (P.isCoveringMap_restrict.monodromyTriple ν).IsPreclean := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [isPreclean_iff_isoClass, hiso, PermutationTriple.IsoClass.isPreclean_mk,
    TauCeti.PermutationTriple.isPreclean_transport_iff]

/-- An analytic Belyi pair `P` is *clean* if `σ₁` is a fixed-point-free involution. -/
def IsClean : Prop := ConnectedIsoClass.IsClean P.connectedIsoClass

/-- Characterization of `IsClean P` via `P.connectedIsoClass`. -/
@[simp, grind =] theorem isClean_iff :
    IsClean P ↔ ConnectedIsoClass.IsClean P.connectedIsoClass := Iff.rfl

/-- `IsClean P` is equivalent to `PermutationTriple.IsoClass.IsClean P.isoClass`. -/
theorem isClean_iff_isoClass : IsClean P ↔ PermutationTriple.IsoClass.IsClean P.isoClass := by
  rw [isClean_iff, ConnectedIsoClass.isClean_iff, P.forget_connectedIsoClass]

/-- `IsClean P` is equivalent to `(monodromyTriple ν).IsClean` for any fiber numbering `ν`. -/
theorem isClean_iff_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    IsClean P ↔ (P.isCoveringMap_restrict.monodromyTriple ν).IsClean := by
  obtain ⟨_, hiso⟩ := monodromyTriple_transport_eq P ν
  rw [isClean_iff_isoClass, hiso, PermutationTriple.IsoClass.isClean_mk,
    TauCeti.PermutationTriple.isClean_transport_iff]

/-- Every clean analytic Belyi pair is pre-clean. -/
theorem IsClean.isPreclean {P : TauCeti.AnalyticBelyiPair.{u}} (h : IsClean P) : IsPreclean P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  exact (isPreclean_iff_monodromyTriple P ν).mpr
    ((isClean_iff_monodromyTriple P ν).mp h).isPreclean

/-- Cycle counts of any monodromy triple of `P` equal `cycleCounts P`. -/
@[simp] theorem cycleCounts_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).cycleCounts = cycleCounts P :=
  (cycleCounts_eq P ν).symm

/-- Orbit count of the monodromy permutation of `P` around `0` equals `orbitCountZero P`. -/
@[simp] theorem orbitCount_monodromyPerm_periph0 :
    orbitCount (P.isCoveringMap_restrict.monodromyPerm basePt periph0) = orbitCountZero P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  have h := orbitCountZero_eq P ν
  rwa [IsCoveringMap.monodromyTriple_σ0, Equiv.orbitCount_permCongr, eq_comm] at h

/-- Orbit count of the monodromy permutation of `P` around `1` equals `orbitCountOne P`. -/
@[simp] theorem orbitCount_monodromyPerm_periph1 :
    orbitCount (P.isCoveringMap_restrict.monodromyPerm basePt periph1) = orbitCountOne P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  have h := orbitCountOne_eq P ν
  rwa [IsCoveringMap.monodromyTriple_σ1, Equiv.orbitCount_permCongr, eq_comm] at h

/-- Orbit count of the monodromy permutation of `P` around `∞` equals `orbitCountInf P`. -/
@[simp] theorem orbitCount_monodromyPerm_periphInf :
    orbitCount (P.isCoveringMap_restrict.monodromyPerm basePt periphInf) = orbitCountInf P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  have h := orbitCountInf_eq P ν
  rwa [IsCoveringMap.monodromyTriple_σinf, Equiv.orbitCount_permCongr, eq_comm] at h

/-- Euler characteristic of any monodromy triple of `P` equals `eulerChar P`. -/
@[simp] theorem eulerChar_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).eulerChar = eulerChar P :=
  (eulerChar_eq P ν).symm

/-- Genus of any monodromy triple of `P` equals `genus P`. -/
@[simp] theorem genus_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).genus = genus P :=
  (genus_eq P ν).symm

/-- Total ramification of any monodromy triple of `P` equals `totalRamification P`. -/
@[simp] theorem totalRamification_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).totalRamification = totalRamification P :=
  (totalRamification_eq_monodromyTriple P ν).symm

/-- Order triple of any monodromy triple of `P` equals `orderTriple P`. -/
@[simp] theorem orderTriple_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).orderTriple = orderTriple P :=
  (orderTriple_eq P ν).symm

/-- Orbifold Euler characteristic of any monodromy triple of `P` equals `orbifoldEulerChar P`. -/
@[simp] theorem orbifoldEulerChar_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    PermutationTriple.orbifoldEulerChar (P.isCoveringMap_restrict.monodromyTriple ν) =
      orbifoldEulerChar P :=
  (orbifoldEulerChar_eq P ν).symm

/-- Geometry type of any monodromy triple of `P` equals `geometryType P`. -/
@[simp] theorem geometryType_monodromyTriple {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).geometryType = geometryType P :=
  (geometryType_eq P ν).symm

/-- `(monodromyTriple ν).IsRegular` is equivalent to
`ConnectedIsoClass.IsRegular P.connectedIsoClass`. -/
@[simp] theorem isRegular_monodromyTriple_iff {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).IsRegular ↔
      ConnectedIsoClass.IsRegular P.connectedIsoClass :=
  (isRegular_iff_monodromyTriple P ν).symm.trans (isRegular_iff P)

/-- `(monodromyTriple ν).IsUniformlyRamified` matches
`ConnectedIsoClass.IsUniformlyRamified P.connectedIsoClass`. -/
theorem isUniformlyRamified_monodromyTriple_iff {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).IsUniformlyRamified ↔
      ConnectedIsoClass.IsUniformlyRamified P.connectedIsoClass :=
  (isUniformlyRamified_iff_monodromyTriple P ν).symm.trans (isUniformlyRamified_iff P)

/-- `(monodromyTriple ν).IsPolynomialTriple` matches
`ConnectedIsoClass.IsPolynomialTriple P.connectedIsoClass`. -/
@[simp] theorem isPolynomialTriple_monodromyTriple_iff {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).IsPolynomialTriple ↔
      ConnectedIsoClass.IsPolynomialTriple P.connectedIsoClass :=
  (isShabatPolynomial_iff_monodromyTriple P ν).symm.trans (isShabatPolynomial_iff P)

/-- `(monodromyTriple ν).IsPlaneTree` is equivalent to
`ConnectedIsoClass.IsPlaneTree P.connectedIsoClass`. -/
@[simp] theorem isPlaneTree_monodromyTriple_iff {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).IsPlaneTree ↔
      ConnectedIsoClass.IsPlaneTree P.connectedIsoClass :=
  (isPlaneTree_iff_monodromyTriple P ν).symm.trans (isPlaneTree_iff P)

/-- `(monodromyTriple ν).IsPreclean` is equivalent to
`ConnectedIsoClass.IsPreclean P.connectedIsoClass`. -/
@[simp] theorem isPreclean_monodromyTriple_iff {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).IsPreclean ↔
      ConnectedIsoClass.IsPreclean P.connectedIsoClass :=
  (isPreclean_iff_monodromyTriple P ν).symm.trans (isPreclean_iff P)

/-- `(monodromyTriple ν).IsClean` is equivalent to
`ConnectedIsoClass.IsClean P.connectedIsoClass`. -/
@[simp] theorem isClean_monodromyTriple_iff {m : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    (P.isCoveringMap_restrict.monodromyTriple ν).IsClean ↔
      ConnectedIsoClass.IsClean P.connectedIsoClass :=
  (isClean_iff_monodromyTriple P ν).symm.trans (isClean_iff P)

end Definitions

end AnalyticBelyiPair

end PaperLib
