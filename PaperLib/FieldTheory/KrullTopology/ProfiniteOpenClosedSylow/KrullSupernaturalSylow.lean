/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Limit

import PaperLib.FieldTheory.KrullTopology.InfiniteGalois.KrullSubgroupCorrespondence
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.ZMod
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Index.Functoriality
import TauCeti.Topology.Algebra.Group.Profinite.Index.Tower
import TauCeti.Topology.Algebra.Group.Profinite.Lagrange
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Order
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Containment
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Order

/-!
# Krull Galois Supernatural Index, Profinite Lagrange Theory, and Profinite Sylow Subgroups

This module develops the supernatural degree theory of infinite Galois extensions and the Sylow
theory of profinite and Krull Galois groups under standard Lean axioms:

1. **Open/closed subgroups and supernatural extension degree**: for a Galois extension `L/K`,
   `krullGalois_openSubgroup_iff_finiteSubext` proves the four-way equivalence between openness,
   being the fixing subgroup of a finite subextension, closedness with finite index, and
   closedness with natural supernatural index. It defines `galoisSupernaturalDegree`,
   `subextSupernaturalDegree`, and `intermediateSupernaturalDegree` together with finite
   evaluations and inverse-limit suprema over finite Galois subextensions.
2. **Supernatural index multiplicativity and Lagrange's theorem**:
   `profiniteSupernaturalOrder_lagrangeMultiplic` establishes tower multiplicativity, Lagrange's
   order-index formula, and primewise exponent additivity for profinite groups, together with
   functoriality and Galois tower/quotient compatibility.
3. **Pro-`p` Sylow subgroups via inverse limits**:
   `profiniteSylow_existenceConjugacy_inverseLim` establishes existence via `TauCeti.SylowFamily`,
   exact `p`-primary order and prime-to-`p` index formulas, conjugacy, containment of closed
   pro-`p` subgroups, and normality iff uniqueness.
4. **Fixed fields of pro-`p` Sylow subgroups as maximal prime-to-`p` subextensions**:
   `IsPrimeToPSubext`, `IsProPSubext`, and `IsMaximalPrimeToPSubext` characterize fixed fields of
   Sylow pro-`p` subgroups of `Gal(L/K)` as maximal prime-to-`p` subextensions
   (`isProPSylow_fixingSubgroup_iff_maximal_primeToPSubext`).
5. **Non-vacuity and concrete witnesses**: witnesses on `Gal(ℂ/ℝ)`, `GaloisField 2 6 / ZMod 2`,
   `Multiplicative ℤ_[p]`, and `Multiplicative (ZMod 6)`.
-/

public section

namespace FieldTheory.SchmidWittKrullPfister

open scoped Pointwise Topology

/-! ### 1. Open/Closed Subgroups and Supernatural Degree of Infinite Galois Extensions -/

section OpenClosedAndSupernaturalDegree

/-- A closed subgroup `H ≤ Gal(L/K)` has finite index if and only if its supernatural index is a
natural number. -/
theorem krullGalois_finiteIndex_iff_isNatural_of_isClosed
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {H : Subgroup Gal(L/K)} (hH : IsClosed (H : Set Gal(L/K))) :
    H.FiniteIndex ↔ TauCeti.Supernatural.IsNatural H.profiniteIndex := by
  constructor
  · intro hfin
    exact ((Subgroup.isOpen_iff_isClosed_and_isNatural_profiniteIndex H).mp
      ((FieldTheory.KummerKrullRadical.krullOpenSubgroup_iff_isClosed_and_finiteIndex H).mpr
        ⟨hH, hfin⟩)).2
  · intro hnat
    exact ((FieldTheory.KummerKrullRadical.krullOpenSubgroup_iff_isClosed_and_finiteIndex H).mp
      ((Subgroup.isOpen_iff_isClosed_and_isNatural_profiniteIndex H).mpr ⟨hH, hnat⟩)).2

/-- Four-way equivalence for a subgroup `H ≤ Gal(L/K)`: openness in the Krull topology, being the
fixing subgroup of a finite subextension, closedness with finite index, and closedness with
natural supernatural index. -/
theorem krullGalois_openSubgroup_iff_finiteSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] (H : Subgroup Gal(L/K)) :
    List.TFAE
      [ IsOpen (H : Set Gal(L/K)),
        ∃ E : IntermediateField K L, FiniteDimensional K E ∧ H = E.fixingSubgroup,
        IsClosed (H : Set Gal(L/K)) ∧ H.FiniteIndex,
        IsClosed (H : Set Gal(L/K)) ∧ TauCeti.Supernatural.IsNatural H.profiniteIndex ] := by
  tfae_have 1 ↔ 2 :=
    FieldTheory.KummerKrullRadical.krullOpenSubgroup_iff_finiteSubextension H
  tfae_have 1 ↔ 3 :=
    FieldTheory.KummerKrullRadical.krullOpenSubgroup_iff_isClosed_and_finiteIndex H
  tfae_have 1 ↔ 4 := Subgroup.isOpen_iff_isClosed_and_isNatural_profiniteIndex H
  tfae_finish

private lemma continuous_fixingSubgroupEquiv_toFun
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (M : IntermediateField K L) :
    Continuous (M.fixingSubgroupEquiv : M.fixingSubgroup →* Gal(L/M)) := by
  refine continuous_of_continuousAt_one _ (continuousAt_def.mpr fun s hs ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hfinE, hEs⟩ := hs
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := M) (M := E)
  let t : Set L := Set.range fun i : Fin n ↦ (v i : L)
  have ht_fin : t.Finite := Set.finite_range _
  let F : IntermediateField K L := IntermediateField.adjoin K t
  have hfinF : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  let U : Set M.fixingSubgroup := M.fixingSubgroup.subtype ⁻¹' (F.fixingSubgroup : Set Gal(L/K))
  have hU_open : IsOpen U :=
    (IntermediateField.fixingSubgroup_isOpen F).preimage continuous_subtype_val
  refine Filter.mem_of_superset (hU_open.mem_nhds (by simp [U])) fun σ hσ ↦ hEs ?_
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  suffices ∀ y : E, (M.fixingSubgroupEquiv σ) (y : L) = (y : L) from this ⟨x, hx⟩
  intro y
  have hy : y ∈ Submodule.span M (Set.range v) := by rw [hv]; trivial
  have hfix_v : ∀ i : Fin n, (M.fixingSubgroupEquiv σ) (v i : L) = (v i : L) := fun i ↦ by
    rw [IntermediateField.coe_fixingSubgroupEquiv_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ (v i : L)
      (IntermediateField.subset_adjoin K t ⟨i, rfl⟩)
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hfix_v i
  | zero => simp
  | add z w _ _ hz hw =>
    change (M.fixingSubgroupEquiv σ) ((z : L) + (w : L)) = (z : L) + (w : L)
    rw [map_add, hz, hw]
  | smul c z _ hz => rw [IntermediateField.coe_smul, map_smul, hz]

private lemma continuous_fixingSubgroupEquiv_symm
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (M : IntermediateField K L) :
    Continuous (M.fixingSubgroupEquiv.symm : Gal(L/M) →* M.fixingSubgroup) := by
  refine Continuous.subtype_mk (continuous_of_continuousAt_one
    (M.fixingSubgroup.subtype.comp M.fixingSubgroupEquiv.symm.toMonoidHom)
    (continuousAt_def.mpr fun s hs ↦ ?_)) _
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hfinE, hEs⟩ := hs
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := K) (M := E)
  let t : Set L := Set.range fun i : Fin n ↦ (v i : L)
  have ht_fin : t.Finite := Set.finite_range _
  let E' : IntermediateField M L := IntermediateField.adjoin M t
  have hfinE' : FiniteDimensional M E' := IntermediateField.finiteDimensional_adjoin fun y _ ↦
    IsIntegral.tower_top (A := ↥M) (Algebra.IsIntegral.isIntegral (R := K) y)
  refine Filter.mem_of_superset
    ((IntermediateField.fixingSubgroup_isOpen E').mem_nhds E'.fixingSubgroup.one_mem)
    fun τ hτ ↦ hEs ?_
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  suffices ∀ y : E, (M.fixingSubgroupEquiv.symm τ).1 (y : L) = (y : L) from this ⟨x, hx⟩
  intro y
  have hy : y ∈ Submodule.span K (Set.range v) := by rw [hv]; trivial
  have hfix_v : ∀ i : Fin n, τ (v i : L) = (v i : L) := fun i ↦
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ (v i : L)
      (IntermediateField.subset_adjoin M t ⟨i, rfl⟩)
  rw [IntermediateField.coe_fixingSubgroupEquiv_symm_apply]
  induction hy using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hfix_v i
  | zero => simp
  | add z w _ _ hz hw =>
    change τ ((z : L) + (w : L)) = (z : L) + (w : L)
    rw [map_add, hz, hw]
  | smul c z _ hz =>
    rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply K M L, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply K M L, hz, ← Algebra.smul_def]

/-- Topological group isomorphism identifying `M.fixingSubgroup ≤ Gal(L/K)` with `Gal(L/M)`. -/
noncomputable def krullFixingSubgroupContinuousMulEquiv
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (M : IntermediateField K L) : M.fixingSubgroup ≃ₜ* Gal(L/M) where
  __ := M.fixingSubgroupEquiv
  continuous_toFun := continuous_fixingSubgroupEquiv_toFun M
  continuous_invFun := continuous_fixingSubgroupEquiv_symm M

/-- Definitional underlying `MulEquiv` of `krullFixingSubgroupContinuousMulEquiv`. -/
theorem krullFixingSubgroupContinuousMulEquiv_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (M : IntermediateField K L) :
    (krullFixingSubgroupContinuousMulEquiv M).toMulEquiv = M.fixingSubgroupEquiv :=
  (rfl)

/-- Applying `krullFixingSubgroupContinuousMulEquiv M` preserves underlying field actions. -/
@[simp]
theorem krullFixingSubgroupContinuousMulEquiv_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (M : IntermediateField K L) (σ : M.fixingSubgroup) (x : L) :
    krullFixingSubgroupContinuousMulEquiv M σ x = σ.1 x :=
  (rfl)

/-- Applying the inverse of `krullFixingSubgroupContinuousMulEquiv M` preserves underlying field
actions. -/
@[simp]
theorem krullFixingSubgroupContinuousMulEquiv_symm_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (M : IntermediateField K L) (τ : Gal(L/M)) (x : L) :
    ((krullFixingSubgroupContinuousMulEquiv M).symm τ).1 x = τ x :=
  (rfl)

/-- Under `krullFixingSubgroupContinuousMulEquiv M`, `N.fixingSubgroup.subgroupOf M.fixingSubgroup`
maps onto `(IntermediateField.extendScalars hMN).fixingSubgroup`. -/
theorem krullFixingSubgroup_map_subgroupOf
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    {M N : IntermediateField K L} (hMN : M ≤ N) :
    (N.fixingSubgroup.subgroupOf M.fixingSubgroup).map
        ((krullFixingSubgroupContinuousMulEquiv M : M.fixingSubgroup ≃* Gal(L/M)) :
          M.fixingSubgroup →* Gal(L/M)) =
      (IntermediateField.extendScalars hMN).fixingSubgroup := by
  ext τ
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_extendScalars]
  constructor
  · rintro ⟨σ, hσ, rfl⟩ x hx; exact hσ x hx
  · intro hτ
    exact ⟨(krullFixingSubgroupContinuousMulEquiv M).symm τ, fun x hx ↦ hτ x hx,
      (krullFixingSubgroupContinuousMulEquiv M).apply_symm_apply τ⟩

/-- The supernatural degree `[L : K]` of a Galois extension `L/K`. -/
noncomputable def galoisSupernaturalDegree
    (K L : Type*) [Field K] [Field L] [Algebra K L] : TauCeti.Supernatural :=
  TauCeti.profiniteOrder Gal(L/K)

/-- Definitional formula for `galoisSupernaturalDegree`. -/
theorem galoisSupernaturalDegree_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    galoisSupernaturalDegree K L = TauCeti.profiniteOrder Gal(L/K) := (rfl)

/-- Primewise exponent of `galoisSupernaturalDegree`. -/
@[simp]
theorem galoisSupernaturalDegree_apply
    (K L : Type*) [Field K] [Field L] [Algebra K L] (p : Nat.Primes) :
    galoisSupernaturalDegree K L p = TauCeti.profiniteOrder Gal(L/K) p := (rfl)

/-- The supernatural degree `[M : K]` of an intermediate field `M` of `L/K`. -/
noncomputable def subextSupernaturalDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L] (M : IntermediateField K L) :
    TauCeti.Supernatural := M.fixingSubgroup.profiniteIndex

/-- Definitional formula for `subextSupernaturalDegree`. -/
theorem subextSupernaturalDegree_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] (M : IntermediateField K L) :
    subextSupernaturalDegree M = M.fixingSubgroup.profiniteIndex := (rfl)

/-- Primewise exponent of `subextSupernaturalDegree`. -/
@[simp]
theorem subextSupernaturalDegree_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L] (M : IntermediateField K L) (p : Nat.Primes) :
    subextSupernaturalDegree M p = M.fixingSubgroup.profiniteIndex p := (rfl)

/-- The relative supernatural degree `[N : M]` for intermediate fields `M ≤ N` of `L/K`. -/
noncomputable def intermediateSupernaturalDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M N : IntermediateField K L) (_hMN : M ≤ N) : TauCeti.Supernatural :=
  (N.fixingSubgroup.subgroupOf M.fixingSubgroup).profiniteIndex

/-- Definitional formula for `intermediateSupernaturalDegree`. -/
theorem intermediateSupernaturalDegree_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] (M N : IntermediateField K L) (hMN : M ≤ N) :
    intermediateSupernaturalDegree M N hMN =
      (N.fixingSubgroup.subgroupOf M.fixingSubgroup).profiniteIndex := (rfl)

/-- Primewise exponent of `intermediateSupernaturalDegree`. -/
@[simp]
theorem intermediateSupernaturalDegree_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M N : IntermediateField K L) (hMN : M ≤ N) (p : Nat.Primes) :
    intermediateSupernaturalDegree M N hMN p =
      (N.fixingSubgroup.subgroupOf M.fixingSubgroup).profiniteIndex p := (rfl)

/-- The supernatural degree of `⊥` over `K` is `1`. -/
@[simp]
theorem subextSupernaturalDegree_bot (K L : Type*) [Field K] [Field L] [Algebra K L] :
    subextSupernaturalDegree (⊥ : IntermediateField K L) = 1 := by
  rw [subextSupernaturalDegree_def, IntermediateField.fixingSubgroup_bot,
    Subgroup.profiniteIndex_top]

/-- The supernatural degree of `⊤` over `K` equals `galoisSupernaturalDegree K L`. -/
@[simp]
theorem subextSupernaturalDegree_top
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    subextSupernaturalDegree (⊤ : IntermediateField K L) = galoisSupernaturalDegree K L := by
  rw [subextSupernaturalDegree_def, IntermediateField.fixingSubgroup_top,
    galoisSupernaturalDegree_def]
  have hlag := (⊥ : Subgroup Gal(L/K)).profiniteOrder_eq_mul_profiniteIndex
  have hbot : TauCeti.profiniteOrder (⊥ : Subgroup Gal(L/K)) = 1 :=
    TauCeti.Supernatural.one_eq_bot ▸ (TauCeti.profiniteOrder_eq_bot_iff _).mpr inferInstance
  rw [hlag, hbot, one_mul]

/-- The relative supernatural degree `[M : M]` is `1`. -/
@[simp]
theorem intermediateSupernaturalDegree_self
    {K L : Type*} [Field K] [Field L] [Algebra K L] (M : IntermediateField K L) :
    intermediateSupernaturalDegree M M le_rfl = 1 := by
  rw [intermediateSupernaturalDegree_def, Subgroup.subgroupOf_self, Subgroup.profiniteIndex_top]

private def subgroupTopContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ≃ₜ* G where
  __ := Subgroup.topEquiv
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

/-- The relative supernatural degree `[M : ⊥]` equals `subextSupernaturalDegree M`. -/
@[simp]
theorem intermediateSupernaturalDegree_bot_left
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    intermediateSupernaturalDegree (⊥ : IntermediateField K L) M bot_le =
      subextSupernaturalDegree M := by
  rw [intermediateSupernaturalDegree_def, subextSupernaturalDegree_def]
  have : CompactSpace ↥(⊥ : IntermediateField K L).fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed _).isCompact
  let e : ↥(⊥ : IntermediateField K L).fixingSubgroup ≃ₜ* Gal(L/K) :=
    { __ := (MulEquiv.subgroupCongr IntermediateField.fixingSubgroup_bot).trans Subgroup.topEquiv
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  have hmap : (M.fixingSubgroup.subgroupOf (⊥ : IntermediateField K L).fixingSubgroup).map
      ((e : ↥(⊥ : IntermediateField K L).fixingSubgroup ≃* Gal(L/K)) :
        ↥(⊥ : IntermediateField K L).fixingSubgroup →* Gal(L/K)) = M.fixingSubgroup := by
    ext σ
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, e]
    constructor
    · rintro ⟨τ, hτ, rfl⟩; exact hτ
    · intro hσ
      have hmem : σ ∈ (⊥ : IntermediateField K L).fixingSubgroup := by
        rw [IntermediateField.fixingSubgroup_bot]
        exact Subgroup.mem_top σ
      exact ⟨⟨σ, hmem⟩, hσ, rfl⟩
  rw [← Subgroup.profiniteIndex_map_equiv
    (M.fixingSubgroup.subgroupOf (⊥ : IntermediateField K L).fixingSubgroup) e, hmap]

/-- Comparing `intermediateSupernaturalDegree M N hMN` with `subextSupernaturalDegree` of
`IntermediateField.extendScalars hMN` over `M`. -/
theorem intermediateSupernaturalDegree_eq_subext_extendScalars
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {M N : IntermediateField K L} (hMN : M ≤ N) :
    intermediateSupernaturalDegree M N hMN =
      subextSupernaturalDegree (IntermediateField.extendScalars hMN) := by
  rw [intermediateSupernaturalDegree_def, subextSupernaturalDegree_def,
    ← krullFixingSubgroup_map_subgroupOf hMN]
  have : CompactSpace ↥M.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed M).isCompact
  exact (Subgroup.profiniteIndex_map_equiv _ (krullFixingSubgroupContinuousMulEquiv M)).symm

/-- Monotonicity of `subextSupernaturalDegree`: if `M ≤ N`, then `[M : K] ∣ [N : K]`. -/
theorem subextSupernaturalDegree_mono
    {K L : Type*} [Field K] [Field L] [Algebra K L] {M N : IntermediateField K L} (hMN : M ≤ N) :
    subextSupernaturalDegree M ≤ subextSupernaturalDegree N := by
  rw [subextSupernaturalDegree_def, subextSupernaturalDegree_def]
  exact Subgroup.profiniteIndex_anti (IntermediateField.fixingSubgroup_antitone hMN)

/-- Upper bound `subextSupernaturalDegree M ≤ galoisSupernaturalDegree K L`. -/
theorem subextSupernaturalDegree_le_galoisSupernaturalDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    subextSupernaturalDegree M ≤ galoisSupernaturalDegree K L := by
  simpa only [subextSupernaturalDegree_top] using subextSupernaturalDegree_mono (le_top : M ≤ ⊤)

/-- Monotonicity in the upper field for `intermediateSupernaturalDegree`. -/
theorem intermediateSupernaturalDegree_mono_right
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {M N₁ N₂ : IntermediateField K L} (h₁ : M ≤ N₁) (h₂ : M ≤ N₂) (hN : N₁ ≤ N₂) :
    intermediateSupernaturalDegree M N₁ h₁ ≤ intermediateSupernaturalDegree M N₂ h₂ := by
  rw [intermediateSupernaturalDegree_eq_subext_extendScalars h₁,
    intermediateSupernaturalDegree_eq_subext_extendScalars h₂]
  exact subextSupernaturalDegree_mono
    ((IntermediateField.extendScalars_le_extendScalars_iff h₁ h₂).mpr hN)

/-- Antitonicity in the lower field for `intermediateSupernaturalDegree`. -/
theorem intermediateSupernaturalDegree_anti_left
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {M₁ M₂ N : IntermediateField K L} (h₁ : M₁ ≤ N) (h₂ : M₂ ≤ N) (hM : M₁ ≤ M₂) :
    intermediateSupernaturalDegree M₂ N h₂ ≤ intermediateSupernaturalDegree M₁ N h₁ := by
  rw [intermediateSupernaturalDegree_def, intermediateSupernaturalDegree_def]
  have hle : M₂.fixingSubgroup ≤ M₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone hM
  have : CompactSpace ↥M₁.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed M₁).isCompact
  have : CompactSpace ↥M₂.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed M₂).isCompact
  let e : M₂.fixingSubgroup ≃ₜ* (M₂.fixingSubgroup.subgroupOf M₁.fixingSubgroup) :=
    { __ := (Subgroup.subgroupOfEquivOfLe hle).symm
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val.subtype_val _ }
  have hmap : (N.fixingSubgroup.subgroupOf M₂.fixingSubgroup).map
      ((e : M₂.fixingSubgroup ≃* M₂.fixingSubgroup.subgroupOf M₁.fixingSubgroup) :
        M₂.fixingSubgroup →* M₂.fixingSubgroup.subgroupOf M₁.fixingSubgroup) =
      (N.fixingSubgroup.subgroupOf M₁.fixingSubgroup).subgroupOf
        (M₂.fixingSubgroup.subgroupOf M₁.fixingSubgroup) := by
    ext ⟨⟨σ, hσ₁⟩, hσ₂⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, e]
    constructor
    · rintro ⟨τ, hτ, hEq⟩
      have hval : τ.1 = σ := congrArg (fun z ↦ z.1.1) hEq
      rwa [← hval]
    · intro hσN; exact ⟨⟨σ, hσ₂⟩, hσN, rfl⟩
  rw [← Subgroup.profiniteIndex_map_equiv (N.fixingSubgroup.subgroupOf M₂.fixingSubgroup) e, hmap]
  have hclosed : IsClosed ((M₂.fixingSubgroup.subgroupOf M₁.fixingSubgroup :
      Subgroup M₁.fixingSubgroup) : Set M₁.fixingSubgroup) :=
    (InfiniteGalois.fixingSubgroup_isClosed M₂).preimage continuous_subtype_val
  have htower := Subgroup.profiniteIndex_subgroupOf_mul_profiniteIndex
    (H := N.fixingSubgroup.subgroupOf M₁.fixingSubgroup)
    (K := M₂.fixingSubgroup.subgroupOf M₁.fixingSubgroup)
    (Subgroup.subgroupOf_mono M₁.fixingSubgroup (IntermediateField.fixingSubgroup_antitone h₂))
    hclosed
  rw [← htower]
  intro ℓ
  rw [TauCeti.Supernatural.mul_apply]
  exact le_self_add

/-- For a finite intermediate field `M/K`, `subextSupernaturalDegree M` equals
`Supernatural.ofNat [M : K]`. -/
theorem subextSupernaturalDegree_eq_ofNat_finrank
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [FiniteDimensional K M] :
    subextSupernaturalDegree M =
      TauCeti.Supernatural.ofNat ⟨Module.finrank K M, Module.finrank_pos⟩ := by
  rw [subextSupernaturalDegree_def]
  let U : OpenSubgroup Gal(L/K) := ⟨M.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen M⟩
  change U.toSubgroup.profiniteIndex = _
  rw [OpenSubgroup.profiniteIndex_eq_ofNat_index U]
  exact congrArg TauCeti.Supernatural.ofNat
    (Subtype.ext (FieldTheory.KummerKrullRadical.krullIndex_fixingSubgroup_eq_finrank M))

/-- For a finite Galois extension `L/K`, `galoisSupernaturalDegree K L` equals
`Supernatural.ofNat [L : K]`. -/
theorem galoisSupernaturalDegree_eq_ofNat_finrank
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    galoisSupernaturalDegree K L =
      TauCeti.Supernatural.ofNat ⟨Module.finrank K L, Module.finrank_pos⟩ := by
  rw [galoisSupernaturalDegree_def, TauCeti.profiniteOrder_eq_of_finite]
  exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext (IsGalois.card_aut_eq_finrank K L))

/-- For a finite intermediate subextension `N/M`, `intermediateSupernaturalDegree M N hMN` equals
`Supernatural.ofNat [N : M]`. -/
theorem intermediateSupernaturalDegree_eq_ofNat_finrank
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {M N : IntermediateField K L} (hMN : M ≤ N)
    [FiniteDimensional M (IntermediateField.extendScalars hMN)] :
    intermediateSupernaturalDegree M N hMN =
      TauCeti.Supernatural.ofNat
        ⟨Module.finrank M (IntermediateField.extendScalars hMN), Module.finrank_pos⟩ := by
  rw [intermediateSupernaturalDegree_eq_subext_extendScalars hMN]
  exact subextSupernaturalDegree_eq_ofNat_finrank (IntermediateField.extendScalars hMN)

/-- The supernatural degree of `M/K` is the supremum of `Supernatural.ofNat [E : K]` over all
finite intermediate fields `E ≤ M`. -/
theorem subextSupernaturalDegree_iSup_finiteSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    subextSupernaturalDegree M =
      ⨆ E : {E : IntermediateField K L // FiniteDimensional K E ∧ E ≤ M},
        TauCeti.Supernatural.ofNat
          ⟨Module.finrank K E.1, let _ := E.2.1; Module.finrank_pos⟩ := by
  rw [subextSupernaturalDegree_def, Subgroup.profiniteIndex_eq_iSup_openSubgroup]
  apply le_antisymm
  · refine iSup_le fun U ↦ ?_
    let E : IntermediateField K L := IntermediateField.fixedField U.1.toSubgroup
    have heq : U.1.toSubgroup = E.fixingSubgroup :=
      (FieldTheory.KummerKrullRadical.krullIsClosed_iff_eq_fixingSubgroup_fixedField _).mp
        (OpenSubgroup.isClosed U.1)
    have hfinE : FiniteDimensional K E :=
      (InfiniteGalois.isOpen_iff_finite E).mp (heq ▸ U.1.isOpen')
    have hEM : E ≤ M := by
      have hfix : M.fixingSubgroup ≤ E.fixingSubgroup := heq ▸ U.2
      rw [← InfiniteGalois.fixedField_fixingSubgroup M,
        ← InfiniteGalois.fixedField_fixingSubgroup E]
      exact IntermediateField.fixedField_antitone hfix
    have hidx : U.1.toSubgroup.index = Module.finrank K E := by
      rw [heq]; exact FieldTheory.KummerKrullRadical.krullIndex_fixingSubgroup_eq_finrank E
    exact le_iSup_of_le ⟨E, hfinE, hEM⟩
      (le_of_eq (congrArg TauCeti.Supernatural.ofNat (Subtype.ext hidx)))
  · refine iSup_le fun E ↦ ?_
    have : FiniteDimensional K E.1 := E.2.1
    let U : OpenSubgroup Gal(L/K) :=
      ⟨E.1.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen E.1⟩
    have hidx : Module.finrank K E.1 = U.toSubgroup.index :=
      (FieldTheory.KummerKrullRadical.krullIndex_fixingSubgroup_eq_finrank E.1).symm
    exact le_iSup_of_le ⟨U, IntermediateField.fixingSubgroup_antitone E.2.2⟩
      (le_of_eq (congrArg TauCeti.Supernatural.ofNat (Subtype.ext hidx)))

/-- The supernatural Galois degree `galoisSupernaturalDegree K L` is the supremum of
`Supernatural.ofNat [E : K]` over all finite Galois intermediate fields `E` of `L/K`. -/
theorem galoisSupernaturalDegree_eq_iSup_finiteGalois
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    galoisSupernaturalDegree K L =
      ⨆ E : FiniteGaloisIntermediateField K L,
        TauCeti.Supernatural.ofNat ⟨Module.finrank K E, Module.finrank_pos⟩ := by
  rw [galoisSupernaturalDegree_def, TauCeti.profiniteOrder_eq_iSup_ofNat]
  apply le_antisymm
  · refine iSup_le fun U ↦ ?_
    let E₀ : IntermediateField K L := IntermediateField.fixedField U.toSubgroup
    have heq : U.toSubgroup = E₀.fixingSubgroup :=
      (FieldTheory.KummerKrullRadical.krullIsClosed_iff_eq_fixingSubgroup_fixedField _).mp
        (OpenSubgroup.isClosed U.toOpenSubgroup)
    let E : FiniteGaloisIntermediateField K L :=
      { toIntermediateField := E₀
        finiteDimensional := (InfiniteGalois.isOpen_iff_finite E₀).mp (heq ▸ U.isOpen')
        isGalois := (InfiniteGalois.normal_iff_isGalois E₀).mp (heq ▸ U.isNormal') }
    have hcard : Nat.card (Gal(L/K) ⧸ U.toSubgroup) = Module.finrank K E := by
      rw [← U.toSubgroup.index_eq_card, heq]
      exact FieldTheory.KummerKrullRadical.krullIndex_fixingSubgroup_eq_finrank E₀
    exact le_iSup_of_le E (le_of_eq (congrArg TauCeti.Supernatural.ofNat (Subtype.ext hcard)))
  · refine iSup_le fun E ↦ ?_
    let U : OpenNormalSubgroup Gal(L/K) :=
      ⟨⟨E.toIntermediateField.fixingSubgroup,
        IntermediateField.fixingSubgroup_isOpen E.toIntermediateField⟩,
        IsGalois.fixingSubgroup_normal_of_isGalois E.toIntermediateField⟩
    have hcard : Module.finrank K E = Nat.card (Gal(L/K) ⧸ U.toSubgroup) := by
      rw [← U.toSubgroup.index_eq_card]
      exact (FieldTheory.KummerKrullRadical.krullIndex_fixingSubgroup_eq_finrank
        E.toIntermediateField).symm
    exact le_iSup_of_le U (le_of_eq (congrArg TauCeti.Supernatural.ofNat (Subtype.ext hcard)))

/-- The supernatural Galois degree `galoisSupernaturalDegree K L` is the supremum of
`Supernatural.ofNat [E : K]` over all finite intermediate fields `E` of `L/K`. -/
theorem galoisSupernaturalDegree_eq_iSup_finiteSubext
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    galoisSupernaturalDegree K L =
      ⨆ E : {E : IntermediateField K L // FiniteDimensional K E},
        TauCeti.Supernatural.ofNat
          ⟨Module.finrank K E.1, let _ := E.2; Module.finrank_pos⟩ := by
  rw [← subextSupernaturalDegree_top, subextSupernaturalDegree_iSup_finiteSubext]
  exact le_antisymm
    (iSup_le fun E ↦ le_iSup_of_le ⟨E.1, E.2.1⟩ le_rfl)
    (iSup_le fun E ↦ le_iSup_of_le ⟨E.1, E.2, le_top⟩ le_rfl)

end OpenClosedAndSupernaturalDegree

/-! ### 2. Supernatural Index Multiplicativity and Lagrange Theorem -/

section LagrangeAndTowerMultiplicativity

private lemma profiniteIndex_tower_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {K H : Subgroup G} (hKH : K ≤ H) (hH : IsClosed (H : Set G)) :
    K.profiniteIndex = H.profiniteIndex * (K.subgroupOf H).profiniteIndex := by
  rw [mul_comm]; exact (Subgroup.profiniteIndex_subgroupOf_mul_profiniteIndex K H hKH hH).symm

private lemma profiniteIndex_tower_apply
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {K H : Subgroup G} (hKH : K ≤ H) (hH : IsClosed (H : Set G))
    (ℓ : Nat.Primes) :
    K.profiniteIndex ℓ = H.profiniteIndex ℓ + (K.subgroupOf H).profiniteIndex ℓ := by
  rw [add_comm]; exact (Subgroup.profiniteIndex_subgroupOf_add_profiniteIndex K H hKH hH ℓ).symm

private lemma profiniteOrder_lagrange_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (H : Subgroup G) :
    TauCeti.profiniteOrder G = H.profiniteIndex * TauCeti.profiniteOrder H := by
  rw [mul_comm]; exact Subgroup.profiniteOrder_eq_mul_profiniteIndex H

private lemma profiniteOrder_lagrange_apply
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (H : Subgroup G) (ℓ : Nat.Primes) :
    TauCeti.profiniteOrder G ℓ = H.profiniteIndex ℓ + TauCeti.profiniteOrder H ℓ := by
  rw [add_comm]; exact Subgroup.profiniteOrder_apply_eq_add_profiniteIndex H ℓ

/-- Combined supernatural tower multiplicativity, Lagrange order-index formula, and primewise
additive forms for a profinite group `G` and subgroups `K ≤ H ≤ G` with `H` closed. -/
theorem profiniteSupernaturalOrder_lagrangeMultiplic
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (K H : Subgroup G) (hKH : K ≤ H) (hH : IsClosed (H : Set G)) :
    K.profiniteIndex = H.profiniteIndex * (K.subgroupOf H).profiniteIndex ∧
      TauCeti.profiniteOrder G = H.profiniteIndex * TauCeti.profiniteOrder H ∧
      ∀ ℓ : Nat.Primes,
        K.profiniteIndex ℓ = H.profiniteIndex ℓ + (K.subgroupOf H).profiniteIndex ℓ ∧
          TauCeti.profiniteOrder G ℓ = H.profiniteIndex ℓ + TauCeti.profiniteOrder H ℓ :=
  ⟨profiniteIndex_tower_mul hKH hH, profiniteOrder_lagrange_mul H,
    fun ℓ ↦ ⟨profiniteIndex_tower_apply hKH hH ℓ, profiniteOrder_lagrange_apply H ℓ⟩⟩

/-- For a closed normal subgroup `N` of a profinite group `G`, `profiniteOrder (G ⧸ N) =
N.profiniteIndex`. -/
theorem profiniteOrder_quotient_eq_profiniteIndex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    TauCeti.profiniteOrder (G ⧸ N) = N.profiniteIndex := by
  have : IsClosed (N : Set G) := hN
  have : CompactSpace (G ⧸ N) := Quotient.compactSpace
  have : TotallyDisconnectedSpace (G ⧸ N) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  have ht1 : T1Space (G ⧸ N) := QuotientGroup.t1Space_iff.mpr hN
  have : T2Space (G ⧸ N) := IsTopologicalGroup.t2Space_of_one_sep fun x hx ↦
    ⟨{x}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds (by simpa [eq_comm] using hx), by simp⟩
  have hlag := profiniteOrder_lagrange_mul (⊥ : Subgroup (G ⧸ N))
  have hbot : TauCeti.profiniteOrder (⊥ : Subgroup (G ⧸ N)) = 1 :=
    TauCeti.Supernatural.one_eq_bot ▸ (TauCeti.profiniteOrder_eq_bot_iff _).mpr inferInstance
  have hidx := Subgroup.profiniteIndex_comap_of_surjective (⊥ : Subgroup (G ⧸ N))
    (QuotientGroup.mk' N) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)
  have hcomap : (⊥ : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N) = N := by ext g; simp
  rw [hcomap] at hidx
  rw [hlag, hbot, mul_one, hidx]

/-- Functoriality of supernatural order and index under continuous surjective homomorphisms and
topological group isomorphisms. -/
theorem profiniteFunctoriality_surjective_and_equiv
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] :
    (∀ (f : G →* H), Continuous f → Function.Surjective f →
      TauCeti.profiniteOrder H ≤ TauCeti.profiniteOrder G ∧
        (∀ K : Subgroup G, (K.map f).profiniteIndex = (K ⊔ f.ker).profiniteIndex) ∧
        (∀ L : Subgroup H, (L.comap f).profiniteIndex = L.profiniteIndex)) ∧
    (∀ (e : G ≃ₜ* H), TauCeti.profiniteOrder G = TauCeti.profiniteOrder H ∧
      ∀ K : Subgroup G, (K.map ((e : G ≃* H) : G →* H)).profiniteIndex = K.profiniteIndex) ∧
    (∀ (N : Subgroup G) [N.Normal], IsClosed (N : Set G) →
      TauCeti.profiniteOrder (G ⧸ N) = N.profiniteIndex) :=
  ⟨fun f hf hs ↦ ⟨TauCeti.profiniteOrder_le_of_surjective f hf hs,
      fun K ↦ Subgroup.profiniteIndex_map_of_surjective K f hf hs,
      fun L ↦ Subgroup.profiniteIndex_comap_of_surjective L f hf hs⟩,
    fun e ↦ ⟨TauCeti.profiniteOrder_congr e, fun K ↦ Subgroup.profiniteIndex_map_equiv K e⟩,
    fun N _ hN ↦ profiniteOrder_quotient_eq_profiniteIndex N hN⟩

/-- Galois tower multiplicativity: `[E₃ : E₁] = [E₂ : E₁] * [E₃ : E₂]` as supernatural numbers
for intermediate fields `E₁ ≤ E₂ ≤ E₃` of a Galois extension `L/K`. -/
theorem intermediateSupernaturalDegree_mul
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {E₁ E₂ E₃ : IntermediateField K L} (h₁₂ : E₁ ≤ E₂) (h₂₃ : E₂ ≤ E₃) (h₁₃ : E₁ ≤ E₃) :
    intermediateSupernaturalDegree E₁ E₃ h₁₃ =
      intermediateSupernaturalDegree E₁ E₂ h₁₂ * intermediateSupernaturalDegree E₂ E₃ h₂₃ := by
  rw [intermediateSupernaturalDegree_def, intermediateSupernaturalDegree_def,
    intermediateSupernaturalDegree_def]
  have hle₁₂ : E₂.fixingSubgroup ≤ E₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone h₁₂
  have hle₂₃ : E₃.fixingSubgroup ≤ E₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone h₂₃
  have : CompactSpace E₁.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed E₁).isCompact
  let K' : Subgroup E₁.fixingSubgroup := E₃.fixingSubgroup.subgroupOf E₁.fixingSubgroup
  let H' : Subgroup E₁.fixingSubgroup := E₂.fixingSubgroup.subgroupOf E₁.fixingSubgroup
  have hH' : IsClosed (H' : Set E₁.fixingSubgroup) :=
    (InfiniteGalois.fixingSubgroup_isClosed E₂).preimage continuous_subtype_val
  have htower := profiniteIndex_tower_mul (Subgroup.subgroupOf_mono E₁.fixingSubgroup hle₂₃) hH'
  have : CompactSpace E₂.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed E₂).isCompact
  have : CompactSpace H' := isCompact_iff_compactSpace.mp hH'.isCompact
  let e : H' ≃ₜ* E₂.fixingSubgroup :=
    { __ := Subgroup.subgroupOfEquivOfLe hle₁₂
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val.subtype_val _
      continuous_invFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val _) _ }
  have hmap : (K'.subgroupOf H').map
      ((e : H' ≃* E₂.fixingSubgroup) : H' →* E₂.fixingSubgroup) =
      E₃.fixingSubgroup.subgroupOf E₂.fixingSubgroup := by
    ext ⟨σ, hσ₂⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, e, K', H']
    constructor
    · rintro ⟨⟨⟨τ, hτ₁⟩, hτ₂⟩, hτ₃, hEq⟩
      have hval : τ = σ := congrArg (fun z ↦ z.1) hEq
      rwa [← hval]
    · intro hσ₃; exact ⟨⟨⟨σ, hle₁₂ hσ₂⟩, hσ₂⟩, hσ₃, rfl⟩
  rw [htower]
  congr 1
  rw [← Subgroup.profiniteIndex_map_equiv (K'.subgroupOf H') e, hmap]

/-- Subextension tower multiplicativity `[N : K] = [M : K] * [N : M]`. -/
theorem subextSupernaturalDegree_mul_intermediateSupernaturalDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {M N : IntermediateField K L} (hMN : M ≤ N) :
    subextSupernaturalDegree N =
      subextSupernaturalDegree M * intermediateSupernaturalDegree M N hMN := by
  simpa only [intermediateSupernaturalDegree_bot_left] using
    intermediateSupernaturalDegree_mul (bot_le : ⊥ ≤ M) hMN (bot_le : ⊥ ≤ N)

/-- Galois Lagrange degree formula: `[L : K] = [M : K] * [L : M]` as supernatural numbers. -/
theorem galoisSupernaturalDegree_eq_subext_mul_galois
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] (M : IntermediateField K L) :
    galoisSupernaturalDegree K L = subextSupernaturalDegree M * galoisSupernaturalDegree M L := by
  rw [galoisSupernaturalDegree_def, subextSupernaturalDegree_def, galoisSupernaturalDegree_def,
    profiniteOrder_lagrange_mul M.fixingSubgroup,
    TauCeti.profiniteOrder_congr (krullFixingSubgroupContinuousMulEquiv M)]

/-- Quotient compatibility: if `M/K` is Galois, then `subextSupernaturalDegree M =
galoisSupernaturalDegree K M`. -/
theorem subextSupernaturalDegree_eq_galoisSupernaturalDegree_of_isGalois
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [IsGalois K M] :
    subextSupernaturalDegree M = galoisSupernaturalDegree K M := by
  rw [subextSupernaturalDegree_def, galoisSupernaturalDegree_def]
  have : M.fixingSubgroup.Normal := IsGalois.fixingSubgroup_normal_of_isGalois M
  rw [TauCeti.profiniteOrder_congr (TauCeti.quotientFixingSubgroupEquiv K L M).symm,
    profiniteOrder_quotient_eq_profiniteIndex M.fixingSubgroup
      (InfiniteGalois.fixingSubgroup_isClosed M)]

/-- Multiplicativity `[L : K] = [M : K] * [L : M]` for a Galois intermediate field `M` of
`L/K`. -/
theorem galoisSupernaturalDegree_eq_galois_mul_galois
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [IsGalois K M] :
    galoisSupernaturalDegree K L = galoisSupernaturalDegree K M * galoisSupernaturalDegree M L := by
  rw [← subextSupernaturalDegree_eq_galoisSupernaturalDegree_of_isGalois M]
  exact galoisSupernaturalDegree_eq_subext_mul_galois M

end LagrangeAndTowerMultiplicativity

/-! ### 3. Pro-`p` Sylow Subgroups via Inverse Limits -/

section ProfiniteSylowInverseLimit

/-- Inverse-limit correspondence between compatible families of finite Sylow `p`-subgroups
(`TauCeti.SylowFamily p G`) and Sylow pro-`p` subgroups of `G`. -/
def sylowFamilyEquivProfiniteSylow
    (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    TauCeti.SylowFamily p G ≃ {P : Subgroup G // TauCeti.IsProPSylow p P} :=
  TauCeti.SylowFamily.equivIsProPSylow

/-- Definitional formula for `sylowFamilyEquivProfiniteSylow`. -/
theorem sylowFamilyEquivProfiniteSylow_def
    (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    sylowFamilyEquivProfiniteSylow p G = TauCeti.SylowFamily.equivIsProPSylow := (rfl)

/-- Evaluation of `sylowFamilyEquivProfiniteSylow` returns the inverse-limit subgroup. -/
@[simp]
theorem sylowFamilyEquivProfiniteSylow_apply
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (S : TauCeti.SylowFamily p G) :
    (sylowFamilyEquivProfiniteSylow p G S : Subgroup G) = S.subgroup := by
  rw [sylowFamilyEquivProfiniteSylow_def, TauCeti.SylowFamily.coe_equivIsProPSylow_apply]

/-- The supernatural order of a Sylow pro-`p` subgroup is the `p`-primary part of the
supernatural order of `G`. -/
theorem isProPSylow_profiniteOrder_eq
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {P : Subgroup G} (hP : TauCeti.IsProPSylow p P) :
    TauCeti.profiniteOrder P =
      TauCeti.Supernatural.primaryPart ⟨p, Fact.out⟩ (TauCeti.profiniteOrder G) :=
  hP.profiniteOrder_eq

/-- The supernatural index of a Sylow pro-`p` subgroup is the prime-to-`p` part of the
supernatural order of `G`. -/
theorem isProPSylow_profiniteIndex_eq
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {P : Subgroup G} (hP : TauCeti.IsProPSylow p P) :
    P.profiniteIndex =
      TauCeti.Supernatural.primeToPart ⟨p, Fact.out⟩ (TauCeti.profiniteOrder G) := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  change P.profiniteIndex = TauCeti.Supernatural.primeToPart q (TauCeti.profiniteOrder G)
  have hP' := (TauCeti.isProPSylow_iff_isClosed_and_isProP_and_not_dvd_profiniteIndex q).mp hP
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP'.1.isCompact
  ext ℓ
  rcases eq_or_ne ℓ q with rfl | hℓ
  · rw [TauCeti.Supernatural.primeToPart_apply_self]
    have hnd := hP'.2.2
    rwa [TauCeti.Supernatural.coe_prime_dvd_iff, not_not] at hnd
  · rw [TauCeti.Supernatural.primeToPart_apply_of_ne hℓ]
    have hord0 : TauCeti.profiniteOrder P ℓ = 0 :=
      TauCeti.isProP_iff_profiniteOrder_apply_eq_zero.mp hP'.2.1 ℓ fun h ↦ hℓ (Subtype.ext h)
    have hlag := profiniteOrder_lagrange_apply P ℓ
    rw [hord0, add_zero] at hlag; exact hlag.symm

/-- A Sylow pro-`p` subgroup of a profinite group is normal if and only if it is the unique
Sylow pro-`p` subgroup of `G`. -/
theorem isProPSylow_normal_iff_unique
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {P : Subgroup G} (hP : TauCeti.IsProPSylow p P) :
    P.Normal ↔ ∀ Q : Subgroup G, TauCeti.IsProPSylow p Q → Q = P := by
  refine ⟨fun hn Q hQ ↦ (TauCeti.IsProPSylow.eq_of_normal p G P Q hP hQ hn).symm, fun huniq ↦ ?_⟩
  refine ⟨fun x hx g ↦ ?_⟩
  rw [← huniq _ (hP.map_conj g)]; exact ⟨x, hx, rfl⟩

/-- Main inverse-limit Sylow theorem for profinite groups: existence via `TauCeti.SylowFamily`,
primary/prime-to-`p` order and index formulas, conjugacy, containment of closed pro-`p`
subgroups, and the normality-uniqueness equivalence. -/
theorem profiniteSylow_existenceConjugacy_inverseLim
    (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] :
    Nonempty (TauCeti.SylowFamily p G) ∧
      Nonempty (TauCeti.SylowFamily p G ≃ {P : Subgroup G // TauCeti.IsProPSylow p P}) ∧
      (∃ P : Subgroup G, TauCeti.IsProPSylow p P ∧
        TauCeti.profiniteOrder P =
          TauCeti.Supernatural.primaryPart ⟨p, Fact.out⟩ (TauCeti.profiniteOrder G) ∧
        P.profiniteIndex =
          TauCeti.Supernatural.primeToPart ⟨p, Fact.out⟩ (TauCeti.profiniteOrder G)) ∧
      (∀ P Q : Subgroup G, TauCeti.IsProPSylow p P → TauCeti.IsProPSylow p Q →
        ∃ g : G, P.map (MulAut.conj g).toMonoidHom = Q) ∧
      (∀ Q : Subgroup G, IsClosed (Q : Set G) → TauCeti.IsProP p Q →
        ∃ P : Subgroup G, TauCeti.IsProPSylow p P ∧ Q ≤ P) ∧
      (∀ P : Subgroup G, TauCeti.IsProPSylow p P →
        (P.Normal ↔ ∀ Q : Subgroup G, TauCeti.IsProPSylow p Q → Q = P)) := by
  obtain ⟨P₀, hP₀⟩ := TauCeti.exists_isProPSylow p G
  let e := sylowFamilyEquivProfiniteSylow p G
  exact ⟨⟨e.symm ⟨P₀, hP₀⟩⟩, ⟨e⟩, ⟨P₀, hP₀, isProPSylow_profiniteOrder_eq hP₀,
    isProPSylow_profiniteIndex_eq hP₀⟩, fun _ _ hP hQ ↦ hP.exists_map_conj_eq hQ,
    fun _ _ hQ ↦ hQ.exists_le_isProPSylow, fun _ hP ↦ isProPSylow_normal_iff_unique hP⟩

/-- Sylow pro-`p` existence, primary/prime-to-`p` degree formulas, conjugacy, and
normality-uniqueness equivalence for the Krull Galois group `Gal(L/K)`. -/
theorem galoisProfiniteSylow_existence_conjugacy
    (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    (∃ P : Subgroup Gal(L/K), TauCeti.IsProPSylow p P ∧
      TauCeti.profiniteOrder P =
        TauCeti.Supernatural.primaryPart ⟨p, Fact.out⟩ (galoisSupernaturalDegree K L) ∧
      P.profiniteIndex =
        TauCeti.Supernatural.primeToPart ⟨p, Fact.out⟩ (galoisSupernaturalDegree K L)) ∧
    (∀ P Q : Subgroup Gal(L/K), TauCeti.IsProPSylow p P → TauCeti.IsProPSylow p Q →
      ∃ σ : Gal(L/K), P.map (MulAut.conj σ).toMonoidHom = Q) ∧
    (∀ P : Subgroup Gal(L/K), TauCeti.IsProPSylow p P →
      (P.Normal ↔ ∀ Q : Subgroup Gal(L/K), TauCeti.IsProPSylow p Q → Q = P)) := by
  have h := profiniteSylow_existenceConjugacy_inverseLim p Gal(L/K)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end ProfiniteSylowInverseLimit

/-! ### 4. Fixed Fields of Pro-`p` Sylow Subgroups as Maximal Prime-to-`p` Extensions -/

section MaximalPrimeToPSubextensions

/-- An intermediate field `M` of `L/K` is **prime-to-`p`** when no finite intermediate field
`E ≤ M` has degree `[E : K]` divisible by `p`. -/
def IsPrimeToPSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) (M : IntermediateField K L) : Prop :=
  ∀ E : IntermediateField K L, E ≤ M → FiniteDimensional K E → ¬ p ∣ Module.finrank K E

/-- Definitional formula for `IsPrimeToPSubext`. -/
theorem isPrimeToPSubext_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) (M : IntermediateField K L) :
    IsPrimeToPSubext p M ↔
      ∀ E : IntermediateField K L, E ≤ M → FiniteDimensional K E → ¬ p ∣ Module.finrank K E :=
  Iff.rfl

/-- An intermediate field `M` of `L/K` is **pro-`p` co-Galois** when `M.fixingSubgroup` is a
pro-`p` group. -/
def IsProPSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) (M : IntermediateField K L) : Prop :=
  TauCeti.IsProP p M.fixingSubgroup

/-- Definitional formula for `IsProPSubext`. -/
theorem isProPSubext_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) (M : IntermediateField K L) :
    IsProPSubext p M ↔ TauCeti.IsProP p M.fixingSubgroup :=
  Iff.rfl

/-- An intermediate field `M` of `L/K` is a **maximal prime-to-`p` subextension** if `M` is
prime-to-`p` and no strictly larger intermediate field `M' ≥ M` is prime-to-`p`. -/
def IsMaximalPrimeToPSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) (M : IntermediateField K L) : Prop :=
  IsPrimeToPSubext p M ∧ ∀ M' : IntermediateField K L, M ≤ M' → IsPrimeToPSubext p M' → M' = M

/-- Definitional formula for `IsMaximalPrimeToPSubext`. -/
theorem isMaximalPrimeToPSubext_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) (M : IntermediateField K L) :
    IsMaximalPrimeToPSubext p M ↔
      IsPrimeToPSubext p M ∧
        ∀ M' : IntermediateField K L, M ≤ M' → IsPrimeToPSubext p M' → M' = M :=
  Iff.rfl

/-- The base field `⊥` is always prime-to-`p` for any prime `p`. -/
theorem isPrimeToPSubext_bot
    {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] :
    IsPrimeToPSubext p (⊥ : IntermediateField K L) := by
  intro E hE _ hdvd
  have hbot : E = ⊥ := le_bot_iff.mp hE
  subst hbot
  rw [IntermediateField.finrank_bot] at hdvd
  exact (Fact.out : p.Prime).not_dvd_one hdvd

/-- An intermediate field `M` of `L/K` is prime-to-`p` if and only if `M.fixingSubgroup` has
prime-to-`p` supernatural index. -/
theorem isPrimeToPSubext_iff_not_dvd_profiniteIndex
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] (M : IntermediateField K L) :
    IsPrimeToPSubext p M ↔
      ¬ TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ 1 ∣ M.fixingSubgroup.profiniteIndex := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  change IsPrimeToPSubext p M ↔ ¬ TauCeti.Supernatural.primePower q 1 ∣ subextSupernaturalDegree M
  rw [subextSupernaturalDegree_iSup_finiteSubext, TauCeti.Supernatural.dvd_iff_le,
    TauCeti.Supernatural.primePower_le_iff, Order.one_le_iff_ne_zero,
    TauCeti.Supernatural.iSup_apply, not_ne_iff, ENat.iSup_eq_zero]
  constructor
  · intro h E
    let m : ℕ+ := ⟨Module.finrank K E.1, let _ := E.2.1; Module.finrank_pos⟩
    change TauCeti.Supernatural.ofNat m q = 0
    rw [TauCeti.Supernatural.ofNat_apply]
    simp only [Nat.padicValNat_def, Nat.cast_eq_zero]
    exact multiplicity_eq_zero_of_not_dvd (h E.1 E.2.2 E.2.1)
  · intro h E hEM hfinE hdvd
    let m : ℕ+ := ⟨Module.finrank K E, Module.finrank_pos⟩
    have hz : TauCeti.Supernatural.ofNat m q = 0 := h ⟨E, hfinE, hEM⟩
    rw [TauCeti.Supernatural.ofNat_apply] at hz
    simp only [Nat.padicValNat_def, Nat.cast_eq_zero] at hz
    exact (dvd_iff_multiplicity_ne_zero Module.finrank_pos.ne').mp hdvd hz

/-- Prime-to-`p` characterization using `Nat.Primes` coercion into `TauCeti.Supernatural`. -/
theorem isPrimeToPSubext_iff_not_dvd_profiniteIndex_primes
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (q : Nat.Primes) (M : IntermediateField K L) :
    IsPrimeToPSubext q.val M ↔ ¬ (q : TauCeti.Supernatural) ∣ M.fixingSubgroup.profiniteIndex := by
  have : Fact q.val.Prime := ⟨q.prop⟩
  exact isPrimeToPSubext_iff_not_dvd_profiniteIndex q.val M

/-- Supernatural degree reformulation of `IsPrimeToPSubext`. -/
theorem isPrimeToPSubext_iff_not_dvd_subextSupernaturalDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] (M : IntermediateField K L) :
    IsPrimeToPSubext p M ↔
      ¬ TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ 1 ∣ subextSupernaturalDegree M :=
  isPrimeToPSubext_iff_not_dvd_profiniteIndex p M

/-- Via `krullFixingSubgroupContinuousMulEquiv M`, `M` is pro-`p` co-Galois if and only if
`Gal(L/M)` is a pro-`p` group. -/
theorem isProPSubext_iff_isProP_gal
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (p : ℕ) (M : IntermediateField K L) :
    IsProPSubext p M ↔ TauCeti.IsProP p Gal(L/M) := by
  rw [isProPSubext_def]
  exact TauCeti.isProP_congr (krullFixingSubgroupContinuousMulEquiv M)

/-- `M.fixingSubgroup` is a Sylow pro-`p` subgroup of `Gal(L/K)` if and only if `Gal(L/M)` is
pro-`p` (`IsProPSubext p M`) and `M/K` is prime-to-`p` (`IsPrimeToPSubext p M`). -/
theorem isProPSylow_fixingSubgroup_iff_isProPSubext_and_isPrimeToPSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] (M : IntermediateField K L) :
    TauCeti.IsProPSylow p M.fixingSubgroup ↔ IsProPSubext p M ∧ IsPrimeToPSubext p M := by
  rw [TauCeti.isProPSylow_iff_isClosed_and_isProP_and_not_dvd_profiniteIndex ⟨p, Fact.out⟩,
    isProPSubext_def, isPrimeToPSubext_iff_not_dvd_profiniteIndex]
  exact ⟨fun ⟨_, hpro, hnd⟩ ↦ ⟨hpro, hnd⟩,
    fun ⟨hpro, hnd⟩ ↦ ⟨InfiniteGalois.fixingSubgroup_isClosed M, hpro, hnd⟩⟩

/-- `M.fixingSubgroup` is a Sylow pro-`p` subgroup of `Gal(L/K)` if and only if `M` is a maximal
prime-to-`p` subextension of `L/K`. -/
theorem isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] (M : IntermediateField K L) :
    TauCeti.IsProPSylow p M.fixingSubgroup ↔ IsMaximalPrimeToPSubext p M := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  constructor
  · intro hP
    obtain ⟨hpro, hprime⟩ :=
      (isProPSylow_fixingSubgroup_iff_isProPSubext_and_isPrimeToPSubext p M).mp hP
    refine ⟨hprime, fun M' hMM' hprime' ↦ ?_⟩
    by_contra hne
    have hlt : M'.fixingSubgroup < M.fixingSubgroup := by
      refine lt_of_le_of_ne (IntermediateField.fixingSubgroup_antitone hMM') fun heq ↦ hne ?_
      rw [← InfiniteGalois.fixedField_fixingSubgroup M',
        ← InfiniteGalois.fixedField_fixingSubgroup M, heq]
    have : CompactSpace M.fixingSubgroup :=
      isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed M).isCompact
    have hsub_ne : M'.fixingSubgroup.subgroupOf M.fixingSubgroup ≠ ⊤ := by
      intro htop
      refine hlt.not_ge fun σ hσ ↦ ?_
      have hmem : (⟨σ, hσ⟩ : M.fixingSubgroup) ∈ (⊤ : Subgroup M.fixingSubgroup) :=
        Subgroup.mem_top _
      rwa [← htop, Subgroup.mem_subgroupOf] at hmem
    have hsub_closed : IsClosed ((M'.fixingSubgroup.subgroupOf M.fixingSubgroup :
        Subgroup M.fixingSubgroup) : Set M.fixingSubgroup) :=
      (InfiniteGalois.fixingSubgroup_isClosed M').preimage continuous_subtype_val
    have hidx_ne : intermediateSupernaturalDegree M M' hMM' ≠ 1 := by
      rw [intermediateSupernaturalDegree_def, ne_eq,
        Subgroup.profiniteIndex_eq_one_iff _ hsub_closed]
      exact hsub_ne
    have hidx_le : intermediateSupernaturalDegree M M' hMM' ≤
        TauCeti.Supernatural.primePower q ⊤ := by
      rw [intermediateSupernaturalDegree_def]
      have hlag := profiniteOrder_lagrange_mul (M'.fixingSubgroup.subgroupOf M.fixingSubgroup)
      have hle_ord : (M'.fixingSubgroup.subgroupOf M.fixingSubgroup).profiniteIndex ≤
          TauCeti.profiniteOrder M.fixingSubgroup := by
        rw [hlag]
        intro ℓ
        rw [TauCeti.Supernatural.mul_apply]
        exact le_self_add
      exact hle_ord.trans (TauCeti.isProP_iff_profiniteOrder_le_primePower.mp hpro)
    have hdvd_int : (q : TauCeti.Supernatural) ∣ intermediateSupernaturalDegree M M' hMM' := by
      rw [TauCeti.Supernatural.coe_prime_dvd_iff]
      intro hzero
      apply hidx_ne
      ext ℓ
      rw [TauCeti.Supernatural.one_apply]
      rcases eq_or_ne ℓ q with rfl | hℓ
      · exact hzero
      · have hle := TauCeti.Supernatural.le_iff.mp hidx_le ℓ
        rw [TauCeti.Supernatural.primePower_apply_of_ne hℓ] at hle
        exact bot_unique hle
    have hmul := subextSupernaturalDegree_mul_intermediateSupernaturalDegree hMM'
    have hdvd_M' : (q : TauCeti.Supernatural) ∣ M'.fixingSubgroup.profiniteIndex := by
      change (q : TauCeti.Supernatural) ∣ subextSupernaturalDegree M'
      rw [hmul]
      exact dvd_mul_of_dvd_right hdvd_int _
    exact (isPrimeToPSubext_iff_not_dvd_profiniteIndex_primes q M').mp hprime' hdvd_M'
  · rintro ⟨hprime, hmax⟩
    let H := M.fixingSubgroup
    have hH_closed : IsClosed (H : Set Gal(L/K)) := InfiniteGalois.fixingSubgroup_isClosed M
    have : CompactSpace H := isCompact_iff_compactSpace.mp hH_closed.isCompact
    obtain ⟨P₀, hP₀⟩ := TauCeti.exists_isProPSylow p H
    let P : Subgroup Gal(L/K) := P₀.map H.subtype
    have hPH : P ≤ H := Subgroup.map_subtype_le P₀
    have hP_closed : IsClosed (P : Set Gal(L/K)) := by
      have himg : (P : Set Gal(L/K)) = Subtype.val '' (P₀ : Set H) := by ext x; simp [P]
      rw [himg]
      exact (hP₀.isClosed.isCompact.image continuous_subtype_val).isClosed
    let M' : IntermediateField K L := IntermediateField.fixedField P
    have hM'_fix : M'.fixingSubgroup = P := InfiniteGalois.fixingSubgroup_fixedField ⟨P, hP_closed⟩
    have hMM' : M ≤ M' := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M]
      exact IntermediateField.fixedField_antitone hPH
    have hP_sub : P.subgroupOf H = P₀ :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective P₀
    have htower := profiniteIndex_tower_mul hPH hH_closed
    rw [hP_sub] at htower
    have hnd_H : ¬ (q : TauCeti.Supernatural) ∣ H.profiniteIndex :=
      (isPrimeToPSubext_iff_not_dvd_profiniteIndex_primes q M).mp hprime
    have hnd_P₀ : ¬ (q : TauCeti.Supernatural) ∣ P₀.profiniteIndex :=
      ((TauCeti.isProPSylow_iff_isClosed_and_isProP_and_not_dvd_profiniteIndex q).mp hP₀).2.2
    have hnd_P : ¬ (q : TauCeti.Supernatural) ∣ M'.fixingSubgroup.profiniteIndex := by
      rw [hM'_fix, htower, TauCeti.Supernatural.coe_prime_dvd_iff, not_not,
        TauCeti.Supernatural.mul_apply]
      rw [TauCeti.Supernatural.coe_prime_dvd_iff, not_not] at hnd_H hnd_P₀
      rw [hnd_H, hnd_P₀, add_zero]
    have hprime' : IsPrimeToPSubext p M' :=
      (isPrimeToPSubext_iff_not_dvd_profiniteIndex_primes q M').mpr hnd_P
    have hP_eq_H : P = H := by rw [← hM'_fix, hmax M' hMM' hprime']
    have hP₀_top : P₀ = ⊤ := by rw [← hP_sub, hP_eq_H, Subgroup.subgroupOf_self]
    have hH_pro : TauCeti.IsProP p H := by
      have htop_pro : TauCeti.IsProP p (⊤ : Subgroup H) := hP₀_top ▸ hP₀.isProP
      exact (TauCeti.isProP_congr (subgroupTopContinuousMulEquiv H)).mp htop_pro
    exact (isProPSylow_fixingSubgroup_iff_isProPSubext_and_isPrimeToPSubext p M).mpr
      ⟨hH_pro, hprime⟩

/-- Characterization of maximal prime-to-`p` subextensions: `M` is maximal prime-to-`p` in
`L/K` if and only if `Gal(L/M)` is pro-`p` and `M/K` has prime-to-`p` supernatural degree. -/
theorem isMaximalPrimeToPSubext_iff_isProP_gal_and_primeToP_degree
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime] (M : IntermediateField K L) :
    IsMaximalPrimeToPSubext p M ↔
      TauCeti.IsProP p Gal(L/M) ∧
        ¬ TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ 1 ∣ subextSupernaturalDegree M := by
  rw [← isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext,
    isProPSylow_fixingSubgroup_iff_isProPSubext_and_isPrimeToPSubext,
    isProPSubext_iff_isProP_gal, isPrimeToPSubext_iff_not_dvd_subextSupernaturalDegree]

/-- The fixed field of any Sylow pro-`p` subgroup of `Gal(L/K)` is a maximal prime-to-`p`
subextension of `L/K`. -/
theorem fixedField_isProPSylow_isMaximalPrimeToPSubext
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {p : ℕ} [Fact p.Prime] {P : Subgroup Gal(L/K)} (hP : TauCeti.IsProPSylow p P) :
    IsMaximalPrimeToPSubext p (IntermediateField.fixedField P) := by
  have hfix : (IntermediateField.fixedField P).fixingSubgroup = P :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨P, hP.isClosed⟩
  rw [← isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext, hfix]
  exact hP

/-- Every Galois extension `L/K` admits a maximal prime-to-`p` subextension for every prime `p`. -/
theorem exists_isMaximalPrimeToPSubext
    (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    ∃ M : IntermediateField K L, IsMaximalPrimeToPSubext p M := by
  obtain ⟨P, hP⟩ := TauCeti.exists_isProPSylow p Gal(L/K)
  exact ⟨IntermediateField.fixedField P, fixedField_isProPSylow_isMaximalPrimeToPSubext hP⟩

/-- Any two maximal prime-to-`p` subextensions of `L/K` are conjugate under `Gal(L/K)`. -/
theorem isMaximalPrimeToPSubext_conjugate
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {p : ℕ} [Fact p.Prime] {M₁ M₂ : IntermediateField K L}
    (h₁ : IsMaximalPrimeToPSubext p M₁) (h₂ : IsMaximalPrimeToPSubext p M₂) :
    ∃ σ : Gal(L/K), M₁.map σ.toAlgHom = M₂ := by
  have hP₁ : TauCeti.IsProPSylow p M₁.fixingSubgroup :=
    (isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext p M₁).mpr h₁
  have hP₂ : TauCeti.IsProPSylow p M₂.fixingSubgroup :=
    (isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext p M₂).mpr h₂
  obtain ⟨σ, hconj⟩ := hP₁.exists_map_conj_eq hP₂
  refine ⟨σ, ?_⟩
  have hfix := Subgroup.fixedField_map_conj M₁.fixingSubgroup σ
  have hconj' : Subgroup.map (↑(MulAut.conj σ)) M₁.fixingSubgroup = M₂.fixingSubgroup := hconj
  rw [hconj', InfiniteGalois.fixedField_fixingSubgroup,
    InfiniteGalois.fixedField_fixingSubgroup] at hfix
  exact hfix.symm

/-- Full Galois-theoretic Sylow characterization theorem: equivalence with pro-`p` co-Galois and
prime-to-`p` degree, equivalence with maximal prime-to-`p` subextensions, existence, and
`Gal(L/K)`-conjugacy. -/
theorem isProPSylow_fixingSubgroup_iff_maximal_primeToPSubext
    (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    (∀ M : IntermediateField K L,
      TauCeti.IsProPSylow p M.fixingSubgroup ↔ IsProPSubext p M ∧ IsPrimeToPSubext p M) ∧
    (∀ M : IntermediateField K L,
      TauCeti.IsProPSylow p M.fixingSubgroup ↔
        IsPrimeToPSubext p M ∧
          ∀ M' : IntermediateField K L, M ≤ M' → IsPrimeToPSubext p M' → M' = M) ∧
    (∃ M : IntermediateField K L,
      IsPrimeToPSubext p M ∧
        ∀ M' : IntermediateField K L, M ≤ M' → IsPrimeToPSubext p M' → M' = M) ∧
    (∀ M₁ M₂ : IntermediateField K L,
      (IsPrimeToPSubext p M₁ ∧
        ∀ M' : IntermediateField K L, M₁ ≤ M' → IsPrimeToPSubext p M' → M' = M₁) →
      (IsPrimeToPSubext p M₂ ∧
        ∀ M' : IntermediateField K L, M₂ ≤ M' → IsPrimeToPSubext p M' → M' = M₂) →
      ∃ σ : Gal(L/K), M₁.map σ.toAlgHom = M₂) :=
  ⟨fun M ↦ isProPSylow_fixingSubgroup_iff_isProPSubext_and_isPrimeToPSubext p M,
   fun M ↦ (isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext p M).trans
     (isMaximalPrimeToPSubext_def p M),
   exists_isMaximalPrimeToPSubext p K L,
   fun _ _ h₁ h₂ ↦ isMaximalPrimeToPSubext_conjugate h₁ h₂⟩

/-- A maximal prime-to-`p` subextension `M` of `L/K` is unique if and only if `M/K` is Galois. -/
theorem isMaximalPrimeToPSubext_unique_iff_isGalois
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {p : ℕ} [Fact p.Prime] {M : IntermediateField K L} (hM : IsMaximalPrimeToPSubext p M) :
    IsGalois K M ↔ ∀ M' : IntermediateField K L, IsMaximalPrimeToPSubext p M' → M' = M := by
  have hP : TauCeti.IsProPSylow p M.fixingSubgroup :=
    (isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext p M).mpr hM
  rw [← InfiniteGalois.normal_iff_isGalois M, isProPSylow_normal_iff_unique hP]
  constructor
  · intro huniq M' hM'
    have hP' : TauCeti.IsProPSylow p M'.fixingSubgroup :=
      (isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext p M').mpr hM'
    have heq := huniq M'.fixingSubgroup hP'
    rw [← InfiniteGalois.fixedField_fixingSubgroup M',
      ← InfiniteGalois.fixedField_fixingSubgroup M, heq]
  · intro huniq Q hQ
    have heq := huniq _ (fixedField_isProPSylow_isMaximalPrimeToPSubext hQ)
    have hfix : (IntermediateField.fixedField Q).fixingSubgroup = Q :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨Q, hQ.isClosed⟩
    rw [← hfix, heq]

end MaximalPrimeToPSubextensions

/-! ### 5. Non-Vacuity and Concrete Witnesses -/

section ConcreteWitnesses

private lemma ofNat_prime_eq_primePower (q : Nat.Primes) :
    TauCeti.Supernatural.ofNat ⟨q.1, q.prop.pos⟩ = TauCeti.Supernatural.primePower q 1 := by
  let n : ℕ+ := ⟨q.1, q.prop.pos⟩
  change TauCeti.Supernatural.ofNat n = TauCeti.Supernatural.primePower q 1
  ext ℓ
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  rw [TauCeti.Supernatural.ofNat_apply]
  rcases eq_or_ne ℓ q with rfl | h
  · have hnv : (n : ℕ) = ℓ.1 := rfl
    rw [hnv, TauCeti.Supernatural.primePower_apply_self]
    simp [Nat.padicValNat_def, Nat.multiplicity_self ℓ.prop.one_lt]
  · rw [TauCeti.Supernatural.primePower_apply_of_ne h]
    have hnd : ¬ (ℓ : ℕ) ∣ (n : ℕ) := fun hdvd ↦ h (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq ℓ.prop q.prop).mp hdvd))
    simp [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnd]

private lemma primaryPart_mul_primes (p q : Nat.Primes) (hne : p ≠ q) :
    TauCeti.Supernatural.primaryPart p
        (TauCeti.Supernatural.primePower p 1 * TauCeti.Supernatural.primePower q 1) =
      TauCeti.Supernatural.primePower p 1 := by
  ext ℓ
  rcases eq_or_ne ℓ p with rfl | hℓ
  · rw [TauCeti.Supernatural.primaryPart_apply_self, TauCeti.Supernatural.mul_apply,
      TauCeti.Supernatural.primePower_apply_of_ne hne, add_zero]
  · rw [TauCeti.Supernatural.primaryPart_apply_of_ne hℓ,
      TauCeti.Supernatural.primePower_apply_of_ne hℓ]

private lemma primeToPart_mul_primes (p q : Nat.Primes) (hne : p ≠ q) :
    TauCeti.Supernatural.primeToPart p
        (TauCeti.Supernatural.primePower p 1 * TauCeti.Supernatural.primePower q 1) =
      TauCeti.Supernatural.primePower q 1 := by
  ext ℓ
  rcases eq_or_ne ℓ p with rfl | hℓ
  · rw [TauCeti.Supernatural.primeToPart_apply_self,
      TauCeti.Supernatural.primePower_apply_of_ne hne]
  · rw [TauCeti.Supernatural.primeToPart_apply_of_ne hℓ, TauCeti.Supernatural.mul_apply,
      TauCeti.Supernatural.primePower_apply_of_ne hℓ, zero_add]

private lemma ofNat_six_eq_primePower_mul (p₂ p₃ : Nat.Primes) (h2 : p₂.1 = 2) (h3 : p₃.1 = 3) :
    TauCeti.Supernatural.ofNat 6 =
      TauCeti.Supernatural.primePower p₂ 1 * TauCeti.Supernatural.primePower p₃ 1 := by
  have h2' : TauCeti.Supernatural.ofNat 2 = TauCeti.Supernatural.primePower p₂ 1 := by
    rw [← ofNat_prime_eq_primePower p₂]
    exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext h2.symm)
  have h3' : TauCeti.Supernatural.ofNat 3 = TauCeti.Supernatural.primePower p₃ 1 := by
    rw [← ofNat_prime_eq_primePower p₃]
    exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext h3.symm)
  have h6 : (6 : ℕ+) = 2 * 3 := by decide
  rw [h6, TauCeti.Supernatural.ofNat_mul, h2', h3']

/-- Concrete witness on `Gal(ℂ/ℝ)`: supernatural degree `2`, `2`-Sylow subgroup `⊤`, `3`-Sylow
subgroup `⊥`, maximal prime-to-`2` subextension `⊥` (`ℝ`), and maximal prime-to-`3` subextension
`⊤` (`ℂ`). -/
theorem witness_galoisRealComplex_sylow_and_primeToP :
    galoisSupernaturalDegree ℝ ℂ = TauCeti.Supernatural.ofNat 2 ∧
      TauCeti.IsProPSylow 2 (⊤ : Subgroup Gal(ℂ/ℝ)) ∧
      TauCeti.IsProPSylow 3 (⊥ : Subgroup Gal(ℂ/ℝ)) ∧
      IsMaximalPrimeToPSubext 2 (⊥ : IntermediateField ℝ ℂ) ∧
      IsMaximalPrimeToPSubext 3 (⊤ : IntermediateField ℝ ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  have h23 : p₃ ≠ p₂ := fun h ↦ by cases congrArg Subtype.val h
  have hdeg : galoisSupernaturalDegree ℝ ℂ = TauCeti.Supernatural.ofNat 2 := by
    rw [galoisSupernaturalDegree_eq_ofNat_finrank]
    exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext Complex.finrank_real_complex)
  have h2pp : TauCeti.Supernatural.ofNat 2 = TauCeti.Supernatural.primePower p₂ 1 :=
    ofNat_prime_eq_primePower p₂
  have hsyl2 : TauCeti.IsProPSylow 2 (⊤ : Subgroup Gal(ℂ/ℝ)) := by
    refine (TauCeti.isProP_iff_profiniteOrder_le_primePower.mpr ?_).isProPSylow_top
    change TauCeti.profiniteOrder Gal(ℂ/ℝ) ≤ TauCeti.Supernatural.primePower p₂ ⊤
    rw [← galoisSupernaturalDegree_def, hdeg, h2pp]
    exact (TauCeti.Supernatural.primePower_le_primePower_iff p₂).mpr le_top
  have hsyl3 : TauCeti.IsProPSylow 3 (⊥ : Subgroup Gal(ℂ/ℝ)) := by
    refine (TauCeti.isProPSylow_bot_iff p₃).mpr ?_
    rw [← galoisSupernaturalDegree_def, hdeg, h2pp]
    exact TauCeti.Supernatural.primePower_apply_of_ne h23 _
  have hmax2 : IsMaximalPrimeToPSubext 2 (⊥ : IntermediateField ℝ ℂ) := by
    rwa [← isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext,
      IntermediateField.fixingSubgroup_bot]
  have hmax3 : IsMaximalPrimeToPSubext 3 (⊤ : IntermediateField ℝ ℂ) := by
    rwa [← isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext,
      IntermediateField.fixingSubgroup_top]
  exact ⟨hdeg, hsyl2, hsyl3, hmax2, hmax3⟩

private lemma galoisField_2_6_sylow_witness_aux
    (p q : Nat.Primes) [Fact p.1.Prime] (hne : p ≠ q)
    (hdeg : galoisSupernaturalDegree (ZMod 2) (GaloisField 2 6) =
      TauCeti.Supernatural.primePower p 1 * TauCeti.Supernatural.primePower q 1) :
    ∃ M : IntermediateField (ZMod 2) (GaloisField 2 6),
      IsMaximalPrimeToPSubext p.1 M ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        Module.finrank (ZMod 2) M = q.1 ∧
        subextSupernaturalDegree M = TauCeti.Supernatural.ofNat ⟨q.1, q.prop.pos⟩ ∧
        galoisSupernaturalDegree M (GaloisField 2 6) =
          TauCeti.Supernatural.ofNat ⟨p.1, p.prop.pos⟩ ∧
        galoisSupernaturalDegree (ZMod 2) (GaloisField 2 6) =
          subextSupernaturalDegree M * galoisSupernaturalDegree M (GaloisField 2 6) := by
  obtain ⟨M, hM⟩ := exists_isMaximalPrimeToPSubext p.1 (ZMod 2) (GaloisField 2 6)
  have hP := (isProPSylow_fixingSubgroup_iff_isMaximalPrimeToPSubext p.1 M).mpr hM
  have hsub : subextSupernaturalDegree M = TauCeti.Supernatural.ofNat ⟨q.1, q.prop.pos⟩ := by
    rw [subextSupernaturalDegree_def, isProPSylow_profiniteIndex_eq hP,
      ← galoisSupernaturalDegree_def, hdeg]
    exact (primeToPart_mul_primes p q hne).trans (ofNat_prime_eq_primePower q).symm
  have hgal : galoisSupernaturalDegree M (GaloisField 2 6) =
      TauCeti.Supernatural.ofNat ⟨p.1, p.prop.pos⟩ := by
    rw [galoisSupernaturalDegree_def,
      ← TauCeti.profiniteOrder_congr (krullFixingSubgroupContinuousMulEquiv M),
      isProPSylow_profiniteOrder_eq hP, ← galoisSupernaturalDegree_def, hdeg]
    exact (primaryPart_mul_primes p q hne).trans (ofNat_prime_eq_primePower p).symm
  have hfin : Module.finrank (ZMod 2) M = q.1 := by
    have h1 := subextSupernaturalDegree_eq_ofNat_finrank M
    rw [hsub] at h1
    exact congrArg PNat.val (TauCeti.Supernatural.ofNat_injective h1).symm
  have hne_bot : M ≠ ⊥ := fun h ↦ by
    rw [h, IntermediateField.finrank_bot] at hfin
    exact q.prop.ne_one hfin.symm
  have hne_top : M ≠ ⊤ := fun h ↦ by
    rw [h, IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      GaloisField.finrank 2 (by decide)] at hfin
    have hq6 : q.1 = 6 := hfin.symm
    exact absurd (hq6 ▸ q.prop) (by decide)
  exact ⟨M, hM, hne_bot, hne_top, hfin, hsub, hgal, galoisSupernaturalDegree_eq_subext_mul_galois M⟩

/-- Concrete witness on the finite extension `GaloisField 2 6 / ZMod 2` of degree `6 = 2 * 3`:
nontrivial `2`-Sylow fixed field `M₂` of degree `3` and `3`-Sylow fixed field `M₃` of degree `2`,
verifying supernatural Lagrange multiplicativity `6 = 3 * 2 = 2 * 3`. -/
theorem witness_galoisField_2_6_sylow_lagrange :
    galoisSupernaturalDegree (ZMod 2) (GaloisField 2 6) = TauCeti.Supernatural.ofNat 6 ∧
      (∃ M₂ : IntermediateField (ZMod 2) (GaloisField 2 6),
        IsMaximalPrimeToPSubext 2 M₂ ∧ M₂ ≠ ⊥ ∧ M₂ ≠ ⊤ ∧
          Module.finrank (ZMod 2) M₂ = 3 ∧
          subextSupernaturalDegree M₂ = TauCeti.Supernatural.ofNat 3 ∧
          galoisSupernaturalDegree M₂ (GaloisField 2 6) = TauCeti.Supernatural.ofNat 2 ∧
          galoisSupernaturalDegree (ZMod 2) (GaloisField 2 6) =
            subextSupernaturalDegree M₂ * galoisSupernaturalDegree M₂ (GaloisField 2 6)) ∧
      (∃ M₃ : IntermediateField (ZMod 2) (GaloisField 2 6),
        IsMaximalPrimeToPSubext 3 M₃ ∧ M₃ ≠ ⊥ ∧ M₃ ≠ ⊤ ∧
          Module.finrank (ZMod 2) M₃ = 2 ∧
          subextSupernaturalDegree M₃ = TauCeti.Supernatural.ofNat 2 ∧
          galoisSupernaturalDegree M₃ (GaloisField 2 6) = TauCeti.Supernatural.ofNat 3 ∧
          galoisSupernaturalDegree (ZMod 2) (GaloisField 2 6) =
            subextSupernaturalDegree M₃ * galoisSupernaturalDegree M₃ (GaloisField 2 6)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  have h23 : p₂ ≠ p₃ := fun h ↦ by cases congrArg Subtype.val h
  have h6 := ofNat_six_eq_primePower_mul p₂ p₃ rfl rfl
  have hdeg : galoisSupernaturalDegree (ZMod 2) (GaloisField 2 6) =
      TauCeti.Supernatural.ofNat 6 := by
    rw [galoisSupernaturalDegree_eq_ofNat_finrank]
    exact congrArg TauCeti.Supernatural.ofNat (Subtype.ext (GaloisField.finrank 2 (by decide)))
  exact ⟨hdeg, galoisField_2_6_sylow_witness_aux p₂ p₃ h23 (hdeg.trans h6),
    galoisField_2_6_sylow_witness_aux p₃ p₂ h23.symm (hdeg.trans (h6.trans (mul_comm _ _)))⟩

/-- Concrete profinite witness on the `p`-adic integers `Multiplicative ℤ_[p]`:
supernatural order `p^∞`, open level subgroups `padicIntLevel p m` with natural index `p^m`,
trivial subgroup `⊥` closed with non-natural supernatural index `p^∞` (hence not open), and
Sylow subgroups `⊤` (for `p`) and `⊥` (for `q ≠ p`). -/
theorem witness_padicInt_supernaturalIndex_open_vs_closed
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    TauCeti.profiniteOrder (Multiplicative ℤ_[p]) =
        TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ ⊤ ∧
      (TauCeti.padicIntLevel p m).toSubgroup.profiniteIndex =
        TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ m ∧
      TauCeti.Supernatural.IsNatural (TauCeti.padicIntLevel p m).toSubgroup.profiniteIndex ∧
      (⊥ : Subgroup (Multiplicative ℤ_[p])).profiniteIndex =
        TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ ⊤ ∧
      ¬ TauCeti.Supernatural.IsNatural
        (⊥ : Subgroup (Multiplicative ℤ_[p])).profiniteIndex ∧
      (IsClosed ((⊥ : Subgroup (Multiplicative ℤ_[p])) : Set (Multiplicative ℤ_[p])) ∧
        ¬ IsOpen ((⊥ : Subgroup (Multiplicative ℤ_[p])) : Set (Multiplicative ℤ_[p]))) ∧
      TauCeti.IsProPSylow p (⊤ : Subgroup (Multiplicative ℤ_[p])) ∧
      (∀ q : ℕ, [Fact q.Prime] → q ≠ p →
        TauCeti.IsProPSylow q (⊥ : Subgroup (Multiplicative ℤ_[p]))) := by
  have hord : TauCeti.profiniteOrder (Multiplicative ℤ_[p]) =
      TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ ⊤ :=
    TauCeti.profiniteOrder_multiplicative_padicInt p
  have hlevel_idx : (TauCeti.padicIntLevel p m).toSubgroup.profiniteIndex =
      TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ m :=
    Subgroup.profiniteIndex_eq_primePower (TauCeti.padicIntLevel p m).toOpenSubgroup.isOpen'
      (TauCeti.index_padicIntLevel p m)
  have hlevel_nat : TauCeti.Supernatural.IsNatural
      (TauCeti.padicIntLevel p m).toSubgroup.profiniteIndex := by
    rw [OpenSubgroup.profiniteIndex_eq_ofNat_index (TauCeti.padicIntLevel p m).toOpenSubgroup]
    exact TauCeti.Supernatural.isNatural_ofNat _
  have hbot_idx : (⊥ : Subgroup (Multiplicative ℤ_[p])).profiniteIndex =
      TauCeti.Supernatural.primePower ⟨p, Fact.out⟩ ⊤ := by
    have hlag := profiniteOrder_lagrange_mul (⊥ : Subgroup (Multiplicative ℤ_[p]))
    have hbot_ord : TauCeti.profiniteOrder (⊥ : Subgroup (Multiplicative ℤ_[p])) = 1 :=
      TauCeti.Supernatural.one_eq_bot ▸ (TauCeti.profiniteOrder_eq_bot_iff _).mpr inferInstance
    rw [hlag, hbot_ord, mul_one] at hord; exact hord
  have hbot_not_nat :
      ¬ TauCeti.Supernatural.IsNatural (⊥ : Subgroup (Multiplicative ℤ_[p])).profiniteIndex := by
    rw [hbot_idx]; exact TauCeti.Supernatural.not_isNatural_primePower_top ⟨p, Fact.out⟩
  have hbot_closed :
      IsClosed ((⊥ : Subgroup (Multiplicative ℤ_[p])) : Set (Multiplicative ℤ_[p])) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  have hbot_not_open :
      ¬ IsOpen ((⊥ : Subgroup (Multiplicative ℤ_[p])) : Set (Multiplicative ℤ_[p])) := fun ho ↦
    hbot_not_nat ((Subgroup.isOpen_iff_isClosed_and_isNatural_profiniteIndex _).mp ho).2
  have hsyl_q : ∀ q : ℕ, [Fact q.Prime] → q ≠ p →
      TauCeti.IsProPSylow q (⊥ : Subgroup (Multiplicative ℤ_[p])) := by
    intro q hq hqp
    have hq' : (⟨q, hq.out⟩ : Nat.Primes) ≠ ⟨p, Fact.out⟩ := fun h ↦ hqp (congrArg Subtype.val h)
    refine (TauCeti.isProPSylow_bot_iff ⟨q, hq.out⟩).mpr ?_
    rw [hord, TauCeti.Supernatural.primePower_apply_of_ne hq']
  exact ⟨hord, hlevel_idx, hlevel_nat, hbot_idx, hbot_not_nat, ⟨hbot_closed, hbot_not_open⟩,
    (TauCeti.isProP_multiplicative_padicInt p).isProPSylow_top, hsyl_q⟩

/-- Concrete witness on `Multiplicative (ZMod 6)` of order `6 = 2 * 3`: Sylow `2`- and
`3`-subgroups with supernatural orders `2` and `3` and complementary indices `3` and `2`. -/
theorem witness_zmod_six_sylow_lagrange :
    TauCeti.profiniteOrder (Multiplicative (ZMod 6)) = TauCeti.Supernatural.ofNat 6 ∧
      (∃ P₂ : Subgroup (Multiplicative (ZMod 6)), TauCeti.IsProPSylow 2 P₂ ∧
        TauCeti.profiniteOrder P₂ = TauCeti.Supernatural.ofNat 2 ∧
        P₂.profiniteIndex = TauCeti.Supernatural.ofNat 3) ∧
      (∃ P₃ : Subgroup (Multiplicative (ZMod 6)), TauCeti.IsProPSylow 3 P₃ ∧
        TauCeti.profiniteOrder P₃ = TauCeti.Supernatural.ofNat 3 ∧
        P₃.profiniteIndex = TauCeti.Supernatural.ofNat 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  have h23 : p₂ ≠ p₃ := fun h ↦ by cases congrArg Subtype.val h
  have h6 := ofNat_six_eq_primePower_mul p₂ p₃ rfl rfl
  have h2pp := ofNat_prime_eq_primePower p₂
  have h3pp := ofNat_prime_eq_primePower p₃
  have hord : TauCeti.profiniteOrder (Multiplicative (ZMod 6)) =
      TauCeti.Supernatural.ofNat 6 := by
    rw [TauCeti.profiniteOrder_eq_of_finite]
    exact congrArg TauCeti.Supernatural.ofNat
      (Subtype.ext ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 6)))
  obtain ⟨P₂, hP₂⟩ := TauCeti.exists_isProPSylow 2 (Multiplicative (ZMod 6))
  obtain ⟨P₃, hP₃⟩ := TauCeti.exists_isProPSylow 3 (Multiplicative (ZMod 6))
  refine ⟨hord, ⟨P₂, hP₂,
    by rw [isProPSylow_profiniteOrder_eq hP₂, hord, h6];
       exact (primaryPart_mul_primes p₂ p₃ h23).trans h2pp.symm,
    by rw [isProPSylow_profiniteIndex_eq hP₂, hord, h6];
       exact (primeToPart_mul_primes p₂ p₃ h23).trans h3pp.symm⟩,
    ⟨P₃, hP₃,
    by rw [isProPSylow_profiniteOrder_eq hP₃, hord, h6, mul_comm];
       exact (primaryPart_mul_primes p₃ p₂ h23.symm).trans h3pp.symm,
    by rw [isProPSylow_profiniteIndex_eq hP₃, hord, h6, mul_comm];
       exact (primeToPart_mul_primes p₃ p₂ h23.symm).trans h2pp.symm⟩⟩

end ConcreteWitnesses

end FieldTheory.SchmidWittKrullPfister
