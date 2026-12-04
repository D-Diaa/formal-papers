module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.FieldTheory.Kummer.Degree

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.FieldTheory.Galois.Profinite

/-!
# Krull Topology, Closed Subgroup Correspondence, and Non-Closed Finite-Index Subgroups

This module develops the topological and lattice-theoretic structure of infinite Galois groups
under the Krull topology:

1. **Profinite topological group structure and inverse limit identification**: for any Galois
   extension `L/K`, `Gal(L/K)` is compact, Hausdorff, and totally disconnected
   (`krullGalois_compact_t2_totallyDisconnected`), topologically isomorphic to the inverse limit
   `ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor K L)` via
   `krullGaloisContinuousMulEquivLimit`, with explicit projection compatibility and neighborhood
   bases at `1` (`krullTopology_mem_nhds_one_iff_finiteSubextension`,
   `krullTopology_mem_nhds_one_iff_finiteGalois`, `krullTopology_hasBasis_nhds_one`,
   `krullTopology_hasBasis_nhds_one_finiteGalois`, `krullTopology_mem_nhds_iff`).
2. **Topological closure and density**: for an arbitrary subgroup `H : Subgroup Gal(L/K)`,
   `krullTopologicalClosure_eq_fixingSubgroup` identifies `H.topologicalClosure` with
   `(IntermediateField.fixedField H).fixingSubgroup`, characterizing closed subgroups as fixing
   subgroups (`krullIsClosed_iff_eq_fixingSubgroup_fixedField`) and dense subgroups as those
   with trivial fixed field (`krullDense_iff_fixedField_eq_bot`).
3. **Fundamental Galois order isomorphism and lattice operations**: the order-reversing bijection
   `krullClosedSubgroup_orderIso_intermediateField :`
   `(ClosedSubgroup Gal(L/K))ᵒᵈ ≃o IntermediateField K L` with `fixedField` and `fixingSubgroup`
   inversion formulas (`krullFixingSubgroup_fixedField`, `krullFixedField_fixingSubgroup`) and
   join/meet identities (`krullFixingSubgroup_sup`, `krullFixingSubgroup_inf`,
   `krullFixedField_sup`, `krullFixedField_inf_of_isClosed`).
4. **Open subgroups, finite subextensions, and index-degree equality**: open subgroups of
   `Gal(L/K)` coincide with fixing subgroups of finite subextensions
   (`krullOpenSubgroup_iff_finiteSubextension`), equivalently closed subgroups of finite index
   (`krullOpenSubgroup_iff_isClosed_and_finiteIndex`), with
   `krullIndex_fixingSubgroup_eq_finrank : M.fixingSubgroup.index = Module.finrank K M`.
5. **Closed normal subgroups and topological quotient isomorphisms**: for closed normal subgroups
   `H`, `krullQuotientContinuousMulEquivGal` establishes a topological group isomorphism
   `Gal(L/K) ⧸ H.toSubgroup ≃ₜ* Gal(IntermediateField.fixedField H.toSubgroup / K)`, paired with
   `krullGalContinuousMulEquivQuotient` for Galois intermediate fields `M`.
6. **Non-closed subgroups of prime index**: explicit constructions of dense (hence non-closed)
   index-`p` subgroups in `ℕ → Multiplicative (ZMod p)`
   (`krullExists_nonClosedSubgroup_index_prime_piZMod`), pullbacks along continuous surjections
   (`krullExists_nonClosedSubgroup_index_prime_of_continuousSurj`), arbitrary infinite abelian
   Galois extensions of exponent `p`
   (`krullExists_nonClosedSubgroup_index_prime_of_infiniteAbelianExponentPrime`), and the concrete
   infinite multiquadratic extension `TauCeti.kummerField (AlgebraicClosure ℚ) 2 ⊤`
   (`krullExists_infiniteGaloisRat_nonClosedSubgroup_index_two`).
-/

public section

namespace FieldTheory.KummerKrullRadical

open scoped Pointwise Topology

/-! ### 1. Profinite Topological Group Structure and Inverse Limit Identification -/

section ProfiniteLimit

/-- For any Galois extension `L/K`, `Gal(L/K)` is compact under the Krull topology. -/
theorem krullGalois_compactSpace (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] : CompactSpace Gal(L/K) :=
  inferInstance

/-- For any algebraic extension `L/K`, `Gal(L/K)` is Hausdorff under the Krull topology. -/
theorem krullGalois_t2Space (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] : T2Space Gal(L/K) :=
  krullTopology_t2

/-- For any algebraic extension `L/K`, `Gal(L/K)` is totally disconnected under the Krull
topology. -/
theorem krullGalois_totallyDisconnectedSpace (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] : TotallyDisconnectedSpace Gal(L/K) :=
  inferInstance

/-- For any Galois extension `L/K`, `Gal(L/K)` is compact, Hausdorff, and totally disconnected. -/
theorem krullGalois_compact_t2_totallyDisconnected (K L : Type*) [Field K] [Field L]
    [Algebra K L] [IsGalois K L] :
    CompactSpace Gal(L/K) ∧ T2Space Gal(L/K) ∧ TotallyDisconnectedSpace Gal(L/K) :=
  ⟨krullGalois_compactSpace K L, krullGalois_t2Space K L,
    krullGalois_totallyDisconnectedSpace K L⟩

/-- Canonical topological group isomorphism identifying `Gal(L/K)` with the inverse limit of the
finite Galois groups `Gal(E/K)` over finite Galois intermediate fields `E`. -/
noncomputable def krullGaloisContinuousMulEquivLimit
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    Gal(L/K) ≃ₜ*
      ProfiniteGrp.limitConePtAux (InfiniteGalois.asProfiniteGaloisGroupFunctor K L) :=
  InfiniteGalois.continuousMulEquivToLimit K L

/-- Definitional equation for `krullGaloisContinuousMulEquivLimit`. -/
theorem krullGaloisContinuousMulEquivLimit_def
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    krullGaloisContinuousMulEquivLimit K L = InfiniteGalois.continuousMulEquivToLimit K L :=
  (rfl)

/-- Applying `krullGaloisContinuousMulEquivLimit` agrees with `InfiniteGalois.algEquivToLimit`. -/
theorem krullGaloisContinuousMulEquivLimit_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) :
    krullGaloisContinuousMulEquivLimit K L σ = InfiniteGalois.algEquivToLimit K L σ :=
  InfiniteGalois.continuousMulEquivToLimit_apply σ

/-- Projecting `krullGaloisContinuousMulEquivLimit K L σ` to a finite Galois intermediate field
`E` yields the restriction homomorphism `AlgEquiv.restrictNormalHom E.toIntermediateField σ`. -/
@[simp]
theorem krullGaloisContinuousMulEquivLimit_proj
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (E : FiniteGaloisIntermediateField K L) (σ : Gal(L/K)) :
    (let p :
        ProfiniteGrp.limitConePtAux (InfiniteGalois.asProfiniteGaloisGroupFunctor K L) →*
          Gal(E/K) :=
      InfiniteGalois.proj E
    p) (krullGaloisContinuousMulEquivLimit K L σ) =
      AlgEquiv.restrictNormalHom E.toIntermediateField σ := by
  rw [krullGaloisContinuousMulEquivLimit_apply, InfiniteGalois.proj_algEquivToLimit]

/-- Evaluating the inverse of `krullGaloisContinuousMulEquivLimit` on `x ∈ E` recovers the `E`-th
coordinate projection applied to `x`. -/
theorem krullGaloisContinuousMulEquivLimit_symm_apply_of_mem
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (g : ProfiniteGrp.limitConePtAux (InfiniteGalois.asProfiniteGaloisGroupFunctor K L))
    (E : FiniteGaloisIntermediateField K L) {x : L} (hx : x ∈ E.toIntermediateField) :
    ((krullGaloisContinuousMulEquivLimit K L).symm g) x =
      (InfiniteGalois.proj E g ⟨x, hx⟩ : L) := by
  change (InfiniteGalois.limitToAlgEquiv g) x = _
  exact InfiniteGalois.toAlgEquivAux_eq_proj_of_mem g x E hx

/-- Restricting `(krullGaloisContinuousMulEquivLimit K L).symm g` to `E` recovers
`InfiniteGalois.proj E g`. -/
@[simp]
theorem krullGaloisContinuousMulEquivLimit_restrictNormalHom_symm
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (g : ProfiniteGrp.limitConePtAux (InfiniteGalois.asProfiniteGaloisGroupFunctor K L))
    (E : FiniteGaloisIntermediateField K L) :
    AlgEquiv.restrictNormalHom E.toIntermediateField
        ((krullGaloisContinuousMulEquivLimit K L).symm g) =
      InfiniteGalois.proj E g := by
  ext x
  rw [AlgEquiv.restrictNormalHom_apply]
  exact krullGaloisContinuousMulEquivLimit_symm_apply_of_mem g E x.2

/-- Neighborhood characterization of `1 : Gal(L/K)` in terms of fixing subgroups of finite
subextensions. -/
theorem krullTopology_mem_nhds_one_iff_finiteSubextension
    (K L : Type*) [Field K] [Field L] [Algebra K L] (s : Set Gal(L/K)) :
    s ∈ 𝓝 (1 : Gal(L/K)) ↔
      ∃ E : IntermediateField K L,
        FiniteDimensional K E ∧ (E.fixingSubgroup : Set Gal(L/K)) ⊆ s :=
  krullTopology_mem_nhds_one_iff K L s

/-- Neighborhood characterization of `1 : Gal(L/K)` in terms of fixing subgroups of finite Galois
intermediate fields. -/
theorem krullTopology_mem_nhds_one_iff_finiteGalois
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] (s : Set Gal(L/K)) :
    s ∈ 𝓝 (1 : Gal(L/K)) ↔
      ∃ E : FiniteGaloisIntermediateField K L,
        (E.fixingSubgroup : Set Gal(L/K)) ⊆ s :=
  InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois s

/-- Filter basis of `𝓝 (1 : Gal(L/K))` indexed by finite-dimensional intermediate fields. -/
theorem krullTopology_hasBasis_nhds_one
    (K L : Type*) [Field K] [Field L] [Algebra K L] :
    (𝓝 (1 : Gal(L/K))).HasBasis
      (fun E : IntermediateField K L ↦ FiniteDimensional K E)
      (fun E ↦ (E.fixingSubgroup : Set Gal(L/K))) :=
  Filter.hasBasis_iff.mpr (krullTopology_mem_nhds_one_iff K L)

/-- Filter basis of `𝓝 (1 : Gal(L/K))` indexed by finite Galois intermediate fields. -/
theorem krullTopology_hasBasis_nhds_one_finiteGalois
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    (𝓝 (1 : Gal(L/K))).HasBasis
      (fun _ : FiniteGaloisIntermediateField K L ↦ True)
      (fun E ↦ (E.fixingSubgroup : Set Gal(L/K))) :=
  Filter.hasBasis_iff.mpr fun s ↦ by
    simpa using InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois (k := K) (K := L) s

/-- Neighborhood characterization at an arbitrary element `σ : Gal(L/K)` by left cosets of fixing
subgroups of finite Galois intermediate fields. -/
theorem krullTopology_mem_nhds_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) (s : Set Gal(L/K)) :
    s ∈ 𝓝 σ ↔
      ∃ E : FiniteGaloisIntermediateField K L,
        (σ • (E.fixingSubgroup : Set Gal(L/K))) ⊆ s := by
  have hmap : 𝓝 σ = Filter.map (σ * ·) (𝓝 (1 : Gal(L/K))) := by
    simp
  rw [hmap, Filter.mem_map, krullTopology_mem_nhds_one_iff_finiteGalois]
  refine exists_congr fun E ↦ ?_
  rw [← Set.image_subset_iff]
  rfl

end ProfiniteLimit

/-! ### 2. Topological Closure and Density Characterization -/

section TopologicalClosure

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Taking the topological closure of any subgroup `H ≤ Gal(L/K)` does not change its fixed
field: `fixedField H.topologicalClosure = fixedField H`. -/
theorem krullFixedField_topologicalClosure (H : Subgroup Gal(L/K)) :
    IntermediateField.fixedField H.topologicalClosure = IntermediateField.fixedField H := by
  apply le_antisymm
  · exact IntermediateField.fixedField_antitone (Subgroup.le_topologicalClosure H)
  · intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro σ hσ
    have hle : H ≤ MulAction.stabilizer Gal(L/K) x := fun τ hτ ↦ hx τ hτ
    have hclosed : IsClosed (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K)) :=
      OpenSubgroup.isClosed ⟨_, stabilizer_isOpen_of_isIntegral x⟩
    exact Subgroup.topologicalClosure_minimal H hle hclosed hσ

/-- For any (not necessarily closed) subgroup `H : Subgroup Gal(L/K)`, its topological closure is
the fixing subgroup of its fixed field: `H.topologicalClosure = (fixedField H).fixingSubgroup`. -/
theorem krullTopologicalClosure_eq_fixingSubgroup (H : Subgroup Gal(L/K)) :
    H.topologicalClosure = (IntermediateField.fixedField H).fixingSubgroup := by
  let Hbar : ClosedSubgroup Gal(L/K) :=
    ⟨H.topologicalClosure, Subgroup.isClosed_topologicalClosure H⟩
  have h1 : (IntermediateField.fixedField Hbar.toSubgroup).fixingSubgroup = Hbar.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField Hbar
  change (IntermediateField.fixedField H.topologicalClosure).fixingSubgroup =
    H.topologicalClosure at h1
  rw [krullFixedField_topologicalClosure H] at h1
  exact h1.symm

/-- A subgroup `H ≤ Gal(L/K)` is closed in the Krull topology if and only if it equals the fixing
subgroup of its fixed field. -/
theorem krullIsClosed_iff_eq_fixingSubgroup_fixedField (H : Subgroup Gal(L/K)) :
    IsClosed (H : Set Gal(L/K)) ↔ H = (IntermediateField.fixedField H).fixingSubgroup := by
  constructor
  · intro hclosed
    have hcl : H.topologicalClosure = H :=
      SetLike.coe_injective (Subgroup.topologicalClosure_coe.trans hclosed.closure_eq)
    nth_rw 1 [← hcl]
    exact krullTopologicalClosure_eq_fixingSubgroup H
  · intro heq
    rw [heq]
    exact InfiniteGalois.fixingSubgroup_isClosed _

omit [IsGalois K L] in
/-- A subgroup `H ≤ Gal(L/K)` is dense in `Gal(L/K)` if and only if `H.topologicalClosure = ⊤`. -/
theorem krullDense_iff_topologicalClosure_eq_top (H : Subgroup Gal(L/K)) :
    Dense (H : Set Gal(L/K)) ↔ H.topologicalClosure = ⊤ := by
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, ← Subgroup.coe_top,
    SetLike.coe_set_eq]

/-- A subgroup `H ≤ Gal(L/K)` is dense in `Gal(L/K)` if and only if its fixed field is `⊥`. -/
theorem krullDense_iff_fixedField_eq_bot (H : Subgroup Gal(L/K)) :
    Dense (H : Set Gal(L/K)) ↔ IntermediateField.fixedField H = ⊥ := by
  rw [krullDense_iff_topologicalClosure_eq_top, krullTopologicalClosure_eq_fixingSubgroup]
  constructor
  · intro htop
    calc
      IntermediateField.fixedField H
          = IntermediateField.fixedField (IntermediateField.fixedField H).fixingSubgroup :=
            (InfiniteGalois.fixedField_fixingSubgroup _).symm
      _ = IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := by rw [htop]
      _ = ⊥ := InfiniteGalois.fixedField_bot
  · intro hbot
    rw [hbot, IntermediateField.fixingSubgroup_bot]

end TopologicalClosure

/-! ### 3. Fundamental Galois Order Isomorphism and Lattice Operations -/

section OrderIsoAndLattice

/-- The fundamental Galois correspondence as an order-reversing bijection between closed subgroups
of `Gal(L/K)` and intermediate fields of `L/K`. -/
@[nolint defsWithUnderscore]
noncomputable def krullClosedSubgroup_orderIso_intermediateField
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    (ClosedSubgroup Gal(L/K))ᵒᵈ ≃o IntermediateField K L :=
  (InfiniteGalois.IntermediateFieldEquivClosedSubgroup (k := K) (K := L)).symm

/-- Definitional equation for `krullClosedSubgroup_orderIso_intermediateField`. -/
theorem krullClosedSubgroup_orderIso_intermediateField_def
    (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    krullClosedSubgroup_orderIso_intermediateField K L =
      (InfiniteGalois.IntermediateFieldEquivClosedSubgroup (k := K) (K := L)).symm :=
  (rfl)

/-- Forward evaluation of `krullClosedSubgroup_orderIso_intermediateField` sends `H` to
`IntermediateField.fixedField (OrderDual.ofDual H).toSubgroup`. -/
@[simp]
theorem krullClosedSubgroup_orderIso_intermediateField_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : (ClosedSubgroup Gal(L/K))ᵒᵈ) :
    krullClosedSubgroup_orderIso_intermediateField K L H =
      IntermediateField.fixedField (OrderDual.ofDual H).toSubgroup :=
  (rfl)

/-- Unwrapping `OrderDual.ofDual` on the inverse of `krullClosedSubgroup_orderIso_intermediateField`
yields `⟨M.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed M⟩`. -/
@[simp]
theorem krullClosedSubgroup_orderIso_intermediateField_symm_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) :
    OrderDual.ofDual ((krullClosedSubgroup_orderIso_intermediateField K L).symm M) =
      ⟨M.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed M⟩ :=
  (rfl)

/-- Underlying subgroup of `(krullClosedSubgroup_orderIso_intermediateField K L).symm M`. -/
theorem krullClosedSubgroup_orderIso_intermediateField_symm_toSubgroup
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) :
    (OrderDual.ofDual ((krullClosedSubgroup_orderIso_intermediateField K L).symm M)).toSubgroup =
      M.fixingSubgroup := by
  simp

/-- Order-reversing property of `fixedField` on closed subgroups. -/
theorem krullClosedSubgroup_orderIso_intermediateField_le_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {H₁ H₂ : ClosedSubgroup Gal(L/K)} :
    IntermediateField.fixedField H₁.toSubgroup ≤ IntermediateField.fixedField H₂.toSubgroup ↔
      H₂ ≤ H₁ :=
  (krullClosedSubgroup_orderIso_intermediateField K L).le_iff_le

/-- For any closed subgroup `H ≤ Gal(L/K)`,
`(fixedField H.toSubgroup).fixingSubgroup = H.toSubgroup`. -/
theorem krullFixingSubgroup_fixedField
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : ClosedSubgroup Gal(L/K)) :
    (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = H.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField H

/-- For any intermediate field `M`, `fixedField M.fixingSubgroup = M`. -/
theorem krullFixedField_fixingSubgroup
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) :
    IntermediateField.fixedField M.fixingSubgroup = M :=
  InfiniteGalois.fixedField_fixingSubgroup M

/-- The fixing subgroup of a compositum `M₁ ⊔ M₂` is
`M₁.fixingSubgroup ⊓ M₂.fixingSubgroup`. -/
theorem krullFixingSubgroup_sup
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (M₁ M₂ : IntermediateField K L) :
    (M₁ ⊔ M₂).fixingSubgroup = M₁.fixingSubgroup ⊓ M₂.fixingSubgroup := by
  apply le_antisymm
  · exact le_inf (IntermediateField.fixingSubgroup_antitone le_sup_left)
      (IntermediateField.fixingSubgroup_antitone le_sup_right)
  · rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact sup_le
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr inf_le_left)
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr inf_le_right)

/-- The fixing subgroup of an indexed supremum `⨆ i, M i` is `⨅ i, (M i).fixingSubgroup`. -/
theorem krullFixingSubgroup_iSup
    {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
    (M : ι → IntermediateField K L) :
    (⨆ i, M i).fixingSubgroup = ⨅ i, (M i).fixingSubgroup := by
  apply le_antisymm
  · exact le_iInf fun i ↦ IntermediateField.fixingSubgroup_antitone (le_iSup M i)
  · rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact iSup_le fun i ↦
      (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr (iInf_le _ i)

/-- The fixed field of a subgroup join `H₁ ⊔ H₂` is
`fixedField H₁ ⊓ fixedField H₂`. -/
theorem krullFixedField_sup
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (H₁ H₂ : Subgroup Gal(L/K)) :
    IntermediateField.fixedField (H₁ ⊔ H₂) =
      IntermediateField.fixedField H₁ ⊓ IntermediateField.fixedField H₂ := by
  apply le_antisymm
  · exact le_inf (IntermediateField.fixedField_antitone le_sup_left)
      (IntermediateField.fixedField_antitone le_sup_right)
  · rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact sup_le
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp inf_le_left)
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp inf_le_right)

/-- The fixed field of an indexed subgroup join `⨆ i, H i` is `⨅ i, fixedField (H i)`. -/
theorem krullFixedField_iSup
    {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
    (H : ι → Subgroup Gal(L/K)) :
    IntermediateField.fixedField (⨆ i, H i) = ⨅ i, IntermediateField.fixedField (H i) := by
  apply le_antisymm
  · exact le_iInf fun i ↦ IntermediateField.fixedField_antitone (le_iSup H i)
  · rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    exact iSup_le fun i ↦
      (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp (iInf_le _ i)

/-- The fixing subgroup of an intersection `M₁ ⊓ M₂` is the topological closure of the join
`M₁.fixingSubgroup ⊔ M₂.fixingSubgroup`. -/
theorem krullFixingSubgroup_inf
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M₁ M₂ : IntermediateField K L) :
    (M₁ ⊓ M₂).fixingSubgroup = (M₁.fixingSubgroup ⊔ M₂.fixingSubgroup).topologicalClosure := by
  rw [krullTopologicalClosure_eq_fixingSubgroup, krullFixedField_sup,
    InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup]

/-- For closed subgroups `H₁, H₂ ≤ Gal(L/K)`, the fixed field of `H₁ ⊓ H₂` is the compositum
`IntermediateField.fixedField H₁ ⊔ IntermediateField.fixedField H₂`. -/
theorem krullFixedField_inf_of_isClosed
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {H₁ H₂ : Subgroup Gal(L/K)}
    (h₁ : IsClosed (H₁ : Set Gal(L/K))) (h₂ : IsClosed (H₂ : Set Gal(L/K))) :
    IntermediateField.fixedField (H₁ ⊓ H₂) =
      IntermediateField.fixedField H₁ ⊔ IntermediateField.fixedField H₂ := by
  have heq₁ : H₁ = (IntermediateField.fixedField H₁).fixingSubgroup :=
    (krullIsClosed_iff_eq_fixingSubgroup_fixedField H₁).mp h₁
  have heq₂ : H₂ = (IntermediateField.fixedField H₂).fixingSubgroup :=
    (krullIsClosed_iff_eq_fixingSubgroup_fixedField H₂).mp h₂
  conv_lhs => rw [heq₁, heq₂, ← krullFixingSubgroup_sup]
  exact InfiniteGalois.fixedField_fixingSubgroup _

/-- For `H₁, H₂ : ClosedSubgroup Gal(L/K)`, the fixed field of `H₁ ⊓ H₂` is the compositum
`IntermediateField.fixedField H₁.toSubgroup ⊔ IntermediateField.fixedField H₂.toSubgroup`. -/
theorem krullFixedField_closedSubgroup_inf
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H₁ H₂ : ClosedSubgroup Gal(L/K)) :
    IntermediateField.fixedField (H₁ ⊓ H₂).toSubgroup =
      IntermediateField.fixedField H₁.toSubgroup ⊔ IntermediateField.fixedField H₂.toSubgroup :=
  krullFixedField_inf_of_isClosed H₁.isClosed' H₂.isClosed'

end OrderIsoAndLattice

/-! ### 4. Open Subgroups, Finite Subextensions, and Index-Degree Equality -/

section OpenSubgroupsAndIndex

private lemma finiteIndex_of_isOpen_of_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {H : Subgroup G} (hH : IsOpen (H : Set G)) : H.FiniteIndex := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  have : CompactSpace (G ⧸ H) := Quotient.compactSpace
  have : Finite (G ⧸ H) := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  exact ⟨Nat.card_pos.ne'⟩

/-- A subgroup `H ≤ Gal(L/K)` is open in the Krull topology if and only if `H = M.fixingSubgroup`
for some finite-dimensional intermediate field `M`. -/
theorem krullOpenSubgroup_iff_finiteSubextension
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : Subgroup Gal(L/K)) :
    IsOpen (H : Set Gal(L/K)) ↔
      ∃ M : IntermediateField K L, FiniteDimensional K M ∧ H = M.fixingSubgroup := by
  constructor
  · intro hopen
    have hclosed : IsClosed (H : Set Gal(L/K)) := OpenSubgroup.isClosed ⟨H, hopen⟩
    have heq : H = (IntermediateField.fixedField H).fixingSubgroup :=
      (krullIsClosed_iff_eq_fixingSubgroup_fixedField H).mp hclosed
    have hopenM : IsOpen ((IntermediateField.fixedField H).fixingSubgroup : Set Gal(L/K)) :=
      heq ▸ hopen
    exact ⟨IntermediateField.fixedField H,
      (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp hopenM, heq⟩
  · rintro ⟨M, hfin, rfl⟩
    exact IntermediateField.fixingSubgroup_isOpen M

/-- A subgroup `H ≤ Gal(L/K)` is open in the Krull topology if and only if it is closed and has
finite index. -/
theorem krullOpenSubgroup_iff_isClosed_and_finiteIndex
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : Subgroup Gal(L/K)) :
    IsOpen (H : Set Gal(L/K)) ↔ IsClosed (H : Set Gal(L/K)) ∧ H.FiniteIndex := by
  refine ⟨fun hopen ↦ ⟨OpenSubgroup.isClosed ⟨H, hopen⟩,
    finiteIndex_of_isOpen_of_compactSpace hopen⟩, ?_⟩
  rintro ⟨hclosed, hfin⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex H hclosed

/-- Index-degree formula: for any intermediate field `M` of a Galois extension `L/K`, the index
`M.fixingSubgroup.index` equals `Module.finrank K M`. -/
theorem krullIndex_fixingSubgroup_eq_finrank
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) :
    M.fixingSubgroup.index = Module.finrank K M := by
  by_cases hfin : FiniteDimensional K M
  · let N : IntermediateField K L := IntermediateField.normalClosure K M L
    have : FiniteDimensional K N := normalClosure.is_finiteDimensional K M L
    have : IsGalois K N := IsGalois.normalClosure K M L
    have hMN : M ≤ N := IntermediateField.le_normalClosure M
    let M' : IntermediateField K N := M.restrict hMN
    let res : Gal(L/K) →* Gal(N/K) := AlgEquiv.restrictNormalHom N
    have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
    have hcomap : M'.fixingSubgroup.comap res = M.fixingSubgroup := by
      ext σ
      simp only [M', Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff, Subtype.forall,
        IntermediateField.mem_restrict]
      constructor
      · intro h x hx
        have h1 := Subtype.ext_iff.mp (h x (hMN hx) hx)
        have h2 : ↑((res σ) ⟨x, hMN hx⟩) = σ x :=
          AlgEquiv.restrictNormal_commutes σ N ⟨x, hMN hx⟩
        exact h2.symm.trans h1
      · intro h x hxN hxM
        apply Subtype.ext
        exact (AlgEquiv.restrictNormal_commutes σ N ⟨x, hxN⟩).trans (h x hxM)
    have hidx : M.fixingSubgroup.index = M'.fixingSubgroup.index := by
      rw [← hcomap, Subgroup.index_comap_of_surjective M'.fixingSubgroup hres_surj]
    have : Finite Gal(N/K) := Finite.of_fintype Gal(N/K)
    have : IsGalois M' N := IsGalois.tower_top_of_isGalois K M' N
    have : FiniteDimensional M' N := FiniteDimensional.right K M' N
    have hcard_fix : Nat.card M'.fixingSubgroup = Module.finrank M' N := by
      rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv M').toEquiv]
      exact IsGalois.card_aut_eq_finrank M' N
    have hmul1 : M'.fixingSubgroup.index * Module.finrank M' N = Module.finrank K N := by
      rw [← hcard_fix, Subgroup.index_mul_card, IsGalois.card_aut_eq_finrank K N]
    have hmul2 : Module.finrank K M' * Module.finrank M' N = Module.finrank K N :=
      Module.finrank_mul_finrank K M' N
    have hidxM' : M'.fixingSubgroup.index = Module.finrank K M' :=
      Nat.eq_of_mul_eq_mul_right Module.finrank_pos (hmul1.trans hmul2.symm)
    have hdimM : Module.finrank K M' = Module.finrank K M :=
      (IntermediateField.restrictAlgEquiv hMN).symm.toLinearEquiv.finrank_eq
    exact hidx.trans (hidxM'.trans hdimM)
  · rw [Module.finrank_of_infinite_dimensional hfin]
    by_contra hne
    have : M.fixingSubgroup.FiniteIndex := ⟨hne⟩
    have hopen : IsOpen (M.fixingSubgroup : Set Gal(L/K)) :=
      (krullOpenSubgroup_iff_isClosed_and_finiteIndex M.fixingSubgroup).mpr
        ⟨InfiniteGalois.fixingSubgroup_isClosed M, ‹_›⟩
    exact hfin ((InfiniteGalois.isOpen_iff_finite M).mp hopen)

/-- For any open subgroup `H ≤ Gal(L/K)`,
`H.index = Module.finrank K (IntermediateField.fixedField H)`. -/
theorem krullIndex_eq_finrank_fixedField_of_isOpen
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {H : Subgroup Gal(L/K)} (hopen : IsOpen (H : Set Gal(L/K))) :
    H.index = Module.finrank K (IntermediateField.fixedField H) := by
  have heq : H = (IntermediateField.fixedField H).fixingSubgroup :=
    (krullIsClosed_iff_eq_fixingSubgroup_fixedField H).mp (OpenSubgroup.isClosed ⟨H, hopen⟩)
  conv_lhs => rw [heq]
  exact krullIndex_fixingSubgroup_eq_finrank (IntermediateField.fixedField H)

end OpenSubgroupsAndIndex

/-! ### 5. Closed Normal Subgroups and Topological Group Quotient Isomorphisms -/

section QuotientIsomorphism

/-- A closed subgroup `H : ClosedSubgroup Gal(L/K)` is normal if and only if its fixed field
`IntermediateField.fixedField H.toSubgroup` is Galois over `K`. -/
theorem krullClosedNormalSubgroup_iff_isGalois
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : ClosedSubgroup Gal(L/K)) :
    H.toSubgroup.Normal ↔ IsGalois K (IntermediateField.fixedField H.toSubgroup) := by
  rw [← InfiniteGalois.normal_iff_isGalois (IntermediateField.fixedField H.toSubgroup),
    InfiniteGalois.fixingSubgroup_fixedField H]

/-- For a closed normal subgroup `H : ClosedSubgroup Gal(L/K)`, the quotient group
`Gal(L/K) ⧸ H.toSubgroup` is topologically isomorphic to
`Gal(IntermediateField.fixedField H.toSubgroup / K)`. -/
noncomputable def krullQuotientContinuousMulEquivGal
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : ClosedSubgroup Gal(L/K)) [H.toSubgroup.Normal] :
    Gal(L/K) ⧸ H.toSubgroup ≃ₜ* Gal(IntermediateField.fixedField H.toSubgroup / K) :=
  let _ : IsGalois K (IntermediateField.fixedField H.toSubgroup) :=
    (krullClosedNormalSubgroup_iff_isGalois H).mp ‹_›
  let e : Gal(L/K) ⧸ H.toSubgroup ≃* Gal(IntermediateField.fixedField H.toSubgroup / K) :=
    InfiniteGalois.normalAutEquivQuotient H
  have hcont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk H.toSubgroup).continuous_iff]
    exact InfiniteGalois.restrictNormalHom_continuous (IntermediateField.fixedField H.toSubgroup)
  have : CompactSpace (Gal(L/K) ⧸ H.toSubgroup) := Quotient.compactSpace
  have : T2Space Gal(IntermediateField.fixedField H.toSubgroup / K) := krullTopology_t2
  { toMulEquiv := e
    continuous_toFun := hcont
    continuous_invFun := (hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_symm }

/-- Underlying `MulEquiv` of `krullQuotientContinuousMulEquivGal`. -/
theorem krullQuotientContinuousMulEquivGal_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : ClosedSubgroup Gal(L/K)) [H.toSubgroup.Normal] :
    (krullQuotientContinuousMulEquivGal H).toMulEquiv =
      InfiniteGalois.normalAutEquivQuotient H := by
  ext
  rfl

/-- Evaluating `krullQuotientContinuousMulEquivGal H` on a coset `σ : Gal(L/K) ⧸ H.toSubgroup`
yields `AlgEquiv.restrictNormalHom (IntermediateField.fixedField H.toSubgroup) σ`. -/
@[simp]
theorem krullQuotientContinuousMulEquivGal_mk
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : ClosedSubgroup Gal(L/K)) [H.toSubgroup.Normal] (σ : Gal(L/K)) :
    krullQuotientContinuousMulEquivGal H (σ : Gal(L/K) ⧸ H.toSubgroup) =
      AlgEquiv.restrictNormalHom (IntermediateField.fixedField H.toSubgroup) σ :=
  InfiniteGalois.normalAutEquivQuotient_apply H σ

/-- Applying the inverse of `krullQuotientContinuousMulEquivGal H` to a restriction
`AlgEquiv.restrictNormalHom (IntermediateField.fixedField H.toSubgroup) σ` yields the coset of
`σ`. -/
@[simp]
theorem krullQuotientContinuousMulEquivGal_symm_restrictNormalHom
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : ClosedSubgroup Gal(L/K)) [H.toSubgroup.Normal] (σ : Gal(L/K)) :
    (krullQuotientContinuousMulEquivGal H).symm
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H.toSubgroup) σ) =
      (σ : Gal(L/K) ⧸ H.toSubgroup) :=
  (krullQuotientContinuousMulEquivGal H).symm_apply_apply (σ : Gal(L/K) ⧸ H.toSubgroup)

/-- For any Galois intermediate field `M` of `L/K`, `Gal(M/K)` is topologically isomorphic to
`Gal(L/K) ⧸ M.fixingSubgroup`. -/
noncomputable def krullGalContinuousMulEquivQuotient
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [IsGalois K M] :
    Gal(M/K) ≃ₜ* Gal(L/K) ⧸ M.fixingSubgroup :=
  let _ : M.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M).mpr ‹_›
  let q : Gal(L/K) ⧸ M.fixingSubgroup ≃* Gal(M/K) :=
    QuotientGroup.liftEquiv M.fixingSubgroup (AlgEquiv.restrictNormalHom_surjective L)
      M.restrictNormalHom_ker.symm
  have hcont : Continuous q := by
    rw [(QuotientGroup.isQuotientMap_mk M.fixingSubgroup).continuous_iff]
    exact InfiniteGalois.restrictNormalHom_continuous M
  have : CompactSpace (Gal(L/K) ⧸ M.fixingSubgroup) := Quotient.compactSpace
  have : T2Space Gal(M/K) := krullTopology_t2
  { toMulEquiv := q.symm
    continuous_toFun := (hcont.homeoOfEquivCompactToT2 (f := q.toEquiv)).continuous_symm
    continuous_invFun := hcont }

/-- Definitional characterization of the inverse of `krullGalContinuousMulEquivQuotient M`. -/
theorem krullGalContinuousMulEquivQuotient_symm_def
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [IsGalois K M] (σ : Gal(L/K)) :
    (krullGalContinuousMulEquivQuotient M).symm (σ : Gal(L/K) ⧸ M.fixingSubgroup) =
      AlgEquiv.restrictNormalHom M σ := by
  ext
  rfl

/-- Applying the inverse of `krullGalContinuousMulEquivQuotient M` to a coset `σ` yields
`AlgEquiv.restrictNormalHom M σ`. -/
@[simp]
theorem krullGalContinuousMulEquivQuotient_symm_mk
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [IsGalois K M] (σ : Gal(L/K)) :
    (krullGalContinuousMulEquivQuotient M).symm (σ : Gal(L/K) ⧸ M.fixingSubgroup) =
      AlgEquiv.restrictNormalHom M σ := by
  ext
  rfl

/-- Applying `krullGalContinuousMulEquivQuotient M` to `AlgEquiv.restrictNormalHom M σ` yields
the coset of `σ` modulo `M.fixingSubgroup`. -/
@[simp]
theorem krullGalContinuousMulEquivQuotient_restrictNormalHom
    {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [IsGalois K M] (σ : Gal(L/K)) :
    krullGalContinuousMulEquivQuotient M (AlgEquiv.restrictNormalHom M σ) =
      (σ : Gal(L/K) ⧸ M.fixingSubgroup) :=
  (krullGalContinuousMulEquivQuotient M).apply_symm_apply (σ : Gal(L/K) ⧸ M.fixingSubgroup)

end QuotientIsomorphism

/-! ### 6. Non-Closed Subgroups of Prime Index in Infinite Galois Extensions -/

section NonClosedSubgroups

private def finSuppZModSubmodule (p : ℕ) [Fact p.Prime] :
    Submodule (ZMod p) (ℕ → ZMod p) where
  carrier := {f | Set.Finite (Function.support f)}
  zero_mem' := by simp
  add_mem' hf hg := (hf.union hg).subset (Function.support_add _ _)
  smul_mem' c f hf := hf.subset fun n hn hfn ↦ hn (by simp [hfn])

private lemma const_one_notMem_finSuppZModSubmodule (p : ℕ) [Fact p.Prime] :
    (fun _ : ℕ ↦ (1 : ZMod p)) ∉ finSuppZModSubmodule p := by
  intro hmem
  have hsupp : Function.support (fun _ : ℕ ↦ (1 : ZMod p)) = Set.univ := by
    ext n
    simp
  change Set.Finite (Function.support (fun _ : ℕ ↦ (1 : ZMod p))) at hmem
  rw [hsupp] at hmem
  exact Set.infinite_univ hmem

/-- For any prime `p`, the profinite elementary abelian `p`-group `ℕ → Multiplicative (ZMod p)`
contains a dense, non-closed subgroup of index `p`. -/
theorem krullExists_nonClosedSubgroup_index_prime_piZMod (p : ℕ) [Fact p.Prime] :
    ∃ H : Subgroup (ℕ → Multiplicative (ZMod p)),
      H.index = p ∧
      ¬ IsClosed (H : Set (ℕ → Multiplicative (ZMod p))) ∧
      H.topologicalClosure = ⊤ := by
  let const1 : ℕ → ZMod p := fun _ ↦ 1
  have hconst1 : const1 ∉ finSuppZModSubmodule p := const_one_notMem_finSuppZModSubmodule p
  obtain ⟨φ, hφ_sub, hφ_one⟩ :=
    LinearMap.exists_extend_of_notMem (p := finSuppZModSubmodule p) 0 hconst1 (1 : ZMod p)
  let ψ : (ℕ → Multiplicative (ZMod p)) →* Multiplicative (ZMod p) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (φ (fun n ↦ Multiplicative.toAdd (g n)))
      map_one' := by
        change Multiplicative.ofAdd (φ 0) = 1
        rw [map_zero, ofAdd_zero]
      map_mul' := fun g₁ g₂ ↦ by
        have hadd : (fun n ↦ Multiplicative.toAdd ((g₁ * g₂) n)) =
            (fun n ↦ Multiplicative.toAdd (g₁ n)) + (fun n ↦ Multiplicative.toAdd (g₂ n)) := by
          ext n
          simp
        rw [hadd, map_add, ofAdd_add] }
  have htop : ψ.ker.topologicalClosure = ⊤ := by
    rw [← SetLike.coe_set_eq, Subgroup.topologicalClosure_coe, Subgroup.coe_top,
      ← dense_iff_closure_eq, dense_iff_inter_open]
    intro U hU ⟨g, hg⟩
    rcases isOpen_pi_iff.mp hU g hg with ⟨s, u, hu, hsub⟩
    let h : ℕ → Multiplicative (ZMod p) := fun n ↦ if n ∈ s then g n else 1
    refine ⟨h, hsub ?_, ?_⟩
    · intro n hn
      dsimp only [h]
      split_ifs with hmem
      · exact (hu n hn).2
      · exact (hmem hn).elim
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      have hfin : (fun n ↦ Multiplicative.toAdd (h n)) ∈ finSuppZModSubmodule p := by
        refine s.finite_toSet.subset fun n hn ↦ ?_
        by_contra hns
        apply hn
        dsimp only [h]
        split_ifs with hmem
        · exact (hns hmem).elim
        · simp
      have h0 : φ (fun n ↦ Multiplicative.toAdd (h n)) = 0 :=
        LinearMap.congr_fun hφ_sub ⟨_, hfin⟩
      change Multiplicative.ofAdd (φ (fun n ↦ Multiplicative.toAdd (h n))) = 1
      rw [h0, ofAdd_zero]
  refine ⟨ψ.ker, ?_, ?_, htop⟩
  · have hsurj : Function.Surjective ψ := by
      intro c
      refine ⟨fun _ ↦ c, ?_⟩
      have hsmul : (fun _ : ℕ ↦ Multiplicative.toAdd c) = Multiplicative.toAdd c • const1 := by
        ext n
        simp [const1]
      change Multiplicative.ofAdd (φ (fun _ ↦ Multiplicative.toAdd c)) = c
      rw [hsmul, map_smul, hφ_one, smul_eq_mul, mul_one, ofAdd_toAdd]
    have heq : ((ℕ → Multiplicative (ZMod p)) ⧸ ψ.ker) ≃* Multiplicative (ZMod p) :=
      QuotientGroup.quotientKerEquivOfSurjective ψ hsurj
    rw [Subgroup.index, Nat.card_congr heq.toEquiv]
    simp
  · intro hclosed
    have hker_top : ψ.ker = ⊤ := by
      calc
        ψ.ker = ψ.ker.topologicalClosure := SetLike.coe_injective (by
          rw [Subgroup.topologicalClosure_coe, hclosed.closure_eq])
        _ = ⊤ := htop
    have hmem : (fun _ : ℕ ↦ Multiplicative.ofAdd (1 : ZMod p)) ∈ ψ.ker := hker_top ▸ trivial
    rw [MonoidHom.mem_ker] at hmem
    have hone : ψ (fun _ : ℕ ↦ Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd 1 := by
      change Multiplicative.ofAdd (φ const1) = Multiplicative.ofAdd 1
      rw [hφ_one]
    rw [hone] at hmem
    exact one_ne_zero (Multiplicative.ofAdd.injective hmem)

/-- Pulling back along any continuous surjective homomorphism
`f : Gal(L/K) →* (ℕ → Multiplicative (ZMod p))` produces a dense, non-closed index-`p` subgroup
of `Gal(L/K)` whose fixed field is `⊥`. -/
theorem krullExists_nonClosedSubgroup_index_prime_of_continuousSurj
    (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (f : Gal(L/K) →* (ℕ → Multiplicative (ZMod p)))
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    ∃ H' : Subgroup Gal(L/K),
      H'.index = p ∧
      ¬ IsClosed (H' : Set Gal(L/K)) ∧
      H'.topologicalClosure = ⊤ ∧
      IntermediateField.fixedField H' = ⊥ := by
  obtain ⟨H, hidx, _, hclosure⟩ := krullExists_nonClosedSubgroup_index_prime_piZMod p
  have hdense : Dense (H : Set (ℕ → Multiplicative (ZMod p))) := by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hclosure]
    rfl
  let H' : Subgroup Gal(L/K) := H.comap f
  have hidx' : H'.index = p := by
    rw [Subgroup.index_comap_of_surjective H hf_surj, hidx]
  have hdense' : Dense (H' : Set Gal(L/K)) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    have hx_nhds : (fun σ ↦ x * σ) ⁻¹' U ∈ 𝓝 (1 : Gal(L/K)) := by
      have hcont_mul : Continuous (fun σ : Gal(L/K) ↦ x * σ) := continuous_const.mul continuous_id
      exact (hU.preimage hcont_mul).mem_nhds (by simpa using hxU)
    rcases (krullTopology_mem_nhds_one_iff_finiteGalois K L _).mp hx_nhds with ⟨E, hEsub⟩
    let N : Subgroup Gal(L/K) := E.fixingSubgroup
    have hN_open : IsOpen (N : Set Gal(L/K)) := IntermediateField.fixingSubgroup_isOpen E.1
    have hN_closed : IsClosed (N : Set Gal(L/K)) := InfiniteGalois.fixingSubgroup_isClosed E.1
    have hN_fin : N.FiniteIndex := finiteIndex_of_isOpen_of_compactSpace hN_open
    let K₀ : Subgroup (ℕ → Multiplicative (ZMod p)) := N.map f
    have hK₀_compact : IsCompact (K₀ : Set (ℕ → Multiplicative (ZMod p))) := by
      simpa [K₀] using hN_closed.isCompact.image hf_cont
    have hK₀_closed : IsClosed (K₀ : Set (ℕ → Multiplicative (ZMod p))) :=
      hK₀_compact.isClosed
    have hK₀_fin : K₀.FiniteIndex := by
      have hsurj_q : Function.Surjective
          (QuotientGroup.map N K₀ f (Subgroup.le_comap_map f N)) := by
        rintro ⟨y⟩
        obtain ⟨σ, rfl⟩ := hf_surj y
        exact ⟨QuotientGroup.mk σ, rfl⟩
      have : Finite (Gal(L/K) ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite ((ℕ → Multiplicative (ZMod p)) ⧸ K₀) :=
        Finite.of_surjective _ hsurj_q
      exact ⟨Nat.card_pos.ne'⟩
    have hK₀_open : IsOpen (K₀ : Set (ℕ → Multiplicative (ZMod p))) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex K₀ hK₀_closed
    let V : Set (ℕ → Multiplicative (ZMod p)) := (f x) • (K₀ : Set (ℕ → Multiplicative (ZMod p)))
    have hV_open : IsOpen V := hK₀_open.leftCoset (f x)
    have hV_ne : V.Nonempty := ⟨f x, 1, K₀.one_mem, mul_one (f x)⟩
    obtain ⟨y, hyV, hyH⟩ := dense_iff_inter_open.mp hdense V hV_open hV_ne
    rcases hyV with ⟨k, ⟨σ, hσN, rfl⟩, rfl⟩
    refine ⟨x * σ, ?_, ?_⟩
    · exact hEsub (show σ ∈ E.fixingSubgroup from hσN)
    · change f (x * σ) ∈ H
      rw [map_mul]
      exact hyH
  have hclosure' : H'.topologicalClosure = ⊤ :=
    (krullDense_iff_topologicalClosure_eq_top H').mp hdense'
  have hfixed' : IntermediateField.fixedField H' = ⊥ :=
    (krullDense_iff_fixedField_eq_bot H').mp hdense'
  have hnotClosed' : ¬ IsClosed (H' : Set Gal(L/K)) := by
    intro hclosed'
    have htop' : H' = ⊤ := by
      calc
        H' = H'.topologicalClosure := SetLike.coe_injective (by
          rw [Subgroup.topologicalClosure_coe, hclosed'.closure_eq])
        _ = ⊤ := hclosure'
    have hH_top : H = ⊤ := by
      calc
        H = H'.map f := (Subgroup.map_comap_eq_self_of_surjective hf_surj H).symm
        _ = (⊤ : Subgroup Gal(L/K)).map f := by rw [htop']
        _ = ⊤ := Subgroup.map_top_of_surjective f hf_surj
    have hidx1 : H.index = 1 := by rw [hH_top, Subgroup.index_top]
    have hp : 1 < p := Fact.out
    omega
  exact ⟨H', hidx', hnotClosed', hclosure', hfixed'⟩

@[ext]
private structure GalElemVec (p : ℕ) (G : Type*) [Group G]
    (hmul : ∀ a b : G, a * b = b * a) (hexp : ∀ g : G, g ^ p = 1) where
  val : G

private instance instAddCommGroupGalElemVec (p : ℕ) (G : Type*) [Group G]
    (hmul : ∀ a b : G, a * b = b * a) (hexp : ∀ g : G, g ^ p = 1) :
    AddCommGroup (GalElemVec p G hmul hexp) where
  add a b := ⟨a.val * b.val⟩
  zero := ⟨1⟩
  neg a := ⟨a.val⁻¹⟩
  sub a b := ⟨a.val * b.val⁻¹⟩
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := GalElemVec.ext (mul_assoc a.val b.val c.val)
  zero_add a := GalElemVec.ext (one_mul a.val)
  add_zero a := GalElemVec.ext (mul_one a.val)
  neg_add_cancel a := GalElemVec.ext (inv_mul_cancel a.val)
  add_comm a b := GalElemVec.ext (hmul a.val b.val)
  nsmul n a := ⟨a.val ^ n⟩
  nsmul_zero a := GalElemVec.ext (pow_zero a.val)
  nsmul_succ n a := GalElemVec.ext (pow_succ a.val n)
  zsmul z a := ⟨a.val ^ z⟩
  zsmul_zero' a := GalElemVec.ext (zpow_zero a.val)
  zsmul_succ' n a := GalElemVec.ext (by
    change a.val ^ ((n + 1 : ℕ) : ℤ) = a.val ^ (n : ℤ) * a.val
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zsmul_neg' n a := GalElemVec.ext (by
    change a.val ^ Int.negSucc n = (a.val ^ ((n + 1 : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])

private instance instModuleGalElemVec (p : ℕ) (G : Type*) [Group G]
    (hmul : ∀ a b : G, a * b = b * a) (hexp : ∀ g : G, g ^ p = 1) :
    Module (ZMod p) (GalElemVec p G hmul hexp) :=
  AddCommGroup.zmodModule fun g ↦ GalElemVec.ext (hexp g.val)

open scoped IsMulCommutative in
private lemma exists_char_of_ne_one_of_exponent_prime
    (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] (hexp : ∀ σ : Gal(L/K), σ ^ p = 1)
    {M : IntermediateField K L} [FiniteDimensional K M]
    {x : L} (hx : x ∉ M) :
    ∃ (E : FiniteGaloisIntermediateField K L)
      (ψ : Gal(L/K) →* Multiplicative (ZMod p)) (σ : Gal(L/K)),
      M ≤ E.toIntermediateField ∧
      Continuous ψ ∧
      E.toIntermediateField.fixingSubgroup ≤ ψ.ker ∧
      σ ∈ M.fixingSubgroup ∧
      ψ σ = Multiplicative.ofAdd 1 := by
  let M₁ : IntermediateField K L := M ⊔ IntermediateField.adjoin K {x}
  have : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional K M₁ := IntermediateField.finiteDimensional_sup M _
  let E : FiniteGaloisIntermediateField K L :=
    { IntermediateField.normalClosure K M₁ L with
      finiteDimensional := normalClosure.is_finiteDimensional K M₁ L
      isGalois := IsGalois.normalClosure K M₁ L }
  have hME : M ≤ E.toIntermediateField :=
    le_trans le_sup_left (IntermediateField.le_normalClosure M₁)
  have hxE : x ∈ E.toIntermediateField :=
    (le_trans le_sup_right (IntermediateField.le_normalClosure M₁))
      (IntermediateField.mem_adjoin_simple_self K x)
  have hx_not_fixed : x ∉ IntermediateField.fixedField M.fixingSubgroup := by
    rwa [InfiniteGalois.fixedField_fixingSubgroup M]
  obtain ⟨σ, hσM, hσx⟩ : ∃ σ : Gal(L/K), σ ∈ M.fixingSubgroup ∧ σ x ≠ x := by
    simpa [IntermediateField.mem_fixedField_iff] using hx_not_fixed
  let res : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E.toIntermediateField
  have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  have hmul_comm : ∀ a b : Gal(E/K), a * b = b * a := by
    intro a b
    obtain ⟨σ₁, rfl⟩ := hres_surj a
    obtain ⟨σ₂, rfl⟩ := hres_surj b
    exact (map_mul res σ₁ σ₂).symm.trans ((congrArg res (mul_comm σ₁ σ₂)).trans
      (map_mul res σ₂ σ₁))
  have hexpE : ∀ g : Gal(E/K), g ^ p = 1 := by
    intro g
    obtain ⟨σ₀, rfl⟩ := hres_surj g
    exact (map_pow res σ₀ p).symm.trans ((congrArg res (hexp σ₀)).trans (map_one res))
  let τ : Gal(E/K) := res σ
  have hτ_ne : (⟨τ⟩ : GalElemVec p Gal(E/K) hmul_comm hexpE) ∉
      (⊥ : Submodule (ZMod p) (GalElemVec p Gal(E/K) hmul_comm hexpE)) := by
    rw [Submodule.mem_bot]
    intro h0
    have hτ1 : τ = 1 := congrArg GalElemVec.val h0
    have h1 : (τ ⟨x, hxE⟩ : L) = σ x :=
      AlgEquiv.restrictNormal_commutes σ E.toIntermediateField ⟨x, hxE⟩
    have h2 : (τ ⟨x, hxE⟩ : L) = x := by rw [hτ1, AlgEquiv.one_apply]
    exact hσx (h1.symm.trans h2)
  obtain ⟨ℓ, _, hℓ1⟩ := LinearMap.exists_extend_of_notMem
    (p := (⊥ : Submodule (ZMod p) (GalElemVec p Gal(E/K) hmul_comm hexpE)))
    0 hτ_ne (1 : ZMod p)
  let χ : Gal(E/K) →* Multiplicative (ZMod p) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ℓ ⟨g⟩)
      map_one' := by
        have h0 : (⟨1⟩ : GalElemVec p Gal(E/K) hmul_comm hexpE) = 0 := rfl
        rw [h0, map_zero, ofAdd_zero]
      map_mul' := fun g₁ g₂ ↦ by
        have hadd : (⟨g₁ * g₂⟩ : GalElemVec p Gal(E/K) hmul_comm hexpE) = ⟨g₁⟩ + ⟨g₂⟩ := rfl
        rw [hadd, map_add, ofAdd_add] }
  let ψ : Gal(L/K) →* Multiplicative (ZMod p) := χ.comp res
  refine ⟨E, ψ, σ, hME, ?_, ?_, hσM, ?_⟩
  · have : DiscreteTopology Gal(E/K) :=
      krullTopology_discreteTopology_of_finiteDimensional K E
    exact (continuous_of_discreteTopology (f := χ)).comp
      (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField)
  · intro g hg
    rw [MonoidHom.mem_ker]
    have hker : res g = 1 := by
      rw [← MonoidHom.mem_ker, E.toIntermediateField.restrictNormalHom_ker]
      exact hg
    change Multiplicative.ofAdd (ℓ ⟨res g⟩) = 1
    rw [hker]
    have h0 : (⟨1⟩ : GalElemVec p Gal(E/K) hmul_comm hexpE) = 0 := rfl
    rw [h0, map_zero, ofAdd_zero]
  · change Multiplicative.ofAdd (ℓ ⟨τ⟩) = Multiplicative.ofAdd 1
    rw [hℓ1]

/-- For any prime `p` and any infinite abelian Galois extension `L/K` whose Galois group has
exponent dividing `p`, there exists a dense, non-closed subgroup `H ≤ Gal(L/K)` of index `p` with
`IntermediateField.fixedField H = ⊥`. -/
theorem krullExists_nonClosedSubgroup_index_prime_of_infiniteAbelianExponentPrime
    (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L]
    (hinf : ¬ FiniteDimensional K L)
    (hexp : ∀ σ : Gal(L/K), σ ^ p = 1) :
    ∃ H : Subgroup Gal(L/K),
      H.index = p ∧
      ¬ IsClosed (H : Set Gal(L/K)) ∧
      H.topologicalClosure = ⊤ ∧
      IntermediateField.fixedField H = ⊥ := by
  have step : ∀ M : IntermediateField K L, FiniteDimensional K M →
      ∃ (E : FiniteGaloisIntermediateField K L)
        (ψ : Gal(L/K) →* Multiplicative (ZMod p)) (σ : Gal(L/K)),
        M ≤ E.toIntermediateField ∧
        Continuous ψ ∧
        E.toIntermediateField.fixingSubgroup ≤ ψ.ker ∧
        σ ∈ M.fixingSubgroup ∧
        ψ σ = Multiplicative.ofAdd 1 := by
    intro M hfinM
    have hM_ne_top : M ≠ ⊤ := by
      rintro rfl
      exact hinf (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finiteDimensional
    have hx : ∃ x : L, x ∉ M := by
      by_contra hall
      push Not at hall
      exact hM_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨x, hxM⟩ := hx
    exact exists_char_of_ne_one_of_exponent_prime p hexp hxM
  let Data : Type _ :=
    Σ E : FiniteGaloisIntermediateField K L,
      (Gal(L/K) →* Multiplicative (ZMod p)) × Gal(L/K)
  have hbase : ∃ d : Data,
      Continuous d.2.1 ∧
      d.1.toIntermediateField.fixingSubgroup ≤ d.2.1.ker ∧
      d.2.2 ∈ (⊥ : IntermediateField K L).fixingSubgroup ∧
      d.2.1 d.2.2 = Multiplicative.ofAdd 1 := by
    obtain ⟨E, ψ, σ, _, hcont, hker, hfix, hone⟩ :=
      step ⊥ (IntermediateField.instFiniteSubtypeMemBot K)
    exact ⟨⟨E, ψ, σ⟩, hcont, hker, hfix, hone⟩
  have hnext : ∀ d : Data, ∃ d' : Data,
      d.1 ≤ d'.1 ∧
      Continuous d'.2.1 ∧
      d'.1.toIntermediateField.fixingSubgroup ≤ d'.2.1.ker ∧
      d'.2.2 ∈ d.1.toIntermediateField.fixingSubgroup ∧
      d'.2.1 d'.2.2 = Multiplicative.ofAdd 1 := by
    intro ⟨E, ψ, σ⟩
    obtain ⟨E', ψ', σ', hle, hcont, hker, hfix, hone⟩ :=
      step E.toIntermediateField E.finiteDimensional
    exact ⟨⟨E', ψ', σ'⟩, hle, hcont, hker, hfix, hone⟩
  choose d₀ hd₀_cont hd₀_ker _ hd₀_one using hbase
  choose next hnext_le hnext_cont hnext_ker hnext_fix hnext_one using hnext
  let seq : ℕ → Data := Nat.rec d₀ (fun _ prev ↦ next prev)
  let E : ℕ → FiniteGaloisIntermediateField K L := fun n ↦ (seq n).1
  let ψ : ℕ → (Gal(L/K) →* Multiplicative (ZMod p)) := fun n ↦ (seq n).2.1
  let σ : ℕ → Gal(L/K) := fun n ↦ (seq n).2.2
  have hE_mono : Monotone E := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    exact hnext_le (seq n)
  have hψ_cont : ∀ n, Continuous (ψ n) := by
    intro n
    induction n with
    | zero => exact hd₀_cont
    | succ n _ => exact hnext_cont (seq n)
  have hψ_ker : ∀ n, (E n).toIntermediateField.fixingSubgroup ≤ (ψ n).ker := by
    intro n
    induction n with
    | zero => exact hd₀_ker
    | succ n _ => exact hnext_ker (seq n)
  have hψ_diag : ∀ n, ψ n (σ n) = Multiplicative.ofAdd 1 := by
    intro n
    induction n with
    | zero => exact hd₀_one
    | succ n _ => exact hnext_one (seq n)
  have hψ_lower : ∀ k n, k < n → ψ k (σ n) = 1 := by
    intro k n hkn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (Nat.zero_lt_of_lt hkn)).symm⟩
    have hkm : k ≤ m := Nat.lt_succ_iff.mp hkn
    have hmem1 : σ (m + 1) ∈ (E m).toIntermediateField.fixingSubgroup := hnext_fix (seq m)
    have hmem2 : σ (m + 1) ∈ (E k).toIntermediateField.fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone (hE_mono hkm) hmem1
    exact (MonoidHom.mem_ker.mp (hψ_ker k hmem2))
  let f : Gal(L/K) →* (ℕ → Multiplicative (ZMod p)) :=
    { toFun := fun g n ↦ ψ n g
      map_one' := by
        ext n
        simp
      map_mul' := fun g₁ g₂ ↦ by
        ext n
        simp }
  have hf_cont : Continuous f := continuous_pi hψ_cont
  have hprefix : ∀ (N : ℕ) (y : ℕ → Multiplicative (ZMod p)),
      ∃ τ : Gal(L/K), ∀ k < N, ψ k τ = y k := by
    intro N y
    induction N with
    | zero => exact ⟨1, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
    | succ N ih =>
      obtain ⟨τ₀, hτ₀⟩ := ih
      let rem : ZMod p := Multiplicative.toAdd (y N * (ψ N τ₀)⁻¹)
      let m : ℕ := rem.val
      refine ⟨(σ N) ^ m * τ₀, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
      · rw [map_mul, map_pow, hψ_lower k N hkN, one_pow, one_mul, hτ₀ k hkN]
      · rw [map_mul, map_pow, hψ_diag k]
        have hpow : (Multiplicative.ofAdd (1 : ZMod p)) ^ m = y k * (ψ k τ₀)⁻¹ := by
          apply Multiplicative.toAdd.injective
          simp [m, rem]
        rw [hpow, inv_mul_cancel_right]
  have hdense_range : DenseRange f := by
    rw [DenseRange, dense_iff_inter_open]
    intro U hU ⟨y, hyU⟩
    rcases isOpen_pi_iff.mp hU y hyU with ⟨s, u, hu, hsub⟩
    obtain ⟨τ, hτ⟩ := hprefix (s.sup id + 1) y
    refine ⟨f τ, hsub ?_, ⟨τ, rfl⟩⟩
    intro k hk
    have hk_lt : k < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    simpa [f, hτ k hk_lt] using (hu k hk).2
  have hf_surj : Function.Surjective f := by
    have hcompact : IsCompact (Set.range f) := isCompact_range hf_cont
    have hclosed : IsClosed (Set.range f) := hcompact.isClosed
    rw [← Set.range_eq_univ, ← hclosed.closure_eq]
    exact hdense_range.closure_eq
  exact krullExists_nonClosedSubgroup_index_prime_of_continuousSurj p f hf_cont hf_surj

private lemma not_rat_sq_eq_prime (q : ℕ) (hq : Nat.Prime q) (x : ℚ) : x ^ 2 ≠ q := by
  intro hx
  have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hmul : x.num ^ 2 = (q : ℤ) * (x.den : ℤ) ^ 2 := by
    have hq_eq : x ^ 2 = (x.num : ℚ) ^ 2 / (x.den : ℚ) ^ 2 := by
      rw [← div_pow, Rat.num_div_den]
    rw [hq_eq, div_eq_iff (pow_ne_zero 2 hden)] at hx
    exact_mod_cast hx
  have hnat : x.num.natAbs ^ 2 = q * x.den ^ 2 := by
    have habs := congrArg Int.natAbs hmul
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  have hq_num : q ∣ x.num.natAbs := hq.dvd_of_dvd_pow ⟨x.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := hq_num
  rw [hk, mul_pow] at hnat
  have hq_den_sq : q * k ^ 2 = x.den ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hq.pos (by linarith)
  have hq_den : q ∣ x.den := hq.dvd_of_dvd_pow ⟨k ^ 2, hq_den_sq.symm⟩
  have hgcd : q ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd ⟨k, hk⟩ hq_den
  rw [x.reduced] at hgcd
  exact hq.not_dvd_one hgcd

private lemma not_prime_mul_rat_sq_eq_prime (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (x : ℚ) : (p : ℚ) * x ^ 2 ≠ q := by
  intro hx
  have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hmul : (p : ℤ) * x.num ^ 2 = (q : ℤ) * (x.den : ℤ) ^ 2 := by
    have hq_eq : (p : ℚ) * x ^ 2 = ((p : ℚ) * (x.num : ℚ) ^ 2) / (x.den : ℚ) ^ 2 := by
      nth_rw 1 [← Rat.num_div_den x]
      rw [div_pow, mul_div_assoc]
    rw [hq_eq, div_eq_iff (pow_ne_zero 2 hden)] at hx
    exact_mod_cast hx
  have hnat : p * x.num.natAbs ^ 2 = q * x.den ^ 2 := by
    have habs := congrArg Int.natAbs hmul
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  have hp_dvd : p ∣ q * x.den ^ 2 := ⟨x.num.natAbs ^ 2, hnat.symm⟩
  have hp_den : p ∣ x.den := by
    rcases hp.dvd_mul.mp hp_dvd with hpq_dvd | hp_den_sq
    · exact (hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd)).elim
    · exact hp.dvd_of_dvd_pow hp_den_sq
  obtain ⟨k, hk⟩ := hp_den
  rw [hk, mul_pow] at hnat
  have hp_num_sq : x.num.natAbs ^ 2 = p * (q * k ^ 2) :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  have hp_num : p ∣ x.num.natAbs := hp.dvd_of_dvd_pow ⟨q * k ^ 2, hp_num_sq⟩
  have hgcd : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hp_num ⟨k, hk⟩
  rw [x.reduced] at hgcd
  exact hp.not_dvd_one hgcd

/-- Concrete infinite Galois witness over `ℚ`: in the maximal exponent-`2` Kummer extension
`L := TauCeti.kummerField (AlgebraicClosure ℚ) 2 ⊤`, `L/ℚ` is an infinite abelian Galois extension
of exponent `2`, and `Gal(L/ℚ)` admits a dense, non-closed subgroup `H` of index `2` with
`IntermediateField.fixedField H = ⊥`. -/
theorem krullExists_infiniteGaloisRat_nonClosedSubgroup_index_two :
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      TauCeti.kummerField (AlgebraicClosure ℚ) 2 ⊤
    IsGalois ℚ L ∧ ¬ FiniteDimensional ℚ L ∧
      ∃ H : Subgroup Gal(L/ℚ),
        H.index = 2 ∧ ¬ IsClosed (H : Set Gal(L/ℚ)) ∧
          H.topologicalClosure = ⊤ ∧ IntermediateField.fixedField H = ⊥ := by
  intro L
  have hprim : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have : HasEnoughRootsOfUnity ℚ 2 := ⟨⟨-1, hprim⟩, rootsOfUnity.isCyclic ℚ 2⟩
  have : IsAbelianGalois ℚ L := TauCeti.isAbelianGalois_kummerField
  have : IsGalois ℚ L := inferInstance
  have hinf : ¬ FiniteDimensional ℚ L := by
    intro hfin
    have : Finite Gal(L/ℚ) := Finite.of_fintype Gal(L/ℚ)
    have : Finite (Subgroup Gal(L/ℚ)) := inferInstance
    have hinj_sub : Function.Injective
        (fun M : IntermediateField ℚ L ↦ M.fixingSubgroup) := by
      intro M₁ M₂ h
      dsimp only at h
      have h1 := InfiniteGalois.fixedField_fixingSubgroup M₁
      have h2 := InfiniteGalois.fixedField_fixingSubgroup M₂
      rw [← h1, ← h2, h]
    have : Finite (IntermediateField ℚ L) := Finite.of_injective _ hinj_sub
    have hsqrt : ∀ q : ℕ, Nat.Prime q →
        ∃ r : AlgebraicClosure ℚ, r ^ 2 = ((q : ℚ) : AlgebraicClosure ℚ) ∧ r ∈ L := by
      intro q hq
      obtain ⟨r, hr⟩ :=
        IsAlgClosed.exists_pow_nat_eq ((q : ℚ) : AlgebraicClosure ℚ) (n := 2) (by decide)
      let u : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)
      have hru : r ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) u := by
        simpa [u] using hr
      exact ⟨r, hr, TauCeti.mem_kummerField_of_pow_eq (Δ := (⊤ : Subgroup ℚˣ)) trivial hru⟩
    choose r hr_sq hr_mem using hsqrt
    let subf : {q : ℕ // Nat.Prime q} → IntermediateField ℚ L :=
      fun q ↦ IntermediateField.adjoin ℚ {⟨r q.1 q.2, hr_mem q.1 q.2⟩}
    have hsubf_inj : Function.Injective subf := by
      intro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      by_contra hne
      have hpq_nat : p ≠ q := fun h ↦ hne (Subtype.ext h)
      have hmem_L : (⟨r q hq, hr_mem q hq⟩ : L) ∈ subf ⟨p, hp⟩ := by
        rw [hpq]
        exact IntermediateField.mem_adjoin_simple_self ℚ _
      have hrp_not_bot : r p hp ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
        intro hbot
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
        have hcsq : c ^ 2 = p := (algebraMap ℚ (AlgebraicClosure ℚ)).injective <| by
          simpa [← hc] using hr_sq p hp
        exact not_rat_sq_eq_prime p hp c hcsq
      have hirr : Irreducible ((Polynomial.X : Polynomial ℚ) ^ 2 - Polynomial.C (p : ℚ)) :=
        irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
          not_rat_sq_eq_prime p hp b (by simpa [sq] using hb)
      have hint : IsIntegral ℚ (r p hp) := IsAlgebraic.isIntegral
        ⟨Polynomial.X ^ 2 - Polynomial.C (p : ℚ),
          Polynomial.X_pow_sub_C_ne_zero (by decide) (p : ℚ),
          by simp [hr_sq p hp]⟩
      have hmin : minpoly ℚ (r p hp) = Polynomial.X ^ 2 - Polynomial.C (p : ℚ) :=
        (minpoly.eq_of_irreducible_of_monic hirr (by simp [hr_sq p hp])
          (Polynomial.monic_X_pow_sub_C (p : ℚ) (by decide))).symm
      let pb := IntermediateField.adjoin.powerBasis hint
      have hdim : pb.dim = 2 := by
        rw [IntermediateField.adjoin.powerBasis_dim, hmin, Polynomial.natDegree_X_pow_sub_C]
      have hmem_alg : r q hq ∈ IntermediateField.adjoin ℚ ({r p hp} : Set (AlgebraicClosure ℚ))
        := by
        have hmem_lift : (⟨r q hq, hr_mem q hq⟩ : L).1 ∈
            IntermediateField.lift (subf ⟨p, hp⟩) :=
          (IntermediateField.mem_lift _).mpr hmem_L
        have hlift_eq : IntermediateField.lift (subf ⟨p, hp⟩) =
            IntermediateField.adjoin ℚ ({r p hp} : Set (AlgebraicClosure ℚ)) := by
          simp [subf, IntermediateField.lift_adjoin]
        rwa [hlift_eq] at hmem_lift
      obtain ⟨f, hf, hfr⟩ := pb.exists_eq_aeval ⟨r q hq, hmem_alg⟩
      have hf1 : f.natDegree ≤ 1 := by omega
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hf1,
        IntermediateField.adjoin.powerBasis_gen] at hfr
      have hval : algebraMap ℚ (AlgebraicClosure ℚ) (f.coeff 1) * r p hp +
          algebraMap ℚ (AlgebraicClosure ℚ) (f.coeff 0) = r q hq := by
        have := congrArg (IntermediateField.val _) hfr.symm
        simpa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
      set b := f.coeff 1
      set a := f.coeff 0
      have hsq_eq :
          (algebraMap ℚ (AlgebraicClosure ℚ) b * r p hp +
            algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 = ((q : ℚ) : AlgebraicClosure ℚ) := by
        rw [hval, hr_sq q hq]
      have hlin : algebraMap ℚ (AlgebraicClosure ℚ) (2 * a * b) * r p hp +
          algebraMap ℚ (AlgebraicClosure ℚ) (a ^ 2 + (p : ℚ) * b ^ 2 - q) = 0 := by
        simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
        linear_combination hsq_eq - algebraMap ℚ (AlgebraicClosure ℚ) b ^ 2 * hr_sq p hp
      have hab0 : 2 * a * b = 0 := by
        by_contra hab
        apply hrp_not_bot
        rw [IntermediateField.mem_bot]
        refine ⟨-(a ^ 2 + (p : ℚ) * b ^ 2 - q) / (2 * a * b), ?_⟩
        have hab' : algebraMap ℚ (AlgebraicClosure ℚ) (2 * a * b) ≠ 0 := by simpa using hab
        rw [map_div₀, map_neg, div_eq_iff hab']
        linear_combination -hlin
      have hconst : a ^ 2 + (p : ℚ) * b ^ 2 - q = 0 := by
        rw [hab0, map_zero, zero_mul, zero_add] at hlin
        exact (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa using hlin)
      have hab_mul : a * b = 0 := by linarith
      rcases mul_eq_zero.mp hab_mul with ha0 | hb0
      · rw [ha0, zero_pow (by decide), zero_add, sub_eq_zero] at hconst
        exact not_prime_mul_rat_sq_eq_prime p q hp hq hpq_nat b hconst
      · rw [hb0, zero_pow (by decide), mul_zero, add_zero, sub_eq_zero] at hconst
        exact not_rat_sq_eq_prime q hq a hconst
    have : Infinite {q : ℕ // Nat.Prime q} := Nat.infinite_setOfPred_prime.to_subtype
    have : Infinite (IntermediateField ℚ L) := Infinite.of_injective subf hsubf_inj
    exact not_finite (IntermediateField ℚ L)
  have hexp : ∀ σ : Gal(L/ℚ), σ ^ 2 = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp TauCeti.exponent_algEquiv_kummerField_dvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨inferInstance, hinf,
    krullExists_nonClosedSubgroup_index_prime_of_infiniteAbelianExponentPrime 2 hinf hexp⟩

end NonClosedSubgroups

end FieldTheory.KummerKrullRadical

end
