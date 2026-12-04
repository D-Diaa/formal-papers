module

public import PaperLib.GroupTheory.CompactLie.ClassicalFamilies
public import PaperLib.GroupTheory.CompactLie.TorusNormalizers
public import PaperLib.GroupTheory.CompactLie.UnitaryBlockNormalizers
public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Algebra.Quaternion.ComplexSubfield
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Congruence

import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Quaternion.UnitaryMatrix
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.LinearAlgebra.UnitaryGroup
import TauCeti.RepresentationTheory.Continuous.Schur
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.RepresentationTheory.SU2.Exhaustion
import TauCeti.RepresentationTheory.SU2.Irreducible
import TauCeti.RepresentationTheory.SU2.SymmetricPower
import TauCeti.RepresentationTheory.SU2.Weight
import TauCeti.Topology.Algebra.Group.ContinuousAut.OuterAction

/-!
# Normalizers of Irreducible `SU(2)` Representations and `V_4(SU(2))` in `Sp(2)`

This module establishes (under standard Lean axioms):

1. **Schur normalizer principle** for unitary subgroups acting irreducibly on $\mathbb{C}^\iota$,
   identifying the centralizer with $Z(\mathrm{U}(\iota)) \cong S^1$ and showing that normalizer
   elements inducing inner automorphisms on $K$, as well as the identity component of
   $N_{\mathrm{U}(\iota)}(K)$ whenever $\mathrm{Out}_{\mathrm{cts}}(K)$ is totally
   disconnected, lie in $K \cdot Z(\mathrm{U}(\iota))$.
2. **Triviality of continuous outer automorphisms** of $\mathrm{SU}(2)$ and $\mathrm{SO}(3)$,
   yielding exact normalizer decompositions
   $N_{\mathrm{U}(n)}(\rho(\mathrm{SU}(2))) = \rho(\mathrm{SU}(2)) \cdot Z(\mathrm{U}(n))$
   for every continuous irreducible unitary representation $\rho$ of $\mathrm{SU}(2)$.
3. **Self-normalization of the $4$-dimensional principal $\mathrm{SU}(2)$ inside $\mathrm{Sp}(2)$**:
   constructing the symplectic realization
   $V_4(\mathrm{SU}(2)) \hookrightarrow \mathrm{Sp}(2) \hookrightarrow \mathrm{U}(4)$ on
   $\mathrm{Sym}^3(\mathbb{C}^2)$ and proving
   $N_{\mathrm{Sp}(2)}(V_4(\mathrm{SU}(2))) = V_4(\mathrm{SU}(2))$.
-/

public section

open scoped Matrix Quaternion SymmetricPower

/-! ### 1. Schur normalizer principle for irreducible unitary subgroups -/

namespace Matrix

section SchurNormalizer

/-- Tautological representation of $\mathrm{U}(\iota)$ on $\iota \to \mathbb{C}$. -/
def unitaryGroupRep (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Representation ℂ (unitaryGroup ι ℂ) (ι → ℂ) where
  toFun U := Matrix.mulVecLin (U : Matrix ι ι ℂ)
  map_one' := by ext v i; simp
  map_mul' U V := by ext v i; simp
/-- Definitional unfolding of `Matrix.unitaryGroupRep`. -/
theorem unitaryGroupRep_def (ι : Type*) [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) :
    unitaryGroupRep ι U = Matrix.mulVecLin (U : Matrix ι ι ℂ) := by rfl
/-- Pointwise evaluation of `Matrix.unitaryGroupRep`. -/
@[simp]
theorem unitaryGroupRep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (v : ι → ℂ) :
    unitaryGroupRep ι U v = (U : Matrix ι ι ℂ) *ᵥ v := by rfl
/-- Inclusion representation of a subgroup $K \le \mathrm{U}(\iota)$ on $\iota \to \mathbb{C}$. -/
def unitaryInclusionRep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (unitaryGroup ι ℂ)) : Representation ℂ K (ι → ℂ) :=
  (unitaryGroupRep ι).comp K.subtype
/-- Definitional unfolding of `Matrix.unitaryInclusionRep`. -/
theorem unitaryInclusionRep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (unitaryGroup ι ℂ)) :
    unitaryInclusionRep K = (unitaryGroupRep ι).comp K.subtype := by rfl
/-- Pointwise evaluation of `Matrix.unitaryInclusionRep`. -/
@[simp]
theorem unitaryInclusionRep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (unitaryGroup ι ℂ)) (k : K) (v : ι → ℂ) :
    unitaryInclusionRep K k v = (k : Matrix ι ι ℂ) *ᵥ v := by rfl

/-- Irreducibility of `(unitaryGroupRep ι).comp ρ` is equivalent to irreducibility of
`unitaryInclusionRep ρ.range`. -/
theorem isIrreducible_unitaryInclusionRep_range_iff {G : Type*} [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* unitaryGroup ι ℂ) :
    (unitaryInclusionRep ρ.range).IsIrreducible ↔
      Representation.IsIrreducible
        ((unitaryGroupRep ι).comp ρ : Representation ℂ G (ι → ℂ)) := by
  let ρ' : Representation ℂ G (ι → ℂ) := (unitaryGroupRep ι).comp ρ
  constructor <;> intro hirr <;> have _ : Nontrivial (ι → ℂ) := hirr.nontrivial <;>
    refine ⟨fun σ ↦ ?_⟩
  · let τ : Subrepresentation (unitaryInclusionRep ρ.range) :=
      { toSubmodule := σ.toSubmodule
        apply_mem_toSubmodule := by rintro ⟨_, g, rfl⟩ v hv; exact σ.apply_mem_toSubmodule g hv }
    rcases hirr.eq_bot_or_eq_top τ with hτ | hτ <;> [left; right] <;>
      exact Subrepresentation.toSubmodule_injective
        (by simpa [τ] using congrArg Subrepresentation.toSubmodule hτ)
  · let τ : Subrepresentation ρ' :=
      { toSubmodule := σ.toSubmodule
        apply_mem_toSubmodule := fun g _ hv ↦ σ.apply_mem_toSubmodule ⟨ρ g, g, rfl⟩ hv }
    rcases hirr.eq_bot_or_eq_top τ with hτ | hτ <;> [left; right] <;>
      exact Subrepresentation.toSubmodule_injective
        (by simpa [τ] using congrArg Subrepresentation.toSubmodule hτ)

private theorem norm_eq_one_of_mul_star_self_unitary {c : ℂ} (hc : c * star c = 1) :
    ‖c‖ = 1 := by
  have hsq : ‖c‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re hc
    rwa [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg c]
/-- By Schur's lemma, the centralizer in $\mathrm{U}(\iota)$ of an irreducible subgroup
$K \le \mathrm{U}(\iota)$ coincides with the scalar center $Z(\mathrm{U}(\iota))$. -/
theorem centralizer_subgroup_of_isIrreducible_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (unitaryGroup ι ℂ)) (hirr : (unitaryInclusionRep K).IsIrreducible) :
    Subgroup.centralizer (K : Set (unitaryGroup ι ℂ)) = Subgroup.center (unitaryGroup ι ℂ) := by
  refine le_antisymm (fun g hg ↦ ?_) (fun g hg k _ ↦ Subgroup.mem_center_iff.mp hg k)
  have _ : (unitaryInclusionRep K).IsIrreducible := hirr
  have _ : Nontrivial (ι → ℂ) := hirr.nontrivial
  have ⟨i₀⟩ : Nonempty ι :=
    not_isEmpty_iff.mp fun _ ↦ false_of_nontrivial_of_subsingleton (ι → ℂ)
  have hcomm : ∀ (k : K) (v : ι → ℂ),
      Matrix.mulVecLin (g : Matrix ι ι ℂ) (unitaryInclusionRep K k v) =
        unitaryInclusionRep K k (Matrix.mulVecLin (g : Matrix ι ι ℂ) v) := fun k v ↦ by
    have hgk := congrArg (fun u : unitaryGroup ι ℂ ↦ (u : Matrix ι ι ℂ) *ᵥ v)
      (Subgroup.mem_centralizer_iff.mp hg k.1 k.2).symm
    simpa [Matrix.mulVec_mulVec] using hgk
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul
    (Matrix.mulVecLin (g : Matrix ι ι ℂ)) hcomm
  have hgmat : (g : Matrix ι ι ℂ) = c • 1 :=
    Matrix.ext_iff_mulVec.mpr fun v ↦ by simpa [Matrix.smul_mulVec] using hc v
  have hunit : c * star c = 1 := by
    have h0 := congrArg (fun M : Matrix ι ι ℂ ↦ M i₀ i₀) (mem_unitaryGroup_iff.mp g.2)
    simpa [hgmat, Matrix.mul_apply, Matrix.one_apply] using h0
  exact mem_center_unitaryGroup_iff.mpr
    ⟨⟨c, mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_mul_star_self_unitary hunit)⟩, hgmat⟩
/-- Variant of `Matrix.centralizer_subgroup_of_isIrreducible_unitary` equating the centralizer
with the range of `Matrix.unitaryCenterHom`. -/
theorem centralizer_subgroup_of_isIrreducible_unitary_eq_range {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : Subgroup (unitaryGroup ι ℂ))
    (hirr : (unitaryInclusionRep K).IsIrreducible) :
    Subgroup.centralizer (K : Set (unitaryGroup ι ℂ)) = (unitaryCenterHom ι).range := by
  rw [centralizer_subgroup_of_isIrreducible_unitary K hirr, range_unitaryCenterHom]
end SchurNormalizer
end Matrix
namespace Representation
section SchurNormalizerConsequences
open Matrix

/-- If an element $g \in N_{\mathrm{U}(\iota)}(K)$ of an irreducible subgroup
$K \le \mathrm{U}(\iota)$ acts on $K$ by an inner automorphism, then
$g \in K \cdot Z(\mathrm{U}(\iota))$. -/
theorem mem_sup_center_of_mem_normalizer_of_isIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Subgroup (unitaryGroup ι ℂ)} (hirr : (unitaryInclusionRep K).IsIrreducible)
    {g : unitaryGroup ι ℂ} (hg : g ∈ Subgroup.normalizer (K : Set (unitaryGroup ι ℂ)))
    (hinn :
      ((Subgroup.conjSubgroupContinuousMulEquiv K hg : TauCeti.ContinuousAut K) :
        TauCeti.ContinuousOut K) = 1) :
    g ∈ K ⊔ Subgroup.center (unitaryGroup ι ℂ) := by
  obtain ⟨k, hk⟩ := TauCeti.ContinuousOut.mk_eq_one_iff.mp hinn
  have hcentral :
      (k : unitaryGroup ι ℂ)⁻¹ * g ∈ Subgroup.centralizer (K : Set (unitaryGroup ι ℂ)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have hkx := congrArg (fun φ : MulAut K ↦ (φ ⟨x, hx⟩ : unitaryGroup ι ℂ)) hk
    simp only [TauCeti.ContinuousAut.coe_toMulAut, MulAut.conj_apply, Subgroup.coe_mul,
      Subgroup.coe_inv, Subgroup.coe_conjSubgroupContinuousMulEquiv_apply] at hkx
    calc x * ((k : unitaryGroup ι ℂ)⁻¹ * g)
        = (k : unitaryGroup ι ℂ)⁻¹ *
            ((k : unitaryGroup ι ℂ) * x * (k : unitaryGroup ι ℂ)⁻¹) * g := by group
      _ = (k : unitaryGroup ι ℂ)⁻¹ * (g * x * g⁻¹) * g := by rw [hkx]
      _ = ((k : unitaryGroup ι ℂ)⁻¹ * g) * x := by group
  rw [Matrix.centralizer_subgroup_of_isIrreducible_unitary K hirr] at hcentral
  rw [show g = (k : unitaryGroup ι ℂ) * ((k : unitaryGroup ι ℂ)⁻¹ * g) by group]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left k.2) (Subgroup.mem_sup_right hcentral)

/-- If $K \le \mathrm{U}(\iota)$ acts irreducibly on $\mathbb{C}^\iota$ and
$\mathrm{Out}_{\mathrm{cts}}(K)$ is subsingleton, then
$N_{\mathrm{U}(\iota)}(K) = K \cdot Z(\mathrm{U}(\iota))$. -/
theorem normalizer_unitary_eq_of_isIrreducible_of_subsingleton {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : Subgroup (unitaryGroup ι ℂ))
    (hirr : (unitaryInclusionRep K).IsIrreducible)
    [Subsingleton (TauCeti.ContinuousOut K)] :
    Subgroup.normalizer (K : Set (unitaryGroup ι ℂ)) =
      K ⊔ Subgroup.center (unitaryGroup ι ℂ) := by
  refine le_antisymm (fun g hg ↦ ?_) (sup_le Subgroup.le_normalizer fun z hz ↦ ?_)
  · exact mem_sup_center_of_mem_normalizer_of_isIrreducible hirr hg (Subsingleton.elim _ _)
  · rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [← Subgroup.mem_center_iff.mp hz x, mul_inv_cancel_right]

private theorem finite_quotient_of_isOpen_subgroup_of_compact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (K : Subgroup G)
    (U : Subgroup K) (hU : IsOpen (U : Set K)) : Finite (K ⧸ U) := by
  let H : Subgroup G := K.topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.mp K.isClosed_topologicalClosure.isCompact
  have hUclosed : IsClosed (U : Set K) := Subgroup.isClosed_of_isOpen U hU
  obtain ⟨W, hWopen, hWK⟩ := isOpen_induced_iff.mp hU
  let UH : Subgroup H := (U.map K.subtype).topologicalClosure.subgroupOf H
  have hUH_open : IsOpen (UH : Set H) := by
    refine Subgroup.isOpen_of_mem_nhds UH (g := (1 : H)) (Filter.mem_of_superset
      ((hWopen.preimage continuous_subtype_val).mem_nhds ?_) fun x hxW ↦ ?_)
    · change (1 : K) ∈ Subtype.val ⁻¹' W; rw [hWK]; exact U.one_mem
    · change (x : G) ∈ closure (U.map K.subtype : Set G); rw [mem_closure_iff]
      intro N hN hxN
      obtain ⟨y, ⟨hyN, hyW⟩, hyK⟩ :=
        mem_closure_iff.mp (x.2 : (x : G) ∈ closure (K : Set G)) (N ∩ W) (hN.inter hWopen)
          ⟨hxN, hxW⟩
      exact ⟨y, hyN, ⟨⟨y, hyK⟩, hWK ▸ hyW, rfl⟩⟩
  have : Finite (H ⧸ UH) := Subgroup.quotient_finite_of_isOpen UH hUH_open
  have hclos : Subtype.val ⁻¹' closure (Subtype.val '' (U : Set K)) = (U : Set K) :=
    (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image (U : Set K)).symm.trans
      hUclosed.closure_eq
  let qmap : K ⧸ U → H ⧸ UH :=
    Quotient.lift (fun k : K ↦ ((⟨k.1, K.le_topologicalClosure k.2⟩ : H) : H ⧸ UH))
      fun a b hab ↦ QuotientGroup.eq.mpr <| by
        change (a⁻¹ * b : K) ∈ Subtype.val ⁻¹' closure (Subtype.val '' (U : Set K))
        rw [hclos]; exact QuotientGroup.eq.mp (Quotient.sound hab)
  refine Finite.of_injective qmap fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) hq
  change qmap (a : K ⧸ U) = qmap (b : K ⧸ U) at hab
  simp only [qmap, Quotient.lift_mk, QuotientGroup.eq] at hab ⊢
  change (a⁻¹ * b : K) ∈ Subtype.val ⁻¹' closure (Subtype.val '' (U : Set K)) at hab
  rwa [hclos] at hab

private def conjSubgroupHom {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) : Subgroup.normalizer (K : Set G) →* TauCeti.ContinuousAut K where
  toFun g := Subgroup.conjSubgroupContinuousMulEquiv K g.2
  map_one' := TauCeti.ContinuousAut.toMulAut_injective <| by
    ext ⟨k, hk⟩; simp [TauCeti.ContinuousAut.coe_toMulAut]
  map_mul' a b := TauCeti.ContinuousAut.toMulAut_injective <| by
    ext ⟨k, hk⟩; simp [TauCeti.ContinuousAut.coe_toMulAut, mul_assoc]

private theorem continuous_conjSubgroupHom {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (K : Subgroup G) :
    Continuous (conjSubgroupHom K) := by
  refine TauCeti.ContinuousAut.continuous_iff_forall_continuous_mapQuotient.mpr fun ⟨U, hU⟩ ↦ ?_
  let _ : TopologicalSpace (MulAut (K ⧸ (U : Subgroup K))) := ⊥
  have := discreteTopology_bot (MulAut (K ⧸ (U : Subgroup K)))
  have := QuotientGroup.discreteTopology U.isOpen
  have : Finite (K ⧸ (U : Subgroup K)) :=
    finite_quotient_of_isOpen_subgroup_of_compact K U U.isOpen
  have hcont (k : K) : Continuous fun g : Subgroup.normalizer (K : Set G) ↦
      (conjSubgroupHom K g k : K ⧸ (U : Subgroup K)) :=
    QuotientGroup.continuous_mk.comp <| continuous_induced_rng.mpr <|
      ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv).congr
        fun g ↦ (Subgroup.coe_conjSubgroupContinuousMulEquiv_apply K g.2 k).symm
  refine ((TauCeti.ContinuousAut.mapQuotient hU).comp
    (conjSubgroupHom K)).continuous_iff_isOpen_ker.mpr ?_
  have hker :
      (((TauCeti.ContinuousAut.mapQuotient hU).comp (conjSubgroupHom K)).ker :
        Set (Subgroup.normalizer (K : Set G))) =
        ⋂ q : K ⧸ (U : Subgroup K),
          {g | (conjSubgroupHom K g q.out : K ⧸ (U : Subgroup K)) = q} := by
    ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.ext_iff,
      MulAut.one_apply, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
    · rw [← TauCeti.ContinuousAut.mapQuotient_mk hU, QuotientGroup.out_eq', h]
    · conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [TauCeti.ContinuousAut.mapQuotient_mk, h]
  rw [hker]
  exact isOpen_iInter_of_finite fun q ↦ (hcont q.out).isOpen_preimage {q} (isOpen_discrete _)

/-- **Schur normalizer principle (identity component)**: if $K \le \mathrm{U}(\iota)$ acts
irreducibly on $\mathbb{C}^\iota$ and $\mathrm{Out}_{\mathrm{cts}}(K)$ is totally disconnected,
then $(N_{\mathrm{U}(\iota)}(K))_e \le K \cdot Z(\mathrm{U}(\iota))$. -/
theorem normalizer_unitary_le_of_isIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (unitaryGroup ι ℂ)) (hirr : (unitaryInclusionRep K).IsIrreducible)
    [TotallyDisconnectedSpace (TauCeti.ContinuousOut K)] :
    (Subgroup.normalizer (K : Set (unitaryGroup ι ℂ))).identityComponent ≤
      K ⊔ Subgroup.center (unitaryGroup ι ℂ) := by
  intro g hg; obtain ⟨hgN, hgconn⟩ := Subgroup.mem_identityComponent_iff.mp hg
  let N := Subgroup.normalizer (K : Set (unitaryGroup ι ℂ))
  let ψ : N →* TauCeti.ContinuousOut K := TauCeti.ContinuousOut.mk.comp (conjSubgroupHom K)
  have hψcont : Continuous ψ := QuotientGroup.continuous_mk.comp (continuous_conjSubgroupHom K)
  have hconn : IsConnected (Subgroup.connectedComponentOfOne N : Set N) := by
    rw [Subgroup.coe_connectedComponentOfOne]; exact isConnected_connectedComponent
  have hcomp : IsPreconnected (ψ '' (Subgroup.connectedComponentOfOne N : Set N)) :=
    hconn.isPreconnected.image ψ hψcont.continuousOn
  have h1mem : (1 : TauCeti.ContinuousOut K) ∈ ψ '' (Subgroup.connectedComponentOfOne N : Set N) :=
    ⟨1, (Subgroup.connectedComponentOfOne N).one_mem, map_one ψ⟩
  have hcc := hcomp.subset_connectedComponent h1mem
  rw [connectedComponent_eq_singleton (1 : TauCeti.ContinuousOut K)] at hcc
  exact mem_sup_center_of_mem_normalizer_of_isIrreducible hirr hgN
    (Set.mem_singleton_iff.mp (hcc ⟨⟨g, hgN⟩, hgconn, rfl⟩))
end SchurNormalizerConsequences
end Representation
/-! ### 2. Triviality of `ContinuousOut` for `SU(2)` and `SO(3)`, and unitary `SU(2)` normalizers -/
section OuterAutSU2SO3
open Matrix

private theorem stdRep_isIrreducible_su2 :
    Representation.IsIrreducible
      ((Matrix.unitaryGroupRep (Fin 2)).comp
        (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup) :
        Representation ℂ TauCeti.SU2 (Fin 2 → ℂ)) := by
  let ρ : Representation ℂ TauCeti.SU2 (Fin 2 → ℂ) :=
    (Matrix.unitaryGroupRep (Fin 2)).comp
      (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)
  have _ : Nontrivial (Fin 2 → ℂ) := inferInstance
  refine ⟨fun σ ↦ ?_⟩
  rcases eq_or_ne σ ⊥ with hbot | hne; · exact Or.inl hbot
  refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
  rw [Subrepresentation.toSubmodule_top, eq_top_iff]
  let b := Pi.basisFun ℂ (Fin 2)
  let cI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have htorus : ∀ i : Fin 2,
      ρ (TauCeti.SU2.torusHom cI) (b i) = (![Complex.I, -Complex.I] i) • b i := fun i ↦ by
    have h00 : TauCeti.SU2.torusMatrix cI 0 0 = Complex.I := by
      rw [TauCeti.SU2.torusMatrix_apply_zero_zero]
    have h01 : TauCeti.SU2.torusMatrix cI 0 1 = 0 := by simp
    have h10 : TauCeti.SU2.torusMatrix cI 1 0 = 0 := by simp
    have h11 : TauCeti.SU2.torusMatrix cI 1 1 = -Complex.I := by
      rw [TauCeti.SU2.torusMatrix_apply_one_one]; simp [cI]
    ext j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
      (dsimp only [ρ, b, MonoidHom.comp_apply];
       rw [unitaryGroupRep_apply, Submonoid.coe_inclusion, TauCeti.SU2.coe_torusHom])
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11]
  have hainj : Function.Injective (![Complex.I, -Complex.I] : Fin 2 → ℂ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff] <;> linarith
  have hW : ∀ v ∈ σ.toSubmodule, ρ (TauCeti.SU2.torusHom cI) v ∈ σ.toSubmodule :=
    fun v hv ↦ σ.apply_mem_toSubmodule _ hv
  have hex : ∃ i : Fin 2, b i ∈ σ.toSubmodule := by
    by_contra hcon
    have h0 : {v : Fin 2 → ℂ | ∃ i : Fin 2, b i = v ∧ v ∈ σ.toSubmodule} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, h1, h2⟩ ↦ hcon ⟨i, h1 ▸ h2⟩
    have hspan := Module.Basis.eq_span_self_mem b htorus hainj hW
    rw [h0, Submodule.span_empty] at hspan
    exact hne (Subrepresentation.toSubmodule_injective hspan)
  have hweyl0 : ρ TauCeti.SU2.weylElement (b 0) = b 1 := by
    ext j; fin_cases j <;> simp [ρ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Submonoid.coe_inclusion, TauCeti.SU2.coe_weylElement, TauCeti.SU2.weylMatrix_def]
  have hweyl1 : ρ TauCeti.SU2.weylElement (b 1) = -b 0 := by
    ext j; fin_cases j <;> simp [ρ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Submonoid.coe_inclusion, TauCeti.SU2.coe_weylElement, TauCeti.SU2.weylMatrix_def]
  obtain ⟨i, hi⟩ := hex
  have hall : ∀ k : Fin 2, b k ∈ σ.toSubmodule := by
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl
    · intro k; rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
      · exact hi
      · rw [← hweyl0]; exact σ.apply_mem_toSubmodule TauCeti.SU2.weylElement hi
    · intro k; rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
      · have hneg : -b 0 ∈ σ.toSubmodule := by
          rw [← hweyl1]; exact σ.apply_mem_toSubmodule TauCeti.SU2.weylElement hi
        simpa using σ.toSubmodule.neg_mem hneg
      · exact hi
  rw [← b.span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hall i)

private theorem exists_unitary_conj_of_intertwining_su2 {n : ℕ}
    {ρ₁ ρ₂ : Representation ℂ TauCeti.SU2 (Fin n → ℂ)}
    (hρ₁_unit : ∀ g : TauCeti.SU2, (LinearMap.toMatrix (Pi.basisFun ℂ (Fin n))
      (Pi.basisFun ℂ (Fin n)) (ρ₁ g)) ∈ unitaryGroup (Fin n) ℂ)
    (hρ₂_unit : ∀ g : TauCeti.SU2, (LinearMap.toMatrix (Pi.basisFun ℂ (Fin n))
      (Pi.basisFun ℂ (Fin n)) (ρ₂ g)) ∈ unitaryGroup (Fin n) ℂ)
    (hirr : ρ₁.IsIrreducible) (e : ρ₁.Equiv ρ₂) :
    ∃ U : unitaryGroup (Fin n) ℂ,
      ∀ g : TauCeti.SU2,
        (U : Matrix (Fin n) (Fin n) ℂ) *
          LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (ρ₁ g) =
          LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (ρ₂ g) *
            (U : Matrix (Fin n) (Fin n) ℂ) := by
  have _ := hirr; have _ : Nontrivial (Fin n → ℂ) := hirr.nontrivial
  have hnpos : 0 < n := by
    by_contra h; have hn0 : n = 0 := by omega
    subst hn0; exact false_of_nontrivial_of_subsingleton (Fin 0 → ℂ)
  let b := Pi.basisFun ℂ (Fin n)
  let A : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b e.toLinearEquiv.toLinearMap
  let B : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b e.toLinearEquiv.symm.toLinearMap
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix_comp, show e.toLinearEquiv.symm.toLinearMap ∘ₗ
      e.toLinearEquiv.toLinearMap = LinearMap.id from LinearMap.ext fun v ↦
        e.toLinearEquiv.symm_apply_apply v, LinearMap.toMatrix_id]
  have hAinter : ∀ g : TauCeti.SU2,
      A * LinearMap.toMatrix b b (ρ₁ g) = LinearMap.toMatrix b b (ρ₂ g) * A := fun g ↦ by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg (LinearMap.toMatrix b b)
      (LinearMap.ext fun v ↦ e.toIntertwiningMap.isIntertwining ρ₁ ρ₂ g v)
  have hinv_star : ∀ (ρ : Representation ℂ TauCeti.SU2 (Fin n → ℂ))
      (hu : ∀ g, LinearMap.toMatrix b b (ρ g) ∈ unitaryGroup (Fin n) ℂ) (g : TauCeti.SU2),
      star (LinearMap.toMatrix b b (ρ g⁻¹)) = LinearMap.toMatrix b b (ρ g) := fun ρ hu g ↦ by
    have hmul : LinearMap.toMatrix b b (ρ g⁻¹) * LinearMap.toMatrix b b (ρ g) = 1 := by
      rw [← LinearMap.toMatrix_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, LinearMap.toMatrix_one]
    rw [← Matrix.one_mul (LinearMap.toMatrix b b (ρ g)),
      ← mem_unitaryGroup_iff'.mp (hu g⁻¹), Matrix.mul_assoc, hmul, Matrix.mul_one]
  have hstar_comm : ∀ g : TauCeti.SU2, (star A * A) * LinearMap.toMatrix b b (ρ₁ g) =
        LinearMap.toMatrix b b (ρ₁ g) * (star A * A) := fun g ↦ by
    have hinv := congrArg star (hAinter g⁻¹)
    simp only [star_mul, hinv_star ρ₁ hρ₁_unit g, hinv_star ρ₂ hρ₂_unit g] at hinv
    rw [Matrix.mul_assoc, hAinter g, ← Matrix.mul_assoc, ← hinv, Matrix.mul_assoc]
  have hlin_comm : ∀ (g : TauCeti.SU2) (v : Fin n → ℂ),
      Matrix.mulVecLin (star A * A) (ρ₁ g v) = ρ₁ g (Matrix.mulVecLin (star A * A) v) := by
    intro g v
    have hmulVec : ∀ (M : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (w : Fin n → ℂ),
        LinearMap.toMatrix b b M *ᵥ w = M w := fun M w ↦ by
      have hrep := LinearMap.toMatrix_mulVec_repr b b M w
      have hfun : ∀ u : Fin n → ℂ, ⇑(b.repr u) = u := fun u ↦ funext fun i ↦ by
        simp [b, Pi.basisFun_repr]
      rwa [hfun w, hfun (M w)] at hrep
    dsimp only [Matrix.mulVecLin_apply]
    rw [← hmulVec (ρ₁ g) v, ← hmulVec (ρ₁ g) ((star A * A) *ᵥ v), Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M *ᵥ v) (hstar_comm g)]
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul
    (Matrix.mulVecLin (star A * A)) hlin_comm
  have hAA_smul : star A * A = c • 1 :=
    Matrix.ext_iff_mulVec.mpr fun v ↦ by simpa [Matrix.smul_mulVec] using hc v
  let i₀ : Fin n := ⟨0, hnpos⟩; let r : ℝ := ∑ k : Fin n, Complex.normSq (A k i₀)
  have hc_eq : c = (r : ℂ) := by
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i₀ i₀) hAA_smul
    simp only [Matrix.mul_apply, star_apply, Complex.star_def, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    rw [h00.symm, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (Complex.normSq_eq_conj_mul_self).symm
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _) fun hr0 ↦ ?_
    have hcol : ∀ k : Fin n, A k i₀ = 0 := fun k ↦ Complex.normSq_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Complex.normSq_nonneg (A j i₀)).mp hr0.symm k (Finset.mem_univ k)
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i₀ i₀) hBA
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun k _ ↦ by simp [hcol k]))
  let s : ℝ := (Real.sqrt r)⁻¹
  have hs_sq : s * s * r = 1 := by
    have hsqrt : Real.sqrt r ≠ 0 := Real.sqrt_ne_zero'.mpr hr_pos
    rw [show s * s * r = s * s * (Real.sqrt r * Real.sqrt r) by rw [Real.mul_self_sqrt hr_pos.le]]
    dsimp [s]; field_simp [hsqrt]
  let U₀ : Matrix (Fin n) (Fin n) ℂ := (s : ℂ) • A
  have hU₀ : U₀ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff']
    calc star U₀ * U₀
        = (star (s : ℂ) * (s : ℂ)) • (star A * A) := by
            simp only [U₀, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = ((s : ℂ) * (s : ℂ) * (r : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, hAA_smul, hc_eq, smul_smul, mul_assoc]
      _ = 1 := by rw [show (s : ℂ) * (s : ℂ) * (r : ℂ) = 1 by exact_mod_cast hs_sq, one_smul]
  exact ⟨⟨U₀, hU₀⟩, fun g ↦ by
    change U₀ * LinearMap.toMatrix b b (ρ₁ g) = LinearMap.toMatrix b b (ρ₂ g) * U₀
    simp only [U₀, Matrix.smul_mul, Matrix.mul_smul, hAinter g]⟩

private noncomputable def unitaryContRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* unitaryGroup ι ℂ) : ContRepresentation ℂ G (ι → ℂ) :=
  .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ρ g : Matrix ι ι ℂ))
      map_one' := by ext v i; simp
      map_mul' g h := by ext v i; simp [Matrix.mulVec_mulVec] }
private theorem continuous_unitaryContRep {G ι : Type*} [Group G] [TopologicalSpace G]
    [Fintype ι] [DecidableEq ι] {ρ : G →* unitaryGroup ι ℂ} (hρ : Continuous ρ) :
    Continuous (unitaryContRep ρ) := by
  rw [continuous_clm_apply]; intro v; refine continuous_pi fun i ↦ ?_
  change Continuous fun g ↦ ((ρ g : Matrix ι ι ℂ) *ᵥ v) i; simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hρ.subtype_val)).mul continuous_const
private theorem unitaryContRep_toRepresentation {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (ρ : G →* unitaryGroup ι ℂ) :
    (unitaryContRep ρ).toRepresentation = (Matrix.unitaryGroupRep ι).comp ρ := rfl
private theorem toMatrix_unitaryContRep {G : Type*} {n : ℕ} [Group G]
    (ρ : G →* unitaryGroup (Fin n) ℂ) (g : G) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      ((ContRepresentation.toRepresentation ℂ G (Fin n → ℂ) (unitaryContRep ρ)) g) =
      (ρ g : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j; rw [unitaryContRep_toRepresentation]; simp [Matrix.mulVec_single]
private theorem subsingleton_continuousOut_of_forall_conj {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (hconj : ∀ φ : TauCeti.ContinuousAut G, ∃ u : G, φ = TauCeti.ContinuousAut.conj u) :
    Subsingleton (TauCeti.ContinuousOut G) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on with | H φ =>
  induction b using QuotientGroup.induction_on with | H ψ =>
  obtain ⟨u, rfl⟩ := hconj φ; obtain ⟨v, rfl⟩ := hconj ψ
  change ((TauCeti.ContinuousAut.conj u : TauCeti.ContinuousAut G) : TauCeti.ContinuousOut G) =
    ((TauCeti.ContinuousAut.conj v : TauCeti.ContinuousAut G) : TauCeti.ContinuousOut G)
  rw [TauCeti.ContinuousOut.mk_conj, TauCeti.ContinuousOut.mk_conj]

end OuterAutSU2SO3

namespace TauCeti.SU2

/-- Every continuous group automorphism of $\mathrm{SU}(2)$ is inner. -/
theorem exists_eq_conj_of_continuousAut (φ : TauCeti.ContinuousAut SU2) :
    ∃ u : SU2, φ = TauCeti.ContinuousAut.conj u := by
  let incl : SU2 →* _root_.Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.inclusion _root_.Matrix.specialUnitaryGroup_le_unitaryGroup
  let π₁ := unitaryContRep incl; let π₂ := unitaryContRep (incl.comp φ.toMonoidHom)
  have hπ₁_cont : Continuous π₁ := continuous_unitaryContRep (continuous_subtype_val.subtype_mk _)
  have hπ₂_cont : Continuous π₂ :=
    continuous_unitaryContRep ((continuous_subtype_val.comp φ.continuous_toFun).subtype_mk _)
  have hπ₁_irr : Representation.IsIrreducible π₁.toRepresentation :=
    unitaryContRep_toRepresentation incl ▸ stdRep_isIrreducible_su2
  have hπ₂_irr : Representation.IsIrreducible π₂.toRepresentation := by
    rw [unitaryContRep_toRepresentation]
    exact (MonoidHom.isIrreducible_comp_surjective_iff φ.toMonoidHom φ.surjective _).mpr
      stdRep_isIrreducible_su2
  obtain ⟨d₁, ⟨e₁⟩, -⟩ := existsUnique_nonempty_equiv_symPower π₁ hπ₁_cont hπ₁_irr
  obtain ⟨d₂, ⟨e₂⟩, -⟩ := existsUnique_nonempty_equiv_symPower π₂ hπ₂_cont hπ₂_irr
  have hd₁ : d₁ = 1 := by
    have h := e₁.toLinearEquiv.finrank_eq
    rw [finrank_symPower, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
  have hd₂ : d₂ = 1 := by
    have h := e₂.toLinearEquiv.finrank_eq
    rw [finrank_symPower, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
  subst hd₁; subst hd₂
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_intertwining_su2
    (fun g ↦ by rw [toMatrix_unitaryContRep]; exact (incl g).2)
    (fun g ↦ by rw [toMatrix_unitaryContRep]; exact (incl (φ g)).2)
    hπ₁_irr (e₁.symm.trans e₂)
  obtain ⟨c, hc⟩ := _root_.Matrix.exists_circle_smul_mem_specialUnitaryGroup U
  let u : SU2 := ⟨(c : ℂ) • (U : _root_.Matrix (Fin 2) (Fin 2) ℂ), hc⟩
  refine ⟨u, TauCeti.ContinuousAut.eq_conj_of_toMulAut_eq_conj ?_⟩
  ext g : 1; simp only [TauCeti.ContinuousAut.coe_toMulAut, MulAut.conj_apply]; apply Subtype.ext
  have hUg := hU g; rw [toMatrix_unitaryContRep, toMatrix_unitaryContRep] at hUg
  have hgu : (u : _root_.Matrix (Fin 2) (Fin 2) ℂ) * (g : _root_.Matrix (Fin 2) (Fin 2) ℂ) =
      ((φ g : SU2) : _root_.Matrix (Fin 2) (Fin 2) ℂ) * (u : _root_.Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [u, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul]
    exact congrArg ((c : ℂ) • ·) hUg
  change ((φ g : SU2) : _root_.Matrix (Fin 2) (Fin 2) ℂ) =
    (u : _root_.Matrix (Fin 2) (Fin 2) ℂ) * (g : _root_.Matrix (Fin 2) (Fin 2) ℂ) *
      star (u : _root_.Matrix (Fin 2) (Fin 2) ℂ)
  rw [hgu, _root_.Matrix.mul_assoc, _root_.Matrix.mem_unitaryGroup_iff.mp hc.1,
    _root_.Matrix.mul_one]

/-- The continuous outer automorphism group $\mathrm{Out}_{\mathrm{cts}}(\mathrm{SU}(2))$ is
trivial. -/
theorem subsingleton_continuousOut : Subsingleton (TauCeti.ContinuousOut SU2) :=
  subsingleton_continuousOut_of_forall_conj exists_eq_conj_of_continuousAut

end TauCeti.SU2

namespace Matrix

section SO3OuterAndNormalizer

private theorem coe_torusHom_neg_one :
    (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TauCeti.SU2.coe_torusHom, TauCeti.SU2.torusMatrix_apply_zero_zero,
      TauCeti.SU2.torusMatrix_apply_one_one, TauCeti.SU2.torusMatrix_apply_zero_one,
      TauCeti.SU2.torusMatrix_apply_one_zero]

private noncomputable def so3ToUnitaryHom :
    specialOrthogonalGroup (Fin 3) ℝ →* unitaryGroup (Fin 3) ℂ where
  toFun R := ⟨R.1.map Complex.ofReal, by
    rw [mem_unitaryGroup_iff']
    have hR : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        mem_unitaryGroup_iff'.mp R.2.1
    have hstar : star ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) =
        ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).map Complex.ofReal := by
      ext i j; simp [Matrix.star_apply, Matrix.transpose_apply]
    rw [hstar, show (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal =
        (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofRealHom from rfl,
      show ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).map Complex.ofReal =
        ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).map Complex.ofRealHom from rfl,
      ← Matrix.map_mul, hR]
    ext i j; simp [Matrix.one_apply, apply_ite]⟩
  map_one' := Subtype.ext (by ext i j; simp [Matrix.one_apply, apply_ite])
  map_mul' A B := Subtype.ext (by ext i j; simp [Matrix.mul_apply])

private theorem continuous_so3ToUnitaryHom : Continuous so3ToUnitaryHom := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hij : Continuous fun R : specialOrthogonalGroup (Fin 3) ℝ ↦
      (R : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact Complex.continuous_ofReal.comp hij

private theorem so3Rep_isIrreducible :
    Representation.IsIrreducible
      ((unitaryGroupRep (Fin 3)).comp so3ToUnitaryHom :
        Representation ℂ (specialOrthogonalGroup (Fin 3) ℝ) (Fin 3 → ℂ)) := by
  let ρ : Representation ℂ (specialOrthogonalGroup (Fin 3) ℝ) (Fin 3 → ℂ) :=
    (unitaryGroupRep (Fin 3)).comp so3ToUnitaryHom
  have _ : Nontrivial (Fin 3 → ℂ) := inferInstance
  refine ⟨fun σ ↦ ?_⟩
  rcases eq_or_ne σ ⊥ with hbot | hne; · exact Or.inl hbot
  refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
  rw [Subrepresentation.toSubmodule_top, eq_top_iff]
  let vs : Fin 3 → (Fin 3 → ℂ) := ![![1, -Complex.I, 0], ![0, 0, 1], ![1, Complex.I, 0]]
  have hli : LinearIndependent ℂ vs := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : c 0 + c 2 = 0 := by simpa [vs, Fin.sum_univ_three] using congrFun hc 0
    have h1 : -(Complex.I * c 0) + Complex.I * c 2 = 0 := by
      simpa [vs, Fin.sum_univ_three, mul_comm] using congrFun hc 1
    have hc1 : c 1 = 0 := by simpa [vs, Fin.sum_univ_three] using congrFun hc 2
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (show (2 * Complex.I) * c 0 = 0 by
      linear_combination Complex.I * h0 - h1)).resolve_left (by simp)
    have hc2 : c 2 = 0 := by linear_combination h0 - hc0
    fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let R₀mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  let R₁mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  let R₀ : specialOrthogonalGroup (Fin 3) ℝ := ⟨R₀mat, (mem_specialOrthogonalGroup_iff).mpr
    ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [R₀mat, Matrix.mul_apply, Fin.sum_univ_three]), by simp [R₀mat, Matrix.det_fin_three]⟩⟩
  let R₁ : specialOrthogonalGroup (Fin 3) ℝ := ⟨R₁mat, (mem_specialOrthogonalGroup_iff).mpr
    ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [R₁mat, Matrix.mul_apply, Fin.sum_univ_three]), by simp [R₁mat, Matrix.det_fin_three]⟩⟩
  have hR₀eig : ∀ i : Fin 3, ρ R₀ (b i) = (![Complex.I, 1, -Complex.I] i) • b i := fun i ↦ by
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [ρ, so3ToUnitaryHom, R₀, R₀mat, b, vs, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hainj : Function.Injective (![Complex.I, 1, -Complex.I] : Fin 3 → ℂ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff] <;> linarith
  have hW₀ : ∀ v ∈ σ.toSubmodule, ρ R₀ v ∈ σ.toSubmodule :=
    fun v hv ↦ σ.apply_mem_toSubmodule R₀ hv
  have hex : ∃ i : Fin 3, b i ∈ σ.toSubmodule := by
    by_contra hcon
    have h0 : {v : Fin 3 → ℂ | ∃ i : Fin 3, b i = v ∧ v ∈ σ.toSubmodule} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, h1, h2⟩ ↦ hcon ⟨i, h1 ▸ h2⟩
    have hspan := Module.Basis.eq_span_self_mem b hR₀eig hainj hW₀
    rw [h0, Submodule.span_empty] at hspan
    exact hne (Subrepresentation.toSubmodule_injective hspan)
  have hR₁_0 : ρ R₁ (b 0) =
      (Complex.I / 2) • b 0 + (-Complex.I) • b 1 + (-(Complex.I / 2)) • b 2 := by
    ext j; fin_cases j <;> apply Complex.ext <;>
      simp [ρ, so3ToUnitaryHom, R₁, R₁mat, b, vs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; norm_num
  have hR₁_1 : ρ R₁ (b 1) = ((1 : ℂ) / 2) • b 0 + ((1 : ℂ) / 2) • b 2 := by
    ext j; fin_cases j <;> apply Complex.ext <;>
      simp [ρ, so3ToUnitaryHom, R₁, R₁mat, b, vs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; norm_num
  have hR₁_2 : ρ R₁ (b 2) =
      (Complex.I / 2) • b 0 + Complex.I • b 1 + (-(Complex.I / 2)) • b 2 := by
    ext j; fin_cases j <;> apply Complex.ext <;>
      simp [ρ, so3ToUnitaryHom, R₁, R₁mat, b, vs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; norm_num
  have hmem_of_0 : b 0 ∈ σ.toSubmodule → ∀ k : Fin 3, b k ∈ σ.toSubmodule := fun h0 k ↦ by
    have hrepr : ∀ j : Fin 3, (b.repr (ρ R₁ (b 0))) j ≠ 0 := by
      rw [hR₁_0]; intro j; fin_cases j <;> simp [b.repr_self, Complex.I_ne_zero]
    exact Module.Basis.self_mem_of_repr_ne_zero b hR₀eig hainj hW₀
      (σ.apply_mem_toSubmodule R₁ h0) (hrepr k)
  obtain ⟨i, hi⟩ := hex
  have hall : ∀ k : Fin 3, b k ∈ σ.toSubmodule := by
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact hmem_of_0 hi
    · exact hmem_of_0 (Module.Basis.self_mem_of_repr_ne_zero b hR₀eig hainj hW₀
        (σ.apply_mem_toSubmodule R₁ hi) (by change (b.repr (ρ R₁ (b 1))) 0 ≠ 0
                                            rw [hR₁_1]; simp [b.repr_self]))
    · exact fun k ↦ Module.Basis.self_mem_of_repr_ne_zero b hR₀eig hainj hW₀
        (σ.apply_mem_toSubmodule R₁ hi)
        (by change (b.repr (ρ R₁ (b 2))) k ≠ 0
            rw [hR₁_2]; fin_cases k <;> simp [b.repr_self, Complex.I_ne_zero])
  rw [← b.span_eq]; exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hall k)

private theorem exists_so3_conj_of_unitary_intertwiner
    (ψ : TauCeti.ContinuousAut (specialOrthogonalGroup (Fin 3) ℝ))
    (U : unitaryGroup (Fin 3) ℂ)
    (hU_so3 : ∀ x : specialOrthogonalGroup (Fin 3) ℝ,
      (U : Matrix (Fin 3) (Fin 3) ℂ) * (x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal =
        ((ψ x : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          (U : Matrix (Fin 3) (Fin 3) ℂ)) :
    ∃ R : specialOrthogonalGroup (Fin 3) ℝ, ψ = TauCeti.ContinuousAut.conj R := by
  let Ubar : Matrix (Fin 3) (Fin 3) ℂ := (U : Matrix (Fin 3) (Fin 3) ℂ).map star
  have hUbar_mem : Ubar ∈ unitaryGroup (Fin 3) ℂ := Matrix.map_star_mem_unitaryGroup_iff.mpr U.2
  have hUbar_so3 : ∀ x : specialOrthogonalGroup (Fin 3) ℝ,
      Ubar * (x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal =
        ((ψ x : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          Ubar := fun x ↦ by
    have hconj := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M.map star) (hU_so3 x)
    have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, (A * B).map star = A.map star * B.map star :=
      fun A B ↦ by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    have hr : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (M.map Complex.ofReal).map star =
        M.map Complex.ofReal := fun M ↦ by ext i j; simp
    rwa [hmul, hmul, hr, hr] at hconj
  have hstarU_so3 : ∀ x : specialOrthogonalGroup (Fin 3) ℝ,
      star (U : Matrix (Fin 3) (Fin 3) ℂ) *
          ((ψ x : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).map
            Complex.ofReal =
        (x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          star (U : Matrix (Fin 3) (Fin 3) ℂ) := fun x ↦ by
    have h := congrArg star (hU_so3 x⁻¹)
    have hri : ∀ y : specialOrthogonalGroup (Fin 3) ℝ,
        star ((y⁻¹ : specialOrthogonalGroup (Fin 3) ℝ).1.map Complex.ofReal) =
          y.1.map Complex.ofReal := fun y ↦ by
      change star (((star y.1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal) = _
      ext i j; simp [Matrix.star_apply]
    simpa only [star_mul, map_inv, hri] using h.symm
  have _ := so3Rep_isIrreducible
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul
    (ρ := (unitaryGroupRep (Fin 3)).comp so3ToUnitaryHom)
    (Matrix.mulVecLin (star (U : Matrix (Fin 3) (Fin 3) ℂ) * Ubar)) fun x v ↦ by
      have hc : (star (U : Matrix (Fin 3) (Fin 3) ℂ) * Ubar) *
            (x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal =
          (x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
            (star (U : Matrix (Fin 3) (Fin 3) ℂ) * Ubar) := by
        rw [Matrix.mul_assoc, hUbar_so3 x, ← Matrix.mul_assoc, hstarU_so3 x, Matrix.mul_assoc]
      change (star (U : Matrix (Fin 3) (Fin 3) ℂ) * Ubar) *ᵥ
          (((x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *ᵥ v) =
        ((x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *ᵥ
          ((star (U : Matrix (Fin 3) (Fin 3) ℂ) * Ubar) *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
  have hprod_smul : star (U : Matrix (Fin 3) (Fin 3) ℂ) * Ubar = c • 1 :=
    Matrix.ext_iff_mulVec.mpr fun v ↦ by simpa [Matrix.smul_mulVec] using hc v
  have hc_norm : ‖c‖ = 1 := by
    have hmem : c • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ unitaryGroup (Fin 3) ℂ :=
      hprod_smul ▸ Submonoid.mul_mem _ (Unitary.star_mem U.2) hUbar_mem
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) (mem_unitaryGroup_iff.mp hmem)
    exact norm_eq_one_of_mul_star_self_unitary
      (by simpa [Matrix.mul_apply, Matrix.one_apply] using h0)
  have hUbar_smul : Ubar = c • (U : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [← Matrix.one_mul Ubar, ← mem_unitaryGroup_iff.mp U.2, Matrix.mul_assoc, hprod_smul,
      Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  have hc_exp : c = Complex.exp (θ * Complex.I) := by
    simpa [Circle.coe_exp] using (congrArg (fun z : Circle ↦ (z : ℂ)) hθ).symm
  let ζ : ℂ := Complex.exp ((θ / 2) * Complex.I)
  have hζ_unit : ζ * star ζ = 1 := by
    have hnorm : ‖ζ‖ = 1 := by simpa [ζ] using Complex.norm_exp_ofReal_mul_I (θ / 2)
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hζ_conj : star ζ * c = ζ := by
    have hstarζ : star ζ = Complex.exp (-(θ / 2) * Complex.I) := by
      rw [Complex.star_def]; dsimp only [ζ]; rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]
    rw [hstarζ, hc_exp, ← Complex.exp_add]; congr 1; ring
  let V : Matrix (Fin 3) (Fin 3) ℂ := ζ • (U : Matrix (Fin 3) (Fin 3) ℂ)
  have hV_real : V.map star = V := by
    ext i j; have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) hUbar_smul
    simp only [V, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul]
    rw [show star ((U : Matrix (Fin 3) (Fin 3) ℂ) i j) = Ubar i j from rfl, h1]
    simp only [Matrix.smul_apply, smul_eq_mul]; rw [mul_comm _ (star ζ), ← mul_assoc, hζ_conj]
  let R₀ : Matrix (Fin 3) (Fin 3) ℝ := V.map Complex.re
  have hR₀_map : R₀.map Complex.ofReal = V := by
    ext i j; have him : (V i j).im = 0 := by
      have h0 := congrArg Complex.im (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) hV_real)
      simp only [Matrix.map_apply, Complex.star_def, Complex.conj_im] at h0; linarith
    exact Complex.ext (by simp [R₀]) (by simp [R₀, him])
  have hV_unit : V ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff, Matrix.smul_mul, star_smul, Matrix.mul_smul, smul_smul, hζ_unit,
      one_smul, mem_unitaryGroup_iff.mp U.2]
  have hR₀_orth : R₀ ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']; apply Matrix.map_injective Complex.ofReal_injective
    have hstarR₀ : star V = (R₀ᵀ).map Complex.ofReal := by
      rw [← hR₀_map]; ext i j; simp [Matrix.star_apply, Matrix.transpose_apply]
    have h1 := mem_unitaryGroup_iff'.mp hV_unit
    rw [hstarR₀, ← hR₀_map, show (R₀ᵀ).map Complex.ofReal = (R₀ᵀ).map Complex.ofRealHom from rfl,
      show R₀.map Complex.ofReal = R₀.map Complex.ofRealHom from rfl, ← Matrix.map_mul] at h1
    change (R₀ᵀ * R₀).map Complex.ofRealHom = (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofRealHom
    rw [h1]; ext i j; simp [Matrix.one_apply, apply_ite]
  have hR₀_orth_eq : R₀ᵀ * R₀ = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR₀_orth
  have hR₀_det : R₀.det = 1 ∨ R₀.det = -1 := by
    have hd := congrArg Matrix.det hR₀_orth_eq
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    exact mul_self_eq_one_iff.mp hd
  have finish : ∀ (R : specialOrthogonalGroup (Fin 3) ℝ) (s : ℂ),
      (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal = s • V →
      ∃ R' : specialOrthogonalGroup (Fin 3) ℝ, ψ = TauCeti.ContinuousAut.conj R' := by
    intro R s hRs
    refine ⟨R, TauCeti.ContinuousAut.eq_conj_of_toMulAut_eq_conj ?_⟩
    ext x : 1; simp only [TauCeti.ContinuousAut.coe_toMulAut, MulAut.conj_apply]
    apply Subtype.ext
    have hR_so3 : (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          (x : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal =
        ((ψ x : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal := by
      simp only [hRs, V, Matrix.smul_mul, Matrix.mul_smul, hU_so3 x]
    have hR_real : (R : Matrix (Fin 3) (Fin 3) ℝ) * (x : Matrix (Fin 3) (Fin 3) ℝ) =
        ((ψ x : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (R : Matrix (Fin 3) (Fin 3) ℝ) := by
      apply Matrix.map_injective Complex.ofReal_injective
      change ((R : Matrix (Fin 3) (Fin 3) ℝ) * (x : Matrix (Fin 3) (Fin 3) ℝ)).map
          Complex.ofRealHom =
        (((ψ x : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (R : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofRealHom
      rwa [Matrix.map_mul, Matrix.map_mul]
    change ((ψ x : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (R : Matrix (Fin 3) (Fin 3) ℝ) * (x : Matrix (Fin 3) (Fin 3) ℝ) *
        star (R : Matrix (Fin 3) (Fin 3) ℝ)
    rw [hR_real, Matrix.mul_assoc, mem_unitaryGroup_iff.mp R.2.1, Matrix.mul_one]
  rcases hR₀_det with hdet | hdet
  · exact finish ⟨R₀, (mem_specialOrthogonalGroup_iff).mpr ⟨hR₀_orth, hdet⟩⟩ 1 (by simp [hR₀_map])
  · refine finish ⟨-R₀, (mem_specialOrthogonalGroup_iff).mpr ⟨?_, ?_⟩⟩ (-1) ?_
    · rw [mem_orthogonalGroup_iff', Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact hR₀_orth_eq
    · simp [Matrix.det_neg, hdet]; norm_num
    · ext i j; simp [← hR₀_map]

/-- Every continuous group automorphism of $\mathrm{SO}(3)$ is inner. -/
theorem exists_eq_conj_of_continuousAut_so3
    (ψ : TauCeti.ContinuousAut (specialOrthogonalGroup (Fin 3) ℝ)) :
    ∃ R : specialOrthogonalGroup (Fin 3) ℝ, ψ = TauCeti.ContinuousAut.conj R := by
  let ρ₁ : TauCeti.SU2 →* unitaryGroup (Fin 3) ℂ := so3ToUnitaryHom.comp TauCeti.SU2.toSO3
  let ρ₂ : TauCeti.SU2 →* unitaryGroup (Fin 3) ℂ :=
    so3ToUnitaryHom.comp (ψ.toMonoidHom.comp TauCeti.SU2.toSO3)
  let π₁ : ContRepresentation ℂ TauCeti.SU2 (Fin 3 → ℂ) := unitaryContRep ρ₁
  let π₂ : ContRepresentation ℂ TauCeti.SU2 (Fin 3 → ℂ) := unitaryContRep ρ₂
  have hπ₁_cont : Continuous π₁ :=
    continuous_unitaryContRep (continuous_so3ToUnitaryHom.comp TauCeti.SU2.continuous_toSO3)
  have hπ₂_cont : Continuous π₂ :=
    continuous_unitaryContRep
      (continuous_so3ToUnitaryHom.comp (ψ.continuous_toFun.comp TauCeti.SU2.continuous_toSO3))
  have hπ₁_irr : Representation.IsIrreducible π₁.toRepresentation :=
    unitaryContRep_toRepresentation ρ₁ ▸ (MonoidHom.isIrreducible_comp_surjective_iff
      TauCeti.SU2.toSO3 TauCeti.SU2.toSO3_surjective _).mpr so3Rep_isIrreducible
  have hπ₂_irr : Representation.IsIrreducible π₂.toRepresentation :=
    unitaryContRep_toRepresentation ρ₂ ▸ (MonoidHom.isIrreducible_comp_surjective_iff
      (ψ.toMonoidHom.comp TauCeti.SU2.toSO3)
      (ψ.surjective.comp TauCeti.SU2.toSO3_surjective) _).mpr so3Rep_isIrreducible
  obtain ⟨d₁, ⟨e₁⟩, -⟩ := TauCeti.SU2.existsUnique_nonempty_equiv_symPower π₁ hπ₁_cont hπ₁_irr
  obtain ⟨d₂, ⟨e₂⟩, -⟩ := TauCeti.SU2.existsUnique_nonempty_equiv_symPower π₂ hπ₂_cont hπ₂_irr
  have hd₁ : d₁ = 2 := by
    have h := e₁.toLinearEquiv.finrank_eq
    rw [TauCeti.SU2.finrank_symPower, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hd₂ : d₂ = 2 := by
    have h := e₂.toLinearEquiv.finrank_eq
    rw [TauCeti.SU2.finrank_symPower, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  subst hd₁; subst hd₂
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_intertwining_su2
    (fun g ↦ by rw [toMatrix_unitaryContRep]; exact (ρ₁ g).2)
    (fun g ↦ by rw [toMatrix_unitaryContRep]; exact (ρ₂ g).2)
    hπ₁_irr (e₁.symm.trans e₂)
  refine exists_so3_conj_of_unitary_intertwiner ψ U fun x ↦ ?_
  obtain ⟨g, rfl⟩ := TauCeti.SU2.toSO3_surjective x
  have hg := hU g; rwa [toMatrix_unitaryContRep, toMatrix_unitaryContRep] at hg

/-- The continuous outer automorphism group $\mathrm{Out}_{\mathrm{cts}}(\mathrm{SO}(3))$ is
trivial. -/
theorem subsingleton_continuousOut_so3 :
    Subsingleton (TauCeti.ContinuousOut (specialOrthogonalGroup (Fin 3) ℝ)) :=
  subsingleton_continuousOut_of_forall_conj exists_eq_conj_of_continuousAut_so3

private theorem subsingleton_continuousOut_of_continuousMulEquiv {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (hG : Subsingleton (TauCeti.ContinuousOut G)) :
    Subsingleton (TauCeti.ContinuousOut H) := by
  refine subsingleton_continuousOut_of_forall_conj fun ψ ↦ ?_
  let φ : TauCeti.ContinuousAut G := (e.trans ψ).trans e.symm
  obtain ⟨g, hg⟩ := TauCeti.ContinuousOut.mk_eq_one_iff.mp
    (Subsingleton.elim (φ : TauCeti.ContinuousOut G) 1)
  refine ⟨e g, TauCeti.ContinuousAut.eq_conj_of_toMulAut_eq_conj ?_⟩
  ext x : 1
  have hgx := congrArg (fun f : MulAut G ↦ e (f (e.symm x))) hg
  simp only [TauCeti.ContinuousAut.coe_toMulAut, MulAut.conj_apply, map_mul, map_inv,
    ContinuousMulEquiv.apply_symm_apply] at hgx
  simpa [φ] using hgx.symm

private theorem mem_torus_and_sq_eq_one_of_mem_ker_symPower {d : ℕ} (hdpos : 0 < d)
    {g : TauCeti.SU2} (hg : g ∈ (TauCeti.SU2.symPower d).ker) :
    ∃ z : Circle, g = TauCeti.SU2.torusHom z ∧ ((z : ℂ) = 1 ∨ (z : ℂ) = -1) := by
  rw [MonoidHom.mem_ker] at hg
  let b := Pi.basisFun ℂ (Fin 2)
  have hcol : ∀ (i j : Fin 2), (b.repr ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ b j)) i =
      (g : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j ↦ by simp [b, Pi.basisFun_repr]
  have hoff : ∀ {a c : Fin 2}, a ≠ c → (g : Matrix (Fin 2) (Fin 2) ℂ) a c = 0 := by
    intro a c hac
    have hv : TauCeti.SU2.symPower d g (⨂ₛ[ℂ] (_ : Fin d), b c) =
        ⨂ₛ[ℂ] (_ : Fin d), b c := by rw [hg]; rfl
    rw [TauCeti.SU2.symPower_apply_tprod] at hv
    have hrep := congrArg (fun x ↦ (b.symmetricPower d).repr x (Sym.ofFn fun _ ↦ a)) hv
    rw [Module.Basis.symmetricPower_repr_tprod_apply_ofFn_const,
      Module.Basis.symmetricPower_repr_tprod_apply_ofFn_const] at hrep
    have hca : (b.repr (b c)) a = 0 := by simp [b, Pi.basisFun_repr, hac.symm]
    simp only [hcol, hca, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      zero_pow hdpos.ne'] at hrep
    exact eq_zero_of_pow_eq_zero hrep
  obtain ⟨z, rfl⟩ := TauCeti.SU2.mem_torus_iff_exists_torusHom.mp
    (TauCeti.SU2.mem_torus_iff.mpr fun i j hij ↦ hoff hij)
  have hz_wt : ∀ i : Fin (d + 1), (z : ℂ) ^ TauCeti.SU2.weight d i = 1 := fun i ↦ by
    have hv : TauCeti.SU2.symPower d (TauCeti.SU2.torusHom z) (TauCeti.SU2.weightBasis d i) =
        TauCeti.SU2.weightBasis d i := by rw [hg]; rfl
    rw [TauCeti.SU2.symPower_torusHom_weightBasis] at hv
    simpa using congrArg (fun x ↦ (TauCeti.SU2.weightBasis d).repr x i) hv
  have hz2 : (z : ℂ) ^ (2 : ℤ) = 1 := by
    have hdiff : TauCeti.SU2.weight d ⟨1, by omega⟩ - TauCeti.SU2.weight d 0 = 2 := by
      rw [TauCeti.SU2.weight_def, TauCeti.SU2.weight_zero]; simp
    rw [← hdiff, zpow_sub₀ (Circle.coe_ne_zero z), hz_wt ⟨1, by omega⟩, hz_wt 0, div_one]
  exact ⟨z, rfl, mul_self_eq_one_iff.mp (by simpa [sq] using hz2)⟩

private theorem ker_symPower_eq_bot_of_odd {d : ℕ} (hd : Odd d) :
    (TauCeti.SU2.symPower d).ker = ⊥ := by
  rw [eq_bot_iff]; intro g hg
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact (by decide : ¬ Odd 0) hd)
  obtain ⟨z, rfl, hz_pm⟩ := mem_torus_and_sq_eq_one_of_mem_ker_symPower hdpos hg
  rcases hz_pm with hz1 | hzm1
  · rw [show z = 1 from Subtype.ext hz1, map_one]; exact Subgroup.mem_bot.mpr rfl
  · exfalso
    have hv : TauCeti.SU2.symPower d (TauCeti.SU2.torusHom z)
        (TauCeti.SU2.weightBasis d (Fin.last d)) = TauCeti.SU2.weightBasis d (Fin.last d) := by
      rw [MonoidHom.mem_ker.mp hg]; rfl
    rw [TauCeti.SU2.symPower_torusHom_weightBasis] at hv
    have hlast := congrArg (fun x ↦ (TauCeti.SU2.weightBasis d).repr x (Fin.last d)) hv
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, TauCeti.SU2.weight_last, hzm1, zpow_natCast, hd.neg_one_pow] at hlast
    norm_num at hlast

private theorem ker_symPower_eq_ker_toSO3_of_even {d : ℕ} (hd : Even d) (hdpos : 0 < d) :
    (TauCeti.SU2.symPower d).ker = TauCeti.SU2.toSO3.ker := by
  ext g; constructor
  · intro hg
    obtain ⟨z, rfl, hz_pm⟩ := mem_torus_and_sq_eq_one_of_mem_ker_symPower hdpos hg
    rw [MonoidHom.mem_ker, TauCeti.SU2.toSO3_eq_one_iff]
    rcases hz_pm with hz1 | hzm1
    · left; rw [show z = 1 from Subtype.ext hz1, map_one]; rfl
    · right; rw [show z = -1 from Subtype.ext hzm1, coe_torusHom_neg_one]
  · intro hg
    rw [MonoidHom.mem_ker, TauCeti.SU2.toSO3_eq_one_iff] at hg
    rw [MonoidHom.mem_ker]
    rcases hg with h1 | hm1
    · rw [show g = 1 from Subtype.ext h1, map_one]
    · rw [show g = TauCeti.SU2.torusHom (-1) from Subtype.ext (hm1.trans coe_torusHom_neg_one.symm)]
      apply (TauCeti.SU2.weightBasis d).ext; intro i
      rw [TauCeti.SU2.symPower_torusHom_weightBasis]; obtain ⟨k, hk⟩ := hd
      have hpow1 : ((-1 : Circle) : ℂ) ^ TauCeti.SU2.weight d i = 1 := by
        rw [Circle.coe_neg, Circle.coe_one, show TauCeti.SU2.weight d i = (2 : ℤ) * ((i : ℤ) - k)
          by rw [TauCeti.SU2.weight_def]; omega, _root_.zpow_mul (-1 : ℂ) 2 ((i : ℤ) - k)]
        norm_num
      rw [hpow1, one_smul, one_apply_eq_self]

/-- For every continuous irreducible unitary representation $\rho : \mathrm{SU}(2) \to^*
\mathrm{U}(\iota)$ on a finite index type $\iota$, the unitary normalizer of $\rho(\mathrm{SU}(2))$
equals $\rho(\mathrm{SU}(2)) \cdot Z(\mathrm{U}(\iota))$. -/
theorem normalizer_range_unitary_su2_of_isIrreducible_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ρ : TauCeti.SU2 →* unitaryGroup ι ℂ) (hρ : Continuous ρ)
    (hirr : Representation.IsIrreducible
      ((unitaryGroupRep ι).comp ρ : Representation ℂ TauCeti.SU2 (ι → ℂ))) :
    Subgroup.normalizer (ρ.range : Set (unitaryGroup ι ℂ)) =
      ρ.range ⊔ Subgroup.center (unitaryGroup ι ℂ) := by
  by_cases hcard : Fintype.card ι ≤ 1
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hcomm : ∀ A B : unitaryGroup ι ℂ, A * B = B * A := fun A B ↦ Subtype.ext <| by
      ext i j; simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_subsingleton _ i]
      rw [Subsingleton.elim i j, mul_comm]
    have hN : Subgroup.normalizer (ρ.range : Set (unitaryGroup ι ℂ)) = ⊤ :=
      eq_top_iff.mpr fun g _ ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦ by
        rw [hcomm g x, mul_inv_cancel_right]
    have hC : Subgroup.center (unitaryGroup ι ℂ) = ⊤ :=
      eq_top_iff.mpr fun g _ ↦ Subgroup.mem_center_iff.mpr fun h ↦ hcomm h g
    rw [hN, hC, sup_top_eq]
  · have hm2 : 2 ≤ Fintype.card ι := by omega
    let π : ContRepresentation ℂ TauCeti.SU2 (ι → ℂ) := unitaryContRep ρ
    have hπ_irr : Representation.IsIrreducible π.toRepresentation :=
      unitaryContRep_toRepresentation ρ ▸ hirr
    obtain ⟨d, ⟨e⟩, -⟩ :=
      TauCeti.SU2.existsUnique_nonempty_equiv_symPower π (continuous_unitaryContRep hρ) hπ_irr
    have hdim : d + 1 = Fintype.card ι := by
      have h := e.toLinearEquiv.finrank_eq
      rwa [TauCeti.SU2.finrank_symPower, Module.finrank_fintype_fun_eq_card] at h
    have hdpos : 0 < d := by omega
    have hker : ρ.ker = (TauCeti.SU2.symPower d).ker := by
      ext g; simp only [MonoidHom.mem_ker]; constructor
      · intro hg; apply LinearMap.ext; intro v
        have h1 := e.toIntertwiningMap.isIntertwining (TauCeti.SU2.symPower d)
          π.toRepresentation g v
        have hpg : (π.toRepresentation : Representation ℂ TauCeti.SU2 (ι → ℂ)) g = 1 := by
          rw [unitaryContRep_toRepresentation]; ext w i; simp [hg]
        rw [hpg, one_apply_eq_self] at h1
        exact e.toLinearEquiv.injective (by simpa [one_apply_eq_self] using h1)
      · intro hg
        have hπg : (π.toRepresentation : Representation ℂ TauCeti.SU2 (ι → ℂ)) g = 1 := by
          apply LinearMap.ext; intro w; obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
          have h1 := e.toIntertwiningMap.isIntertwining (TauCeti.SU2.symPower d)
            π.toRepresentation g v
          rw [hg, one_apply_eq_self] at h1
          exact h1.symm.trans rfl
        rw [unitaryContRep_toRepresentation] at hπg; apply Subtype.ext
        apply Matrix.ext_iff_mulVec.mpr; intro w
        simpa [unitaryGroupRep_apply] using LinearMap.congr_fun hπg w
    have hout : Subsingleton (TauCeti.ContinuousOut ρ.range) := by
      rcases Nat.even_or_odd d with hd | hd
      · have hker_so3 : ρ.ker = TauCeti.SU2.toSO3.ker :=
          hker.trans (ker_symPower_eq_ker_toSO3_of_even hd hdpos)
        let eAlg : specialOrthogonalGroup (Fin 3) ℝ ≃* ρ.range :=
          ((TauCeti.SU2.quotientKerToSO3.symm.toMulEquiv).trans
            (QuotientGroup.quotientMulEquivOfEq hker_so3.symm)).trans
            (QuotientGroup.quotientKerEquivRange ρ)
        have he_cont : Continuous eAlg := by
          refine (TauCeti.SU2.isCoveringMap_toSO3.isQuotientMap
            TauCeti.SU2.toSO3_surjective).continuous_iff.mpr ?_
          have hcomp : (eAlg ∘ TauCeti.SU2.toSO3 : TauCeti.SU2 → ρ.range) = ρ.rangeRestrict := by
            ext g : 1; dsimp only [Function.comp_apply, eAlg]
            rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
            change (QuotientGroup.quotientKerEquivRange ρ)
              ((QuotientGroup.quotientMulEquivOfEq hker_so3.symm)
                (TauCeti.SU2.quotientKerToSO3.symm (TauCeti.SU2.toSO3 g))) = ρ.rangeRestrict g
            rw [← TauCeti.SU2.quotientKerToSO3_mk g,
              TauCeti.SU2.quotientKerToSO3.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
            rfl
          rw [hcomp]; exact hρ.subtype_mk _
        exact subsingleton_continuousOut_of_continuousMulEquiv
          { he_cont.homeoOfEquivCompactToT2 (f := eAlg.toEquiv) with map_mul' := eAlg.map_mul }
          subsingleton_continuousOut_so3
      · have hinj : Function.Injective ρ :=
          (MonoidHom.ker_eq_bot_iff ρ).mp (hker.trans (ker_symPower_eq_bot_of_odd hd))
        let eAlg : TauCeti.SU2 ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
          ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab), ρ.rangeRestrict_surjective⟩
        exact subsingleton_continuousOut_of_continuousMulEquiv
          { (hρ.subtype_mk _).homeoOfEquivCompactToT2 (f := eAlg.toEquiv) with
            map_mul' := eAlg.map_mul } TauCeti.SU2.subsingleton_continuousOut
    exact Representation.normalizer_unitary_eq_of_isIrreducible_of_subsingleton ρ.range
      ((isIrreducible_unitaryInclusionRep_range_iff ρ).mpr hirr)

/-- For every continuous irreducible unitary representation $\rho : \mathrm{SU}(2) \to^*
\mathrm{U}(n)$, the unitary normalizer of $\rho(\mathrm{SU}(2))$ equals
$\rho(\mathrm{SU}(2)) \cdot Z(\mathrm{U}(n))$. -/
theorem normalizer_range_unitary_su2_of_isIrreducible {n : ℕ}
    (ρ : TauCeti.SU2 →* unitaryGroup (Fin n) ℂ) (hρ : Continuous ρ)
    (hirr : Representation.IsIrreducible
      ((unitaryGroupRep (Fin n)).comp ρ : Representation ℂ TauCeti.SU2 (Fin n → ℂ))) :
    Subgroup.normalizer (ρ.range : Set (unitaryGroup (Fin n) ℂ)) =
      ρ.range ⊔ Subgroup.center (unitaryGroup (Fin n) ℂ) :=
  normalizer_range_unitary_su2_of_isIrreducible_fintype ρ hρ hirr

end SO3OuterAndNormalizer

/-! ### 3. The $4$-dimensional principal $\mathrm{SU}(2)$ in $\mathrm{Sp}(2)$ -/

section PrincipalSU2InSp2

private noncomputable def sp2ToComplex4Mat (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q ↦ Quaternion.toComplexMatrix (M p.1 q.1) p.2 q.2
private theorem sp2ToComplex4Mat_one : sp2ToComplex4Mat 1 = 1 := by
  ext p q; by_cases h1 : p.1 = q.1 <;> simp [sp2ToComplex4Mat, Matrix.one_apply, h1, Prod.ext_iff]
private theorem sp2ToComplex4Mat_mul (A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    sp2ToComplex4Mat (A * B) = sp2ToComplex4Mat A * sp2ToComplex4Mat B := by
  ext p q; simp only [sp2ToComplex4Mat, Matrix.mul_apply, map_sum, map_mul, Fintype.sum_prod_type]
  rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_apply]
private theorem sp2ToComplex4Mat_star (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    sp2ToComplex4Mat (star A) = star (sp2ToComplex4Mat A) := by
  ext p q; simp [sp2ToComplex4Mat, map_star, Matrix.star_apply]
private theorem sp2ToComplex4Mat_injective : Function.Injective sp2ToComplex4Mat := fun _ _ h ↦
  Matrix.ext fun a b ↦ Quaternion.toComplexMatrix_injective <|
    Matrix.ext fun i j ↦ congrFun (congrFun h (a, i)) (b, j)
/-- Embedding of the compact symplectic group $\mathrm{Sp}(2) = \mathrm{U}(M_2(\mathbb{H}))$
into $\mathrm{U}(4)$ via `Quaternion.toComplexMatrix` on each $2 \times 2$ block. -/
noncomputable def sp2ToUnitary4Hom :
    unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) →* unitaryGroup (Fin 2 × Fin 2) ℂ where
  toFun M := ⟨sp2ToComplex4Mat M.1, Unitary.mem_iff.mpr
    ⟨by rw [← sp2ToComplex4Mat_star, ← sp2ToComplex4Mat_mul,
          (Unitary.mem_iff.mp M.2).1, sp2ToComplex4Mat_one],
     by rw [← sp2ToComplex4Mat_star, ← sp2ToComplex4Mat_mul,
          (Unitary.mem_iff.mp M.2).2, sp2ToComplex4Mat_one]⟩⟩
  map_one' := Subtype.ext sp2ToComplex4Mat_one
  map_mul' A B := Subtype.ext (sp2ToComplex4Mat_mul A.1 B.1)
/-- Entrywise evaluation of `Matrix.sp2ToUnitary4Hom`. -/
@[simp]
theorem sp2ToUnitary4Hom_apply (M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (p q : Fin 2 × Fin 2) :
    (sp2ToUnitary4Hom M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) p q =
      Quaternion.toComplexMatrix (M.1 p.1 q.1) p.2 q.2 := by rfl
/-- `Matrix.sp2ToUnitary4Hom` is injective. -/
theorem sp2ToUnitary4Hom_injective : Function.Injective sp2ToUnitary4Hom :=
  fun _ _ h ↦ Subtype.ext (sp2ToComplex4Mat_injective (congrArg Subtype.val h))
private theorem sp2ToUnitary4Hom_neg_one :
    sp2ToUnitary4Hom (-1) = unitaryCenterHom (Fin 2 × Fin 2) (-1) := by
  apply Subtype.ext; ext p q
  change Quaternion.toComplexMatrix ((-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) p.1 q.1) p.2 q.2 = _
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [coe_unitaryCenterHom, h1, h2, Matrix.one_apply, Prod.ext_iff, Circle.coe_neg,
      Circle.coe_one]

/-- `Matrix.sp2ToUnitary4Hom` is continuous. -/
theorem continuous_sp2ToUnitary4Hom : Continuous sp2ToUnitary4Hom := by
  refine Continuous.subtype_mk (continuous_matrix fun p q ↦ ?_) _
  have hcomp (f : ℍ[ℝ] → ℝ) (hf : Continuous f) :
      Continuous fun M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ↦ (f (M.1 p.1 q.1) : ℂ) :=
    Complex.continuous_ofReal.comp <| hf.comp <|
      (continuous_apply q.1).comp ((continuous_apply p.1).comp continuous_subtype_val)
  have hre := hcomp (fun x ↦ x.re) Quaternion.continuous_re
  have himI := hcomp (fun x ↦ x.imI) Quaternion.continuous_imI
  have himJ := hcomp (fun x ↦ x.imJ) Quaternion.continuous_imJ
  have himK := hcomp (fun x ↦ x.imK) Quaternion.continuous_imK
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  rcases (by fin_cases p2 <;> decide : p2 = 0 ∨ p2 = 1) with rfl | rfl <;>
    rcases (by fin_cases q2 <;> decide : q2 = 0 ∨ q2 = 1) with rfl | rfl <;>
    change Continuous fun M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ↦
      Quaternion.toComplexMatrix (M.1 p1 q1) _ _ <;>
    simp only [Quaternion.toComplexMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · exact hre.add (himI.mul continuous_const)
  · exact himJ.add (himK.mul continuous_const)
  · exact himJ.neg.add (himK.mul continuous_const)
  · exact hre.sub (himI.mul continuous_const)

/-- A scalar unitary matrix `c • 1` ($c \in S^1$) lies in the image of
`Matrix.sp2ToUnitary4Hom` if and only if $c = 1$ or $c = -1$. -/
theorem mem_range_sp2ToUnitary4Hom_center (c : Circle) :
    unitaryCenterHom (Fin 2 × Fin 2) c ∈ sp2ToUnitary4Hom.range ↔
      (c : ℂ) = 1 ∨ (c : ℂ) = -1 := by
  constructor
  · rintro ⟨M, hM⟩
    have h00 := congrArg (fun U : unitaryGroup (Fin 2 × Fin 2) ℂ ↦
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (0, 0) (0, 0)) hM
    have h01 := congrArg (fun U : unitaryGroup (Fin 2 × Fin 2) ℂ ↦
      (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (0, 1) (0, 1)) hM
    simp only [sp2ToUnitary4Hom_apply, Quaternion.toComplexMatrix_apply, coe_unitaryCenterHom,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    have him : (M.1 0 0).imI = 0 := by
      have hsub := congrArg Complex.im (h00.trans h01.symm)
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
        zero_sub] at hsub
      linarith
    have hcre : (c : ℂ) = ((M.1 0 0).re : ℂ) := by rw [← h00, him]; simp
    have hnorm : |(M.1 0 0).re| = 1 := by
      have h1 : ‖((M.1 0 0).re : ℂ)‖ = 1 := by
        rw [← hcre]; exact mem_sphere_zero_iff_norm.mp c.2
      simpa [Complex.norm_real, Real.norm_eq_abs] using h1
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h | h <;>
      [left; right] <;> simp [hcre, h]
  · rintro (hc1 | hcm1)
    · exact ⟨1, by rw [show c = 1 from Subtype.ext hc1, map_one, map_one]⟩
    · exact ⟨-1, by rw [show c = -1 from Subtype.ext hcm1, sp2ToUnitary4Hom_neg_one]⟩

private noncomputable def qPair (a b : ℂ) : ℍ[ℝ] :=
  Quaternion.ofComplex a + Quaternion.ofComplex b * (TauCeti.Quaternion.jUnit : ℍ[ℝ])
private theorem qPair_eq (a b : ℂ) : qPair a b = ⟨a.re, a.im, b.re, b.im⟩ := by
  rw [qPair, Quaternion.coe_ofComplex, TauCeti.Quaternion.coe_jUnit]
  ext <;> simp [Quaternion.coeComplex]
private theorem toComplexMatrix_qPair (a b : ℂ) :
    Quaternion.toComplexMatrix (qPair a b) = !![a, b; -star b, star a] := by
  rw [qPair_eq, Quaternion.toComplexMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
private theorem star_qPair (a b : ℂ) : star (qPair a b) = qPair (star a) (-b) := by
  rw [qPair_eq, qPair_eq]; ext <;> simp
private theorem continuous_qPair {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ qPair (f x) (g x) := by
  have h : ∀ a b : ℂ, qPair a b = (a.re : ℍ[ℝ]) + a.im • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) +
      b.re • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) + b.im • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := fun a b ↦ by
    rw [qPair_eq]; ext <;> simp
  simp only [h]
  exact (((Quaternion.continuous_coe.comp (Complex.continuous_re.comp hf)).add
    ((Complex.continuous_im.comp hf).smul continuous_const)).add
    ((Complex.continuous_re.comp hg).smul continuous_const)).add
    ((Complex.continuous_im.comp hg).smul continuous_const)
private noncomputable def su2PrincipalMat (g : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  let c : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let s3 : ℂ := (Real.sqrt 3 : ℝ)
  !![qPair (c ^ 3) (-(d ^ 3)), qPair (s3 * c ^ 2 * d) (s3 * c * d ^ 2);
     qPair (-(s3 * c ^ 2 * star d)) (-(s3 * star c * d ^ 2)),
     qPair (c * (c * star c - 2 * (d * star d))) (d * (2 * (c * star c) - d * star d))]
private theorem su2_entries (g : TauCeti.SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  have hstar := specialUnitaryGroup.star_eq_adjugate g; rw [Matrix.adjugate_fin_two] at hstar
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    simpa [Matrix.star_apply] using congrArg star (congrFun (congrFun hstar 0) 1)
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    simpa [Matrix.star_apply] using (congrFun (congrFun hstar 0) 0).symm
  have hdet := (mem_specialUnitaryGroup_iff.mp g.2).2; rw [Matrix.det_fin_two, h10, h11] at hdet
  exact ⟨h10, h11, by linear_combination hdet⟩
private theorem star_su2PrincipalMat (g : TauCeti.SU2) :
    star (su2PrincipalMat g) = su2PrincipalMat g⁻¹ := by
  have hinv : ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      star (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hm : ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := Subtype.ext_iff.mp (inv_mul_cancel g)
    rw [← Matrix.mul_one ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ),
      ← mem_unitaryGroup_iff.mp g.2.1, ← Matrix.mul_assoc, hm, Matrix.one_mul]
  have h00 : ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by rw [hinv]; simp [Matrix.star_apply]
  have h01 : ((g⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    rw [hinv, Matrix.star_apply, (su2_entries g).1, star_neg, star_star]
  have hs3 : star ((Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  refine Matrix.ext fun i j ↦ ?_
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [su2PrincipalMat, Matrix.star_apply, star_qPair, h00, h01, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    congr 2 <;>
    (try simp only [star_pow, star_neg, star_mul, star_sub, star_ofNat, star_star, hs3]) <;>
    ring
private def sym3FinRep : Fin 4 → (Fin 3 → Fin 2) :=
  ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1], ![0, 0, 0]]
private theorem symFinTwoEquiv_symm_three (j : Fin 4) :
    (TauCeti.symFinTwoEquiv 3).symm j = Sym.ofFn (sym3FinRep j) := by
  apply (TauCeti.symFinTwoEquiv 3).injective
  rw [Equiv.apply_symm_apply, Fin.ext_iff, TauCeti.coe_symFinTwoEquiv_apply, Sym.coe_ofFn]
  fin_cases j <;> simp [sym3FinRep, List.ofFn_succ, ← Multiset.cons_coe, Multiset.coe_nil]
private theorem sym_ofFn_eq_symFinTwoEquiv_symm_iff (p : Fin 3 → Fin 2) (i : Fin 4) :
    Sym.ofFn p = (TauCeti.symFinTwoEquiv 3).symm i ↔
      (if p 0 = 0 then 1 else 0) + (if p 1 = 0 then 1 else 0) +
        (if p 2 = 0 then 1 else 0) = (i : ℕ) := by
  rw [← (TauCeti.symFinTwoEquiv 3).eq_symm_apply.symm, Fin.ext_iff,
    TauCeti.coe_symFinTwoEquiv_apply, Sym.coe_ofFn, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero]
  simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.count_cons, Multiset.count_zero,
    Nat.zero_add, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, @eq_comm _ (0 : Fin 2)]
  omega

private def sym3RowSum (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) : ℂ :=
  let c0 := sym3FinRep j 0; let c1 := sym3FinRep j 1; let c2 := sym3FinRep j 2
  ![M 1 c0 * M 1 c1 * M 1 c2,
    M 0 c0 * M 1 c1 * M 1 c2 + M 1 c0 * M 0 c1 * M 1 c2 + M 1 c0 * M 1 c1 * M 0 c2,
    M 0 c0 * M 0 c1 * M 1 c2 + M 0 c0 * M 1 c1 * M 0 c2 + M 1 c0 * M 0 c1 * M 0 c2,
    M 0 c0 * M 0 c1 * M 0 c2] i

private theorem weightBasis3_repr_symPower (g : TauCeti.SU2) (i j : Fin 4) :
    (TauCeti.SU2.weightBasis 3).repr
        (TauCeti.SU2.symPower 3 g (TauCeti.SU2.weightBasis 3 j)) i =
      sym3RowSum (g : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  let b2 := Pi.basisFun ℂ (Fin 2); let bS := b2.symmetricPower 3
  have hwj : TauCeti.SU2.weightBasis 3 j = ⨂ₛ[ℂ] k, b2 (sym3FinRep j k) := by
    rw [TauCeti.SU2.weightBasis_apply, symFinTwoEquiv_symm_three, Module.Basis.symmetricPower_apply,
      SymmetricPower.tprodOfSym_ofFn]
  have hrepr : ∀ w : SymmetricPower ℂ (Fin 3) (Fin 2 → ℂ),
      (TauCeti.SU2.weightBasis 3).repr w i = bS.repr w ((TauCeti.symFinTwoEquiv 3).symm i) := by
    intro w
    conv_rhs =>
      rw [← (TauCeti.SU2.weightBasis 3).sum_repr w]
      simp only [map_sum, map_smul, TauCeti.SU2.weightBasis_apply]
      dsimp only [bS, b2]
      rw [← Finsupp.lapply_apply (R := ℂ), map_sum]
    simp only [Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, (TauCeti.symFinTwoEquiv 3).symm.injective.eq_iff, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrepr, hwj, TauCeti.SU2.symPower_apply_tprod, Module.Basis.symmetricPower_repr_tprod_apply]
  have hcol : ∀ a c : Fin 2, b2.repr ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ b2 c) a =
      (g : Matrix (Fin 2) (Fin 2) ℂ) a c := fun a c ↦ by simp [b2, Pi.basisFun_repr]
  simp only [hcol]; rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  let e3 : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    ⟨fun ⟨a, b, c⟩ ↦ ![a, b, c], fun p ↦ (p 0, p 1, p 2),
      fun ⟨_, _, _⟩ ↦ rfl, fun p ↦ by ext k; fin_cases k <;> rfl⟩
  refine (Fintype.sum_equiv e3.symm _ (fun t ↦
    if (if t.1 = 0 then 1 else 0) + (if t.2.1 = 0 then 1 else 0) +
        (if t.2.2 = 0 then 1 else 0) = (i : ℕ)
    then (g : Matrix (Fin 2) (Fin 2) ℂ) t.1 (sym3FinRep j 0) *
      (g : Matrix (Fin 2) (Fin 2) ℂ) t.2.1 (sym3FinRep j 1) *
      (g : Matrix (Fin 2) (Fin 2) ℂ) t.2.2 (sym3FinRep j 2) else 0) fun p ↦ ?_).trans ?_
  · simp [e3, Set.indicator_apply, sym_ofFn_eq_symFinTwoEquiv_symm_iff,
      Fin.prod_univ_three, mul_assoc]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> simp [sym3RowSum]; ring

private def idxEquiv3 : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun := ![(0, 1), (1, 1), (1, 0), (0, 0)]
  invFun p := if p.1 = 0 then (if p.2 = 0 then 3 else 0) else (if p.2 = 0 then 2 else 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
private noncomputable def u3 : Fin 4 → ℂˣ :=
  let s3 : ℂ := (Real.sqrt 3 : ℝ)
  have h3 : s3 * (s3 / 3) = 1 := by
    have hsq : s3 * s3 = 3 := by
      dsimp [s3]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [mul_div_assoc', hsq]; norm_num
  ![-1, ⟨s3, s3 / 3, h3, by rw [mul_comm, h3]⟩, ⟨s3, s3 / 3, h3, by rw [mul_comm, h3]⟩, 1]
private noncomputable def b3 :
    Module.Basis (Fin 2 × Fin 2) ℂ (SymmetricPower ℂ (Fin 3) (Fin 2 → ℂ)) :=
  ((TauCeti.SU2.weightBasis 3).unitsSMul u3).reindex idxEquiv3
private theorem sp2ToComplex4Mat_su2PrincipalMat (g : TauCeti.SU2) :
    sp2ToComplex4Mat (su2PrincipalMat g) =
      LinearMap.toMatrix b3 b3 (TauCeti.SU2.symPower 3 g) := by
  have hs3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hs3_star : star ((Real.sqrt 3 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  obtain ⟨h10, h11, _⟩ := su2_entries g
  refine Matrix.ext fun p q ↦ ?_
  obtain ⟨i, rfl⟩ := idxEquiv3.surjective p; obtain ⟨j, rfl⟩ := idxEquiv3.surjective q
  have hrhs : LinearMap.toMatrix b3 b3 (TauCeti.SU2.symPower 3 g) (idxEquiv3 i) (idxEquiv3 j) =
      ((u3 i)⁻¹ : ℂˣ) * ((u3 j : ℂ) * sym3RowSum (g : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    have hrepr_smul : ((TauCeti.SU2.weightBasis 3).repr
        (TauCeti.SU2.symPower 3 g ((u3 j : ℂ) • TauCeti.SU2.weightBasis 3 j))) i =
        (u3 j : ℂ) * sym3RowSum (g : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, weightBasis3_repr_symPower]
    dsimp only [b3]
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply,
      Module.Basis.repr_reindex_apply, Module.Basis.repr_unitsSMul, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Units.smul_def, smul_eq_mul, Units.smul_def, hrepr_smul]
  rw [hrhs]
  fin_cases i <;> fin_cases j <;>
    simp [sp2ToComplex4Mat, su2PrincipalMat, toComplexMatrix_qPair, idxEquiv3, u3,
      sym3RowSum, sym3FinRep, h10, h11, hs3_star] <;>
    ring_nf <;> simp only [hs3_sq] <;> ring
private theorem su2PrincipalMat_mem_unitary (g : TauCeti.SU2) :
    su2PrincipalMat g ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hu : su2PrincipalMat 1 = 1 := sp2ToComplex4Mat_injective <| by
    rw [sp2ToComplex4Mat_su2PrincipalMat, map_one, LinearMap.toMatrix_one, sp2ToComplex4Mat_one]
  have hmul : ∀ a b : TauCeti.SU2, su2PrincipalMat (a * b) =
      su2PrincipalMat a * su2PrincipalMat b := fun a b ↦ sp2ToComplex4Mat_injective <| by
    rw [sp2ToComplex4Mat_mul, sp2ToComplex4Mat_su2PrincipalMat, sp2ToComplex4Mat_su2PrincipalMat,
      sp2ToComplex4Mat_su2PrincipalMat, map_mul, LinearMap.toMatrix_mul]
  rw [Unitary.mem_iff, star_su2PrincipalMat, ← hmul, ← hmul, mul_inv_cancel, inv_mul_cancel]
  exact ⟨hu, hu⟩
/-- The principal embedding $V_4(\mathrm{SU}(2)) \hookrightarrow \mathrm{Sp}(2)$ realized by
the $4$-dimensional irreducible representation $\mathrm{Sym}^3(\mathbb{C}^2)$ of
$\mathrm{SU}(2)$. -/
noncomputable def su2PrincipalSp2Hom :
    TauCeti.SU2 →* unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) where
  toFun g := ⟨su2PrincipalMat g, su2PrincipalMat_mem_unitary g⟩
  map_one' := Subtype.ext <| sp2ToComplex4Mat_injective <| by
    change sp2ToComplex4Mat (su2PrincipalMat 1) = sp2ToComplex4Mat 1
    rw [sp2ToComplex4Mat_su2PrincipalMat, map_one, LinearMap.toMatrix_one, sp2ToComplex4Mat_one]
  map_mul' a b := Subtype.ext <| sp2ToComplex4Mat_injective <| by
    change sp2ToComplex4Mat (su2PrincipalMat (a * b)) =
      sp2ToComplex4Mat (su2PrincipalMat a * su2PrincipalMat b)
    rw [sp2ToComplex4Mat_mul, sp2ToComplex4Mat_su2PrincipalMat, sp2ToComplex4Mat_su2PrincipalMat,
      sp2ToComplex4Mat_su2PrincipalMat, map_mul, LinearMap.toMatrix_mul]

/-- The $(0,0)$-entry of `Matrix.su2PrincipalSp2Hom`. -/
@[simp]
theorem su2PrincipalSp2Hom_apply_zero_zero (g : TauCeti.SU2) :
    (su2PrincipalSp2Hom g).1 0 0 =
      Quaternion.ofComplex ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 3) -
        Quaternion.ofComplex ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ 3) *
          (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by
  change qPair ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 3)
      (-((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ 3)) = _
  simp [qPair, map_neg, sub_eq_add_neg]
/-- The $(0,1)$-entry of `Matrix.su2PrincipalSp2Hom`. -/
@[simp]
theorem su2PrincipalSp2Hom_apply_zero_one (g : TauCeti.SU2) :
    (su2PrincipalSp2Hom g).1 0 1 =
      Quaternion.ofComplex ((Real.sqrt 3 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 *
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) +
        Quaternion.ofComplex ((Real.sqrt 3 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ 2) * (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by rfl
/-- The $(1,0)$-entry of `Matrix.su2PrincipalSp2Hom`. -/
@[simp]
theorem su2PrincipalSp2Hom_apply_one_zero (g : TauCeti.SU2) :
    (su2PrincipalSp2Hom g).1 1 0 =
      -(Quaternion.ofComplex ((Real.sqrt 3 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 *
          star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)) +
        Quaternion.ofComplex ((Real.sqrt 3 : ℂ) * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ 2) * (TauCeti.Quaternion.jUnit : ℍ[ℝ])) := by
  change qPair (-((Real.sqrt 3 : ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 *
      star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)))
    (-((Real.sqrt 3 : ℂ) * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ 2)) = _
  simp [qPair, map_neg]; abel
/-- The $(1,1)$-entry of `Matrix.su2PrincipalSp2Hom`. -/
@[simp]
theorem su2PrincipalSp2Hom_apply_one_one (g : TauCeti.SU2) :
    (su2PrincipalSp2Hom g).1 1 1 =
      Quaternion.ofComplex ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
            2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)))) +
        Quaternion.ofComplex ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
          (2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) -
            (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1))) *
          (TauCeti.Quaternion.jUnit : ℍ[ℝ]) := by rfl
/-- The $4$-dimensional principal $\mathrm{SU}(2)$ subgroup $V_4(\mathrm{SU}(2)) \le
\mathrm{Sp}(2)$. -/
noncomputable def su2PrincipalSp2 : Subgroup (unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) :=
  su2PrincipalSp2Hom.range
/-- Definitional unfolding of `Matrix.su2PrincipalSp2`. -/
theorem su2PrincipalSp2_def : su2PrincipalSp2 = su2PrincipalSp2Hom.range := by rfl
/-- Membership characterization for `Matrix.su2PrincipalSp2`. -/
@[simp]
theorem mem_su2PrincipalSp2_iff {M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])} :
    M ∈ su2PrincipalSp2 ↔ ∃ g : TauCeti.SU2, su2PrincipalSp2Hom g = M := by rfl

/-- `Matrix.su2PrincipalSp2Hom` is injective. -/
theorem su2PrincipalSp2Hom_injective : Function.Injective su2PrincipalSp2Hom := by
  rw [injective_iff_map_eq_one]; intro g hg
  have h00 := congrArg (fun M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ↦ M.1 0 0) hg
  have h11 := congrArg (fun M : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ↦ M.1 1 1) hg
  have hq1 : (1 : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])).1 0 0 = qPair 1 0 := by
    rw [qPair_eq]; ext <;> simp
  have hq1' : (1 : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])).1 1 1 = qPair 1 0 := by
    rw [qPair_eq]; ext <;> simp
  rw [hq1] at h00; rw [hq1'] at h11
  change qPair ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 3)
      (-((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ^ 3)) = qPair 1 0 at h00
  have hc00 := congrArg Quaternion.toComplexMatrix h00
  rw [toComplexMatrix_qPair, toComplexMatrix_qPair] at hc00
  have hd : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simpa using congrFun (congrFun hc00 0) 1
  have hc : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
    have hnorm := (su2_entries g).2.2; rw [hd, zero_mul, add_zero] at hnorm
    change qPair ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        2 * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1))))
      _ = qPair 1 0 at h11
    have hc11 := congrFun (congrFun (congrArg Quaternion.toComplexMatrix h11) 0) 0
    simp only [toComplexMatrix_qPair, Matrix.of_apply, Matrix.cons_val_zero] at hc11
    rw [hd, zero_mul, mul_zero, sub_zero, hnorm, mul_one] at hc11; exact hc11
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [hc, hd, (su2_entries g).1, (su2_entries g).2.1]

/-- `Matrix.su2PrincipalSp2Hom` sends $-I_2 \in \mathrm{SU}(2)$ to $-I_2 \in \mathrm{Sp}(2)$. -/
theorem su2PrincipalSp2Hom_neg_one : su2PrincipalSp2Hom (TauCeti.SU2.torusHom (-1)) = -1 := by
  have hc : (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = -1 := by
    rw [coe_torusHom_neg_one]; simp
  have hd : (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    rw [coe_torusHom_neg_one]; simp
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change (su2PrincipalMat _) i j = (-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) i j
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl <;>
    (dsimp [su2PrincipalMat]; rw [hc, hd, qPair_eq]; apply Quaternion.ext <;> norm_num)

/-- `Matrix.su2PrincipalSp2Hom` is continuous. -/
theorem continuous_su2PrincipalSp2Hom : Continuous su2PrincipalSp2Hom := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hc : Continuous fun g : TauCeti.SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
  have hd : Continuous fun g : TauCeti.SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
  fin_cases i <;> fin_cases j <;> dsimp [su2PrincipalMat]
  · exact continuous_qPair (hc.pow 3) (hd.pow 3).neg
  · exact continuous_qPair ((continuous_const.mul (hc.pow 2)).mul hd)
      ((continuous_const.mul hc).mul (hd.pow 2))
  · exact continuous_qPair ((continuous_const.mul (hc.pow 2)).mul hd.star).neg
      ((continuous_const.mul hc.star).mul (hd.pow 2)).neg
  · exact continuous_qPair (hc.mul ((hc.mul hc.star).sub (continuous_const.mul (hd.mul hd.star))))
      (hd.mul ((continuous_const.mul (hc.mul hc.star)).sub (hd.mul hd.star)))

/-- The principal subgroup $V_4(\mathrm{SU}(2))$ is closed in $\mathrm{Sp}(2)$. -/
theorem isClosed_su2PrincipalSp2 :
    IsClosed (su2PrincipalSp2 : Set (unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))) := by
  rw [su2PrincipalSp2_def, MonoidHom.coe_range]
  exact (isCompact_range continuous_su2PrincipalSp2Hom).isClosed

private theorem principalSp2_unitary_isIrreducible :
    Representation.IsIrreducible
      ((unitaryGroupRep (Fin 2 × Fin 2)).comp (sp2ToUnitary4Hom.comp su2PrincipalSp2Hom) :
        Representation ℂ TauCeti.SU2 (Fin 2 × Fin 2 → ℂ)) := by
  refine Representation.isIrreducible_of_linearEquiv b3.equivFun (fun g v ↦ ?_)
    (TauCeti.SU2.isIrreducible_symPower 3)
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr b3 b3 (TauCeti.SU2.symPower 3 g) v,
    ← sp2ToComplex4Mat_su2PrincipalMat g]; rfl

/-- The $4$-dimensional principal $\mathrm{SU}(2)$ subgroup $V_4(\mathrm{SU}(2))$ is
self-normalizing in $\mathrm{Sp}(2)$:
$N_{\mathrm{Sp}(2)}(V_4(\mathrm{SU}(2))) = V_4(\mathrm{SU}(2))$. -/
theorem normalizer_su2PrincipalSp2 :
    Subgroup.normalizer (su2PrincipalSp2 : Set (unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))) =
      su2PrincipalSp2 := by
  refine le_antisymm (fun M hM ↦ ?_) Subgroup.le_normalizer
  let ρ : TauCeti.SU2 →* unitaryGroup (Fin 2 × Fin 2) ℂ :=
    sp2ToUnitary4Hom.comp su2PrincipalSp2Hom
  have hnorm : sp2ToUnitary4Hom M ∈
      Subgroup.normalizer (ρ.range : Set (unitaryGroup (Fin 2 × Fin 2) ℂ)) := by
    rw [Subgroup.mem_normalizer_iff]; intro x
    refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · obtain ⟨h, hh⟩ := (Subgroup.mem_normalizer_iff.mp hM (su2PrincipalSp2Hom g)).mp ⟨g, rfl⟩
      exact ⟨h, by rw [← hg]; dsimp only [ρ, MonoidHom.comp_apply]
                   rw [← map_inv, ← map_mul, ← map_mul, hh]⟩
    · obtain ⟨h, hh⟩ := (Subgroup.mem_normalizer_iff.mp hM
        (M⁻¹ * su2PrincipalSp2Hom g * M)).mpr (by simp [mul_assoc, mem_su2PrincipalSp2_iff])
      exact ⟨h, by dsimp only [ρ, MonoidHom.comp_apply] at hg ⊢
                   rw [hh, map_mul, map_mul, map_inv, hg]; simp [mul_assoc]⟩
  have hsup : sp2ToUnitary4Hom M ∈ ρ.range ⊔ Subgroup.center (unitaryGroup (Fin 2 × Fin 2) ℂ) := by
    rw [← normalizer_range_unitary_su2_of_isIrreducible_fintype ρ
      (continuous_sp2ToUnitary4Hom.comp continuous_su2PrincipalSp2Hom)
      principalSp2_unitary_isIrreducible]
    exact hnorm
  obtain ⟨x, ⟨g, rfl⟩, z, hz, hxz⟩ := Subgroup.mem_sup_of_normal_right.mp hsup
  obtain ⟨c, hcz⟩ := mem_center_unitaryGroup_iff.mp hz
  have hz_eq : z = unitaryCenterHom (Fin 2 × Fin 2) c := Subtype.ext (by simp [hcz])
  have hz_range : unitaryCenterHom (Fin 2 × Fin 2) c ∈ sp2ToUnitary4Hom.range :=
    ⟨(su2PrincipalSp2Hom g)⁻¹ * M, by
      rw [map_mul, map_inv, ← hz_eq]
      dsimp only [ρ, MonoidHom.comp_apply] at hxz
      rw [← hxz, inv_mul_cancel_left]⟩
  rcases (mem_range_sp2ToUnitary4Hom_center c).mp hz_range with hc1 | hcm1
  · exact ⟨g, (sp2ToUnitary4Hom_injective (by
      dsimp only [ρ, MonoidHom.comp_apply] at hxz
      simp [← hxz, hz_eq, show c = 1 from Subtype.ext hc1])).symm⟩
  · have hMz : sp2ToUnitary4Hom M =
        sp2ToUnitary4Hom (su2PrincipalSp2Hom (g * TauCeti.SU2.torusHom (-1))) := by
      dsimp only [ρ, MonoidHom.comp_apply] at hxz
      rw [← hxz, hz_eq, show c = -1 from Subtype.ext hcm1, ← sp2ToUnitary4Hom_neg_one,
        ← su2PrincipalSp2Hom_neg_one, ← map_mul, ← map_mul]
    exact ⟨g * TauCeti.SU2.torusHom (-1), (sp2ToUnitary4Hom_injective hMz).symm⟩

/-- The Weyl quotient $N_{\mathrm{Sp}(2)}(V_4(\mathrm{SU}(2))) / V_4(\mathrm{SU}(2))$ is a
subsingleton. -/
theorem subsingleton_su2PrincipalSp2_normalizerQuotient :
    Subsingleton su2PrincipalSp2.normalizerQuotient := by
  rw [QuotientGroup.subsingleton_iff, eq_top_iff]; intro M _
  exact Subgroup.mem_subgroupOf.mpr (normalizer_su2PrincipalSp2.le M.2)

end PrincipalSU2InSp2

end Matrix

end
