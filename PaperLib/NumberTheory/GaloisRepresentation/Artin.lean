module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep

import PaperLib.RepresentationTheory.Tensor.External
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.GaloisLattice.FiniteQuotient

/-!
# Artin Representations, Splitting Fields, Involution Parity, and Local Euler Factors

Algebraic, topological, and local-global theory of Artin representations, unramified subgroup
restrictions, involution eigenspace parity, and local Artin inverse Euler polynomials on `V^I`.

## Main declarations

* `Representation.IsArtin`, `Representation.IsUnramifiedOn`, `Representation.quotientKerRep`,
  `Representation.splittingField`: Artin representations, subgroup unramifiedness, quotient
  descent, and Krull splitting fields.
* `Representation.IsArtin.toContinuousRep`, `Representation.isArtin_tfae`,
  `Representation.IsArtin.quotientKerMulEquivGal`, `Representation.IsArtin.splittingFieldRep`:
  discrete continuity dictionary and Galois splitting-field descent.
* `Representation.plusEigenspace`, `Representation.minusEigenspace`,
  `Representation.involutionEigenEquiv`, `Representation.IsOddAt`: involution eigenspace
  decomposition and oddness parity.
* `Representation.inertiaFrobeniusEndo`, `Representation.conjInvariantsEquiv`,
  `Representation.localEulerPoly`: restricted Frobenius endomorphism on `V^I`, conjugation
  transport, and local Artin inverse Euler polynomial `det(1 - X ρ^I(Φ))`.
-/

public section
open Polynomial
open scoped TensorProduct
namespace Representation
/-! ### Artin representations, unramified subgroups, quotient descent, and splitting fields -/
section Defs
section Artin
variable {E G V : Type*} [Semiring E] [Group G] [TopologicalSpace G] [AddCommMonoid V] [Module E V]
/-- `ρ` is an *Artin representation* if its kernel `ρ.ker` is an open subset of `G`. -/
def IsArtin (ρ : Representation E G V) : Prop := IsOpen (ρ.ker : Set G)

/-- Definitional characterization of `Representation.IsArtin` as openness of `ρ.ker`. -/
theorem isArtin_def (ρ : Representation E G V) : ρ.IsArtin ↔ IsOpen (ρ.ker : Set G) := Iff.rfl

/-- `ρ` is an Artin representation if and only if its kernel `(ρ.ker : Set G)` is open in `G`. -/
@[simp, grind =] theorem isArtin_iff {ρ : Representation E G V} :
    ρ.IsArtin ↔ IsOpen (ρ.ker : Set G) := Iff.rfl

/-- Unpacks `ρ.IsArtin` to openness of `(ρ.ker : Set G)`. -/
theorem IsArtin.isOpen_ker {ρ : Representation E G V} (hρ : ρ.IsArtin) :
    IsOpen (ρ.ker : Set G) := hρ

/-- When multiplication in `G` is separately continuous, `ρ.ker` is closed for Artin `ρ`. -/
theorem IsArtin.isClosed_ker [SeparatelyContinuousMul G] {ρ : Representation E G V}
    (hρ : ρ.IsArtin) : IsClosed (ρ.ker : Set G) := Subgroup.isClosed_of_isOpen ρ.ker hρ
end Artin
section UnramifiedAndQuotient
variable {E G V : Type*} [Semiring E] [Group G] [AddCommMonoid V] [Module E V]
/-- A representation `ρ` of a group `G` is *unramified on* `H ≤ G` if `H ≤ ρ.ker`. -/
def IsUnramifiedOn (H : Subgroup G) (ρ : Representation E G V) : Prop := H ≤ ρ.ker

/-- Definitional characterization of `Representation.IsUnramifiedOn H ρ` as `H ≤ ρ.ker`. -/
theorem isUnramifiedOn_def (H : Subgroup G) (ρ : Representation E G V) :
    ρ.IsUnramifiedOn H ↔ H ≤ ρ.ker := Iff.rfl

/-- `ρ` is unramified on `H` if and only if `H ≤ ρ.ker`. -/
@[simp, grind =] theorem isUnramifiedOn_iff {H : Subgroup G} {ρ : Representation E G V} :
    ρ.IsUnramifiedOn H ↔ H ≤ ρ.ker := Iff.rfl

/-- `ρ` is unramified on `H` if and only if `ρ h = 1` for every `h ∈ H`. -/
theorem isUnramifiedOn_iff_forall_apply_eq_one {H : Subgroup G} {ρ : Representation E G V} :
    ρ.IsUnramifiedOn H ↔ ∀ h ∈ H, ρ h = 1 := Iff.rfl

/-- `ρ` is unramified on `H` if and only if every `h ∈ H` fixes every vector `v : V`. -/
theorem isUnramifiedOn_iff_forall_apply_eq_self {H : Subgroup G} {ρ : Representation E G V} :
    ρ.IsUnramifiedOn H ↔ ∀ h ∈ H, ∀ v : V, ρ h v = v :=
  isUnramifiedOn_iff_forall_apply_eq_one.trans (forall₂_congr fun _ _ ↦ LinearMap.ext_iff)

/-- Every representation is unramified on `⊥`. -/
theorem isUnramifiedOn_bot (ρ : Representation E G V) : ρ.IsUnramifiedOn ⊥ := bot_le

/-- Unramifiedness is downward closed along subgroup inclusions `H₁ ≤ H₂`. -/
theorem IsUnramifiedOn.mono {H₁ H₂ : Subgroup G} {ρ : Representation E G V}
    (h : H₁ ≤ H₂) (hρ : ρ.IsUnramifiedOn H₂) : ρ.IsUnramifiedOn H₁ := h.trans hρ

/-- Faithful quotient representation of `G ⧸ ρ.ker` on `V` obtained by descending `ρ`. -/
def quotientKerRep (ρ : Representation E G V) : Representation E (G ⧸ ρ.ker) V :=
  QuotientGroup.lift ρ.ker ρ le_rfl

/-- Definitional expansion of `Representation.quotientKerRep` as `QuotientGroup.lift`. -/
theorem quotientKerRep_def (ρ : Representation E G V) :
    ρ.quotientKerRep = QuotientGroup.lift ρ.ker ρ le_rfl := by rfl

/-- Evaluating `ρ.quotientKerRep` on the coset of `g : G` recovers `ρ g`. -/
@[simp, grind =] theorem quotientKerRep_mk (ρ : Representation E G V) (g : G) :
    ρ.quotientKerRep (g : G ⧸ ρ.ker) = ρ g := by rfl

private lemma quotientKerRep_injective (ρ : Representation E G V) :
    Function.Injective ρ.quotientKerRep := by
  rw [quotientKerRep_def]; exact (QuotientGroup.injective_lift_iff ρ.ker ρ le_rfl).mpr rfl

/-- `ρ.quotientKerRep` on `G ⧸ ρ.ker` has trivial kernel `⊥`. -/
@[simp] theorem quotientKerRep_ker_eq_bot (ρ : Representation E G V) :
    ρ.quotientKerRep.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff ρ.quotientKerRep).mpr ρ.quotientKerRep_injective
end UnramifiedAndQuotient
section SplittingFieldDef
variable {E K L V : Type*} [Semiring E] [Field K] [Field L] [Algebra K L]
  [AddCommMonoid V] [Module E V]
/-- Splitting intermediate field `L^{ker(ρ)}` of `ρ : Representation E Gal(L/K) V`. -/
@[expose] def splittingField (ρ : Representation E Gal(L/K) V) : IntermediateField K L :=
  IntermediateField.fixedField ρ.ker

/-- Definitional expansion of `Representation.splittingField` as the fixed field of `ρ.ker`. -/
theorem splittingField_def (ρ : Representation E Gal(L/K) V) :
    ρ.splittingField = IntermediateField.fixedField ρ.ker := rfl

/-- An element `x : L` belongs to `ρ.splittingField` if and only if every `σ ∈ ρ.ker` fixes `x`. -/
@[simp, grind =] theorem mem_splittingField_iff {ρ : Representation E Gal(L/K) V} {x : L} :
    x ∈ ρ.splittingField ↔ ∀ σ ∈ ρ.ker, σ x = x := IntermediateField.mem_fixedField_iff ρ.ker x
end SplittingFieldDef
end Defs
/-! ### Four-way continuity characterization, compact finiteness, and Galois splitting fields -/
section ContinuityAndSplittingField
section OpenSubgroupCharacterization
variable {E G V : Type*} [Semiring E] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module E V]
/-- `ρ` is Artin if and only if its kernel contains an open subgroup of `G`. -/
theorem isArtin_iff_exists_isOpen_le_ker (ρ : Representation E G V) :
    ρ.IsArtin ↔ ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U ≤ ρ.ker :=
  ⟨fun hρ ↦ ⟨ρ.ker, hρ, le_rfl⟩, fun ⟨_, hU, hle⟩ ↦ Subgroup.isOpen_mono hle hU⟩

/-- `ρ` is Artin if and only if its kernel contains an open normal subgroup of `G`. -/
theorem isArtin_iff_exists_normal_isOpen_le_ker (ρ : Representation E G V) :
    ρ.IsArtin ↔ ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ U ≤ ρ.ker :=
  ⟨fun hρ ↦ ⟨ρ.ker, inferInstance, hρ, le_rfl⟩, fun ⟨_, _, hU, hle⟩ ↦ Subgroup.isOpen_mono hle hU⟩

/-- Every point stabilizer `{g : G | ρ g v = v}` of an Artin representation is open in `G`. -/
theorem IsArtin.isOpen_stabilizer {ρ : Representation E G V} (hρ : ρ.IsArtin) (v : V) :
    IsOpen {g : G | ρ g v = v} := by
  let S : Subgroup G :=
    { carrier := {g : G | ρ g v = v}, one_mem' := by simp
      mul_mem' := fun ha hb ↦ by change ρ (_ * _) v = v; rw [map_mul, mul_apply_eq_comp, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change ρ a⁻¹ v = v
        have h : ρ a v = v := ha
        nth_rw 1 [← h]; rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self] }
  exact Subgroup.isOpen_mono
    (show ρ.ker ≤ S from fun g hg ↦ by
      change ρ g v = v; rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]) hρ
end OpenSubgroupCharacterization
section FiniteStabilizers
variable {E G V : Type*} [Semiring E] [Group G] [TopologicalSpace G]
  [AddCommMonoid V] [Module E V] [Module.Finite E V]
/-- On a finitely generated module `V`, open point stabilizers imply `ρ.IsArtin`. -/
theorem isArtin_of_forall_isOpen_stabilizer (ρ : Representation E G V)
    (hopen : ∀ v : V, IsOpen {g : G | ρ g v = v}) : ρ.IsArtin := ρ.isOpen_ker_of_finite hopen

/-- On a finitely generated module `V`, `ρ` is Artin iff every point stabilizer is open in `G`. -/
theorem isArtin_iff_forall_isOpen_stabilizer [SeparatelyContinuousMul G]
    (ρ : Representation E G V) : ρ.IsArtin ↔ ∀ v : V, IsOpen {g : G | ρ g v = v} :=
  ⟨IsArtin.isOpen_stabilizer, ρ.isArtin_of_forall_isOpen_stabilizer⟩
end FiniteStabilizers
section DiscreteContinuity
variable {E G V : Type*} [Semiring E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module E V] [TopologicalSpace V] [DiscreteTopology V]
/-- For discrete `V`, `(g, v) ↦ ρ g v` is jointly continuous iff every point stabilizer is open. -/
theorem continuous_action_iff_forall_isOpen_stabilizer (ρ : Representation E G V) :
    Continuous (fun p : G × V ↦ ρ p.1 p.2) ↔ ∀ v : V, IsOpen {g : G | ρ g v = v} := by
  rw [continuous_prod_of_discrete_right]
  refine ⟨fun h v ↦ (isOpen_discrete ({v} : Set V)).preimage (h v),
    fun h v ↦ continuous_def.mpr fun S _ ↦ isOpen_iff_forall_mem_open.mpr fun g₀ hg₀ ↦
      ⟨(fun g : G ↦ g₀⁻¹ * g) ⁻¹' {g : G | ρ g v = v}, fun g hg ↦ ?_,
        (h v).preimage (continuous_const.mul continuous_id), ?_⟩⟩
  · have hstab : ρ (g₀⁻¹ * g) v = v := hg
    have hcalc : ρ g v = ρ g₀ v := by
      rw [← mul_inv_cancel_left g₀ g, map_mul, mul_apply_eq_comp, hstab]
    exact Set.mem_preimage.mpr (hcalc.symm ▸ Set.mem_preimage.mp hg₀)
  · change ρ (g₀⁻¹ * g₀) v = v; rw [inv_mul_cancel, map_one, one_apply_eq_self]

/-- Every Artin representation on a discrete module `V` has jointly continuous action. -/
theorem IsArtin.continuous_action {ρ : Representation E G V} (hρ : ρ.IsArtin) :
    Continuous (fun p : G × V ↦ ρ p.1 p.2) :=
  ρ.continuous_action_iff_forall_isOpen_stabilizer.mpr hρ.isOpen_stabilizer

/-- Bundled `TauCeti.ContinuousRep G E V` attached to an Artin representation on discrete `V`. -/
def IsArtin.toContinuousRep {ρ : Representation E G V} (hρ : ρ.IsArtin) :
    TauCeti.ContinuousRep G E V := ⟨ρ, hρ.continuous_action⟩

/-- Definitional expansion of `IsArtin.toContinuousRep`. -/
theorem IsArtin.toContinuousRep_def {ρ : Representation E G V} (hρ : ρ.IsArtin) :
    hρ.toContinuousRep = ⟨ρ, hρ.continuous_action⟩ := by rfl

/-- The underlying representation of `hρ.toContinuousRep` is `ρ`. -/
@[simp] theorem IsArtin.toRepresentation_toContinuousRep {ρ : Representation E G V}
    (hρ : ρ.IsArtin) : hρ.toContinuousRep.toRepresentation = ρ := by rfl

/-- Evaluating `hρ.toContinuousRep` on `g : G` and `v : V` yields `ρ g v`. -/
@[simp, grind =] theorem IsArtin.toContinuousRep_apply {ρ : Representation E G V}
    (hρ : ρ.IsArtin) (g : G) (v : V) : hρ.toContinuousRep g v = ρ g v := by rfl

/-- On a finitely generated discrete module `V`, `ρ` is Artin iff `(g, v) ↦ ρ g v` is continuous. -/
theorem isArtin_iff_continuous_action [Module.Finite E V] (ρ : Representation E G V) :
    ρ.IsArtin ↔ Continuous (fun p : G × V ↦ ρ p.1 p.2) :=
  ρ.isArtin_iff_forall_isOpen_stabilizer.trans ρ.continuous_action_iff_forall_isOpen_stabilizer.symm

/-- Four-way characterization of Artin representations on finitely generated discrete modules. -/
theorem isArtin_tfae [Module.Finite E V] (ρ : Representation E G V) :
    List.TFAE [ρ.IsArtin, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U ≤ ρ.ker,
      Continuous (fun p : G × V ↦ ρ p.1 p.2), ∀ v : V, IsOpen {g : G | ρ g v = v}] := by
  tfae_have 1 ↔ 2 := ρ.isArtin_iff_exists_isOpen_le_ker
  tfae_have 1 ↔ 3 := ρ.isArtin_iff_continuous_action
  tfae_have 3 ↔ 4 := ρ.continuous_action_iff_forall_isOpen_stabilizer
  tfae_finish
end DiscreteContinuity
section CompactGroup
variable {E G V : Type*} [Semiring E] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [CompactSpace G] [AddCommMonoid V] [Module E V]
/-- On a compact group `G`, the quotient `G ⧸ ρ.ker` of an Artin representation is finite. -/
theorem IsArtin.finite_quotient_ker {ρ : Representation E G V} (hρ : ρ.IsArtin) :
    Finite (G ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen ρ.ker hρ

/-- On a compact group `G`, the kernel `ρ.ker` of an Artin representation has finite index. -/
theorem IsArtin.finiteIndex_ker {ρ : Representation E G V} (hρ : ρ.IsArtin) :
    ρ.ker.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ hρ.finite_quotient_ker

/-- On a compact group `G`, an Artin representation has finite operator image in `V →ₗ[E] V`. -/
theorem IsArtin.finite_range {ρ : Representation E G V} (hρ : ρ.IsArtin) :
    (Set.range ρ).Finite := by
  let _ : Finite (G ⧸ ρ.ker) := hρ.finite_quotient_ker
  have hrange : Set.range ρ = Set.range ρ.quotientKerRep := Set.ext fun _ ↦
    ⟨fun ⟨g, hg⟩ ↦ ⟨(g : G ⧸ ρ.ker), (ρ.quotientKerRep_mk g).trans hg⟩,
     fun ⟨q, hq⟩ ↦ let ⟨g, hg⟩ := QuotientGroup.mk_surjective q
       ⟨g, (ρ.quotientKerRep_mk g).symm.trans (hg ▸ hq)⟩⟩
  exact hrange ▸ Set.finite_range ρ.quotientKerRep
end CompactGroup
section GaloisSplittingField
variable {E K L V : Type*} [Semiring E] [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [AddCommMonoid V] [Module E V]
/-- When `L / K` is Galois, `ρ.splittingField` is Galois over `K`. -/
instance instIsGaloisSplittingField (ρ : Representation E Gal(L/K) V) :
    IsGalois K ρ.splittingField := IsGalois.of_fixedField_normal_subgroup ρ.ker

/-- When `L / K` is Galois, `ρ.splittingField` is normal over `K`. -/
instance instNormalSplittingField (ρ : Representation E Gal(L/K) V) :
    Normal K ρ.splittingField := inferInstance

/-- For Artin `ρ` on `Gal(L/K)` (`L / K` Galois), `ρ.splittingField.fixingSubgroup = ρ.ker`. -/
theorem IsArtin.fixingSubgroup_splittingField {ρ : Representation E Gal(L/K) V}
    (hρ : ρ.IsArtin) : ρ.splittingField.fixingSubgroup = ρ.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.ker, hρ.isClosed_ker⟩

/-- For Artin `ρ` on `Gal(L/K)` (`L / K` Galois), `ρ.splittingField` is finite over `K`. -/
theorem IsArtin.finiteDimensional_splittingField {ρ : Representation E Gal(L/K) V}
    (hρ : ρ.IsArtin) : FiniteDimensional K ρ.splittingField :=
  (InfiniteGalois.isOpen_iff_finite ρ.splittingField).mp
    (hρ.fixingSubgroup_splittingField.symm ▸ hρ)

/-- For Artin `ρ` on `Gal(L/K)` (`L / K` Galois), `ρ.splittingField` is Galois. -/
theorem IsArtin.isGalois_splittingField {ρ : Representation E Gal(L/K) V} (hρ : ρ.IsArtin) :
    IsGalois K ρ.splittingField := (InfiniteGalois.normal_iff_isGalois ρ.splittingField).mp
  (hρ.fixingSubgroup_splittingField.symm ▸ inferInstance)

/-- For Artin `ρ` on `Gal(L/K)` (`L / K` Galois), `ρ.splittingField` is normal. -/
theorem IsArtin.normal_splittingField {ρ : Representation E Gal(L/K) V} (hρ : ρ.IsArtin) :
    Normal K ρ.splittingField := @IsGalois.to_normal _ _ _ _ _ hρ.isGalois_splittingField

/-- Canonical isomorphism `(Gal(L/K) ⧸ ρ.ker) ≃* Gal(ρ.splittingField/K)` induced by restriction. -/
noncomputable def IsArtin.quotientKerMulEquivGal {ρ : Representation E Gal(L/K) V}
    (hρ : ρ.IsArtin) : (Gal(L/K) ⧸ ρ.ker) ≃* Gal(ρ.splittingField/K) :=
  InfiniteGalois.normalAutEquivQuotient ⟨ρ.ker, hρ.isClosed_ker⟩

/-- Definitional expansion of `IsArtin.quotientKerMulEquivGal`. -/
theorem IsArtin.quotientKerMulEquivGal_def {ρ : Representation E Gal(L/K) V} (hρ : ρ.IsArtin) :
    hρ.quotientKerMulEquivGal =
      InfiniteGalois.normalAutEquivQuotient ⟨ρ.ker, hρ.isClosed_ker⟩ := by rfl

/-- Evaluating `hρ.quotientKerMulEquivGal` on the coset of `σ : Gal(L/K)` restricts `σ` to
`ρ.splittingField`. -/
@[simp, grind =] theorem IsArtin.quotientKerMulEquivGal_mk {ρ : Representation E Gal(L/K) V}
    (hρ : ρ.IsArtin) (σ : Gal(L/K)) :
    hρ.quotientKerMulEquivGal (σ : Gal(L/K) ⧸ ρ.ker) =
      AlgEquiv.restrictNormalHom ρ.splittingField σ := by rfl

/-- Faithful representation of `Gal(ρ.splittingField/K)` descended from an Artin representation. -/
noncomputable def IsArtin.splittingFieldRep {ρ : Representation E Gal(L/K) V}
    (hρ : ρ.IsArtin) : Representation E Gal(ρ.splittingField/K) V :=
  ρ.quotientKerRep.comp hρ.quotientKerMulEquivGal.symm.toMonoidHom

/-- Definitional expansion of `IsArtin.splittingFieldRep` via `quotientKerRep`. -/
theorem IsArtin.splittingFieldRep_def {ρ : Representation E Gal(L/K) V} (hρ : ρ.IsArtin) :
    hρ.splittingFieldRep =
      ρ.quotientKerRep.comp hρ.quotientKerMulEquivGal.symm.toMonoidHom := by rfl

/-- Evaluating `hρ.splittingFieldRep` on the restriction of `σ : Gal(L/K)` recovers `ρ σ`. -/
@[simp, grind =] theorem IsArtin.splittingFieldRep_restrictNormalHom
    {ρ : Representation E Gal(L/K) V} (hρ : ρ.IsArtin) (σ : Gal(L/K)) :
    hρ.splittingFieldRep (AlgEquiv.restrictNormalHom ρ.splittingField σ) = ρ σ := by
  rw [← hρ.quotientKerMulEquivGal_mk σ, splittingFieldRep_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, quotientKerRep_mk]

/-- `hρ.splittingFieldRep` on `Gal(ρ.splittingField/K)` has trivial kernel `⊥`. -/
@[simp] theorem IsArtin.splittingFieldRep_ker_eq_bot {ρ : Representation E Gal(L/K) V}
    (hρ : ρ.IsArtin) : hρ.splittingFieldRep.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff hρ.splittingFieldRep).mpr <| by
    rw [splittingFieldRep_def]
    exact (quotientKerRep_injective ρ).comp hρ.quotientKerMulEquivGal.symm.injective
end GaloisSplittingField
end ContinuityAndSplittingField
/-! ### Algebraic and functorial permanence of Artin and unramified representations -/
section Permanence
section SemiringOps
variable {E G V₁ V₂ : Type*} [Semiring E] [Group G]
  [AddCommMonoid V₁] [Module E V₁] [AddCommMonoid V₂] [Module E V₂]
/-- Equivariantly isomorphic representations have equal kernels. -/
theorem Equiv.ker_eq_ker {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}
    (e : ρ₁.Equiv ρ₂) : ρ₁.ker = ρ₂.ker := by
  ext g; simp only [MonoidHom.mem_ker, LinearMap.ext_iff, one_apply_eq_self]
  refine ⟨fun h y ↦ ?_, fun h x ↦ e.injective
    ((IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x).trans (h (e x)))⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x).symm.trans (congrArg e (h x))

/-- Equivariantly isomorphic representations are unramified on the same subgroups. -/
theorem Equiv.isUnramifiedOn_iff {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}
    (e : ρ₁.Equiv ρ₂) (H : Subgroup G) : ρ₁.IsUnramifiedOn H ↔ ρ₂.IsUnramifiedOn H := by
  rw [_root_.Representation.isUnramifiedOn_iff, _root_.Representation.isUnramifiedOn_iff,
    e.ker_eq_ker]

/-- Equivariantly isomorphic representations over a topological group are simultaneously Artin. -/
theorem Equiv.isArtin_iff [TopologicalSpace G] {ρ₁ : Representation E G V₁}
    {ρ₂ : Representation E G V₂} (e : ρ₁.Equiv ρ₂) : ρ₁.IsArtin ↔ ρ₂.IsArtin := by
  rw [_root_.Representation.isArtin_iff, _root_.Representation.isArtin_iff, e.ker_eq_ker]

private lemma ker_le_ker_subrepresentation (ρ : Representation E G V₁) (W : Submodule E V₁)
    (hW : ∀ g, W ≤ W.comap (ρ g)) : ρ.ker ≤ (ρ.subrepresentation W hW).ker :=
  fun g hg ↦ MonoidHom.mem_ker.mpr <| LinearMap.ext fun w ↦ Subtype.ext <| by
    change ρ g w.1 = w.1; rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]

/-- Unramifiedness on `H` passes to every `G`-invariant subrepresentation. -/
theorem IsUnramifiedOn.subrepresentation {H : Subgroup G} {ρ : Representation E G V₁}
    (hρ : ρ.IsUnramifiedOn H) (W : Submodule E V₁) (hW : ∀ g, W ≤ W.comap (ρ g)) :
    (ρ.subrepresentation W hW).IsUnramifiedOn H := hρ.trans (ker_le_ker_subrepresentation ρ W hW)

/-- Every `G`-invariant subrepresentation of an Artin representation is Artin. -/
theorem IsArtin.subrepresentation [TopologicalSpace G] [SeparatelyContinuousMul G]
    {ρ : Representation E G V₁} (hρ : ρ.IsArtin) (W : Submodule E V₁)
    (hW : ∀ g, W ≤ W.comap (ρ g)) : (ρ.subrepresentation W hW).IsArtin :=
  Subgroup.isOpen_mono (ker_le_ker_subrepresentation ρ W hW) hρ

/-- The kernel of a binary product `ρ₁.prod ρ₂` is the intersection `ρ₁.ker ⊓ ρ₂.ker`. -/
@[simp, grind =] theorem ker_prod (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    (ρ₁.prod ρ₂).ker = ρ₁.ker ⊓ ρ₂.ker := by
  ext g; simp only [MonoidHom.mem_ker, Subgroup.mem_inf, LinearMap.ext_iff, Prod.forall,
    prod_apply_apply, one_apply_eq_self, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun v₁ ↦ (h v₁ 0).1, fun v₂ ↦ (h 0 v₂).2⟩, fun ⟨h₁, h₂⟩ v₁ v₂ ↦ ⟨h₁ v₁, h₂ v₂⟩⟩

/-- A binary product `ρ₁.prod ρ₂` is unramified on `H` if and only if both factors are. -/
@[grind =] theorem isUnramifiedOn_prod_iff {H : Subgroup G} {ρ₁ : Representation E G V₁}
    {ρ₂ : Representation E G V₂} :
    (ρ₁.prod ρ₂).IsUnramifiedOn H ↔ ρ₁.IsUnramifiedOn H ∧ ρ₂.IsUnramifiedOn H := by
  rw [isUnramifiedOn_iff, isUnramifiedOn_iff, isUnramifiedOn_iff, ker_prod, le_inf_iff]

/-- A binary product `ρ₁.prod ρ₂` is Artin if and only if both `ρ₁` and `ρ₂` are Artin. -/
@[grind =] theorem isArtin_prod_iff [TopologicalSpace G] [SeparatelyContinuousMul G]
    {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂} :
    (ρ₁.prod ρ₂).IsArtin ↔ ρ₁.IsArtin ∧ ρ₂.IsArtin :=
  ⟨fun h ↦ ⟨Subgroup.isOpen_mono (by rw [ker_prod]; exact inf_le_left) h,
    Subgroup.isOpen_mono (by rw [ker_prod]; exact inf_le_right) h⟩,
   fun ⟨h₁, h₂⟩ ↦ by rw [isArtin_iff, ker_prod, Subgroup.coe_inf]; exact h₁.inter h₂⟩
end SemiringOps
section QuotientOp
variable {E G V : Type*} [Ring E] [Group G] [AddCommGroup V] [Module E V]
private lemma ker_le_ker_quotient (ρ : Representation E G V) (W : Submodule E V)
    (hW : ∀ g, W ≤ W.comap (ρ g)) : ρ.ker ≤ (ρ.quotient W hW).ker := fun g hg ↦
  MonoidHom.mem_ker.mpr <| LinearMap.ext fun q ↦ Quotient.inductionOn' q fun v ↦ by
    change Submodule.Quotient.mk (ρ g v) = Submodule.Quotient.mk v
    rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]

/-- Unramifiedness on `H` passes to quotient representations `ρ.quotient W hW`. -/
theorem IsUnramifiedOn.quotient {H : Subgroup G} {ρ : Representation E G V}
    (hρ : ρ.IsUnramifiedOn H) (W : Submodule E V) (hW : ∀ g, W ≤ W.comap (ρ g)) :
    (ρ.quotient W hW).IsUnramifiedOn H := hρ.trans (ker_le_ker_quotient ρ W hW)

/-- Quotient representations of Artin representations are Artin. -/
theorem IsArtin.quotient [TopologicalSpace G] [SeparatelyContinuousMul G]
    {ρ : Representation E G V} (hρ : ρ.IsArtin) (W : Submodule E V)
    (hW : ∀ g, W ≤ W.comap (ρ g)) : (ρ.quotient W hW).IsArtin :=
  Subgroup.isOpen_mono (ker_le_ker_quotient ρ W hW) hρ
end QuotientOp
section MonoidalAndBaseChange
variable {E G V₁ V₂ : Type*} [CommSemiring E] [Group G]
  [AddCommMonoid V₁] [Module E V₁] [AddCommMonoid V₂] [Module E V₂]
private lemma inf_ker_le_ker_tprod (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    ρ₁.ker ⊓ ρ₂.ker ≤ (ρ₁.tprod ρ₂).ker := fun g hg ↦ by
  rcases Subgroup.mem_inf.mp hg with ⟨hg₁, hg₂⟩; rw [MonoidHom.mem_ker] at hg₁ hg₂ ⊢
  ext v₁ v₂; simp [hg₁, hg₂]

/-- Tensor products preserve unramifiedness on `H`. -/
theorem IsUnramifiedOn.tprod {H : Subgroup G} {ρ₁ : Representation E G V₁}
    {ρ₂ : Representation E G V₂} (h₁ : ρ₁.IsUnramifiedOn H) (h₂ : ρ₂.IsUnramifiedOn H) :
    (ρ₁.tprod ρ₂).IsUnramifiedOn H := (le_inf h₁ h₂).trans (inf_ker_le_ker_tprod ρ₁ ρ₂)

/-- Tensor products of Artin representations are Artin. -/
theorem IsArtin.tprod [TopologicalSpace G] [SeparatelyContinuousMul G]
    {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}
    (h₁ : ρ₁.IsArtin) (h₂ : ρ₂.IsArtin) : (ρ₁.tprod ρ₂).IsArtin :=
  Subgroup.isOpen_mono (inf_ker_le_ker_tprod ρ₁ ρ₂) (h₁.inter h₂)

private lemma inf_ker_le_ker_linHom (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) :
    ρ₁.ker ⊓ ρ₂.ker ≤ (ρ₁.linHom ρ₂).ker := fun g hg ↦ by
  rcases Subgroup.mem_inf.mp hg with ⟨hg₁, hg₂⟩; rw [MonoidHom.mem_ker]; ext f v
  simp [MonoidHom.mem_ker.mp (ρ₁.ker.inv_mem hg₁), MonoidHom.mem_ker.mp hg₂]

/-- Internal Hom `ρ₁.linHom ρ₂` preserves unramifiedness on `H`. -/
theorem IsUnramifiedOn.linHom {H : Subgroup G} {ρ₁ : Representation E G V₁}
    {ρ₂ : Representation E G V₂} (h₁ : ρ₁.IsUnramifiedOn H) (h₂ : ρ₂.IsUnramifiedOn H) :
    (ρ₁.linHom ρ₂).IsUnramifiedOn H := (le_inf h₁ h₂).trans (inf_ker_le_ker_linHom ρ₁ ρ₂)

/-- Internal Hom `ρ₁.linHom ρ₂` of two Artin representations is Artin. -/
theorem IsArtin.linHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    {ρ₁ : Representation E G V₁} {ρ₂ : Representation E G V₂}
    (h₁ : ρ₁.IsArtin) (h₂ : ρ₂.IsArtin) : (ρ₁.linHom ρ₂).IsArtin :=
  Subgroup.isOpen_mono (inf_ker_le_ker_linHom ρ₁ ρ₂) (h₁.inter h₂)

/-- Contragredient `ρ.dual` preserves unramifiedness on `H`. -/
theorem IsUnramifiedOn.dual {H : Subgroup G} {ρ : Representation E G V₁}
    (hρ : ρ.IsUnramifiedOn H) : ρ.dual.IsUnramifiedOn H := hρ.trans ρ.ker_le_ker_dual

/-- The contragredient `ρ.dual` of an Artin representation is Artin. -/
theorem IsArtin.dual [TopologicalSpace G] [SeparatelyContinuousMul G]
    {ρ : Representation E G V₁} (hρ : ρ.IsArtin) : ρ.dual.IsArtin :=
  Subgroup.isOpen_mono ρ.ker_le_ker_dual hρ

private lemma ker_le_ker_baseChange (B : Type*) [Semiring B] [Algebra E B]
    (ρ : Representation E G V₁) : ρ.ker ≤ (Representation.baseChange B ρ).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [baseChange_apply, hg, Module.End.one_eq_id, LinearMap.baseChange_id, Module.End.one_eq_id]

/-- Scalar extension `Representation.baseChange B ρ` preserves unramifiedness on `H`. -/
theorem IsUnramifiedOn.baseChange (B : Type*) [Semiring B] [Algebra E B] {H : Subgroup G}
    {ρ : Representation E G V₁} (hρ : ρ.IsUnramifiedOn H) :
    (Representation.baseChange B ρ).IsUnramifiedOn H := hρ.trans (ker_le_ker_baseChange B ρ)

/-- Scalar extension `Representation.baseChange B ρ` of an Artin representation is Artin. -/
theorem IsArtin.baseChange (B : Type*) [Semiring B] [Algebra E B]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {ρ : Representation E G V₁}
    (hρ : ρ.IsArtin) : (Representation.baseChange B ρ).IsArtin :=
  Subgroup.isOpen_mono (ker_le_ker_baseChange B ρ) hρ

private lemma inf_ker_le_ker_charTwist (χ : G →* Eˣ) (ρ : Representation E G V₁) :
    χ.ker ⊓ ρ.ker ≤ (charTwist χ ρ).ker := fun g hg ↦ by
  rcases Subgroup.mem_inf.mp hg with ⟨hχ, hρ⟩; rw [MonoidHom.mem_ker] at hχ hρ ⊢
  rw [charTwist_apply, hχ, hρ, Units.val_one, one_smul]

/-- If `H ≤ χ.ker` and `ρ` is unramified on `H`, then `charTwist χ ρ` is unramified on `H`. -/
theorem IsUnramifiedOn.charTwist {H : Subgroup G} {χ : G →* Eˣ} {ρ : Representation E G V₁}
    (hχ : H ≤ χ.ker) (hρ : ρ.IsUnramifiedOn H) : (charTwist χ ρ).IsUnramifiedOn H :=
  (le_inf hχ hρ).trans (inf_ker_le_ker_charTwist χ ρ)

/-- If `χ.ker` is open in `G` and `ρ` is Artin, then `charTwist χ ρ` is Artin. -/
theorem IsArtin.charTwist [TopologicalSpace G] [SeparatelyContinuousMul G]
    {χ : G →* Eˣ} {ρ : Representation E G V₁}
    (hχ : IsOpen (χ.ker : Set G)) (hρ : ρ.IsArtin) : (charTwist χ ρ).IsArtin :=
  Subgroup.isOpen_mono (inf_ker_le_ker_charTwist χ ρ) (hχ.inter hρ)
end MonoidalAndBaseChange
section Comp
variable {E G G' V : Type*} [Semiring E] [Group G] [Group G'] [AddCommMonoid V] [Module E V]
/-- If `ρ` is unramified on `H`, then `ρ.comp φ` is unramified on `H.comap φ`. -/
theorem IsUnramifiedOn.comp {H : Subgroup G} {ρ : Representation E G V}
    (hρ : ρ.IsUnramifiedOn H) (φ : G' →* G) : IsUnramifiedOn (H.comap φ) (ρ.comp φ) := by
  rw [isUnramifiedOn_iff, ← MonoidHom.comap_ker]; exact Subgroup.comap_mono hρ

/-- Pulling back an Artin representation along a continuous homomorphism preserves `IsArtin`. -/
theorem IsArtin.comp [TopologicalSpace G] [TopologicalSpace G'] {ρ : Representation E G V}
    (hρ : ρ.IsArtin) {φ : G' →* G} (hφ : Continuous φ) : IsArtin (ρ.comp φ) := by
  rw [isArtin_iff, ← MonoidHom.comap_ker]; exact hρ.preimage hφ
end Comp
end Permanence
/-! ### Involution eigenspace decomposition and oddness parity -/
section InvolutionParity
section PlusEigenspace
variable {E G V : Type*} [Semiring E] [Monoid G] [AddCommMonoid V] [Module E V]
/-- The `+1`-eigenspace `{v : V | ρ c v = v}` of a representation element `c : G`. -/
def plusEigenspace (ρ : Representation E G V) (c : G) : Submodule E V where
  carrier := {v : V | ρ c v = v}
  zero_mem' := map_zero (ρ c)
  add_mem' hx hy := by change ρ c (_ + _) = _ + _; rw [map_add, hx, hy]
  smul_mem' r _ hx := by change ρ c (r • _) = r • _; rw [map_smul, hx]

/-- Definitional carrier equality for `plusEigenspace ρ c`. -/
theorem plusEigenspace_def (ρ : Representation E G V) (c : G) :
    (plusEigenspace ρ c : Set V) = {v : V | ρ c v = v} := by rfl

/-- A vector `v : V` lies in `plusEigenspace ρ c` if and only if `ρ c v = v`. -/
@[simp, grind =] theorem mem_plusEigenspace_iff {ρ : Representation E G V} {c : G} {v : V} :
    v ∈ plusEigenspace ρ c ↔ ρ c v = v := by rfl
end PlusEigenspace
section MinusEigenspace
variable {E G V : Type*} [Ring E] [Monoid G] [AddCommGroup V] [Module E V]
/-- The `-1`-eigenspace `{v : V | ρ c v = -v}` of a representation element `c : G`. -/
def minusEigenspace (ρ : Representation E G V) (c : G) : Submodule E V where
  carrier := {v : V | ρ c v = -v}
  zero_mem' := by simp
  add_mem' hx hy := by change ρ c (_ + _) = -(_ + _); rw [map_add, hx, hy, neg_add_rev, add_comm]
  smul_mem' r _ hx := by change ρ c (r • _) = -(r • _); rw [map_smul, hx, smul_neg]

/-- Definitional carrier equality for `minusEigenspace ρ c`. -/
theorem minusEigenspace_def (ρ : Representation E G V) (c : G) :
    (minusEigenspace ρ c : Set V) = {v : V | ρ c v = -v} := by rfl

/-- A vector `v : V` lies in `minusEigenspace ρ c` if and only if `ρ c v = -v`. -/
@[simp, grind =] theorem mem_minusEigenspace_iff {ρ : Representation E G V} {c : G} {v : V} :
    v ∈ minusEigenspace ρ c ↔ ρ c v = -v := by rfl
end MinusEigenspace
section Decomposition
variable {E G V : Type*} [CommRing E] [Monoid G] [AddCommGroup V] [Module E V]
private lemma apply_apply_of_sq_eq_one (ρ : Representation E G V) {c : G} (hc : c ^ 2 = 1)
    (v : V) : ρ c (ρ c v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, ← sq, hc, map_one, one_apply_eq_self]

/-- Canonical decomposition `V ≃ₗ[E] plusEigenspace ρ c × minusEigenspace ρ c` (`c ^ 2 = 1`). -/
noncomputable def involutionEigenEquiv (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : IsUnit (2 : E)) :
    V ≃ₗ[E] plusEigenspace ρ c × minusEigenspace ρ c where
  toFun v :=
    (⟨((h2.unit⁻¹ : Eˣ) : E) • (v + ρ c v), by
        rw [mem_plusEigenspace_iff, map_smul, map_add, apply_apply_of_sq_eq_one ρ hc v, add_comm]⟩,
     ⟨((h2.unit⁻¹ : Eˣ) : E) • (v - ρ c v), by
        rw [mem_minusEigenspace_iff, map_smul, map_sub, apply_apply_of_sq_eq_one ρ hc v,
          ← smul_neg, neg_sub]⟩)
  invFun p := (p.1 : V) + (p.2 : V)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> rw [map_add, ← smul_add] <;>
      congr 1 <;> abel
  map_smul' r x := Prod.ext
    (Subtype.ext <| by
      change ((h2.unit⁻¹ : Eˣ) : E) • (r • x + ρ c (r • x)) =
        r • (((h2.unit⁻¹ : Eˣ) : E) • (x + ρ c x))
      rw [map_smul, ← smul_add, smul_comm])
    (Subtype.ext <| by
      change ((h2.unit⁻¹ : Eˣ) : E) • (r • x - ρ c (r • x)) =
        r • (((h2.unit⁻¹ : Eˣ) : E) • (x - ρ c x))
      rw [map_smul, ← smul_sub, smul_comm])
  left_inv v := by
    change ((h2.unit⁻¹ : Eˣ) : E) • (v + ρ c v) + ((h2.unit⁻¹ : Eˣ) : E) • (v - ρ c v) = v
    rw [← smul_add, add_add_sub_cancel, ← two_smul E v, smul_smul, h2.val_inv_mul, one_smul]
  right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
    rw [mem_plusEigenspace_iff] at hx; rw [mem_minusEigenspace_iff] at hy
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ((h2.unit⁻¹ : Eˣ) : E) • ((x + y) + ρ c (x + y)) = x
      rw [map_add, hx, hy, show (x + y) + (x + -y) = x + x by abel, ← two_smul E x, smul_smul,
        h2.val_inv_mul, one_smul]
    · change ((h2.unit⁻¹ : Eˣ) : E) • ((x + y) - ρ c (x + y)) = y
      rw [map_add, hx, hy, show (x + y) - (x + -y) = y + y by abel, ← two_smul E y, smul_smul,
        h2.val_inv_mul, one_smul]

/-- Componentwise defining formulas for `ρ.involutionEigenEquiv hc h2 v`. -/
theorem involutionEigenEquiv_def (ρ : Representation E G V) {c : G} (hc : c ^ 2 = 1)
    (h2 : IsUnit (2 : E)) (v : V) :
    ((ρ.involutionEigenEquiv hc h2 v).1 : V) = ((h2.unit⁻¹ : Eˣ) : E) • (v + ρ c v) ∧
      ((ρ.involutionEigenEquiv hc h2 v).2 : V) = ((h2.unit⁻¹ : Eˣ) : E) • (v - ρ c v) :=
  ⟨by rfl, by rfl⟩

/-- Forward evaluation formula for `ρ.involutionEigenEquiv hc h2` on `v : V`. -/
@[simp, grind =] theorem involutionEigenEquiv_apply (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : IsUnit (2 : E)) (v : V) :
    ρ.involutionEigenEquiv hc h2 v =
      (⟨((h2.unit⁻¹ : Eˣ) : E) • (v + ρ c v), by
          rw [mem_plusEigenspace_iff, map_smul, map_add, apply_apply_of_sq_eq_one ρ hc v,
            add_comm]⟩,
       ⟨((h2.unit⁻¹ : Eˣ) : E) • (v - ρ c v), by
          rw [mem_minusEigenspace_iff, map_smul, map_sub, apply_apply_of_sq_eq_one ρ hc v,
            ← smul_neg, neg_sub]⟩) := by rfl

/-- Inverse evaluation formula for `(ρ.involutionEigenEquiv hc h2).symm`, summing components. -/
@[simp, grind =] theorem involutionEigenEquiv_symm_apply (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : IsUnit (2 : E)) (p : plusEigenspace ρ c × minusEigenspace ρ c) :
    (ρ.involutionEigenEquiv hc h2).symm p = (p.1 : V) + (p.2 : V) := by rfl

/-- When `c ^ 2 = 1` and `IsUnit (2 : E)`, `plusEigenspace ρ c` and `minusEigenspace ρ c` are
complementary. -/
theorem isCompl_plusEigenspace_minusEigenspace (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : IsUnit (2 : E)) : IsCompl (plusEigenspace ρ c) (minusEigenspace ρ c) :=
  ⟨disjoint_iff.mpr <| (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
     rcases Submodule.mem_inf.mp hv with ⟨hv₁, hv₂⟩
     rw [mem_plusEigenspace_iff] at hv₁; rw [mem_minusEigenspace_iff] at hv₂
     exact h2.smul_eq_zero.mp (by rw [two_smul]; nth_rw 2 [← hv₁]; rw [hv₂, add_neg_cancel]),
   codisjoint_iff.mpr <| eq_top_iff.mpr fun v _ ↦ by
     have hv := (ρ.involutionEigenEquiv hc h2).symm_apply_apply v
     rw [involutionEigenEquiv_symm_apply] at hv
     exact hv ▸ Submodule.add_mem_sup (ρ.involutionEigenEquiv hc h2 v).1.2
       (ρ.involutionEigenEquiv hc h2 v).2.2⟩

/-- `involutionEigenEquiv` intertwines `ρ c` with `(x, y) ↦ (x, -y)`. -/
theorem involutionEigenEquiv_apply_self (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : IsUnit (2 : E)) (v : V) :
    ρ.involutionEigenEquiv hc h2 (ρ c v) =
      ((ρ.involutionEigenEquiv hc h2 v).1, -(ρ.involutionEigenEquiv hc h2 v).2) :=
  Prod.ext (Subtype.ext <| by simp [apply_apply_of_sq_eq_one ρ hc v, add_comm])
    (Subtype.ext <| by simp [apply_apply_of_sq_eq_one ρ hc v, ← smul_neg, neg_sub])

private lemma conj_involutionEigenEquiv (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : IsUnit (2 : E)) :
    (ρ.involutionEigenEquiv hc h2).conj (ρ c) = LinearMap.prodMap LinearMap.id (-LinearMap.id) := by
  refine LinearMap.ext fun p ↦ ?_; rw [LinearEquiv.conj_apply]
  change ρ.involutionEigenEquiv hc h2 (ρ c ((ρ.involutionEigenEquiv hc h2).symm p)) = (p.1, -p.2)
  rw [ρ.involutionEigenEquiv_apply_self hc h2, (ρ.involutionEigenEquiv hc h2).apply_symm_apply]
end Decomposition
section OddDefinition
variable {E G V : Type*} [CommRing E] [Monoid G] [AddCommGroup V] [Module E V]
section Def
variable [Module.Free E V] [Module.Finite E V]
/-- A representation `ρ` on a finite free `E`-module `V` is *odd at* `c` if `det(ρ c) = -1`. -/
def IsOddAt (c : G) (ρ : Representation E G V) : Prop := LinearMap.det (ρ c) = -1
end Def
/-- Definitional characterization of `ρ.IsOddAt c` as `LinearMap.det (ρ c) = -1`. -/
theorem isOddAt_def [Module.Free E V] [Module.Finite E V] (c : G) (ρ : Representation E G V) :
    ρ.IsOddAt c ↔ LinearMap.det (ρ c) = -1 := by
  let _ := ‹Module.Free E V›; let _ := ‹Module.Finite E V›; rfl

/-- `ρ` is odd at `c` if and only if `LinearMap.det (ρ c) = -1`. -/
@[simp, grind =] theorem isOddAt_iff [Module.Free E V] [Module.Finite E V] {c : G}
    {ρ : Representation E G V} : ρ.IsOddAt c ↔ LinearMap.det (ρ c) = -1 := by
  let _ := ‹Module.Free E V›; let _ := ‹Module.Finite E V›; rfl
end OddDefinition
section FieldParity
variable {E G V : Type*} [Field E] [Monoid G] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
/-- Over a field (`2 ≠ 0`), `finrank V` sums the `±1` eigenspace dimensions at `c` (`c ^ 2 = 1`). -/
theorem finrank_eq_finrank_plus_add_finrank_minus (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : (2 : E) ≠ 0) :
    Module.finrank E V =
      Module.finrank E (plusEigenspace ρ c) + Module.finrank E (minusEigenspace ρ c) := by
  rw [(ρ.involutionEigenEquiv hc h2.isUnit).finrank_eq, Module.finrank_prod]

/-- Over a field with `(2 : E) ≠ 0`, `trace(ρ c) = finrank(V^{c=+1}) - finrank(V^{c=-1})`. -/
theorem trace_apply_involution (ρ : Representation E G V) {c : G} (hc : c ^ 2 = 1)
    (h2 : (2 : E) ≠ 0) : LinearMap.trace E V (ρ c) =
      (Module.finrank E (plusEigenspace ρ c) : E) -
        (Module.finrank E (minusEigenspace ρ c) : E) := by
  rw [← LinearMap.trace_conj' (ρ c) (ρ.involutionEigenEquiv hc h2.isUnit),
    conj_involutionEigenEquiv ρ hc h2.isUnit]
  simpa [LinearMap.trace_id, sub_eq_add_neg] using LinearMap.congr_fun
    (LinearMap.trace_prodMap E (plusEigenspace ρ c) (minusEigenspace ρ c))
    (LinearMap.id, -LinearMap.id)

/-- Over a field with `(2 : E) ≠ 0`, `det(ρ c) = (-1) ^ finrank(V^{c=-1})` for `c ^ 2 = 1`. -/
theorem det_apply_involution (ρ : Representation E G V) {c : G} (hc : c ^ 2 = 1)
    (h2 : (2 : E) ≠ 0) :
    LinearMap.det (ρ c) = (-1 : E) ^ Module.finrank E (minusEigenspace ρ c) := by
  let e := ρ.involutionEigenEquiv hc h2.isUnit
  have hdet := (LinearMap.det_conj (ρ c) e).symm.trans
    (congrArg LinearMap.det (conj_involutionEigenEquiv ρ hc h2.isUnit))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul] at hdet
  have hneg : (-LinearMap.id : Module.End E (minusEigenspace ρ c)) = (-1 : E) • LinearMap.id :=
    LinearMap.ext fun _ ↦ by simp
  rw [hdet, hneg, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- For `finrank V = 2` and `2 ≠ 0`, `ρ.IsOddAt c` (`c ^ 2 = 1`) iff both `±1` eigenspaces have
dimension `1`. -/
theorem isOddAt_iff_finrank_eigenspaces_eq_one (ρ : Representation E G V) {c : G}
    (hc : c ^ 2 = 1) (h2 : (2 : E) ≠ 0) (hdim : Module.finrank E V = 2) :
    ρ.IsOddAt c ↔
      Module.finrank E (plusEigenspace ρ c) = 1 ∧ Module.finrank E (minusEigenspace ρ c) = 1 := by
  have hsum := hdim ▸ ρ.finrank_eq_finrank_plus_add_finrank_minus hc h2
  rw [isOddAt_iff, ρ.det_apply_involution hc h2]
  have h1ne : (1 : E) ≠ -1 := fun h1 ↦ h2 <| by
    rw [← one_add_one_eq_two]; nth_rw 2 [h1]; exact add_neg_cancel 1
  set p := Module.finrank E (plusEigenspace ρ c); set m := Module.finrank E (minusEigenspace ρ c)
  refine ⟨fun hdet ↦ ?_, fun ⟨_, hm⟩ ↦ by rw [hm, pow_one]⟩
  have hm_le : m ≤ 2 := by omega
  interval_cases m
  · exact (h1ne (by simpa using hdet)).elim
  · exact ⟨by omega, rfl⟩
  · exact (h1ne (by simpa [sq] using hdet)).elim

/-- For `finrank V = 2` and `2 ≠ 0`, `ρ.IsOddAt c` (`c ^ 2 = 1`) implies `trace(ρ c) = 0`. -/
theorem IsOddAt.trace_eq_zero {ρ : Representation E G V} {c : G}
    (hc : c ^ 2 = 1) (h2 : (2 : E) ≠ 0) (hdim : Module.finrank E V = 2)
    (hodd : ρ.IsOddAt c) : LinearMap.trace E V (ρ c) = 0 := by
  obtain ⟨hp, hm⟩ := (ρ.isOddAt_iff_finrank_eigenspaces_eq_one hc h2 hdim).mp hodd
  rw [ρ.trace_apply_involution hc h2, hp, hm, Nat.cast_one, sub_self]
end FieldParity
end InvolutionParity
/-! ### Local Artin inverse Euler polynomials and global conjugation invariance -/
section LocalEulerFactors
section InertiaEndomorphism
variable {E G V : Type*} [CommRing E] [Group G] [AddCommGroup V] [Module E V]
/-- Any `Φ ∈ Subgroup.normalizer (I : Set G)` preserves `invariants (ρ.comp I.subtype)`. -/
theorem apply_mem_invariants_of_mem_normalizer (ρ : Representation E G V) {I : Subgroup G}
    {Φ : G} (hΦ : Φ ∈ Subgroup.normalizer (I : Set G))
    {v : V} (hv : v ∈ invariants (ρ.comp I.subtype)) :
    ρ Φ v ∈ invariants (ρ.comp I.subtype) := by
  rw [mem_invariants] at hv ⊢; rintro ⟨τ, hτ⟩
  have hΦinv := (Subgroup.normalizer (I : Set G)).inv_mem hΦ
  have hconj : Φ⁻¹ * τ * Φ ∈ I := by simpa using (Subgroup.mem_normalizer_iff.mp hΦinv τ).mp hτ
  change ρ τ (ρ Φ v) = ρ Φ v
  rw [← mul_apply_eq_comp, ← map_mul, show τ * Φ = Φ * (Φ⁻¹ * τ * Φ) by group, map_mul,
    mul_apply_eq_comp]
  exact congrArg (ρ Φ) (hv ⟨Φ⁻¹ * τ * Φ, hconj⟩)

/-- Restricted Frobenius endomorphism `ρ^I(Φ)` on `invariants (ρ.comp I.subtype)`. -/
noncomputable def inertiaFrobeniusEndo (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) : Module.End E (invariants (ρ.comp I.subtype)) :=
  (ρ Φ).restrict fun _ hv ↦ apply_mem_invariants_of_mem_normalizer ρ hΦ hv

/-- Definitional expansion of `ρ.inertiaFrobeniusEndo hΦ` as the restriction of `ρ Φ`. -/
theorem inertiaFrobeniusEndo_def (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) :
    ρ.inertiaFrobeniusEndo hΦ =
      (ρ Φ).restrict (fun _ hv ↦ apply_mem_invariants_of_mem_normalizer ρ hΦ hv) := by rfl

/-- The underlying ambient vector of `ρ.inertiaFrobeniusEndo hΦ v` is `ρ Φ v`. -/
@[simp, grind =] theorem coe_inertiaFrobeniusEndo_apply (ρ : Representation E G V) {I : Subgroup G}
    {Φ : G} (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (v : invariants (ρ.comp I.subtype)) :
    (ρ.inertiaFrobeniusEndo hΦ v : V) = ρ Φ v := by rfl

/-- Right-multiplying `Φ` by `τ ∈ I` leaves `inertiaFrobeniusEndo` unchanged. -/
theorem inertiaFrobeniusEndo_mul_right (ρ : Representation E G V) {I : Subgroup G} {Φ τ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (hτ : τ ∈ I) :
    ρ.inertiaFrobeniusEndo
        ((Subgroup.normalizer (I : Set G)).mul_mem hΦ (Subgroup.le_normalizer hτ)) =
      ρ.inertiaFrobeniusEndo hΦ := by
  ext v; simp only [coe_inertiaFrobeniusEndo_apply, map_mul, mul_apply_eq_comp]
  exact congrArg (ρ Φ) (v.2 ⟨τ, hτ⟩)

/-- Left-multiplying `Φ` by `τ ∈ I` leaves `inertiaFrobeniusEndo` unchanged. -/
theorem inertiaFrobeniusEndo_mul_left (ρ : Representation E G V) {I : Subgroup G} {Φ τ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (hτ : τ ∈ I) :
    ρ.inertiaFrobeniusEndo
        ((Subgroup.normalizer (I : Set G)).mul_mem (Subgroup.le_normalizer hτ) hΦ) =
      ρ.inertiaFrobeniusEndo hΦ := by
  ext v; simp only [coe_inertiaFrobeniusEndo_apply, map_mul, mul_apply_eq_comp]
  exact (ρ.inertiaFrobeniusEndo hΦ v).2 ⟨τ, hτ⟩

/-- Conjugating `Φ ∈ Subgroup.normalizer (I : Set G)` by `g` normalizes `g I g⁻¹`. -/
theorem conj_mem_normalizer_map {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (g : G) :
    g * Φ * g⁻¹ ∈
      Subgroup.normalizer ((I.map (MulAut.conj g : G →* G) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]; intro h
  simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, MulAut.conj_apply]
  refine ⟨fun ⟨τ, hτ, hEq⟩ ↦ ⟨Φ * τ * Φ⁻¹, (Subgroup.mem_normalizer_iff.mp hΦ τ).mp hτ,
      hEq ▸ by group⟩, fun ⟨τ, hτ, hEq⟩ ↦ ?_⟩
  have hΦinv := (Subgroup.normalizer (I : Set G)).inv_mem hΦ
  have hconj : Φ⁻¹ * τ * Φ ∈ I := by simpa using (Subgroup.mem_normalizer_iff.mp hΦinv τ).mp hτ
  exact ⟨Φ⁻¹ * τ * Φ, hconj, by
    calc g * (Φ⁻¹ * τ * Φ) * g⁻¹ = (g * Φ * g⁻¹)⁻¹ * (g * τ * g⁻¹) * (g * Φ * g⁻¹) := by group
      _ = h := by rw [hEq]; group⟩

private lemma apply_mem_invariants_conj_map (ρ : Representation E G V) (I : Subgroup G) (g : G)
    (v : invariants (ρ.comp I.subtype)) :
    ρ g v.1 ∈ invariants (ρ.comp (I.map (MulAut.conj g : G →* G)).subtype) := by
  rw [mem_invariants]; rintro ⟨σ, hσ⟩; obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.mp hσ
  change ρ ((MulAut.conj g) τ) (ρ g v.1) = ρ g v.1
  rw [MulAut.conj_apply, ← mul_apply_eq_comp, ← map_mul, show g * τ * g⁻¹ * g = g * τ by group,
    map_mul, mul_apply_eq_comp]
  exact congrArg (ρ g) (v.2 ⟨τ, hτ⟩)

private lemma apply_inv_mem_invariants_of_conj_map (ρ : Representation E G V) (I : Subgroup G)
    (g : G) (w : invariants (ρ.comp (I.map (MulAut.conj g : G →* G)).subtype)) :
    ρ g⁻¹ w.1 ∈ invariants (ρ.comp I.subtype) := by
  rw [mem_invariants]; rintro ⟨τ, hτ⟩
  have hmem : g * τ * g⁻¹ ∈ I.map (MulAut.conj g : G →* G) := Subgroup.mem_map.mpr ⟨τ, hτ, rfl⟩
  change ρ τ (ρ g⁻¹ w.1) = ρ g⁻¹ w.1
  rw [← mul_apply_eq_comp, ← map_mul, show τ * g⁻¹ = g⁻¹ * (g * τ * g⁻¹) by group, map_mul,
    mul_apply_eq_comp]
  exact congrArg (ρ g⁻¹) (w.2 ⟨g * τ * g⁻¹, hmem⟩)

/-- Canonical `E`-linear isomorphism `V^I ≃ₗ[E] V^{g I g⁻¹}` induced by `ρ g`. -/
noncomputable def conjInvariantsEquiv (ρ : Representation E G V) (I : Subgroup G) (g : G) :
    invariants (ρ.comp I.subtype) ≃ₗ[E]
      invariants (ρ.comp (I.map (MulAut.conj g : G →* G)).subtype) where
  toFun v := ⟨ρ g v.1, apply_mem_invariants_conj_map ρ I g v⟩
  invFun w := ⟨ρ g⁻¹ w.1, apply_inv_mem_invariants_of_conj_map ρ I g w⟩
  map_add' x y := Subtype.ext (map_add (ρ g) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (ρ g) r x.1)
  left_inv x := Subtype.ext <| by
    change ρ g⁻¹ (ρ g x.1) = x.1; rw [← mul_apply_eq_comp, ← map_mul]; simp
  right_inv y := Subtype.ext <| by
    change ρ g (ρ g⁻¹ y.1) = y.1; rw [← mul_apply_eq_comp, ← map_mul]; simp

/-- Underlying action of `conjInvariantsEquiv ρ I g` on `V^I`. -/
@[simp, grind =] theorem coe_conjInvariantsEquiv_apply (ρ : Representation E G V) (I : Subgroup G)
    (g : G) (v : invariants (ρ.comp I.subtype)) :
    (ρ.conjInvariantsEquiv I g v : V) = ρ g v.1 := by rfl

/-- Underlying inverse action of `(conjInvariantsEquiv ρ I g).symm` on `V^{g I g⁻¹}`. -/
@[simp, grind =] theorem coe_conjInvariantsEquiv_symm_apply (ρ : Representation E G V)
    (I : Subgroup G) (g : G)
    (w : invariants (ρ.comp (I.map (MulAut.conj g : G →* G)).subtype)) :
    ((ρ.conjInvariantsEquiv I g).symm w : V) = ρ g⁻¹ w.1 := by rfl

/-- `conjInvariantsEquiv ρ I g` intertwines `inertiaFrobeniusEndo` at `(I, Φ)` with
`inertiaFrobeniusEndo` at `(g I g⁻¹, g Φ g⁻¹)`. -/
theorem conjInvariantsEquiv_inertiaFrobeniusEndo (ρ : Representation E G V) {I : Subgroup G}
    {Φ : G} (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (g : G)
    (v : invariants (ρ.comp I.subtype)) :
    ρ.conjInvariantsEquiv I g (ρ.inertiaFrobeniusEndo hΦ v) =
      ρ.inertiaFrobeniusEndo (conj_mem_normalizer_map hΦ g) (ρ.conjInvariantsEquiv I g v) := by
  apply Subtype.ext; simp only [coe_conjInvariantsEquiv_apply, coe_inertiaFrobeniusEndo_apply]
  have hmul : g * Φ = (g * Φ * g⁻¹) * g := by group
  calc ρ g (ρ Φ v.1) = ρ (g * Φ) v.1 := (mul_apply_eq_comp _ _ _).symm.trans (by rw [← map_mul])
    _ = ρ ((g * Φ * g⁻¹) * g) v.1 := congrArg (fun k ↦ ρ k v.1) hmul
    _ = ρ (g * Φ * g⁻¹) (ρ g v.1) := by rw [map_mul, mul_apply_eq_comp]
end InertiaEndomorphism
section EulerPolynomial
variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
/-- The *local Artin inverse Euler polynomial* `P_I(ρ, Φ; X) = det(1 - X ρ^I(Φ)) ∈ E[X]`. -/
noncomputable def localEulerPoly (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) : E[X] :=
  LinearMap.projectiveCharpolyRev (ρ.inertiaFrobeniusEndo hΦ)

/-- Definitional expansion of `ρ.localEulerPoly hΦ` as `projectiveCharpolyRev` of
`ρ.inertiaFrobeniusEndo hΦ`. -/
theorem localEulerPoly_def (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) :
    ρ.localEulerPoly hΦ = LinearMap.projectiveCharpolyRev (ρ.inertiaFrobeniusEndo hΦ) := by rfl

/-- Explicit determinant formula `det(1 - X • ρ^I(Φ))` on `E[X] ⊗[E] V^I` for `localEulerPoly`. -/
theorem localEulerPoly_eq_det (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) : ρ.localEulerPoly hΦ =
      LinearMap.det (1 - (X : E[X]) • (ρ.inertiaFrobeniusEndo hΦ).baseChange E[X]) := by
  rw [localEulerPoly_def, LinearMap.projectiveCharpolyRev_def, LinearMap.projectiveDet_eq_det]

/-- The constant coefficient of `localEulerPoly` is `1`. -/
@[simp] theorem coeff_localEulerPoly_zero (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) : (ρ.localEulerPoly hΦ).coeff 0 = 1 := by
  rw [localEulerPoly_def]; exact (ρ.inertiaFrobeniusEndo hΦ).coeff_projectiveCharpolyRev_zero

/-- Evaluating `localEulerPoly` at `X = 0` yields `1`. -/
@[simp] theorem eval_zero_localEulerPoly (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) : (ρ.localEulerPoly hΦ).eval 0 = 1 :=
  (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (ρ.coeff_localEulerPoly_zero hΦ)

/-- Right-multiplying `Φ` by `τ ∈ I` leaves `localEulerPoly` unchanged. -/
theorem localEulerPoly_mul_right (ρ : Representation E G V) {I : Subgroup G} {Φ τ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (hτ : τ ∈ I) : ρ.localEulerPoly
      ((Subgroup.normalizer (I : Set G)).mul_mem hΦ (Subgroup.le_normalizer hτ)) =
    ρ.localEulerPoly hΦ := congrArg _ (ρ.inertiaFrobeniusEndo_mul_right hΦ hτ)

/-- Left-multiplying `Φ` by `τ ∈ I` leaves `localEulerPoly` unchanged. -/
theorem localEulerPoly_mul_left (ρ : Representation E G V) {I : Subgroup G} {Φ τ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (hτ : τ ∈ I) : ρ.localEulerPoly
      ((Subgroup.normalizer (I : Set G)).mul_mem (Subgroup.le_normalizer hτ) hΦ) =
    ρ.localEulerPoly hΦ := congrArg _ (ρ.inertiaFrobeniusEndo_mul_left hΦ hτ)

/-- **Global conjugation invariance of local Artin inverse Euler polynomials.** -/
theorem localEulerPoly_conj (ρ : Representation E G V) {I : Subgroup G} {Φ : G}
    (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) (g : G) :
    ρ.localEulerPoly (conj_mem_normalizer_map hΦ g) = ρ.localEulerPoly hΦ := by
  simpa only [localEulerPoly_def, Polynomial.map_id] using
    LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id E) (θ' := RingHom.id E)
      (ρ.conjInvariantsEquiv I g) (f := ρ.inertiaFrobeniusEndo hΦ)
      (g := ρ.inertiaFrobeniusEndo (conj_mem_normalizer_map hΦ g))
      (fun v ↦ (ρ.conjInvariantsEquiv_inertiaFrobeniusEndo hΦ g v).symm)

/-- When `ρ` is unramified on `I`, `localEulerPoly` coincides with `projectiveCharpolyRev (ρ Φ)`. -/
theorem IsUnramifiedOn.localEulerPoly_eq {ρ : Representation E G V} {I : Subgroup G}
    (hI : ρ.IsUnramifiedOn I) {Φ : G} (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) :
    ρ.localEulerPoly hΦ = LinearMap.projectiveCharpolyRev (ρ Φ) := by
  have : Representation.IsTrivial (ρ.comp I.subtype) := ⟨fun ⟨τ, hτ⟩ ↦ hI hτ⟩
  let eSub := LinearEquiv.ofTop (invariants (ρ.comp I.subtype)) (invariants_eq_top _)
  simpa only [_root_.Representation.localEulerPoly_def, Polynomial.map_id] using
    (LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id E) (θ' := RingHom.id E)
      eSub (f := ρ.inertiaFrobeniusEndo hΦ) (g := ρ Φ) (fun _ ↦ rfl)).symm

/-- **Direct-sum multiplicativity of local Artin inverse Euler polynomials.** -/
theorem localEulerPoly_prod {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
    [FiniteDimensional E V₂] (ρ₁ : Representation E G V) (ρ₂ : Representation E G V₂)
    {I : Subgroup G} {Φ : G} (hΦ : Φ ∈ Subgroup.normalizer (I : Set G)) :
    (ρ₁.prod ρ₂).localEulerPoly hΦ = ρ₁.localEulerPoly hΦ * ρ₂.localEulerPoly hΦ := by
  let eProd : invariants ((ρ₁.prod ρ₂).comp I.subtype) ≃ₗ[E]
      invariants (ρ₁.comp I.subtype) × invariants (ρ₂.comp I.subtype) :=
    { toFun x := (⟨x.1.1, fun τ ↦ congrArg Prod.fst (x.2 τ)⟩,
        ⟨x.1.2, fun τ ↦ congrArg Prod.snd (x.2 τ)⟩)
      invFun y := ⟨(y.1.1, y.2.1), fun τ ↦ Prod.ext (y.1.2 τ) (y.2.2 τ)⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl
      left_inv _ := Subtype.ext (Prod.ext rfl rfl)
      right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id E)
    (θ' := RingHom.id E) eProd (f := (ρ₁.prod ρ₂).inertiaFrobeniusEndo hΦ)
    (g := (ρ₁.inertiaFrobeniusEndo hΦ).prodMap (ρ₂.inertiaFrobeniusEndo hΦ))
    (fun _ ↦ Prod.ext (Subtype.ext (ρ₁.coe_inertiaFrobeniusEndo_apply hΦ _).symm)
      (Subtype.ext (ρ₂.coe_inertiaFrobeniusEndo_apply hΦ _).symm))
  rw [Polynomial.map_id] at hmap
  rw [localEulerPoly_def, ← hmap, LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    LinearMap.charpoly_prodMap, Polynomial.reverse_mul_of_domain,
    ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, localEulerPoly_def, localEulerPoly_def]
end EulerPolynomial
end LocalEulerFactors
/-! ### Non-vacuity and separation witnesses over `ℚ` -/
section SeparationWitnesses
/-- Active non-degenerate Artin representation witness on `ℕ → Multiplicative ℤ` over `ℚ`. -/
theorem exists_isArtin_and_ne_one :
    ∃ ρ : Representation ℚ (ℕ → Multiplicative ℤ) ℚ, ρ.IsArtin ∧ ρ ≠ 1 := by
  let parityChar : Multiplicative ℤ →* ℚˣ :=
    zmodTwoSignCharacterRat.comp (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))
  let ρ := (ofLinearCharacter parityChar).comp (Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative ℤ) 0)
  have hopen : (ofLinearCharacter parityChar).IsArtin := isOpen_discrete _
  refine ⟨ρ, hopen.comp (continuous_apply 0), fun h1 ↦ ?_⟩
  have hval := LinearMap.congr_fun
    (DFunLike.congr_fun h1 (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))) (1 : ℚ)
  simp only [ρ, parityChar, MonoidHom.comp_apply, Pi.evalMonoidHom_apply,
    AddMonoidHom.toMultiplicative_apply_apply, Int.coe_castAddHom, ofLinearCharacter_apply,
    mul_one, MonoidHom.one_apply, one_apply_eq_self] at hval
  change (zmodTwoSignCharacterRat (Multiplicative.ofAdd (1 : ZMod 2)) : ℚ) = 1 at hval
  rw [zmodTwoSignCharacterRat_ofAdd_one] at hval
  norm_num at hval

/-- Negative witness on `ℕ → Multiplicative ℤ` over `ℚ` whose kernel `{1}` is not open. -/
theorem exists_not_isArtin :
    ∃ ρ : Representation ℚ (ℕ → Multiplicative ℤ) ((ℕ → ℚ) × ℚ), ¬ ρ.IsArtin := by
  let shear : (ℕ → Multiplicative ℤ) → ((ℕ → ℚ) × ℚ) →ₗ[ℚ] ((ℕ → ℚ) × ℚ) := fun f ↦
    { toFun p := (fun n ↦ p.1 n + ((f n).toAdd : ℚ) * p.2, p.2)
      map_add' _ _ := Prod.ext (funext fun _ ↦ by dsimp; ring) rfl
      map_smul' _ _ := Prod.ext (funext fun _ ↦ by dsimp; ring) rfl }
  let ρ : Representation ℚ (ℕ → Multiplicative ℤ) ((ℕ → ℚ) × ℚ) :=
    { toFun := shear
      map_one' := LinearMap.ext fun _ ↦ Prod.ext (funext fun _ ↦ by simp [shear]) rfl
      map_mul' f g := LinearMap.ext fun p ↦ Prod.ext (funext fun n ↦ by
        change p.1 n + (((f n * g n).toAdd : ℤ) : ℚ) * p.2 =
          (p.1 n + ((g n).toAdd : ℚ) * p.2) + ((f n).toAdd : ℚ) * p.2
        rw [toAdd_mul, Int.cast_add]; ring) rfl }
  refine ⟨ρ, fun hopen ↦ ?_⟩
  rw [isArtin_iff, isOpen_pi_iff] at hopen; obtain ⟨I, u, hu, hsub⟩ := hopen 1 ρ.ker.one_mem
  let m : ℕ := I.sup id + 1
  have hm : m ∉ I := fun hmI ↦ by have hle : m ≤ I.sup id := Finset.le_sup (f := id) hmI; omega
  let f : ℕ → Multiplicative ℤ := fun n ↦ if n = m then Multiplicative.ofAdd 1 else 1
  have hf_mem : f ∈ (I : Set ℕ).pi u := fun n hnI ↦ by
    have hnm : n ≠ m := fun hEq ↦ hm (hEq ▸ hnI); simpa [f, hnm] using (hu n hnI).2
  have hval := congrArg (fun p : (ℕ → ℚ) × ℚ ↦ p.1 m)
    (LinearMap.congr_fun (MonoidHom.mem_ker.mp (hsub hf_mem)) (0, 1))
  simp [ρ, shear, f] at hval

/-- Rank-two involution parity separation over `ℚ` on `Multiplicative (ZMod 2)`. -/
theorem exists_isOddAt_and_not_isOddAt :
    ∃ (c : Multiplicative (ZMod 2))
      (ρ_odd ρ_even : Representation ℚ (Multiplicative (ZMod 2)) (ℚ × ℚ)),
      c ^ 2 = 1 ∧ c ≠ 1 ∧ ρ_odd.IsOddAt c ∧ ¬ ρ_even.IsOddAt c := by
  let c : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let ρ_odd := (trivial ℚ (Multiplicative (ZMod 2)) ℚ).prod
    (ofLinearCharacter zmodTwoSignCharacterRat)
  let ρ_even := trivial ℚ (Multiplicative (ZMod 2)) (ℚ × ℚ)
  refine ⟨c, ρ_odd, ρ_even, by decide, by decide, ?_, ?_⟩
  · rw [isOddAt_iff]
    have hmap : ρ_odd c = LinearMap.prodMap LinearMap.id (-LinearMap.id) :=
      LinearMap.ext fun x ↦ Prod.ext (by simp [ρ_odd, c])
        (by simp [ρ_odd, c, zmodTwoSignCharacterRat_ofAdd_one])
    have hneg : (-LinearMap.id : Module.End ℚ ℚ) = (-1 : ℚ) • LinearMap.id :=
      LinearMap.ext fun _ ↦ by simp
    rw [hmap, LinearMap.det_prodMap, LinearMap.det_id, one_mul, hneg, LinearMap.det_smul,
      Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  · rw [isOddAt_iff]; change LinearMap.det (LinearMap.id : Module.End ℚ (ℚ × ℚ)) ≠ -1
    rw [LinearMap.det_id]; norm_num

/-- Ramified vs. unramified `localEulerPoly` degree separation over `ℚ`. -/
theorem exists_isUnramifiedOn_and_not_isUnramifiedOn_localEulerPoly_degree_ne :
    ∃ (I : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (Φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
      (hΦ : Φ ∈ Subgroup.normalizer (I : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))))
      (ρ_ram ρ_unram :
        Representation ℚ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ℚ),
      ¬ ρ_ram.IsUnramifiedOn I ∧ ρ_unram.IsUnramifiedOn I ∧
        ρ_ram.localEulerPoly hΦ = 1 ∧ ρ_unram.localEulerPoly hΦ = 1 + X ∧
        (ρ_ram.localEulerPoly hΦ).degree ≠ (ρ_unram.localEulerPoly hΦ).degree := by
  let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let I : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥
  let Φ : G := (1, Multiplicative.ofAdd 1)
  have hΦ : Φ ∈ Subgroup.normalizer (I : Set G) := Subgroup.mem_normalizer_iff.mpr fun _ ↦
    ⟨fun hh ↦ by simpa [mul_comm, mul_left_comm, mul_assoc] using hh,
      fun hh ↦ by simpa [mul_comm, mul_left_comm, mul_assoc] using hh⟩
  let ρ_ram : Representation ℚ G ℚ := (ofLinearCharacter zmodTwoSignCharacterRat).comp
    (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
  let ρ_unram : Representation ℚ G ℚ := (ofLinearCharacter zmodTwoSignCharacterRat).comp
    (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
  have h_not_unram : ¬ ρ_ram.IsUnramifiedOn I := by
    rw [isUnramifiedOn_iff_forall_apply_eq_self]; push Not
    refine ⟨(Multiplicative.ofAdd 1, 1), ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩, 1, ?_⟩
    change ofLinearCharacter zmodTwoSignCharacterRat (Multiplicative.ofAdd 1) 1 ≠ 1
    rw [ofLinearCharacter_apply, zmodTwoSignCharacterRat_ofAdd_one]; norm_num
  have h_unram : ρ_unram.IsUnramifiedOn I := by
    rw [isUnramifiedOn_iff_forall_apply_eq_self]; rintro ⟨g₁, g₂⟩ ⟨_, hg₂⟩ x
    have hg₂1 : g₂ = 1 := Subgroup.mem_bot.mp hg₂
    change ofLinearCharacter zmodTwoSignCharacterRat g₂ x = x; rw [hg₂1]; simp
  have h_inv_bot : invariants (ρ_ram.comp I.subtype) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    have hact : ofLinearCharacter zmodTwoSignCharacterRat (Multiplicative.ofAdd 1) x = x :=
      ((mem_invariants _ x).mp hx)
        ⟨(Multiplicative.ofAdd 1, 1), ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩⟩
    simp only [ofLinearCharacter_apply, zmodTwoSignCharacterRat_ofAdd_one, Units.val_neg,
      Units.val_one, neg_mul, one_mul] at hact
    linarith
  have h_poly_ram : ρ_ram.localEulerPoly hΦ = 1 := by
    rw [localEulerPoly_eq_det]
    let _ : Subsingleton (invariants (ρ_ram.comp I.subtype)) := ⟨fun a b ↦ Subtype.ext <|
      ((Submodule.eq_bot_iff _).mp h_inv_bot a.1 a.2).trans
        ((Submodule.eq_bot_iff _).mp h_inv_bot b.1 b.2).symm⟩
    exact LinearMap.det_eq_one_of_subsingleton _
  have h_poly_unram : ρ_unram.localEulerPoly hΦ = 1 + X := by
    let b := Module.Basis.singleton Unit ℚ
    rw [h_unram.localEulerPoly_eq hΦ, LinearMap.projectiveCharpolyRev_eq_charpolyRev b]
    have hmat : LinearMap.toMatrix b b (ρ_unram Φ) = Matrix.diagonal (fun _ : Unit ↦ (-1 : ℚ)) := by
      ext i j
      have hact : ρ_unram Φ 1 = -1 := by
        change ofLinearCharacter zmodTwoSignCharacterRat (Multiplicative.ofAdd 1) 1 = -1
        rw [ofLinearCharacter_apply, zmodTwoSignCharacterRat_ofAdd_one]; norm_num
      simp [b, hact]
    rw [hmat, Matrix.charpolyRev_diagonal]; simp [sub_neg_eq_add]
  refine ⟨I, Φ, hΦ, ρ_ram, ρ_unram, h_not_unram, h_unram, h_poly_ram, h_poly_unram, ?_⟩
  rw [h_poly_ram, h_poly_unram, Polynomial.degree_one, add_comm, ← C_1,
    Polynomial.degree_add_C (by simp), Polynomial.degree_X]; decide
end SeparationWitnesses
end Representation
