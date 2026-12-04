module

public import PaperLib.FieldTheory.FunctionField.FrobeniusPullback
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Change
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.IntegralBasis
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.SeparableResidueField

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FiniteDescent
import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
import TauCeti.FieldTheory.FunctionField.Place.Filtration
import TauCeti.LinearAlgebra.Dimension.Tower

/-!
# Algebraic Constant Extensions, Geometric and Frobenius Singularity Degrees

This module builds the general algebraic constant-extension theory of singularity degrees for
regular algebraic function fields `F / K` (finiteness of `𝒪'_P ⧸ 𝒪_P · K'` for arbitrary—possibly
infinite—algebraic `K' / K`, finite-subextension realization, separable constant-extension
vanishing, tower additivity, semilocal splitting, and Rosenlicht's genus drop formula over `K̄`),
together with the canonical definitions of geometric singularity degree `δ(P)`
(`TauCeti.Place.geomSingularityDegree`) and `K^{1/p}`-singularity degree `Δ(P)`
(`TauCeti.Place.frobSingularityDegree`).

## Main declarations

* `FunctionField.linearDisjoint_of_isGeometricallyReduced`,
  `FunctionField.isGeometricallyReduced_of_constantCompositum_eq_top`,
  `FunctionField.isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top`
* `TauCeti.Place.singularityDegree_equivOfRingEquiv`,
  `TauCeti.Place.singularityDegree_tower_of_isAlgebraic`,
  `TauCeti.Place.finiteDimensional_singularityQuotient_of_isAlgebraic`,
  `TauCeti.Place.exists_finiteDimensional_singularityDegree_eq`,
  `TauCeti.Place.constantSpanIntegers_eq_integralClosureSubmodule_of_isSeparable`,
  `TauCeti.Place.singularityDegree_eq_zero_of_isSeparable`,
  `FunctionField.finite_setOf_singularityDegree_ne_zero_of_isAlgebraic`,
  `FunctionField.genus_eq_genus_add_finsum_singularityDegree_of_isAlgebraic`
* `FunctionField.algClosureConst`, `FunctionField.algClosureExt`,
  `TauCeti.Place.geomSingularityDegree`, `TauCeti.Place.IsSingular`,
  `TauCeti.Place.IsSeparable`, `TauCeti.Place.IsNonDecomposed`,
  `TauCeti.Place.singularityDegree_eq_geomSingularityDegree`,
  `FunctionField.genus_eq_genus_add_finsum_geomSingularityDegree`,
  `FunctionField.finite_setOf_isSingular`, `TauCeti.Place.frobSingularityDegree`
-/

@[expose] public section

noncomputable section

open Module TauCeti
open scoped IntermediateField TensorProduct

namespace FunctionField

section AlgebraicConstantExtension

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

/-- For a regular extension `F / k` (geometrically reduced with exact constant field `k`), `F` and
any algebraic constant extension `k'` are linearly disjoint inside `F'`. -/
theorem linearDisjoint_of_isGeometricallyReduced [Algebra.IsAlgebraic k k']
    (hex : IsIntegrallyClosedIn k F) [Algebra.IsGeometricallyReduced k F] :
    (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F := by
  have _ : IsDomain (F ⊗[k] k') := isDomain_tensorProduct_of_isGeometricallyReduced hex k'
  have hfield : IsField (F ⊗[k] k') :=
    Algebra.TensorProduct.isField_of_isAlgebraic k F k' (.inr inferInstance)
  have hld := (IntermediateField.LinearDisjoint.of_isField' hfield
    (IsScalarTower.toAlgHom k F F') (IsScalarTower.toAlgHom k k' F')).symm
  rwa [IntermediateField.linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra] at hld

/-- An arbitrary algebraic constant extension `F' = F · k'` of a geometrically reduced function
field `F / k` remains geometrically reduced over `k'`. -/
theorem isGeometricallyReduced_of_constantCompositum_eq_top [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) [Algebra.IsGeometricallyReduced k F]
    (h : constantCompositum F k' F' = ⊤) :
    Algebra.IsGeometricallyReduced k' F' := by
  obtain ⟨x, hxtr, hsep⟩ :=
    hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let _ : Algebra.IsSeparable k⟮x⟯ F := hsep
  have hsep' : Algebra.IsSeparable k'⟮algebraMap F F' x⟯ F' := by
    have h1 := isSeparable_adjoin_image_of_constantCompositum_eq_top (k := k) (S := {x}) h
    rwa [Set.image_singleton] at h1
  exact isGeometricallyReduced_of_separating (hxtr.algebraMap_of_isAlgebraic (S := k'))

/-- In a regular algebraic constant extension `F' = F · k'`, the enlarged constant field `k'` is
exact in `F'`. -/
theorem isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top
    [Algebra.IsAlgebraic k k'] (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (h : constantCompositum F k' F' = ⊤) :
    IsIntegrallyClosedIn k' F' := by
  let Ω := AlgebraicClosure F'
  let C := algebraicClosure k Ω
  let E := constantCompositum F C Ω
  let _ : Algebra C E := constantCompositumAlgebra F C Ω
  have _ : IsScalarTower C E Ω := isScalarTower_constantCompositum F C Ω
  have _ : IsScalarTower k C E := isScalarTower_base_constantCompositum k F C Ω
  have _ : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  have hCE : IsIntegrallyClosedIn C E := isIntegrallyClosedIn_of_isAlgClosed
  have hLD : (IsScalarTower.toAlgHom k C E).fieldRange.LinearDisjoint F :=
    linearDisjoint_of_isGeometricallyReduced hex
  let j : k' →ₐ[k] C := (IsScalarTower.toAlgHom k k' Ω).codRestrict C.toSubalgebra fun c ↦
    mem_algebraicClosure_iff.mpr <|
      (Algebra.IsAlgebraic.isAlgebraic (R := k) c).algHom (IsScalarTower.toAlgHom k k' Ω)
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
  obtain ⟨L, hL, hzL⟩ := exists_finiteDimensional_constantSubfield_of_mem_constantCompositum
    (k := k) (F := F) (by rw [h]; exact IntermediateField.mem_top (x := z))
  let _ : FiniteDimensional k L := hL
  let M : IntermediateField k C := L.map j
  have hM_fin : FiniteDimensional k M :=
    (AlgEquiv.ofBijective ((j.comp L.val).codRestrict M.toSubalgebra fun x ↦ ⟨x.1, x.2, rfl⟩)
      ⟨fun _ _ hxy ↦ Subtype.ext (j.injective (congrArg Subtype.val hxy)),
        fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩).toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional k M := hM_fin
  let EM := constantCompositum F M E
  let _ : Algebra M EM := constantCompositumAlgebra F M E
  have _ : IsScalarTower M EM E := isScalarTower_constantCompositum F M E
  have _ : IsScalarTower k M EM := isScalarTower_base_constantCompositum k F M E
  have hexM : IsIntegrallyClosedIn M EM :=
    isIntegrallyClosedIn_constantCompositum_of_linearDisjoint hLD hCE M
  have hFL_map : (constantCompositum F L F').map (IsScalarTower.toAlgHom F F' Ω) ≤
      EM.map E.val := by
    rw [IntermediateField.map_le_iff_le_comap, constantCompositum_le_iff]
    intro c
    refine ⟨algebraMap C E (j c.1),
      algebraMap_mem_constantCompositum F M E ⟨j c.1, ⟨c.1, c.2, rfl⟩⟩, ?_⟩
    change algebraMap C Ω (j c.1) = algebraMap F' Ω (algebraMap L F' c)
    rw [IsScalarTower.algebraMap_apply L k' F', ← IsScalarTower.algebraMap_apply k' F' Ω]
    rfl
  obtain ⟨w, hwM, hwz⟩ := hFL_map ⟨z, hzL, rfl⟩
  let wEM : EM := ⟨w, hwM⟩
  have hwk : IsIntegral k wEM := by
    let ι : EM →ₐ[k] Ω := (E.val.restrictScalars k).comp (EM.val.restrictScalars k)
    exact (isIntegral_algHom_iff ι (E.val.injective.comp EM.val.injective)).mp <|
      (hwz : ι wEM = algebraMap F' Ω z).symm ▸
        (isIntegral_trans (R := k) z hz.isIntegral).map (IsScalarTower.toAlgHom k F' Ω)
  obtain ⟨m, hm⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hexM wEM
    (IsIntegral.tower_top (R := k) (A := M) hwk).isAlgebraic
  obtain ⟨c, _, hcm⟩ := m.2
  refine ⟨c, (algebraMap F' Ω).injective ?_⟩
  have hmΩ : algebraMap C Ω m.1 = algebraMap F' Ω z :=
    (congrArg (E.val.comp EM.val) hm).trans hwz
  rw [← hmΩ, ← IsScalarTower.algebraMap_apply k' F' Ω]
  exact congrArg (algebraMap C Ω) hcm

private def constantBasisOfLinearDisjoint [Algebra.IsIntegral k k']
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) {ι : Type*} (b : Basis ι k k') :
    Basis ι F F' :=
  Basis.mk
    (by
      have hb : LinearIndependent k ((IsScalarTower.toAlgHom k k' F').equivFieldRange ∘ b) :=
        b.linearIndependent.map' (IsScalarTower.toAlgHom k k' F').equivFieldRange.toLinearMap
          (LinearMap.ker_eq_bot.mpr (IsScalarTower.toAlgHom k k' F').equivFieldRange.injective)
      convert H.linearIndependent_left hb using 1
      ext i; rfl)
    (span_range_algebraMap_comp_of_constantCompositum_eq_top h b).ge

private theorem constantBasisOfLinearDisjoint_apply [Algebra.IsIntegral k k']
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) {ι : Type*} (b : Basis ι k k') (i : ι) :
    constantBasisOfLinearDisjoint H h b i = algebraMap k' F' (b i) :=
  Basis.mk_apply _ _ i

private theorem constantBasisOfLinearDisjoint_repr_algebraMap [Algebra.IsIntegral k k']
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) {ι : Type*} (b : Basis ι k k') (c : k') (i : ι) :
    (constantBasisOfLinearDisjoint H h b).repr (algebraMap k' F' c) i =
      algebraMap k F (b.repr c i) := by
  have hc : algebraMap k' F' c = Finsupp.linearCombination F (constantBasisOfLinearDisjoint H h b)
      ((b.repr c).mapRange (algebraMap k F) (map_zero _)) := by
    conv_lhs => rw [← b.linearCombination_repr c]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    refine Finsupp.sum_congr fun j _ ↦ ?_
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      constantBasisOfLinearDisjoint_apply]
  rw [hc, Basis.repr_linearCombination, Finsupp.mapRange_apply]

private theorem mem_span_image_iff_of_linearDisjoint [Algebra.IsIntegral k k']
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) {ι : Type*} (b : Basis ι k k')
    (M : Submodule k F) {z : F'} :
    z ∈ Submodule.span k' (algebraMap F F' '' M) ↔
      ∀ i, (constantBasisOfLinearDisjoint H h b).repr z i ∈ M := by
  set B := constantBasisOfLinearDisjoint H h b
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      intro j
      rw [Algebra.algebraMap_eq_smul_one, ← map_one (algebraMap k' F'), map_smul,
        Finsupp.smul_apply, smul_eq_mul, constantBasisOfLinearDisjoint_repr_algebraMap,
        mul_comm, ← Algebra.smul_def]
      exact M.smul_mem _ hf
    | zero => simp
    | add _ _ _ _ hx hy => intro j; simpa using M.add_mem (hx j) (hy j)
    | smul c x _ hx =>
      intro j
      have hcx : c • x = ∑ i ∈ (B.repr x).support, B.repr x i • algebraMap k' F' (c * b i) := by
        conv_lhs => rw [← B.linearCombination_repr x]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [constantBasisOfLinearDisjoint_apply, map_mul, Algebra.smul_def, Algebra.smul_def,
          Algebra.smul_def]
        ring
      rw [hcx, map_sum, Finsupp.finsetSum_apply]
      refine M.sum_mem fun i _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, constantBasisOfLinearDisjoint_repr_algebraMap,
        mul_comm, ← Algebra.smul_def]
      exact M.smul_mem _ (hx i)
  · intro hz
    rw [← B.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [constantBasisOfLinearDisjoint_apply, Algebra.smul_def, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hz j, rfl⟩)

private theorem mem_constantSpanIntegers_iff_of_linearDisjoint [Algebra.IsIntegral k k']
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F)
    (h : constantCompositum F k' F' = ⊤) {ι : Type*} (b : Basis ι k k') (P : Place k F) {z : F'} :
    z ∈ P.constantSpanIntegers k' F' ↔
      ∀ i, (constantBasisOfLinearDisjoint H h b).repr z i ∈ P.integers := by
  let M : Submodule k F := P.filtration 0
  have hM : (M : Set F) = (P.integers : Set F) := Set.ext fun _ ↦ P.mem_filtration_zero_iff
  have heq : P.constantSpanIntegers k' F' = Submodule.span k' (algebraMap F F' '' M) := by
    rw [Place.constantSpanIntegers_def, hM]
  rw [heq, mem_span_image_iff_of_linearDisjoint H h b M]
  exact forall_congr' fun _ ↦ P.mem_filtration_zero_iff

end AlgebraicConstantExtension

end FunctionField

namespace TauCeti.Place

open FunctionField

section EquivInvariance

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- **Invariance of singularity degree under a commutative square of semilinear field
isomorphisms**: if `(σ, σ', τ, τ')` intertwines `k → k'`, `k → F`, `k' → F'`, and `F → F'`, then
transporting a place `P` of `F / k` along `(σ, τ)` preserves its singularity degree. -/
theorem singularityDegree_equivOfRingEquiv
    {k₂ k'₂ F₂ F'₂ : Type*} [Field k₂] [Field k'₂] [Field F₂] [Field F'₂]
    [Algebra k₂ k'₂] [Algebra k₂ F₂] [Algebra k₂ F'₂] [Algebra k'₂ F'₂] [Algebra F₂ F'₂]
    [IsScalarTower k₂ k'₂ F'₂] [IsScalarTower k₂ F₂ F'₂]
    [Algebra.IsIntegral k k'] [Algebra.IsIntegral k₂ k'₂]
    (σ : k ≃+* k₂) (σ' : k' ≃+* k'₂) (τ : F ≃+* F₂) (τ' : F' ≃+* F'₂)
    (hF : ∀ c, τ (algebraMap k F c) = algebraMap k₂ F₂ (σ c))
    (hk' : ∀ c, τ' (algebraMap k' F' c) = algebraMap k'₂ F'₂ (σ' c))
    (hFF' : ∀ x, τ' (algebraMap F F' x) = algebraMap F₂ F'₂ (τ x))
    (P : Place k F) :
    (equivOfRingEquiv σ τ hF P).singularityDegree k'₂ F'₂ = P.singularityDegree k' F' := by
  set P₂ := equivOfRingEquiv σ τ hF P
  have _ : RingHomInvPair σ'.toRingHom σ'.symm.toRingHom :=
    ⟨RingHom.ext σ'.left_inv, RingHom.ext σ'.right_inv⟩
  have _ : RingHomInvPair σ'.symm.toRingHom σ'.toRingHom :=
    ⟨RingHom.ext σ'.right_inv, RingHom.ext σ'.left_inv⟩
  have _ : RingHomSurjective σ'.toRingHom := ⟨σ'.surjective⟩
  let eInt : P.integers ≃+* P₂.integers := integersEquivOfRingEquiv σ τ hF P
  have hcomm : (algebraMap P₂.integers F'₂).comp eInt.toRingHom =
      τ'.toRingHom.comp (algebraMap P.integers F') := by
    ext a
    change algebraMap F₂ F'₂ (eInt a : F₂) = τ' (algebraMap F F' (a : F))
    rw [hFF', coe_integersEquivOfRingEquiv]
  have hInt : ∀ z : F', τ' z ∈ P₂.integralClosureSubmodule k'₂ F'₂ ↔
      z ∈ P.integralClosureSubmodule k' F' := fun z ↦ by
    rw [mem_integralClosureSubmodule_iff, mem_integralClosureSubmodule_iff]
    constructor
    · rintro ⟨q, hq, hqz⟩
      refine ⟨q.map eInt.symm.toRingHom, hq.map _, τ'.injective ?_⟩
      rw [map_zero, ← hqz, Polynomial.eval₂_map]
      have h1 := Polynomial.hom_eval₂ q ((algebraMap P.integers F').comp eInt.symm.toRingHom)
        τ'.toRingHom z
      change τ'.toRingHom
          (Polynomial.eval₂ ((algebraMap P.integers F').comp eInt.symm.toRingHom) z q) =
        Polynomial.eval₂ (algebraMap P₂.integers F'₂) (τ'.toRingHom z) q
      rw [h1]
      refine Polynomial.eval₂_congr ?_ rfl rfl
      ext a
      simpa using (RingHom.congr_fun hcomm (eInt.symm a)).symm
    · rintro ⟨q, hq, hqz⟩
      refine ⟨q.map eInt.toRingHom, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map, hcomm]
      have h1 := Polynomial.hom_eval₂ q (algebraMap P.integers F') τ'.toRingHom z
      change Polynomial.eval₂ (τ'.toRingHom.comp (algebraMap P.integers F')) (τ'.toRingHom z) q = 0
      rw [← h1, hqz, map_zero]
  have hSpan : ∀ z : F', τ' z ∈ P₂.constantSpanIntegers k'₂ F'₂ ↔
      z ∈ P.constantSpanIntegers k' F' := by
    let f : F' →ₛₗ[σ'.toRingHom] F'₂ :=
      { toFun := τ', map_add' := τ'.map_add, map_smul' := fun c z ↦ by
          simp only [Algebra.smul_def, map_mul, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, hk'] }
    have hmap : Submodule.map f (P.constantSpanIntegers k' F') =
        P₂.constantSpanIntegers k'₂ F'₂ := by
      rw [constantSpanIntegers_def, constantSpanIntegers_def, LinearMap.map_span]
      congr 1; ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨τ x, by simpa [P₂, mem_integers_iff, valuation_equivOfRingEquiv] using hx,
          (hFF' x).symm⟩
      · rintro ⟨x₂, hx₂, rfl⟩
        refine ⟨algebraMap F F' (τ.symm x₂),
          ⟨τ.symm x₂, by simpa [P₂, mem_integers_iff, valuation_equivOfRingEquiv] using hx₂, rfl⟩,
          ?_⟩
        change τ' (algebraMap F F' (τ.symm x₂)) = algebraMap F₂ F'₂ x₂
        rw [hFF', τ.apply_symm_apply]
    intro z; rw [← hmap, Submodule.mem_map]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ (τ'.injective hwz) ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  let eIntMod : ↥(P.integralClosureSubmodule k' F') ≃ₛₗ[σ'.toRingHom]
      ↥(P₂.integralClosureSubmodule k'₂ F'₂) :=
    { toFun := fun z ↦ ⟨τ' z.1, (hInt z.1).mpr z.2⟩
      invFun := fun z ↦ ⟨τ'.symm z.1, (hInt (τ'.symm z.1)).mp (by simp [z.2])⟩
      left_inv := fun z ↦ Subtype.ext (τ'.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (τ'.apply_symm_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (τ'.map_add x.1 y.1)
      map_smul' := fun c z ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hk'] }
  let eQuot : P.singularityQuotient k' F' ≃ₛₗ[σ'.toRingHom] P₂.singularityQuotient k'₂ F'₂ :=
    Submodule.Quotient.equiv _ _ eIntMod (by
      ext ⟨z, hz⟩
      simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply, eIntMod]
      constructor
      · rintro ⟨⟨w, hw⟩, hwspan, hweq⟩
        have hzw : τ' w = z := congrArg Subtype.val hweq
        exact hzw ▸ (hSpan w).mpr hwspan
      · intro hzspan
        exact ⟨⟨τ'.symm z, (hInt (τ'.symm z)).mp (by simp [hz])⟩,
          (hSpan (τ'.symm z)).mp (by simp [hzspan]), Subtype.ext (τ'.apply_symm_apply z)⟩)
  rw [singularityDegree_def, singularityDegree_def, Module.finrank, Module.finrank]
  have hr := lift_rank_eq_of_equiv_equiv σ' eQuot.toAddEquiv σ'.bijective eQuot.map_smulₛₗ
  simpa only [Cardinal.toNat_lift] using (congrArg Cardinal.toNat hr).symm

end EquivInvariance

end TauCeti.Place

namespace FunctionField

section TowerBaseChange

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']
variable {L FL : Type*} [Field L] [Field FL]
variable [Algebra k L] [Algebra L k'] [IsScalarTower k L k']
variable [Algebra k FL] [Algebra L FL] [Algebra F FL] [Algebra FL F']
variable [Algebra L F'] [IsScalarTower L k' F'] [IsScalarTower k L FL]
variable [IsScalarTower k F FL] [IsScalarTower L FL F'] [IsScalarTower F FL F']

private def mapSingularityQuotient [Algebra.IsIntegral k L] [Algebra.IsIntegral k k']
    (P : Place k F) : P.singularityQuotient L FL →ₗ[L] P.singularityQuotient k' F' :=
  Submodule.mapQ
    ((P.constantSpanIntegers L FL).submoduleOf (P.integralClosureSubmodule L FL))
    (((P.constantSpanIntegers k' F').submoduleOf
      (P.integralClosureSubmodule k' F')).restrictScalars L)
    ((IsScalarTower.toAlgHom L FL F').toLinearMap.restrict
      (p := P.integralClosureSubmodule L FL)
      (q := (P.integralClosureSubmodule k' F').restrictScalars L) fun _ hx ↦
        (Place.mem_integralClosureSubmodule_iff k' F' P).mpr
          (((Place.mem_integralClosureSubmodule_iff L FL P).mp hx).map
            (IsScalarTower.toAlgHom P.integers FL F')))
    (fun x hx ↦ by
      change algebraMap FL F' x.1 ∈ P.constantSpanIntegers k' F'
      have hle : Submodule.map (IsScalarTower.toAlgHom L FL F').toLinearMap
          (P.constantSpanIntegers L FL) ≤ (P.constantSpanIntegers k' F').restrictScalars L := by
        rw [Submodule.map_le_iff_le_comap, Place.constantSpanIntegers_le_iff]
        intro f hf
        change algebraMap FL F' (algebraMap F FL f) ∈ P.constantSpanIntegers k' F'
        rw [← IsScalarTower.algebraMap_apply F FL F']
        exact Place.algebraMap_mem_constantSpanIntegers k' F' hf
      exact hle ⟨x.1, hx, rfl⟩)

private theorem linearIndependent_mapSingularityQuotient [Algebra.IsAlgebraic k k']
    [Algebra.IsAlgebraic k L] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (hFL : constantCompositum F L FL = ⊤)
    (h : constantCompositum F k' F' = ⊤) (P : Place k F) {ι : Type*}
    (v : ι → P.singularityQuotient L FL) (hv : LinearIndependent L v) :
    LinearIndependent k'
      (mapSingularityQuotient (L := L) (FL := FL) (k' := k') (F' := F') P ∘ v) := by
  have _ : Algebra.IsAlgebraic L k' := Algebra.IsAlgebraic.tower_top (K := k) L
  have hexL : IsIntegrallyClosedIn L FL :=
    isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFL
  have _ : Algebra.IsGeometricallyReduced L FL :=
    isGeometricallyReduced_of_constantCompositum_eq_top hF hFL
  have hcomp_L : constantCompositum FL k' F' = ⊤ := by
    have hle : constantCompositum F k' F' ≤ (constantCompositum FL k' F').restrictScalars F :=
      (constantCompositum_le_iff F k' F').mpr fun c ↦ algebraMap_mem_constantCompositum FL k' F' c
    rw [h] at hle
    exact eq_top_iff.mpr fun z _ ↦ hle IntermediateField.mem_top
  have hLD_L : (IsScalarTower.toAlgHom L k' F').fieldRange.LinearDisjoint FL :=
    linearDisjoint_of_isGeometricallyReduced hexL
  let c := Basis.ofVectorSpace L k'
  let C := constantBasisOfLinearDisjoint hLD_L hcomp_L c
  have hspan_eq : P.constantSpanIntegers k' F' =
      Submodule.span k' (algebraMap FL F' '' P.constantSpanIntegers L FL) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [Place.constantSpanIntegers_le_iff]
      intro f hf
      exact Submodule.subset_span ⟨algebraMap F FL f,
        Place.algebraMap_mem_constantSpanIntegers L FL hf,
        (IsScalarTower.algebraMap_apply F FL F' f).symm⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hle : Submodule.map (IsScalarTower.toAlgHom L FL F').toLinearMap
          (P.constantSpanIntegers L FL) ≤ (P.constantSpanIntegers k' F').restrictScalars L := by
        rw [Submodule.map_le_iff_le_comap, Place.constantSpanIntegers_le_iff]
        intro f hf
        change algebraMap FL F' (algebraMap F FL f) ∈ P.constantSpanIntegers k' F'
        rw [← IsScalarTower.algebraMap_apply F FL F']
        exact Place.algebraMap_mem_constantSpanIntegers k' F' hf
      exact hle ⟨u, hu, rfl⟩
  choose w hw using fun r ↦ Submodule.Quotient.mk_surjective _ (v r)
  rw [linearIndependent_iff']
  intro s g hg
  have hsum_mem : (∑ r ∈ s, g r • algebraMap FL F' (w r : FL)) ∈ P.constantSpanIntegers k' F' := by
    let pC := (P.constantSpanIntegers k' F').submoduleOf (P.integralClosureSubmodule k' F')
    have hw_mem (r : ι) : algebraMap FL F' (w r : FL) ∈ P.integralClosureSubmodule k' F' :=
      (Place.mem_integralClosureSubmodule_iff k' F' P).mpr
        (((Place.mem_integralClosureSubmodule_iff L FL P).mp (w r).2).map
          (IsScalarTower.toAlgHom P.integers FL F'))
    have hq0 : pC.mkQ (∑ r ∈ s, g r • (⟨algebraMap FL F' (w r : FL), hw_mem r⟩ :
        P.integralClosureSubmodule k' F')) = 0 := by
      rw [map_sum pC.mkQ]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hg
      rw [LinearMap.map_smul, Function.comp_apply, ← hw r]
      rfl
    have hmem' : (∑ r ∈ s, g r • (⟨algebraMap FL F' (w r : FL), hw_mem r⟩ :
        P.integralClosureSubmodule k' F')) ∈ pC :=
      (Submodule.Quotient.mk_eq_zero pC).mp (by simpa only [Submodule.mkQ_apply] using hq0)
    simpa [pC, Submodule.submoduleOf] using hmem'
  rw [hspan_eq, mem_span_image_iff_of_linearDisjoint hLD_L hcomp_L c] at hsum_mem
  have hcoord (j) : C.repr (∑ r ∈ s, g r • algebraMap FL F' (w r : FL)) j =
      ∑ r ∈ s, c.repr (g r) j • (w r : FL) := by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : g r • algebraMap FL F' (w r : FL) = (w r : FL) • algebraMap k' F' (g r) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_comm]
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul,
      constantBasisOfLinearDisjoint_repr_algebraMap, Algebra.smul_def, mul_comm]
  have hzero (j) : ∀ r ∈ s, c.repr (g r) j = 0 := by
    let pL := (P.constantSpanIntegers L FL).submoduleOf (P.integralClosureSubmodule L FL)
    have hu : (∑ r ∈ s, c.repr (g r) j • (w r : FL)) ∈ P.constantSpanIntegers L FL :=
      hcoord j ▸ hsum_mem j
    have hv0 : ∑ r ∈ s, c.repr (g r) j • v r = 0 := by
      have hmk : ∑ r ∈ s, c.repr (g r) j • v r = pL.mkQ (∑ r ∈ s, c.repr (g r) j • w r) := by
        rw [map_sum pL.mkQ]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [LinearMap.map_smul, Submodule.mkQ_apply, hw r]
      rw [hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      simpa [pL, Submodule.submoduleOf] using hu
    exact linearIndependent_iff'.mp hv s (fun r ↦ c.repr (g r) j) hv0
  intro r hr
  rw [← c.linearCombination_repr (g r), Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero j r hr, zero_smul]

private theorem singularityDegree_le_of_tower [Algebra.IsAlgebraic k k']
    [Algebra.IsAlgebraic k L] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (hFL : constantCompositum F L FL = ⊤)
    (h : constantCompositum F k' F' = ⊤) (P : Place k F)
    [FiniteDimensional L (P.singularityQuotient L FL)]
    [FiniteDimensional k' (P.singularityQuotient k' F')] :
    P.singularityDegree L FL ≤ P.singularityDegree k' F' := by
  let b := Module.finBasis L (P.singularityQuotient L FL)
  have hli := linearIndependent_mapSingularityQuotient (L := L) (FL := FL) (k' := k') (F' := F')
    hF hex hFL h P b b.linearIndependent
  simpa [Place.singularityDegree_def] using hli.fintype_card_le_finrank

/-! ### Finiteness, finite-subextension attainment, separable vanishing, and Rosenlicht's formula -/

private theorem finiteDimensional_iSup_intermediateField {ι : Type*} [Finite ι]
    (L : ι → IntermediateField k k') [∀ i, FiniteDimensional k (L i)] :
    FiniteDimensional k (⨆ i, L i : IntermediateField k k') := by
  classical
  cases nonempty_fintype ι
  have hT : ∀ T : Finset ι,
      FiniteDimensional k (⨆ i ∈ T, L i : IntermediateField k k') := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      have : (⨆ i ∈ (∅ : Finset ι), L i : IntermediateField k k') = ⊥ :=
        le_antisymm (iSup₂_le fun _ h ↦ False.elim (Finset.notMem_empty _ h)) bot_le
      rw [this]; infer_instance
    | insert a T _ ih =>
      rw [Finset.iSup_insert]
      let _ := ih
      exact IntermediateField.finiteDimensional_sup (L a) _
  have heq : (⨆ i, L i : IntermediateField k k') = ⨆ i ∈ (Finset.univ : Finset ι), L i := by simp
  rw [heq]
  exact hT Finset.univ

end TowerBaseChange

end FunctionField

namespace TauCeti.Place

open FunctionField

section PlaceFiniteness

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

/-- **Finite-dimensionality of `P.singularityQuotient k' F'` for any algebraic constant extension**
(finite or infinite) of a regular function field `F / k`, together with the bound
`P.singularityDegree k' F' ≤ genus k F`. -/
theorem finiteDimensional_singularityQuotient_of_isAlgebraic [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (h : constantCompositum F k' F' = ⊤) (P : Place k F) :
    FiniteDimensional k' (P.singularityQuotient k' F') ∧
      P.singularityDegree k' F' ≤ genus k F := by
  classical
  have hno : ∀ v : Fin (genus k F + 1) → P.singularityQuotient k' F',
      ¬ LinearIndependent k' v := by
    intro v hv
    choose w hw using fun i ↦ Submodule.Quotient.mk_surjective _ (v i)
    obtain ⟨L, hL, hwL⟩ :=
      exists_finiteDimensional_constantSubfield_of_finset_subset_constantCompositum
        (k := k) (F := F) (Finset.univ.image fun i ↦ (w i : F'))
        (fun _ _ ↦ h ▸ IntermediateField.mem_top)
    let _ : FiniteDimensional k L := hL
    let FL := constantCompositum F L F'
    let _ : Algebra L FL := constantCompositumAlgebra F L F'
    have _ : IsScalarTower L FL F' := isScalarTower_constantCompositum F L F'
    have _ : IsScalarTower k L FL := isScalarTower_base_constantCompositum k F L F'
    have _ : IsScalarTower k FL F' := .of_algebraMap_eq fun _ ↦ rfl
    have hFL : constantCompositum F L FL = ⊤ := (constantCompositum_eq_top_iff F L F' FL).mpr rfl
    have _ : FiniteDimensional F FL := finiteDimensional_of_constantCompositum_eq_top (k := k) hFL
    have _ : IsDomain (F ⊗[k] L) := isDomain_tensorProduct_of_isGeometricallyReduced hex L
    have hnL : Module.finrank F FL = Module.finrank k L :=
      finrank_eq_finrank_of_constantCompositum_eq_top (k := k) hFL
    have hexL : IsIntegrallyClosedIn L FL :=
      isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFL
    have _ : FiniteDimensional L (P.singularityQuotient L FL) :=
      P.finiteDimensional_singularityQuotient hF hex hFL hexL hnL
    have hw_int (i : Fin (genus k F + 1)) :
        (⟨(w i : F'), hwL _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : FL) ∈
          P.integralClosureSubmodule L FL :=
      (Place.mem_integralClosureSubmodule_iff L FL P).mpr <|
        (isIntegral_algHom_iff (IsScalarTower.toAlgHom P.integers FL F')
          (algebraMap FL F').injective).mp
            ((Place.mem_integralClosureSubmodule_iff k' F' P).mp (w i).2)
    let vL : Fin (genus k F + 1) → P.singularityQuotient L FL :=
      fun i ↦ Submodule.Quotient.mk ⟨⟨(w i : F'), hwL _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i))⟩, hw_int i⟩
    have hvL : LinearIndependent L vL := by
      have hcomp : mapSingularityQuotient (L := L) (FL := FL) (k' := k') (F' := F') P ∘ vL = v :=
        funext fun i ↦ by rw [Function.comp_apply, ← hw i]; rfl
      exact LinearIndependent.of_comp
        (mapSingularityQuotient (L := L) (FL := FL) (k' := k') (F' := F') P)
        (hcomp.symm ▸ hv.restrict_scalars' L)
    have hle1 : genus k F + 1 ≤ P.singularityDegree L FL := by
      simpa [Place.singularityDegree_def] using hvL.fintype_card_le_finrank
    have hgenus := genus_eq_genus_add_finsum_singularityDegree hF hex hFL hexL hnL
    have hfin := finite_setOf_singularityDegree_ne_zero hF hex hFL hexL hnL
    have hle2 : P.singularityDegree L FL ≤ genus k F := by
      by_cases hP : P.singularityDegree L FL = 0
      · omega
      · have hsum : P.singularityDegree L FL ≤ ∑ Q ∈ hfin.toFinset, Q.singularityDegree L FL :=
          Finset.single_le_sum (f := fun Q : Place k F ↦ Q.singularityDegree L FL)
            (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr hP)
        rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp [Function.support])]
          at hgenus
        omega
    omega
  have hrank_le : Module.rank k' (P.singularityQuotient k' F') ≤ genus k F := by
    by_contra hlt
    push Not at hlt
    let b := Basis.ofVectorSpace k' (P.singularityQuotient k' F')
    rw [← b.mk_eq_rank''] at hlt
    have hle_succ : (genus k F + 1 : Cardinal) ≤
        Cardinal.mk (Basis.ofVectorSpaceIndex k' (P.singularityQuotient k' F')) := by
      rcases lt_or_ge (Cardinal.mk (Basis.ofVectorSpaceIndex k' (P.singularityQuotient k' F')))
          Cardinal.aleph0 with hfin_c | hinf_c
      · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin_c
        rw [hn] at hlt ⊢; norm_cast at hlt ⊢
      · exact le_trans (by exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := genus k F + 1)).le)
          hinf_c
    obtain ⟨f⟩ := (by rw [← Cardinal.lift_mk_le.{0}, Cardinal.mk_fin]; simpa using hle_succ :
      Nonempty (Fin (genus k F + 1) ↪ Basis.ofVectorSpaceIndex k' (P.singularityQuotient k' F')))
    exact hno (b ∘ f) (b.linearIndependent.comp f f.injective)
  have hfin : FiniteDimensional k' (P.singularityQuotient k' F') :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank_le Cardinal.natCast_lt_aleph0)
  refine ⟨hfin, ?_⟩
  rw [Place.singularityDegree_def, Module.finrank]
  have hto := (Cardinal.toNat_le_iff_le_of_lt_aleph0
    (lt_of_le_of_lt hrank_le Cardinal.natCast_lt_aleph0) Cardinal.natCast_lt_aleph0).mpr hrank_le
  simpa only [Cardinal.toNat_natCast] using hto

/-- **Finite-subextension realization of singularity degree**: for any algebraic constant extension
`F' = F · k'` of a regular function field `F / k`, there exists a finite subextension `L ⊆ k'` over
`k` realizing the full singularity degree
`P.singularityDegree L (F · L) = P.singularityDegree k' F'`. -/
theorem exists_finiteDimensional_singularityDegree_eq [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (h : constantCompositum F k' F' = ⊤) (P : Place k F) :
    ∃ L : IntermediateField k k', FiniteDimensional k L ∧
      let _ := constantCompositumAlgebra F L F'
      have _ : IsScalarTower k L (constantCompositum F L F') :=
        isScalarTower_base_constantCompositum k F L F'
      P.singularityDegree L (constantCompositum F L F') = P.singularityDegree k' F' := by
  classical
  have _ := (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex h).1
  let b := Module.finBasis k' (P.singularityQuotient k' F')
  choose w hw using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
  obtain ⟨L, hL, hwL⟩ :=
    exists_finiteDimensional_constantSubfield_of_finset_subset_constantCompositum
      (k := k) (F := F) (Finset.univ.image fun i ↦ (w i : F'))
      (fun _ _ ↦ h ▸ IntermediateField.mem_top)
  let _ : FiniteDimensional k L := hL
  let FL := constantCompositum F L F'
  let _ : Algebra L FL := constantCompositumAlgebra F L F'
  have _ : IsScalarTower L FL F' := isScalarTower_constantCompositum F L F'
  have _ : IsScalarTower k L FL := isScalarTower_base_constantCompositum k F L F'
  have _ : IsScalarTower k FL F' := .of_algebraMap_eq fun _ ↦ rfl
  have hFL : constantCompositum F L FL = ⊤ := (constantCompositum_eq_top_iff F L F' FL).mpr rfl
  have _ : FiniteDimensional L (P.singularityQuotient L FL) :=
    (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex hFL).1
  have hw_int (i) :
      (⟨(w i : F'), hwL _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : FL) ∈
        P.integralClosureSubmodule L FL :=
    (Place.mem_integralClosureSubmodule_iff L FL P).mpr <|
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom P.integers FL F')
        (algebraMap FL F').injective).mp
          ((Place.mem_integralClosureSubmodule_iff k' F' P).mp (w i).2)
  let vL : Fin (Module.finrank k' (P.singularityQuotient k' F')) → P.singularityQuotient L FL :=
    fun i ↦ Submodule.Quotient.mk ⟨⟨(w i : F'), hwL _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))⟩, hw_int i⟩
  have hvL : LinearIndependent L vL := by
    have hcomp : mapSingularityQuotient (L := L) (FL := FL) (k' := k') (F' := F') P ∘ vL = b :=
      funext fun i ↦ by rw [Function.comp_apply, ← hw i]; rfl
    exact LinearIndependent.of_comp
      (mapSingularityQuotient (L := L) (FL := FL) (k' := k') (F' := F') P)
      (hcomp.symm ▸ b.linearIndependent.restrict_scalars' L)
  refine ⟨L, hL, le_antisymm
    (singularityDegree_le_of_tower (L := L) (FL := FL) (k' := k') (F' := F') hF hex hFL h P) ?_⟩
  simpa [Place.singularityDegree_def] using hvL.fintype_card_le_finrank

/-- **Monotonicity of singularity degree along intermediate constant fields**: if `L₁ ≤ L₂` are
intermediate fields of an algebraic extension `k' / k`, then
`P.singularityDegree L₁ (F · L₁) ≤ P.singularityDegree L₂ (F · L₂)`. -/
theorem singularityDegree_mono_intermediateField [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] {L₁ L₂ : IntermediateField k k'} (hle : L₁ ≤ L₂)
    (P : Place k F) :
    let _ := constantCompositumAlgebra F L₁ F'
    let _ := constantCompositumAlgebra F L₂ F'
    have _ : IsScalarTower k L₁ (constantCompositum F L₁ F') :=
      isScalarTower_base_constantCompositum k F L₁ F'
    have _ : IsScalarTower k L₂ (constantCompositum F L₂ F') :=
      isScalarTower_base_constantCompositum k F L₂ F'
    P.singularityDegree L₁ (constantCompositum F L₁ F') ≤
      P.singularityDegree L₂ (constantCompositum F L₂ F') := by
  let FL₁ := constantCompositum F L₁ F'
  let FL₂ := constantCompositum F L₂ F'
  let _ : Algebra L₁ FL₁ := constantCompositumAlgebra F L₁ F'
  let _ : Algebra L₂ FL₂ := constantCompositumAlgebra F L₂ F'
  have _ : IsScalarTower L₁ FL₁ F' := isScalarTower_constantCompositum F L₁ F'
  have _ : IsScalarTower L₂ FL₂ F' := isScalarTower_constantCompositum F L₂ F'
  have _ : IsScalarTower k L₁ FL₁ := isScalarTower_base_constantCompositum k F L₁ F'
  have _ : IsScalarTower k L₂ FL₂ := isScalarTower_base_constantCompositum k F L₂ F'
  have hFL₁ : constantCompositum F L₁ FL₁ = ⊤ := (constantCompositum_eq_top_iff F L₁ F' FL₁).mpr rfl
  have hFL₂ : constantCompositum F L₂ FL₂ = ⊤ := (constantCompositum_eq_top_iff F L₂ F' FL₂).mpr rfl
  let _ : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower k L₁ L₂ := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra L₁ FL₂ := Algebra.compHom FL₂ (algebraMap L₁ L₂)
  have _ : IsScalarTower L₁ L₂ FL₂ := IsScalarTower.of_compHom L₁ L₂ FL₂
  have hleF : FL₁ ≤ FL₂ := constantCompositum_mono (F := F) (F' := F') hle
  let _ : Algebra FL₁ FL₂ := (IntermediateField.inclusion hleF).toAlgebra
  have _ : IsScalarTower F FL₁ FL₂ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k FL₁ FL₂ := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower L₁ FL₁ FL₂ := .of_algebraMap_eq fun _ ↦ rfl
  have _ := (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex hFL₁).1
  have _ := (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex hFL₂).1
  exact singularityDegree_le_of_tower (L := L₁) (FL := FL₁) (k' := L₂) (F' := FL₂)
    hF hex hFL₁ hFL₂ P

/-- **Separable constant-extension vanishing**: if `k' / k` is separable algebraic (finite or
infinite) and `k` is exact in `F`, then `𝒪_P · k' = 𝒪'_P`. -/
theorem constantSpanIntegers_eq_integralClosureSubmodule_of_isSeparable
    [Algebra.IsSeparable k k'] (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (P : Place k F) :
    P.constantSpanIntegers k' F' = P.integralClosureSubmodule k' F' := by
  refine le_antisymm (P.constantSpanIntegers_le_integralClosureSubmodule k' F') fun z hz ↦ ?_
  obtain ⟨L, hL, hzL⟩ := exists_finiteDimensional_constantSubfield_of_mem_constantCompositum
    (k := k) (F := F) (by rw [h]; exact IntermediateField.mem_top (x := z))
  let _ : FiniteDimensional k L := hL
  have _ : Algebra.IsSeparable k L := Algebra.isSeparable_tower_bot_of_isSeparable k L k'
  let FL := constantCompositum F L F'
  let _ : Algebra L FL := constantCompositumAlgebra F L F'
  have _ : IsScalarTower L FL F' := isScalarTower_constantCompositum F L F'
  have _ : IsScalarTower k L FL := isScalarTower_base_constantCompositum k F L F'
  have hFL : constantCompositum F L FL = ⊤ := (constantCompositum_eq_top_iff F L F' FL).mpr rfl
  let b := Module.finBasis k L
  have hb := P.isIntegralBasis_constantBasis hex hFL b
  have hz_intL : IsIntegral P.integers (⟨z, hzL⟩ : FL) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom P.integers FL F')
      (algebraMap FL F').injective).mp ((Place.mem_integralClosureSubmodule_iff k' F' P).mp hz)
  have hz_spanL : (⟨z, hzL⟩ : FL) ∈ P.constantSpanIntegers L FL := by
    have hcoord := hb.isIntegral_iff_repr_mem.mp hz_intL
    rw [← (constantBasis hex hFL b).sum_repr (⟨z, hzL⟩ : FL)]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [constantBasis_apply, Algebra.smul_def, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Place.algebraMap_mem_constantSpanIntegers L FL (hcoord i))
  have hle : Submodule.map (IsScalarTower.toAlgHom L FL F').toLinearMap
      (P.constantSpanIntegers L FL) ≤ (P.constantSpanIntegers k' F').restrictScalars L := by
    rw [Submodule.map_le_iff_le_comap, Place.constantSpanIntegers_le_iff]
    intro f hf
    exact Place.algebraMap_mem_constantSpanIntegers k' F' hf
  exact hle ⟨⟨z, hzL⟩, hz_spanL, rfl⟩

/-- **Separable constant-extension vanishing of singularity degree**: for any separable algebraic
constant extension `F' = F · k'` (finite or infinite) with exact constants `k` in `F`, every place
`P` of `F / k` has `P.singularityDegree k' F' = 0`. -/
theorem singularityDegree_eq_zero_of_isSeparable [Algebra.IsSeparable k k']
    (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F k' F' = ⊤) (P : Place k F) :
    P.singularityDegree k' F' = 0 := by
  have heq := P.constantSpanIntegers_eq_integralClosureSubmodule_of_isSeparable hex h
  have hsub : Subsingleton (P.singularityQuotient k' F') :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr heq.ge)
  rw [Place.singularityDegree_def]
  exact Module.finrank_zero_of_subsingleton

end PlaceFiniteness

end TauCeti.Place

namespace FunctionField

section GenusDrop

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

/-- **Finiteness of the set of places with positive singularity degree** for an arbitrary (possibly
infinite) algebraic constant extension `F' = F · k'` of a regular function field `F / k`. -/
theorem finite_setOf_singularityDegree_ne_zero_of_isAlgebraic [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (h : constantCompositum F k' F' = ⊤) :
    {P : Place k F | P.singularityDegree k' F' ≠ 0}.Finite := by
  classical
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (genus k F + 1)
  choose L hL hLP using fun P : S ↦ P.1.exists_finiteDimensional_singularityDegree_eq hF hex h
  let M : IntermediateField k k' := ⨆ P : S, L P
  have _ : FiniteDimensional k M := finiteDimensional_iSup_intermediateField L
  let FM := constantCompositum F M F'
  let _ : Algebra M FM := constantCompositumAlgebra F M F'
  have _ : IsScalarTower M FM F' := isScalarTower_constantCompositum F M F'
  have _ : IsScalarTower k M FM := isScalarTower_base_constantCompositum k F M F'
  have hFM : constantCompositum F M FM = ⊤ := (constantCompositum_eq_top_iff F M F' FM).mpr rfl
  have _ : FiniteDimensional F FM := finiteDimensional_of_constantCompositum_eq_top (k := k) hFM
  have _ : IsDomain (F ⊗[k] M) := isDomain_tensorProduct_of_isGeometricallyReduced hex M
  have hnM : Module.finrank F FM = Module.finrank k M :=
    finrank_eq_finrank_of_constantCompositum_eq_top (k := k) hFM
  have hexM : IsIntegrallyClosedIn M FM :=
    isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFM
  have hP_pos (P : S) : 1 ≤ P.1.singularityDegree M FM := by
    let _ : Algebra (L P) (constantCompositum F (L P) F') := constantCompositumAlgebra F (L P) F'
    have _ : IsScalarTower k (L P) (constantCompositum F (L P) F') :=
      isScalarTower_base_constantCompositum k F (L P) F'
    have hle : P.1.singularityDegree (L P) (constantCompositum F (L P) F') ≤
        P.1.singularityDegree M FM :=
      Place.singularityDegree_mono_intermediateField (F' := F') hF hex (le_iSup L P) P.1
    have hne : P.1.singularityDegree k' F' ≠ 0 := hS P.2
    rw [hLP P] at hle
    omega
  have hgenus := genus_eq_genus_add_finsum_singularityDegree hF hex hFM hexM hnM
  have hfin := finite_setOf_singularityDegree_ne_zero hF hex hFM hexM hnM
  have hSsub : S ⊆ hfin.toFinset := fun P hP ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Nat.pos_iff_ne_zero.mp (hP_pos ⟨P, hP⟩)
  have hsum_ge : S.card ≤ ∑ P ∈ hfin.toFinset, P.singularityDegree M FM := by
    calc S.card = ∑ _P ∈ S, 1 := by simp
      _ ≤ ∑ P ∈ S, P.singularityDegree M FM := Finset.sum_le_sum fun P hP ↦ hP_pos ⟨P, hP⟩
      _ ≤ ∑ P ∈ hfin.toFinset, P.singularityDegree M FM := Finset.sum_le_sum_of_subset hSsub
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp [Function.support])] at hgenus
  omega

private theorem genus_eq_of_forall_singularityDegree_eq_zero [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (h : constantCompositum F k' F' = ⊤)
    (h0 : ∀ P : Place k F, P.singularityDegree k' F' = 0) :
    genus k' F' = genus k F := by
  classical
  refine le_antisymm (genus_le_genus_of_constantCompositum_eq_top hF h) ?_
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have _ : Algebra.IsAlgebraic F F' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
  let _ (P : Place k F) : Finite {P' : Place k' F' // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P).to_subtype
  have hLD : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F :=
    linearDisjoint_of_isGeometricallyReduced hex
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ := hF.finiteDimensional_adjoin hx
  set z := Units.mk0 x hx.ne_zero
  set B := Divisor.poles hF z
  set B' := Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)
  have hx' : Transcendental k' (algebraMap F F' x) := hx.algebraMap_of_isAlgebraic
  have hdegB : Divisor.degree B = Module.finrank k⟮x⟯ F := Divisor.degree_poles hF z hx
  have hdeg : Divisor.degree B' = Divisor.degree B := by
    rw [hdegB, ← finrank_over_adjoin_simple_eq_of_linearDisjoint hLD h x]
    exact Divisor.degree_poles hF' _ (by simpa [z, Transcendental] using hx')
  have hpos : 0 < Divisor.degree B := by rw [hdegB]; exact_mod_cast Module.finrank_pos
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  let l : ℕ := c.toNat
  have hl : c ≤ l * Divisor.degree B := by nlinarith [Int.self_le_toNat c]
  have hgen := hc (l • B) (by rwa [map_nsmul, nsmul_eq_mul])
  have _ := finiteDimensional_riemannRochSpace hF' (l • B')
  let b' := Module.finBasis k' (riemannRochSpace (l • B'))
  obtain ⟨N, hN, hbN⟩ :=
    exists_finiteDimensional_constantSubfield_of_finset_subset_constantCompositum
      (k := k) (F := F) (Finset.univ.image fun i ↦ (b' i : F'))
      (fun _ _ ↦ h ▸ IntermediateField.mem_top)
  let _ : FiniteDimensional k N := hN
  let FN := constantCompositum F N F'
  let _ : Algebra N FN := constantCompositumAlgebra F N F'
  have _ : IsScalarTower N FN F' := isScalarTower_constantCompositum F N F'
  have _ : IsScalarTower k N FN := isScalarTower_base_constantCompositum k F N F'
  have _ : IsScalarTower k FN F' := .of_algebraMap_eq fun _ ↦ rfl
  have hFN : constantCompositum F N FN = ⊤ := (constantCompositum_eq_top_iff F N F' FN).mpr rfl
  have _ : FiniteDimensional F FN := finiteDimensional_of_constantCompositum_eq_top (k := k) hFN
  have _ : IsDomain (F ⊗[k] N) := isDomain_tensorProduct_of_isGeometricallyReduced hex N
  have hnN : Module.finrank F FN = Module.finrank k N :=
    finrank_eq_finrank_of_constantCompositum_eq_top (k := k) hFN
  have hexN : IsIntegrallyClosedIn N FN :=
    isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFN
  have hFN_ff : IsFunctionField N FN := hF.of_constantCompositum_eq_top hFN
  have hgN : genus N FN = genus k F := by
    rw [genus_eq_genus_iff_forall_constantSpanIntegers_eq hF hex hFN hexN hnN]; intro P
    have _ := P.finiteDimensional_singularityQuotient hF hex hFN hexN hnN
    have _ := (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex h).1
    rw [← P.singularityDegree_eq_zero_iff N FN]
    exact Nat.eq_zero_of_le_zero (h0 P ▸
      singularityDegree_le_of_tower (L := N) (FL := FN) (k' := k') (F' := F') hF hex hFN h P)
  have hdim_le : (l • B').dim ≤ (l • B).dim := by
    rw [← Divisor.dim_conorm_of_genus_eq hFN hnN hF hex hexN hgN (l • B)]
    have _ : Algebra.IsAlgebraic FN F' := Algebra.IsAlgebraic.tower_top (K := F) FN
    have hB'_con : l • B' = Divisor.conorm k' F' (l • B) := by
      rw [map_nsmul, Divisor.conorm_poles k' F' hF hF']
    have hmemN (i) :
        (⟨(b' i : F'), hbN _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : FN) ∈
          riemannRochSpace (Divisor.conorm N FN (l • B)) := by
      have hbi : (b' i : F') ∈ riemannRochSpace (Divisor.conorm k' F' (l • B)) := by
        rw [← hB'_con]; exact (b' i).2
      refine (mem_riemannRochSpace_algebraMap_iff_of_coeff_eq hF' (fun P' ↦ ?_) _).mp hbi
      rw [Divisor.coeff_conorm, Divisor.coeff_conorm, Place.restrict_restrict,
        Place.ramificationIdx_restrict_mul (k₁ := N) (F₀ := F) (F₁ := FN) P']
      push_cast; ring
    let vN : Fin (Module.finrank k' (riemannRochSpace (l • B'))) →
        riemannRochSpace (Divisor.conorm N FN (l • B)) :=
      fun i ↦ ⟨⟨(b' i : F'), hbN _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, hmemN i⟩
    have hvN : LinearIndependent N vN := by
      let f : riemannRochSpace (Divisor.conorm N FN (l • B)) →ₗ[N] (F' : Type _) :=
        (IsScalarTower.toAlgHom N FN F').toLinearMap.comp
          (riemannRochSpace (Divisor.conorm N FN (l • B))).subtype
      exact LinearIndependent.of_comp f
        ((b'.linearIndependent.map' (riemannRochSpace (l • B')).subtype
          (Submodule.ker_subtype _)).restrict_scalars' N)
    have _ := finiteDimensional_riemannRochSpace hFN_ff (Divisor.conorm N FN (l • B))
    have hcard := hvN.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    simpa only [Divisor.dim_def] using hcard
  have hR := Divisor.degree_add_one_sub_dim_le_genus hF' (l • B')
  rw [map_nsmul, hdeg, ← map_nsmul] at hR
  omega

/-- **Rosenlicht's genus drop formula for an arbitrary algebraic constant extension** (finite or
infinite) of a regular function field `F / k`:
`genus k F = genus k' F' + ∑ᶠ P : Place k F, P.singularityDegree k' F'`. -/
theorem genus_eq_genus_add_finsum_singularityDegree_of_isAlgebraic [Algebra.IsAlgebraic k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (h : constantCompositum F k' F' = ⊤) :
    genus k F = genus k' F' + ∑ᶠ P : Place k F, P.singularityDegree k' F' := by
  classical
  have hfin := finite_setOf_singularityDegree_ne_zero_of_isAlgebraic hF hex h
  let S : Finset (Place k F) := hfin.toFinset
  choose L hL hLP using fun P : S ↦ P.1.exists_finiteDimensional_singularityDegree_eq hF hex h
  let M : IntermediateField k k' := ⨆ P : S, L P
  have _ : FiniteDimensional k M := finiteDimensional_iSup_intermediateField L
  let FM := constantCompositum F M F'
  let _ : Algebra M FM := constantCompositumAlgebra F M F'
  have _ : IsScalarTower M FM F' := isScalarTower_constantCompositum F M F'
  have _ : IsScalarTower k M FM := isScalarTower_base_constantCompositum k F M F'
  have hFM : constantCompositum F M FM = ⊤ := (constantCompositum_eq_top_iff F M F' FM).mpr rfl
  have _ : FiniteDimensional F FM := finiteDimensional_of_constantCompositum_eq_top (k := k) hFM
  have _ : IsDomain (F ⊗[k] M) := isDomain_tensorProduct_of_isGeometricallyReduced hex M
  have hnM : Module.finrank F FM = Module.finrank k M :=
    finrank_eq_finrank_of_constantCompositum_eq_top (k := k) hFM
  have hexM : IsIntegrallyClosedIn M FM :=
    isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFM
  have hFM_ff : IsFunctionField M FM := hF.of_constantCompositum_eq_top hFM
  have _ : Algebra.IsGeometricallyReduced M FM :=
    isGeometricallyReduced_of_constantCompositum_eq_top hF hFM
  have _ : Algebra.IsAlgebraic M k' := Algebra.IsAlgebraic.tower_top (K := k) M
  have hcomp_M : constantCompositum FM k' F' = ⊤ :=
    constantCompositum_eq_top_of_eq_top F k' F' FM h
  have hdeg_eq (N : IntermediateField k k') [FiniteDimensional k N] (hMN : M ≤ N) (P : Place k F) :
      let _ := constantCompositumAlgebra F N F'
      have _ := isScalarTower_base_constantCompositum k F N F'
      P.singularityDegree N (constantCompositum F N F') = P.singularityDegree k' F' := by
    let FN := constantCompositum F N F'
    let _ : Algebra N FN := constantCompositumAlgebra F N F'
    have _ : IsScalarTower N FN F' := isScalarTower_constantCompositum F N F'
    have _ : IsScalarTower k N FN := isScalarTower_base_constantCompositum k F N F'
    have _ : IsScalarTower k FN F' := .of_algebraMap_eq fun _ ↦ rfl
    have hFN : constantCompositum F N FN = ⊤ := (constantCompositum_eq_top_iff F N F' FN).mpr rfl
    have _ := (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex hFN).1
    have _ := (P.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex h).1
    have hle1 := singularityDegree_le_of_tower (L := N) (FL := FN) (k' := k') (F' := F')
      hF hex hFN h P
    by_cases hP : P ∈ S
    · let _ : Algebra (L ⟨P, hP⟩) (constantCompositum F (L ⟨P, hP⟩) F') :=
        constantCompositumAlgebra F (L ⟨P, hP⟩) F'
      have _ : IsScalarTower k (L ⟨P, hP⟩) (constantCompositum F (L ⟨P, hP⟩) F') :=
        isScalarTower_base_constantCompositum k F (L ⟨P, hP⟩) F'
      have hle2 : P.singularityDegree (L ⟨P, hP⟩) (constantCompositum F (L ⟨P, hP⟩) F') ≤
          P.singularityDegree N FN :=
        Place.singularityDegree_mono_intermediateField (F' := F') hF hex
          (le_trans (le_iSup L ⟨P, hP⟩) hMN) P
      rw [hLP ⟨P, hP⟩] at hle2
      exact le_antisymm hle1 hle2
    · have h0 : P.singularityDegree k' F' = 0 := by simpa [S] using hP
      exact (Nat.eq_zero_of_le_zero (h0 ▸ hle1)).trans h0.symm
  have hdegM : ∀ P : Place k F, P.singularityDegree M FM = P.singularityDegree k' F' :=
    hdeg_eq M le_rfl
  have hQ_zero (Q : Place M FM) : Q.singularityDegree k' F' = 0 := by
    obtain ⟨N₀, hN₀, hQN₀⟩ := Q.exists_finiteDimensional_singularityDegree_eq hFM_ff hexM hcomp_M
    let _ : FiniteDimensional M N₀ := hN₀
    let N : IntermediateField k k' := N₀.restrictScalars k
    have hMN : M ≤ N := fun c hc ↦ N₀.algebraMap_mem ⟨c, hc⟩
    let _ : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
    have _ : IsScalarTower k M N := .of_algebraMap_eq fun _ ↦ rfl
    have _ : FiniteDimensional k N :=
      have _ : FiniteDimensional M N :=
        (show N₀ ≃ₐ[M] N from
          { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
            commutes' := fun _ ↦ rfl }).toLinearEquiv.finiteDimensional
      Module.Finite.trans M N
    let FN := constantCompositum FM N₀ F'
    have hFN_eq : FN.toSubfield = (constantCompositum F N F').toSubfield := by
      ext z; change z ∈ FN ↔ z ∈ constantCompositum F N F'
      have hle1 : constantCompositum F N F' ≤ FN.restrictScalars F :=
        (constantCompositum_le_iff F N F').mpr fun c ↦
          algebraMap_mem_constantCompositum FM N₀ F' ⟨c.1, c.2⟩
      have hle2 : FN ≤ (constantCompositum F N F').toSubfield.toIntermediateField (fun x ↦
          constantCompositum_mono (F := F) (F' := F') hMN x.2) :=
        (constantCompositum_le_iff FM N₀ F').mpr fun c ↦
          algebraMap_mem_constantCompositum F N F' ⟨c.1, c.2⟩
      exact ⟨fun hz ↦ hle2 hz, fun hz ↦ hle1 hz⟩
    let _ : Algebra N₀ FN := constantCompositumAlgebra FM N₀ F'
    have _ : IsScalarTower N₀ FN F' := isScalarTower_constantCompositum FM N₀ F'
    have _ : IsScalarTower M N₀ FN := isScalarTower_base_constantCompositum M FM N₀ F'
    have hFN : constantCompositum FM N₀ FN = ⊤ :=
      (constantCompositum_eq_top_iff FM N₀ F' FN).mpr rfl
    have _ : FiniteDimensional FM FN := finiteDimensional_of_constantCompositum_eq_top (k := M) hFN
    have _ : IsDomain (FM ⊗[M] N₀) := isDomain_tensorProduct_of_isGeometricallyReduced hexM N₀
    have hnN : Module.finrank FM FN = Module.finrank M N₀ :=
      finrank_eq_finrank_of_constantCompositum_eq_top (k := M) hFN
    have hexN₀ : IsIntegrallyClosedIn N₀ FN :=
      isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hexM hFN
    let FN' := constantCompositum F N F'
    let _ : Algebra N FN' := constantCompositumAlgebra F N F'
    have _ : IsScalarTower N FN' F' := isScalarTower_constantCompositum F N F'
    have _ : IsScalarTower k N FN' := isScalarTower_base_constantCompositum k F N F'
    have hFN' : constantCompositum F N FN' = ⊤ := (constantCompositum_eq_top_iff F N F' FN').mpr rfl
    have _ : FiniteDimensional F FN' := finiteDimensional_of_constantCompositum_eq_top (k := k) hFN'
    have _ : IsDomain (F ⊗[k] N) := isDomain_tensorProduct_of_isGeometricallyReduced hex N
    have hnN' : Module.finrank F FN' = Module.finrank k N :=
      finrank_eq_finrank_of_constantCompositum_eq_top (k := k) hFN'
    have hexN' : IsIntegrallyClosedIn N FN' :=
      isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFN'
    have hgN' := genus_eq_genus_add_finsum_singularityDegree hF hex hFN' hexN' hnN'
    have hgM := genus_eq_genus_add_finsum_singularityDegree hF hex hFM hexM hnM
    have hsum_eq : (∑ᶠ P : Place k F, P.singularityDegree N FN') =
        ∑ᶠ P : Place k F, P.singularityDegree M FM :=
      finsum_congr fun P ↦ (hdeg_eq N hMN P).trans (hdegM P).symm
    have hg_eq_N : genus N FN' = genus M FM := by omega
    let σN : N ≃+* N₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let τN : FN' ≃+* FN := RingEquiv.subringCongr (congrArg Subfield.toSubring hFN_eq.symm)
    have hg_N0_eq : genus N₀ FN = genus N FN' := genus_eq_of_ringEquiv σN τN fun _ ↦ Subtype.ext rfl
    have hspan_eq := (genus_eq_genus_iff_forall_constantSpanIntegers_eq
      hFM_ff hexM hFN hexN₀ hnN).mp (hg_N0_eq.trans hg_eq_N) Q
    have _ := Q.finiteDimensional_singularityQuotient hFM_ff hexM hFN hexN₀ hnN
    rw [← hQN₀, Q.singularityDegree_eq_zero_iff N₀ FN]; exact hspan_eq
  rw [genus_eq_of_forall_singularityDegree_eq_zero hFM_ff hexM hcomp_M hQ_zero,
    genus_eq_genus_add_finsum_singularityDegree hF hex hFM hexM hnM]
  exact congrArg _ (finsum_congr hdegM)

end GenusDrop

end FunctionField

namespace TauCeti.Place

open FunctionField

section TowerAdditivity

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

/-- **Tower additivity and semilocal splitting** (equations (2.1)–(2.2)): for a regular algebraic
tower `k ⊆ L ⊆ k'` with `FL = F · L` and `F' = F · k'`,
`P.singularityDegree k' F' =
P.singularityDegree L FL + ∑ᶠ Q ∈ {Q | Q|_F = P}, Q.singularityDegree k' F'`. -/
theorem singularityDegree_tower_of_isAlgebraic {L FL : Type*} [Field L] [Field FL]
    [Algebra k L] [Algebra L k'] [IsScalarTower k L k']
    [Algebra k FL] [Algebra L FL] [Algebra F FL] [Algebra FL F']
    [Algebra L F'] [IsScalarTower L k' F'] [IsScalarTower k L FL]
    [IsScalarTower k F FL] [IsScalarTower L FL F'] [IsScalarTower F FL F']
    [Algebra.IsAlgebraic k k'] [Algebra.IsAlgebraic k L]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F] (hFL : constantCompositum F L FL = ⊤)
    (h : constantCompositum F k' F' = ⊤) (P : Place k F) :
    have _ : Algebra.IsAlgebraic L k' := Algebra.IsAlgebraic.tower_top (K := k) L
    have _ : Algebra.IsAlgebraic F FL := isAlgebraic_of_constantCompositum_eq_top (k := k) hFL
    P.singularityDegree k' F' = P.singularityDegree L FL +
        ∑ᶠ Q ∈ {Q : Place L FL | Q.restrict k F = P}, Q.singularityDegree k' F' := by
  classical
  have _ : Algebra.IsAlgebraic L k' := Algebra.IsAlgebraic.tower_top (K := k) L
  have _ : Algebra.IsAlgebraic F FL := isAlgebraic_of_constantCompositum_eq_top (k := k) hFL
  have _ : Algebra.IsAlgebraic F F' := isAlgebraic_of_constantCompositum_eq_top (k := k) h
  have _ : Algebra.IsAlgebraic FL F' := Algebra.IsAlgebraic.tower_top (K := F) FL
  have hFL_ff : IsFunctionField L FL := hF.of_constantCompositum_eq_top hFL
  have hF'_ff : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have hexL : IsIntegrallyClosedIn L FL :=
    isIntegrallyClosedIn_of_isGeometricallyReduced_constantCompositum_eq_top hex hFL
  have _ : Algebra.IsGeometricallyReduced L FL :=
    isGeometricallyReduced_of_constantCompositum_eq_top hF hFL
  have hcomp_L : constantCompositum FL k' F' = ⊤ := by
    have hle : constantCompositum F k' F' ≤ (constantCompositum FL k' F').restrictScalars F :=
      (constantCompositum_le_iff F k' F').mpr fun c ↦ algebraMap_mem_constantCompositum FL k' F' c
    rw [h] at hle; exact eq_top_iff.mpr fun z _ ↦ hle IntermediateField.mem_top
  have hloc_le (P₀ : Place k F) : P₀.singularityDegree k' F' ≤ P₀.singularityDegree L FL +
      ∑ᶠ Q ∈ {Q : Place L FL | Q.restrict k F = P₀}, Q.singularityDegree k' F' := by
    have _ := (P₀.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex hFL).1
    have _ := (P₀.finiteDimensional_singularityQuotient_of_isAlgebraic hF hex h).1
    have hSfin := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hFL P₀
    let S := hSfin.toFinset
    have _ (Q : S) :=
      (Q.1.finiteDimensional_singularityQuotient_of_isAlgebraic hFL_ff hexL hcomp_L).1
    let A : Submodule k' F' := P₀.constantSpanIntegers k' F'
    let B : Submodule k' F' :=
      Submodule.span k' (algebraMap FL F' '' P₀.integralClosureSubmodule L FL)
    let C : Submodule k' F' := P₀.integralClosureSubmodule k' F'
    have hAB : A ≤ B := (Place.constantSpanIntegers_le_iff _ _ _).mpr fun f hf ↦
      Submodule.subset_span ⟨algebraMap F FL f,
        (Place.mem_integralClosureSubmodule_iff L FL P₀).mpr
          (isIntegral_algebraMap (x := (⟨f, hf⟩ : P₀.integers))),
        (IsScalarTower.algebraMap_apply F FL F' f).symm⟩
    have hBC : B ≤ C := Submodule.span_le.mpr fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸
      (Place.mem_integralClosureSubmodule_iff k' F' P₀).mpr
        (((Place.mem_integralClosureSubmodule_iff L FL P₀).mp hx).map
          (IsScalarTower.toAlgHom P₀.integers FL F'))
    let b := Module.finBasis L (P₀.singularityQuotient L FL)
    choose w hw using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
    let pB := A.submoduleOf B
    let vB : Fin (Module.finrank L (P₀.singularityQuotient L FL)) → (↥B ⧸ pB) :=
      fun i ↦ pB.mkQ ⟨algebraMap FL F' (w i : FL), Submodule.subset_span ⟨(w i : FL), (w i).2, rfl⟩⟩
    have hspB : ⊤ ≤ Submodule.span k' (Set.range vB) := by
      let pL := (P₀.constantSpanIntegers L FL).submoduleOf (P₀.integralClosureSubmodule L FL)
      have hmemB : ∀ x (hxB : x ∈ B), pB.mkQ ⟨x, hxB⟩ ∈ Submodule.span k' (Set.range vB) :=
        fun x hxB ↦ by
          induction hxB using Submodule.span_induction with
          | mem _ hy =>
            obtain ⟨u, hu, rfl⟩ := hy
            have hq : pL.mkQ (⟨u, hu⟩ - ∑ i, b.repr (pL.mkQ ⟨u, hu⟩) i • w i) = 0 := by
              rw [LinearMap.map_sub, map_sum pL.mkQ]
              exact sub_eq_zero.mpr (by
                conv_lhs => rw [← b.sum_repr (pL.mkQ ⟨u, hu⟩)]
                exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, ← hw i]; rfl)
            have hmem' : ((⟨u, hu⟩ - ∑ i, b.repr (pL.mkQ ⟨u, hu⟩) i • w i :
                P₀.integralClosureSubmodule L FL) : FL) ∈ P₀.constantSpanIntegers L FL :=
              (Submodule.Quotient.mk_eq_zero pL).mp (by simpa only [Submodule.mkQ_apply] using hq)
            have hdiff : u - ∑ i, b.repr (pL.mkQ ⟨u, hu⟩) i • (w i : FL) ∈
                P₀.constantSpanIntegers L FL := by
              simpa only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
                using hmem'
            have hdiffA : algebraMap FL F'
                (u - ∑ i, b.repr (pL.mkQ ⟨u, hu⟩) i • (w i : FL)) ∈ A := by
              have hle : Submodule.map (IsScalarTower.toAlgHom L FL F').toLinearMap
                  (P₀.constantSpanIntegers L FL) ≤ A.restrictScalars L := by
                rw [Submodule.map_le_iff_le_comap, Place.constantSpanIntegers_le_iff]
                intro f hf; change algebraMap FL F' (algebraMap F FL f) ∈ A
                rw [← IsScalarTower.algebraMap_apply F FL F']
                exact Place.algebraMap_mem_constantSpanIntegers k' F' hf
              exact hle ⟨_, hdiff, rfl⟩
            have hq_eq : pB.mkQ ⟨algebraMap FL F' u, Submodule.subset_span ⟨u, hu, rfl⟩⟩ =
                ∑ i, algebraMap L k' (b.repr (pL.mkQ ⟨u, hu⟩) i) • vB i := by
              rw [← sub_eq_zero]
              have hsum : ∑ i, algebraMap L k' (b.repr (pL.mkQ ⟨u, hu⟩) i) • vB i =
                  pB.mkQ (∑ i, algebraMap L k' (b.repr (pL.mkQ ⟨u, hu⟩) i) •
                    (⟨algebraMap FL F' (w i : FL),
                      Submodule.subset_span ⟨(w i : FL), (w i).2, rfl⟩⟩ : B)) := by
                rw [map_sum pB.mkQ]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [LinearMap.map_smul]
              rw [hsum, ← LinearMap.map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              have hcoe : ((⟨algebraMap FL F' u, Submodule.subset_span ⟨u, hu, rfl⟩⟩ -
                  ∑ i, algebraMap L k' (b.repr (pL.mkQ ⟨u, hu⟩) i) •
                    (⟨algebraMap FL F' (w i : FL),
                      Submodule.subset_span ⟨(w i : FL), (w i).2, rfl⟩⟩ : B) : B) : F') =
                  algebraMap FL F' (u - ∑ i, b.repr (pL.mkQ ⟨u, hu⟩) i • (w i : FL)) := by
                simp only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum,
                  SetLike.val_smul, map_sub, map_sum]
                congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Algebra.smul_def, Algebra.smul_def, map_mul,
                  ← IsScalarTower.algebraMap_apply L FL F',
                  ← IsScalarTower.algebraMap_apply L k' F']
              change ((⟨algebraMap FL F' u, Submodule.subset_span ⟨u, hu, rfl⟩⟩ -
                  ∑ i, algebraMap L k' (b.repr (pL.mkQ ⟨u, hu⟩) i) •
                    (⟨algebraMap FL F' (w i : FL),
                      Submodule.subset_span ⟨(w i : FL), (w i).2, rfl⟩⟩ : B) : B) : F') ∈ A
              rwa [hcoe]
            rw [hq_eq]
            exact Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          | zero => change pB.mkQ (0 : ↥B) ∈ _; rw [LinearMap.map_zero]; exact Submodule.zero_mem _
          | add x y hxB hyB hx hy =>
            rw [show pB.mkQ ⟨x + y, Submodule.add_mem _ hxB hyB⟩ = pB.mkQ ⟨x, hxB⟩ + pB.mkQ ⟨y, hyB⟩
              from LinearMap.map_add pB.mkQ ⟨x, hxB⟩ ⟨y, hyB⟩]
            exact Submodule.add_mem _ hx hy
          | smul c x hxB hx =>
            rw [show pB.mkQ ⟨c • x, Submodule.smul_mem _ c hxB⟩ = c • pB.mkQ ⟨x, hxB⟩
              from LinearMap.map_smul pB.mkQ c ⟨x, hxB⟩]
            exact Submodule.smul_mem _ _ hx
      intro q _; obtain ⟨⟨x, hxB⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact hmemB x hxB
    have hBA_le : Module.finrank k' (↥B ⧸ A.submoduleOf B) ≤ P₀.singularityDegree L FL := by
      have h1 := finrank_range_le_card (R := k') vB
      rw [Set.finrank, top_unique hspB, finrank_top, Fintype.card_fin] at h1
      rwa [Place.singularityDegree_def]
    have hC_le_Q (Q : S) : C ≤ Q.1.integralClosureSubmodule k' F' := fun z hz ↦ by
      rw [Place.mem_integralClosureSubmodule_iff_forall_restrict_eq k' F' Q.1 hF'_ff]
      intro R hRQ
      exact (Place.mem_integralClosureSubmodule_iff_forall_restrict_eq k' F' P₀ hF'_ff).mp hz R
        (by rw [← Place.restrict_restrict (k₀ := k) (F₀ := F) (k₁ := L) (F₁ := FL) R, hRQ,
          hSfin.mem_toFinset.mp Q.2])
    let Ψ : ↥C →ₗ[k'] ((Q : S) → Q.1.singularityQuotient k' F') :=
      LinearMap.pi fun Q ↦ (Submodule.mkQ _).comp (Submodule.inclusion (hC_le_Q Q))
    have hLD_Lk' : (IsScalarTower.toAlgHom L k' F').fieldRange.LinearDisjoint FL :=
      linearDisjoint_of_isGeometricallyReduced hexL
    let bk' := Basis.ofVectorSpace L k'
    let Bk' := constantBasisOfLinearDisjoint hLD_Lk' hcomp_L bk'
    have hkerΨ : LinearMap.ker Ψ ≤ B.submoduleOf C := fun ⟨z, hzC⟩ hz0 ↦
      (mem_span_image_iff_of_linearDisjoint hLD_Lk' hcomp_L bk'
        (P₀.integralClosureSubmodule L FL)).mpr fun i ↦
        (Place.mem_integralClosureSubmodule_iff_forall_restrict_eq L FL P₀ hFL_ff).mpr fun Q hQ ↦ by
          let pQ := (Q.constantSpanIntegers k' F').submoduleOf (Q.integralClosureSubmodule k' F')
          have hq0 : pQ.mkQ ⟨z, hC_le_Q ⟨Q, hSfin.mem_toFinset.mpr hQ⟩ hzC⟩ = 0 :=
            congrFun hz0 ⟨Q, hSfin.mem_toFinset.mpr hQ⟩
          exact (mem_constantSpanIntegers_iff_of_linearDisjoint hLD_Lk' hcomp_L bk' Q).mp
            ((Submodule.Quotient.mk_eq_zero pQ).mp
              (by simpa only [Submodule.mkQ_apply] using hq0)) i
    have hB_ker : B.submoduleOf C ≤ LinearMap.ker Ψ := by
      intro ⟨z, hzC⟩ hzB; rw [LinearMap.mem_ker]; funext Q
      change Submodule.Quotient.mk (p := (Q.1.constantSpanIntegers k' F').submoduleOf
          (Q.1.integralClosureSubmodule k' F')) ⟨z, hC_le_Q Q hzC⟩ = 0
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have hBQ : B ≤ Q.1.constantSpanIntegers k' F' := Submodule.span_le.mpr fun _ ⟨x, hx, hx'⟩ ↦
        hx' ▸ Place.algebraMap_mem_constantSpanIntegers k' F'
          ((Place.mem_integralClosureSubmodule_iff_forall_restrict_eq L FL P₀ hFL_ff).mp hx Q.1
            (hSfin.mem_toFinset.mp Q.2))
      exact hBQ hzB
    have hιCB_inj : Function.Injective ((B.submoduleOf C).liftQ Ψ hB_ker) :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hkerΨ)
    have hCB_le : Module.finrank k' (↥C ⧸ B.submoduleOf C) ≤
        ∑ᶠ Q ∈ {Q : Place L FL | Q.restrict k F = P₀}, Q.singularityDegree k' F' := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hιCB_inj
      rw [Module.finrank_pi_fintype] at h1
      rw [finsum_mem_eq_finite_toFinset_sum _ hSfin, ← Finset.sum_coe_sort S]
      simpa only [Place.singularityDegree_def] using h1
    have hfin_CB : FiniteDimensional k' (↥C ⧸ B.submoduleOf C) := by
      let π : (↥C ⧸ A.submoduleOf C) →ₗ[k'] (↥C ⧸ B.submoduleOf C) :=
        Submodule.mapQ _ _ LinearMap.id fun _ hx ↦ hAB hx
      exact Module.Finite.of_surjective π fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hfin_BA : FiniteDimensional k' (↥B ⧸ A.submoduleOf B) := by
      let ι : (↥B ⧸ A.submoduleOf B) →ₗ[k'] (↥C ⧸ A.submoduleOf C) :=
        Submodule.mapQ _ _ (Submodule.inclusion hBC) fun _ hx ↦ hx
      exact Module.Finite.of_injective ι (by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
        obtain ⟨⟨x, hxB⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [LinearMap.mem_ker] at hq
        have hq' : Submodule.Quotient.mk (p := A.submoduleOf C) ⟨x, hBC hxB⟩ = 0 := hq
        exact (Submodule.Quotient.mk_eq_zero (A.submoduleOf B)).mpr
          ((Submodule.Quotient.mk_eq_zero (A.submoduleOf C)).mp hq'))
    have hfinrank : P₀.singularityDegree k' F' =
        Module.finrank k' (↥B ⧸ A.submoduleOf B) + Module.finrank k' (↥C ⧸ B.submoduleOf C) := by
      rw [Place.singularityDegree_def, Module.finrank, Module.finrank, Module.finrank,
        rank_quotient_submoduleOf_tower hAB hBC,
        Cardinal.toNat_add (Module.rank_lt_aleph0 k' _) (Module.rank_lt_aleph0 k' _)]
    omega
  have hg1 := genus_eq_genus_add_finsum_singularityDegree_of_isAlgebraic hF hex h
  have hg2 := genus_eq_genus_add_finsum_singularityDegree_of_isAlgebraic hF hex hFL
  have hg3 := genus_eq_genus_add_finsum_singularityDegree_of_isAlgebraic hFL_ff hexL hcomp_L
  have hfin1 := finite_setOf_singularityDegree_ne_zero_of_isAlgebraic hF hex h
  have hfin2 := finite_setOf_singularityDegree_ne_zero_of_isAlgebraic hF hex hFL
  have hfin3 := finite_setOf_singularityDegree_ne_zero_of_isAlgebraic hFL_ff hexL hcomp_L
  let T : Finset (Place k F) := insert P
    (hfin1.toFinset ∪ hfin2.toFinset ∪ hfin3.toFinset.image fun Q ↦ Q.restrict k F)
  have hsum1 : (∑ᶠ P₀ : Place k F, P₀.singularityDegree k' F') =
      ∑ P₀ ∈ T, P₀.singularityDegree k' F' :=
    finsum_eq_sum_of_support_subset _ fun P₀ hP₀ ↦ Finset.mem_insert_of_mem <|
      Finset.mem_union_left _ <| Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hP₀)
  have hsum2 : (∑ᶠ P₀ : Place k F, P₀.singularityDegree L FL) =
      ∑ P₀ ∈ T, P₀.singularityDegree L FL :=
    finsum_eq_sum_of_support_subset _ fun P₀ hP₀ ↦ Finset.mem_insert_of_mem <|
      Finset.mem_union_left _ <| Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hP₀)
  have hsum3 : (∑ᶠ Q : Place L FL, Q.singularityDegree k' F') =
      ∑ P₀ ∈ T, ∑ᶠ Q ∈ {Q : Place L FL | Q.restrict k F = P₀}, Q.singularityDegree k' F' := by
    rw [finsum_eq_sum_of_support_subset _ (s := hfin3.toFinset) (by simp [Function.support])]
    let fib (P₀ : Place k F) :=
      (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hFL P₀).toFinset
    have hsub : hfin3.toFinset ⊆ T.biUnion fib := fun Q hQ ↦
      Finset.mem_biUnion.mpr ⟨Q.restrict k F,
        Finset.mem_insert_of_mem <| Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ),
        by simp [fib]⟩
    have hsum_bi : ∑ Q ∈ hfin3.toFinset, Q.singularityDegree k' F' =
        ∑ Q ∈ T.biUnion fib, Q.singularityDegree k' F' :=
      Finset.sum_subset hsub fun Q _ hQ ↦ by simpa using hQ
    rw [hsum_bi, Finset.sum_biUnion (fun P₁ _ P₂ _ hne ↦ Finset.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦
      hne <| (by simpa [fib] using hQ₁ : Q.restrict k F = P₁).symm.trans
        (by simpa [fib] using hQ₂))]
    exact Finset.sum_congr rfl fun P₀ _ ↦ (finsum_mem_eq_finite_toFinset_sum _
      (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hFL P₀)).symm
  have htot : ∑ P₀ ∈ T, P₀.singularityDegree k' F' = ∑ P₀ ∈ T, (P₀.singularityDegree L FL +
      ∑ᶠ Q ∈ {Q : Place L FL | Q.restrict k F = P₀}, Q.singularityDegree k' F') := by
    rw [Finset.sum_add_distrib]; omega
  by_contra hne
  have hlt : P.singularityDegree k' F' < P.singularityDegree L FL +
      ∑ᶠ Q ∈ {Q : Place L FL | Q.restrict k F = P}, Q.singularityDegree k' F' :=
    lt_of_le_of_ne (hloc_le P) hne
  have hsum_lt : ∑ P₀ ∈ T, P₀.singularityDegree k' F' < ∑ P₀ ∈ T, (P₀.singularityDegree L FL +
      ∑ᶠ Q ∈ {Q : Place L FL | Q.restrict k F = P₀}, Q.singularityDegree k' F') :=
    Finset.sum_lt_sum (fun P₀ _ ↦ hloc_le P₀) ⟨P, Finset.mem_insert_self _ _, hlt⟩
  omega

end TowerAdditivity

end TauCeti.Place

section Definitions

namespace FunctionField

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- The canonical algebraic closure of `K` inside `AlgebraicClosure F`, used as the base field
for the geometric singularity degree `TauCeti.Place.geomSingularityDegree`. -/
abbrev algClosureConst : IntermediateField K (AlgebraicClosure F) :=
  algebraicClosure K (AlgebraicClosure F)

/-- The geometric constant extension `F · algClosureConst K F` inside `AlgebraicClosure F`. -/
def algClosureExt : IntermediateField F (AlgebraicClosure F) :=
  constantCompositum F (algClosureConst K F) (AlgebraicClosure F)

instance instAlgebraAlgClosureConstExt : Algebra (algClosureConst K F) (algClosureExt K F) :=
  constantCompositumAlgebra F (algClosureConst K F) (AlgebraicClosure F)

instance instIsScalarTowerBaseAlgClosureConstExt :
    IsScalarTower K (algClosureConst K F) (algClosureExt K F) :=
  isScalarTower_base_constantCompositum K F (algClosureConst K F) (AlgebraicClosure F)

instance instIsAlgClosedAlgClosureConst : IsAlgClosed (algClosureConst K F) :=
  IsAlgClosure.isAlgClosed K

@[simp]
theorem constantCompositum_algClosureExt_eq_top :
    constantCompositum F (algClosureConst K F) (algClosureExt K F) = ⊤ := by
  have : IsScalarTower (algClosureConst K F) (algClosureExt K F) (AlgebraicClosure F) :=
    isScalarTower_constantCompositum F (algClosureConst K F) (AlgebraicClosure F)
  exact (constantCompositum_eq_top_iff F (algClosureConst K F) (AlgebraicClosure F)
    (algClosureExt K F)).mpr rfl

theorem isFunctionField_algClosureExt (hF : IsFunctionField K F) :
    IsFunctionField (algClosureConst K F) (algClosureExt K F) :=
  hF.of_constantCompositum_eq_top (constantCompositum_algClosureExt_eq_top K F)

end FunctionField

namespace TauCeti.Place

open FunctionField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The **geometric singularity degree** `δ(P)` of a place `P` of `F / K`: the singularity degree
of `P` under extending the constants to the algebraic closure `K̄` of `K`. -/
def geomSingularityDegree (P : Place K F) : ℕ :=
  P.singularityDegree (algClosureConst K F) (algClosureExt K F)

theorem geomSingularityDegree_def (P : Place K F) :
    P.geomSingularityDegree = P.singularityDegree (algClosureConst K F) (algClosureExt K F) :=
  rfl

/-- A place `P` of `F / K` is **singular** if `δ(P) > 0`. -/
def IsSingular (P : Place K F) : Prop :=
  0 < P.geomSingularityDegree

theorem isSingular_iff (P : Place K F) : P.IsSingular ↔ 0 < P.geomSingularityDegree :=
  Iff.rfl

/-- A place `P` of `F / K` is **separable** if its residue field `κ(P)` is separable over `K`. -/
def IsSeparable (P : Place K F) : Prop :=
  Algebra.IsSeparable K P.ResidueField

theorem isSeparable_iff (P : Place K F) : P.IsSeparable ↔ Algebra.IsSeparable K P.ResidueField :=
  Iff.rfl

/-- A place `P` of `F / K` is **non-decomposed** if at most one (hence a unique) place of the
geometric extension `algClosureExt K F / algClosureConst K F` lies over `P`. -/
def IsNonDecomposed (P : Place K F) : Prop :=
  {Q : Place (algClosureConst K F) (algClosureExt K F) | Q.restrict K F = P}.Subsingleton

theorem isNonDecomposed_iff (P : Place K F) :
    P.IsNonDecomposed ↔
      {Q : Place (algClosureConst K F) (algClosureExt K F) | Q.restrict K F = P}.Subsingleton :=
  Iff.rfl

theorem isNonDecomposed_iff_existsUnique (hF : IsFunctionField K F) (P : Place K F) :
    P.IsNonDecomposed ↔
      ∃! Q : Place (algClosureConst K F) (algClosureExt K F), Q.restrict K F = P := by
  have _ : Algebra.IsAlgebraic F (algClosureExt K F) :=
    isAlgebraic_of_constantCompositum_eq_top (k := K) (constantCompositum_algClosureExt_eq_top K F)
  have hF' := isFunctionField_algClosureExt K F hF
  constructor
  · intro hsub
    obtain ⟨Q, hQ⟩ := restrict_surjective (k := K) (F := F) hF' P
    exact ⟨Q, hQ, fun Q' hQ' ↦ hsub hQ' hQ⟩
  · rintro ⟨Q, _, huniq⟩ Q₁ hQ₁ Q₂ hQ₂
    exact (huniq Q₁ hQ₁).trans (huniq Q₂ hQ₂).symm

theorem isNonDecomposed_iff_ncard_eq_one (hF : IsFunctionField K F) (P : Place K F) :
    P.IsNonDecomposed ↔
      {Q : Place (algClosureConst K F) (algClosureExt K F) | Q.restrict K F = P}.ncard = 1 := by
  rw [isNonDecomposed_iff_existsUnique hF]
  constructor
  · rintro ⟨Q, hQ, huniq⟩
    have hset : {Q' : Place (algClosureConst K F) (algClosureExt K F) | Q'.restrict K F = P} =
        {Q} := Set.ext fun Q' ↦ ⟨fun h ↦ huniq Q' h, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hQ⟩
    rw [hset, Set.ncard_singleton]
  · intro h1
    obtain ⟨Q, hset⟩ := Set.ncard_eq_one.mp h1
    have hQ : Q.restrict K F = P := by
      have : Q ∈ ({Q} : Set (Place (algClosureConst K F) (algClosureExt K F))) := rfl
      rwa [← hset] at this
    exact ⟨Q, hQ, fun Q' hQ' ↦ by
      change Q' ∈ ({Q} : Set (Place (algClosureConst K F) (algClosureExt K F)))
      rwa [← hset]⟩

/-- Invariance of `P.singularityDegree k' F'` across any algebraically closed extension `k' / K`
with `F' = F · k'`. -/
theorem singularityDegree_eq_geomSingularityDegree {k' F' : Type*} [Field k'] [Field F']
    [Algebra K k'] [Algebra K F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower K k' F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K k'] [IsAlgClosed k'] (hex : IsIntegrallyClosedIn K F)
    [Algebra.IsGeometricallyReduced K F] (h : constantCompositum F k' F' = ⊤) (P : Place K F) :
    P.singularityDegree k' F' = P.geomSingularityDegree := by
  have _ : IsAlgClosure K (algClosureConst K F) := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  have _ : IsAlgClosure K k' := ⟨inferInstance, inferInstance⟩
  let σ : algClosureConst K F ≃ₐ[K] k' := IsAlgClosure.equiv K (algClosureConst K F) k'
  have hprod_F' := productMap_bijective_of_isGeometricallyReduced (F' := F') hex h
  have hprod_bar := productMap_bijective_of_isGeometricallyReduced
    (F' := algClosureExt K F) hex (constantCompositum_algClosureExt_eq_top K F)
  let _ : IsScalarTower K (algClosureConst K F) (algClosureExt K F) :=
    instIsScalarTowerBaseAlgClosureConstExt K F
  let _ : IsScalarTower K F (algClosureExt K F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let pF' := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F')
    (IsScalarTower.toAlgHom K k' F')
  let pBar := Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom K F (algClosureExt K F))
    (IsScalarTower.toAlgHom K (algClosureConst K F) (algClosureExt K F))
  let eF' : F ⊗[K] k' ≃ₐ[K] F' := AlgEquiv.ofBijective pF' hprod_F'
  let eBar : F ⊗[K] algClosureConst K F ≃ₐ[K] algClosureExt K F :=
    AlgEquiv.ofBijective pBar hprod_bar
  let eTen : F ⊗[K] algClosureConst K F ≃ₐ[K] F ⊗[K] k' :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[K] F) σ
  let τ : algClosureExt K F ≃ₐ[K] F' := (eBar.symm.trans eTen).trans eF'
  have hF_comm : ∀ x : F, τ (algebraMap F (algClosureExt K F) x) = algebraMap F F' x := fun x ↦ by
    have hx : algebraMap F (algClosureExt K F) x = eBar (x ⊗ₜ[K] 1) := by
      simp [eBar, pBar, Algebra.TensorProduct.productMap_apply_tmul]
    rw [hx]; simp [τ, eTen, eF', pF', Algebra.TensorProduct.productMap_apply_tmul]
  have hk'_comm : ∀ c : algClosureConst K F,
      τ (algebraMap (algClosureConst K F) (algClosureExt K F) c) =
        algebraMap k' F' (σ c) := fun c ↦ by
    have hc : algebraMap (algClosureConst K F) (algClosureExt K F) c = eBar (1 ⊗ₜ[K] c) := by
      simp [eBar, pBar, Algebra.TensorProduct.productMap_apply_tmul]
    rw [hc]; simp [τ, eTen, eF', pF', Algebra.TensorProduct.productMap_apply_tmul]
  have hcomm0 : ∀ c : K,
      (RingEquiv.refl F) (algebraMap K F c) = algebraMap K F ((RingEquiv.refl K) c) := fun _ ↦ rfl
  have heq := singularityDegree_equivOfRingEquiv (RingEquiv.refl K) σ.toRingEquiv
    (RingEquiv.refl F) τ.toRingEquiv hcomm0 hk'_comm hF_comm P
  have hP : equivOfRingEquiv (RingEquiv.refl K) (RingEquiv.refl F) hcomm0 P = P :=
    integers_injective (by
      ext z; rw [mem_integers_iff, mem_integers_iff, valuation_equivOfRingEquiv]; rfl)
  rw [hP] at heq; rw [geomSingularityDegree_def]; exact heq

end TauCeti.Place

namespace FunctionField

open TauCeti

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **Rosenlicht's genus drop formula for geometric singularity degrees** (equation (2.3)):
`genus K F =
genus (algClosureConst K F) (algClosureExt K F) + ∑ᶠ P : Place K F, P.geomSingularityDegree`. -/
theorem genus_eq_genus_add_finsum_geomSingularityDegree (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) [Algebra.IsGeometricallyReduced K F] :
    genus K F =
      genus (algClosureConst K F) (algClosureExt K F) +
        ∑ᶠ P : Place K F, P.geomSingularityDegree :=
  genus_eq_genus_add_finsum_singularityDegree_of_isAlgebraic hF hex
    (constantCompositum_algClosureExt_eq_top K F)

/-- Only finitely many places of a regular function field `F / K` are singular. -/
theorem finite_setOf_isSingular (hF : IsFunctionField K F) (hex : IsIntegrallyClosedIn K F)
    [Algebra.IsGeometricallyReduced K F] :
    {P : Place K F | P.IsSingular}.Finite := by
  simpa only [Place.IsSingular, Nat.pos_iff_ne_zero, Place.geomSingularityDegree_def] using
    finite_setOf_singularityDegree_ne_zero_of_isAlgebraic hF hex
      (constantCompositum_algClosureExt_eq_top K F)

end FunctionField

namespace TauCeti.Place

open FunctionField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP F p]

/-- The **`K^{1/p}`-singularity degree** `Δ(P)` of a place `P` of `F / K`. -/
def frobSingularityDegree (P : Place K F) : ℕ :=
  P.singularityDegree (invFrobField K p 1) (frobConstantExt K F p 1)

theorem frobSingularityDegree_def (P : Place K F) :
    P.frobSingularityDegree p =
      P.singularityDegree (invFrobField K p 1) (frobConstantExt K F p 1) :=
  rfl

end TauCeti.Place

end Definitions
