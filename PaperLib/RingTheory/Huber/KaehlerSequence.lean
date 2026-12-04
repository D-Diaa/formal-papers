module

public import PaperLib.RingTheory.Huber.Kaehler
public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Adic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete

import TauCeti.RingTheory.Huber.TensorProduct.Quotient.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PDeriv

/-!
# Continuous Kähler Differentials: Fundamental Sequences, Conormal Sequence, and Dual Derivations

Building on `PaperLib.RingTheory.Huber.Kaehler`, this module establishes the first fundamental
sequence `C ⊗[B] Ωᶜ[B⁄A] → Ωᶜ[C⁄A] → Ωᶜ[C⁄B] → 0` for towers of adic homomorphisms `A → B → C`,
the open-quotient conormal sequence `J / J² → C ⊗[B] Ωᶜ[B⁄A] → Ωᶜ[C⁄A] → 0` for open quotients
`B ↠ C` with kernel `J`, and the dual exact sequences of continuous derivations `Derᶜ`.

## Main declarations

* `TauCeti.Huber.ContinuousDerivation`: the submodule `Derᶜ_A(B, M)` of continuous `A`-derivations
  `B → M`.
* `TauCeti.Huber.ContinuousKaehlerDifferential.mapBaseChange`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapTower`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.isOpenQuotientMap_tensorBaseChange`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.isOpenQuotientMap_completedTensorTower`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapTower_comp_mapBaseChange`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapTower_surjective`: first fundamental sequence
  `C ⊗[B] Ωᶜ[B⁄A] → Ωᶜ[C⁄A] → Ωᶜ[C⁄B] → 0`.
* `TauCeti.Huber.ContinuousKaehlerDifferential.kerCotangentModule`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.kerCotangentToTensor`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.kerCotangentToTensorC`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapBaseChange_comp_kerCotangentToTensor`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapBaseChange_comp_kerCotangentToTensorC`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.map_id_surjective_of_isOpenQuotientMap`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapBaseChange_surjective_of_isOpenQuotientMap`:
  open-quotient conormal sequence `J / J² → C ⊗[B] Ωᶜ[B⁄A] → Ωᶜ[C⁄A] → 0`.
* `TauCeti.Huber.ContinuousDerivation.restrictTower`,
  `TauCeti.Huber.ContinuousDerivation.restrictTower_injective`,
  `TauCeti.Huber.ContinuousDerivation.compAlgebraMap`,
  `TauCeti.Huber.ContinuousDerivation.exact_restrictTower_compAlgebraMap`,
  `TauCeti.Huber.ContinuousDerivation.pullbackQuotient`,
  `TauCeti.Huber.ContinuousDerivation.pullbackQuotient_injective`,
  `TauCeti.Huber.ContinuousDerivation.restrictKerCotangent`,
  `TauCeti.Huber.ContinuousDerivation.exact_pullbackQuotient_restrictKerCotangent`,
  `TauCeti.Huber.ContinuousDerivation.restrictKerCotangentC`,
  `TauCeti.Huber.ContinuousDerivation.exact_pullbackQuotient_restrictKerCotangentC`: dual exact
  sequences for `Derᶜ`.
* `TauCeti.Huber.isAdicHom_padicInt_to_padic`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.nontrivial_baseChange_padic_two`: non-discrete
  `2`-adic Tate algebra witness `ℚ_[2]⟨X⟩` over `ℤ_[2]` and `ℚ_[2]`.
-/

public section

open Filter TensorProduct Topology UniformSpace

namespace TauCeti.Huber

open CompletedTensor

/-! ### Continuous derivations `Derᶜ_A(B, M)` -/

section ContinuousDerivation

/-- The `B`-submodule `Derᶜ_A(B, M)` of continuous `A`-derivations from a topological `A`-algebra
`B` into a topological `B`-module `M`. -/
def ContinuousDerivation (A B M : Type*) [CommSemiring A] [CommSemiring B] [Algebra A B]
    [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M]
    [TopologicalSpace B] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousConstSMul B M] :
    Submodule B (Derivation A B M) where
  carrier := {δ : Derivation A B M | Continuous δ}
  zero_mem' := continuous_const
  add_mem' {_ _} h₁ h₂ := h₁.add h₂
  smul_mem' b {_} hδ := hδ.const_smul b

namespace ContinuousDerivation

variable {A B M : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M]
  [TopologicalSpace B] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul B M]

/-- Membership in `ContinuousDerivation A B M` is equivalent to continuity of the underlying
derivation. -/
@[simp, grind =]
theorem mem_iff {δ : Derivation A B M} :
    δ ∈ ContinuousDerivation A B M ↔ Continuous δ :=
  Iff.rfl

/-- Every `δ : ContinuousDerivation A B M` is continuous as a map `B → M`. -/
theorem continuous (δ : ContinuousDerivation A B M) : Continuous (δ.1 : B → M) :=
  δ.2

/-- Two continuous derivations are equal if they agree pointwise on `B`. -/
@[ext]
theorem ext {δ₁ δ₂ : ContinuousDerivation A B M} (h : ∀ b : B, δ₁.1 b = δ₂.1 b) : δ₁ = δ₂ :=
  Subtype.ext (Derivation.ext h)

end ContinuousDerivation

end ContinuousDerivation

/-! ### First fundamental sequence and open-quotient conormal sequence -/

namespace ContinuousKaehlerDifferential

section KerCotangentModule

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]

/-- Canonical `C`-module structure on `(RingHom.ker (algebraMap B C)).Cotangent` when `B → C` is
surjective, transported from `B ⧸ ker(B → C) ≃+* C`. -/
@[expose, instance_reducible]
noncomputable def kerCotangentModule (hsurj : Function.Surjective (algebraMap B C)) :
    Module C (RingHom.ker (algebraMap B C)).Cotangent :=
  Module.compHom (RingHom.ker (algebraMap B C)).Cotangent
    (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom

/-- Scalar tower compatibility for `kerCotangentModule hsurj`. -/
theorem isScalarTower_kerCotangentModule (hsurj : Function.Surjective (algebraMap B C)) :
    let _ := kerCotangentModule hsurj
    IsScalarTower B C (RingHom.ker (algebraMap B C)).Cotangent := by
  let _ := kerCotangentModule hsurj
  refine IsScalarTower.of_algebraMap_smul fun b x ↦ ?_
  change (RingHom.quotientKerEquivOfSurjective hsurj).symm (algebraMap B C b) • x = b • x
  have hmk : (RingHom.quotientKerEquivOfSurjective hsurj).symm (algebraMap B C b) =
      Ideal.Quotient.mk (RingHom.ker (algebraMap B C)) b := by
    apply (RingHom.quotientKerEquivOfSurjective hsurj).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  rw [hmk]
  rfl

end KerCotangentModule

section FundamentalSequences

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [TopologicalSpace A] [IsTopologicalRing A]
  [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
  [UniformSpace C] [IsUniformAddGroup C] [NonarchimedeanRing C] [CompleteSpace C] [T0Space C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap B C)]

/-- Scalar-tower `B`-module structure on `ContinuousKaehlerDifferential A C` via
`algebraMap B C`. -/
@[expose, instance_reducible]
noncomputable def towerModule : Module B (ContinuousKaehlerDifferential A C) :=
  Module.compHom (ContinuousKaehlerDifferential A C) (algebraMap B C)

omit [Algebra A B] [IsScalarTower A B C]
  [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap B C)] in
/-- Scalar-tower compatibility between `B`, `C`, and `ContinuousKaehlerDifferential A C` for
`towerModule A B C`. -/
theorem isScalarTower_towerModule :
    let _ := towerModule A B C
    IsScalarTower B C (ContinuousKaehlerDifferential A C) :=
  let _ := towerModule A B C
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The `C`-linear base-change homomorphism `ᾱ : C ⊗[B] Ωᶜ[B⁄A] →ₗ[C] Ωᶜ[C⁄A]` extending
`mapSemilinear (RingHom.id A) (algebraMap B C)` in a scalar tower `A → B → C`. -/
@[expose]
noncomputable def mapBaseChange :
    C ⊗[B] ContinuousKaehlerDifferential A B →ₗ[C] ContinuousKaehlerDifferential A C :=
  let _ := towerModule A B C
  have _ := isScalarTower_towerModule A B C
  let fB : ContinuousKaehlerDifferential A B →ₗ[B] ContinuousKaehlerDifferential A C :=
    { toFun := mapSemilinear (RingHom.id A) (algebraMap B C)
        (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
        (IsAdicHom.continuous inferInstance)
      map_add' := map_add _
      map_smul' := fun b ω ↦ by
        rw [RingHom.id_apply, map_smulₛₗ]
        rfl }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun ω ↦ c • fB ω
          map_add' := fun ω₁ ω₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun b ω ↦ by
            rw [RingHom.id_apply, fB.map_smul, smul_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun ω ↦ add_smul c₁ c₂ (fB ω)
      map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun ω ↦ by
        simp [mul_smul] }

/-- Action of `mapBaseChange A B C` on a pure tensor `c ⊗ₜ[B] ω`. -/
@[simp]
theorem mapBaseChange_tmul (c : C) (ω : ContinuousKaehlerDifferential A B) :
    mapBaseChange A B C (c ⊗ₜ[B] ω) =
      c • mapSemilinear (RingHom.id A) (algebraMap B C)
        (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
        (IsAdicHom.continuous inferInstance) ω :=
  rfl

/-- `mapBaseChange A B C` sends `1 ⊗ₜ[B] d(b)` to `d(algebraMap B C b)`. -/
theorem mapBaseChange_one_tmul_D (b : B) :
    mapBaseChange A B C (1 ⊗ₜ[B] D A B b) = D A C (algebraMap B C b) := by
  rw [mapBaseChange_tmul, one_smul, mapSemilinear_D]

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsAdicHom (algebraMap A B)] in
/-- The `C`-linear relative reduction homomorphism `β : Ωᶜ[C⁄A] →ₗ[C] Ωᶜ[C⁄B]` in a scalar tower
`A → B → C`. -/
@[expose]
noncomputable def mapTower :
    ContinuousKaehlerDifferential A C →ₗ[C] ContinuousKaehlerDifferential B C :=
  mapSemilinear (algebraMap A B) (RingHom.id C)
    (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsAdicHom (algebraMap A B)] in
/-- Definitional unfolding of `mapTower A B C` as a functorial map on continuous differentials. -/
theorem mapTower_def :
    mapTower A B C =
      mapSemilinear (algebraMap A B) (RingHom.id C)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id :=
  rfl

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsAdicHom (algebraMap A B)] in
/-- `mapTower A B C` sends the universal `A`-differential of `c` to its universal
`B`-differential. -/
@[simp]
theorem mapTower_D (c : C) :
    mapTower A B C (D A C c) = D B C c := by
  simp [mapTower]

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B]
  [IsUniformAddGroup C] [CompleteSpace C] [T0Space C] in
/-- Compatible triples of pairs of definition `(A₀, I_A)`, `(B₀, I_B)`, `(C₀, I_C)` for a tower of
adic homomorphisms `A → B → C` show that the algebraic base-change quotient `C ⊗[A] C →+* C ⊗[B] C`
is an open quotient map for the two tensor topologies. -/
theorem isOpenQuotientMap_tensorBaseChange :
    let _ := tensorTopology A C C
    let _ := tensorTopology B C C
    IsOpenQuotientMap
      (Algebra.TensorProduct.mapRingHom (algebraMap A B) (RingHom.id C) (RingHom.id C)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])) := by
  let _ := tensorTopology A C C
  let _ := tensorTopology B C C
  have _ := isTopologicalRing_tensorTopology A C C
  have _ := isTopologicalRing_tensorTopology B C C
  have _ : IsHuberRing (C ⊗[B] C) := isHuberRing_tensorTopology B C C
  obtain ⟨PA, PB, hAB, hIAB⟩ := (inferInstance : IsAdicHom (algebraMap A B)).exists_pairOfDefinition
  obtain ⟨PC, hBC, hIBC⟩ :=
    (inferInstance : IsAdicHom (algebraMap B C)).exists_pairOfDefinition_map_eq PB
  have hAC : ∀ a ∈ PA.ringOfDefinition, algebraMap A C a ∈ PC.ringOfDefinition := fun a ha ↦ by
    rw [IsScalarTower.algebraMap_apply A B C]
    exact hBC _ (hAB a ha)
  have hIAC : PA.idealOfDefinition.map ((algebraMap A C).restrict _ _ hAC) =
      PC.idealOfDefinition := by
    rw [← hIBC, ← hIAB, Ideal.map_map]
    congr 1
    exact RingHom.ext fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply A B C a.1)
  let DA : TensorDatum A C C := ⟨PA, PC, PC, hAC, hAC, hIAC, hIAC⟩
  let DB : TensorDatum B C C := ⟨PB, PC, PC, hBC, hBC, hIBC, hIBC⟩
  set q : C ⊗[A] C →+* C ⊗[B] C :=
    Algebra.TensorProduct.mapRingHom (algebraMap A B) (RingHom.id C) (RingHom.id C)
      (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
      (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
  have hq_tmul (c₁ c₂ : C) : q (c₁ ⊗ₜ[A] c₂) = c₁ ⊗ₜ[B] c₂ := by
    simp [q]
  have hq_surj : Function.Surjective q := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul c₁ c₂ => exact ⟨c₁ ⊗ₜ[A] c₂, hq_tmul c₁ c₂⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add q x' y'⟩
  have hq_cont : Continuous q := by
    refine (RingHom.continuous_tensorTopology_iff q).mpr ⟨?_, ?_⟩
    · have hl : q.comp Algebra.TensorProduct.includeLeftRingHom =
          Algebra.TensorProduct.includeLeftRingHom := by ext c; simp [q]
      rw [hl]
      exact (isAdicHom_includeLeft_tensorTopology B C C).continuous
    · have hr : q.comp (Algebra.TensorProduct.includeRight : C →ₐ[A] C ⊗[A] C).toRingHom =
          (Algebra.TensorProduct.includeRight : C →ₐ[B] C ⊗[B] C).toRingHom := by
        ext c; simp [q]
      rw [hr]
      exact (isAdicHom_includeRight_tensorTopology B C C).continuous
  refine ⟨hq_surj, hq_cont, ?_⟩
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero]
  intro s hs
  obtain ⟨n, -, hn⟩ := (hasBasis_tensorTopology A C C DA).mem_iff.mp hs
  refine Filter.mem_of_superset
    ((hasBasis_tensorTopology B C C DB).mem_of_mem (i := n) trivial) ?_
  have hF : DB.ringOfDefinition = DA.ringOfDefinition.map q := by
    simp only [TensorDatum.ringOfDefinition_eq_sup, DA, DB, Subring.map_sup, Subring.map_map]
    congr 2 <;> (ext c; simp [q])
  let g : DA.ringOfDefinition →+* DB.ringOfDefinition :=
    q.restrict _ _ fun x hx ↦ hF ▸ Subring.mem_map.mpr ⟨x, hx, rfl⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subring.mem_map.mp (hF ▸ hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  have hJ : DB.idealOfDefinition ^ n = (DA.idealOfDefinition ^ n).map g := by
    rw [Ideal.map_pow, TensorDatum.idealOfDefinition_def, TensorDatum.idealOfDefinition_def]
    have hcomp : DB.toRingOfDefinition.comp ((algebraMap A B).restrict _ _ hAB) =
        g.comp DA.toRingOfDefinition :=
      RingHom.ext fun a ↦ Subtype.ext <| by
        rw [RingHom.comp_apply, RingHom.comp_apply, DB.coe_toRingOfDefinition,
          RingHom.coe_restrict_apply, RingHom.coe_restrict_apply, DA.coe_toRingOfDefinition]
        simp [q, Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply A B C]
    have hbase : DB.base.idealOfDefinition.map DB.toRingOfDefinition =
        (DA.base.idealOfDefinition.map DA.toRingOfDefinition).map g := by
      change PB.idealOfDefinition.map DB.toRingOfDefinition =
        (PA.idealOfDefinition.map DA.toRingOfDefinition).map g
      rw [← hIAB, Ideal.map_map, Ideal.map_map, hcomp]
    rw [hbase]
  intro y hy
  obtain ⟨w, hw, rfl⟩ := DB.mem_idealImage.mp hy
  rw [hJ, Ideal.mem_map_iff_of_surjective g hg_surj] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact hn (DA.mem_idealImage.mpr ⟨u, hu, rfl⟩)

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B]
  [IsUniformAddGroup C] [CompleteSpace C] [T0Space C] in
/-- The completed base-change map `C ⊗̂_A C →+* C ⊗̂_B C` is an open quotient map. -/
theorem isOpenQuotientMap_completedTensorTower :
    IsOpenQuotientMap
      (CompletedTensor.map (algebraMap A B) (RingHom.id C) (RingHom.id C)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        continuous_id continuous_id) :=
  CompletedTensor.isOpenQuotientMap_of_comp_toCompletion _
    (CompletedTensor.continuous_map ..) _
    (isOpenQuotientMap_tensorBaseChange A B C)
    (CompletedTensor.map_comp_toCompletion ..)

/-- **First fundamental sequence (composition vanishes)**: in `C ⊗[B] Ωᶜ[B⁄A] → Ωᶜ[C⁄A] → Ωᶜ[C⁄B]`,
the composite `β ∘ ᾱ` is zero. -/
@[simp]
theorem mapTower_comp_mapBaseChange :
    (mapTower A B C).comp (mapBaseChange A B C) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul c ω =>
    obtain ⟨z, rfl⟩ := fromIdeal_surjective A B ω
    rw [LinearMap.comp_apply, mapBaseChange_tmul, LinearMap.map_smul, mapTower_def,
      mapSemilinear_fromIdeal, mapSemilinear_fromIdeal, LinearMap.zero_apply]
    set H : CompletedTensor A B B →+* CompletedTensor B C C :=
      (CompletedTensor.map (algebraMap A B) (RingHom.id C) (RingHom.id C)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        continuous_id continuous_id).comp
        (CompletedTensor.map (RingHom.id A) (algebraMap B C) (algebraMap B C)
          (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
          (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
          (IsAdicHom.continuous inferInstance) (IsAdicHom.continuous inferInstance))
    have hBC_cont : Continuous (algebraMap B (CompletedTensor B C C)) :=
      (inferInstance : IsAdicHom (algebraMap B (CompletedTensor B C C))).continuous
    have hH_eq : H = (algebraMap B (CompletedTensor B C C)).comp (mulRingHom A B) := by
      refine CompletedTensor.hom_ext
        ((CompletedTensor.continuous_map ..).comp (CompletedTensor.continuous_map ..))
        (hBC_cont.comp (continuous_mulRingHom A B)) ?_ ?_
      · ext b; simp [H]
      · ext b; simp [H]
    have hHz : H z.1 = 0 := by
      rw [hH_eq, RingHom.comp_apply, mem_ideal_iff.mp z.2, map_zero]
    refine (congrArg (c • ·) ?_).trans (smul_zero c)
    rw [fromIdeal_eq_zero_iff]
    change H z.1 ∈ ideal B C ^ 2
    rw [hHz]
    exact zero_mem _
  | add x y hx hy => simp [map_add, hx, hy]

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- **First fundamental sequence (surjectivity)**: `β = mapTower A B C : Ωᶜ[C⁄A] →ₗ[C] Ωᶜ[C⁄B]` is
surjective. -/
theorem mapTower_surjective : Function.Surjective (mapTower A B C) := by
  intro ω
  obtain ⟨y, rfl⟩ := fromIdeal_surjective B C ω
  obtain ⟨z, hz⟩ := (isOpenQuotientMap_completedTensorTower A B C).surjective y.1
  have hz_mem : z ∈ ideal A C := by
    rw [mem_ideal_iff]
    have hm := mulRingHom_map_apply (A := A) (B := C) (A' := B) (B' := C)
      (algebraMap A B) (RingHom.id C)
      (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id z
    rw [hz, mem_ideal_iff.mp y.2, RingHom.id_apply] at hm
    exact hm.symm
  refine ⟨fromIdeal A C ⟨z, hz_mem⟩, ?_⟩
  rw [mapTower_def, mapSemilinear_fromIdeal]
  congr 1
  exact Subtype.ext hz

/-! #### Open-quotient conormal sequence -/

omit [Algebra A C] [IsScalarTower A B C]
  [UniformSpace C] [IsUniformAddGroup C] [NonarchimedeanRing C] [CompleteSpace C] [T0Space C]
  [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap B C)] in
/-- The `B`-linear conormal homomorphism `δ : J / J² →ₗ[B] C ⊗[B] Ωᶜ[B⁄A]` for `J = ker(B → C)`
sending the class of `j ∈ J` to `1 ⊗ₜ D A B j`. -/
@[expose]
noncomputable def kerCotangentToTensor :
    (RingHom.ker (algebraMap B C)).Cotangent →ₗ[B]
      C ⊗[B] ContinuousKaehlerDifferential A B :=
  let J := RingHom.ker (algebraMap B C)
  let δ₀ : J →ₗ[B] C ⊗[B] ContinuousKaehlerDifferential A B :=
    { toFun := fun j ↦ (1 : C) ⊗ₜ[B] D A B j.1
      map_add' := fun j₁ j₂ ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun b j ↦ by
        simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply, Derivation.leibniz,
          TensorProduct.tmul_add]
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          Algebra.smul_def, mul_one, RingHom.mem_ker.mp j.2, TensorProduct.zero_tmul, add_zero,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_one] }
  Ideal.Cotangent.lift δ₀ fun j₁ j₂ ↦ by
    change (1 : C) ⊗ₜ[B] D A B (j₁.1 * j₂.1) = 0
    rw [Derivation.leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Algebra.smul_def, mul_one,
      RingHom.mem_ker.mp j₁.2, RingHom.mem_ker.mp j₂.2, TensorProduct.zero_tmul,
      TensorProduct.zero_tmul, add_zero]

omit [Algebra A C] [IsScalarTower A B C]
  [UniformSpace C] [IsUniformAddGroup C] [NonarchimedeanRing C] [CompleteSpace C] [T0Space C]
  [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap B C)] in
/-- Evaluation of `kerCotangentToTensor A B C` on the cotangent class of `j ∈ ker(B → C)`. -/
@[simp]
theorem kerCotangentToTensor_toCotangent (j : RingHom.ker (algebraMap B C)) :
    kerCotangentToTensor A B C ((RingHom.ker (algebraMap B C)).toCotangent j) =
      (1 : C) ⊗ₜ[B] D A B j.1 :=
  rfl

/-- **Open-quotient conormal sequence (composition vanishes)**: `ᾱ ∘ δ = 0`. -/
@[simp]
theorem mapBaseChange_comp_kerCotangentToTensor :
    let _ := towerModule A B C
    have _ := isScalarTower_towerModule A B C
    ((mapBaseChange A B C).restrictScalars B).comp (kerCotangentToTensor A B C) = 0 := by
  let _ := towerModule A B C
  have _ := isScalarTower_towerModule A B C
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨j, rfl⟩ := (RingHom.ker (algebraMap B C)).toCotangent_surjective x
  simp [RingHom.mem_ker.mp j.2]

omit [Algebra A C] [IsScalarTower A B C]
  [UniformSpace C] [IsUniformAddGroup C] [NonarchimedeanRing C] [CompleteSpace C] [T0Space C]
  [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap B C)] in
/-- The `C`-linear conormal homomorphism `δ : J / J² →ₗ[C] C ⊗[B] Ωᶜ[B⁄A]` for a surjective
homomorphism `B ↠ C` with kernel `J = ker(B → C)`. -/
@[expose]
noncomputable def kerCotangentToTensorC (hsurj : Function.Surjective (algebraMap B C)) :
    let _ := kerCotangentModule hsurj
    (RingHom.ker (algebraMap B C)).Cotangent →ₗ[C]
      C ⊗[B] ContinuousKaehlerDifferential A B :=
  let _ := kerCotangentModule hsurj
  have _ := isScalarTower_kerCotangentModule hsurj
  (kerCotangentToTensor A B C).extendScalarsOfSurjective hsurj

omit [Algebra A C] [IsScalarTower A B C]
  [UniformSpace C] [IsUniformAddGroup C] [NonarchimedeanRing C] [CompleteSpace C] [T0Space C]
  [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap B C)] in
/-- Evaluation of `kerCotangentToTensorC A B C hsurj` on the cotangent class of
`j ∈ ker(B → C)`. -/
@[simp]
theorem kerCotangentToTensorC_toCotangent (hsurj : Function.Surjective (algebraMap B C))
    (j : RingHom.ker (algebraMap B C)) :
    kerCotangentToTensorC A B C hsurj ((RingHom.ker (algebraMap B C)).toCotangent j) =
      (1 : C) ⊗ₜ[B] D A B j.1 :=
  rfl

/-- `C`-linear vanishing `ᾱ ∘ δ = 0` in `J / J² →ₗ[C] C ⊗[B] Ωᶜ[B⁄A] →ₗ[C] Ωᶜ[C⁄A]`. -/
@[simp]
theorem mapBaseChange_comp_kerCotangentToTensorC (hsurj : Function.Surjective (algebraMap B C)) :
    let _ := kerCotangentModule hsurj
    (mapBaseChange A B C).comp (kerCotangentToTensorC A B C hsurj) = 0 := by
  let _ := kerCotangentModule hsurj
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨j, rfl⟩ := (RingHom.ker (algebraMap B C)).toCotangent_surjective x
  simp [RingHom.mem_ker.mp j.2]

/-- **Surjectivity of `Ωᶜ[B⁄A] → Ωᶜ[C⁄A]` along an open quotient map `B ↠ C`**: when `B → C` is an
open quotient map over `A`, `mapSemilinear (RingHom.id A) (algebraMap B C)` is already
surjective. -/
theorem map_id_surjective_of_isOpenQuotientMap (hopen : IsOpenQuotientMap (algebraMap B C)) :
    Function.Surjective
      (mapSemilinear (RingHom.id A) (algebraMap B C)
        (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
        (IsAdicHom.continuous inferInstance)) := by
  intro ω
  obtain ⟨y, rfl⟩ := fromIdeal_surjective A C ω
  have hpi : IsOpenQuotientMap
      (CompletedTensor.map (RingHom.id A) (algebraMap B C) (algebraMap B C)
        (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
        (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
        hopen.continuous hopen.continuous) :=
    CompletedTensor.isOpenQuotientMap_map
      (by rw [← IsScalarTower.algebraMap_eq]) (by rw [← IsScalarTower.algebraMap_eq]) hopen hopen
  obtain ⟨z, hz⟩ := hpi.surjective y.1
  let b₀ : B := mulRingHom A B z
  have hb₀ : algebraMap B C b₀ = 0 := by
    have hm := mulRingHom_map_apply (A := A) (B := B) (A' := A) (B' := C)
      (RingHom.id A) (algebraMap B C)
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq]) hopen.continuous z
    rw [hz, mem_ideal_iff.mp y.2] at hm
    exact hm.symm
  let z' : ideal A B := ⟨z - inl A B B b₀, by simp [b₀]⟩
  refine ⟨fromIdeal A B z', ?_⟩
  rw [mapSemilinear_fromIdeal]
  congr 1
  ext
  change CompletedTensor.map (RingHom.id A) (algebraMap B C) (algebraMap B C) _ _
    (IsAdicHom.continuous inferInstance) (IsAdicHom.continuous inferInstance)
    (z - inl A B B b₀) = y.1
  have hmap_eq : CompletedTensor.map (RingHom.id A) (algebraMap B C) (algebraMap B C)
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
      (IsAdicHom.continuous inferInstance) (IsAdicHom.continuous inferInstance) =
    CompletedTensor.map (RingHom.id A) (algebraMap B C) (algebraMap B C)
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])
      hopen.continuous hopen.continuous := rfl
  rw [hmap_eq, map_sub, CompletedTensor.map_inl, hb₀, map_zero, sub_zero, hz]

/-- **Open-quotient conormal sequence (surjectivity)**: when `B → C` is an open quotient map over
`A`, `ᾱ : C ⊗[B] Ωᶜ[B⁄A] →ₗ[C] Ωᶜ[C⁄A]` is surjective. -/
theorem mapBaseChange_surjective_of_isOpenQuotientMap
    (hopen : IsOpenQuotientMap (algebraMap B C)) :
    Function.Surjective (mapBaseChange A B C) := by
  intro ω
  obtain ⟨ξ, rfl⟩ := map_id_surjective_of_isOpenQuotientMap A B C hopen ω
  exact ⟨1 ⊗ₜ[B] ξ, by simp⟩

end FundamentalSequences

end ContinuousKaehlerDifferential

/-! ### Dual exact sequences for continuous derivations `Derᶜ` -/

namespace ContinuousDerivation

section RestrictTower

variable (A B C M : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [AddCommGroup M] [Module A M] [Module B M] [Module C M]
  [IsScalarTower A B M] [IsScalarTower A C M] [IsScalarTower B C M]
  [TopologicalSpace C] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul C M]

/-- Restricting scalars from `B` to `A` embeds `Derᶜ_B(C, M)` `C`-linearly into `Derᶜ_A(C, M)`. -/
@[expose]
def restrictTower :
    ContinuousDerivation B C M →ₗ[C] ContinuousDerivation A C M where
  toFun δ := ⟨δ.1.restrictScalars A,
    ContinuousDerivation.mem_iff.mpr (ContinuousDerivation.continuous δ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `restrictTower A B C M δ` agrees pointwise with `δ`. -/
@[simp]
theorem coe_restrictTower_apply (δ : ContinuousDerivation B C M) (c : C) :
    (restrictTower A B C M δ).1 c = δ.1 c :=
  rfl

/-- `Derᶜ_B(C, M) →ₗ[C] Derᶜ_A(C, M)` is injective. -/
theorem restrictTower_injective :
    Function.Injective (restrictTower A B C M) := by
  intro δ₁ δ₂ h
  ext c
  exact congrArg (fun d : ContinuousDerivation A C M ↦ d.1 c) h

end RestrictTower

section TowerExactness

variable (A B C M : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [AddCommGroup M] [Module A M] [Module B M] [Module C M]
  [IsScalarTower A B M] [IsScalarTower A C M] [IsScalarTower B C M]
  [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul B M] [ContinuousConstSMul C M]

/-- Precomposition with a continuous algebra map `B → C` induces a `B`-linear restriction map
`Derᶜ_A(C, M) →ₗ[B] Derᶜ_A(B, M)`. -/
@[expose]
def compAlgebraMap (hBC : Continuous (algebraMap B C)) :
    (ContinuousDerivation A C M).restrictScalars B →ₗ[B] ContinuousDerivation A B M where
  toFun δ := ⟨δ.1.compAlgebraMap B,
    ContinuousDerivation.mem_iff.mpr ((ContinuousDerivation.mem_iff.mp δ.2).comp hBC)⟩
  map_add' _ _ := rfl
  map_smul' b δ := by
    ext x
    change (b • δ.1) (algebraMap B C x) = b • δ.1 (algebraMap B C x)
    rw [← IsScalarTower.algebraMap_smul C b δ.1, smul_apply,
      IsScalarTower.algebraMap_smul]

/-- Evaluation of `compAlgebraMap A B C M hBC δ` at `b : B` applies `δ` to `algebraMap B C b`. -/
@[simp]
theorem coe_compAlgebraMap_apply (hBC : Continuous (algebraMap B C))
    (δ : ContinuousDerivation A C M) (b : B) :
    (compAlgebraMap A B C M hBC δ).1 b = δ.1 (algebraMap B C b) :=
  rfl

/-- **Dual first fundamental exact sequence for continuous derivations**:
`0 → Derᶜ_B(C, M) → Derᶜ_A(C, M) → Derᶜ_A(B, M)` is exact at `Derᶜ_A(C, M)`. -/
theorem exact_restrictTower_compAlgebraMap (hBC : Continuous (algebraMap B C)) :
    Function.Exact ((restrictTower A B C M).restrictScalars B)
      (compAlgebraMap A B C M hBC) := fun δ ↦ by
  constructor
  · intro h0
    have hkill : ∀ b : B, δ.1 (algebraMap B C b) = 0 := fun b ↦
      congrArg (fun d : ContinuousDerivation A B M ↦ d.1 b) h0
    let δB : Derivation B C M :=
      { toFun := δ.1
        map_add' := δ.1.map_add
        map_smul' := fun b c ↦ by
          rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul C b c, smul_eq_mul,
            δ.1.leibniz, hkill b, smul_zero, add_zero, IsScalarTower.algebraMap_smul]
        map_one_eq_zero' := δ.1.map_one_eq_zero
        leibniz' := δ.1.leibniz }
    exact ⟨⟨δB, δ.2⟩, ext fun _ ↦ rfl⟩
  · rintro ⟨δ₀, rfl⟩
    ext b
    exact δ₀.1.map_algebraMap b

/-! #### Dual open-quotient exact sequence -/

/-- Pullback of continuous `A`-derivations `C → M` along a continuous quotient map `π : B → C`. -/
@[expose]
def pullbackQuotient (hBC : Continuous (algebraMap B C)) :
    (ContinuousDerivation A C M).restrictScalars B →ₗ[B] ContinuousDerivation A B M :=
  compAlgebraMap A B C M hBC

/-- When `π : B → C` is surjective, `pullbackQuotient : Derᶜ_A(C, M) → Derᶜ_A(B, M)` is
injective. -/
theorem pullbackQuotient_injective (hBC : Continuous (algebraMap B C))
    (hsurj : Function.Surjective (algebraMap B C)) :
    Function.Injective (pullbackQuotient A B C M hBC) := by
  intro δ₁ δ₂ h
  ext c
  obtain ⟨b, rfl⟩ := hsurj c
  exact congrArg (fun d : ContinuousDerivation A B M ↦ d.1 b) h

omit [Algebra A C] [IsScalarTower A B C] [TopologicalSpace C] [IsScalarTower A C M]
  [ContinuousConstSMul C M] in
/-- Restricting a continuous `A`-derivation `δ : B → M` to `J = ker(B → C)` vanishes on `J²` and
defines a `B`-linear map `Derᶜ_A(B, M) →ₗ[B] (J.Cotangent →ₗ[B] M)`. -/
@[expose]
noncomputable def restrictKerCotangent :
    ContinuousDerivation A B M →ₗ[B]
      ((RingHom.ker (algebraMap B C)).Cotangent →ₗ[B] M) where
  toFun δ :=
    Ideal.Cotangent.lift
      ({ toFun := fun j ↦ δ.1 j.1
         map_add' := fun j₁ j₂ ↦ δ.1.map_add j₁.1 j₂.1
         map_smul' := fun b j ↦ by
           simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply, δ.1.leibniz]
           have hj : algebraMap B C j.1 = 0 := RingHom.mem_ker.mp j.2
           have hsmul0 : j.1 • δ.1 b = 0 := by
             rw [← IsScalarTower.algebraMap_smul C j.1 (δ.1 b), hj, zero_smul]
           rw [hsmul0, add_zero] })
      (fun j₁ j₂ ↦ by
        change δ.1 (j₁.1 * j₂.1) = 0
        rw [δ.1.leibniz, ← IsScalarTower.algebraMap_smul C j₁.1 (δ.1 j₂.1),
          ← IsScalarTower.algebraMap_smul C j₂.1 (δ.1 j₁.1),
          RingHom.mem_ker.mp j₁.2, RingHom.mem_ker.mp j₂.2, zero_smul, zero_smul, add_zero])
  map_add' _ _ := LinearMap.ext fun x ↦ by
    obtain ⟨j, rfl⟩ := (RingHom.ker (algebraMap B C)).toCotangent_surjective x
    rfl
  map_smul' _ _ := LinearMap.ext fun x ↦ by
    obtain ⟨j, rfl⟩ := (RingHom.ker (algebraMap B C)).toCotangent_surjective x
    rfl

omit [Algebra A C] [IsScalarTower A B C] [TopologicalSpace C] [IsScalarTower A C M]
  [ContinuousConstSMul C M] in
/-- Evaluation of `restrictKerCotangent A B C M δ` on the cotangent class of
`j ∈ ker(B → C)`. -/
@[simp]
theorem restrictKerCotangent_apply_toCotangent (δ : ContinuousDerivation A B M)
    (j : RingHom.ker (algebraMap B C)) :
    restrictKerCotangent A B C M δ ((RingHom.ker (algebraMap B C)).toCotangent j) = δ.1 j.1 :=
  rfl

/-- **Dual open-quotient exact sequence (`B`-linear form)**: when `π : B ↠ C` is a topological
quotient map (`IsQuotientMap`, in particular any `IsOpenQuotientMap`), the sequence
`0 → Derᶜ_A(C, M) → Derᶜ_A(B, M) → Hom_B(J / J², M)` is exact. -/
theorem exact_pullbackQuotient_restrictKerCotangent
    (hq : Topology.IsQuotientMap (algebraMap B C)) :
    Function.Exact (pullbackQuotient A B C M hq.continuous)
      (restrictKerCotangent A B C M) := fun δ ↦ by
  constructor
  · intro h0
    have hker : (RingHom.ker (algebraMap B C)).toAddSubgroup ≤ δ.1.toAddMonoidHom.ker := by
      intro b hb
      have h := LinearMap.congr_fun h0 ((RingHom.ker (algebraMap B C)).toCotangent ⟨b, hb⟩)
      simpa using h
    let eQ := RingHom.quotientKerEquivOfSurjective hq.surjective
    let fAdd : C →+ M :=
      (QuotientAddGroup.lift (RingHom.ker (algebraMap B C)).toAddSubgroup δ.1.toAddMonoidHom
        hker).comp eQ.symm.toRingHom.toAddMonoidHom
    have hf_comp : ∀ b : B, fAdd (algebraMap B C b) = δ.1 b := fun b ↦ by
      have heQ : eQ.symm (algebraMap B C b) =
          Ideal.Quotient.mk (RingHom.ker (algebraMap B C)) b := by
        apply eQ.injective
        rw [RingEquiv.apply_symm_apply]
        rfl
      change QuotientAddGroup.lift _ δ.1.toAddMonoidHom hker (eQ.symm (algebraMap B C b)) = δ.1 b
      rw [heQ]
      rfl
    have hf_cont : Continuous fAdd := by
      rw [hq.continuous_iff]
      exact δ.2.congr fun b ↦ (hf_comp b).symm
    let fLin : C →ₗ[A] M :=
      { toFun := fAdd
        map_add' := fAdd.map_add
        map_smul' := fun a c ↦ by
          obtain ⟨b, rfl⟩ := hq.surjective c
          rw [RingHom.id_apply]
          have ha : a • algebraMap B C b = algebraMap B C (a • b) := by
            rw [← IsScalarTower.algebraMap_smul B a (algebraMap B C b), Algebra.smul_def,
              ← map_mul, ← Algebra.smul_def]
          rw [ha, hf_comp, δ.1.map_smul, hf_comp] }
    let δC : Derivation A C M :=
      Derivation.mk' fLin fun c₁ c₂ ↦ by
        obtain ⟨b₁, rfl⟩ := hq.surjective c₁
        obtain ⟨b₂, rfl⟩ := hq.surjective c₂
        change fAdd (algebraMap B C b₁ * algebraMap B C b₂) =
          algebraMap B C b₁ • fAdd (algebraMap B C b₂) +
            algebraMap B C b₂ • fAdd (algebraMap B C b₁)
        rw [← map_mul, hf_comp, δ.1.leibniz, hf_comp, hf_comp,
          IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
    exact ⟨⟨δC, hf_cont⟩, ext hf_comp⟩
  · rintro ⟨δ₀, rfl⟩
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨j, rfl⟩ := (RingHom.ker (algebraMap B C)).toCotangent_surjective x
    change δ₀.1 (algebraMap B C j.1) = 0
    rw [RingHom.mem_ker.mp j.2, map_zero]

omit [Algebra A C] [IsScalarTower A B C] [TopologicalSpace C] [IsScalarTower A C M]
  [ContinuousConstSMul C M] in
/-- `C`-linear refinement of `restrictKerCotangent` into `Hom_C(J / J², M)` when `B → C` is
surjective. -/
@[expose]
noncomputable def restrictKerCotangentC (hsurj : Function.Surjective (algebraMap B C)) :
    let _ := ContinuousKaehlerDifferential.kerCotangentModule hsurj
    ContinuousDerivation A B M →ₗ[B]
      ((RingHom.ker (algebraMap B C)).Cotangent →ₗ[C] M) :=
  let _ := ContinuousKaehlerDifferential.kerCotangentModule hsurj
  have _ := ContinuousKaehlerDifferential.isScalarTower_kerCotangentModule hsurj
  { toFun := fun δ ↦
      (restrictKerCotangent A B C M δ).extendScalarsOfSurjective hsurj
    map_add' := fun δ₁ δ₂ ↦ LinearMap.ext fun x ↦ by
      change restrictKerCotangent A B C M (δ₁ + δ₂) x =
        restrictKerCotangent A B C M δ₁ x + restrictKerCotangent A B C M δ₂ x
      rw [map_add, LinearMap.add_apply]
    map_smul' := fun b δ ↦ LinearMap.ext fun x ↦ by
      rw [RingHom.id_apply]
      change restrictKerCotangent A B C M (b • δ) x = b • restrictKerCotangent A B C M δ x
      rw [LinearMap.map_smul, LinearMap.smul_apply] }

/-- **Dual open-quotient exact sequence (`C`-linear target `Hom_C(J / J², M)`)**: when `π : B ↠ C`
is a topological quotient map, `0 → Derᶜ_A(C, M) → Derᶜ_A(B, M) → Hom_C(J / J², M)` is exact. -/
theorem exact_pullbackQuotient_restrictKerCotangentC
    (hq : Topology.IsQuotientMap (algebraMap B C)) :
    let _ := ContinuousKaehlerDifferential.kerCotangentModule hq.surjective
    Function.Exact (pullbackQuotient A B C M hq.continuous)
      (restrictKerCotangentC A B C M hq.surjective) := by
  let _ := ContinuousKaehlerDifferential.kerCotangentModule hq.surjective
  intro _ δ
  rw [← exact_pullbackQuotient_restrictKerCotangent A B C M hq δ]
  constructor <;> intro h <;> refine LinearMap.ext fun x ↦ ?_
  · exact LinearMap.congr_fun h x
  · exact LinearMap.congr_fun h x

end TowerExactness

end ContinuousDerivation

/-! ### Non-discrete `2`-adic witness -/

section PadicAdic

/-- For any prime `p`, the canonical inclusion `ℤ_[p] →+* ℚ_[p]` is adic, carrying the pair of
definition `(ℤ_[p], (p))` onto `(ℤ_[p], (p)) ⊆ ℚ_[p]`. -/
theorem isAdicHom_padicInt_to_padic (p : ℕ) [Fact p.Prime] :
    IsAdicHom (algebraMap ℤ_[p] ℚ_[p]) := by
  let P₀ := PairOfDefinition.adic (IsLocalRing.maximalIdeal ℤ_[p]) PadicInt.isAdic_maximalIdeal
    (by rw [_root_.PadicInt.maximalIdeal_eq_span_p]; exact Submodule.fg_span_singleton _)
  let Q₀ := Padic.pairOfDefinition (p := p)
  have hmem : ∀ a ∈ P₀.ringOfDefinition, algebraMap ℤ_[p] ℚ_[p] a ∈ Q₀.ringOfDefinition := by
    intro a _
    rw [Padic.pairOfDefinition_ringOfDefinition]
    exact a.2
  refine ⟨P₀, Q₀, hmem, ?_⟩
  ext x
  have htop : P₀.ringOfDefinition = ⊤ := PairOfDefinition.adic_ringOfDefinition _ _ _
  have hsurj : Function.Surjective ((algebraMap ℤ_[p] ℚ_[p]).restrict _ _ hmem) := fun y ↦ by
    have hy : (y : ℚ_[p]) ∈ _root_.PadicInt.subring p := by
      rw [← Padic.pairOfDefinition_ringOfDefinition (p := p)]
      exact y.2
    exact ⟨⟨⟨y.1, hy⟩, htop ▸ Subring.mem_top _⟩, Subtype.ext rfl⟩
  rw [Ideal.mem_map_iff_of_surjective _ hsurj]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_mem : (z : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (PairOfDefinition.mem_adic_idealOfDefinition _ _ _).mp hz
    have hz_lt : ‖((z : ℤ_[p]) : ℚ_[p])‖ < 1 := _root_.PadicInt.mem_nonunits.mp hz_mem
    exact Padic.mem_pairOfDefinition_idealOfDefinition.mpr hz_lt
  · intro hx
    have hx_lt : ‖(x : ℚ_[p])‖ < 1 := Padic.mem_pairOfDefinition_idealOfDefinition.mp hx
    have hx_sub : (x : ℚ_[p]) ∈ _root_.PadicInt.subring p := by
      rw [← Padic.pairOfDefinition_ringOfDefinition (p := p)]
      exact x.2
    let z : ℤ_[p] := ⟨x.1, hx_sub⟩
    let zP : P₀.ringOfDefinition := ⟨z, htop ▸ Subring.mem_top z⟩
    have hz : zP ∈ P₀.idealOfDefinition :=
      (PairOfDefinition.mem_adic_idealOfDefinition _ _ _).mpr
        (_root_.PadicInt.mem_nonunits.mpr hx_lt)
    exact ⟨zP, hz, Subtype.ext rfl⟩

end PadicAdic

namespace ContinuousKaehlerDifferential

section Witnesses

/-- Non-discrete `2`-adic witness for continuous differentials and base-ring invariance:
over the `2`-adic Tate algebra `B := ℚ_[2]⟨X⟩`, the formal partial derivative
`∂/∂X : ℚ_[2]⟨X⟩ → ℚ_[2]⟨X⟩` is a continuous `ℚ_[2]`-derivation sending `X ↦ 1`, witnessing
`Nontrivial (ContinuousKaehlerDifferential ℚ_[2] B)` and
`Nontrivial (ContinuousKaehlerDifferential ℤ_[2] B)` with `D ℚ_[2] B X ≠ 0` and `D ℚ_[2] B 1 = 0`,
together with the localization base-ring invariance isomorphism `Ωᶜ[B⁄ℤ_[2]] ≃ₗ[B] Ωᶜ[B⁄ℚ_[2]]`. -/
theorem nontrivial_baseChange_padic_two :
    let B := weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set ℚ_[2])) isWeightFamily_one_weight
    let _ : Algebra ℤ_[2] B := ((algebraMap ℚ_[2] B).comp (algebraMap ℤ_[2] ℚ_[2])).toAlgebra
    let _ : IsAdicHom (algebraMap ℚ_[2] B) :=
      IsAdicHom.of_continuous_isOpen_map (continuous_weightedC isWeightFamily_one_weight)
        fun _ hJ ↦ isOpen_map_algebraMap_weightedRestrictedSubring hJ
    let _ : IsAdicHom (algebraMap ℤ_[2] B) :=
      (inferInstance : IsAdicHom (algebraMap ℚ_[2] B)).comp (isAdicHom_padicInt_to_padic 2)
    Nontrivial (ContinuousKaehlerDifferential ℚ_[2] B) ∧
      Nontrivial (ContinuousKaehlerDifferential ℤ_[2] B) ∧
      D ℚ_[2] B (weightedX (fun _ : Fin 1 ↦ ({1} : Set ℚ_[2])) isWeightFamily_one_weight 0) ≠ 0 ∧
      D ℚ_[2] B 1 = 0 ∧
      Nonempty (ContinuousKaehlerDifferential ℤ_[2] B ≃ₗ[B]
        ContinuousKaehlerDifferential ℚ_[2] B) := by
  let B := weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set ℚ_[2])) isWeightFamily_one_weight
  let _ : Algebra ℤ_[2] B := ((algebraMap ℚ_[2] B).comp (algebraMap ℤ_[2] ℚ_[2])).toAlgebra
  have _ : IsScalarTower ℤ_[2] ℚ_[2] B := IsScalarTower.of_algebraMap_eq' rfl
  have hAdicQ : IsAdicHom (algebraMap ℚ_[2] B) :=
    IsAdicHom.of_continuous_isOpen_map (continuous_weightedC isWeightFamily_one_weight)
      fun _ hJ ↦ isOpen_map_algebraMap_weightedRestrictedSubring hJ
  have hAdicZ : IsAdicHom (algebraMap ℤ_[2] B) :=
    hAdicQ.comp (isAdicHom_padicInt_to_padic 2)
  let dFun : B → B := fun f ↦
    ⟨MvPowerSeries.pderiv (0 : Fin 1) (f : MvPowerSeries (Fin 1) ℚ_[2]),
      mem_weightedRestrictedSubring.mpr
        ((mem_weightedRestrictedSubring.mp f.2).pderiv_one_weight 0)⟩
  have hd_cont : Continuous dFun := by
    refine continuous_of_continuousAt_zero
      (AddMonoidHom.mk' dFun fun f g ↦ Subtype.ext (map_add (MvPowerSeries.pderiv 0) f.1 g.1)) ?_
    rw [ContinuousAt, AddMonoidHom.mk'_apply]
    have h0 : dFun 0 = 0 := Subtype.ext (map_zero (MvPowerSeries.pderiv (0 : Fin 1)))
    rw [h0, (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_iff
      (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight)]
    refine fun W _ ↦ ⟨W, trivial, fun f hf ↦ mem_weightedNhd.mpr fun ν ↦ ?_⟩
    rw [weightMul_one_weight]
    change MvPowerSeries.coeff ν (MvPowerSeries.pderiv (0 : Fin 1) f.1) ∈ W.toAddSubgroup
    rw [MvPowerSeries.coeff_pderiv, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul]
    have hcoeff : MvPowerSeries.coeff (ν + Finsupp.single 0 1) f.1 ∈ W.toAddSubgroup := by
      simpa only [weightMul_one_weight] using mem_weightedNhd.mp hf (ν + Finsupp.single 0 1)
    exact nsmul_mem hcoeff _
  let δQ : Derivation ℚ_[2] B B :=
    { toFun := dFun
      map_add' := fun f g ↦ Subtype.ext (map_add (MvPowerSeries.pderiv 0) f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext <| by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        change MvPowerSeries.pderiv 0
            ((algebraMap ℚ_[2] B c * f : B) : MvPowerSeries (Fin 1) ℚ_[2]) =
          ((algebraMap ℚ_[2] B c * dFun f : B) : MvPowerSeries (Fin 1) ℚ_[2])
        rw [algebraMap_weightedRestrictedSubring, Subring.coe_mul, Subring.coe_mul,
          coe_weightedC, ← MvPowerSeries.smul_eq_C_mul, ← MvPowerSeries.smul_eq_C_mul,
          Derivation.map_smul]
      map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero _)
      leibniz' := fun f g ↦ Subtype.ext (Derivation.leibniz (MvPowerSeries.pderiv 0) f.1 g.1) }
  have hδQ_X : δQ (weightedX _ isWeightFamily_one_weight 0) = 1 := by
    apply Subtype.ext
    rw [Subring.coe_one]
    change MvPowerSeries.pderiv (0 : Fin 1)
      ((weightedX _ isWeightFamily_one_weight 0 : B) : MvPowerSeries (Fin 1) ℚ_[2]) = 1
    rw [coe_weightedX]
    simp
  have hsmulB : ContinuousSMul B B := ⟨continuous_mul⟩
  let LQ := lift (A := ℚ_[2]) (B := B) (M := B) (δ := δQ) hd_cont
  have hDX : D ℚ_[2] B (weightedX _ isWeightFamily_one_weight 0) ≠ 0 := by
    intro h0
    have h1 : LQ (D ℚ_[2] B (weightedX _ isWeightFamily_one_weight 0)) = 0 := by
      rw [h0, map_zero]
    rw [lift_D, hδQ_X] at h1
    exact one_ne_zero h1
  have hNontrivQ : Nontrivial (ContinuousKaehlerDifferential ℚ_[2] B) :=
    ⟨⟨D ℚ_[2] B (weightedX _ isWeightFamily_one_weight 0), 0, hDX⟩⟩
  let eZQ : ContinuousKaehlerDifferential ℤ_[2] B ≃ₗ[B] ContinuousKaehlerDifferential ℚ_[2] B :=
    baseChangeEquivOfIsLocalization ℤ_[2] ℚ_[2] B (nonZeroDivisors ℤ_[2])
  have hNontrivZ : Nontrivial (ContinuousKaehlerDifferential ℤ_[2] B) :=
    eZQ.toEquiv.nontrivial
  exact ⟨hNontrivQ, hNontrivZ, hDX, (D ℚ_[2] B).map_one_eq_zero, ⟨eZQ⟩⟩

end Witnesses

end ContinuousKaehlerDifferential

end TauCeti.Huber

end
