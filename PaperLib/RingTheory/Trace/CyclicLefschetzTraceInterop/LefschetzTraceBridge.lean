module

public import PaperLib.Algebra.Homology.LefschetzTrace
public import TauCeti.RingTheory.CyclicCohomology.Continuous.Relative
public import TauCeti.RingTheory.CyclicCohomology.Continuous.Matrix
public import TauCeti.RingTheory.CyclicCohomology.Relative.Basic
public import TauCeti.RingTheory.CyclicCohomology.EvenPairing.Basic
public import Mathlib.Algebra.Homology.QuasiIso

import Mathlib.Basic.Real.Basic

/-!
# Relative Continuous Cyclic Cocycles, Degree-Zero Idempotent Pairings, and Lefschetz Traces

This module bridges continuous and relative continuous cyclic cochain complexes, degree-zero
continuous traces and idempotent Chern pairings, and bounded Euler–Lefschetz traces on chain and
cochain complexes over commutative rings and fields. All results are proved under standard Lean
axioms; see `LefschetzTraceBridge.tex` for the companion mathematical exposition.

## Main declarations

1. **Algebraic-to-continuous comparison**: `continuousAlgebraicCyclicCocycles`,
   `algebraicToContinuous_cocycleMap`, `continuousCyclicToAlgebraicComplexMap`,
   `continuousRelativeToReducedComplexMap`, and discrete-topology isomorphisms.
2. **Continuous traces and degree-zero cocycles**: `continuousTraces`,
   `continuousLinearMapEquivMultilinearOne`, `continuousTrace_eq_degreeZeroCocycle`,
   `continuousTraceEquivDegreeZeroCohomology`, and `continuousRelativeTraceEquiv`.
3. **Degree-zero idempotent Chern pairing**: `continuousZeroPairing`,
   `continuousZeroPairing_eq_evenPairing`, `continuousZeroPairing_units_conj`,
   `continuousZeroPairing_matrixExtension_apply`, and `idempotentChern_zeroCocycle_pairing`.
4. **Euler–Lefschetz identities and quasi-isomorphism invariance**: `natToIntCochainComplex`,
   `revTruncateCochainComplex`, `continuousUnitizationShortComplex`,
   `continuousCyclicCochainComplex_lefschetzTrace_eq_sum_trace_cohomology`,
   `continuousUnitization_lefschetzTraceIcc_eq_add`, `lefschetzTraceIcc_quasiIso_invariance`,
   and `lefschetzTraceRange_quasiIso_invariance`.
5. **Non-vacuity witnesses**: `exists_nontrivial_idempotentChern_zeroCocycle_pairing_witness` and
   `exists_nontrivial_lefschetzTraceIcc_quasiIso_invariance_witness`.

## Formalization notes
None.
-/

public section
noncomputable section

namespace RingTheory.ContinuousCyclicInterop

open CategoryTheory Category Limits Topology Bornology TauCeti

universe u v

/-! ### Section 1: Algebraic-to-continuous cocycle and cochain complex comparison -/

section AlgebraicContinuousCocycles

variable (𝕜 A M : Type*) [NormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

/-- The `𝕜`-submodule of algebraic cyclic `n`-cocycles whose multilinear map is continuous. -/
@[expose] def continuousAlgebraicCyclicCocycles (n : ℕ) :
    Submodule 𝕜 (cyclicCocycles 𝕜 A M n) where
  carrier := {φ | Continuous (φ.1 : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin (n + 1) ↦ A) M)}
  zero_mem' := continuous_const
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' c _ hφ := hφ.const_smul c

omit [ContinuousMul A] in
/-- Membership in `continuousAlgebraicCyclicCocycles` is joint continuity of the multilinear map. -/
@[simp] theorem mem_continuousAlgebraicCyclicCocycles_iff {n : ℕ} {φ : cyclicCocycles 𝕜 A M n} :
    φ ∈ continuousAlgebraicCyclicCocycles 𝕜 A M n ↔
      Continuous (φ.1 : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin (n + 1) ↦ A) M) := Iff.rfl

/-- Linear equivalence between jointly continuous algebraic cyclic cocycles and native continuous
cyclic cocycles. -/
@[nolint defsWithUnderscore]
def algebraicToContinuous_cocycleMap (n : ℕ) :
    continuousAlgebraicCyclicCocycles 𝕜 A M n ≃ₗ[𝕜] continuousCyclicCocycles 𝕜 A M n where
  toFun φ := cyclicCocycles.toContinuous φ.1 φ.2
  invFun ψ :=
    ⟨⟨continuousCyclicCochains.toCyclicCochains 𝕜 A M n ψ.1,
        continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles ψ.2⟩, by
      rw [mem_continuousAlgebraicCyclicCocycles_iff, continuousCyclicCochains.coe_toCyclicCochains]
      exact ψ.1.1.cont⟩
  map_add' φ ψ := Subtype.ext <| Subtype.ext <| ContinuousMultilinearMap.ext fun a ↦ by
    simp only [Submodule.coe_add, add_apply]
    rw [cyclicCocycles.toContinuous_apply (φ.1 + ψ.1) (φ.2.add ψ.2),
      cyclicCocycles.toContinuous_apply φ.1 φ.2, cyclicCocycles.toContinuous_apply ψ.1 ψ.2]; rfl
  map_smul' c φ := Subtype.ext <| Subtype.ext <| ContinuousMultilinearMap.ext fun a ↦ by
    simp only [RingHom.id_apply, Submodule.coe_smul, smul_apply]
    rw [cyclicCocycles.toContinuous_apply (c • φ.1) (φ.2.const_smul c),
      cyclicCocycles.toContinuous_apply φ.1 φ.2]; rfl
  left_inv φ := Subtype.ext <| Subtype.ext <|
    cyclicCocycles.toCyclicCochains_toContinuous φ.1 φ.2
  right_inv ψ := Subtype.ext <| Subtype.ext <| ContinuousMultilinearMap.ext fun a ↦
    (cyclicCocycles.toContinuous_apply _ _ a).trans
      (congrFun (congrArg DFunLike.coe (continuousCyclicCochains.coe_toCyclicCochains 𝕜 A M ψ.1)) a)

/-- Applying `algebraicToContinuous_cocycleMap` yields `cyclicCocycles.toContinuous`. -/
@[simp] theorem algebraicToContinuous_cocycleMap_apply {n : ℕ}
    (φ : continuousAlgebraicCyclicCocycles 𝕜 A M n) :
    algebraicToContinuous_cocycleMap 𝕜 A M n φ = cyclicCocycles.toContinuous φ.1 φ.2 := by
  simp only [algebraicToContinuous_cocycleMap, LinearEquiv.coe_mk]; rfl

/-- The inverse of `algebraicToContinuous_cocycleMap` forgets continuity. -/
@[simp] theorem algebraicToContinuous_cocycleMap_symm_apply {n : ℕ}
    (ψ : continuousCyclicCocycles 𝕜 A M n) :
    ((algebraicToContinuous_cocycleMap 𝕜 A M n).symm ψ).1 =
      ⟨continuousCyclicCochains.toCyclicCochains 𝕜 A M n ψ.1,
        continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles ψ.2⟩ := by
  simp only [algebraicToContinuous_cocycleMap, LinearEquiv.coe_symm_mk]

/-- Cochain complex morphism forgetting continuity on the cyclic cochain complex. -/
def continuousCyclicToAlgebraicComplexMap :
    continuousCyclicCochainComplex 𝕜 A M ⟶ cyclicCochainComplex 𝕜 A M where
  f n := (continuousCyclicCochainComplexXIso 𝕜 A M n).hom ≫
    ModuleCat.ofHom (continuousCyclicCochains.toCyclicCochains 𝕜 A M n) ≫
    (cyclicCochainComplexXIso 𝕜 A M n).inv
  comm' i j hij := by
    change i + 1 = j at hij; subst hij
    rw [← cancel_mono (cyclicCochainComplexXIso 𝕜 A M (i + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      continuousCyclicCochainComplex_d_assoc, cyclicCochainComplex_d]
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]; congr 2
    exact LinearMap.ext fun φ ↦
      (continuousCyclicCochains.toCyclicCochains_continuousCyclicHochschildCoboundary φ).symm

/-- Degree-`n` component of `continuousCyclicToAlgebraicComplexMap`. -/
@[reassoc] theorem continuousCyclicToAlgebraicComplexMap_f (n : ℕ) :
    (continuousCyclicToAlgebraicComplexMap 𝕜 A M).f n ≫ (cyclicCochainComplexXIso 𝕜 A M n).hom =
      (continuousCyclicCochainComplexXIso 𝕜 A M n).hom ≫
        ModuleCat.ofHom (continuousCyclicCochains.toCyclicCochains 𝕜 A M n) := by
  simp [continuousCyclicToAlgebraicComplexMap]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [ContinuousMul A] in
private lemma toCyclicCochains_bijective_of_discrete [DiscreteTopology A] (n : ℕ) :
    Function.Bijective (continuousCyclicCochains.toCyclicCochains 𝕜 A M n) :=
  ⟨continuousCyclicCochains.toCyclicCochains_injective 𝕜 A M n, fun φ ↦
    ⟨⟨⟨φ.1, continuous_of_discreteTopology⟩, (mem_continuousCyclicCochains_iff 𝕜 A M).2 φ.2⟩,
      Subtype.ext (continuousCyclicCochains.coe_toCyclicCochains 𝕜 A M _)⟩⟩

/-- Over a discrete algebra `A`, forgetting continuity is an isomorphism of cochain complexes. -/
theorem isIso_continuousCyclicToAlgebraicComplexMap_of_discrete [DiscreteTopology A] :
    IsIso (continuousCyclicToAlgebraicComplexMap 𝕜 A M) := by
  have : ∀ n : ℕ, IsIso ((continuousCyclicToAlgebraicComplexMap 𝕜 A M).f n) := fun n ↦ by
    have : IsIso (ModuleCat.ofHom (continuousCyclicCochains.toCyclicCochains 𝕜 A M n)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (toCyclicCochains_bijective_of_discrete 𝕜 A M n)
    exact IsIso.comp_isIso
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Over a discrete algebra `A`, forgetting continuity is a quasi-isomorphism. -/
theorem quasiIso_continuousCyclicToAlgebraicComplexMap_of_discrete [DiscreteTopology A] :
    QuasiIso (continuousCyclicToAlgebraicComplexMap 𝕜 A M) :=
  have := isIso_continuousCyclicToAlgebraicComplexMap_of_discrete 𝕜 A M; inferInstance

end AlgebraicContinuousCocycles

section AlgebraicContinuousUnital

variable (𝕜 A M : Type*) [NormedField 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

/-- Comparing continuous and algebraic cohomology classes respects
`algebraicToContinuous_cocycleMap`. -/
theorem toCyclicCohomology_mk_algebraicToContinuous_cocycleMap {n : ℕ}
    (φ : continuousAlgebraicCyclicCocycles 𝕜 A M n) :
    continuousCyclicCohomology.toCyclicCohomology 𝕜 A M n
        (continuousCyclicCohomology.mk 𝕜 A M n (algebraicToContinuous_cocycleMap 𝕜 A M n φ)) =
      cyclicCohomology.mk 𝕜 A M n φ.1 := by
  rw [algebraicToContinuous_cocycleMap_apply, continuousCyclicCohomology.toCyclicCohomology_mk]
  exact congrArg _ (Subtype.ext (cyclicCocycles.toCyclicCochains_toContinuous φ.1 φ.2))

/-- Under `homologyEquiv`, the cohomology map induced by `continuousCyclicToAlgebraicComplexMap`
agrees with `toCyclicCohomology`. -/
theorem homologyMap_continuousCyclicToAlgebraicComplexMap_comp_homologyEquiv (n : ℕ)
    (x : continuousCyclicCohomology 𝕜 A M n) :
    HomologicalComplex.homologyMap (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n
        (continuousCyclicCohomology.homologyEquiv 𝕜 A M n x) =
      continuousCyclicCohomology.toCyclicCohomology 𝕜 A M n x := by
  obtain ⟨φ, rfl⟩ := continuousCyclicCohomology.mk_surjective 𝕜 A M n x
  have hd : (continuousCyclicCochainComplex 𝕜 A M).d n (n + 1)
      ((continuousCyclicCochainComplexXIso 𝕜 A M n).inv φ.1) = 0 := by
    rw [((continuousCyclicCochainComplex 𝕜 A M).moduleCat_d_inv_eq_zero_iff
      (continuousCyclicHochschildCoboundary 𝕜 A M) (continuousCyclicCochainComplex_d 𝕜 A M) φ.1)]
    exact (mem_continuousCyclicCocycles_iff 𝕜 A M).1 φ.2
  let z := (continuousCyclicCochainComplex 𝕜 A M).moduleCatCyclesMk
    ((continuousCyclicCochainComplexXIso 𝕜 A M n).inv φ.1) (n + 1) (CochainComplex.next ℕ n) hd
  have hz : (continuousCyclicCochainComplexXIso 𝕜 A M n).hom
      ((continuousCyclicCochainComplex 𝕜 A M).iCycles n z) = φ.1 := by
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact ConcreteCategory.congr_hom (continuousCyclicCochainComplexXIso 𝕜 A M n).inv_hom_id φ.1
  rw [continuousCyclicCohomology.homologyEquiv_mk_eq_homologyπ 𝕜 A M φ z hz,
    continuousCyclicCohomology.toCyclicCohomology_mk]
  have hπ : HomologicalComplex.homologyMap (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n
      ((continuousCyclicCochainComplex 𝕜 A M).homologyπ n z) =
      (cyclicCochainComplex 𝕜 A M).homologyπ n
        (HomologicalComplex.cyclesMap (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n z) := by
    simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n) z
  rw [hπ]
  refine (cyclicCohomology.mk_eq_homologyπ 𝕜 A M
    ⟨continuousCyclicCochains.toCyclicCochains 𝕜 A M n φ.1,
      continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles φ.2⟩
    (HomologicalComplex.cyclesMap (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n z) ?_).symm
  have hi : (cyclicCochainComplex 𝕜 A M).iCycles n
      (HomologicalComplex.cyclesMap (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n z) =
      (continuousCyclicToAlgebraicComplexMap 𝕜 A M).f n
        ((continuousCyclicCochainComplex 𝕜 A M).iCycles n z) :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n) z
  rw [hi]
  simpa [hz] using ConcreteCategory.congr_hom (continuousCyclicToAlgebraicComplexMap_f 𝕜 A M n)
    ((continuousCyclicCochainComplex 𝕜 A M).iCycles n z)

/-- Over a discrete unital algebra `A`, `toCyclicCohomology` is bijective in every degree. -/
theorem toCyclicCohomology_bijective_of_discrete [DiscreteTopology A] (n : ℕ) :
    Function.Bijective (continuousCyclicCohomology.toCyclicCohomology 𝕜 A M n) := by
  have := isIso_continuousCyclicToAlgebraicComplexMap_of_discrete 𝕜 A M
  have hbijHom : Function.Bijective (HomologicalComplex.homologyMap
      (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have hcomp : (continuousCyclicCohomology.toCyclicCohomology 𝕜 A M n : _ → _) =
      (HomologicalComplex.homologyMap (continuousCyclicToAlgebraicComplexMap 𝕜 A M) n) ∘
        (continuousCyclicCohomology.homologyEquiv 𝕜 A M n) :=
    funext fun x ↦
      (homologyMap_continuousCyclicToAlgebraicComplexMap_comp_homologyEquiv 𝕜 A M n x).symm
  rw [hcomp]
  exact hbijHom.comp (continuousCyclicCohomology.homologyEquiv 𝕜 A M n).bijective

end AlgebraicContinuousUnital

section RelativeContinuousComplexBridge

variable (𝕜 A M : Type*) [NormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousMul A] [ContinuousSMul 𝕜 A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

private def continuousRelativeToReducedLinear (n : ℕ) :
    continuousRelativeCyclicCochains 𝕜 A M n →ₗ[𝕜] relativeCyclicCochains 𝕜 A M n :=
  ((continuousCyclicCochains.toCyclicCochains 𝕜 (Unitization 𝕜 A) M n).comp
    (continuousRelativeCyclicCochains 𝕜 A M n).subtype).codRestrict _ fun φ ↦
      (mem_reducedCyclicCochains_iff_forall 𝕜 (Unitization 𝕜 A) M).2 fun a ↦ by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype,
          continuousCyclicCochains.coe_toCyclicCochains]
        exact (mem_continuousRelativeCyclicCochains_iff_forall 𝕜 A M).1 φ.2 a

/-- Cochain complex morphism forgetting continuity on the relative cyclic cochain complex. -/
def continuousRelativeToReducedComplexMap :
    continuousRelativeCyclicCochainComplex 𝕜 A M ⟶ relativeCyclicCochainComplex 𝕜 A M where
  f n := (continuousRelativeCyclicCochainComplexXIso 𝕜 A M n).hom ≫
    ModuleCat.ofHom (continuousRelativeToReducedLinear 𝕜 A M n) ≫
    (reducedCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M n).inv
  comm' i j hij := by
    change i + 1 = j at hij; subst hij
    rw [← cancel_mono (reducedCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M (i + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      continuousRelativeCyclicCochainComplex_d_assoc, reducedCyclicCochainComplex_d]
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]; congr 2
    refine LinearMap.ext fun φ ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, continuousRelativeToReducedLinear, LinearMap.codRestrict_apply,
      Submodule.coe_subtype, coe_reducedCyclicHochschildCoboundary_apply,
      ContinuousLinearMap.coe_coe, coe_continuousRelativeCyclicHochschildCoboundary]
    exact (continuousCyclicCochains.toCyclicCochains_continuousCyclicHochschildCoboundary
      φ.1).symm

/-- Degree-`n` component of `continuousRelativeToReducedComplexMap`. -/
@[reassoc] theorem continuousRelativeToReducedComplexMap_f (n : ℕ) :
    (continuousRelativeToReducedComplexMap 𝕜 A M).f n ≫
        (reducedCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M n).hom =
      (continuousRelativeCyclicCochainComplexXIso 𝕜 A M n).hom ≫
        ModuleCat.ofHom
          (((continuousCyclicCochains.toCyclicCochains 𝕜 (Unitization 𝕜 A) M n).comp
            (continuousRelativeCyclicCochains 𝕜 A M n).subtype).codRestrict _ fun φ ↦
              (mem_reducedCyclicCochains_iff_forall 𝕜 (Unitization 𝕜 A) M).2 fun a ↦ by
                simp only [LinearMap.comp_apply, Submodule.coe_subtype,
                  continuousCyclicCochains.coe_toCyclicCochains]
                exact (mem_continuousRelativeCyclicCochains_iff_forall 𝕜 A M).1 φ.2 a) := by
  simp [continuousRelativeToReducedComplexMap, continuousRelativeToReducedLinear]

/-- When `𝕜` and `A` are discrete, `continuousRelativeToReducedComplexMap` is an isomorphism. -/
theorem isIso_continuousRelativeToReducedComplexMap_of_discrete
    [DiscreteTopology 𝕜] [DiscreteTopology A] :
    IsIso (continuousRelativeToReducedComplexMap 𝕜 A M) := by
  have hdiscU : DiscreteTopology (Unitization 𝕜 A) :=
    (Unitization.homeomorphProd (R := 𝕜) (A := A)).isEmbedding.discreteTopology
  have : ∀ n : ℕ, IsIso ((continuousRelativeToReducedComplexMap 𝕜 A M).f n) := fun n ↦ by
    have hbij : Function.Bijective (continuousRelativeToReducedLinear 𝕜 A M n) :=
      ⟨fun _ _ h ↦ Subtype.ext <|
          continuousCyclicCochains.toCyclicCochains_injective 𝕜 (Unitization 𝕜 A) M n
            (congrArg Subtype.val h), fun ψ ↦
        ⟨⟨⟨⟨ψ.1.1, continuous_of_discreteTopology⟩,
            (mem_continuousCyclicCochains_iff 𝕜 (Unitization 𝕜 A) M).2 ψ.1.2⟩,
            (TauCeti.mem_continuousRelativeCyclicCochains_iff_forall 𝕜 A M).2 fun a ↦
              ((TauCeti.mem_reducedCyclicCochains_iff_forall 𝕜 (Unitization 𝕜 A) M).1 ψ.2) a⟩,
          Subtype.ext <| Subtype.ext <| by
            dsimp [continuousRelativeToReducedLinear]
            rw [TauCeti.continuousCyclicCochains.coe_toCyclicCochains]⟩⟩
    have : IsIso (ModuleCat.ofHom (continuousRelativeToReducedLinear 𝕜 A M n)) := by
      rw [ConcreteCategory.isIso_iff_bijective]; exact hbij
    exact IsIso.comp_isIso
  exact HomologicalComplex.Hom.isIso_of_components _

/-- When `𝕜` and `A` are discrete, `continuousRelativeToReducedComplexMap` is a
quasi-isomorphism. -/
theorem quasiIso_continuousRelativeToReducedComplexMap_of_discrete
    [DiscreteTopology 𝕜] [DiscreteTopology A] :
    QuasiIso (continuousRelativeToReducedComplexMap 𝕜 A M) :=
  have := isIso_continuousRelativeToReducedComplexMap_of_discrete 𝕜 A M; inferInstance

end RelativeContinuousComplexBridge

/-! ### Section 2: Continuous traces and degree-zero cocycles -/

section ContinuousTraces

variable (𝕜 A M : Type*) [NormedField 𝕜] [AddCommGroup A] [Mul A] [Module 𝕜 A]
  [TopologicalSpace A] [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul 𝕜 M]

/-- The `𝕜`-submodule of continuous traces `τ : A →L[𝕜] M` (`τ (x * y) = τ (y * x)`). -/
@[expose] def continuousTraces : Submodule 𝕜 (A →L[𝕜] M) where
  carrier := {τ | ∀ x y : A, τ (x * y) = τ (y * x)}
  zero_mem' _ _ := rfl
  add_mem' hτ hσ x y := by simp [hτ x y, hσ x y]
  smul_mem' c _ hτ x y := by simp [hτ x y]

/-- Membership in `continuousTraces` is the trace commutation identity `τ (x * y) = τ (y * x)`. -/
@[simp]
theorem mem_continuousTraces_iff {τ : A →L[𝕜] M} :
    τ ∈ continuousTraces 𝕜 A M ↔ ∀ x y : A, τ (x * y) = τ (y * x) :=
  Iff.rfl

end ContinuousTraces

section LinearEquivMultilinearOne

variable (𝕜 A M : Type*) [NormedField 𝕜] [AddCommGroup A] [Module 𝕜 A]
  [TopologicalSpace A] [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul 𝕜 M]

/-- Topological `𝕜`-linear equivalence `(A →L[𝕜] M) ≃L[𝕜] ContinuousMultilinearMap 𝕜 (Fin 1 → A) M`
for uniform convergence on von Neumann bounded sets. -/
def continuousLinearMapEquivMultilinearOne :
    (A →L[𝕜] M) ≃L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ A) M := by
  let e : (A →L[𝕜] M) ≃ₗ[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ A) M :=
    { toFun := ContinuousMultilinearMap.ofSubsingleton 𝕜 A M (0 : Fin 1)
      invFun := (ContinuousMultilinearMap.ofSubsingleton 𝕜 A M (0 : Fin 1)).symm
      left_inv := (ContinuousMultilinearMap.ofSubsingleton 𝕜 A M (0 : Fin 1)).left_inv
      right_inv := (ContinuousMultilinearMap.ofSubsingleton 𝕜 A M (0 : Fin 1)).right_inv
      map_add' := fun _ _ ↦ ContinuousMultilinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ContinuousMultilinearMap.ext fun _ ↦ rfl }
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · refine continuous_of_continuousAt_zero e.toAddMonoidHom ?_
    change Filter.Tendsto e (𝓝 0) (𝓝 0)
    rw [ContinuousLinearMap.hasBasis_nhds_zero.tendsto_iff
      ContinuousMultilinearMap.hasBasis_nhds_zero]
    rintro ⟨S, V⟩ ⟨hS, hV⟩
    exact ⟨((fun a : Fin 1 → A ↦ a 0) '' S, V),
      ⟨(isVonNBounded_pi_iff.1 hS) 0, hV⟩, fun _ hτ a ha ↦ hτ (a 0) ⟨a, ha, rfl⟩⟩
  · refine continuous_of_continuousAt_zero e.symm.toAddMonoidHom ?_
    change Filter.Tendsto e.symm (𝓝 0) (𝓝 0)
    rw [ContinuousMultilinearMap.hasBasis_nhds_zero.tendsto_iff
      ContinuousLinearMap.hasBasis_nhds_zero]
    rintro ⟨s, V⟩ ⟨hs, hV⟩
    let S : Set (Fin 1 → A) := (fun x : A ↦ fun _ : Fin 1 ↦ x) '' s
    have hS : IsVonNBounded 𝕜 S :=
      isVonNBounded_pi_iff.2 fun _ ↦ by simpa [S, Set.image_image] using hs
    exact ⟨(S, V), ⟨hS, hV⟩, fun _ hφ x hx ↦ hφ ⟨x, hx, rfl⟩⟩

/-- Evaluation of `continuousLinearMapEquivMultilinearOne` on a 1-tuple. -/
@[simp]
theorem continuousLinearMapEquivMultilinearOne_apply (τ : A →L[𝕜] M) (a : Fin 1 → A) :
    continuousLinearMapEquivMultilinearOne 𝕜 A M τ a = τ (a 0) := by
  simp only [continuousLinearMapEquivMultilinearOne]; rfl

/-- Evaluation of the inverse of `continuousLinearMapEquivMultilinearOne` on `x : A`. -/
@[simp]
theorem continuousLinearMapEquivMultilinearOne_symm_apply
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ A) M) (x : A) :
    (continuousLinearMapEquivMultilinearOne 𝕜 A M).symm φ x = φ (fun _ ↦ x) := by
  simp only [continuousLinearMapEquivMultilinearOne]; rfl

end LinearEquivMultilinearOne

section DegreeZeroCocycleEquiv

variable (𝕜 A M : Type*) [NormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [ContinuousMul A] in
private lemma mem_continuousCyclicCochains_zero
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ A) M) :
    φ ∈ TauCeti.continuousCyclicCochains 𝕜 A M 0 := by
  rw [TauCeti.mem_continuousCyclicCochains_iff, TauCeti.mem_cyclicCochains_iff]
  intro a; simp

/-- Topological `𝕜`-linear equivalence identifying continuous traces with degree-zero continuous
cyclic cocycles. -/
@[nolint defsWithUnderscore]
def continuousTrace_eq_degreeZeroCocycle :
    continuousTraces 𝕜 A M ≃L[𝕜] TauCeti.continuousCyclicCocycles 𝕜 A M 0 where
  toFun τ :=
    ⟨⟨continuousLinearMapEquivMultilinearOne 𝕜 A M τ.1,
        mem_continuousCyclicCochains_zero 𝕜 A M _⟩,
      (TauCeti.mem_continuousCyclicCocycles_zero_iff 𝕜 A M).2 fun x y ↦ by simp [τ.2 x y]⟩
  invFun φ :=
    ⟨(continuousLinearMapEquivMultilinearOne 𝕜 A M).symm φ.1.1,
      fun x y ↦ by simp [(TauCeti.mem_continuousCyclicCocycles_zero_iff 𝕜 A M).1 φ.2 x y]⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| ContinuousMultilinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| ContinuousMultilinearMap.ext fun _ ↦ by simp
  left_inv τ := Subtype.ext <| (continuousLinearMapEquivMultilinearOne 𝕜 A M).left_inv τ.1
  right_inv φ := Subtype.ext <| Subtype.ext <|
    (continuousLinearMapEquivMultilinearOne 𝕜 A M).right_inv φ.1.1
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((continuousLinearMapEquivMultilinearOne 𝕜 A M).continuous.comp continuous_subtype_val) _) _
  continuous_invFun :=
    Continuous.subtype_mk ((continuousLinearMapEquivMultilinearOne 𝕜 A M).symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _

/-- Evaluation of `continuousTrace_eq_degreeZeroCocycle` on a 1-tuple. -/
@[simp]
theorem continuousTrace_eq_degreeZeroCocycle_apply (τ : continuousTraces 𝕜 A M) (a : Fin 1 → A) :
    (continuousTrace_eq_degreeZeroCocycle 𝕜 A M τ).1.1 a = τ.1 (a 0) := by
  simp [continuousTrace_eq_degreeZeroCocycle]

/-- Evaluation of the inverse of `continuousTrace_eq_degreeZeroCocycle` on `x : A`. -/
@[simp]
theorem continuousTrace_eq_degreeZeroCocycle_symm_apply
    (φ : TauCeti.continuousCyclicCocycles 𝕜 A M 0) (x : A) :
    ((continuousTrace_eq_degreeZeroCocycle 𝕜 A M).symm φ).1 x = φ.1.1 (fun _ ↦ x) := by
  change (continuousLinearMapEquivMultilinearOne 𝕜 A M).symm φ.1.1 x = _; simp

end DegreeZeroCocycleEquiv

section DegreeZeroCohomologyEquiv

variable (𝕜 A M : Type*) [NormedField 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

/-- Topological `𝕜`-linear equivalence identifying continuous traces on a unital topological
algebra `A` with `HC⁰_cont(A; M)`. -/
def continuousTraceEquivDegreeZeroCohomology :
    continuousTraces 𝕜 A M ≃L[𝕜] TauCeti.continuousCyclicCohomology 𝕜 A M 0 :=
  (continuousTrace_eq_degreeZeroCocycle 𝕜 A M).trans
    (TauCeti.continuousCyclicCohomology.zeroEquiv 𝕜 A M)

/-- Evaluating `continuousTraceEquivDegreeZeroCohomology` gives the class of the 0-cocycle. -/
@[simp]
theorem continuousTraceEquivDegreeZeroCohomology_apply (τ : continuousTraces 𝕜 A M) :
    continuousTraceEquivDegreeZeroCohomology 𝕜 A M τ =
      TauCeti.continuousCyclicCohomology.mk 𝕜 A M 0
        (continuousTrace_eq_degreeZeroCocycle 𝕜 A M τ) := by
  simp [continuousTraceEquivDegreeZeroCohomology,
    TauCeti.continuousCyclicCohomology.zeroEquiv_apply]

/-- Evaluating the inverse of `continuousTraceEquivDegreeZeroCohomology` on `mk φ`. -/
@[simp]
theorem continuousTraceEquivDegreeZeroCohomology_symm_apply
    (φ : TauCeti.continuousCyclicCocycles 𝕜 A M 0) (x : A) :
    ((continuousTraceEquivDegreeZeroCohomology 𝕜 A M).symm
      (TauCeti.continuousCyclicCohomology.mk 𝕜 A M 0 φ)).1 x = φ.1.1 (fun _ ↦ x) := by
  simp [continuousTraceEquivDegreeZeroCohomology,
    TauCeti.continuousCyclicCohomology.zeroEquiv_symm_mk]

end DegreeZeroCohomologyEquiv

section RelativeDegreeZeroEquiv

variable (𝕜 A M : Type*) [NormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousMul A] [ContinuousSMul 𝕜 A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

private def unitizationSndCLM : Unitization 𝕜 A →L[𝕜] A :=
  ⟨Unitization.sndHom 𝕜 𝕜 A, Unitization.continuous_snd_prod⟩

private def unitizationInrCLM : A →L[𝕜] Unitization 𝕜 A :=
  ⟨Unitization.inrHom 𝕜 𝕜 A, Unitization.continuous_inr_prod⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsTopologicalAddGroup A] [ContinuousMul A]
  [ContinuousSMul 𝕜 A] in
private lemma unitizationSndCLM_apply (x : Unitization 𝕜 A) : unitizationSndCLM 𝕜 A x = x.snd :=
  rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsTopologicalAddGroup A] [ContinuousMul A]
  [ContinuousSMul 𝕜 A] in
private lemma unitizationInrCLM_apply (x : A) : unitizationInrCLM 𝕜 A x = Unitization.inr x :=
  rfl

/-- Topological `𝕜`-linear equivalence identifying continuous traces on `A` with degree-zero
relative continuous cyclic cocycles on `Unitization 𝕜 A`. -/
def continuousRelativeTraceEquiv :
    continuousTraces 𝕜 A M ≃L[𝕜] continuousRelativeCyclicCocycles 𝕜 A M 0 where
  toFun τ :=
    ⟨⟨⟨ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 ↦ unitizationSndCLM 𝕜 A)
          (continuousLinearMapEquivMultilinearOne 𝕜 A M τ.1),
        mem_continuousCyclicCochains_zero 𝕜 (Unitization 𝕜 A) M _⟩,
      (mem_continuousRelativeCyclicCochains_iff_forall 𝕜 A M).2 fun a ↦ by
        simp [unitizationSndCLM_apply, Unitization.algebraMap_eq_inl]⟩,
      (mem_continuousRelativeCyclicCocycles_iff 𝕜 A M).2 <| Subtype.ext <| by
        rw [coe_continuousRelativeCyclicHochschildCoboundary, Submodule.coe_zero]
        refine (mem_continuousCyclicCocycles_iff 𝕜 (Unitization 𝕜 A) M).1 ?_
        rw [mem_continuousCyclicCocycles_zero_iff]
        intro x y
        simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          continuousLinearMapEquivMultilinearOne_apply, unitizationSndCLM_apply,
          Unitization.snd_mul, map_add, map_smul, τ.2 x.snd y.snd]
        abel⟩
  invFun φ :=
    ⟨(continuousLinearMapEquivMultilinearOne 𝕜 A M).symm
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 ↦ unitizationInrCLM 𝕜 A) φ.1.1.1),
      fun x y ↦ by
        have hcoc : φ.1.1 ∈ continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M 0 := by
          rw [mem_continuousCyclicCocycles_iff]
          simpa only [coe_continuousRelativeCyclicHochschildCoboundary, Submodule.coe_zero] using
            congrArg Subtype.val ((mem_continuousRelativeCyclicCocycles_iff 𝕜 A M).1 φ.2)
        have htr := (mem_continuousCyclicCocycles_zero_iff 𝕜 (Unitization 𝕜 A) M).1 hcoc
          (Unitization.inr x) (Unitization.inr y)
        simpa [unitizationInrCLM_apply, Unitization.inr_mul] using htr⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    ContinuousMultilinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    ContinuousMultilinearMap.ext fun _ ↦ by simp
  left_inv _ := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [unitizationSndCLM_apply, unitizationInrCLM_apply]
  right_inv φ := Subtype.ext <| Subtype.ext <| Subtype.ext <| ContinuousMultilinearMap.ext fun a ↦
    by
      have ha : a = fun _ : Fin 1 ↦ a 0 := funext fun i ↦ congrArg a (Fin.ext (by omega))
      have hsplit : a 0 = Unitization.inl (a 0).fst + Unitization.inr (a 0).snd :=
        (Unitization.inl_fst_add_inr_snd_eq (a 0)).symm
      have hrel : φ.1.1.1 (fun _ ↦ Unitization.inl (a 0).fst) = 0 := by
        simpa only [Unitization.algebraMap_eq_inl] using
          (mem_continuousRelativeCyclicCochains_iff_forall 𝕜 A M).1 φ.1.2 (fun _ ↦ (a 0).fst)
      have hadd : φ.1.1.1 (fun _ ↦ Unitization.inl (a 0).fst + Unitization.inr (a 0).snd) =
          φ.1.1.1 (fun _ ↦ Unitization.inl (a 0).fst) +
            φ.1.1.1 (fun _ ↦ Unitization.inr (a 0).snd) := by
        have h1 : ∀ z : Unitization 𝕜 A,
            Function.update (fun _ : Fin 1 ↦ (0 : Unitization 𝕜 A)) 0 z = fun _ ↦ z := fun z ↦
          funext fun i ↦ by rw [Fin.ext (by omega : i.val = (0 : Fin 1).val)]; simp
        simpa only [h1] using φ.1.1.1.map_update_add (fun _ : Fin 1 ↦ (0 : Unitization 𝕜 A)) 0
          (Unitization.inl (a 0).fst) (Unitization.inr (a 0).snd)
      simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        continuousLinearMapEquivMultilinearOne_apply,
        continuousLinearMapEquivMultilinearOne_symm_apply, unitizationSndCLM_apply,
        unitizationInrCLM_apply]
      conv_rhs => rw [ha, hsplit, hadd, hrel, zero_add]
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 ↦ unitizationSndCLM 𝕜 A)).continuous.comp
        ((continuousLinearMapEquivMultilinearOne 𝕜 A M).continuous.comp continuous_subtype_val))
      _) _) _
  continuous_invFun :=
    Continuous.subtype_mk ((continuousLinearMapEquivMultilinearOne 𝕜 A M).symm.continuous.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin 1 ↦ unitizationInrCLM 𝕜 A)).continuous.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))) _

/-- Evaluating `continuousRelativeTraceEquiv τ` on a 1-tuple applies `τ` to `(a 0).snd`. -/
@[simp]
theorem continuousRelativeTraceEquiv_apply (τ : continuousTraces 𝕜 A M)
    (a : Fin 1 → Unitization 𝕜 A) :
    (continuousRelativeTraceEquiv 𝕜 A M τ).1.1.1 a = τ.1 (a 0).snd := by
  simp [continuousRelativeTraceEquiv, unitizationSndCLM_apply]

/-- Evaluating the inverse of `continuousRelativeTraceEquiv` on `x : A`. -/
@[simp]
theorem continuousRelativeTraceEquiv_symm_apply
    (φ : continuousRelativeCyclicCocycles 𝕜 A M 0) (x : A) :
    ((continuousRelativeTraceEquiv 𝕜 A M).symm φ).1 x = φ.1.1.1 (fun _ ↦ Unitization.inr x) := by
  change (continuousLinearMapEquivMultilinearOne 𝕜 A M).symm _ x = _
  simp [unitizationInrCLM_apply]

end RelativeDegreeZeroEquiv

/-! ### Section 3: Degree-zero idempotent Chern pairing and conjugation invariance -/

section ContinuousZeroPairing

variable (𝕜 A M : Type*) [NormedField 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A] [ContinuousMul A] [ContinuousSMul 𝕜 A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

/-- Degree-zero continuous pairing of an idempotent `e : A` with `HC⁰_cont(A; M)`, valid over any
normed field `𝕜`. -/
def continuousZeroPairing (e : A) (_he : IsIdempotentElem e) :
    continuousCyclicCohomology 𝕜 A M 0 →L[𝕜] M :=
  continuousCyclicCohomology.desc
    (((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin 1 ↦ A) M (fun _ ↦ e)).comp
      (continuousCyclicCochains 𝕜 A M 0).subtypeL).comp
      (continuousCyclicCocycles 𝕜 A M 0).subtypeL)
    fun _ hφ ↦ by rw [continuousCyclicCoboundaries_zero, Submodule.mem_bot] at hφ; simp [hφ]

/-- On `mk φ`, `continuousZeroPairing` evaluates `φ` at the constant tuple `fun _ ↦ e`. -/
@[simp]
theorem continuousZeroPairing_mk (e : A) (he : IsIdempotentElem e)
    (φ : continuousCyclicCocycles 𝕜 A M 0) :
    continuousZeroPairing 𝕜 A M e he (continuousCyclicCohomology.mk 𝕜 A M 0 φ) =
      φ.1.1 (fun _ ↦ e) := by
  rw [continuousZeroPairing, continuousCyclicCohomology.desc_mk]; rfl

/-- Over characteristic zero, `continuousZeroPairing` agrees with `evenPairing`. -/
theorem continuousZeroPairing_eq_evenPairing [CharZero 𝕜] (e : A) (he : IsIdempotentElem e)
    (c : continuousCyclicCohomology 𝕜 A M 0) :
    continuousZeroPairing 𝕜 A M e he c =
      cyclicCohomology.evenPairing e he 0
        (continuousCyclicCohomology.toCyclicCohomology 𝕜 A M 0 c) := by
  obtain ⟨φ, rfl⟩ := continuousCyclicCohomology.mk_surjective 𝕜 A M 0 c
  rw [continuousZeroPairing_mk, continuousCyclicCohomology.toCyclicCohomology_mk]
  have hev := cyclicCohomology.evenPairing_mk (R := 𝕜) (M := M) e he 0
    ⟨continuousCyclicCochains.toCyclicCochains 𝕜 A M 0 φ.1,
      continuousCyclicCochains.toCyclicCochains_mem_cyclicCocycles φ.2⟩
  simpa [continuousCyclicCochains.coe_toCyclicCochains] using hev.symm

/-- Conjugating an idempotent `e` by a unit `u : Aˣ` preserves `continuousZeroPairing`. -/
theorem continuousZeroPairing_units_conj (u : Aˣ) {e : A} (he : IsIdempotentElem e)
    (hue : IsIdempotentElem ((u : A) * e * (↑u⁻¹ : A))) :
    continuousZeroPairing 𝕜 A M ((u : A) * e * (↑u⁻¹ : A)) hue =
      continuousZeroPairing 𝕜 A M e he := by
  ext φ
  simp only [continuousZeroPairing_mk]
  have htr := (mem_continuousCyclicCocycles_zero_iff 𝕜 A M).1 φ.2 ((u : A) * e) (↑u⁻¹ : A)
  rw [htr, ← mul_assoc, Units.inv_mul, one_mul]

section MatrixZeroPairing

variable [ContinuousAdd A]

/-- Trace formula for `continuousZeroPairing` of an idempotent matrix with `matrixExtension c`. -/
theorem continuousZeroPairing_matrixExtension_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Matrix ι ι A) (he : IsIdempotentElem e) (c : continuousCyclicCohomology 𝕜 A M 0) :
    continuousZeroPairing 𝕜 (Matrix ι ι A) M e he
        (continuousCyclicCohomology.matrixExtension 𝕜 A M ι 0 c) =
      ∑ i : ι, ((continuousTrace_eq_degreeZeroCocycle 𝕜 A M).symm
        ((continuousCyclicCohomology.zeroEquiv 𝕜 A M).symm c)).1 (e i i) := by
  obtain ⟨φ, rfl⟩ := continuousCyclicCohomology.mk_surjective 𝕜 A M 0 c
  rw [continuousCyclicCohomology.matrixExtension_mk, continuousZeroPairing_mk,
    coe_continuousMatrixCyclicCochainExtension, continuousMatrixCochainExtension_apply,
    continuousCyclicCohomology.zeroEquiv_symm_mk]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun p ↦ ?_
  have hrot : finRotate 1 = Equiv.refl (Fin 1) := Subsingleton.elim _ _
  have hfn : (fun j : Fin 1 ↦ e (p j) (p (finRotate 1 j))) = fun _ : Fin 1 ↦ e (p 0) (p 0) :=
    funext fun j ↦ by rw [Subsingleton.elim j 0, hrot]; rfl
  rw [hfn, continuousTrace_eq_degreeZeroCocycle_symm_apply]; rfl

/-- Murray–von Neumann invariance of `continuousZeroPairing` on idempotent matrices. -/
theorem continuousZeroPairing_matrixExtension_eq_of_mul_eq
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {e : Matrix ι ι A} {f : Matrix κ κ A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {a : Matrix ι κ A} {b : Matrix κ ι A} (hab : a * b = e) (hba : b * a = f)
    (c : continuousCyclicCohomology 𝕜 A M 0) :
    continuousZeroPairing 𝕜 (Matrix ι ι A) M e he
        (continuousCyclicCohomology.matrixExtension 𝕜 A M ι 0 c) =
      continuousZeroPairing 𝕜 (Matrix κ κ A) M f hf
        (continuousCyclicCohomology.matrixExtension 𝕜 A M κ 0 c) := by
  rw [continuousZeroPairing_matrixExtension_apply 𝕜 A M e he c,
    continuousZeroPairing_matrixExtension_apply 𝕜 A M f hf c]
  set τ := (continuousTrace_eq_degreeZeroCocycle 𝕜 A M).symm
    ((continuousCyclicCohomology.zeroEquiv 𝕜 A M).symm c)
  rw [← hab, ← hba]; simp only [Matrix.mul_apply, map_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ τ.2 (a i j) (b j i)

/-- Direct-sum additivity of `continuousZeroPairing` on block-diagonal idempotent matrices. -/
theorem continuousZeroPairing_fromBlocks_matrixExtension
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {e : Matrix ι ι A} {f : Matrix κ κ A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (c : continuousCyclicCohomology 𝕜 A M 0) :
    continuousZeroPairing 𝕜 (Matrix (ι ⊕ κ) (ι ⊕ κ) A) M (Matrix.fromBlocks e 0 0 f)
        (he.fromBlocks_zero₁₂_zero₂₁ hf)
        (continuousCyclicCohomology.matrixExtension 𝕜 A M (ι ⊕ κ) 0 c) =
      continuousZeroPairing 𝕜 (Matrix ι ι A) M e he
          (continuousCyclicCohomology.matrixExtension 𝕜 A M ι 0 c) +
        continuousZeroPairing 𝕜 (Matrix κ κ A) M f hf
          (continuousCyclicCohomology.matrixExtension 𝕜 A M κ 0 c) := by
  rw [continuousZeroPairing_matrixExtension_apply 𝕜 A M _ _ c,
    continuousZeroPairing_matrixExtension_apply 𝕜 A M e he c,
    continuousZeroPairing_matrixExtension_apply 𝕜 A M f hf c, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks]

/-- **Degree-zero idempotent Chern pairing and conjugation invariance.** Pairs an idempotent matrix
with `matrixExtension c` as `∑ i, τ (e i i)` and establishes invariance under `e ↦ u * e * u⁻¹`. -/
theorem idempotentChern_zeroCocycle_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Matrix ι ι A) (he : IsIdempotentElem e) (u : (Matrix ι ι A)ˣ)
    (hue : IsIdempotentElem ((u : Matrix ι ι A) * e * (↑u⁻¹ : Matrix ι ι A)))
    (c : continuousCyclicCohomology 𝕜 A M 0) :
    continuousZeroPairing 𝕜 (Matrix ι ι A) M e he
          (continuousCyclicCohomology.matrixExtension 𝕜 A M ι 0 c) =
        ∑ i : ι, ((continuousTrace_eq_degreeZeroCocycle 𝕜 A M).symm
          ((continuousCyclicCohomology.zeroEquiv 𝕜 A M).symm c)).1 (e i i) ∧
      continuousZeroPairing 𝕜 (Matrix ι ι A) M ((u : Matrix ι ι A) * e * (↑u⁻¹ : Matrix ι ι A)) hue
          (continuousCyclicCohomology.matrixExtension 𝕜 A M ι 0 c) =
        continuousZeroPairing 𝕜 (Matrix ι ι A) M e he
          (continuousCyclicCohomology.matrixExtension 𝕜 A M ι 0 c) :=
  ⟨continuousZeroPairing_matrixExtension_apply 𝕜 A M e he c,
    DFunLike.congr_fun (continuousZeroPairing_units_conj 𝕜 (Matrix ι ι A) M u he hue) _⟩

end MatrixZeroPairing

end ContinuousZeroPairing

/-! ### Section 4: Euler–Lefschetz identities and quasi-isomorphism invariance -/

section ReindexingLefschetz

variable {R : Type u} [CommRing R]

/-- Extend an `ℕ`-indexed cochain complex to `ℤ` by placing `PUnit` in negative degrees. -/
@[expose] def natToIntCochainComplex (K : CochainComplex (ModuleCat.{v} R) ℕ) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X i := match i with | Int.ofNat n => K.X n | Int.negSucc _ => ModuleCat.of R PUnit.{v + 1}
  d i j := match i, j with | Int.ofNat n, Int.ofNat m => K.d n m | _, _ => 0
  shape i j hij := by
    cases i with
    | ofNat n => cases j with
      | ofNat m =>
        refine K.shape n m fun h ↦ hij ?_
        change n + 1 = m at h; change (n : ℤ) + 1 = (m : ℤ); omega
      | negSucc _ => rfl
    | negSucc _ => cases j <;> rfl
  d_comp_d' i j k _ _ := by
    cases i with
    | ofNat n => cases j with
      | ofNat m => cases k with | ofNat l => exact K.d_comp_d n m l | negSucc _ => simp
      | negSucc _ => cases k <;> simp
    | negSucc _ => cases j <;> cases k <;> simp

/-- In nonnegative degree `(n : ℤ)`, `natToIntCochainComplex K` agrees with `K.X n`. -/
@[simp] theorem natToIntCochainComplex_X_ofNat (K : CochainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    (natToIntCochainComplex K).X (n : ℤ) = K.X n := rfl

/-- Between nonnegative degrees, `natToIntCochainComplex K` has the same differential as `K`. -/
@[simp] theorem natToIntCochainComplex_d_ofNat (K : CochainComplex (ModuleCat.{v} R) ℕ) (n m : ℕ) :
    (natToIntCochainComplex K).d (n : ℤ) (m : ℤ) = K.d n m := rfl

/-- The incoming differential at degree `0` of `natToIntCochainComplex K` vanishes. -/
@[simp] theorem natToIntCochainComplex_d_neg_one_zero (K : CochainComplex (ModuleCat.{v} R) ℕ) :
    (natToIntCochainComplex K).d (-1 : ℤ) (0 : ℤ) = 0 := rfl

/-- Extend a cochain map of `ℕ`-indexed cochain complexes to `ℤ` by zero in negative degrees. -/
@[expose] def natToIntCochainMap {K L : CochainComplex (ModuleCat.{v} R) ℕ} (φ : K ⟶ L) :
    natToIntCochainComplex K ⟶ natToIntCochainComplex L where
  f i := match i with | Int.ofNat n => φ.f n | Int.negSucc _ => 0
  comm' i j _ := by
    cases i with
    | ofNat n => cases j with
      | ofNat m => exact φ.comm n m
      | negSucc _ => exact (comp_zero (f := φ.f n)).trans zero_comp.symm
    | negSucc _ => cases j <;> exact zero_comp.trans zero_comp.symm

/-- In nonnegative degree `(n : ℤ)`, `natToIntCochainMap φ` agrees with `φ.f n`. -/
@[simp] theorem natToIntCochainMap_f_ofNat {K L : CochainComplex (ModuleCat.{v} R) ℕ}
    (φ : K ⟶ L) (n : ℕ) : (natToIntCochainMap φ).f (n : ℤ) = φ.f n := rfl

/-- The interval Lefschetz trace on `[0, n]` of `natToIntCochainMap φ` equals the alternating sum
of degreewise traces of `φ` for `0 ≤ i ≤ n`. -/
theorem natToIntCochainComplex_lefschetzTraceIcc {K : CochainComplex (ModuleCat.{v} R) ℕ}
    (φ : K ⟶ K) (n : ℕ) :
    CochainComplex.lefschetzTraceIcc (natToIntCochainMap φ) 0 (n : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : R) ^ i * LinearMap.trace R (K.X i) (φ.f i).hom := by
  rw [CochainComplex.lefschetzTraceIcc_def]
  refine (Finset.sum_nbij (fun i : ℕ ↦ (i : ℤ)) ?_ ?_ ?_ ?_).symm
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx
    exact ⟨x.toNat, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
  · intro i _; rw [Int.cast_negOnePow_natCast R i]; rfl

/-- Re-index a `ℤ`-cochain complex `K` into an `ℕ`-chain complex with `K.X (b - m)` in
degree `m`. -/
@[expose] def revTruncateCochainComplex (K : CochainComplex (ModuleCat.{v} R) ℤ) (b : ℤ) :
    ChainComplex (ModuleCat.{v} R) ℕ where
  X m := K.X (b - m)
  d i j := K.d (b - i) (b - j)
  shape i j hij := K.shape (b - i) (b - j) fun h ↦ hij <| by
    change j + 1 = i; change b - (i : ℤ) + 1 = b - (j : ℤ) at h; omega
  d_comp_d' i j k _ _ := K.d_comp_d (b - i) (b - j) (b - k)

/-- The degree-`m` term of `revTruncateCochainComplex K b` is `K.X (b - m)`. -/
@[simp] theorem revTruncateCochainComplex_X (K : CochainComplex (ModuleCat.{v} R) ℤ) (b : ℤ)
    (m : ℕ) : (revTruncateCochainComplex K b).X m = K.X (b - m) := rfl

/-- The differential of `revTruncateCochainComplex K b` is `K.d (b - i) (b - j)`. -/
@[simp] theorem revTruncateCochainComplex_d (K : CochainComplex (ModuleCat.{v} R) ℤ) (b : ℤ)
    (i j : ℕ) : (revTruncateCochainComplex K b).d i j = K.d (b - i) (b - j) := rfl

/-- Re-index a morphism of `ℤ`-cochain complexes to the reverse-truncated `ℕ`-chain complexes. -/
@[expose] def revTruncateCochainMap {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) (b : ℤ) :
    revTruncateCochainComplex K b ⟶ revTruncateCochainComplex L b where
  f m := φ.f (b - m)
  comm' i j _ := φ.comm (b - i) (b - j)

/-- The degree-`m` component of `revTruncateCochainMap φ b` is `φ.f (b - m)`. -/
@[simp] theorem revTruncateCochainMap_f {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K ⟶ L) (b : ℤ) (m : ℕ) : (revTruncateCochainMap φ b).f m = φ.f (b - m) := rfl

private lemma negOnePow_mul_natCast_eq_sub (b : ℤ) (m : ℕ) :
    (b.negOnePow : R) * (-1 : R) ^ m = ((b - m).negOnePow : R) := by
  have h1 : b.negOnePow = (b - (m : ℤ)).negOnePow * (m : ℤ).negOnePow := by
    simpa only [sub_add_cancel] using Int.negOnePow_add (b - (m : ℤ)) (m : ℤ)
  rw [h1, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast R m, mul_assoc, ← mul_pow]
  simp

/-- Relating `ChainComplex.lefschetzTraceRange` on `revTruncateCochainComplex K b` to
`CochainComplex.lefschetzTraceIcc` on `K`. -/
theorem revTruncate_lefschetzTraceRange_eq_lefschetzTraceIcc
    {K : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ K) {a b : ℤ} (hab : a ≤ b) :
    (b.negOnePow : R) *
        ChainComplex.lefschetzTraceRange (revTruncateCochainMap φ b) (b - a).toNat =
      CochainComplex.lefschetzTraceIcc φ a b := by
  rw [ChainComplex.lefschetzTraceRange_def, CochainComplex.lefschetzTraceIcc_def, Finset.mul_sum]
  refine Finset.sum_nbij (fun m : ℕ ↦ b - (m : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; dsimp only at h; omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    exact ⟨(b - i).toNat, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
  · intro m _; rw [← mul_assoc, negOnePow_mul_natCast_eq_sub (R := R) b m]; rfl

end ReindexingLefschetz

section NatHopfTrace

variable {k : Type u} [Field k]

/-- **Hopf trace formula for `ℕ`-indexed cochain complexes over a field.** -/
theorem natCochainComplex_sum_range_trace_eq_sum_range_trace_homologyMap
    {K : CochainComplex (ModuleCat.{v} k) ℕ} (φ : K ⟶ K) {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) (hn : K.d n (n + 1) = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : k) ^ i * LinearMap.trace k (K.X i) (φ.f i).hom =
      ∑ i ∈ Finset.range (n + 1), (-1 : k) ^ i *
        LinearMap.trace k (K.homology i) (HomologicalComplex.homologyMap φ i).hom := by
  have htele : ∀ m : ℕ, (∀ i ≤ m, Module.Finite k (K.X i)) →
      ∑ i ∈ Finset.range (m + 1), (-1 : k) ^ i * LinearMap.trace k (K.X i) (φ.f i).hom =
        (∑ i ∈ Finset.range (m + 1), (-1 : k) ^ i *
          LinearMap.trace k (K.homology i) (HomologicalComplex.homologyMap φ i).hom) +
          (-1 : k) ^ m * LinearMap.trace k _ (φ.boundaryMap m (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hfin
      have := hfin 0 le_rfl
      have h0 := HomologicalComplex.trace_f_eq_trace_homologyMap_add φ
        (p := 0) (m := 1) CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
      rw [φ.boundaryMap_eq_zero (K.shape 0 0 (by simp)), map_zero, add_zero] at h0
      simp [h0]
    | succ m ih =>
      intro hfin
      have := hfin (m + 1) le_rfl
      have hstep := HomologicalComplex.trace_f_eq_trace_homologyMap_add φ
        (p := m) (m := m + 2) (CochainComplex.prev_nat_succ m) (CochainComplex.next ℕ (m + 1))
      rw [Finset.sum_range_succ, ih (fun i hi ↦ hfin i (hi.trans m.le_succ)),
        Finset.sum_range_succ _ (m + 1), hstep, pow_succ]
      ring
  rw [htele n hfinite, φ.boundaryMap_eq_zero hn, map_zero, mul_zero, add_zero]

end NatHopfTrace

section ContinuousCyclicHopf

/-- **Euler–Lefschetz alternating cohomology trace identity on continuous cyclic cohomology.** -/
theorem continuousCyclicCochainComplex_lefschetzTrace_eq_sum_trace_cohomology
    (𝕜 A M : Type*) [NormedField 𝕜] [Ring A] [Algebra 𝕜 A]
    [TopologicalSpace A] [ContinuousMul A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul 𝕜 M]
    (φ : TauCeti.continuousCyclicCochainComplex 𝕜 A M ⟶
      TauCeti.continuousCyclicCochainComplex 𝕜 A M)
    {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite 𝕜 (TauCeti.continuousCyclicCochains 𝕜 A M i))
    (hn : (TauCeti.continuousCyclicCochainComplex 𝕜 A M).d n (n + 1) = 0) :
    CochainComplex.lefschetzTraceIcc (natToIntCochainMap φ) 0 (n : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : 𝕜) ^ i *
        LinearMap.trace 𝕜 (TauCeti.continuousCyclicCohomology 𝕜 A M i)
          ((TauCeti.continuousCyclicCohomology.homologyEquiv 𝕜 A M i).symm.conj
            (HomologicalComplex.homologyMap φ i).hom) := by
  have hfinX : ∀ i ≤ n, Module.Finite 𝕜 ((continuousCyclicCochainComplex 𝕜 A M).X i) :=
    fun i hi ↦ have := hfinite i hi; Module.Finite.equiv
      (continuousCyclicCochainComplexXIso 𝕜 A M i).symm.toLinearEquiv
  rw [natToIntCochainComplex_lefschetzTraceIcc,
    natCochainComplex_sum_range_trace_eq_sum_range_trace_homologyMap φ hfinX hn]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [LinearMap.trace_conj']

end ContinuousCyclicHopf

section UnitizationShortExact

variable (𝕜 A M : Type u) [NormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousMul A] [ContinuousSMul 𝕜 A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

/-- Canonical inclusion cochain map from the relative continuous cyclic cochain complex of `A`
to that of `Unitization 𝕜 A`. -/
def continuousRelativeToUnitizationComplexMap :
    continuousRelativeCyclicCochainComplex 𝕜 A M ⟶
      continuousCyclicCochainComplex 𝕜 (Unitization 𝕜 A) M where
  f n :=
    (continuousRelativeCyclicCochainComplexXIso 𝕜 A M n).hom ≫
      ModuleCat.ofHom (continuousRelativeCyclicCochains 𝕜 A M n).subtype ≫
      (continuousCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M n).inv
  comm' i j hij := by
    change i + 1 = j at hij; subst hij
    rw [← cancel_mono (continuousCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M (i + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      continuousRelativeCyclicCochainComplex_d_assoc, continuousCyclicCochainComplex_d]
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    congr 2
    exact LinearMap.ext fun φ ↦ (coe_continuousRelativeCyclicHochschildCoboundary 𝕜 A M φ).symm

/-- Canonical restriction cochain map from the continuous cyclic cochain complex of
`Unitization 𝕜 A` to that of `𝕜`. -/
def continuousUnitizationScalarRestrictionComplexMap :
    continuousCyclicCochainComplex 𝕜 (Unitization 𝕜 A) M ⟶
      continuousCyclicCochainComplex 𝕜 𝕜 M where
  f n :=
    (continuousCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M n).hom ≫
      ModuleCat.ofHom (continuousUnitizationScalarRestriction 𝕜 A M n).toLinearMap ≫
      (continuousCyclicCochainComplexXIso 𝕜 𝕜 M n).inv
  comm' i j hij := by
    change i + 1 = j at hij; subst hij
    rw [← cancel_mono (continuousCyclicCochainComplexXIso 𝕜 𝕜 M (i + 1)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      continuousCyclicCochainComplex_d_assoc, continuousCyclicCochainComplex_d]
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    congr 2
    exact LinearMap.ext fun φ ↦
      (continuousUnitizationScalarRestriction_continuousCyclicHochschildCoboundary 𝕜 A M φ).symm

/-- Split short complex `0 → C*_rel(A; M) → C*(Unitization 𝕜 A; M) → C*(𝕜; M) → 0`
in `ℤ`-degrees. -/
def continuousUnitizationShortComplex : ShortComplex (CochainComplex (ModuleCat.{u} 𝕜) ℤ) where
  X₁ := natToIntCochainComplex (continuousRelativeCyclicCochainComplex 𝕜 A M)
  X₂ := natToIntCochainComplex (continuousCyclicCochainComplex 𝕜 (Unitization 𝕜 A) M)
  X₃ := natToIntCochainComplex (continuousCyclicCochainComplex 𝕜 𝕜 M)
  f := natToIntCochainMap (continuousRelativeToUnitizationComplexMap 𝕜 A M)
  g := natToIntCochainMap (continuousUnitizationScalarRestrictionComplexMap 𝕜 A M)
  zero := HomologicalComplex.hom_ext _ _ fun i ↦ by
    cases i with
    | ofNat n =>
      change (continuousRelativeToUnitizationComplexMap 𝕜 A M).f n ≫
        (continuousUnitizationScalarRestrictionComplexMap 𝕜 A M).f n = 0
      simp only [continuousRelativeToUnitizationComplexMap,
        continuousUnitizationScalarRestrictionComplexMap, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp]
      have hz : ((continuousUnitizationScalarRestriction 𝕜 A M n).toLinearMap.comp
          (continuousRelativeCyclicCochains 𝕜 A M n).subtype) = 0 :=
        LinearMap.ext fun φ ↦ (mem_continuousRelativeCyclicCochains_iff 𝕜 A M).1 φ.2
      simp [hz]
    | negSucc _ => simp [natToIntCochainMap]

/-- The short complex `continuousUnitizationShortComplex 𝕜 A M` is short exact. -/
theorem continuousUnitizationShortComplex_shortExact :
    (continuousUnitizationShortComplex 𝕜 A M).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  cases i with
  | ofNat n =>
    let T : ShortComplex (ModuleCat.{u} 𝕜) :=
      { X₁ := ModuleCat.of 𝕜 (continuousRelativeCyclicCochains 𝕜 A M n)
        X₂ := ModuleCat.of 𝕜 (continuousCyclicCochains 𝕜 (Unitization 𝕜 A) M n)
        X₃ := ModuleCat.of 𝕜 (continuousCyclicCochains 𝕜 𝕜 M n)
        f := ModuleCat.ofHom (continuousRelativeCyclicCochains 𝕜 A M n).subtype
        g := ModuleCat.ofHom (continuousUnitizationScalarRestriction 𝕜 A M n).toLinearMap
        zero := by
          rw [← ModuleCat.ofHom_comp]
          have hz : ((continuousUnitizationScalarRestriction 𝕜 A M n).toLinearMap.comp
              (continuousRelativeCyclicCochains 𝕜 A M n).subtype) = 0 :=
            LinearMap.ext fun φ ↦ (mem_continuousRelativeCyclicCochains_iff 𝕜 A M).1 φ.2
          simp [hz] }
    let e : (continuousUnitizationShortComplex 𝕜 A M).map
        (HomologicalComplex.eval (ModuleCat.{u} 𝕜) (ComplexShape.up ℤ) (Int.ofNat n)) ≅ T :=
      ShortComplex.isoMk (continuousRelativeCyclicCochainComplexXIso 𝕜 A M n)
        (continuousCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M n)
        (continuousCyclicCochainComplexXIso 𝕜 𝕜 M n)
        (by simp [continuousUnitizationShortComplex, continuousRelativeToUnitizationComplexMap, T])
        (by simp [continuousUnitizationShortComplex,
              continuousUnitizationScalarRestrictionComplexMap, T])
    refine (ShortComplex.shortExact_iff_of_iso e).2 (ShortComplex.ShortExact.mk' ?_ ?_ ?_)
    · rw [ShortComplex.moduleCat_exact_iff]
      exact fun φ hφ ↦ ⟨⟨φ, (mem_continuousRelativeCyclicCochains_iff 𝕜 A M).2 hφ⟩, rfl⟩
    · rw [ModuleCat.mono_iff_injective]; exact Subtype.val_injective
    · rw [ModuleCat.epi_iff_surjective]
      exact fun ψ ↦ ⟨continuousUnitizationAugmentationPullback 𝕜 A M n ψ, DFunLike.congr_fun
        (continuousUnitizationScalarRestriction_comp_continuousUnitizationAugmentationPullback
          𝕜 A M n) ψ⟩
  | negSucc _ =>
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      exact fun _ _ ↦ ⟨(PUnit.unit : PUnit.{u + 1}), Subsingleton.elim (_ : PUnit.{u + 1}) _⟩
    · rw [ModuleCat.mono_iff_injective]
      exact fun _ _ _ ↦ Subsingleton.elim (_ : PUnit.{u + 1}) _
    · rw [ModuleCat.epi_iff_surjective]
      exact fun x ↦ ⟨(PUnit.unit : PUnit.{u + 1}), Subsingleton.elim (_ : PUnit.{u + 1}) x⟩

/-- **Direct-sum Euler–Lefschetz additivity on forced unitizations (cochain interval form).** -/
theorem continuousUnitization_lefschetzTraceIcc_eq_add
    (φ₁ : continuousRelativeCyclicCochainComplex 𝕜 A M ⟶
      continuousRelativeCyclicCochainComplex 𝕜 A M)
    (φ₂ : continuousCyclicCochainComplex 𝕜 (Unitization 𝕜 A) M ⟶
      continuousCyclicCochainComplex 𝕜 (Unitization 𝕜 A) M)
    (φ₃ : continuousCyclicCochainComplex 𝕜 𝕜 M ⟶ continuousCyclicCochainComplex 𝕜 𝕜 M)
    (h₁₂ : continuousRelativeToUnitizationComplexMap 𝕜 A M ≫ φ₂ =
      φ₁ ≫ continuousRelativeToUnitizationComplexMap 𝕜 A M)
    (h₂₃ : continuousUnitizationScalarRestrictionComplexMap 𝕜 A M ≫ φ₃ =
      φ₂ ≫ continuousUnitizationScalarRestrictionComplexMap 𝕜 A M)
    (n : ℕ)
    (hfin₂ : ∀ i ≤ n, Module.Finite 𝕜 (continuousCyclicCochains 𝕜 (Unitization 𝕜 A) M i)) :
    CochainComplex.lefschetzTraceIcc (natToIntCochainMap φ₂) 0 (n : ℤ) =
      CochainComplex.lefschetzTraceIcc (natToIntCochainMap φ₁) 0 (n : ℤ) +
        CochainComplex.lefschetzTraceIcc (natToIntCochainMap φ₃) 0 (n : ℤ) := by
  have h₁₂' : (continuousUnitizationShortComplex 𝕜 A M).f ≫ natToIntCochainMap φ₂ =
      natToIntCochainMap φ₁ ≫ (continuousUnitizationShortComplex 𝕜 A M).f :=
    HomologicalComplex.hom_ext _ _ fun i ↦ by cases i with
      | ofNat m => exact HomologicalComplex.congr_hom h₁₂ m
      | negSucc _ => simp [continuousUnitizationShortComplex, natToIntCochainMap]
  have h₂₃' : (continuousUnitizationShortComplex 𝕜 A M).g ≫ natToIntCochainMap φ₃ =
      natToIntCochainMap φ₂ ≫ (continuousUnitizationShortComplex 𝕜 A M).g :=
    HomologicalComplex.hom_ext _ _ fun i ↦ by cases i with
      | ofNat m => exact HomologicalComplex.congr_hom h₂₃ m
      | negSucc _ => simp [continuousUnitizationShortComplex, natToIntCochainMap]
  have hfin₂' : ∀ i ∈ Finset.Icc (0 : ℤ) (n : ℤ),
      Module.Finite 𝕜 ((continuousUnitizationShortComplex 𝕜 A M).X₂.X i) := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    cases i with
    | ofNat m =>
      have := hfin₂ m (Int.ofNat_le.1 hi.2)
      exact Module.Finite.equiv
        (continuousCyclicCochainComplexXIso 𝕜 (Unitization 𝕜 A) M m).symm.toLinearEquiv
    | negSucc _ => omega
  exact CochainComplex.lefschetzTraceIcc_eq_add_of_shortExact
    (continuousUnitizationShortComplex_shortExact 𝕜 A M)
    (natToIntCochainMap φ₁) (natToIntCochainMap φ₂) (natToIntCochainMap φ₃)
    h₁₂' h₂₃' 0 (n : ℤ) (fun _ _ ↦ inferInstance) hfin₂' (fun _ _ ↦ inferInstance)

/-- **Direct-sum Euler–Lefschetz additivity on forced unitizations (reverse-truncated form).** -/
theorem continuousUnitization_lefschetzTraceRange_eq_add
    (φ₁ : continuousRelativeCyclicCochainComplex 𝕜 A M ⟶
      continuousRelativeCyclicCochainComplex 𝕜 A M)
    (φ₂ : continuousCyclicCochainComplex 𝕜 (Unitization 𝕜 A) M ⟶
      continuousCyclicCochainComplex 𝕜 (Unitization 𝕜 A) M)
    (φ₃ : continuousCyclicCochainComplex 𝕜 𝕜 M ⟶ continuousCyclicCochainComplex 𝕜 𝕜 M)
    (h₁₂ : continuousRelativeToUnitizationComplexMap 𝕜 A M ≫ φ₂ =
      φ₁ ≫ continuousRelativeToUnitizationComplexMap 𝕜 A M)
    (h₂₃ : continuousUnitizationScalarRestrictionComplexMap 𝕜 A M ≫ φ₃ =
      φ₂ ≫ continuousUnitizationScalarRestrictionComplexMap 𝕜 A M)
    (n : ℕ)
    (hfin₂ : ∀ i ≤ n, Module.Finite 𝕜 (continuousCyclicCochains 𝕜 (Unitization 𝕜 A) M i)) :
    ChainComplex.lefschetzTraceRange
        (revTruncateCochainMap (natToIntCochainMap φ₂) (n : ℤ)) n =
      ChainComplex.lefschetzTraceRange
          (revTruncateCochainMap (natToIntCochainMap φ₁) (n : ℤ)) n +
        ChainComplex.lefschetzTraceRange
          (revTruncateCochainMap (natToIntCochainMap φ₃) (n : ℤ)) n := by
  have hicc := continuousUnitization_lefschetzTraceIcc_eq_add 𝕜 A M φ₁ φ₂ φ₃ h₁₂ h₂₃ n hfin₂
  have h1 := revTruncate_lefschetzTraceRange_eq_lefschetzTraceIcc (natToIntCochainMap φ₁)
    (a := 0) (b := (n : ℤ)) (Int.natCast_nonneg n)
  have h2 := revTruncate_lefschetzTraceRange_eq_lefschetzTraceIcc (natToIntCochainMap φ₂)
    (a := 0) (b := (n : ℤ)) (Int.natCast_nonneg n)
  have h3 := revTruncate_lefschetzTraceRange_eq_lefschetzTraceIcc (natToIntCochainMap φ₃)
    (a := 0) (b := (n : ℤ)) (Int.natCast_nonneg n)
  simp only [sub_zero, Int.toNat_natCast] at h1 h2 h3
  have hu : (((n : ℤ).negOnePow : ℤ) : 𝕜) ≠ 0 := by
    rw [Int.cast_negOnePow_natCast]; exact pow_ne_zero n (by norm_num)
  exact mul_left_cancel₀ hu (by rw [mul_add, h1, h2, h3, hicc])

end UnitizationShortExact

section QuasiIsoInvariance

variable {k : Type u} [Field k]

private lemma trace_homologyMap_eq_of_quasiIsoAt
    {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{v} k) c}
    {f : K ⟶ L} {φ : K ⟶ K} {ψ : L ⟶ L}
    (hcomm : Homotopy (φ ≫ f) (f ≫ ψ)) (i : ι) [QuasiIsoAt f i] :
    LinearMap.trace k (K.homology i) (HomologicalComplex.homologyMap φ i).hom =
      LinearMap.trace k (L.homology i) (HomologicalComplex.homologyMap ψ i).hom := by
  have : IsIso (HomologicalComplex.homologyMap f i) :=
    (quasiIsoAt_iff_isIso_homologyMap f i).1 inferInstance
  let e : K.homology i ≅ L.homology i := asIso (HomologicalComplex.homologyMap f i)
  have hhom : HomologicalComplex.homologyMap φ i ≫ e.hom =
      e.hom ≫ HomologicalComplex.homologyMap ψ i := by
    simpa only [HomologicalComplex.homologyMap_comp, e, asIso_hom] using hcomm.homologyMap_eq i
  have hconj : (HomologicalComplex.homologyMap ψ i).hom =
      e.toLinearEquiv.conj (HomologicalComplex.homologyMap φ i).hom := by
    ext y
    have h1 := ConcreteCategory.congr_hom hhom (e.inv y)
    have h2 : e.hom (e.inv y) = y := ConcreteCategory.congr_hom e.inv_hom_id y
    simpa [LinearEquiv.conj_apply, h2] using h1.symm
  rw [hconj, LinearMap.trace_conj']

/-- **Quasi-isomorphism invariance of the interval Lefschetz trace over a field.** -/
theorem lefschetzTraceIcc_quasiIso_invariance
    {K L : CochainComplex (ModuleCat.{v} k) ℤ} (f : K ⟶ L) (φ : K ⟶ K) (ψ : L ⟶ L)
    {a b : ℤ} (hab : a ≤ b)
    (hf : ∀ i ∈ Finset.Icc a b, QuasiIsoAt f i)
    (hfinK : ∀ i ∈ Finset.Icc a b, Module.Finite k (K.X i))
    (hfinL : ∀ i ∈ Finset.Icc a b, Module.Finite k (L.X i))
    (haK : K.d (a - 1) a = 0) (hbK : K.d b (b + 1) = 0)
    (haL : L.d (a - 1) a = 0) (hbL : L.d b (b + 1) = 0)
    (hcomm : Homotopy (φ ≫ f) (f ≫ ψ)) :
    CochainComplex.lefschetzTraceIcc φ a b = CochainComplex.lefschetzTraceIcc ψ a b := by
  rw [CochainComplex.lefschetzTraceIcc_eq_sum_trace_homologyMap φ hab hfinK haK hbK,
    CochainComplex.lefschetzTraceIcc_eq_sum_trace_homologyMap ψ hab hfinL haL hbL]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := hf i hi; rw [trace_homologyMap_eq_of_quasiIsoAt hcomm i]

/-- Specialization of `lefschetzTraceIcc_quasiIso_invariance` to a global `[QuasiIso f]`. -/
theorem lefschetzTraceIcc_quasiIso_invariance_of_quasiIso
    {K L : CochainComplex (ModuleCat.{v} k) ℤ} (f : K ⟶ L) [QuasiIso f] (φ : K ⟶ K) (ψ : L ⟶ L)
    {a b : ℤ} (hab : a ≤ b)
    (hfinK : ∀ i ∈ Finset.Icc a b, Module.Finite k (K.X i))
    (hfinL : ∀ i ∈ Finset.Icc a b, Module.Finite k (L.X i))
    (haK : K.d (a - 1) a = 0) (hbK : K.d b (b + 1) = 0)
    (haL : L.d (a - 1) a = 0) (hbL : L.d b (b + 1) = 0)
    (hcomm : Homotopy (φ ≫ f) (f ≫ ψ)) :
    CochainComplex.lefschetzTraceIcc φ a b = CochainComplex.lefschetzTraceIcc ψ a b :=
  lefschetzTraceIcc_quasiIso_invariance f φ ψ hab (fun _ _ ↦ inferInstance)
    hfinK hfinL haK hbK haL hbL hcomm

/-- Specialization of `lefschetzTraceIcc_quasiIso_invariance` to strictly commuting maps. -/
theorem lefschetzTraceIcc_quasiIso_invariance_of_eq
    {K L : CochainComplex (ModuleCat.{v} k) ℤ} (f : K ⟶ L) (φ : K ⟶ K) (ψ : L ⟶ L)
    {a b : ℤ} (hab : a ≤ b)
    (hf : ∀ i ∈ Finset.Icc a b, QuasiIsoAt f i)
    (hfinK : ∀ i ∈ Finset.Icc a b, Module.Finite k (K.X i))
    (hfinL : ∀ i ∈ Finset.Icc a b, Module.Finite k (L.X i))
    (haK : K.d (a - 1) a = 0) (hbK : K.d b (b + 1) = 0)
    (haL : L.d (a - 1) a = 0) (hbL : L.d b (b + 1) = 0)
    (hcomm : φ ≫ f = f ≫ ψ) :
    CochainComplex.lefschetzTraceIcc φ a b = CochainComplex.lefschetzTraceIcc ψ a b :=
  lefschetzTraceIcc_quasiIso_invariance f φ ψ hab hf hfinK hfinL haK hbK haL hbL
    (Homotopy.ofEq hcomm)

/-- **Quasi-isomorphism invariance of the truncated chain Lefschetz trace over a field.** -/
theorem lefschetzTraceRange_quasiIso_invariance
    {K L : ChainComplex (ModuleCat.{v} k) ℕ} (f : K ⟶ L) (φ : K ⟶ K) (ψ : L ⟶ L)
    {n : ℕ}
    (hf : ∀ i ≤ n, QuasiIsoAt f i)
    (hfinK : ∀ i ≤ n, Module.Finite k (K.X i))
    (hfinL : ∀ i ≤ n, Module.Finite k (L.X i))
    (hnK : K.d (n + 1) n = 0) (hnL : L.d (n + 1) n = 0)
    (hcomm : Homotopy (φ ≫ f) (f ≫ ψ)) :
    ChainComplex.lefschetzTraceRange φ n = ChainComplex.lefschetzTraceRange ψ n := by
  rw [ChainComplex.lefschetzTraceRange_eq_sum_trace_homologyMap φ hfinK hnK,
    ChainComplex.lefschetzTraceRange_eq_sum_trace_homologyMap ψ hfinL hnL]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := hf i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [trace_homologyMap_eq_of_quasiIsoAt hcomm i]

end QuasiIsoInvariance

/-! ### Section 5: Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- **Nontrivial witness for `idempotentChern_zeroCocycle_pairing`.** Over `ℝ` with `ι = Fin 2`,
a rank-1 projection `e`, swap involution `u`, and identity trace satisfy `u * e * u⁻¹ ≠ e` with
equal nonzero pairing `1`. -/
theorem exists_nontrivial_idempotentChern_zeroCocycle_pairing_witness :
    ∃ (e : Matrix (Fin 2) (Fin 2) ℝ) (he : IsIdempotentElem e)
      (u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      (hue : IsIdempotentElem
        ((u : Matrix (Fin 2) (Fin 2) ℝ) * e * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)))
      (c : TauCeti.continuousCyclicCohomology ℝ ℝ ℝ 0),
      ((u : Matrix (Fin 2) (Fin 2) ℝ) * e * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) ≠ e) ∧
      continuousZeroPairing ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ e he
        (TauCeti.continuousCyclicCohomology.matrixExtension ℝ ℝ ℝ (Fin 2) 0 c) = 1 ∧
      continuousZeroPairing ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ
        ((u : Matrix (Fin 2) (Fin 2) ℝ) * e * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) hue
        (TauCeti.continuousCyclicCohomology.matrixExtension ℝ ℝ ℝ (Fin 2) 0 c) = 1 := by
  let e : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have he : IsIdempotentElem e := by simp [IsIdempotentElem, e, Matrix.single_mul_single_same]
  let s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1
  have hs : s * s = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [s, Matrix.mul_apply]
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨s, s, hs, hs⟩
  have hconj :
      (u : Matrix (Fin 2) (Fin 2) ℝ) * e * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.single 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, s, e, Matrix.mul_apply, Matrix.single_apply]
  have hue : IsIdempotentElem
      ((u : Matrix (Fin 2) (Fin 2) ℝ) * e * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hconj]; simp [IsIdempotentElem, Matrix.single_mul_single_same]
  have hne : (u : Matrix (Fin 2) (Fin 2) ℝ) * e * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) ≠ e := by
    intro h
    have h00 := congrFun (congrFun (hconj.symm.trans h) 0) 0
    simp [e] at h00
  let τ : continuousTraces ℝ ℝ ℝ := ⟨ContinuousLinearMap.id ℝ ℝ, fun x y ↦ mul_comm x y⟩
  let c : TauCeti.continuousCyclicCohomology ℝ ℝ ℝ 0 :=
    continuousTraceEquivDegreeZeroCohomology ℝ ℝ ℝ τ
  have hpair := idempotentChern_zeroCocycle_pairing ℝ ℝ ℝ e he u hue c
  have hval : continuousZeroPairing ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ e he
      (TauCeti.continuousCyclicCohomology.matrixExtension ℝ ℝ ℝ (Fin 2) 0 c) = 1 := by
    rw [hpair.1]
    have hsymm : (continuousTrace_eq_degreeZeroCocycle ℝ ℝ ℝ).symm
        ((TauCeti.continuousCyclicCohomology.zeroEquiv ℝ ℝ ℝ).symm c) = τ := by simp [c]
    rw [hsymm]; simp [τ, e, Matrix.single_apply]
  exact ⟨e, he, u, hue, c, hne, hval, hpair.2.trans hval⟩

private def witnessComplexK (k : Type u) [Field k] : CochainComplex (ModuleCat.{u} k) ℤ where
  X i := match i with
    | Int.ofNat 0 => ModuleCat.of k (k × k)
    | Int.ofNat 1 => ModuleCat.of k k
    | _ => ModuleCat.of k PUnit.{u + 1}
  d i j := match i, j with
    | Int.ofNat 0, Int.ofNat 1 => ModuleCat.ofHom (LinearMap.snd k k k)
    | _, _ => 0
  shape i j hij := by
    rcases i with (_ | _ | _) | _ <;> rcases j with (_ | _ | _) | _ <;>
      first | rfl | exact absurd rfl hij
  d_comp_d' i j k _ _ := by
    rcases i with (_ | _ | _) | _ <;> rcases j with (_ | _ | _) | _ <;>
      rcases k with (_ | _ | _) | _ <;> first | exact comp_zero | exact zero_comp

private def witnessComplexL (k : Type u) [Field k] : CochainComplex (ModuleCat.{u} k) ℤ where
  X i := match i with | Int.ofNat 0 => ModuleCat.of k k | _ => ModuleCat.of k PUnit.{u + 1}
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def witnessMapF (k : Type u) [Field k] : witnessComplexK k ⟶ witnessComplexL k where
  f i := match i with | Int.ofNat 0 => ModuleCat.ofHom (LinearMap.fst k k k) | _ => 0
  comm' i j _ := by
    rcases i with (_ | _ | _) | _ <;> rcases j with (_ | _ | _) | _ <;>
      first | exact comp_zero.trans zero_comp.symm | exact comp_zero.trans comp_zero.symm

private def witnessMapG (k : Type u) [Field k] : witnessComplexL k ⟶ witnessComplexK k where
  f i := match i with | Int.ofNat 0 => ModuleCat.ofHom (LinearMap.inl k k k) | _ => 0
  comm' i j _ := by
    rcases i with (_ | _ | _) | _ <;> rcases j with (_ | _ | _) | _ <;>
      first
      | exact comp_zero.trans zero_comp.symm
      | (apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl)

private def witnessHom (k : Type u) [Field k] :
    ∀ i j : ℤ, (witnessComplexK k).X i ⟶ (witnessComplexK k).X j := fun i j ↦
  match i, j with | Int.ofNat 1, Int.ofNat 0 => -ModuleCat.ofHom (LinearMap.inr k k k) | _, _ => 0

private def witnessHomotopyEquiv (k : Type u) [Field k] :
    HomotopyEquiv (witnessComplexK k) (witnessComplexL k) where
  hom := witnessMapF k
  inv := witnessMapG k
  homotopyHomInvId :=
    { hom := witnessHom k
      zero := fun i j hij ↦ by
        rcases i with (_ | _ | _) | _ <;> rcases j with (_ | _ | _) | _ <;>
          first | rfl | exact absurd rfl hij
      comm := fun i ↦ by
        by_cases h0 : i = 0
        · subst h0
          rw [dNext_eq (witnessHom k) (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
            prevD_eq (witnessHom k) (show (ComplexShape.up ℤ).Rel (-1) 0 from by decide),
            show (witnessComplexK k).d (-1) 0 = 0 from rfl, comp_zero, add_zero]
          apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, y⟩
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add,
            ModuleCat.hom_comp, ModuleCat.hom_id]
          change (x, (0 : k)) = -((0 : k), y) + (x, y)
          ext <;> simp
        · by_cases h1 : i = 1
          · subst h1
            rw [dNext_eq (witnessHom k) (show (ComplexShape.up ℤ).Rel 1 2 from rfl),
              prevD_eq (witnessHom k) (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
              show (witnessComplexK k).d 1 2 = 0 from rfl, zero_comp, zero_add]
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
            simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add,
              ModuleCat.hom_comp, ModuleCat.hom_id]
            change (0 : k) = (-((0 : k), (y : k))).2 + (y : k)
            rw [Prod.snd_neg, neg_add_cancel]; rfl
          · have : Subsingleton ((witnessComplexK k).X i) := by
              rcases i with (_ | _ | _) | _
              · exact absurd rfl h0
              · exact absurd rfl h1
              · exact inferInstanceAs (Subsingleton PUnit.{u + 1})
              · exact inferInstanceAs (Subsingleton PUnit.{u + 1})
            exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _ }
  homotopyInvHomId := Homotopy.ofEq <| HomologicalComplex.hom_ext _ _ fun i ↦ by
    rcases i with (_ | _) | _
    · exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
    · exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        (Subsingleton.elim _ _ : _ = (_ : PUnit.{u + 1}))
    · exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
        (Subsingleton.elim _ _ : _ = (_ : PUnit.{u + 1}))

/-- **Nontrivial witness for `lefschetzTraceIcc_quasiIso_invariance`.** Over `ℝ`, exhibits a
non-isomorphic quasi-isomorphism `f : K ⟶ L` with unequal term dimensions and commuting
endomorphisms whose interval Lefschetz traces on `[0, 1]` agree and equal `2 ≠ 0`. -/
theorem exists_nontrivial_lefschetzTraceIcc_quasiIso_invariance_witness :
    ∃ (K L : CochainComplex (ModuleCat.{0} ℝ) ℤ) (f : K ⟶ L) (φ : K ⟶ K) (ψ : L ⟶ L),
      QuasiIso f ∧ ¬ IsIso f ∧
      Module.finrank ℝ (K.X 0) = 2 ∧ Module.finrank ℝ (K.X 1) = 1 ∧
      Module.finrank ℝ (L.X 0) = 1 ∧ Module.finrank ℝ (L.X 1) = 0 ∧
      φ ≫ f = f ≫ ψ ∧
      CochainComplex.lefschetzTraceIcc φ 0 1 = 2 ∧
      CochainComplex.lefschetzTraceIcc ψ 0 1 = 2 := by
  let K := witnessComplexK ℝ; let L := witnessComplexL ℝ; let f : K ⟶ L := witnessMapF ℝ
  let φ : K ⟶ K := (2 : ℝ) • 𝟙 K; let ψ : L ⟶ L := (2 : ℝ) • 𝟙 L
  have hqi : QuasiIso f := (witnessHomotopyEquiv ℝ).quasiIso_hom
  have hK0 : Module.finrank ℝ (K.X 0) = 2 := by
    change Module.finrank ℝ (ℝ × ℝ) = 2; rw [Module.finrank_prod, Module.finrank_self]
  have hK1 : Module.finrank ℝ (K.X 1) = 1 := Module.finrank_self ℝ
  have hL0 : Module.finrank ℝ (L.X 0) = 1 := Module.finrank_self ℝ
  have hL1 : Module.finrank ℝ (L.X 1) = 0 := by
    change Module.finrank ℝ PUnit = 0; exact Module.finrank_zero_of_subsingleton
  have hnotIso : ¬ IsIso f := fun _ ↦ by
    have : IsIso (f.f 0) := inferInstance
    have hdim : Module.finrank ℝ (K.X 0) = Module.finrank ℝ (L.X 0) :=
      (asIso (f.f 0)).toLinearEquiv.finrank_eq
    omega
  have hcomm : φ ≫ f = f ≫ ψ := by simp [φ, ψ]
  have hfinK : ∀ i ∈ Finset.Icc (0 : ℤ) 1, Module.Finite ℝ (K.X i) := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))
    · exact inferInstanceAs (Module.Finite ℝ ℝ)
  have hfinL : ∀ i ∈ Finset.Icc (0 : ℤ) 1, Module.Finite ℝ (L.X i) := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact inferInstanceAs (Module.Finite ℝ ℝ)
    · exact inferInstanceAs (Module.Finite ℝ PUnit)
  have htraceL : CochainComplex.lefschetzTraceIcc ψ 0 1 = 2 := by
    rw [show ψ = (2 : ℝ) • 𝟙 L from rfl, CochainComplex.lefschetzTraceIcc_smul,
      CochainComplex.lefschetzTraceIcc_id L 0 1 (fun _ _ ↦ inferInstance) hfinL,
      show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1),
      hL0, hL1]; norm_num
  have htraceK : CochainComplex.lefschetzTraceIcc φ 0 1 = 2 := by
    rw [lefschetzTraceIcc_quasiIso_invariance_of_eq f φ ψ (by decide)
      (fun _ _ ↦ inferInstance) hfinK hfinL rfl rfl rfl rfl hcomm, htraceL]
  exact ⟨K, L, f, φ, ψ, hqi, hnotIso, hK0, hK1, hL0, hL1, hcomm, htraceK, htraceL⟩

end NonVacuityWitnesses

end RingTheory.ContinuousCyclicInterop
