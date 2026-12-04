module

public import PaperLib.Algebra.Homology.CocyclicComplex
public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.RingTheory.CyclicCohomology.Continuous.Relative
import Mathlib.Topology.Instances.Matrix

/-!
# Continuous Cyclic Cohomology and Abstract Cocyclic Cochain Complexes

This module bridges the concrete continuous cyclic cochain operators on topological algebras in
`TauCeti.RingTheory.CyclicCohomology.Continuous.*` with the abstract cocyclic cochain complex
framework `Homology.CocyclicCochainComplex` in `PaperLib.Algebra.Homology.CocyclicComplex`.
All constructions and theorems are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RingTheory.ContinuousCyclicInterop.continuousHochschildCoface`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.continuousCyclicToCocyclicComplex`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.continuousCyclicCochainsBridgeEquiv`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.continuousCyclicComplexIso`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.continuousCyclicCohomologyEquiv`: continuous
  Hochschild coface operators, the cocyclic cochain complex of jointly continuous multilinear
  cochains, and the categorical and cohomological identifications with
  `TauCeti.continuousCyclicCochainComplex` and `TauCeti.continuousCyclicCohomology`.
- `PaperLib.RingTheory.ContinuousCyclicInterop.continuousCyclicExtraDegeneracy`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.continuousBarCochainComplex`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.continuousBarCochainComplexContraction`: unital
  extra degeneracy via unit insertion, the continuous bar cochain complex, and its contracting
  homotopy.
- `PaperLib.RingTheory.ContinuousCyclicInterop.unitizationCyclicReducedSplitEquiv`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.continuousUnitizationCyclicCohomologySplitEquiv`:
  algebraic and topological direct-sum splittings for the continuous cyclic cochains and cohomology
  of a forced unitization.

## Main results

- Connes cyclic bicomplex laws and row exactness in `PaperLib.RingTheory.ContinuousCyclicInterop`:
  `one_sub_continuousCyclicOperator_comp_hochschildCoboundary`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.hochschildCoboundary_comp_continuousCyclicNorm`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.cyclicNorm_hochschildBar_intertwine`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.range_continuousCyclicNorm`,
  `range_continuousCyclicNorm_eq_ker_one_sub_cyclicOperator`, and
  `range_one_sub_continuousCyclicOperator_eq_ker_cyclicNorm`.
- `PaperLib.RingTheory.ContinuousCyclicInterop.isZero_homology_continuousBarCochainComplex`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.exactAt_continuousBarCochainComplex`,
  `PaperLib.RingTheory.ContinuousCyclicInterop.extraDegeneracy_acyclic_barContraction`:
  mixed-complex identities for `TauCeti.continuousConnesB` and acyclicity of the continuous bar
  complex.
- `unitizationCyclicReducedSplitEquiv_cyclicCoboundary`: compatibility of the forced-unitization
  cochain splitting with the cyclic coboundary.
-/

public section

noncomputable section

namespace PaperLib.RingTheory.ContinuousCyclicInterop

open CategoryTheory

/-! ### 1. Continuous Hochschild cofaces and the cocyclic cochain complex -/

section Coface

variable (R A M : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M] [ContinuousAdd M]
  [ContinuousConstSMul R M]

/-- The `i`-th Hochschild coface operator on jointly continuous multilinear cochains, sending
`φ : Aⁿ⁺¹ → M` to `a ↦ φ (dᵢ a)`. -/
def continuousHochschildCoface {n : ℕ} (i : Fin (n + 2)) :
    ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M →ₗ[R]
      ContinuousMultilinearMap R (fun _ : Fin (n + 2) ↦ A) M where
  toFun φ := ⟨TauCeti.hochschildCoface R A M i φ.toMultilinearMap,
    φ.continuous_hochschildCoface i⟩
  map_add' _ _ := ContinuousMultilinearMap.toMultilinearMap_injective (map_add _ _ _)
  map_smul' _ _ := ContinuousMultilinearMap.toMultilinearMap_injective (map_smul _ _ _)

/-- Forgetting continuity turns a continuous Hochschild coface into the algebraic coface. -/
@[simp]
theorem toMultilinearMap_continuousHochschildCoface {n : ℕ} (i : Fin (n + 2))
    (φ : ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M) :
    (continuousHochschildCoface R A M i φ).toMultilinearMap =
      TauCeti.hochschildCoface R A M i φ.toMultilinearMap := by
  rfl

/-- Evaluation of the `i`-th continuous Hochschild coface agrees with precomposition by the
`i`-th Hochschild face. -/
@[simp]
theorem continuousHochschildCoface_apply {n : ℕ} (i : Fin (n + 2))
    (φ : ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M) (a : Fin (n + 2) → A) :
    continuousHochschildCoface R A M i φ a = φ (TauCeti.hochschildFace i a) :=
  TauCeti.hochschildCoface_apply R A M i φ.toMultilinearMap a

end Coface

section CofaceSums

variable (R A M : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]

/-- The alternating sum of all continuous Hochschild cofaces equals the continuous Hochschild
coboundary. -/
theorem sum_continuousHochschildCoface_eq_continuousHochschildCoboundary (n : ℕ) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • continuousHochschildCoface R A M i =
      TauCeti.continuousHochschildCoboundary R A M n := by
  ext φ a
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_apply, smul_apply,
    continuousHochschildCoface_apply, TauCeti.continuousHochschildCoboundary_apply,
    TauCeti.hochschildCoboundary_apply]
  rfl

/-- The alternating sum of the first `n + 1` continuous Hochschild cofaces equals the continuous
bar coboundary. -/
theorem sum_continuousHochschildCoface_eq_continuousBarCoboundary (n : ℕ) :
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • continuousHochschildCoface R A M i.castSucc =
      TauCeti.continuousBarCoboundary R A M n := by
  ext φ a
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_apply, smul_apply,
    continuousHochschildCoface_apply, TauCeti.hochschildFace_castSucc,
    TauCeti.continuousBarCoboundary_apply, TauCeti.barCoboundary_apply]
  rfl

end CofaceSums

section CocyclicBridge

variable (R A M : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]

omit [IsScalarTower R A A] [SMulCommClass R A A] [ContinuousMul A] in
private theorem toMultilinearMap_continuousCyclicOperator_pow (n k : ℕ)
    (φ : ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M) :
    ((TauCeti.continuousCyclicOperator R A M n ^ k) φ).toMultilinearMap =
      (TauCeti.cyclicOperator R A M n ^ k) φ.toMultilinearMap := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      TauCeti.toMultilinearMap_continuousCyclicOperator, ih]

/-- The abstract cocyclic cochain complex formed by jointly continuous multilinear cochains on a
topological associative `R`-algebra `A` with coefficients in a topological `R`-module `M`. -/
@[expose, reducible]
def continuousCyclicToCocyclicComplex : Homology.CocyclicCochainComplex R where
  cochain n := ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M
  addCommGroup _ := inferInstance
  module _ := inferInstance
  coface _ i := continuousHochschildCoface R A M i
  cyclicOp n := TauCeti.continuousCyclicOperator R A M n
  coface_comp_coface {n i j} hij := by
    ext φ a
    simp only [LinearMap.comp_apply, continuousHochschildCoface_apply,
      TauCeti.hochschildFace_hochschildFace hij]
  cyclicOp_pow n := by
    refine LinearMap.ext fun φ ↦ ContinuousMultilinearMap.toMultilinearMap_injective ?_
    rw [toMultilinearMap_continuousCyclicOperator_pow, TauCeti.cyclicOperator_pow_eq_one]
    rfl
  cyclicOp_coface_zero n := by
    refine LinearMap.ext fun φ ↦ ContinuousMultilinearMap.toMultilinearMap_injective ?_
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply,
      TauCeti.toMultilinearMap_continuousCyclicOperator,
      toMultilinearMap_continuousHochschildCoface,
      ContinuousMultilinearMap.toMultilinearMap_smul] using
      TauCeti.cyclicOperator_hochschildCoface_zero φ.toMultilinearMap
  cyclicOp_coface_succ n i := by
    refine LinearMap.ext fun φ ↦ ContinuousMultilinearMap.toMultilinearMap_injective ?_
    have hneg :
        (-(continuousHochschildCoface R A M i.castSucc
            (TauCeti.continuousCyclicOperator R A M n φ))).toMultilinearMap =
          -(continuousHochschildCoface R A M i.castSucc
            (TauCeti.continuousCyclicOperator R A M n φ)).toMultilinearMap := by
      ext a
      rfl
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, hneg,
      TauCeti.toMultilinearMap_continuousCyclicOperator,
      toMultilinearMap_continuousHochschildCoface,
      toMultilinearMap_continuousHochschildCoface,
      TauCeti.toMultilinearMap_continuousCyclicOperator]
    exact TauCeti.cyclicOperator_hochschildCoface_succ i φ.toMultilinearMap

/-- The degree-`n` cochain module of `continuousCyclicToCocyclicComplex` is the space of jointly
continuous `(n + 1)`-multilinear maps. -/
theorem continuousCyclicToCocyclicComplex_cochain (n : ℕ) :
    (continuousCyclicToCocyclicComplex R A M).cochain n =
      ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M := by
  rfl

/-- The cofaces of `continuousCyclicToCocyclicComplex` are the continuous Hochschild cofaces. -/
@[simp]
theorem continuousCyclicToCocyclicComplex_coface (n : ℕ) (i : Fin (n + 2)) :
    (continuousCyclicToCocyclicComplex R A M).coface n i =
      continuousHochschildCoface R A M i := by
  rfl

/-- The cyclic operator of `continuousCyclicToCocyclicComplex` is
`TauCeti.continuousCyclicOperator`. -/
@[simp]
theorem continuousCyclicToCocyclicComplex_cyclicOp (n : ℕ) :
    (continuousCyclicToCocyclicComplex R A M).cyclicOp n =
      TauCeti.continuousCyclicOperator R A M n := by
  rfl

/-- The coboundary of `continuousCyclicToCocyclicComplex` agrees with
`TauCeti.continuousHochschildCoboundary`. -/
@[simp]
theorem continuousCyclicToCocyclicComplex_coboundary (n : ℕ) :
    (continuousCyclicToCocyclicComplex R A M).coboundary n =
      TauCeti.continuousHochschildCoboundary R A M n := by
  rw [Homology.CocyclicCochainComplex.coboundary_def]
  exact sum_continuousHochschildCoface_eq_continuousHochschildCoboundary R A M n

/-- The bar coboundary of `continuousCyclicToCocyclicComplex` agrees with
`TauCeti.continuousBarCoboundary`. -/
@[simp]
theorem continuousCyclicToCocyclicComplex_barCoboundary (n : ℕ) :
    (continuousCyclicToCocyclicComplex R A M).barCoboundary n =
      TauCeti.continuousBarCoboundary R A M n := by
  rw [Homology.CocyclicCochainComplex.barCoboundary_def]
  exact sum_continuousHochschildCoface_eq_continuousBarCoboundary R A M n

/-- The cyclic norm of `continuousCyclicToCocyclicComplex` agrees with
`TauCeti.continuousCyclicNorm`. -/
@[simp]
theorem continuousCyclicToCocyclicComplex_cyclicNorm (n : ℕ) :
    (continuousCyclicToCocyclicComplex R A M).cyclicNorm n =
      TauCeti.continuousCyclicNorm R A M n := by
  refine LinearMap.ext fun φ ↦ ContinuousMultilinearMap.toMultilinearMap_injective ?_
  rw [Homology.CocyclicCochainComplex.cyclicNorm_apply,
    TauCeti.toMultilinearMap_continuousCyclicNorm, TauCeti.cyclicNorm_def,
    LinearMap.sum_apply]
  change (ContinuousMultilinearMap.toMultilinearMapLinear (R' := R)
    (∑ k ∈ Finset.range (n + 1), (TauCeti.continuousCyclicOperator R A M n ^ k) φ)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact toMultilinearMap_continuousCyclicOperator_pow R A M n k φ

/-- The cyclic cochain submodule of `continuousCyclicToCocyclicComplex` equals
`TauCeti.continuousCyclicCochains`. -/
@[simp]
theorem continuousCyclicToCocyclicComplex_cyclicCochains (n : ℕ) :
    (continuousCyclicToCocyclicComplex R A M).cyclicCochains n =
      TauCeti.continuousCyclicCochains R A M n := by
  ext φ
  rw [Homology.CocyclicCochainComplex.mem_cyclicCochains_iff,
    TauCeti.mem_continuousCyclicCochains_iff,
    TauCeti.mem_cyclicCochains_iff_cyclicOperator_apply_eq_self,
    ← ContinuousMultilinearMap.toMultilinearMap_injective.eq_iff,
    continuousCyclicToCocyclicComplex_cyclicOp,
    TauCeti.toMultilinearMap_continuousCyclicOperator]

/-- Canonical linear equivalence identifying the abstract cyclic cochains of
`continuousCyclicToCocyclicComplex` with `TauCeti.continuousCyclicCochains`. -/
def continuousCyclicCochainsBridgeEquiv (n : ℕ) :
    (continuousCyclicToCocyclicComplex R A M).cyclicCochains n ≃ₗ[R]
      TauCeti.continuousCyclicCochains R A M n :=
  LinearEquiv.ofEq _ _ (continuousCyclicToCocyclicComplex_cyclicCochains R A M n)

/-- Applying `continuousCyclicCochainsBridgeEquiv` preserves the underlying continuous
multilinear map. -/
@[simp]
theorem coe_continuousCyclicCochainsBridgeEquiv (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex R A M).cyclicCochains n) :
    (continuousCyclicCochainsBridgeEquiv R A M n φ :
        ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M) =
      φ.1 := by
  rfl

/-- Applying the inverse of `continuousCyclicCochainsBridgeEquiv` preserves the underlying
continuous multilinear map. -/
@[simp]
theorem coe_continuousCyclicCochainsBridgeEquiv_symm (n : ℕ)
    (φ : TauCeti.continuousCyclicCochains R A M n) :
    ((continuousCyclicCochainsBridgeEquiv R A M n).symm φ :
        ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M) =
      φ.1 := by
  rfl

/-- The underlying multilinear map of the abstract cyclic coboundary is the continuous
Hochschild coboundary. -/
@[simp]
theorem coe_continuousCyclicToCocyclicComplex_cyclicCoboundary (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex R A M).cyclicCochains n) :
    ((continuousCyclicToCocyclicComplex R A M).cyclicCoboundary n φ :
        ContinuousMultilinearMap R (fun _ : Fin (n + 2) ↦ A) M) =
      TauCeti.continuousHochschildCoboundary R A M n φ.1 := by
  rw [Homology.CocyclicCochainComplex.coe_cyclicCoboundary_apply,
    continuousCyclicToCocyclicComplex_coboundary]

/-- The cochain bridge equivalence intertwines the abstract cyclic coboundary with
`TauCeti.continuousCyclicHochschildCoboundary`. -/
@[simp]
theorem continuousCyclicCochainsBridgeEquiv_cyclicCoboundary (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex R A M).cyclicCochains n) :
    continuousCyclicCochainsBridgeEquiv R A M (n + 1)
        ((continuousCyclicToCocyclicComplex R A M).cyclicCoboundary n φ) =
      TauCeti.continuousCyclicHochschildCoboundary R A M n
        (continuousCyclicCochainsBridgeEquiv R A M n φ) := by
  apply Subtype.ext
  rw [coe_continuousCyclicCochainsBridgeEquiv,
    coe_continuousCyclicToCocyclicComplex_cyclicCoboundary,
    TauCeti.coe_continuousCyclicHochschildCoboundary,
    coe_continuousCyclicCochainsBridgeEquiv]

end CocyclicBridge

section ComplexAndCohomologyBridge

variable (𝕜 A M : Type*) [NormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

/-- Isomorphism in `CochainComplex (ModuleCat 𝕜) ℕ` between the abstract cyclic cochain complex
of `continuousCyclicToCocyclicComplex` and `TauCeti.continuousCyclicCochainComplex`. -/
def continuousCyclicComplexIso :
    (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplex ≅
      TauCeti.continuousCyclicCochainComplex 𝕜 A M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso n ≪≫
        (continuousCyclicCochainsBridgeEquiv 𝕜 A M n).toModuleIso ≪≫
        (TauCeti.continuousCyclicCochainComplexXIso 𝕜 A M n).symm)
    (by
      rintro n _ rfl
      refine (cancel_mono (TauCeti.continuousCyclicCochainComplexXIso 𝕜 A M (n + 1)).hom).1 ?_
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        TauCeti.continuousCyclicCochainComplex_d, Iso.inv_hom_id_assoc]
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
      have h1 := Homology.CocyclicCochainComplex.cyclicComplex_d_apply
        (continuousCyclicToCocyclicComplex 𝕜 A M) n φ
      change TauCeti.continuousCyclicHochschildCoboundary 𝕜 A M n
          (continuousCyclicCochainsBridgeEquiv 𝕜 A M n
            (((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso n).hom φ)) =
        continuousCyclicCochainsBridgeEquiv 𝕜 A M (n + 1)
          (((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso (n + 1)).hom
            ((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplex.d n (n + 1) φ))
      rw [h1, continuousCyclicCochainsBridgeEquiv_cyclicCoboundary])

/-- On each degree, `continuousCyclicComplexIso` acts by `continuousCyclicCochainsBridgeEquiv`. -/
@[simp]
theorem continuousCyclicComplexIso_hom_f_apply (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicCochains n) :
    (TauCeti.continuousCyclicCochainComplexXIso 𝕜 A M n).hom
        ((continuousCyclicComplexIso 𝕜 A M).hom.f n
          (((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso n).inv φ)) =
      continuousCyclicCochainsBridgeEquiv 𝕜 A M n φ := by
  simp [continuousCyclicComplexIso]

end ComplexAndCohomologyBridge

section UnitalCohomologyBridge

variable (𝕜 A M : Type*) [NormedField 𝕜] [Ring A] [Algebra 𝕜 A]
  [TopologicalSpace A] [ContinuousMul A] [AddCommGroup M] [Module 𝕜 M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul 𝕜 M]

/-- Linear equivalence identifying the abstract cyclic cohomology of
`continuousCyclicToCocyclicComplex` with `TauCeti.continuousCyclicCohomology`. -/
def continuousCyclicCohomologyEquiv (n : ℕ) :
    (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicCohomology n ≃ₗ[𝕜]
      TauCeti.continuousCyclicCohomology 𝕜 A M n :=
  (((HomologicalComplex.homologyFunctor (ModuleCat 𝕜) (ComplexShape.up ℕ) n).mapIso
      (continuousCyclicComplexIso 𝕜 A M)).toLinearEquiv).trans
    (TauCeti.continuousCyclicCohomology.homologyEquiv 𝕜 A M n).symm

/-- On cocycle classes, `continuousCyclicCohomologyEquiv` sends the abstract class of a cyclic
cocycle to its class in `TauCeti.continuousCyclicCohomology`. -/
@[simp]
theorem continuousCyclicCohomologyEquiv_mk (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicCocycles n) :
    continuousCyclicCohomologyEquiv 𝕜 A M n
        (Homology.CocyclicCochainComplex.cyclicCohomology.mk
          (continuousCyclicToCocyclicComplex 𝕜 A M) n φ) =
      TauCeti.continuousCyclicCohomology.mk 𝕜 A M n
        ⟨continuousCyclicCochainsBridgeEquiv 𝕜 A M n φ.1, by
          rw [TauCeti.mem_continuousCyclicCocycles_iff,
            ← continuousCyclicCochainsBridgeEquiv_cyclicCoboundary]
          have h' : (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicCoboundary n φ.1 = 0 :=
            Subtype.ext (by
              rw [Homology.CocyclicCochainComplex.coe_cyclicCoboundary_apply,
                Homology.CocyclicCochainComplex.mem_cyclicCocycles_iff.1 φ.2]
              rfl)
          rw [h', map_zero]⟩ := by
  apply (TauCeti.continuousCyclicCohomology.homologyEquiv 𝕜 A M n).injective
  simp only [continuousCyclicCohomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  have hcyc :
      (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplex.d n (n + 1)
        (((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso n).inv φ.1) = 0 := by
    have hinj := (ModuleCat.mono_iff_injective
      ((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso (n + 1)).hom).1 inferInstance
    apply hinj
    rw [map_zero, Homology.CocyclicCochainComplex.cyclicComplex_d_apply, Iso.inv_hom_id_apply]
    exact Subtype.ext (by
      rw [Homology.CocyclicCochainComplex.coe_cyclicCoboundary_apply,
        Homology.CocyclicCochainComplex.mem_cyclicCocycles_iff.1 φ.2]
      rfl)
  let z := (continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplex.moduleCatCyclesMk
    (((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso n).inv φ.1)
    (n + 1) (CochainComplex.next ℕ n) hcyc
  have hz : ((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplexXIso n).hom
      ((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplex.iCycles n z) = φ.1 := by
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, Iso.inv_hom_id_apply]
  rw [Homology.CocyclicCochainComplex.cyclicCohomology.mk_eq_homologyπ φ z hz]
  have hmap :
      (((HomologicalComplex.homologyFunctor (ModuleCat 𝕜) (ComplexShape.up ℕ) n).mapIso
          (continuousCyclicComplexIso 𝕜 A M)).toLinearEquiv)
        ((continuousCyclicToCocyclicComplex 𝕜 A M).cyclicComplex.homologyπ n z) =
      (TauCeti.continuousCyclicCochainComplex 𝕜 A M).homologyπ n
        (HomologicalComplex.cyclesMap (continuousCyclicComplexIso 𝕜 A M).hom n z) :=
    HomologicalComplex.moduleCat_homologyMap_homologyπ
      (continuousCyclicComplexIso 𝕜 A M).hom n z
  rw [hmap]
  refine (TauCeti.continuousCyclicCohomology.homologyEquiv_mk_eq_homologyπ 𝕜 A M _ _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk,
    continuousCyclicComplexIso_hom_f_apply]

end UnitalCohomologyBridge

/-! ### 2. Cyclic bicomplex intertwining and continuous row exactness -/

section BicomplexAndRowExactness

variable (R A M : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]

/-- The first cyclic bicomplex relation for continuous cochains: `(1 - λ) ∘ b = b' ∘ (1 - λ)`. -/
theorem one_sub_continuousCyclicOperator_comp_hochschildCoboundary (n : ℕ) :
    (1 - TauCeti.continuousCyclicOperator R A M (n + 1)) ∘ₗ
        TauCeti.continuousHochschildCoboundary R A M n =
      TauCeti.continuousBarCoboundary R A M n ∘ₗ
        (1 - TauCeti.continuousCyclicOperator R A M n) := by
  simpa only [continuousCyclicToCocyclicComplex_cyclicOp,
    continuousCyclicToCocyclicComplex_coboundary,
    continuousCyclicToCocyclicComplex_barCoboundary] using
    (continuousCyclicToCocyclicComplex R A M).one_sub_cyclicOp_comp_coboundary n

/-- The second cyclic bicomplex relation for continuous cochains: `b ∘ N = N ∘ b'`. -/
theorem hochschildCoboundary_comp_continuousCyclicNorm (n : ℕ) :
    TauCeti.continuousHochschildCoboundary R A M n ∘ₗ TauCeti.continuousCyclicNorm R A M n =
      TauCeti.continuousCyclicNorm R A M (n + 1) ∘ₗ TauCeti.continuousBarCoboundary R A M n := by
  simpa only [continuousCyclicToCocyclicComplex_coboundary,
    continuousCyclicToCocyclicComplex_cyclicNorm,
    continuousCyclicToCocyclicComplex_barCoboundary] using
    (continuousCyclicToCocyclicComplex R A M).coboundary_comp_cyclicNorm n

/-- Both exact Connes cyclic bicomplex intertwining relations on continuous multilinear cochains:
`(1 - λ) ∘ b = b' ∘ (1 - λ)` and `b ∘ N = N ∘ b'`. -/
theorem cyclicNorm_hochschildBar_intertwine (n : ℕ) :
    (1 - TauCeti.continuousCyclicOperator R A M (n + 1)) ∘ₗ
        TauCeti.continuousHochschildCoboundary R A M n =
      TauCeti.continuousBarCoboundary R A M n ∘ₗ
        (1 - TauCeti.continuousCyclicOperator R A M n) ∧
    TauCeti.continuousHochschildCoboundary R A M n ∘ₗ
        TauCeti.continuousCyclicNorm R A M n =
      TauCeti.continuousCyclicNorm R A M (n + 1) ∘ₗ
        TauCeti.continuousBarCoboundary R A M n :=
  ⟨one_sub_continuousCyclicOperator_comp_hochschildCoboundary R A M n,
    hochschildCoboundary_comp_continuousCyclicNorm R A M n⟩

/-- When `n + 1` is invertible in `R`, the image of the continuous cyclic norm is the submodule
of continuous cyclic `n`-cochains. -/
theorem range_continuousCyclicNorm (n : ℕ) [Invertible (n + 1 : R)] :
    LinearMap.range (TauCeti.continuousCyclicNorm R A M n) =
      TauCeti.continuousCyclicCochains R A M n := by
  simpa only [continuousCyclicToCocyclicComplex_cyclicNorm,
    continuousCyclicToCocyclicComplex_cyclicCochains] using
    (continuousCyclicToCocyclicComplex R A M).range_cyclicNorm n

/-- Row exactness at `N` for continuous cochains when `n + 1` is invertible in `R`:
`range N = ker (1 - λ)`. -/
theorem range_continuousCyclicNorm_eq_ker_one_sub_cyclicOperator (n : ℕ)
    [Invertible (n + 1 : R)] :
    LinearMap.range (TauCeti.continuousCyclicNorm R A M n) =
      LinearMap.ker (1 - TauCeti.continuousCyclicOperator R A M n) := by
  simpa only [continuousCyclicToCocyclicComplex_cyclicNorm,
    continuousCyclicToCocyclicComplex_cyclicOp] using
    (continuousCyclicToCocyclicComplex R A M).range_cyclicNorm_eq_ker_one_sub_cyclicOp n

/-- Row exactness at `1 - λ` for continuous cochains when `n + 1` is invertible in `R`:
`range (1 - λ) = ker N`. -/
theorem range_one_sub_continuousCyclicOperator_eq_ker_cyclicNorm (n : ℕ)
    [Invertible (n + 1 : R)] :
    LinearMap.range (1 - TauCeti.continuousCyclicOperator R A M n) =
      LinearMap.ker (TauCeti.continuousCyclicNorm R A M n) := by
  simpa only [continuousCyclicToCocyclicComplex_cyclicOp,
    continuousCyclicToCocyclicComplex_cyclicNorm] using
    (continuousCyclicToCocyclicComplex R A M).range_one_sub_cyclicOp_eq_ker_cyclicNorm n

end BicomplexAndRowExactness

/-! ### 3. Unital extra degeneracy, mixed complex laws, and bar acyclicity -/

section ExtraDegeneracy

variable (R A M : Type*) [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]

/-- For a unital topological `R`-algebra `A`, insertion of the unit into the first slot gives an
extra degeneracy on `continuousCyclicToCocyclicComplex R A M`. -/
def continuousCyclicExtraDegeneracy :
    (continuousCyclicToCocyclicComplex R A M).ExtraDegeneracy where
  barContraction n := TauCeti.continuousBarContraction R A M n
  barContraction_comp_coface_zero n := by
    ext φ a
    simp only [LinearMap.comp_apply, LinearMap.id_apply,
      TauCeti.continuousBarContraction_apply, TauCeti.barContraction_apply]
    change (continuousHochschildCoface R A M 0 φ) (Fin.cons 1 a) = φ a
    rw [continuousHochschildCoface_apply, TauCeti.hochschildFace_zero_cons_one]
  barContraction_comp_coface_succ n i := by
    ext φ a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, continuousHochschildCoface_apply,
      TauCeti.continuousBarContraction_apply, TauCeti.continuousBarContraction_apply,
      TauCeti.barContraction_apply, TauCeti.barContraction_apply]
    change (continuousHochschildCoface R A M i.succ.castSucc φ) (Fin.cons 1 a) =
      φ (Fin.cons 1 (TauCeti.hochschildFace i.castSucc a))
    rw [continuousHochschildCoface_apply, TauCeti.hochschildFace_succ_castSucc_cons]

/-- The bar contraction of `continuousCyclicExtraDegeneracy` is
`TauCeti.continuousBarContraction`. -/
@[simp]
theorem continuousCyclicExtraDegeneracy_barContraction (n : ℕ) :
    (continuousCyclicExtraDegeneracy R A M).barContraction n =
      TauCeti.continuousBarContraction R A M n := by
  rfl

/-- Connes' operator `B` induced by `continuousCyclicExtraDegeneracy` agrees with
`TauCeti.continuousConnesB`. -/
@[simp]
theorem continuousCyclicExtraDegeneracy_connesB (n : ℕ) :
    (continuousCyclicExtraDegeneracy R A M).connesB n =
      TauCeti.continuousConnesB R A M n := by
  refine LinearMap.ext fun φ ↦ ContinuousMultilinearMap.toMultilinearMap_injective ?_
  rw [Homology.CocyclicCochainComplex.ExtraDegeneracy.connesB_apply,
    continuousCyclicToCocyclicComplex_cyclicNorm,
    continuousCyclicExtraDegeneracy_barContraction,
    continuousCyclicToCocyclicComplex_cyclicOp,
    TauCeti.toMultilinearMap_continuousCyclicNorm,
    TauCeti.toMultilinearMap_continuousBarContraction,
    TauCeti.toMultilinearMap_continuousConnesB, TauCeti.connesB_apply]
  have hsub :
      (φ - TauCeti.continuousCyclicOperator R A M (n + 1) φ).toMultilinearMap =
        φ.toMultilinearMap -
          TauCeti.cyclicOperator R A M (n + 1) φ.toMultilinearMap := by
    ext a
    change φ a - (TauCeti.continuousCyclicOperator R A M (n + 1) φ).toMultilinearMap a =
      φ a - (TauCeti.cyclicOperator R A M (n + 1) φ.toMultilinearMap) a
    rw [TauCeti.toMultilinearMap_continuousCyclicOperator]
  rw [hsub]

/-- Linear-map anticommutation of the continuous Hochschild coboundary and continuous Connes
operator: `b ∘ B + B ∘ b = 0`. -/
theorem continuousHochschildCoboundary_comp_connesB_add_connesB_comp_hochschildCoboundary
    (n : ℕ) :
    TauCeti.continuousHochschildCoboundary R A M n ∘ₗ TauCeti.continuousConnesB R A M n +
      TauCeti.continuousConnesB R A M (n + 1) ∘ₗ
        TauCeti.continuousHochschildCoboundary R A M (n + 1) = 0 := by
  simpa only [continuousCyclicToCocyclicComplex_coboundary,
    continuousCyclicExtraDegeneracy_connesB] using
    (continuousCyclicExtraDegeneracy R A M).coboundary_comp_connesB_add_connesB_comp_coboundary n

/-- The continuous Connes operator squares to zero as a linear map: `B ∘ B = 0`. -/
theorem continuousConnesB_comp_connesB (n : ℕ) :
    TauCeti.continuousConnesB R A M n ∘ₗ TauCeti.continuousConnesB R A M (n + 1) = 0 := by
  simpa only [continuousCyclicExtraDegeneracy_connesB] using
    (continuousCyclicExtraDegeneracy R A M).connesB_comp_connesB n

/-- In degree zero, `B₀ ∘ b₀ = 0` on continuous cochains. -/
theorem continuousConnesB_comp_hochschildCoboundary_zero :
    TauCeti.continuousConnesB R A M 0 ∘ₗ TauCeti.continuousHochschildCoboundary R A M 0 = 0 := by
  refine LinearMap.ext fun φ ↦ ?_
  have h := (continuousCyclicExtraDegeneracy R A M).connesB_coboundary_zero φ
  rw [continuousCyclicToCocyclicComplex_coboundary,
    continuousCyclicExtraDegeneracy_connesB] at h
  exact h

/-- Acyclicity of the continuous bar differential on a unital topological algebra, proved via
`continuousCyclicExtraDegeneracy`: `ker b'₀ = ⊥` and `range b'ₙ = ker b'ₙ₊₁` for all `n`. -/
theorem extraDegeneracy_acyclic_barContraction :
    LinearMap.ker (TauCeti.continuousBarCoboundary R A M 0) = ⊥ ∧
      ∀ n : ℕ,
        LinearMap.range (TauCeti.continuousBarCoboundary R A M n) =
          LinearMap.ker (TauCeti.continuousBarCoboundary R A M (n + 1)) := by
  let s := continuousCyclicExtraDegeneracy R A M
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro φ hφ
    have h0 := s.barContraction_barCoboundary_zero φ
    rw [continuousCyclicToCocyclicComplex_barCoboundary, LinearMap.mem_ker.1 hφ, map_zero] at h0
    exact h0.symm
  · apply le_antisymm
    · rintro _ ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      exact TauCeti.continuousBarCoboundary_continuousBarCoboundary R A M ψ
    · intro φ hφ
      refine ⟨s.barContraction n φ, ?_⟩
      have h := s.barCoboundary_barContraction_add_barContraction_barCoboundary n φ
      rw [continuousCyclicToCocyclicComplex_barCoboundary,
        continuousCyclicToCocyclicComplex_barCoboundary,
        LinearMap.mem_ker.1 hφ, map_zero, add_zero] at h
      exact h

end ExtraDegeneracy

section BarComplex

variable (R A M : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]

/-- The continuous bar cochain complex in `ModuleCat R`, with differential
`TauCeti.continuousBarCoboundary`. -/
def continuousBarCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M))
    (fun n ↦ ModuleCat.ofHom (TauCeti.continuousBarCoboundary R A M n))
    fun _ ↦ ModuleCat.hom_ext
      (LinearMap.ext (TauCeti.continuousBarCoboundary_continuousBarCoboundary R A M))

/-- Canonical identification of the degree-`n` object of `continuousBarCochainComplex` with the
module of continuous `n`-cochains. -/
def continuousBarCochainComplexXIso (n : ℕ) :
    (continuousBarCochainComplex R A M).X n ≅
      ModuleCat.of R (ContinuousMultilinearMap R (fun _ : Fin (n + 1) ↦ A) M) :=
  Iso.refl _

/-- Under `continuousBarCochainComplexXIso`, the differential of `continuousBarCochainComplex` is
`TauCeti.continuousBarCoboundary`. -/
@[reassoc, elementwise]
theorem continuousBarCochainComplex_d (n : ℕ) :
    (continuousBarCochainComplex R A M).d n (n + 1) ≫
        (continuousBarCochainComplexXIso R A M (n + 1)).hom =
      (continuousBarCochainComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (TauCeti.continuousBarCoboundary R A M n) := by
  simp [continuousBarCochainComplex, continuousBarCochainComplexXIso]

end BarComplex

section BarContractibility

variable (R A M : Type*) [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TopologicalSpace A] [ContinuousMul A]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]

/-- Explicit contracting homotopy `𝟙 ≃ 0` of `continuousBarCochainComplex R A M` for a unital
topological `R`-algebra `A`, given in degree `n + 1 → n` by `TauCeti.continuousBarContraction`. -/
def continuousBarCochainComplexContraction :
    Homotopy (𝟙 (continuousBarCochainComplex R A M)) 0 where
  hom i j :=
    if h : j + 1 = i then
      eqToHom (congrArg (continuousBarCochainComplex R A M).X h.symm) ≫
        (continuousBarCochainComplexXIso R A M (j + 1)).hom ≫
        ModuleCat.ofHom (TauCeti.continuousBarContraction R A M j) ≫
        (continuousBarCochainComplexXIso R A M j).inv
    else 0
  zero i j hrel := dite_eq_right_iff.2 fun h ↦ absurd h hrel
  comm n := by
    let s := continuousCyclicExtraDegeneracy R A M
    cases n with
    | zero =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex,
        HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, add_zero]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
      apply (cancel_mono (continuousBarCochainComplexXIso R A M 0).hom).1
      apply (cancel_epi (continuousBarCochainComplexXIso R A M 0).inv).1
      simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        continuousBarCochainComplex_d_assoc, Iso.inv_hom_id_assoc]
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
      have h0 := s.barContraction_barCoboundary_zero φ
      rw [continuousCyclicExtraDegeneracy_barContraction,
        continuousCyclicToCocyclicComplex_barCoboundary] at h0
      simpa only [ModuleCat.hom_id, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.id_apply, LinearMap.comp_apply] using h0.symm
    | succ n =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
        HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
      apply (cancel_mono (continuousBarCochainComplexXIso R A M (n + 1)).hom).1
      apply (cancel_epi (continuousBarCochainComplexXIso R A M (n + 1)).inv).1
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, continuousBarCochainComplex_d,
        continuousBarCochainComplex_d_assoc, Iso.inv_hom_id_assoc]
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
      have h := s.barCoboundary_barContraction_add_barContraction_barCoboundary n φ
      rw [continuousCyclicExtraDegeneracy_barContraction,
        continuousCyclicExtraDegeneracy_barContraction,
        continuousCyclicToCocyclicComplex_barCoboundary,
        continuousCyclicToCocyclicComplex_barCoboundary] at h
      simpa only [ModuleCat.hom_id, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
        LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, add_comm] using h.symm

/-- Every homology module of the continuous bar cochain complex of a unital topological algebra
is zero. -/
theorem isZero_homology_continuousBarCochainComplex (n : ℕ) :
    Limits.IsZero ((continuousBarCochainComplex R A M).homology n) := by
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  have h := (continuousBarCochainComplexContraction R A M).homologyMap_eq n
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] using h

/-- The continuous bar cochain complex of a unital topological algebra is exact in every
degree. -/
theorem exactAt_continuousBarCochainComplex (n : ℕ) :
    (continuousBarCochainComplex R A M).ExactAt n :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (isZero_homology_continuousBarCochainComplex R A M n)

end BarContractibility

/-! ### 4. Forced-unitization direct-sum splitting -/

section UnitizationSplitting

variable (𝕜 A M : Type*) [NormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousMul A] [ContinuousSMul 𝕜 A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M]

/-- Direct-sum splitting of the abstract cyclic cochains of the forced unitization
`Unitization 𝕜 A` into scalar cyclic cochains and relative continuous cyclic cochains, bridged
from `TauCeti.continuousUnitizationCyclicCochainsEquiv`. -/
def unitizationCyclicReducedSplitEquiv (n : ℕ) :
    (continuousCyclicToCocyclicComplex 𝕜 (Unitization 𝕜 A) M).cyclicCochains n ≃ₗ[𝕜]
      (continuousCyclicToCocyclicComplex 𝕜 𝕜 M).cyclicCochains n ×
        TauCeti.continuousRelativeCyclicCochains 𝕜 A M n :=
  (continuousCyclicCochainsBridgeEquiv 𝕜 (Unitization 𝕜 A) M n).trans <|
    (TauCeti.continuousUnitizationCyclicCochainsEquiv 𝕜 A M n).toLinearEquiv.trans <|
      (continuousCyclicCochainsBridgeEquiv 𝕜 𝕜 M n).symm.prodCongr
        (LinearEquiv.refl 𝕜 (TauCeti.continuousRelativeCyclicCochains 𝕜 A M n))

/-- The scalar component of `unitizationCyclicReducedSplitEquiv` is restriction along
`algebraMap 𝕜 (Unitization 𝕜 A)`. -/
@[simp]
theorem unitizationCyclicReducedSplitEquiv_fst (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex 𝕜 (Unitization 𝕜 A) M).cyclicCochains n) :
    (unitizationCyclicReducedSplitEquiv 𝕜 A M n φ).1 =
      (continuousCyclicCochainsBridgeEquiv 𝕜 𝕜 M n).symm
        (TauCeti.continuousUnitizationScalarRestriction 𝕜 A M n
          (continuousCyclicCochainsBridgeEquiv 𝕜 (Unitization 𝕜 A) M n φ)) := by
  simp only [unitizationCyclicReducedSplitEquiv, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    TauCeti.continuousUnitizationCyclicCochainsEquiv_fst]

/-- The relative component of `unitizationCyclicReducedSplitEquiv` is
`TauCeti.continuousRelativeCyclicProjection`. -/
@[simp]
theorem unitizationCyclicReducedSplitEquiv_snd (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex 𝕜 (Unitization 𝕜 A) M).cyclicCochains n) :
    (unitizationCyclicReducedSplitEquiv 𝕜 A M n φ).2 =
      TauCeti.continuousRelativeCyclicProjection 𝕜 A M n
        (continuousCyclicCochainsBridgeEquiv 𝕜 (Unitization 𝕜 A) M n φ) := by
  simp only [unitizationCyclicReducedSplitEquiv, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.refl_apply, TauCeti.continuousUnitizationCyclicCochainsEquiv_snd]

/-- Evaluating the scalar component of `unitizationCyclicReducedSplitEquiv` on a scalar tuple
restricts `φ` along `algebraMap 𝕜 (Unitization 𝕜 A)`. -/
@[simp]
theorem unitizationCyclicReducedSplitEquiv_fst_apply (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex 𝕜 (Unitization 𝕜 A) M).cyclicCochains n)
    (a : Fin (n + 1) → 𝕜) :
    ((unitizationCyclicReducedSplitEquiv 𝕜 A M n φ).1.1 :
        ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ 𝕜) M) a =
      φ.1 (fun i ↦ algebraMap 𝕜 (Unitization 𝕜 A) (a i)) := by
  rw [unitizationCyclicReducedSplitEquiv_fst, coe_continuousCyclicCochainsBridgeEquiv_symm]
  exact TauCeti.continuousUnitizationScalarRestriction_apply 𝕜 A M n
    (continuousCyclicCochainsBridgeEquiv 𝕜 (Unitization 𝕜 A) M n φ) a

/-- Evaluating the inverse of `unitizationCyclicReducedSplitEquiv` sums the augmentation pullback
of the scalar component and the relative component. -/
@[simp]
theorem unitizationCyclicReducedSplitEquiv_symm_apply_eval (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex 𝕜 𝕜 M).cyclicCochains n)
    (ψ : TauCeti.continuousRelativeCyclicCochains 𝕜 A M n)
    (a : Fin (n + 1) → Unitization 𝕜 A) :
    ((unitizationCyclicReducedSplitEquiv 𝕜 A M n).symm (φ, ψ)).1 a =
      φ.1 (fun i ↦ (a i).fst) + ψ.1.1 a := by
  simp only [unitizationCyclicReducedSplitEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, LinearEquiv.symm_symm,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    TauCeti.continuousUnitizationCyclicCochainsEquiv_symm_apply]
  change (((continuousCyclicCochainsBridgeEquiv 𝕜 (Unitization 𝕜 A) M n).symm
      (TauCeti.continuousUnitizationAugmentationPullback 𝕜 A M n
          (continuousCyclicCochainsBridgeEquiv 𝕜 𝕜 M n φ) + ψ.1) :
      ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ Unitization 𝕜 A) M) a) = _
  rw [coe_continuousCyclicCochainsBridgeEquiv_symm, Submodule.coe_add, add_apply,
    TauCeti.continuousUnitizationAugmentationPullback_apply,
    coe_continuousCyclicCochainsBridgeEquiv]

/-- The forced-unitization direct-sum splitting intertwines the abstract cyclic coboundary on
`Unitization 𝕜 A` with the product of the scalar cyclic coboundary and the relative continuous
Hochschild differential. -/
theorem unitizationCyclicReducedSplitEquiv_cyclicCoboundary (n : ℕ)
    (φ : (continuousCyclicToCocyclicComplex 𝕜 (Unitization 𝕜 A) M).cyclicCochains n) :
    unitizationCyclicReducedSplitEquiv 𝕜 A M (n + 1)
        ((continuousCyclicToCocyclicComplex 𝕜 (Unitization 𝕜 A) M).cyclicCoboundary n φ) =
      ((continuousCyclicToCocyclicComplex 𝕜 𝕜 M).cyclicCoboundary n
          (unitizationCyclicReducedSplitEquiv 𝕜 A M n φ).1,
        TauCeti.continuousRelativeCyclicHochschildCoboundary 𝕜 A M n
          (unitizationCyclicReducedSplitEquiv 𝕜 A M n φ).2) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [unitizationCyclicReducedSplitEquiv_fst, coe_continuousCyclicCochainsBridgeEquiv_symm,
      continuousCyclicCochainsBridgeEquiv_cyclicCoboundary,
      TauCeti.continuousUnitizationScalarRestriction_continuousCyclicHochschildCoboundary,
      TauCeti.coe_continuousCyclicHochschildCoboundary,
      coe_continuousCyclicToCocyclicComplex_cyclicCoboundary,
      unitizationCyclicReducedSplitEquiv_fst, coe_continuousCyclicCochainsBridgeEquiv_symm]
  · dsimp only
    rw [unitizationCyclicReducedSplitEquiv_snd, unitizationCyclicReducedSplitEquiv_snd,
      continuousCyclicCochainsBridgeEquiv_cyclicCoboundary]
    exact TauCeti.continuousRelativeCyclicProjection_continuousCyclicHochschildCoboundary
      𝕜 A M (continuousCyclicCochainsBridgeEquiv 𝕜 (Unitization 𝕜 A) M n φ)

private def scalarRestrictionCocycles (n : ℕ) :
    TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n →L[𝕜]
      TauCeti.continuousCyclicCocycles 𝕜 𝕜 M n :=
  (TauCeti.continuousUnitizationScalarRestriction 𝕜 A M n).restrict fun φ hφ ↦ by
    rw [TauCeti.mem_continuousCyclicCocycles_iff,
      ← TauCeti.continuousUnitizationScalarRestriction_continuousCyclicHochschildCoboundary,
      (TauCeti.mem_continuousCyclicCocycles_iff 𝕜 (Unitization 𝕜 A) M).1 hφ, map_zero]

private theorem coe_scalarRestrictionCocycles (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
    (scalarRestrictionCocycles 𝕜 A M n φ : TauCeti.continuousCyclicCochains 𝕜 𝕜 M n) =
      TauCeti.continuousUnitizationScalarRestriction 𝕜 A M n φ.1 := by
  rfl

private def augmentationPullbackCocycles (n : ℕ) :
    TauCeti.continuousCyclicCocycles 𝕜 𝕜 M n →L[𝕜]
      TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n :=
  (TauCeti.continuousUnitizationAugmentationPullback 𝕜 A M n).restrict fun φ hφ ↦ by
    rw [TauCeti.mem_continuousCyclicCocycles_iff,
      ← TauCeti.continuousUnitizationAugmentationPullback_continuousCyclicHochschildCoboundary,
      (TauCeti.mem_continuousCyclicCocycles_iff 𝕜 𝕜 M).1 hφ, map_zero]

private theorem coe_augmentationPullbackCocycles (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 𝕜 M n) :
    (augmentationPullbackCocycles 𝕜 A M n φ :
        TauCeti.continuousCyclicCochains 𝕜 (Unitization 𝕜 A) M n) =
      TauCeti.continuousUnitizationAugmentationPullback 𝕜 A M n φ.1 := by
  rfl

private def relativeProjectionCocycles (n : ℕ) :
    TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n →L[𝕜]
      TauCeti.continuousRelativeCyclicCocycles 𝕜 A M n :=
  (TauCeti.continuousRelativeCyclicProjection 𝕜 A M n).restrict fun φ hφ ↦ by
    rw [TauCeti.mem_continuousRelativeCyclicCocycles_iff,
      ← TauCeti.continuousRelativeCyclicProjection_continuousCyclicHochschildCoboundary,
      (TauCeti.mem_continuousCyclicCocycles_iff 𝕜 (Unitization 𝕜 A) M).1 hφ, map_zero]

private theorem coe_relativeProjectionCocycles (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
    (relativeProjectionCocycles 𝕜 A M n φ :
        TauCeti.continuousRelativeCyclicCochains 𝕜 A M n) =
      TauCeti.continuousRelativeCyclicProjection 𝕜 A M n φ.1 := by
  rfl

private def scalarRestrictionCohomology (n : ℕ) :
    TauCeti.continuousCyclicCohomology 𝕜 (Unitization 𝕜 A) M n →L[𝕜]
      TauCeti.continuousCyclicCohomology 𝕜 𝕜 M n :=
  TauCeti.continuousCyclicCohomology.desc
    ((TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n).comp (scalarRestrictionCocycles 𝕜 A M n))
    fun φ hφ ↦ by
      rw [ContinuousLinearMap.comp_apply, TauCeti.continuousCyclicCohomology.mk_eq_zero_iff]
      cases n with
      | zero =>
        rw [TauCeti.continuousCyclicCoboundaries_zero, Submodule.mem_bot] at hφ ⊢
        rw [coe_scalarRestrictionCocycles, hφ, map_zero]
      | succ n =>
        obtain ⟨ψ, hψ⟩ := (TauCeti.mem_continuousCyclicCoboundaries_succ_iff
          𝕜 (Unitization 𝕜 A) M).1 hφ
        refine (TauCeti.mem_continuousCyclicCoboundaries_succ_iff 𝕜 𝕜 M).2
          ⟨TauCeti.continuousUnitizationScalarRestriction 𝕜 A M n ψ, ?_⟩
        rw [← TauCeti.continuousUnitizationScalarRestriction_continuousCyclicHochschildCoboundary,
          hψ, coe_scalarRestrictionCocycles]

private theorem scalarRestrictionCohomology_mk (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
    scalarRestrictionCohomology 𝕜 A M n
        (TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n φ) =
      TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n (scalarRestrictionCocycles 𝕜 A M n φ) :=
  TauCeti.continuousCyclicCohomology.desc_mk _ _ φ

private def relativeProjectionCohomology (n : ℕ) :
    TauCeti.continuousCyclicCohomology 𝕜 (Unitization 𝕜 A) M n →L[𝕜]
      TauCeti.continuousRelativeCyclicCohomology 𝕜 A M n :=
  TauCeti.continuousCyclicCohomology.desc
    ((TauCeti.continuousRelativeCyclicCohomology.mk 𝕜 A M n).comp
      (relativeProjectionCocycles 𝕜 A M n))
    fun φ hφ ↦ by
      rw [ContinuousLinearMap.comp_apply,
        TauCeti.continuousRelativeCyclicCohomology.mk_eq_zero_iff]
      cases n with
      | zero =>
        rw [TauCeti.continuousCyclicCoboundaries_zero, Submodule.mem_bot] at hφ
        rw [TauCeti.continuousRelativeCyclicCoboundaries_zero, Submodule.mem_bot,
          coe_relativeProjectionCocycles, hφ, map_zero]
      | succ n =>
        obtain ⟨ψ, hψ⟩ := (TauCeti.mem_continuousCyclicCoboundaries_succ_iff
          𝕜 (Unitization 𝕜 A) M).1 hφ
        refine (TauCeti.mem_continuousRelativeCyclicCoboundaries_succ_iff 𝕜 A M).2
          ⟨TauCeti.continuousRelativeCyclicProjection 𝕜 A M n ψ, ?_⟩
        rw [← TauCeti.continuousRelativeCyclicProjection_continuousCyclicHochschildCoboundary,
          hψ, coe_relativeProjectionCocycles]

private theorem relativeProjectionCohomology_mk (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
    relativeProjectionCohomology 𝕜 A M n
        (TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n φ) =
      TauCeti.continuousRelativeCyclicCohomology.mk 𝕜 A M n
        (relativeProjectionCocycles 𝕜 A M n φ) :=
  TauCeti.continuousCyclicCohomology.desc_mk _ _ φ

private def augmentationPullbackCohomology (n : ℕ) :
    TauCeti.continuousCyclicCohomology 𝕜 𝕜 M n →L[𝕜]
      TauCeti.continuousCyclicCohomology 𝕜 (Unitization 𝕜 A) M n :=
  TauCeti.continuousCyclicCohomology.desc
    ((TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n).comp
      (augmentationPullbackCocycles 𝕜 A M n))
    fun φ hφ ↦ by
      rw [ContinuousLinearMap.comp_apply, TauCeti.continuousCyclicCohomology.mk_eq_zero_iff]
      cases n with
      | zero =>
        rw [TauCeti.continuousCyclicCoboundaries_zero, Submodule.mem_bot] at hφ ⊢
        rw [coe_augmentationPullbackCocycles, hφ, map_zero]
      | succ n =>
        obtain ⟨ψ, hψ⟩ := (TauCeti.mem_continuousCyclicCoboundaries_succ_iff 𝕜 𝕜 M).1 hφ
        refine (TauCeti.mem_continuousCyclicCoboundaries_succ_iff 𝕜 (Unitization 𝕜 A) M).2
          ⟨TauCeti.continuousUnitizationAugmentationPullback 𝕜 A M n ψ, ?_⟩
        rw [←
          TauCeti.continuousUnitizationAugmentationPullback_continuousCyclicHochschildCoboundary,
          hψ, coe_augmentationPullbackCocycles]

private theorem augmentationPullbackCohomology_mk (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 𝕜 M n) :
    augmentationPullbackCohomology 𝕜 A M n (TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n φ) =
      TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n
        (augmentationPullbackCocycles 𝕜 A M n φ) :=
  TauCeti.continuousCyclicCohomology.desc_mk _ _ φ

private def unitizationSplitCohomologyToFun (n : ℕ) :
    TauCeti.continuousCyclicCohomology 𝕜 (Unitization 𝕜 A) M n →L[𝕜]
      TauCeti.continuousCyclicCohomology 𝕜 𝕜 M n ×
        TauCeti.continuousRelativeCyclicCohomology 𝕜 A M n :=
  (scalarRestrictionCohomology 𝕜 A M n).prod (relativeProjectionCohomology 𝕜 A M n)

private def unitizationSplitCohomologyInvFun (n : ℕ) :
    TauCeti.continuousCyclicCohomology 𝕜 𝕜 M n ×
        TauCeti.continuousRelativeCyclicCohomology 𝕜 A M n →L[𝕜]
      TauCeti.continuousCyclicCohomology 𝕜 (Unitization 𝕜 A) M n :=
  (augmentationPullbackCohomology 𝕜 A M n).comp (ContinuousLinearMap.fst 𝕜 _ _) +
    (TauCeti.continuousRelativeCyclicCohomology.toUnitization 𝕜 A M n).comp
      (ContinuousLinearMap.snd 𝕜 _ _)

private theorem unitizationSplitCohomologyToFun_mk (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
    unitizationSplitCohomologyToFun 𝕜 A M n
        (TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n φ) =
      (TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n (scalarRestrictionCocycles 𝕜 A M n φ),
        TauCeti.continuousRelativeCyclicCohomology.mk 𝕜 A M n
          (relativeProjectionCocycles 𝕜 A M n φ)) := by
  rw [unitizationSplitCohomologyToFun, ContinuousLinearMap.prod_apply,
    scalarRestrictionCohomology_mk, relativeProjectionCohomology_mk]

private theorem unitizationSplitCohomologyInvFun_apply (n : ℕ)
    (x : TauCeti.continuousCyclicCohomology 𝕜 𝕜 M n)
    (y : TauCeti.continuousRelativeCyclicCohomology 𝕜 A M n) :
    unitizationSplitCohomologyInvFun 𝕜 A M n (x, y) =
      augmentationPullbackCohomology 𝕜 A M n x +
        TauCeti.continuousRelativeCyclicCohomology.toUnitization 𝕜 A M n y :=
  rfl

private theorem unitizationSplitCohomologyInvFun_mk (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 𝕜 M n)
    (ψ : TauCeti.continuousRelativeCyclicCocycles 𝕜 A M n) :
    unitizationSplitCohomologyInvFun 𝕜 A M n
        (TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n φ,
          TauCeti.continuousRelativeCyclicCohomology.mk 𝕜 A M n ψ) =
      TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n
        (augmentationPullbackCocycles 𝕜 A M n φ +
          TauCeti.continuousRelativeCyclicCocycles.toUnitization 𝕜 A M n ψ) := by
  rw [unitizationSplitCohomologyInvFun_apply, augmentationPullbackCohomology_mk,
    TauCeti.continuousRelativeCyclicCohomology.toUnitization_mk]
  exact ((TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n).map_add
    (augmentationPullbackCocycles 𝕜 A M n φ)
    (TauCeti.continuousRelativeCyclicCocycles.toUnitization 𝕜 A M n ψ)).symm

private theorem unitizationSplitCohomology_left_inv (n : ℕ) :
    (unitizationSplitCohomologyInvFun 𝕜 A M n).comp (unitizationSplitCohomologyToFun 𝕜 A M n) =
      ContinuousLinearMap.id 𝕜 _ := by
  refine TauCeti.continuousCyclicCohomology.hom_ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    unitizationSplitCohomologyToFun_mk, unitizationSplitCohomologyInvFun_mk]
  apply congrArg (TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n)
  apply Subtype.ext
  rw [Submodule.coe_add, coe_augmentationPullbackCocycles, coe_scalarRestrictionCocycles,
    TauCeti.continuousRelativeCyclicCocycles.coe_toUnitization, coe_relativeProjectionCocycles,
    TauCeti.coe_continuousRelativeCyclicProjection]
  abel

private theorem relativeProjectionCocycles_add_eq (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 𝕜 M n)
    (ψ : TauCeti.continuousRelativeCyclicCocycles 𝕜 A M n) :
    relativeProjectionCocycles 𝕜 A M n
        (augmentationPullbackCocycles 𝕜 A M n φ +
          TauCeti.continuousRelativeCyclicCocycles.toUnitization 𝕜 A M n ψ) = ψ := by
  apply Subtype.ext
  refine (coe_relativeProjectionCocycles 𝕜 A M n _).trans ?_
  apply Subtype.ext
  have hval :
      ((augmentationPullbackCocycles 𝕜 A M n φ +
          TauCeti.continuousRelativeCyclicCocycles.toUnitization 𝕜 A M n ψ :
          TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
          TauCeti.continuousCyclicCochains 𝕜 (Unitization 𝕜 A) M n) =
        TauCeti.continuousUnitizationAugmentationPullback 𝕜 A M n φ.1 + ψ.1.1 := by
    rw [Submodule.coe_add, coe_augmentationPullbackCocycles,
      TauCeti.continuousRelativeCyclicCocycles.coe_toUnitization]
  rw [hval, (TauCeti.continuousRelativeCyclicProjection 𝕜 A M n).map_add, Submodule.coe_add,
    TauCeti.continuousRelativeCyclicProjection_coe,
    TauCeti.coe_continuousRelativeCyclicProjection]
  have hcomp := DFunLike.congr_fun
    (TauCeti.continuousUnitizationScalarRestriction_comp_continuousUnitizationAugmentationPullback
      𝕜 A M n) φ.1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
  rw [hcomp, sub_self, zero_add]

private theorem unitizationSplitCohomology_right_inv (n : ℕ)
    (p : TauCeti.continuousCyclicCohomology 𝕜 𝕜 M n ×
      TauCeti.continuousRelativeCyclicCohomology 𝕜 A M n) :
    unitizationSplitCohomologyToFun 𝕜 A M n (unitizationSplitCohomologyInvFun 𝕜 A M n p) = p := by
  rcases p with ⟨x, y⟩
  obtain ⟨φ, rfl⟩ := TauCeti.continuousCyclicCohomology.mk_surjective 𝕜 𝕜 M n x
  obtain ⟨ψ, rfl⟩ := TauCeti.continuousRelativeCyclicCohomology.mk_surjective 𝕜 A M n y
  rw [unitizationSplitCohomologyInvFun_mk, unitizationSplitCohomologyToFun_mk, Prod.mk.injEq]
  constructor
  · apply congrArg (TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n)
    apply Subtype.ext
    rw [coe_scalarRestrictionCocycles, Submodule.coe_add, coe_augmentationPullbackCocycles,
      TauCeti.continuousRelativeCyclicCocycles.coe_toUnitization,
      (TauCeti.continuousUnitizationScalarRestriction 𝕜 A M n).map_add,
      (TauCeti.mem_continuousRelativeCyclicCochains_iff 𝕜 A M).1 ψ.1.2, add_zero]
    exact DFunLike.congr_fun
      (TauCeti.continuousUnitizationScalarRestriction_comp_continuousUnitizationAugmentationPullback
        𝕜 A M n) φ.1
  · exact congrArg (TauCeti.continuousRelativeCyclicCohomology.mk 𝕜 A M n)
      (relativeProjectionCocycles_add_eq 𝕜 A M n φ ψ)

/-- Topological direct-sum splitting of the continuous cyclic cohomology of a forced unitization
into scalar continuous cyclic cohomology and relative continuous cyclic cohomology. -/
def continuousUnitizationCyclicCohomologySplitEquiv (n : ℕ) :
    TauCeti.continuousCyclicCohomology 𝕜 (Unitization 𝕜 A) M n ≃L[𝕜]
      TauCeti.continuousCyclicCohomology 𝕜 𝕜 M n ×
        TauCeti.continuousRelativeCyclicCohomology 𝕜 A M n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      (unitizationSplitCohomologyToFun 𝕜 A M n).toLinearMap
      (unitizationSplitCohomologyInvFun 𝕜 A M n).toLinearMap
      (LinearMap.ext (unitizationSplitCohomology_right_inv 𝕜 A M n))
      (LinearMap.ext fun z ↦ DFunLike.congr_fun (unitizationSplitCohomology_left_inv 𝕜 A M n) z)
  continuous_toFun := (unitizationSplitCohomologyToFun 𝕜 A M n).continuous
  continuous_invFun := (unitizationSplitCohomologyInvFun 𝕜 A M n).continuous

/-- On cocycle classes, the scalar component of `continuousUnitizationCyclicCohomologySplitEquiv`
is induced by scalar restriction. -/
@[simp]
theorem continuousUnitizationCyclicCohomologySplitEquiv_mk_fst (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
    (continuousUnitizationCyclicCohomologySplitEquiv 𝕜 A M n
      (TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n φ)).1 =
      TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n
        ⟨TauCeti.continuousUnitizationScalarRestriction 𝕜 A M n φ.1, by
          rw [TauCeti.mem_continuousCyclicCocycles_iff,
            ← TauCeti.continuousUnitizationScalarRestriction_continuousCyclicHochschildCoboundary,
            (TauCeti.mem_continuousCyclicCocycles_iff 𝕜 (Unitization 𝕜 A) M).1 φ.2, map_zero]⟩ := by
  exact congrArg Prod.fst (unitizationSplitCohomologyToFun_mk 𝕜 A M n φ)

/-- On cocycle classes, the relative component of
`continuousUnitizationCyclicCohomologySplitEquiv` is induced by the relative projection. -/
@[simp]
theorem continuousUnitizationCyclicCohomologySplitEquiv_mk_snd (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 (Unitization 𝕜 A) M n) :
    (continuousUnitizationCyclicCohomologySplitEquiv 𝕜 A M n
      (TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n φ)).2 =
      TauCeti.continuousRelativeCyclicCohomology.mk 𝕜 A M n
        ⟨TauCeti.continuousRelativeCyclicProjection 𝕜 A M n φ.1, by
          rw [TauCeti.mem_continuousRelativeCyclicCocycles_iff,
            ← TauCeti.continuousRelativeCyclicProjection_continuousCyclicHochschildCoboundary,
            (TauCeti.mem_continuousCyclicCocycles_iff 𝕜 (Unitization 𝕜 A) M).1 φ.2, map_zero]⟩ := by
  exact congrArg Prod.snd (unitizationSplitCohomologyToFun_mk 𝕜 A M n φ)

/-- On pairs of cocycle classes, the inverse of `continuousUnitizationCyclicCohomologySplitEquiv`
adds the augmentation pullback of the scalar class and the unitization inclusion of the relative
class. -/
@[simp]
theorem continuousUnitizationCyclicCohomologySplitEquiv_symm_mk (n : ℕ)
    (φ : TauCeti.continuousCyclicCocycles 𝕜 𝕜 M n)
    (ψ : TauCeti.continuousRelativeCyclicCocycles 𝕜 A M n) :
    (continuousUnitizationCyclicCohomologySplitEquiv 𝕜 A M n).symm
        (TauCeti.continuousCyclicCohomology.mk 𝕜 𝕜 M n φ,
          TauCeti.continuousRelativeCyclicCohomology.mk 𝕜 A M n ψ) =
      TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n
        ⟨TauCeti.continuousUnitizationAugmentationPullback 𝕜 A M n φ.1 + ψ.1.1, by
          rw [← coe_augmentationPullbackCocycles 𝕜 A M n φ,
            ← TauCeti.continuousRelativeCyclicCocycles.coe_toUnitization 𝕜 A M ψ,
            ← Submodule.coe_add]
          exact (augmentationPullbackCocycles 𝕜 A M n φ +
            TauCeti.continuousRelativeCyclicCocycles.toUnitization 𝕜 A M n ψ).2⟩ := by
  rw [show (continuousUnitizationCyclicCohomologySplitEquiv 𝕜 A M n).symm _ =
      unitizationSplitCohomologyInvFun 𝕜 A M n _ from rfl,
    unitizationSplitCohomologyInvFun_mk]
  apply congrArg (TauCeti.continuousCyclicCohomology.mk 𝕜 (Unitization 𝕜 A) M n)
  apply Subtype.ext
  rw [Submodule.coe_add, coe_augmentationPullbackCocycles,
    TauCeti.continuousRelativeCyclicCocycles.coe_toUnitization]

end UnitizationSplitting

/-! ### 5. Nontrivial non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for `continuousCyclicToCocyclicComplex` and
`continuousCyclicExtraDegeneracy`: realized by the noncommutative unital topological
`ℝ`-algebra `Matrix (Fin 2) (Fin 2) ℝ` together with the nonzero continuous trace `Matrix.trace`
as a cyclic `0`-cocycle. -/
private theorem exists_continuousCyclic_matrix_witness :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℝ A) (_ : TopologicalSpace A) (_ : ContinuousMul A)
      (_ : (continuousCyclicToCocyclicComplex ℝ A ℝ).ExtraDegeneracy)
      (φ : (continuousCyclicToCocyclicComplex ℝ A ℝ).cyclicCocycles 0),
      (∃ x y : A, x * y ≠ y * x) ∧
        (φ.1.1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ A) ℝ) (fun _ ↦ 1) ≠ 0 := by
  let trMap : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Matrix (Fin 2) (Fin 2) ℝ) ℝ :=
    { toFun := fun a ↦ Matrix.trace (a 0)
      map_update_add' := fun a i x y ↦ by
        obtain rfl := Subsingleton.elim i 0
        simp only [Function.update_self]
        exact Matrix.trace_add x y
      map_update_smul' := fun a i c x ↦ by
        obtain rfl := Subsingleton.elim i 0
        simp only [Function.update_self]
        exact Matrix.trace_smul c x
      cont := (continuous_apply 0).matrix_trace }
  have hcyc :
      trMap ∈ (continuousCyclicToCocyclicComplex ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ).cyclicCochains
        0 := by
    simp
  have hcocyc :
      (⟨trMap, hcyc⟩ :
          (continuousCyclicToCocyclicComplex ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ).cyclicCochains 0) ∈
        (continuousCyclicToCocyclicComplex ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ).cyclicCocycles 0 := by
    rw [Homology.CocyclicCochainComplex.mem_cyclicCocycles_iff,
      continuousCyclicToCocyclicComplex_coboundary]
    ext a
    rw [TauCeti.continuousHochschildCoboundary_apply, TauCeti.hochschildCoboundary_apply]
    change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • Matrix.trace (TauCeti.hochschildFace i a 0) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    have h0 : TauCeti.hochschildFace (0 : Fin 2) a 0 = a 0 * a 1 := by
      rw [← Fin.castSucc_zero, TauCeti.hochschildFace_castSucc]
      simp [Fin.contractNth]
    have h1 : TauCeti.hochschildFace (1 : Fin 2) a 0 = a 1 * a 0 := by
      have hlast : (1 : Fin 2) = Fin.last 1 := rfl
      rw [hlast, TauCeti.hochschildFace_last]
      rfl
    rw [h0, h1, Matrix.trace_mul_comm, add_neg_cancel]
  refine ⟨Matrix (Fin 2) (Fin 2) ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    continuousCyclicExtraDegeneracy ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ,
    ⟨⟨trMap, hcyc⟩, hcocyc⟩, ?_, ?_⟩
  · let e01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)
    let e10 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ)
    refine ⟨e01, e10, fun h ↦ ?_⟩
    have h00 : (e01 * e10) 0 0 = (e10 * e01) 0 0 := congrFun (congrFun h 0) 0
    simp [e01, e10, Matrix.mul_apply, Matrix.single_apply] at h00
  · change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0
    norm_num [Matrix.trace]

private def unitizationSumZeroCochain :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Unitization ℝ ℝ) ℝ where
  toFun a := (a 0).fst + (a 0).snd
  map_update_add' a i x y := by
    fin_cases i
    simp [add_add_add_comm]
  map_update_smul' a i c x := by
    fin_cases i
    simp [mul_add]
  cont := (Unitization.continuous_fst_prod.comp (continuous_apply 0)).add
    (Unitization.continuous_snd_prod.comp (continuous_apply 0))

/-- Non-vacuity witness for `unitizationCyclicReducedSplitEquiv` on `Unitization ℝ ℝ`: an
explicit continuous cyclic `0`-cochain whose scalar and relative splitting components are both
nonzero. -/
private theorem exists_unitizationCyclic_split_witness :
    ∃ φ : (continuousCyclicToCocyclicComplex ℝ (Unitization ℝ ℝ) ℝ).cyclicCochains 0,
      (unitizationCyclicReducedSplitEquiv ℝ ℝ ℝ 0 φ).1 ≠ 0 ∧
      (unitizationCyclicReducedSplitEquiv ℝ ℝ ℝ 0 φ).2 ≠ 0 := by
  let φ : (continuousCyclicToCocyclicComplex ℝ (Unitization ℝ ℝ) ℝ).cyclicCochains 0 :=
    ⟨unitizationSumZeroCochain, by simp⟩
  refine ⟨φ, ?_, ?_⟩
  · intro h
    have h1 : ((unitizationCyclicReducedSplitEquiv ℝ ℝ ℝ 0 φ).1.1 :
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ) (fun _ ↦ 1) = 0 := by
      rw [h]
      rfl
    rw [unitizationCyclicReducedSplitEquiv_fst_apply] at h1
    change ((algebraMap ℝ (Unitization ℝ ℝ) 1).fst + (algebraMap ℝ (Unitization ℝ ℝ) 1).snd) = 0
      at h1
    simp [Unitization.algebraMap_eq_inl] at h1
  · intro h
    have h1 : ((unitizationCyclicReducedSplitEquiv ℝ ℝ ℝ 0 φ).2.1.1 :
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Unitization ℝ ℝ) ℝ)
        (fun _ ↦ Unitization.inr (1 : ℝ)) = 0 := by
      rw [h]
      rfl
    rw [unitizationCyclicReducedSplitEquiv_snd] at h1
    have hproj := congrArg
      (fun ψ : TauCeti.continuousCyclicCochains ℝ (Unitization ℝ ℝ) ℝ 0 ↦
        ψ.1 (fun _ ↦ Unitization.inr (1 : ℝ)))
      (TauCeti.coe_continuousRelativeCyclicProjection ℝ ℝ ℝ
        (continuousCyclicCochainsBridgeEquiv ℝ (Unitization ℝ ℝ) ℝ 0 φ))
    rw [hproj] at h1
    simp only [Submodule.coe_sub, sub_apply,
      TauCeti.continuousUnitizationAugmentationPullback_apply,
      TauCeti.continuousUnitizationScalarRestriction_apply] at h1
    change ((Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).fst +
        (Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).snd) -
      ((algebraMap ℝ (Unitization ℝ ℝ) (Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).fst).fst +
        (algebraMap ℝ (Unitization ℝ ℝ) (Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).fst).snd) = 0
      at h1
    simp [Unitization.algebraMap_eq_inl] at h1

/-- Non-vacuity witness for `continuousUnitizationCyclicCohomologySplitEquiv` on
`Unitization ℝ ℝ`: an explicit degree-zero continuous cyclic cohomology class whose scalar and
relative cohomology components are both nonzero. -/
private theorem exists_unitizationCyclicCohomology_split_witness :
    ∃ z : TauCeti.continuousCyclicCohomology ℝ (Unitization ℝ ℝ) ℝ 0,
      (continuousUnitizationCyclicCohomologySplitEquiv ℝ ℝ ℝ 0 z).1 ≠ 0 ∧
      (continuousUnitizationCyclicCohomologySplitEquiv ℝ ℝ ℝ 0 z).2 ≠ 0 := by
  let φ0 : TauCeti.continuousCyclicCochains ℝ (Unitization ℝ ℝ) ℝ 0 :=
    ⟨unitizationSumZeroCochain, by simp⟩
  have hcocyc : φ0 ∈ TauCeti.continuousCyclicCocycles ℝ (Unitization ℝ ℝ) ℝ 0 := by
    rw [TauCeti.mem_continuousCyclicCocycles_zero_iff]
    intro x y
    change (x * y).fst + (x * y).snd = (y * x).fst + (y * x).snd
    simp only [Unitization.fst_mul, Unitization.snd_mul, smul_eq_mul]
    ring
  let φ : TauCeti.continuousCyclicCocycles ℝ (Unitization ℝ ℝ) ℝ 0 := ⟨φ0, hcocyc⟩
  refine ⟨TauCeti.continuousCyclicCohomology.mk ℝ (Unitization ℝ ℝ) ℝ 0 φ, ?_, ?_⟩
  · rw [continuousUnitizationCyclicCohomologySplitEquiv_mk_fst, ne_eq,
      TauCeti.continuousCyclicCohomology.mk_eq_zero_iff,
      TauCeti.continuousCyclicCoboundaries_zero, Submodule.mem_bot]
    intro h
    have h1 := congrArg
      (fun ψ : TauCeti.continuousCyclicCochains ℝ ℝ ℝ 0 ↦ ψ.1 (fun _ ↦ (1 : ℝ))) h
    simp only [TauCeti.continuousUnitizationScalarRestriction_apply, Submodule.coe_zero,
      zero_apply] at h1
    change ((algebraMap ℝ (Unitization ℝ ℝ) 1).fst + (algebraMap ℝ (Unitization ℝ ℝ) 1).snd) = 0
      at h1
    simp [Unitization.algebraMap_eq_inl] at h1
  · rw [continuousUnitizationCyclicCohomologySplitEquiv_mk_snd, ne_eq,
      TauCeti.continuousRelativeCyclicCohomology.mk_eq_zero_iff,
      TauCeti.continuousRelativeCyclicCoboundaries_zero, Submodule.mem_bot]
    intro h
    have h1 := congrArg
      (fun ψ : TauCeti.continuousRelativeCyclicCochains ℝ ℝ ℝ 0 ↦
        ψ.1.1 (fun _ ↦ Unitization.inr (1 : ℝ))) h
    have hproj := congrArg
      (fun ψ : TauCeti.continuousCyclicCochains ℝ (Unitization ℝ ℝ) ℝ 0 ↦
        ψ.1 (fun _ ↦ Unitization.inr (1 : ℝ)))
      (TauCeti.coe_continuousRelativeCyclicProjection ℝ ℝ ℝ φ.1)
    rw [hproj] at h1
    simp only [Submodule.coe_sub, sub_apply,
      TauCeti.continuousUnitizationAugmentationPullback_apply,
      TauCeti.continuousUnitizationScalarRestriction_apply, Submodule.coe_zero,
      zero_apply] at h1
    change ((Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).fst +
        (Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).snd) -
      ((algebraMap ℝ (Unitization ℝ ℝ) (Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).fst).fst +
        (algebraMap ℝ (Unitization ℝ ℝ) (Unitization.inr (1 : ℝ) : Unitization ℝ ℝ).fst).snd) = 0
      at h1
    simp [Unitization.algebraMap_eq_inl] at h1

end Witnesses

end PaperLib.RingTheory.ContinuousCyclicInterop
