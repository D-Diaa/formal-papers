module

public import PaperLib.AlgebraicGeometry.Cohomology.ClosedShriek
public import PaperLib.AlgebraicGeometry.Cohomology.GrothendieckSerreDuality
public import PaperLib.AlgebraicGeometry.DerivedCategory.DualizingComplex
public import PaperLib.AlgebraicGeometry.DerivedCategory.SerreFunctor
public import PaperLib.AlgebraicGeometry.DerivedCategory.SpecFieldDuality
public import PaperLib.AlgebraicGeometry.DerivedFourierMukai.DerivedCohPerf
public import PaperLib.AlgebraicGeometry.DerivedSheaves.DerivedTensor.SheafTor
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Hypercohomology.Comparison
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Pushforward
public import PaperLib.CategoryTheory.Linear.HomCongr
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# Global/Local `Ext`, Derived Projection Formula, Closed `i^!`, and `Ext` Serre Duality

Building on `PaperLib.AlgebraicGeometry.DerivedFourierMukai.DerivedCohPerf`, this module
develops the derived-sheaf and Grothendieck–Serre duality calculus on schemes under standard Lean
axioms:

1. **Global `Ext`, derived internal `Rℋom`, sheaf `ℰxt`, and vector-bundle `Ext`–cohomology**:
   global `Ext` groups (`Scheme.Modules.globalExt`) with additive and `k`-linear shifted-`Hom`
   equivalences, bounded-below derived internal Hom (`Scheme.Modules.derivedIhomPlus`) and
   hyper-`ℰxt` / sheaf-`ℰxt` functors (`hyperSheafExt`, `sheafExt`), vector-bundle `ihom`
   exactness and higher `ℰxt` vanishing, and the all-degree vector-bundle `Ext`–cohomology
   equivalences `Ext^q_{𝒪_X}(E, G) ≃+ H^q(X, E^∨ ⊗ G)` and
   `Ext^q_{𝒪_X}(E, G) ≃ₗ[k] H^q(X, E^∨ ⊗ G)`.
2. **Exact `D⁺` functors, vector-bundle `Perf` tensoring, flat `D_sg` pullback, derived projection
   formula, and flat base change for `Ext`**:
   exact functoriality `Functor.mapDerivedCategoryPlus` on `D⁺`, vector-bundle tensor stability of
   `Perf(X)` and `Dᵇ_coh(X)`, flat derived pullback on `Dᵇ_coh` and descent to Orlov's singularity
   category `D_sg`, the unconditional derived projection formula
   `Rf_*(-) ⊗ E ≅ Rf_*(f^* E ⊗ -)` on `D⁺`, and flat base change for vector-bundle `Ext` modules.
3. **Closed-immersion Grothendieck–Verdier duality `Ri_* ⊣ i^!` on `D⁺`**:
   bounded-below upper-shriek `i.closedUpperShriekPlus : D⁺(𝒪_P) ⥤ D⁺(𝒪_X)` along any closed
   immersion `i : X ⟶ P` and the genuine derived adjunction
   `i.closedDerivedPushforwardShriekAdj : (pushforward i).mapDerivedCategoryPlus ⊣
   i.closedUpperShriekPlus` via `Adjunction.derived`.
4. **Canonical Serre autoequivalence and smooth projective `Ext` Grothendieck–Serre duality**:
   canonical-twist-and-shift autoequivalences `(-) ⊗ L ⟦d⟧` on `D(𝒪_X)`, `Dᵇ_coh(X)`, and
   `Perf(X)`, full all-pair vector-bundle `Ext` Grothendieck–Serre duality
   `Ext^q(E, F) ≃ₗ[k] Module.Dual k (Ext^{d - q}(F, E ⊗ ω_{X/k}))` (`q ≤ d`) with vanishing above
   `d` under standard Lean axioms, Calabi–Yau `d`-duality, `Spec k` Serre-functor witness, and
   non-proper sharpness witness on `𝔸¹_ℚ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.globalExt`,
  `AlgebraicGeometry.Scheme.Modules.derivedIhomPlus`,
  `AlgebraicGeometry.Scheme.Modules.hyperSheafExt`,
  `AlgebraicGeometry.Scheme.Modules.sheafExt`,
  `AlgebraicGeometry.Scheme.Modules.isZero_sheafExt_succ_of_finiteLocallyFree`,
  `AlgebraicGeometry.Scheme.Modules.extVectorBundleCohomologyAddEquiv`,
  `AlgebraicGeometry.Scheme.Modules.extVectorBundleCohomologyLinearEquiv`.
* `CategoryTheory.Functor.mapDerivedCategoryPlus`,
  `AlgebraicGeometry.Scheme.Modules.derivedPerfect_mapDerivedCategory_tensorLeft`,
  `AlgebraicGeometry.Scheme.Hom.boundedCohFlatPullback`,
  `AlgebraicGeometry.Scheme.Hom.orlovSingularityFlatPullback`,
  `AlgebraicGeometry.Scheme.Hom.derivedProjectionFormulaPlusIso`,
  `AlgebraicGeometry.flatBaseChangeExtLinearEquiv`.
* `AlgebraicGeometry.Scheme.Hom.closedUpperShriekPlus`,
  `AlgebraicGeometry.Scheme.Hom.closedDerivedPushforwardShriekAdj`.
* `AlgebraicGeometry.Scheme.canonicalSerreEquivalence`,
  `AlgebraicGeometry.Scheme.boundedCohSerreEquivalence`,
  `AlgebraicGeometry.Scheme.perfSerreEquivalence`,
  `AlgebraicGeometry.serre_duality_ext_smooth_projective`,
  `AlgebraicGeometry.serre_duality_ext_finrank_eq`,
  `AlgebraicGeometry.serre_duality_ext_calabiYau`,
  `AlgebraicGeometry.specFieldBoundedDerivedFGSerreFunctor`,
  `AlgebraicGeometry.affineLine_rat_ext_serre_duality_sharpness_witness`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.Pretriangulated CategoryTheory.Abelian
open Opposite TopologicalSpace ZeroObject TensorProduct
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe w w' u

/-! ### 1. Global `Ext`, derived internal `Rℋom`, sheaf `ℰxt`, and vector-bundle bridge -/

namespace AlgebraicGeometry.Scheme.Modules

section GlobalAndLocalExt

instance instAdditiveIhom {X : Scheme.{u}} (F : X.Modules) : (ihom F).Additive := by
  have _ : PreservesLimits (ihom F) := (ihom.adjunction F).rightAdjoint_preservesLimits
  exact (ihom F).additive_of_preserves_binary_products

instance instPreservesFiniteLimitsIhom {X : Scheme.{u}} (F : X.Modules) :
    PreservesFiniteLimits (ihom F) := by
  have _ : PreservesLimits (ihom F) := (ihom.adjunction F).rightAdjoint_preservesLimits
  infer_instance

instance instAdditiveTensorLeft {X : Scheme.{u}} (M : X.Modules) : (tensorLeft M).Additive :=
  (ihom.adjunction M).left_adjoint_additive

/-- Global `𝒪_X`-module `Ext^q_{𝒪_X}(F, G)` on a scheme `X` in degree `q : ℕ`. -/
abbrev globalExt {X : Scheme.{u}} [HasExt.{u} X.Modules] (F G : X.Modules) (q : ℕ) : Type u :=
  Ext.{u} F G q

/-- Definitional unfolding of `Scheme.Modules.globalExt`. -/
theorem globalExt_def {X : Scheme.{u}} [HasExt.{u} X.Modules] (F G : X.Modules) (q : ℕ) :
    globalExt F G q = Ext.{u} F G q :=
  rfl

/-- Canonical additive equivalence between `globalExt F G q` and shifted morphisms
`F[0] ⟶ G[0]⟦q⟧` in `DerivedCategory X.Modules`. -/
noncomputable def globalExtAddEquivShiftedHom {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    [HasExt.{u} X.Modules] (F G : X.Modules) (q : ℕ) :
    globalExt F G q ≃+
      ShiftedHom ((DerivedCategory.singleFunctor X.Modules 0).obj F)
        ((DerivedCategory.singleFunctor X.Modules 0).obj G) (q : ℤ) :=
  Ext.homAddEquiv

/-- Over a field `k` with `k`-linear `X.Modules`, `globalExt F G q` is `k`-linearly equivalent to
`ShiftedHom (F[0]) (G[0]) q` in `DerivedCategory X.Modules`. -/
noncomputable def globalExtLinearEquivShiftedHom (k : Type u) [Field k] {X : Scheme.{u}}
    [Linear k X.Modules] [HasDerivedCategory.{w} X.Modules]
    [HasExt.{u} X.Modules] (F G : X.Modules) (q : ℕ) :
    globalExt F G q ≃ₗ[k]
      ShiftedHom ((DerivedCategory.singleFunctor X.Modules 0).obj F)
        ((DerivedCategory.singleFunctor X.Modules 0).obj G) (q : ℤ) :=
  Ext.homLinearEquiv (R := k)

/-- Bounded-below derived internal Hom `Rℋom_{𝒪_X}(F, -) : D⁺(𝒪_X) ⥤ D⁺(𝒪_X)` for `F : X.Modules`,
defined as `(ihom F).rightDerivedFunctorPlus`. -/
@[expose] noncomputable def derivedIhomPlus {X : Scheme.{u}} [HasDerivedCategory X.Modules]
    (F : X.Modules) : DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus X.Modules :=
  (ihom F).rightDerivedFunctorPlus

/-- Definitional unfolding of `Scheme.Modules.derivedIhomPlus`. -/
theorem derivedIhomPlus_def {X : Scheme.{u}} [HasDerivedCategory X.Modules] (F : X.Modules) :
    derivedIhomPlus F = (ihom F).rightDerivedFunctorPlus :=
  rfl

noncomputable instance instCommShiftDerivedIhomPlus {X : Scheme.{u}}
    [HasDerivedCategory X.Modules] (F : X.Modules) : (derivedIhomPlus F).CommShift ℤ :=
  inferInstanceAs ((ihom F).rightDerivedFunctorPlus.CommShift ℤ)

instance instIsTriangulatedDerivedIhomPlus {X : Scheme.{u}} [HasDerivedCategory X.Modules]
    (F : X.Modules) : (derivedIhomPlus F).IsTriangulated :=
  inferInstanceAs ((ihom F).rightDerivedFunctorPlus.IsTriangulated)

/-- The `n`-th hyper-sheaf-`ℰxt` functor `ℝ^n ℋom_{𝒪_X}(F, -) : D⁺(𝒪_X) ⥤ X.Modules` (`n : ℤ`). -/
@[expose] noncomputable def hyperSheafExt {X : Scheme.{u}} [HasDerivedCategory X.Modules]
    (F : X.Modules) (n : ℤ) : DerivedCategory.Plus X.Modules ⥤ X.Modules :=
  (ihom F).rightDerivedPlusCohomology n

/-- Definitional unfolding of `Scheme.Modules.hyperSheafExt`. -/
@[simp]
theorem hyperSheafExt_def {X : Scheme.{u}} [HasDerivedCategory X.Modules] (F : X.Modules)
    (n : ℤ) : hyperSheafExt F n = (ihom F).rightDerivedPlusCohomology n :=
  rfl

/-- Classical sheaf `ℰxt^q_{𝒪_X}(F, G)` (`q : ℕ`) as `((ihom F).rightDerived q).obj G`. -/
@[expose] noncomputable def sheafExt {X : Scheme.{u}} (F G : X.Modules) (q : ℕ) : X.Modules :=
  ((ihom F).rightDerived q).obj G

/-- Definitional unfolding of `Scheme.Modules.sheafExt`. -/
@[simp]
theorem sheafExt_def {X : Scheme.{u}} (F G : X.Modules) (q : ℕ) :
    sheafExt F G q = ((ihom F).rightDerived q).obj G :=
  rfl

/-- Evaluating `hyperSheafExt F q` (`q : ℕ`) on degree-`0` single complexes recovers the classical
right-derived functor `(ihom F).rightDerived q` (`ℰxt^q_{𝒪_X}(F, -)`). -/
noncomputable def singleZeroCompHyperSheafExtIso {X : Scheme.{u}} [HasDerivedCategory X.Modules]
    (F : X.Modules) (q : ℕ) :
    DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ hyperSheafExt F q ≅
      (ihom F).rightDerived q :=
  (ihom F).singleZeroCompRightDerivedPlusCohomologyIso q

/-- In degree `0`, `ℰxt^0_{𝒪_X}(F, G) ≅ ℋom_{𝒪_X}(F, G)` for all `𝒪_X`-modules `F, G`. -/
noncomputable def sheafExtZeroIsoIhom {X : Scheme.{u}} (F G : X.Modules) :
    sheafExt F G 0 ≅ (ihom F).obj G :=
  ((ihom F).rightDerivedZeroIsoSelf).app G

/-- For a finite locally free sheaf `E` on `X`, internal Hom `ihom E.obj` is canonically naturally
isomorphic to `tensorLeft E.dual.obj` (`E^∨ ⊗ -`). -/
noncomputable def ihomFiniteLocallyFreeIsoTensorLeftDual {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) : ihom E.obj ≅ tensorLeft E.dual.obj :=
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let _ := BraidedCategory.exactPairing_swap E.obj E.dual.obj
  (ihom.adjunction E.obj).rightAdjointUniq (tensorLeftAdjunction E.dual.obj E.obj)

/-- **Local `ℰxt` acyclicity of vector bundles**: for any finite locally free sheaf `E` and any
`𝒪_X`-module `G`, `ℰxt^{q+1}_{𝒪_X}(E, G)` vanishes for all `q : ℕ`. -/
theorem isZero_sheafExt_succ_of_finiteLocallyFree {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (G : X.Modules) (q : ℕ) : IsZero (sheafExt E.obj G (q + 1)) := by
  let I : InjectiveResolution G := InjectiveResolution.of G
  have _ : PreservesFiniteLimits (tensorLeft E.dual.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.dual.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.dual.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.dual.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.dual.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.dual.obj)
  let _ : (tensorLeft E.dual.obj).PreservesHomology :=
    Functor.preservesHomologyOfExact (tensorLeft E.dual.obj)
  have hex : (((tensorLeft E.dual.obj).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).ExactAt
      (q + 1) := (I.cocomplex_exactAt_succ q).map (tensorLeft E.dual.obj)
  have hHom0 : IsZero ((((tensorLeft E.dual.obj).mapHomologicalComplex (.up ℕ)).obj
      I.cocomplex).homology (q + 1)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ (q + 1)).mp hex
  have hZ : IsZero (((tensorLeft E.dual.obj).rightDerived (q + 1)).obj G) :=
    hHom0.of_iso (I.isoRightDerivedObj (tensorLeft E.dual.obj) (q + 1))
  let eIso := ihomFiniteLocallyFreeIsoTensorLeftDual E
  let eRD : (ihom E.obj).rightDerived (q + 1) ≅ (tensorLeft E.dual.obj).rightDerived (q + 1) :=
    { hom := NatTrans.rightDerived eIso.hom (q + 1)
      inv := NatTrans.rightDerived eIso.inv (q + 1)
      hom_inv_id := by
        rw [← NatTrans.rightDerived_comp, eIso.hom_inv_id, NatTrans.rightDerived_id]
      inv_hom_id := by
        rw [← NatTrans.rightDerived_comp, eIso.inv_hom_id, NatTrans.rightDerived_id] }
  exact hZ.of_iso (eRD.app G)

/-- For a finite locally free sheaf `E`, `Rℋom_{𝒪_X}(E, G[0]⁺)` collapses to `(ℋom(E, G))[0]⁺`. -/
noncomputable def singleZeroDerivedIhomPlusIso {X : Scheme.{u}} [HasDerivedCategory X.Modules]
    (E : FiniteLocallyFreeSheaf X) (G : X.Modules) :
    (DerivedCategory.Plus.singleFunctor X.Modules 0).obj ((ihom E.obj).obj G) ≅
      (derivedIhomPlus E.obj).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj G) :=
  (ihom E.obj).singleZeroRightDerivedFunctorPlusIso G
    (fun q ↦ isZero_sheafExt_succ_of_finiteLocallyFree E G q)

private noncomputable def extPrecompIsoAddEquiv {C : Type*} [Category* C] [Abelian C]
    [HasExt.{u} C] {A₁ A₂ : C} (e : A₁ ≅ A₂) (B : C) (q : ℕ) :
    Ext.{u} A₁ B q ≃+ Ext.{u} A₂ B q where
  toFun α := Abelian.Ext.comp (Ext.mk₀ e.inv) α (zero_add q)
  invFun β := Abelian.Ext.comp (Ext.mk₀ e.hom) β (zero_add q)
  left_inv α := by
    dsimp only
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add q) (zero_add q), Ext.mk₀_comp_mk₀,
      e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv β := by
    dsimp only
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add q) (zero_add q), Ext.mk₀_comp_mk₀,
      e.inv_hom_id, Ext.mk₀_id_comp]
  map_add' x y := by simp

/-- **All-degree vector-bundle `Ext`–cohomology additive equivalence**: on an arbitrary scheme `X`,
for any finite locally free sheaf `E`, any `𝒪_X`-module `G`, and any `q : ℕ`,
`Ext^q_{𝒪_X}(E, G) ≃+ H^q(X, E^∨ ⊗ G)`. -/
noncomputable def extVectorBundleCohomologyAddEquiv {X : Scheme.{u}} [HasExt.{u} X.Modules]
    (E : FiniteLocallyFreeSheaf X) (G : X.Modules) (q : ℕ) :
    Ext.{u} E.obj G q ≃+ Cohomology (E.dual.obj ⊗ G) q := by
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let _ := BraidedCategory.exactPairing_swap E.obj E.dual.obj
  have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
  have _ : PreservesFiniteLimits (tensorLeft E.dual.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.dual.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.dual.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.dual.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.dual.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.dual.obj)
  exact (extPrecompIsoAddEquiv (ρ_ E.obj).symm G q).trans
    (((tensorLeftAdjunction E.dual.obj E.obj).extEquiv
      (X := 𝟙_ X.Modules) (Y := G) (n := q)).trans
      (extUnitCohomologyAddEquiv X q (E.dual.obj ⊗ G)))

section OverField

open scoped AlgebraicGeometry.SerreDualityProof

private theorem whiskerLeft_globalSectionsSmul' {X : Scheme.{u}} (M A : X.Modules) (r : Γ(X, ⊤)) :
    M ◁ A.globalSectionsSmul r = (M ⊗ A).globalSectionsSmul r := by
  refine ((ihom.adjunction M).homEquiv A (M ⊗ A)).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h1 := ((ihom.adjunction M).unit.naturality (A.globalSectionsSmul r)).symm
  have h2 := globalSectionsSmul_naturality ((ihom.adjunction M).unit.app A) r
  exact h1.trans (h2.trans (congrArg ((ihom.adjunction M).unit.app A ≫ ·)
    (ihom_map_globalSectionsSmul M (M ⊗ A) r).symm))

private noncomputable instance instLinearTensorLeftOverField (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (M : X.Modules) : (tensorLeft M).Linear k where
  map_smul {A _} φ c := by
    change M ◁ (A.globalSectionsSmul (baseRingToGlobalSections k X c) ≫ φ) =
      (M ⊗ A).globalSectionsSmul (baseRingToGlobalSections k X c) ≫ (M ◁ φ)
    rw [MonoidalCategory.whiskerLeft_comp, whiskerLeft_globalSectionsSmul']

/-- **All-degree vector-bundle `Ext`–cohomology `k`-linear equivalence**: over any field `k` and
`k`-scheme `X`, `Ext^q_{𝒪_X}(E, G) ≃ₗ[k] H^q(X, E^∨ ⊗ G)` for every finite locally free sheaf `E`,
every `𝒪_X`-module `G`, and every `q : ℕ`. -/
noncomputable def extVectorBundleCohomologyLinearEquiv (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [HasExt.{u} X.Modules]
    (E : FiniteLocallyFreeSheaf X) (G : X.Modules) (q : ℕ) :
    Ext.{u} E.obj G q ≃ₗ[k] Cohomology (E.dual.obj ⊗ G) q := by
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let _ := BraidedCategory.exactPairing_swap E.obj E.dual.obj
  have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
  have _ : PreservesFiniteLimits (tensorLeft E.dual.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.dual.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.dual.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.dual.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.dual.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.dual.obj)
  let ePre : Ext.{u} E.obj G q ≃ₗ[k] Ext.{u} (E.obj ⊗ 𝟙_ X.Modules) G q :=
    { extPrecompIsoAddEquiv (ρ_ E.obj).symm G q with
      map_smul' := fun c α ↦ by dsimp [extPrecompIsoAddEquiv]; rw [Ext.comp_smul] }
  let eAdj : Ext.{u} (E.obj ⊗ 𝟙_ X.Modules) G q ≃ₗ[k]
      Ext.{u} (SerreDualityProof.structureModule X) (E.dual.obj ⊗ G) q :=
    (tensorLeftAdjunction E.dual.obj E.obj).extLinearEquiv k
      (X := 𝟙_ X.Modules) (Y := G) (n := q)
  exact ePre.trans (eAdj.trans (SerreDualityProof.extUnitCohomologyEquiv k q (E.dual.obj ⊗ G)))

end OverField

end GlobalAndLocalExt

end AlgebraicGeometry.Scheme.Modules

/-! ### 2. Exact `D⁺` functors, vector-bundle `Perf` tensoring, flat `D_sg` pullback, projection
formula, and flat base change -/

namespace CategoryTheory.Functor

section ExactDerivedPlus

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor `G : C ⥤ D` between abelian categories induces a triangulated functor
`G.mapDerivedCategoryPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D`. -/
@[expose] noncomputable def mapDerivedCategoryPlus :
    DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  (DerivedCategory.TStructure.t (C := D)).plus.lift
    (DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory)
    (fun K ↦ DerivedCategory.plus_mapDerivedCategory G K.property)

noncomputable instance instCommShiftMapDerivedCategoryPlus :
    (G.mapDerivedCategoryPlus).CommShift ℤ :=
  ObjectProperty.commShiftLift ..

instance instIsTriangulatedMapDerivedCategoryPlus :
    (G.mapDerivedCategoryPlus).IsTriangulated := by
  dsimp only [mapDerivedCategoryPlus]; infer_instance

/-- Compatibility isomorphism `Qh ⋙ G.mapDerivedCategoryPlus ≅ G.mapHomotopyCategoryPlus ⋙ Qh`. -/
noncomputable def mapDerivedCategoryPlusFactorsh :
    DerivedCategory.Plus.Qh ⋙ G.mapDerivedCategoryPlus ≅
      G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  ((DerivedCategory.TStructure.t (C := D)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ObjectProperty.liftCompιIso _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh C) G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactorsh ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (G.mapHomotopyCategoryPlusCompι).symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.Plus.QhCompιIsoιCompQh D).symm ≪≫
      (Functor.associator _ _ _).symm)

end ExactDerivedPlus

end CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme.Modules

section TensorAndPullback

private theorem isStrictlyPerfect_tensorLeft {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    {P : CochainComplex X.Modules ℤ} (hP : IsStrictlyPerfect X P) :
    IsStrictlyPerfect X (((tensorLeft E.obj).mapHomologicalComplex (.up ℤ)).obj P) := by
  let _ := isMonoidal_isFiniteLocallyFree X
  obtain ⟨a, b, _, _, hfree⟩ := hP
  exact ⟨a, b,
    (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi ↦
      (tensorLeft E.obj).map_isZero (P.isZero_of_isStrictlyGE a i hi),
    (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi ↦
      (tensorLeft E.obj).map_isZero (P.isZero_of_isStrictlyLE b i hi),
    fun n ↦ ObjectProperty.prop_tensor E.property (hfree n)⟩

/-- Tensoring on the left with a finite locally free sheaf `E` preserves `derivedPerfect X`. -/
theorem derivedPerfect_mapDerivedCategory_tensorLeft {X : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] (E : FiniteLocallyFreeSheaf X) :
    have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
      preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
    have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
      (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
    have _ : (tensorLeft E.obj).Additive :=
      (tensorLeft E.obj).additive_of_preserves_binary_products
    ∀ {K : DerivedCategory X.Modules}, derivedPerfect X K →
      derivedPerfect X ((tensorLeft E.obj).mapDerivedCategory.obj K) := by
  dsimp only
  have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
  intro K hK x
  obtain ⟨U, hxU, P, hP, ⟨eP⟩⟩ := hK x
  let _ : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
  let EU : FiniteLocallyFreeSheaf U.toScheme := (FiniteLocallyFreeSheaf.pullback U.ι).obj E
  have _ : PreservesFiniteLimits (tensorLeft EU.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree EU.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft EU.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft EU.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft EU.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft EU.obj)
  have _ : E.obj.IsQuasicoherent :=
    have := E.property.2; SheafOfModules.instIsQuasicoherentOfIsFinitePresentation E.obj
  let eComm : tensorLeft E.obj ⋙ restrictFunctor U.ι ≅
      restrictFunctor U.ι ⋙ tensorLeft EU.obj :=
    Functor.isoWhiskerLeft (tensorLeft E.obj) (restrictFunctorIsoPullback U.ι) ≪≫
      pullbackTensorLeftIso U.ι E.obj ≪≫
      eqToIso (congrArg (fun V ↦ pullback U.ι ⋙ tensorLeft V)
        (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι E).symm) ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback U.ι).symm (tensorLeft EU.obj)
  let ed := Functor.mapDerivedCategoryCompIso (tensorLeft E.obj) (restrictFunctor U.ι) ≪≫
    NatIso.mapDerivedCategory eComm ≪≫
    (Functor.mapDerivedCategoryCompIso (restrictFunctor U.ι) (tensorLeft EU.obj)).symm
  exact ⟨U, hxU, ((tensorLeft EU.obj).mapHomologicalComplex (.up ℤ)).obj P,
    isStrictlyPerfect_tensorLeft EU hP,
    ⟨ed.app K ≪≫ (tensorLeft EU.obj).mapDerivedCategory.mapIso eP ≪≫
      (tensorLeft EU.obj).mapDerivedCategoryFactors.app P⟩⟩

/-- On an Oka-coherent scheme `X`, tensoring on the left with a finite locally free sheaf `E`
preserves `derivedCoherentBounded X` (`Dᵇ_coh(X)`). -/
theorem derivedCoherentBounded_mapDerivedCategory_tensorLeft {X : Scheme.{u}} [X.IsOkaCoherent]
    [HasDerivedCategory.{w} X.Modules] (E : FiniteLocallyFreeSheaf X) :
    have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
      preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
    have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
      (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
    have _ : (tensorLeft E.obj).Additive :=
      (tensorLeft E.obj).additive_of_preserves_binary_products
    ∀ {K : DerivedCategory X.Modules}, derivedCoherentBounded X K →
      derivedCoherentBounded X ((tensorLeft E.obj).mapDerivedCategory.obj K) := by
  dsimp only
  have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
  intro K hK
  refine DerivedCategory.cohomologicalBounded_mapDerivedCategory
    (P := isCoherent X) (Q := isCoherent X) (tensorLeft E.obj) (fun M hM ↦ ?_) hK
  have _ : M.IsCoherent := (isCoherent_apply M).1 hM
  have _ : M.IsFinitePresentation := inferInstance
  have _ : E.obj.IsFinitePresentation := E.property.2
  have _ : (E.obj ⊗ M).IsFinitePresentation := inferInstance
  exact (isCoherent_apply _).2
    ((isCoherent_iff_isFinitePresentation (E.obj ⊗ M)).mpr inferInstance)

end TensorAndPullback

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

section FlatPullbackAndProjectionFormula

/-- Along a flat morphism `f : Y ⟶ X` into an Oka-coherent scheme `Y`, exact derived pullback
restricts to a triangulated functor `f.boundedCohFlatPullback : Dᵇ_coh(X) ⥤ Dᵇ_coh(Y)`. -/
@[expose] noncomputable def boundedCohFlatPullback {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    [Y.IsOkaCoherent] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] :
    X.BoundedDerivedCoh ⥤ Y.BoundedDerivedCoh :=
  (Scheme.Modules.derivedCoherentBounded Y).lift
    ((Scheme.Modules.derivedCoherentBounded X).ι ⋙ (Scheme.Modules.pullback f).mapDerivedCategory)
    (fun E ↦ DerivedCategory.cohomologicalBounded_mapDerivedCategory
      (P := Scheme.Modules.isCoherent X) (Q := Scheme.Modules.isCoherent Y)
      (Scheme.Modules.pullback f)
      (fun M hM ↦ by
        have _ : M.IsCoherent := (Scheme.Modules.isCoherent_apply M).1 hM
        exact (Scheme.Modules.isCoherent_apply _).2 (Scheme.Modules.instIsCoherentPullbackObj f M))
      E.property)

private noncomputable instance instCommShiftBoundedCohFlatPullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    [Flat f] [Y.IsOkaCoherent] [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] :
    (f.boundedCohFlatPullback.{w, w'}).CommShift ℤ :=
  ObjectProperty.commShiftLift ..

private instance instIsTriangulatedBoundedCohFlatPullback {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    [Y.IsOkaCoherent] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] :
    (f.boundedCohFlatPullback.{w, w'}).IsTriangulated := by
  dsimp only [boundedCohFlatPullback, instCommShiftBoundedCohFlatPullback]
  exact (Scheme.Modules.derivedCoherentBounded Y).isTriangulated_lift _ _

private lemma boundedCohFlatPullback_inverts_cohPerfect {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    [Y.IsOkaCoherent] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] :
    X.cohPerfect.trW.IsInvertedBy
      (f.boundedCohFlatPullback.{w, w'} ⋙ Y.orlovSingularityQuotient) := by
  rw [ObjectProperty.trW_isInvertedBy_iff]
  intro E hE
  exact Y.isZero_orlovSingularityQuotient_of_cohPerfect
    (Scheme.Modules.derivedPerfect_pullback_of_flat f hE)

/-- **Flat base-change / pullback functor on Orlov's singularity category**: any flat morphism
`f : Y ⟶ X` into an Oka-coherent scheme `Y` induces a canonical functor
`f.orlovSingularityFlatPullback : D_sg(X) ⥤ D_sg(Y)`. -/
noncomputable def orlovSingularityFlatPullback {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    [Y.IsOkaCoherent] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] :
    X.OrlovSingularityCategory ⥤ Y.OrlovSingularityCategory :=
  Localization.lift (f.boundedCohFlatPullback.{w, w'} ⋙ Y.orlovSingularityQuotient)
    (boundedCohFlatPullback_inverts_cohPerfect f) X.orlovSingularityQuotient

/-- Quotient commutation isomorphism for `f.orlovSingularityFlatPullback`. -/
noncomputable def orlovSingularityFlatPullbackCompIso {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    [Y.IsOkaCoherent] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] :
    X.orlovSingularityQuotient ⋙ f.orlovSingularityFlatPullback.{w, w'} ≅
      f.boundedCohFlatPullback.{w, w'} ⋙ Y.orlovSingularityQuotient :=
  Localization.fac (f.boundedCohFlatPullback.{w, w'} ⋙ Y.orlovSingularityQuotient)
    (boundedCohFlatPullback_inverts_cohPerfect f) X.orlovSingularityQuotient

private lemma preservesInjectives_tensorLeft_finiteLocallyFree {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) : (tensorLeft E.obj).PreservesInjectiveObjects where
  injective_obj {I} _ := by
    let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
    have _ : PreservesFiniteLimits (tensorLeft E.dual.obj) :=
      Scheme.Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.dual.property
    exact Injective.injective_of_adjoint (tensorLeftAdjunction E.obj E.dual.obj) I

/-- **Derived projection formula on `D⁺`**: for ANY morphism of schemes `f : X ⟶ Y` (with no
properness, separatedness, or Noetherian hypotheses) and ANY finite locally free sheaf `E` on `Y`,
there is a canonical natural isomorphism
`Rf_*(-) ⊗ E ≅ Rf_*(f^* E ⊗ -)` of functors `DerivedCategory.Plus X.Modules ⥤
DerivedCategory.Plus Y.Modules`. -/
noncomputable def derivedProjectionFormulaPlusIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]
    (E : FiniteLocallyFreeSheaf Y) :
    have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
      Scheme.Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
    have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
      (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
    have _ : (tensorLeft E.obj).Additive :=
      (tensorLeft E.obj).additive_of_preserves_binary_products
    let fE : FiniteLocallyFreeSheaf X := (FiniteLocallyFreeSheaf.pullback f).obj E
    have _ : PreservesFiniteLimits (tensorLeft fE.obj) :=
      Scheme.Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree fE.property
    have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft fE.obj) :=
      (Adjunction.ofIsLeftAdjoint (tensorLeft fE.obj)).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (tensorLeft fE.obj) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft fE.obj)
    have _ : (tensorLeft fE.obj).Additive :=
      (tensorLeft fE.obj).additive_of_preserves_binary_products
    f.derivedPushforwardPlus ⋙ (tensorLeft E.obj).mapDerivedCategoryPlus ≅
      (tensorLeft ((FiniteLocallyFreeSheaf.pullback f).obj E).obj).mapDerivedCategoryPlus ⋙
        f.derivedPushforwardPlus := by
  dsimp only
  have _ : PreservesFiniteLimits (tensorLeft E.obj) :=
    Scheme.Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree E.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft E.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft E.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft E.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft E.obj)
  let fE : FiniteLocallyFreeSheaf X := (FiniteLocallyFreeSheaf.pullback f).obj E
  have _ : PreservesFiniteLimits (tensorLeft fE.obj) :=
    Scheme.Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree fE.property
  have _ : PreservesColimitsOfSize.{0, 0} (tensorLeft fE.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft fE.obj)).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (tensorLeft fE.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft fE.obj)
  have _ : (tensorLeft fE.obj).PreservesInjectiveObjects :=
    preservesInjectives_tensorLeft_finiteLocallyFree fE
  let P_f := Scheme.Modules.pushforward f
  let T_E := tensorLeft E.obj
  let T_fE := tensorLeft fE.obj
  let Qh_X := DerivedCategory.Plus.Qh (C := X.Modules)
  let Qh_Y := DerivedCategory.Plus.Qh (C := Y.Modules)
  let W_X := HomotopyCategory.Plus.quasiIso X.Modules
  let τ₁ := Functor.natTransOfIsRightDerivedFunctorComp
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P_f ⋙ T_E))) Qh_X Qh_Y Qh_Y W_X
    P_f.rightDerivedFunctorPlusUnith T_E.mapDerivedCategoryPlusFactorsh.inv
    (P_f ⋙ T_E).rightDerivedFunctorPlusUnith
  have hIso₁ : IsIso τ₁ := by
    rw [NatTrans.isIso_iff_isIso_app]; intro Y₀
    let Φ := (InjectiveObject.ι X.Modules).mapHomotopyCategoryPlus
    rw [NatTrans.isIso_app_iff_of_iso τ₁ ((Φ ⋙ Qh_X).objObjPreimageIso Y₀).symm]
    exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ _
  let ePT := FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E
  let τ₂ : (P_f ⋙ T_E).rightDerivedFunctorPlus ≅ (T_fE ⋙ P_f).rightDerivedFunctorPlus :=
    { hom := NatTrans.rightDerivedFunctorPlus ePT.hom
      inv := NatTrans.rightDerivedFunctorPlus ePT.inv
      hom_inv_id := by
        apply Functor.rightDerived_ext _ (P_f ⋙ T_E).rightDerivedFunctorPlusUnith W_X
        rw [Functor.whiskerLeft_comp, NatTrans.rightDerivedFunctorPlus_fach_assoc,
          NatTrans.rightDerivedFunctorPlus_fach, ← Functor.whiskerRight_comp_assoc,
          ← NatTrans.mapHomotopyCategoryPlus_comp, ePT.hom_inv_id,
          NatTrans.mapHomotopyCategoryPlus_id]
        simp
      inv_hom_id := by
        apply Functor.rightDerived_ext _ (T_fE ⋙ P_f).rightDerivedFunctorPlusUnith W_X
        rw [Functor.whiskerLeft_comp, NatTrans.rightDerivedFunctorPlus_fach_assoc,
          NatTrans.rightDerivedFunctorPlus_fach, ← Functor.whiskerRight_comp_assoc,
          ← NatTrans.mapHomotopyCategoryPlus_comp, ePT.inv_hom_id,
          NatTrans.mapHomotopyCategoryPlus_id]
        simp }
  let τ₃ := Functor.natTransOfIsRightDerivedFunctorComp
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (T_fE ⋙ P_f))) Qh_X Qh_X Qh_Y W_X
    T_fE.mapDerivedCategoryPlusFactorsh.inv P_f.rightDerivedFunctorPlusUnith
    (T_fE ⋙ P_f).rightDerivedFunctorPlusUnith
  have hIso₃ : IsIso τ₃ := by
    rw [NatTrans.isIso_iff_isIso_app]; intro Y₀
    let Φ := (InjectiveObject.ι X.Modules).mapHomotopyCategoryPlus
    rw [NatTrans.isIso_app_iff_of_iso τ₃ ((Φ ⋙ Qh_X).objObjPreimageIso Y₀).symm]
    let X₁ := (Φ ⋙ Qh_X).objPreimage Y₀
    have _ : ∀ n : ℤ, Injective ((T_fE.mapHomotopyCategoryPlus.obj (Φ.obj X₁)).obj.as.X n) := by
      obtain ⟨Z, hZ⟩ := X₁
      obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
      intro n
      have hObj : (T_fE.mapHomotopyCategoryPlus.obj
          (Φ.obj ⟨(HomotopyCategory.quotient _ (.up ℤ)).obj K, hZ⟩)).obj.as.X n =
          T_fE.obj (K.X n).obj := rfl
      rw [hObj]
      exact @Functor.PreservesInjectiveObjects.injective_obj _ _ _ _ T_fE ‹_› _ (K.X n).property
    exact Functor.isIso_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ (Φ.obj X₁)
  exact (@asIso _ _ _ _ τ₁ hIso₁).symm ≪≫ τ₂ ≪≫ @asIso _ _ _ _ τ₃ hIso₃

end FlatPullbackAndProjectionFormula

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- **Flat base change for vector-bundle `Ext` over fields**: given a pullback square
`Y = X ×_{Spec k} Spec K` along a field extension `K / k` with `[CompactSpace X]` and
affine diagonal, for any finite locally free sheaf `E` and quasi-coherent `𝒪_X`-module `G`,
`K ⊗[k] Ext^q_{𝒪_X}(E, G) ≃ₗ[K] Ext^q_{𝒪_Y}(g^* E, g^* G)` in every degree `q : ℕ`. -/
noncomputable def flatBaseChangeExtLinearEquiv {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [CompactSpace X]
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] [HasExt.{u} X.Modules]
    {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [HasExt.{u} Y.Modules] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (E : FiniteLocallyFreeSheaf X) (G : X.Modules) [G.IsQuasicoherent] (q : ℕ) :
    let _ := SerreDualityProof.instLinearSchemeModulesOverField k X
    let _ := SerreDualityProof.instLinearSchemeModulesOverField K Y
    K ⊗[k] Ext.{u} E.obj G q ≃ₗ[K]
      Ext.{u} ((FiniteLocallyFreeSheaf.pullback g).obj E).obj
        ((Scheme.Modules.pullback g).obj G) q := by
  let _ := SerreDualityProof.instLinearSchemeModulesOverField k X
  let _ := SerreDualityProof.instLinearSchemeModulesOverField K Y
  have _ : QuasiSeparatedSpace X := (quasiSeparatedSpace_iff_quasiSeparated X).mpr ⟨inferInstance⟩
  have _ : E.dual.obj.IsQuasicoherent :=
    have := E.dual.property.2; SheafOfModules.instIsQuasicoherentOfIsFinitePresentation E.dual.obj
  have _ : (E.dual.obj ⊗ G).IsQuasicoherent := inferInstance
  let eBC : K ⊗[k] Cohomology (E.dual.obj ⊗ G) q ≃ₗ[K]
      Cohomology ((Scheme.Modules.pullback g).obj (E.dual.obj ⊗ G)) q :=
    cohomologyBaseChangeLinearEquiv H (E.dual.obj ⊗ G) q
  let gE : FiniteLocallyFreeSheaf Y := (FiniteLocallyFreeSheaf.pullback g).obj E
  let dIso : (Scheme.Modules.pullback g).obj E.dual.obj ≅ gE.dual.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso g E)
  let ePull : (Scheme.Modules.pullback g).obj (E.dual.obj ⊗ G) ≅
      gE.dual.obj ⊗ (Scheme.Modules.pullback g).obj G :=
    (Scheme.Modules.pullbackTensorLeftIso g E.dual.obj).app G ≪≫
      whiskerRightIso dIso ((Scheme.Modules.pullback g).obj G)
  exact ((Scheme.Modules.extVectorBundleCohomologyLinearEquiv k E G q).baseChange k K _ _).trans
    (eBC.trans ((Scheme.Modules.cohomologyBaseLinearEquivOfIso K ePull q).trans
      (Scheme.Modules.extVectorBundleCohomologyLinearEquiv K gE
        ((Scheme.Modules.pullback g).obj G) q).symm))

end AlgebraicGeometry

/-! ### 3. Closed-immersion Grothendieck–Verdier duality `Ri_* ⊣ i^!` on `D⁺` -/

namespace AlgebraicGeometry.Scheme.Hom

section ClosedShriekDerivedAdjunction

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i]
  [HasDerivedCategory X.Modules] [HasDerivedCategory P.Modules]

/-- **Bounded-below closed-immersion upper-shriek functor** `i^! : D⁺(𝒪_P) ⥤ D⁺(𝒪_X)` for a closed
immersion `i : X ⟶ P`, defined as `(SerreDualityProof.closedShriekZero i).rightDerivedFunctorPlus`.
-/
@[expose] noncomputable def closedUpperShriekPlus :
    DerivedCategory.Plus P.Modules ⥤ DerivedCategory.Plus X.Modules :=
  (SerreDualityProof.closedShriekZero i).rightDerivedFunctorPlus

/-- Definitional unfolding of `Scheme.Hom.closedUpperShriekPlus`. -/
theorem closedUpperShriekPlus_def :
    i.closedUpperShriekPlus = (SerreDualityProof.closedShriekZero i).rightDerivedFunctorPlus :=
  rfl

noncomputable instance instCommShiftClosedUpperShriekPlus :
    i.closedUpperShriekPlus.CommShift ℤ :=
  inferInstanceAs ((SerreDualityProof.closedShriekZero i).rightDerivedFunctorPlus.CommShift ℤ)

instance instIsTriangulatedClosedUpperShriekPlus :
    i.closedUpperShriekPlus.IsTriangulated :=
  inferInstanceAs ((SerreDualityProof.closedShriekZero i).rightDerivedFunctorPlus.IsTriangulated)

private noncomputable def mapHomotopyCategoryPlusAdj {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Additive] [R.Additive] :
    L.mapHomotopyCategoryPlus ⊣ R.mapHomotopyCategoryPlus :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app K := ObjectProperty.homMk
            ((NatTrans.mapHomotopyCategory adj.unit (.up ℤ)).app K.obj)
          naturality {K₁ K₂} f := by
            ext : 1
            rcases K₁ with ⟨X₁, hX₁⟩; rcases K₂ with ⟨X₂, hX₂⟩; rcases f with ⟨f⟩
            obtain ⟨K₁₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₁
            obtain ⟨K₂₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₂
            obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective f
            exact (NatTrans.mapHomotopyCategory adj.unit (.up ℤ)).naturality
              ((HomotopyCategory.quotient C (.up ℤ)).map φ) }
      counit :=
        { app K := ObjectProperty.homMk
            ((NatTrans.mapHomotopyCategory adj.counit (.up ℤ)).app K.obj)
          naturality {K₁ K₂} f := by
            ext : 1
            rcases K₁ with ⟨X₁, hX₁⟩; rcases K₂ with ⟨X₂, hX₂⟩; rcases f with ⟨f⟩
            obtain ⟨K₁₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₁
            obtain ⟨K₂₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₂
            obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient D (.up ℤ)).map_surjective f
            exact (NatTrans.mapHomotopyCategory adj.counit (.up ℤ)).naturality
              ((HomotopyCategory.quotient D (.up ℤ)).map φ) }
      left_triangle := by
        ext K : 2; ext : 1
        rcases K with ⟨X, hX⟩
        obtain ⟨K₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
        let N := (L.mapHomologicalComplex (.up ℤ)).obj K₀
        let M := (L.mapHomologicalComplex (.up ℤ)).obj ((R.mapHomologicalComplex (.up ℤ)).obj N)
        let φ₁ : N ⟶ M :=
          (L.mapHomologicalComplex (.up ℤ)).map ((adj.unit.mapHomologicalComplex (.up ℤ)).app K₀)
        let φ₂ : M ⟶ N := (adj.counit.mapHomologicalComplex (.up ℤ)).app N
        change (HomotopyCategory.quotient D (.up ℤ)).map φ₁ ≫ 𝟙 _ ≫
          (HomotopyCategory.quotient D (.up ℤ)).map φ₂ =
          𝟙 ((HomotopyCategory.quotient D (.up ℤ)).obj N)
        rw [Category.id_comp, ← Functor.map_comp]
        refine Eq.trans ?_ ((HomotopyCategory.quotient D (.up ℤ)).map_id N)
        congr 1; ext n; dsimp [φ₁, φ₂, N]; exact adj.left_triangle_components (K₀.X n)
      right_triangle := by
        ext K : 2; ext : 1
        rcases K with ⟨X, hX⟩
        obtain ⟨K₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
        let N := (R.mapHomologicalComplex (.up ℤ)).obj K₀
        let M := (R.mapHomologicalComplex (.up ℤ)).obj ((L.mapHomologicalComplex (.up ℤ)).obj N)
        let ψ₁ : N ⟶ M := (adj.unit.mapHomologicalComplex (.up ℤ)).app N
        let ψ₂ : M ⟶ N :=
          (R.mapHomologicalComplex (.up ℤ)).map ((adj.counit.mapHomologicalComplex (.up ℤ)).app K₀)
        change (HomotopyCategory.quotient C (.up ℤ)).map ψ₁ ≫ 𝟙 _ ≫
          (HomotopyCategory.quotient C (.up ℤ)).map ψ₂ =
          𝟙 ((HomotopyCategory.quotient C (.up ℤ)).obj N)
        rw [Category.id_comp, ← Functor.map_comp]
        refine Eq.trans ?_ ((HomotopyCategory.quotient C (.up ℤ)).map_id N)
        congr 1; ext n; dsimp [ψ₁, ψ₂, N]; exact adj.right_triangle_components (K₀.X n) }

/-- Along a closed immersion `i : X ⟶ P`, `i.derivedPushforwardPlus` (`Ri_*`) is canonically
naturally isomorphic to the exact functor `(Scheme.Modules.pushforward i).mapDerivedCategoryPlus`.
-/
noncomputable def closedDerivedPushforwardIsoMapPlus :
    have _ : PreservesFiniteLimits (Scheme.Modules.pushforward i) :=
      Functor.preservesFiniteLimits_of_preservesHomology (Scheme.Modules.pushforward i)
    have _ : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pushforward i) :=
      (SerreDualityProof.closedPushforwardShriekAdj i).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (Scheme.Modules.pushforward i) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (Scheme.Modules.pushforward i)
    i.derivedPushforwardPlus ≅ (Scheme.Modules.pushforward i).mapDerivedCategoryPlus := by
  dsimp only
  have _ : PreservesFiniteLimits (Scheme.Modules.pushforward i) :=
    Functor.preservesFiniteLimits_of_preservesHomology (Scheme.Modules.pushforward i)
  have _ : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pushforward i) :=
    (SerreDualityProof.closedPushforwardShriekAdj i).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (Scheme.Modules.pushforward i) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (Scheme.Modules.pushforward i)
  let G := Scheme.Modules.pushforward i
  have _ : G.mapDerivedCategoryPlus.IsRightDerivedFunctor
      G.mapDerivedCategoryPlusFactorsh.inv (HomotopyCategory.Plus.quasiIso X.Modules) :=
    Functor.isRightDerivedFunctor_of_inverts _ G.mapDerivedCategoryPlus
      G.mapDerivedCategoryPlusFactorsh
  exact Functor.rightDerivedUnique G.rightDerivedFunctorPlus G.mapDerivedCategoryPlus
    G.rightDerivedFunctorPlusUnith G.mapDerivedCategoryPlusFactorsh.inv
    (HomotopyCategory.Plus.quasiIso X.Modules)

/-- **Closed-immersion Grothendieck–Verdier derived adjunction `i_* ⊣ i^!`** on `D⁺`: for any closed
immersion `i : X ⟶ P`, `(Scheme.Modules.pushforward i).mapDerivedCategoryPlus` is left adjoint to
`i.closedUpperShriekPlus`. -/
noncomputable def closedDerivedPushforwardShriekAdj :
    have _ : PreservesFiniteLimits (Scheme.Modules.pushforward i) :=
      Functor.preservesFiniteLimits_of_preservesHomology (Scheme.Modules.pushforward i)
    have _ : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pushforward i) :=
      (SerreDualityProof.closedPushforwardShriekAdj i).leftAdjoint_preservesColimits
    have _ : PreservesFiniteColimits (Scheme.Modules.pushforward i) :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (Scheme.Modules.pushforward i)
    (Scheme.Modules.pushforward i).mapDerivedCategoryPlus ⊣ i.closedUpperShriekPlus := by
  dsimp only
  have _ : PreservesFiniteLimits (Scheme.Modules.pushforward i) :=
    Functor.preservesFiniteLimits_of_preservesHomology (Scheme.Modules.pushforward i)
  have _ : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pushforward i) :=
    (SerreDualityProof.closedPushforwardShriekAdj i).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (Scheme.Modules.pushforward i) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (Scheme.Modules.pushforward i)
  let G := Scheme.Modules.pushforward i
  let F := SerreDualityProof.closedShriekZero i
  let G' := G.mapDerivedCategoryPlus
  let F' := F.rightDerivedFunctorPlus
  let W₁ := HomotopyCategory.Plus.quasiIso X.Modules
  let W₂ := HomotopyCategory.Plus.quasiIso P.Modules
  let α := G.mapDerivedCategoryPlusFactorsh.hom
  let β := F.rightDerivedFunctorPlusUnith
  have _ : G'.IsLeftDerivedFunctor α W₁ :=
    Functor.isLeftDerivedFunctor_of_inverts W₁ G' G.mapDerivedCategoryPlusFactorsh
  have _ : (G' ⋙ F').IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α F') W₁ :=
    Functor.isLeftDerivedFunctor_of_inverts W₁ (G' ⋙ F')
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight G.mapDerivedCategoryPlusFactorsh F')
  have _ : (F' ⋙ G').IsRightDerivedFunctor
      (Functor.whiskerRight β G' ≫ (Functor.associator _ _ _).hom) W₂ :=
    (HomotopyCategory.Plus.localizerMorphism_derives
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙ G')).isRightDerivedFunctor_of_isIso _
      (fun X₁ ↦ by
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Category.comp_id]
        infer_instance)
  exact (mapHomotopyCategoryPlusAdj (SerreDualityProof.closedPushforwardShriekAdj i)).derived
    (G' := G') (F' := F') W₁ W₂ α β

end ClosedShriekDerivedAdjunction

end AlgebraicGeometry.Scheme.Hom

/-! ### 4. Canonical Serre autoequivalence and smooth projective `Ext` Grothendieck–Serre duality -/

namespace AlgebraicGeometry.Scheme

section SerreAutoequivalences

/-- For any invertible sheaf `L` on `X` and `d : ℤ`, the canonical-twist-and-shift autoequivalence
`(-) ⊗ L ⟦d⟧` on `DerivedCategory X.Modules`. -/
@[expose] noncomputable def canonicalSerreEquivalence (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] (L : InvertibleSheaf X) (d : ℤ) :
    DerivedCategory X.Modules ≌ DerivedCategory X.Modules :=
  let EL : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let EL' : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
  let _ : PreservesFiniteLimits (tensorLeft EL.obj) :=
    Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree EL.property
  let _ : PreservesColimitsOfSize.{0, 0} (tensorLeft EL.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft EL.obj)).leftAdjoint_preservesColimits
  let _ : PreservesFiniteColimits (tensorLeft EL.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft EL.obj)
  let _ : PreservesFiniteLimits (tensorLeft EL'.obj) :=
    Modules.preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree EL'.property
  let _ : PreservesColimitsOfSize.{0, 0} (tensorLeft EL'.obj) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft EL'.obj)).leftAdjoint_preservesColimits
  let _ : PreservesFiniteColimits (tensorLeft EL'.obj) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (tensorLeft EL'.obj)
  let eCancel₂ : EL.obj ⊗ EL'.obj ≅ 𝟙_ X.Modules :=
    whiskerLeftIso L.obj (eqToIso L.dual_obj) ≪≫ L.evaluationDualIsoSheaf
  let eCancel₁ : EL'.obj ⊗ EL.obj ≅ 𝟙_ X.Modules :=
    (β_ EL'.obj EL.obj) ≪≫ eCancel₂
  let η : 𝟭 X.Modules ≅ tensorLeft EL.obj ⋙ tensorLeft EL'.obj :=
    NatIso.ofComponents (fun M ↦ (λ_ M).symm ≪≫ whiskerRightIso eCancel₁.symm M ≪≫
        α_ EL'.obj EL.obj M)
      (fun {M N} f ↦ by
        dsimp [EL, EL', whiskerRightIso]
        rw [leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
          associator_naturality_right]
        simp only [Category.assoc])
  let ε : tensorLeft EL'.obj ⋙ tensorLeft EL.obj ≅ 𝟭 X.Modules :=
    NatIso.ofComponents (fun M ↦ (α_ EL.obj EL'.obj M).symm ≪≫ whiskerRightIso eCancel₂ M ≪≫ λ_ M)
      (fun {M N} f ↦ by
        dsimp [EL, EL', whiskerRightIso]
        rw [associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
          leftUnitor_naturality]
        simp only [Category.assoc])
  let eqTensor : DerivedCategory X.Modules ≌ DerivedCategory X.Modules :=
    CategoryTheory.Equivalence.mk
      (tensorLeft EL.obj).mapDerivedCategory (tensorLeft EL'.obj).mapDerivedCategory
      ((Functor.mapDerivedCategoryIdIso _).symm ≪≫ NatIso.mapDerivedCategory η ≪≫
        (Functor.mapDerivedCategoryCompIso _ _).symm)
      (Functor.mapDerivedCategoryCompIso _ _ ≪≫ NatIso.mapDerivedCategory ε ≪≫
        Functor.mapDerivedCategoryIdIso _)
  eqTensor.trans (shiftEquiv (DerivedCategory X.Modules) d)

/-- Restriction of `canonicalSerreEquivalence X L d` to `X.BoundedDerivedCoh` (`Dᵇ_coh(X)`) on an
Oka-coherent scheme `X`. -/
noncomputable def boundedCohSerreEquivalence (X : Scheme.{u}) [X.IsOkaCoherent]
    [HasDerivedCategory.{w} X.Modules] (L : InvertibleSheaf X) (d : ℤ) :
    X.BoundedDerivedCoh ≌ X.BoundedDerivedCoh := by
  let EL : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let EL' : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
  let S := canonicalSerreEquivalence.{w} X L d
  let F_sub : X.BoundedDerivedCoh ⥤ X.BoundedDerivedCoh :=
    (Modules.derivedCoherentBounded X).lift
      ((Modules.derivedCoherentBounded X).ι ⋙ S.functor)
      (fun E ↦ ((Modules.derivedCoherentBounded X).prop_shift_iff d _).mp
        ((Modules.derivedCoherentBounded X).le_shift d _
          (Modules.derivedCoherentBounded_mapDerivedCategory_tensorLeft EL E.property)))
  let G_sub : X.BoundedDerivedCoh ⥤ X.BoundedDerivedCoh :=
    (Modules.derivedCoherentBounded X).lift
      ((Modules.derivedCoherentBounded X).ι ⋙ S.inverse)
      (fun E ↦ Modules.derivedCoherentBounded_mapDerivedCategory_tensorLeft EL'
        (((Modules.derivedCoherentBounded X).prop_shift_iff (-d) _).mp
          ((Modules.derivedCoherentBounded X).le_shift (-d) _ E.property)))
  exact CategoryTheory.Equivalence.mk F_sub G_sub
    (((Modules.derivedCoherentBounded X).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (Modules.derivedCoherentBounded X).ι S.unitIso))
    (((Modules.derivedCoherentBounded X).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (Modules.derivedCoherentBounded X).ι S.counitIso))

/-- Restriction of `canonicalSerreEquivalence X L d` to `X.PerfComplexCat` (`Perf(X)`) on any
scheme `X`. -/
noncomputable def perfSerreEquivalence (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
    (L : InvertibleSheaf X) (d : ℤ) :
    X.PerfComplexCat ≌ X.PerfComplexCat := by
  let EL : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let EL' : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L.dual
  let S := canonicalSerreEquivalence.{w} X L d
  let F_sub : X.PerfComplexCat ⥤ X.PerfComplexCat :=
    (Modules.derivedPerfect X).lift ((Modules.derivedPerfect X).ι ⋙ S.functor)
      (fun E ↦ ((Modules.derivedPerfect X).prop_shift_iff d _).mp
        ((Modules.derivedPerfect X).le_shift d _
          (Modules.derivedPerfect_mapDerivedCategory_tensorLeft EL E.property)))
  let G_sub : X.PerfComplexCat ⥤ X.PerfComplexCat :=
    (Modules.derivedPerfect X).lift ((Modules.derivedPerfect X).ι ⋙ S.inverse)
      (fun E ↦ Modules.derivedPerfect_mapDerivedCategory_tensorLeft EL'
        (((Modules.derivedPerfect X).prop_shift_iff (-d) _).mp
          ((Modules.derivedPerfect X).le_shift (-d) _ E.property)))
  exact CategoryTheory.Equivalence.mk F_sub G_sub
    (((Modules.derivedPerfect X).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (Modules.derivedPerfect X).ι S.unitIso))
    (((Modules.derivedPerfect X).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (Modules.derivedPerfect X).ι S.counitIso))

end SerreAutoequivalences

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

section ExtSerreDuality

open scoped AlgebraicGeometry.SerreDualityProof

/-- **All-pair `Ext` Grothendieck–Serre duality on smooth projective schemes** (under standard Lean
axioms): let `X` be a smooth projective `k`-scheme of relative dimension `d` over a field `k`, and
let `E, F : FiniteLocallyFreeSheaf X`. Then:
1. for every `q ≤ d`, there exists a `k`-linear equivalence
   `Ext^q_{𝒪_X}(E, F) ≃ₗ[k] Module.Dual k (Ext^{d - q}_{𝒪_X}(F, E ⊗ ω_{X/k}))`;
2. for every `q > d`, `Ext^q_{𝒪_X}(E, F)` vanishes (`Subsingleton`). -/
theorem serre_duality_ext_smooth_projective (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [HasExt.{u} X.Modules] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (E F : FiniteLocallyFreeSheaf X) :
    (∀ q : ℕ, q ≤ d →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Nonempty (Ext.{u} E.obj F.obj q ≃ₗ[k]
        Module.Dual k (Ext.{u} F.obj (E.obj ⊗ (canonicalSheaf k X).obj) (d - q)))) ∧
    (∀ q : ℕ, d < q → Subsingleton (Ext.{u} E.obj F.obj q)) := by
  let H : FiniteLocallyFreeSheaf X := E.dual ⊗ F
  obtain ⟨hDual, hVan⟩ := serre_duality_smooth_projective k X d H
  refine ⟨fun q hq ↦ ?_, fun q hq ↦
    (Scheme.Modules.extVectorBundleCohomologyLinearEquiv k E F.obj q).toEquiv.subsingleton_congr.mpr
      (hVan q hq)⟩
  let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  obtain ⟨eSD⟩ := hDual q hq
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual H
  let _ := BraidedCategory.exactPairing_swap H.obj H.dual.obj
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual F
  let _ := BraidedCategory.exactPairing_swap F.obj F.dual.obj
  let eL : tensorLeft H.obj ≅ tensorLeft F.obj ⋙ tensorLeft E.dual.obj :=
    NatIso.ofComponents (fun M ↦ α_ E.dual.obj F.obj M)
      (fun f ↦ associator_naturality_right E.dual.obj F.obj f)
  let eR : tensorLeft H.dual.obj ≅ tensorLeft E.obj ⋙ tensorLeft F.dual.obj :=
    (tensorLeftAdjunction H.dual.obj H.obj).rightAdjointUniq
      (((tensorLeftAdjunction F.dual.obj F.obj).comp
        (tensorLeftAdjunction E.obj E.dual.obj)).ofNatIsoLeft eL.symm)
  let ω := (canonicalSheaf k X).obj
  let eCoh : Cohomology (H.dual.obj ⊗ ω) (d - q) ≃ₗ[k]
      Ext.{u} F.obj (E.obj ⊗ ω) (d - q) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eR.app ω) (d - q)).trans
      (Scheme.Modules.extVectorBundleCohomologyLinearEquiv k F (E.obj ⊗ ω) (d - q)).symm
  exact ⟨(Scheme.Modules.extVectorBundleCohomologyLinearEquiv k E F.obj q).trans
    (eSD.trans eCoh.symm.dualMap)⟩

/-- Dimension symmetry `finrank_k Ext^q(E, F) = finrank_k Ext^{d - q}(F, E ⊗ ω_{X/k})` for `q ≤ d`
on a smooth projective `k`-scheme `X` of relative dimension `d`. -/
theorem serre_duality_ext_finrank_eq (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [HasExt.{u} X.Modules] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (E F : FiniteLocallyFreeSheaf X) {q : ℕ} (hq : q ≤ d) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Module.finrank k (Ext.{u} E.obj F.obj q) =
      Module.finrank k (Ext.{u} F.obj (E.obj ⊗ (canonicalSheaf k X).obj) (d - q)) := by
  let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let H : FiniteLocallyFreeSheaf X := E.dual ⊗ F
  have hFR := ((serre_duality_amplitude_finrank_and_vanishing k X d H).2.2.1 q hq).1
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual H
  let _ := BraidedCategory.exactPairing_swap H.obj H.dual.obj
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual E
  let _ := FiniteLocallyFreeSheaf.exactPairingObjDual F
  let _ := BraidedCategory.exactPairing_swap F.obj F.dual.obj
  let eL : tensorLeft H.obj ≅ tensorLeft F.obj ⋙ tensorLeft E.dual.obj :=
    NatIso.ofComponents (fun M ↦ α_ E.dual.obj F.obj M)
      (fun f ↦ associator_naturality_right E.dual.obj F.obj f)
  let eR : tensorLeft H.dual.obj ≅ tensorLeft E.obj ⋙ tensorLeft F.dual.obj :=
    (tensorLeftAdjunction H.dual.obj H.obj).rightAdjointUniq
      (((tensorLeftAdjunction F.dual.obj F.obj).comp
        (tensorLeftAdjunction E.obj E.dual.obj)).ofNatIsoLeft eL.symm)
  let ω := (canonicalSheaf k X).obj
  let eCoh : Cohomology (H.dual.obj ⊗ ω) (d - q) ≃ₗ[k]
      Ext.{u} F.obj (E.obj ⊗ ω) (d - q) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eR.app ω) (d - q)).trans
      (Scheme.Modules.extVectorBundleCohomologyLinearEquiv k F (E.obj ⊗ ω) (d - q)).symm
  exact (Scheme.Modules.extVectorBundleCohomologyLinearEquiv k E F.obj q).finrank_eq.trans
    (hFR.trans eCoh.finrank_eq)

/-- **Calabi–Yau `d`-duality on vector-bundle `Ext`**: if `ω_{X/k} ≅ 𝒪_X` (`canonicalSheaf k X` is
trivial in `LineBundleClass X`), then `Ext^q(E, F) ≃ₗ[k] Module.Dual k (Ext^{d - q}(F, E))` for all
`q ≤ d`. -/
theorem serre_duality_ext_calabiYau (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [HasExt.{u} X.Modules] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (hCY : let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      Nonempty ((canonicalSheaf k X).obj ≅ 𝟙_ X.Modules))
    (E F : FiniteLocallyFreeSheaf X) {q : ℕ} (hq : q ≤ d) :
    Nonempty (Ext.{u} E.obj F.obj q ≃ₗ[k] Module.Dual k (Ext.{u} F.obj E.obj (d - q))) := by
  let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  obtain ⟨eCY⟩ := hCY
  obtain ⟨eSD⟩ := (serre_duality_ext_smooth_projective k X d E F).1 q hq
  let eTriv : E.obj ⊗ (canonicalSheaf k X).obj ≅ E.obj := whiskerLeftIso E.obj eCY ≪≫ ρ_ E.obj
  let eCoh : Ext.{u} F.obj (E.obj ⊗ (canonicalSheaf k X).obj) (d - q) ≃ₗ[k]
      Ext.{u} F.obj E.obj (d - q) :=
    (Scheme.Modules.extVectorBundleCohomologyLinearEquiv k F _ (d - q)).trans
      ((Scheme.Modules.cohomologyBaseLinearEquivOfIso k (whiskerLeftIso F.dual.obj eTriv)
        (d - q)).trans
        (Scheme.Modules.extVectorBundleCohomologyLinearEquiv k F E.obj (d - q)).symm)
  exact ⟨eSD.trans eCoh.symm.dualMap⟩

/-- Explicit Bondal–Kapranov `SerreFunctor` witness on `Dᵇ(mod-k)` (`d = 0` point base case). -/
noncomputable def specFieldBoundedDerivedFGSerreFunctor (k : Type u) [Field k]
    [HasDerivedCategory (FGModuleCat.{u} k)] :
    SerreFunctor k (DerivedCategory.Bounded (FGModuleCat.{u} k)) :=
  CategoryTheory.BoundedDerivedFGMod.serreFunctor k

/-- **Hypothesis-sharpness witness for `Ext` Grothendieck–Serre duality on non-proper `𝔸¹_ℚ`**:
on `X = Spec ℚ[X₀]` (`d = 1`), `Ext^0(𝒪_X, 𝒪_X)` is NOT `ℚ`-linearly isomorphic to
`Module.Dual ℚ (Ext^1(𝒪_X, 𝒪_X ⊗ ω_{X/ℚ}))`. -/
theorem affineLine_rat_ext_serre_duality_sharpness_witness :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℚ))
    let _ : HasExt.{0} X.Modules := hasExt_of_enoughInjectives.{0} X.Modules
    let E : FiniteLocallyFreeSheaf X :=
      (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)
    let _ := SerreDualityProof.instLinearSchemeModulesOverField ℚ X
    SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℚ)) ∧
      ¬ IsProper (X ↘ Spec (.of ℚ)) ∧
      ¬ Nonempty (Ext.{0} E.obj E.obj 0 ≃ₗ[ℚ]
        Module.Dual ℚ (Ext.{0} E.obj (E.obj ⊗ (canonicalSheaf ℚ X).obj) 1)) := by
  intro X _ E _
  obtain ⟨hSm, hNotProp, _, _⟩ := affineLine_rat_serre_duality_sharpness_witness
  refine ⟨hSm, hNotProp, ?_⟩
  rintro ⟨eExt⟩
  let ω := (canonicalSheaf ℚ X).obj
  let F_bdl : FiniteLocallyFreeSheaf X :=
    E.dual ⊗ (E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj (canonicalSheaf ℚ X))
  have _ : (E.dual.obj ⊗ (E.obj ⊗ ω)).IsQuasicoherent :=
    show F_bdl.obj.IsQuasicoherent from inferInstance
  have _ : Subsingleton (Cohomology (E.dual.obj ⊗ (E.obj ⊗ ω)) 1) :=
    (Scheme.Modules.isCohomologicallyAcyclic_of_isAffine _).subsingleton_cohomology_of_pos
      Nat.one_pos
  have _ : Subsingleton (Ext.{0} E.obj (E.obj ⊗ ω) 1) :=
    (Scheme.Modules.extVectorBundleCohomologyLinearEquiv ℚ E (E.obj ⊗ ω) 1).toEquiv.subsingleton
  have _ : Subsingleton (Module.Dual ℚ (Ext.{0} E.obj (E.obj ⊗ ω) 1)) :=
    (Module.subsingleton_dual_iff ℚ).mpr inferInstance
  have _ : Subsingleton (Ext.{0} E.obj E.obj 0) := eExt.toEquiv.subsingleton
  have hSubEnd : Subsingleton (E.obj ⟶ E.obj) := Ext.homEquiv₀.symm.subsingleton
  have hZeroE : IsZero E.obj := (IsZero.iff_id_eq_zero E.obj).mpr (hSubEnd.elim (𝟙 E.obj) 0)
  let R := CommRingCat.of (MvPolynomial (Fin 1) ℚ)
  have _ : (moduleSpecΓFunctor (R := R)).IsRightAdjoint :=
    (tilde.adjunction (R := R)).isRightAdjoint
  have _ : (moduleSpecΓFunctor (R := R)).Additive :=
    (moduleSpecΓFunctor (R := R)).additive_of_preserves_binary_products
  have hZeroR : IsZero (ModuleCat.of R R) :=
    ((moduleSpecΓFunctor (R := R)).map_isZero
      (hZeroE.of_iso (tildeSelf (R := R) ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm))).of_iso
      ((tilde.toTildeΓNatIso (R := R)).app (ModuleCat.of R R))
  have hId0 : 𝟙 (ModuleCat.of R R) = 0 := (IsZero.iff_id_eq_zero _).mp hZeroR
  exact one_ne_zero (congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦
    f (1 : MvPolynomial (Fin 1) ℚ)) hId0)

end ExtSerreDuality

end AlgebraicGeometry
