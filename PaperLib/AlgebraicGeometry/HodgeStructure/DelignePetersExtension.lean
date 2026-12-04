/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.LogarithmicExtension
public import TauCeti.Geometry.Hodge.Polarization
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deligne–Peters Logarithmic Extensions, Griffiths Heights, and Sharpness Witnesses

Formalizes variations of Hodge structures on punctured smooth projective complex curves, canonical
upper and lower Deligne–Griffiths extensions along `D_+ = {0 ≤ Re z < 1}` and
`D_- = {-1 < Re z ≤ 0}`, the monotonicity inequality `ht_{GK,-}(𝕍) ≤ ht_{GK,+}(𝕍)` and coincidence
for unipotent monodromy, Kato's stable Griffiths height over ramified covers, geometric cohomology
VHS packages, and authentic positive/negative carrier witnesses on `ℙ¹_ℂ` and `𝔸¹_ℂ`, all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 4**: `VariationOfHodgeOnPuncturedCurve` (with integral fiber lattices, base-change
  maps, Hodge structures coupled to `hodgeFiltration`, Griffiths transversality, polarization, and
  flatness), `FiltrationExtension`, paired `DeligneVHSExtensions` with horizontal inclusion
  `𝒱̄_- ↪ 𝒱̄_+`, `lowerGriffithsHeight_le_upperGriffithsHeight`, `RamifiedCurveCover`,
  `UnipotentCoverExtension.stableGriffithsHeight`, and `GeometricCohomologyVHS`.
* **Section 5**: Positive and negative separation witnesses (`not_isModIntFundDomain_*`,
  `not_isPolarization_neg_mul_tate_zero`,
  `not_logarithmicExtension_zero_residue_of_neg_one_monodromy`,
  `exists_affineLine_griffithsTransverse_not_flat`, and the complete `ℙ¹_ℂ` VHS and
  Deligne extension witness `trivialDeligneVHSExtensionsProjectiveLineEmpty`).

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in
  Mathematics **163**, Springer-Verlag, Berlin, 1970, `doi:10.1007/bfb0061194`.
* W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, Invent. Math.
  **22** (1973), 211–319, `doi:10.1007/bf01389674`.
* C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete **52**, Springer-Verlag, Berlin, 2008, `doi:10.1007/978-3-540-77017-6`.
* K. Kato and S. Usui, *Classifying Spaces of Degenerating Polarized Hodge Structures*, Annals of
  Mathematics Studies **169**, Princeton University Press, 2009, `doi:10.1515/9781400837113`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace PaperLib.AlgebraicGeometry.HodgeStructure

open scoped PaperLib.AlgebraicGeometry.HodgeStructure

/-! ### Section 4: Variations of Hodge Structures, Deligne Extensions, and Griffiths Heights -/

section VariationOfHodgeStructures

/-- A variation of Hodge structures `𝕍 = (V_ℤ, ∇, ℱ^•)` of weight `n` and rank `r` over `C°`. -/
structure VariationOfHodgeOnPuncturedCurve (P : PuncturedComplexCurve) (n r : ℕ) where
  /-- Underlying flat vector bundle `(𝒱, ∇)` on `C°` with local monodromies. -/
  flatBundle : FlatBundleOnPuncturedCurve P r
  /-- Locally split Hodge filtration `ℱ^•` of length `n` on `C°`. -/
  hodgeFiltration : LocallySplitFiltration P.complementOpens n
  totalRank_eq : hodgeFiltration.rk 0 = r
  /-- Identification `ℱ^0 ≅ 𝒱` of rank-`r` vector bundles on `C°`. -/
  stepZeroIso :
    hodgeFiltration.step 0 ≅ FixedRank.castRank totalRank_eq.symm flatBundle.bundle
  griffiths_transverse :
    IsGriffithsTransverseFiltration flatBundle.conn hodgeFiltration
      (fixedRankObjIso stepZeroIso ≪≫
        eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
          (FixedRank.castRank_obj totalRank_eq.symm flatBundle.bundle)))
  /-- Integral fiber lattice `V_{ℤ,s}` at each complex point `s ∈ C°(ℂ)`. -/
  fiberLattice : ComplexPoint P.complementOpens → Type
  /-- Additive commutative group structure on each integral fiber lattice `V_{ℤ,s}`. -/
  fiberLatticeAddCommGroup : ∀ s, AddCommGroup (fiberLattice s)
  /-- Canonical `ℤ`-linear lattice embedding `V_{ℤ,s} →ₗ[ℤ] 𝒱(s)` at each `s ∈ C°(ℂ)`. -/
  fiberLatticeMap : ∀ s : ComplexPoint P.complementOpens,
    let _ := fiberLatticeAddCommGroup s
    fiberLattice s →ₗ[ℤ] ComplexFiber flatBundle.bundle.obj.obj s
  fiberLattice_isBaseChange : ∀ s : ComplexPoint P.complementOpens,
    let _ := fiberLatticeAddCommGroup s
    IsBaseChange ℂ (fiberLatticeMap s)
  /-- Pure weight-`n` Hodge structure on each fiber `𝒱(s)` compatible with `V_{ℤ,s}`. -/
  fiberHodge : ∀ s : ComplexPoint P.complementOpens,
    let _ := fiberLatticeAddCommGroup s
    TauCeti.Hodge.HodgeStructure (fiberLattice_isBaseChange s) (n : ℤ)
  fiberHodge_eq_filtration :
    ∀ (s : ComplexPoint P.complementOpens) (p : Fin (n + 2)),
      (fiberHodge s).F (p : ℤ) =
        filtrationFiberSubspace hodgeFiltration
          (fixedRankObjIso stepZeroIso ≪≫
            eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
              (FixedRank.castRank_obj totalRank_eq.symm flatBundle.bundle))) s p
  monodromy_preserves_lattice :
    ∀ (x : P.delta) (u : fiberLattice flatBundle.basepoint),
      ∃ u' : fiberLattice flatBundle.basepoint,
        flatBundle.monodromy x (fiberLatticeMap flatBundle.basepoint u) =
          fiberLatticeMap flatBundle.basepoint u'

/-- Identification `ℱ^0 ≅ 𝒱` on the underlying `𝒪_{C°}`-modules of a VHS. -/
@[expose] def VariationOfHodgeOnPuncturedCurve.stepZeroObjIso
    {P : PuncturedComplexCurve} {n r : ℕ} (V : VariationOfHodgeOnPuncturedCurve P n r) :
    (V.hodgeFiltration.step 0).obj.obj ≅ V.flatBundle.bundle.obj.obj :=
  fixedRankObjIso V.stepZeroIso ≪≫
    eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
      (FixedRank.castRank_obj V.totalRank_eq.symm V.flatBundle.bundle))

/-- Polarization of a VHS on `C°` by monodromy-invariant integral bilinear forms `Q_s`. -/
@[expose] def VariationOfHodgeOnPuncturedCurve.IsPolarized {P : PuncturedComplexCurve} {n r : ℕ}
    (V : VariationOfHodgeOnPuncturedCurve P n r) : Prop :=
  ∃ Qint : ∀ s : ComplexPoint P.complementOpens,
      let _ := V.fiberLatticeAddCommGroup s
      LinearMap.BilinForm ℤ (V.fiberLattice s),
    (∀ (x : P.delta) (u v : V.fiberLattice V.flatBundle.basepoint),
      let _ := V.fiberLatticeAddCommGroup V.flatBundle.basepoint
      (V.fiberLattice_isBaseChange V.flatBundle.basepoint).bilinForm (Qint V.flatBundle.basepoint)
        (V.flatBundle.monodromy x (V.fiberLatticeMap V.flatBundle.basepoint u))
        (V.flatBundle.monodromy x (V.fiberLatticeMap V.flatBundle.basepoint v)) =
        (Qint V.flatBundle.basepoint u v : ℂ)) ∧
    ∀ s : ComplexPoint P.complementOpens,
      let _ := V.fiberLatticeAddCommGroup s
      TauCeti.Hodge.IsPolarization (V.fiberLattice_isBaseChange s) (V.fiberHodge s) (Qint s)

/-- Flatness of the Hodge filtration `ℱ^•` under `∇` and local monodromies `T_x`. -/
@[expose] def VariationOfHodgeOnPuncturedCurve.IsHodgeFiltrationFlat
    {P : PuncturedComplexCurve} {n r : ℕ} (V : VariationOfHodgeOnPuncturedCurve P n r) : Prop :=
  IsFlatFiltration V.flatBundle.conn V.hodgeFiltration V.stepZeroObjIso ∧
    ∀ (x : P.delta) (p : ℤ)
      (v : ComplexFiber V.flatBundle.bundle.obj.obj V.flatBundle.basepoint),
      v ∈ (V.fiberHodge V.flatBundle.basepoint).F p →
        V.flatBundle.monodromy x v ∈ (V.fiberHodge V.flatBundle.basepoint).F p

/-- Predicate that the underlying flat bundle of a VHS has unipotent monodromy. -/
@[expose] def VariationOfHodgeOnPuncturedCurve.HasUnipotentMonodromy
    {P : PuncturedComplexCurve} {n r : ℕ} (V : VariationOfHodgeOnPuncturedCurve P n r) : Prop :=
  V.flatBundle.HasUnipotentMonodromy

/-- Predicate that the underlying flat bundle of a VHS has quasi-unipotent monodromy. -/
@[expose] def VariationOfHodgeOnPuncturedCurve.HasQuasiUnipotentMonodromy
    {P : PuncturedComplexCurve} {n r : ℕ} (V : VariationOfHodgeOnPuncturedCurve P n r) : Prop :=
  V.flatBundle.HasQuasiUnipotentMonodromy

/-- A saturated locally split filtration extension `(𝒱̄_D, ℱ̄^•_D)` over `C` with residue
eigenvalues in `-D`, logarithmic Griffiths transversality, and exact restriction compatibility. -/
structure FiltrationExtension {P : PuncturedComplexCurve} {n r : ℕ}
    (V : VariationOfHodgeOnPuncturedCurve P n r) {D : Set ℂ} (hD : IsModIntFundDomain D) where
  /-- Underlying logarithmic bundle extension `(𝒱̄_D, ∇̄_D)` over `C`. -/
  deligneExt : LogarithmicExtension P V.flatBundle
  deligneExt_residues : deligneExt.HasResiduesIn D
  /-- Extended locally split Hodge filtration `ℱ̄^•_D` of length `n` on `C`. -/
  extFiltration : LocallySplitFiltration P.C n
  extTotalRank_eq : extFiltration.rk 0 = r
  /-- Identification `ℱ̄^0_D ≅ 𝒱̄_D` of rank-`r` vector bundles on `C`. -/
  stepZeroIso : extFiltration.step 0 ≅ FixedRank.castRank extTotalRank_eq.symm deligneExt.extBundle
  log_griffiths_transverse :
    IsLogGriffithsTransverseFiltration deligneExt.logConn extFiltration
      (fixedRankObjIso stepZeroIso ≪≫
        eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
          (FixedRank.castRank_obj extTotalRank_eq.symm deligneExt.extBundle)))
  pullback_rk :
    ∀ i : Fin (n + 2), (extFiltration.pullback P.complementOpens.ι).rk i = V.hodgeFiltration.rk i
  /-- Stepwise bundle isomorphism `ι^* ℱ̄^i_D ≅ ℱ^i` on `C°`. -/
  pullbackStepIso :
    ∀ i : Fin (n + 2),
      (extFiltration.pullback P.complementOpens.ι).step i ≅
        FixedRank.castRank (pullback_rk i).symm (V.hodgeFiltration.step i)
  pullback_incl_compat :
    ∀ i : Fin (n + 2),
      (filtrationInclToZero (extFiltration.pullback P.complementOpens.ι) i ≫
        (eqToHom (by simp only [LocallySplitFiltration.pullback_step, FixedRank.castRank_obj,
          FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj])) ≫
        (Scheme.Modules.pullback P.complementOpens.ι).map
          (fixedRankObjIso stepZeroIso ≪≫
            eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
              (FixedRank.castRank_obj extTotalRank_eq.symm deligneExt.extBundle))).hom ≫
        (eqToHom ((congrArg (·.obj)
          (FixedRank.pullback_obj_obj P.complementOpens.ι deligneExt.extBundle)).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj P.complementOpens.ι
            deligneExt.extBundle.obj)).symm) ≫
        (fixedRankObjIso deligneExt.restrictIso).hom) =
      ((fixedRankObjIso (pullbackStepIso i)).hom ≫
        eqToHom (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
          (FixedRank.castRank_obj (pullback_rk i).symm (V.hodgeFiltration.step i))) ≫
        filtrationInclToZero V.hodgeFiltration i ≫ V.stepZeroObjIso.hom)

/-- Identification `ℱ̄^0_D ≅ 𝒱̄_D` on `𝒪_C`-modules for a filtration extension. -/
@[expose] def FiltrationExtension.stepZeroObjIso {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} {D : Set ℂ} {hD : IsModIntFundDomain D}
    (E : FiltrationExtension V hD) :
    (E.extFiltration.step 0).obj.obj ≅ E.deligneExt.extBundle.obj.obj :=
  fixedRankObjIso E.stepZeroIso ≪≫
    eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
      (FixedRank.castRank_obj E.extTotalRank_eq.symm E.deligneExt.extBundle))

theorem griffithsLineBundle_eq_of_stepIso {X : Scheme.{0}} {n : ℕ}
    {F₁ F₂ : LocallySplitFiltration X n}
    (hrk : ∀ i : Fin (n + 2), F₁.rk i = F₂.rk i)
    (hiso : ∀ i : Fin (n + 2), (F₁.step i).obj.obj ≅ (F₂.step i).obj.obj) :
    griffithsLineBundle X F₁ = griffithsLineBundle X F₂ := by
  rw [griffithsLineBundle_def, griffithsLineBundle_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let idx : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  rw [← lineBundleClass_determinant_castRank (hrk idx) (F₁.step idx), LineBundleClass.mk_eq_mk_iff]
  have eFR : FixedRank.castRank (hrk idx) (F₁.step idx) ≅ F₂.step idx :=
    ObjectProperty.isoMk (P := FiniteLocallyFreeSheaf.isConstantRank X (F₂.rk idx))
      (ObjectProperty.isoMk (P := Scheme.Modules.isFiniteLocallyFree X) (hiso idx))
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    ((FiniteLocallyFreeSheaf.determinant X (F₂.rk idx)).mapIso eFR)⟩

theorem griffithsHeight_eq_of_stepIso {C : Scheme.{0}} [C.Over (Spec (.of ℂ))] {n : ℕ}
    {F₁ F₂ : LocallySplitFiltration C n}
    (hrk : ∀ i : Fin (n + 2), F₁.rk i = F₂.rk i)
    (hiso : ∀ i : Fin (n + 2), (F₁.step i).obj.obj ≅ (F₂.step i).obj.obj) :
    griffithsHeight ℂ F₁ = griffithsHeight ℂ F₂ := by
  rw [griffithsHeight_def, griffithsHeight_def, griffithsLineBundle_eq_of_stepIso hrk hiso]

/-- Paired upper (`D_+`) and lower (`D_-`) Deligne–Griffiths extensions `(𝒱̄_+, ℱ̄^•_+)` and
`(𝒱̄_-, ℱ̄^•_-)` coupled by the canonical horizontal monomorphism `𝒱̄_- ↪ 𝒱̄_+` extending `id_𝒱` on
`C°`, which is an isomorphism when `V` has unipotent monodromy. -/
structure DeligneVHSExtensions {P : PuncturedComplexCurve} {n r : ℕ}
    (V : VariationOfHodgeOnPuncturedCurve P n r) where
  /-- Canonical upper Deligne–Griffiths extension `(𝒱̄_+, ℱ̄^•_+)` along `D_+`. -/
  upper : FiltrationExtension V upperFundDomain_isModIntFundDomain
  /-- Canonical lower Deligne–Griffiths extension `(𝒱̄_-, ℱ̄^•_-)` along `D_-`. -/
  lower : FiltrationExtension V lowerFundDomain_isModIntFundDomain
  /-- Canonical horizontal inclusion `𝒱̄_- ↪ 𝒱̄_+` extending `id_𝒱` on `C°`. -/
  lowerToUpper : lower.deligneExt.extBundle.obj.obj ⟶ upper.deligneExt.extBundle.obj.obj
  lowerToUpper_mono : Mono lowerToUpper
  lowerToUpper_horizontal :
    lower.deligneExt.logConn.IsHorizontal upper.deligneExt.logConn lowerToUpper
  lowerToUpper_restrict :
    (eqToHom (by rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]) :
      ((FixedRank.pullback P.complementOpens.ι).obj lower.deligneExt.extBundle).obj.obj ⟶
      (Scheme.Modules.pullback P.complementOpens.ι).obj lower.deligneExt.extBundle.obj.obj) ≫
    (Scheme.Modules.pullback P.complementOpens.ι).map lowerToUpper ≫
    (eqToHom ((congrArg (·.obj)
      (FixedRank.pullback_obj_obj P.complementOpens.ι upper.deligneExt.extBundle)).trans
      (FiniteLocallyFreeSheaf.pullback_obj_obj P.complementOpens.ι
        upper.deligneExt.extBundle.obj)).symm) ≫
    (fixedRankObjIso upper.deligneExt.restrictIso).hom =
      (fixedRankObjIso lower.deligneExt.restrictIso).hom
  /-- Induced inclusion `ℱ̄^i_- ↪ ℱ̄^i_+` on each filtration step `i`. -/
  lowerToUpperStep : ∀ i : Fin (n + 2),
    (lower.extFiltration.step i).obj.obj ⟶ (upper.extFiltration.step i).obj.obj
  lowerToUpperStep_mono : ∀ i : Fin (n + 2), Mono (lowerToUpperStep i)
  lowerToUpperStep_compat : ∀ i : Fin (n + 2),
    lowerToUpperStep i ≫ filtrationInclToZero upper.extFiltration i ≫ upper.stepZeroObjIso.hom =
      filtrationInclToZero lower.extFiltration i ≫ lower.stepZeroObjIso.hom ≫ lowerToUpper
  unipotent_isIso :
    V.HasUnipotentMonodromy → IsIso lowerToUpper ∧ ∀ i : Fin (n + 2), IsIso (lowerToUpperStep i)

theorem DeligneVHSExtensions.lower_rk_eq_upper_rk {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} (E : DeligneVHSExtensions V) (i : Fin (n + 2)) :
    E.lower.extFiltration.rk i = E.upper.extFiltration.rk i := by
  have hL := E.lower.pullback_rk i; have hU := E.upper.pullback_rk i
  rw [LocallySplitFiltration.pullback_rk] at hL hU; exact hL.trans hU.symm

/-- Upper Griffiths line bundle `L_{ℱ̄_+}` in `Pic(C)`. -/
@[expose] def DeligneVHSExtensions.upperGriffithsLineBundle {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} (E : DeligneVHSExtensions V) :
    LineBundleClass P.C := griffithsLineBundle P.C E.upper.extFiltration

/-- Lower Griffiths line bundle `L_{ℱ̄_-}` in `Pic(C)`. -/
@[expose] def DeligneVHSExtensions.lowerGriffithsLineBundle {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} (E : DeligneVHSExtensions V) :
    LineBundleClass P.C := griffithsLineBundle P.C E.lower.extFiltration

/-- Upper Griffiths height `ht_{GK,+}(𝕍) = deg(L_{ℱ̄_+}) ∈ ℤ`. -/
@[expose] def DeligneVHSExtensions.upperGriffithsHeight {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} (E : DeligneVHSExtensions V) : ℤ :=
  griffithsHeight ℂ E.upper.extFiltration

/-- Lower Griffiths height `ht_{GK,-}(𝕍) = deg(L_{ℱ̄_-}) ∈ ℤ`. -/
@[expose] def DeligneVHSExtensions.lowerGriffithsHeight {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} (E : DeligneVHSExtensions V) : ℤ :=
  griffithsHeight ℂ E.lower.extFiltration

theorem DeligneVHSExtensions.upperGriffithsLineBundle_eq_lowerGriffithsLineBundle_of_unipotent
    {P : PuncturedComplexCurve} {n r : ℕ} {V : VariationOfHodgeOnPuncturedCurve P n r}
    (E : DeligneVHSExtensions V) (hUnip : V.HasUnipotentMonodromy) :
    E.upperGriffithsLineBundle = E.lowerGriffithsLineBundle :=
  (griffithsLineBundle_eq_of_stepIso E.lower_rk_eq_upper_rk
    (fun i ↦ @asIso _ _ _ _ (E.lowerToUpperStep i) ((E.unipotent_isIso hUnip).2 i))).symm

theorem DeligneVHSExtensions.upperGriffithsHeight_eq_lowerGriffithsHeight_of_unipotent
    {P : PuncturedComplexCurve} {n r : ℕ} {V : VariationOfHodgeOnPuncturedCurve P n r}
    (E : DeligneVHSExtensions V) (hUnip : V.HasUnipotentMonodromy) :
    E.upperGriffithsHeight = E.lowerGriffithsHeight := by
  rw [DeligneVHSExtensions.upperGriffithsHeight, DeligneVHSExtensions.lowerGriffithsHeight,
    griffithsHeight_def, griffithsHeight_def]
  exact congrArg (LineBundleClass.eulerDegree ℂ)
    (E.upperGriffithsLineBundle_eq_lowerGriffithsLineBundle_of_unipotent hUnip)

private lemma mono_eqToHom_comp {C : Type*} [Category C] {X X' Y : C}
    (h : X = X') (f : X' ⟶ Y) (hf : Mono f) : Mono (eqToHom h ≫ f) := by
  subst h; simpa using hf

/-- Monotonicity `ht_{GK,-}(𝕍_η) ≤ ht_{GK,+}(𝕍_η)` from `lowerToUpperStep_mono`. -/
theorem DeligneVHSExtensions.lowerGriffithsHeight_le_upperGriffithsHeight
    {P : PuncturedComplexCurve} {n r : ℕ} {V : VariationOfHodgeOnPuncturedCurve P n r}
    [∀ y : CodimensionOnePoint P.C, IsDiscreteValuationRing (P.C.presheaf.stalk (y : P.C))]
    (E : DeligneVHSExtensions V) :
    E.lowerGriffithsHeight ≤ E.upperGriffithsHeight := by
  rw [DeligneVHSExtensions.lowerGriffithsHeight, DeligneVHSExtensions.upperGriffithsHeight,
    griffithsHeight_eq_sum_step_vectorBundleDegree,
    griffithsHeight_eq_sum_step_vectorBundleDegree]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let idx : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  have hrk := E.lower_rk_eq_upper_rk idx
  let Lcast := FixedRank.castRank hrk (E.lower.extFiltration.step idx)
  have hdegEq :
      FixedRank.vectorBundleDegree ℂ (E.lower.extFiltration.step idx) =
        FixedRank.vectorBundleDegree ℂ Lcast := by
    rw [← eulerDegree_determinant_eq_vectorBundleDegree,
      ← eulerDegree_determinant_eq_vectorBundleDegree]
    exact congrArg (LineBundleClass.eulerDegree ℂ)
      (lineBundleClass_determinant_castRank hrk (E.lower.extFiltration.step idx)).symm
  rw [hdegEq]
  have hMono : Mono (eqToHom (FixedRank.castRank_obj_obj hrk _).symm ≫ E.lowerToUpperStep idx) :=
    mono_eqToHom_comp _ (E.lowerToUpperStep idx) (E.lowerToUpperStep_mono idx)
  exact @FixedRank.vectorBundleDegree_le_of_mono_of_isCurveOver ℂ _ _ _ _ _ _
    Lcast (E.upper.extFiltration.step idx)
    (eqToHom (FixedRank.castRank_obj_obj hrk _).symm ≫ E.lowerToUpperStep idx) hMono

/-- A finite ramified cover `σ : C' ⟶ C` of punctured smooth projective complex curves of
degree `deg ≥ 1` with `Δ' = σ⁻¹(Δ)`. -/
structure RamifiedCurveCover (P : PuncturedComplexCurve) where
  /-- Source punctured smooth projective complex curve `(C', Δ')`. -/
  cover : PuncturedComplexCurve
  /-- Finite surjective morphism `σ : C' ⟶ C` over `Spec ℂ`. -/
  σ : cover.C ⟶ P.C
  σ_over : σ.IsOver (Spec (.of ℂ))
  σ_surj : Surjective σ
  /-- Positive degree `deg(σ) ≥ 1` of the covering map. -/
  deg : ℕ+
  deg_pullback :
    ∀ L : LineBundleClass P.C,
      LineBundleClass.eulerDegree ℂ (LineBundleClass.pullback σ L) =
        (deg : ℤ) * LineBundleClass.eulerDegree ℂ L
  delta_preimage : cover.delta = σ.base ⁻¹' P.delta

/-- The trivial degree-`1` cover `id : C ⟶ C`. -/
@[expose] def RamifiedCurveCover.trivial (P : PuncturedComplexCurve) : RamifiedCurveCover P where
  cover := P
  σ := 𝟙 P.C
  σ_over := inferInstance
  σ_surj := inferInstance
  deg := 1
  deg_pullback L := by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective L
    have hpull :
        LineBundleClass.pullback (𝟙 P.C) (LineBundleClass.mk L) = LineBundleClass.mk L := by
      rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
      exact ⟨(SheafOfModules.isInvertible P.C).ι.mapIso ((InvertibleSheaf.pullbackId P.C).app L)⟩
    simp [hpull]
  delta_preimage := by simp

@[simp] theorem RamifiedCurveCover.trivial_deg (P : PuncturedComplexCurve) :
    (RamifiedCurveCover.trivial P).deg = 1 := rfl

/-- Predicate that `V'` is a pullback VHS along `cov` realizing unipotent local monodromies
`T'_{x'} = T_{σ(x')}^{e_{x'}}` for ramification indices `e_{x'} ≥ 1`. -/
@[expose] def IsUnipotentPullbackVHS {P : PuncturedComplexCurve} {n r : ℕ}
    (V : VariationOfHodgeOnPuncturedCurve P n r) (cov : RamifiedCurveCover P)
    (V' : VariationOfHodgeOnPuncturedCurve cov.cover n r) : Prop :=
  V'.HasUnipotentMonodromy ∧
    (∀ i : Fin (n + 2), V'.hodgeFiltration.rk i = V.hodgeFiltration.rk i) ∧
    (∃ eFib : ComplexFiber V'.flatBundle.bundle.obj.obj V'.flatBundle.basepoint ≃ₗ[ℂ]
        ComplexFiber V.flatBundle.bundle.obj.obj V.flatBundle.basepoint,
      ∀ x' : cov.cover.delta, ∃ (x : P.delta) (e : ℕ), 1 ≤ e ∧
        cov.σ.base x'.1 = x.1 ∧
        ((eFib.symm.trans (V'.flatBundle.monodromy x')).trans eFib :
            ComplexFiber V.flatBundle.bundle.obj.obj V.flatBundle.basepoint →ₗ[ℂ]
              ComplexFiber V.flatBundle.bundle.obj.obj V.flatBundle.basepoint) =
          (((V.flatBundle.monodromy x :
              ComplexFiber V.flatBundle.bundle.obj.obj V.flatBundle.basepoint →ₗ[ℂ]
                ComplexFiber V.flatBundle.bundle.obj.obj V.flatBundle.basepoint) :
              Module.End ℂ _) ^ e))

/-- A unipotent reduction cover `(C' → C, σ^* 𝕍)` with Deligne extensions for defining Kato's
stable Griffiths height `deg(L_{ℱ̄'}) / deg(σ)`. -/
structure UnipotentCoverExtension {P : PuncturedComplexCurve} {n r : ℕ}
    (V : VariationOfHodgeOnPuncturedCurve P n r) where
  /-- Ramified cover `σ : C' ⟶ C` over which monodromy becomes unipotent. -/
  cov : RamifiedCurveCover P
  /-- Pullback VHS `σ^* 𝕍` over `C' \ Δ'`. -/
  pullbackVHS : VariationOfHodgeOnPuncturedCurve cov.cover n r
  /-- Canonical Deligne–Griffiths extensions of `σ^* 𝕍` over `C'`. -/
  pullbackExt : DeligneVHSExtensions pullbackVHS
  isUnipotentPullback : IsUnipotentPullbackVHS V cov pullbackVHS

/-- Kato's normalized stable Griffiths height `ht^{st}_{GK}(𝕍) := ht_{GK}(σ^* 𝕍) / deg(σ) ∈ ℚ`. -/
@[expose] def UnipotentCoverExtension.stableGriffithsHeight {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} (U : UnipotentCoverExtension V) : ℚ :=
  (U.pullbackExt.upperGriffithsHeight : ℚ) / (U.cov.deg : ℚ)

/-- Canonical `UnipotentCoverExtension` over the trivial cover when `V` is already unipotent. -/
@[expose] def UnipotentCoverExtension.ofUnipotent {P : PuncturedComplexCurve} {n r : ℕ}
    {V : VariationOfHodgeOnPuncturedCurve P n r} (E : DeligneVHSExtensions V)
    (hUnip : V.HasUnipotentMonodromy) : UnipotentCoverExtension V where
  cov := RamifiedCurveCover.trivial P
  pullbackVHS := V
  pullbackExt := E
  isUnipotentPullback :=
    ⟨hUnip, fun _ ↦ rfl,
      ⟨LinearEquiv.refl ℂ _, fun x' ↦ ⟨x', 1, le_rfl, rfl, by ext v; rfl⟩⟩⟩

theorem UnipotentCoverExtension.stableGriffithsHeight_ofUnipotent {P : PuncturedComplexCurve}
    {n r : ℕ} {V : VariationOfHodgeOnPuncturedCurve P n r} (E : DeligneVHSExtensions V)
    (hUnip : V.HasUnipotentMonodromy) :
    (UnipotentCoverExtension.ofUnipotent E hUnip).stableGriffithsHeight =
      (E.upperGriffithsHeight : ℚ) := by
  change (E.upperGriffithsHeight : ℚ) / ((1 : ℕ+) : ℚ) = (E.upperGriffithsHeight : ℚ)
  norm_num

/-- A geometric cohomology VHS arising from `R^n f_* ℤ` of a projective morphism `f : X ⟶ C`
smooth over `C° = C \ Δ`. -/
structure GeometricCohomologyVHS (P : PuncturedComplexCurve) (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (f : X ⟶ P.C) (n : ℕ) where
  f_over : f.IsOver (Spec (.of ℂ))
  f_surj : Surjective f
  f_smooth_compl : Smooth (f ∣_ P.complementOpens)
  /-- Rank of the local system `R^n f_* ℤ|_{C°}`. -/
  rank : ℕ
  /-- Underlying variation of Hodge structures of weight `n` and rank `rank` on `C°`. -/
  vhs : VariationOfHodgeOnPuncturedCurve P n rank
  /-- Paired Deligne–Griffiths logarithmic extensions of `vhs` on `C`. -/
  ext : DeligneVHSExtensions vhs
  isPolarized : vhs.IsPolarized
  isQuasiUnipotent : vhs.HasQuasiUnipotentMonodromy

/-- Upper Griffiths line bundle of a geometric cohomology VHS. -/
@[expose] def GeometricCohomologyVHS.upperGriffithsLineBundle {P : PuncturedComplexCurve}
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    {f : X ⟶ P.C} {n : ℕ} (G : GeometricCohomologyVHS P X f n) : LineBundleClass P.C :=
  G.ext.upperGriffithsLineBundle

/-- Lower Griffiths line bundle of a geometric cohomology VHS. -/
@[expose] def GeometricCohomologyVHS.lowerGriffithsLineBundle {P : PuncturedComplexCurve}
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    {f : X ⟶ P.C} {n : ℕ} (G : GeometricCohomologyVHS P X f n) : LineBundleClass P.C :=
  G.ext.lowerGriffithsLineBundle

/-- Upper Griffiths height of a geometric cohomology VHS. -/
@[expose] def GeometricCohomologyVHS.upperGriffithsHeight {P : PuncturedComplexCurve}
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    {f : X ⟶ P.C} {n : ℕ} (G : GeometricCohomologyVHS P X f n) : ℤ :=
  G.ext.upperGriffithsHeight

/-- Lower Griffiths height of a geometric cohomology VHS. -/
@[expose] def GeometricCohomologyVHS.lowerGriffithsHeight {P : PuncturedComplexCurve}
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    {f : X ⟶ P.C} {n : ℕ} (G : GeometricCohomologyVHS P X f n) : ℤ :=
  G.ext.lowerGriffithsHeight

theorem GeometricCohomologyVHS.upperGriffithsLineBundle_eq_lowerGriffithsLineBundle_of_unipotent
    {P : PuncturedComplexCurve} {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [Smooth (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    {f : X ⟶ P.C} {n : ℕ} (G : GeometricCohomologyVHS P X f n)
    (hUnip : G.vhs.HasUnipotentMonodromy) :
    G.upperGriffithsLineBundle = G.lowerGriffithsLineBundle :=
  G.ext.upperGriffithsLineBundle_eq_lowerGriffithsLineBundle_of_unipotent hUnip

theorem GeometricCohomologyVHS.lowerGriffithsHeight_le_upperGriffithsHeight
    {P : PuncturedComplexCurve} {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [Smooth (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    [∀ y : CodimensionOnePoint P.C, IsDiscreteValuationRing (P.C.presheaf.stalk (y : P.C))]
    {f : X ⟶ P.C} {n : ℕ} (G : GeometricCohomologyVHS P X f n) :
    G.lowerGriffithsHeight ≤ G.upperGriffithsHeight :=
  G.ext.lowerGriffithsHeight_le_upperGriffithsHeight

end VariationOfHodgeStructures

/-! ### Section 5: Positive and Negative Carrier Witnesses Under Standard Lean Axioms -/

section CarrierWitnesses

theorem not_isModIntFundDomain_univ : ¬ IsModIntFundDomain Set.univ := by
  intro h; obtain ⟨k, _, hk⟩ := h 0
  have h0 := (hk 0 (Set.mem_univ _)).symm; have h1 := (hk 1 (Set.mem_univ _)).symm; omega

theorem not_isModIntFundDomain_closed_strip :
    ¬ IsModIntFundDomain { z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 } := by
  intro h; obtain ⟨k, _, hk⟩ := h 0
  have h0 := (hk 0 (by simp)).symm; have h1 := (hk 1 (by simp)).symm; omega

theorem puncturedProjectiveLineEmpty_nontrivial : Nontrivial puncturedProjectiveLineEmpty.C :=
  (exists_griffithsHeight_witnesses ℂ).1

theorem not_isPolarization_neg_mul_tate_zero :
    ¬ TauCeti.Hodge.IsPolarization TauCeti.Hodge.isBaseChange_tateLatticeMap
        (TauCeti.Hodge.tate 0) (-LinearMap.mul ℤ ℤ) := by
  intro hpol
  have hpos := hpol.positive 0 (x := (1 : ℂ)) (by simp [TauCeti.Hodge.tate_piece]) one_ne_zero
  have h11 : (TauCeti.Hodge.isBaseChange_tateLatticeMap.bilinForm (-LinearMap.mul ℤ ℤ) (1 : ℂ))
      (1 : ℂ) = (-1 : ℂ) := by
    have h1 : TauCeti.Hodge.tateLatticeMap (1 : ℤ) = (1 : ℂ) := by simp
    rw [← h1, IsBaseChange.bilinForm_apply]; simp
  rw [TauCeti.Hodge.latticeConj_tateLatticeMap, RingHom.map_one, h11] at hpos
  have hpow : (Complex.I ^ (2 * (0 : ℤ) - (-2 : ℤ) * (0 : ℤ)) : ℂ) = 1 := by norm_num
  rw [hpow, one_mul] at hpos
  have hre : (0 : ℝ) < (-1 : ℂ).re := (Complex.lt_def.mp hpos).1
  norm_num at hre

theorem not_logarithmicExtension_zero_residue_of_neg_one_monodromy
    {P : PuncturedComplexCurve} (V : FlatBundleOnPuncturedCurve P 1) (x₀ : P.delta)
    (hneg : ∀ v : ComplexFiber V.bundle.obj.obj V.basepoint, V.monodromy x₀ v = -v) :
    (¬ ∃ E : LogarithmicExtension P V, E.residue x₀ = 0) ∧ ¬ V.HasUnipotentMonodromy := by
  have hnotUnip : ¬ V.HasUnipotentMonodromy := by
    intro hUnip
    obtain ⟨b⟩ := nonempty_basis_complexFiber V.bundle V.basepoint
    obtain ⟨k, hk⟩ := hUnip x₀
    have hpow : ∀ m : ℕ,
        ((((V.monodromy x₀ : ComplexFiber V.bundle.obj.obj V.basepoint →ₗ[ℂ]
            ComplexFiber V.bundle.obj.obj V.basepoint) :
            Module.End ℂ (ComplexFiber V.bundle.obj.obj V.basepoint)) - 1) ^ m) (b 0) =
          (-2 : ℂ) ^ m • b 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
        have hact :
            (((V.monodromy x₀ : ComplexFiber V.bundle.obj.obj V.basepoint →ₗ[ℂ]
                ComplexFiber V.bundle.obj.obj V.basepoint) :
                Module.End ℂ _) - 1) (b 0) = (-2 : ℂ) • b 0 := by
          change V.monodromy x₀ (b 0) - b 0 = (-2 : ℂ) • b 0; rw [hneg (b 0)]; module
        rw [hact, smul_smul, mul_comm, ← pow_succ']
    have h0 : (-2 : ℂ) ^ k • b 0 = 0 := by rw [← hpow k, hk, LinearMap.zero_apply]
    have hc : (-2 : ℂ) ^ k = 0 := (smul_eq_zero.mp h0).resolve_right (b.ne_zero 0)
    simp at hc
  refine ⟨?_, hnotUnip⟩
  rintro ⟨E, hres⟩
  obtain ⟨b⟩ := nonempty_basis_complexFiber E.extBundle (P.deltaPoint x₀)
  have hm := E.monodromy_eq_exp_residue x₀ b
  rw [hres, map_zero, smul_zero, NormedSpace.exp_zero] at hm
  have h00 := congr_fun (congr_fun hm 0) 0
  have hneg_conj :
      LinearMap.toMatrix b b
        ((((E.nearbyIso x₀).trans (V.monodromy x₀)).trans (E.nearbyIso x₀).symm :
            ComplexFiber E.extBundle.obj.obj (P.deltaPoint x₀) →ₗ[ℂ]
              ComplexFiber E.extBundle.obj.obj (P.deltaPoint x₀)) :
          Module.End ℂ _) 0 0 = -1 := by
    rw [LinearMap.toMatrix_apply]
    have hact :
        (((E.nearbyIso x₀).trans (V.monodromy x₀)).trans (E.nearbyIso x₀).symm) (b 0) =
          -(b 0) := by
      change (E.nearbyIso x₀).symm (V.monodromy x₀ (E.nearbyIso x₀ (b 0))) = -(b 0)
      rw [hneg, map_neg, (E.nearbyIso x₀).symm_apply_apply]
    change b.repr
      ((((E.nearbyIso x₀).trans (V.monodromy x₀)).trans (E.nearbyIso x₀).symm) (b 0)) 0 = -1
    rw [hact, map_neg, Finsupp.neg_apply, b.repr_self, Finsupp.single_eq_same]
  rw [hneg_conj] at h00; norm_num at h00

theorem not_isUnipotentPullbackVHS_trivial_of_neg_one_monodromy
    {P : PuncturedComplexCurve} {n : ℕ} (V : VariationOfHodgeOnPuncturedCurve P n 1)
    (x₀ : P.delta)
    (hneg : ∀ v : ComplexFiber V.flatBundle.bundle.obj.obj V.flatBundle.basepoint,
      V.flatBundle.monodromy x₀ v = -v) :
    ¬ IsUnipotentPullbackVHS V (RamifiedCurveCover.trivial P) V := by
  rintro ⟨hUnip, _⟩
  exact (not_logarithmicExtension_zero_residue_of_neg_one_monodromy V.flatBundle x₀ hneg).2 hUnip

/-- Canonical isomorphism `(FixedRank.free X 1).obj.obj ≅ 𝟙_ X.Modules`. -/
@[expose] def freeOneIsoUnit (X : Scheme.{0}) : (FixedRank.free X 1).obj.obj ≅ 𝟙_ X.Modules := by
  let B := FiniteLocallyFreeSheaf.freeBicone X (ULift.{0} (Fin 1))
  let i0 : ULift.{0} (Fin 1) := ULift.up 0
  refine eqToIso (by rw [FixedRank.free_obj]) ≪≫ ⟨B.π i0, B.ι i0, ?_, by simp⟩
  refine (FiniteLocallyFreeSheaf.isBilimitFreeBicone X (ULift.{0} (Fin 1))).isLimit.hom_ext
    fun ⟨⟨x⟩⟩ ↦ ?_
  have hx : ULift.up x = i0 := congrArg ULift.up (Fin.eq_zero x)
  change (B.π i0 ≫ B.ι i0) ≫ B.π (ULift.up x) = 𝟙 B.pt ≫ B.π (ULift.up x)
  rw [hx, Category.assoc]; simp [B.ι_π i0 i0]

private lemma isZero_free_zero_dp (X : Scheme.{0}) : IsZero (FixedRank.free X 0).obj.obj := by
  rw [Limits.IsZero.iff_id_eq_zero, FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
  exact Cofan.IsColimit.hom_ext
    (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{0} (Fin 0))) _ _
    fun i ↦ Fin.elim0 i.down

/-- Canonical trivial rank-`1` length-`0` filtration `𝒪_X ⊇ 0` on a scheme `X`. -/
@[expose] def trivialRankOneFiltration (X : Scheme.{0}) : LocallySplitFiltration X 0 where
  rk := ![1, 0]
  gradedRk := ![1]
  rk_last := rfl
  rk_step r := by fin_cases r; rfl
  step | ⟨0, _⟩ => FixedRank.free X 1 | ⟨1, _⟩ => FixedRank.free X 0
  graded | ⟨0, _⟩ => FixedRank.free X 1
  incl | ⟨0, _⟩ => 0
  proj | ⟨0, _⟩ => 𝟙 _
  comp_zero | ⟨0, _⟩ => Limits.zero_comp
  shortExact
    | ⟨0, _⟩ =>
      have hZ : IsZero (FixedRank.free X 0).obj.obj := by
        rw [Limits.IsZero.iff_id_eq_zero, FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
        exact Cofan.IsColimit.hom_ext
          (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{0} (Fin 0))) _ _
          fun i ↦ Fin.elim0 i.down
      ShortComplex.Splitting.shortExact
        { r := 0, s := 𝟙 _, f_r := hZ.eq_of_src _ _, s_g := Category.id_comp _, id := by simp }

private def affineShearConn {R A E : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
    (t : A) (iso : (A × A) ≃ₗ[A] E) : AlgebraicGeometry.ModuleConnection R A E :=
  AlgebraicGeometry.ModuleConnection.ofLinearEquiv
    ({ toLinearMap :=
        { toFun := fun D ↦
            { toFun := fun p ↦ (D p.1 + D t * p.2, D p.2)
              map_add' := fun p q ↦ by ext <;> simp; ring
              map_smul' := fun r p ↦ by ext <;> simp }
          map_add' := fun D₁ D₂ ↦ by ext p <;> simp; ring
          map_smul' := fun a D ↦ by ext p <;> simp }
       map_smul_left' := fun a D p ↦ by ext <;> simp; ring
       leibniz' := fun D a p ↦ by
         ext
         · change D (a * p.1) + D t * (a * p.2) = D a * p.1 + a * (D p.1 + D t * p.2)
           rw [D.leibniz]; ring
         · change D (a * p.2) = D a * p.2 + a * D p.2; rw [D.leibniz]; ring } :
      AlgebraicGeometry.ModuleConnection R A (A × A)) iso

private lemma affineShearConn_apply {R A E : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
    (t : A) (iso : (A × A) ≃ₗ[A] E) (d : Derivation R A A) (p : A × A) :
    affineShearConn t iso d (iso p) = iso (d p.1 + d t * p.2, d p.2) := by
  simp [affineShearConn, AlgebraicGeometry.ModuleConnection.ofLinearEquiv_apply]

private lemma affineShearConn_isIntegrable {R A E : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
    (t : A) (iso : (A × A) ≃ₗ[A] E) :
    (affineShearConn (R := R) t iso).IsIntegrable := fun D₁ D₂ ↦ by
  have hc : ∀ (d : Derivation R A A) (x : E), affineShearConn t iso d x =
      iso (d (iso.symm x).1 + d t * (iso.symm x).2, d (iso.symm x).2) := fun d x ↦ by
    simpa using affineShearConn_apply t iso d (iso.symm x)
  ext s; rw [← iso.apply_symm_apply s]; obtain ⟨a, b⟩ := iso.symm s
  rw [Ring.lie_def]
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, hc, LinearEquiv.symm_apply_apply,
    ← map_sub]
  refine congrArg iso ?_; ext <;> simp [Derivation.commutator_apply, D₁.leibniz, D₂.leibniz]; ring

/-- Griffiths transversality vs. filtration flatness separation witness on `𝔸¹_ℂ = Spec ℂ[T]`. -/
theorem exists_affineLine_griffithsTransverse_not_flat :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℂ)) (M : X.Modules) (conn : SheafConnection f M)
      (F₁ : LocallySplitFiltration X 1) (e₁ : (F₁.step 0).obj.obj ≅ M)
      (F₂ : LocallySplitFiltration X 2) (e₂ : (F₂.step 0).obj.obj ≅ M),
      conn.IsFlat ∧ IsGriffithsTransverseFiltration conn F₁ e₁ ∧
      ¬ IsFlatFiltration conn F₁ e₁ ∧ ¬ IsGriffithsTransverseFiltration conn F₂ e₂ := by
  let X := Scheme.Modules.affineLineScheme ℂ
  let f : X ⟶ Spec (.of ℂ) := Scheme.Modules.affineLineToSpec ℂ
  let M : X.Modules := 𝟙_ X.Modules ⊞ 𝟙_ X.Modules
  let eSec (U : X.Opens) : (↑Γ(X, U) × ↑Γ(X, U)) ≃ₗ[↑Γ(X, U)] ↑Γ(M, U) :=
    ((Scheme.Modules.unitSectionsLinearEquiv X U).prodCongr
      (Scheme.Modules.unitSectionsLinearEquiv X U)).trans
      (Scheme.Modules.biprodSectionsLinearEquiv (𝟙_ X.Modules) (𝟙_ X.Modules) U)
  let Tsec (U : X.Opens) : ↑Γ(X, U) := X.presheaf.map U.leTop.op (Scheme.Modules.affineLineCoord ℂ)
  let shearConn (U : X.Opens) : Scheme.Modules.ChartConnection f ⊤ U (le_preimage_top f U) M :=
    @affineShearConn ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(M, U) _ _
      (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
      (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M) _
      (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) M) (Tsec U) (eSec U)
  let conn : SheafConnection f M :=
    { onOpen := shearConn
      res_compat := fun {V U} hVU D_U D_V hcompat s ↦ by
        have hT : X.presheaf.map (homOfLE hVU).op (Tsec U) = Tsec V := by
          dsimp [Tsec]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        have hres_e : ∀ p : ↑Γ(X, U) × ↑Γ(X, U),
            M.presheaf.map (homOfLE hVU).op (eSec U p) =
              eSec V (X.presheaf.map (homOfLE hVU).op p.1,
                X.presheaf.map (homOfLE hVU).op p.2) := fun ⟨a, b⟩ ↦ by
          have hinl := (sheafHom_naturality (biprod.inl : 𝟙_ X.Modules ⟶ M) hVU
            (Scheme.Modules.unitSectionsLinearEquiv X U a)).symm
          have hinr := (sheafHom_naturality (biprod.inr : 𝟙_ X.Modules ⟶ M) hVU
            (Scheme.Modules.unitSectionsLinearEquiv X U b)).symm
          change M.presheaf.map (homOfLE hVU).op
              ((biprod.inl : 𝟙_ X.Modules ⟶ M).app U
                  (Scheme.Modules.unitSectionsLinearEquiv X U a) +
                (biprod.inr : 𝟙_ X.Modules ⟶ M).app U
                  (Scheme.Modules.unitSectionsLinearEquiv X U b)) = _
          rw [map_add, hinl, hinr]; rfl
        rw [← (eSec U).apply_symm_apply s]
        obtain ⟨a, b⟩ := (eSec U).symm s
        rw [hres_e (a, b)]
        have hlhs : chartConnApply (shearConn V) D_V
            (eSec V (X.presheaf.map (homOfLE hVU).op a, X.presheaf.map (homOfLE hVU).op b)) =
          eSec V (Scheme.Modules.chartDerivationApply D_V (X.presheaf.map (homOfLE hVU).op a) +
              Scheme.Modules.chartDerivationApply D_V (Tsec V) *
                X.presheaf.map (homOfLE hVU).op b,
            Scheme.Modules.chartDerivationApply D_V (X.presheaf.map (homOfLE hVU).op b)) :=
          @affineShearConn_apply ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, V) ↑Γ(M, V) _ _
            (Scheme.Modules.chartAlgebra f ⊤ V (le_preimage_top f V)) _
            (Scheme.Modules.chartBaseModule f ⊤ V (le_preimage_top f V) M) _
            (Scheme.Modules.chartScalarTower f ⊤ V (le_preimage_top f V) M)
            (Tsec V) (eSec V) D_V
            (X.presheaf.map (homOfLE hVU).op a, X.presheaf.map (homOfLE hVU).op b)
        have hrhs : chartConnApply (shearConn U) D_U (eSec U (a, b)) =
          eSec U (Scheme.Modules.chartDerivationApply D_U a +
              Scheme.Modules.chartDerivationApply D_U (Tsec U) * b,
            Scheme.Modules.chartDerivationApply D_U b) :=
          @affineShearConn_apply ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(M, U) _ _
            (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
            (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M) _
            (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) M)
            (Tsec U) (eSec U) D_U (a, b)
        rw [hlhs, hrhs, hres_e, hcompat a, hcompat b, ← hT, hcompat (Tsec U), map_add, map_mul] }
  have hflat : conn.IsFlat := fun U ↦
    @affineShearConn_isIntegrable ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U) ↑Γ(M, U) _ _
      (Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)) _
      (Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M) _
      (Scheme.Modules.chartScalarTower f ⊤ U (le_preimage_top f U) M) (Tsec U) (eSec U)
  let U1 := FixedRank.free X 1; let U0 := FixedRank.free X 0
  let e1 := freeOneIsoUnit X; have hZ := isZero_free_zero_dp X
  let Mfr : FixedRank X 2 := FixedRank.castRank rfl (U1.biprod U1)
  let eBip : (U1.biprod U1).obj.obj ≅ U1.obj.obj ⊞ U1.obj.obj := U1.biprodObjIso U1
  let eMfr : Mfr.obj.obj ≅ M := eBip ≪≫ Limits.biprod.mapIso e1 e1
  let F₁ : LocallySplitFiltration X 1 :=
    { rk := ![2, 1, 0], gradedRk := ![1, 1], rk_last := rfl
      rk_step r := by fin_cases r <;> rfl
      step | ⟨0, _⟩ => Mfr | ⟨1, _⟩ => U1 | ⟨2, _⟩ => U0
      graded | ⟨0, _⟩ => U1 | ⟨1, _⟩ => U1
      incl | ⟨0, _⟩ => Limits.biprod.inr ≫ eBip.inv | ⟨1, _⟩ => 0
      proj | ⟨0, _⟩ => eBip.hom ≫ Limits.biprod.fst | ⟨1, _⟩ => 𝟙 _
      comp_zero
        | ⟨0, _⟩ => by
          change (Limits.biprod.inr ≫ eBip.inv) ≫ eBip.hom ≫ Limits.biprod.fst = 0
          rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inr_fst]
        | ⟨1, _⟩ => Limits.zero_comp
      shortExact
        | ⟨0, _⟩ => ShortComplex.Splitting.shortExact
          { r := eBip.hom ≫ Limits.biprod.snd, s := Limits.biprod.inl ≫ eBip.inv
            f_r := by
              change (Limits.biprod.inr ≫ eBip.inv) ≫ eBip.hom ≫ Limits.biprod.snd = 𝟙 _
              rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inr_snd]
            s_g := by
              change (Limits.biprod.inl ≫ eBip.inv) ≫ eBip.hom ≫ Limits.biprod.fst = 𝟙 _
              rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inl_fst]
            id := by
              change (eBip.hom ≫ Limits.biprod.snd) ≫ (Limits.biprod.inr ≫ eBip.inv) +
                (eBip.hom ≫ Limits.biprod.fst) ≫ (Limits.biprod.inl ≫ eBip.inv) = 𝟙 _
              rw [Category.assoc eBip.hom _ (Limits.biprod.inr ≫ eBip.inv),
                Category.assoc eBip.hom _ (Limits.biprod.inl ≫ eBip.inv),
                ← Category.assoc Limits.biprod.snd, ← Category.assoc Limits.biprod.fst,
                ← Preadditive.comp_add, ← Preadditive.add_comp,
                add_comm (Limits.biprod.snd ≫ _), Limits.biprod.total,
                Category.id_comp, Iso.hom_inv_id] }
        | ⟨1, _⟩ => ShortComplex.Splitting.shortExact
          { r := 0, s := 𝟙 _, f_r := hZ.eq_of_src _ _, s_g := Category.id_comp _, id := by simp } }
  let F₂ : LocallySplitFiltration X 2 :=
    { rk := ![2, 1, 1, 0], gradedRk := ![1, 0, 1], rk_last := rfl
      rk_step r := by fin_cases r <;> rfl
      step | ⟨0, _⟩ => Mfr | ⟨1, _⟩ => U1 | ⟨2, _⟩ => U1 | ⟨3, _⟩ => U0
      graded | ⟨0, _⟩ => U1 | ⟨1, _⟩ => U0 | ⟨2, _⟩ => U1
      incl | ⟨0, _⟩ => Limits.biprod.inr ≫ eBip.inv | ⟨1, _⟩ => 𝟙 _ | ⟨2, _⟩ => 0
      proj | ⟨0, _⟩ => eBip.hom ≫ Limits.biprod.fst | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 𝟙 _
      comp_zero
        | ⟨0, _⟩ => by
          change (Limits.biprod.inr ≫ eBip.inv) ≫ eBip.hom ≫ Limits.biprod.fst = 0
          rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.biprod.inr_fst]
        | ⟨1, _⟩ => Limits.comp_zero | ⟨2, _⟩ => Limits.zero_comp
      shortExact
        | ⟨0, _⟩ => F₁.shortExact 0
        | ⟨1, _⟩ => ShortComplex.Splitting.shortExact
          { r := 𝟙 _, s := 0, f_r := Category.id_comp _, s_g := hZ.eq_of_tgt _ _, id := by simp }
        | ⟨2, _⟩ => F₁.shortExact 1 }
  have hGT1 : IsGriffithsTransverseFiltration conn F₁ eMfr := fun U D p s hs ↦ by
    rcases p with ⟨p, hp⟩
    match p, hp with
    | 0, _ =>
      refine ⟨eMfr.inv.app U (chartConnApply (conn.onOpen U) D s), ?_⟩
      change (filtrationInclToZero F₁ 0 ≫ eMfr.hom).app U _ = _
      rw [filtrationInclToZero_zero, Category.id_comp]
      change (eMfr.inv ≫ eMfr.hom).app U _ = _; rw [eMfr.inv_hom_id]; rfl
    | 1, _ =>
      obtain ⟨t, rfl⟩ := hs
      have h0 : filtrationInclToZero F₁ (1 : Fin 2).succ = 0 := by
        rw [filtrationInclToZero_succ]; exact Limits.zero_comp
      change chartConnApply (conn.onOpen U) D
        ((filtrationInclToZero F₁ (1 : Fin 2).succ ≫ eMfr.hom).app U t) ∈ _
      rw [h0, Limits.zero_comp]
      change chartConnApply (conn.onOpen U) D 0 ∈ _
      have hz : chartConnApply (conn.onOpen U) D 0 = 0 := by
        let instAlg := Scheme.Modules.chartAlgebra f ⊤ U (le_preimage_top f U)
        let instMod := Scheme.Modules.chartBaseModule f ⊤ U (le_preimage_top f U) M
        let c' : @AlgebraicGeometry.ModuleConnection ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, U)
            ↑Γ(M, U) _ _ instAlg _ instMod _ := conn.onOpen U
        exact (c' D).map_zero
      rw [hz]
      exact ⟨0, by
        change (filtrationInclToZero F₁ (1 : Fin 2).castSucc ≫ eMfr.hom).app U 0 = 0
        rw [map_zero]⟩
  let s₀ : ↑Γ(M, ⊤) := eSec ⊤ (0, 1)
  have hL : chartConnApply (conn.onOpen ⊤) (Scheme.Modules.affineLineDeriv ℂ) s₀ =
      eSec ⊤ (1, 0) := by
    have hT : Tsec ⊤ = Scheme.Modules.affineLineCoord ℂ := by
      dsimp [Tsec]
      rw [show Opens.leTop (⊤ : X.Opens) = 𝟙 ⊤ from rfl, op_id,
        CategoryTheory.Functor.map_id]; rfl
    let instAlg := Scheme.Modules.chartAlgebra f ⊤ ⊤ (le_preimage_top f ⊤)
    have h0 : Scheme.Modules.chartDerivationApply (Scheme.Modules.affineLineDeriv ℂ)
        (0 : ↑Γ(X, ⊤)) = 0 :=
      @Derivation.map_zero ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, ⊤) ↑Γ(X, ⊤) _ _ _ instAlg _
        (@Algebra.toModule _ _ _ _ instAlg) (Scheme.Modules.affineLineDeriv ℂ)
    have h1 : Scheme.Modules.chartDerivationApply (Scheme.Modules.affineLineDeriv ℂ)
        (1 : ↑Γ(X, ⊤)) = 0 :=
      @Derivation.map_one_eq_zero ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, ⊤) ↑Γ(X, ⊤) _ _ _ instAlg _
        (@Algebra.toModule _ _ _ _ instAlg) (Scheme.Modules.affineLineDeriv ℂ)
    have hact : chartConnApply (shearConn ⊤) (Scheme.Modules.affineLineDeriv ℂ) (eSec ⊤ (0, 1)) =
        eSec ⊤ (Scheme.Modules.chartDerivationApply (Scheme.Modules.affineLineDeriv ℂ) 0 +
            Scheme.Modules.chartDerivationApply (Scheme.Modules.affineLineDeriv ℂ) (Tsec ⊤) * 1,
          Scheme.Modules.chartDerivationApply (Scheme.Modules.affineLineDeriv ℂ) 1) :=
      @affineShearConn_apply ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(X, ⊤) ↑Γ(M, ⊤) _ _
        instAlg _ (Scheme.Modules.chartBaseModule f ⊤ ⊤ (le_preimage_top f ⊤) M) _
        (Scheme.Modules.chartScalarTower f ⊤ ⊤ (le_preimage_top f ⊤) M)
        (Tsec ⊤) (eSec ⊤) (Scheme.Modules.affineLineDeriv ℂ) (0, 1)
    change chartConnApply (shearConn ⊤) (Scheme.Modules.affineLineDeriv ℂ) (eSec ⊤ (0, 1)) =
      eSec ⊤ (1, 0)
    rw [hact, h0, h1, hT, Scheme.Modules.affineLineDeriv_coord]; simp
  have hInr : ∀ t : ↑Γ(U1.obj.obj, ⊤),
      (Limits.biprod.inr ≫ eBip.inv ≫ eMfr.hom).app ⊤ t =
        eSec ⊤ (0, (Scheme.Modules.unitSectionsLinearEquiv X ⊤).symm (e1.hom.app ⊤ t)) := fun t ↦ by
    change (Limits.biprod.inr ≫ eBip.inv ≫ eBip.hom ≫ Limits.biprod.map e1.hom e1.hom).app ⊤ t = _
    rw [← Category.assoc eBip.inv eBip.hom, eBip.inv_hom_id, Category.id_comp,
      Limits.biprod.inr_map]
    change (Limits.biprod.inr : 𝟙_ X.Modules ⟶ M).app ⊤ (e1.hom.app ⊤ t) =
      (Limits.biprod.inl : 𝟙_ X.Modules ⟶ M).app ⊤ (Scheme.Modules.unitSectionsLinearEquiv X ⊤ 0) +
        (Limits.biprod.inr : 𝟙_ X.Modules ⟶ M).app ⊤
          (Scheme.Modules.unitSectionsLinearEquiv X ⊤
            ((Scheme.Modules.unitSectionsLinearEquiv X ⊤).symm (e1.hom.app ⊤ t)))
    rw [LinearEquiv.apply_symm_apply, map_zero, map_zero, zero_add]
  have he1_id : e1.hom.app ⊤ (e1.inv.app ⊤ (Scheme.Modules.unitSectionsLinearEquiv X ⊤ 1)) =
      Scheme.Modules.unitSectionsLinearEquiv X ⊤ 1 := by
    change (e1.inv ≫ e1.hom).app ⊤ _ = _; rw [e1.inv_hom_id]; rfl
  have hNotFlat : ¬ IsFlatFiltration conn F₁ eMfr := fun hFl ↦ by
    have hs₀ : s₀ ∈ filtrationSectionSubmodule F₁ eMfr ⊤ 1 := by
      refine ⟨e1.inv.app ⊤ (Scheme.Modules.unitSectionsLinearEquiv X ⊤ 1), ?_⟩
      change (filtrationInclToZero F₁ (0 : Fin 2).succ ≫ eMfr.hom).app ⊤ _ = s₀
      simp only [filtrationInclToZero_succ, Fin.castSucc_zero, filtrationInclToZero_zero,
        Category.comp_id]
      change (Limits.biprod.inr ≫ eBip.inv ≫ eMfr.hom).app ⊤ _ = _
      rw [hInr, he1_id, LinearEquiv.symm_apply_apply]
    obtain ⟨t, ht⟩ := hFl ⊤ (Scheme.Modules.affineLineDeriv ℂ) 1 s₀ hs₀
    change (filtrationInclToZero F₁ (0 : Fin 2).succ ≫ eMfr.hom).app ⊤ t = _ at ht
    simp only [filtrationInclToZero_succ, Fin.castSucc_zero, filtrationInclToZero_zero,
      Category.comp_id] at ht
    have ht' : chartConnApply (conn.onOpen ⊤) (Scheme.Modules.affineLineDeriv ℂ) s₀ =
        (Limits.biprod.inr ≫ eBip.inv ≫ eMfr.hom).app ⊤ t := ht.symm
    rw [hL, hInr] at ht'
    exact one_ne_zero (congrArg Prod.fst ((eSec ⊤).injective ht'))
  have hF2_1 : filtrationInclToZero F₂ (0 : Fin 3).succ = Limits.biprod.inr ≫ eBip.inv := by
    simp only [filtrationInclToZero_succ, Fin.castSucc_zero, filtrationInclToZero_zero,
      Category.comp_id]
    rfl
  have hF2_2 : filtrationInclToZero F₂ (1 : Fin 3).succ = Limits.biprod.inr ≫ eBip.inv := by
    rw [filtrationInclToZero_succ]
    change (𝟙 U1.obj.obj ≫ filtrationInclToZero F₂ (0 : Fin 3).succ) = _
    rw [Category.id_comp, hF2_1]
  have hNotGT2 : ¬ IsGriffithsTransverseFiltration conn F₂ eMfr := fun hGT ↦ by
    have hs₀ : s₀ ∈ filtrationSectionSubmodule F₂ eMfr ⊤ 2 := by
      refine ⟨e1.inv.app ⊤ (Scheme.Modules.unitSectionsLinearEquiv X ⊤ 1), ?_⟩
      change (filtrationInclToZero F₂ (1 : Fin 3).succ ≫ eMfr.hom).app ⊤ _ = s₀
      rw [hF2_2]
      change (Limits.biprod.inr ≫ eBip.inv ≫ eMfr.hom).app ⊤ _ = _
      rw [hInr, he1_id, LinearEquiv.symm_apply_apply]
    obtain ⟨t, ht⟩ := hGT ⊤ (Scheme.Modules.affineLineDeriv ℂ) 1 s₀ hs₀
    change (filtrationInclToZero F₂ (0 : Fin 3).succ ≫ eMfr.hom).app ⊤ t = _ at ht
    rw [hF2_1] at ht
    have ht' : chartConnApply (conn.onOpen ⊤) (Scheme.Modules.affineLineDeriv ℂ) s₀ =
        (Limits.biprod.inr ≫ eBip.inv ≫ eMfr.hom).app ⊤ t := ht.symm
    rw [hL, hInr] at ht'
    exact one_ne_zero (congrArg Prod.fst ((eSec ⊤).injective ht'))
  exact ⟨X, f, M, conn, F₁, eMfr, F₂, eMfr, hflat, hGT1, hNotFlat, hNotGT2⟩

private lemma opens_eq_top_iso_ι {X : Scheme.{0}} {U : X.Opens} (htop : U = ⊤) :
    ((eqToIso (congrArg Scheme.Opens.toScheme htop)) ≪≫ X.topIso).hom = U.ι := by
  subst htop; simp

/-- Canonical `ℂ`-point at `∞` of the unpunctured projective line `ℙ¹_ℂ`. -/
@[expose] def projectiveLineEmptyBasepoint :
    ComplexPoint puncturedProjectiveLineEmpty.complementOpens :=
  let htop : puncturedProjectiveLineEmpty.complementOpens = ⊤ := by
    ext x
    change x ∈ (∅ᶜ : Set (projectiveLine ℂ)) ↔ x ∈ (Set.univ : Set (projectiveLine ℂ))
    simp
  let eTop : puncturedProjectiveLineEmpty.complementOpens.toScheme ≅ projectiveLine ℂ :=
    eqToIso (congrArg Scheme.Opens.toScheme htop) ≪≫ Scheme.topIso (projectiveLine ℂ)
  { hom := projectiveLine.infinitySection ℂ ≫ eTop.inv
    isOver :=
      { comp_over := by
          have he : eTop.inv ≫ puncturedProjectiveLineEmpty.complementOpens.ι =
              𝟙 (projectiveLine ℂ) := by
            rw [← opens_eq_top_iso_ι htop]; exact eTop.inv_hom_id
          have hst : eTop.inv ≫ puncturedProjectiveLineEmpty.complementStructMor =
              (projectiveLine ℂ ↘ Spec (.of ℂ)) := by
            change eTop.inv ≫ puncturedProjectiveLineEmpty.complementOpens.ι ≫
                puncturedProjectiveLineEmpty.structMor = (projectiveLine ℂ ↘ Spec (.of ℂ))
            rw [← Category.assoc, he]; erw [Category.id_comp]; rfl
          change (projectiveLine.infinitySection ℂ ≫ eTop.inv) ≫
              puncturedProjectiveLineEmpty.complementStructMor =
            𝟙 (Spec (.of ℂ)) ≫ (Spec (.of ℂ) ↘ Spec (.of ℂ))
          rw [Category.assoc, hst, projectiveLine.infinitySection_over ℂ, Category.id_comp]
          exact (Scheme.Spec.map_id (Opposite.op (CommRingCat.of ℂ))).symm } }

/-- Canonical trivial rank-`1` flat bundle on the unpunctured projective line `ℙ¹_ℂ`. -/
@[expose] def trivialFlatBundleProjectiveLineEmpty :
    FlatBundleOnPuncturedCurve puncturedProjectiveLineEmpty 1 where
  bundle := FixedRank.free puncturedProjectiveLineEmpty.complementOpens 1
  conn := (SheafConnection.trivialUnit puncturedProjectiveLineEmpty.complementStructMor).ofIso
    (freeOneIsoUnit puncturedProjectiveLineEmpty.complementOpens).symm
  conn_flat := SheafConnection.isFlat_ofIso
    (SheafConnection.isFlat_trivialUnit puncturedProjectiveLineEmpty.complementStructMor) _
  basepoint := projectiveLineEmptyBasepoint
  monodromy := fun x ↦ x.2.elim

/-- Canonical `ℂ`-linear identification `𝒪_X(s) ≃ₗ[ℂ] ℂ` on the fiber of `FixedRank.free X 1`. -/
@[expose] def complexFiberFreeOneEquiv {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (s : ComplexPoint X) :
    ComplexFiber (FixedRank.free X 1).obj.obj s ≃ₗ[ℂ] ℂ :=
  let e1 : (Scheme.Modules.pullback s.hom).obj (FixedRank.free X 1).obj.obj ≅
      𝟙_ (Spec (.of ℂ)).Modules :=
    (Scheme.Modules.pullback s.hom).mapIso (freeOneIsoUnit X) ≪≫
      Scheme.Modules.pullbackObjUnitIso s.hom
  let eUnit : ↑(AlgebraicGeometry.moduleSpecΓFunctor.obj (𝟙_ (Spec (.of ℂ)).Modules)) ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ (Scheme.ΓSpecIso (.of ℂ)).hom
        ((Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm v)
      invFun := fun z ↦
        (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤) ((Scheme.ΓSpecIso (.of ℂ)).inv z)
      map_add' := fun v₁ v₂ ↦ by
        have hadd :
            (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm (v₁ + v₂) =
              (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm v₁ +
                (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm v₂ :=
          (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm.map_add v₁ v₂
        change (Scheme.ΓSpecIso (.of ℂ)).hom
            ((Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm (v₁ + v₂)) = _
        rw [hadd, map_add]
      map_smul' := fun c v ↦ by
        have hsmul :
            (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm (c • v) =
              ((Scheme.ΓSpecIso (.of ℂ)).inv c) *
                (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm v :=
          (Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm.map_smul
            ((Scheme.ΓSpecIso (.of ℂ)).inv c) v
        change (Scheme.ΓSpecIso (.of ℂ)).hom
            ((Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm (c • v)) =
          c * (Scheme.ΓSpecIso (.of ℂ)).hom
            ((Scheme.Modules.unitSectionsLinearEquiv (Spec (.of ℂ)) ⊤).symm v)
        rw [hsmul, map_mul]
        congr 1; change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) c = c
        rw [Iso.inv_hom_id]; rfl
      left_inv := fun v ↦ by
        change ((Scheme.ΓSpecIso (.of ℂ)).hom ≫ (Scheme.ΓSpecIso (.of ℂ)).inv) v = v
        rw [Iso.hom_inv_id]; rfl
      right_inv := fun z ↦ by
        change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) z = z
        rw [Iso.inv_hom_id]; rfl }
  ((complexFiberLinearEquiv _ s).trans
    (AlgebraicGeometry.moduleSpecΓFunctor.mapIso e1).toLinearEquiv).trans eUnit

/-- Canonical `ℤ`-lattice embedding `ℤ →ₗ[ℤ] 𝒪_X(s)` for the rank-`1` free bundle. -/
@[expose] def complexFiberFreeOneLatticeMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (s : ComplexPoint X) : ℤ →ₗ[ℤ] ComplexFiber (FixedRank.free X 1).obj.obj s :=
  ((complexFiberFreeOneEquiv s).symm.toLinearMap.restrictScalars ℤ).comp
    TauCeti.Hodge.tateLatticeMap

theorem isBaseChange_complexFiberFreeOneLatticeMap {X : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] (s : ComplexPoint X) :
    IsBaseChange ℂ (complexFiberFreeOneLatticeMap s) :=
  IsBaseChange.of_equiv
    (TauCeti.Hodge.isBaseChange_tateLatticeMap.equiv.trans (complexFiberFreeOneEquiv s).symm)
    fun x ↦ by
      simp [complexFiberFreeOneLatticeMap, IsBaseChange.equiv_tmul]

theorem complexFiberFreeOneEquiv_conj {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (s : ComplexPoint X) (v : ComplexFiber (FixedRank.free X 1).obj.obj s) :
    complexFiberFreeOneEquiv s ((TauCeti.Hodge.latticeConjugation
        (isBaseChange_complexFiberFreeOneLatticeMap s)).toEquiv v) =
      (TauCeti.Hodge.latticeConjugation TauCeti.Hodge.isBaseChange_tateLatticeMap).toEquiv
        (complexFiberFreeOneEquiv s v) := by
  simp only [TauCeti.Hodge.latticeConjugation_toEquiv_apply]
  have huniq :
      ((complexFiberFreeOneEquiv s).symm.toLinearMap ∘ₛₗ
        (TauCeti.Hodge.latticeConj TauCeti.Hodge.isBaseChange_tateLatticeMap ∘ₛₗ
          (complexFiberFreeOneEquiv s).toLinearMap)) =
        TauCeti.Hodge.latticeConj (isBaseChange_complexFiberFreeOneLatticeMap s) := by
    refine TauCeti.Hodge.latticeConj_unique (isBaseChange_complexFiberFreeOneLatticeMap s) _
      fun n ↦ ?_
    change (complexFiberFreeOneEquiv s).symm
        (TauCeti.Hodge.latticeConj TauCeti.Hodge.isBaseChange_tateLatticeMap
          (complexFiberFreeOneEquiv s ((complexFiberFreeOneEquiv s).symm
            (TauCeti.Hodge.tateLatticeMap n)))) =
      (complexFiberFreeOneEquiv s).symm (TauCeti.Hodge.tateLatticeMap n)
    rw [(complexFiberFreeOneEquiv s).apply_symm_apply, TauCeti.Hodge.latticeConj_ι]
  simpa using (congrArg (complexFiberFreeOneEquiv s) (LinearMap.congr_fun huniq v)).symm

/-- Weight-`0` Tate Hodge structure on the fiber of `FixedRank.free X 1` at `s`. -/
@[expose] def fiberTateZeroHodge {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] (s : ComplexPoint X) :
    TauCeti.Hodge.HodgeStructure (isBaseChange_complexFiberFreeOneLatticeMap s) 0 :=
  (TauCeti.Hodge.tate 0).comap (complexFiberFreeOneEquiv s) (complexFiberFreeOneEquiv_conj s)

/-- Canonical trivial weight-`0` rank-`1` VHS on the unpunctured projective line `ℙ¹_ℂ`. -/
@[expose] def trivialVariationOfHodgeProjectiveLineEmpty :
    VariationOfHodgeOnPuncturedCurve puncturedProjectiveLineEmpty 0 1 :=
  let hrk0 :
      (trivialRankOneFiltration puncturedProjectiveLineEmpty.complementOpens).rk 0 = 1 := rfl
  let step0 :
      (trivialRankOneFiltration puncturedProjectiveLineEmpty.complementOpens).step 0 ≅
        FixedRank.castRank hrk0.symm trivialFlatBundleProjectiveLineEmpty.bundle :=
    ObjectProperty.isoMk
      (P := FiniteLocallyFreeSheaf.isConstantRank puncturedProjectiveLineEmpty.complementOpens 1)
      (eqToIso (FixedRank.castRank_obj hrk0.symm trivialFlatBundleProjectiveLineEmpty.bundle).symm)
  { flatBundle := trivialFlatBundleProjectiveLineEmpty
    hodgeFiltration := trivialRankOneFiltration puncturedProjectiveLineEmpty.complementOpens
    totalRank_eq := hrk0
    stepZeroIso := step0
    griffiths_transverse := fun U D p s _ ↦ by
      rcases p with ⟨_ | _, hp⟩
      · let e₀ := fixedRankObjIso step0 ≪≫
            eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
              (FixedRank.castRank_obj hrk0.symm _))
        refine ⟨e₀.inv.app U
          (chartConnApply (trivialFlatBundleProjectiveLineEmpty.conn.onOpen U) D s), ?_⟩
        change (filtrationInclToZero
            (trivialRankOneFiltration puncturedProjectiveLineEmpty.complementOpens) 0 ≫
            e₀.hom).app U (e₀.inv.app U _) = _
        rw [filtrationInclToZero_zero, Category.id_comp]
        change (e₀.inv ≫ e₀.hom).app U _ = _; rw [e₀.inv_hom_id]; rfl
      · omega
    fiberLattice := fun _ ↦ ℤ
    fiberLatticeAddCommGroup := fun _ ↦ inferInstance
    fiberLatticeMap := fun s ↦ complexFiberFreeOneLatticeMap s
    fiberLattice_isBaseChange := fun s ↦ isBaseChange_complexFiberFreeOneLatticeMap s
    fiberHodge := fun s ↦ fiberTateZeroHodge s
    fiberHodge_eq_filtration := fun s p ↦ by
      rcases p with ⟨_ | _ | _, hp⟩
      · change (fiberTateZeroHodge s).F 0 = filtrationFiberSubspace _ _ s 0
        erw [filtrationFiberSubspace_zero]
        ext v
        simp [fiberTateZeroHodge, TauCeti.Hodge.HodgeStructureOn.comap_F, TauCeti.Hodge.tate_F]
      · have hbot : (fiberTateZeroHodge s).F 1 = ⊥ := by
          ext v
          simp [fiberTateZeroHodge, TauCeti.Hodge.HodgeStructureOn.comap_F, TauCeti.Hodge.tate_F]
        change (fiberTateZeroHodge s).F 1 = filtrationFiberSubspace _ _ s 1
        rw [hbot]
        change (⊥ : Submodule ℂ _) =
          LinearMap.range (complexFiberMap (filtrationInclToZero _ (0 : Fin 1).succ ≫ _) s)
        have h0 : filtrationInclToZero
            (trivialRankOneFiltration puncturedProjectiveLineEmpty.complementOpens)
            (0 : Fin 1).succ = 0 := by
          simp only [filtrationInclToZero_succ, Fin.castSucc_zero, filtrationInclToZero_zero,
            Category.comp_id]
          rfl
        erw [h0, Limits.zero_comp, complexFiberMap_zero, LinearMap.range_zero]
      · omega
    monodromy_preserves_lattice := fun x _ ↦ x.2.elim }

private lemma restrictUnitIso_app (C : Scheme.{0}) (U₀ : C.Opens) (W : U₀.toScheme.Opens)
    (x : ↑Γ(C, U₀.ι ''ᵁ W)) :
    let ψ : (Scheme.Modules.restrictFunctor U₀.ι).obj (𝟙_ C.Modules) ⟶
        𝟙_ U₀.toScheme.Modules :=
      (Scheme.Modules.restrictFunctorIsoPullback U₀.ι).hom.app (𝟙_ C.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso U₀.ι).hom
    (Scheme.Modules.unitSectionsLinearEquiv U₀.toScheme W).symm
        (ψ.app W (Scheme.Modules.unitSectionsLinearEquiv C (U₀.ι ''ᵁ W) x)) =
      (U₀.ι.appLE (U₀.ι ''ᵁ W) W (fun z hz ↦ ⟨z, hz, rfl⟩) x) *
        (U₀.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
          ((Scheme.Modules.unitSectionsLinearEquiv U₀.toScheme ⊤).symm
            (ψ.app ⊤ (Scheme.Modules.unitSectionsLinearEquiv C (U₀.ι ''ᵁ ⊤) 1)))) := by
  intro ψ
  let sec1 : ↑Γ((Scheme.Modules.restrictFunctor U₀.ι).obj (𝟙_ C.Modules), W) :=
    Scheme.Modules.unitSectionsLinearEquiv C (U₀.ι ''ᵁ W) 1
  let sec1T : ↑Γ((Scheme.Modules.restrictFunctor U₀.ι).obj (𝟙_ C.Modules), ⊤) :=
    Scheme.Modules.unitSectionsLinearEquiv C (U₀.ι ''ᵁ ⊤) 1
  have hx1 : Scheme.Modules.unitSectionsLinearEquiv C (U₀.ι ''ᵁ W) x =
      (U₀.ι.appLE (U₀.ι ''ᵁ W) W (fun z hz ↦ ⟨z, hz, rfl⟩) x) • sec1 := by
    change x = (U₀.ι.appIso W).inv
        (U₀.ι.appLE (U₀.ι ''ᵁ W) W (fun z hz ↦ ⟨z, hz, rfl⟩) x) * 1
    rw [mul_one]
    have hhom : U₀.ι.appLE (U₀.ι ''ᵁ W) W (fun z hz ↦ ⟨z, hz, rfl⟩) x =
        (U₀.ι.appIso W).hom x := by
      refine congrArg (fun φ : Γ(C, U₀.ι ''ᵁ W) ⟶ Γ(U₀.toScheme, W) ↦
          ConcreteCategory.hom φ x) ?_
      simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app, homOfLE_leOfHom,
        Scheme.Opens.toScheme_presheaf_map, Quiver.Hom.unop_op, Scheme.Opens.ι_appIso,
        Iso.refl_hom]
      erw [← C.presheaf.map_comp]
      simp [Subsingleton.elim (_ ≫ _) (𝟙 _)]; rfl
    rw [hhom, ← ConcreteCategory.comp_apply, (U₀.ι.appIso W).hom_inv_id]
    rfl
  have hlin := Scheme.Modules.Hom.app_smul ψ
    (U₀.ι.appLE (U₀.ι ''ᵁ W) W (fun z hz ↦ ⟨z, hz, rfl⟩) x) sec1
  have hnat := sheafHom_naturality ψ (le_top : W ≤ ⊤) sec1T
  have h1 : ψ.app W sec1 =
      (𝟙_ U₀.toScheme.Modules).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ψ.app ⊤ sec1T) := by
    rw [← hnat]
    congr 1
    exact (map_one (C.presheaf.map _).hom).symm
  erw [hx1, hlin, h1]; rfl

private lemma trivialUnit_restrict_compat (P : PuncturedComplexCurve)
    (hglobal : ∀ c0 : ↑Γ(P.complementOpens.toScheme, ⊤),
      ∃ cℂ : ℂ, c0 = P.complementStructMor.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv cℂ))
    (U : P.complementOpens.toScheme.Opens)
    (D_C : Scheme.Modules.ChartDerivation P.structMor ⊤ (P.openToCurve U)
      (le_preimage_top P.structMor _))
    (D_U : Scheme.Modules.ChartDerivation P.complementStructMor ⊤ U
      (le_preimage_top P.complementStructMor U))
    (hcompat : IsOpenImmersionCompatibleDeriv P U D_C D_U)
    (a : ↑Γ(P.C, P.openToCurve U)) :
    let ψ : (Scheme.Modules.restrictFunctor P.complementOpens.ι).obj (𝟙_ P.C.Modules) ⟶
        𝟙_ P.complementOpens.toScheme.Modules :=
      (Scheme.Modules.restrictFunctorIsoPullback P.complementOpens.ι).hom.app (𝟙_ P.C.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso P.complementOpens.ι).hom
    Scheme.Modules.chartDerivationApply D_U
        ((Scheme.Modules.unitSectionsLinearEquiv P.complementOpens.toScheme U).symm
          (ψ.app U (Scheme.Modules.unitSectionsLinearEquiv P.C (P.openToCurve U) a))) =
      (Scheme.Modules.unitSectionsLinearEquiv P.complementOpens.toScheme U).symm
        (ψ.app U (Scheme.Modules.unitSectionsLinearEquiv P.C (P.openToCurve U)
          (Scheme.Modules.chartDerivationApply D_C a))) := by
  intro ψ
  have hψ_sec : ∀ (W : P.complementOpens.toScheme.Opens) (x : ↑Γ(P.C, P.openToCurve W)),
      (Scheme.Modules.unitSectionsLinearEquiv P.complementOpens.toScheme W).symm
          (ψ.app W (Scheme.Modules.unitSectionsLinearEquiv P.C (P.openToCurve W) x)) =
        (P.complementOpens.ι.appLE (P.openToCurve W) W (fun z hz ↦ ⟨z, hz, rfl⟩) x) *
          (P.complementOpens.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
            ((Scheme.Modules.unitSectionsLinearEquiv P.complementOpens.toScheme ⊤).symm
              (ψ.app ⊤ (Scheme.Modules.unitSectionsLinearEquiv P.C (P.openToCurve ⊤) 1)))) :=
    fun W x ↦ restrictUnitIso_app P.C P.complementOpens W x
  let c0 : ↑Γ(P.complementOpens.toScheme, ⊤) :=
    (Scheme.Modules.unitSectionsLinearEquiv P.complementOpens.toScheme ⊤).symm
      (ψ.app ⊤ (Scheme.Modules.unitSectionsLinearEquiv P.C (P.openToCurve ⊤) 1))
  obtain ⟨cℂ, hc_eq⟩ := hglobal c0
  have hD_c0 : Scheme.Modules.chartDerivationApply D_U
      (P.complementOpens.toScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op c0) = 0 := by
    let instAlg := Scheme.Modules.chartAlgebra P.complementStructMor ⊤ U (le_preimage_top _ U)
    have hAlg : P.complementOpens.toScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op c0 =
        P.complementStructMor.appLE ⊤ U (le_preimage_top _ U)
          ((Scheme.ΓSpecIso (.of ℂ)).inv cℂ) := by
      rw [hc_eq]; rfl
    rw [hAlg]
    exact @Derivation.map_algebraMap ↑Γ(Spec (.of ℂ), ⊤) ↑Γ(P.complementOpens.toScheme, U)
      ↑Γ(P.complementOpens.toScheme, U) _ _ _ instAlg _ (@Algebra.toModule _ _ _ _ instAlg) D_U _
  rw [hψ_sec U a, hψ_sec U (Scheme.Modules.chartDerivationApply D_C a),
    chartDerivationApply_leibniz P.complementStructMor U D_U, hD_c0, mul_zero, add_zero, hcompat a]

private lemma fixedRankObjIso_isoMk {X : Scheme.{0}} {r : ℕ}
    {E₁ E₂ : FiniteLocallyFreeSheaf.FixedRank X r} (e : E₁.obj ≅ E₂.obj) :
    (fixedRankObjIso (ObjectProperty.isoMk (P := FiniteLocallyFreeSheaf.isConstantRank X r)
      e)).hom = (Scheme.Modules.isFiniteLocallyFree X).ι.map e.hom := rfl

private lemma fixedRankObjIso_isoMk_eqToIso {X : Scheme.{0}} {r : ℕ}
    {E₁ E₂ : FiniteLocallyFreeSheaf.FixedRank X r} (h : E₁.obj = E₂.obj) :
    (fixedRankObjIso (ObjectProperty.isoMk (P := FiniteLocallyFreeSheaf.isConstantRank X r)
      (eqToIso h))).hom = eqToHom (congrArg (·.obj) h) := by
  rw [fixedRankObjIso_isoMk, eqToIso.hom, eqToHom_map]

private lemma trivialLogExt_conn_restrict_compat (P : PuncturedComplexCurve)
    (hglobal : ∀ c0 : ↑Γ(P.complementOpens.toScheme, ⊤),
      ∃ cℂ : ℂ, c0 = P.complementStructMor.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv cℂ))
    (U : P.complementOpens.toScheme.Opens)
    (D_C : Scheme.Modules.ChartDerivation P.structMor ⊤ (P.openToCurve U)
      (le_preimage_top P.structMor (P.openToCurve U)))
    (D_U : Scheme.Modules.ChartDerivation P.complementStructMor ⊤ U
      (le_preimage_top P.complementStructMor U))
    (hcompat : IsOpenImmersionCompatibleDeriv P U D_C D_U)
    (s : ↑Γ((FixedRank.free P.C 1).obj.obj, P.openToCurve U)) :
    let ePullObj : (Scheme.Modules.pullback P.complementOpens.ι).obj
          (FixedRank.free P.C 1).obj.obj ≅
        (FixedRank.free P.complementOpens 1).obj.obj :=
      (Scheme.Modules.pullback P.complementOpens.ι).mapIso (freeOneIsoUnit P.C) ≪≫
        Scheme.Modules.pullbackObjUnitIso P.complementOpens.ι ≪≫
        (freeOneIsoUnit P.complementOpens).symm
    let ePull :
        (FixedRank.pullback P.complementOpens.ι).obj (FixedRank.free P.C 1) ≅
          FixedRank.free P.complementOpens 1 :=
      ObjectProperty.isoMk (P := FiniteLocallyFreeSheaf.isConstantRank P.complementOpens 1)
        (ObjectProperty.isoMk (P := Scheme.Modules.isFiniteLocallyFree P.complementOpens)
          (eqToIso ((congrArg (·.obj)
            (FixedRank.pullback_obj_obj P.complementOpens.ι (FixedRank.free P.C 1))).trans
            (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)) ≪≫ ePullObj))
    let ePullHom : (Scheme.Modules.pullback P.complementOpens.ι).obj
          (FixedRank.free P.C 1).obj.obj ⟶
        (FixedRank.free P.complementOpens 1).obj.obj :=
      eqToHom ((congrArg (·.obj)
        (FixedRank.pullback_obj_obj P.complementOpens.ι (FixedRank.free P.C 1))).trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)).symm ≫ (fixedRankObjIso ePull).hom
    chartConnApply
        (((SheafConnection.trivialUnit P.complementStructMor).ofIso
          (freeOneIsoUnit P.complementOpens).symm).onOpen U) D_U
        (ePullHom.app U (restrictSectionsToComplement P (FixedRank.free P.C 1).obj.obj U s)) =
      ePullHom.app U (restrictSectionsToComplement P (FixedRank.free P.C 1).obj.obj U
        (((LogarithmicSheafConnection.trivialUnit P).ofIso (freeOneIsoUnit P.C).symm).onOpen
          (P.openToCurve U) D_C
          (isLogDerivation_of_le_complement P (P.openToCurve_le_complement U) D_C) s)) := by
  intro ePullObj ePull ePullHom
  let e1C := freeOneIsoUnit P.C; let e1U := freeOneIsoUnit P.complementOpens
  let ψ : (Scheme.Modules.restrictFunctor P.complementOpens.ι).obj (𝟙_ P.C.Modules) ⟶
      𝟙_ P.complementOpens.toScheme.Modules :=
    (Scheme.Modules.restrictFunctorIsoPullback P.complementOpens.ι).hom.app (𝟙_ P.C.Modules) ≫
      (Scheme.Modules.pullbackObjUnitIso P.complementOpens.ι).hom
  have hnat := ((Scheme.Modules.restrictFunctorIsoPullback P.complementOpens.ι).hom.naturality
      e1C.hom).symm
  have hePull : ePullHom = ePullObj.hom := by
    have h : (fixedRankObjIso ePull).hom =
        eqToHom ((congrArg (·.obj)
          (FixedRank.pullback_obj_obj P.complementOpens.ι (FixedRank.free P.C 1))).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)) ≫ ePullObj.hom := by
      have he : ePull = ObjectProperty.isoMk
          (P := FiniteLocallyFreeSheaf.isConstantRank P.complementOpens 1)
          (ObjectProperty.isoMk (P := Scheme.Modules.isFiniteLocallyFree P.complementOpens)
            (eqToIso ((congrArg (·.obj)
              (FixedRank.pullback_obj_obj P.complementOpens.ι (FixedRank.free P.C 1))).trans
              (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)) ≪≫ ePullObj)) := rfl
      rw [he, fixedRankObjIso_isoMk]; rfl
    change eqToHom _ ≫ (fixedRankObjIso ePull).hom = ePullObj.hom
    rw [h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hsec : ∀ x : ↑Γ((FixedRank.free P.C 1).obj.obj, P.openToCurve U),
      ePullHom.app U (restrictSectionsToComplement P _ U x) =
        e1U.inv.app U (ψ.app U (e1C.hom.app (P.openToCurve U) x)) := fun x ↦ by
    have hrsc : restrictSectionsToComplement P (FixedRank.free P.C 1).obj.obj U x =
        ((Scheme.Modules.restrictFunctorIsoPullback P.complementOpens.ι).hom.app _).app U x :=
      rfl
    rw [hePull, hrsc]
    dsimp only [ePullObj, ψ]
    have h1 := congrArg (fun g ↦ g.app U x) hnat
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app]
      at h1 ⊢
    exact congrArg
      (fun y ↦ e1U.inv.app U ((Scheme.Modules.pullbackObjUnitIso P.complementOpens.ι).hom.app U y))
      h1
  rw [hsec s, hsec _]
  simp only [chartConnApply_ofIso, chartConnApply_trivialUnit_sheaf,
    LogarithmicSheafConnection.ofIso_onOpen, LogarithmicSheafConnection.trivialUnit_onOpen,
    Iso.symm_hom, Iso.symm_inv]
  have hidU : ∀ y, e1U.hom.app U (e1U.inv.app U y) = y := fun y ↦ by
    change (e1U.inv ≫ e1U.hom).app U y = y; rw [e1U.inv_hom_id]; rfl
  have hidC : ∀ y, e1C.hom.app (P.openToCurve U) (e1C.inv.app (P.openToCurve U) y) = y :=
    fun y ↦ by change (e1C.inv ≫ e1C.hom).app _ y = y; rw [e1C.inv_hom_id]; rfl
  rw [hidU, hidC]
  congr 1
  apply (Scheme.Modules.unitSectionsLinearEquiv P.complementOpens.toScheme U).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact trivialUnit_restrict_compat P hglobal U D_C D_U hcompat
    ((Scheme.Modules.unitSectionsLinearEquiv P.C (P.openToCurve U)).symm
      (e1C.hom.app (P.openToCurve U) s))

private lemma globalSections_surjective_projectiveLineEmpty
    (c0 : ↑Γ(puncturedProjectiveLineEmpty.complementOpens.toScheme, ⊤)) :
    ∃ cℂ : ℂ, c0 = puncturedProjectiveLineEmpty.complementStructMor.appTop
      ((Scheme.ΓSpecIso (.of ℂ)).inv cℂ) := by
  let P := puncturedProjectiveLineEmpty
  have htop : P.complementOpens = ⊤ := by
    ext z; change z ∈ (∅ᶜ : Set (projectiveLine ℂ)) ↔ z ∈ (Set.univ : Set (projectiveLine ℂ)); simp
  let eTop : P.complementOpens.toScheme ≅ projectiveLine ℂ :=
    eqToIso (congrArg Scheme.Opens.toScheme htop) ≪≫ Scheme.topIso (projectiveLine ℂ)
  obtain ⟨cℂ, hcℂ⟩ := (projectiveLine.bijective_baseRingToGlobalSections ℂ).2 (eTop.inv.appTop c0)
  refine ⟨cℂ, ?_⟩
  have hbase := Scheme.Modules.baseRingToGlobalSections_apply ℂ (projectiveLine ℂ) cℂ
  have h1 := congrArg eTop.hom.appTop hcℂ
  have heid : eTop.hom.appTop (eTop.inv.appTop c0) = c0 := by
    change (eTop.hom ≫ eTop.inv).appTop c0 = c0; rw [eTop.hom_inv_id]; rfl
  rw [heid, hbase, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop] at h1
  have hm : P.complementStructMor = eTop.hom ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) := by
    change P.complementOpens.ι ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) = _
    rw [← opens_eq_top_iso_ι htop]; rfl
  rw [hm, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
  exact h1.symm

/-- Canonical Deligne–Griffiths extension package on the unpunctured projective line `ℙ¹_ℂ`. -/
def trivialDeligneVHSExtensionsProjectiveLineEmpty :
    DeligneVHSExtensions trivialVariationOfHodgeProjectiveLineEmpty :=
  let P := puncturedProjectiveLineEmpty
  let V := trivialVariationOfHodgeProjectiveLineEmpty
  let ePullObj : (Scheme.Modules.pullback P.complementOpens.ι).obj
        (FixedRank.free P.C 1).obj.obj ≅
      (FixedRank.free P.complementOpens 1).obj.obj :=
    (Scheme.Modules.pullback P.complementOpens.ι).mapIso (freeOneIsoUnit P.C) ≪≫
      Scheme.Modules.pullbackObjUnitIso P.complementOpens.ι ≪≫
      (freeOneIsoUnit P.complementOpens).symm
  let ePull :
      (FixedRank.pullback P.complementOpens.ι).obj (FixedRank.free P.C 1) ≅
        FixedRank.free P.complementOpens 1 :=
    ObjectProperty.isoMk (P := FiniteLocallyFreeSheaf.isConstantRank P.complementOpens 1)
      (ObjectProperty.isoMk (P := Scheme.Modules.isFiniteLocallyFree P.complementOpens)
        (eqToIso ((congrArg (·.obj)
          (FixedRank.pullback_obj_obj P.complementOpens.ι (FixedRank.free P.C 1))).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj _ _)) ≪≫ ePullObj))
  let Elog : LogarithmicExtension P V.flatBundle :=
    { extBundle := FixedRank.free P.C 1
      logConn := (LogarithmicSheafConnection.trivialUnit P).ofIso (freeOneIsoUnit P.C).symm
      restrictIso := ePull
      conn_restrict_compat := fun U D_C D_U hcompat s ↦
        trivialLogExt_conn_restrict_compat P globalSections_surjective_projectiveLineEmpty
          U D_C D_U hcompat s
      residue := fun x ↦ x.2.elim, residue_compat := fun x ↦ x.2.elim
      nearbyIso := fun x ↦ x.2.elim, monodromy_eq_exp_residue := fun x ↦ x.2.elim }
  let extFilt {D : Set ℂ} (_ : IsModIntFundDomain D) : FiltrationExtension V ‹_› :=
    let hrk0C : (trivialRankOneFiltration P.C).rk 0 = 1 := rfl
    let step0C :
        (trivialRankOneFiltration P.C).step 0 ≅ FixedRank.castRank hrk0C.symm Elog.extBundle :=
      ObjectProperty.isoMk (P := FiniteLocallyFreeSheaf.isConstantRank P.C 1)
        (eqToIso (FixedRank.castRank_obj hrk0C.symm Elog.extBundle).symm)
    let pbRk : ∀ i : Fin 2,
        ((trivialRankOneFiltration P.C).pullback P.complementOpens.ι).rk i =
          V.hodgeFiltration.rk i := fun i ↦ by
      rw [LocallySplitFiltration.pullback_rk]; fin_cases i <;> rfl
    let pbStep : ∀ i : Fin 2,
        ((trivialRankOneFiltration P.C).pullback P.complementOpens.ι).step i ≅
          FixedRank.castRank (pbRk i).symm (V.hodgeFiltration.step i) := fun i ↦ by
      rcases i with ⟨_ | _ | _, hi⟩
      · exact ObjectProperty.isoMk
          (P := FiniteLocallyFreeSheaf.isConstantRank P.complementOpens _)
          (eqToIso (congrArg (·.obj) (LocallySplitFiltration.pullback_step
            P.complementOpens.ι (trivialRankOneFiltration P.C) 0)) ≪≫
            (FiniteLocallyFreeSheaf.isConstantRank P.complementOpens 1).ι.mapIso ePull ≪≫
            eqToIso (FixedRank.castRank_obj (pbRk 0).symm (V.hodgeFiltration.step 0)).symm)
      · exact ObjectProperty.isoMk
          (P := FiniteLocallyFreeSheaf.isConstantRank P.complementOpens _)
          (eqToIso ((congrArg (·.obj) (LocallySplitFiltration.pullback_step
              P.complementOpens.ι (trivialRankOneFiltration P.C) 1)).trans
            ((FixedRank.pullback_obj_obj P.complementOpens.ι (FixedRank.free P.C 0)).trans
              (congrArg (FiniteLocallyFreeSheaf.pullback P.complementOpens.ι).obj
                (FixedRank.free_obj P.C 0)))) ≪≫
            FiniteLocallyFreeSheaf.pullbackFreeIso P.complementOpens.ι (ULift.{0} (Fin 0)) ≪≫
            eqToIso ((FixedRank.free_obj P.complementOpens 0).symm.trans
              (FixedRank.castRank_obj (pbRk 1).symm (V.hodgeFiltration.step 1)).symm))
      · omega
    { deligneExt := Elog, deligneExt_residues := fun x ↦ x.2.elim
      extFiltration := trivialRankOneFiltration P.C, extTotalRank_eq := hrk0C
      stepZeroIso := step0C
      log_griffiths_transverse := fun U D hD p s _ ↦ by
        rcases p with ⟨_ | _, hp⟩
        · let e₀ := fixedRankObjIso step0C ≪≫
              eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
                (FixedRank.castRank_obj hrk0C.symm _))
          refine ⟨e₀.inv.app U (Elog.logConn.onOpen U D hD s), ?_⟩
          change (filtrationInclToZero (trivialRankOneFiltration P.C) 0 ≫ e₀.hom).app U
            (e₀.inv.app U _) = _
          rw [filtrationInclToZero_zero, Category.id_comp]
          change (e₀.inv ≫ e₀.hom).app U _ = _; rw [e₀.inv_hom_id]; rfl
        · omega
      pullback_rk := pbRk, pullbackStepIso := pbStep
      pullback_incl_compat := fun i ↦ by
        rcases i with ⟨_ | _ | _, hi⟩
        · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, filtrationInclToZero_zero,
            filtrationInclToZero_zero, Category.id_comp, Category.id_comp]
          let h0C : ((trivialRankOneFiltration P.C).step 0).obj.obj = Elog.extBundle.obj.obj :=
            rfl
          have h1 : (fixedRankObjIso step0C ≪≫
              eqToIso (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
                (FixedRank.castRank_obj hrk0C.symm Elog.extBundle))).hom = eqToHom h0C := by
            rw [Iso.trans_hom, eqToIso.hom]
            have hs0 : step0C = ObjectProperty.isoMk
                (P := FiniteLocallyFreeSheaf.isConstantRank P.C 1)
                (eqToIso (FixedRank.castRank_obj hrk0C.symm Elog.extBundle).symm) := rfl
            rw [hs0]; erw [fixedRankObjIso_isoMk_eqToIso]; rw [eqToHom_trans]
          let h0V : (V.hodgeFiltration.step 0).obj.obj = V.flatBundle.bundle.obj.obj := rfl
          have h2 : V.stepZeroObjIso.hom = eqToHom h0V := by
            rw [VariationOfHodgeOnPuncturedCurve.stepZeroObjIso, Iso.trans_hom, eqToIso.hom]
            have hsV : V.stepZeroIso = ObjectProperty.isoMk
                (P := FiniteLocallyFreeSheaf.isConstantRank P.complementOpens 1)
                (eqToIso (FixedRank.castRank_obj V.totalRank_eq.symm
                  V.flatBundle.bundle).symm) := rfl
            rw [hsV]; erw [fixedRankObjIso_isoMk_eqToIso]; rw [eqToHom_trans]
          have h3 : (fixedRankObjIso (pbStep 0)).hom =
              eqToHom (congrArg (fun F : FixedRank _ _ ↦ F.obj.obj)
                (LocallySplitFiltration.pullback_step P.complementOpens.ι
                  (trivialRankOneFiltration P.C) 0)) ≫ (fixedRankObjIso ePull).hom ≫
                eqToHom (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
                  (FixedRank.castRank_obj (pbRk 0).symm (V.hodgeFiltration.step 0))).symm := by
            have hpb : pbStep 0 = ObjectProperty.isoMk
                (P := FiniteLocallyFreeSheaf.isConstantRank P.complementOpens
                  (((trivialRankOneFiltration P.C).pullback P.complementOpens.ι).rk 0))
                (eqToIso (congrArg (·.obj) (LocallySplitFiltration.pullback_step
                  P.complementOpens.ι (trivialRankOneFiltration P.C) 0)) ≪≫
                  (FiniteLocallyFreeSheaf.isConstantRank P.complementOpens 1).ι.mapIso ePull ≪≫
                  eqToIso (FixedRank.castRank_obj (pbRk 0).symm
                    (V.hodgeFiltration.step 0)).symm) := rfl
            rw [hpb, fixedRankObjIso_isoMk]; simp only [Iso.trans_hom, Functor.map_comp]; rfl
          have hR : (fixedRankObjIso (pbStep 0)).hom ≫
              eqToHom (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
                (FixedRank.castRank_obj (pbRk 0).symm (V.hodgeFiltration.step 0))) ≫
              eqToHom h0V =
              eqToHom (congrArg (fun F : FixedRank _ _ ↦ F.obj.obj)
                (LocallySplitFiltration.pullback_step P.complementOpens.ι
                  (trivialRankOneFiltration P.C) 0)) ≫ (fixedRankObjIso ePull).hom := by
            rw [h3]; erw [Category.assoc, Category.assoc]
            have htail : eqToHom (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
                  (FixedRank.castRank_obj (pbRk 0).symm (V.hodgeFiltration.step 0))).symm ≫
                eqToHom (congrArg (fun F : FiniteLocallyFreeSheaf _ ↦ F.obj)
                  (FixedRank.castRank_obj (pbRk 0).symm (V.hodgeFiltration.step 0))) ≫
                eqToHom h0V = 𝟙 (FixedRank.free P.complementOpens 1).obj.obj := by
              rw [eqToHom_trans_assoc, eqToHom_trans]; erw [eqToHom_refl]; rfl
            erw [htail, Category.comp_id]; rfl
          rw [h1, h2, eqToHom_map, hR]; erw [eqToHom_trans_assoc, eqToHom_trans_assoc]; rfl
        · have h0U : filtrationInclToZero V.hodgeFiltration (0 : Fin 1).succ = 0 := by
            simp only [filtrationInclToZero_succ, Fin.castSucc_zero, filtrationInclToZero_zero,
              Category.comp_id]; rfl
          have hpull : filtrationInclToZero
              ((trivialRankOneFiltration P.C).pullback P.complementOpens.ι)
              (0 : Fin 1).succ = 0 := by
            simp only [filtrationInclToZero_succ, Fin.castSucc_zero, filtrationInclToZero_zero,
              Category.comp_id, LocallySplitFiltration.pullback_incl]
            change eqToHom _ ≫ (Scheme.Modules.pullback P.complementOpens.ι).map 0 ≫ eqToHom _ = 0
            simp
          change (filtrationInclToZero _ (0 : Fin 1).succ ≫ _ = _ ≫ _ ≫
            filtrationInclToZero V.hodgeFiltration (0 : Fin 1).succ ≫ _)
          rw [hpull, h0U, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
        · omega }
  { upper := extFilt upperFundDomain_isModIntFundDomain
    lower := extFilt lowerFundDomain_isModIntFundDomain
    lowerToUpper := 𝟙 _, lowerToUpper_mono := inferInstance
    lowerToUpper_horizontal := fun _ _ _ _ ↦ rfl
    lowerToUpper_restrict := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    lowerToUpperStep := fun _ ↦ 𝟙 _, lowerToUpperStep_mono := fun _ ↦ inferInstance
    lowerToUpperStep_compat := fun _ ↦ rfl
    unipotent_isIso := fun _ ↦ ⟨inferInstance, fun _ ↦ inferInstance⟩ }

theorem trivialDeligneVHSExtensionsProjectiveLineEmpty_props :
    trivialVariationOfHodgeProjectiveLineEmpty.IsPolarized ∧
      trivialVariationOfHodgeProjectiveLineEmpty.IsHodgeFiltrationFlat ∧
      trivialVariationOfHodgeProjectiveLineEmpty.HasUnipotentMonodromy ∧
      trivialDeligneVHSExtensionsProjectiveLineEmpty.upperGriffithsHeight = 0 ∧
      trivialDeligneVHSExtensionsProjectiveLineEmpty.lowerGriffithsHeight = 0 := by
  refine ⟨?_, ?_, fun x ↦ x.2.elim, griffithsHeight_zero ℂ _, griffithsHeight_zero ℂ _⟩
  · dsimp only [VariationOfHodgeOnPuncturedCurve.IsPolarized,
      trivialVariationOfHodgeProjectiveLineEmpty, trivialFlatBundleProjectiveLineEmpty]
    refine ⟨fun _ ↦ (TauCeti.Hodge.tatePolarization 0).Qint, fun x ↦ x.2.elim, fun s ↦ ?_⟩
    have hpol := (TauCeti.Hodge.tatePolarization 0).isPolarization
    have hbil : (isBaseChange_complexFiberFreeOneLatticeMap s).bilinForm
          (TauCeti.Hodge.tatePolarization 0).Qint =
        (TauCeti.Hodge.tatePolarization 0).Q.compl₁₂
          (complexFiberFreeOneEquiv s).toLinearMap (complexFiberFreeOneEquiv s).toLinearMap := by
      refine ((isBaseChange_complexFiberFreeOneLatticeMap s).bilinForm_unique _ _ fun u v ↦ ?_).symm
      change (TauCeti.Hodge.tatePolarization 0).Q
          (complexFiberFreeOneEquiv s (complexFiberFreeOneLatticeMap s u))
          (complexFiberFreeOneEquiv s (complexFiberFreeOneLatticeMap s v)) =
        ((TauCeti.Hodge.tatePolarization 0).Qint u v : ℂ)
      simp only [complexFiberFreeOneLatticeMap, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact TauCeti.Hodge.Polarization.Q_ι (TauCeti.Hodge.tatePolarization 0) u v
    refine @TauCeti.Hodge.IsPolarization.mk ℤ _ _ _ _ _
      (isBaseChange_complexFiberFreeOneLatticeMap s) 0 (fiberTateZeroHodge s)
      (TauCeti.Hodge.tatePolarization 0).Qint hpol.symm_weight hpol.nondegenerate
      (fun p x hx y hy ↦ ?_) (fun p x hx hx0 ↦ ?_)
    · rw [hbil]
      simpa [LinearMap.compl₁₂_apply, TauCeti.Hodge.Polarization.Q_def] using hpol.orthogonal p _
        (by simpa [fiberTateZeroHodge, TauCeti.Hodge.HodgeStructureOn.comap_F] using hx) _
        (by simpa [fiberTateZeroHodge, TauCeti.Hodge.HodgeStructureOn.comap_F] using hy)
    · have hx0' : complexFiberFreeOneEquiv s x ≠ 0 := fun h ↦
        hx0 ((complexFiberFreeOneEquiv s).injective (h.trans (map_zero _).symm))
      have hconj := complexFiberFreeOneEquiv_conj s x
      simp only [TauCeti.Hodge.latticeConjugation_toEquiv_apply] at hconj; rw [hbil]
      simpa [TauCeti.Hodge.Polarization.Q_def, hconj] using
        hpol.positive p (complexFiberFreeOneEquiv s x)
          (by simpa [fiberTateZeroHodge, TauCeti.Hodge.HodgeStructureOn.comap_piece] using hx) hx0'
  · refine ⟨?_, fun x ↦ x.2.elim⟩
    let P := puncturedProjectiveLineEmpty; let V := trivialVariationOfHodgeProjectiveLineEmpty
    intro U D p s hs; rcases p with ⟨_ | _ | _, hp⟩
    · refine ⟨V.stepZeroObjIso.inv.app U (chartConnApply (V.flatBundle.conn.onOpen U) D s), ?_⟩
      change (filtrationInclToZero V.hodgeFiltration 0 ≫ V.stepZeroObjIso.hom).app U _ = _
      rw [filtrationInclToZero_zero, Category.id_comp]
      change (V.stepZeroObjIso.inv ≫ V.stepZeroObjIso.hom).app U _ = _; rw [Iso.inv_hom_id]; rfl
    · obtain ⟨t, rfl⟩ := hs
      have h0 : filtrationInclToZero V.hodgeFiltration (0 : Fin 1).succ = 0 := by
        simp only [filtrationInclToZero_succ, Fin.castSucc_zero, filtrationInclToZero_zero,
          Category.comp_id]; rfl
      change chartConnApply (V.flatBundle.conn.onOpen U) D
        ((filtrationInclToZero V.hodgeFiltration (0 : Fin 1).succ ≫
          V.stepZeroObjIso.hom).app U t) ∈ _; rw [h0, Limits.zero_comp]
      have hz : chartConnApply (V.flatBundle.conn.onOpen U) D 0 = 0 := by
        change chartConnApply (((SheafConnection.trivialUnit P.complementStructMor).ofIso
            (freeOneIsoUnit P.complementOpens).symm).onOpen U) D 0 = 0
        simp only [chartConnApply_ofIso, chartConnApply_trivialUnit_sheaf, Iso.symm_inv,
          Iso.symm_hom, map_zero]
        let instAlg := Scheme.Modules.chartAlgebra P.complementStructMor ⊤ U (le_preimage_top _ U)
        have hD0 : Scheme.Modules.chartDerivationApply D 0 = 0 :=
          @Derivation.map_zero _ _ _ _ _ _ instAlg _ (@Algebra.toModule _ _ _ _ instAlg) D
        rw [hD0, map_zero, map_zero]
      change chartConnApply (V.flatBundle.conn.onOpen U) D 0 ∈ _; rw [hz]
      exact ⟨0, by change (filtrationInclToZero V.hodgeFiltration (0 : Fin 1).succ ≫
        V.stepZeroObjIso.hom).app U 0 = 0; rw [map_zero]⟩
    · omega

end CarrierWitnesses
end PaperLib.AlgebraicGeometry.HodgeStructure
end
