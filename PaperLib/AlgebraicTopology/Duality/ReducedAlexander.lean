/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AlexanderDuality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.Reduced
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Reduced Alexander Duality and Flat Scalar Extension on Reduced Singular Homology

Extends `AlgebraicGeometry.alexanderDualityIso` to all `p < dim_ℝ E` (including codimension one
`p = dim_ℝ E - 1`) landing in `TauCeti.reducedSingularHomologyFunctor`, proves open-inclusion
naturality and contractible vanishing, proves commutation of reduced singular homology with
homology-preserving coefficient functors and flat scalar extensions (including `ℚ → ℝ`), and gives
connected-component separation corollaries with concrete witnesses on `ℝ \ {0}` and `ℝ`.

## Main declarations

* `AlgebraicTopology.reducedAlexanderDualityIsoOfAdd`,
  `AlgebraicTopology.reducedAlexanderDualityIso`,
  `AlgebraicTopology.reducedAlexanderDualityIso_hom_naturality`,
  `AlgebraicTopology.isZero_nbhdCohomology_closedCompactify_compl_of_contractible`.
* `AlgebraicTopology.reducedSingularHomologyIsoOfComp`, `AlgebraicTopology.extendScalarsSelfIso`,
  `AlgebraicTopology.reducedSingularHomologyExtendScalarsIso`,
  `AlgebraicTopology.reducedSingularHomologyRatToRealIso`.
* `AlgebraicTopology.isZero_reducedSingularHomology_real_of_rat`,
  `AlgebraicTopology.isIso_reducedSingularHomology_real_of_rat`,
  `AlgebraicTopology.nonempty_linearEquiv_real_of_iso_rat`,
  `AlgebraicTopology.natCard_connectedComponents_eq_two_of_iso_rat_zero`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology
open scoped TensorProduct

universe w v v' u u'

namespace AlgebraicTopology

/-! ### 1. Natural Reduced Alexander Duality for All `p < dim_ℝ E` -/

section ReducedAlexanderDuality

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma closedCompactify_compl_univ :
    closedCompactify E (Set.univ : Set E)ᶜ = {sphereInfty E} := by
  ext p; simp [mem_closedCompactify]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The subtype inclusion of an open set `U ⊆ E` is an open embedding in `TopCat`. -/
theorem isOpenEmbedding_subtypeVal_topCat {U : Set E} (hU : IsOpen U) :
    IsOpenEmbedding (TopCat.ofHom (ContinuousMap.subtypeVal U) : TopCat.of ↥U ⟶ TopCat.of E) :=
  hU.isOpenEmbedding_subtypeVal

private lemma openDualityMap_congr_hom {X : TopCat.{0}} {j₁ j₂ : X ⟶ TopCat.of E}
    (h : j₁ = j₂) (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂)
    (p q : ℕ) (hpq : p + q = Module.finrank ℝ E) :
    openDualityMap hj₁ p q hpq = openDualityMap hj₂ p q hpq := by subst h; rfl

private def openDualityNbhdIso {U : Set E} (hU : IsOpen U) {p q : ℕ}
    (hpq : (p + 1) + q = Module.finrank ℝ E) :
    nbhdCohomology (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ) (p + 1) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).obj (TopCat.of ↥U) :=
  (compactSupportNbhdIso hU (p + 1)).symm ≪≫
    @asIso _ _ _ _ (openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) q hpq)
      (isIso_openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) q hpq)

private lemma openDualityNbhdIso_hom {U : Set E} (hU : IsOpen U) {p q : ℕ}
    (hpq : (p + 1) + q = Module.finrank ℝ E) :
    (openDualityNbhdIso hU hpq).hom =
      (compactSupportNbhdIso hU (p + 1)).inv ≫
        openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) q hpq := rfl

@[reassoc]
private lemma openDualityNbhdIso_hom_naturality {U' U : Set E} (hU' : IsOpen U') (hU : IsOpen U)
    (hU'U : U' ⊆ U) {p q : ℕ} (hpq : (p + 1) + q = Module.finrank ℝ E) :
    (openDualityNbhdIso hU' hpq).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map
          (TopCat.ofHom (ContinuousMap.inclusion hU'U)) =
      nbhdCohomologyRes Set.Subset.rfl
          (closedCompactify_mono E (Set.compl_subset_compl.2 hU'U)) (p + 1) ≫
        (openDualityNbhdIso hU hpq).hom := by
  have hcs : (compactSupportNbhdIso hU' (p + 1)).inv ≫ TopCat.compactSupportCohomologyExtend
        (f := TopCat.ofHom (ContinuousMap.inclusion hU'U))
        (isOpenEmbedding_openInclusion hU' hU hU'U) (p + 1) =
      nbhdCohomologyRes Set.Subset.rfl (closedCompactify_mono E (Set.compl_subset_compl.2 hU'U))
        (p + 1) ≫ (compactSupportNbhdIso hU (p + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact compactSupportNbhdIso_hom_naturality hU' hU hU'U (p + 1)
  have hcomp : (TopCat.ofHom (ContinuousMap.inclusion hU'U) : TopCat.of ↥U' ⟶ TopCat.of ↥U) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal U) = TopCat.ofHom (ContinuousMap.subtypeVal U') := by
    ext x; rfl
  have hfj :=
    (isOpenEmbedding_subtypeVal_topCat hU).comp (isOpenEmbedding_openInclusion hU' hU hU'U)
  have hnat := compactSupportCohomologyExtend_comp_openDualityMap
    (isOpenEmbedding_openInclusion hU' hU hU'U) (isOpenEmbedding_subtypeVal_topCat hU) hfj
    (p + 1) q hpq
  have hcongr := openDualityMap_congr_hom hcomp hfj (isOpenEmbedding_subtypeVal_topCat hU')
    (p + 1) q hpq
  rw [hcongr] at hnat
  simp only [openDualityNbhdIso_hom, Category.assoc]
  rw [← hnat, ← Category.assoc, hcs, Category.assoc]

private def nbhdUnivComplIso (m : ℕ) :
    nbhdCohomology (TopCat.of (SphereComp E)) Set.univ
        (closedCompactify E (Set.univ : Set E)ᶜ) m ≅
      nbhdCohomology (TopCat.of (SphereComp E)) Set.univ {sphereInfty E} m where
  hom := nbhdCohomologyRes Set.Subset.rfl (closedCompactify_compl_univ (E := E)).ge m
  inv := nbhdCohomologyRes Set.Subset.rfl (closedCompactify_compl_univ (E := E)).le m
  hom_inv_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]
  inv_hom_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]

omit [FiniteDimensional ℝ E] in
private lemma nbhdCohomologyRes_univ_compl_eq (U : Set E) (m : ℕ) :
    nbhdCohomologyRes (X := TopCat.of (SphereComp E)) (A := Set.univ) (A' := Set.univ)
        Set.Subset.rfl (closedCompactify_mono E (Set.compl_subset_compl.2 (Set.subset_univ U))) m =
      nbhdCohomologyRes Set.Subset.rfl
          (Set.singleton_subset_iff.2 (sphereInfty_mem_closedCompactify E Uᶜ)) m ≫
        (nbhdUnivComplIso (E := E) m).inv := by
  change _ = nbhdCohomologyRes _ _ _ ≫ nbhdCohomologyRes _ _ _; rw [nbhdCohomologyRes_comp]

/-- In codimension one (`p + 1 = dim E`), the neighborhood triple connecting map followed by open
Poincaré duality lands in the kernel of the zeroth singular homology augmentation. -/
theorem nbhdTripleδ_comp_openDuality_comp_ε {U : Set E} (hU : IsOpen U) {p : ℕ}
    (hp : (p + 1) + 0 = Module.finrank ℝ E) :
    (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
        (C := {sphereInfty E}) p (p + 1) rfl ≫ (compactSupportNbhdIso hU (p + 1)).inv ≫
      openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) 0 hp) ≫
      (TopCat.of ↥U).singularHomology₀ε ratMod = 0 := by
  let i : TopCat.of ↥U ⟶ TopCat.of (Set.univ : Set E) :=
    TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ U))
  rw [← openDualityNbhdIso_hom hU hp, ← TauCeti.singularHomologyMap_singularHomology₀ε ratMod i,
    Category.assoc, ← Category.assoc ((openDualityNbhdIso hU hp).hom),
    openDualityNbhdIso_hom_naturality hU isOpen_univ (Set.subset_univ U) hp, ← Category.assoc,
    ← Category.assoc, nbhdCohomologyRes_univ_compl_eq, ← Category.assoc,
    nbhdTripleδ_comp (Set.singleton_subset_iff.2 (sphereInfty_mem_closedCompactify E Uᶜ))
      p (p + 1) rfl, zero_comp, zero_comp, zero_comp]

/-- Codimension-one (`p + 1 = dim E`) reduced Alexander duality lift is an isomorphism. -/
theorem isIso_reducedAlexanderDualityZero {U : Set E} (hU : IsOpen U) {p : ℕ}
    (hp0 : (p + 1) + 0 = Module.finrank ℝ E) :
    IsIso (kernel.lift ((TopCat.of ↥U).singularHomology₀ε ratMod)
        (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
            (C := {sphereInfty E}) p (p + 1) rfl ≫ (compactSupportNbhdIso hU (p + 1)).inv ≫
          openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) 0 hp0)
        (nbhdTripleδ_comp_openDuality_comp_ε hU hp0) ≫
      eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj ratMod (TopCat.of ↥U)).symm) := by
  generalize hφ_eq : kernel.lift ((TopCat.of ↥U).singularHomology₀ε ratMod) _ _ ≫ eqToHom _ = φ
  have hφ_ι : φ ≫ (TauCeti.reducedSingularHomologyι ratMod 0).app (TopCat.of ↥U) =
      nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
        (C := {sphereInfty E}) p (p + 1) rfl ≫ (openDualityNbhdIso hU hp0).hom := by
    simp [← hφ_eq, openDualityNbhdIso_hom]
  have hmem : {sphereInfty E} ⊆ closedCompactify E Uᶜ :=
    Set.singleton_subset_iff.2 (sphereInfty_mem_closedCompactify E Uᶜ)
  have hδ_mono : Mono (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ)
      (B := closedCompactify E Uᶜ) (C := {sphereInfty E}) p (p + 1) rfl) :=
    (nbhdTriple_exact_inner (Set.subset_univ _) hmem p (p + 1) rfl).mono_g
      ((isZero_nbhdCohomology_sphere_infty (E := E) (by omega)).eq_of_src _ _)
  have : Mono (φ ≫ (TauCeti.reducedSingularHomologyι ratMod 0).app (TopCat.of ↥U)) := by
    rw [hφ_ι]; exact mono_comp _ _
  have : Mono φ := mono_of_mono φ ((TauCeti.reducedSingularHomologyι ratMod 0).app (TopCat.of ↥U))
  suffices Epi φ from isIso_of_mono_of_epi φ
  rw [ModuleCat.epi_iff_surjective]; intro y
  have : PathConnectedSpace (TopCat.of (Set.univ : Set E)) :=
    (Homeomorph.Set.univ E).symm.surjective.pathConnectedSpace
      (Homeomorph.Set.univ E).symm.continuous
  have : IsIso ((TopCat.of (Set.univ : Set E)).singularHomology₀ε ratMod) := inferInstance
  let z := (TauCeti.reducedSingularHomologyι ratMod 0).app (TopCat.of ↥U) y
  let w := (openDualityNbhdIso hU hp0).inv z
  let isoTot := (nbhdUnivComplIso (E := E) (p + 1)).symm ≪≫
    openDualityNbhdIso (E := E) isOpen_univ hp0 ≪≫
    asIso ((TopCat.of (Set.univ : Set E)).singularHomology₀ε ratMod)
  have hsq : nbhdCohomologyRes (X := TopCat.of (SphereComp E)) (A := Set.univ) (A' := Set.univ)
        Set.Subset.rfl hmem (p + 1) ≫ isoTot.hom =
      (openDualityNbhdIso hU hp0).hom ≫ (TopCat.of ↥U).singularHomology₀ε ratMod := by
    let i : TopCat.of ↥U ⟶ TopCat.of (Set.univ : Set E) :=
      TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ U))
    rw [← TauCeti.singularHomologyMap_singularHomology₀ε ratMod i, ← Category.assoc,
      openDualityNbhdIso_hom_naturality hU isOpen_univ (Set.subset_univ U) hp0]
    simp only [isoTot, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [← Category.assoc (nbhdCohomologyRes _ _ _), ← nbhdCohomologyRes_univ_compl_eq]
  have hres_w : nbhdCohomologyRes (X := TopCat.of (SphereComp E)) (A := Set.univ) (A' := Set.univ)
      Set.Subset.rfl hmem (p + 1) w = 0 := by
    apply (ModuleCat.mono_iff_injective isoTot.hom).1 inferInstance; rw [map_zero]
    have happ := ConcreteCategory.congr_hom hsq w
    simp only [ConcreteCategory.comp_apply, w, Iso.inv_hom_id_apply] at happ
    exact happ.trans (by simp [z])
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (nbhdTriple_exact_outer (Set.subset_univ _) hmem p (p + 1) rfl) w hres_w
  refine ⟨x, (ModuleCat.mono_iff_injective
    ((TauCeti.reducedSingularHomologyι ratMod 0).app (TopCat.of ↥U))).1 inferInstance ?_⟩
  change (φ ≫ (TauCeti.reducedSingularHomologyι ratMod 0).app (TopCat.of ↥U)) x = z
  rw [hφ_ι, ConcreteCategory.comp_apply, hx]; exact Iso.inv_hom_id_apply _ z

/-- **Reduced Alexander duality isomorphism** parameterized by `(p + 1) + q = dim_ℝ E`, handling
both codimension one (`q = 0`) and higher codimension (`q = q' + 1`). -/
def reducedAlexanderDualityIsoOfAdd {U : Set E} (hU : IsOpen U) {p q : ℕ}
    (hpq : (p + 1) + q = Module.finrank ℝ E) :
    nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Uᶜ) {sphereInfty E} p ≅
      (TauCeti.reducedSingularHomologyFunctor ratMod q).obj (TopCat.of ↥U) :=
  match q, hpq with
  | 0, hp0 =>
    @asIso _ _ _ _
      (kernel.lift ((TopCat.of ↥U).singularHomology₀ε ratMod)
          (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
              (C := {sphereInfty E}) p (p + 1) rfl ≫ (compactSupportNbhdIso hU (p + 1)).inv ≫
            openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) 0 hp0)
          (nbhdTripleδ_comp_openDuality_comp_ε hU hp0) ≫
        eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj ratMod (TopCat.of ↥U)).symm)
      (isIso_reducedAlexanderDualityZero hU hp0)
  | q' + 1, hpq' =>
    have := isIso_nbhdTripleδ_of_isZero (X := TopCat.of (SphereComp E)) (A := Set.univ)
      (B := closedCompactify E Uᶜ) (C := {sphereInfty E}) (Set.subset_univ _)
      (Set.singleton_subset_iff.2 (sphereInfty_mem_closedCompactify E Uᶜ)) p (p + 1)
      (isZero_nbhdCohomology_sphere_infty (E := E) (by omega))
      (isZero_nbhdCohomology_sphere_infty (E := E) (by omega)) rfl
    asIso (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
        (C := {sphereInfty E}) p (p + 1) rfl) ≪≫ (compactSupportNbhdIso hU (p + 1)).symm ≪≫
      @asIso _ _ _ _ (openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) (q' + 1) hpq')
        (isIso_openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) (q' + 1) hpq') ≪≫
      ((TauCeti.reducedSingularHomologySuccIso ratMod q').app (TopCat.of ↥U)).symm

lemma reducedAlexanderDualityIsoOfAdd_zero_def {U : Set E} (hU : IsOpen U) {p : ℕ}
    (hp0 : (p + 1) + 0 = Module.finrank ℝ E) :
    (reducedAlexanderDualityIsoOfAdd hU hp0).hom =
      kernel.lift ((TopCat.of ↥U).singularHomology₀ε ratMod)
        (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
            (C := {sphereInfty E}) p (p + 1) rfl ≫ (compactSupportNbhdIso hU (p + 1)).inv ≫
          openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) 0 hp0)
        (nbhdTripleδ_comp_openDuality_comp_ε hU hp0) ≫
        eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj ratMod (TopCat.of ↥U)).symm := rfl

lemma reducedAlexanderDualityIsoOfAdd_succ_def {U : Set E} (hU : IsOpen U) {p q' : ℕ}
    (hpq' : (p + 1) + (q' + 1) = Module.finrank ℝ E) :
    (reducedAlexanderDualityIsoOfAdd hU hpq').hom =
      nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
          (C := {sphereInfty E}) p (p + 1) rfl ≫ (compactSupportNbhdIso hU (p + 1)).inv ≫
        openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) (q' + 1) hpq' ≫
        ((TauCeti.reducedSingularHomologySuccIso ratMod q').app (TopCat.of ↥U)).inv := by
  simp [reducedAlexanderDualityIsoOfAdd]

@[reassoc (attr := simp, grind =)]
lemma reducedAlexanderDualityIsoOfAdd_hom_comp_ι {U : Set E} (hU : IsOpen U) {p q : ℕ}
    (hpq : (p + 1) + q = Module.finrank ℝ E) :
    (reducedAlexanderDualityIsoOfAdd hU hpq).hom ≫
        (TauCeti.reducedSingularHomologyι ratMod q).app (TopCat.of ↥U) =
      nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
          (C := {sphereInfty E}) p (p + 1) rfl ≫ (compactSupportNbhdIso hU (p + 1)).inv ≫
        openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1) q hpq := by
  cases q with
  | zero => simp [reducedAlexanderDualityIsoOfAdd_zero_def]
  | succ q' =>
    rw [reducedAlexanderDualityIsoOfAdd_succ_def, Category.assoc, Category.assoc, Category.assoc,
      ← TauCeti.reducedSingularHomologySuccIso_hom]
    have hinv : ((TauCeti.reducedSingularHomologySuccIso ratMod q').app (TopCat.of ↥U)).inv ≫
        (TauCeti.reducedSingularHomologySuccIso ratMod q').hom.app (TopCat.of ↥U) = 𝟙 _ :=
      Iso.inv_hom_id_app _ _
    rw [hinv, Category.comp_id]

/-- **Natural Reduced Alexander Duality** for all `p < dim_ℝ E` (including `p = dim_ℝ E - 1`):
`ℋ^p(SphereComp E; closedCompactify E Uᶜ, {∞}) ≅ H~_{dim E - p - 1}(U; ℚ)`. -/
def reducedAlexanderDualityIso {U : Set E} (hU : IsOpen U) {p : ℕ} (hp : p < Module.finrank ℝ E) :
    nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Uᶜ) {sphereInfty E} p ≅
      (TauCeti.reducedSingularHomologyFunctor ratMod (Module.finrank ℝ E - p - 1)).obj
        (TopCat.of ↥U) :=
  reducedAlexanderDualityIsoOfAdd hU (q := Module.finrank ℝ E - p - 1) (by omega)

lemma reducedAlexanderDualityIso_def {U : Set E} (hU : IsOpen U) {p : ℕ}
    (hp : p < Module.finrank ℝ E) :
    reducedAlexanderDualityIso hU hp =
      reducedAlexanderDualityIsoOfAdd hU (q := Module.finrank ℝ E - p - 1) (by omega) := rfl

@[reassoc (attr := simp, grind =)]
lemma reducedAlexanderDualityIso_hom_comp_ι {U : Set E} (hU : IsOpen U) {p : ℕ}
    (hp : p < Module.finrank ℝ E) :
    (reducedAlexanderDualityIso hU hp).hom ≫
        (TauCeti.reducedSingularHomologyι ratMod (Module.finrank ℝ E - p - 1)).app (TopCat.of ↥U) =
      nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ) (B := closedCompactify E Uᶜ)
          (C := {sphereInfty E}) p (p + 1) rfl ≫ (compactSupportNbhdIso hU (p + 1)).inv ≫
        openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1)
          (Module.finrank ℝ E - p - 1) (by omega) :=
  reducedAlexanderDualityIsoOfAdd_hom_comp_ι hU (by omega)

/-- **Naturality of `reducedAlexanderDualityIso`** under open inclusions `U' ⊆ U`. -/
@[reassoc]
theorem reducedAlexanderDualityIso_hom_naturality {U' U : Set E} (hU' : IsOpen U') (hU : IsOpen U)
    (hU'U : U' ⊆ U) {p : ℕ} (hp : p < Module.finrank ℝ E) :
    (reducedAlexanderDualityIso hU' hp).hom ≫
        (TauCeti.reducedSingularHomologyFunctor ratMod (Module.finrank ℝ E - p - 1)).map
          (TopCat.ofHom (ContinuousMap.inclusion hU'U)) =
      nbhdCohomologyRes (closedCompactify_mono E (Set.compl_subset_compl.2 hU'U)) Set.Subset.rfl p ≫
        (reducedAlexanderDualityIso hU hp).hom := by
  have hpq : (p + 1) + (Module.finrank ℝ E - p - 1) = Module.finrank ℝ E := by omega
  apply (cancel_mono ((TauCeti.reducedSingularHomologyι ratMod
    (Module.finrank ℝ E - p - 1)).app (TopCat.of ↥U))).1
  rw [Category.assoc, Category.assoc,
    (TauCeti.reducedSingularHomologyι ratMod (Module.finrank ℝ E - p - 1)).naturality,
    reducedAlexanderDualityIso_hom_comp_ι_assoc hU' hp, reducedAlexanderDualityIso_hom_comp_ι hU hp,
    ← Category.assoc (compactSupportNbhdIso hU' (p + 1)).inv,
    ← openDualityNbhdIso_hom hU' hpq, ← openDualityNbhdIso_hom hU hpq,
    openDualityNbhdIso_hom_naturality hU' hU hU'U hpq, ← Category.assoc, ← Category.assoc]
  congr 1
  have hres : ∀ {A B A' B' : Set (TopCat.of (SphereComp E))} (hA : A ⊆ A') (hB : B ⊆ B') (m : ℕ),
      nbhdCohomologyRes hA hB m =
        nbhdCohomologyMap (𝟙 _) (fun _ hx ↦ hA hx) (fun _ hx ↦ hB hx) m := fun hA hB m ↦ by
    have h := nbhdCohomologyMap_comp_res (𝟙 _) (fun _ hx ↦ hx) (fun _ hx ↦ hx) hA hB m
    rwa [nbhdCohomologyMap_id, Category.id_comp] at h
  rw [hres, hres]
  exact nbhdTripleδ_naturality (X := TopCat.of (SphereComp E)) (Y := TopCat.of (SphereComp E))
    (A := Set.univ) (B := closedCompactify E Uᶜ) (C := {sphereInfty E})
    (A' := Set.univ) (B' := closedCompactify E U'ᶜ) (C' := {sphereInfty E}) (𝟙 _) (fun _ hx ↦ hx)
    (fun _ hx ↦ closedCompactify_mono E (Set.compl_subset_compl.2 hU'U) hx) (fun _ hx ↦ hx)
    p (p + 1) rfl

/-- Compatibility of `reducedAlexanderDualityIso` with `AlgebraicGeometry.alexanderDualityIso`
in the range `p + 2 ≤ dim_ℝ E`. -/
lemma reducedAlexanderDualityIso_hom_comp_ι_eq_alexanderDualityIso {U : Set E} (hU : IsOpen U)
    {p : ℕ} (hp : p + 2 ≤ Module.finrank ℝ E) :
    (reducedAlexanderDualityIso hU (by omega)).hom ≫
        (TauCeti.reducedSingularHomologyι ratMod (Module.finrank ℝ E - p - 1)).app (TopCat.of ↥U) =
      (alexanderDualityIso hU hp).hom ≫
        openDualityMap (isOpenEmbedding_subtypeVal_topCat hU) (p + 1)
          (Module.finrank ℝ E - p - 1) (by omega) := by
  rw [reducedAlexanderDualityIso_hom_comp_ι, ← Category.assoc]; congr 1
  exact (Iso.comp_inv_eq _).2 (alexanderDualityIso_hom_comp_compactSupportNbhdIso_hom hU hp).symm

/-- **Contractible open vanishing**: if `U ⊆ E` is open and contractible, then
`ℋ^p(SphereComp E; closedCompactify E Uᶜ, {∞}) = 0` for every `p < dim_ℝ E`. -/
theorem isZero_nbhdCohomology_closedCompactify_compl_of_contractible {U : Set E} (hU : IsOpen U)
    [ContractibleSpace ↥U] {p : ℕ} (hp : p < Module.finrank ℝ E) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Uᶜ)
      {sphereInfty E} p) :=
  (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace ratMod (TopCat.of ↥U)
    (Module.finrank ℝ E - p - 1)).of_iso (reducedAlexanderDualityIso hU hp)

end ReducedAlexanderDuality

/-! ### 2. Coefficient Functors on Reduced Singular Homology -/

section CoefficientFunctor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [CategoryWithHomology C] [CategoryWithHomology D] [HasKernels C] [HasKernels D]

/-- **Coefficient-functor comparison on reduced singular homology**: any natural isomorphism
`α : H_q(-; R) ⋙ F ≅ H_q(-; R')` along a zero- and homology-preserving functor `F : C ⥤ D` induces
a canonical natural isomorphism `H~_q(-; R) ⋙ F ≅ H~_q(-; R')`. -/
def reducedSingularHomologyIsoOfComp (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    {R : C} {R' : D} :
    ∀ {q : ℕ},
      ((singularHomologyFunctor C q).obj R ⋙ F ≅ (singularHomologyFunctor D q).obj R') →
        (TauCeti.reducedSingularHomologyFunctor.{w} R q ⋙ F ≅
          TauCeti.reducedSingularHomologyFunctor.{w} R' q)
  | 0, α =>
    let pt := TopCat.of PUnit.{w + 1}
    have : PathConnectedSpace pt := ⟨⟨PUnit.unit⟩, fun _ _ ↦ Joined.refl _⟩
    let ePt : F.obj R ≅ R' :=
      F.mapIso (asIso (pt.singularHomology₀ε R)).symm ≪≫ α.app pt ≪≫
        asIso (pt.singularHomology₀ε R')
    NatIso.ofComponents
      (fun X ↦
        have := Functor.PreservesHomology.preservesKernel F (X.singularHomology₀ε R)
        F.mapIso (eqToIso (TauCeti.reducedSingularHomologyFunctor_zero_obj R X)) ≪≫
          PreservesKernel.iso F (X.singularHomology₀ε R) ≪≫
          kernel.mapIso (F.map (X.singularHomology₀ε R)) (X.singularHomology₀ε R') (α.app X) ePt
            (by
              let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
              rw [← TauCeti.singularHomologyMap_singularHomology₀ε R p,
                ← TauCeti.singularHomologyMap_singularHomology₀ε R' p]
              simp only [ePt, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, asIso_hom]
              rw [← F.map_comp_assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
                ← Category.assoc (F.map _), ← Category.assoc (α.app X).hom]
              exact congrArg (· ≫ pt.singularHomology₀ε R') (α.hom.naturality p)) ≪≫
          (eqToIso (TauCeti.reducedSingularHomologyFunctor_zero_obj R' X)).symm)
      (fun {X Y} f ↦ by
        have := Functor.PreservesHomology.preservesKernel F (X.singularHomology₀ε R)
        have := Functor.PreservesHomology.preservesKernel F (Y.singularHomology₀ε R)
        apply (cancel_mono ((TauCeti.reducedSingularHomologyι R' 0).app Y)).1
        have hιX := (TauCeti.reducedSingularHomologyι R 0).naturality f
        simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
          eqToIso.hom, eqToIso.inv, kernel.mapIso_hom, PreservesKernel.iso_hom, Category.assoc]
        rw [(TauCeti.reducedSingularHomologyι R' 0).naturality f,
          TauCeti.reducedSingularHomologyι_zero_app, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, kernel.lift_ι, kernelComparison_comp_ι_assoc,
          TauCeti.reducedSingularHomologyι_zero_app, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, kernel.lift_ι_assoc, Category.assoc,
          kernelComparison_comp_ι_assoc, ← F.map_comp_assoc (eqToHom _),
          ← F.map_comp_assoc (eqToHom _), ← TauCeti.reducedSingularHomologyι_zero_app,
          ← TauCeti.reducedSingularHomologyι_zero_app, ← F.map_comp_assoc, hιX, F.map_comp_assoc]
        exact congrArg (F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫ ·)
          (α.hom.naturality f))
  | q + 1, α =>
    Functor.isoWhiskerRight (TauCeti.reducedSingularHomologySuccIso R q) F ≪≫ α ≪≫
      (TauCeti.reducedSingularHomologySuccIso R' q).symm

lemma reducedSingularHomologyIsoOfComp_succ_def (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [F.PreservesHomology] {R : C} {R' : D} {q : ℕ}
    (α : (singularHomologyFunctor C (q + 1)).obj R ⋙ F ≅
      (singularHomologyFunctor D (q + 1)).obj R') :
    reducedSingularHomologyIsoOfComp.{w} F α =
      Functor.isoWhiskerRight (TauCeti.reducedSingularHomologySuccIso R q) F ≪≫ α ≪≫
        (TauCeti.reducedSingularHomologySuccIso R' q).symm := rfl

@[reassoc (attr := simp, grind =)]
lemma reducedSingularHomologyIsoOfComp_hom_app_comp_ι (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [F.PreservesHomology] {R : C} {R' : D} {q : ℕ}
    (α : (singularHomologyFunctor C q).obj R ⋙ F ≅ (singularHomologyFunctor D q).obj R')
    (X : TopCat.{w}) :
    (reducedSingularHomologyIsoOfComp.{w} F α).hom.app X ≫
        (TauCeti.reducedSingularHomologyι R' q).app X =
      F.map ((TauCeti.reducedSingularHomologyι R q).app X) ≫ α.hom.app X := by
  cases q with
  | zero =>
    have := Functor.PreservesHomology.preservesKernel F (X.singularHomology₀ε R)
    simp only [reducedSingularHomologyIsoOfComp, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.inv, kernel.mapIso_hom,
      PreservesKernel.iso_hom, TauCeti.reducedSingularHomologyι_zero_app, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, kernel.lift_ι,
      kernelComparison_comp_ι_assoc, ← F.map_comp_assoc]; rfl
  | succ q =>
    rw [reducedSingularHomologyIsoOfComp_succ_def]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
      Functor.whiskerRight_app, Category.assoc, ← TauCeti.reducedSingularHomologySuccIso_hom,
      Iso.inv_hom_id_app, Category.comp_id]

end CoefficientFunctor

/-! ### 3. Flat Scalar Extension `R →+* S` and `ℚ → ℝ` -/

section FlatScalarExtension

/-- `ModuleCat.extendScalars f` is an additive functor for any homomorphism of commutative rings. -/
instance extendScalars_additive {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{u, u, u} f).Additive where
  map_add {M N} g h := ModuleCat.ExtendScalars.hom_ext fun m ↦ by
    let _ : Algebra R S := f.toAlgebra
    change (1 : S) ⊗ₜ[R] (g m + h m) = (1 : S) ⊗ₜ[R] g m + (1 : S) ⊗ₜ[R] h m
    rw [TensorProduct.tmul_add]

/-- Canonical `S`-module isomorphism `S ⊗_R R ≅ S` for `f : R →+* S`. -/
def extendScalarsSelfIso {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{u, u, u} f).obj (ModuleCat.of R R) ≅ ModuleCat.of S S :=
  let _ : Algebra R S := f.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

lemma extendScalarsSelfIso_def {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    extendScalarsSelfIso f =
      let _ : Algebra R S := f.toAlgebra
      (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso := rfl

@[simp]
lemma extendScalarsSelfIso_hom_tmul {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (s : S) (r : R) :
    let _ : Algebra R S := f.toAlgebra
    (extendScalarsSelfIso f).hom (s ⊗ₜ[R] r) = f r * s := by
  let _ : Algebra R S := f.toAlgebra
  change TensorProduct.AlgebraTensorModule.rid R S S (s ⊗ₜ[R] r) = r • s
  rw [TensorProduct.AlgebraTensorModule.rid_tmul]

@[simp]
lemma extendScalarsSelfIso_inv_apply {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (s : S) :
    let _ : Algebra R S := f.toAlgebra
    (extendScalarsSelfIso f).inv s = s ⊗ₜ[R] (1 : R) := rfl

/-- **Flat base change for reduced singular homology**: for any flat homomorphism `f : R →+* S`,
extension of scalars commutes naturally with reduced singular homology. -/
def reducedSingularHomologyExtendScalarsIso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (q : ℕ) :
    TauCeti.reducedSingularHomologyFunctor.{u} (ModuleCat.of R R) q ⋙
        ModuleCat.extendScalars.{u, u, u} f ≅
      TauCeti.reducedSingularHomologyFunctor.{u} (ModuleCat.of S S) q :=
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := Functor.preservesHomologyOfExact (ModuleCat.extendScalars.{u, u, u} f)
  reducedSingularHomologyIsoOfComp.{u} (ModuleCat.extendScalars.{u, u, u} f)
    ((ModuleCat.extendScalars.{u, u, u} f).singularHomologyFunctorObjCompIso (ModuleCat.of R R) q
      ≪≫ (singularHomologyFunctor (ModuleCat.{u} S) q).mapIso (extendScalarsSelfIso f))

lemma reducedSingularHomologyExtendScalarsIso_def {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (q : ℕ) :
    reducedSingularHomologyExtendScalarsIso f hf q =
      have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
      have := Functor.preservesHomologyOfExact (ModuleCat.extendScalars.{u, u, u} f)
      reducedSingularHomologyIsoOfComp.{u} (ModuleCat.extendScalars.{u, u, u} f)
        ((ModuleCat.extendScalars.{u, u, u} f).singularHomologyFunctorObjCompIso
          (ModuleCat.of R R) q ≪≫
          (singularHomologyFunctor (ModuleCat.{u} S) q).mapIso (extendScalarsSelfIso f)) := rfl

/-- Extension of scalars along `algebraMap ℚ ℝ` preserves finite limits. -/
instance extendScalarsRatToReal_preservesFiniteLimits :
    PreservesFiniteLimits (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℚ ℝ)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (by rw [RingHom.Flat]; infer_instance)

/-- Extension of scalars along `algebraMap ℚ ℝ` preserves homology. -/
instance extendScalarsRatToReal_preservesHomology :
    (ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℚ ℝ)).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- **Rational-to-real scalar extension for reduced singular homology**:
`H~_q(-; ℚ) ⊗_ℚ ℝ ≅ H~_q(-; ℝ)`, naturally in the topological space. -/
def reducedSingularHomologyRatToRealIso (q : ℕ) :
    TauCeti.reducedSingularHomologyFunctor ratMod q ⋙
        ModuleCat.extendScalars (algebraMap ℚ ℝ) ≅
      TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) q :=
  reducedSingularHomologyExtendScalarsIso (algebraMap ℚ ℝ) (by rw [RingHom.Flat]; infer_instance) q

lemma reducedSingularHomologyRatToRealIso_def (q : ℕ) :
    reducedSingularHomologyRatToRealIso q =
      reducedSingularHomologyExtendScalarsIso (algebraMap ℚ ℝ)
        (by rw [RingHom.Flat]; infer_instance) q := rfl

@[reassoc (attr := simp, grind =)]
lemma reducedSingularHomologyRatToRealIso_hom_app_comp_ι (q : ℕ) (X : TopCat.{0}) :
    (reducedSingularHomologyRatToRealIso q).hom.app X ≫
        (TauCeti.reducedSingularHomologyι (ModuleCat.of ℝ ℝ) q).app X =
      (ModuleCat.extendScalars (algebraMap ℚ ℝ)).map
          ((TauCeti.reducedSingularHomologyι ratMod q).app X) ≫
        ((ModuleCat.extendScalars (algebraMap ℚ ℝ)).singularHomologyFunctorObjCompIso
          ratMod q).hom.app X ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℝ) q).map
          (extendScalarsSelfIso (algebraMap ℚ ℝ)).hom).app X := by
  simp [reducedSingularHomologyRatToRealIso_def, reducedSingularHomologyExtendScalarsIso_def]; rfl

/-- Vanishing of rational reduced singular homology implies vanishing of real reduced homology. -/
theorem isZero_reducedSingularHomology_real_of_rat {X : TopCat.{0}} {q : ℕ}
    (h : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod q).obj X)) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) q).obj X) :=
  ((ModuleCat.extendScalars (algebraMap ℚ ℝ)).map_isZero h).of_iso
    ((reducedSingularHomologyRatToRealIso q).app X).symm

/-- A continuous map inducing an isomorphism on rational reduced singular homology also induces an
isomorphism on real reduced singular homology. -/
theorem isIso_reducedSingularHomology_real_of_rat {X Y : TopCat.{0}} (f : X ⟶ Y) {q : ℕ}
    (h : IsIso ((TauCeti.reducedSingularHomologyFunctor ratMod q).map f)) :
    IsIso ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) q).map f) := by
  have h1 : (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) q).map f =
      ((reducedSingularHomologyRatToRealIso q).app X).inv ≫
        (ModuleCat.extendScalars (algebraMap ℚ ℝ)).map
          ((TauCeti.reducedSingularHomologyFunctor ratMod q).map f) ≫
        ((reducedSingularHomologyRatToRealIso q).app Y).hom := by
    rw [Iso.eq_inv_comp]; exact ((reducedSingularHomologyRatToRealIso q).hom.naturality f).symm
  rw [h1]; have := h; infer_instance

/-- If `H~_q(X; ℚ) ≅ ℚ`, then `H~_q(X; ℝ) ≃ₗ[ℝ] ℝ`. -/
theorem nonempty_linearEquiv_real_of_iso_rat {X : TopCat.{0}} {q : ℕ}
    (h : Nonempty ((TauCeti.reducedSingularHomologyFunctor ratMod q).obj X ≅ ratMod)) :
    Nonempty
      (((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) q).obj X : Type 0) ≃ₗ[ℝ] ℝ) := by
  obtain ⟨e⟩ := h
  exact ⟨(((reducedSingularHomologyRatToRealIso q).app X).symm ≪≫
    (ModuleCat.extendScalars (algebraMap ℚ ℝ)).mapIso e ≪≫
    extendScalarsSelfIso (algebraMap ℚ ℝ)).toLinearEquiv⟩

/-- For a locally path-connected space `X`, if `H~_0(X; ℚ) ≅ ℚ`, then `X` has exactly two
connected components and is not preconnected. -/
theorem natCard_connectedComponents_eq_two_of_iso_rat_zero {X : TopCat.{0}}
    [LocallyPathConnectedSpace X]
    (e : (TauCeti.reducedSingularHomologyFunctor ratMod 0).obj X ≅ ratMod) :
    Nat.card (ConnectedComponents X) = 2 ∧ ¬ _root_.IsPreconnected (Set.univ : Set X) := by
  classical
  obtain ⟨x⟩ : Nonempty X := by
    by_contra hX; rw [not_nonempty_iff] at hX
    exact not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero
      ((TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty ratMod X 0).of_iso e.symm))
  have hrank := (TauCeti.rank_reducedSingularHomologyFunctor_zero (K := ℚ) (X := X) x).symm.trans
    (e.toLinearEquiv.rank_eq.trans (Module.rank_self ℚ))
  obtain ⟨hsub, _⟩ := Cardinal.eq_one_iff_unique.1 hrank
  have : Unique {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x} :=
    @Unique.mk' _ ⟨Classical.arbitrary _⟩ hsub
  have hcc : Nat.card (ConnectedComponents X) = 2 := by
    rw [Nat.card_congr connectedComponentsEquivZerothHomotopy,
      ← Nat.card_congr (Equiv.optionSubtypeNe (ZerothHomotopy.mk x)), Finite.card_option,
      Nat.card_unique]
  refine ⟨hcc, fun hconn ↦ ?_⟩
  have : PreconnectedSpace X := preconnectedSpace_iff_univ.2 hconn
  have hle : Nat.card (ConnectedComponents X) ≤ 1 := by
    simpa using Nat.card_le_card_of_injective (f := fun _ : ConnectedComponents X ↦ ())
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  omega

end FlatScalarExtension

/-! ### 4. Concrete Witnesses on `ℝ \ {0}` and `ℝ` -/

section Witnesses

private abbrev PuncturedLine :=
  ↥({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))

private def posPt : PuncturedLine :=
  ⟨EuclideanSpace.single 0 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h⟩

private def negPt : PuncturedLine :=
  ⟨EuclideanSpace.single 0 (-1), fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h⟩

private lemma coord_ne_zero (z : PuncturedLine) : z.1 0 ≠ 0 :=
  fun hz ↦ z.2 (by ext i; fin_cases i; exact hz)

private lemma joined_of_same_sign {x y : PuncturedLine} (hxy : 0 < x.1 0 * y.1 0) : Joined x y :=
  ⟨{ toFun := fun t ↦ ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1, fun h0 ↦ by
      have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hv
      have hmul : (1 - (t : ℝ)) * (x.1 0 * y.1 0) + (t : ℝ) * y.1 0 ^ 2 = 0 := by
        linear_combination y.1 0 * hv
      have hy2 : 0 < y.1 0 ^ 2 := sq_pos_of_ne_zero (coord_ne_zero y)
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht] at hmul; linarith
      · nlinarith [sub_nonneg.2 t.2.2]⟩
     continuous_toFun := by fun_prop
     source' := Subtype.ext (by simp)
     target' := Subtype.ext (by simp) }⟩

private lemma not_joined_negPt_posPt : ¬ Joined negPt posPt := by
  rintro ⟨γ⟩
  let f : ℝ → ℝ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t)).1 0
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc))).continuousOn
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
  have hf0 : f 0 = -1 := by
    change (γ (Set.projIcc 0 1 zero_le_one 0)).1 0 = -1; rw [h0, γ.source]; simp [negPt]
  have hf1 : f 1 = 1 := by
    change (γ (Set.projIcc 0 1 zero_le_one 1)).1 0 = 1; rw [h1, γ.target]; simp [posPt]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hf_cont
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by rw [hf0, hf1]; norm_num)
  exact coord_ne_zero (γ (Set.projIcc 0 1 zero_le_one t)) ht

private def zerothHomotopyPuncturedLineEquiv : ZerothHomotopy PuncturedLine ≃ Bool where
  toFun := ZerothHomotopy.lift (fun x ↦ decide (0 < x.1 0)) fun x y γ ↦ by
    have hp1 : posPt.1 0 = 1 := by simp [posPt]
    have hn1 : negPt.1 0 = -1 := by simp [negPt]
    rcases lt_or_gt_of_ne (coord_ne_zero x) with hx | hx <;>
      rcases lt_or_gt_of_ne (coord_ne_zero y) with hy | hy
    · simp [not_lt.2 hx.le, not_lt.2 hy.le]
    · exact absurd ((joined_of_same_sign (by rw [hn1]; linarith)).symm.trans
        (Joined.trans ⟨γ⟩ (joined_of_same_sign (by rw [hp1]; linarith)))) not_joined_negPt_posPt
    · exact absurd ((joined_of_same_sign (by rw [hn1]; linarith)).symm.trans
        (Joined.trans ⟨γ.symm⟩ (joined_of_same_sign (by rw [hp1]; linarith))))
        not_joined_negPt_posPt
    · simp [hx, hy]
  invFun b := if b then ZerothHomotopy.mk posPt else ZerothHomotopy.mk negPt
  left_inv c := by
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    have hp1 : posPt.1 0 = 1 := by simp [posPt]
    have hn1 : negPt.1 0 = -1 := by simp [negPt]
    rcases lt_or_gt_of_ne (coord_ne_zero x) with hx | hx
    · change (if decide (0 < x.1 0) then _ else _) = _; rw [decide_eq_false (not_lt.2 hx.le)]
      exact (Set.ext_iff.1 (ZerothHomotopy.preimage_singleton_eq_pathComponent x) negPt).2
        (joined_of_same_sign (by rw [hn1]; linarith))
    · change (if decide (0 < x.1 0) then _ else _) = _; rw [decide_eq_true hx]
      exact (Set.ext_iff.1 (ZerothHomotopy.preimage_singleton_eq_pathComponent x) posPt).2
        (joined_of_same_sign (by rw [hp1]; linarith))
  right_inv b := by
    cases b
    · change decide (0 < negPt.1 0) = false; simp [negPt]
    · change decide (0 < posPt.1 0) = true; simp [posPt]

/-- Concrete witness: `H~_0(ℝ \ {0}; ℚ) ≅ ℚ` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem nonempty_reducedSingularHomology_puncturedLine_iso_rat :
    Nonempty ((TauCeti.reducedSingularHomologyFunctor ratMod 0).obj
      (TopCat.of ↥({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) ≅
        ratMod) := by
  have : Unique {b : Bool // b ≠ true} :=
    ⟨⟨⟨false, by decide⟩⟩,
      fun ⟨b, hb⟩ ↦ by cases b with | false => rfl | true => exact absurd rfl hb⟩
  exact ⟨TauCeti.reducedSingularHomology₀IsoOfEquiv ratMod posPt zerothHomotopyPuncturedLineEquiv
    (by change decide (0 < posPt.1 0) = true; simp [posPt]) ≪≫
    { hom := Sigma.desc (fun _ ↦ 𝟙 ratMod)
      inv := Sigma.ι (fun _ : {b : Bool // b ≠ true} ↦ ratMod) default
      hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by rw [Unique.eq_default i]; simp
      inv_hom_id := by simp }⟩

/-- Concrete `[Nontrivial]` codimension-one witness of `reducedAlexanderDualityIso`: for
`U = ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))` and `p = 0 < 1`,
`ℋ^0(SphereComp (EuclideanSpace ℝ (Fin 1)); closedCompactify _ Uᶜ, {∞}) ≅ ℚ`. -/
theorem nonempty_nbhdCohomology_puncturedLine_iso_rat :
    Nonempty (nbhdCohomology (TopCat.of (SphereComp (EuclideanSpace ℝ (Fin 1))))
      (closedCompactify (EuclideanSpace ℝ (Fin 1))
        ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))ᶜ)
      {sphereInfty (EuclideanSpace ℝ (Fin 1))} 0 ≅ ratMod) := by
  obtain ⟨e⟩ := nonempty_reducedSingularHomology_puncturedLine_iso_rat
  exact ⟨reducedAlexanderDualityIso isClosed_singleton.isOpen_compl (p := 0) (by simp) ≪≫
    eqToIso (by simp) ≪≫ e⟩

/-- Concrete witness: `ℝ \ {0}` has two connected components, is disconnected, and has
1-dimensional real reduced zeroth homology. -/
theorem puncturedLine_components_and_real_homology :
    Nat.card (ConnectedComponents
        ↥({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) = 2 ∧
      ¬ _root_.IsPreconnected (Set.univ :
        Set ↥({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      Nonempty (((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) 0).obj
        (TopCat.of ↥({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) :
          Type 0) ≃ₗ[ℝ] ℝ) := by
  have : LocallyPathConnectedSpace PuncturedLine :=
    isClosed_singleton.isOpen_compl.locallyPathConnectedSpace
  obtain ⟨e⟩ := nonempty_reducedSingularHomology_puncturedLine_iso_rat
  have ⟨h1, h2⟩ := natCard_connectedComponents_eq_two_of_iso_rat_zero e
  exact ⟨h1, h2, nonempty_linearEquiv_real_of_iso_rat ⟨e⟩⟩

/-- Concrete vanishing witness: for the contractible open subset
`Set.univ ⊆ EuclideanSpace ℝ (Fin 1)`,
`ℋ^0(SphereComp (EuclideanSpace ℝ (Fin 1)); closedCompactify _ (Set.univ)ᶜ, {∞}) = 0`. -/
theorem isZero_nbhdCohomology_closedCompactify_compl_univ_finOne :
    IsZero (nbhdCohomology (TopCat.of (SphereComp (EuclideanSpace ℝ (Fin 1))))
      (closedCompactify (EuclideanSpace ℝ (Fin 1)) (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))ᶜ)
      {sphereInfty (EuclideanSpace ℝ (Fin 1))} 0) :=
  have : ContractibleSpace ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 1))).contractibleSpace
  isZero_nbhdCohomology_closedCompactify_compl_of_contractible isOpen_univ (p := 0) (by simp)

end Witnesses

end AlgebraicTopology
