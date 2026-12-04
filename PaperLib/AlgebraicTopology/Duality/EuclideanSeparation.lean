/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Duality.SubmanifoldCohomology
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Euclidean Separation and Local-Cell Inclusion Isomorphism for Embedded Submanifolds

This module applies the neighborhood-to-compact-support cohomology isomorphism of
`PaperLib.AlgebraicTopology.Duality.SubmanifoldCohomology` together with reduced Alexander
duality (`PaperLib.AlgebraicTopology.Duality.ReducedAlexander`) and invariance of domain
(`TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`) to establish:

* **Dimension bound**: if a nonempty open subset `Ω ⊆ ℝᵏ` embeds into a finite-dimensional real
  normed space `E`, then `k ≤ dim_ℝ E`.
* **Euclidean separation for closed embedded open-Euclidean submanifolds**: for a closed connected
  subset `F ⊆ B` of a space `B ≃ₜ ℝⁿ` homeomorphic to an open subset `Ω ⊆ ℝᵏ` (`k < n`),
  `H~_{n-k-1}(B \ F; ℚ) ≅ ℚ`, `H~_{n-k-1}(B \ F; ℝ) ≃ₗ[ℝ] ℝ`, and `H~_q(B \ F) = 0` for all
  `q < n - k - 1`. In codimension one (`k = n - 1`, `1 ≤ n`), `B \ F` has exactly two connected
  components and is disconnected.
* **Local-cell inclusion isomorphism**: if `B₀ ⊆ B` is an open contractible subset meeting `F` in
  a connected set, then the inclusion `B₀ \ F ↪ B \ F` induces an isomorphism on reduced singular
  homology in degree `n - k - 1` (over both `ℚ` and `ℝ`).

## Main declarations

* `AlgebraicTopology.le_finrank_of_homeomorph_open`
* `AlgebraicTopology.reducedSingularHomologyComplSubmanifoldIsoRat`
* `AlgebraicTopology.isZero_reducedSingularHomology_compl_submanifold_lt`
* `AlgebraicTopology.euclideanSeparation_submanifold`
* `AlgebraicTopology.euclideanSeparation_codimOne`
* `AlgebraicTopology.isIso_reducedSingularHomology_map_of_openCell_subset`
* `AlgebraicTopology.isIso_reducedSingularHomology_real_map_of_openCell_subset`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

namespace AlgebraicTopology

/-! ### 1. Dimension Bound and Complement Reduced Homology -/

section EuclideanSeparation

/-- The closed compactification of the empty set is the singleton `{sphereInfty E}`. -/
@[simp, grind =]
public lemma closedCompactify_empty {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    closedCompactify E (∅ : Set E) = {sphereInfty E} := by
  ext p; simp [mem_closedCompactify]

/-- An open subset of `ℝᵏ` homeomorphic to a connected subset `F` is path-connected. -/
public lemma pathConnectedSpace_of_open_homeomorph {X : Type 0} [TopologicalSpace X] {k : ℕ}
    {F : Set X} {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hFconn : _root_.IsConnected F) : PathConnectedSpace (TopCat.of ↥Ω) := by
  have : ConnectedSpace ↥F := isConnected_iff_connectedSpace.1 hFconn
  have : ConnectedSpace ↥Ω := e.symm.surjective.connectedSpace e.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.1
    (hΩ.isConnected_iff_isPathConnected.1 (isConnected_iff_connectedSpace.2 inferInstance))

/-- **Dimension bound via invariance of domain**: if a nonempty open subset `Ω ⊆ ℝᵏ` is homeomorphic
to a subset `F ⊆ E` of a finite-dimensional real normed space `E`, then `k ≤ dim_ℝ E`. -/
public theorem le_finrank_of_homeomorph_open {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {F : Set E} {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (e : ↥Ω ≃ₜ ↥F) :
    k ≤ Module.finrank ℝ E := by
  have : Nonempty ↥Ω := hΩne.to_subtype
  have hle := hΩ.isOpenEmbedding_subtypeVal.finrank_le_of_isEmbedding
    (IsEmbedding.subtypeVal.comp e.isEmbedding)
  simpa [finrank_euclideanSpace_fin] using hle

/-- **Rational reduced homology of the complement of a closed embedded open-Euclidean submanifold**:
if `F ⊆ E` is closed and connected, `e : ↥Ω ≃ₜ ↥F` for an open `Ω ⊆ ℝᵏ`, and `k < dim_ℝ E`, then
`H~_{dim_ℝ E - k - 1}(E \ F; ℚ) ≅ ℚ`. -/
@[expose] public def reducedSingularHomologyComplSubmanifoldIsoRat {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hFconn : _root_.IsConnected F)
    (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F) (hkn : k < Module.finrank ℝ E) :
    (TauCeti.reducedSingularHomologyFunctor ratMod (Module.finrank ℝ E - k - 1)).obj
        (TopCat.of ↥(Fᶜ : Set E)) ≅ ratMod :=
  have _ : PathConnectedSpace (TopCat.of ↥Ω) := pathConnectedSpace_of_open_homeomorph hΩ e hFconn
  have hclF : closedCompactify E (Fᶜ : Set E)ᶜ = closedCompactify E F := by rw [compl_compl]
  have hclInf : closedCompactify E (F \ submanifoldImage e Ω) = {sphereInfty E} := by
    rw [submanifoldImage_self, sdiff_self, Set.bot_eq_empty, closedCompactify_empty]
  have hIsoN := isIso_nbhdToCompactSupportMap hF hΩ e hkn hΩ Set.Subset.rfl k
  have hIsoD := isIso_openDualityMap (isOpenEmbedding_subtypeVal_topCat hΩ) k 0 (by simp)
  (reducedAlexanderDualityIso hF.isOpen_compl hkn).symm ≪≫
    eqToIso (congrArg₂ (nbhdCohomology _ · · k) hclF hclInf.symm) ≪≫
    @asIso _ _ _ _ _ hIsoN ≪≫
    @asIso _ _ _ _ _ hIsoD ≪≫
    asIso ((TopCat.of ↥Ω).singularHomology₀ε ratMod)

/-- **Lower-degree vanishing of complement reduced homology**: under the same hypotheses,
`H~_q(E \ F; ℚ) = 0` for all `q < dim_ℝ E - k - 1`. -/
public theorem isZero_reducedSingularHomology_compl_submanifold_lt {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {F : Set E}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hF : IsClosed F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hkn : k < Module.finrank ℝ E) {q : ℕ} (hq : q < Module.finrank ℝ E - k - 1) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod q).obj (TopCat.of ↥(Fᶜ : Set E))) := by
  let p := Module.finrank ℝ E - q - 1
  have hp : p < Module.finrank ℝ E := by omega
  have hpq : Module.finrank ℝ E - p - 1 = q := by omega
  have hclF : closedCompactify E (Fᶜ : Set E)ᶜ = closedCompactify E F := by rw [compl_compl]
  have hclInf : closedCompactify E (F \ submanifoldImage e Ω) = {sphereInfty E} := by
    rw [submanifoldImage_self, sdiff_self, Set.bot_eq_empty, closedCompactify_empty]
  have hIsoN := isIso_nbhdToCompactSupportMap hF hΩ e hkn hΩ Set.Subset.rfl p
  have hZ : IsZero ((TopCat.of ↥Ω).compactSupportCohomology ratMod ℚ ratMod p) :=
    isZero_compactSupportCohomology_of_gt hΩ (by omega)
  exact ((hZ.of_iso (@asIso _ _ _ _ _ hIsoN)).of_iso
    (eqToIso (congrArg₂ (nbhdCohomology _ · · p) hclF hclInf.symm))).of_iso
    (eqToIso (congrArg (fun d ↦ (TauCeti.reducedSingularHomologyFunctor ratMod d).obj
      (TopCat.of ↥(Fᶜ : Set E))) hpq.symm) ≪≫ (reducedAlexanderDualityIso hF.isOpen_compl hp).symm)

private def homeomorphComplTransport {B E : Type 0} [TopologicalSpace B] [TopologicalSpace E]
    (eB : B ≃ₜ E) (F : Set B) : ↥(Fᶜ : Set B) ≃ₜ ↥((eB '' F)ᶜ : Set E) :=
  (eB.image (Fᶜ : Set B)).trans (Homeomorph.setCongr (Set.image_compl_eq eB.bijective))

/-- **Euclidean separation theorem for closed embedded open-Euclidean submanifolds**: for a space
`B` homeomorphic to `ℝⁿ` (`eB : B ≃ₜ EuclideanSpace ℝ (Fin n)`) and a closed connected subset
`F ⊆ B` homeomorphic to an open subset `Ω ⊆ ℝᵏ` with `k < n`, the real reduced singular homology
satisfies `H~_{n-k-1}(B \ F; ℝ) ≃ₗ[ℝ] ℝ` and `H~_q(B \ F; ℝ) = 0` for all `q < n - k - 1`. -/
public theorem euclideanSeparation_submanifold {B : Type 0} [TopologicalSpace B] {n k : ℕ}
    (eB : B ≃ₜ EuclideanSpace ℝ (Fin n)) {F : Set B} {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (hF : IsClosed F) (hFconn : _root_.IsConnected F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hkn : k < n) :
    Nonempty (((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) (n - k - 1)).obj
        (TopCat.of ↥(Fᶜ : Set B)) : Type 0) ≃ₗ[ℝ] ℝ) ∧
      ∀ q < n - k - 1,
        IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) q).obj
          (TopCat.of ↥(Fᶜ : Set B))) := by
  let F' : Set (EuclideanSpace ℝ (Fin n)) := eB '' F
  have hF' : IsClosed F' := eB.isClosedMap _ hF
  have hF'conn : _root_.IsConnected F' := hFconn.image eB eB.continuous.continuousOn
  let e' : ↥Ω ≃ₜ ↥F' := e.trans (eB.image F)
  have hkn' : k < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hkn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - k - 1 = n - k - 1 := by simp
  have hIsoRat : (TauCeti.reducedSingularHomologyFunctor ratMod (n - k - 1)).obj
      (TopCat.of ↥(Fᶜ : Set B)) ≅ ratMod :=
    (TauCeti.reducedSingularHomologyFunctor ratMod (n - k - 1)).mapIso
      (TopCat.isoOfHomeo (homeomorphComplTransport eB F)) ≪≫
    eqToIso (by rw [hdim]) ≪≫
    reducedSingularHomologyComplSubmanifoldIsoRat hF' hF'conn hΩ e' hkn'
  refine ⟨nonempty_linearEquiv_real_of_iso_rat ⟨hIsoRat⟩, fun q hq ↦ ?_⟩
  have hZrat : IsZero ((TauCeti.reducedSingularHomologyFunctor ratMod q).obj
      (TopCat.of ↥(Fᶜ : Set B))) :=
    (isZero_reducedSingularHomology_compl_submanifold_lt hF' hΩ e' hkn'
      (by simpa using hq)).of_iso
      ((TauCeti.reducedSingularHomologyFunctor ratMod q).mapIso
        (TopCat.isoOfHomeo (homeomorphComplTransport eB F)))
  exact isZero_reducedSingularHomology_real_of_rat hZrat

/-- **Codimension-one Euclidean separation**: if `F ⊆ B` (`B ≃ₜ ℝⁿ`, `1 ≤ n`) is closed, connected,
and homeomorphic to an open subset `Ω ⊆ ℝⁿ⁻¹`, then `B \ F` has exactly two connected components
and is not connected. -/
public theorem euclideanSeparation_codimOne {B : Type 0} [TopologicalSpace B] {n : ℕ} (hn : 1 ≤ n)
    (eB : B ≃ₜ EuclideanSpace ℝ (Fin n)) {F : Set B} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hF : IsClosed F) (hFconn : _root_.IsConnected F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F) :
    Nat.card (ConnectedComponents ↥(Fᶜ : Set B)) = 2 ∧ ¬ _root_.IsConnected (Fᶜ : Set B) := by
  let F' : Set (EuclideanSpace ℝ (Fin n)) := eB '' F
  have hF' : IsClosed F' := eB.isClosedMap _ hF
  have hF'conn : _root_.IsConnected F' := hFconn.image eB eB.continuous.continuousOn
  let e' : ↥Ω ≃ₜ ↥F' := e.trans (eB.image F)
  have hkn' : n - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp; omega
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1) - 1 = 0 := by simp; omega
  have _ : LocallyPathConnectedSpace ↥(F'ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    hF'.isOpen_compl.locallyPathConnectedSpace
  have hIso0 : (TauCeti.reducedSingularHomologyFunctor ratMod 0).obj
      (TopCat.of ↥(F'ᶜ : Set (EuclideanSpace ℝ (Fin n)))) ≅ ratMod :=
    eqToIso (by rw [hdim]) ≪≫
      reducedSingularHomologyComplSubmanifoldIsoRat hF' hF'conn hΩ e' hkn'
  obtain ⟨hcard', hnotpre'⟩ := natCard_connectedComponents_eq_two_of_iso_rat_zero hIso0
  let eC := homeomorphComplTransport eB F
  let eCC : ConnectedComponents ↥(Fᶜ : Set B) ≃
      ConnectedComponents ↥(F'ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    { toFun := (ConnectedComponents.continuous_coe.comp eC.continuous).connectedComponentsLift
      invFun := (ConnectedComponents.continuous_coe.comp eC.symm.continuous).connectedComponentsLift
      left_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (eC.symm (eC x)) = ConnectedComponents.mk x
        rw [eC.symm_apply_apply]
      right_inv := fun c ↦ by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (eC (eC.symm y)) = ConnectedComponents.mk y
        rw [eC.apply_symm_apply] }
  refine ⟨(Nat.card_congr eCC).trans hcard', fun hconn ↦ hnotpre' ?_⟩
  have hpre : _root_.IsPreconnected (Set.univ : Set ↥(Fᶜ : Set B)) :=
    preconnectedSpace_iff_univ.1 (isConnected_iff_connectedSpace.1 hconn).toPreconnectedSpace
  simpa [Set.image_univ, eC.surjective.range_eq] using hpre.image eC eC.continuous.continuousOn

end EuclideanSeparation

/-! ### 2. Local-Cell Inclusion Isomorphism -/

section LocalCell

private lemma isIso_reducedSingularHomology_map_of_openCell_subset_euclidean {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    {B₀ F : Set E} {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (hB₀ : IsOpen B₀) [ContractibleSpace ↥B₀] (hF : IsClosed F) (hFconn : _root_.IsConnected F)
    (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F) (hkn : k < Module.finrank ℝ E)
    (hB₀F : _root_.IsConnected (B₀ ∩ F)) :
    IsIso ((TauCeti.reducedSingularHomologyFunctor ratMod (Module.finrank ℝ E - k - 1)).map
      (TopCat.ofHom (ContinuousMap.inclusion
        (show B₀ \ F ⊆ Fᶜ from fun _ hx ↦ hx.2)))) := by
  let W₀ : Set (EuclideanSpace ℝ (Fin k)) :=
    (Subtype.val : ↥Ω → _) '' (e.symm '' ((Subtype.val : ↥F → E) ⁻¹' (B₀ ∩ F)))
  have hpre_eq : (Subtype.val : ↥F → E) ⁻¹' (B₀ ∩ F) = (Subtype.val : ↥F → E) ⁻¹' B₀ := by
    ext ⟨y, hy⟩; simp
  have hW₀_open : IsOpen W₀ := hΩ.isOpenEmbedding_subtypeVal.isOpenMap _
    (e.symm.isOpenMap _ (hpre_eq ▸ hB₀.preimage continuous_subtype_val))
  have hW₀Ω : W₀ ⊆ Ω := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  have himW₀ : submanifoldImage e W₀ = B₀ ∩ F := by
    ext y; rw [mem_submanifoldImage]
    refine ⟨fun ⟨hyF, x, ⟨z, hz, hzx⟩, hxy⟩ ↦ ?_, fun ⟨hyB₀, hyF⟩ ↦ ⟨hyF,
      ⟨e.symm ⟨y, hyF⟩, ⟨⟨y, hyF⟩, ⟨hyB₀, hyF⟩, rfl⟩, rfl⟩⟩⟩
    have hzeq : z.1 = y := congrArg Subtype.val (e.symm.injective (hzx.trans (Subtype.ext hxy)))
    exact hzeq ▸ hz
  have hW₀_conn : _root_.IsConnected W₀ := by
    let g : ↥(B₀ ∩ F) → EuclideanSpace ℝ (Fin k) := fun y ↦ (e.symm ⟨y.1, y.2.2⟩).1
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hrange : Set.range g = W₀ := Set.ext fun x ↦
      ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm ⟨y.1, y.2.2⟩, ⟨⟨y.1, y.2.2⟩, y.2, rfl⟩, hy⟩,
       fun ⟨z, ⟨y, hy, hzy⟩, hzx⟩ ↦ ⟨⟨y.1, hy⟩, by simp [g, hzy, hzx]⟩⟩
    have : ConnectedSpace ↥(B₀ ∩ F) := isConnected_iff_connectedSpace.1 hB₀F
    rw [← hrange]; exact isConnected_range hg_cont
  have _ : PathConnectedSpace (TopCat.of ↥Ω) := pathConnectedSpace_of_open_homeomorph hΩ e hFconn
  have _ : PathConnectedSpace (TopCat.of ↥W₀) :=
    isPathConnected_iff_pathConnectedSpace.1 (hW₀_open.isConnected_iff_isPathConnected.1 hW₀_conn)
  have hsub : B₀ \ F ⊆ Fᶜ := fun _ hx ↦ hx.2
  have hU'_open : IsOpen (B₀ \ F) := hB₀.sdiff hF
  have hnat := reducedAlexanderDualityIso_hom_naturality hU'_open hF.isOpen_compl hsub hkn
  suffices hResTop : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp E))
      (B := {sphereInfty E}) (B' := {sphereInfty E})
      (closedCompactify_mono E (Set.compl_subset_compl.2 hsub)) Set.Subset.rfl k) by
    have : IsIso ((reducedAlexanderDualityIso hU'_open hkn).hom ≫
        (TauCeti.reducedSingularHomologyFunctor ratMod (Module.finrank ℝ E - k - 1)).map
          (TopCat.ofHom (ContinuousMap.inclusion hsub))) := by
      rw [hnat]; exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left (reducedAlexanderDualityIso hU'_open hkn).hom _
  let S := TopCat.of (SphereComp E)
  let A' : Set S := closedCompactify E (B₀ \ F)ᶜ
  let A : Set S := closedCompactify E (Fᶜ : Set E)ᶜ
  let B' : Set S := closedCompactify E B₀ᶜ
  let B : Set S := closedCompactify E (F \ submanifoldImage e W₀)
  let C_inf : Set S := {sphereInfty E}
  have hBA' : B' ⊆ A' := closedCompactify_mono E (Set.compl_subset_compl.2 Set.sdiff_subset)
  have hCB' : C_inf ⊆ B' := Set.singleton_subset_iff.2 (sphereInfty_mem_closedCompactify E _)
  have hAA' : A ⊆ A' := closedCompactify_mono E (Set.compl_subset_compl.2 hsub)
  have hBB' : B ⊆ B' := closedCompactify_mono E (fun y ⟨hyF, hyNot⟩ hyB₀ ↦
    hyNot (himW₀.symm ▸ ⟨hyB₀, hyF⟩))
  have hCB : C_inf ⊆ B := Set.singleton_subset_iff.2 (sphereInfty_mem_closedCompactify E _)
  have hAB : A ∩ B' ⊆ B := by
    rw [closedCompactify_inter, compl_compl]
    exact closedCompactify_mono E fun y ⟨hyF, hyB₀⟩ ↦ ⟨hyF, fun hyW ↦ hyB₀ (himW₀ ▸ hyW).1⟩
  have hAuB' : A ∪ B' = A' := by
    rw [closedCompactify_union, compl_compl]; congr 1
    ext y; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]; tauto
  have hBuB' : B ∪ B' = B' := Set.union_eq_right.2 hBB'
  have hIsoInner : IsIso (nbhdCohomologyRes (X := S) (A := A') (A' := A') Set.Subset.rfl hCB' k) :=
    isIso_nbhdCohomologyRes_of_isZero_inner hBA' hCB' k
      (isZero_nbhdCohomology_closedCompactify_compl_of_contractible hB₀ hkn)
      (fun m hm ↦ isZero_nbhdCohomology_closedCompactify_compl_of_contractible hB₀ (by omega))
  have hIsoExc : IsIso (nbhdCohomologyRes (X := S) hAA' hBB' k) :=
    isIso_nbhdCohomologyRes_of_excision
      (isClosed_closedCompactify E (by rw [compl_compl]; exact hF))
      (isClosed_closedCompactify E (isClosed_sdiff_submanifoldImage hF e hW₀_open))
      (isClosed_closedCompactify E hB₀.isClosed_compl)
      (closedCompactify_mono E (by rw [compl_compl]; exact Set.sdiff_subset)) hAB hAuB' hBuB' k
  have hIsoBot : IsIso (nbhdCohomologyRes (X := S) (A := A) (A' := A) Set.Subset.rfl hCB k) := by
    have hclA : A = closedCompactify E F := by simp [A]
    have hclC : C_inf = closedCompactify E (F \ submanifoldImage e Ω) := by
      rw [submanifoldImage_self, sdiff_self, Set.bot_eq_empty, closedCompactify_empty]
    have hnatN := nbhdCohomologyRes_comp_nbhdToCompactSupportMap hF hΩ e hW₀_open hΩ hW₀Ω k
    have hIsoNW₀ := isIso_nbhdToCompactSupportMap hF hΩ e hkn hW₀_open hW₀Ω k
    have hIsoNΩ := isIso_nbhdToCompactSupportMap hF hΩ e hkn hΩ Set.Subset.rfl k
    have hinc_oe := isOpenEmbedding_openInclusion hW₀_open hΩ hW₀Ω
    have hnatD := compactSupportCohomologyExtend_comp_openDualityMap hinc_oe
      (isOpenEmbedding_subtypeVal_topCat hΩ) ((isOpenEmbedding_subtypeVal_topCat hΩ).comp hinc_oe)
      k 0 (by simp)
    have hIsoDW₀ := isIso_openDualityMap
      (j := TopCat.ofHom (ContinuousMap.inclusion hW₀Ω) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal Ω))
      ((isOpenEmbedding_subtypeVal_topCat hΩ).comp hinc_oe) k 0 (by simp)
    have hIsoDΩ := isIso_openDualityMap (isOpenEmbedding_subtypeVal_topCat hΩ) k 0 (by simp)
    have hIsoH0 : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map
        (TopCat.ofHom (ContinuousMap.inclusion hW₀Ω))) := by
      have hε := TauCeti.singularHomologyMap_singularHomology₀ε ratMod
        (TopCat.ofHom (ContinuousMap.inclusion hW₀Ω))
      have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map
          (TopCat.ofHom (ContinuousMap.inclusion hW₀Ω)) ≫
          (TopCat.of ↥Ω).singularHomology₀ε ratMod) := by rw [hε]; infer_instance
      exact IsIso.of_isIso_comp_right _ ((TopCat.of ↥Ω).singularHomology₀ε ratMod)
    have hIsoExt : IsIso (TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ)
        (M := ratMod) (f := TopCat.ofHom (ContinuousMap.inclusion hW₀Ω)) hinc_oe k) := by
      let dΩ := openDualityMap (isOpenEmbedding_subtypeVal_topCat hΩ) k 0 (by simp)
      have : IsIso (TopCat.compactSupportCohomologyExtend (R := ratMod) (k := ℚ) (M := ratMod)
          (f := TopCat.ofHom (ContinuousMap.inclusion hW₀Ω)) hinc_oe k ≫ dΩ) := by
        rw [hnatD]; exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_right _ dΩ
    have hB_mono : closedCompactify E (F \ submanifoldImage e Ω) ⊆
        closedCompactify E (F \ submanifoldImage e W₀) :=
      closedCompactify_mono E (Set.sdiff_subset_sdiff_right (submanifoldImage_mono e hW₀Ω))
    have hIsoResF : IsIso (nbhdCohomologyRes (X := S) (A := closedCompactify E F)
        (A' := closedCompactify E F) Set.Subset.rfl hB_mono k) := by
      have : IsIso (nbhdCohomologyRes (X := S) (A := closedCompactify E F)
          (A' := closedCompactify E F) Set.Subset.rfl hB_mono k ≫
          nbhdToCompactSupportMap hF hΩ e hΩ k) := by
        rw [hnatN]; exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_right _ (nbhdToCompactSupportMap hF hΩ e hΩ k)
    exact (show ∀ {A₁ C₁ : Set S}, closedCompactify E F = A₁ →
        closedCompactify E (F \ submanifoldImage e Ω) = C₁ → ∀ (hsub : C₁ ⊆ B),
        IsIso (nbhdCohomologyRes (X := S) (A := A₁) (A' := A₁) Set.Subset.rfl hsub k) from
      fun hA hC _ ↦ by subst hA; subst hC; exact hIsoResF) hclA.symm hclC.symm hCB
  have hsq : nbhdCohomologyRes (X := S) (A := A') (A' := A') Set.Subset.rfl hCB' k ≫
        nbhdCohomologyRes (X := S) hAA' Set.Subset.rfl k =
      nbhdCohomologyRes (X := S) hAA' hBB' k ≫
        nbhdCohomologyRes (X := S) (A := A) (A' := A) Set.Subset.rfl hCB k := by
    rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_comp]
  have : IsIso (nbhdCohomologyRes (X := S) (A := A') (A' := A') Set.Subset.rfl hCB' k ≫
      nbhdCohomologyRes (X := S) hAA' Set.Subset.rfl k) := by
    rw [hsq]; exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left
    (nbhdCohomologyRes (X := S) (A := A') (A' := A') Set.Subset.rfl hCB' k) _

/-- **Local-cell inclusion isomorphism (rational coefficients)**: for a space `B ≃ₜ ℝⁿ`, an open
contractible subset `B₀ ⊆ B`, and a closed connected subset `F ⊆ B` homeomorphic to an open subset
`Ω ⊆ ℝᵏ` (`k < n`) such that `B₀ ∩ F` is connected, the open inclusion `B₀ \ F ↪ B \ F` induces an
isomorphism on `H~_{n-k-1}(-; ℚ)`. -/
public theorem isIso_reducedSingularHomology_map_of_openCell_subset {B : Type 0}
    [TopologicalSpace B] {n k : ℕ} (eB : B ≃ₜ EuclideanSpace ℝ (Fin n)) {B₀ F : Set B}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hB₀ : IsOpen B₀) [ContractibleSpace ↥B₀]
    (hF : IsClosed F) (hFconn : _root_.IsConnected F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hkn : k < n) (hB₀F : _root_.IsConnected (B₀ ∩ F)) :
    IsIso ((TauCeti.reducedSingularHomologyFunctor ratMod (n - k - 1)).map
      (TopCat.ofHom (ContinuousMap.inclusion (show B₀ \ F ⊆ Fᶜ from fun _ hx ↦ hx.2)))) := by
  let B₀' : Set (EuclideanSpace ℝ (Fin n)) := eB '' B₀
  let F' : Set (EuclideanSpace ℝ (Fin n)) := eB '' F
  have hB₀' : IsOpen B₀' := eB.isOpenMap _ hB₀
  have _ : ContractibleSpace ↥B₀' := (eB.image B₀).symm.contractibleSpace
  have hF' : IsClosed F' := eB.isClosedMap _ hF
  have hF'conn : _root_.IsConnected F' := hFconn.image eB eB.continuous.continuousOn
  let e' : ↥Ω ≃ₜ ↥F' := e.trans (eB.image F)
  have hB₀'F' : _root_.IsConnected (B₀' ∩ F') := by
    rw [← Set.image_inter eB.injective]; exact hB₀F.image eB eB.continuous.continuousOn
  have hkn' : k < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hkn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - k - 1 = n - k - 1 := by simp
  have hIso' : IsIso ((TauCeti.reducedSingularHomologyFunctor ratMod (n - k - 1)).map
      (TopCat.ofHom (ContinuousMap.inclusion (show B₀' \ F' ⊆ F'ᶜ from fun _ hx ↦ hx.2)))) := by
    rw [← hdim]
    exact isIso_reducedSingularHomology_map_of_openCell_subset_euclidean hB₀' hF' hF'conn hΩ e'
      hkn' hB₀'F'
  let eDiff : ↥(B₀ \ F) ≃ₜ ↥(B₀' \ F') :=
    (eB.image (B₀ \ F)).trans (Homeomorph.setCongr (Set.image_sdiff eB.injective B₀ F))
  let eCompl : ↥(Fᶜ : Set B) ≃ₜ ↥(F'ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    homeomorphComplTransport eB F
  have hcomm : TopCat.ofHom (ContinuousMap.inclusion (show B₀ \ F ⊆ Fᶜ from fun _ hx ↦ hx.2)) =
      (TopCat.isoOfHomeo eDiff).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion (show B₀' \ F' ⊆ F'ᶜ from fun _ hx ↦ hx.2)) ≫
        (TopCat.isoOfHomeo eCompl).inv := by
    ext x
    change x.1 = eB.symm (eB x.1)
    exact (eB.symm_apply_apply x.1).symm
  rw [hcomm, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso

/-- **Local-cell inclusion isomorphism (real coefficients)**: under the hypotheses of
`isIso_reducedSingularHomology_map_of_openCell_subset`, the inclusion `B₀ \ F ↪ B \ F` induces an
isomorphism on `H~_{n-k-1}(-; ℝ)`. -/
public theorem isIso_reducedSingularHomology_real_map_of_openCell_subset {B : Type 0}
    [TopologicalSpace B] {n k : ℕ} (eB : B ≃ₜ EuclideanSpace ℝ (Fin n)) {B₀ F : Set B}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hB₀ : IsOpen B₀) [ContractibleSpace ↥B₀]
    (hF : IsClosed F) (hFconn : _root_.IsConnected F) (hΩ : IsOpen Ω) (e : ↥Ω ≃ₜ ↥F)
    (hkn : k < n) (hB₀F : _root_.IsConnected (B₀ ∩ F)) :
    IsIso ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) (n - k - 1)).map
      (TopCat.ofHom (ContinuousMap.inclusion (show B₀ \ F ⊆ Fᶜ from fun _ hx ↦ hx.2)))) :=
  isIso_reducedSingularHomology_real_of_rat _
    (isIso_reducedSingularHomology_map_of_openCell_subset eB hB₀ hF hFconn hΩ e hkn hB₀F)

end LocalCell

end AlgebraicTopology
