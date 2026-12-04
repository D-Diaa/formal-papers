module

public import PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness.CharacteristicMap

import PaperLib.AlgebraicTopology.SingularHomology.EilenbergSteenrod

/-!
# Empty-Space Vanishing and Disk–Sphere Dimension Shifting in Homology Pretheories

This module proves that absolute homology vanishes on empty spaces in every additive homology
pretheory, establishes the `0`-sphere binary-biproduct identification used in both dimension
shifting and Eilenberg–Steenrod comparison, and proves dimension shifting on Euclidean
disk–boundary pairs `TauCeti.diskBoundaryPair d` and closed-ball/sphere pairs
`TauCeti.closedBallSpherePair d` and `TauCeti.closedBallSpherePairZero d`.

## Main declarations

- `TopPair.HomologyPretheory.isZero_H_of_isEmpty`: vanishing of absolute homology of any empty
  space in an additive homology pretheory valued in a preadditive category.
- `TopPair.HomologyPretheory.diskBoundaryOneIso`,
  `TopPair.HomologyPretheory.sigmaBoolObjIsoBiprod`,
  `TopPair.HomologyPretheory.sigmaBoolObjIsoBiprod_naturality`: identification of the `0`-sphere
  `TopCat.diskBoundary 1` with `Σ _ : ULift Bool, PUnit` and natural binary-biproduct splitting
  for coproduct-preserving functors on `TopCat`.
- `TopPair.HomologyPretheory.isZero_Hₚ_diskBoundaryPair_of_ne`,
  `TopPair.HomologyPretheory.HₚDiskBoundaryPairIso`,
  `TopPair.HomologyPretheory.isZero_Hₚ_closedBallSpherePair_of_ne`,
  `TopPair.HomologyPretheory.HₚClosedBallSpherePairIso`,
  `TopPair.HomologyPretheory.isZero_Hₚ_closedBallSpherePairZero_of_ne`,
  `TopPair.HomologyPretheory.HₚClosedBallSpherePairZeroIso`: vanishing of relative homology of
  `(D^d, S^{d-1})` for `k ≠ d` and canonical isomorphism with `(HP.H 0).obj (TopCat.of PUnit)` in
  degree `d`.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject Topology Topology.RelCWComplex

universe w v u

/-! ### Dimension shifting on Euclidean disks and closed balls -/

namespace TopPair.HomologyPretheory

section EmptySpace

variable {A : Type u} [Category.{v} A] [Preadditive A] {κ : Type*} {c : ComplexShape κ}
  (HP : HomologyPretheory.{w} A c) [HP.IsAdditive]

/-- In any additive homology pretheory valued in a preadditive category, the absolute homology of
an empty space vanishes in every degree `i`. -/
theorem isZero_H_of_isEmpty (E : TopCat.{w}) [IsEmpty E] (i : κ) :
    IsZero ((HP.H i).obj E) := by
  let X : PEmpty.{w + 1} → TopCat.{w} := isEmptyElim
  have hc : IsColimit (Cofan.mk ((HP.H i).obj (TopCat.of (Σ j : PEmpty.{w + 1}, X j)))
      fun j ↦ (HP.H i).map (TopCat.sigmaι X j)) :=
    isColimitCofanMkObjOfIsColimit (HP.H i) X _ (TopCat.sigmaCofanIsColimit X)
  have hzero : IsZero ((HP.H i).obj (TopCat.of (Σ j : PEmpty.{w + 1}, X j))) := by
    rw [IsZero.iff_id_eq_zero]
    exact Cofan.IsColimit.hom_ext hc _ _ fun j ↦ j.elim
  let eEq := Equiv.equivOfIsEmpty E (Σ j : PEmpty.{w + 1}, X j)
  let he : E ≃ₜ (Σ j : PEmpty.{w + 1}, X j) :=
    { toEquiv := eEq
      continuous_toFun := continuous_def.mpr fun s _ ↦
        (Set.eq_empty_of_isEmpty (eEq.toFun ⁻¹' s)).symm ▸ isOpen_empty
      continuous_invFun := continuous_def.mpr fun s _ ↦
        (Set.eq_empty_of_isEmpty (eEq.invFun ⁻¹' s)).symm ▸ isOpen_empty }
  exact hzero.of_iso ((HP.H i).mapIso (TopCat.isoOfHomeo (X := E)
    (Y := TopCat.of (Σ j : PEmpty.{w + 1}, X j)) he))

end EmptySpace

section SphereAndBiprodHelpers

/-- Homeomorphism of the `0`-sphere `TopCat.diskBoundary 1` with the two-point disjoint union
`Σ _ : ULift Bool, PUnit`. -/
def diskBoundaryOneIso :
    TopCat.diskBoundary.{w} 1 ≅ TopCat.of (Σ _ : ULift.{w} Bool, PUnit.{w + 1}) := by
  let pPos : TopCat.diskBoundary.{w} 1 := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  let pNeg : TopCat.diskBoundary.{w} 1 := ULift.up ⟨EuclideanSpace.single 0 (-1), by simp⟩
  have hpPos : (pPos.down.1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp [pPos]
  have hpNeg : (pNeg.down.1 : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by simp [pNeg]
  let equiv : (Σ _ : ULift.{w} Bool, PUnit.{w + 1}) ≃ TopCat.diskBoundary.{w} 1 :=
    { toFun := fun q ↦ bif q.1.down then pPos else pNeg
      invFun := fun s ↦
        ⟨ULift.up (decide (0 < (s.down.1 : EuclideanSpace ℝ (Fin 1)) 0)), PUnit.unit⟩
      left_inv := by
        rintro ⟨⟨b⟩, ⟨⟩⟩
        cases b
        · simp [hpNeg]
        · simp [hpPos]
      right_inv := fun s ↦ by
        have hsq := TauCeti.sq_diskBoundary_one_eq_one s
        rcases sq_eq_one_iff.mp hsq with hs | hs
        · have hpos : 0 < (s.down.1 : EuclideanSpace ℝ (Fin 1)) 0 := by linarith
          simp only [hpos, decide_true, Bool.cond_true]
          exact TauCeti.diskBoundary_one_ext (hpPos.trans hs.symm)
        · have hneg : ¬ (0 < (s.down.1 : EuclideanSpace ℝ (Fin 1)) 0) := by linarith
          simp only [hneg, decide_false, Bool.cond_false]
          exact TauCeti.diskBoundary_one_ext (hpNeg.trans hs.symm) }
  have : DiscreteTopology (Σ _ : ULift.{w} Bool, PUnit.{w + 1}) := inferInstance
  have hcont : Continuous equiv := continuous_of_discreteTopology
  exact TopCat.isoOfHomeo (X := TopCat.diskBoundary.{w} 1)
    (Y := TopCat.of (Σ _ : ULift.{w} Bool, PUnit.{w + 1}))
    (Continuous.homeoOfEquivCompactToT2 hcont).symm

/-- Binary cofan on `M ⊞ M` indexed by `ULift Bool`. -/
private def boolBiprodIsColimit {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryBiproducts A] (M : A) :
    IsColimit (Cofan.mk (M ⊞ M)
      (fun b : ULift.{w} Bool ↦ bif b.down then biprod.inl else biprod.inr)) :=
  Cofan.IsColimit.mk _ (fun s ↦ biprod.desc (s.inj ⟨true⟩) (s.inj ⟨false⟩))
    (fun s ⟨b⟩ ↦ by cases b <;> simp)
    (fun s m hm ↦ biprod.hom_ext' _ _ (by simpa using hm ⟨true⟩) (by simpa using hm ⟨false⟩))

/-- Binary coproduct identification `G.obj (Σ _ : ULift Bool, Y) ≅ G.obj Y ⊞ G.obj Y` for any
functor `G : TopCat ⥤ A` preserving `ULift Bool`-indexed coproducts. -/
def sigmaBoolObjIsoBiprod {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryBiproducts A] (G : TopCat.{w} ⥤ A)
    [PreservesColimitsOfShape (Discrete (ULift.{w} Bool)) G] (Y : TopCat.{w}) :
    G.obj (TopCat.of (Σ _ : ULift.{w} Bool, Y)) ≅ G.obj Y ⊞ G.obj Y :=
  (isColimitCofanMkObjOfIsColimit G (fun _ : ULift.{w} Bool ↦ Y) _
    (TopCat.sigmaCofanIsColimit _)).coconePointUniqueUpToIso (boolBiprodIsColimit (G.obj Y))

/-- Precomposing `(sigmaBoolObjIsoBiprod G Y).inv` with the left biproduct inclusion yields the
image of the `true` summand inclusion under `G`. -/
@[simp]
lemma inl_sigmaBoolObjIsoBiprod_inv {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryBiproducts A] (G : TopCat.{w} ⥤ A)
    [PreservesColimitsOfShape (Discrete (ULift.{w} Bool)) G] (Y : TopCat.{w}) :
    biprod.inl ≫ (sigmaBoolObjIsoBiprod G Y).inv =
      G.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ Y) ⟨true⟩) :=
  (boolBiprodIsColimit (G.obj Y)).comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit G (fun _ : ULift.{w} Bool ↦ Y) _
      (TopCat.sigmaCofanIsColimit _)) ⟨⟨true⟩⟩

/-- Precomposing `(sigmaBoolObjIsoBiprod G Y).inv` with the right biproduct inclusion yields the
image of the `false` summand inclusion under `G`. -/
@[simp]
lemma inr_sigmaBoolObjIsoBiprod_inv {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryBiproducts A] (G : TopCat.{w} ⥤ A)
    [PreservesColimitsOfShape (Discrete (ULift.{w} Bool)) G] (Y : TopCat.{w}) :
    biprod.inr ≫ (sigmaBoolObjIsoBiprod G Y).inv =
      G.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ Y) ⟨false⟩) :=
  (boolBiprodIsColimit (G.obj Y)).comp_coconePointUniqueUpToIso_hom
    (isColimitCofanMkObjOfIsColimit G (fun _ : ULift.{w} Bool ↦ Y) _
      (TopCat.sigmaCofanIsColimit _)) ⟨⟨false⟩⟩

private lemma sigmaBoolObjIsoBiprod_inv_comp_map {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryBiproducts A] (G : TopCat.{w} ⥤ A)
    [PreservesColimitsOfShape (Discrete (ULift.{w} Bool)) G] {Y Z : TopCat.{w}}
    (f : TopCat.of (Σ _ : ULift.{w} Bool, Y) ⟶ Z) :
    (sigmaBoolObjIsoBiprod G Y).inv ≫ G.map f =
      biprod.desc (G.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ Y) ⟨true⟩ ≫ f))
        (G.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ Y) ⟨false⟩ ≫ f)) := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_desc, CategoryTheory.Functor.map_comp,
      ← inl_sigmaBoolObjIsoBiprod_inv G Y, Category.assoc]
  · rw [biprod.inr_desc, CategoryTheory.Functor.map_comp,
      ← inr_sigmaBoolObjIsoBiprod_inv G Y, Category.assoc]

/-- Naturality of `sigmaBoolObjIsoBiprod` with respect to a natural transformation `η : G ⟶ G'`,
identifying `η.app (Σ _ : ULift Bool, Y)` with `biprod.map (η.app Y) (η.app Y)`. -/
lemma sigmaBoolObjIsoBiprod_naturality {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryBiproducts A] {G G' : TopCat.{w} ⥤ A}
    [PreservesColimitsOfShape (Discrete (ULift.{w} Bool)) G]
    [PreservesColimitsOfShape (Discrete (ULift.{w} Bool)) G']
    (η : G ⟶ G') (Y : TopCat.{w}) :
    (sigmaBoolObjIsoBiprod G Y).inv ≫ η.app (TopCat.of (Σ _ : ULift.{w} Bool, Y)) ≫
        (sigmaBoolObjIsoBiprod G' Y).hom =
      biprod.map (η.app Y) (η.app Y) := by
  have ht₂ : G'.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ Y) ⟨true⟩) ≫
      (sigmaBoolObjIsoBiprod G' Y).hom = biprod.inl := by
    rw [← Iso.eq_comp_inv]
    exact (inl_sigmaBoolObjIsoBiprod_inv G' Y).symm
  have hf₂ : G'.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ Y) ⟨false⟩) ≫
      (sigmaBoolObjIsoBiprod G' Y).hom = biprod.inr := by
    rw [← Iso.eq_comp_inv]
    exact (inr_sigmaBoolObjIsoBiprod_inv G' Y).symm
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [biprod.inl_map, ← Category.assoc, inl_sigmaBoolObjIsoBiprod_inv, ← Category.assoc,
      η.naturality, Category.assoc, ht₂]
  · rw [biprod.inr_map, ← Category.assoc, inr_sigmaBoolObjIsoBiprod_inv, ← Category.assoc,
      η.naturality, Category.assoc, hf₂]

end SphereAndBiprodHelpers

section DiskShifting

variable {A : Type u} [Category.{v} A] [Abelian A]
  (HP : HomologyPretheory.{w} A (ComplexShape.down ℕ))
  [HP.IsExtraordinaryEilenbergSteenrod]

private lemma isIso_H_to_pUnit_of_contractible {X : TopCat.{w}} [ContractibleSpace X]
    (π : X ⟶ TopCat.of PUnit.{w + 1}) (i : ℕ) :
    IsIso ((HP.H i).map π) := by
  let e : TopCat.of X ≅ X := TopCat.isoOfHomeo (Homeomorph.refl X)
  have hiso := HP.isIso_H_pUnit_of_contractibleSpace (e.hom ≫ π) i
  rw [CategoryTheory.Functor.map_comp] at hiso
  exact IsIso.of_isIso_comp_left ((HP.H i).map e.hom) ((HP.H i).map π)

private lemma isIso_H_zero_map_of_subsingleton_snd (P : TopPair.{w}) [Subsingleton P.snd]
    [Nonempty P.snd] (h₀ : IsZero ((HP.Hₚ 0).obj P)) :
    IsIso ((HP.H 0).map P.map) := by
  let r : P.fst ⟶ P.snd := TopCat.ofHom (ContinuousMap.const P.fst (Classical.arbitrary P.snd))
  have hsec : P.map ≫ r = 𝟙 P.snd := by ext; exact Subsingleton.elim _ _
  have : Mono ((HP.H 0).map P.map) := mono_of_mono_fac
    (by rw [← CategoryTheory.Functor.map_comp, hsec, CategoryTheory.Functor.map_id])
  have : Epi ((HP.H 0).map P.map) :=
    ((HP.exact_fst P 0).exact 0).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private lemma isZero_Hₚ_zero_of_contractible_fst (P : TopPair.{w}) [ContractibleSpace P.fst]
    [Nonempty P.snd] :
    IsZero ((HP.Hₚ 0).obj P) := by
  let s : TopCat.of PUnit.{w + 1} ⟶ P.snd :=
    TopCat.ofHom (ContinuousMap.const _ (Classical.arbitrary P.snd))
  let π : P.fst ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  have hsec : (s ≫ P.map) ≫ π = 𝟙 (TopCat.of PUnit.{w + 1}) := by ext
  have := HP.isIso_H_to_pUnit_of_contractible π 0
  have hiso_smap : IsIso ((HP.H 0).map (s ≫ P.map)) :=
    IsIso.of_isIso_fac_right
      (by rw [← CategoryTheory.Functor.map_comp, hsec, CategoryTheory.Functor.map_id])
  have : Epi ((HP.H 0).map P.map) := by
    have : IsIso ((HP.H 0).map s ≫ (HP.H 0).map P.map) := by
      rwa [← CategoryTheory.Functor.map_comp]
    exact epi_of_epi ((HP.H 0).map s) ((HP.H 0).map P.map)
  have hzero : HP.hFstToHₚ 0 P = 0 := by
    rw [← cancel_epi ((HP.H 0).map P.map), comp_zero]
    exact (HP.exact_fst P 0).toIsComplex.zero 0
  have : Epi (HP.hFstToHₚ 0 P) := HP.epi_hFstToHₚ_of_not_rel 0 (by simp) P
  exact IsZero.of_epi_eq_zero _ hzero

private def sphereCWCharIso (m k : ℕ) :
    (HP.Hₚ k).obj (TauCeti.diskBoundaryPair.{w} (m + 1)) ≅
      (HP.Hₚ k).obj (TauCeti.skeletonPair (TauCeti.sphereCWSet.{w} m) (m + 1)) := by
  have := TauCeti.isIso_Hₚ_map_characteristicPairMap (TauCeti.sphereCWSet.{w} m) HP (m + 1) k
  exact (HP.Hₚ k).mapIso (TauCeti.sigmaUniquePairIso
      (cell (TauCeti.sphereCWSet.{w} m) (m + 1)) (TauCeti.diskBoundaryPair.{w} (m + 1))) ≪≫
    (HP.Hₚ k).mapIso (TauCeti.sigmaDiskPairIsoSigma
      (cell (TauCeti.sphereCWSet.{w} m) (m + 1)) (m + 1)).symm ≪≫
    asIso ((HP.Hₚ k).map (TauCeti.characteristicPairMap (TauCeti.sphereCWSet.{w} m) (m + 1)))

variable [HP.HasDimensionAxiom]

private lemma isIso_hFstToHₚ_succ_of_subsingleton_snd (P : TopPair.{w}) [Subsingleton P.snd]
    [Nonempty P.snd] (j : ℕ) :
    IsIso (HP.hFstToHₚ (j + 1) P) := by
  have : ContractibleSpace P.snd := inferInstance
  let r : P.fst ⟶ P.snd := TopCat.ofHom (ContinuousMap.const P.fst (Classical.arbitrary P.snd))
  have hsec : P.map ≫ r = 𝟙 P.snd := by ext; exact Subsingleton.elim _ _
  have : Mono ((HP.H j).map P.map) := mono_of_mono_fac
    (by rw [← CategoryTheory.Functor.map_comp, hsec, CategoryTheory.Functor.map_id])
  have hz_succ : IsZero ((HP.H (j + 1)).obj P.snd) :=
    HP.isZero_H_of_contractibleSpace P.snd (Nat.succ_ne_zero j)
  have : Mono (HP.hFstToHₚ (j + 1) P) :=
    ((HP.exact_fst P (j + 1)).exact 0).mono_g (hz_succ.eq_of_src _ _)
  have hδ : (HP.δ (j + 1) j).app P = 0 :=
    (cancel_mono ((HP.H j).map P.map)).mp
      (((HP.exact_snd P (j + 1) j rfl).toIsComplex.zero 0).trans zero_comp.symm)
  have : Epi (HP.hFstToHₚ (j + 1) P) :=
    ((HP.exact_pair P (j + 1) j rfl).exact 0).epi_f hδ
  exact isIso_of_mono_of_epi _

private lemma isIso_δ_succ_succ_of_contractible_fst (P : TopPair.{w}) [ContractibleSpace P.fst]
    (j : ℕ) :
    IsIso ((HP.δ (j + 2) (j + 1)).app P) := by
  have hz₁ : IsZero ((HP.H (j + 2)).obj P.fst) :=
    HP.isZero_H_of_contractibleSpace P.fst (by omega)
  have hz₂ : IsZero ((HP.H (j + 1)).obj P.fst) :=
    HP.isZero_H_of_contractibleSpace P.fst (by omega)
  have : Mono ((HP.δ (j + 2) (j + 1)).app P) :=
    ((HP.exact_pair P (j + 2) (j + 1) rfl).exact 0).mono_g (hz₁.eq_of_src _ _)
  have : Epi ((HP.δ (j + 2) (j + 1)).app P) :=
    ((HP.exact_snd P (j + 2) (j + 1) rfl).exact 0).epi_f (hz₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private def sphereBoundaryShiftIso (m j : ℕ) :
    (HP.H (j + 1)).obj (TauCeti.diskBoundaryPair.{w} (m + 2)).snd ≅
      (HP.Hₚ (j + 1)).obj (TauCeti.diskBoundaryPair.{w} (m + 1)) := by
  have := HP.isIso_hFstToHₚ_succ_of_subsingleton_snd
    (TauCeti.skeletonPair (TauCeti.sphereCWSet.{w} m) (m + 1)) j
  exact (HP.H (j + 1)).mapIso (TauCeti.sphereCWSkeletonFstIso m).symm ≪≫
    asIso (HP.hFstToHₚ (j + 1) (TauCeti.skeletonPair (TauCeti.sphereCWSet.{w} m) (m + 1))) ≪≫
    (HP.sphereCWCharIso m (j + 1)).symm

private def diskBoundaryPairOneIso :
    (HP.Hₚ 1).obj (TauCeti.diskBoundaryPair.{w} 1) ≅
      (HP.H 0).obj (TopCat.of PUnit.{w + 1}) := by
  let P := TauCeti.diskBoundaryPair.{w} 1
  let M := (HP.H 0).obj (TopCat.of PUnit.{w + 1})
  have hz₁ : IsZero ((HP.H 1).obj P.fst) := HP.isZero_H_of_contractibleSpace P.fst one_ne_zero
  have : Mono (((HP.δ 1 0).app P : (HP.Hₚ 1).obj P ⟶ (HP.H 0).obj P.snd)) :=
    ((HP.exact_pair P 1 0 rfl).exact 0).mono_g (hz₁.eq_of_src _ _)
  have hex_P : (ShortComplex.mk (((HP.δ 1 0).app P : (HP.Hₚ 1).obj P ⟶ (HP.H 0).obj P.snd))
      ((HP.H 0).map P.map) ((HP.exact_snd P 1 0 rfl).toIsComplex.zero 0)).Exact :=
    (HP.exact_snd P 1 0 rfl).exact 0
  have hker₁ := hex_P.fIsKernel
  let eBdry : P.snd ≅ TopCat.of (Σ _ : ULift.{w} Bool, PUnit.{w + 1}) := diskBoundaryOneIso
  let eS₀ : (HP.H 0).obj P.snd ≅ M ⊞ M :=
    (HP.H 0).mapIso eBdry ≪≫ sigmaBoolObjIsoBiprod (HP.H 0) (TopCat.of PUnit.{w + 1})
  let πD₁ : P.fst ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  have := HP.isIso_H_to_pUnit_of_contractible πD₁ 0
  let eD₀ : (HP.H 0).obj P.fst ≅ M := asIso ((HP.H 0).map πD₁)
  have hmap_eq : eS₀.inv ≫ (HP.H 0).map P.map ≫ eD₀.hom = biprod.desc (𝟙 M) (𝟙 M) := by
    have hterm : ∀ b : ULift.{w} Bool,
        TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ TopCat.of PUnit.{w + 1}) b ≫
          (eBdry.inv ≫ (P.map ≫ πD₁)) = 𝟙 _ :=
      fun _ ↦ TopCat.ext fun _ ↦ Subsingleton.elim _ _
    have heS₀ : eS₀.inv =
        (sigmaBoolObjIsoBiprod (HP.H 0) (TopCat.of PUnit.{w + 1})).inv ≫
          (HP.H 0).map eBdry.inv := rfl
    have heD₀ : eD₀.hom = (HP.H 0).map πD₁ := rfl
    rw [heS₀, heD₀, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, sigmaBoolObjIsoBiprod_inv_comp_map,
      hterm ⟨true⟩, hterm ⟨false⟩, CategoryTheory.Functor.map_id]
  let S₂ : ShortComplex A :=
    ShortComplex.mk (biprod.inl - biprod.inr : M ⟶ M ⊞ M) (biprod.desc (𝟙 M) (𝟙 M))
      (by simp [Preadditive.sub_comp])
  let split₂ : S₂.Splitting :=
    { r := biprod.fst
      s := biprod.inr
      f_r := by simp [S₂, Preadditive.sub_comp]
      s_g := by simp [S₂]
      id := biprod.hom_ext' _ _
        (biprod.hom_ext _ _ (by simp [S₂, Preadditive.comp_sub])
          (by simp [S₂, Preadditive.comp_sub]))
        (biprod.hom_ext _ _ (by simp [S₂]) (by simp [S₂])) }
  have hker₂ : IsLimit (KernelFork.ofι S₂.f S₂.zero) := split₂.fIsKernel
  let i_tr : M ⟶ (HP.H 0).obj P.snd := S₂.f ≫ eS₀.inv
  have hw_tr : i_tr ≫ (HP.H 0).map P.map = 0 := by
    rw [← cancel_mono eD₀.hom, zero_comp]
    dsimp only [i_tr]
    rw [Category.assoc, Category.assoc, hmap_eq]
    exact S₂.zero
  have hker_tr : IsLimit (KernelFork.ofι i_tr hw_tr) :=
    Fork.IsLimit.mk _
      (fun s ↦ hker₂.lift (KernelFork.ofι (s.ι ≫ eS₀.hom) (by
        have h1 := congrArg (· ≫ eD₀.hom) s.condition
        simp only [zero_comp, comp_zero, Category.assoc] at h1
        have h2 : s.ι ≫ (HP.H 0).map P.map ≫ eD₀.hom =
            (s.ι ≫ eS₀.hom) ≫ eS₀.inv ≫ (HP.H 0).map P.map ≫ eD₀.hom := by simp
        rw [h2, hmap_eq] at h1
        exact h1)))
      (fun s ↦ by
        rw [Fork.ι_ofι, ← cancel_mono eS₀.hom, Category.assoc]
        have hi : i_tr ≫ eS₀.hom = S₂.f := by simp [i_tr]
        rw [hi]
        exact Fork.IsLimit.lift_ι hker₂)
      (fun s m hm ↦ by
        apply Fork.IsLimit.hom_ext hker₂
        rw [Fork.IsLimit.lift_ι hker₂]
        simpa [Fork.ι_ofι, i_tr] using congrArg (· ≫ eS₀.hom) hm)
  exact IsLimit.conePointUniqueUpToIso hker₁ hker_tr

/-- In any extraordinary Eilenberg–Steenrod homology theory satisfying the dimension axiom, the
relative homology of `(D^d, S^{d-1})` vanishes in all degrees `k ≠ d`. -/
theorem isZero_Hₚ_diskBoundaryPair_of_ne :
    ∀ {d k : ℕ}, k ≠ d → IsZero ((HP.Hₚ k).obj (TauCeti.diskBoundaryPair.{w} d))
  | 0, k, hk =>
    (HP.isZero_H_of_contractibleSpace (TopCat.disk.{w} 0) hk).of_iso
      (HP.HₚIsoOfIsEmpty k (TauCeti.diskBoundaryPair.{w} 0)).symm
  | 1, 0, _ =>
    have : Nonempty (TauCeti.diskBoundaryPair.{w} 1).snd := TauCeti.nonempty_topCatSphere.{w} 0
    HP.isZero_Hₚ_zero_of_contractible_fst (TauCeti.diskBoundaryPair.{w} 1)
  | 1, 1, hk => absurd rfl hk
  | 1, j + 2, _ => by
    let P := TauCeti.diskBoundaryPair.{w} 1
    let eδ : (HP.Hₚ (j + 2)).obj P ≅ (HP.H (j + 1)).obj P.snd :=
      @asIso _ _ _ _ ((HP.δ (j + 2) (j + 1)).app P)
        (HP.isIso_δ_succ_succ_of_contractible_fst P j)
    let eS : (HP.H (j + 1)).obj P.snd ≅
        (HP.H (j + 1)).obj (TopCat.of PUnit.{w + 1}) ⊞
          (HP.H (j + 1)).obj (TopCat.of PUnit.{w + 1}) :=
      (HP.H (j + 1)).mapIso diskBoundaryOneIso ≪≫
        sigmaBoolObjIsoBiprod (HP.H (j + 1)) (TopCat.of PUnit.{w + 1})
    have hz_pt : IsZero ((HP.H (j + 1)).obj (TopCat.of PUnit.{w + 1})) :=
      HP.isZero_pUnit_of_gt_zero (j + 1) (Nat.succ_ne_zero j)
    have hz_biprod : IsZero
        ((HP.H (j + 1)).obj (TopCat.of PUnit.{w + 1}) ⊞
          (HP.H (j + 1)).obj (TopCat.of PUnit.{w + 1})) := by
      rw [IsZero.iff_id_eq_zero]
      exact biprod.hom_ext' _ _ (hz_pt.eq_of_src _ _) (hz_pt.eq_of_src _ _)
    exact (hz_biprod.of_iso eS).of_iso eδ
  | m + 2, 0, _ =>
    have : Nonempty (TauCeti.diskBoundaryPair.{w} (m + 2)).snd :=
      TauCeti.nonempty_topCatSphere.{w} (m + 1)
    HP.isZero_Hₚ_zero_of_contractible_fst (TauCeti.diskBoundaryPair.{w} (m + 2))
  | m + 2, 1, _ => by
    let Q := TauCeti.skeletonPair (TauCeti.sphereCWSet.{w} m) (m + 1)
    let P := TauCeti.diskBoundaryPair.{w} (m + 2)
    have : Subsingleton Q.snd := TauCeti.instSubsingletonSphereCWSkeletonSnd m
    have : Nonempty Q.snd := TauCeti.instNonemptySphereCWSkeletonSnd m
    have : ContractibleSpace Q.snd := inferInstance
    have hQ0 : IsZero ((HP.Hₚ 0).obj Q) :=
      (isZero_Hₚ_diskBoundaryPair_of_ne (d := m + 1) (k := 0) (Nat.succ_ne_zero m).symm).of_iso
        (HP.sphereCWCharIso m 0).symm
    have := HP.isIso_H_zero_map_of_subsingleton_snd Q hQ0
    let eSphere := TauCeti.sphereCWSkeletonFstIso.{w} m
    let q_to_P : Q.snd ⟶ P.fst := Q.map ≫ eSphere.hom ≫ P.map
    let πQ : Q.snd ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let πP : P.fst ⟶ TopCat.of PUnit.{w + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    have := HP.isIso_H_to_pUnit_of_contractible πQ 0
    have := HP.isIso_H_to_pUnit_of_contractible πP 0
    have hπ : q_to_P ≫ πP = πQ := by ext
    have hiso_qP : IsIso ((HP.H 0).map q_to_P) :=
      IsIso.of_isIso_fac_right (by rw [← CategoryTheory.Functor.map_comp, hπ])
    have hfac : (HP.H 0).map q_to_P =
        ((HP.H 0).map Q.map ≫ (HP.H 0).map eSphere.hom) ≫ (HP.H 0).map P.map :=
      ((HP.H 0).map_comp Q.map (eSphere.hom ≫ P.map)).trans
        (((HP.H 0).map Q.map ≫= (HP.H 0).map_comp eSphere.hom P.map).trans
          (Category.assoc _ _ _).symm)
    rw [hfac] at hiso_qP
    have : IsIso ((HP.H 0).map P.map) :=
      IsIso.of_isIso_comp_left ((HP.H 0).map Q.map ≫ (HP.H 0).map eSphere.hom)
        ((HP.H 0).map P.map)
    have hz₁ : IsZero ((HP.H 1).obj P.fst) := HP.isZero_H_of_contractibleSpace P.fst one_ne_zero
    have : Mono (((HP.δ 1 0).app P : (HP.Hₚ 1).obj P ⟶ (HP.H 0).obj P.snd)) :=
      ((HP.exact_pair P 1 0 rfl).exact 0).mono_g (hz₁.eq_of_src _ _)
    have hδ0 : ((HP.δ 1 0).app P : (HP.Hₚ 1).obj P ⟶ (HP.H 0).obj P.snd) = 0 :=
      (cancel_mono ((HP.H 0).map P.map)).mp
        (((HP.exact_snd P 1 0 rfl).toIsComplex.zero 0).trans zero_comp.symm)
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (((HP.δ 1 0).app P :
      (HP.Hₚ 1).obj P ⟶ (HP.H 0).obj P.snd)), Category.id_comp, zero_comp, hδ0]
  | m + 2, j + 2, hk => by
    let P := TauCeti.diskBoundaryPair.{w} (m + 2)
    let eδ : (HP.Hₚ (j + 2)).obj P ≅ (HP.H (j + 1)).obj P.snd :=
      @asIso _ _ _ _ ((HP.δ (j + 2) (j + 1)).app P)
        (HP.isIso_δ_succ_succ_of_contractible_fst P j)
    have hjn : j + 1 ≠ m + 1 := fun h ↦ hk (by omega)
    exact (isZero_Hₚ_diskBoundaryPair_of_ne (d := m + 1) (k := j + 1) hjn).of_iso
      (eδ ≪≫ HP.sphereBoundaryShiftIso m j)

/-- In any extraordinary Eilenberg–Steenrod homology theory satisfying the dimension axiom, the top
relative homology `(HP.Hₚ d).obj (D^d, S^{d-1})` is isomorphic to `(HP.H 0).obj (TopCat.of PUnit)`.
-/
def HₚDiskBoundaryPairIso :
    (d : ℕ) →
      (HP.Hₚ d).obj (TauCeti.diskBoundaryPair.{w} d) ≅
        (HP.H 0).obj (TopCat.of PUnit.{w + 1})
  | 0 =>
    (HP.HₚIsoOfIsEmpty 0 (TauCeti.diskBoundaryPair.{w} 0)).symm ≪≫
      HP.isoPUnitOfContractibleSpace (TopCat.disk.{w} 0) 0
  | 1 => HP.diskBoundaryPairOneIso
  | m + 2 =>
    let P := TauCeti.diskBoundaryPair.{w} (m + 2)
    (@asIso _ _ _ _ ((HP.δ (m + 2) (m + 1)).app P)
      (HP.isIso_δ_succ_succ_of_contractible_fst P m)) ≪≫
      HP.sphereBoundaryShiftIso m m ≪≫ HₚDiskBoundaryPairIso (m + 1)

/-- Relative homology of `TauCeti.closedBallSpherePair d` vanishes in all degrees `k ≠ d`. -/
theorem isZero_Hₚ_closedBallSpherePair_of_ne {d k : ℕ} (hk : k ≠ d) :
    IsZero ((HP.Hₚ k).obj (TauCeti.closedBallSpherePair.{w} d)) :=
  (HP.isZero_Hₚ_diskBoundaryPair_of_ne hk).of_iso
    ((HP.Hₚ k).mapIso (TauCeti.diskBoundaryPairIsoClosedBallSphere d)).symm

/-- Top relative homology `(HP.Hₚ d).obj (TauCeti.closedBallSpherePair d)` is isomorphic to
`(HP.H 0).obj (TopCat.of PUnit)`. -/
def HₚClosedBallSpherePairIso (d : ℕ) :
    (HP.Hₚ d).obj (TauCeti.closedBallSpherePair.{w} d) ≅
      (HP.H 0).obj (TopCat.of PUnit.{w + 1}) :=
  ((HP.Hₚ d).mapIso (TauCeti.diskBoundaryPairIsoClosedBallSphere d)).symm ≪≫
    HP.HₚDiskBoundaryPairIso d

end DiskShifting

section DiskShiftingZero

variable {A : Type u} [Category.{v} A] [Abelian A]
  (HP : HomologyPretheory.{0} A (ComplexShape.down ℕ))
  [HP.IsExtraordinaryEilenbergSteenrod] [HP.HasDimensionAxiom]

/-- Relative homology of `TauCeti.closedBallSpherePairZero d` vanishes in all degrees `k ≠ d`. -/
theorem isZero_Hₚ_closedBallSpherePairZero_of_ne {d k : ℕ} (hk : k ≠ d) :
    IsZero ((HP.Hₚ k).obj (TauCeti.closedBallSpherePairZero d)) :=
  (HP.isZero_Hₚ_diskBoundaryPair_of_ne hk).of_iso
    ((HP.Hₚ k).mapIso (TauCeti.diskBoundaryPairIsoClosedBallSphereZero d)).symm

/-- Top relative homology `(HP.Hₚ d).obj (TauCeti.closedBallSpherePairZero d)` is isomorphic to
`(HP.H 0).obj (TopCat.of PUnit)`. -/
def HₚClosedBallSpherePairZeroIso (d : ℕ) :
    (HP.Hₚ d).obj (TauCeti.closedBallSpherePairZero d) ≅
      (HP.H 0).obj (TopCat.of PUnit) :=
  ((HP.Hₚ d).mapIso (TauCeti.diskBoundaryPairIsoClosedBallSphereZero d)).symm ≪≫
    HP.HₚDiskBoundaryPairIso d

end DiskShiftingZero

end TopPair.HomologyPretheory
