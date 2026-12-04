/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.AdjoinCircle
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.ResolveCrossing
public import TauCeti.KnotTheory.PDCode.Reidemeister.Circle

/-!
# Saddle Contractions and Reidemeister I Invariance for Khovanov Homology

This module lifts the circle-level golden identities of
`PaperLib.KnotTheory.Khovanov.Reidemeister.AdjoinCircle` to cube-level natural transformations
and proves homotopy invariance of the unnormalized Khovanov bracket under all four first
Reidemeister moves (positive and negative kinks on an arc or on an isolated circle) over an
arbitrary commutative ring `R`.

## Main definitions

* `PaperLib.KhovanovReidemeister.resolutionEquivCubeNatIso`: natural cube isomorphism
  `D.resolutionCube hD R j ≅ D'.resolutionCube hD' R j` induced by a crossing-preserving
  `ResolutionEquiv`.
* `PaperLib.KhovanovReidemeister.reidemeisterOneBracketHomotopyIsoTrue`,
  `PaperLib.KhovanovReidemeister.reidemeisterOneBracketHomotopyIsoFalse`: homotopy equivalences
  `⟦D.reidemeisterOne h true⟧ʲ ≅ ⟦D⟧ʲ⁺¹` and `⟦D.reidemeisterOne h false⟧ʲ⟦1⟧ ≅ ⟦D⟧ʲ⁻²`.
* `PaperLib.KhovanovReidemeister.adjoinKinkBracketHomotopyIsoTrue`,
  `PaperLib.KhovanovReidemeister.adjoinKinkBracketHomotopyIsoFalse`: homotopy equivalences
  `⟦D.adjoinKink true⟧ʲ ≅ ⟦D.adjoinCircle⟧ʲ⁺¹` and
  `⟦D.adjoinKink false⟧ʲ⟦1⟧ ≅ ⟦D.adjoinCircle⟧ʲ⁻²`.

## Main results

* `PaperLib.KhovanovReidemeister.inclOne_comp_conjugatedSaddle_eq_id`: cube-level merge golden
  identity along a crossing whose `A`-face is `E.adjoinCircle` and `B`-face is `E`.
* `PaperLib.KhovanovReidemeister.conjugatedSaddle_comp_projEps_eq_id`: cube-level split golden
  identity along a crossing whose `A`-face is `E` and `B`-face is `E.adjoinCircle`.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, §5.2.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.1.
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications **16** (2007),
  no. 3, 243–255, Lemma 4.2.
-/

public section

noncomputable section

open CategoryTheory Limits Finset PiTensorProduct DualNumber CochainComplex
open TauCeti TauCeti.Khovanov TauCeti.PDCode

namespace PaperLib.KhovanovReidemeister

universe u

/-! ## Section 1: Cube-level Saddle Golden Identities -/

section SaddleContraction

/-- Helper transporting `ResolutionEquiv.resolutionCubeIso_hom_comp_resolutionCubeι` across
a vertex equality `S.map E.crossingEquiv.toEmbedding = T`. -/
private theorem resolutionCubeIso_hom_comp_eqToHom_comp_ι {n : ℕ} {D D' : PDCode n}
    (E : D.ResolutionEquiv D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) {S T : Finset (Fin n)}
    (hT : S.map E.crossingEquiv.toEmbedding = T)
    (hs : ∀ i, cubeState T (E.crossingEquiv i) = cubeState S i) :
    (E.resolutionCubeIso hD hD' R j S).hom ≫
        eqToHom (congrArg (D'.resolutionCube hD' R j).obj hT) ≫ D'.resolutionCubeι hD' R j T =
      D.resolutionCubeι hD R j S ≫
        ModuleCat.ofHom
          (reindex R (fun _ ↦ R[ε]) (E.smoothingEquiv hs).resolvedCircleCongr).toLinearMap := by
  subst hT
  rw [eqToHom_refl, Category.id_comp, E.resolutionCubeIso_hom_comp_resolutionCubeι]

/-- A `ResolutionEquiv` whose crossing bijection is `Equiv.refl _` induces a natural isomorphism
of resolution cubes `D.resolutionCube hD R j ≅ D'.resolutionCube hD' R j`. -/
def resolutionEquivCubeNatIso {n : ℕ} {D D' : PDCode n} (E : D.ResolutionEquiv D')
    (hE : E.crossingEquiv = Equiv.refl _) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    D.resolutionCube hD R j ≅ D'.resolutionCube hD' R j :=
  NatIso.ofComponents
    (fun S ↦ E.resolutionCubeIso hD hD' R j S ≪≫
      eqToIso (congrArg (D'.resolutionCube hD' R j).obj (by simp [hE])))
    (fun {S T} f ↦ cube_nat_of_covBy R
      (fun U ↦ (E.resolutionCubeIso hD hD' R j U ≪≫
        eqToIso (congrArg (D'.resolutionCube hD' R j).obj (by simp [hE]))).hom)
      (fun {U V} h ↦ by
        obtain ⟨a, ha, rfl⟩ := h.exists_finset_insert
        have hcomp := Functor.isCubeReindexCompatible_iff.mp
          (E.isCubeReindexCompatible hD hD' R j) U a ha
        have hU : U.map E.crossingEquiv.toEmbedding = U := by simp [hE]
        have hV : (insert a U).map E.crossingEquiv.toEmbedding = insert a U := by simp [hE]
        have hnat :
            (D'.resolutionCube hD' R j).map (homOfLE (map_subset_map.2 (U.subset_insert a))) ≫
              eqToHom (congrArg (D'.resolutionCube hD' R j).obj hV) =
            eqToHom (congrArg (D'.resolutionCube hD' R j).obj hU) ≫
              (D'.resolutionCube hD' R j).map (homOfLE (U.subset_insert a)) := by
          rw [← eqToHom_map _ hV, ← eqToHom_map _ hU, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg _ (Subsingleton.elim _ _)
        have hle : homOfLE (covBy_insert ha).le = homOfLE (U.subset_insert a) :=
          Subsingleton.elim _ _
        rw [hle]
        simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
        rw [← hnat, ← Category.assoc, hcomp, Category.assoc]) f)

/-- Action of `resolutionEquivCubeNatIso.hom` on a vertex `S`, read in the ambient
`CircleTensor`. -/
@[simp]
theorem resolutionEquivCubeNatIso_hom_comp_ι {n : ℕ} {D D' : PDCode n}
    (E : D.ResolutionEquiv D') (hE : E.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)
    (S : Finset (Fin n)) (x) :
    D'.resolutionCubeι hD' R j S ((resolutionEquivCubeNatIso E hE hD hD' R j).hom.app S x) =
      reindex R (fun _ ↦ R[ε])
        (E.smoothingEquiv (s := cubeState S) (t := cubeState S)
          (by intro i; simp [hE])).resolvedCircleCongr
        (D.resolutionCubeι hD R j S x) := by
  have h := congrArg (fun φ ↦ φ x)
    (resolutionCubeIso_hom_comp_eqToHom_comp_ι E hD hD' R j (S := S) (T := S) (by simp [hE])
      (by intro i; simp [hE]))
  simpa [resolutionEquivCubeNatIso] using h

/-- Action of `resolutionEquivCubeNatIso.inv` on a vertex `S`, read in the ambient
`CircleTensor`. -/
theorem resolutionEquivCubeNatIso_inv_comp_ι {n : ℕ} {D D' : PDCode n}
    (E : D.ResolutionEquiv D') (hE : E.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)
    (S : Finset (Fin n)) (x) :
    D.resolutionCubeι hD R j S ((resolutionEquivCubeNatIso E hE hD hD' R j).inv.app S x) =
      reindex R (fun _ ↦ R[ε])
        (E.smoothingEquiv (s := cubeState S) (t := cubeState S)
          (by intro i; simp [hE])).resolvedCircleCongr.symm
        (D'.resolutionCubeι hD' R j S x) := by
  apply (reindex R (fun _ ↦ R[ε])
    (E.smoothingEquiv (s := cubeState S) (t := cubeState S)
      (by intro i; simp [hE])).resolvedCircleCongr).injective
  have hhom := resolutionEquivCubeNatIso_hom_comp_ι E hE hD hD' R j S
    ((resolutionEquivCubeNatIso E hE hD hD' R j).inv.app S x)
  rw [← hhom]
  have hcancel :
      (resolutionEquivCubeNatIso E hE hD hD' R j).hom.app S
        ((resolutionEquivCubeNatIso E hE hD hD' R j).inv.app S x) = x := by
    simp
  rw [hcancel, ← reindex_symm, LinearEquiv.apply_symm_apply]

private theorem reindex_trans_apply {α β γ : Type*} {R : Type u} [CommRing R]
    (e₁ : α ≃ β) (e₂ : β ≃ γ) (x : CircleTensor R α) :
    reindex R (fun _ ↦ R[ε]) (e₁.trans e₂) x =
      reindex R (fun _ ↦ R[ε]) e₂ (reindex R (fun _ ↦ R[ε]) e₁ x) := by
  rw [← PiTensorProduct.reindex_trans, LinearEquiv.trans_apply]

/-- On the two faces at `c`, the cube states agree at every crossing `i ≠ c`. -/
theorem cubeState_resolveCrossingVertex_eq_of_ne {n : ℕ} (c : Fin (n + 1)) (b₁ b₂ : Bool)
    (S : Finset (Fin n)) (i : Fin (n + 1)) (hi : i ≠ c) :
    cubeState (resolveCrossingVertex c b₁ S) i =
      cubeState (resolveCrossingVertex c b₂ S) i := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
  simp

/-- On the two faces at `c`, the cube states differ at `c`. -/
theorem cubeState_resolveCrossingVertex_self_ne {n : ℕ} (c : Fin (n + 1)) (b : Bool)
    (S : Finset (Fin n)) :
    cubeState (resolveCrossingVertex c b S) c ≠
      cubeState (resolveCrossingVertex c (!b) S) c := by
  rw [cubeState_resolveCrossingVertex, cubeState_resolveCrossingVertex]
  cases b <;> simp

/-- If the `A`-face of `D` at `c` is equivalent to `E.adjoinCircle` and the `B`-face is
equivalent to `E`, then at every vertex `S`, the `A`-face has 2 circles at `c` (and the `B`-face
has 1 circle at `c`). -/
theorem card_circlesAt_eq_two_of_adjoinCircle_true {n : ℕ} {D : PDCode (n + 1)}
    (c : Fin (n + 1)) {E : PDCode n}
    (eA : E.adjoinCircle.ResolutionEquiv (D.resolveCrossing c true))
    (heA : eA.crossingEquiv = Equiv.refl _)
    (eB : E.ResolutionEquiv (D.resolveCrossing c false))
    (heB : eB.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (S : Finset (Fin n)) :
    #(D.circlesAt (cubeState (resolveCrossingVertex c true S)) c) = 2 := by
  have hst := cubeState_resolveCrossingVertex_eq_of_ne c true false S
  have hc := cubeState_resolveCrossingVertex_self_ne c true S
  have hcardA : Fintype.card (D.ResolvedCircle (cubeState (resolveCrossingVertex c true S))) =
      Fintype.card (E.ResolvedCircle (cubeState S)) + 1 := by
    let eqA := (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm.trans <|
      (eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
        (by intro i; simp [heA])).resolvedCircleCongr.trans
        (D.resolveCrossingCubeCircleEquiv c true S)
    rw [← Fintype.card_congr eqA, Fintype.card_sum, Fintype.card_unit]
  have hcardB : Fintype.card (D.ResolvedCircle (cubeState (resolveCrossingVertex c false S))) =
      Fintype.card (E.ResolvedCircle (cubeState S)) := by
    let eqB := (eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
      (by intro i; simp [heB])).resolvedCircleCongr.trans
      (D.resolveCrossingCubeCircleEquiv c false S)
    exact (Fintype.card_congr eqB).symm
  rcases D.card_resolvedCircle_of_saddle hst hc
      (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) with ⟨h2, _⟩ | ⟨_, hbad⟩
  · exact h2
  · omega

/-- If the `A`-face of `D` at `c` is equivalent to `E` and the `B`-face is equivalent to
`E.adjoinCircle`, then at every vertex `S`, the `B`-face has 2 circles at `c` (and the `A`-face
has 1 circle at `c`). -/
theorem card_circlesAt_eq_two_of_adjoinCircle_false {n : ℕ} {D : PDCode (n + 1)}
    (c : Fin (n + 1)) {E : PDCode n}
    (eA : E.ResolutionEquiv (D.resolveCrossing c true))
    (heA : eA.crossingEquiv = Equiv.refl _)
    (eB : E.adjoinCircle.ResolutionEquiv (D.resolveCrossing c false))
    (heB : eB.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (S : Finset (Fin n)) :
    #(D.circlesAt (cubeState (resolveCrossingVertex c false S)) c) = 2 := by
  have hst := cubeState_resolveCrossingVertex_eq_of_ne c true false S
  have hc := cubeState_resolveCrossingVertex_self_ne c true S
  have hcardA : Fintype.card (D.ResolvedCircle (cubeState (resolveCrossingVertex c true S))) =
      Fintype.card (E.ResolvedCircle (cubeState S)) := by
    let eqA := (eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
      (by intro i; simp [heA])).resolvedCircleCongr.trans
      (D.resolveCrossingCubeCircleEquiv c true S)
    exact (Fintype.card_congr eqA).symm
  have hcardB : Fintype.card (D.ResolvedCircle (cubeState (resolveCrossingVertex c false S))) =
      Fintype.card (E.ResolvedCircle (cubeState S)) + 1 := by
    let eqB := (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm.trans <|
      (eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
        (by intro i; simp [heB])).resolvedCircleCongr.trans
        (D.resolveCrossingCubeCircleEquiv c false S)
    rw [← Fintype.card_congr eqB, Fintype.card_sum, Fintype.card_unit]
  rcases D.card_resolvedCircle_of_saddle hst hc
      (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) with ⟨_, hbad⟩ | ⟨h2, _⟩
  · omega
  · exact h2

/-- **Cube-level Merge Golden Identity**: if the `A`-face of `D` at `c` is equivalent to
`E.adjoinCircle`, the `B`-face is equivalent to `E`, and the saddle merge fixes every circle of
`E`, then including `E` via the `1`-summand followed by the conjugated saddle map is the identity
natural transformation on `E.resolutionCube`. -/
theorem inclOne_comp_conjugatedSaddle_eq_id {n : ℕ} {D : PDCode (n + 1)} (c : Fin (n + 1))
    {E : PDCode n}
    (eA : E.adjoinCircle.ResolutionEquiv (D.resolveCrossing c true))
    (heA : eA.crossingEquiv = Equiv.refl _)
    (eB : E.ResolutionEquiv (D.resolveCrossing c false))
    (heB : eB.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)
    (hfix : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #(D.circlesAt (cubeState (resolveCrossingVertex c false S)) c) = 1),
      D.saddleResolvedCircleMap (cubeState_resolveCrossingVertex_eq_of_ne c true false S) ht
        (D.resolveCrossingCubeCircleEquiv c true S
          ((eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heA])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        D.resolveCrossingCubeCircleEquiv c false S
          ((eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heB])).resolvedCircleCongr C)) :
    adjoinCircleInclOneNat E hE R j ≫
      (resolutionEquivCubeNatIso eA heA ((isPlanar_adjoinCircle E).mpr hE)
        (hD.resolveCrossing _ c true) R j).hom ≫
      D.resolveCrossingSaddle c hD R j ≫
      (resolutionEquivCubeNatIso eB heB hE (hD.resolveCrossing _ c false) R (j - 1)).inv =
    𝟙 (E.resolutionCube hE R (j - 1)) := by
  ext S x
  apply E.resolutionCubeι_injective hE R (j - 1) S
  have hst := cubeState_resolveCrossingVertex_eq_of_ne c true false S
  have hc := cubeState_resolveCrossingVertex_self_ne c true S
  have h2 := card_circlesAt_eq_two_of_adjoinCircle_true c eA heA eB heB hD S
  have h1 : #(D.circlesAt (cubeState (resolveCrossingVertex c false S)) c) = 1 :=
    D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc h2
  let eqA : E.ResolvedCircle (cubeState S) ⊕ Unit ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c true S)) :=
    (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm.trans <|
      (eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
        (by intro i; simp [heA])).resolvedCircleCongr.trans
        (D.resolveCrossingCubeCircleEquiv c true S)
  let eqB : E.ResolvedCircle (cubeState S) ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c false S)) :=
    (eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
      (by intro i; simp [heB])).resolvedCircleCongr.trans
      (D.resolveCrossingCubeCircleEquiv c false S)
  apply (reindex R (fun _ ↦ R[ε]) eqB).injective
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]
  rw [resolutionEquivCubeNatIso_inv_comp_ι eB heB hE (hD.resolveCrossing _ c false) R (j - 1) S]
  have heqB_lhs :
      reindex R (fun _ ↦ R[ε]) eqB
        (reindex R (fun _ ↦ R[ε])
          (eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heB])).resolvedCircleCongr.symm
          ((D.resolveCrossing c false).resolutionCubeι (hD.resolveCrossing _ c false) R (j - 1) S
            ((D.resolveCrossingSaddle c hD R j).app S
              ((resolutionEquivCubeNatIso eA heA ((isPlanar_adjoinCircle E).mpr hE)
                (hD.resolveCrossing _ c true) R j).hom.app S
                ((adjoinCircleInclOneNat E hE R j).app S x))))) =
      reindex R (fun _ ↦ R[ε]) (D.resolveCrossingCubeCircleEquiv c false S)
        ((D.resolveCrossing c false).resolutionCubeι (hD.resolveCrossing _ c false) R (j - 1) S
          ((D.resolveCrossingSaddle c hD R j).app S
            ((resolutionEquivCubeNatIso eA heA ((isPlanar_adjoinCircle E).mpr hE)
              (hD.resolveCrossing _ c true) R j).hom.app S
              ((adjoinCircleInclOneNat E hE R j).app S x)))) := by
    simp only [eqB, reindex_trans_apply, ← reindex_symm, LinearEquiv.apply_symm_apply]
  rw [heqB_lhs]
  have hsad := congrArg (fun φ ↦ φ
    ((resolutionEquivCubeNatIso eA heA ((isPlanar_adjoinCircle E).mpr hE)
      (hD.resolveCrossing _ c true) R j).hom.app S ((adjoinCircleInclOneNat E hE R j).app S x)))
    (D.resolveCrossingSaddle_app_comp_resolutionCubeι c hD R j S hst hc (Or.inl h2))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe] at hsad
  rw [hsad, resolutionEquivCubeNatIso_hom_comp_ι, adjoinCircleInclOneNat_app_comp_resolutionCubeι]
  rw [D.resolutionEdgeMap_eq_resolutionMergeMap hst hc (Or.inl h2) R h2, resolutionMergeMap_def]
  have htrans :
      reindex R (fun _ ↦ R[ε]) (D.resolveCrossingCubeCircleEquiv c true S)
        (reindex R (fun _ ↦ R[ε])
          (eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heA])).resolvedCircleCongr
          (reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm
            (inclOneLinear R (E.ResolvedCircle (cubeState S))
              (E.resolutionCubeι hE R (j - 1) S x)))) =
      reindex R (fun _ ↦ R[ε]) eqA
        (inclOneLinear R (E.ResolvedCircle (cubeState S))
          (E.resolutionCubeι hE R (j - 1) S x)) := by
    simp only [eqA, reindex_trans_apply]
  rw [htrans]
  let f : E.ResolvedCircle (cubeState S) ⊕ Unit → E.ResolvedCircle (cubeState S) :=
    fun u ↦ eqB.symm (D.saddleResolvedCircleMap hst h1 (eqA u))
  have hcomm :
      eqB ∘ f = D.saddleResolvedCircleMap hst h1 ∘ eqA := by
    funext u; simp [f]
  have hmul := reindex_fiberwiseMul eqA eqB hcomm
    (inclOneLinear R (E.ResolvedCircle (cubeState S)) (E.resolutionCubeι hE R (j - 1) S x))
  rw [AlgHom.toLinearMap_apply, ← hmul]
  congr 1
  have hfi : ∀ C, f (.inl C) = C := by
    intro C
    simp only [f]
    exact eqB.symm_apply_eq.mpr (hfix S C h1)
  have hgold := LinearMap.congr_fun (fiberwiseMul_comp_inclOneLinear R f hfi)
    (E.resolutionCubeι hE R (j - 1) S x)
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] using hgold

/-- **Cube-level Split Golden Identity**: if the `A`-face of `D` at `c` is equivalent to `E`,
the `B`-face is equivalent to `E.adjoinCircle`, and the saddle correspondence from the `B`-face
to the `A`-face fixes every circle of `E`, then the conjugated saddle map followed by projection
onto the `X`-summand is the identity natural transformation on `E.resolutionCube`. -/
theorem conjugatedSaddle_comp_projEps_eq_id {n : ℕ} {D : PDCode (n + 1)} (c : Fin (n + 1))
    {E : PDCode n}
    (eA : E.ResolutionEquiv (D.resolveCrossing c true))
    (heA : eA.crossingEquiv = Equiv.refl _)
    (eB : E.adjoinCircle.ResolutionEquiv (D.resolveCrossing c false))
    (heB : eB.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)
    (hfix : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #(D.circlesAt (cubeState (resolveCrossingVertex c true S)) c) = 1),
      D.saddleResolvedCircleMap (cubeState_resolveCrossingVertex_eq_of_ne c false true S) ht
        (D.resolveCrossingCubeCircleEquiv c false S
          ((eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heB])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        D.resolveCrossingCubeCircleEquiv c true S
          ((eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heA])).resolvedCircleCongr C)) :
    (resolutionEquivCubeNatIso eA heA hE (hD.resolveCrossing _ c true) R j).hom ≫
      D.resolveCrossingSaddle c hD R j ≫
      (resolutionEquivCubeNatIso eB heB ((isPlanar_adjoinCircle E).mpr hE)
        (hD.resolveCrossing _ c false) R (j - 1)).inv ≫
      adjoinCircleProjEpsNat E hE R (j - 1) ≫
      eqToHom (by rw [sub_add_cancel]) =
    𝟙 (E.resolutionCube hE R j) := by
  ext S x
  apply E.resolutionCubeι_injective hE R j S
  have hst := cubeState_resolveCrossingVertex_eq_of_ne c true false S
  have hts := cubeState_resolveCrossingVertex_eq_of_ne c false true S
  have hc := cubeState_resolveCrossingVertex_self_ne c true S
  have h2 := card_circlesAt_eq_two_of_adjoinCircle_false c eA heA eB heB hD S
  have h1 : #(D.circlesAt (cubeState (resolveCrossingVertex c true S)) c) = 1 :=
    D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm h2
  let eqA : E.ResolvedCircle (cubeState S) ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c true S)) :=
    (eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
      (by intro i; simp [heA])).resolvedCircleCongr.trans
      (D.resolveCrossingCubeCircleEquiv c true S)
  let eqB : E.ResolvedCircle (cubeState S) ⊕ Unit ≃
      D.ResolvedCircle (cubeState (resolveCrossingVertex c false S)) :=
    (adjoinCircleResolvedCircleEquiv E (cubeState S)).symm.trans <|
      (eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
        (by intro i; simp [heB])).resolvedCircleCongr.trans
        (D.resolveCrossingCubeCircleEquiv c false S)
  have heqToHom : ∀ (j' : ℤ) (hj : j' = j) (y : (E.resolutionCube hE R j').obj S),
      E.resolutionCubeι hE R j S
        ((eqToHom (by rw [hj]) : E.resolutionCube hE R j' ⟶ E.resolutionCube hE R j).app S y) =
      E.resolutionCubeι hE R j' S y := by
    rintro _ rfl y; simp
  simp only [NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]
  rw [heqToHom (j - 1 + 1) (sub_add_cancel j 1), adjoinCircleProjEpsNat_app_comp_resolutionCubeι,
    resolutionEquivCubeNatIso_inv_comp_ι eB heB ((isPlanar_adjoinCircle E).mpr hE)
      (hD.resolveCrossing _ c false) R (j - 1) S]
  have heqB_lhs :
      reindex R (fun _ ↦ R[ε]) (adjoinCircleResolvedCircleEquiv E (cubeState S))
        (reindex R (fun _ ↦ R[ε])
          (eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heB])).resolvedCircleCongr.symm
          ((D.resolveCrossing c false).resolutionCubeι (hD.resolveCrossing _ c false) R (j - 1) S
            ((D.resolveCrossingSaddle c hD R j).app S
              ((resolutionEquivCubeNatIso eA heA hE
                (hD.resolveCrossing _ c true) R j).hom.app S x)))) =
      reindex R (fun _ ↦ R[ε]) eqB.symm
        (reindex R (fun _ ↦ R[ε]) (D.resolveCrossingCubeCircleEquiv c false S)
          ((D.resolveCrossing c false).resolutionCubeι (hD.resolveCrossing _ c false) R (j - 1) S
            ((D.resolveCrossingSaddle c hD R j).app S
              ((resolutionEquivCubeNatIso eA heA hE
                (hD.resolveCrossing _ c true) R j).hom.app S x)))) := by
    simp only [eqB, Equiv.symm_trans, Equiv.symm_symm, reindex_trans_apply, ← reindex_symm,
      LinearEquiv.symm_apply_apply]
  rw [heqB_lhs]
  have hsad := congrArg (fun φ ↦ φ
    ((resolutionEquivCubeNatIso eA heA hE (hD.resolveCrossing _ c true) R j).hom.app S x))
    (D.resolveCrossingSaddle_app_comp_resolutionCubeι c hD R j S hst hc (Or.inr h2))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe] at hsad
  rw [hsad, resolutionEquivCubeNatIso_hom_comp_ι]
  rw [D.resolutionEdgeMap_eq_resolutionSplitMap hst hc (Or.inr h2) R h2, resolutionSplitMap_def]
  have htransA :
      reindex R (fun _ ↦ R[ε]) (D.resolveCrossingCubeCircleEquiv c true S)
        (reindex R (fun _ ↦ R[ε])
          (eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heA])).resolvedCircleCongr
          (E.resolutionCubeι hE R j S x)) =
      reindex R (fun _ ↦ R[ε]) eqA (E.resolutionCubeι hE R j S x) := by
    simp only [eqA, reindex_trans_apply]
  rw [htransA]
  let f : E.ResolvedCircle (cubeState S) ⊕ Unit → E.ResolvedCircle (cubeState S) :=
    fun u ↦ eqA.symm (D.saddleResolvedCircleMap hts h1 (eqB u))
  have hcomm :
      eqA ∘ f = D.saddleResolvedCircleMap hts h1 ∘ eqB := by
    funext u; simp [f]
  have hsplit := reindex_fiberwiseSplit (R := R) eqB eqA hcomm
    (E.resolutionCubeι hE R j S x)
  have hsplit' :
      reindex R (fun _ ↦ R[ε]) eqB.symm
        (fiberwiseSplit (R := R) (D.saddleResolvedCircleMap hts h1)
          (reindex R (fun _ ↦ R[ε]) eqA (E.resolutionCubeι hE R j S x))) =
      fiberwiseSplit (R := R) f (E.resolutionCubeι hE R j S x) := by
    rw [← hsplit, ← reindex_symm, LinearEquiv.symm_apply_apply]
  rw [hsplit']
  have hfi : ∀ C, f (.inl C) = C := by
    intro C
    simp only [f]
    exact eqA.symm_apply_eq.mpr (hfix S C h1)
  have hgold := LinearMap.congr_fun (projEpsLinear_comp_fiberwiseSplit R f hfi)
    (E.resolutionCubeι hE R j S x)
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hgold

private theorem cubeComplexMap_eqToHom {n : ℕ} (E : PDCode n) (hE : E.IsPlanar)
    (R : Type u) [CommRing R] {j₁ j₂ : ℤ} (h : j₁ = j₂) :
    NatTrans.cubeComplexMap
        (eqToHom (congrArg (E.resolutionCube hE R) h)) =
      eqToHom (congrArg (fun k ↦ (E.resolutionCube hE R k).cubeComplex) h) := by
  subst h
  simp [NatTrans.cubeComplexMap_id]

/-- **General Merge Contraction on Unnormalized Brackets**: if the `A`-face of `D` at `c` is
equivalent to `E.adjoinCircle`, the `B`-face is equivalent to `E`, and the saddle merge fixes
every circle of `E`, then `⟦D⟧ʲ ≅ ⟦E⟧ʲ⁺¹` in the homotopy category. -/
def bracketHomotopyIsoOfMergeContract {n : ℕ} {D : PDCode (n + 1)} (c : Fin (n + 1))
    {E : PDCode n}
    (eA : E.adjoinCircle.ResolutionEquiv (D.resolveCrossing c true))
    (heA : eA.crossingEquiv = Equiv.refl _)
    (eB : E.ResolutionEquiv (D.resolveCrossing c false))
    (heB : eB.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)
    (hfix : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #(D.circlesAt (cubeState (resolveCrossingVertex c false S)) c) = 1),
      D.saddleResolvedCircleMap (cubeState_resolveCrossingVertex_eq_of_ne c true false S) ht
        (D.resolveCrossingCubeCircleEquiv c true S
          ((eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heA])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        D.resolveCrossingCubeCircleEquiv c false S
          ((eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heB])).resolvedCircleCongr C)) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.khovanovBracket hD R j) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (E.khovanovBracket hE R (j + 1)) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  let e1 : (E.resolutionCube hE R (j - 1)).cubeComplex ⊞
      (E.resolutionCube hE R (j + 1)).cubeComplex ≅
      ((D.resolveCrossing c true).resolutionCube (hD.resolveCrossing _ c true) R j).cubeComplex :=
    (adjoinCircleCubeComplexIsoSwap E hE R j).symm ≪≫
      (cubeComplexFunctor _ _).mapIso
        (resolutionEquivCubeNatIso eA heA ((isPlanar_adjoinCircle E).mpr hE)
          (hD.resolveCrossing _ c true) R j)
  let e2 : ((D.resolveCrossing c false).resolutionCube
      (hD.resolveCrossing _ c false) R (j - 1)).cubeComplex ≅
      (E.resolutionCube hE R (j - 1)).cubeComplex :=
    (cubeComplexFunctor _ _).mapIso
      (resolutionEquivCubeNatIso eB heB hE (hD.resolveCrossing _ c false) R (j - 1)).symm
  let φ : (E.resolutionCube hE R (j - 1)).cubeComplex ⊞
      (E.resolutionCube hE R (j + 1)).cubeComplex ⟶
      (E.resolutionCube hE R (j - 1)).cubeComplex :=
    e1.hom ≫ NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j) ≫ e2.hom
  have hsplit : biprod.inl ≫ φ = 𝟙 _ := by
    have hnat := inclOne_comp_conjugatedSaddle_eq_id c eA heA eB heB hD hE R j hfix
    have hmap := congrArg NatTrans.cubeComplexMap hnat
    rw [NatTrans.cubeComplexMap_id] at hmap
    simp only [φ, e1, e2, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      cubeComplexFunctor, ← Category.assoc]
    rw [biprod_inl_adjoinCircleCubeComplexIsoSwap_inv]
    simpa only [Category.assoc, ← NatTrans.cubeComplexMap_comp] using hmap
  have hiso : IsIso (biprod.inl ≫ φ) := by rw [hsplit]; infer_instance
  have hcone_iso :
      mappingCone (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j)) ≅
        mappingCone φ :=
    mappingCone.mapIso e1.symm e2 (by simp [φ])
  let hshift_iso :
      Q.obj ((D.khovanovBracket hD R j)⟦(1 : ℤ)⟧) ≅
        Q.obj ((E.khovanovBracket hE R (j + 1))⟦(1 : ℤ)⟧) :=
    Q.mapIso (D.khovanovBracketMappingConeIso c hD R j).symm ≪≫
      Q.mapIso hcone_iso ≪≫
      HomotopyCategory.isoOfHomotopyEquiv
        (@mappingConeSplitEpiHomotopyEquiv _ _ _ _ _ _ _ φ hiso) ≪≫
      Q.mapIso ((CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso
        (eqToIso (E.khovanovBracket_apply hE R (j + 1)).symm))
  exact unshiftHomotopyIso 1 hshift_iso

/-- **General Split Contraction on Unnormalized Brackets**: if the `A`-face of `D` at `c` is
equivalent to `E`, the `B`-face is equivalent to `E.adjoinCircle`, and the saddle correspondence
from the `B`-face to the `A`-face fixes every circle of `E`, then `⟦D⟧ʲ⟦1⟧ ≅ ⟦E⟧ʲ⁻²` in the
homotopy category. -/
def bracketHomotopyIsoOfSplitContract {n : ℕ} {D : PDCode (n + 1)} (c : Fin (n + 1))
    {E : PDCode n}
    (eA : E.ResolutionEquiv (D.resolveCrossing c true))
    (heA : eA.crossingEquiv = Equiv.refl _)
    (eB : E.adjoinCircle.ResolutionEquiv (D.resolveCrossing c false))
    (heB : eB.crossingEquiv = Equiv.refl _)
    (hD : D.IsPlanar) (hE : E.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)
    (hfix : ∀ (S : Finset (Fin n)) (C : E.ResolvedCircle (cubeState S))
      (ht : #(D.circlesAt (cubeState (resolveCrossingVertex c true S)) c) = 1),
      D.saddleResolvedCircleMap (cubeState_resolveCrossingVertex_eq_of_ne c false true S) ht
        (D.resolveCrossingCubeCircleEquiv c false S
          ((eB.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heB])).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv E (cubeState S)).symm (.inl C)))) =
        D.resolveCrossingCubeCircleEquiv c true S
          ((eA.smoothingEquiv (s := cubeState S) (t := cubeState S)
            (by intro i; simp [heA])).resolvedCircleCongr C)) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        ((D.khovanovBracket hD R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (E.khovanovBracket hE R (j - 2)) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)
  have hj1 : j - 1 + 1 = j := sub_add_cancel j 1
  have hj2 : j - 1 - 1 = j - 2 := by omega
  let e1 : (E.resolutionCube hE R j).cubeComplex ≅
      ((D.resolveCrossing c true).resolutionCube (hD.resolveCrossing _ c true) R j).cubeComplex :=
    (cubeComplexFunctor _ _).mapIso
      (resolutionEquivCubeNatIso eA heA hE (hD.resolveCrossing _ c true) R j)
  let e2 : ((D.resolveCrossing c false).resolutionCube
      (hD.resolveCrossing _ c false) R (j - 1)).cubeComplex ≅
      (E.resolutionCube hE R j).cubeComplex ⊞ (E.resolutionCube hE R (j - 2)).cubeComplex :=
    (cubeComplexFunctor _ _).mapIso
      (resolutionEquivCubeNatIso eB heB ((isPlanar_adjoinCircle E).mpr hE)
        (hD.resolveCrossing _ c false) R (j - 1)).symm ≪≫
      adjoinCircleCubeComplexIso E hE R (j - 1) ≪≫
      biprod.mapIso
        (eqToIso (congrArg (fun k ↦ (E.resolutionCube hE R k).cubeComplex) hj1))
        (eqToIso (congrArg (fun k ↦ (E.resolutionCube hE R k).cubeComplex) hj2))
  let φ : (E.resolutionCube hE R j).cubeComplex ⟶
      (E.resolutionCube hE R j).cubeComplex ⊞ (E.resolutionCube hE R (j - 2)).cubeComplex :=
    e1.hom ≫ NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j) ≫ e2.hom
  have hsplit : φ ≫ biprod.fst = 𝟙 _ := by
    have hnat := conjugatedSaddle_comp_projEps_eq_id c eA heA eB heB hD hE R j hfix
    have hmap := congrArg NatTrans.cubeComplexMap hnat
    rw [NatTrans.cubeComplexMap_id] at hmap
    simp only [φ, e1, e2, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      cubeComplexFunctor, Category.assoc, biprod.mapIso_hom, biprod.map_fst, eqToIso.hom]
    rw [← Category.assoc (adjoinCircleCubeComplexIso E hE R (j - 1)).hom biprod.fst,
      adjoinCircleCubeComplexIso_hom_fst, ← cubeComplexMap_eqToHom E hE R hj1]
    simpa only [← NatTrans.cubeComplexMap_comp, Category.assoc] using hmap
  have hiso : IsIso (φ ≫ biprod.fst) := by rw [hsplit]; infer_instance
  have hcone_iso :
      mappingCone (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j)) ≅
        mappingCone φ :=
    mappingCone.mapIso e1.symm e2 (by simp [φ])
  exact Q.mapIso (D.khovanovBracketMappingConeIso c hD R j).symm ≪≫
    Q.mapIso hcone_iso ≪≫
    HomotopyCategory.isoOfHomotopyEquiv (@mappingConeSplitMonoHomotopyEquiv _ _ _ _ _ _ _ φ hiso) ≪≫
    Q.mapIso (eqToIso (E.khovanovBracket_apply hE R (j - 2)).symm)

end SaddleContraction

/-! ## Section 2: Reidemeister I Homotopy Equivalences -/

section MoveOne

/-- For `D.reidemeisterOne h b`, the saddle map at the kink crossing `Fin.last n` from the
two-circle smoothing `b` to the one-circle smoothing `!b` fixes every circle of `D`. -/
private theorem reidemeisterOne_saddle_fix {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool)
    (S : Finset (Fin n)) (C : D.ResolvedCircle (cubeState S))
    (ht : #((D.reidemeisterOne h b).circlesAt
      (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) (Fin.last n)) = 1) :
    (D.reidemeisterOne h b).saddleResolvedCircleMap
        (cubeState_resolveCrossingVertex_eq_of_ne (Fin.last n) b (!b) S) ht
        ((D.reidemeisterOne h b).resolveCrossingCubeCircleEquiv (Fin.last n) b S
          (((ResolutionEquiv.resolveCrossingReidemeisterOneSelf D h b).smoothingEquiv
            (s := cubeState S) (t := cubeState S) (by intro i; simp)).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv D (cubeState S)).symm (.inl C)))) =
      (D.reidemeisterOne h b).resolveCrossingCubeCircleEquiv (Fin.last n) (!b) S
        (((ResolutionEquiv.resolveCrossingReidemeisterOneNot D h b).smoothingEquiv
          (s := cubeState S) (t := cubeState S) (by intro i; simp)).resolvedCircleCongr C) := by
  rcases C with C | i
  · induction C using Quotient.ind with
    | _ x =>
      obtain ⟨y, hy⟩ := D.halfEdge.surjective x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
      subst hy
      simp only [adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk,
        SmoothingEquiv.resolvedCircleCongr_inl, SmoothingEquiv.crossingCircleCongr_mk,
        ResolutionEquiv.smoothingEquiv_halfEdgeEquiv,
        ResolutionEquiv.resolveCrossingReidemeisterOneSelf_halfEdgeEquiv,
        ResolutionEquiv.resolveCrossingReidemeisterOneNot_halfEdgeEquiv,
        Equiv.symm_apply_apply, resolveCrossingCubeCircleEquiv_inl_mk,
        saddleResolvedCircleMap_inl, saddleCircleMap_mk]
  · simp only [adjoinCircleResolvedCircleEquiv_symm_inl_inr,
      SmoothingEquiv.resolvedCircleCongr_inr, ResolutionEquiv.smoothingEquiv_crossinglessEquiv]
    have hval1 :
        ((ResolutionEquiv.resolveCrossingReidemeisterOneSelf D h b).crossinglessEquiv
          ((finCongr D.adjoinCircle_crossinglessComponentCount).symm i.castSucc)) =
        (Fin.castAdd ((D.reidemeisterOne h b).detachedCircleCount (Fin.last n) b)
          (i.cast (D.reidemeisterOne_crossinglessComponentCount h b).symm)).cast
          ((D.reidemeisterOne h b).resolveCrossing_crossinglessComponentCount
            (Fin.last n) b).symm := by
      ext; simp
    have hval2 :
        ((ResolutionEquiv.resolveCrossingReidemeisterOneNot D h b).crossinglessEquiv i) =
        (Fin.castAdd ((D.reidemeisterOne h b).detachedCircleCount (Fin.last n) (!b))
          (i.cast (D.reidemeisterOne_crossinglessComponentCount h b).symm)).cast
          ((D.reidemeisterOne h b).resolveCrossing_crossinglessComponentCount
            (Fin.last n) (!b)).symm := by
      ext; simp
    rw [hval1, hval2, resolveCrossingCubeCircleEquiv_inr_castAdd,
      resolveCrossingCubeCircleEquiv_inr_castAdd, saddleResolvedCircleMap_inr]

/-- For `D.adjoinKink b`, the saddle map at the kink crossing `Fin.last n` from the two-circle
smoothing `b` to the one-circle smoothing `!b` fixes every circle of `D.adjoinCircle`. -/
private theorem adjoinKink_saddle_fix {n : ℕ} (D : PDCode n) (b : Bool)
    (S : Finset (Fin n)) (C : D.adjoinCircle.ResolvedCircle (cubeState S))
    (ht : #((D.adjoinKink b).circlesAt
      (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) (Fin.last n)) = 1) :
    (D.adjoinKink b).saddleResolvedCircleMap
        (cubeState_resolveCrossingVertex_eq_of_ne (Fin.last n) b (!b) S) ht
        ((D.adjoinKink b).resolveCrossingCubeCircleEquiv (Fin.last n) b S
          (((ResolutionEquiv.resolveCrossingAdjoinKinkSelf D b).smoothingEquiv
            (s := cubeState S) (t := cubeState S) (by intro i; simp)).resolvedCircleCongr
            ((adjoinCircleResolvedCircleEquiv D.adjoinCircle (cubeState S)).symm (.inl C)))) =
      (D.adjoinKink b).resolveCrossingCubeCircleEquiv (Fin.last n) (!b) S
        (((ResolutionEquiv.resolveCrossingAdjoinKinkNot D b).smoothingEquiv
          (s := cubeState S) (t := cubeState S) (by intro i; simp)).resolvedCircleCongr C) := by
  rcases C with C | i
  · induction C using Quotient.ind with
    | _ x =>
      obtain ⟨y, hy⟩ := D.halfEdge.surjective x
      obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
      subst hy
      simp only [adjoinCircleResolvedCircleEquiv_symm_inl_inl_mk,
        SmoothingEquiv.resolvedCircleCongr_inl, SmoothingEquiv.crossingCircleCongr_mk,
        ResolutionEquiv.smoothingEquiv_halfEdgeEquiv,
        ResolutionEquiv.resolveCrossingAdjoinKinkSelf_halfEdgeEquiv,
        ResolutionEquiv.resolveCrossingAdjoinKinkNot_halfEdgeEquiv,
        Equiv.symm_apply_apply, resolveCrossingCubeCircleEquiv_inl_mk,
        saddleResolvedCircleMap_inl, saddleCircleMap_mk]
  · simp only [adjoinCircleResolvedCircleEquiv_symm_inl_inr,
      SmoothingEquiv.resolvedCircleCongr_inr, ResolutionEquiv.smoothingEquiv_crossinglessEquiv]
    by_cases hi : (i : ℕ) < D.crossinglessComponentCount
    · let i0 : Fin (D.adjoinKink b).crossinglessComponentCount :=
        ⟨i.val, by rw [adjoinKink_crossinglessComponentCount]; exact hi⟩
      have hval1 :
          ((ResolutionEquiv.resolveCrossingAdjoinKinkSelf D b).crossinglessEquiv
            ((finCongr D.adjoinCircle.adjoinCircle_crossinglessComponentCount).symm i.castSucc)) =
          (Fin.castAdd ((D.adjoinKink b).detachedCircleCount (Fin.last n) b) i0).cast
            ((D.adjoinKink b).resolveCrossing_crossinglessComponentCount (Fin.last n) b).symm := by
        ext; simp [i0]
      have hval2 :
          ((ResolutionEquiv.resolveCrossingAdjoinKinkNot D b).crossinglessEquiv i) =
          (Fin.castAdd ((D.adjoinKink b).detachedCircleCount (Fin.last n) (!b)) i0).cast
            ((D.adjoinKink b).resolveCrossing_crossinglessComponentCount
              (Fin.last n) (!b)).symm := by
        ext; simp [i0]
      rw [hval1, hval2, resolveCrossingCubeCircleEquiv_inr_castAdd,
        resolveCrossingCubeCircleEquiv_inr_castAdd, saddleResolvedCircleMap_inr]
    · have hi_eq : (i : ℕ) = D.crossinglessComponentCount := by
        have hlt : (i : ℕ) < D.crossinglessComponentCount + 1 :=
          D.adjoinCircle_crossinglessComponentCount ▸ i.isLt
        omega
      let j1 : Fin ((D.adjoinKink b).detachedCircleCount (Fin.last n) b) :=
        ⟨0, by simp [detachedCircleCount_adjoinKink_last]⟩
      let j2 : Fin ((D.adjoinKink b).detachedCircleCount (Fin.last n) (!b)) :=
        ⟨0, by simp [detachedCircleCount_adjoinKink_last]⟩
      have hval1 :
          ((ResolutionEquiv.resolveCrossingAdjoinKinkSelf D b).crossinglessEquiv
            ((finCongr D.adjoinCircle.adjoinCircle_crossinglessComponentCount).symm i.castSucc)) =
          (Fin.natAdd (D.adjoinKink b).crossinglessComponentCount j1).cast
            ((D.adjoinKink b).resolveCrossing_crossinglessComponentCount (Fin.last n) b).symm := by
        ext; simp [j1, hi_eq]
      have hval2 :
          ((ResolutionEquiv.resolveCrossingAdjoinKinkNot D b).crossinglessEquiv i) =
          (Fin.natAdd (D.adjoinKink b).crossinglessComponentCount j2).cast
            ((D.adjoinKink b).resolveCrossing_crossinglessComponentCount
              (Fin.last n) (!b)).symm := by
        ext; simp [j2, hi_eq]
      rw [hval1, hval2, resolveCrossingCubeCircleEquiv_inr_natAdd,
        resolveCrossingCubeCircleEquiv_inr_natAdd, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
      congr 1
      -- Both slots of `Fin.last n` belong to the unique circle of `circlesAt` in state `!b`.
      exact Finset.card_le_one.mp (by omega : #((D.adjoinKink b).circlesAt
          (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) (Fin.last n)) ≤ 1)
        _ ((D.adjoinKink b).mk_crossing_mem_circlesAt _ _ _)
        _ ((D.adjoinKink b).mk_crossing_mem_circlesAt _ _ _)

/-- **Reidemeister I Homotopy Equivalence (`b = true`, kink on an arc)**:
`⟦D.reidemeisterOne h true⟧ʲ ≅ ⟦D⟧ʲ⁺¹` in the homotopy category. -/
def reidemeisterOneBracketHomotopyIsoTrue {n : ℕ} (D : PDCode n) (h : Fin (4 * n))
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        ((D.reidemeisterOne h true).khovanovBracket
          ((D.isPlanar_reidemeisterOne h true).mpr hD) R j) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.khovanovBracket hD R (j + 1)) :=
  bracketHomotopyIsoOfMergeContract (Fin.last n)
    (ResolutionEquiv.resolveCrossingReidemeisterOneSelf D h true)
    (ResolutionEquiv.resolveCrossingReidemeisterOneSelf_crossingEquiv D h true)
    (ResolutionEquiv.resolveCrossingReidemeisterOneNot D h true)
    (ResolutionEquiv.resolveCrossingReidemeisterOneNot_crossingEquiv D h true)
    ((D.isPlanar_reidemeisterOne h true).mpr hD) hD R j
    (fun S C ht ↦ reidemeisterOne_saddle_fix D h true S C ht)

/-- **Reidemeister I Homotopy Equivalence (`b = false`, kink on an arc)**:
`⟦D.reidemeisterOne h false⟧ʲ⟦1⟧ ≅ ⟦D⟧ʲ⁻²` in the homotopy category. -/
def reidemeisterOneBracketHomotopyIsoFalse {n : ℕ} (D : PDCode n) (h : Fin (4 * n))
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (((D.reidemeisterOne h false).khovanovBracket
          ((D.isPlanar_reidemeisterOne h false).mpr hD) R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.khovanovBracket hD R (j - 2)) :=
  bracketHomotopyIsoOfSplitContract (Fin.last n)
    (ResolutionEquiv.resolveCrossingReidemeisterOneNot D h false)
    (ResolutionEquiv.resolveCrossingReidemeisterOneNot_crossingEquiv D h false)
    (ResolutionEquiv.resolveCrossingReidemeisterOneSelf D h false)
    (ResolutionEquiv.resolveCrossingReidemeisterOneSelf_crossingEquiv D h false)
    ((D.isPlanar_reidemeisterOne h false).mpr hD) hD R j
    (fun S C ht ↦ reidemeisterOne_saddle_fix D h false S C ht)

/-- **Reidemeister I Homotopy Equivalence (`b = true`, isolated kink)**:
`⟦D.adjoinKink true⟧ʲ ≅ ⟦D.adjoinCircle⟧ʲ⁺¹` in the homotopy category. -/
def adjoinKinkBracketHomotopyIsoTrue {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        ((D.adjoinKink true).khovanovBracket ((isPlanar_adjoinKink_iff D true).mpr hD) R j) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.adjoinCircle.khovanovBracket ((isPlanar_adjoinCircle D).mpr hD) R (j + 1)) :=
  bracketHomotopyIsoOfMergeContract (Fin.last n)
    (ResolutionEquiv.resolveCrossingAdjoinKinkSelf D true)
    (ResolutionEquiv.resolveCrossingAdjoinKinkSelf_crossingEquiv D true)
    (ResolutionEquiv.resolveCrossingAdjoinKinkNot D true)
    (ResolutionEquiv.resolveCrossingAdjoinKinkNot_crossingEquiv D true)
    ((isPlanar_adjoinKink_iff D true).mpr hD) ((isPlanar_adjoinCircle D).mpr hD) R j
    (fun S C ht ↦ adjoinKink_saddle_fix D true S C ht)

/-- **Reidemeister I Homotopy Equivalence (`b = false`, isolated kink)**:
`⟦D.adjoinKink false⟧ʲ⟦1⟧ ≅ ⟦D.adjoinCircle⟧ʲ⁻²` in the homotopy category. -/
def adjoinKinkBracketHomotopyIsoFalse {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (((D.adjoinKink false).khovanovBracket
          ((isPlanar_adjoinKink_iff D false).mpr hD) R j)⟦(1 : ℤ)⟧) ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (D.adjoinCircle.khovanovBracket ((isPlanar_adjoinCircle D).mpr hD) R (j - 2)) :=
  bracketHomotopyIsoOfSplitContract (Fin.last n)
    (ResolutionEquiv.resolveCrossingAdjoinKinkNot D false)
    (ResolutionEquiv.resolveCrossingAdjoinKinkNot_crossingEquiv D false)
    (ResolutionEquiv.resolveCrossingAdjoinKinkSelf D false)
    (ResolutionEquiv.resolveCrossingAdjoinKinkSelf_crossingEquiv D false)
    ((isPlanar_adjoinKink_iff D false).mpr hD) ((isPlanar_adjoinCircle D).mpr hD) R j
    (fun S C ht ↦ adjoinKink_saddle_fix D false S C ht)

end MoveOne

end PaperLib.KhovanovReidemeister
