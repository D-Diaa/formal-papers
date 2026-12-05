module

public import PaperLib.KnotTheory.Khovanov.CircleSplitting
public import PaperLib.KnotTheory.Khovanov.Reduced
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts

import PaperLib.KnotTheory.Khovanov.OrientationTransport
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod

/-!
# Adjoining Disjoint Crossing-Free Circles, Tensor Biproduct Splitting, and Marked Recovery

Adjoining an oriented crossing-free circle `U_o` to a planar diagram `D` appends an isolated
resolved circle `c_*` at every smoothing vertex `S` without changing crossings, arcs, signs, or
writhe. Partitioning enhanced-state labellings by `1` (degree `+1`) vs `X` (degree `-1`) on `c_*`
splits the resolution cube, unnormalized Khovanov bracket, normalized Khovanov complex, and
Khovanov cohomology canonically as a binary biproduct of `j - 1` and `j + 1` quantum shifts of `D`.
Placing the diagram mark on `c_*` recovers the unreduced complex and cohomology of `D` canonically
from the reduced theory of `(D.adjoinCircle o, D.adjoinCircleMark o)`. Finally, enhanced state sums
and graded Khovanov Euler characteristics factor multiplicatively across arbitrary disjoint unions.

## Main declarations

* `TauCeti.PDCode.resolutionCubeAdjoinCircleInlOne`, `resolutionCubeAdjoinCircleInrX`,
  `resolutionCubeAdjoinCircleFstOne`, `resolutionCubeAdjoinCircleSndX`,
  `resolutionCubeAdjoinCircleBiprodIso`: resolution-cube biproduct splitting.
* `TauCeti.PDCode.khovanovBracketAdjoinCircleInlOne`, `khovanovBracketAdjoinCircleInrX`,
  `khovanovBracketAdjoinCircleFstOne`, `khovanovBracketAdjoinCircleSndX`,
  `khovanovBracketAdjoinCircleBiprodIso`: unnormalized Khovanov bracket biproduct splitting.
* `TauCeti.OrientedPDCode.isPlanar_adjoinCircle`, `khovanovComplexAdjoinCircleInlOne`,
  `khovanovComplexAdjoinCircleInrX`, `khovanovComplexAdjoinCircleFstOne`,
  `khovanovComplexAdjoinCircleSndX`, `khovanovComplexAdjoinCircleBiprodIso`,
  `khovanovHomologyAdjoinCircleBiprodIso`, `finrank_khovanovHomology_adjoinCircle`: normalized
  complex/cohomology biproduct splitting and rank additivity.
* `TauCeti.OrientedPDCode.khovanovComplexAdjoinCircleInlOne_comp_markX`,
  `khovanovComplexAdjoinCircleInrX_comp_markX`, `khovanovComplexMarkX_adjoinCircleMark_eq`,
  `reducedKhovanovComplexAdjoinCircleIso`, `reducedKhovanovHomologyAdjoinCircleIso`: marked
  recovery of unreduced Khovanov complex and cohomology from the reduced theory.
* `TauCeti.OrientedPDCode.khovanovEulerChar_adjoinCircle`, `enhancedStateSum_disjointUnion`,
  `isPlanar_disjointUnion`, `khovanovEulerChar_disjointUnion`: Euler characteristic loop factor and
  disjoint-union multiplicativity.
* `TauCeti.OrientedPDCode.nontrivial_khovanovHomology_twoComponentUnlink_int`: active `[Nontrivial]`
  witness on the two-component unlink over `ℤ`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Finset HomologicalComplex LaurentPolynomial
open PaperLib.KnotTheory.Khovanov
  (positiveCrossingCount_adjoinCircle negativeCrossingCount_adjoinCircle)

namespace TauCeti

/-! ### Section 1: Resolution Cube and Unnormalized Bracket Biproduct Splitting -/

namespace PDCode

universe u

variable {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) (hDa : D.adjoinCircle.IsPlanar)
  (R : Type u) [CommRing R]

private theorem ofHom_ofInjective_symm_comp {A B : ModuleCat.{u} R}
    {C C' : Type u} [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
    (i : A ⟶ ModuleCat.of R C) (f : B ⟶ ModuleCat.of R C') (hf : Function.Injective f.hom)
    (M : C →ₗ[R] C') (hM : ∀ x, (M ∘ₗ i.hom) x ∈ LinearMap.range f.hom) :
    ModuleCat.ofHom ((LinearEquiv.ofInjective f.hom hf).symm.toLinearMap ∘ₗ
      (M ∘ₗ i.hom).codRestrict (LinearMap.range f.hom) hM) ≫ f = i ≫ ModuleCat.ofHom M := by
  ext x; exact Subtype.ext_iff.mp ((LinearEquiv.ofInjective f.hom hf).apply_symm_apply _)

private def liftCubeNatTrans {P Q : PDCode n} (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    {j j' d : ℤ} (hd : j - j' = d)
    (M : ∀ s : Fin n → Bool, Khovanov.CircleTensor R (P.ResolvedCircle s) →ₗ[R]
      Khovanov.CircleTensor R (Q.ResolvedCircle s))
    (hM : ∀ s, TauCeti.LinearMap.IsHomogeneous (M s)
      (Khovanov.circleQuantumGrading R (P.ResolvedCircle s)).piece
      (Khovanov.circleQuantumGrading R (Q.ResolvedCircle s)).piece d)
    (hedge : ∀ {s t : Fin n → Bool} {c : Fin n} (hst : ∀ k, k ≠ c → s k = t k) (hc : s c ≠ t c)
      (hPs : #(P.circlesAt s c) = 2 ∨ #(P.circlesAt t c) = 2)
      (hQs : #(Q.circlesAt s c) = 2 ∨ #(Q.circlesAt t c) = 2) (x),
      M t (P.resolutionEdgeMap hst hc hPs R x) = Q.resolutionEdgeMap hst hc hQs R (M s x)) :
    P.resolutionCube hP R j' ⟶ Q.resolutionCube hQ R j := by
  let app (S : Finset (Fin n)) :
      (P.resolutionCube hP R j').obj S ⟶ (Q.resolutionCube hQ R j).obj S :=
    ModuleCat.ofHom <|
      (LinearEquiv.ofInjective _ (Q.resolutionCubeι_injective hQ R j S)).symm.toLinearMap ∘ₗ
        (M (cubeState S) ∘ₗ (P.resolutionCubeι hP R j' S).hom).codRestrict _ fun x ↦ by
          have hx := P.range_resolutionCubeι hP R j' S ▸ LinearMap.mem_range_self _ x
          rw [Q.range_resolutionCubeι]; convert (hM _).map_mem hx using 2; omega
  have happ (S : Finset (Fin n)) : app S ≫ Q.resolutionCubeι hQ R j S =
      P.resolutionCubeι hP R j' S ≫ ModuleCat.ofHom (M (cubeState S)) :=
    ofHom_ofInjective_symm_comp R _ _ _ _ _
  refine NatTrans.ofCubeEdges app fun S T h ↦ ?_
  obtain ⟨a, ha, rfl⟩ := h.exists_finset_insert
  have hst := cubeState_eq_of_covBy h ha (mem_insert_self a S)
  have hc := cubeState_ne_of_notMem_of_mem ha (mem_insert_self a S)
  rw [← cancel_mono (Q.resolutionCubeι hQ R j (insert a S)), Category.assoc, Category.assoc, happ,
    P.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι_assoc hP R j' ha,
    Q.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hQ R j ha, reassoc_of% (happ S)]
  ext x; exact hedge hst hc (hP.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc)
    (hQ.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) _

/-- Natural transformation `ι₁ : Q(D; R)_{j - 1} ⟶ Q(D ⊔ U; R)_j` extending labellings by `1` on
the adjoined circle (`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def resolutionCubeAdjoinCircleInlOne (j : ℤ) :
    D.resolutionCube hD R (j - 1) ⟶ D.adjoinCircle.resolutionCube hDa R j :=
  liftCubeNatTrans R hD hDa (by omega) (fun s ↦ D.adjoinCircleInlOne s R)
    (fun s ↦ D.isHomogeneous_adjoinCircleInlOne s R)
    fun hst hc hPs hQs x ↦ (D.resolutionEdgeMap_adjoinCircleInlOne hst hc R hPs hQs x).symm

/-- Natural transformation `ι_X : Q(D; R)_{j + 1} ⟶ Q(D ⊔ U; R)_j` extending labellings by `X` on
the adjoined circle (`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def resolutionCubeAdjoinCircleInrX (j : ℤ) :
    D.resolutionCube hD R (j + 1) ⟶ D.adjoinCircle.resolutionCube hDa R j :=
  liftCubeNatTrans R hD hDa (by omega) (fun s ↦ D.adjoinCircleInrX s R)
    (fun s ↦ D.isHomogeneous_adjoinCircleInrX s R)
    fun hst hc hPs hQs x ↦ (D.resolutionEdgeMap_adjoinCircleInrX hst hc R hPs hQs x).symm

/-- Natural transformation `π₁ : Q(D ⊔ U; R)_j ⟶ Q(D; R)_{j - 1}` projecting onto the `1`-labelled
slice at the adjoined circle (`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def resolutionCubeAdjoinCircleFstOne (j : ℤ) :
    D.adjoinCircle.resolutionCube hDa R j ⟶ D.resolutionCube hD R (j - 1) :=
  liftCubeNatTrans R hDa hD (by omega) (fun s ↦ D.adjoinCircleFstOne s R)
    (fun s ↦ D.isHomogeneous_adjoinCircleFstOne s R)
    fun hst hc hQs hPs x ↦ D.adjoinCircleFstOne_resolutionEdgeMap hst hc R hPs hQs x

/-- Natural transformation `π_X : Q(D ⊔ U; R)_j ⟶ Q(D; R)_{j + 1}` projecting onto the `X`-labelled
slice at the adjoined circle (`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def resolutionCubeAdjoinCircleSndX (j : ℤ) :
    D.adjoinCircle.resolutionCube hDa R j ⟶ D.resolutionCube hD R (j + 1) :=
  liftCubeNatTrans R hDa hD (by omega) (fun s ↦ D.adjoinCircleSndX s R)
    (fun s ↦ D.isHomogeneous_adjoinCircleSndX s R)
    fun hst hc hQs hPs x ↦ D.adjoinCircleSndX_resolutionEdgeMap hst hc R hPs hQs x

/-- Vertex-wise characterization of `resolutionCubeAdjoinCircleInlOne` via `resolutionCubeι`. -/
@[reassoc (attr := simp)]
theorem resolutionCubeAdjoinCircleInlOne_app_comp_resolutionCubeι (j : ℤ) (S : Finset (Fin n)) :
    (D.resolutionCubeAdjoinCircleInlOne hD hDa R j).app S ≫
        D.adjoinCircle.resolutionCubeι hDa R j S =
      D.resolutionCubeι hD R (j - 1) S ≫
        ModuleCat.ofHom (D.adjoinCircleInlOne (cubeState S) R) := by
  dsimp only [resolutionCubeAdjoinCircleInlOne, liftCubeNatTrans]; rw [NatTrans.ofCubeEdges_app]
  exact ofHom_ofInjective_symm_comp R _ _ _ _ _

/-- Vertex-wise characterization of `resolutionCubeAdjoinCircleInrX` via `resolutionCubeι`. -/
@[reassoc (attr := simp)]
theorem resolutionCubeAdjoinCircleInrX_app_comp_resolutionCubeι (j : ℤ) (S : Finset (Fin n)) :
    (D.resolutionCubeAdjoinCircleInrX hD hDa R j).app S ≫
        D.adjoinCircle.resolutionCubeι hDa R j S =
      D.resolutionCubeι hD R (j + 1) S ≫ ModuleCat.ofHom (D.adjoinCircleInrX (cubeState S) R) := by
  dsimp only [resolutionCubeAdjoinCircleInrX, liftCubeNatTrans]; rw [NatTrans.ofCubeEdges_app]
  exact ofHom_ofInjective_symm_comp R _ _ _ _ _

/-- Vertex-wise characterization of `resolutionCubeAdjoinCircleFstOne` via `resolutionCubeι`. -/
@[reassoc (attr := simp)]
theorem resolutionCubeAdjoinCircleFstOne_app_comp_resolutionCubeι (j : ℤ) (S : Finset (Fin n)) :
    (D.resolutionCubeAdjoinCircleFstOne hD hDa R j).app S ≫ D.resolutionCubeι hD R (j - 1) S =
      D.adjoinCircle.resolutionCubeι hDa R j S ≫
        ModuleCat.ofHom (D.adjoinCircleFstOne (cubeState S) R) := by
  dsimp only [resolutionCubeAdjoinCircleFstOne, liftCubeNatTrans]; rw [NatTrans.ofCubeEdges_app]
  exact ofHom_ofInjective_symm_comp R _ _ _ _ _

/-- Vertex-wise characterization of `resolutionCubeAdjoinCircleSndX` via `resolutionCubeι`. -/
@[reassoc (attr := simp)]
theorem resolutionCubeAdjoinCircleSndX_app_comp_resolutionCubeι (j : ℤ) (S : Finset (Fin n)) :
    (D.resolutionCubeAdjoinCircleSndX hD hDa R j).app S ≫ D.resolutionCubeι hD R (j + 1) S =
      D.adjoinCircle.resolutionCubeι hDa R j S ≫
        ModuleCat.ofHom (D.adjoinCircleSndX (cubeState S) R) := by
  dsimp only [resolutionCubeAdjoinCircleSndX, liftCubeNatTrans]; rw [NatTrans.ofCubeEdges_app]
  exact ofHom_ofInjective_symm_comp R _ _ _ _ _

private theorem cubeNatTrans_comp_eq {P Q P' : PDCode n} (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (hP' : P'.IsPlanar) {j₁ j₂ j₃ : ℤ} {η : P.resolutionCube hP R j₁ ⟶ Q.resolutionCube hQ R j₂}
    {ζ : Q.resolutionCube hQ R j₂ ⟶ P'.resolutionCube hP' R j₃}
    {θ : P.resolutionCube hP R j₁ ⟶ P'.resolutionCube hP' R j₃}
    (M : ∀ s, Khovanov.CircleTensor R (P.ResolvedCircle s) →ₗ[R]
      Khovanov.CircleTensor R (Q.ResolvedCircle s))
    (N : ∀ s, Khovanov.CircleTensor R (Q.ResolvedCircle s) →ₗ[R]
      Khovanov.CircleTensor R (P'.ResolvedCircle s))
    (K : ∀ s, Khovanov.CircleTensor R (P.ResolvedCircle s) →ₗ[R]
      Khovanov.CircleTensor R (P'.ResolvedCircle s))
    (hη : ∀ S, η.app S ≫ Q.resolutionCubeι hQ R j₂ S =
      P.resolutionCubeι hP R j₁ S ≫ ModuleCat.ofHom (M (cubeState S)))
    (hζ : ∀ S, ζ.app S ≫ P'.resolutionCubeι hP' R j₃ S =
      Q.resolutionCubeι hQ R j₂ S ≫ ModuleCat.ofHom (N (cubeState S)))
    (hθ : ∀ S, θ.app S ≫ P'.resolutionCubeι hP' R j₃ S =
      P.resolutionCubeι hP R j₁ S ≫ ModuleCat.ofHom (K (cubeState S)))
    (hNM : ∀ s, N s ∘ₗ M s = K s) : η ≫ ζ = θ := by
  ext S : 2; rw [NatTrans.comp_app, ← cancel_mono (P'.resolutionCubeι hP' R j₃ S), Category.assoc,
    hζ, reassoc_of% (hη S), ← ModuleCat.ofHom_comp, hNM, hθ]

/-- Section-retraction identity `ι₁ ≫ π₁ = 𝟙` on resolution cubes. -/
@[reassoc (attr := simp)] theorem resolutionCubeAdjoinCircleInlOne_comp_fstOne (j : ℤ) :
    D.resolutionCubeAdjoinCircleInlOne hD hDa R j ≫
      D.resolutionCubeAdjoinCircleFstOne hD hDa R j = 𝟙 _ :=
  cubeNatTrans_comp_eq R hD hDa hD _ _ (fun _ ↦ LinearMap.id) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) fun s ↦ D.adjoinCircleFstOne_comp_adjoinCircleInlOne s R

/-- Section-retraction identity `ι_X ≫ π_X = 𝟙` on resolution cubes. -/
@[reassoc (attr := simp)] theorem resolutionCubeAdjoinCircleInrX_comp_sndX (j : ℤ) :
    D.resolutionCubeAdjoinCircleInrX hD hDa R j ≫
      D.resolutionCubeAdjoinCircleSndX hD hDa R j = 𝟙 _ :=
  cubeNatTrans_comp_eq R hD hDa hD _ _ (fun _ ↦ LinearMap.id) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) fun s ↦ D.adjoinCircleSndX_comp_adjoinCircleInrX s R

/-- Orthogonality relation `ι₁ ≫ π_X = 0` on resolution cubes. -/
@[reassoc (attr := simp)] theorem resolutionCubeAdjoinCircleInlOne_comp_sndX (j : ℤ) :
    D.resolutionCubeAdjoinCircleInlOne hD hDa R j ≫
      D.resolutionCubeAdjoinCircleSndX hD hDa R j = 0 :=
  cubeNatTrans_comp_eq R hD hDa hD _ _ (fun _ ↦ 0) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) fun s ↦ D.adjoinCircleSndX_comp_adjoinCircleInlOne s R

/-- Orthogonality relation `ι_X ≫ π₁ = 0` on resolution cubes. -/
@[reassoc (attr := simp)] theorem resolutionCubeAdjoinCircleInrX_comp_fstOne (j : ℤ) :
    D.resolutionCubeAdjoinCircleInrX hD hDa R j ≫
      D.resolutionCubeAdjoinCircleFstOne hD hDa R j = 0 :=
  cubeNatTrans_comp_eq R hD hDa hD _ _ (fun _ ↦ 0) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp) fun s ↦ D.adjoinCircleFstOne_comp_adjoinCircleInrX s R

/-- Completeness relation `π₁ ≫ ι₁ + π_X ≫ ι_X = 𝟙` on resolution cubes. -/
theorem resolutionCubeAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX (j : ℤ) :
    D.resolutionCubeAdjoinCircleFstOne hD hDa R j ≫
        D.resolutionCubeAdjoinCircleInlOne hD hDa R j +
      D.resolutionCubeAdjoinCircleSndX hD hDa R j ≫
        D.resolutionCubeAdjoinCircleInrX hD hDa R j = 𝟙 _ := by
  ext S : 2
  rw [NatTrans.app_add, NatTrans.comp_app, NatTrans.comp_app, NatTrans.id_app,
    ← cancel_mono (D.adjoinCircle.resolutionCubeι hDa R j S), Preadditive.add_comp,
    Category.id_comp, Category.assoc, Category.assoc,
    resolutionCubeAdjoinCircleInlOne_app_comp_resolutionCubeι,
    resolutionCubeAdjoinCircleFstOne_app_comp_resolutionCubeι_assoc,
    resolutionCubeAdjoinCircleInrX_app_comp_resolutionCubeι,
    resolutionCubeAdjoinCircleSndX_app_comp_resolutionCubeι_assoc,
    ← Preadditive.comp_add, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
    ← ModuleCat.ofHom_add, D.adjoinCircleInlOne_comp_fstOne_add_inrX_comp_sndX,
    ModuleCat.ofHom_id, Category.comp_id]

private def biprodIsoOfData {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {X Y Z : C} (f₁ : X ⟶ Y) (f₂ : X ⟶ Z) (i₁ : Y ⟶ X) (i₂ : Z ⟶ X)
    (h₁₁ : i₁ ≫ f₁ = 𝟙 Y) (h₂₂ : i₂ ≫ f₂ = 𝟙 Z) (h₁₂ : i₁ ≫ f₂ = 0) (h₂₁ : i₂ ≫ f₁ = 0)
    (htot : f₁ ≫ i₁ + f₂ ≫ i₂ = 𝟙 X) : X ≅ Y ⊞ Z where
  hom := biprod.lift f₁ f₂
  inv := biprod.desc i₁ i₂
  hom_inv_id := by rw [biprod.lift_desc, htot]
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h₁₁, h₂₂, h₁₂, h₂₁]

/-- **Natural biproduct isomorphism of resolution cubes**
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)):
`Q(D ⊔ U; R)_j ≅ Q(D; R)_{j - 1} ⊞ Q(D; R)_{j + 1}` in `Finset (Fin n) ⥤ ModuleCat R`. -/
def resolutionCubeAdjoinCircleBiprodIso (j : ℤ) :
    D.adjoinCircle.resolutionCube hDa R j ≅
      D.resolutionCube hD R (j - 1) ⊞ D.resolutionCube hD R (j + 1) :=
  biprodIsoOfData (D.resolutionCubeAdjoinCircleFstOne hD hDa R j)
    (D.resolutionCubeAdjoinCircleSndX hD hDa R j) (D.resolutionCubeAdjoinCircleInlOne hD hDa R j)
    (D.resolutionCubeAdjoinCircleInrX hD hDa R j) (by simp) (by simp) (by simp) (by simp)
    (D.resolutionCubeAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX hD hDa R j)

/-- First projection of `resolutionCubeAdjoinCircleBiprodIso` is `π₁`. -/
@[reassoc (attr := simp)] theorem resolutionCubeAdjoinCircleBiprodIso_hom_fst (j : ℤ) :
    (D.resolutionCubeAdjoinCircleBiprodIso hD hDa R j).hom ≫ biprod.fst =
      D.resolutionCubeAdjoinCircleFstOne hD hDa R j := biprod.lift_fst _ _

/-- Second projection of `resolutionCubeAdjoinCircleBiprodIso` is `π_X`. -/
@[reassoc (attr := simp)] theorem resolutionCubeAdjoinCircleBiprodIso_hom_snd (j : ℤ) :
    (D.resolutionCubeAdjoinCircleBiprodIso hD hDa R j).hom ≫ biprod.snd =
      D.resolutionCubeAdjoinCircleSndX hD hDa R j := biprod.lift_snd _ _

/-- First inclusion into the inverse of `resolutionCubeAdjoinCircleBiprodIso` is `ι₁`. -/
@[reassoc (attr := simp)] theorem inl_resolutionCubeAdjoinCircleBiprodIso_inv (j : ℤ) :
    biprod.inl ≫ (D.resolutionCubeAdjoinCircleBiprodIso hD hDa R j).inv =
      D.resolutionCubeAdjoinCircleInlOne hD hDa R j := biprod.inl_desc _ _

/-- Second inclusion into the inverse of `resolutionCubeAdjoinCircleBiprodIso` is `ι_X`. -/
@[reassoc (attr := simp)] theorem inr_resolutionCubeAdjoinCircleBiprodIso_inv (j : ℤ) :
    biprod.inr ≫ (D.resolutionCubeAdjoinCircleBiprodIso hD hDa R j).inv =
      D.resolutionCubeAdjoinCircleInrX hD hDa R j := biprod.inr_desc _ _

private def liftBracketMap {P Q : PDCode n} (hP : P.IsPlanar) (hQ : Q.IsPlanar) {j₁ j₂ : ℤ}
    (η : P.resolutionCube hP R j₁ ⟶ Q.resolutionCube hQ R j₂) :
    P.khovanovBracket hP R j₁ ⟶ Q.khovanovBracket hQ R j₂ :=
  eqToHom (P.khovanovBracket_apply hP R j₁) ≫ NatTrans.cubeComplexMap η ≫
    eqToHom (Q.khovanovBracket_apply hQ R j₂).symm

private theorem liftBracketMap_comp {P Q P' : PDCode n} (hP : P.IsPlanar)
    (hQ : Q.IsPlanar) (hP' : P'.IsPlanar) {j₁ j₂ j₃ : ℤ}
    (η : P.resolutionCube hP R j₁ ⟶ Q.resolutionCube hQ R j₂)
    (ζ : Q.resolutionCube hQ R j₂ ⟶ P'.resolutionCube hP' R j₃) :
    liftBracketMap R hP hQ η ≫ liftBracketMap R hQ hP' ζ = liftBracketMap R hP hP' (η ≫ ζ) := by
  simp only [liftBracketMap, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (NatTrans.cubeComplexMap _), ← NatTrans.cubeComplexMap_comp]

private theorem liftBracketMap_zero {P Q : PDCode n} (hP : P.IsPlanar) (hQ : Q.IsPlanar)
    (j₁ j₂ : ℤ) :
    liftBracketMap R hP hQ (0 : P.resolutionCube hP R j₁ ⟶ Q.resolutionCube hQ R j₂) = 0 := by
  have h0 : NatTrans.cubeComplexMap (0 : P.resolutionCube hP R j₁ ⟶ Q.resolutionCube hQ R j₂) =
      0 := (cubeComplexFunctor (ModuleCat.{u} R) (Fin n)).map_zero _ _
  simp [liftBracketMap, h0]

/-- Cochain map `ι₁ : ⟦D⟧^{j - 1} ⟶ ⟦D ⊔ U⟧^j`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovBracketAdjoinCircleInlOne (j : ℤ) :
    D.khovanovBracket hD R (j - 1) ⟶ D.adjoinCircle.khovanovBracket hDa R j :=
  liftBracketMap R hD hDa (D.resolutionCubeAdjoinCircleInlOne hD hDa R j)

/-- Cochain map `ι_X : ⟦D⟧^{j + 1} ⟶ ⟦D ⊔ U⟧^j`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovBracketAdjoinCircleInrX (j : ℤ) :
    D.khovanovBracket hD R (j + 1) ⟶ D.adjoinCircle.khovanovBracket hDa R j :=
  liftBracketMap R hD hDa (D.resolutionCubeAdjoinCircleInrX hD hDa R j)

/-- Cochain map `π₁ : ⟦D ⊔ U⟧^j ⟶ ⟦D⟧^{j - 1}`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovBracketAdjoinCircleFstOne (j : ℤ) :
    D.adjoinCircle.khovanovBracket hDa R j ⟶ D.khovanovBracket hD R (j - 1) :=
  liftBracketMap R hDa hD (D.resolutionCubeAdjoinCircleFstOne hD hDa R j)

/-- Cochain map `π_X : ⟦D ⊔ U⟧^j ⟶ ⟦D⟧^{j + 1}`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovBracketAdjoinCircleSndX (j : ℤ) :
    D.adjoinCircle.khovanovBracket hDa R j ⟶ D.khovanovBracket hD R (j + 1) :=
  liftBracketMap R hDa hD (D.resolutionCubeAdjoinCircleSndX hD hDa R j)

/-- Defining formula for `khovanovBracketAdjoinCircleInlOne`. -/
theorem khovanovBracketAdjoinCircleInlOne_def (j : ℤ) :
    D.khovanovBracketAdjoinCircleInlOne hD hDa R j =
      eqToHom (D.khovanovBracket_apply hD R (j - 1)) ≫
        NatTrans.cubeComplexMap (D.resolutionCubeAdjoinCircleInlOne hD hDa R j) ≫
        eqToHom (D.adjoinCircle.khovanovBracket_apply hDa R j).symm := (rfl)

/-- Defining formula for `khovanovBracketAdjoinCircleInrX`. -/
theorem khovanovBracketAdjoinCircleInrX_def (j : ℤ) :
    D.khovanovBracketAdjoinCircleInrX hD hDa R j =
      eqToHom (D.khovanovBracket_apply hD R (j + 1)) ≫
        NatTrans.cubeComplexMap (D.resolutionCubeAdjoinCircleInrX hD hDa R j) ≫
        eqToHom (D.adjoinCircle.khovanovBracket_apply hDa R j).symm := (rfl)

/-- Defining formula for `khovanovBracketAdjoinCircleFstOne`. -/
theorem khovanovBracketAdjoinCircleFstOne_def (j : ℤ) :
    D.khovanovBracketAdjoinCircleFstOne hD hDa R j =
      eqToHom (D.adjoinCircle.khovanovBracket_apply hDa R j) ≫
        NatTrans.cubeComplexMap (D.resolutionCubeAdjoinCircleFstOne hD hDa R j) ≫
        eqToHom (D.khovanovBracket_apply hD R (j - 1)).symm := (rfl)

/-- Defining formula for `khovanovBracketAdjoinCircleSndX`. -/
theorem khovanovBracketAdjoinCircleSndX_def (j : ℤ) :
    D.khovanovBracketAdjoinCircleSndX hD hDa R j =
      eqToHom (D.adjoinCircle.khovanovBracket_apply hDa R j) ≫
        NatTrans.cubeComplexMap (D.resolutionCubeAdjoinCircleSndX hD hDa R j) ≫
        eqToHom (D.khovanovBracket_apply hD R (j + 1)).symm := (rfl)

/-- Section-retraction identity `ι₁ ≫ π₁ = 𝟙` on unnormalized Khovanov brackets. -/
@[reassoc (attr := simp)] theorem khovanovBracketAdjoinCircleInlOne_comp_fstOne (j : ℤ) :
    D.khovanovBracketAdjoinCircleInlOne hD hDa R j ≫
      D.khovanovBracketAdjoinCircleFstOne hD hDa R j = 𝟙 _ := by
  rw [khovanovBracketAdjoinCircleInlOne, khovanovBracketAdjoinCircleFstOne, liftBracketMap_comp,
    resolutionCubeAdjoinCircleInlOne_comp_fstOne]; simp [liftBracketMap]

/-- Section-retraction identity `ι_X ≫ π_X = 𝟙` on unnormalized Khovanov brackets. -/
@[reassoc (attr := simp)] theorem khovanovBracketAdjoinCircleInrX_comp_sndX (j : ℤ) :
    D.khovanovBracketAdjoinCircleInrX hD hDa R j ≫
      D.khovanovBracketAdjoinCircleSndX hD hDa R j = 𝟙 _ := by
  rw [khovanovBracketAdjoinCircleInrX, khovanovBracketAdjoinCircleSndX, liftBracketMap_comp,
    resolutionCubeAdjoinCircleInrX_comp_sndX]; simp [liftBracketMap]

/-- Orthogonality relation `ι₁ ≫ π_X = 0` on unnormalized Khovanov brackets. -/
@[reassoc (attr := simp)] theorem khovanovBracketAdjoinCircleInlOne_comp_sndX (j : ℤ) :
    D.khovanovBracketAdjoinCircleInlOne hD hDa R j ≫
      D.khovanovBracketAdjoinCircleSndX hD hDa R j = 0 := by
  rw [khovanovBracketAdjoinCircleInlOne, khovanovBracketAdjoinCircleSndX, liftBracketMap_comp,
    resolutionCubeAdjoinCircleInlOne_comp_sndX, liftBracketMap_zero]

/-- Orthogonality relation `ι_X ≫ π₁ = 0` on unnormalized Khovanov brackets. -/
@[reassoc (attr := simp)] theorem khovanovBracketAdjoinCircleInrX_comp_fstOne (j : ℤ) :
    D.khovanovBracketAdjoinCircleInrX hD hDa R j ≫
      D.khovanovBracketAdjoinCircleFstOne hD hDa R j = 0 := by
  rw [khovanovBracketAdjoinCircleInrX, khovanovBracketAdjoinCircleFstOne, liftBracketMap_comp,
    resolutionCubeAdjoinCircleInrX_comp_fstOne, liftBracketMap_zero]

/-- Completeness relation `π₁ ≫ ι₁ + π_X ≫ ι_X = 𝟙` on unnormalized Khovanov brackets. -/
theorem khovanovBracketAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX (j : ℤ) :
    D.khovanovBracketAdjoinCircleFstOne hD hDa R j ≫
        D.khovanovBracketAdjoinCircleInlOne hD hDa R j +
      D.khovanovBracketAdjoinCircleSndX hD hDa R j ≫
        D.khovanovBracketAdjoinCircleInrX hD hDa R j = 𝟙 _ := by
  rw [khovanovBracketAdjoinCircleFstOne, khovanovBracketAdjoinCircleInlOne,
    khovanovBracketAdjoinCircleSndX, khovanovBracketAdjoinCircleInrX, liftBracketMap_comp,
    liftBracketMap_comp, liftBracketMap, liftBracketMap, ← Preadditive.comp_add,
    ← Preadditive.add_comp, ← NatTrans.cubeComplexMap_add,
    D.resolutionCubeAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX, NatTrans.cubeComplexMap_id,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- **Biproduct isomorphism of unnormalized Khovanov brackets**
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)):
`⟦D ⊔ U⟧^j ≅ ⟦D⟧^{j - 1} ⊞ ⟦D⟧^{j + 1}`. -/
def khovanovBracketAdjoinCircleBiprodIso (j : ℤ) :
    D.adjoinCircle.khovanovBracket hDa R j ≅
      D.khovanovBracket hD R (j - 1) ⊞ D.khovanovBracket hD R (j + 1) :=
  biprodIsoOfData (D.khovanovBracketAdjoinCircleFstOne hD hDa R j)
    (D.khovanovBracketAdjoinCircleSndX hD hDa R j) (D.khovanovBracketAdjoinCircleInlOne hD hDa R j)
    (D.khovanovBracketAdjoinCircleInrX hD hDa R j) (by simp) (by simp) (by simp) (by simp)
    (D.khovanovBracketAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX hD hDa R j)

/-- First projection of `khovanovBracketAdjoinCircleBiprodIso` is `π₁`. -/
@[reassoc (attr := simp)] theorem khovanovBracketAdjoinCircleBiprodIso_hom_fst (j : ℤ) :
    (D.khovanovBracketAdjoinCircleBiprodIso hD hDa R j).hom ≫ biprod.fst =
      D.khovanovBracketAdjoinCircleFstOne hD hDa R j := biprod.lift_fst _ _

/-- Second projection of `khovanovBracketAdjoinCircleBiprodIso` is `π_X`. -/
@[reassoc (attr := simp)] theorem khovanovBracketAdjoinCircleBiprodIso_hom_snd (j : ℤ) :
    (D.khovanovBracketAdjoinCircleBiprodIso hD hDa R j).hom ≫ biprod.snd =
      D.khovanovBracketAdjoinCircleSndX hD hDa R j := biprod.lift_snd _ _

/-- First inclusion into the inverse of `khovanovBracketAdjoinCircleBiprodIso` is `ι₁`. -/
@[reassoc (attr := simp)] theorem inl_khovanovBracketAdjoinCircleBiprodIso_inv (j : ℤ) :
    biprod.inl ≫ (D.khovanovBracketAdjoinCircleBiprodIso hD hDa R j).inv =
      D.khovanovBracketAdjoinCircleInlOne hD hDa R j := biprod.inl_desc _ _

/-- Second inclusion into the inverse of `khovanovBracketAdjoinCircleBiprodIso` is `ι_X`. -/
@[reassoc (attr := simp)] theorem inr_khovanovBracketAdjoinCircleBiprodIso_inv (j : ℤ) :
    biprod.inr ≫ (D.khovanovBracketAdjoinCircleBiprodIso hD hDa R j).inv =
      D.khovanovBracketAdjoinCircleInrX hD hDa R j := biprod.inr_desc _ _

end PDCode

/-! ### Section 2: Normalized Khovanov Complex & Cohomology Biproduct Splitting -/

namespace OrientedPDCode

universe u

section AdjoinCircleComplex

variable {n : ℕ} (D : OrientedPDCode n) (o : Bool)

/-- Adjoining an oriented crossing-free circle preserves and reflects planarity
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
theorem isPlanar_adjoinCircle : (D.adjoinCircle o).toPDCode.IsPlanar ↔ D.toPDCode.IsPlanar := by
  rw [D.toPDCode_adjoinCircle o, PDCode.isPlanar_adjoinCircle]

variable (hD : D.toPDCode.IsPlanar) (hDa : (D.adjoinCircle o).toPDCode.IsPlanar)
  (R : Type u) [CommRing R]

private theorem adjoinCircle_bracket_index (j : ℤ) :
    j - (D.adjoinCircle o).positiveCrossingCount + 2 * (D.adjoinCircle o).negativeCrossingCount =
      j - D.positiveCrossingCount + 2 * D.negativeCrossingCount := by
  rw [positiveCrossingCount_adjoinCircle, negativeCrossingCount_adjoinCircle]

private theorem adjoinCircle_cube_eq (j : ℤ) :
    D.toPDCode.adjoinCircle.resolutionCube ((D.toPDCode_adjoinCircle o) ▸ hDa) R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) =
      (D.adjoinCircle o).toPDCode.resolutionCube hDa R
        (j - (D.adjoinCircle o).positiveCrossingCount +
          2 * (D.adjoinCircle o).negativeCrossingCount) := by
  have hc : ∀ (P Q : PDCode n) (hPQ : P = Q) (hP : P.IsPlanar) (hQ : Q.IsPlanar)
      (k₁ k₂ : ℤ) (hk : k₁ = k₂), P.resolutionCube hP R k₁ = Q.resolutionCube hQ R k₂ := by
    rintro _ _ rfl _ _ _ _ rfl; rfl
  exact hc _ _ (D.toPDCode_adjoinCircle o).symm _ _ _ _ (adjoinCircle_bracket_index D o j).symm

private theorem adjoinCircle_restriction_eq (j : ℤ) :
    ((ComplexShape.embeddingUp'Add (1 : ℤ) D.negativeCrossingCount).restrictionFunctor
        (ModuleCat.{u} R)).obj
        (D.toPDCode.adjoinCircle.resolutionCube ((D.toPDCode_adjoinCircle o) ▸ hDa) R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).cubeComplex =
      (D.adjoinCircle o).khovanovComplex hDa R j := by
  have h1 := congrArg (fun F : Finset (Fin n) ⥤ ModuleCat.{u} R ↦
      ((ComplexShape.embeddingUp'Add (1 : ℤ) D.negativeCrossingCount).restrictionFunctor
        (ModuleCat.{u} R)).obj F.cubeComplex) (adjoinCircle_cube_eq D o hDa R j)
  have h2 := congrArg (fun m : ℕ ↦
      ((ComplexShape.embeddingUp'Add (1 : ℤ) m).restrictionFunctor (ModuleCat.{u} R)).obj
        ((D.adjoinCircle o).toPDCode.resolutionCube hDa R
          (j - (D.adjoinCircle o).positiveCrossingCount +
            2 * (D.adjoinCircle o).negativeCrossingCount)).cubeComplex)
      (negativeCrossingCount_adjoinCircle D o).symm
  exact h1.trans (h2.trans ((D.adjoinCircle o).khovanovComplex_apply hDa R j).symm)

private def liftNormalizedCubeMap {P₁ P₂ : OrientedPDCode n}
    (hP₁ : P₁.toPDCode.IsPlanar) (hP₂ : P₂.toPDCode.IsPlanar) (m : ℕ) {j₁ j₂ : ℤ}
    {F G : Finset (Fin n) ⥤ ModuleCat.{u} R} (η : F ⟶ G)
    (h₁ : P₁.khovanovComplex hP₁ R j₁ =
      ((ComplexShape.embeddingUp'Add (1 : ℤ) m).restrictionFunctor (ModuleCat.{u} R)).obj
        F.cubeComplex)
    (h₂ : ((ComplexShape.embeddingUp'Add (1 : ℤ) m).restrictionFunctor (ModuleCat.{u} R)).obj
        G.cubeComplex = P₂.khovanovComplex hP₂ R j₂) :
    P₁.khovanovComplex hP₁ R j₁ ⟶ P₂.khovanovComplex hP₂ R j₂ :=
  eqToHom h₁ ≫ ((ComplexShape.embeddingUp'Add (1 : ℤ) m).restrictionFunctor (ModuleCat.{u} R)).map
    (NatTrans.cubeComplexMap η) ≫ eqToHom h₂

private theorem khovanovComplexι_liftNormalizedCubeMap_f {P₁ P₂ : OrientedPDCode n}
    {hP₁ : P₁.toPDCode.IsPlanar} {hP₂ : P₂.toPDCode.IsPlanar} {m : ℕ} {j₁ j₂ : ℤ}
    {F G : Finset (Fin n) ⥤ ModuleCat.{u} R} (η : F ⟶ G)
    (hF : P₁.toPDCode.resolutionCube hP₁ R
      (j₁ - P₁.positiveCrossingCount + 2 * P₁.negativeCrossingCount) = F)
    (hG : G = P₂.toPDCode.resolutionCube hP₂ R
      (j₂ - P₂.positiveCrossingCount + 2 * P₂.negativeCrossingCount))
    (hm₁ : P₁.negativeCrossingCount = m) (hm₂ : P₂.negativeCrossingCount = m) {h₁ h₂}
    {i : ℤ} (S : {S : Finset (Fin n) // (#S : ℤ) = i + P₁.negativeCrossingCount}) :
    P₁.khovanovComplexι hP₁ R j₁ S ≫ (liftNormalizedCubeMap R hP₁ hP₂ m η h₁ h₂).f i =
      eqToHom (congrArg (fun H ↦ H.obj S.1) hF) ≫ η.app S.1 ≫
        eqToHom (congrArg (fun H ↦ H.obj S.1) hG) ≫
        P₂.khovanovComplexι hP₂ R j₂ ⟨S.1, S.2.trans (by rw [hm₁, hm₂])⟩ := by
  subst hF; subst hG
  have haux : ∀ {F' G' : Finset (Fin n) ⥤ ModuleCat.{u} R} (η' : F' ⟶ G') {m₁ m₂ : ℕ}
      (e₁ : m₁ = m) (e₂ : m₂ = m) (T : {S : Finset (Fin n) // (#S : ℤ) = i + m₁})
      (hX₁ : F'.cubeComplex.X (i + m₁) =
        (((ComplexShape.embeddingUp'Add (1 : ℤ) m).restrictionFunctor (ModuleCat.{u} R)).obj
          F'.cubeComplex).X i)
      (hX₂ : (((ComplexShape.embeddingUp'Add (1 : ℤ) m).restrictionFunctor (ModuleCat.{u} R)).obj
          G'.cubeComplex).X i = G'.cubeComplex.X (i + m₂)),
      F'.cubeComplexι T ≫ eqToHom hX₁ ≫
        (((ComplexShape.embeddingUp'Add (1 : ℤ) m).restrictionFunctor (ModuleCat.{u} R)).map
          (NatTrans.cubeComplexMap η')).f i ≫ eqToHom hX₂ =
      η'.app T.1 ≫ G'.cubeComplexι
        (⟨T.1, T.2.trans (by rw [e₁, e₂])⟩ : {S : Finset (Fin n) // (#S : ℤ) = i + m₂}) := by
    rintro _ _ _ _ _ rfl rfl T _ _
    erw [eqToHom_refl, Category.id_comp, ComplexShape.Embedding.restrictionFunctor_map,
      HomologicalComplex.restrictionMap_f, NatTrans.ι_cubeComplexMap_f_assoc, eqToHom_refl,
      Category.comp_id]
  rw [liftNormalizedCubeMap, P₁.khovanovComplexι_def, P₂.khovanovComplexι_def]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    HomologicalComplex.eqToHom_f]
  simp only [eqToHom_trans_assoc, Category.assoc]
  have hmain := haux η hm₁ hm₂ S (by rw [hm₁]; rfl) (by rw [hm₂]; rfl) =≫
    eqToHom (P₂.khovanovComplex_X hP₂ R j₂ i).symm
  simp only [Category.assoc, eqToHom_trans] at hmain
  simpa only [Category.assoc, eqToHom_refl, Category.id_comp] using hmain

/-- Cochain map `ι₁ : C^{•, j - 1}(D; R) ⟶ C^{•, j}(D ⊔ U_o; R)`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovComplexAdjoinCircleInlOne (j : ℤ) :
    D.khovanovComplex hD R (j - 1) ⟶ (D.adjoinCircle o).khovanovComplex hDa R j :=
  liftNormalizedCubeMap R hD hDa D.negativeCrossingCount
    (eqToHom (congrArg (D.toPDCode.resolutionCube hD R) (by omega)) ≫
      D.toPDCode.resolutionCubeAdjoinCircleInlOne hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount))
    (D.khovanovComplex_apply hD R (j - 1)) (adjoinCircle_restriction_eq D o hDa R j)

/-- Cochain map `ι_X : C^{•, j + 1}(D; R) ⟶ C^{•, j}(D ⊔ U_o; R)`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovComplexAdjoinCircleInrX (j : ℤ) :
    D.khovanovComplex hD R (j + 1) ⟶ (D.adjoinCircle o).khovanovComplex hDa R j :=
  liftNormalizedCubeMap R hD hDa D.negativeCrossingCount
    (eqToHom (congrArg (D.toPDCode.resolutionCube hD R) (by omega)) ≫
      D.toPDCode.resolutionCubeAdjoinCircleInrX hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount))
    (D.khovanovComplex_apply hD R (j + 1)) (adjoinCircle_restriction_eq D o hDa R j)

/-- Cochain map `π₁ : C^{•, j}(D ⊔ U_o; R) ⟶ C^{•, j - 1}(D; R)`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovComplexAdjoinCircleFstOne (j : ℤ) :
    (D.adjoinCircle o).khovanovComplex hDa R j ⟶ D.khovanovComplex hD R (j - 1) :=
  liftNormalizedCubeMap R hDa hD D.negativeCrossingCount
    (D.toPDCode.resolutionCubeAdjoinCircleFstOne hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) ≫
      eqToHom (congrArg (D.toPDCode.resolutionCube hD R) (by omega)))
    (adjoinCircle_restriction_eq D o hDa R j).symm (D.khovanovComplex_apply hD R (j - 1)).symm

/-- Cochain map `π_X : C^{•, j}(D ⊔ U_o; R) ⟶ C^{•, j + 1}(D; R)`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)). -/
def khovanovComplexAdjoinCircleSndX (j : ℤ) :
    (D.adjoinCircle o).khovanovComplex hDa R j ⟶ D.khovanovComplex hD R (j + 1) :=
  liftNormalizedCubeMap R hDa hD D.negativeCrossingCount
    (D.toPDCode.resolutionCubeAdjoinCircleSndX hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) ≫
      eqToHom (congrArg (D.toPDCode.resolutionCube hD R) (by omega)))
    (adjoinCircle_restriction_eq D o hDa R j).symm (D.khovanovComplex_apply hD R (j + 1)).symm

/-- Action of `khovanovComplexAdjoinCircleInlOne` on a state-vertex summand `S`. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_khovanovComplexAdjoinCircleInlOne_f (j : ℤ) {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R (j - 1) S ≫ (D.khovanovComplexAdjoinCircleInlOne o hD hDa R j).f i =
      eqToHom (congrArg (fun k ↦ (D.toPDCode.resolutionCube hD R k).obj S.1) (by omega)) ≫
        (D.toPDCode.resolutionCubeAdjoinCircleInlOne hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).app S.1 ≫
        eqToHom (by rw [adjoinCircle_cube_eq D o hDa R j]) ≫
        (D.adjoinCircle o).khovanovComplexι hDa R j
          ⟨S.1, S.2.trans (by rw [negativeCrossingCount_adjoinCircle])⟩ := by
  erw [khovanovComplexAdjoinCircleInlOne, khovanovComplexι_liftNormalizedCubeMap_f R _ rfl
    (adjoinCircle_cube_eq D o hDa R j) rfl (negativeCrossingCount_adjoinCircle D o)]
  simp [eqToHom_app]

/-- Action of `khovanovComplexAdjoinCircleInrX` on a state-vertex summand `S`. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_khovanovComplexAdjoinCircleInrX_f (j : ℤ) {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R (j + 1) S ≫ (D.khovanovComplexAdjoinCircleInrX o hD hDa R j).f i =
      eqToHom (congrArg (fun k ↦ (D.toPDCode.resolutionCube hD R k).obj S.1) (by omega)) ≫
        (D.toPDCode.resolutionCubeAdjoinCircleInrX hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).app S.1 ≫
        eqToHom (by rw [adjoinCircle_cube_eq D o hDa R j]) ≫
        (D.adjoinCircle o).khovanovComplexι hDa R j
          ⟨S.1, S.2.trans (by rw [negativeCrossingCount_adjoinCircle])⟩ := by
  erw [khovanovComplexAdjoinCircleInrX, khovanovComplexι_liftNormalizedCubeMap_f R _ rfl
    (adjoinCircle_cube_eq D o hDa R j) rfl (negativeCrossingCount_adjoinCircle D o)]
  simp [eqToHom_app]

/-- Action of `khovanovComplexAdjoinCircleFstOne` on a state-vertex summand `S`. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_khovanovComplexAdjoinCircleFstOne_f (j : ℤ) {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + (D.adjoinCircle o).negativeCrossingCount}) :
    (D.adjoinCircle o).khovanovComplexι hDa R j S ≫
        (D.khovanovComplexAdjoinCircleFstOne o hD hDa R j).f i =
      eqToHom (by rw [adjoinCircle_cube_eq D o hDa R j]) ≫
        (D.toPDCode.resolutionCubeAdjoinCircleFstOne hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).app S.1 ≫
        eqToHom (congrArg (fun k ↦ (D.toPDCode.resolutionCube hD R k).obj S.1) (by omega)) ≫
        D.khovanovComplexι hD R (j - 1)
          ⟨S.1, S.2.trans (by rw [negativeCrossingCount_adjoinCircle])⟩ := by
  erw [khovanovComplexAdjoinCircleFstOne, khovanovComplexι_liftNormalizedCubeMap_f R _
    (adjoinCircle_cube_eq D o hDa R j).symm rfl (negativeCrossingCount_adjoinCircle D o) rfl]
  simp [eqToHom_app]

/-- Action of `khovanovComplexAdjoinCircleSndX` on a state-vertex summand `S`. -/
@[reassoc (attr := simp)]
theorem khovanovComplexι_khovanovComplexAdjoinCircleSndX_f (j : ℤ) {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + (D.adjoinCircle o).negativeCrossingCount}) :
    (D.adjoinCircle o).khovanovComplexι hDa R j S ≫
        (D.khovanovComplexAdjoinCircleSndX o hD hDa R j).f i =
      eqToHom (by rw [adjoinCircle_cube_eq D o hDa R j]) ≫
        (D.toPDCode.resolutionCubeAdjoinCircleSndX hD ((D.toPDCode_adjoinCircle o) ▸ hDa) R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).app S.1 ≫
        eqToHom (congrArg (fun k ↦ (D.toPDCode.resolutionCube hD R k).obj S.1) (by omega)) ≫
        D.khovanovComplexι hD R (j + 1)
          ⟨S.1, S.2.trans (by rw [negativeCrossingCount_adjoinCircle])⟩ := by
  erw [khovanovComplexAdjoinCircleSndX, khovanovComplexι_liftNormalizedCubeMap_f R _
    (adjoinCircle_cube_eq D o hDa R j).symm rfl (negativeCrossingCount_adjoinCircle D o) rfl]
  simp [eqToHom_app]

/-- Section-retraction identity `ι₁ ≫ π₁ = 𝟙` on normalized Khovanov cochain complexes. -/
@[reassoc (attr := simp)] theorem khovanovComplexAdjoinCircleInlOne_comp_fstOne (j : ℤ) :
    D.khovanovComplexAdjoinCircleInlOne o hD hDa R j ≫
      D.khovanovComplexAdjoinCircleFstOne o hD hDa R j = 𝟙 _ := by
  ext i : 1; refine D.khovanovComplex_hom_ext hD R (j - 1) fun S ↦ ?_
  simp [← NatTrans.comp_app_assoc]

/-- Section-retraction identity `ι_X ≫ π_X = 𝟙` on normalized Khovanov cochain complexes. -/
@[reassoc (attr := simp)] theorem khovanovComplexAdjoinCircleInrX_comp_sndX (j : ℤ) :
    D.khovanovComplexAdjoinCircleInrX o hD hDa R j ≫
      D.khovanovComplexAdjoinCircleSndX o hD hDa R j = 𝟙 _ := by
  ext i : 1; refine D.khovanovComplex_hom_ext hD R (j + 1) fun S ↦ ?_
  simp [← NatTrans.comp_app_assoc]

/-- Orthogonality relation `ι₁ ≫ π_X = 0` on normalized Khovanov cochain complexes. -/
@[reassoc (attr := simp)] theorem khovanovComplexAdjoinCircleInlOne_comp_sndX (j : ℤ) :
    D.khovanovComplexAdjoinCircleInlOne o hD hDa R j ≫
      D.khovanovComplexAdjoinCircleSndX o hD hDa R j = 0 := by
  ext i : 1; refine D.khovanovComplex_hom_ext hD R (j - 1) fun S ↦ ?_
  simp [← NatTrans.comp_app_assoc]

/-- Orthogonality relation `ι_X ≫ π₁ = 0` on normalized Khovanov cochain complexes. -/
@[reassoc (attr := simp)] theorem khovanovComplexAdjoinCircleInrX_comp_fstOne (j : ℤ) :
    D.khovanovComplexAdjoinCircleInrX o hD hDa R j ≫
      D.khovanovComplexAdjoinCircleFstOne o hD hDa R j = 0 := by
  ext i : 1; refine D.khovanovComplex_hom_ext hD R (j + 1) fun S ↦ ?_
  simp [← NatTrans.comp_app_assoc]

/-- Completeness relation `π₁ ≫ ι₁ + π_X ≫ ι_X = 𝟙` on normalized Khovanov cochain complexes. -/
theorem khovanovComplexAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX (j : ℤ) :
    D.khovanovComplexAdjoinCircleFstOne o hD hDa R j ≫
        D.khovanovComplexAdjoinCircleInlOne o hD hDa R j +
      D.khovanovComplexAdjoinCircleSndX o hD hDa R j ≫
        D.khovanovComplexAdjoinCircleInrX o hD hDa R j = 𝟙 _ := by
  ext i : 1; refine (D.adjoinCircle o).khovanovComplex_hom_ext hDa R j fun S ↦ ?_
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
    khovanovComplexι_khovanovComplexAdjoinCircleFstOne_f_assoc,
    khovanovComplexι_khovanovComplexAdjoinCircleInlOne_f,
    khovanovComplexι_khovanovComplexAdjoinCircleSndX_f_assoc,
    khovanovComplexι_khovanovComplexAdjoinCircleInrX_f]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← NatTrans.comp_app_assoc]
  rw [← Preadditive.comp_add, ← Preadditive.add_comp, ← NatTrans.app_add,
    D.toPDCode.resolutionCubeAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX,
    NatTrans.id_app, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **Biproduct isomorphism of normalized Khovanov cochain complexes**
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)):
`C^{•, j}(D ⊔ U_o; R) ≅ C^{•, j - 1}(D; R) ⊞ C^{•, j + 1}(D; R)`. -/
def khovanovComplexAdjoinCircleBiprodIso (j : ℤ) :
    (D.adjoinCircle o).khovanovComplex hDa R j ≅
      D.khovanovComplex hD R (j - 1) ⊞ D.khovanovComplex hD R (j + 1) :=
  PDCode.biprodIsoOfData (D.khovanovComplexAdjoinCircleFstOne o hD hDa R j)
    (D.khovanovComplexAdjoinCircleSndX o hD hDa R j)
    (D.khovanovComplexAdjoinCircleInlOne o hD hDa R j)
    (D.khovanovComplexAdjoinCircleInrX o hD hDa R j) (by simp) (by simp) (by simp) (by simp)
    (D.khovanovComplexAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX o hD hDa R j)

/-- First projection of `khovanovComplexAdjoinCircleBiprodIso` is `π₁`. -/
@[reassoc (attr := simp)] theorem khovanovComplexAdjoinCircleBiprodIso_hom_fst (j : ℤ) :
    (D.khovanovComplexAdjoinCircleBiprodIso o hD hDa R j).hom ≫ biprod.fst =
      D.khovanovComplexAdjoinCircleFstOne o hD hDa R j := biprod.lift_fst _ _

/-- Second projection of `khovanovComplexAdjoinCircleBiprodIso` is `π_X`. -/
@[reassoc (attr := simp)] theorem khovanovComplexAdjoinCircleBiprodIso_hom_snd (j : ℤ) :
    (D.khovanovComplexAdjoinCircleBiprodIso o hD hDa R j).hom ≫ biprod.snd =
      D.khovanovComplexAdjoinCircleSndX o hD hDa R j := biprod.lift_snd _ _

/-- First inclusion into the inverse of `khovanovComplexAdjoinCircleBiprodIso` is `ι₁`. -/
@[reassoc (attr := simp)] theorem inl_khovanovComplexAdjoinCircleBiprodIso_inv (j : ℤ) :
    biprod.inl ≫ (D.khovanovComplexAdjoinCircleBiprodIso o hD hDa R j).inv =
      D.khovanovComplexAdjoinCircleInlOne o hD hDa R j := biprod.inl_desc _ _

/-- Second inclusion into the inverse of `khovanovComplexAdjoinCircleBiprodIso` is `ι_X`. -/
@[reassoc (attr := simp)] theorem inr_khovanovComplexAdjoinCircleBiprodIso_inv (j : ℤ) :
    biprod.inr ≫ (D.khovanovComplexAdjoinCircleBiprodIso o hD hDa R j).inv =
      D.khovanovComplexAdjoinCircleInrX o hD hDa R j := biprod.inr_desc _ _

/-- **Biproduct isomorphism of Khovanov cohomology modules**
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)):
`Kh^{i, j}(D ⊔ U_o; R) ≅ Kh^{i, j - 1}(D; R) ⊞ Kh^{i, j + 1}(D; R)`. -/
def khovanovHomologyAdjoinCircleBiprodIso (i j : ℤ) :
    (D.adjoinCircle o).khovanovHomology hDa R i j ≅
      D.khovanovHomology hD R i (j - 1) ⊞ D.khovanovHomology hD R i (j + 1) :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
    (D.khovanovComplexAdjoinCircleBiprodIso o hD hDa R j) ≪≫
    HomologicalComplex.homologyBiprodIso
      (D.khovanovComplex hD R (j - 1)) (D.khovanovComplex hD R (j + 1)) i

/-- First projection of `khovanovHomologyAdjoinCircleBiprodIso` is `homologyMap` of `π₁`. -/
@[reassoc (attr := simp)] theorem khovanovHomologyAdjoinCircleBiprodIso_hom_fst (i j : ℤ) :
    (D.khovanovHomologyAdjoinCircleBiprodIso o hD hDa R i j).hom ≫ biprod.fst =
      homologyMap (D.khovanovComplexAdjoinCircleFstOne o hD hDa R j) i := by
  change (homologyMap (biprod.lift _ _) i ≫
    (HomologicalComplex.homologyBiprodIso _ _ i).hom) ≫ biprod.fst = _
  rw [HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom, biprod.lift_fst]

/-- Second projection of `khovanovHomologyAdjoinCircleBiprodIso` is `homologyMap` of `π_X`. -/
@[reassoc (attr := simp)] theorem khovanovHomologyAdjoinCircleBiprodIso_hom_snd (i j : ℤ) :
    (D.khovanovHomologyAdjoinCircleBiprodIso o hD hDa R i j).hom ≫ biprod.snd =
      homologyMap (D.khovanovComplexAdjoinCircleSndX o hD hDa R j) i := by
  change (homologyMap (biprod.lift _ _) i ≫
    (HomologicalComplex.homologyBiprodIso _ _ i).hom) ≫ biprod.snd = _
  rw [HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom, biprod.lift_snd]

/-- First inclusion into the inverse of `khovanovHomologyAdjoinCircleBiprodIso` is `homologyMap`
of `ι₁`. -/
@[reassoc (attr := simp)] theorem inl_khovanovHomologyAdjoinCircleBiprodIso_inv (i j : ℤ) :
    biprod.inl ≫ (D.khovanovHomologyAdjoinCircleBiprodIso o hD hDa R i j).inv =
      homologyMap (D.khovanovComplexAdjoinCircleInlOne o hD hDa R j) i := by
  rw [← cancel_mono (D.khovanovHomologyAdjoinCircleBiprodIso o hD hDa R i j).hom]
  apply biprod.hom_ext <;> simp [← homologyMap_comp]

/-- Second inclusion into the inverse of `khovanovHomologyAdjoinCircleBiprodIso` is `homologyMap`
of `ι_X`. -/
@[reassoc (attr := simp)] theorem inr_khovanovHomologyAdjoinCircleBiprodIso_inv (i j : ℤ) :
    biprod.inr ≫ (D.khovanovHomologyAdjoinCircleBiprodIso o hD hDa R i j).inv =
      homologyMap (D.khovanovComplexAdjoinCircleInrX o hD hDa R j) i := by
  rw [← cancel_mono (D.khovanovHomologyAdjoinCircleBiprodIso o hD hDa R i j).hom]
  apply biprod.hom_ext <;> simp [← homologyMap_comp]

/-- **Rank additivity of Khovanov cohomology under adjoining a disjoint circle**
(`\label{thm:khovanov-adjoin-circle-biproduct}`(i)): over any Noetherian commutative ring `R`
satisfying rank-nullity,
`rk Kh^{i, j}(D ⊔ U_o; R) = rk Kh^{i, j - 1}(D; R) + rk Kh^{i, j + 1}(D; R)`. -/
theorem finrank_khovanovHomology_adjoinCircle [IsNoetherianRing R] [HasRankNullity.{u} R]
    (i j : ℤ) :
    Module.finrank R ((D.adjoinCircle o).khovanovHomology hDa R i j) =
      Module.finrank R (D.khovanovHomology hD R i (j - 1)) +
        Module.finrank R (D.khovanovHomology hD R i (j + 1)) := by
  let e := D.khovanovHomologyAdjoinCircleBiprodIso o hD hDa R i j
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (biprod.inl ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)
  have hsp : S.Splitting :=
    { r := e.hom ≫ biprod.fst, s := biprod.inr ≫ e.inv, f_r := by simp [S], s_g := by simp [S],
      id := by
        dsimp [S]; rw [Category.assoc, Category.assoc, ← Preadditive.comp_add,
          ← Category.assoc biprod.fst, ← Category.assoc biprod.snd, ← Preadditive.add_comp,
          biprod.total, Category.id_comp, e.hom_inv_id] }
  let : Module.Finite R S.X₂ :=
    inferInstanceAs (Module.Finite R ((D.adjoinCircle o).khovanovHomology hDa R i j))
  exact hsp.shortExact.moduleCat_finrank_eq_add

end AdjoinCircleComplex

/-! ### Section 3: Marked Recovery of the Unreduced Complex from the Reduced Complex -/

section MarkedRecovery

variable {n : ℕ} (D : OrientedPDCode n) (o : Bool) (hD : D.toPDCode.IsPlanar)
  (hDa : (D.adjoinCircle o).toPDCode.IsPlanar) (R : Type u) [CommRing R]

@[reassoc] private theorem eqToHom_comp_resolutionCubeι {P Q : PDCode n} (hPQ : P = Q)
    (hP : P.IsPlanar) (hQ : Q.IsPlanar) {k₁ k₂ : ℤ} (hk : k₁ = k₂) (S : Finset (Fin n))
    (hobj : (P.resolutionCube hP R k₁).obj S = (Q.resolutionCube hQ R k₂).obj S) :
    eqToHom hobj ≫ Q.resolutionCubeι hQ R k₂ S =
      P.resolutionCubeι hP R k₁ S ≫
        eqToHom (congrArg (fun X : PDCode n ↦
          ModuleCat.of R (Khovanov.CircleTensor R (X.ResolvedCircle (PDCode.cubeState S)))) hPQ) :=
  by subst hPQ; subst hk; simp

/-- Multiplying by `X` at `D.adjoinCircleMark o` carries `ι₁` onto `ι_X`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(ii)). -/
@[reassoc] theorem khovanovComplexAdjoinCircleInlOne_comp_markX {j₁ j₂ : ℤ} (hj : j₂ = j₁ - 2) :
    D.khovanovComplexAdjoinCircleInlOne o hD hDa R j₁ ≫
        (D.adjoinCircle o).khovanovComplexMarkX (D.adjoinCircleMark o) hDa R hj =
      eqToHom (congrArg (D.khovanovComplex hD R) (show j₁ - 1 = j₂ + 1 by omega)) ≫
        D.khovanovComplexAdjoinCircleInrX o hD hDa R j₂ := by
  ext i : 1; refine D.khovanovComplex_hom_ext hD R (j₁ - 1) fun S ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    khovanovComplexι_khovanovComplexAdjoinCircleInlOne_f_assoc,
    (D.adjoinCircle o).khovanovComplexι_khovanovComplexMarkX_f]
  have hcast : ∀ (a b : ℤ) (hab : a = b),
      D.khovanovComplexι hD R a S ≫ (eqToHom (congrArg (D.khovanovComplex hD R) hab)).f i =
        eqToHom (congrArg (fun k ↦ (D.toPDCode.resolutionCube hD R k).obj S.1) (by omega)) ≫
          D.khovanovComplexι hD R b S := by rintro _ _ rfl; simp
  rw [reassoc_of% (hcast (j₁ - 1) (j₂ + 1) (by omega)),
    khovanovComplexι_khovanovComplexAdjoinCircleInrX_f]
  simp only [← Category.assoc]; congr 1
  let hDa' : D.toPDCode.adjoinCircle.IsPlanar := (D.toPDCode_adjoinCircle o) ▸ hDa
  rw [← cancel_mono (((D.adjoinCircle o).toPDCode).resolutionCubeι hDa R
    (j₂ - (D.adjoinCircle o).positiveCrossingCount +
      2 * (D.adjoinCircle o).negativeCrossingCount) S.1)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [((D.adjoinCircle o).toPDCode).resolutionCubeMarkX_app_comp_resolutionCubeι,
    eqToHom_comp_resolutionCubeι_assoc R (D.toPDCode_adjoinCircle o).symm hDa' hDa
      (adjoinCircle_bracket_index D o j₁).symm S.1 _,
    PDCode.resolutionCubeAdjoinCircleInlOne_app_comp_resolutionCubeι_assoc,
    eqToHom_comp_resolutionCubeι_assoc R rfl hD hD (by omega) S.1 _,
    eqToHom_comp_resolutionCubeι R (D.toPDCode_adjoinCircle o).symm hDa' hDa
      (adjoinCircle_bracket_index D o j₂).symm S.1 _,
    PDCode.resolutionCubeAdjoinCircleInrX_app_comp_resolutionCubeι_assoc,
    eqToHom_comp_resolutionCubeι_assoc R rfl hD hD (by omega) S.1 _]
  simp only [eqToHom_refl, Category.id_comp]; ext x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    resolvedCircle_adjoinCircleMark]
  have hcomm : ∀ (P Q : PDCode n) (hPQ : P = Q) (c : Fin P.crossinglessComponentCount) (z),
      Khovanov.circleX R (Sum.inr (finCongr (congrArg PDCode.crossinglessComponentCount hPQ) c) :
        Q.ResolvedCircle (PDCode.cubeState S.1))
        ((eqToHom (congrArg (fun X : PDCode n ↦
          ModuleCat.of R (Khovanov.CircleTensor R (X.ResolvedCircle (PDCode.cubeState S.1))))
          hPQ)).hom z) =
      (eqToHom (congrArg (fun X : PDCode n ↦
        ModuleCat.of R (Khovanov.CircleTensor R (X.ResolvedCircle (PDCode.cubeState S.1))))
        hPQ)).hom (Khovanov.circleX R (Sum.inr c) z) := by rintro _ _ rfl _ _; simp
  have hc_idx : finCongr (congrArg PDCode.crossinglessComponentCount (D.toPDCode_adjoinCircle o)
      |>.symm) D.toPDCode.adjoinCircleLastIndex =
      finCongr (by simp) (Fin.last D.crossinglessComponentCount) := by ext; simp
  rw [← hc_idx, hcomm _ _ (D.toPDCode_adjoinCircle o).symm D.toPDCode.adjoinCircleLastIndex,
    D.toPDCode.circleX_lastIndex_adjoinCircleInlOne (PDCode.cubeState S.1) R]

/-- Multiplying by `X` at `D.adjoinCircleMark o` annihilates `ι_X`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(ii)). -/
@[reassoc (attr := simp)]
theorem khovanovComplexAdjoinCircleInrX_comp_markX {j₁ j₂ : ℤ} (hj : j₂ = j₁ - 2) :
    D.khovanovComplexAdjoinCircleInrX o hD hDa R j₁ ≫
        (D.adjoinCircle o).khovanovComplexMarkX (D.adjoinCircleMark o) hDa R hj = 0 := by
  have h' : D.khovanovComplexAdjoinCircleInrX o hD hDa R j₁ =
      eqToHom (congrArg (D.khovanovComplex hD R) (show j₁ + 1 = j₁ + 2 - 1 by omega)) ≫
        D.khovanovComplexAdjoinCircleInlOne o hD hDa R (j₁ + 2) ≫
        (D.adjoinCircle o).khovanovComplexMarkX (D.adjoinCircleMark o) hDa R (by omega) := by
    rw [D.khovanovComplexAdjoinCircleInlOne_comp_markX o hD hDa R (j₁ := j₁ + 2) (j₂ := j₁)
      (by omega), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h', Category.assoc, Category.assoc,
    (D.adjoinCircle o).khovanovComplexMarkX_comp_khovanovComplexMarkX,
    Limits.comp_zero, Limits.comp_zero]

/-- Explicit factorization `X_{p_*} = π₁ ≫ ι_X`
(`\label{thm:khovanov-adjoin-circle-biproduct}`(ii)). -/
theorem khovanovComplexMarkX_adjoinCircleMark_eq (j : ℤ) :
    (D.adjoinCircle o).khovanovComplexMarkX (D.adjoinCircleMark o) hDa R
        (j := j + 1) (j' := j - 1) (by omega) =
      D.khovanovComplexAdjoinCircleFstOne o hD hDa R (j + 1) ≫
        eqToHom (congrArg (D.khovanovComplex hD R) (by omega)) ≫
        D.khovanovComplexAdjoinCircleInrX o hD hDa R (j - 1) := by
  rw [← Category.id_comp ((D.adjoinCircle o).khovanovComplexMarkX (D.adjoinCircleMark o) hDa R
      (j := j + 1) (j' := j - 1) (by omega)),
    ← D.khovanovComplexAdjoinCircleFstOne_comp_inlOne_add_sndX_comp_inrX o hD hDa R (j + 1),
    Preadditive.add_comp, Category.assoc, Category.assoc,
    D.khovanovComplexAdjoinCircleInlOne_comp_markX,
    D.khovanovComplexAdjoinCircleInrX_comp_markX, Limits.comp_zero, add_zero]

private def splitFactorizationImageIso {C : Type*} [Category* C] [Abelian C]
    {A B Y : C} (g : A ⟶ Y) (s : Y ⟶ A) (f : Y ⟶ B) (r : B ⟶ Y)
    (hsg : s ≫ g = 𝟙 Y) (hfr : f ≫ r = 𝟙 Y) {m : A ⟶ B} (hm : m = g ≫ f) : image m ≅ Y where
  hom := image.ι m ≫ r
  inv := s ≫ factorThruImage m
  hom_inv_id := by
    have hfac : image.ι m ≫ r ≫ f = image.ι m := by
      rw [← cancel_epi (factorThruImage m), image.fac_assoc, hm, Category.assoc,
        reassoc_of% hfr, ← hm, image.fac]
    rw [← cancel_mono (image.ι m), Category.id_comp]
    simp only [Category.assoc, image.fac, hm]; rw [reassoc_of% hsg, hfac]
  inv_hom_id := by
    rw [Category.assoc, image.fac_assoc, hm, Category.assoc, hfr, Category.comp_id, hsg]

/-- **Canonical recovery of the unreduced Khovanov cochain complex from the reduced complex**
marked on the adjoined circle (`\label{thm:khovanov-adjoin-circle-biproduct}`(ii)):
`C_red^{•, j}(D ⊔ U_o, p_*; R) ≅ C^{•, j}(D; R)`. -/
def reducedKhovanovComplexAdjoinCircleIso (j : ℤ) :
    (D.adjoinCircle o).reducedKhovanovComplex (D.adjoinCircleMark o) hDa R j ≅
      D.khovanovComplex hD R j :=
  eqToIso ((D.adjoinCircle o).reducedKhovanovComplex_apply (D.adjoinCircleMark o) hDa R j) ≪≫
    splitFactorizationImageIso
      (D.khovanovComplexAdjoinCircleFstOne o hD hDa R (j + 1) ≫
        eqToHom (congrArg (D.khovanovComplex hD R) (show j + 1 - 1 = j by omega)))
      (eqToHom (congrArg (D.khovanovComplex hD R) (show j = j + 1 - 1 by omega)) ≫
        D.khovanovComplexAdjoinCircleInlOne o hD hDa R (j + 1))
      (eqToHom (congrArg (D.khovanovComplex hD R) (show j = j - 1 + 1 by omega)) ≫
        D.khovanovComplexAdjoinCircleInrX o hD hDa R (j - 1))
      (D.khovanovComplexAdjoinCircleSndX o hD hDa R (j - 1) ≫
        eqToHom (congrArg (D.khovanovComplex hD R) (show j - 1 + 1 = j by omega)))
      (by simp) (by simp)
      (by rw [D.khovanovComplexMarkX_adjoinCircleMark_eq o hD hDa R j, Category.assoc,
            eqToHom_trans_assoc])

/-- Composing the inverse of `reducedKhovanovComplexAdjoinCircleIso` with `reducedKhovanovComplexι`
recovers `khovanovComplexAdjoinCircleInrX`. -/
@[reassoc (attr := simp)]
theorem reducedKhovanovComplexAdjoinCircleIso_inv_comp_ι (j : ℤ) :
    (D.reducedKhovanovComplexAdjoinCircleIso o hD hDa R (j + 1)).inv ≫
        (D.adjoinCircle o).reducedKhovanovComplexι (D.adjoinCircleMark o) hDa R j =
      D.khovanovComplexAdjoinCircleInrX o hD hDa R j := by
  rw [(D.adjoinCircle o).reducedKhovanovComplexι_def]
  dsimp only [reducedKhovanovComplexAdjoinCircleIso, splitFactorizationImageIso, Iso.trans_inv,
    eqToIso.inv]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, image.fac_assoc,
    D.khovanovComplexAdjoinCircleInlOne_comp_markX_assoc]
  have hcast : ∀ (a b : ℤ) (hab : a = b),
      eqToHom (congrArg (D.khovanovComplex hD R) (show b + 1 = a + 1 by omega)) ≫
        D.khovanovComplexAdjoinCircleInrX o hD hDa R a ≫
        eqToHom (congrArg ((D.adjoinCircle o).khovanovComplex hDa R) hab) =
      D.khovanovComplexAdjoinCircleInrX o hD hDa R b := by rintro _ _ rfl; simp
  exact hcast (j + 1 - 1) j (by omega)

/-- Composing `reducedKhovanovComplexπ` with `reducedKhovanovComplexAdjoinCircleIso` recovers
`khovanovComplexAdjoinCircleFstOne`. -/
@[reassoc (attr := simp)]
theorem π_comp_reducedKhovanovComplexAdjoinCircleIso_hom (j : ℤ) :
    (D.adjoinCircle o).reducedKhovanovComplexπ (D.adjoinCircleMark o) hDa R j ≫
        (D.reducedKhovanovComplexAdjoinCircleIso o hD hDa R (j - 1)).hom =
      D.khovanovComplexAdjoinCircleFstOne o hD hDa R j := by
  rw [(D.adjoinCircle o).reducedKhovanovComplexπ_def]
  dsimp only [reducedKhovanovComplexAdjoinCircleIso, splitFactorizationImageIso, Iso.trans_hom,
    eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, image.fac_assoc]
  rw [D.khovanovComplexMarkX_adjoinCircleMark_eq o hD hDa R (j - 1)]
  simp only [Category.assoc, khovanovComplexAdjoinCircleInrX_comp_sndX_assoc, eqToHom_trans]
  have hcast : ∀ (a b : ℤ) (hab : a = b),
      eqToHom (congrArg ((D.adjoinCircle o).khovanovComplex hDa R) hab) ≫
        D.khovanovComplexAdjoinCircleFstOne o hD hDa R b ≫
        eqToHom (congrArg (D.khovanovComplex hD R) (show b - 1 = a - 1 by omega)) =
      D.khovanovComplexAdjoinCircleFstOne o hD hDa R a := by rintro _ _ rfl; simp
  exact hcast j (j - 1 + 1) (by omega)

/-- **Canonical recovery of unreduced Khovanov cohomology from reduced Khovanov cohomology**
marked on the adjoined circle (`\label{thm:khovanov-adjoin-circle-biproduct}`(ii)):
`Kh_red^{i, j}(D ⊔ U_o, p_*; R) ≅ Kh^{i, j}(D; R)`. -/
def reducedKhovanovHomologyAdjoinCircleIso (i j : ℤ) :
    (D.adjoinCircle o).reducedKhovanovHomology (D.adjoinCircleMark o) hDa R i j ≅
      D.khovanovHomology hD R i j :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
    (D.reducedKhovanovComplexAdjoinCircleIso o hD hDa R j)

/-- Forward morphism of `reducedKhovanovHomologyAdjoinCircleIso` is `homologyMap` of the
underlying cochain isomorphism. -/
@[simp] theorem reducedKhovanovHomologyAdjoinCircleIso_hom (i j : ℤ) :
    (D.reducedKhovanovHomologyAdjoinCircleIso o hD hDa R i j).hom =
      homologyMap (D.reducedKhovanovComplexAdjoinCircleIso o hD hDa R j).hom i := (rfl)

/-- Inverse morphism of `reducedKhovanovHomologyAdjoinCircleIso` is `homologyMap` of the inverse
cochain isomorphism. -/
@[simp] theorem reducedKhovanovHomologyAdjoinCircleIso_inv (i j : ℤ) :
    (D.reducedKhovanovHomologyAdjoinCircleIso o hD hDa R i j).inv =
      homologyMap (D.reducedKhovanovComplexAdjoinCircleIso o hD hDa R j).inv i := (rfl)

end MarkedRecovery

/-! ### Section 4: Graded Euler Characteristic and Multiplicativity on Disjoint Unions -/

section EulerCharAndDisjointUnion

/-- **Graded Khovanov Euler characteristic under adjoining a disjoint circle**
(`\label{thm:khovanov-adjoin-circle-biproduct}`(iii)): over any Noetherian commutative ring `R`
satisfying rank-nullity, `χ_q Kh(D ⊔ U_o; R) = (q + q⁻¹) χ_q Kh(D; R)`. -/
theorem khovanovEulerChar_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (o : Bool)
    (hD : D.toPDCode.IsPlanar) (hDa : (D.adjoinCircle o).toPDCode.IsPlanar)
    (R : Type u) [CommRing R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    (D.adjoinCircle o).khovanovEulerChar hDa R = (T 1 + T (-1)) * D.khovanovEulerChar hD R := by
  ext j
  rw [(D.adjoinCircle o).coeff_khovanovEulerChar_eq_sum hDa R j, add_mul,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul, coeff_T_mul, sub_neg_eq_add,
    D.coeff_khovanovEulerChar_eq_sum hD R (j - 1),
    D.coeff_khovanovEulerChar_eq_sum hD R (j + 1), positiveCrossingCount_adjoinCircle,
    negativeCrossingCount_adjoinCircle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [D.finrank_khovanovHomology_adjoinCircle o hD hDa R i j, Nat.cast_add, mul_add]

private theorem card_filter_false_append {n m : ℕ} (s : Fin n → Bool) (t : Fin m → Bool) :
    #{i : Fin (n + m) | Fin.append s t i = false} =
      #{i : Fin n | s i = false} + #{i : Fin m | t i = false} := by
  simp only [Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **Multiplicativity of the enhanced state sum on arbitrary disjoint unions**
(`\label{prop:khovanov-disjoint-union-euler-char}`(i)): `(D ⊔ E).enhancedStateSum =
D.enhancedStateSum * E.enhancedStateSum` (including empty diagrams). -/
@[simp]
theorem enhancedStateSum_disjointUnion {n m : ℕ} (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).enhancedStateSum = D.enhancedStateSum * E.enhancedStateSum := by
  rw [enhancedStateSum_eq_sum, D.enhancedStateSum_eq_sum, E.enhancedStateSum_eq_sum,
    ← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have happ : Fin.appendEquiv n m (s, t) = Fin.append s t := funext (Fin.appendEquiv_apply n m _)
  have hloop : (D.disjointUnion E).toPDCode.stateLoopCount (Fin.append s t) =
      D.toPDCode.stateLoopCount s + E.toPDCode.stateLoopCount t := by
    simp [PDCode.stateLoopCount_disjointUnion, Function.comp_def]
  have hdeg : (D.disjointUnion E).stateCochainDegree (Fin.append s t) =
      D.stateCochainDegree s + E.stateCochainDegree t := by
    rw [stateCochainDegree_def, stateCochainDegree_def, stateCochainDegree_def,
      card_filter_false_append, negativeCrossingCount_disjointUnion]; push_cast; ring
  have hsh : (D.disjointUnion E).stateQuantumShift (Fin.append s t) =
      D.stateQuantumShift s + E.stateQuantumShift t := by
    rw [stateQuantumShift_def, stateQuantumShift_def, stateQuantumShift_def,
      card_filter_false_append, positiveCrossingCount_disjointUnion,
      negativeCrossingCount_disjointUnion]; push_cast; ring
  rw [happ, hdeg, hsh, hloop, Int.negOnePow_add, T_add, pow_add]
  simp only [Units.smul_def, Units.val_mul, zsmul_eq_mul, Int.cast_mul]; ring

/-- A disjoint union of oriented diagrams is planar if and only if both summands are planar
(`\label{prop:khovanov-disjoint-union-euler-char}`(ii)). -/
theorem isPlanar_disjointUnion {n m : ℕ} (D : OrientedPDCode n) (E : OrientedPDCode m) :
    (D.disjointUnion E).toPDCode.IsPlanar ↔ D.toPDCode.IsPlanar ∧ E.toPDCode.IsPlanar := by
  rw [toPDCode_disjointUnion, PDCode.isPlanar_disjointUnion]

/-- **Multiplicativity of the graded Khovanov Euler characteristic on disjoint unions**
(`\label{prop:khovanov-disjoint-union-euler-char}`(ii)): over any Noetherian commutative ring `R`
satisfying rank-nullity, `χ_q Kh(D ⊔ E; R) = χ_q Kh(D; R) * χ_q Kh(E; R)`. -/
theorem khovanovEulerChar_disjointUnion {n m : ℕ} (D : OrientedPDCode n) (E : OrientedPDCode m)
    (hD : D.toPDCode.IsPlanar) (hE : E.toPDCode.IsPlanar)
    (hDE : (D.disjointUnion E).toPDCode.IsPlanar)
    (R : Type u) [CommRing R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    (D.disjointUnion E).khovanovEulerChar hDE R =
      D.khovanovEulerChar hD R * E.khovanovEulerChar hE R := by
  rw [(D.disjointUnion E).khovanovEulerChar_eq_enhancedStateSum hDE R,
    D.khovanovEulerChar_eq_enhancedStateSum hD R, E.khovanovEulerChar_eq_enhancedStateSum hE R,
    enhancedStateSum_disjointUnion]

end EulerCharAndDisjointUnion

/-! ### Section 5: Non-Vacuity Witness on the Two-Component Unlink -/

section Witness

/-- Active `[Nontrivial]` non-vacuity witness on the two-component unlink
`U₂ = (unknot true).adjoinCircle true` over `ℤ`: `Kh^{0, 0}(U₂; ℤ)` is nontrivial of rank `2`,
its marked reduction `Kh_red^{0, 1}(U₂, p_*; ℤ)` is nontrivial of rank `1`, and
`χ_q Kh(U₂; ℤ) = (q + q⁻¹)²`. -/
theorem nontrivial_khovanovHomology_twoComponentUnlink_int :
    let D := unknot true
    let hD : D.toPDCode.IsPlanar := PDCode.isPlanar_of_zero _
    let hDa : (D.adjoinCircle true).toPDCode.IsPlanar := (D.isPlanar_adjoinCircle true).mpr hD
    Nontrivial ((D.adjoinCircle true).khovanovHomology hDa ℤ 0 0) ∧
      Module.finrank ℤ ((D.adjoinCircle true).khovanovHomology hDa ℤ 0 0) = 2 ∧
      Nontrivial ((D.adjoinCircle true).reducedKhovanovHomology
        (D.adjoinCircleMark true) hDa ℤ 0 1) ∧
      Module.finrank ℤ ((D.adjoinCircle true).reducedKhovanovHomology
        (D.adjoinCircleMark true) hDa ℤ 0 1) = 1 ∧
      (D.adjoinCircle true).khovanovEulerChar hDa ℤ = (T 1 + T (-1)) ^ 2 := by
  intro D hD hDa
  have hPos := khovanovComplexHomologyUnknotIso ℤ true hD (j := 1) (Or.inl rfl)
  have hNeg := khovanovComplexHomologyUnknotIso ℤ true hD (j := -1) (Or.inr rfl)
  have hR00 : Module.finrank ℤ ((D.adjoinCircle true).khovanovHomology hDa ℤ 0 0) = 2 := by
    rw [D.finrank_khovanovHomology_adjoinCircle true hD hDa ℤ 0 0, zero_sub, zero_add,
      hNeg.toLinearEquiv.finrank_eq, hPos.toLinearEquiv.finrank_eq, Module.finrank_self]
  have hRed := D.reducedKhovanovHomologyAdjoinCircleIso true hD hDa ℤ 0 1 ≪≫ hPos
  refine ⟨by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      have h0 : Module.finrank ℤ ((D.adjoinCircle true).khovanovHomology hDa ℤ 0 0) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega,
    hR00, hRed.toLinearEquiv.toEquiv.nontrivial,
    hRed.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ), ?_⟩
  rw [D.khovanovEulerChar_adjoinCircle true hD hDa ℤ,
    D.khovanovEulerChar_eq_enhancedStateSum hD ℤ, enhancedStateSum_unknot, sq]

end Witness

end OrientedPDCode

end TauCeti
