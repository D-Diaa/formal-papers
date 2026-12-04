/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Cellular Cosheaves on Abstract Simplicial Precomplexes

This module develops cellular cosheaves on abstract simplicial precomplexes, subcomplex
restrictions, cellular cosheaf chain complexes over arbitrary associative unital rings,
functoriality under subcomplex inclusions and natural transformations, and cellular cosheaf
homology.

## Main definitions

- `PaperLib.PreAbstractSimplicialComplex.Face`,
  `PaperLib.PreAbstractSimplicialComplex.Face.mapOfLE`: face poset category of an abstract
  simplicial precomplex and functorial inclusions along `L ≤ K`.
- `PaperLib.AlgebraicTopology.CellularCosheaf`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.restrict`: cellular cosheaves `(Face K)ᵒᵖ ⥤ C` and
  restriction functors along subcomplex inclusions.
- `PaperLib.AlgebraicTopology.CellularCosheaf.chainGroup`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.chainBoundary`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.chainComplex`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.chainMap`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.mapChainComplex`: cellular cosheaf chain complex
  over a ring `R` and chain maps induced by subcomplex inclusions and cosheaf morphisms.
- `PaperLib.AlgebraicTopology.CellularCosheaf.homology`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.homologyMap`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.mapHomology`: cellular cosheaf homology modules and
  induced homomorphisms.
- `PaperLib.AlgebraicTopology.CellularCosheaf.cosheafHomology`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.cosheafHomologyMap`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.mapCosheafHomology`: orientation-free cellular
  cosheaf homology and induced homomorphisms.

## Main results

- `PaperLib.AlgebraicTopology.CellularCosheaf.chainBoundary_comp_chainBoundary`: nilpotency
  `d_{n+1} ≫ d_n = 0` of the cellular cosheaf boundary homomorphism.
- `PaperLib.AlgebraicTopology.CellularCosheaf.chainComplexOrderIso`,
  `PaperLib.AlgebraicTopology.CellularCosheaf.homologyOrderIso`: canonical isomorphisms of chain
  complexes and homology modules under change of vertex ordering, natural in subcomplex inclusions
  and cosheaf morphisms.

## References

- J. Curry, *Sheaves, Cosheaves and Applications*, PhD thesis, University of Pennsylvania, 2014,
  DOI: 10.48550/arXiv.1303.3255.
- J. Curry, *Dualities between cellular sheaves and cosheaves*, Journal of Pure and Applied
  Algebra, 2017, DOI: 10.1016/j.jpaa.2017.06.001.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer-Verlag, Berlin, 2006,
  DOI: 10.1007/3-540-27950-4.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace PaperLib.PreAbstractSimplicialComplex

/-! ### Face category and codimension-one faces on precomplexes -/

section FaceCategory

variable {V : Type*}

/-- Bundled face of an abstract simplicial precomplex `K`. -/
abbrev Face (K : PreAbstractSimplicialComplex V) := TauCeti.SetLike.Face K

/-- Functorial inclusion of face posets induced by a subcomplex inclusion `h : L ≤ K`. -/
@[expose]
def Face.mapOfLE {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) : Face L ⥤ Face K where
  obj σ := ⟨σ.1, h σ.2⟩
  map f := homOfLE f.le
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.Face.mapOfLE`. -/
lemma Face.mapOfLE_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) :
    Face.mapOfLE h =
      { obj := fun σ ↦ ⟨σ.1, h σ.2⟩
        map := fun f ↦ homOfLE f.le
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
lemma Face.mapOfLE_obj_coe {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) (σ : Face L) :
    ((Face.mapOfLE h).obj σ : Finset V) = (σ : Finset V) := rfl

@[simp, grind =]
lemma Face.mapOfLE_id (K : PreAbstractSimplicialComplex V) :
    Face.mapOfLE (le_refl K) = 𝟭 (Face K) := rfl

@[simp, grind =]
lemma Face.mapOfLE_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) :
    Face.mapOfLE h₁₂ ⋙ Face.mapOfLE h₂₃ = Face.mapOfLE (h₁₂.trans h₂₃) := rfl

end FaceCategory

namespace Simplex

variable {V : Type*}

/-- Underlying bundled face `TauCeti.SetLike.Face K` of a `k`-simplex `σ : K.Simplex k`. -/
@[expose]
def toFace {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) : Face K :=
  ⟨σ.1, σ.2.1⟩

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.Simplex.toFace`. -/
lemma toFace_def {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    toFace σ = ⟨σ.1, σ.2.1⟩ := rfl

@[simp, grind =]
lemma coe_toFace {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    (toFace σ : Finset V) = σ.1 := rfl

@[simp, grind =]
lemma mapOfLE_toFace {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {k : ℕ}
    (σ : L.Simplex k) :
    toFace (σ.mapOfLE h) = (Face.mapOfLE h).obj (toFace σ) := rfl

variable [LinearOrder V]

/-- Increasing vertex enumeration `Fin (k + 1) ↪ V` of a `k`-simplex `σ : K.Simplex k`. -/
def vertexEmbedding {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    Fin (k + 1) ↪ V :=
  (σ.1.orderEmbOfFin σ.2.2).toEmbedding

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.Simplex.vertexEmbedding`. -/
lemma vertexEmbedding_def {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    vertexEmbedding σ = (σ.1.orderEmbOfFin σ.2.2).toEmbedding := by
  rfl

lemma strictMono_vertexEmbedding {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    StrictMono (vertexEmbedding σ) :=
  (σ.1.orderEmbOfFin σ.2.2).strictMono

@[simp]
lemma vertexEmbedding_mem {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k)
    (j : Fin (k + 1)) :
    vertexEmbedding σ j ∈ σ.1 :=
  Finset.orderEmbOfFin_mem σ.1 σ.2.2 j

@[simp]
lemma image_vertexEmbedding {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex k) :
    Finset.univ.image (vertexEmbedding σ) = σ.1 :=
  Finset.image_orderEmbOfFin_univ σ.1 σ.2.2

/-- Codimension-one face obtained by deleting the `j`-th vertex in increasing order. -/
@[expose]
def face {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex (k + 1))
    (j : Fin (k + 2)) : K.Simplex k :=
  ⟨σ.1.erase (vertexEmbedding σ j), by
    have hcard : (σ.1.erase (vertexEmbedding σ j)).card = k + 1 := by
      rw [Finset.card_erase_of_mem (vertexEmbedding_mem σ j), σ.2.2, Nat.add_sub_cancel]
    refine ⟨(K.isRelLowerSet_faces σ.2.1).2 (Finset.erase_subset _ _) ?_, hcard⟩
    exact Finset.card_pos.mp (hcard.trans_gt (Nat.zero_lt_succ k))⟩

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.Simplex.face`. -/
lemma face_def {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex (k + 1))
    (j : Fin (k + 2)) :
    face σ j = ⟨σ.1.erase (vertexEmbedding σ j), (face σ j).2⟩ := rfl

@[simp, grind =]
lemma coe_face {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex (k + 1))
    (j : Fin (k + 2)) :
    (face σ j).1 = σ.1.erase (vertexEmbedding σ j) := rfl

/-- Face order relation `toFace (face σ j) ≤ toFace σ`. -/
lemma face_le {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex (k + 1))
    (j : Fin (k + 2)) :
    toFace (face σ j) ≤ toFace σ :=
  Finset.erase_subset _ _

@[simp]
lemma vertexEmbedding_face {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex (k + 1))
    (j : Fin (k + 2)) :
    ⇑(vertexEmbedding (face σ j)) = vertexEmbedding σ ∘ j.succAbove := by
  symm
  apply Finset.orderEmbOfFin_unique (face σ j).2.2
  · intro i
    rw [coe_face, Finset.mem_erase]
    exact ⟨fun h ↦ j.succAbove_ne i ((vertexEmbedding σ).injective h),
      vertexEmbedding_mem σ (j.succAbove i)⟩
  · exact (strictMono_vertexEmbedding σ).comp (Fin.strictMono_succAbove j)

/-- Semisimplicial face identity for iterated vertex deletion. -/
lemma face_face {K : PreAbstractSimplicialComplex V} {k : ℕ} (σ : K.Simplex (k + 2))
    (i : Fin (k + 3)) (j : Fin (k + 2)) :
    face (face σ i) j = face (face σ (i.succAbove j)) (j.predAbove i) := by
  apply Subtype.ext
  rw [coe_face, coe_face, coe_face, coe_face]
  rw [congrFun (vertexEmbedding_face σ i) j,
    congrFun (vertexEmbedding_face σ (i.succAbove j)) (j.predAbove i)]
  simp only [Function.comp_apply, Fin.succAbove_succAbove_predAbove]
  exact Finset.erase_right_comm

@[simp]
lemma mapOfLE_face {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {k : ℕ}
    (σ : L.Simplex (k + 1)) (j : Fin (k + 2)) :
    face (σ.mapOfLE h) j = (face σ j).mapOfLE h :=
  Subtype.ext rfl

end Simplex

end PaperLib.PreAbstractSimplicialComplex

namespace PaperLib.AlgebraicTopology

open PaperLib.PreAbstractSimplicialComplex

/-! ### Cellular cosheaves and their chain complexes -/

/-- A `C`-valued cellular cosheaf on an abstract simplicial precomplex `K`, given by a contravariant
functor `(Face K)ᵒᵖ ⥤ C` assigning corestriction maps `F(τ) ⟶ F(σ)` for faces `σ ≤ τ`. -/
abbrev CellularCosheaf {V : Type*} (K : PreAbstractSimplicialComplex V) (C : Type*)
    [Category C] :=
  (Face K)ᵒᵖ ⥤ C

namespace CellularCosheaf

section Restriction

variable {V : Type*} {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
  (C : Type*) [Category C]

/-- Restriction of a cellular cosheaf along a subcomplex inclusion `h : L ≤ K`. -/
@[expose]
def restrict : CellularCosheaf K C ⥤ CellularCosheaf L C :=
  (Functor.whiskeringLeft (Face L)ᵒᵖ (Face K)ᵒᵖ C).obj (Face.mapOfLE h).op

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.restrict`. -/
lemma restrict_def :
    restrict h C = (Functor.whiskeringLeft (Face L)ᵒᵖ (Face K)ᵒᵖ C).obj (Face.mapOfLE h).op :=
  rfl

@[simp, grind =]
lemma restrict_obj_obj (F : CellularCosheaf K C) (σ : (Face L)ᵒᵖ) :
    ((restrict h C).obj F).obj σ = F.obj (op ((Face.mapOfLE h).obj σ.unop)) := rfl

@[simp, grind =]
lemma restrict_obj_map (F : CellularCosheaf K C) {σ τ : (Face L)ᵒᵖ} (f : σ ⟶ τ) :
    ((restrict h C).obj F).map f = F.map (homOfLE f.unop.le).op := rfl

@[simp]
lemma restrict_id (F : CellularCosheaf K C) :
    (restrict (le_refl K) C).obj F = F := rfl

@[simp]
lemma restrict_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (F : CellularCosheaf L₃ C) :
    (restrict h₁₂ C).obj ((restrict h₂₃ C).obj F) = (restrict (h₁₂.trans h₂₃) C).obj F := rfl

end Restriction

section ChainGroups

variable {V : Type*} (K : PreAbstractSimplicialComplex V)
  {R : Type*} [Ring R] (F : CellularCosheaf K (ModuleCat R))

/-- Degree-`n` chain module `⨁_{σ ∈ K_n} F(σ)` of a cellular cosheaf `F` on `K`. -/
@[expose]
def chainGroup (n : ℕ) : ModuleCat R :=
  ∐ fun σ : K.Simplex n ↦ F.obj (op (Simplex.toFace σ))

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.chainGroup`. -/
lemma chainGroup_def (n : ℕ) :
    chainGroup K F n = ∐ fun σ : K.Simplex n ↦ F.obj (op (Simplex.toFace σ)) := rfl

/-- Canonical summand inclusion `F(σ) ⟶ C_n(K; F)` for an `n`-simplex `σ : K.Simplex n`. -/
def ιChainGroup {n : ℕ} (σ : K.Simplex n) :
    F.obj (op (Simplex.toFace σ)) ⟶ chainGroup K F n :=
  Sigma.ι (fun τ : K.Simplex n ↦ F.obj (op (Simplex.toFace τ))) σ

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.ιChainGroup`. -/
lemma ιChainGroup_def {n : ℕ} (σ : K.Simplex n) :
    ιChainGroup K F σ = Sigma.ι (fun τ : K.Simplex n ↦ F.obj (op (Simplex.toFace τ))) σ := by
  rfl

@[ext]
lemma chainGroup_hom_ext {n : ℕ} {M : ModuleCat R}
    {f g : chainGroup K F n ⟶ M}
    (h : ∀ σ : K.Simplex n, ιChainGroup K F σ ≫ f = ιChainGroup K F σ ≫ g) :
    f = g :=
  Sigma.hom_ext _ _ h

/-- Universal property morphism out of `chainGroup K F n` from a simplex-indexed family. -/
def chainGroupDesc {n : ℕ} {M : ModuleCat R}
    (f : ∀ σ : K.Simplex n, F.obj (op (Simplex.toFace σ)) ⟶ M) :
    chainGroup K F n ⟶ M :=
  Sigma.desc f

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.chainGroupDesc`. -/
lemma chainGroupDesc_def {n : ℕ} {M : ModuleCat R}
    (f : ∀ σ : K.Simplex n, F.obj (op (Simplex.toFace σ)) ⟶ M) :
    chainGroupDesc K F f = Sigma.desc f := by
  rfl

@[reassoc (attr := simp)]
lemma ιChainGroup_comp_desc {n : ℕ} {M : ModuleCat R}
    (f : ∀ σ : K.Simplex n, F.obj (op (Simplex.toFace σ)) ⟶ M) (σ : K.Simplex n) :
    ιChainGroup K F σ ≫ chainGroupDesc K F f = f σ :=
  Sigma.ι_comp_desc f σ

end ChainGroups

section SingleChainComplex

variable {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
  {R : Type*} [Ring R] (F : CellularCosheaf K (ModuleCat R))

/-- Cellular cosheaf boundary homomorphism `d_n : C_{n+1}(K; F) ⟶ C_n(K; F)`. -/
def chainBoundary (n : ℕ) : chainGroup K F (n + 1) ⟶ chainGroup K F n :=
  chainGroupDesc K F fun σ : K.Simplex (n + 1) ↦
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
      (F.map (homOfLE (Simplex.face_le σ j)).op ≫ ιChainGroup K F (Simplex.face σ j))

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.chainBoundary`. -/
lemma chainBoundary_def (n : ℕ) :
    chainBoundary K F n =
      chainGroupDesc K F fun σ : K.Simplex (n + 1) ↦
        ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          (F.map (homOfLE (Simplex.face_le σ j)).op ≫ ιChainGroup K F (Simplex.face σ j)) := by
  rfl

@[reassoc (attr := simp)]
lemma ιChainGroup_comp_chainBoundary (n : ℕ) (σ : K.Simplex (n + 1)) :
    ιChainGroup K F σ ≫ chainBoundary K F n =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (F.map (homOfLE (Simplex.face_le σ j)).op ≫ ιChainGroup K F (Simplex.face σ j)) :=
  ιChainGroup_comp_desc K F _ σ

/-- Nilpotency `d_{n+1} ≫ d_n = 0` of the cellular cosheaf boundary. -/
@[reassoc (attr := simp)]
theorem chainBoundary_comp_chainBoundary (n : ℕ) :
    chainBoundary K F (n + 1) ≫ chainBoundary K F n = 0 := by
  refine chainGroup_hom_ext K F fun σ ↦ ?_
  rw [ιChainGroup_comp_chainBoundary_assoc, Preadditive.sum_comp, Limits.comp_zero]
  simp_rw [Preadditive.zsmul_comp, Category.assoc, ιChainGroup_comp_chainBoundary,
    Preadditive.comp_sum, Preadditive.comp_zsmul, ← Category.assoc, ← F.map_comp,
    ← op_comp, homOfLE_comp]
  refine TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦
      F.map (homOfLE ((Simplex.face_le (Simplex.face σ i) j).trans (Simplex.face_le σ i))).op ≫
        ιChainGroup K F (Simplex.face (Simplex.face σ i) j))
    fun i j hij ↦ ?_
  have hface :
      Simplex.face (Simplex.face σ i.castSucc) j = Simplex.face (Simplex.face σ j.succ) i := by
    simpa [Fin.succAbove_castSucc_of_le i j hij, Fin.predAbove_castSucc_of_le j i hij] using
      Simplex.face_face σ i.castSucc j
  suffices ∀ (τ₁ τ₂ : K.Simplex n)
      (h₁ : Simplex.toFace τ₁ ≤ Simplex.toFace σ)
      (h₂ : Simplex.toFace τ₂ ≤ Simplex.toFace σ),
      τ₁ = τ₂ → F.map (homOfLE h₁).op ≫ ιChainGroup K F τ₁ =
        F.map (homOfLE h₂).op ≫ ιChainGroup K F τ₂ from
    this _ _ _ _ hface.symm
  rintro τ _ h₁ h₂ rfl
  rfl

/-- The cellular cosheaf chain complex `C_•(K; F)` in `ChainComplex (ModuleCat R) ℕ`. -/
@[expose]
def chainComplex : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (chainGroup K F) (chainBoundary K F)
    (chainBoundary_comp_chainBoundary K F)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.chainComplex`. -/
lemma chainComplex_def :
    chainComplex K F =
      ChainComplex.of (chainGroup K F) (chainBoundary K F)
        (chainBoundary_comp_chainBoundary K F) := rfl

@[simp, grind =]
lemma chainComplex_X (n : ℕ) :
    (chainComplex K F).X n = chainGroup K F n := rfl

@[simp, grind =]
lemma chainComplex_d (n : ℕ) :
    (chainComplex K F).d (n + 1) n = chainBoundary K F n := by
  simp [chainComplex]

/-- Degree-`n` cellular cosheaf homology module `H_n(K; F)`. -/
@[expose]
def homology (n : ℕ) : ModuleCat R :=
  (chainComplex K F).homology n

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.homology`. -/
lemma homology_def (n : ℕ) :
    homology K F n = (chainComplex K F).homology n := rfl

end SingleChainComplex

section Functoriality

variable {V : Type*} [LinearOrder V] {R : Type*} [Ring R]

/-- Chain map `C_•(L; F|_L) ⟶ C_•(K; F)` induced by a subcomplex inclusion `h : L ≤ K`. -/
@[expose]
def chainMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (F : CellularCosheaf K (ModuleCat R)) :
    chainComplex L ((restrict h (ModuleCat R)).obj F) ⟶ chainComplex K F where
  f n := chainGroupDesc L ((restrict h (ModuleCat R)).obj F) fun σ : L.Simplex n ↦
    (ιChainGroup K F (σ.mapOfLE h) :
      ((restrict h (ModuleCat R)).obj F).obj (op (Simplex.toFace σ)) ⟶ chainGroup K F n)
  comm' := by
    rintro _ n rfl
    refine chainGroup_hom_ext _ _ fun σ ↦ ?_
    simp only [chainComplex_X, chainComplex_d]
    have hdesc : ∀ {m : ℕ} (τ : L.Simplex m),
        ιChainGroup L ((restrict h (ModuleCat R)).obj F) τ ≫
          chainGroupDesc L ((restrict h (ModuleCat R)).obj F) (fun τ' : L.Simplex m ↦
            (ιChainGroup K F (τ'.mapOfLE h) :
              ((restrict h (ModuleCat R)).obj F).obj (op (Simplex.toFace τ')) ⟶
                chainGroup K F m)) =
          ιChainGroup K F (τ.mapOfLE h) := fun τ ↦
      ιChainGroup_comp_desc L ((restrict h (ModuleCat R)).obj F) _ τ
    rw [← Category.assoc, hdesc σ]
    change ιChainGroup K F (σ.mapOfLE h) ≫ chainBoundary K F n =
      ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫
        chainBoundary L ((restrict h (ModuleCat R)).obj F) n ≫
        chainGroupDesc L ((restrict h (ModuleCat R)).obj F) _
    rw [ιChainGroup_comp_chainBoundary, ιChainGroup_comp_chainBoundary_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Preadditive.zsmul_comp, Category.assoc, hdesc (Simplex.face σ j)]
    rfl

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.chainMap`. -/
lemma chainMap_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (F : CellularCosheaf K (ModuleCat R)) :
    chainMap h F =
      { f := fun n ↦ chainGroupDesc L ((restrict h (ModuleCat R)).obj F)
          fun σ : L.Simplex n ↦
            (ιChainGroup K F (σ.mapOfLE h) :
              ((restrict h (ModuleCat R)).obj F).obj (op (Simplex.toFace σ)) ⟶
                chainGroup K F n)
        comm' := (chainMap h F).comm' } := rfl

@[reassoc (attr := simp)]
lemma ιChainGroup_comp_chainMap_f {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) (σ : L.Simplex n) :
    ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫ (chainMap h F).f n =
      ιChainGroup K F (σ.mapOfLE h) :=
  ιChainGroup_comp_desc L ((restrict h (ModuleCat R)).obj F) _ σ

@[simp]
lemma chainMap_id (K : PreAbstractSimplicialComplex V)
    (F : CellularCosheaf K (ModuleCat R)) :
    chainMap (le_refl K) F = 𝟙 (chainComplex K F) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ chainGroup_hom_ext _ _ fun σ ↦ ?_
  rw [ιChainGroup_comp_chainMap_f]
  exact (Category.comp_id _).symm

lemma chainMap_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (F : CellularCosheaf L₃ (ModuleCat R)) :
    chainMap (h₁₂.trans h₂₃) F =
      chainMap h₁₂ ((restrict h₂₃ (ModuleCat R)).obj F) ≫ chainMap h₂₃ F := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ chainGroup_hom_ext _ _ fun σ ↦ ?_
  have h1 : ιChainGroup L₁ ((restrict (h₁₂.trans h₂₃) (ModuleCat R)).obj F) σ ≫
      (chainMap h₁₂ ((restrict h₂₃ (ModuleCat R)).obj F)).f n =
      ιChainGroup L₂ ((restrict h₂₃ (ModuleCat R)).obj F) (σ.mapOfLE h₁₂) :=
    ιChainGroup_comp_chainMap_f h₁₂ ((restrict h₂₃ (ModuleCat R)).obj F) n σ
  have h2 : ιChainGroup L₂ ((restrict h₂₃ (ModuleCat R)).obj F) (σ.mapOfLE h₁₂) ≫
      (chainMap h₂₃ F).f n = ιChainGroup L₃ F (σ.mapOfLE (h₁₂.trans h₂₃)) :=
    ιChainGroup_comp_chainMap_f h₂₃ F n (σ.mapOfLE h₁₂)
  exact (ιChainGroup_comp_chainMap_f (h₁₂.trans h₂₃) F n σ).trans
    (((congrArg (· ≫ (chainMap h₂₃ F).f n) h1).trans h2).symm.trans (Category.assoc _ _ _))

/-- Chain map `C_•(K; F) ⟶ C_•(K; G)` induced by a morphism of cellular cosheaves `α : F ⟶ G`. -/
@[expose]
def mapChainComplex {K : PreAbstractSimplicialComplex V}
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) :
    chainComplex K F ⟶ chainComplex K G where
  f n :=
    chainGroupDesc K F fun σ : K.Simplex n ↦ α.app (op (Simplex.toFace σ)) ≫ ιChainGroup K G σ
  comm' := by
    rintro _ n rfl
    refine chainGroup_hom_ext _ _ fun σ ↦ ?_
    simp only [chainComplex_X, chainComplex_d]
    rw [ιChainGroup_comp_desc_assoc, Category.assoc, ιChainGroup_comp_chainBoundary,
      Preadditive.comp_sum, ιChainGroup_comp_chainBoundary_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, ιChainGroup_comp_desc,
      ← Category.assoc, ← Category.assoc, α.naturality (homOfLE (Simplex.face_le σ j)).op]

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.mapChainComplex`. -/
lemma mapChainComplex_def {K : PreAbstractSimplicialComplex V}
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) :
    mapChainComplex α =
      { f := fun n ↦ chainGroupDesc K F fun σ : K.Simplex n ↦
          α.app (op (Simplex.toFace σ)) ≫ ιChainGroup K G σ
        comm' := (mapChainComplex α).comm' } := rfl

@[reassoc (attr := simp)]
lemma ιChainGroup_comp_mapChainComplex_f {K : PreAbstractSimplicialComplex V}
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (n : ℕ) (σ : K.Simplex n) :
    ιChainGroup K F σ ≫ (mapChainComplex α).f n =
      α.app (op (Simplex.toFace σ)) ≫ ιChainGroup K G σ :=
  ιChainGroup_comp_desc K F _ σ

@[simp]
lemma mapChainComplex_id {K : PreAbstractSimplicialComplex V}
    (F : CellularCosheaf K (ModuleCat R)) :
    mapChainComplex (𝟙 F) = 𝟙 (chainComplex K F) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ chainGroup_hom_ext _ _ fun σ ↦ ?_
  rw [ιChainGroup_comp_mapChainComplex_f]
  simp

@[simp]
lemma mapChainComplex_comp {K : PreAbstractSimplicialComplex V}
    {F G H : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (β : G ⟶ H) :
    mapChainComplex (α ≫ β) = mapChainComplex α ≫ mapChainComplex β := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ chainGroup_hom_ext _ _ fun σ ↦ ?_
  have h1 : ιChainGroup K F σ ≫ (mapChainComplex α).f n =
      α.app (op (Simplex.toFace σ)) ≫ ιChainGroup K G σ :=
    ιChainGroup_comp_mapChainComplex_f α n σ
  have h2 : ιChainGroup K G σ ≫ (mapChainComplex β).f n =
      β.app (op (Simplex.toFace σ)) ≫ ιChainGroup K H σ :=
    ιChainGroup_comp_mapChainComplex_f β n σ
  have lhs : ιChainGroup K F σ ≫ (mapChainComplex (α ≫ β)).f n =
      α.app (op (Simplex.toFace σ)) ≫ (β.app (op (Simplex.toFace σ)) ≫ ιChainGroup K H σ) :=
    (ιChainGroup_comp_mapChainComplex_f (α ≫ β) n σ).trans (Category.assoc _ _ _)
  have rhs : ιChainGroup K F σ ≫ (mapChainComplex α ≫ mapChainComplex β).f n =
      α.app (op (Simplex.toFace σ)) ≫ (β.app (op (Simplex.toFace σ)) ≫ ιChainGroup K H σ) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (mapChainComplex β).f n) h1).trans
        ((Category.assoc _ _ _).trans
          (congrArg (α.app (op (Simplex.toFace σ)) ≫ ·) h2)))
  exact lhs.trans rhs.symm

@[reassoc]
lemma chainMap_naturality {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) :
    mapChainComplex ((restrict h (ModuleCat R)).map α) ≫ chainMap h G =
      chainMap h F ≫ mapChainComplex α := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ chainGroup_hom_ext _ _ fun σ ↦ ?_
  have hL : ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫
      (mapChainComplex ((restrict h (ModuleCat R)).map α)).f n =
      ((restrict h (ModuleCat R)).map α).app (op (Simplex.toFace σ)) ≫
        ιChainGroup L ((restrict h (ModuleCat R)).obj G) σ :=
    ιChainGroup_comp_mapChainComplex_f ((restrict h (ModuleCat R)).map α) n σ
  have hG : ιChainGroup L ((restrict h (ModuleCat R)).obj G) σ ≫ (chainMap h G).f n =
      ιChainGroup K G (σ.mapOfLE h) :=
    ιChainGroup_comp_chainMap_f h G n σ
  have hF : ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫ (chainMap h F).f n =
      ιChainGroup K F (σ.mapOfLE h) :=
    ιChainGroup_comp_chainMap_f h F n σ
  have hR : ιChainGroup K F (σ.mapOfLE h) ≫ (mapChainComplex α).f n =
      α.app (op (Simplex.toFace (σ.mapOfLE h))) ≫ ιChainGroup K G (σ.mapOfLE h) :=
    ιChainGroup_comp_mapChainComplex_f α n (σ.mapOfLE h)
  have lhs : ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫
      (mapChainComplex ((restrict h (ModuleCat R)).map α) ≫ chainMap h G).f n =
      α.app (op (Simplex.toFace (σ.mapOfLE h))) ≫ ιChainGroup K G (σ.mapOfLE h) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (chainMap h G).f n) hL).trans
        ((Category.assoc _ _ _).trans
          (congrArg
            (((restrict h (ModuleCat R)).map α).app (op (Simplex.toFace σ)) ≫ ·) hG)))
  have rhs : ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫
      (chainMap h F ≫ mapChainComplex α).f n =
      α.app (op (Simplex.toFace (σ.mapOfLE h))) ≫ ιChainGroup K G (σ.mapOfLE h) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (mapChainComplex α).f n) hF).trans hR)
  exact lhs.trans rhs.symm

/-- Homomorphism `H_n(L; F|_L) ⟶ H_n(K; F)` induced by a subcomplex inclusion `h : L ≤ K`. -/
def homologyMap {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    homology L ((restrict h (ModuleCat R)).obj F) n ⟶ homology K F n :=
  HomologicalComplex.homologyMap (chainMap h F) n

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.homologyMap`. -/
lemma homologyMap_def {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    homologyMap h F n = HomologicalComplex.homologyMap (chainMap h F) n := by
  rfl

@[simp]
lemma homologyMap_id (K : PreAbstractSimplicialComplex V)
    (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    homologyMap (le_refl K) F n = 𝟙 (homology K F n) := by
  rw [homologyMap_def, chainMap_id]
  exact HomologicalComplex.homologyMap_id (chainComplex K F) n

lemma homologyMap_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (F : CellularCosheaf L₃ (ModuleCat R)) (n : ℕ) :
    homologyMap (h₁₂.trans h₂₃) F n =
      homologyMap h₁₂ ((restrict h₂₃ _).obj F) n ≫ homologyMap h₂₃ F n := by
  rw [homologyMap_def, homologyMap_def, homologyMap_def, chainMap_comp]
  exact HomologicalComplex.homologyMap_comp
    (chainMap h₁₂ ((restrict h₂₃ _).obj F)) (chainMap h₂₃ F) n

/-- Homomorphism `H_n(K; F) ⟶ H_n(K; G)` induced by a morphism of cellular cosheaves `α : F ⟶ G`. -/
def mapHomology {K : PreAbstractSimplicialComplex V}
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (n : ℕ) :
    homology K F n ⟶ homology K G n :=
  HomologicalComplex.homologyMap (mapChainComplex α) n

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.CellularCosheaf.mapHomology`. -/
lemma mapHomology_def {K : PreAbstractSimplicialComplex V}
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (n : ℕ) :
    mapHomology α n = HomologicalComplex.homologyMap (mapChainComplex α) n := by
  rfl

@[simp]
lemma mapHomology_id {K : PreAbstractSimplicialComplex V}
    (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    mapHomology (𝟙 F) n = 𝟙 (homology K F n) := by
  rw [mapHomology_def, mapChainComplex_id]
  exact HomologicalComplex.homologyMap_id (chainComplex K F) n

@[simp]
lemma mapHomology_comp {K : PreAbstractSimplicialComplex V}
    {F G H : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    mapHomology (α ≫ β) n = mapHomology α n ≫ mapHomology β n := by
  rw [mapHomology_def, mapHomology_def, mapHomology_def, mapChainComplex_comp]
  exact HomologicalComplex.homologyMap_comp (mapChainComplex α) (mapChainComplex β) n

@[reassoc]
lemma homologyMap_naturality {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (n : ℕ) :
    mapHomology ((restrict h (ModuleCat R)).map α) n ≫ homologyMap h G n =
      homologyMap h F n ≫ mapHomology α n := by
  dsimp only [mapHomology, homologyMap, homology]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    chainMap_naturality]

end Functoriality

section OrderIndependent

/-- Canonical well-ordering linear order on a vertex type `V` used to form orientation-free
cellular cosheaf homology without an explicit `[LinearOrder V]` typeclass argument. -/
@[expose, instance_reducible]
def canonicalLinearOrder (V : Type*) : LinearOrder V :=
  let : DecidableRel (WellOrderingRel (α := V)) := Classical.decRel _
  linearOrderOfSTO WellOrderingRel

/-- Orientation-free cellular cosheaf homology `H_n(K; F)` defined without requiring a prior
`LinearOrder` instance on the vertex type `V`. -/
def cosheafHomology {V : Type*} (K : PreAbstractSimplicialComplex V)
    {R : Type*} [Ring R] (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    ModuleCat R :=
  let : LinearOrder V := canonicalLinearOrder V
  homology K F n

/-- Orientation-free induced homomorphism `H_n(L; F|_L) ⟶ H_n(K; F)` for `h : L ≤ K`. -/
def cosheafHomologyMap {V : Type*} {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    {R : Type*} [Ring R] (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    cosheafHomology L ((restrict h (ModuleCat R)).obj F) n ⟶ cosheafHomology K F n :=
  let : LinearOrder V := canonicalLinearOrder V
  homologyMap h F n

@[simp]
lemma cosheafHomologyMap_id {V : Type*} (K : PreAbstractSimplicialComplex V)
    {R : Type*} [Ring R] (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    cosheafHomologyMap (le_refl K) F n = 𝟙 (cosheafHomology K F n) :=
  let : LinearOrder V := canonicalLinearOrder V
  homologyMap_id K F n

lemma cosheafHomologyMap_comp {V : Type*} {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) {R : Type*} [Ring R]
    (F : CellularCosheaf L₃ (ModuleCat R)) (n : ℕ) :
    cosheafHomologyMap (h₁₂.trans h₂₃) F n =
      cosheafHomologyMap h₁₂ ((restrict h₂₃ _).obj F) n ≫ cosheafHomologyMap h₂₃ F n :=
  let : LinearOrder V := canonicalLinearOrder V
  homologyMap_comp h₁₂ h₂₃ F n

/-- Orientation-free induced homomorphism `H_n(K; F) ⟶ H_n(K; G)` for `α : F ⟶ G`. -/
def mapCosheafHomology {V : Type*} {K : PreAbstractSimplicialComplex V}
    {R : Type*} [Ring R] {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (n : ℕ) :
    cosheafHomology K F n ⟶ cosheafHomology K G n :=
  let : LinearOrder V := canonicalLinearOrder V
  mapHomology α n

@[reassoc]
lemma cosheafHomologyMap_naturality {V : Type*} {L K : PreAbstractSimplicialComplex V} (h : L ≤ K)
    {R : Type*} [Ring R] {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (n : ℕ) :
    mapCosheafHomology ((restrict h (ModuleCat R)).map α) n ≫ cosheafHomologyMap h G n =
      cosheafHomologyMap h F n ≫ mapCosheafHomology α n :=
  let : LinearOrder V := canonicalLinearOrder V
  homologyMap_naturality h α n

/-- Permutation on `Fin (q + 1)` relating the increasing vertex enumerations of `σ` under two
linear orders `ord₁` and `ord₂`. -/
def vertexOrderPerm {V : Type*} (ord₁ ord₂ : LinearOrder V)
    {K : PreAbstractSimplicialComplex V} {q : ℕ} (σ : K.Simplex q) :
    Equiv.Perm (Fin (q + 1)) :=
  let b₁ : Fin (q + 1) ≃ σ.1 :=
    let _ := ord₁
    Equiv.ofBijective
      (fun j ↦ ⟨Simplex.vertexEmbedding σ j, Simplex.vertexEmbedding_mem σ j⟩)
      ⟨fun _ _ h ↦ (Simplex.vertexEmbedding σ).injective (congrArg Subtype.val h),
        fun ⟨v, hv⟩ ↦ by
          have hv' : v ∈ Finset.univ.image (Simplex.vertexEmbedding σ) := by
            rw [Simplex.image_vertexEmbedding σ]
            exact hv
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv'
          exact ⟨j, Subtype.ext hj⟩⟩
  let b₂ : Fin (q + 1) ≃ σ.1 :=
    let _ := ord₂
    Equiv.ofBijective
      (fun j ↦ ⟨Simplex.vertexEmbedding σ j, Simplex.vertexEmbedding_mem σ j⟩)
      ⟨fun _ _ h ↦ (Simplex.vertexEmbedding σ).injective (congrArg Subtype.val h),
        fun ⟨v, hv⟩ ↦ by
          have hv' : v ∈ Finset.univ.image (Simplex.vertexEmbedding σ) := by
            rw [Simplex.image_vertexEmbedding σ]
            exact hv
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv'
          exact ⟨j, Subtype.ext hj⟩⟩
  b₂.trans b₁.symm

lemma vertexEmbedding_vertexOrderPerm {V : Type*} (ord₁ ord₂ : LinearOrder V)
    {K : PreAbstractSimplicialComplex V} {q : ℕ} (σ : K.Simplex q) (j : Fin (q + 1)) :
    (@Simplex.vertexEmbedding V ord₁ K q σ) (vertexOrderPerm ord₁ ord₂ σ j) =
      (@Simplex.vertexEmbedding V ord₂ K q σ) j := by
  dsimp [vertexOrderPerm]
  set b₁ : Fin (q + 1) ≃ σ.1 :=
    let _ := ord₁
    Equiv.ofBijective _ _
  exact congrArg Subtype.val (b₁.apply_symm_apply _)

private lemma sign_perm_of_succAbove {m : ℕ} (π : Equiv.Perm (Fin (m + 2)))
    (π' : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 2))
    (hcomm : ∀ r : Fin (m + 1), π (j.succAbove r) = (π j).succAbove (π' r)) :
    (Equiv.Perm.sign π : ℤ) * (-1 : ℤ) ^ ((π j : Fin (m + 2)) : ℕ) =
      (-1) ^ (j : ℕ) * (Equiv.Perm.sign π' : ℤ) := by
  classical
  set i : Fin (m + 2) := π j
  let emb := Equiv.ofInjective (Fin.succ : Fin (m + 1) → Fin (m + 2)) (Fin.succ_injective _)
  let σ : Equiv.Perm (Fin (m + 2)) := i.cycleRange * π * j.cycleRange.symm
  have hσ_ext : σ = π'.extendDomain emb := by
    refine Equiv.ext fun x ↦ ?_
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨r, rfl⟩
    · simp only [σ, Equiv.Perm.mul_apply, Fin.cycleRange_symm_zero, i, Fin.cycleRange_self]
      rw [Equiv.Perm.extendDomain_apply_not_subtype]
      rintro ⟨r, hr⟩
      exact Fin.succ_ne_zero r hr
    · simp only [σ, Equiv.Perm.mul_apply, Fin.cycleRange_symm_succ, hcomm r,
        Fin.cycleRange_succAbove]
      exact (Equiv.Perm.extendDomain_apply_image π' emb r).symm
  have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign π' := by
    rw [hσ_ext, Equiv.Perm.sign_extendDomain]
  have hmul : (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (i : ℕ) * (Equiv.Perm.sign π : ℤ) * (-1 : ℤ) ^ (j : ℕ) := by
    simp only [σ, map_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hj2 : ((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (j : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Equiv.Perm.sign π : ℤ) * (-1 : ℤ) ^ (i : ℕ)
      = (-1 : ℤ) ^ (i : ℕ) * (Equiv.Perm.sign π : ℤ) * 1 := by
        rw [mul_comm, mul_one]
    _ = (-1 : ℤ) ^ (i : ℕ) * (Equiv.Perm.sign π : ℤ) *
          (((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (j : ℕ))) := by rw [hj2]
    _ = (-1 : ℤ) ^ (j : ℕ) * ((-1 : ℤ) ^ (i : ℕ) * (Equiv.Perm.sign π : ℤ) *
          (-1 : ℤ) ^ (j : ℕ)) := by simp only [mul_assoc, mul_left_comm]
    _ = (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign σ : ℤ) := by rw [hmul]
    _ = (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign π' : ℤ) := by rw [hsign]

/-- Chain map between cellular cosheaf chain complexes induced by changing the vertex linear order
from `ord₁` to `ord₂`. -/
def chainMapOrderHom {V : Type*} (ord₁ ord₂ : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) :
    @chainComplex V ord₁ K R _ F ⟶ @chainComplex V ord₂ K R _ F where
  f q := chainGroupDesc K F fun σ ↦
    (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ιChainGroup K F σ
  comm' m n hmn := by
    obtain rfl : n + 1 = m := hmn
    dsimp only [@chainComplex_X V ord₁ K R _ F, @chainComplex_X V ord₂ K R _ F]
    rw [@chainComplex_d V ord₂ K R _ F n, @chainComplex_d V ord₁ K R _ F n]
    refine chainGroup_hom_ext K F fun σ ↦ ?_
    rw [ιChainGroup_comp_desc_assoc, Preadditive.zsmul_comp,
      @ιChainGroup_comp_chainBoundary V ord₂ K R _ F n σ,
      @ιChainGroup_comp_chainBoundary_assoc V ord₁ K R _ F n σ,
      Preadditive.sum_comp, Finset.smul_sum]
    set π := vertexOrderPerm ord₁ ord₂ σ
    refine Finset.sum_equiv π (fun _ ↦ by simp) fun i _ ↦ ?_
    have hv : (@Simplex.vertexEmbedding V ord₁ K (n + 1) σ) (π i) =
        (@Simplex.vertexEmbedding V ord₂ K (n + 1) σ) i :=
      vertexEmbedding_vertexOrderPerm ord₁ ord₂ σ i
    have hface : @Simplex.face V ord₂ K n σ i =
        @Simplex.face V ord₁ K n σ (π i) := by
      apply Subtype.ext
      rw [@Simplex.coe_face V ord₂ K n σ i, @Simplex.coe_face V ord₁ K n σ (π i), hv]
      congr 1
      exact Subsingleton.elim _ _
    have hcomm : ∀ r : Fin (n + 1),
        π (i.succAbove r) =
          (π i).succAbove
            (vertexOrderPerm ord₁ ord₂ (@Simplex.face V ord₁ K n σ (π i)) r) := by
      intro r
      apply (@Simplex.vertexEmbedding V ord₁ K (n + 1) σ).injective
      rw [vertexEmbedding_vertexOrderPerm]
      have h1 := congrFun (@Simplex.vertexEmbedding_face V ord₁ K n σ (π i))
        (vertexOrderPerm ord₁ ord₂ (@Simplex.face V ord₁ K n σ (π i)) r)
      have h2 := congrFun (@Simplex.vertexEmbedding_face V ord₂ K n σ i) r
      dsimp only [Function.comp_apply] at h1 h2
      rw [← h1, ← h2, ← hface, vertexEmbedding_vertexOrderPerm]
    have hsign := sign_perm_of_succAbove π
      (vertexOrderPerm ord₁ ord₂ (@Simplex.face V ord₁ K n σ (π i))) i hcomm
    have hi2 : ((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hpi2 : ((-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ)) *
        ((-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [Preadditive.zsmul_comp, Category.assoc, ιChainGroup_comp_desc, Preadditive.comp_zsmul,
      smul_smul, smul_smul]
    congr 1
    · have h1 : (Equiv.Perm.sign π : ℤ) * (-1 : ℤ) ^ (i : ℕ) =
          ((Equiv.Perm.sign π : ℤ) * (-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ)) *
            ((-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ) * (-1 : ℤ) ^ (i : ℕ)) := by
        rw [← mul_assoc, mul_assoc (Equiv.Perm.sign π : ℤ), hpi2, mul_one]
      have h2 : ((-1 : ℤ) ^ (i : ℕ) *
            (Equiv.Perm.sign
              (vertexOrderPerm ord₁ ord₂ (@Simplex.face V ord₁ K n σ (π i))) : ℤ)) *
            ((-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ) * (-1 : ℤ) ^ (i : ℕ)) =
          (-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ) *
            (Equiv.Perm.sign
              (vertexOrderPerm ord₁ ord₂ (@Simplex.face V ord₁ K n σ (π i))) : ℤ) := by
        rw [mul_comm ((-1 : ℤ) ^ (i : ℕ)), mul_assoc,
          ← mul_assoc _ ((-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ)),
          mul_comm _ ((-1 : ℤ) ^ ((π i : Fin (n + 2)) : ℕ)), mul_assoc,
          hi2, mul_one, mul_comm]
      exact h1.trans ((congrArg (· * _) hsign).trans h2)
    · suffices ∀ (τ₁ τ₂ : K.Simplex n)
          (h₁ : Simplex.toFace τ₁ ≤ Simplex.toFace σ)
          (h₂ : Simplex.toFace τ₂ ≤ Simplex.toFace σ),
          τ₁ = τ₂ → F.map (homOfLE h₂).op ≫ ιChainGroup K F τ₂ =
            F.map (homOfLE h₁).op ≫ ιChainGroup K F τ₁ from
        this _ _ _ _ hface.symm
      rintro τ _ h₁ h₂ rfl
      rfl

lemma chainMapOrderHom_f {V : Type*} (ord₁ ord₂ : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) (q : ℕ) :
    (chainMapOrderHom ord₁ ord₂ K F).f q =
      chainGroupDesc K F fun σ ↦
        (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ιChainGroup K F σ := by
  rfl

lemma chainMapOrderHom_comp {V : Type*} (ord₁ ord₂ ord₃ : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) :
    chainMapOrderHom ord₁ ord₂ K F ≫ chainMapOrderHom ord₂ ord₃ K F =
      chainMapOrderHom ord₁ ord₃ K F := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ chainGroup_hom_ext K F fun σ ↦ ?_
  have hperm : vertexOrderPerm ord₁ ord₃ σ =
      (vertexOrderPerm ord₂ ord₃ σ).trans (vertexOrderPerm ord₁ ord₂ σ) := by
    refine Equiv.ext fun j ↦ (@Simplex.vertexEmbedding V ord₁ K q σ).injective ?_
    rw [Equiv.trans_apply, vertexEmbedding_vertexOrderPerm ord₁ ord₃ σ j,
      vertexEmbedding_vertexOrderPerm ord₁ ord₂ σ ((vertexOrderPerm ord₂ ord₃ σ) j),
      vertexEmbedding_vertexOrderPerm ord₂ ord₃ σ j]
  have hs : (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) *
      (Equiv.Perm.sign (vertexOrderPerm ord₂ ord₃ σ) : ℤ) =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₃ σ) : ℤ) := by
    rw [hperm, Equiv.Perm.sign_trans, Units.val_mul]
  have h1 : ιChainGroup K F σ ≫ (chainMapOrderHom ord₁ ord₂ K F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ιChainGroup K F σ :=
    ιChainGroup_comp_desc K F _ σ
  have h2 : ιChainGroup K F σ ≫ (chainMapOrderHom ord₂ ord₃ K F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₂ ord₃ σ) : ℤ) • ιChainGroup K F σ :=
    ιChainGroup_comp_desc K F _ σ
  have h3 : ιChainGroup K F σ ≫ (chainMapOrderHom ord₁ ord₃ K F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₃ σ) : ℤ) • ιChainGroup K F σ :=
    ιChainGroup_comp_desc K F _ σ
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (chainMapOrderHom ord₂ ord₃ K F).f q) h1).trans
      ((Preadditive.zsmul_comp _ _ _).trans
        ((congrArg ((Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ·) h2).trans
          ((smul_smul _ _ _).trans ((congrArg (· • ιChainGroup K F σ) hs).trans h3.symm)))))

lemma chainMapOrderHom_self {V : Type*} (ord : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) :
    chainMapOrderHom ord ord K F = 𝟙 (@chainComplex V ord K R _ F) := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ chainGroup_hom_ext K F fun σ ↦ ?_
  have hperm : vertexOrderPerm ord ord σ = 1 :=
    Equiv.ext fun j ↦ (@Simplex.vertexEmbedding V ord K q σ).injective
      (vertexEmbedding_vertexOrderPerm ord ord σ j)
  have h1 : ιChainGroup K F σ ≫ (chainMapOrderHom ord ord K F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord ord σ) : ℤ) • ιChainGroup K F σ :=
    ιChainGroup_comp_desc K F _ σ
  have h2 : (Equiv.Perm.sign (vertexOrderPerm ord ord σ) : ℤ) • ιChainGroup K F σ =
      ιChainGroup K F σ := by
    rw [hperm, Equiv.Perm.sign_one, Units.val_one, one_smul]
  exact (h1.trans h2).trans (Category.comp_id _).symm

/-- Canonical isomorphism between cellular cosheaf chain complexes for two linear orders on `V`. -/
def chainComplexOrderIso {V : Type*} (ord₁ ord₂ : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) :
    @chainComplex V ord₁ K R _ F ≅ @chainComplex V ord₂ K R _ F where
  hom := chainMapOrderHom ord₁ ord₂ K F
  inv := chainMapOrderHom ord₂ ord₁ K F
  hom_inv_id := (chainMapOrderHom_comp ord₁ ord₂ ord₁ K F).trans (chainMapOrderHom_self ord₁ K F)
  inv_hom_id := (chainMapOrderHom_comp ord₂ ord₁ ord₂ K F).trans (chainMapOrderHom_self ord₂ K F)

@[reassoc]
lemma chainComplexOrderIso_naturality_subcomplex {V : Type*} (ord₁ ord₂ : LinearOrder V)
    {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) :
    (chainComplexOrderIso ord₁ ord₂ L ((restrict h (ModuleCat R)).obj F)).hom ≫
        @chainMap V ord₂ R _ L K h F =
      @chainMap V ord₁ R _ L K h F ≫ (chainComplexOrderIso ord₁ ord₂ K F).hom := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦
    chainGroup_hom_ext L ((restrict h (ModuleCat R)).obj F) fun σ ↦ ?_
  have hperm : vertexOrderPerm ord₁ ord₂ (σ.mapOfLE h) = vertexOrderPerm ord₁ ord₂ σ := by
    refine Equiv.ext fun j ↦ (@Simplex.vertexEmbedding V ord₁ K q (σ.mapOfLE h)).injective ?_
    exact (vertexEmbedding_vertexOrderPerm ord₁ ord₂ (σ.mapOfLE h) j).trans
      (vertexEmbedding_vertexOrderPerm ord₁ ord₂ σ j).symm
  have hL : ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫
      (chainMapOrderHom ord₁ ord₂ L ((restrict h (ModuleCat R)).obj F)).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) •
        ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ :=
    ιChainGroup_comp_desc L ((restrict h (ModuleCat R)).obj F) _ σ
  have hK : ιChainGroup K F (σ.mapOfLE h) ≫ (chainMapOrderHom ord₁ ord₂ K F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ (σ.mapOfLE h)) : ℤ) •
        ιChainGroup K F (σ.mapOfLE h) :=
    ιChainGroup_comp_desc K F _ (σ.mapOfLE h)
  have lhs : (ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫
      (chainMapOrderHom ord₁ ord₂ L ((restrict h (ModuleCat R)).obj F)).f q) ≫
        (@chainMap V ord₂ R _ L K h F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) •
        ιChainGroup K F (σ.mapOfLE h) :=
    (congrArg (· ≫ (@chainMap V ord₂ R _ L K h F).f q) hL).trans
      ((Preadditive.zsmul_comp _ _ _).trans
        (congrArg ((Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ·)
          (@ιChainGroup_comp_chainMap_f V ord₂ R _ L K h F q σ)))
  have rhs : (ιChainGroup L ((restrict h (ModuleCat R)).obj F) σ ≫
      (@chainMap V ord₁ R _ L K h F).f q) ≫
        (chainMapOrderHom ord₁ ord₂ K F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) •
        ιChainGroup K F (σ.mapOfLE h) :=
    (congrArg (· ≫ (chainMapOrderHom ord₁ ord₂ K F).f q)
      (@ιChainGroup_comp_chainMap_f V ord₁ R _ L K h F q σ)).trans
      (hK.trans (congrArg
        (fun p ↦ (Equiv.Perm.sign p : ℤ) • ιChainGroup K F (σ.mapOfLE h)) hperm))
  exact ((Category.assoc _ _ _).symm.trans (lhs.trans rhs.symm)).trans (Category.assoc _ _ _)

@[reassoc]
lemma chainComplexOrderIso_naturality_map {V : Type*} (ord₁ ord₂ : LinearOrder V)
    {K : PreAbstractSimplicialComplex V} {R : Type*} [Ring R]
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) :
    (chainComplexOrderIso ord₁ ord₂ K F).hom ≫ @mapChainComplex V ord₂ R _ K F G α =
      @mapChainComplex V ord₁ R _ K F G α ≫ (chainComplexOrderIso ord₁ ord₂ K G).hom := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ chainGroup_hom_ext K F fun σ ↦ ?_
  have hF : ιChainGroup K F σ ≫ (chainMapOrderHom ord₁ ord₂ K F).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ιChainGroup K F σ :=
    ιChainGroup_comp_desc K F _ σ
  have hG : ιChainGroup K G σ ≫ (chainMapOrderHom ord₁ ord₂ K G).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ιChainGroup K G σ :=
    ιChainGroup_comp_desc K G _ σ
  have lhs : (ιChainGroup K F σ ≫ (chainMapOrderHom ord₁ ord₂ K F).f q) ≫
      (@mapChainComplex V ord₂ R _ K F G α).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) •
        (α.app (op (Simplex.toFace σ)) ≫ ιChainGroup K G σ) :=
    (congrArg (· ≫ (@mapChainComplex V ord₂ R _ K F G α).f q) hF).trans
      ((Preadditive.zsmul_comp _ _ _).trans
        (congrArg ((Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) • ·)
          (@ιChainGroup_comp_mapChainComplex_f V ord₂ R _ K F G α q σ)))
  have rhs : (ιChainGroup K F σ ≫ (@mapChainComplex V ord₁ R _ K F G α).f q) ≫
      (chainMapOrderHom ord₁ ord₂ K G).f q =
      (Equiv.Perm.sign (vertexOrderPerm ord₁ ord₂ σ) : ℤ) •
        (α.app (op (Simplex.toFace σ)) ≫ ιChainGroup K G σ) :=
    (congrArg (· ≫ (chainMapOrderHom ord₁ ord₂ K G).f q)
      (@ιChainGroup_comp_mapChainComplex_f V ord₁ R _ K F G α q σ)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (α.app (op (Simplex.toFace σ)) ≫ ·) hG).trans (Preadditive.comp_zsmul _ _ _)))
  exact ((Category.assoc _ _ _).symm.trans (lhs.trans rhs.symm)).trans (Category.assoc _ _ _)

/-- Canonical isomorphism between cellular cosheaf homology for any linear order `ord` on `V` and
the orientation-free cellular cosheaf homology `cosheafHomology K F n`. -/
def homologyOrderIso {V : Type*} (ord : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    @homology V ord K R _ F n ≅ cosheafHomology K F n :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).mapIso
    (chainComplexOrderIso ord (canonicalLinearOrder V) K F)

@[reassoc]
lemma homologyOrderIso_naturality_subcomplex {V : Type*} (ord : LinearOrder V)
    {L K : PreAbstractSimplicialComplex V} (h : L ≤ K) {R : Type*} [Ring R]
    (F : CellularCosheaf K (ModuleCat R)) (n : ℕ) :
    (homologyOrderIso ord L ((restrict h (ModuleCat R)).obj F) n).hom ≫
        cosheafHomologyMap h F n =
      @homologyMap V ord R _ L K h F n ≫ (homologyOrderIso ord K F n).hom := by
  dsimp only [homologyOrderIso, cosheafHomologyMap, cosheafHomology, homologyMap, homology]
  simp only [Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    chainComplexOrderIso_naturality_subcomplex]

@[reassoc]
lemma homologyOrderIso_naturality_map {V : Type*} (ord : LinearOrder V)
    {K : PreAbstractSimplicialComplex V} {R : Type*} [Ring R]
    {F G : CellularCosheaf K (ModuleCat R)} (α : F ⟶ G) (n : ℕ) :
    (homologyOrderIso ord K F n).hom ≫ mapCosheafHomology α n =
      @mapHomology V ord R _ K F G α n ≫ (homologyOrderIso ord K G n).hom := by
  dsimp only [homologyOrderIso, mapCosheafHomology, cosheafHomology, mapHomology, homology]
  simp only [Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    chainComplexOrderIso_naturality_map]

end OrderIndependent

end CellularCosheaf

end PaperLib.AlgebraicTopology

end

end
