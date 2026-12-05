/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Copy
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicTopology.FatRealization

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex

/-!
# Ordered Simplicial Complexes, Fat Realizations, and Directed Flag Complexes

Ordered simplicial complexes on `V : Type u`, discrete fat realizations with closed-embedding
functoriality for vertex-injective morphisms (including spanning subcomplexes), simplicial chain
homology with Euler–Poincaré over division rings, and directed flag complexes of digraphs.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicTopology.OrderedSimplicialComplex`: ordered simplicial complexes on `V : Type u`,
  together with `Simplex`, `Simplex.restrict`, `Simplex.face`, `simplexCount`, `eulerChar`, `Hom`,
  and `Iso`.
* `AlgebraicTopology.OrderedSimplicialComplex.toSemiSimplicialSet`,
  `AlgebraicTopology.OrderedSimplicialComplex.toTopObj`,
  `AlgebraicTopology.OrderedSimplicialComplex.realization`,
  `AlgebraicTopology.OrderedSimplicialComplex.Hom.realizationMap`,
  `AlgebraicTopology.OrderedSimplicialComplex.Iso.realizationHomeomorph`: discrete
  semi-simplicial space and Segal fat geometric realization.
* `AlgebraicTopology.OrderedSimplicialComplex.Chain`, `boundaryCell`, `boundary`, `chainComplex`,
  `Homology`, `bettiNumber`, `Iso.chainComplexIso`: ordered simplicial chain complex and homology.
* `Digraph.IsDirectedClique`, `Digraph.DirectedClique`, `Digraph.directedFlagComplex`,
  `Digraph.Copy.directedFlagComplexHom`, `Digraph.Iso.directedFlagComplexIso`: directed flag
  complexes of directed graphs and functoriality under digraph copies and isomorphisms.

## Main results

* `AlgebraicTopology.OrderedSimplicialComplex.Simplex.face_face`,
  `isEmpty_simplex_of_card_lt`, `eulerChar_eq_sum_simplexCount`, `Iso.simplexEquiv`,
  `Iso.simplexCount_eq`, `Iso.eulerChar_eq`: simplicial face identities and isomorphism invariance.
* `AlgebraicTopology.OrderedSimplicialComplex.Hom.isClosedEmbedding_realizationMap`,
  `Hom.mem_range_realizationMap_ι_iff`: vertex-injective morphisms induce closed topological
  embeddings of fat realizations, and interior simplex membership characterizes the image.
* `AlgebraicTopology.OrderedSimplicialComplex.Iso.bettiNumber_eq`,
  `bettiNumber_eq_zero_of_card_lt`, `eulerChar_eq_sum_bettiNumber`,
  `eulerChar_eq_finsum_bettiNumber`: Betti-number invariance and simplicial Euler–Poincaré.
* `Digraph.Copy.isClosedEmbedding_directedFlagMap`,
  `Digraph.isClosedEmbedding_directedFlagMap_of_le`,
  `Digraph.isClosedEmbedding_directedFlagMap_induce`,
  `Digraph.Iso.directedFlagRealizationHomeomorph`, `Digraph.Iso.directedFlagSimplexCount_eq`,
  `Digraph.Iso.directedFlagBettiNumber_eq`, `Digraph.Iso.directedFlagEulerChar_eq`,
  `Digraph.exists_fin_three_directedFlagEulerChar_distinct`: closed realization embeddings,
  isomorphism invariants, and finite directed flag Euler characteristic witnesses.

## References

* [P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*][goerss-jardine-2009] (2009),
  Modern Birkhäuser Classics, Birkhäuser Verlag, Basel, Chapter I, ISBN 978-3-0346-0188-7,
  doi:10.1007/978-3-0346-0189-4, MR2840650.
* G. Segal, *Categories and cohomology theories*, Topology **13** (1974), 293–312, Appendix A.
* J. Ebert and O. Randal-Williams, *Semi-simplicial spaces*, Algebraic & Geometric Topology **19**
  (2019), 2099–2150, §1.2.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press,
  Chapter 2 (§2.1), ISBN 0-521-79540-0, Zbl 1044.55001.
* M. W. Reimann et al., *Cliques of neurons bound into cavities provide a missing link between
  structure and function*, Front. Comput. Neurosci. **11** (2017), 48.

## Tags

ordered simplicial complex, fat realization, directed flag complex, simplicial homology,
Euler-Poincaré
-/

public section

open CategoryTheory Convexity Opposite Topology
open scoped Simplicial

universe u v

namespace AlgebraicTopology

/-- An ordered simplicial complex on `V`: injective tuples `Fin (n + 1) → V` closed under
order-preserving restrictions `Fin (m + 1) ↪o Fin (n + 1)`. -/
@[ext]
structure OrderedSimplicialComplex (V : Type u) where
  /-- Set of `n`-simplices for each dimension `n : ℕ`. -/
  simplices : ∀ n : ℕ, Set (Fin (n + 1) → V)
  /-- Every simplex is vertex-injective. -/
  injective' : ∀ {n : ℕ} {σ : Fin (n + 1) → V}, σ ∈ simplices n → Function.Injective σ
  /-- Order-preserving restrictions of simplices remain simplices. -/
  downClosed' : ∀ {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) {σ : Fin (n + 1) → V},
    σ ∈ simplices n → σ ∘ f ∈ simplices m

namespace OrderedSimplicialComplex

section Basic
variable {U V W : Type u}

/-- The type of `n`-simplices of `X`. -/
abbrev Simplex (X : OrderedSimplicialComplex V) (n : ℕ) : Type u :=
  {σ : Fin (n + 1) → V // σ ∈ X.simplices n}

/-- Two `n`-simplices coincide iff their underlying vertex maps agree. -/
@[ext] theorem Simplex.ext {X : OrderedSimplicialComplex V} {n : ℕ} {σ τ : X.Simplex n}
    (h : σ.1 = τ.1) : σ = τ := Subtype.ext h

/-- The underlying vertex tuple of a simplex is injective. -/
theorem Simplex.injective {X : OrderedSimplicialComplex V} {n : ℕ} (σ : X.Simplex n) :
    Function.Injective σ.1 := X.injective' σ.2

/-- Restricting an `n`-simplex along `f : Fin (m + 1) ↪o Fin (n + 1)` yields an `m`-simplex. -/
@[expose] def Simplex.restrict {X : OrderedSimplicialComplex V} {m n : ℕ} (σ : X.Simplex n)
    (f : Fin (m + 1) ↪o Fin (n + 1)) : X.Simplex m := ⟨σ.1 ∘ f, X.downClosed' f σ.2⟩

@[simp] theorem Simplex.restrict_val {X : OrderedSimplicialComplex V} {m n : ℕ} (σ : X.Simplex n)
    (f : Fin (m + 1) ↪o Fin (n + 1)) : (σ.restrict f).1 = σ.1 ∘ f := rfl

/-- The `j`-th codimension-one face of an `(n + 1)`-simplex, deleting index `j`. -/
@[expose] def Simplex.face {X : OrderedSimplicialComplex V} {n : ℕ} (σ : X.Simplex (n + 1))
    (j : Fin (n + 2)) : X.Simplex n := σ.restrict (Fin.succAboveOrderEmb j)

@[simp] theorem Simplex.face_val {X : OrderedSimplicialComplex V} {n : ℕ} (σ : X.Simplex (n + 1))
    (j : Fin (n + 2)) : (σ.face j).1 = σ.1 ∘ j.succAbove := rfl

/-- Simplicial face identity `∂_i ∂_{j+1} = ∂_j ∂_i` for `i ≤ j`. -/
theorem Simplex.face_face {X : OrderedSimplicialComplex V} {n : ℕ} (σ : X.Simplex (n + 2))
    {i j : Fin (n + 2)} (hij : i ≤ j) :
    (σ.face j.succ).face i = (σ.face i.castSucc).face j := by
  ext k
  exact congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ σ.1 (f.toOrderHom k))
    (SimplexCategory.δ_comp_δ hij)

/-- If `Nat.card V ≤ n` for finite `V`, there are no `n`-simplices. -/
theorem isEmpty_simplex_of_card_lt (X : OrderedSimplicialComplex V) [Finite V] {n : ℕ}
    (h : Nat.card V ≤ n) : IsEmpty (X.Simplex n) :=
  ⟨fun σ ↦ by
    have hle := Nat.card_le_card_of_injective σ.1 σ.injective
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega⟩

/-- Number of `n`-simplices of `X` (`0` if infinite). -/
@[expose] noncomputable def simplexCount (X : OrderedSimplicialComplex V) (n : ℕ) : ℕ :=
  Nat.card (X.Simplex n)

/-- Definitional formula for `OrderedSimplicialComplex.simplexCount`. -/
theorem simplexCount_def (X : OrderedSimplicialComplex V) (n : ℕ) :
    X.simplexCount n = Nat.card (X.Simplex n) := rfl

@[simp] theorem simplexCount_eq_zero_of_isEmpty (X : OrderedSimplicialComplex V) {n : ℕ}
    [IsEmpty (X.Simplex n)] : X.simplexCount n = 0 := Nat.card_of_isEmpty

/-- Combinatorial Euler characteristic `χ(X) = ∑ᶠ n, (-1)^n |X_n|`. -/
@[expose] noncomputable def eulerChar (X : OrderedSimplicialComplex V) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (X.simplexCount n : ℤ)

/-- Definitional formula for `OrderedSimplicialComplex.eulerChar`. -/
theorem eulerChar_def (X : OrderedSimplicialComplex V) :
    X.eulerChar = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (X.simplexCount n : ℤ) := rfl

/-- On finite `V` with `Nat.card V ≤ d`, `X.eulerChar` equals the finite alternating sum `< d`. -/
theorem eulerChar_eq_sum_simplexCount (X : OrderedSimplicialComplex V) [Finite V] {d : ℕ}
    (hd : Nat.card V ≤ d) :
    X.eulerChar = ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (X.simplexCount n : ℤ) := by
  rw [eulerChar_def, finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
  intro n hn; rw [Finset.mem_coe, Finset.mem_range]; by_contra hnd
  have := X.isEmpty_simplex_of_card_lt (hd.trans (Nat.le_of_not_lt hnd))
  simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.natCast_eq_zero] at hn
  exact hn (Or.inr X.simplexCount_eq_zero_of_isEmpty)

/-- A morphism of ordered simplicial complexes `φ : X → Y`. -/
@[ext]
structure Hom (X : OrderedSimplicialComplex U) (Y : OrderedSimplicialComplex V) where
  /-- Underlying vertex map. -/
  toFun : U → V
  /-- Preserves simplices. -/
  map_mem' : ∀ {n : ℕ} {σ : Fin (n + 1) → U}, σ ∈ X.simplices n → toFun ∘ σ ∈ Y.simplices n

/-- Morphisms of ordered simplicial complexes coerce to their underlying vertex maps. -/
instance instFunLikeHom {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V} :
    FunLike (Hom X Y) U V where
  coe := Hom.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr!

/-- Action of a simplicial morphism on an `n`-simplex. -/
@[expose] def Hom.mapSimplex {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Hom Y) {n : ℕ} (σ : X.Simplex n) : Y.Simplex n := ⟨φ ∘ σ.1, φ.map_mem' σ.2⟩

@[simp] theorem Hom.mapSimplex_val {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Hom Y) {n : ℕ} (σ : X.Simplex n) : (φ.mapSimplex σ).1 = φ ∘ σ.1 := rfl

/-- Identity simplicial morphism. -/
@[expose] def Hom.id (X : OrderedSimplicialComplex V) : X.Hom X where
  toFun := _root_.id; map_mem' h := h

@[simp] theorem Hom.id_apply (X : OrderedSimplicialComplex V) (v : V) : Hom.id X v = v := rfl

/-- Composition of simplicial morphisms. -/
@[expose] def Hom.comp {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    {Z : OrderedSimplicialComplex W} (ψ : Y.Hom Z) (φ : X.Hom Y) : X.Hom Z where
  toFun := ψ ∘ φ; map_mem' h := ψ.map_mem' (φ.map_mem' h)

@[simp] theorem Hom.comp_apply {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    {Z : OrderedSimplicialComplex W} (ψ : Y.Hom Z) (φ : X.Hom Y) (u : U) :
    (ψ.comp φ) u = ψ (φ u) := rfl

/-- An isomorphism of ordered simplicial complexes. -/
structure Iso (X : OrderedSimplicialComplex U) (Y : OrderedSimplicialComplex V) where
  /-- Underlying vertex equivalence. -/
  toEquiv : U ≃ V
  /-- Simplices correspond bijectively under `toEquiv`. -/
  map_mem_iff' : ∀ {n : ℕ} {σ : Fin (n + 1) → U}, toEquiv ∘ σ ∈ Y.simplices n ↔ σ ∈ X.simplices n

/-- Forward morphism of an isomorphism. -/
@[expose] def Iso.toHom {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Iso Y) : X.Hom Y where
  toFun := φ.toEquiv; map_mem' h := φ.map_mem_iff'.mpr h

/-- Inverse morphism of an isomorphism. -/
@[expose] def Iso.symmHom {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Iso Y) : Y.Hom X where
  toFun := φ.toEquiv.symm
  map_mem' {n τ} hτ := by rw [← φ.map_mem_iff']; simpa [Function.comp_def] using hτ

/-- Bijection on `n`-simplices induced by an isomorphism `φ : X.Iso Y`. -/
@[expose] def Iso.simplexEquiv {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Iso Y) (n : ℕ) : X.Simplex n ≃ Y.Simplex n where
  toFun := φ.toHom.mapSimplex; invFun := φ.symmHom.mapSimplex
  left_inv σ := by ext i; exact φ.toEquiv.symm_apply_apply (σ.1 i)
  right_inv τ := by ext i; exact φ.toEquiv.apply_symm_apply (τ.1 i)

/-- Isomorphic ordered simplicial complexes have equal simplex counts in every degree. -/
theorem Iso.simplexCount_eq {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Iso Y) (n : ℕ) : X.simplexCount n = Y.simplexCount n :=
  Nat.card_congr (φ.simplexEquiv n)

/-- Isomorphic ordered simplicial complexes have equal Euler characteristic. -/
theorem Iso.eulerChar_eq {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Iso Y) : X.eulerChar = Y.eulerChar := by
  simp_rw [eulerChar_def, φ.simplexCount_eq]

end Basic

section Realization
variable {U V : Type u}

/-- The semi-simplicial set `SemiSimplexCategoryᵒᵖ ⥤ Type u` associated to `X`. -/
abbrev toSemiSimplicialSet (X : OrderedSimplicialComplex V) : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj n := X.Simplex n.unop.len
  map f := TypeCat.ofHom fun σ ↦ σ.restrict (SemiSimplexCategory.homEquiv f.unop)
  map_id _ := by ext σ; rfl
  map_comp _ _ := by ext σ i; simp [Simplex.restrict]

/-- The discrete semi-simplicial space associated to `X`. -/
noncomputable abbrev toTopObj (X : OrderedSimplicialComplex V) :
    SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj n := TopCat.discrete.obj (X.Simplex n.unop.len)
  map f := TopCat.discrete.map (TypeCat.ofHom fun σ ↦
    σ.restrict (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := by apply TopCat.hom_ext; ext σ; rfl
  map_comp _ _ := by
    rw [← TopCat.discrete.map_comp]; congr 1; ext σ i; simp [Simplex.restrict]

/-- Fat geometric realization `‖X‖` of an ordered simplicial complex `X`. -/
noncomputable abbrev realization (X : OrderedSimplicialComplex V) : TopCat.{u} :=
  TauCeti.fatRealization X.toTopObj

/-- Natural transformation `X.toTopObj ⟶ Y.toTopObj` induced by `φ : X.Hom Y`. -/
@[expose] noncomputable def Hom.toSemiSimplicialNatTrans {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} (φ : X.Hom Y) : X.toTopObj ⟶ Y.toTopObj where
  app n := TopCat.discrete.map (TypeCat.ofHom (φ.mapSimplex (n := n.unop.len)))
  naturality _ _ _ := by apply TopCat.hom_ext; ext σ; rfl

/-- Continuous map `‖X‖ ⟶ ‖Y‖` induced by `φ : X.Hom Y`. -/
@[expose] noncomputable def Hom.realizationMap {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} (φ : X.Hom Y) : X.realization ⟶ Y.realization :=
  TauCeti.fatRealization.map φ.toSemiSimplicialNatTrans

@[simp] theorem Hom.realizationMap_id (X : OrderedSimplicialComplex V) :
    (Hom.id X).realizationMap = 𝟙 X.realization := by
  apply TauCeti.fatRealization.hom_ext; intro n σ t
  dsimp only [Hom.realizationMap]
  rw [TauCeti.fatRealization.map_ι]
  rfl

@[simp] theorem Hom.realizationMap_comp {W : Type u} {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} {Z : OrderedSimplicialComplex W} (ψ : Y.Hom Z)
    (φ : X.Hom Y) : (ψ.comp φ).realizationMap = φ.realizationMap ≫ ψ.realizationMap := by
  apply TauCeti.fatRealization.hom_ext; intro n σ t
  dsimp only [Hom.realizationMap]
  rw [TauCeti.fatRealization.map_ι, ConcreteCategory.comp_apply,
    TauCeti.fatRealization.map_ι, TauCeti.fatRealization.map_ι]
  rfl

/-- Homeomorphism between fat realizations induced by `φ : X.Iso Y`. -/
@[expose] noncomputable def Iso.realizationHomeomorph {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} (φ : X.Iso Y) : X.realization ≃ₜ Y.realization where
  toFun := φ.toHom.realizationMap
  invFun := φ.symmHom.realizationMap
  left_inv p := by
    obtain ⟨n, σ, t, rfl⟩ := TauCeti.fatRealization.ι_jointly_surjective X.toTopObj p
    change (TauCeti.fatRealization.map φ.symmHom.toSemiSimplicialNatTrans)
      ((TauCeti.fatRealization.map φ.toHom.toSemiSimplicialNatTrans)
        (TauCeti.fatRealization.ι X.toTopObj n (σ, t))) = _
    rw [TauCeti.fatRealization.map_ι, TauCeti.fatRealization.map_ι]
    apply congrArg (TauCeti.fatRealization.ι X.toTopObj n)
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl
    exact φ.toEquiv.symm_apply_apply (σ.1 i)
  right_inv q := by
    obtain ⟨n, τ, t, rfl⟩ := TauCeti.fatRealization.ι_jointly_surjective Y.toTopObj q
    change (TauCeti.fatRealization.map φ.toHom.toSemiSimplicialNatTrans)
      ((TauCeti.fatRealization.map φ.symmHom.toSemiSimplicialNatTrans)
        (TauCeti.fatRealization.ι Y.toTopObj n (τ, t))) = _
    rw [TauCeti.fatRealization.map_ι, TauCeti.fatRealization.map_ι]
    apply congrArg (TauCeti.fatRealization.ι Y.toTopObj n)
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl
    exact φ.toEquiv.apply_symm_apply (τ.1 i)
  continuous_toFun := φ.toHom.realizationMap.hom.continuous
  continuous_invFun := φ.symmHom.realizationMap.hom.continuous

private noncomputable def normalSupport {n : SemiSimplexCategory}
    (t : SemiSimplexCategory.toTop.{u}.obj n) :
    Finset (Fin ((SemiSimplexCategory.toSimplexCategory.obj n).len + 1)) :=
  t.down.weights.support

private noncomputable def normalDim {n : SemiSimplexCategory}
    (t : SemiSimplexCategory.toTop.{u}.obj n) : ℕ := (normalSupport t).card - 1

private lemma normalSupport_card {n : SemiSimplexCategory}
    (t : SemiSimplexCategory.toTop.{u}.obj n) : (normalSupport t).card = normalDim t + 1 :=
  (Nat.sub_add_cancel t.down.support_weights_nonempty.card_pos).symm

private noncomputable def normalEmb {n : SemiSimplexCategory}
    (t : SemiSimplexCategory.toTop.{u}.obj n) : ⦋normalDim t⦌ₛ ⟶ n :=
  SemiSimplexCategory.homEquiv.symm ((normalSupport t).orderEmbOfFin (normalSupport_card t))

private noncomputable def normalBary {n : SemiSimplexCategory}
    (t : SemiSimplexCategory.toTop.{u}.obj n) :
    SemiSimplexCategory.toTop.{u}.obj ⦋normalDim t⦌ₛ :=
  let emb : Fin (normalDim t + 1) ↪o
      Fin ((SemiSimplexCategory.toSimplexCategory.obj n).len + 1) :=
    (normalSupport t).orderEmbOfFin (normalSupport_card t)
  have htot : ∑ i : Fin (normalDim t + 1), t.down.weights (emb i) = 1 := by
    have hinj : Function.Injective emb := emb.injective
    have himg : Finset.image (⇑emb) Finset.univ = normalSupport t :=
      Finset.image_orderEmbOfFin_univ (normalSupport t) (normalSupport_card t)
    rw [← Finset.sum_image (f := fun i ↦ t.down.weights i) (fun _ _ _ _ h ↦ hinj h), himg,
      Finset.sum_subset (normalSupport t).subset_univ fun x _ hx ↦ by
        simpa [normalSupport] using hx]
    exact t.down.total_of_fintype
  have hsum : (Finsupp.equivFunOnFinite.symm
      (fun i : Fin (normalDim t + 1) ↦ t.down.weights (emb i))).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact htot
  ULift.up ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ t.down.weights (emb i)),
    fun i ↦ t.down.weights_nonneg (emb i), hsum⟩

private lemma toTop_map_normalEmb {n : SemiSimplexCategory}
    (t : SemiSimplexCategory.toTop.{u}.obj n) :
    SemiSimplexCategory.toTop.{u}.map (normalEmb t) (normalBary t) = t := by
  apply ULift.ext; apply Convexity.StdSimplex.ext; ext i
  let emb : Fin (normalDim t + 1) ↪o
      Fin ((SemiSimplexCategory.toSimplexCategory.obj n).len + 1) :=
    (normalSupport t).orderEmbOfFin (normalSupport_card t)
  let w : Fin (normalDim t + 1) →₀ ℝ := (normalBary t).down.weights
  have hmap : (SemiSimplexCategory.toTop.{u}.map (normalEmb t) (normalBary t)).down.weights i =
      (Finsupp.mapDomain (⇑emb) w) i := rfl
  rw [hmap]
  by_cases hi : i ∈ normalSupport t
  · have hr : i ∈ Set.range (⇑emb) := by
      rw [Finset.range_orderEmbOfFin (normalSupport t) (normalSupport_card t)]; exact hi
    obtain ⟨j, hj⟩ := hr
    rw [← hj, Finsupp.mapDomain_apply_of_injective emb.injective]
    rfl
  · have hr : i ∉ Set.range (⇑emb) := by
      rw [Finset.range_orderEmbOfFin (normalSupport t) (normalSupport_card t)]; exact hi
    rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    exact (Finsupp.notMem_support_iff.mp (by simpa [normalSupport] using hi)).symm

private abbrev NormalForm (V : Type u) : Type u :=
  Σ d : ℕ, (Fin (d + 1) → V) × Convexity.StdSimplex ℝ (Fin (d + 1))

private lemma normalForm_eq_of_dim {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    {σ₁ : Fin (d₁ + 1) → V} {w₁ : StdSimplex ℝ (Fin (d₁ + 1))}
    {σ₂ : Fin (d₂ + 1) → V} {w₂ : StdSimplex ℝ (Fin (d₂ + 1))}
    (hσ : ∀ i, σ₁ i = σ₂ (Fin.cast (congrArg (· + 1) hd) i))
    (hw : ∀ i, w₁.weights i = w₂.weights (Fin.cast (congrArg (· + 1) hd) i)) :
    (⟨d₁, σ₁, w₁⟩ : NormalForm V) = ⟨d₂, σ₂, w₂⟩ := by
  subst hd; congr 1; exact Prod.ext (funext hσ) (StdSimplex.ext (Finsupp.ext hw))

private lemma normalForm_fst_snd {d₁ d₂ : ℕ}
    {σ₁ : Fin (d₁ + 1) → V} {w₁ : StdSimplex ℝ (Fin (d₁ + 1))}
    {σ₂ : Fin (d₂ + 1) → V} {w₂ : StdSimplex ℝ (Fin (d₂ + 1))}
    (h : (⟨d₁, σ₁, w₁⟩ : NormalForm V) = ⟨d₂, σ₂, w₂⟩) :
    ∃ hd : d₁ = d₂,
      (∀ i, σ₁ i = σ₂ (Fin.cast (congrArg (· + 1) hd) i)) ∧
      (∀ i, w₁.weights i = w₂.weights (Fin.cast (congrArg (· + 1) hd) i)) := by
  have hd : d₁ = d₂ := congrArg Sigma.fst h
  subst hd
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
  exact ⟨rfl, fun i ↦ congrFun h.1 i, fun i ↦ congrArg (fun w ↦ w.weights i) h.2⟩

private lemma normalForm_map {Y : OrderedSimplicialComplex V} {m n : SemiSimplexCategory}
    (f : m ⟶ n) (τ : Y.Simplex n.len) (s : SemiSimplexCategory.toTop.{u}.obj m) :
    (⟨normalDim (SemiSimplexCategory.toTop.{u}.map f s),
      ((Y.toSemiSimplicialSet.map (normalEmb (SemiSimplexCategory.toTop.{u}.map f s)).op τ).1,
        (normalBary (SemiSimplexCategory.toTop.{u}.map f s)).down)⟩ : NormalForm V) =
      ⟨normalDim s,
        ((Y.toSemiSimplicialSet.map (normalEmb s).op (Y.toSemiSimplicialSet.map f.op τ)).1,
          (normalBary s).down)⟩ := by
  let t : SemiSimplexCategory.toTop.{u}.obj n := SemiSimplexCategory.toTop.{u}.map f s
  let fEmb : Fin ((SemiSimplexCategory.toSimplexCategory.obj m).len + 1) ↪o
      Fin ((SemiSimplexCategory.toSimplexCategory.obj n).len + 1) :=
    SemiSimplexCategory.homEquiv f
  have hf : Function.Injective fEmb := fEmb.injective
  have ht_w : ∀ x : Fin ((SemiSimplexCategory.toSimplexCategory.obj n).len + 1),
      t.down.weights x = (Finsupp.mapDomain (⇑fEmb) s.down.weights) x := fun _ ↦ rfl
  have hsupp : normalSupport t = (normalSupport s).map fEmb.toEmbedding := by
    apply Finset.ext; intro i; rw [Finset.mem_map]
    simp only [normalSupport, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hi
      have hne : t.down.weights i ≠ 0 := Finsupp.mem_support_iff.mp hi
      by_cases hir : i ∈ Set.range (⇑fEmb)
      · obtain ⟨j, rfl⟩ := hir
        refine ⟨j, Finsupp.mem_support_iff.mpr ?_, rfl⟩
        rwa [ht_w, Finsupp.mapDomain_apply_of_injective hf] at hne
      · exact absurd (ht_w i ▸ Finsupp.mapDomain_of_notMem_range _ _ hir) hne
    · rintro ⟨j, hj, rfl⟩
      refine Finsupp.mem_support_iff.mpr ?_
      rw [ht_w, Finsupp.mapDomain_apply_of_injective hf]
      exact Finsupp.mem_support_iff.mp hj
  have hd : normalDim t = normalDim s := by simp only [normalDim, hsupp, Finset.card_map]
  let gEmb : Fin (normalDim t + 1) ↪o
      Fin ((SemiSimplexCategory.toSimplexCategory.obj n).len + 1) :=
    ((Fin.castOrderIso (congrArg (· + 1) hd)).toOrderEmbedding.trans
      ((normalSupport s).orderEmbOfFin (normalSupport_card s))).trans fEmb
  have hg : (normalSupport t).orderEmbOfFin (normalSupport_card t) = gEmb := by
    symm; refine Finset.orderEmbOfFin_unique' (normalSupport_card t) fun i ↦ ?_
    rw [hsupp, Finset.mem_map]
    exact ⟨_, Finset.orderEmbOfFin_mem (normalSupport s) (normalSupport_card s)
      (Fin.cast (congrArg (· + 1) hd) i), rfl⟩
  refine normalForm_eq_of_dim hd (fun i ↦ ?_) (fun i ↦ ?_)
  · change τ.1 ((normalSupport t).orderEmbOfFin (normalSupport_card t) i) = τ.1 (gEmb i)
    rw [hg]
  · change t.down.weights ((normalSupport t).orderEmbOfFin (normalSupport_card t) i) =
      s.down.weights ((normalSupport s).orderEmbOfFin (normalSupport_card s) _)
    rw [hg]; change t.down.weights (gEmb i) = _
    rw [ht_w]; exact Finsupp.mapDomain_apply_of_injective hf _ _

private noncomputable def normalFormChart (Y : OrderedSimplicialComplex V)
    (n : SemiSimplexCategory) :
    let _ : TopologicalSpace (NormalForm V) := ⊤
    C(Y.toTopObj.obj (op n) × SemiSimplexCategory.toTop.{u}.obj n, NormalForm V) :=
  let _ : TopologicalSpace (NormalForm V) := ⊤
  ⟨fun p ↦ (⟨normalDim p.2,
    ((Y.toSemiSimplicialSet.map (normalEmb p.2).op (p.1 : Y.Simplex n.len)).1,
      (normalBary p.2).down)⟩ : NormalForm V), continuous_top⟩

private noncomputable def normalFormDesc (Y : OrderedSimplicialComplex V) :
    Y.realization → NormalForm V :=
  let _ : TopologicalSpace (NormalForm V) := ⊤
  TauCeti.fatRealization.desc (normalFormChart Y)
    (fun {_ _} f τ s ↦ (normalForm_map f τ s).symm)

private lemma normalFormDesc_ι (Y : OrderedSimplicialComplex V) (n : SemiSimplexCategory)
    (τ : Y.Simplex n.len) (t : SemiSimplexCategory.toTop.{u}.obj n) :
    normalFormDesc Y (TauCeti.fatRealization.ι Y.toTopObj n (τ, t)) =
      ⟨normalDim t, ((Y.toSemiSimplicialSet.map (normalEmb t).op τ).1, (normalBary t).down)⟩ := by
  let _ : TopologicalSpace (NormalForm V) := ⊤
  exact TauCeti.fatRealization.desc_ι (X := Y.toTopObj) (normalFormChart Y)
    (fun {_ _} f τ s ↦ (normalForm_map f τ s).symm) n (τ, t)

private lemma isClosed_of_forall_slice {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] {S : Set (A × B)} (h : ∀ a, IsClosed {b : B | (a, b) ∈ S}) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; rintro ⟨a, b⟩ hab
  exact ⟨({a} : Set A) ×ˢ {b' : B | (a, b') ∈ S}ᶜ, fun ⟨_, _⟩ ⟨rfl, hy⟩ ↦ hy,
    (isOpen_discrete _).prod (h a).isOpen_compl, rfl, hab⟩

private lemma ι_cast_normal (X : OrderedSimplicialComplex U) {m : SemiSimplexCategory}
    (σ₀ : X.Simplex m.len) (s₀ : SemiSimplexCategory.toTop.{u}.obj m)
    {d : ℕ} (hd : d = normalDim s₀) (b : SemiSimplexCategory.toTop.{u}.obj ⦋d⦌ₛ)
    (hb : ∀ i, b.down.weights i =
      (normalBary s₀).down.weights (Fin.cast (congrArg (· + 1) hd) i)) :
    TauCeti.fatRealization.ι X.toTopObj ⦋d⦌ₛ
      (X.toSemiSimplicialSet.map
        (SemiSimplexCategory.homEquiv.symm
          ((Fin.castOrderIso (congrArg (· + 1) hd)).toOrderEmbedding.trans
            ((normalSupport s₀).orderEmbOfFin (normalSupport_card s₀)))).op σ₀, b) =
      TauCeti.fatRealization.ι X.toTopObj m (σ₀, s₀) := by
  subst hd
  have hσ_eq :
      X.toSemiSimplicialSet.map
        (SemiSimplexCategory.homEquiv.symm
          ((Fin.castOrderIso rfl).toOrderEmbedding.trans
            ((normalSupport s₀).orderEmbOfFin (normalSupport_card s₀)))).op σ₀ =
      X.toSemiSimplicialSet.map (normalEmb s₀).op σ₀ := Subtype.ext rfl
  have hb_eq : b = normalBary s₀ := ULift.ext (Convexity.StdSimplex.ext (Finsupp.ext hb))
  have hpair :
      ((X.toSemiSimplicialSet.map
        (SemiSimplexCategory.homEquiv.symm
          ((Fin.castOrderIso rfl).toOrderEmbedding.trans
            ((normalSupport s₀).orderEmbOfFin (normalSupport_card s₀)))).op σ₀, b) :
        X.toTopObj.obj (op ⦋normalDim s₀⦌ₛ) × SemiSimplexCategory.toTop.{u}.obj ⦋normalDim s₀⦌ₛ) =
      (X.toTopObj.map (normalEmb s₀).op σ₀, normalBary s₀) := Prod.ext hσ_eq hb_eq
  exact (congrArg (TauCeti.fatRealization.ι X.toTopObj ⦋normalDim s₀⦌ₛ) hpair).trans
    ((TauCeti.fatRealization.ι_map X.toTopObj (normalEmb s₀) σ₀ (normalBary s₀)).trans
      (by rw [toTop_map_normalEmb]))

private lemma exists_rep (X : OrderedSimplicialComplex U) (p : X.realization) :
    ∃ (n : SemiSimplexCategory) (σ : X.Simplex n.len)
      (t : SemiSimplexCategory.toTop.{u}.obj n),
      TauCeti.fatRealization.ι X.toTopObj n (σ, t) = p :=
  TauCeti.fatRealization.ι_jointly_surjective X.toTopObj p

private lemma semiSimplicialSet_map_apply (X : OrderedSimplicialComplex V)
    {m : ℕ} {n : SemiSimplexCategory} (f : Fin (m + 1) ↪o Fin (n.len + 1))
    (σ : X.Simplex n.len) (i : Fin (m + 1)) :
    (X.toSemiSimplicialSet.map ((SemiSimplexCategory.homEquiv (n := ⦋m⦌ₛ)).symm f).op σ).1 i =
      σ.1 (f i) :=
  congrArg (fun g : Fin (m + 1) ↪o Fin (n.len + 1) ↦ σ.1 (g i))
    (Equiv.apply_symm_apply SemiSimplexCategory.homEquiv f)

private lemma normalEmb_apply (X : OrderedSimplicialComplex V) {n : SemiSimplexCategory}
    (σ : X.Simplex n.len) (t : SemiSimplexCategory.toTop.{u}.obj n)
    (i : Fin (normalDim t + 1)) :
    (X.toSemiSimplicialSet.map (normalEmb t).op σ).1 i =
      σ.1 ((normalSupport t).orderEmbOfFin (normalSupport_card t) i) :=
  semiSimplicialSet_map_apply X ((normalSupport t).orderEmbOfFin (normalSupport_card t)) σ i

private lemma realizationMap_ι {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Hom Y) (n : SemiSimplexCategory) (σ : X.Simplex n.len)
    (t : SemiSimplexCategory.toTop.{u}.obj n) :
    φ.realizationMap (TauCeti.fatRealization.ι X.toTopObj n (σ, t)) =
      TauCeti.fatRealization.ι Y.toTopObj n (φ.mapSimplex σ, t) :=
  TauCeti.fatRealization.map_ι φ.toSemiSimplicialNatTrans n σ t

private lemma normalForm_eq_of_ι_eq (Y : OrderedSimplicialComplex V)
    {m n : SemiSimplexCategory} {σ₁ : Y.Simplex m.len}
    {s₁ : SemiSimplexCategory.toTop.{u}.obj m} {σ₂ : Y.Simplex n.len}
    {s₂ : SemiSimplexCategory.toTop.{u}.obj n}
    (h : TauCeti.fatRealization.ι Y.toTopObj m (σ₁, s₁) =
      TauCeti.fatRealization.ι Y.toTopObj n (σ₂, s₂)) :
    ∃ hd : normalDim s₁ = normalDim s₂,
      (∀ i : Fin (normalDim s₁ + 1), (Y.toSemiSimplicialSet.map (normalEmb s₁).op σ₁).1 i =
        (Y.toSemiSimplicialSet.map (normalEmb s₂).op σ₂).1
          (Fin.cast (congrArg (· + 1) hd) i)) ∧
      (∀ i : Fin (normalDim s₁ + 1), (normalBary s₁).down.weights i =
        (normalBary s₂).down.weights (Fin.cast (congrArg (· + 1) hd) i)) :=
  normalForm_fst_snd ((normalFormDesc_ι Y m σ₁ s₁).symm.trans
    ((congrArg (normalFormDesc Y) h).trans (normalFormDesc_ι Y n σ₂ s₂)))

private lemma realizationMap_injective {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} {φ : X.Hom Y} (hφ : Function.Injective φ) :
    Function.Injective φ.realizationMap := by
  intro p₁ p₂ hp
  obtain ⟨n₁, σ₁, t₁, rfl⟩ := exists_rep X p₁
  obtain ⟨n₂, σ₂, t₂, rfl⟩ := exists_rep X p₂
  rw [realizationMap_ι, realizationMap_ι] at hp
  obtain ⟨hdim, hσ, hw⟩ := normalForm_eq_of_ι_eq Y hp
  have hw' : ∀ i : Fin (normalDim t₂ + 1),
      (normalBary t₂).down.weights i =
        (normalBary t₁).down.weights (Fin.cast (congrArg (· + 1) hdim.symm) i) := fun i ↦
    (congrArg (normalBary t₂).down.weights
      (Fin.ext rfl : i = Fin.cast (congrArg (· + 1) hdim)
        (Fin.cast (congrArg (· + 1) hdim.symm) i))).trans
      (hw (Fin.cast (congrArg (· + 1) hdim.symm) i)).symm
  have h1 := ι_cast_normal X σ₁ t₁ hdim.symm (normalBary t₂) hw'
  let emb₁ : Fin (normalDim t₂ + 1) ↪o Fin (n₁.len + 1) :=
    (Fin.castOrderIso (congrArg (· + 1) hdim.symm)).toOrderEmbedding.trans
      ((normalSupport t₁).orderEmbOfFin (normalSupport_card t₁))
  have h_eq :
      X.toSemiSimplicialSet.map
        ((SemiSimplexCategory.homEquiv (n := ⦋normalDim t₂⦌ₛ)).symm emb₁).op σ₁ =
      X.toSemiSimplicialSet.map (normalEmb t₂).op σ₂ := by
    refine Subtype.ext (funext fun (i : Fin (normalDim t₂ + 1)) ↦ ?_)
    have hL :
        (X.toSemiSimplicialSet.map
          ((SemiSimplexCategory.homEquiv (n := ⦋normalDim t₂⦌ₛ)).symm emb₁).op σ₁).1 i =
        σ₁.1 (emb₁ i) := semiSimplicialSet_map_apply X emb₁ σ₁ i
    have hR : (X.toSemiSimplicialSet.map (normalEmb t₂).op σ₂).1 i =
        σ₂.1 ((normalSupport t₂).orderEmbOfFin (normalSupport_card t₂) i) :=
      normalEmb_apply X σ₂ t₂ i
    have hi := hσ (Fin.cast (congrArg (· + 1) hdim.symm) i)
    rw [normalEmb_apply, normalEmb_apply] at hi
    have hidx : Fin.cast (congrArg (· + 1) hdim)
        (Fin.cast (congrArg (· + 1) hdim.symm) i) = i := Fin.ext rfl
    rw [hidx] at hi
    exact hL.trans ((hφ hi).trans hR.symm)
  have h2 :
      TauCeti.fatRealization.ι X.toTopObj ⦋normalDim t₂⦌ₛ
        (X.toSemiSimplicialSet.map
          ((SemiSimplexCategory.homEquiv (n := ⦋normalDim t₂⦌ₛ)).symm emb₁).op σ₁,
          normalBary t₂) =
      TauCeti.fatRealization.ι X.toTopObj ⦋normalDim t₂⦌ₛ
        (X.toSemiSimplicialSet.map (normalEmb t₂).op σ₂, normalBary t₂) :=
    congrArg (fun σ ↦ TauCeti.fatRealization.ι X.toTopObj ⦋normalDim t₂⦌ₛ (σ, normalBary t₂)) h_eq
  have h3 :
      TauCeti.fatRealization.ι X.toTopObj ⦋normalDim t₂⦌ₛ
        (X.toSemiSimplicialSet.map (normalEmb t₂).op σ₂, normalBary t₂) =
      TauCeti.fatRealization.ι X.toTopObj n₂ (σ₂, t₂) :=
    (TauCeti.fatRealization.ι_map X.toTopObj (normalEmb t₂) σ₂ (normalBary t₂)).trans
      (by rw [toTop_map_normalEmb])
  exact h1.symm.trans (h2.trans h3)

private lemma isClosed_preimage_realizationMap_slice {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} {φ : X.Hom Y} (hφ : Function.Injective φ)
    {C : Set X.realization} (hC : ∀ m, IsClosed (TauCeti.fatRealization.ι X.toTopObj m ⁻¹' C))
    (n : SemiSimplexCategory) (τ' : Y.Simplex n.len) :
    IsClosed {b : SemiSimplexCategory.toTop.{u}.obj n |
      ((τ' : ↑(Y.toTopObj.obj (op n))), b) ∈
        TauCeti.fatRealization.ι Y.toTopObj n ⁻¹' (φ.realizationMap '' C)} := by
  let Idx := Σ (d : Fin (n.len + 1)) (f : Fin (d.1 + 1) ↪o Fin (n.len + 1)),
    {σ : X.Simplex d.1 // φ ∘ σ.1 = τ'.1 ∘ f}
  let idxHom (idx : Idx) : ⦋idx.1.1⦌ₛ ⟶ n := SemiSimplexCategory.homEquiv.symm idx.2.1
  have (d : Fin (n.len + 1)) : Finite (Fin (d.1 + 1) ↪o Fin (n.len + 1)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have (d : Fin (n.len + 1)) (f : Fin (d.1 + 1) ↪o Fin (n.len + 1)) :
      Subsingleton {σ : X.Simplex d.1 // φ ∘ σ.1 = τ'.1 ∘ f} :=
    ⟨fun a b ↦ Subtype.ext (Subtype.ext (funext fun i ↦ hφ (congrFun (a.2.trans b.2.symm) i)))⟩
  have hEq : {b : SemiSimplexCategory.toTop.{u}.obj n |
      ((τ' : ↑(Y.toTopObj.obj (op n))), b) ∈
        TauCeti.fatRealization.ι Y.toTopObj n ⁻¹' (φ.realizationMap '' C)} =
      ⋃ idx : Idx,
        (SemiSimplexCategory.toTop.{u}.map (idxHom idx)) ''
          {s | TauCeti.fatRealization.ι X.toTopObj ⦋idx.1.1⦌ₛ (idx.2.2.1, s) ∈ C} := by
    ext t; constructor
    · rintro ⟨q, hqC, hqt⟩
      obtain ⟨m, σ₀, s₀, rfl⟩ := exists_rep X q
      rw [realizationMap_ι] at hqt
      obtain ⟨hdim, hσnf, hwnf⟩ := normalForm_eq_of_ι_eq Y hqt
      have hdt : normalDim t < n.len + 1 := by
        have hle := (normalSupport t).card_le_univ
        rw [normalSupport_card, Fintype.card_fin] at hle
        change normalDim t + 1 ≤ n.len + 1 at hle; omega
      let dFin : Fin (n.len + 1) := ⟨normalDim t, hdt⟩
      let emb₀ : ⦋dFin.1⦌ₛ ⟶ m := SemiSimplexCategory.homEquiv.symm
        ((Fin.castOrderIso (congrArg (· + 1) hdim.symm)).toOrderEmbedding.trans
          ((normalSupport s₀).orderEmbOfFin (normalSupport_card s₀)))
      let σ : X.Simplex dFin.1 := X.toSemiSimplicialSet.map emb₀.op σ₀
      have hσ_eq : φ ∘ σ.1 = τ'.1 ∘ (normalSupport t).orderEmbOfFin (normalSupport_card t) := by
        ext i
        have h1 := hσnf (Fin.cast (congrArg (· + 1) hdim.symm) i)
        rw [normalEmb_apply, normalEmb_apply] at h1
        have h2 : σ.1 i =
            σ₀.1 ((normalSupport s₀).orderEmbOfFin (normalSupport_card s₀)
              (Fin.cast (congrArg (· + 1) hdim.symm) i)) :=
          semiSimplicialSet_map_apply X _ σ₀ i
        change φ (σ.1 i) = _
        rw [h2]; exact h1
      have hbt : ∀ i, (normalBary t).down.weights i =
          (normalBary s₀).down.weights (Fin.cast (congrArg (· + 1) hdim.symm) i) := fun i ↦
        (hwnf (Fin.cast (congrArg (· + 1) hdim.symm) i)).symm
      refine Set.mem_iUnion.mpr ⟨⟨dFin, _, σ, hσ_eq⟩, normalBary t, ?_, toTop_map_normalEmb t⟩
      have hι_eq := ι_cast_normal X σ₀ s₀ (hdim.symm : dFin.1 = normalDim s₀) (normalBary t) hbt
      exact Eq.mp (congrArg (· ∈ C) hι_eq.symm) hqC
    · rw [Set.mem_iUnion]; rintro ⟨⟨d, f, σ, hσ⟩, s, hsC, rfl⟩
      refine ⟨TauCeti.fatRealization.ι X.toTopObj ⦋d.1⦌ₛ (σ, s), hsC, ?_⟩
      let fHom : ⦋d.1⦌ₛ ⟶ n := SemiSimplexCategory.homEquiv.symm f
      have hmap : φ.mapSimplex σ = Y.toSemiSimplicialSet.map fHom.op τ' := by
        refine Subtype.ext (funext fun (i : Fin (d.1 + 1)) ↦ ?_)
        change φ (σ.1 i) = (Y.toSemiSimplicialSet.map fHom.op τ').1 i
        rw [semiSimplicialSet_map_apply]
        exact congrFun hσ i
      have h1 := realizationMap_ι φ ⦋d.1⦌ₛ σ s
      have h2 :
          TauCeti.fatRealization.ι Y.toTopObj ⦋d.1⦌ₛ (φ.mapSimplex σ, s) =
            TauCeti.fatRealization.ι Y.toTopObj n
              (τ', SemiSimplexCategory.toTop.{u}.map fHom s) :=
        (congrArg (fun x ↦ TauCeti.fatRealization.ι Y.toTopObj ⦋d.1⦌ₛ (x, s)) hmap).trans
          (TauCeti.fatRealization.ι_map Y.toTopObj fHom τ' s)
      exact h1.trans h2
  rw [hEq]; refine isClosed_iUnion_of_finite fun idx ↦ ?_
  have : CompactSpace (SemiSimplexCategory.toTop.{u}.obj ⦋idx.1.1⦌ₛ) :=
    (Homeomorph.ulift (X := StdSimplex ℝ (Fin (idx.1.1 + 1)))).symm.compactSpace
  have : T2Space (SemiSimplexCategory.toTop.{u}.obj n) :=
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).comp
      Homeomorph.ulift.isEmbedding).t2Space
  exact (((hC ⦋idx.1.1⦌ₛ).preimage (continuous_const.prodMk continuous_id)).isCompact.image
    (SemiSimplexCategory.toTop.{u}.map (idxHom idx)).hom.continuous).isClosed

/-- Any vertex-injective morphism induces a closed topological embedding of fat realizations. -/
theorem Hom.isClosedEmbedding_realizationMap {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} {φ : X.Hom Y} (hφ : Function.Injective φ) :
    IsClosedEmbedding φ.realizationMap := by
  refine .of_continuous_injective_isClosedMap φ.realizationMap.hom.continuous
    (realizationMap_injective hφ) fun C hC ↦ ?_
  rw [TauCeti.fatRealization.isClosed_iff] at hC ⊢; intro n
  exact isClosed_of_forall_slice fun (τ : ↑(Y.toTopObj.obj (op n))) ↦
    isClosed_preimage_realizationMap_slice hφ hC n τ

/-- An interior point of a `Y`-simplex `τ` (all barycentric weights positive) lies in the image of
`φ.realizationMap` for a simplicial morphism `φ` if and only if `τ` is in the image of
`φ.mapSimplex`. -/
theorem Hom.mem_range_realizationMap_ι_iff {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} (φ : X.Hom Y)
    {n : SemiSimplexCategory} (τ : Y.Simplex n.len)
    {t : SemiSimplexCategory.toTop.{u}.obj n} (ht : ∀ i, 0 < t.down.weights i) :
    TauCeti.fatRealization.ι Y.toTopObj n (τ, t) ∈ Set.range φ.realizationMap ↔
      ∃ σ : X.Simplex n.len, φ.mapSimplex σ = τ := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨m, σ₀, s₀, rfl⟩ := exists_rep X p
    rw [realizationMap_ι] at hp
    obtain ⟨hdim_eq, hσnf, _⟩ := normalForm_eq_of_ι_eq Y hp
    have hsupp_t : normalSupport t = Finset.univ := by
      ext i; simp only [normalSupport, Finsupp.mem_support_iff, Finset.mem_univ, iff_true]
      exact (ht i).ne'
    have hdim_t : normalDim t = n.len := by simp [normalDim, hsupp_t]; rfl
    have hdim : n.len = normalDim s₀ := (hdim_eq.trans hdim_t).symm
    let emb₀ : ⦋n.len⦌ₛ ⟶ m := SemiSimplexCategory.homEquiv.symm
      ((Fin.castOrderIso (congrArg (· + 1) hdim)).toOrderEmbedding.trans
        ((normalSupport s₀).orderEmbOfFin (normalSupport_card s₀)))
    refine ⟨X.toSemiSimplicialSet.map emb₀.op σ₀, ?_⟩
    have hemb_t : (normalSupport t).orderEmbOfFin (normalSupport_card t) =
        (Fin.castOrderIso (by rw [hdim_t]; rfl)).toOrderEmbedding :=
      (Finset.orderEmbOfFin_unique' (normalSupport_card t) fun _ ↦ by simp [hsupp_t]).symm
    have hσ' : φ ∘ (X.toSemiSimplicialSet.map emb₀.op σ₀).1 = τ.1 := by
      ext i
      have h1 := hσnf (Fin.cast (congrArg (· + 1) hdim) i)
      have heq_t : Fin.cast (congrArg (· + 1) hdim_eq) (Fin.cast (congrArg (· + 1) hdim) i) =
          Fin.cast (by rw [hdim_t]) i := Fin.ext rfl
      rw [heq_t, normalEmb_apply, normalEmb_apply, hemb_t] at h1
      change φ ((X.toSemiSimplicialSet.map emb₀.op σ₀).1 i) = τ.1 i
      rw [semiSimplicialSet_map_apply]
      exact h1
    exact Subtype.ext hσ'
  · rintro ⟨σ, rfl⟩
    exact ⟨TauCeti.fatRealization.ι X.toTopObj n (σ, t), realizationMap_ι φ n σ t⟩

end Realization

section Homology
open CategoryTheory.Limits
variable {U V : Type u}

/-- Ordered simplicial `n`-chains on `X` with coefficients in `R`. -/
abbrev Chain (X : OrderedSimplicialComplex V) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) := X.Simplex n →₀ R

/-- Boundary of a single `(n + 1)`-simplex `σ` as the alternating sum of its faces. -/
@[expose] noncomputable def boundaryCell {X : OrderedSimplicialComplex V} (R : Type v) [Ring R]
    {n : ℕ} (σ : X.Simplex (n + 1)) : X.Chain R n :=
  ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (σ.face j) 1

/-- Ordered simplicial boundary linear map `∂_n : C_{n+1}(X; R) →ₗ[R] C_n(X; R)`. -/
@[expose] noncomputable def boundary (X : OrderedSimplicialComplex V) (R : Type v) [Ring R]
    (n : ℕ) : X.Chain R (n + 1) →ₗ[R] X.Chain R n := Finsupp.linearCombination R (boundaryCell R)

@[simp] theorem boundary_single (X : OrderedSimplicialComplex V) (R : Type v) [Ring R] {n : ℕ}
    (σ : X.Simplex (n + 1)) (a : R) :
    X.boundary R n (Finsupp.single σ a) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (σ.face j) a := by
  have hc : ∀ j : ℕ, a * (-1 : R) ^ j = (-1) ^ j * a := fun j ↦
    ((Commute.neg_one_right a).pow_right j).eq
  simp only [boundary, Finsupp.linearCombination_single, boundaryCell, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one, hc]

/-- The square of the ordered simplicial boundary vanishes. -/
theorem boundary_boundary (X : OrderedSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    X.boundary R n ∘ₗ X.boundary R (n + 1) = 0 := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    boundary_single, map_sum, map_smul, Finset.smul_sum]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ Finsupp.single ((σ.face i).face j) (1 : R)) fun i j hij ↦
      congrArg (fun d ↦ Finsupp.single d (1 : R)) (σ.face_face hij)
  simp_rw [← Int.cast_smul_eq_zsmul R] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using h

/-- The ordered simplicial chain complex of `X` over `R`. -/
@[expose] noncomputable def chainComplex (X : OrderedSimplicialComplex V) (R : Type v) [Ring R] :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (X.Chain R n)) (fun n ↦ ModuleCat.ofHom (X.boundary R n))
    (fun n ↦ by rw [← ModuleCat.ofHom_comp, X.boundary_boundary R n]; rfl)

/-- Categorical `n`-th homology module `H_n(X; R)` of `X`. -/
abbrev Homology (X : OrderedSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    Type (max u v) := (X.chainComplex R).homology n

/-- The `n`-th Betti number `β_n(X; 𝔽) = dim_𝔽 H_n(X; 𝔽)` over a division ring `𝔽`. -/
@[expose] noncomputable def bettiNumber (X : OrderedSimplicialComplex V) (𝔽 : Type v)
    [DivisionRing 𝔽] (n : ℕ) : ℕ := Module.finrank 𝔽 (X.Homology 𝔽 n)

/-- Isomorphism of ordered simplicial chain complexes induced by `φ : X.Iso Y`. -/
@[expose] noncomputable def Iso.chainComplexIso {X : OrderedSimplicialComplex U}
    {Y : OrderedSimplicialComplex V} (φ : X.Iso Y) (R : Type v) [Ring R] :
    X.chainComplex R ≅ Y.chainComplex R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := ModuleCat.ofHom (Finsupp.lmapDomain R R (φ.simplexEquiv n))
        inv := ModuleCat.ofHom (Finsupp.lmapDomain R R (φ.simplexEquiv n).symm)
        hom_inv_id := by
          apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
          change Finsupp.lmapDomain R R (φ.simplexEquiv n).symm
            (Finsupp.lmapDomain R R (φ.simplexEquiv n) (Finsupp.single σ 1)) = Finsupp.single σ 1
          simp
        inv_hom_id := by
          apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring ?_
          change Finsupp.lmapDomain R R (φ.simplexEquiv n)
            (Finsupp.lmapDomain R R (φ.simplexEquiv n).symm (Finsupp.single τ 1)) =
            Finsupp.single τ 1
          simp })
    (fun n j hj ↦ by
      cases hj; apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun (σ : X.Simplex (j + 1)) ↦ LinearMap.ext_ring ?_
      dsimp only [chainComplex]
      rw [ChainComplex.of_d, ChainComplex.of_d]
      change Y.boundary R j (Finsupp.lmapDomain R R (φ.simplexEquiv (j + 1))
          (Finsupp.single σ 1)) =
        Finsupp.lmapDomain R R (φ.simplexEquiv j) (X.boundary R j (Finsupp.single σ 1))
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary_single, map_sum,
        map_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2)

/-- Isomorphic ordered simplicial complexes have equal Betti numbers in every degree. -/
theorem Iso.bettiNumber_eq {X : OrderedSimplicialComplex U} {Y : OrderedSimplicialComplex V}
    (φ : X.Iso Y) (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    X.bettiNumber 𝔽 n = Y.bettiNumber 𝔽 n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) n).mapIso
    (φ.chainComplexIso 𝔽)).toLinearEquiv.finrank_eq

/-- If `X.Simplex n` is empty, the `n`-th Betti number vanishes over any division ring. -/
theorem bettiNumber_eq_zero_of_isEmpty (X : OrderedSimplicialComplex V) (𝔽 : Type v)
    [DivisionRing 𝔽] {n : ℕ} [IsEmpty (X.Simplex n)] : X.bettiNumber 𝔽 n = 0 := by
  have : Subsingleton ((X.chainComplex 𝔽).X n) := inferInstanceAs (Subsingleton (X.Simplex n →₀ 𝔽))
  exact ModuleCat.finrank_eq_zero_of_isZero
    (((X.chainComplex 𝔽).exactAt_iff n).2
      (ShortComplex.exact_of_isZero_X₂ _
        (ModuleCat.isZero_iff_subsingleton.mpr this))).isZero_homology

/-- On finite `V`, if `X.simplexCount n = 0` then `X.bettiNumber 𝔽 n = 0`. -/
theorem bettiNumber_eq_zero_of_simplexCount_eq_zero [Finite V] (X : OrderedSimplicialComplex V)
    (𝔽 : Type v) [DivisionRing 𝔽] {n : ℕ} (h : X.simplexCount n = 0) :
    X.bettiNumber 𝔽 n = 0 := by
  have : Finite (X.Simplex n) := Subtype.finite
  rw [simplexCount_def, Nat.card_eq_zero] at h
  rcases h with hEmpty | hInf
  · exact X.bettiNumber_eq_zero_of_isEmpty 𝔽
  · exact absurd ‹Finite (X.Simplex n)› (not_finite_iff_infinite.mpr hInf)

/-- On a finite vertex type `V`, all Betti numbers vanish in degrees `≥ Nat.card V`. -/
theorem bettiNumber_eq_zero_of_card_lt [Finite V] (X : OrderedSimplicialComplex V) (𝔽 : Type v)
    [DivisionRing 𝔽] {n : ℕ} (h : Nat.card V ≤ n) : X.bettiNumber 𝔽 n = 0 := by
  have := X.isEmpty_simplex_of_card_lt h
  exact X.bettiNumber_eq_zero_of_isEmpty 𝔽

/-- Euler–Poincaré identity up to `d` for any `Nat.card V ≤ d` over a division ring `𝔽`. -/
theorem eulerChar_eq_sum_bettiNumber [Finite V] (X : OrderedSimplicialComplex V) (𝔽 : Type v)
    [DivisionRing 𝔽] {d : ℕ} (hd : Nat.card V ≤ d) :
    X.eulerChar = ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (X.bettiNumber 𝔽 n : ℤ) := by
  rw [X.eulerChar_eq_sum_simplexCount hd]
  cases d with
  | zero => simp
  | succ m =>
    have (n : ℕ) : Finite (X.Simplex n) := Subtype.finite
    have hfin (i : ℕ) (_ : i ≤ m) : Module.Finite 𝔽 ((X.chainComplex 𝔽).X i) := by
      let := Fintype.ofFinite (X.Simplex i)
      change Module.Finite 𝔽 (X.Simplex i →₀ 𝔽); infer_instance
    have hd0 : (X.chainComplex 𝔽).d (m + 1) m = 0 := by
      have := X.isEmpty_simplex_of_card_lt (n := m + 1) (by omega)
      have : Subsingleton ((X.chainComplex 𝔽).X (m + 1)) :=
        inferInstanceAs (Subsingleton (X.Simplex (m + 1) →₀ 𝔽))
      apply ModuleCat.hom_ext; ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]
    have hep :=
      ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology (X.chainComplex 𝔽) hfin hd0
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans hep
    let := Fintype.ofFinite (X.Simplex n)
    change _ = (-1 : ℤ) ^ n * (Module.finrank 𝔽 (X.Simplex n →₀ 𝔽) : ℤ)
    rw [Module.finrank_finsupp_self, X.simplexCount_def, Nat.card_eq_fintype_card]

/-- `finsum` Euler–Poincaré identity for any ordered simplicial complex on finite `V`. -/
theorem eulerChar_eq_finsum_bettiNumber [Finite V] (X : OrderedSimplicialComplex V) (𝔽 : Type v)
    [DivisionRing 𝔽] :
    X.eulerChar = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (X.bettiNumber 𝔽 n : ℤ) := by
  rw [X.eulerChar_eq_sum_bettiNumber 𝔽 (le_refl (Nat.card V)),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (Nat.card V))]
  intro n hn; rw [Finset.mem_coe, Finset.mem_range]; by_contra hnd
  simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.natCast_eq_zero] at hn
  exact hn (Or.inr (X.bettiNumber_eq_zero_of_card_lt 𝔽 (Nat.le_of_not_lt hnd)))

end Homology
end OrderedSimplicialComplex
end AlgebraicTopology

namespace Digraph
section DirectedFlag
open AlgebraicTopology
variable {U V : Type u}

/-- A tuple `σ : Fin n → V` is a directed `n`-clique iff injective with `D.Adj (σ i) (σ j)`
for all `i < j`. -/
@[expose] def IsDirectedClique (D : Digraph V) {n : ℕ} (σ : Fin n → V) : Prop :=
  Function.Injective σ ∧ ∀ ⦃i j : Fin n⦄, i < j → D.Adj (σ i) (σ j)

/-- Definitional characterization of `Digraph.IsDirectedClique`. -/
theorem isDirectedClique_iff (D : Digraph V) {n : ℕ} {σ : Fin n → V} :
    D.IsDirectedClique σ ↔ Function.Injective σ ∧ ∀ ⦃i j : Fin n⦄, i < j → D.Adj (σ i) (σ j) :=
  Iff.rfl

/-- Type of directed `n`-cliques in `D`. -/
abbrev DirectedClique (D : Digraph V) (n : ℕ) : Type u := {σ : Fin n → V // D.IsDirectedClique σ}

/-- The directed flag complex `dFl(D)` whose `n`-simplices are directed `(n + 1)`-cliques. -/
@[expose] def directedFlagComplex (D : Digraph V) : OrderedSimplicialComplex V where
  simplices n := {σ : Fin (n + 1) → V | D.IsDirectedClique σ}
  injective' h := h.1
  downClosed' f _ h := ⟨h.1.comp f.injective, fun _ _ hij ↦ h.2 (f.strictMono hij)⟩

@[simp] theorem mem_directedFlagComplex (D : Digraph V) {n : ℕ} {σ : Fin (n + 1) → V} :
    σ ∈ D.directedFlagComplex.simplices n ↔ D.IsDirectedClique σ := Iff.rfl

/-- A digraph copy `f : H.Copy G` induces a morphism on directed flag complexes. -/
@[expose] def Copy.directedFlagComplexHom {H : Digraph U} {G : Digraph V} (f : H.Copy G) :
    H.directedFlagComplex.Hom G.directedFlagComplex where
  toFun := f; map_mem' h := ⟨f.injective.comp h.1, fun _ _ hij ↦ f.map_adj (h.2 hij)⟩

/-- Any digraph copy induces a closed embedding on directed flag fat realizations. -/
theorem Copy.isClosedEmbedding_directedFlagMap {H : Digraph U} {G : Digraph V} (f : H.Copy G) :
    IsClosedEmbedding f.directedFlagComplexHom.realizationMap :=
  OrderedSimplicialComplex.Hom.isClosedEmbedding_realizationMap f.injective

/-- Spanning subdigraph inclusion `D₁ ≤ D₂` induces a closed embedding of realizations. -/
theorem isClosedEmbedding_directedFlagMap_of_le {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    IsClosedEmbedding (Digraph.Copy.ofLE h).directedFlagComplexHom.realizationMap :=
  (Digraph.Copy.ofLE h).isClosedEmbedding_directedFlagMap

/-- Induced subdigraph `D.induce S` embeds as a closed subspace on directed flag realizations. -/
theorem isClosedEmbedding_directedFlagMap_induce (D : Digraph V) (S : Set V) :
    IsClosedEmbedding (Digraph.Copy.induce D S).directedFlagComplexHom.realizationMap :=
  (Digraph.Copy.induce D S).isClosedEmbedding_directedFlagMap

/-- A digraph isomorphism `φ : D.Iso E` induces an isomorphism of directed flag complexes. -/
@[expose] def Iso.directedFlagComplexIso {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    D.directedFlagComplex.Iso E.directedFlagComplex where
  toEquiv := φ.toEquiv
  map_mem_iff' {n σ} := by
    simp only [mem_directedFlagComplex, isDirectedClique_iff, φ.toEquiv.injective.of_comp_iff,
      Function.comp_apply]
    exact and_congr_right fun _ ↦ forall₃_congr fun i j _ ↦ φ.map_rel_iff

/-- Isomorphic digraphs have homeomorphic directed flag realizations. -/
@[expose] noncomputable def Iso.directedFlagRealizationHomeomorph {D : Digraph U} {E : Digraph V}
    (φ : D.Iso E) : D.directedFlagComplex.realization ≃ₜ E.directedFlagComplex.realization :=
  φ.directedFlagComplexIso.realizationHomeomorph

/-- Isomorphic digraphs have equal directed `(n + 1)`-clique counts. -/
theorem Iso.directedFlagSimplexCount_eq {D : Digraph U} {E : Digraph V} (φ : D.Iso E) (n : ℕ) :
    D.directedFlagComplex.simplexCount n = E.directedFlagComplex.simplexCount n :=
  φ.directedFlagComplexIso.simplexCount_eq n

/-- Isomorphic digraphs have equal directed flag Betti numbers over any division ring `𝔽`. -/
theorem Iso.directedFlagBettiNumber_eq {D : Digraph U} {E : Digraph V} (φ : D.Iso E) (𝔽 : Type v)
    [DivisionRing 𝔽] (n : ℕ) :
    D.directedFlagComplex.bettiNumber 𝔽 n = E.directedFlagComplex.bettiNumber 𝔽 n :=
  φ.directedFlagComplexIso.bettiNumber_eq 𝔽 n

/-- Isomorphic digraphs have equal directed flag Euler characteristic. -/
theorem Iso.directedFlagEulerChar_eq {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    D.directedFlagComplex.eulerChar = E.directedFlagComplex.eulerChar :=
  φ.directedFlagComplexIso.eulerChar_eq

/-- Witness on `Fin 3`: empty digraph has `χ = 3`, transitive tournament has `χ = 1`. -/
theorem exists_fin_three_directedFlagEulerChar_distinct :
    (⊥ : Digraph (Fin 3)).directedFlagComplex.eulerChar = 3 ∧
      (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 3))).directedFlagComplex.eulerChar =
        1 := by
  let T : Digraph (Fin 3) := Digraph.ofLinearOrder inferInstance
  have eBot : (⊥ : Digraph (Fin 3)).directedFlagComplex.Simplex 0 ≃ Fin 3 :=
    ⟨fun σ ↦ σ.1 0, fun v ↦ ⟨fun _ ↦ v,
      fun i j _ ↦ Fin.ext (by omega),
      fun i j hij ↦ absurd (Fin.ext (by omega) : i = j) (ne_of_lt hij)⟩,
      fun σ ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
  have hb0 : (⊥ : Digraph (Fin 3)).directedFlagComplex.simplexCount 0 = 3 := by
    rw [OrderedSimplicialComplex.simplexCount_def, Nat.card_congr eBot, Nat.card_fin]
  have hbp (n : ℕ) : (⊥ : Digraph (Fin 3)).directedFlagComplex.simplexCount (n + 1) = 0 := by
    have : IsEmpty ((⊥ : Digraph (Fin 3)).directedFlagComplex.Simplex (n + 1)) :=
      ⟨fun σ ↦ σ.2.2 (show (0 : Fin (n + 2)) < 1 from Fin.zero_lt_one)⟩
    simp
  have hT (k : ℕ) : T.directedFlagComplex.Simplex k ≃ {σ : Fin (k + 1) → Fin 3 // StrictMono σ} :=
    ⟨fun σ ↦ ⟨σ.1, fun _ _ h ↦ σ.2.2 h⟩, fun σ ↦ ⟨σ.1, σ.2.injective, fun _ _ h ↦ σ.2 h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc (k : ℕ) : T.directedFlagComplex.simplexCount k =
      Fintype.card {σ : Fin (k + 1) → Fin 3 // StrictMono σ} := by
    rw [OrderedSimplicialComplex.simplexCount_def, Nat.card_congr (hT k), Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · rw [OrderedSimplicialComplex.eulerChar_eq_sum_simplexCount _ (d := 3) (by simp),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hb0, hbp]
  · change T.directedFlagComplex.eulerChar = 1
    rw [OrderedSimplicialComplex.eulerChar_eq_sum_simplexCount _ (d := 3) (by simp),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have c0 : T.directedFlagComplex.simplexCount 0 = 3 := by rw [hc]; decide
    have c1 : T.directedFlagComplex.simplexCount 1 = 3 := by rw [hc]; decide
    have c2 : T.directedFlagComplex.simplexCount 2 = 1 := by rw [hc]; decide
    simp [c0, c1, c2]

end DirectedFlag
end Digraph
