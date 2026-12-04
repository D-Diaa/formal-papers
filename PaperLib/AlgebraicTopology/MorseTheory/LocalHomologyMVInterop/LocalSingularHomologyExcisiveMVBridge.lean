/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import TauCeti.Topology.Category.TopPair
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Local Singular Homology and Excisive Mayer–Vietoris Bridge

This module establishes an add-only excisive small-chain approximation and excisive Mayer–Vietoris
long exact sequence for covers whose interiors cover the ambient space, proves agreement with
`TopCat.mayerVietorisδ` on open covers, and bridges this excisive Mayer–Vietoris calculus with
punctured-neighborhood local singular homology (`TauCeti.singularHomologyComplSingletonIsoOfChart`,
`TauCeti.singularHomologyComplSingletonIso`,
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEq`,
`TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero`,
`TauCeti.isIso_singularHomologyMap_compl_of_chart`). All results are proved under standard Lean
axioms.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Metric Module

universe w v u

namespace AlgebraicTopology.LocalOrientCechMVInterop

/-! ### Section 1: Excisive small-chain homotopy equivalence and Mayer–Vietoris sequence -/

section ExcisiveSmallChains

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) (hcov : ⋃ i, interior (U i) = Set.univ)

/-- Chain homotopy equivalence between singular chains subordinate to an excisive cover `U`
(`⋃ i, interior (U i) = Set.univ`) and the full singular chain complex of `X`. -/
def excisiveCoverChainHomotopyEquiv :
    HomotopyEquiv ((X.smallSingularSubcomplex U : SSet).chainComplex R)
      ((TopCat.toSSet.obj X).chainComplex R) :=
  TauCeti.chainComplexMapHomotopyEquivOfSubdivision (R := R)
    (i := (X.smallSingularSubcomplex U).ι) (h := TauCeti.singularSubdivisionHomotopy R X)
    (fun _ _ hf ↦ by
      simpa only [TauCeti.singularSubdivisionChainMap_f] using
        TauCeti.comp_singularSubdivisionX_mem_chainRange hf)
    (fun _ _ hf ↦ by
      simpa only [TauCeti.singularSubdivisionHomotopy_hom] using
        TauCeti.comp_singularPrismX_mem_chainRange hf)
    (fun _ σ ↦ by
      obtain ⟨m, hm⟩ := TauCeti.exists_iterate_singularSubdivision_factor_small R
        (fun i ↦ interior (U i)) (fun _ ↦ isOpen_interior) hcov σ
      obtain ⟨f, hf⟩ := hm m le_rfl
      have hmaps : ∀ i, Set.MapsTo (𝟙 X) (interior (U i)) (U (id i)) :=
        fun _ _ hx ↦ interior_subset hx
      refine ⟨m, (TauCeti.mem_chainRange_iff _).2
        ⟨f ≫ (SSet.chainComplexMap
          (X.smallSingularSubcomplexMap (fun i ↦ interior (U i)) U (𝟙 X) id hmaps) R).f _, ?_⟩⟩
      rw [Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
        TopCat.smallSingularSubcomplexMap_ι, TopCat.toSSet.map_id, Category.comp_id, hf])

/-- Strict chain retraction of the singular chain complex of `X` onto the chains subordinate to
an excisive cover `U` (`⋃ i, interior (U i) = Set.univ`). -/
def excisiveCoverRetraction :
    (TopCat.toSSet.obj X).chainComplex R ⟶ (X.smallSingularSubcomplex U : SSet).chainComplex R :=
  (excisiveCoverChainHomotopyEquiv R U hcov).inv

@[simp]
lemma excisiveCoverChainHomotopyEquiv_hom :
    (excisiveCoverChainHomotopyEquiv R U hcov).hom =
      SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R :=
  TauCeti.chainComplexMapHomotopyEquivOfSubdivision_hom _ _ _

/-- `excisiveCoverRetraction` is a strict left inverse to the small-chain inclusion. -/
@[reassoc (attr := simp)]
lemma chainComplexMap_comp_excisiveCoverRetraction :
    SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R ≫
      excisiveCoverRetraction R U hcov = 𝟙 _ := by
  rw [excisiveCoverRetraction, excisiveCoverChainHomotopyEquiv,
    TauCeti.chainComplexMapHomotopyEquivOfSubdivision_inv,
    TauCeti.chainComplexMap_comp_subdivisionRetraction]

/-- Homology isomorphism induced by the inclusion of chains subordinate to an excisive cover `U`. -/
def excisiveCoverHomologyIso [CategoryWithHomology C] (n : ℕ) :
    ((X.smallSingularSubcomplex U : SSet).chainComplex R).homology n ≅
      ((TopCat.toSSet.obj X).chainComplex R).homology n :=
  (excisiveCoverChainHomotopyEquiv R U hcov).toHomologyIso n

@[simp]
lemma excisiveCoverHomologyIso_hom [CategoryWithHomology C] (n : ℕ) :
    (excisiveCoverHomologyIso R U hcov n).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) n := by
  rw [← excisiveCoverChainHomotopyEquiv_hom R U hcov]; rfl

include hcov in
/-- The inclusion of chains subordinate to an excisive cover induces a homology isomorphism in
every degree. -/
theorem isIso_homologyMap_smallSingularChainι_of_interior_cover [CategoryWithHomology C] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι R) n) := by
  rw [← excisiveCoverHomologyIso_hom R U hcov n]
  infer_instance

end ExcisiveSmallChains

section ExcisiveMayerVietorisCore

/-- For a pair of subsets `A, B`, the indexed union of `interior (![A, B] i)` over `Fin 2` equals
`interior A ∪ interior B`. -/
lemma iUnion_interior_vecCons_pair {α : Type*} [TopologicalSpace α] (A B : Set α) :
    (⋃ i : Fin 2, interior (![A, B] i)) = interior A ∪ interior B := by
  have hfun : (fun i : Fin 2 ↦ interior (![A, B] i)) = ![interior A, interior B] := by
    ext i; fin_cases i <;> rfl
  rw [hfun, Set.iUnion_vecCons_pair]

private lemma union_eq_univ_of_interior_union_eq_univ {α : Type*} [TopologicalSpace α]
    {A B : Set α} (hAB : interior A ∪ interior B = Set.univ) : A ∪ B = Set.univ :=
  Set.eq_univ_of_subset (Set.union_subset_union interior_subset interior_subset) hAB

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}} {A B : Set X}

/-- The excisive Mayer–Vietoris connecting morphism `Hₙ(X) ⟶ Hₘ(A ∩ B)` (`m + 1 = n`) for an
excisive pair `(A, B)` satisfying `interior A ∪ interior B = Set.univ`. -/
def excisiveCoverMayerVietorisδ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (TopCat.toSSet.obj X).homology R n ⟶
      (TopCat.toSSet.obj (TopCat.of ↥(A ∩ B))).homology R m :=
  (excisiveCoverHomologyIso R ![A, B]
    ((iUnion_interior_vecCons_pair A B).trans hAB) n).inv ≫
    SSet.mayerVietorisδ R (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h

/-- Definitional unfolding of `excisiveCoverMayerVietorisδ`. -/
lemma excisiveCoverMayerVietorisδ_def (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R hAB n m h =
      (excisiveCoverHomologyIso R ![A, B]
        ((iUnion_interior_vecCons_pair A B).trans hAB) n).inv ≫
        SSet.mayerVietorisδ R
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h := by
  rfl

/-- Precomposing `excisiveCoverMayerVietorisδ` with the small-chain homology inclusion recovers
`SSet.mayerVietorisδ`. -/
@[reassoc (attr := simp)]
lemma homologyMap_ι_comp_excisiveCoverMayerVietorisδ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n ≫
      excisiveCoverMayerVietorisδ R hAB n m h =
      SSet.mayerVietorisδ R
        (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h := by
  rw [excisiveCoverMayerVietorisδ, SSet.homologyMap,
    ← excisiveCoverHomologyIso_hom R ![A, B]
      ((iUnion_interior_vecCons_pair A B).trans hAB) n, Iso.hom_inv_id_assoc]

/-- When both subsets `A` and `B` are open and cover `X`, `excisiveCoverMayerVietorisδ` agrees
with `TopCat.mayerVietorisδ`. -/
theorem excisiveCoverMayerVietorisδ_eq_mayerVietorisδ (hA : IsOpen A) (hB : IsOpen B)
    (hAB_open : A ∪ B = Set.univ) (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R hAB n m h =
      TopCat.mayerVietorisδ R hA hB hAB_open n m h := by
  have : IsIso (SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n) :=
    isIso_homologyMap_smallSingularChainι_of_interior_cover R ![A, B]
      ((iUnion_interior_vecCons_pair A B).trans hAB) n
  apply (cancel_epi (SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n)).1
  rw [homologyMap_ι_comp_excisiveCoverMayerVietorisδ R hAB n m h,
    TopCat.homologyMap_ι_comp_mayerVietorisδ R hA hB hAB_open n m h]

private lemma excisiveCoverMayerVietorisFromBiprod_comp_homologyMap_ι (A B : Set X) (n : ℕ) :
    SSet.mayerVietorisFromBiprod R
        (TopCat.toSmallSingularSubcomplex ![A, B] (Matrix.cons_val_zero A ![B]).superset)
        (TopCat.toSmallSingularSubcomplex ![A, B]
          ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset) n ≫
      SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n =
    SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))) n := by
  ext <;> simp [← SSet.homologyMap_comp]

@[reassoc (attr := simp)]
lemma excisiveCoverMayerVietorisδ_toBiprod (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R hAB n m h ≫
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) m = 0 := by
  simp [excisiveCoverMayerVietorisδ]

@[reassoc (attr := simp)]
lemma excisiveCoverMayerVietorisFromBiprod_δ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.mayerVietorisFromBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))) n ≫
      excisiveCoverMayerVietorisδ R hAB n m h = 0 := by
  rw [← excisiveCoverMayerVietorisFromBiprod_comp_homologyMap_ι, Category.assoc,
    homologyMap_ι_comp_excisiveCoverMayerVietorisδ R hAB n m h,
    SSet.mayerVietorisFromBiprod_δ R _ n m h]

/-- Exactness of the excisive Mayer–Vietoris sequence at `Hₘ(A ∩ B)`. -/
theorem excisiveCoverMayerVietoris_exact₁ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (excisiveCoverMayerVietorisδ_toBiprod R hAB n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₁ R
      (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h)
  refine ShortComplex.isoMk
    (excisiveCoverHomologyIso R ![A, B] ((iUnion_interior_vecCons_pair A B).trans hAB) n)
    (Iso.refl _) (Iso.refl _) ?_ (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
  dsimp only
  rw [Iso.refl_hom, Category.comp_id, excisiveCoverHomologyIso_hom,
    homologyMap_ι_comp_excisiveCoverMayerVietorisδ R hAB n m h]

/-- Exactness of the excisive Mayer–Vietoris sequence at `Hₙ(A) ⊞ Hₙ(B)`. -/
theorem excisiveCoverMayerVietoris_exact₂ (hAB : interior A ∪ interior B = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _
      (SSet.mayerVietorisToBiprod_fromBiprod R
        ((TopCat.commSq_ofHom_inter A B).map TopCat.toSSet) n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₂ R (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (excisiveCoverHomologyIso R ![A, B] ((iUnion_interior_vecCons_pair A B).trans hAB) n)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]) ?_
  dsimp only
  rw [excisiveCoverHomologyIso_hom, Iso.refl_hom, Category.id_comp,
    excisiveCoverMayerVietorisFromBiprod_comp_homologyMap_ι]

/-- Exactness of the excisive Mayer–Vietoris sequence at `Hₙ(X)`. -/
theorem excisiveCoverMayerVietoris_exact₃ (hAB : interior A ∪ interior B = Set.univ)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (excisiveCoverMayerVietorisFromBiprod_δ R hAB n m h)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₃ R
      (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B) n m h)
  refine ShortComplex.isoMk (Iso.refl _)
    (excisiveCoverHomologyIso R ![A, B] ((iUnion_interior_vecCons_pair A B).trans hAB) n)
    (Iso.refl _) ?_ ?_
  · dsimp only
    rw [excisiveCoverHomologyIso_hom, Iso.refl_hom, Category.id_comp,
      excisiveCoverMayerVietorisFromBiprod_comp_homologyMap_ι]
  · dsimp only
    rw [Iso.refl_hom, Category.comp_id, excisiveCoverHomologyIso_hom,
      homologyMap_ι_comp_excisiveCoverMayerVietorisδ R hAB n m h]

/-- Surjectivity of `H₀(A) ⊞ H₀(B) ⟶ H₀(X)` for an excisive interior cover. -/
theorem epi_excisiveCoverMayerVietorisFromBiprod_zero (hAB : interior A ∪ interior B = Set.univ) :
    Epi (SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B))) 0) :=
  TopCat.epi_mayerVietorisFromBiprod_zero R (union_eq_univ_of_interior_union_eq_univ hAB)

/-- If `interior A ∪ interior B = Set.univ` and `H_{k+1}(X)` and `H_k(X)` vanish, the
Mayer–Vietoris morphism `H_k(A ∩ B) ⟶ H_k(A) ⊞ H_k(B)` is an isomorphism. -/
theorem isIso_mayerVietorisToBiprod_of_interior_cover
    (hAB : interior A ∪ interior B = Set.univ) (k : ℕ)
    (h₁ : IsZero ((TopCat.toSSet.obj X).homology R (k + 1)))
    (h₀ : IsZero ((TopCat.toSSet.obj X).homology R k)) :
    IsIso (SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A)))))
      k) := by
  have := (excisiveCoverMayerVietoris_exact₁ R hAB (k + 1) k).mono_g (h₁.eq_of_src _ _)
  have := (excisiveCoverMayerVietoris_exact₂ R hAB k).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Canonical direct-sum isomorphism `H_k(A ∩ B) ≅ H_k(A) ⊞ H_k(B)` for an excisive cover when
`H_{k+1}(X)` and `H_k(X)` vanish. -/
def excisiveCoverMayerVietorisIso
    (hAB : interior A ∪ interior B = Set.univ) (k : ℕ)
    (h₁ : IsZero ((TopCat.toSSet.obj X).homology R (k + 1)))
    (h₀ : IsZero ((TopCat.toSSet.obj X).homology R k)) :
    (TopCat.toSSet.obj (TopCat.of ↥(A ∩ B))).homology R k ≅
      (TopCat.toSSet.obj (TopCat.of ↥A)).homology R k ⊞
        (TopCat.toSSet.obj (TopCat.of ↥B)).homology R k :=
  @asIso _ _ _ _
    (SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A)))))
      k)
    (isIso_mayerVietorisToBiprod_of_interior_cover R hAB k h₁ h₀)

@[simp]
lemma excisiveCoverMayerVietorisIso_hom
    (hAB : interior A ∪ interior B = Set.univ) (k : ℕ)
    (h₁ : IsZero ((TopCat.toSSet.obj X).homology R (k + 1)))
    (h₀ : IsZero ((TopCat.toSSet.obj X).homology R k)) :
    (excisiveCoverMayerVietorisIso R hAB k h₁ h₀).hom =
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) k := by
  rfl

/-- Naturality of `SSet.mayerVietorisToBiprod` under subspace inclusions `A₁ ⊆ A₂` and `B₁ ⊆ B₂`. -/
@[reassoc]
theorem mayerVietorisToBiprod_inclusion_naturality {A₁ A₂ B₁ B₂ : Set X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (k : ℕ) :
    SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B₁)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A₁))))) k ≫
      Limits.biprod.map
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hA))) R k)
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hB))) R k) =
      SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_inter hA hB))))
        R k ≫
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B₂)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A₂))))) k := by
  refine SSet.mayerVietorisToBiprod_naturality R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_inter hA hB))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hA)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hB)))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) k

end ExcisiveMayerVietorisCore

/-! ### Section 2: Excisive interior-cover lemmas for chart complements -/

section InteriorCovers

/-- If `U` is open and `K` is closed with `K ⊆ U`, then the interiors of `U` and `Kᶜ` cover `M`. -/
theorem interior_union_compl_eq_univ_of_isClosed_subset {M : Type w} [TopologicalSpace M]
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    interior U ∪ interior Kᶜ = Set.univ := by
  rw [hU.interior_eq, hK.isOpen_compl.interior_eq]
  exact Set.eq_univ_of_subset (Set.union_subset_union_left _ hKU) (Set.union_compl_self K)

/-- In a `T₁` space, an open neighborhood `U` of `x` and `{x}ᶜ` form an excisive interior cover. -/
theorem interior_union_compl_singleton_eq_univ {M : Type w} [TopologicalSpace M] [T1Space M]
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    interior U ∪ interior ({x}ᶜ : Set M) = Set.univ :=
  interior_union_compl_eq_univ_of_isClosed_subset hU isClosed_singleton
    (Set.singleton_subset_iff.2 hx)

/-- For a chart `φ : OpenPartialHomeomorph M E` and `x ∈ φ.source`, `(φ.source, {x}ᶜ)` is an
excisive interior cover of `M`. -/
theorem chart_source_compl_singleton_interior_cover {M : Type w} [TopologicalSpace M] [T1Space M]
    {E : Type w} [TopologicalSpace E] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) :
    interior (φ.source : Set M) ∪ interior ({x}ᶜ : Set M) = Set.univ :=
  interior_union_compl_singleton_eq_univ φ.open_source hx

/-- The `Fin 2`-indexed form of `chart_source_compl_singleton_interior_cover`. -/
theorem chart_source_compl_singleton_iUnion_interior {M : Type w} [TopologicalSpace M] [T1Space M]
    {E : Type w} [TopologicalSpace E] (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) :
    (⋃ i : Fin 2, interior (![(φ.source : Set M), ({x}ᶜ : Set M)] i)) = Set.univ :=
  (iUnion_interior_vecCons_pair (φ.source : Set M) ({x}ᶜ : Set M)).trans
    (chart_source_compl_singleton_interior_cover φ hx)

/-- For a chart `φ : OpenPartialHomeomorph M E` and `K ⊆ φ.target` with `φ.symm '' K` closed in
`M`, `(φ.source, (φ.symm '' K)ᶜ)` is an excisive interior cover of `M`. -/
theorem chart_source_compl_symm_image_interior_cover {M : Type w} [TopologicalSpace M]
    {E : Type w} [TopologicalSpace E] (φ : OpenPartialHomeomorph M E) {K : Set E}
    (hLc : IsClosed (φ.symm '' K)) (hKφ : K ⊆ φ.target) :
    interior (φ.source : Set M) ∪ interior ((φ.symm '' K)ᶜ : Set M) = Set.univ :=
  interior_union_compl_eq_univ_of_isClosed_subset φ.open_source hLc
    (fun _ ⟨_, hz, h⟩ ↦ h ▸ φ.map_target (hKφ hz))

end InteriorCovers

/-! ### Section 3: Small-chain specializations on chart-complement covers -/

section ChartSmallChains

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [TopologicalSpace E]
  (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)

/-- Excisive small-chain retraction onto chains subordinate to `(φ.source, {x}ᶜ)`. -/
def chartComplSmallSingularRetraction :
    (TopCat.toSSet.obj (TopCat.of M)).chainComplex R ⟶
      (((TopCat.of M).smallSingularSubcomplex
        ![(φ.source : Set (TopCat.of M)), ({x}ᶜ : Set (TopCat.of M))] : SSet)).chainComplex R :=
  excisiveCoverRetraction R (X := TopCat.of M)
    ![(φ.source : Set (TopCat.of M)), ({x}ᶜ : Set (TopCat.of M))]
    (chart_source_compl_singleton_iUnion_interior φ hx)

/-- Chain homotopy equivalence between chains subordinate to `(φ.source, {x}ᶜ)` and full singular
chains on `M`. -/
def chartComplSmallSingularChainHomotopyEquiv :
    HomotopyEquiv
      ((((TopCat.of M).smallSingularSubcomplex
        ![(φ.source : Set (TopCat.of M)), ({x}ᶜ : Set (TopCat.of M))] : SSet)).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) :=
  excisiveCoverChainHomotopyEquiv R (X := TopCat.of M)
    ![(φ.source : Set (TopCat.of M)), ({x}ᶜ : Set (TopCat.of M))]
    (chart_source_compl_singleton_iUnion_interior φ hx)

/-- Homology isomorphism induced by the inclusion of chains subordinate to `(φ.source, {x}ᶜ)`. -/
def chartComplSmallSingularHomologyIso [CategoryWithHomology C] (n : ℕ) :
    ((((TopCat.of M).smallSingularSubcomplex
        ![(φ.source : Set (TopCat.of M)),
          ({x}ᶜ : Set (TopCat.of M))] : SSet)).chainComplex R).homology
        n ≅
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R).homology n :=
  excisiveCoverHomologyIso R (X := TopCat.of M)
    ![(φ.source : Set (TopCat.of M)), ({x}ᶜ : Set (TopCat.of M))]
    (chart_source_compl_singleton_iUnion_interior φ hx) n

end ChartSmallChains

/-! ### Section 4: Connecting-morphism bridge between excisive MV and local homology -/

section BoundaryBridge

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- Canonical identification of `A ∩ B` with the subspace of `TopPair.interPair A B`. -/
def interToInterPairSnd {X : TopCat.{w}} (A B : Set X) :
    TopCat.of ↥(A ∩ B) ⟶ (TopPair.interPair A B).snd :=
  TopCat.ofHom ⟨fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩, by fun_prop⟩

private lemma interToInterPairSnd_comp_map {X : TopCat.{w}} (A B : Set X) :
    interToInterPairSnd A B ≫ (TopPair.interPair A B).map =
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B))) := by
  ext z; rfl

/-- **Excisive Mayer–Vietoris / pair boundary factorization.** For any excisive cover `(A, B)` of
`X` (`interior A ∪ interior B = Set.univ`), the excisive Mayer–Vietoris connecting morphism
`Hₙ(X) ⟶ Hₘ(A ∩ B)` followed by `A ∩ B ≅ (A, A ∩ B).snd` factors as `Hₙ(X) ⟶ Hₙ(X, B)`, the
inverse excision isomorphism `Hₙ(A, A ∩ B) ≅ Hₙ(X, B)`, and `Hₙ(A, A ∩ B) ⟶ Hₘ(A ∩ B)`. -/
@[reassoc]
theorem excisiveCoverMayerVietorisδ_eq_pairδ {X : TopCat.{w}} {A B : Set X}
    (hAB : interior A ∪ interior B = Set.univ) (n m : ℕ) (h : m + 1 = n := by lia) :
    have := TopPair.isIso_singularHomologyMap_excisionMap R A B hAB n
    excisiveCoverMayerVietorisδ R hAB n m h ≫
        SSet.homologyMap (TopCat.toSSet.map (interToInterPairSnd A B)) R m =
      (TopPair.ofSubset B).singularHomologyπ R n ≫
        inv (TopPair.singularHomologyMap (TopPair.excisionMap A B) R n) ≫
        (TopPair.interPair A B).singularHomologyδ R n m h := by
  have := TopPair.isIso_singularHomologyMap_excisionMap R A B hAB n
  let sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A B
  let hS₁ := SSet.shortExact_mayerVietorisShortComplex R sq
  let P := TopPair.interPair A B
  let hS₂ := P.shortExact_singularChainComplexShortComplex R
  let τ₁ : (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.X₁ ⟶
      (P.singularChainComplexShortComplex R).X₁ :=
    SSet.chainComplexMap (TopCat.toSSet.map (interToInterPairSnd A B)) R
  let τ₂ : (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.X₂ ⟶
      (P.singularChainComplexShortComplex R).X₂ := Limits.biprod.fst
  have hcomm₁ : (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.f ≫ τ₂ =
      τ₁ ≫ (P.singularChainComplexShortComplex R).f := by
    dsimp only [τ₁, τ₂, P, sq]
    change Limits.biprod.lift
        (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left)))) R)
        (-SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right)))) R) ≫
        Limits.biprod.fst =
      SSet.chainComplexMap (TopCat.toSSet.map (interToInterPairSnd A B)) R ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopPair.interPair A B).map) R
    rw [Limits.biprod.lift_fst, ← Functor.map_comp ((SSet.chainComplexFunctor C).obj R),
      ← Functor.map_comp TopCat.toSSet, interToInterPairSnd_comp_map]
    rfl
  have hzero : (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.f ≫
      (τ₂ ≫ (P.singularChainComplexShortComplex R).g) = 0 := by
    rw [← Category.assoc, hcomm₁, Category.assoc, (P.singularChainComplexShortComplex R).zero,
      comp_zero]
  let τ₃ : ((X.smallSingularSubcomplex ![A, B] : SSet).chainComplex R) ⟶
      P.singularChainComplex R :=
    hS₁.gIsCokernel.desc (CokernelCofork.ofπ (τ₂ ≫ (P.singularChainComplexShortComplex R).g) hzero)
  have hcomm₂ : (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.g ≫ τ₃ =
      τ₂ ≫ (P.singularChainComplexShortComplex R).g :=
    hS₁.gIsCokernel.fac (CokernelCofork.ofπ (τ₂ ≫ (P.singularChainComplexShortComplex R).g) hzero)
      WalkingParallelPair.one
  let Φ : (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex ⟶
      P.singularChainComplexShortComplex R :=
    { τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃, comm₁₂ := hcomm₁.symm, comm₂₃ := hcomm₂.symm }
  have hδ := HomologicalComplex.HomologySequence.δ_naturality Φ hS₁ hS₂ n m h
  have hτ₃_exc :
      τ₃ ≫ TopPair.singularChainComplexMap (TopPair.excisionMap A B) R =
        SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R ≫
          (TopPair.ofSubset B).singularChainComplexπ R := by
    have : Epi (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.g := hS₁.epi_g
    apply (cancel_epi (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.g).1
    erw [← Category.assoc, hcomm₂, Category.assoc]
    change (Limits.biprod.fst :
        ((TopCat.toSSet.obj (TopCat.of ↥A)).chainComplex R ⊞
          (TopCat.toSSet.obj (TopCat.of ↥B)).chainComplex R) ⟶ _) ≫
        P.singularChainComplexπ R ≫ TopPair.singularChainComplexMap (TopPair.excisionMap A B) R =
      Limits.biprod.desc
        (SSet.chainComplexMap
          (TopCat.toSmallSingularSubcomplex ![A, B] (Matrix.cons_val_zero A ![B]).superset) R)
        (SSet.chainComplexMap
          (TopCat.toSmallSingularSubcomplex ![A, B]
            ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset) R) ≫
        SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R ≫
          (TopPair.ofSubset B).singularChainComplexπ R
    apply Limits.biprod.hom_ext'
    · rw [Limits.biprod.inl_fst_assoc, Limits.biprod.inl_desc_assoc]
      erw [← TopPair.singularChainComplexπ_pair_naturality (TopPair.excisionMap A B) R,
        ← Category.assoc, ← Functor.map_comp ((SSet.chainComplexFunctor C).obj R),
        TopCat.toSmallSingularSubcomplex_ι]
      congr 1
      change SSet.chainComplexMap
          (TopCat.toSSet.map (TopPair.Hom.fst (TopPair.excisionMap A B))) R =
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))) R
      congr 2
      ext z
      exact TopPair.excisionMap_fst_apply A B z
    · rw [Limits.biprod.inr_fst_assoc, zero_comp, Limits.biprod.inr_desc_assoc]
      erw [← Category.assoc, ← Functor.map_comp ((SSet.chainComplexFunctor C).obj R),
        TopCat.toSmallSingularSubcomplex_ι]
      change 0 = SSet.chainComplexMap (TopCat.toSSet.map (TopPair.ofSubset B).map) R ≫
        (TopPair.ofSubset B).singularChainComplexπ R
      exact (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset B) R).symm
  have hτ₃_hom :
      HomologicalComplex.homologyMap τ₃ n ≫
          TopPair.singularHomologyMap (TopPair.excisionMap A B) R n =
        SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n ≫
          (TopPair.ofSubset B).singularHomologyπ R n := by
    have h1 := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hτ₃_exc
    have hL : HomologicalComplex.homologyMap
        (τ₃ ≫ TopPair.singularChainComplexMap (TopPair.excisionMap A B) R) n =
        HomologicalComplex.homologyMap τ₃ n ≫
          TopPair.singularHomologyMap (TopPair.excisionMap A B) R n :=
      HomologicalComplex.homologyMap_comp τ₃
        (TopPair.singularChainComplexMap (TopPair.excisionMap A B) R) n
    have hR : HomologicalComplex.homologyMap
        (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R ≫
          (TopPair.ofSubset B).singularChainComplexπ R) n =
        SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n ≫
          (TopPair.ofSubset B).singularHomologyπ R n :=
      HomologicalComplex.homologyMap_comp
        (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R)
        ((TopPair.ofSubset B).singularChainComplexπ R) n
    exact hL.symm.trans (h1.trans hR)
  have hτ₃_eq :
      (excisiveCoverHomologyIso R ![A, B]
          ((iUnion_interior_vecCons_pair A B).trans hAB) n).inv ≫
          HomologicalComplex.homologyMap τ₃ n =
        (TopPair.ofSubset B).singularHomologyπ R n ≫
          inv (TopPair.singularHomologyMap (TopPair.excisionMap A B) R n) := by
    refine (Iso.inv_comp_eq _).2 ?_
    rw [excisiveCoverHomologyIso_hom]
    apply (cancel_mono (TopPair.singularHomologyMap (TopPair.excisionMap A B) R n)).1
    have hcancel :
        ((TopPair.ofSubset B).singularHomologyπ R n ≫
            inv (TopPair.singularHomologyMap (TopPair.excisionMap A B) R n)) ≫
          TopPair.singularHomologyMap (TopPair.excisionMap A B) R n =
        (TopPair.ofSubset B).singularHomologyπ R n := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hτ₃_hom.trans (congrArg
      (SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n ≫ ·) hcancel.symm |>.trans
      (Category.assoc _ _ _).symm)
  rw [excisiveCoverMayerVietorisδ_def R hAB n m h, Category.assoc,
    SSet.mayerVietorisδ_def R sq n m h]
  have hδ' : (SSet.shortExact_mayerVietorisShortComplex R sq).δ n m h ≫
        SSet.homologyMap (TopCat.toSSet.map (interToInterPairSnd A B)) R m =
      HomologicalComplex.homologyMap τ₃ n ≫ P.singularHomologyδ R n m h := hδ
  exact (congrArg
      ((excisiveCoverHomologyIso R ![A, B]
        ((iUnion_interior_vecCons_pair A B).trans hAB) n).inv ≫ ·) hδ').trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.singularHomologyδ R n m h) hτ₃_eq).trans (Category.assoc _ _ _)))

/-- Naturality of `excisiveCoverMayerVietorisδ` under inclusions `A₁ ⊆ A₂` and `B₁ ⊆ B₂`. -/
@[reassoc]
theorem excisiveCoverMayerVietorisδ_inclusion_naturality {X : TopCat.{w}} {A₁ A₂ B₁ B₂ : Set X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h₁ : interior A₁ ∪ interior B₁ = Set.univ)
    (h₂ : interior A₂ ∪ interior B₂ = Set.univ) (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R h₁ n m h ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_inter hA hB)))) R m =
      excisiveCoverMayerVietorisδ R h₂ n m h := by
  have hf : ∀ i, Set.MapsTo (𝟙 X) (![A₁, B₁] i) (![A₂, B₂] (id i)) := by
    intro i; fin_cases i
    · exact fun _ hx ↦ hA hx
    · exact fun _ hx ↦ hB hx
  let φ₄ := X.smallSingularSubcomplexMap ![A₁, B₁] ![A₂, B₂] (𝟙 X) id hf
  have hι : φ₄ ≫ (X.smallSingularSubcomplex ![A₂, B₂]).ι =
      (X.smallSingularSubcomplex ![A₁, B₁]).ι := by
    rw [TopCat.smallSingularSubcomplexMap_ι, TopCat.toSSet.map_id, Category.comp_id]
  have hnat := SSet.mayerVietorisδ_naturality R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_inter hA hB))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hA)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hB))) φ₄
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A₁ B₁)
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex A₂ B₂)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)
    (TopCat.toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap
      ![A₁, B₁] ![A₂, B₂] (𝟙 X) id hf
      (Matrix.cons_val_zero A₁ ![B₁]).superset (Matrix.cons_val_zero A₂ ![B₂]).superset hA)
    (TopCat.toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap
      ![A₁, B₁] ![A₂, B₂] (𝟙 X) id hf
      ((Matrix.cons_val_one A₁ ![B₁]).trans (Matrix.cons_val_zero B₁ ![])).superset
      ((Matrix.cons_val_one A₂ ![B₂]).trans (Matrix.cons_val_zero B₂ ![])).superset hB)
    n m h
  rw [excisiveCoverMayerVietorisδ_def R h₁ n m h, excisiveCoverMayerVietorisδ_def R h₂ n m h,
    Category.assoc, hnat, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, excisiveCoverHomologyIso_hom]
  have hcomp : SSet.homologyMap φ₄ R n ≫
      (excisiveCoverHomologyIso R ![A₂, B₂]
        ((iUnion_interior_vecCons_pair A₂ B₂).trans h₂) n).hom =
      SSet.homologyMap (X.smallSingularSubcomplex ![A₁, B₁]).ι R n := by
    rw [excisiveCoverHomologyIso_hom]
    change SSet.homologyMap φ₄ R n ≫
        SSet.homologyMap (X.smallSingularSubcomplex ![A₂, B₂]).ι R n = _
    rw [← SSet.homologyMap_comp, hι]
  change SSet.homologyMap φ₄ R n =
    SSet.homologyMap (X.smallSingularSubcomplex ![A₁, B₁]).ι R n ≫ _
  rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section ChartBoundary

variable {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [TopologicalSpace E]
  [T1Space E] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)

omit [T1Space M] [T1Space E] in
/-- Naturality of `TopPair.singularHomologyδ` along the excision map
`(φ.source, φ.source ∩ {x}ᶜ) ⟶ (M, {x}ᶜ)`. -/
@[reassoc]
theorem excisionMap_chart_singularHomologyδ_naturality (n m : ℕ) (h : m + 1 = n := by lia) :
    (TopPair.interPair (X := TopCat.of M) φ.source {x}ᶜ).singularHomologyδ R n m h ≫
        SSet.homologyMap
          (TopCat.toSSet.map
            (TopPair.Hom.snd (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ))) R m =
      TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ) R n ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyδ R n m h :=
  TopPair.singularHomologyδ_naturality R (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ)
    n m h

/-- Restriction of a chart `φ` to the punctured chart domain `φ.source ∩ {x}ᶜ`, landing in
`E ∖ {φ x}`. -/
def puncturedChartToComplHom :
    TopCat.of ↥((φ.source : Set (TopCat.of M)) ∩ ({x}ᶜ : Set (TopCat.of M))) ⟶
      (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).snd :=
  TopCat.ofHom
    ⟨fun z ↦ ⟨φ z.1, fun hz ↦ z.2.2 (φ.injOn z.2.1 hx hz)⟩,
      Continuous.subtype_mk (φ.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2.1) _⟩

omit [T1Space M] [T1Space E] in
private lemma interToInterPairSnd_comp_chartSnd :
    interToInterPairSnd (X := TopCat.of M) φ.source {x}ᶜ ≫
        TopPair.Hom.snd (TopPair.ofSubsetIso
          (X := TopCat.of φ.source) (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
          (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {φ x}ᶜ)
          fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom ≫
        TopPair.Hom.snd (TopPair.excisionMap (X := TopCat.of E) φ.target {φ x}ᶜ) =
      puncturedChartToComplHom φ hx := by
  ext z
  apply Subtype.ext
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TopPair.excisionMap_snd_apply, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_snd_apply,
    OpenPartialHomeomorph.toHomeomorphSourceTarget_apply_coe]

/-- Compatibility of `TauCeti.singularHomologyComplSingletonIsoOfChart` with the relative
connecting morphisms of `(φ.source, φ.source ∩ {x}ᶜ)` and `(E, {φ x}ᶜ)`. -/
@[reassoc]
theorem singularHomologyComplSingletonIsoOfChart_δ_comm (n m : ℕ) (h : m + 1 = n := by lia) :
    TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of M) φ.source {x}ᶜ) R n ≫
        (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx n).hom ≫
        (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyδ R n m h =
      (TopPair.interPair (X := TopCat.of M) φ.source {x}ᶜ).singularHomologyδ R n m h ≫
        SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd
          (TopPair.ofSubsetIso
            (X := TopCat.of φ.source) (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
            (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {φ x}ᶜ)
            fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom)) R m ≫
        SSet.homologyMap (TopCat.toSSet.map
          (TopPair.Hom.snd (TopPair.excisionMap (X := TopCat.of E) φ.target {φ x}ᶜ))) R m := by
  have h1 := TopPair.singularHomologyδ_naturality R
    (TopPair.excisionMap (X := TopCat.of E) φ.target {φ x}ᶜ) n m h
  have h2 := TopPair.singularHomologyδ_naturality R
    (TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
      φ.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {φ x}ᶜ)
      fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom n m h
  rw [
    TauCeti.singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom_assoc]
  erw [← h1, ← Category.assoc, ← h2, Category.assoc]
  rfl

/-- **Chart-level boundary bridge:** the excisive Mayer–Vietoris connecting morphism on
`(φ.source, {x}ᶜ)` followed by `puncturedChartToComplHom` equals the relative quotient
`Hₙ(M) ⟶ Hₙ(M, {x}ᶜ)` composed with `TauCeti.singularHomologyComplSingletonIsoOfChart` and the
pair connecting morphism `Hₙ(E, {φ x}ᶜ) ⟶ Hₘ(E ∖ {φ x})`. -/
@[reassoc]
theorem excisiveCoverMayerVietorisδ_comp_puncturedChart (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_singleton_interior_cover φ hx) n m h ≫
        SSet.homologyMap (TopCat.toSSet.map (puncturedChartToComplHom φ hx)) R m =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ R n ≫
        (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx n).hom ≫
        (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyδ R n m h := by
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of M) φ.open_source isClosed_singleton (Set.singleton_subset_iff.2 hx) n
  let g₁ := TopPair.Hom.snd (TopPair.ofSubsetIso
    (X := TopCat.of φ.source) (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
    (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {φ x}ᶜ)
    fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom
  let g₂ := TopPair.Hom.snd (TopPair.excisionMap (X := TopCat.of E) φ.target {φ x}ᶜ)
  have hfac : puncturedChartToComplHom φ hx =
      interToInterPairSnd (X := TopCat.of M) φ.source {x}ᶜ ≫ g₁ ≫ g₂ :=
    (interToInterPairSnd_comp_chartSnd φ hx).symm
  rw [hfac, Functor.map_comp, Functor.map_comp, SSet.homologyMap_comp, SSet.homologyMap_comp,
    ← Category.assoc, ← Category.assoc,
    excisiveCoverMayerVietorisδ_eq_pairδ R (X := TopCat.of M)
      (chart_source_compl_singleton_interior_cover φ hx) n m h]
  erw [Category.assoc, Category.assoc, Category.assoc,
    ← singularHomologyComplSingletonIsoOfChart_δ_comm R φ hx n m h, IsIso.inv_hom_id_assoc]
  rfl

omit [T1Space E] in
/-- The excisive Mayer–Vietoris connecting morphism on `(φ.source, {x}ᶜ)` vanishes after
postcomposing with `φ.source ∩ {x}ᶜ ↪ φ.source`. -/
@[reassoc (attr := simp)]
lemma excisiveCoverMayerVietorisδ_chart_comp_left (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_singleton_interior_cover φ hx) n m h ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_left (s := (φ.source : Set (TopCat.of M)))
            (t := ({x}ᶜ : Set (TopCat.of M))))))) R m = 0 := by
  have hzero := congrArg (· ≫ Limits.biprod.fst)
    (excisiveCoverMayerVietorisδ_toBiprod R (X := TopCat.of M)
      (chart_source_compl_singleton_interior_cover φ hx) n m h)
  simpa [Category.assoc, SSet.mayerVietorisToBiprod_fst] using hzero

omit [T1Space E] in
/-- The excisive Mayer–Vietoris connecting morphism on `(φ.source, {x}ᶜ)` vanishes after
postcomposing with `φ.source ∩ {x}ᶜ ↪ {x}ᶜ`. -/
@[reassoc (attr := simp)]
lemma excisiveCoverMayerVietorisδ_chart_comp_right (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_singleton_interior_cover φ hx) n m h ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_right (s := (φ.source : Set (TopCat.of M)))
            (t := ({x}ᶜ : Set (TopCat.of M))))))) R m = 0 := by
  have hzero := congrArg (· ≫ Limits.biprod.snd)
    (excisiveCoverMayerVietorisδ_toBiprod R (X := TopCat.of M)
      (chart_source_compl_singleton_interior_cover φ hx) n m h)
  rw [Category.assoc, SSet.mayerVietorisToBiprod_snd, Preadditive.comp_neg, zero_comp,
    neg_eq_zero] at hzero
  exact hzero

/-- **Local homology / excisive Mayer–Vietoris boundary bridge theorem.** On `(φ.source, {x}ᶜ)`,
the excisive Mayer–Vietoris connecting morphism `δ : Hₙ(M) ⟶ Hₘ(φ.source ∩ {x}ᶜ)` recovers
`SSet.mayerVietorisδ` via `excisiveCoverHomologyIso`, vanishes after `SSet.mayerVietorisToBiprod`,
and composes with `puncturedChartToComplHom` to equal `π ≫ isoOfChart ≫ δ` on `(E, {φ x}ᶜ)`. -/
theorem localHomologyCompl_excisiveMV_boundary (n m : ℕ) (h : m + 1 = n := by lia) :
    ((excisiveCoverHomologyIso R (X := TopCat.of M)
        ![(φ.source : Set (TopCat.of M)), ({x}ᶜ : Set (TopCat.of M))]
        (chart_source_compl_singleton_iUnion_interior φ hx) n).hom ≫
      excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_singleton_interior_cover φ hx) n m h =
        SSet.mayerVietorisδ R (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
          (X := TopCat.of M) (φ.source : Set (TopCat.of M)) ({x}ᶜ : Set (TopCat.of M))) n m h) ∧
    (excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_singleton_interior_cover φ hx) n m h ≫
      SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_left (s := (φ.source : Set (TopCat.of M)))
            (t := ({x}ᶜ : Set (TopCat.of M)))))))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_right (s := (φ.source : Set (TopCat.of M)))
            (t := ({x}ᶜ : Set (TopCat.of M))))))) m = 0) ∧
    (excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_singleton_interior_cover φ hx) n m h ≫
      SSet.homologyMap (TopCat.toSSet.map (puncturedChartToComplHom φ hx)) R m =
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ R n ≫
          (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx n).hom ≫
          (TopPair.ofSubset ({φ x}ᶜ : Set (TopCat.of E))).singularHomologyδ R n m h) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [excisiveCoverHomologyIso_hom]
    exact homologyMap_ι_comp_excisiveCoverMayerVietorisδ R (X := TopCat.of M)
      (chart_source_compl_singleton_interior_cover φ hx) n m h
  · exact excisiveCoverMayerVietorisδ_toBiprod R (X := TopCat.of M)
      (chart_source_compl_singleton_interior_cover φ hx) n m h
  · exact excisiveCoverMayerVietorisδ_comp_puncturedChart R φ hx n m h

end ChartBoundary

end BoundaryBridge

/-! ### Section 5: Chart-complement exactness and Euclidean direct-sum splitting -/

section ExcisiveMVExactness

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [TopologicalSpace E]
  (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)

/-- Exactness of the excisive Mayer–Vietoris sequence on `(φ.source, {x}ᶜ)` at
`Hₘ(φ.source ∩ {x}ᶜ)`. -/
theorem chartCompl_excisiveMV_exact₁ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (excisiveCoverMayerVietorisδ_toBiprod R (X := TopCat.of M)
      (chart_source_compl_singleton_interior_cover φ hx) n m h)).Exact :=
  excisiveCoverMayerVietoris_exact₁ R (X := TopCat.of M)
    (chart_source_compl_singleton_interior_cover φ hx) n m h

include hx in
/-- Exactness of the excisive Mayer–Vietoris sequence on `(φ.source, {x}ᶜ)` at
`Hₙ(φ.source) ⊞ Hₙ({x}ᶜ)`. -/
theorem chartCompl_excisiveMV_exact₂ (n : ℕ) :
    (ShortComplex.mk _ _ (SSet.mayerVietorisToBiprod_fromBiprod R
      ((TopCat.commSq_ofHom_inter (α := TopCat.of M) (φ.source : Set (TopCat.of M))
        ({x}ᶜ : Set (TopCat.of M))).map TopCat.toSSet) n)).Exact :=
  excisiveCoverMayerVietoris_exact₂ R (X := TopCat.of M)
    (chart_source_compl_singleton_interior_cover φ hx) n

/-- Exactness of the excisive Mayer–Vietoris sequence on `(φ.source, {x}ᶜ)` at `Hₙ(M)`. -/
theorem chartCompl_excisiveMV_exact₃ (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (excisiveCoverMayerVietorisFromBiprod_δ R (X := TopCat.of M)
      (chart_source_compl_singleton_interior_cover φ hx) n m h)).Exact :=
  excisiveCoverMayerVietoris_exact₃ R (X := TopCat.of M)
    (chart_source_compl_singleton_interior_cover φ hx) n m h

include hx in
/-- Degree-zero surjectivity `H₀(φ.source) ⊞ H₀({x}ᶜ) ⟶ H₀(M)` for `(φ.source, {x}ᶜ)`. -/
theorem chartCompl_excisiveMV_epi_zero :
    Epi (SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (φ.source : Set (TopCat.of M)))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal ({x}ᶜ : Set (TopCat.of M)))))
      0) :=
  epi_excisiveCoverMayerVietorisFromBiprod_zero R (X := TopCat.of M)
    (chart_source_compl_singleton_interior_cover φ hx)

/-- Direct-sum isomorphism `H_k(φ.source ∩ {x}ᶜ) ≅ H_k(φ.source) ⊞ H_k({x}ᶜ)` when `H_{k+1}(M)`
and `H_k(M)` vanish. -/
def chartComplExcisiveMVBiprodIso (k : ℕ)
    (h₁ : IsZero ((TopCat.toSSet.obj (TopCat.of M)).homology R (k + 1)))
    (h₀ : IsZero ((TopCat.toSSet.obj (TopCat.of M)).homology R k)) :
    (TopCat.toSSet.obj (TopCat.of ↥((φ.source : Set (TopCat.of M)) ∩ {x}ᶜ))).homology R k ≅
      (TopCat.toSSet.obj (TopCat.of ↥(φ.source : Set (TopCat.of M)))).homology R k ⊞
        (TopCat.toSSet.obj (TopCat.of ↥({x}ᶜ : Set (TopCat.of M)))).homology R k :=
  excisiveCoverMayerVietorisIso R (X := TopCat.of M)
    (chart_source_compl_singleton_interior_cover φ hx) k h₁ h₀

/-- **Euclidean Mayer–Vietoris splitting:** in a real normed space `F`, for any open neighborhood
`U` of `y : F` and every `k : ℕ`, `H_{k+1}(U ∩ {y}ᶜ) ≅ H_{k+1}(U) ⊞ H_{k+1}({y}ᶜ)`. -/
def euclideanComplExcisiveMVBiprodIso {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set F} (hU : IsOpen U) {y : F} (hy : y ∈ U) (k : ℕ) :
    (TopCat.toSSet.obj (TopCat.of ↥(U ∩ ({y}ᶜ : Set F)))).homology R (k + 1) ≅
      (TopCat.toSSet.obj (TopCat.of ↥U)).homology R (k + 1) ⊞
        (TopCat.toSSet.obj (TopCat.of ↥({y}ᶜ : Set F))).homology R (k + 1) :=
  excisiveCoverMayerVietorisIso R (X := TopCat.of F)
    (interior_union_compl_singleton_eq_univ hU hy) (k + 1)
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of F)
      (Nat.succ_ne_zero _))
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of F)
      (Nat.succ_ne_zero _))

/-- If an open neighborhood `U` of `y` in a real normed space `F` is contractible, then for every
`k : ℕ`, `H_{k+1}(U ∩ {y}ᶜ) ≅ H_{k+1}(F ∖ {y})`. -/
def euclideanContractibleExcisiveMVComplIso {F : Type w} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set F} (hU : IsOpen U) [ContractibleSpace U]
    {y : F} (hy : y ∈ U) (k : ℕ) :
    (TopCat.toSSet.obj (TopCat.of ↥(U ∩ ({y}ᶜ : Set F)))).homology R (k + 1) ≅
      (TopCat.toSSet.obj (TopCat.of ↥({y}ᶜ : Set F))).homology R (k + 1) :=
  let hU0 : IsZero ((TopCat.toSSet.obj (TopCat.of ↥U)).homology R (k + 1)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of ↥U)
      (Nat.succ_ne_zero k)
  euclideanComplExcisiveMVBiprodIso R hU hy k ≪≫
    { hom := Limits.biprod.snd
      inv := Limits.biprod.inr
      hom_inv_id := by
        apply Limits.biprod.hom_ext'
        · rw [Limits.biprod.inl_snd_assoc, zero_comp, Category.comp_id]
          exact (hU0.eq_of_src _ _).symm
        · rw [Limits.biprod.inr_snd_assoc, Category.comp_id]
      inv_hom_id := Limits.biprod.inr_snd }

end ExcisiveMVExactness

/-! ### Section 6: Homeomorphism naturality of local homology isomorphisms -/

section HomeomorphNaturality

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- Homeomorphism invariance isomorphism on local singular homology induced by `e : M ≃ₜ N`. -/
def localHomologyHomeomorphIso
    {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (x : M) (k : ℕ) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R k ≅
      (TopPair.ofSubset ({e x}ᶜ : Set (TopCat.of N))).singularHomology R k :=
  TopPair.singularHomologyMapIso R
    (TopPair.ofSubsetIso (X := TopCat.of M) (Y := TopCat.of N) e
      (B := {x}ᶜ) (B' := {e x}ᶜ) (fun z ↦ (e.injective.eq_iff (a := z) (b := x)).not.symm)) k

@[simp]
lemma localHomologyHomeomorphIso_hom
    {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (x : M) (k : ℕ) :
    (localHomologyHomeomorphIso R e x k).hom =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N)
          (TopCat.ofHom (e : C(M, N))) (B := {x}ᶜ) (B' := {e x}ᶜ)
          (fun _ hy h ↦ hy (e.injective h))) R k :=
  congrArg (fun f ↦ TopPair.singularHomologyMap f R k)
    (TopPair.ofSubsetIso_hom (X := TopCat.of M) (Y := TopCat.of N) e
      (B := {x}ᶜ) (B' := {e x}ᶜ) (fun z ↦ (e.injective.eq_iff (a := z) (b := x)).not.symm))

private lemma homeomorph_chart_pair_comp
    {M N E : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace E]
    (e : M ≃ₜ N) (φ : OpenPartialHomeomorph N E) {x : M}
    (hx : e x ∈ φ.source) (hx' : x ∈ (e.toOpenPartialHomeomorph.trans φ).source) :
    let ψ := e.toOpenPartialHomeomorph.trans φ
    let hmaps_src : Set.MapsTo (TopCat.ofHom (e : C(M, N))) ψ.source φ.source :=
      fun _ hz ↦ hz.2
    let hmaps_compl : Set.MapsTo (TopCat.ofHom (e : C(M, N))) ({x}ᶜ : Set (TopCat.of M))
        ({e x}ᶜ : Set (TopCat.of N)) :=
      fun _ hy h ↦ hy (e.injective h)
    (TopPair.ofSubsetIso (X := TopCat.of ψ.source) (Y := TopCat.of ψ.target)
        ψ.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {ψ x}ᶜ)
        fun z ↦ (ψ.injOn.eq_iff z.2 hx').not.symm).hom ≫
      TopPair.excisionMap (X := TopCat.of E) ψ.target {ψ x}ᶜ =
    TopPair.interPairMap (TopCat.ofHom (e : C(M, N))) hmaps_src hmaps_compl ≫
      (TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
        φ.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {e x}ᶜ)
        (B' := Subtype.val ⁻¹' {φ (e x)}ᶜ)
        fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom ≫
      TopPair.excisionMap (X := TopCat.of E) φ.target {φ (e x)}ᶜ := by
  intro ψ hmaps_src hmaps_compl
  apply TopPair.hom_ext_of_fst
  ext z
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    TopPair.excisionMap_fst_apply, TopPair.excisionMap_fst_apply,
    TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
    OpenPartialHomeomorph.toHomeomorphSourceTarget_apply_coe,
    OpenPartialHomeomorph.toHomeomorphSourceTarget_apply_coe,
    TopPair.interPairMap_fst_apply]
  rfl

/-- **Domain homeomorphism naturality of local homology.** Precomposing a chart
`φ : OpenPartialHomeomorph N E` with a homeomorphism `e : M ≃ₜ N` composes
`TauCeti.singularHomologyComplSingletonIsoOfChart` on the left with the pair map of `e`. -/
theorem localHomology_homeomorph_naturality
    {M N E : Type w} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
    [TopologicalSpace E] [T1Space E]
    (e : M ≃ₜ N) (φ : OpenPartialHomeomorph N E) {x : M}
    (hx : e x ∈ φ.source) (hx' : x ∈ (e.toOpenPartialHomeomorph.trans φ).source) (k : ℕ) :
    (TauCeti.singularHomologyComplSingletonIsoOfChart R
        (e.toOpenPartialHomeomorph.trans φ) hx' k).hom =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N)
          (TopCat.ofHom (e : C(M, N))) (B := {x}ᶜ) (B' := {e x}ᶜ)
          (fun _ hy h ↦ hy (e.injective h))) R k ≫
      (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx k).hom := by
  let ψ := e.toOpenPartialHomeomorph.trans φ
  have := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (X := TopCat.of M) ψ.open_source isClosed_singleton (Set.singleton_subset_iff.2 hx') k
  apply (cancel_epi (TopPair.singularHomologyMap
    (TopPair.excisionMap (X := TopCat.of M) ψ.source {x}ᶜ) R k)).1
  have hmaps_src : Set.MapsTo (TopCat.ofHom (e : C(M, N))) ψ.source φ.source :=
    fun _ hz ↦ hz.2
  have hmaps_compl : Set.MapsTo (TopCat.ofHom (e : C(M, N))) ({x}ᶜ : Set (TopCat.of M))
      ({e x}ᶜ : Set (TopCat.of N)) :=
    fun _ hy h ↦ hy (e.injective h)
  have hL :=
    TauCeti.singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
      R ψ hx' k
  have hR :=
    TauCeti.singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
      R φ hx k
  have hpair_raw := congrArg (fun f ↦ TopPair.singularHomologyMap f R k)
    (homeomorph_chart_pair_comp e φ hx hx')
  have hpair :
      TopPair.singularHomologyMap (TopPair.ofSubsetIso (X := TopCat.of ψ.source)
          (Y := TopCat.of ψ.target) ψ.toHomeomorphSourceTarget
          (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {ψ x}ᶜ)
          fun z ↦ (ψ.injOn.eq_iff z.2 hx').not.symm).hom R k ≫
        TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of E) ψ.target {ψ x}ᶜ) R k =
      TopPair.singularHomologyMap
          (TopPair.interPairMap (TopCat.ofHom (e : C(M, N))) hmaps_src hmaps_compl) R k ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetIso (X := TopCat.of φ.source)
          (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
          (B := Subtype.val ⁻¹' {e x}ᶜ) (B' := Subtype.val ⁻¹' {φ (e x)}ᶜ)
          fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom R k ≫
        TopPair.singularHomologyMap
          (TopPair.excisionMap (X := TopCat.of E) φ.target {φ (e x)}ᶜ) R k := by
    have h1 : TopPair.singularHomologyMap
        ((TopPair.ofSubsetIso (X := TopCat.of ψ.source) (Y := TopCat.of ψ.target)
          ψ.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {ψ x}ᶜ)
          fun z ↦ (ψ.injOn.eq_iff z.2 hx').not.symm).hom ≫
          TopPair.excisionMap (X := TopCat.of E) ψ.target {ψ x}ᶜ) R k =
        TopPair.singularHomologyMap (TopPair.ofSubsetIso (X := TopCat.of ψ.source)
            (Y := TopCat.of ψ.target) ψ.toHomeomorphSourceTarget
            (B := Subtype.val ⁻¹' {x}ᶜ) (B' := Subtype.val ⁻¹' {ψ x}ᶜ)
            fun z ↦ (ψ.injOn.eq_iff z.2 hx').not.symm).hom R k ≫
          TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TopCat.of E) ψ.target {ψ x}ᶜ) R k :=
      TopPair.singularHomologyMap_comp (R := R) _ _ k
    have h2 : TopPair.singularHomologyMap
        (TopPair.interPairMap (TopCat.ofHom (e : C(M, N))) hmaps_src hmaps_compl ≫
          (TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
            φ.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {e x}ᶜ)
            (B' := Subtype.val ⁻¹' {φ (e x)}ᶜ)
            fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom ≫
          TopPair.excisionMap (X := TopCat.of E) φ.target {φ (e x)}ᶜ) R k =
        TopPair.singularHomologyMap
            (TopPair.interPairMap (TopCat.ofHom (e : C(M, N))) hmaps_src hmaps_compl) R k ≫
          TopPair.singularHomologyMap
            ((TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
              φ.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {e x}ᶜ)
              (B' := Subtype.val ⁻¹' {φ (e x)}ᶜ)
              fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom ≫
              TopPair.excisionMap (X := TopCat.of E) φ.target {φ (e x)}ᶜ) R k :=
      TopPair.singularHomologyMap_comp (R := R) _ _ k
    have h3 : TopPair.singularHomologyMap
        ((TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
          φ.toHomeomorphSourceTarget (B := Subtype.val ⁻¹' {e x}ᶜ)
          (B' := Subtype.val ⁻¹' {φ (e x)}ᶜ)
          fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom ≫
          TopPair.excisionMap (X := TopCat.of E) φ.target {φ (e x)}ᶜ) R k =
        TopPair.singularHomologyMap (TopPair.ofSubsetIso (X := TopCat.of φ.source)
            (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
            (B := Subtype.val ⁻¹' {e x}ᶜ) (B' := Subtype.val ⁻¹' {φ (e x)}ᶜ)
            fun z ↦ (φ.injOn.eq_iff z.2 hx).not.symm).hom R k ≫
          TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TopCat.of E) φ.target {φ (e x)}ᶜ) R k :=
      TopPair.singularHomologyMap_comp (R := R) _ _ k
    exact h1.symm.trans (hpair_raw.trans (h2.trans (congrArg (_ ≫ ·) h3)))
  have hmid := congrArg (fun f ↦ TopPair.singularHomologyMap f R k)
    (TopPair.interPairMap_comp_excisionMap (g := TopCat.ofHom (e : C(M, N)))
      hmaps_src hmaps_compl)
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hmid
  have hstep :
      TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of M) ψ.source {x}ᶜ) R k ≫
        (TauCeti.singularHomologyComplSingletonIsoOfChart R ψ hx' k).hom =
      TopPair.singularHomologyMap
          (TopPair.interPairMap (TopCat.ofHom (e : C(M, N))) hmaps_src hmaps_compl) R k ≫
        TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of N) φ.source {e x}ᶜ) R k ≫
        (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx k).hom :=
    hL.trans (hpair.trans (congrArg (_ ≫ ·) hR.symm))
  have hstep2 :
      TopPair.singularHomologyMap
          (TopPair.interPairMap (TopCat.ofHom (e : C(M, N))) hmaps_src hmaps_compl) R k ≫
        TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of N) φ.source {e x}ᶜ) R k ≫
        (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx k).hom =
      TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of M) ψ.source {x}ᶜ) R k ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N)
            (TopCat.ofHom (e : C(M, N))) (B := {x}ᶜ) (B' := {e x}ᶜ) hmaps_compl) R k ≫
        (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx k).hom := by
    rw [← Category.assoc, hmid, Category.assoc]
  exact hstep.trans hstep2

/-- **Two-sided homeomorphism naturality of local homology.** Simultaneously precomposing `φ` with
`e : M ≃ₜ N` and postcomposing with `g : E ≃ₜ F` conjugates
`TauCeti.singularHomologyComplSingletonIsoOfChart` by the pair maps of `e` and `g`. -/
theorem localHomology_twoSided_homeomorph_naturality
    {M N E F : Type w} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
    [TopologicalSpace E] [T1Space E] [TopologicalSpace F] [T1Space F]
    (e : M ≃ₜ N) (φ : OpenPartialHomeomorph N E) (g : E ≃ₜ F) {x : M}
    (hx : e x ∈ φ.source)
    (hx' : x ∈ ((e.toOpenPartialHomeomorph.trans φ).transHomeomorph g).source) (k : ℕ) :
    (TauCeti.singularHomologyComplSingletonIsoOfChart R
        ((e.toOpenPartialHomeomorph.trans φ).transHomeomorph g) hx' k).hom =
      (localHomologyHomeomorphIso R e x k).hom ≫
      (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx k).hom ≫
      (localHomologyHomeomorphIso R g (φ (e x)) k).hom := by
  have hx_mid : x ∈ (e.toOpenPartialHomeomorph.trans φ).source := hx'
  have h1 := TauCeti.singularHomologyComplSingletonIsoOfChart_transHomeomorph_hom R
    (e.toOpenPartialHomeomorph.trans φ) hx_mid g hx' k
  have h2 := localHomology_homeomorph_naturality R e φ hx hx_mid k
  refine h1.trans ?_
  rw [h2, localHomologyHomeomorphIso_hom, localHomologyHomeomorphIso_hom]
  exact Category.assoc _ _ _

/-- Naturality of `TauCeti.singularHomologyComplSingletonIso` under domain homeomorphisms. -/
theorem localHomologyComplSingletonIso_homeomorph_naturality
    {M N E : Type w} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : M ≃ₜ N) (φ : OpenPartialHomeomorph N E) {x : M}
    (hx : e x ∈ φ.source) (hx' : x ∈ (e.toOpenPartialHomeomorph.trans φ).source) (k : ℕ) :
    (TauCeti.singularHomologyComplSingletonIso R
        (e.toOpenPartialHomeomorph.trans φ) hx' k).hom =
      (localHomologyHomeomorphIso R e x (k + 1)).hom ≫
      (TauCeti.singularHomologyComplSingletonIso R φ hx k).hom := by
  rw [TauCeti.singularHomologyComplSingletonIso_hom, TauCeti.singularHomologyComplSingletonIso_hom,
    localHomologyHomeomorphIso_hom,
    localHomology_homeomorph_naturality R e φ hx hx' (k + 1)]
  exact Category.assoc _ _ _

/-- Naturality of `TauCeti.singularHomologyComplSingletonIsoOfFinrankEq` under domain
homeomorphisms. -/
theorem localHomologyComplSingletonIsoOfFinrankEq_homeomorph_naturality
    {M N E : Type w} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : M ≃ₜ N) (φ : OpenPartialHomeomorph N E) {x : M}
    (hx : e x ∈ φ.source) (hx' : x ∈ (e.toOpenPartialHomeomorph.trans φ).source)
    {n : ℕ} (h : finrank ℝ E = n + 1) :
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq R
        (e.toOpenPartialHomeomorph.trans φ) hx' h).hom =
      (localHomologyHomeomorphIso R e x (n + 1)).hom ≫
      (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq R φ hx h).hom := by
  rw [TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_hom,
    TauCeti.singularHomologyComplSingletonIsoOfFinrankEq_hom,
    localHomologyComplSingletonIso_homeomorph_naturality R e φ hx hx' n, Category.assoc]

/-- Naturality of `TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero` under domain
homeomorphisms. -/
theorem localHomologyComplSingletonIsoOfFinrankEqZero_homeomorph_naturality
    {M N E : Type w} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : M ≃ₜ N) (φ : OpenPartialHomeomorph N E) {x : M}
    (hx : e x ∈ φ.source) (hx' : x ∈ (e.toOpenPartialHomeomorph.trans φ).source)
    (h : finrank ℝ E = 0) :
    (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero R
        (e.toOpenPartialHomeomorph.trans φ) hx' h).hom =
      (localHomologyHomeomorphIso R e x 0).hom ≫
      (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).hom := by
  have : IsEmpty (TopPair.ofSubset ({φ (e x)}ᶜ : Set (TopCat.of E))).snd :=
    have : Subsingleton E := Module.finrank_zero_iff.1 h
    ⟨fun z ↦ z.2 (Subsingleton.elim _ _)⟩
  have hL := TauCeti.singularHomologyπ_comp_singularHomologyComplSingletonIsoOfFinrankEqZero_hom
    R (e.toOpenPartialHomeomorph.trans φ) hx' h
  have hR := TauCeti.singularHomologyπ_comp_singularHomologyComplSingletonIsoOfFinrankEqZero_hom
    R φ hx h
  have h_eq :
      (TauCeti.singularHomologyComplSingletonIsoOfChart R
          (e.toOpenPartialHomeomorph.trans φ) hx' 0).inv ≫
        (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero R
          (e.toOpenPartialHomeomorph.trans φ) hx' h).hom =
      (TauCeti.singularHomologyComplSingletonIsoOfChart R φ hx 0).inv ≫
        (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero R φ hx h).hom := by
    apply (cancel_epi
      ((TopPair.ofSubset ({φ (e x)}ᶜ : Set (TopCat.of E))).singularHomologyπ R 0)).1
    exact hL.trans hR.symm
  have h_hom := congrArg
    ((TauCeti.singularHomologyComplSingletonIsoOfChart R
      (e.toOpenPartialHomeomorph.trans φ) hx' 0).hom ≫ ·) h_eq
  dsimp only at h_hom
  rw [Iso.hom_inv_id_assoc] at h_hom
  rw [h_hom, localHomology_homeomorph_naturality R e φ hx hx' 0, localHomologyHomeomorphIso_hom]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))

end HomeomorphNaturality

/-! ### Section 7: Star-convex complement excisive Mayer–Vietoris compatibility -/

section StarConvexCompatibility

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {M : Type w} [TopologicalSpace M] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (φ : OpenPartialHomeomorph M E) {x : M} {K : Set E}

omit [NormedSpace ℝ E] in
/-- Exactness of the excisive Mayer–Vietoris sequence on `(φ.source, (φ.symm '' K)ᶜ)` at the
intersection term. -/
theorem chartComplSymmImage_excisiveMV_exact₁
    (hLc : IsClosed (φ.symm '' K)) (hKφ : K ⊆ φ.target) (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (excisiveCoverMayerVietorisδ_toBiprod R (X := TopCat.of M)
      (chart_source_compl_symm_image_interior_cover φ hLc hKφ) n m h)).Exact :=
  excisiveCoverMayerVietoris_exact₁ R (X := TopCat.of M)
    (chart_source_compl_symm_image_interior_cover φ hLc hKφ) n m h

omit [NormedSpace ℝ E] in
/-- Exactness of the excisive Mayer–Vietoris sequence on `(φ.source, (φ.symm '' K)ᶜ)` at the
biproduct term. -/
theorem chartComplSymmImage_excisiveMV_exact₂
    (hLc : IsClosed (φ.symm '' K)) (hKφ : K ⊆ φ.target) (n : ℕ) :
    (ShortComplex.mk _ _ (SSet.mayerVietorisToBiprod_fromBiprod R
      ((TopCat.commSq_ofHom_inter (α := TopCat.of M) (φ.source : Set (TopCat.of M))
        ((φ.symm '' K)ᶜ : Set (TopCat.of M))).map TopCat.toSSet) n)).Exact :=
  excisiveCoverMayerVietoris_exact₂ R (X := TopCat.of M)
    (chart_source_compl_symm_image_interior_cover φ hLc hKφ) n

omit [NormedSpace ℝ E] in
/-- Compatibility of the excisive Mayer–Vietoris connecting morphisms for
`(φ.source, (φ.symm '' K)ᶜ)` and `(φ.source, {x}ᶜ)` under the inclusion of punctured chart
neighborhoods. -/
@[reassoc]
theorem chartComplSymmImage_excisiveMV_δ_compat [T1Space M]
    (hx : x ∈ φ.source) (hxK : φ x ∈ K)
    (hLc : IsClosed (φ.symm '' K)) (hKφ : K ⊆ φ.target) (n m : ℕ) (h : m + 1 = n := by lia) :
    excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_symm_image_interior_cover φ hLc hKφ) n m h ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
        (Set.inter_subset_inter (subset_refl (φ.source : Set (TopCat.of M)))
          (φ.mapsTo_id_compl_symm_image hx hxK))))) R m =
      excisiveCoverMayerVietorisδ R (X := TopCat.of M)
        (chart_source_compl_singleton_interior_cover φ hx) n m h :=
  excisiveCoverMayerVietorisδ_inclusion_naturality R (X := TopCat.of M)
    (subset_refl (φ.source : Set (TopCat.of M))) (φ.mapsTo_id_compl_symm_image hx hxK)
    (chart_source_compl_symm_image_interior_cover φ hLc hKφ)
    (chart_source_compl_singleton_interior_cover φ hx) n m h

/-- Star-convex local homology comparison isomorphism packaged from
`TauCeti.isIso_singularHomologyMap_compl_of_chart`. -/
def chartComplSymmImageLocalHomologyIso
    (hx : x ∈ φ.source) (hK : StarConvex ℝ (φ x) K) (hxK : φ x ∈ K)
    (hKb : Bornology.IsBounded K) (hKc : IsClosed K)
    (hLc : IsClosed (φ.symm '' K)) (hKφ : K ⊆ φ.target) (k : ℕ) :
    (TopPair.ofSubset ((φ.symm '' K)ᶜ : Set (TopCat.of M))).singularHomology R k ≅
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomology R k :=
  @asIso _ _ _ _
    (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (φ.mapsTo_id_compl_symm_image hx hxK)) R k)
    (TauCeti.isIso_singularHomologyMap_compl_of_chart R φ hx hK hxK hKb hKc hLc hKφ k)

end StarConvexCompatibility

/-! ### Section 8: Unconditional non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete witness on `ℝ` with integer coefficients instantiating the excisive interior cover,
agreement with `TopCat.mayerVietorisδ`, the local-homology boundary bridge, and the Euclidean
direct-sum splitting. -/
theorem real_localHomology_excisiveMV_witness :
    Nonempty
      ((TopCat.toSSet.obj (TopCat.of ↥((Set.univ : Set ℝ) ∩ {0}ᶜ))).homology
          (ModuleCat.of ℤ ℤ) 1 ≅
        (TopCat.toSSet.obj (TopCat.of ↥(Set.univ : Set ℝ))).homology (ModuleCat.of ℤ ℤ) 1 ⊞
        (TopCat.toSSet.obj (TopCat.of ↥({0}ᶜ : Set ℝ))).homology (ModuleCat.of ℤ ℤ) 1) ∧
    (excisiveCoverMayerVietorisδ (ModuleCat.of ℤ ℤ) (X := TopCat.of ℝ)
        (chart_source_compl_singleton_interior_cover (OpenPartialHomeomorph.refl ℝ)
          (Set.mem_univ 0)) 1 0 ≫
      SSet.homologyMap (TopCat.toSSet.map
        (puncturedChartToComplHom (OpenPartialHomeomorph.refl ℝ) (Set.mem_univ 0)))
        (ModuleCat.of ℤ ℤ) 0 =
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℝ))).singularHomologyπ (ModuleCat.of ℤ ℤ) 1 ≫
        (TauCeti.singularHomologyComplSingletonIsoOfChart (ModuleCat.of ℤ ℤ)
          (OpenPartialHomeomorph.refl ℝ) (Set.mem_univ 0) 1).hom ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℝ))).singularHomologyδ
          (ModuleCat.of ℤ ℤ) 1 0) ∧
    (excisiveCoverMayerVietorisδ (ModuleCat.of ℤ ℤ) (X := TopCat.of ℝ)
        (chart_source_compl_singleton_interior_cover (OpenPartialHomeomorph.refl ℝ)
          (Set.mem_univ 0)) 1 0 =
      TopCat.mayerVietorisδ (ModuleCat.of ℤ ℤ) (X := TopCat.of ℝ) isOpen_univ
        isClosed_singleton.isOpen_compl (Set.univ_union _) 1 0) :=
  ⟨⟨euclideanComplExcisiveMVBiprodIso (ModuleCat.of ℤ ℤ) isOpen_univ (Set.mem_univ (0 : ℝ)) 0⟩,
    (localHomologyCompl_excisiveMV_boundary (ModuleCat.of ℤ ℤ)
      (OpenPartialHomeomorph.refl ℝ) (Set.mem_univ (0 : ℝ)) 1 0).2.2,
    excisiveCoverMayerVietorisδ_eq_mayerVietorisδ (ModuleCat.of ℤ ℤ) (X := TopCat.of ℝ)
      isOpen_univ isClosed_singleton.isOpen_compl (Set.univ_union _)
      (chart_source_compl_singleton_interior_cover (OpenPartialHomeomorph.refl ℝ) (Set.mem_univ 0))
      1 0⟩

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` with integer coefficients instantiating
top-degree local homology (`finrank = 2`) and the Euclidean excisive Mayer–Vietoris splitting. -/
theorem euclideanFin2_localHomology_excisiveMV_witness :
    Nonempty
      ((TopPair.ofSubset ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ :
        Set (TopCat.of (EuclideanSpace ℝ (Fin 2))))).singularHomology (ModuleCat.of ℤ ℤ) 2 ≅
        ModuleCat.of ℤ ℤ) ∧
    Nonempty
      ((TopCat.toSSet.obj (TopCat.of ↥((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∩
          {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ))).homology (ModuleCat.of ℤ ℤ) 2 ≅
        (TopCat.toSSet.obj (TopCat.of ↥(Set.univ :
          Set (EuclideanSpace ℝ (Fin 2))))).homology (ModuleCat.of ℤ ℤ) 2 ⊞
        (TopCat.toSSet.obj (TopCat.of ↥({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ :
          Set (EuclideanSpace ℝ (Fin 2))))).homology (ModuleCat.of ℤ ℤ) 2) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := by simp
  refine ⟨⟨TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℤ ℤ)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) (Set.mem_univ 0) hdim⟩,
    ⟨euclideanComplExcisiveMVBiprodIso (ModuleCat.of ℤ ℤ) isOpen_univ
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) 1⟩⟩

/-- Concrete zero-dimensional witness on `EuclideanSpace ℝ (Fin 0)` instantiating degree-zero
local homology and homeomorphism naturality. -/
theorem euclideanFin0_localHomology_witness :
    Nonempty
      ((TopPair.ofSubset ({(0 : EuclideanSpace ℝ (Fin 0))}ᶜ :
        Set (TopCat.of (EuclideanSpace ℝ (Fin 0))))).singularHomology (ModuleCat.of ℤ ℤ) 0 ≅
        ModuleCat.of ℤ ℤ) ∧
    ((TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero (ModuleCat.of ℤ ℤ)
        ((Homeomorph.refl (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph.trans
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 0))))
        ⟨Set.mem_univ 0, Set.mem_univ 0⟩ (by simp)).hom =
      (localHomologyHomeomorphIso (ModuleCat.of ℤ ℤ)
        (Homeomorph.refl (EuclideanSpace ℝ (Fin 0))) 0 0).hom ≫
      (TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero (ModuleCat.of ℤ ℤ)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 0)))
        (Set.mem_univ 0) (by simp)).hom) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := by simp
  refine ⟨⟨TauCeti.singularHomologyComplSingletonIsoOfFinrankEqZero (ModuleCat.of ℤ ℤ)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 0))) (Set.mem_univ 0) hdim⟩,
    localHomologyComplSingletonIsoOfFinrankEqZero_homeomorph_naturality (ModuleCat.of ℤ ℤ)
      (Homeomorph.refl (EuclideanSpace ℝ (Fin 0)))
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 0)))
      (Set.mem_univ 0) ⟨Set.mem_univ 0, Set.mem_univ 0⟩ hdim⟩

end NonVacuityWitnesses

end AlgebraicTopology.LocalOrientCechMVInterop
