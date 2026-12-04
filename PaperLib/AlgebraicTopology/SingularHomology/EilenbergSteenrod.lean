module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.HomologyPretheory

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Eilenberg–Steenrod Axioms, Pretheory Consequences, and Shifted Extraordinary Witnesses

This module establishes the categorical excision axiom for relative singular homology along
arbitrary excisive morphisms of topological pairs, completing the verification that
`TopPair.singularHomologyPretheory` is an ordinary Eilenberg–Steenrod homology theory when
coproducts in the coefficient category are exact. It also develops general homotopy-invariance and
pair-additivity consequences for arbitrary homology pretheories and constructs degree-shifted
extraordinary homology witnesses separating `IsExtraordinaryEilenbergSteenrod` from
`IsEilenbergSteenrod`.

Dimension shifting on Euclidean disks and the Eilenberg–Steenrod comparison and uniqueness
theorems across skeleta and relative CW complexes are proved in
`PaperLib.AlgebraicTopology.SingularHomology.CWUniqueness`.

## Main declarations

- `TopPair.IsExcisive.mem_range_map_of_fst_mem`, `TopPair.isExcisive_of_isClosed_compl`,
  `TopPair.isExcisive_excisionMap`, `TopPair.isExcisive_excisionMap_compl`,
  `TopPair.isExcisive_excisionMap_of_closure_subset`,
  `TopPair.isExcisive_excisionMap_of_isClosed_subset`: structural criteria for `TopPair.IsExcisive`
  and excisiveness of standard subset excision morphisms `TopPair.excisionMap`.
- `TopPair.isIso_singularHomologyMap_of_isExcisive`,
  `TopPair.instHasExcisionIsoSingularHomologyPretheory`,
  `TopPair.instIsExtraordinaryEilenbergSteenrodSingularHomologyPretheory`,
  `TopPair.instIsEilenbergSteenrodSingularHomologyPretheory`: relative singular homology maps along
  excisive pair embeddings are isomorphisms in every degree, making
  `TopPair.singularHomologyPretheory` an ordinary Eilenberg–Steenrod homology theory under `AB4`.
- `TopPair.Homotopy.ofIncl`, `TopPair.HomologyPretheory.map_H_eq_of_homotopy`,
  `TopPair.HomologyPretheory.map_H_ofHom_eq_of_homotopy`,
  `TopPair.HomologyPretheory.map_H_ofHom_eq_of_homotopic`,
  `TopPair.HomologyPretheory.HₚIsoOfHomotopy`, `TopPair.HomologyPretheory.isIso_Hₚ_map_of_homotopy`,
  `TopPair.HomologyPretheory.isoOfHomotopyEquiv`,
  `TopPair.HomologyPretheory.isIso_H_map_of_homotopyEquiv`,
  `TopPair.HomologyPretheory.isIso_H_terminal_of_contractibleSpace`,
  `TopPair.HomologyPretheory.isIso_H_pUnit_of_contractibleSpace`,
  `TopPair.HomologyPretheory.isoPUnitOfContractibleSpace`,
  `TopPair.HomologyPretheory.isZero_H_of_contractibleSpace`,
  `TopPair.isIso_j_of_isEmpty`, `TopPair.HomologyPretheory.isIso_hFstToHₚ_of_isEmpty`,
  `TopPair.HomologyPretheory.HₚIsoOfIsEmpty`: space and pair homotopy invariance, contractible-space
  comparison to a point, and empty-subspace comparison for arbitrary homology pretheories.
- `TopPair.HomologyPretheory.isIso_sigmaDesc_Hₚ`,
  `TopPair.HomologyPretheory.isColimitCofanHₚ`,
  `TopPair.HomologyPretheory.sigmaHₚIso`: additivity of relative homology on arbitrary disjoint
  unions `TopPair.sigma P` of topological pairs under `AB4`.
- `TopPair.nontrivial_singularHomologyPretheory_zero_pUnit`,
  `TopPair.shiftedSingularHomologyPretheory`,
  `TopPair.instIsExtraordinaryEilenbergSteenrodShiftedSingularHomologyPretheory`,
  `TopPair.nontrivial_shiftedSingularHomologyPretheory_one_pUnit`,
  `TopPair.not_hasDimensionAxiom_shiftedSingularHomologyPretheory`,
  `TopPair.not_isEilenbergSteenrod_shiftedSingularHomologyPretheory`: positive and negative
  `[Nontrivial]` witnesses for `IsEilenbergSteenrod` versus `IsExtraordinaryEilenbergSteenrod`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ZeroObject Topology

universe w v u

namespace TopPair

/-! ### Criteria for `TopPair.IsExcisive` and verification of singular excision -/

section IsExcisiveCriteria

/-- For any morphism of pairs `g : V ⟶ X` whose subspace is the full preimage of the target
subspace, the embedded image of `V.snd` in `X.fst` equals `g(V.fst) ∩ X.map(X.snd)`. -/
lemma range_fst_comp_map_eq_inter {V X : TopPair.{w}} (g : V ⟶ X)
    (hsnd : ∀ x : V.fst, Hom.fst g x ∈ Set.range X.map → x ∈ Set.range V.map) :
    Set.range (Hom.fst g ∘ V.map) = Set.range (Hom.fst g) ∩ Set.range X.map := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨⟨V.map c, rfl⟩, ⟨Hom.snd g c, Hom.w_apply g c⟩⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨c, rfl⟩ := hsnd x hx
    exact ⟨c, rfl⟩

/-- Along an excisive morphism of pairs `g : V ⟶ X`, the subspace of `V` is the full preimage of
the subspace of `X` under the ambient embedding `Hom.fst g`. -/
lemma IsExcisive.mem_range_map_of_fst_mem {V X : TopPair.{w}} (g : V ⟶ X) [IsExcisive g]
    {x : V.fst} (hx : Hom.fst g x ∈ Set.range X.map) :
    x ∈ Set.range V.map := by
  have hmem : Hom.fst g x ∈ Set.range (Hom.fst g ∘ V.map) := by
    rw [IsExcisive.range_fst_map (g := g)]
    exact ⟨⟨x, rfl⟩, hx⟩
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, (IsExcisive.isEmbedding_fst (g := g)).injective hc⟩

/-- A pair embedding `g : V ⟶ X` whose subspace is the full preimage of the target subspace and
whose ambient image has closed complement contained in `interior (Set.range X.map)` is excisive. -/
lemma isExcisive_of_isClosed_compl {V X : TopPair.{w}} (g : V ⟶ X)
    (hfst : IsEmbedding (Hom.fst g))
    (hsnd : ∀ x : V.fst, Hom.fst g x ∈ Set.range X.map → x ∈ Set.range V.map)
    (hclosed : IsClosed (Set.range (Hom.fst g))ᶜ)
    (hsub : (Set.range (Hom.fst g))ᶜ ⊆ interior (Set.range X.map)) :
    IsExcisive g where
  isEmbedding_fst := hfst
  range_fst_map := range_fst_comp_map_eq_inter g hsnd
  closure_range_fst_compl := hclosed.closure_eq.symm ▸ hsub

/-- If the interiors of `A` and `B` cover `X`, the subset inclusion morphism
`TopPair.excisionMap A B : (A, A ∩ B) ⟶ (X, B)` is excisive. -/
theorem isExcisive_excisionMap {X : TopCat.{w}} (A B : Set X)
    (h : interior A ∪ interior B = Set.univ) :
    IsExcisive (excisionMap A B) where
  isEmbedding_fst := isEmbedding_fst_excisionMap A B
  range_fst_map := range_fst_comp_map_eq_inter (excisionMap A B)
    (mem_range_map_of_fst_excisionMap_mem A B)
  closure_range_fst_compl := by
    have hA : Set.range (Hom.fst (excisionMap A B)) = A := range_fst_excisionMap A B
    have hB : Set.range (ofSubset B).map = B := range_ofSubset_map
    intro x hx
    have hx' : x ∈ closure Aᶜ := hA ▸ hx
    rw [closure_compl] at hx'
    have hBx : x ∈ interior B := (Set.eq_univ_iff_forall.mp h x).resolve_left hx'
    exact hB.symm ▸ hBx

/-- If `closure Z ⊆ interior B`, the complement excision morphism
`TopPair.excisionMap Zᶜ B : (X \ Z, B \ Z) ⟶ (X, B)` is excisive. -/
theorem isExcisive_excisionMap_compl {X : TopCat.{w}} (Z B : Set X)
    (h : closure Z ⊆ interior B) :
    IsExcisive (excisionMap Zᶜ B) := by
  refine isExcisive_excisionMap Zᶜ B ?_
  rw [interior_compl]
  exact Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ closure Z
    · exact Or.inr (h hx)
    · exact Or.inl hx

/-- If `U` is open and `closure K ⊆ U`, the neighborhood excision morphism
`TopPair.excisionMap U Kᶜ : (U, U \ K) ⟶ (X, X \ K)` is excisive. -/
theorem isExcisive_excisionMap_of_closure_subset {X : TopCat.{w}} {U K : Set X}
    (hU : IsOpen U) (hKU : closure K ⊆ U) :
    IsExcisive (excisionMap U Kᶜ) := by
  refine isExcisive_excisionMap U Kᶜ ?_
  rw [hU.interior_eq, interior_compl]
  exact Set.eq_univ_of_subset (Set.union_subset_union_left _ hKU) (Set.union_compl_self _)

/-- If `U` is open, `K` is closed, and `K ⊆ U`, the neighborhood excision morphism
`TopPair.excisionMap U Kᶜ : (U, U \ K) ⟶ (X, X \ K)` is excisive. -/
theorem isExcisive_excisionMap_of_isClosed_subset {X : TopCat.{w}} {U K : Set X}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    IsExcisive (excisionMap U Kᶜ) :=
  isExcisive_excisionMap_of_closure_subset hU (hK.closure_eq.symm ▸ hKU)

end IsExcisiveCriteria

section SingularEilenbergSteenrod

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- Every excisive morphism of topological pairs `g : V ⟶ X` induces an isomorphism on relative
singular homology in every degree `n : ℕ`. -/
theorem isIso_singularHomologyMap_of_isExcisive {V X : TopPair.{w}} (g : V ⟶ X) [IsExcisive g]
    (n : ℕ) : IsIso (TopPair.singularHomologyMap g R n) := by
  refine isIso_singularHomologyMap_of_open_cover R g
    (IsExcisive.isEmbedding_fst (g := g))
    (fun x hx ↦ IsExcisive.mem_range_map_of_fst_mem g hx)
    (fun b : Bool ↦ bif b then (closure (Set.range (Hom.fst g))ᶜ)ᶜ else interior (Set.range X.map))
    (fun b ↦ ?_) ?_ (fun b ↦ ?_) n
  · cases b
    · exact isOpen_interior
    · exact isClosed_closure.isOpen_compl
  · refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ?_
    by_cases hy : y ∈ closure (Set.range (Hom.fst g))ᶜ
    · exact ⟨false, IsExcisive.closure_range_fst_compl (g := g) hy⟩
    · exact ⟨true, hy⟩
  · cases b
    · exact Or.inl interior_subset
    · refine Or.inr fun y (hy : y ∈ (closure (Set.range (Hom.fst g))ᶜ)ᶜ) ↦ ?_
      by_contra hng
      exact hy (subset_closure hng)

/-- Relative singular homology with coefficients in `R` satisfies the categorical excision axiom
`HomologyPretheory.HasExcisionIso`. -/
instance instHasExcisionIsoSingularHomologyPretheory :
    (singularHomologyPretheory.{w} R).HasExcisionIso where
  isIso_of_isExcisive _ _ g _ n := by
    rw [singularHomologyPretheory_Hₚ, singularHomologyFunctor_map]
    have : IsIso (TopPair.singularHomologyMap g R n) :=
      isIso_singularHomologyMap_of_isExcisive R g n
    infer_instance

/-- When coproducts in `A` are exact (`AB4OfSize.{w} A`), relative singular homology with
coefficients in `R` is an extraordinary Eilenberg–Steenrod homology theory. -/
instance instIsExtraordinaryEilenbergSteenrodSingularHomologyPretheory [AB4OfSize.{w} A] :
    (singularHomologyPretheory.{w} R).IsExtraordinaryEilenbergSteenrod where

/-- When coproducts in `A` are exact (`AB4OfSize.{w} A`), relative singular homology with
coefficients in `R` is an ordinary Eilenberg–Steenrod homology theory. -/
instance instIsEilenbergSteenrodSingularHomologyPretheory [AB4OfSize.{w} A] :
    (singularHomologyPretheory.{w} R).IsEilenbergSteenrod where

end SingularEilenbergSteenrod

/-! ### Homotopy invariance, contractibility, and empty-subspace consequences -/

/-- A homotopy `F` between morphisms `f, g : X ⟶ Y` in `TopCat` induces a pair homotopy between
`incl.map f` and `incl.map g` on `(X, ∅) ⟶ (Y, ∅)`. -/
def Homotopy.ofIncl {X Y : TopCat.{w}} {f g : X ⟶ Y} (F : TopCat.Homotopy f g) :
    Homotopy (incl.map f) (incl.map g) where
  fst := F
  snd := TopCat.Homotopy.refl (𝟙 _)
  w := by
    ext ⟨a, _⟩
    exact a.elim

/-- For any topological pair `P` whose subspace `P.snd` is empty, the canonical morphism
`P.j : (P.fst, ∅) ⟶ P` is an isomorphism in `TopPair`. -/
lemma isIso_j_of_isEmpty (P : TopPair.{w}) [IsEmpty P.snd] : IsIso P.j := by
  have : IsIso (Hom.fst P.j) := inferInstanceAs (IsIso (𝟙 P.fst))
  exact isIso_of_isIso_fst_of_surjective_snd P.j fun b ↦ isEmptyElim b

namespace HomologyPretheory

section EmptyAndHomotopy

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  (HP : HomologyPretheory.{w} C c)

/-- When the subspace `P.snd` is empty, the canonical morphism `HP.hFstToHₚ i P` from absolute to
relative homology is an isomorphism. -/
lemma isIso_hFstToHₚ_of_isEmpty (i : ι) (P : TopPair.{w}) [IsEmpty P.snd] :
    IsIso (HP.hFstToHₚ i P) := by
  have : IsIso P.j := isIso_j_of_isEmpty P
  exact IsIso.comp_isIso

/-- Canonical isomorphism `(HP.H i).obj P.fst ≅ (HP.Hₚ i).obj P` for a pair `P` with empty
subspace. -/
def HₚIsoOfIsEmpty (i : ι) (P : TopPair.{w}) [IsEmpty P.snd] :
    (HP.H i).obj P.fst ≅ (HP.Hₚ i).obj P :=
  have := HP.isIso_hFstToHₚ_of_isEmpty i P
  asIso (HP.hFstToHₚ i P)

/-- The forward morphism of `HP.HₚIsoOfIsEmpty i P` is `HP.hFstToHₚ i P`. -/
@[simp]
lemma HₚIsoOfIsEmpty_hom (i : ι) (P : TopPair.{w}) [IsEmpty P.snd] :
    (HP.HₚIsoOfIsEmpty i P).hom = HP.hFstToHₚ i P := rfl

variable [HP.IsHomotopyInvariant]

/-- In a homotopy-invariant homology pretheory, homotopic morphisms in `TopCat` induce equal
morphisms on absolute homology `HP.H i`. -/
theorem map_H_eq_of_homotopy {X Y : TopCat.{w}} {f g : X ⟶ Y} (F : TopCat.Homotopy f g)
    (i : ι) : (HP.H i).map f = (HP.H i).map g := by
  rw [← cancel_mono ((HP.iso i).hom.app Y), (HP.iso i).hom.naturality, (HP.iso i).hom.naturality]
  exact congrArg ((HP.iso i).hom.app X ≫ ·) (HP.map_eq_of_homotopy (Homotopy.ofIncl F) i)

/-- Continuous maps `f, g : C(X, Y)` connected by a homotopy induce equal morphisms on `HP.H i`. -/
theorem map_H_ofHom_eq_of_homotopy {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (F : f.Homotopy g) (i : ι) :
    (HP.H i).map (TopCat.ofHom f) = (HP.H i).map (TopCat.ofHom g) :=
  HP.map_H_eq_of_homotopy (f := TopCat.ofHom f) (g := TopCat.ofHom g) F i

/-- Homotopic continuous maps `f, g : C(X, Y)` induce equal morphisms on `HP.H i`. -/
theorem map_H_ofHom_eq_of_homotopic {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (i : ι) :
    (HP.H i).map (TopCat.ofHom f) = (HP.H i).map (TopCat.ofHom g) :=
  HP.map_H_ofHom_eq_of_homotopy h.some i

/-- Pair morphisms `f : P ⟶ Q` and `g : Q ⟶ P` inverse up to pair homotopy induce an isomorphism
`(HP.Hₚ i).obj P ≅ (HP.Hₚ i).obj Q` on relative homology. -/
def HₚIsoOfHomotopy {P Q : TopPair.{w}} (f : P ⟶ Q) (g : Q ⟶ P)
    (hfg : Homotopy (f ≫ g) (𝟙 P)) (hgf : Homotopy (g ≫ f) (𝟙 Q)) (i : ι) :
    (HP.Hₚ i).obj P ≅ (HP.Hₚ i).obj Q where
  hom := (HP.Hₚ i).map f
  inv := (HP.Hₚ i).map g
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, HP.map_eq_of_homotopy hfg i,
      CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, HP.map_eq_of_homotopy hgf i,
      CategoryTheory.Functor.map_id]

/-- The forward morphism of `HP.HₚIsoOfHomotopy f g hfg hgf i` is `(HP.Hₚ i).map f`. -/
@[simp]
lemma HₚIsoOfHomotopy_hom {P Q : TopPair.{w}} (f : P ⟶ Q) (g : Q ⟶ P)
    (hfg : Homotopy (f ≫ g) (𝟙 P)) (hgf : Homotopy (g ≫ f) (𝟙 Q)) (i : ι) :
    (HP.HₚIsoOfHomotopy f g hfg hgf i).hom = (HP.Hₚ i).map f := rfl

/-- The inverse morphism of `HP.HₚIsoOfHomotopy f g hfg hgf i` is `(HP.Hₚ i).map g`. -/
@[simp]
lemma HₚIsoOfHomotopy_inv {P Q : TopPair.{w}} (f : P ⟶ Q) (g : Q ⟶ P)
    (hfg : Homotopy (f ≫ g) (𝟙 P)) (hgf : Homotopy (g ≫ f) (𝟙 Q)) (i : ι) :
    (HP.HₚIsoOfHomotopy f g hfg hgf i).inv = (HP.Hₚ i).map g := rfl

/-- If `f : P ⟶ Q` admits a pair-homotopy inverse `g : Q ⟶ P`, then `(HP.Hₚ i).map f` is an
isomorphism. -/
theorem isIso_Hₚ_map_of_homotopy {P Q : TopPair.{w}} (f : P ⟶ Q) (g : Q ⟶ P)
    (hfg : Homotopy (f ≫ g) (𝟙 P)) (hgf : Homotopy (g ≫ f) (𝟙 Q)) (i : ι) :
    IsIso ((HP.Hₚ i).map f) :=
  (HP.HₚIsoOfHomotopy f g hfg hgf i).isIso_hom

/-- Every homotopy equivalence `e : ContinuousMap.HomotopyEquiv X Y` of topological spaces induces
an isomorphism `(HP.H i).obj (TopCat.of X) ≅ (HP.H i).obj (TopCat.of Y)` in any homotopy-invariant
homology pretheory. -/
def isoOfHomotopyEquiv {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    (HP.H i).obj (TopCat.of X) ≅ (HP.H i).obj (TopCat.of Y) where
  hom := (HP.H i).map (TopCat.ofHom e.toFun)
  inv := (HP.H i).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact HP.map_H_ofHom_eq_of_homotopic e.left_inv i
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact HP.map_H_ofHom_eq_of_homotopic e.right_inv i

/-- The forward morphism of `HP.isoOfHomotopyEquiv e i` is `(HP.H i).map (TopCat.ofHom e.toFun)`.
-/
@[simp]
lemma isoOfHomotopyEquiv_hom {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    (HP.isoOfHomotopyEquiv e i).hom = (HP.H i).map (TopCat.ofHom e.toFun) := rfl

/-- The inverse morphism of `HP.isoOfHomotopyEquiv e i` is `(HP.H i).map (TopCat.ofHom e.invFun)`.
-/
@[simp]
lemma isoOfHomotopyEquiv_inv {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    (HP.isoOfHomotopyEquiv e i).inv = (HP.H i).map (TopCat.ofHom e.invFun) := rfl

/-- Every homotopy equivalence `e : ContinuousMap.HomotopyEquiv X Y` induces an isomorphism
`(HP.H i).map (TopCat.ofHom e.toFun)` in every degree `i`. -/
theorem isIso_H_map_of_homotopyEquiv {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    IsIso ((HP.H i).map (TopCat.ofHom e.toFun)) :=
  (HP.isoOfHomotopyEquiv e i).isIso_hom

/-- For any contractible space `X` and any nonempty subsingleton space `Y`, the unique morphism
`π : TopCat.of X ⟶ TopCat.of Y` induces an isomorphism on `HP.H i`. -/
theorem isIso_H_terminal_of_contractibleSpace {X Y : Type w} [TopologicalSpace X]
    [ContractibleSpace X] [TopologicalSpace Y] [Subsingleton Y] [Nonempty Y]
    (π : TopCat.of X ⟶ TopCat.of Y) (i : ι) :
    IsIso ((HP.H i).map π) := by
  have : ContractibleSpace Y := inferInstance
  obtain ⟨e⟩ := ContractibleSpace.hequiv X Y
  have hπ : π = TopCat.ofHom e.toFun := by
    ext x
    exact Subsingleton.elim _ _
  rw [hπ]
  exact HP.isIso_H_map_of_homotopyEquiv e i

/-- For any contractible space `X`, the terminal projection `TopCat.of X ⟶ TopCat.of PUnit.{w + 1}`
induces an isomorphism on `HP.H i` in every degree `i`. -/
theorem isIso_H_pUnit_of_contractibleSpace {X : Type w} [TopologicalSpace X] [ContractibleSpace X]
    (π : TopCat.of X ⟶ TopCat.of PUnit.{w + 1}) (i : ι) :
    IsIso ((HP.H i).map π) :=
  HP.isIso_H_terminal_of_contractibleSpace π i

/-- Canonical isomorphism `(HP.H i).obj (TopCat.of X) ≅ (HP.H i).obj (TopCat.of PUnit.{w + 1})`
induced by the terminal projection from a contractible space `X`. -/
def isoPUnitOfContractibleSpace (X : Type w) [TopologicalSpace X] [ContractibleSpace X] (i : ι) :
    (HP.H i).obj (TopCat.of X) ≅ (HP.H i).obj (TopCat.of PUnit.{w + 1}) :=
  have := HP.isIso_H_pUnit_of_contractibleSpace
    (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) i
  asIso ((HP.H i).map (TopCat.ofHom (ContinuousMap.const X PUnit.unit)))

/-- The forward morphism of `HP.isoPUnitOfContractibleSpace X i` is induced by the constant map
`X → PUnit`. -/
@[simp]
lemma isoPUnitOfContractibleSpace_hom (X : Type w) [TopologicalSpace X] [ContractibleSpace X]
    (i : ι) :
    (HP.isoPUnitOfContractibleSpace X i).hom =
      (HP.H i).map (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) := rfl

end EmptyAndHomotopy

section ContractibleDimension

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  (HP : HomologyPretheory.{w} C (ComplexShape.down ℕ))
  [HP.IsHomotopyInvariant] [HP.HasDimensionAxiom]

/-- In a homotopy-invariant homology pretheory satisfying the dimension axiom, the absolute
homology of any contractible space vanishes in all positive degrees `n ≠ 0`. -/
theorem isZero_H_of_contractibleSpace (X : Type w) [TopologicalSpace X] [ContractibleSpace X]
    {n : ℕ} (hn : n ≠ 0) :
    IsZero ((HP.H n).obj (TopCat.of X)) :=
  (HP.isZero_pUnit_of_gt_zero n hn).of_iso (HP.isoPUnitOfContractibleSpace X n)

end ContractibleDimension

/-! ### Additivity on arbitrary disjoint unions of pairs -/

section PairAdditivity

section CoproductHelpers

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A]

/-- Direct colimit witness for a pointwise coproduct cocone over a discrete diagram in `A`. -/
private def isColimitDiscreteCocone {J : Type w} {G : Discrete J ⥤ A}
    (c : Cocone G) (hpt : c.pt = ∐ fun j : J ↦ G.obj ⟨j⟩)
    (happ : ∀ j : J, c.ι.app ⟨j⟩ = Sigma.ι (fun j : J ↦ G.obj ⟨j⟩) j ≫ eqToHom hpt.symm) :
    IsColimit c where
  desc s := eqToHom hpt ≫ Sigma.desc fun j ↦ s.ι.app ⟨j⟩
  fac s := fun ⟨j⟩ ↦ by
    rw [happ j, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Sigma.ι_comp_desc]
  uniq s m hm := by
    rw [← cancel_epi (eqToHom hpt.symm), eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine Limits.Sigma.hom_ext _ _ fun j ↦ ?_
    rw [Sigma.ι_comp_desc]
    have hmj := hm ⟨j⟩
    rwa [happ j, Category.assoc] at hmj

/-- If `G : TopCat.{w} ⥤ A` preserves `J`-indexed coproducts, the canonical map from the coproduct
of `G.obj (X j)` to `G.obj (Σ j, X j)` is an isomorphism. -/
private lemma isIso_sigmaDesc_map_sigmaι {J : Type w} (G : TopCat.{w} ⥤ A)
    [PreservesColimitsOfShape (Discrete J) G] (X : J → TopCat.{w}) :
    IsIso (Sigma.desc fun j ↦ G.map (TopCat.sigmaι X j)) := by
  have hc : IsColimit (Cofan.mk (G.obj (TopCat.of (Σ j, X j)))
      (fun j ↦ G.map (TopCat.sigmaι X j))) :=
    isColimitCofanMkObjOfIsColimit G X _ (TopCat.sigmaCofanIsColimit X)
  refine ⟨Cofan.IsColimit.desc hc (Sigma.ι fun j ↦ G.obj (X j)),
    Limits.Sigma.hom_ext _ _ fun j ↦ ?_,
    Cofan.IsColimit.hom_ext hc _ _ fun j ↦ ?_⟩
  · rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    exact Cofan.IsColimit.fac hc (Sigma.ι fun j ↦ G.obj (X j)) j
  · rw [Cofan.IsColimit.fac_assoc, Sigma.ι_comp_desc]
    exact (Category.comp_id _).symm

section ZeroMorphisms

variable [HasZeroMorphisms A] (HP : HomologyPretheory.{w} A (ComplexShape.down ℕ))

/-- Naturality of `(HP.H k).map (P j).map` across coproduct summands. -/
private lemma sigmaMap_H_map_comm {J : Type w} (P : J → TopPair.{w}) (k : ℕ) :
    Limits.Sigma.map (fun j ↦ (HP.H k).map (P j).map) ≫
        Sigma.desc (fun j ↦ (HP.H k).map (TopCat.sigmaι (fun j ↦ (P j).fst) j)) =
      Sigma.desc (fun j ↦ (HP.H k).map (TopCat.sigmaι (fun j ↦ (P j).snd) j)) ≫
        (HP.H k).map (TopPair.sigma P).map :=
  Limits.Sigma.hom_ext _ _ fun j ↦
    (Limits.Sigma.ι_map_assoc _ _ _).trans <|
      ((HP.H k).map (P j).map ≫= Sigma.ι_comp_desc _ j).trans <|
        ((CategoryTheory.Functor.map_comp _ _ _).symm.trans <|
          (congrArg (HP.H k).map (TopPair.Hom.w (TopPair.sigmaι P j)).symm).trans
            (CategoryTheory.Functor.map_comp _ _ _)).trans
          ((Sigma.ι_comp_desc (fun j ↦ (HP.H k).map (TopCat.sigmaι (fun j ↦ (P j).snd) j)) j =≫
            (HP.H k).map (TopPair.sigma P).map).symm.trans (Category.assoc _ _ _))

/-- Naturality of `HP.hFstToHₚ k` across coproduct summands. -/
private lemma sigmaMap_hFstToHₚ_comm {J : Type w} (P : J → TopPair.{w}) (k : ℕ) :
    Limits.Sigma.map (fun j ↦ HP.hFstToHₚ k (P j)) ≫
        Sigma.desc (fun j ↦ (HP.Hₚ k).map (TopPair.sigmaι P j)) =
      Sigma.desc (fun j ↦ (HP.H k).map (TopCat.sigmaι (fun j ↦ (P j).fst) j)) ≫
        HP.hFstToHₚ k (TopPair.sigma P) :=
  Limits.Sigma.hom_ext _ _ fun j ↦
    (Limits.Sigma.ι_map_assoc _ _ _).trans <|
      (HP.hFstToHₚ k (P j) ≫= Sigma.ι_comp_desc _ j).trans <|
        (HP.hFstToHₚ_naturality (TopPair.sigmaι P j) k).trans
          ((Sigma.ι_comp_desc (fun j ↦ (HP.H k).map (TopCat.sigmaι (fun j ↦ (P j).fst) j)) j =≫
            HP.hFstToHₚ k (TopPair.sigma P)).symm.trans (Category.assoc _ _ _))

/-- Naturality of `HP.δ (m + 1) m` across coproduct summands. -/
private lemma sigmaMap_δ_comm {J : Type w} (P : J → TopPair.{w}) (m : ℕ) :
    Limits.Sigma.map (fun j ↦ ((HP.δ (m + 1) m).app (P j) :
        (HP.Hₚ (m + 1)).obj (P j) ⟶ (HP.H m).obj (P j).snd)) ≫
      Sigma.desc (fun j ↦ (HP.H m).map (TopCat.sigmaι (fun j ↦ (P j).snd) j)) =
    Sigma.desc (fun j ↦ (HP.Hₚ (m + 1)).map (TopPair.sigmaι P j)) ≫
      ((HP.δ (m + 1) m).app (TopPair.sigma P) :
        (HP.Hₚ (m + 1)).obj (TopPair.sigma P) ⟶ (HP.H m).obj (TopPair.sigma P).snd) :=
  Limits.Sigma.hom_ext _ _ fun j ↦
    (Limits.Sigma.ι_map_assoc _ _ _).trans <|
      (((HP.δ (m + 1) m).app (P j) :
          (HP.Hₚ (m + 1)).obj (P j) ⟶ (HP.H m).obj (P j).snd) ≫=
        Sigma.ι_comp_desc _ j).trans <|
        ((HP.δ (m + 1) m).naturality (TopPair.sigmaι P j)).symm.trans
          ((Sigma.ι_comp_desc (fun j ↦ (HP.Hₚ (m + 1)).map (TopPair.sigmaι P j)) j =≫
            ((HP.δ (m + 1) m).app (TopPair.sigma P) :
              (HP.Hₚ (m + 1)).obj (TopPair.sigma P) ⟶
                (HP.H m).obj (TopPair.sigma P).snd)).symm.trans
            (Category.assoc _ _ _))

end ZeroMorphisms

end CoproductHelpers

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A] [AB4OfSize.{w} A]

/-- Under `AB4OfSize.{w} A`, the coproduct of an exact family of short complexes indexed by
`J : Type w` is exact. -/
private lemma shortComplex_exact_sigmaMap {J : Type w} (S : J → ShortComplex A)
    (hS : ∀ j, (S j).Exact) :
    (ShortComplex.mk (Limits.Sigma.map fun j ↦ (S j).f) (Limits.Sigma.map fun j ↦ (S j).g)
      (Limits.Sigma.hom_ext _ _ fun j ↦ by simp)).Exact := by
  let F : Discrete J ⥤ ShortComplex A := Discrete.functor S
  let c : Cocone F :=
    { pt := ShortComplex.mk (Limits.Sigma.map fun j ↦ (S j).f) (Limits.Sigma.map fun j ↦ (S j).g)
        (Limits.Sigma.hom_ext _ _ fun j ↦ by simp)
      ι := Discrete.natTrans fun ⟨j⟩ ↦
        { τ₁ := Sigma.ι (fun j ↦ (S j).X₁) j
          τ₂ := Sigma.ι (fun j ↦ (S j).X₂) j
          τ₃ := Sigma.ι (fun j ↦ (S j).X₃) j } }
  have hc : IsColimit c := ShortComplex.isColimitOfIsColimitπ c
    (isColimitDiscreteCocone (ShortComplex.π₁.mapCocone c) rfl
      (fun _ ↦ (Category.comp_id _).symm))
    (isColimitDiscreteCocone (ShortComplex.π₂.mapCocone c) rfl
      (fun _ ↦ (Category.comp_id _).symm))
    (isColimitDiscreteCocone (ShortComplex.π₃.mapCocone c) rfl
      (fun _ ↦ (Category.comp_id _).symm))
  have hcH : IsColimit ((ShortComplex.homologyFunctor A).mapCocone c) :=
    isColimitOfPreserves (ShortComplex.homologyFunctor A) hc
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine hcH.hom_ext fun ⟨j⟩ ↦ ?_
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (hS j)).eq_of_src _ _

/-- Under `AB4OfSize.{w} A`, the coproduct of exact two-step composable arrows is exact. -/
private lemma composableArrows_exact_mk₂_sigmaMap {J : Type w} {X₁ X₂ X₃ : J → A}
    (f : ∀ j, X₁ j ⟶ X₂ j) (g : ∀ j, X₂ j ⟶ X₃ j)
    (h : ∀ j, (ComposableArrows.mk₂ (f j) (g j)).Exact) :
    (ComposableArrows.mk₂ (Limits.Sigma.map f) (Limits.Sigma.map g)).Exact := by
  have hw : ∀ j, f j ≫ g j = 0 := fun j ↦ (h j).toIsComplex.zero 0
  have hS : ∀ j, (ShortComplex.mk (f j) (g j) (hw j)).Exact := fun j ↦ (h j).exact 0
  exact (shortComplex_exact_sigmaMap
    (fun j ↦ ShortComplex.mk (f j) (g j) (hw j)) hS).exact_toComposableArrows

variable (HP : HomologyPretheory.{w} A (ComplexShape.down ℕ))
  [HP.IsAdditive] [HP.HasPairSequence]

/-- In any additive homology pretheory with the long exact sequence of pairs valued in an abelian
category satisfying `AB4OfSize.{w} A` (in particular, in any extraordinary Eilenberg–Steenrod
homology theory), the canonical comparison morphism
`∐ j, (HP.Hₚ n).obj (P j) ⟶ (HP.Hₚ n).obj (TopPair.sigma P)` is an isomorphism for every family
`P : J → TopPair.{w}` and every degree `n : ℕ`. -/
theorem isIso_sigmaDesc_Hₚ {J : Type w} (P : J → TopPair.{w}) (n : ℕ) :
    IsIso (Sigma.desc fun j ↦ (HP.Hₚ n).map (TopPair.sigmaι P j)) := by
  let S := TopPair.sigma P
  cases n with
  | zero =>
    let R₁ : ComposableArrows A 2 := ComposableArrows.mk₂
      (Limits.Sigma.map fun j ↦ (HP.H 0).map (P j).map)
      (Limits.Sigma.map fun j ↦ HP.hFstToHₚ 0 (P j))
    let R₂ : ComposableArrows A 2 := ComposableArrows.mk₂
      ((HP.H 0).map S.map) (HP.hFstToHₚ 0 S)
    let φ₀ : (∐ fun j ↦ (HP.H 0).obj (P j).snd) ⟶ (HP.H 0).obj S.snd :=
      Sigma.desc fun j ↦ (HP.H 0).map (TopCat.sigmaι (fun j ↦ (P j).snd) j)
    let φ₁ : (∐ fun j ↦ (HP.H 0).obj (P j).fst) ⟶ (HP.H 0).obj S.fst :=
      Sigma.desc fun j ↦ (HP.H 0).map (TopCat.sigmaι (fun j ↦ (P j).fst) j)
    let φ₂ : (∐ fun j ↦ (HP.Hₚ 0).obj (P j)) ⟶ (HP.Hₚ 0).obj S :=
      Sigma.desc fun j ↦ (HP.Hₚ 0).map (TopPair.sigmaι P j)
    let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₂ φ₀ φ₁ φ₂
      (HP.sigmaMap_H_map_comm P 0) (HP.sigmaMap_hFstToHₚ_comm P 0)
    have hR₁ : R₁.Exact :=
      composableArrows_exact_mk₂_sigmaMap _ _ fun j ↦ HP.exact_fst (P j) 0
    have hR₂ : R₂.Exact := HP.exact_fst S 0
    have hepi₁ : Epi (R₁.map' 1 2) := by
      have : ∀ j, Epi (HP.hFstToHₚ 0 (P j)) :=
        fun j ↦ HP.epi_hFstToHₚ_of_not_rel 0 (by simp) (P j)
      change Epi (Limits.Sigma.map fun j ↦ HP.hFstToHₚ 0 (P j))
      infer_instance
    have hepi₂ : Epi (R₂.map' 1 2) := HP.epi_hFstToHₚ_of_not_rel 0 (by simp) S
    have : IsIso φ₀ := isIso_sigmaDesc_map_sigmaι (HP.H 0) (fun j ↦ (P j).snd)
    have : IsIso φ₁ := isIso_sigmaDesc_map_sigmaι (HP.H 0) (fun j ↦ (P j).fst)
    exact Abelian.isIso_of_epi_of_isIso φ hR₁ hR₂ hepi₁ hepi₂
      (inferInstanceAs (Epi φ₀)) (inferInstanceAs (IsIso φ₁))
  | succ m =>
    let R₁ : ComposableArrows A 4 := ComposableArrows.mk₄
      (Limits.Sigma.map fun j ↦ (HP.H (m + 1)).map (P j).map)
      (Limits.Sigma.map fun j ↦ HP.hFstToHₚ (m + 1) (P j))
      (Limits.Sigma.map fun j ↦ ((HP.δ (m + 1) m).app (P j) :
        (HP.Hₚ (m + 1)).obj (P j) ⟶ (HP.H m).obj (P j).snd))
      (Limits.Sigma.map fun j ↦ (HP.H m).map (P j).map)
    let R₂ : ComposableArrows A 4 := ComposableArrows.mk₄
      ((HP.H (m + 1)).map S.map)
      (HP.hFstToHₚ (m + 1) S)
      (((HP.δ (m + 1) m).app S : (HP.Hₚ (m + 1)).obj S ⟶ (HP.H m).obj S.snd))
      ((HP.H m).map S.map)
    let φ₀ : (∐ fun j ↦ (HP.H (m + 1)).obj (P j).snd) ⟶ (HP.H (m + 1)).obj S.snd :=
      Sigma.desc fun j ↦ (HP.H (m + 1)).map (TopCat.sigmaι (fun j ↦ (P j).snd) j)
    let φ₁ : (∐ fun j ↦ (HP.H (m + 1)).obj (P j).fst) ⟶ (HP.H (m + 1)).obj S.fst :=
      Sigma.desc fun j ↦ (HP.H (m + 1)).map (TopCat.sigmaι (fun j ↦ (P j).fst) j)
    let φ₂ : (∐ fun j ↦ (HP.Hₚ (m + 1)).obj (P j)) ⟶ (HP.Hₚ (m + 1)).obj S :=
      Sigma.desc fun j ↦ (HP.Hₚ (m + 1)).map (TopPair.sigmaι P j)
    let φ₃ : (∐ fun j ↦ (HP.H m).obj (P j).snd) ⟶ (HP.H m).obj S.snd :=
      Sigma.desc fun j ↦ (HP.H m).map (TopCat.sigmaι (fun j ↦ (P j).snd) j)
    let φ₄ : (∐ fun j ↦ (HP.H m).obj (P j).fst) ⟶ (HP.H m).obj S.fst :=
      Sigma.desc fun j ↦ (HP.H m).map (TopCat.sigmaι (fun j ↦ (P j).fst) j)
    let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₄ φ₀ φ₁ φ₂ φ₃ φ₄
      (HP.sigmaMap_H_map_comm P (m + 1))
      (HP.sigmaMap_hFstToHₚ_comm P (m + 1))
      (HP.sigmaMap_δ_comm P m)
      (HP.sigmaMap_H_map_comm P m)
    have hrel : (ComplexShape.down ℕ).Rel (m + 1) m := rfl
    have hR₁ : R₁.Exact := ComposableArrows.exact_of_δ₀
      (composableArrows_exact_mk₂_sigmaMap _ _ fun j ↦ HP.exact_fst (P j) (m + 1))
      (ComposableArrows.exact_of_δ₀
        (composableArrows_exact_mk₂_sigmaMap _ _ fun j ↦ HP.exact_pair (P j) (m + 1) m hrel)
        (composableArrows_exact_mk₂_sigmaMap _ _ fun j ↦ HP.exact_snd (P j) (m + 1) m hrel))
    have hR₂ : R₂.Exact := ComposableArrows.exact_of_δ₀
      (HP.exact_fst S (m + 1))
      (ComposableArrows.exact_of_δ₀ (HP.exact_pair S (m + 1) m hrel)
        (HP.exact_snd S (m + 1) m hrel))
    have : IsIso φ₀ := isIso_sigmaDesc_map_sigmaι (HP.H (m + 1)) (fun j ↦ (P j).snd)
    have : IsIso φ₁ := isIso_sigmaDesc_map_sigmaι (HP.H (m + 1)) (fun j ↦ (P j).fst)
    have : IsIso φ₃ := isIso_sigmaDesc_map_sigmaι (HP.H m) (fun j ↦ (P j).snd)
    have : IsIso φ₄ := isIso_sigmaDesc_map_sigmaι (HP.H m) (fun j ↦ (P j).fst)
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ
      (inferInstanceAs (Epi φ₀)) (inferInstanceAs (IsIso φ₁))
      (inferInstanceAs (IsIso φ₃)) (inferInstanceAs (Mono φ₄))

/-- Relative homology carries the disjoint union `TopPair.sigma P` of a family of pairs to a
coproduct cofan in `A`. -/
def isColimitCofanHₚ {J : Type w} (P : J → TopPair.{w}) (n : ℕ) :
    IsColimit (Cofan.mk ((HP.Hₚ n).obj (TopPair.sigma P))
      fun j ↦ (HP.Hₚ n).map (TopPair.sigmaι P j)) := by
  have := HP.isIso_sigmaDesc_Hₚ P n
  let e : (∐ fun j ↦ (HP.Hₚ n).obj (P j)) ≅ (HP.Hₚ n).obj (TopPair.sigma P) :=
    asIso (Sigma.desc fun j ↦ (HP.Hₚ n).map (TopPair.sigmaι P j))
  exact IsColimit.ofIsoColimit (coproductIsCoproduct fun j ↦ (HP.Hₚ n).obj (P j))
    (Cofan.ext e fun j ↦ by simp [e])

/-- Canonical isomorphism `∐ j, (HP.Hₚ n).obj (P j) ≅ (HP.Hₚ n).obj (TopPair.sigma P)` for a
family of topological pairs `P : J → TopPair.{w}`. -/
def sigmaHₚIso {J : Type w} (P : J → TopPair.{w}) (n : ℕ) :
    (∐ fun j ↦ (HP.Hₚ n).obj (P j)) ≅ (HP.Hₚ n).obj (TopPair.sigma P) :=
  have := HP.isIso_sigmaDesc_Hₚ P n
  asIso (Sigma.desc fun j ↦ (HP.Hₚ n).map (TopPair.sigmaι P j))

/-- The forward morphism of `HP.sigmaHₚIso P n` is the coproduct descent of
`(HP.Hₚ n).map (TopPair.sigmaι P j)`. -/
@[simp]
lemma sigmaHₚIso_hom {J : Type w} (P : J → TopPair.{w}) (n : ℕ) :
    (HP.sigmaHₚIso P n).hom = Sigma.desc fun j ↦ (HP.Hₚ n).map (TopPair.sigmaι P j) := rfl

/-- Precomposing `(HP.sigmaHₚIso P n).hom` with the `j`-th coproduct inclusion yields
`(HP.Hₚ n).map (TopPair.sigmaι P j)`. -/
@[reassoc]
lemma ι_sigmaHₚIso_hom {J : Type w} (P : J → TopPair.{w}) (n : ℕ) (j : J) :
    Sigma.ι (fun j ↦ (HP.Hₚ n).obj (P j)) j ≫ (HP.sigmaHₚIso P n).hom =
      (HP.Hₚ n).map (TopPair.sigmaι P j) :=
  Sigma.ι_comp_desc _ j

end PairAdditivity

end HomologyPretheory

/-! ### Non-vacuity witnesses for ordinary versus extraordinary pretheories -/

section Witnesses

/-- Constant functor valued at a zero object preserves colimits of every shape `K`. -/
private lemma preservesColimitsOfShape_const_of_isZero {C : Type*} [Category* C]
    {D : Type*} [Category* D] {K : Type*} [Category* K] {Z : D} (hZ : IsZero Z) :
    PreservesColimitsOfShape K ((Functor.const C).obj Z) where
  preservesColimit :=
    { preserves _ := ⟨
        { desc s := hZ.to_ s.pt
          fac _ _ := hZ.eq_of_src _ _
          uniq _ _ _ := hZ.eq_of_src _ _ }⟩ }

section ShiftedPretheory

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- Relative homology functors of the degree-shifted singular pretheory: `0` in degree `0` and
`H_{n}(-, -; R)` in degree `n + 1`. -/
def shiftedSingularHomologyHₚ : ℕ → TopPair.{w} ⥤ A
  | 0 => (Functor.const TopPair.{w}).obj (0 : A)
  | n + 1 => (singularHomologyPretheory.{w} R).Hₚ n

/-- Absolute homology functors of the degree-shifted singular pretheory: `0` in degree `0` and
`H_{n}(-; R)` in degree `n + 1`. -/
def shiftedSingularHomologyH : ℕ → TopCat.{w} ⥤ A
  | 0 => (Functor.const TopCat.{w}).obj (0 : A)
  | n + 1 => (singularHomologyPretheory.{w} R).H n

/-- Empty-subspace natural isomorphisms for the degree-shifted singular pretheory. -/
def shiftedSingularHomologyIso :
    (i : ℕ) → shiftedSingularHomologyH.{w} R i ≅ incl ⋙ shiftedSingularHomologyHₚ.{w} R i
  | 0 => NatIso.ofComponents (fun _ ↦ Iso.refl (0 : A)) (fun _ ↦ by
      change 𝟙 (0 : A) ≫ 𝟙 (0 : A) = 𝟙 (0 : A) ≫ 𝟙 (0 : A)
      rfl)
  | n + 1 => (singularHomologyPretheory.{w} R).iso n

/-- Connecting morphisms for the degree-shifted singular pretheory: `0` out of degrees `0` and `1`,
and the singular boundary map `∂_{n+1}` from degree `n + 2` to degree `n + 1`. -/
def shiftedSingularHomologyδ :
    (i j : ℕ) → shiftedSingularHomologyHₚ.{w} R i ⟶ proj₂ ⋙ shiftedSingularHomologyH.{w} R j
  | 0, _ => 0
  | 1, _ => 0
  | _ + 2, 0 => 0
  | n + 2, m + 1 => (singularHomologyPretheory.{w} R).δ (n + 1) m

/-- The degree-shifted singular homology pretheory `𝓔` with `R`-coefficients, assigning `0` in
degree `0` and degree-`n` singular homology in degree `n + 1`. -/
def shiftedSingularHomologyPretheory :
    HomologyPretheory.{w} A (ComplexShape.down ℕ) where
  Hₚ := shiftedSingularHomologyHₚ R
  H := shiftedSingularHomologyH R
  iso := shiftedSingularHomologyIso R
  δ := shiftedSingularHomologyδ R
  shape_δ
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | _ + 2, 0, _ => rfl
    | n + 2, m + 1, h =>
      (singularHomologyPretheory.{w} R).shape_δ (n + 1) m fun h' ↦ h (by
        change (m + 1) + 1 = n + 2
        have hrel : m + 1 = n + 1 := h'
        omega)

/-- The degree-`0` relative homology functor of `shiftedSingularHomologyPretheory R` is constant
at `0`. -/
@[simp]
lemma shiftedSingularHomologyPretheory_Hₚ_zero :
    (shiftedSingularHomologyPretheory.{w} R).Hₚ 0 = (Functor.const TopPair.{w}).obj (0 : A) := rfl

/-- The degree-`(n + 1)` relative homology functor of `shiftedSingularHomologyPretheory R` is
`(singularHomologyPretheory R).Hₚ n`. -/
@[simp]
lemma shiftedSingularHomologyPretheory_Hₚ_succ (n : ℕ) :
    (shiftedSingularHomologyPretheory.{w} R).Hₚ (n + 1) =
      (singularHomologyPretheory.{w} R).Hₚ n := rfl

/-- The degree-`0` absolute homology functor of `shiftedSingularHomologyPretheory R` is constant
at `0`. -/
@[simp]
lemma shiftedSingularHomologyPretheory_H_zero :
    (shiftedSingularHomologyPretheory.{w} R).H 0 = (Functor.const TopCat.{w}).obj (0 : A) := rfl

/-- The degree-`(n + 1)` absolute homology functor of `shiftedSingularHomologyPretheory R` is
`(singularHomologyPretheory R).H n`. -/
@[simp]
lemma shiftedSingularHomologyPretheory_H_succ (n : ℕ) :
    (shiftedSingularHomologyPretheory.{w} R).H (n + 1) =
      (singularHomologyPretheory.{w} R).H n := rfl

/-- In degree `n + 1`, the empty-subspace isomorphism of `shiftedSingularHomologyPretheory R`
coincides with `(singularHomologyPretheory R).iso n`. -/
@[simp]
lemma shiftedSingularHomologyPretheory_iso_succ (n : ℕ) :
    (shiftedSingularHomologyPretheory.{w} R).iso (n + 1) =
      (singularHomologyPretheory.{w} R).iso n := rfl

/-- The connecting morphism out of degree `0` in `shiftedSingularHomologyPretheory R` vanishes. -/
@[simp]
lemma shiftedSingularHomologyPretheory_δ_zero (j : ℕ) :
    (shiftedSingularHomologyPretheory.{w} R).δ 0 j = 0 := rfl

/-- The connecting morphism out of degree `1` in `shiftedSingularHomologyPretheory R` vanishes. -/
@[simp]
lemma shiftedSingularHomologyPretheory_δ_one (j : ℕ) :
    (shiftedSingularHomologyPretheory.{w} R).δ 1 j = 0 := rfl

/-- In degrees `n + 2` to `m + 1`, the connecting morphism of `shiftedSingularHomologyPretheory R`
coincides with `(singularHomologyPretheory R).δ (n + 1) m`. -/
@[simp]
lemma shiftedSingularHomologyPretheory_δ_succ_succ (n m : ℕ) :
    (shiftedSingularHomologyPretheory.{w} R).δ (n + 2) (m + 1) =
      (singularHomologyPretheory.{w} R).δ (n + 1) m := rfl

/-- In degree `n + 1`, the natural map from absolute to relative homology of
`shiftedSingularHomologyPretheory R` coincides with `(singularHomologyPretheory R).hFstToHₚ n P`.
-/
lemma shiftedSingularHomologyPretheory_hFstToHₚ_succ (n : ℕ) (P : TopPair.{w}) :
    (shiftedSingularHomologyPretheory.{w} R).hFstToHₚ (n + 1) P =
      (singularHomologyPretheory.{w} R).hFstToHₚ n P := rfl

/-- The degree-shifted singular pretheory satisfies homotopy invariance. -/
instance instIsHomotopyInvariantShiftedSingularHomologyPretheory :
    (shiftedSingularHomologyPretheory.{w} R).IsHomotopyInvariant where
  map_eq_of_homotopy F
    | 0 => rfl
    | n + 1 => (singularHomologyPretheory.{w} R).map_eq_of_homotopy F n

/-- The degree-shifted singular pretheory satisfies categorical excision. -/
instance instHasExcisionIsoShiftedSingularHomologyPretheory :
    (shiftedSingularHomologyPretheory.{w} R).HasExcisionIso where
  isIso_of_isExcisive _ _ g _ i := by
    cases i with
    | zero => exact (inferInstance : IsIso (𝟙 (0 : A)))
    | succ n => exact (singularHomologyPretheory.{w} R).isIso_of_isExcisive g n

/-- Under `AB4OfSize.{w} A`, the degree-shifted singular pretheory is additive. -/
instance instIsAdditiveShiftedSingularHomologyPretheory [AB4OfSize.{w} A] :
    (shiftedSingularHomologyPretheory.{w} R).IsAdditive where
  preserves_coproducts J
    | 0 => preservesColimitsOfShape_const_of_isZero (isZero_zero A)
    | n + 1 => (singularHomologyPretheory.{w} R).preserves_coproducts J n

/-- The degree-shifted singular pretheory satisfies the pair long exact sequence axiom. -/
instance instHasPairSequenceShiftedSingularHomologyPretheory :
    (shiftedSingularHomologyPretheory.{w} R).HasPairSequence where
  exact_pair P i j hij := by
    have hrel : j + 1 = i := hij
    subst hrel
    cases j with
    | zero =>
      have hepi : Epi ((singularHomologyPretheory.{w} R).hFstToHₚ 0 P) :=
        (singularHomologyPretheory.{w} R).epi_hFstToHₚ_of_not_rel 0 (by simp) P
      have hzero : ((shiftedSingularHomologyPretheory.{w} R).δ 1 0).app P = 0 := by
        rw [shiftedSingularHomologyPretheory_δ_one]
        rfl
      let S : ShortComplex A := ShortComplex.mk
        ((shiftedSingularHomologyPretheory.{w} R).hFstToHₚ 1 P)
        (((shiftedSingularHomologyPretheory.{w} R).δ 1 0).app P)
        (by rw [hzero, comp_zero])
      have hS : S.Exact := (ShortComplex.exact_iff_epi S hzero).mpr hepi
      exact hS.exact_toComposableArrows
    | succ m =>
      exact (singularHomologyPretheory.{w} R).exact_pair P (m + 1) m rfl
  exact_snd P i j hij := by
    have hrel : j + 1 = i := hij
    subst hrel
    cases j with
    | zero =>
      exact (ShortComplex.exact_of_isZero_X₂
        (ShortComplex.mk _ _ ((isZero_zero A).eq_of_tgt _ _))
        (isZero_zero A)).exact_toComposableArrows
    | succ m => exact (singularHomologyPretheory.{w} R).exact_snd P (m + 1) m rfl
  exact_fst P
    | 0 =>
      (ShortComplex.exact_of_isZero_X₂
        (ShortComplex.mk _ _ ((isZero_zero A).eq_of_tgt _ _))
        (isZero_zero A)).exact_toComposableArrows
    | n + 1 => (singularHomologyPretheory.{w} R).exact_fst P n
  epi_map_of_not_rel P i hi := by
    obtain rfl : i = 0 := by
      cases i with
      | zero => rfl
      | succ k => exact absurd (rfl : k + 1 = k + 1) (hi k)
    exact (inferInstance : Epi (𝟙 (0 : A)))

/-- Under `AB4OfSize.{w} A`, the degree-shifted singular pretheory is an extraordinary
Eilenberg–Steenrod homology theory. -/
instance instIsExtraordinaryEilenbergSteenrodShiftedSingularHomologyPretheory [AB4OfSize.{w} A] :
    (shiftedSingularHomologyPretheory.{w} R).IsExtraordinaryEilenbergSteenrod where

end ShiftedPretheory

/-- Zeroth integral singular homology of a one-point space is nontrivial (`H_0(pt; ℤ) ≅ ℤ`). -/
theorem nontrivial_singularHomologyPretheory_zero_pUnit :
    Nontrivial (((singularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).H 0).obj
      (TopCat.of PUnit)) := by
  let ε := (TopCat.of PUnit).singularHomology₀ε (ModuleCat.of ℤ ℤ)
  refine ⟨inv ε (0 : ℤ), inv ε (1 : ℤ), fun h ↦ ?_⟩
  have hcomp := congrArg ε h
  simp [← ConcreteCategory.comp_apply] at hcomp

/-- Integral singular homology is an ordinary Eilenberg–Steenrod homology theory with nontrivial
degree-zero value on a one-point space. -/
theorem exists_isEilenbergSteenrod_nontrivial :
    ∃ HP : HomologyPretheory.{0} (ModuleCat.{0} ℤ) (ComplexShape.down ℕ),
      HP.IsEilenbergSteenrod ∧ Nontrivial ((HP.H 0).obj (TopCat.of PUnit)) :=
  ⟨singularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ), inferInstance,
    nontrivial_singularHomologyPretheory_zero_pUnit⟩

/-- First homology of a point in the degree-shifted integral pretheory is nontrivial
(`𝓔_1(pt) = H_0(pt; ℤ) ≅ ℤ`). -/
theorem nontrivial_shiftedSingularHomologyPretheory_one_pUnit :
    Nontrivial (((shiftedSingularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).H 1).obj
      (TopCat.of PUnit)) :=
  nontrivial_singularHomologyPretheory_zero_pUnit

/-- The degree-shifted integral singular pretheory violates `HomologyPretheory.HasDimensionAxiom`
because `𝓔_1(pt)` is nontrivial. -/
theorem not_hasDimensionAxiom_shiftedSingularHomologyPretheory :
    ¬ (shiftedSingularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).HasDimensionAxiom := by
  intro hdim
  have hz : IsZero (((shiftedSingularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).H 1).obj
      (TopCat.of PUnit)) :=
    hdim.isZero_pUnit_of_gt_zero 1 one_ne_zero
  obtain ⟨x, y, hxy⟩ :=
    (nontrivial_shiftedSingularHomologyPretheory_one_pUnit :
      Nontrivial (((shiftedSingularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).H 1).obj
        (TopCat.of PUnit)))
  have hid := hz.eq_of_src
    (𝟙 (((shiftedSingularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).H 1).obj (TopCat.of PUnit))) 0
  exact hxy ((ConcreteCategory.congr_hom hid x).trans (ConcreteCategory.congr_hom hid y).symm)

/-- The degree-shifted integral singular pretheory is not an ordinary Eilenberg–Steenrod homology
theory. -/
theorem not_isEilenbergSteenrod_shiftedSingularHomologyPretheory :
    ¬ (shiftedSingularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ)).IsEilenbergSteenrod :=
  fun h ↦ not_hasDimensionAxiom_shiftedSingularHomologyPretheory h.hasDimensionAxiom

/-- There exists an extraordinary Eilenberg–Steenrod homology theory valued in `ModuleCat ℤ` with
nontrivial degree-one point homology that fails `IsEilenbergSteenrod`. -/
theorem exists_isExtraordinaryEilenbergSteenrod_not_isEilenbergSteenrod :
    ∃ HP : HomologyPretheory.{0} (ModuleCat.{0} ℤ) (ComplexShape.down ℕ),
      HP.IsExtraordinaryEilenbergSteenrod ∧
        Nontrivial ((HP.H 1).obj (TopCat.of PUnit)) ∧
        ¬ HP.IsEilenbergSteenrod :=
  ⟨shiftedSingularHomologyPretheory.{0} (ModuleCat.of ℤ ℤ), inferInstance,
    nontrivial_shiftedSingularHomologyPretheory_one_pUnit,
    not_isEilenbergSteenrod_shiftedSingularHomologyPretheory⟩

end Witnesses

end TopPair
