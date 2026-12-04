module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.RepresentationTheory.FDRep

import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Manin's Identity Principle and Orthogonal Projector Decompositions

Following Manin's *Correspondences, Motifs and Monoidal Transformations* (§3), this module converts
universal functorial hom-group decompositions in preadditive categories into canonical split
biproduct systems, biproduct isomorphisms, and complete mutually orthogonal projector decompositions
in `M` and in its Karoubi envelope `Karoubi M`, together with the rigid monoidal base-change form of
Manin's identity principle. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.covariantYonedaSum`,
  `PaperLib.CategoryTheory.IsCovariantYonedaDecomp`,
  `PaperLib.CategoryTheory.contravariantYonedaSum`,
  `PaperLib.CategoryTheory.IsContravariantYonedaDecomp`,
  `PaperLib.CategoryTheory.IsSplitBiproductDecomp`,
  `PaperLib.CategoryTheory.IsCompleteOrthogonalProjectors`:
  representable direct-sum systems and complete mutually orthogonal projector families.
* `PaperLib.CategoryTheory.IsCovariantYonedaDecomp.proj`,
  `PaperLib.CategoryTheory.IsContravariantYonedaDecomp.incl`,
  `PaperLib.CategoryTheory.IsSplitBiproductDecomp.covariantHomAddEquiv`,
  `PaperLib.CategoryTheory.IsSplitBiproductDecomp.contravariantHomAddEquiv`,
  `PaperLib.CategoryTheory.IsSplitBiproductDecomp.biproductIso`:
  canonical complements, hom-group equivalences, and biproduct isomorphisms.
* `PaperLib.CategoryTheory.karoubiProjectorSummand`,
  `PaperLib.CategoryTheory.karoubiProjectorInl`,
  `PaperLib.CategoryTheory.karoubiProjectorFst`,
  `PaperLib.CategoryTheory.karoubiCompleteProjectorIso`,
  `PaperLib.CategoryTheory.IsSplitBiproductDecomp.karoubiSummandIso`:
  Karoubi projector summands and canonical decomposition
  `⨁ i, (X, p i) ≅ (toKaroubi M).obj X` without ambient finite biproducts in `M`.
* `PaperLib.CategoryTheory.leftDualUnitHomEquiv`:
  left-dual unit adjunction equivalence `(S ⟶ X) ≃ (𝟙_ M ⟶ (ᘁS) ⊗ X)`.
* `PaperLib.CategoryTheory.ratProdManinIncl`, `PaperLib.CategoryTheory.ratProdManinProj`,
  `PaperLib.CategoryTheory.ratProdManinProjector`, `PaperLib.CategoryTheory.zmodTwoSignFDRep`:
  concrete rational-module and finite-group representation witnesses.

## Main results

* `PaperLib.CategoryTheory.isIso_iff_forall_postcomp_bijective`,
  `PaperLib.CategoryTheory.isIso_iff_forall_precomp_bijective`: Yoneda reflection of isomorphisms.
* `PaperLib.CategoryTheory.isCovariantYonedaDecomp_iff_exists_isSplitBiproductDecomp`,
  `PaperLib.CategoryTheory.isCovariantYonedaDecomp_iff_isIso_biproduct_desc`,
  `PaperLib.CategoryTheory.isContravariantYonedaDecomp_iff_exists_isSplitBiproductDecomp`,
  `PaperLib.CategoryTheory.isContravariantYonedaDecomp_iff_isIso_biproduct_lift`:
  covariant and contravariant Manin direct-sum criteria and canonical biproduct isomorphisms.
* `PaperLib.CategoryTheory.IsSplitBiproductDecomp.isCompleteOrthogonalProjectors`,
  `PaperLib.CategoryTheory.isSplitBiproductDecomp_karoubiProjector`,
  `PaperLib.CategoryTheory.hasBiproduct_karoubiProjectorSummand`:
  Karoubi projector decompositions and unconditional biproduct existence.
* `PaperLib.CategoryTheory.isIso_iff_forall_unit_whiskerLeft_postcomp_bijective`,
  `PaperLib.CategoryTheory.isIso_iff_forall_family_whiskerLeft_postcomp_bijective`,
  `PaperLib.CategoryTheory.isCovariantYonedaDecomp_iff_forall_family_whiskerLeft_bijective`,
  `PaperLib.CategoryTheory.isIso_biproduct_desc_iff_forall_family_whiskerLeft_bijective`:
  rigid monoidal base-change form of Manin's identity principle and direct-sum decompositions.
* `PaperLib.CategoryTheory.isSplitBiproductDecomp_ratProdManin`,
  `PaperLib.CategoryTheory.not_isIso_zero_zmodTwoSignFDRep`,
  `PaperLib.CategoryTheory.bijective_unit_whiskerLeft_zero_zmodTwoSignFDRep`,
  `PaperLib.CategoryTheory.not_bijective_sign_whiskerLeft_zero_zmodTwoSignFDRep`:
  nontrivial positive/negative witnesses on `ModuleCat ℚ` and sharpness of universal monoidal
  base change in `FDRep ℚ (Multiplicative (ZMod 2))`.

## References

* Yu. I. Manin, *Correspondences, motifs and monoidal transformations*, Mathematics of the
  USSR-Sbornik **6** (1968), no. 4, 439–470, DOI: `10.1070/sm1968v006n04abeh001070`.
* A. J. Scholl, *Classical motives*, in *Motives (Seattle, WA, 1991), Part 1*, Proceedings of
  Symposia in Pure Mathematics, American Mathematical Society, 1994,
  DOI: `10.1090/pspum/055.1/1265529`.
* J. P. Murre, J. Nagel, and C. A. M. Peters, *Lectures on the Theory of Pure Motives*,
  University Lecture Series, American Mathematical Society, 2013, DOI: `10.1090/ulect/061`.
* W. Fulton, *Intersection Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer,
  1998, DOI: `10.1007/978-1-4612-1700-8`.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Colloquium Publications, American Mathematical Society, 2008, DOI: `10.1090/coll/056`.

## Tags

Manin's identity principle, Yoneda lemma, split biproduct, orthogonal projectors, Karoubi envelope,
rigid monoidal category, Chow motives
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace PaperLib.CategoryTheory

/-! ### 1. Yoneda reflection of isomorphisms -/

section YonedaIso

variable {M : Type*} [Category* M]

/-- A morphism `φ : X ⟶ Y` in any category `M` is an isomorphism if and only if postcomposition
`u ↦ u ≫ φ` on `T ⟶ X` is bijective for every test object `T : M`. -/
theorem isIso_iff_forall_postcomp_bijective {X Y : M} (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ T : M, Function.Bijective (fun u : T ⟶ X ↦ u ≫ φ) := by
  refine ⟨fun _ T ↦ ⟨fun _ _ hu ↦ by simpa using hu =≫ inv φ, fun v ↦ ⟨v ≫ inv φ, by simp⟩⟩,
    fun h ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := (h Y).2 (𝟙 Y)
  exact ⟨ψ, (h X).1 (by simp [Category.assoc, hψ]), hψ⟩

/-- A morphism `φ : X ⟶ Y` in any category `M` is an isomorphism if and only if precomposition
`v ↦ φ ≫ v` on `Y ⟶ T` is bijective for every test object `T : M`. -/
theorem isIso_iff_forall_precomp_bijective {X Y : M} (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ T : M, Function.Bijective (fun v : Y ⟶ T ↦ φ ≫ v) := by
  refine ⟨fun _ T ↦ ⟨fun _ _ hv ↦ by simpa using inv φ ≫= hv, fun u ↦ ⟨inv φ ≫ u, by simp⟩⟩,
    fun h ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := (h X).2 (𝟙 X)
  exact ⟨ψ, hψ, (h Y).1 (by simp [← Category.assoc, hψ])⟩

end YonedaIso

/-! ### 2. Representable direct-sum systems and complete orthogonal projectors -/

section PreadditiveSystems

variable {M : Type*} [Category* M] [Preadditive M] {I : Type*} [Fintype I]

section YonedaAndSplit

variable {X : I → M} {N : M}

/-- Given `f : ∀ i : I, X i ⟶ N` in a preadditive category `M` and `T : M`, `covariantYonedaSum f T`
is the additive homomorphism sending `u : ∀ i : I, T ⟶ X i` to `∑ i : I, u i ≫ f i`. -/
@[expose] def covariantYonedaSum (f : ∀ i : I, X i ⟶ N) (T : M) :
    (∀ i : I, T ⟶ X i) →+ (T ⟶ N) where
  toFun u := ∑ i : I, u i ≫ f i
  map_zero' := by simp
  map_add' u v := by simp [Preadditive.add_comp, Finset.sum_add_distrib]

/-- Defining formula for `PaperLib.CategoryTheory.covariantYonedaSum`. -/
theorem covariantYonedaSum_def (f : ∀ i : I, X i ⟶ N) (T : M) :
    covariantYonedaSum f T =
      { toFun := fun u ↦ ∑ i : I, u i ≫ f i, map_zero' := by simp,
        map_add' := fun u v ↦ by simp [Preadditive.add_comp, Finset.sum_add_distrib] } := rfl

/-- Evaluation of `PaperLib.CategoryTheory.covariantYonedaSum` on a tuple of morphisms `u`. -/
@[simp, grind =] theorem covariantYonedaSum_apply (f : ∀ i : I, X i ⟶ N) (T : M)
    (u : ∀ i : I, T ⟶ X i) : covariantYonedaSum f T u = ∑ i : I, u i ≫ f i := rfl

private theorem covariantYonedaSum_piSingle [DecidableEq I] (f : ∀ i : I, X i ⟶ N) (T : M) (i : I)
    (g : T ⟶ X i) : covariantYonedaSum f T (Pi.single i g) = g ≫ f i := by
  rw [covariantYonedaSum_apply, Finset.sum_eq_single i (fun j _ hij ↦ by
    rw [Pi.single_eq_of_ne hij, Limits.zero_comp]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- A family `f : ∀ i : I, X i ⟶ N` induces a universal covariant Yoneda decomposition of `N` if
`covariantYonedaSum f T` is bijective for every test object `T : M`. -/
@[expose] def IsCovariantYonedaDecomp (f : ∀ i : I, X i ⟶ N) : Prop :=
  ∀ T : M, Function.Bijective (covariantYonedaSum f T)

/-- Defining formula for `PaperLib.CategoryTheory.IsCovariantYonedaDecomp`. -/
theorem isCovariantYonedaDecomp_def (f : ∀ i : I, X i ⟶ N) :
    IsCovariantYonedaDecomp f = ∀ T, Function.Bijective (covariantYonedaSum f T) := rfl

/-- Characterization of `IsCovariantYonedaDecomp f` as bijectivity of `covariantYonedaSum f T` for
every test object `T`. -/
@[grind =] theorem isCovariantYonedaDecomp_iff (f : ∀ i : I, X i ⟶ N) :
    IsCovariantYonedaDecomp f ↔ ∀ T : M, Function.Bijective (covariantYonedaSum f T) := Iff.rfl

/-- Given `g : ∀ i : I, N ⟶ X i` in a preadditive category `M` and `T : M`,
`contravariantYonedaSum g T` sends `v : ∀ i : I, X i ⟶ T` to `∑ i : I, g i ≫ v i`. -/
@[expose] def contravariantYonedaSum (g : ∀ i : I, N ⟶ X i) (T : M) :
    (∀ i : I, X i ⟶ T) →+ (N ⟶ T) where
  toFun v := ∑ i : I, g i ≫ v i
  map_zero' := by simp
  map_add' u v := by simp [Preadditive.comp_add, Finset.sum_add_distrib]

/-- Defining formula for `PaperLib.CategoryTheory.contravariantYonedaSum`. -/
theorem contravariantYonedaSum_def (g : ∀ i : I, N ⟶ X i) (T : M) :
    contravariantYonedaSum g T =
      { toFun := fun v ↦ ∑ i : I, g i ≫ v i, map_zero' := by simp,
        map_add' := fun u v ↦ by simp [Preadditive.comp_add, Finset.sum_add_distrib] } := rfl

/-- Evaluation of `PaperLib.CategoryTheory.contravariantYonedaSum` on a tuple of morphisms `v`. -/
@[simp, grind =] theorem contravariantYonedaSum_apply (g : ∀ i : I, N ⟶ X i) (T : M)
    (v : ∀ i : I, X i ⟶ T) : contravariantYonedaSum g T v = ∑ i : I, g i ≫ v i := rfl

private theorem contravariantYonedaSum_piSingle [DecidableEq I] (g : ∀ i : I, N ⟶ X i) (T : M)
    (i : I) (h : X i ⟶ T) : contravariantYonedaSum g T (Pi.single i h) = g i ≫ h := by
  rw [contravariantYonedaSum_apply, Finset.sum_eq_single i (fun j _ hij ↦ by
    rw [Pi.single_eq_of_ne hij, Limits.comp_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- A family `g : ∀ i : I, N ⟶ X i` induces a universal contravariant Yoneda decomposition of `N`
if `contravariantYonedaSum g T` is bijective for every test object `T : M`. -/
@[expose] def IsContravariantYonedaDecomp (g : ∀ i : I, N ⟶ X i) : Prop :=
  ∀ T : M, Function.Bijective (contravariantYonedaSum g T)

/-- Defining formula for `PaperLib.CategoryTheory.IsContravariantYonedaDecomp`. -/
theorem isContravariantYonedaDecomp_def (g : ∀ i : I, N ⟶ X i) :
    IsContravariantYonedaDecomp g = ∀ T : M, Function.Bijective (contravariantYonedaSum g T) := rfl

/-- Characterization of `IsContravariantYonedaDecomp g` as bijectivity of
`contravariantYonedaSum g T` for every test object `T`. -/
@[grind =] theorem isContravariantYonedaDecomp_iff (g : ∀ i : I, N ⟶ X i) :
    IsContravariantYonedaDecomp g ↔
      ∀ T : M, Function.Bijective (contravariantYonedaSum g T) := Iff.rfl

/-- Families `ι : ∀ i : I, X i ⟶ N` and `π : ∀ i : I, N ⟶ X i` form a split biproduct system on `N`
when `ι i ≫ π i = 𝟙 (X i)`, `ι i ≫ π j = 0` (`i ≠ j`), and `∑ i : I, π i ≫ ι i = 𝟙 N`. -/
@[expose] def IsSplitBiproductDecomp (ι : ∀ i : I, X i ⟶ N) (π : ∀ i : I, N ⟶ X i) : Prop :=
  (∀ i, ι i ≫ π i = 𝟙 (X i)) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 N

/-- Defining formula for `PaperLib.CategoryTheory.IsSplitBiproductDecomp`. -/
theorem isSplitBiproductDecomp_def (ι : ∀ i : I, X i ⟶ N) (π : ∀ i : I, N ⟶ X i) :
    IsSplitBiproductDecomp ι π = ((∀ i, ι i ≫ π i = 𝟙 (X i)) ∧
      (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 N) := rfl

/-- Characterization of `IsSplitBiproductDecomp ι π` by Kronecker and completeness identities. -/
@[grind =] theorem isSplitBiproductDecomp_iff (ι : ∀ i : I, X i ⟶ N) (π : ∀ i : I, N ⟶ X i) :
    IsSplitBiproductDecomp ι π ↔ (∀ i, ι i ≫ π i = 𝟙 (X i)) ∧
      (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧ ∑ i, π i ≫ ι i = 𝟙 N := Iff.rfl

namespace IsSplitBiproductDecomp

variable {ι : ∀ i : I, X i ⟶ N} {π : ∀ i : I, N ⟶ X i}

/-- Diagonal retraction relation `ι i ≫ π i = 𝟙 (X i)` of a split biproduct system. -/
@[reassoc] theorem comp_self (h : IsSplitBiproductDecomp ι π) (i : I) : ι i ≫ π i = 𝟙 (X i) := h.1 i

/-- Off-diagonal orthogonality `ι i ≫ π j = 0` (`i ≠ j`) of a split biproduct system. -/
@[reassoc] theorem comp_of_ne (h : IsSplitBiproductDecomp ι π) {i j : I} (hij : i ≠ j) :
    ι i ≫ π j = 0 := h.2.1 i j hij

/-- Total identity decomposition `∑ i : I, π i ≫ ι i = 𝟙 N` of a split biproduct system. -/
theorem sum_comp (h : IsSplitBiproductDecomp ι π) : ∑ i : I, π i ≫ ι i = 𝟙 N := h.2.2

/-- Additive functors preserve split biproduct systems. -/
theorem map {D : Type*} [Category* D] [Preadditive D] (h : IsSplitBiproductDecomp ι π)
    (F : M ⥤ D) [F.Additive] :
    IsSplitBiproductDecomp (fun i ↦ F.map (ι i)) (fun i ↦ F.map (π i)) := by
  refine ⟨fun i ↦ by rw [← F.map_comp, h.comp_self, F.map_id],
    fun i j hij ↦ by rw [← F.map_comp, h.comp_of_ne hij, F.map_zero], ?_⟩
  simp_rw [← F.map_comp]; rw [← F.map_sum, h.sum_comp, F.map_id]

/-- Transporting a split biproduct system along an ambient isomorphism `e : N ≅ N'`. -/
theorem ofIso {N' : M} (h : IsSplitBiproductDecomp ι π) (e : N ≅ N') :
    IsSplitBiproductDecomp (fun i ↦ ι i ≫ e.hom) (fun i ↦ e.inv ≫ π i) := by
  refine ⟨fun i ↦ by simp [h.comp_self], fun i j hij ↦ by simp [h.comp_of_ne hij], ?_⟩
  calc
    ∑ i : I, (e.inv ≫ π i) ≫ (ι i ≫ e.hom) = e.inv ≫ (∑ i : I, π i ≫ ι i) ≫ e.hom := by
      simp [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 N' := by rw [h.sum_comp, Category.id_comp, e.inv_hom_id]

/-- In a split biproduct system, `π` is uniquely determined by `ι`. -/
theorem proj_unique {π' : ∀ i : I, N ⟶ X i} (h : IsSplitBiproductDecomp ι π)
    (h' : IsSplitBiproductDecomp ι π') : π = π' := by
  funext j
  calc
    π j = (∑ i : I, π' i ≫ ι i) ≫ π j := by rw [h'.sum_comp, Category.id_comp]
    _ = ∑ i : I, π' i ≫ (ι i ≫ π j) := by simp [Preadditive.sum_comp, Category.assoc]
    _ = π' j ≫ (ι j ≫ π j) := Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [h.comp_of_ne hij, Limits.comp_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
    _ = π' j := by rw [h.comp_self, Category.comp_id]

/-- In a split biproduct system, `ι` is uniquely determined by `π`. -/
theorem incl_unique {ι' : ∀ i : I, X i ⟶ N} (h : IsSplitBiproductDecomp ι π)
    (h' : IsSplitBiproductDecomp ι' π) : ι = ι' := by
  funext j
  calc
    ι j = ι j ≫ ∑ i : I, π i ≫ ι' i := by rw [h'.sum_comp, Category.comp_id]
    _ = ∑ i : I, (ι j ≫ π i) ≫ ι' i := by simp [Preadditive.comp_sum, Category.assoc]
    _ = (ι j ≫ π j) ≫ ι' j := Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [h.comp_of_ne hij.symm, Limits.zero_comp])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
    _ = ι' j := by rw [h.comp_self, Category.id_comp]

/-- Canonical biproduct inclusions and projections form a split biproduct system on `⨁ X`. -/
protected theorem biproduct [HasBiproduct X] :
    IsSplitBiproductDecomp (Limits.biproduct.ι X) (Limits.biproduct.π X) :=
  ⟨Limits.biproduct.ι_π_self X, fun _ _ hij ↦ Limits.biproduct.ι_π_ne X hij,
    Limits.biproduct.total⟩

end IsSplitBiproductDecomp

end YonedaAndSplit

section Projectors

/-- A finite family `p : I → (N ⟶ N)` in a preadditive category `M` is a complete mutually
orthogonal projector family if `p i ≫ p i = p i`, `p i ≫ p j = 0` (`i ≠ j`), and
`∑ i, p i = 𝟙 N`. -/
@[expose] def IsCompleteOrthogonalProjectors {N : M} (p : I → (N ⟶ N)) : Prop :=
  (∀ i : I, p i ≫ p i = p i) ∧ (∀ i j : I, i ≠ j → p i ≫ p j = 0) ∧ ∑ i : I, p i = 𝟙 N

/-- Defining formula for `PaperLib.CategoryTheory.IsCompleteOrthogonalProjectors`. -/
theorem isCompleteOrthogonalProjectors_def {N : M} (p : I → (N ⟶ N)) :
    IsCompleteOrthogonalProjectors p = ((∀ i, p i ≫ p i = p i) ∧
      (∀ i j, i ≠ j → p i ≫ p j = 0) ∧ ∑ i, p i = 𝟙 N) := rfl

/-- Characterization of `IsCompleteOrthogonalProjectors p` by idempotency, orthogonality, and
completeness. -/
@[grind =] theorem isCompleteOrthogonalProjectors_iff {N : M} (p : I → (N ⟶ N)) :
    IsCompleteOrthogonalProjectors p ↔ (∀ i, p i ≫ p i = p i) ∧
      (∀ i j, i ≠ j → p i ≫ p j = 0) ∧ ∑ i, p i = 𝟙 N := Iff.rfl

namespace IsCompleteOrthogonalProjectors

variable {N : M} {p : I → (N ⟶ N)}

/-- Idempotence `p i ≫ p i = p i` of each member of a complete orthogonal projector family. -/
@[reassoc] theorem idem (hp : IsCompleteOrthogonalProjectors p) (i : I) : p i ≫ p i = p i := hp.1 i

/-- Pairwise orthogonality `p i ≫ p j = 0` (`i ≠ j`) in a complete orthogonal projector family. -/
@[reassoc] theorem comp_of_ne (hp : IsCompleteOrthogonalProjectors p) {i j : I} (hij : i ≠ j) :
    p i ≫ p j = 0 := hp.2.1 i j hij

/-- Completeness `∑ i : I, p i = 𝟙 N` of a complete orthogonal projector family. -/
theorem sum_eq_id (hp : IsCompleteOrthogonalProjectors p) : ∑ i : I, p i = 𝟙 N := hp.2.2

/-- Additive functors preserve complete mutually orthogonal projector families. -/
theorem map {D : Type*} [Category* D] [Preadditive D] (hp : IsCompleteOrthogonalProjectors p)
    (F : M ⥤ D) [F.Additive] : IsCompleteOrthogonalProjectors (fun i ↦ F.map (p i)) :=
  ⟨fun i ↦ by rw [← F.map_comp, hp.idem],
    fun i j hij ↦ by rw [← F.map_comp, hp.comp_of_ne hij, F.map_zero],
    by rw [← F.map_sum, hp.sum_eq_id, F.map_id]⟩

end IsCompleteOrthogonalProjectors

end Projectors

/-! ### 3. Manin's Yoneda direct-sum decomposition principle -/

section ManinDirectSum

variable {X : I → M} {N : M}

namespace IsSplitBiproductDecomp

variable {ι : ∀ i : I, X i ⟶ N} {π : ∀ i : I, N ⟶ X i}

/-- A split biproduct system `(ι, π)` upgrades `covariantYonedaSum ι T` to an explicit additive
equivalence `(∀ i : I, T ⟶ X i) ≃+ (T ⟶ N)` with inverse `g ↦ fun i ↦ g ≫ π i`. -/
@[expose] def covariantHomAddEquiv (h : IsSplitBiproductDecomp ι π) (T : M) :
    (∀ i : I, T ⟶ X i) ≃+ (T ⟶ N) where
  __ := covariantYonedaSum ι T
  invFun g i := g ≫ π i
  left_inv u := by
    funext j
    simp only [AddMonoidHom.toFun_eq_coe, covariantYonedaSum_apply, Preadditive.sum_comp,
      Category.assoc]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [h.comp_of_ne hij, Limits.comp_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), h.comp_self, Category.comp_id]
  right_inv g := by
    simp only [AddMonoidHom.toFun_eq_coe, covariantYonedaSum_apply, Category.assoc,
      ← Preadditive.comp_sum, h.sum_comp, Category.comp_id]

/-- Defining formula for `IsSplitBiproductDecomp.covariantHomAddEquiv`. -/
theorem covariantHomAddEquiv_def (h : IsSplitBiproductDecomp ι π) (T : M) :
    h.covariantHomAddEquiv T =
      { covariantYonedaSum ι T with
        invFun := fun g i ↦ g ≫ π i
        left_inv := (h.covariantHomAddEquiv T).left_inv
        right_inv := (h.covariantHomAddEquiv T).right_inv } := rfl

/-- Forward evaluation of `IsSplitBiproductDecomp.covariantHomAddEquiv`. -/
@[simp, grind =] theorem covariantHomAddEquiv_apply (h : IsSplitBiproductDecomp ι π) (T : M)
    (u : ∀ i : I, T ⟶ X i) : h.covariantHomAddEquiv T u = ∑ i : I, u i ≫ ι i := rfl

/-- Inverse evaluation of `IsSplitBiproductDecomp.covariantHomAddEquiv`. -/
@[simp, grind =] theorem covariantHomAddEquiv_symm_apply (h : IsSplitBiproductDecomp ι π) (T : M)
    (g : T ⟶ N) (i : I) : (h.covariantHomAddEquiv T).symm g i = g ≫ π i := rfl

/-- Every split biproduct system `(ι, π)` induces a universal covariant Yoneda decomposition. -/
theorem isCovariantYonedaDecomp (h : IsSplitBiproductDecomp ι π) : IsCovariantYonedaDecomp ι :=
  fun T ↦ (h.covariantHomAddEquiv T).bijective

/-- A split biproduct system `(ι, π)` upgrades `contravariantYonedaSum π T` to an explicit additive
equivalence `(∀ i : I, X i ⟶ T) ≃+ (N ⟶ T)` with inverse `g ↦ fun i ↦ ι i ≫ g`. -/
@[expose] def contravariantHomAddEquiv (h : IsSplitBiproductDecomp ι π) (T : M) :
    (∀ i : I, X i ⟶ T) ≃+ (N ⟶ T) where
  __ := contravariantYonedaSum π T
  invFun g i := ι i ≫ g
  left_inv v := by
    funext j
    simp only [AddMonoidHom.toFun_eq_coe, contravariantYonedaSum_apply, Preadditive.comp_sum,
      ← Category.assoc]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [h.comp_of_ne hij.symm, Limits.zero_comp])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), h.comp_self, Category.id_comp]
  right_inv g := by
    simp only [AddMonoidHom.toFun_eq_coe, contravariantYonedaSum_apply, ← Category.assoc,
      ← Preadditive.sum_comp, h.sum_comp, Category.id_comp]

/-- Defining formula for `IsSplitBiproductDecomp.contravariantHomAddEquiv`. -/
theorem contravariantHomAddEquiv_def (h : IsSplitBiproductDecomp ι π) (T : M) :
    h.contravariantHomAddEquiv T =
      { contravariantYonedaSum π T with
        invFun := fun g i ↦ ι i ≫ g
        left_inv := (h.contravariantHomAddEquiv T).left_inv
        right_inv := (h.contravariantHomAddEquiv T).right_inv } := rfl

/-- Forward evaluation of `IsSplitBiproductDecomp.contravariantHomAddEquiv`. -/
@[simp, grind =] theorem contravariantHomAddEquiv_apply (h : IsSplitBiproductDecomp ι π) (T : M)
    (v : ∀ i : I, X i ⟶ T) : h.contravariantHomAddEquiv T v = ∑ i : I, π i ≫ v i := rfl

/-- Inverse evaluation of `IsSplitBiproductDecomp.contravariantHomAddEquiv`. -/
@[simp, grind =] theorem contravariantHomAddEquiv_symm_apply (h : IsSplitBiproductDecomp ι π)
    (T : M) (g : N ⟶ T) (i : I) : (h.contravariantHomAddEquiv T).symm g i = ι i ≫ g := rfl

/-- Every split biproduct system `(ι, π)` induces a universal contravariant Yoneda decomposition. -/
theorem isContravariantYonedaDecomp (h : IsSplitBiproductDecomp ι π) :
    IsContravariantYonedaDecomp π := fun T ↦ (h.contravariantHomAddEquiv T).bijective

/-- The `Bicone X` with vertex `N`, inclusions `ι`, and projections `π` of a split biproduct. -/
@[expose, simps] def bicone (h : IsSplitBiproductDecomp ι π) : Bicone X where
  pt := N; π := π; ι := ι
  ι_π i j := by
    split_ifs with hij
    · subst hij; simpa using h.comp_self i
    · exact h.comp_of_ne hij

/-- Defining formula for `IsSplitBiproductDecomp.bicone`. -/
theorem bicone_def (h : IsSplitBiproductDecomp ι π) :
    h.bicone = { pt := N, π := π, ι := ι, ι_π := h.bicone.ι_π } := rfl

/-- The bicone of a split biproduct system in a preadditive category is a bilimit bicone. -/
def isBilimit (h : IsSplitBiproductDecomp ι π) : h.bicone.IsBilimit :=
  Limits.isBilimitOfTotal h.bicone h.sum_comp

/-- Existence of a split biproduct system on `N` with summands `X` yields `HasBiproduct X`. -/
theorem hasBiproduct (h : IsSplitBiproductDecomp ι π) : HasBiproduct X :=
  Limits.hasBiproduct_of_total h.bicone h.sum_comp

/-- When `HasBiproduct X` holds, a split biproduct system `(ι, π)` induces the canonical
isomorphism `⨁ X ≅ N` with forward map `biproduct.desc ι` and inverse `biproduct.lift π`. -/
@[expose] noncomputable def biproductIso [HasBiproduct X] (h : IsSplitBiproductDecomp ι π) :
    ⨁ X ≅ N where
  hom := biproduct.desc ι
  inv := biproduct.lift π
  hom_inv_id := by
    ext j i
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    obtain rfl | hji := eq_or_ne j i
    · rw [h.comp_self, biproduct.ι_π_self]
    · rw [h.comp_of_ne hji.symm, biproduct.ι_π_ne _ hji.symm]
  inv_hom_id := by rw [biproduct.lift_desc, h.sum_comp]

/-- Defining formula for `IsSplitBiproductDecomp.biproductIso`. -/
theorem biproductIso_def [HasBiproduct X] (h : IsSplitBiproductDecomp ι π) :
    h.biproductIso =
      { hom := biproduct.desc ι, inv := biproduct.lift π,
        hom_inv_id := h.biproductIso.hom_inv_id, inv_hom_id := h.biproductIso.inv_hom_id } := rfl

/-- Forward morphism of `IsSplitBiproductDecomp.biproductIso` is `biproduct.desc ι`. -/
@[simp, grind =] theorem biproductIso_hom [HasBiproduct X] (h : IsSplitBiproductDecomp ι π) :
    h.biproductIso.hom = biproduct.desc ι := rfl

/-- Inverse morphism of `IsSplitBiproductDecomp.biproductIso` is `biproduct.lift π`. -/
@[simp, grind =] theorem biproductIso_inv [HasBiproduct X] (h : IsSplitBiproductDecomp ι π) :
    h.biproductIso.inv = biproduct.lift π := rfl

end IsSplitBiproductDecomp

/-- Canonical projection family `π : ∀ i : I, N ⟶ X i` extracted from `hι : IsCovariantYonedaDecomp`
as the preimage of `𝟙 N` at `T = N`. -/
noncomputable def IsCovariantYonedaDecomp.proj {ι : ∀ i : I, X i ⟶ N}
    (hι : IsCovariantYonedaDecomp ι) : ∀ i : I, N ⟶ X i :=
  Classical.choose ((hι N).2 (𝟙 N))

/-- If `hι : IsCovariantYonedaDecomp ι`, then `(ι, hι.proj)` is a split biproduct system on `N`. -/
theorem IsCovariantYonedaDecomp.proj_spec {ι : ∀ i : I, X i ⟶ N}
    (hι : IsCovariantYonedaDecomp ι) : IsSplitBiproductDecomp ι hι.proj := by
  classical
  have hsum : ∑ i : I, hι.proj i ≫ ι i = 𝟙 N := Classical.choose_spec ((hι N).2 (𝟙 N))
  have hkr : ∀ i : I, (fun j ↦ ι i ≫ hι.proj j) = Pi.single i (𝟙 (X i)) := fun i ↦
    (hι (X i)).1 (by
      rw [covariantYonedaSum_piSingle, Category.id_comp, covariantYonedaSum_apply]
      simp only [Category.assoc, ← Preadditive.comp_sum, hsum, Category.comp_id])
  exact ⟨fun i ↦ by simpa using congr_fun (hkr i) i,
    fun i j hij ↦ by simpa [Pi.single_eq_of_ne hij.symm] using congr_fun (hkr i) j, hsum⟩

/-- Any split biproduct complement `π` to `ι` coincides with `hι.proj`. -/
theorem IsCovariantYonedaDecomp.proj_eq_of_isSplitBiproductDecomp {ι : ∀ i : I, X i ⟶ N}
    (hι : IsCovariantYonedaDecomp ι) {π : ∀ i : I, N ⟶ X i}
    (hπ : IsSplitBiproductDecomp ι π) : π = hι.proj := hπ.proj_unique hι.proj_spec

/-- Manin's covariant direct-sum decomposition criterion: `ι` induces a universal covariant Yoneda
decomposition of `N` if and only if `ι` extends to a split biproduct system `(ι, π)` on `N`. -/
theorem isCovariantYonedaDecomp_iff_exists_isSplitBiproductDecomp (ι : ∀ i : I, X i ⟶ N) :
    IsCovariantYonedaDecomp ι ↔ ∃ π : ∀ i : I, N ⟶ X i, IsSplitBiproductDecomp ι π :=
  ⟨fun hι ↦ ⟨hι.proj, hι.proj_spec⟩, fun ⟨_, h⟩ ↦ h.isCovariantYonedaDecomp⟩

/-- When `ι` induces a universal covariant Yoneda decomposition of `N`, there exists a unique
projection family `π` making `(ι, π)` a split biproduct system on `N`. -/
theorem existsUnique_isSplitBiproductDecomp_of_isCovariantYonedaDecomp {ι : ∀ i : I, X i ⟶ N}
    (hι : IsCovariantYonedaDecomp ι) : ∃! π : ∀ i : I, N ⟶ X i, IsSplitBiproductDecomp ι π :=
  ⟨hι.proj, hι.proj_spec, fun _ hπ ↦ hι.proj_eq_of_isSplitBiproductDecomp hπ⟩

/-- When `⨁ X` exists in `M`, `ι : ∀ i : I, X i ⟶ N` induces a universal covariant Yoneda
decomposition of `N` if and only if `biproduct.desc ι : ⨁ X ⟶ N` is an isomorphism. -/
theorem isCovariantYonedaDecomp_iff_isIso_biproduct_desc [HasBiproduct X] (ι : ∀ i : I, X i ⟶ N) :
    IsCovariantYonedaDecomp ι ↔ IsIso (biproduct.desc ι) := by
  refine ⟨fun hι ↦ hι.proj_spec.biproductIso.isIso_hom, fun _ ↦ ?_⟩
  have hsplit := (IsSplitBiproductDecomp.biproduct (X := X)).ofIso (asIso (biproduct.desc ι))
  simp only [asIso_hom, biproduct.ι_desc] at hsplit
  exact hsplit.isCovariantYonedaDecomp

/-- Canonical inclusion family `ι : ∀ i : I, X i ⟶ N` extracted from
`hπ : IsContravariantYonedaDecomp π` as the preimage of `𝟙 N` at `T = N`. -/
noncomputable def IsContravariantYonedaDecomp.incl {π : ∀ i : I, N ⟶ X i}
    (hπ : IsContravariantYonedaDecomp π) : ∀ i : I, X i ⟶ N :=
  Classical.choose ((hπ N).2 (𝟙 N))

/-- If `hπ : IsContravariantYonedaDecomp π`, then `(hπ.incl, π)` is a split biproduct system. -/
theorem IsContravariantYonedaDecomp.incl_spec {π : ∀ i : I, N ⟶ X i}
    (hπ : IsContravariantYonedaDecomp π) : IsSplitBiproductDecomp hπ.incl π := by
  classical
  have hsum : ∑ i : I, π i ≫ hπ.incl i = 𝟙 N := Classical.choose_spec ((hπ N).2 (𝟙 N))
  have hkr : ∀ j : I, (fun i ↦ hπ.incl i ≫ π j) = Pi.single j (𝟙 (X j)) := fun j ↦
    (hπ (X j)).1 (by
      rw [contravariantYonedaSum_piSingle, Category.comp_id, contravariantYonedaSum_apply]
      simp only [← Category.assoc, ← Preadditive.sum_comp, hsum, Category.id_comp])
  exact ⟨fun i ↦ by simpa using congr_fun (hkr i) i,
    fun i j hij ↦ by simpa [Pi.single_eq_of_ne hij] using congr_fun (hkr j) i, hsum⟩

/-- Any split biproduct inclusion family `ι` complementary to `π` coincides with `hπ.incl`. -/
theorem IsContravariantYonedaDecomp.incl_eq_of_isSplitBiproductDecomp {π : ∀ i : I, N ⟶ X i}
    (hπ : IsContravariantYonedaDecomp π) {ι : ∀ i : I, X i ⟶ N}
    (hι : IsSplitBiproductDecomp ι π) : ι = hπ.incl := hι.incl_unique hπ.incl_spec

/-- Dual contravariant direct-sum decomposition criterion: `π` induces a universal contravariant
Yoneda decomposition of `N` if and only if `π` extends to a split biproduct system `(ι, π)`. -/
theorem isContravariantYonedaDecomp_iff_exists_isSplitBiproductDecomp (π : ∀ i : I, N ⟶ X i) :
    IsContravariantYonedaDecomp π ↔ ∃ ι : ∀ i : I, X i ⟶ N, IsSplitBiproductDecomp ι π :=
  ⟨fun hπ ↦ ⟨hπ.incl, hπ.incl_spec⟩, fun ⟨_, h⟩ ↦ h.isContravariantYonedaDecomp⟩

/-- When `π` induces a universal contravariant Yoneda decomposition of `N`, there exists a unique
inclusion family `ι` making `(ι, π)` a split biproduct system on `N`. -/
theorem existsUnique_isSplitBiproductDecomp_of_isContravariantYonedaDecomp {π : ∀ i : I, N ⟶ X i}
    (hπ : IsContravariantYonedaDecomp π) : ∃! ι : ∀ i : I, X i ⟶ N, IsSplitBiproductDecomp ι π :=
  ⟨hπ.incl, hπ.incl_spec, fun _ hι ↦ hπ.incl_eq_of_isSplitBiproductDecomp hι⟩

/-- When `⨁ X` exists in `M`, `π : ∀ i : I, N ⟶ X i` induces a universal contravariant Yoneda
decomposition of `N` if and only if `biproduct.lift π : N ⟶ ⨁ X` is an isomorphism. -/
theorem isContravariantYonedaDecomp_iff_isIso_biproduct_lift [HasBiproduct X]
    (π : ∀ i : I, N ⟶ X i) : IsContravariantYonedaDecomp π ↔ IsIso (biproduct.lift π) := by
  refine ⟨fun hπ ↦ hπ.incl_spec.biproductIso.isIso_inv, fun _ ↦ ?_⟩
  have hsplit :=
    (IsSplitBiproductDecomp.biproduct (X := X)).ofIso (asIso (biproduct.lift π)).symm
  simp only [Iso.symm_inv, asIso_hom, biproduct.lift_π] at hsplit
  exact hsplit.isContravariantYonedaDecomp

end ManinDirectSum

/-! ### 4. Karoubi envelope projector decompositions -/

section KaroubiBridge

variable {X : M} {p : I → (X ⟶ X)}

/-- Formal direct factor `(X, p i)` in `Karoubi M` cut out by `hp`. -/
@[expose] def karoubiProjectorSummand (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    Idempotents.Karoubi M := ⟨X, p i, hp.idem i⟩

/-- Defining formula for `PaperLib.CategoryTheory.karoubiProjectorSummand`. -/
theorem karoubiProjectorSummand_def (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    karoubiProjectorSummand hp i = { X := X, p := p i, idem := hp.idem i } := rfl

/-- Underlying object of `karoubiProjectorSummand hp i`. -/
@[simp, grind =] theorem karoubiProjectorSummand_X (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    (karoubiProjectorSummand hp i).X = X := rfl

/-- Defining idempotent of `karoubiProjectorSummand hp i`. -/
@[simp, grind =] theorem karoubiProjectorSummand_p (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    (karoubiProjectorSummand hp i).p = p i := rfl

/-- Canonical inclusion `(X, p i) ⟶ (toKaroubi M).obj X` in `Karoubi M` given by `p i`. -/
@[expose] def karoubiProjectorInl (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    karoubiProjectorSummand hp i ⟶ (Idempotents.toKaroubi M).obj X :=
  ⟨p i, by simp [hp.idem i]⟩

/-- Defining formula for `PaperLib.CategoryTheory.karoubiProjectorInl`. -/
theorem karoubiProjectorInl_def (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    karoubiProjectorInl hp i = ⟨p i, by simp [hp.idem i]⟩ := rfl

/-- Underlying morphism of `karoubiProjectorInl hp i`. -/
@[simp, grind =] theorem karoubiProjectorInl_f (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    (karoubiProjectorInl hp i).f = p i := rfl

/-- Canonical projection `(toKaroubi M).obj X ⟶ (X, p i)` in `Karoubi M` given by `p i`. -/
@[expose] def karoubiProjectorFst (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    (Idempotents.toKaroubi M).obj X ⟶ karoubiProjectorSummand hp i :=
  ⟨p i, by simp [hp.idem i]⟩

/-- Defining formula for `PaperLib.CategoryTheory.karoubiProjectorFst`. -/
theorem karoubiProjectorFst_def (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    karoubiProjectorFst hp i = ⟨p i, by simp [hp.idem i]⟩ := rfl

/-- Underlying morphism of `karoubiProjectorFst hp i`. -/
@[simp, grind =] theorem karoubiProjectorFst_f (hp : IsCompleteOrthogonalProjectors p) (i : I) :
    (karoubiProjectorFst hp i).f = p i := rfl

/-- Every complete mutually orthogonal projector family `p` on `X : M` determines a split biproduct
system between `(X, p i)` and `(toKaroubi M).obj X` in `Karoubi M`. -/
theorem isSplitBiproductDecomp_karoubiProjector (hp : IsCompleteOrthogonalProjectors p) :
    IsSplitBiproductDecomp (karoubiProjectorInl hp) (karoubiProjectorFst hp) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · ext; simp [hp.idem i]
  · exact Idempotents.Karoubi.hom_ext _ _ (hp.comp_of_ne hij)
  · ext; simp [Idempotents.Karoubi.sum_hom, hp.idem, hp.sum_eq_id]

/-- Unconditional existence of `⨁ (karoubiProjectorSummand hp)` in `Karoubi M` for any complete
mutually orthogonal projector family `hp`, without assuming finite biproducts in `M`. -/
theorem hasBiproduct_karoubiProjectorSummand (hp : IsCompleteOrthogonalProjectors p) :
    HasBiproduct (karoubiProjectorSummand hp) :=
  (isSplitBiproductDecomp_karoubiProjector hp).hasBiproduct

/-- Typeclass instance registering `hasBiproduct_karoubiProjectorSummand` in `Karoubi M`. -/
@[expose] instance instHasBiproductKaroubiProjectorSummand
    (hp : IsCompleteOrthogonalProjectors p) :
    HasBiproduct (karoubiProjectorSummand hp) := hasBiproduct_karoubiProjectorSummand hp

/-- Canonical isomorphism `⨁ i, (X, p i) ≅ (toKaroubi M).obj X` in `Karoubi M` associated to any
complete mutually orthogonal projector family `hp : IsCompleteOrthogonalProjectors p`. -/
@[expose] noncomputable def karoubiCompleteProjectorIso (hp : IsCompleteOrthogonalProjectors p) :
    ⨁ karoubiProjectorSummand hp ≅ (Idempotents.toKaroubi M).obj X :=
  (isSplitBiproductDecomp_karoubiProjector hp).biproductIso

/-- Defining formula for `PaperLib.CategoryTheory.karoubiCompleteProjectorIso`. -/
theorem karoubiCompleteProjectorIso_def (hp : IsCompleteOrthogonalProjectors p) :
    karoubiCompleteProjectorIso hp =
      (isSplitBiproductDecomp_karoubiProjector hp).biproductIso := rfl

/-- Forward morphism of `karoubiCompleteProjectorIso hp`. -/
@[simp, grind =] theorem karoubiCompleteProjectorIso_hom (hp : IsCompleteOrthogonalProjectors p) :
    (karoubiCompleteProjectorIso hp).hom = biproduct.desc (karoubiProjectorInl hp) := rfl

/-- Inverse morphism of `karoubiCompleteProjectorIso hp`. -/
@[simp, grind =] theorem karoubiCompleteProjectorIso_inv (hp : IsCompleteOrthogonalProjectors p) :
    (karoubiCompleteProjectorIso hp).inv = biproduct.lift (karoubiProjectorFst hp) := rfl

namespace IsSplitBiproductDecomp

variable {X : I → M} {N : M} {ι : ∀ i : I, X i ⟶ N} {π : ∀ i : I, N ⟶ X i}

/-- Each composite `π i ≫ ι i : N ⟶ N` in a split biproduct system is idempotent. -/
theorem projector_idem (h : IsSplitBiproductDecomp ι π) (i : I) :
    (π i ≫ ι i) ≫ (π i ≫ ι i) = π i ≫ ι i := by
  rw [Category.assoc, ← Category.assoc (ι i), h.comp_self, Category.id_comp]

/-- Every split biproduct system `(ι, π)` on `N` determines the complete mutually orthogonal
projector family `fun i ↦ π i ≫ ι i` on `N`. -/
theorem isCompleteOrthogonalProjectors (h : IsSplitBiproductDecomp ι π) :
    IsCompleteOrthogonalProjectors (fun i ↦ π i ≫ ι i) :=
  ⟨h.projector_idem, fun _ _ hij ↦ by
    rw [Category.assoc, ← Category.assoc (ι _), h.comp_of_ne hij, Limits.zero_comp,
      Limits.comp_zero], h.sum_comp⟩

/-- Explicit isomorphism `(N, π i ≫ ι i) ≅ (toKaroubi M).obj (X i)` in `Karoubi M` identifying the
`i`-th Peirce factor of a split biproduct system with `X i`. -/
@[expose] def karoubiSummandIso (h : IsSplitBiproductDecomp ι π) (i : I) :
    (⟨N, π i ≫ ι i, h.projector_idem i⟩ : Idempotents.Karoubi M) ≅
      (Idempotents.toKaroubi M).obj (X i) where
  hom := { f := π i, comm := by simp [Category.assoc, h.comp_self i] }
  inv := { f := ι i, comm := by simp [← Category.assoc, h.comp_self i] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp [h.comp_self i]

/-- Defining formula for `IsSplitBiproductDecomp.karoubiSummandIso`. -/
theorem karoubiSummandIso_def (h : IsSplitBiproductDecomp ι π) (i : I) :
    h.karoubiSummandIso i =
      { hom := ⟨π i, by simp [Category.assoc, h.comp_self i]⟩,
        inv := ⟨ι i, by simp [← Category.assoc, h.comp_self i]⟩,
        hom_inv_id := (h.karoubiSummandIso i).hom_inv_id,
        inv_hom_id := (h.karoubiSummandIso i).inv_hom_id } := rfl

/-- Underlying morphism of `(h.karoubiSummandIso i).hom`. -/
@[simp, grind =] theorem karoubiSummandIso_hom_f (h : IsSplitBiproductDecomp ι π) (i : I) :
    (h.karoubiSummandIso i).hom.f = π i := rfl

/-- Underlying morphism of `(h.karoubiSummandIso i).inv`. -/
@[simp, grind =] theorem karoubiSummandIso_inv_f (h : IsSplitBiproductDecomp ι π) (i : I) :
    (h.karoubiSummandIso i).inv.f = ι i := rfl

end IsSplitBiproductDecomp

end KaroubiBridge

end PreadditiveSystems

/-! ### 5. Monoidal base-change form of Manin's identity principle -/

section RigidMorphism

variable {M : Type*} [Category* M] [MonoidalCategory M]

/-- For `S : M` with `[HasLeftDual S]`, `leftDualUnitHomEquiv S X` is the adjunction bijection
`(S ⟶ X) ≃ (𝟙_ M ⟶ (ᘁS) ⊗ X)` obtained from `ρ_ S` and `tensorLeftHomEquiv`. -/
@[expose] noncomputable def leftDualUnitHomEquiv (S X : M) [HasLeftDual S] :
    (S ⟶ X) ≃ (𝟙_ M ⟶ (ᘁS) ⊗ X) :=
  ((ρ_ S).symm.homCongr (Iso.refl X)).trans (tensorLeftHomEquiv (𝟙_ M) (ᘁS) S X)

/-- Defining formula for `PaperLib.CategoryTheory.leftDualUnitHomEquiv`. -/
theorem leftDualUnitHomEquiv_def (S X : M) [HasLeftDual S] :
    leftDualUnitHomEquiv S X =
      ((ρ_ S).symm.homCongr (Iso.refl X)).trans (tensorLeftHomEquiv (𝟙_ M) (ᘁS) S X) := rfl

/-- Forward evaluation of `PaperLib.CategoryTheory.leftDualUnitHomEquiv`. -/
@[simp, grind =] theorem leftDualUnitHomEquiv_apply (S X : M) [HasLeftDual S] (f : S ⟶ X) :
    leftDualUnitHomEquiv S X f = tensorLeftHomEquiv (𝟙_ M) (ᘁS) S X ((ρ_ S).hom ≫ f) := by
  simp [leftDualUnitHomEquiv]

/-- Inverse evaluation of `PaperLib.CategoryTheory.leftDualUnitHomEquiv`. -/
@[simp, grind =] theorem leftDualUnitHomEquiv_symm_apply (S X : M) [HasLeftDual S]
    (u : 𝟙_ M ⟶ (ᘁS) ⊗ X) : (leftDualUnitHomEquiv S X).symm u =
      (ρ_ S).inv ≫ (tensorLeftHomEquiv (𝟙_ M) (ᘁS) S X).symm u := by
  simp [leftDualUnitHomEquiv]

/-- Naturality of `leftDualUnitHomEquiv` with respect to postcomposition by `φ : X ⟶ Y`. -/
theorem leftDualUnitHomEquiv_comp {S X Y : M} [HasLeftDual S] (f : S ⟶ X) (φ : X ⟶ Y) :
    leftDualUnitHomEquiv S Y (f ≫ φ) = leftDualUnitHomEquiv S X f ≫ ((ᘁS) ◁ φ) := by
  rw [leftDualUnitHomEquiv_apply, leftDualUnitHomEquiv_apply, ← Category.assoc,
    tensorLeftHomEquiv_naturality]

variable [LeftRigidCategory M]

/-- Monoidal unit base-change form of Manin's identity principle: in a left rigid monoidal category
`M`, `φ : X ⟶ Y` is an isomorphism iff postcomposition with `T ◁ φ` on `𝟙_ M ⟶ T ⊗ X` is bijective
for every `T : M`. -/
theorem isIso_iff_forall_unit_whiskerLeft_postcomp_bijective {X Y : M} (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ T : M, Function.Bijective (fun u : 𝟙_ M ⟶ T ⊗ X ↦ u ≫ (T ◁ φ)) := by
  refine ⟨fun _ T ↦ (isIso_iff_forall_postcomp_bijective (T ◁ φ)).mp inferInstance (𝟙_ M),
    fun h ↦ (isIso_iff_forall_postcomp_bijective φ).mpr fun S ↦ ?_⟩
  have hcomp : (leftDualUnitHomEquiv S Y ∘ fun f : S ⟶ X ↦ f ≫ φ) =
      (fun u : 𝟙_ M ⟶ (ᘁS) ⊗ X ↦ u ≫ ((ᘁS) ◁ φ)) ∘ leftDualUnitHomEquiv S X :=
    funext fun f ↦ leftDualUnitHomEquiv_comp f φ
  exact ((leftDualUnitHomEquiv S Y).bijective.of_comp_iff' _).mp
    (hcomp ▸ (h (ᘁS)).comp (leftDualUnitHomEquiv S X).bijective)

/-- Indexed test-family base-change form of Manin's identity principle: given `L : A → M`, `r₀ : A`,
and `e₀ : L r₀ ≅ 𝟙_ M` in a left rigid monoidal category `M`, `φ : X ⟶ Y` is an isomorphism iff
postcomposition with `T ◁ φ` on `L r ⟶ T ⊗ X` is bijective for every `T : M` and `r : A`. -/
theorem isIso_iff_forall_family_whiskerLeft_postcomp_bijective {A : Type*} (L : A → M) (r₀ : A)
    (e₀ : L r₀ ≅ 𝟙_ M) {X Y : M} (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ (T : M) (r : A), Function.Bijective (fun u : L r ⟶ T ⊗ X ↦ u ≫ (T ◁ φ)) := by
  refine ⟨fun _ T r ↦ (isIso_iff_forall_postcomp_bijective (T ◁ φ)).mp inferInstance (L r),
    fun h ↦ (isIso_iff_forall_unit_whiskerLeft_postcomp_bijective φ).mpr fun T ↦ ?_⟩
  let eX : (𝟙_ M ⟶ T ⊗ X) ≃ (L r₀ ⟶ T ⊗ X) := e₀.symm.homCongr (Iso.refl (T ⊗ X))
  let eY : (𝟙_ M ⟶ T ⊗ Y) ≃ (L r₀ ⟶ T ⊗ Y) := e₀.symm.homCongr (Iso.refl (T ⊗ Y))
  have hcomp : (eY ∘ fun u : 𝟙_ M ⟶ T ⊗ X ↦ u ≫ (T ◁ φ)) =
      (fun v : L r₀ ⟶ T ⊗ X ↦ v ≫ (T ◁ φ)) ∘ eX := by funext u; simp [eX, eY]
  exact (eY.bijective.of_comp_iff' _).mp (hcomp ▸ (h T r₀).comp eX.bijective)

/-- Equivalence between the indexed-family and monoidal-unit base-change bijectivity conditions in
a left rigid monoidal category. -/
theorem forall_family_whiskerLeft_postcomp_bijective_iff_unit {A : Type*} (L : A → M) (r₀ : A)
    (e₀ : L r₀ ≅ 𝟙_ M) {X Y : M} (φ : X ⟶ Y) :
    (∀ (T : M) (r : A), Function.Bijective (fun u : L r ⟶ T ⊗ X ↦ u ≫ (T ◁ φ))) ↔
      ∀ T : M, Function.Bijective (fun u : 𝟙_ M ⟶ T ⊗ X ↦ u ≫ (T ◁ φ)) :=
  (isIso_iff_forall_family_whiskerLeft_postcomp_bijective L r₀ e₀ φ).symm.trans
    (isIso_iff_forall_unit_whiskerLeft_postcomp_bijective φ)

end RigidMorphism

section PreadditiveRigidDirectSum

variable {M : Type*} [Category* M] [Preadditive M] [MonoidalCategory M] [MonoidalPreadditive M]

private theorem leftDualUnitHomEquiv_sum {S X : M} [HasLeftDual S] {I : Type*} (s : Finset I)
    (f : I → (S ⟶ X)) :
    leftDualUnitHomEquiv S X (∑ i ∈ s, f i) = ∑ i ∈ s, leftDualUnitHomEquiv S X (f i) :=
  map_sum
    ({ toFun := leftDualUnitHomEquiv S X,
       map_zero' := by simp [leftDualUnitHomEquiv, tensorLeftHomEquiv],
       map_add' := fun _ _ ↦ by
         simp [leftDualUnitHomEquiv, tensorLeftHomEquiv, Preadditive.comp_add] } :
      (S ⟶ X) →+ (𝟙_ M ⟶ (ᘁS) ⊗ X)) f s

variable [LeftRigidCategory M] {I : Type*} [Fintype I] {X : I → M} {N : M}

/-- Monoidal unit base-change direct-sum criterion in a left rigid monoidal preadditive category. -/
theorem isCovariantYonedaDecomp_iff_forall_unit_whiskerLeft_bijective (ι : ∀ i : I, X i ⟶ N) :
    IsCovariantYonedaDecomp ι ↔ ∀ T : M,
      Function.Bijective (fun (u : ∀ i : I, 𝟙_ M ⟶ T ⊗ X i) ↦ ∑ i : I, u i ≫ (T ◁ ι i)) := by
  refine ⟨fun hι T ↦ (hι.proj_spec.map (tensorLeft T)).isCovariantYonedaDecomp (𝟙_ M),
    fun h S ↦ ?_⟩
  let eDom : (∀ i : I, S ⟶ X i) ≃ (∀ i : I, 𝟙_ M ⟶ (ᘁS) ⊗ X i) :=
    Equiv.piCongrRight fun i ↦ leftDualUnitHomEquiv S (X i)
  have hcomp : (leftDualUnitHomEquiv S N ∘ covariantYonedaSum ι S) =
      (fun (u : ∀ i : I, 𝟙_ M ⟶ (ᘁS) ⊗ X i) ↦ ∑ i : I, u i ≫ ((ᘁS) ◁ ι i)) ∘ eDom := by
    funext v
    simp only [Function.comp_apply, covariantYonedaSum_apply, leftDualUnitHomEquiv_sum,
      leftDualUnitHomEquiv_comp, eDom, Equiv.piCongrRight_apply, Pi.map_apply]
  exact ((leftDualUnitHomEquiv S N).bijective.of_comp_iff' _).mp
    (hcomp ▸ (h (ᘁS)).comp eDom.bijective)

/-- Indexed test-family monoidal base-change direct-sum criterion: given `L : A → M` with `r₀ : A`
and `e₀ : L r₀ ≅ 𝟙_ M` in a left rigid monoidal preadditive category, `IsCovariantYonedaDecomp ι`
holds iff `(u_i) ↦ ∑ i, u_i ≫ (T ◁ ι i)` on `∀ i : I, L r ⟶ T ⊗ X i` is bijective for all `T, r`. -/
theorem isCovariantYonedaDecomp_iff_forall_family_whiskerLeft_bijective {A : Type*} (L : A → M)
    (r₀ : A) (e₀ : L r₀ ≅ 𝟙_ M) (ι : ∀ i : I, X i ⟶ N) :
    IsCovariantYonedaDecomp ι ↔ ∀ (T : M) (r : A),
      Function.Bijective (fun (u : ∀ i : I, L r ⟶ T ⊗ X i) ↦ ∑ i : I, u i ≫ (T ◁ ι i)) := by
  refine ⟨fun hι T r ↦ (hι.proj_spec.map (tensorLeft T)).isCovariantYonedaDecomp (L r),
    fun h ↦ (isCovariantYonedaDecomp_iff_forall_unit_whiskerLeft_bijective ι).mpr fun T ↦ ?_⟩
  let eDom : (∀ i : I, 𝟙_ M ⟶ T ⊗ X i) ≃ (∀ i : I, L r₀ ⟶ T ⊗ X i) :=
    Equiv.piCongrRight fun i ↦ e₀.symm.homCongr (Iso.refl (T ⊗ X i))
  let eCod : (𝟙_ M ⟶ T ⊗ N) ≃ (L r₀ ⟶ T ⊗ N) := e₀.symm.homCongr (Iso.refl (T ⊗ N))
  have hcomp : (eCod ∘ fun (u : ∀ i : I, 𝟙_ M ⟶ T ⊗ X i) ↦ ∑ i : I, u i ≫ (T ◁ ι i)) =
      (fun (v : ∀ i : I, L r₀ ⟶ T ⊗ X i) ↦ ∑ i : I, v i ≫ (T ◁ ι i)) ∘ eDom := by
    funext u; simp [eDom, eCod, Preadditive.comp_sum]
  exact (eCod.bijective.of_comp_iff' _).mp (hcomp ▸ (h T r₀).comp eDom.bijective)

/-- When `HasBiproduct X` holds in a left rigid monoidal preadditive category,
`biproduct.desc ι : ⨁ X ⟶ N` is an isomorphism iff `(u_i) ↦ ∑ i, u_i ≫ (T ◁ ι i)` on
`∀ i : I, 𝟙_ M ⟶ T ⊗ X i` is bijective for every `T : M`. -/
theorem isIso_biproduct_desc_iff_forall_unit_whiskerLeft_bijective [HasBiproduct X]
    (ι : ∀ i : I, X i ⟶ N) :
    IsIso (biproduct.desc ι) ↔ ∀ T : M,
      Function.Bijective (fun (u : ∀ i : I, 𝟙_ M ⟶ T ⊗ X i) ↦ ∑ i : I, u i ≫ (T ◁ ι i)) :=
  (isCovariantYonedaDecomp_iff_isIso_biproduct_desc ι).symm.trans
    (isCovariantYonedaDecomp_iff_forall_unit_whiskerLeft_bijective ι)

/-- When `HasBiproduct X` holds in a left rigid monoidal preadditive category and
`e₀ : L r₀ ≅ 𝟙_ M`, `biproduct.desc ι : ⨁ X ⟶ N` is an isomorphism iff
`(u_i) ↦ ∑ i, u_i ≫ (T ◁ ι i)` on `∀ i : I, L r ⟶ T ⊗ X i` is bijective for all `T : M, r : A`. -/
theorem isIso_biproduct_desc_iff_forall_family_whiskerLeft_bijective [HasBiproduct X]
    {A : Type*} (L : A → M) (r₀ : A) (e₀ : L r₀ ≅ 𝟙_ M) (ι : ∀ i : I, X i ⟶ N) :
    IsIso (biproduct.desc ι) ↔ ∀ (T : M) (r : A),
      Function.Bijective (fun (u : ∀ i : I, L r ⟶ T ⊗ X i) ↦ ∑ i : I, u i ≫ (T ◁ ι i)) :=
  (isCovariantYonedaDecomp_iff_isIso_biproduct_desc ι).symm.trans
    (isCovariantYonedaDecomp_iff_forall_family_whiskerLeft_bijective L r₀ e₀ ι)

end PreadditiveRigidDirectSum

/-! ### 6. Domain-authentic positive, negative, and base-change sharpness witnesses -/

section ModuleCatRatWitnesses

/-- Coordinate inclusions of `ℚ` into `ℚ × ℚ` in `ModuleCat ℚ` indexed by `Bool`. -/
@[expose] def ratProdManinIncl (b : Bool) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  cond b (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)) (ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ))

/-- Defining formula for `PaperLib.CategoryTheory.ratProdManinIncl`. -/
theorem ratProdManinIncl_def (b : Bool) : ratProdManinIncl b =
    cond b (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)) (ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ)) := rfl

/-- Evaluation of `ratProdManinIncl` at `true` is the left inclusion `inl`. -/
@[simp, grind =] theorem ratProdManinIncl_true :
    ratProdManinIncl true = ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ) := rfl

/-- Evaluation of `ratProdManinIncl` at `false` is the right inclusion `inr`. -/
@[simp, grind =] theorem ratProdManinIncl_false :
    ratProdManinIncl false = ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ) := rfl

/-- Coordinate projections from `ℚ × ℚ` to `ℚ` in `ModuleCat ℚ` indexed by `Bool`. -/
@[expose] def ratProdManinProj (b : Bool) : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ :=
  cond b (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)) (ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ))

/-- Defining formula for `PaperLib.CategoryTheory.ratProdManinProj`. -/
theorem ratProdManinProj_def (b : Bool) : ratProdManinProj b =
    cond b (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)) (ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)) := rfl

/-- Evaluation of `ratProdManinProj` at `true` is the first projection `fst`. -/
@[simp, grind =] theorem ratProdManinProj_true :
    ratProdManinProj true = ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) := rfl

/-- Evaluation of `ratProdManinProj` at `false` is the second projection `snd`. -/
@[simp, grind =] theorem ratProdManinProj_false :
    ratProdManinProj false = ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ) := rfl

/-- Coordinate idempotent projectors on `ModuleCat.of ℚ (ℚ × ℚ)` indexed by `Bool`. -/
@[expose] def ratProdManinProjector (b : Bool) :
    ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  ratProdManinProj b ≫ ratProdManinIncl b

/-- Defining formula for `PaperLib.CategoryTheory.ratProdManinProjector`. -/
theorem ratProdManinProjector_def :
    ratProdManinProjector = fun b ↦ ratProdManinProj b ≫ ratProdManinIncl b := rfl

/-- Evaluation of `ratProdManinProjector` at `b : Bool`. -/
@[simp, grind =] theorem ratProdManinProjector_apply (b : Bool) :
    ratProdManinProjector b = ratProdManinProj b ≫ ratProdManinIncl b := rfl

/-- Positive witness: `(ratProdManinIncl, ratProdManinProj)` is a split biproduct system on the
nontrivial carrier `ModuleCat.of ℚ (ℚ × ℚ)`. -/
theorem isSplitBiproductDecomp_ratProdManin :
    IsSplitBiproductDecomp ratProdManinIncl ratProdManinProj := by
  refine ⟨fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_, ?_⟩
  · cases b <;> ext <;> rfl
  · cases b₁ <;> cases b₂ <;> first | exact absurd rfl hne | (ext; rfl)
  · rw [Fintype.sum_bool]; ext <;> simp [ratProdManinIncl, ratProdManinProj]

/-- Positive witness: `ratProdManinIncl` induces a universal covariant Yoneda decomposition on
`ModuleCat.of ℚ (ℚ × ℚ)`. -/
theorem isCovariantYonedaDecomp_ratProdManinIncl : IsCovariantYonedaDecomp ratProdManinIncl :=
  isSplitBiproductDecomp_ratProdManin.isCovariantYonedaDecomp

/-- Positive witness: `ratProdManinProj` induces a universal contravariant Yoneda decomposition on
`ModuleCat.of ℚ (ℚ × ℚ)`. -/
theorem isContravariantYonedaDecomp_ratProdManinProj :
    IsContravariantYonedaDecomp ratProdManinProj :=
  isSplitBiproductDecomp_ratProdManin.isContravariantYonedaDecomp

/-- Positive witness: `ratProdManinProjector` is a complete mutually orthogonal projector family on
`ModuleCat.of ℚ (ℚ × ℚ)`. -/
theorem isCompleteOrthogonalProjectors_ratProdManinProjector :
    IsCompleteOrthogonalProjectors ratProdManinProjector :=
  isSplitBiproductDecomp_ratProdManin.isCompleteOrthogonalProjectors

private lemma id_moduleCat_rat_ne_zero :
    (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun (f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) ↦ f.hom (1 : ℚ)) h)

private lemma id_moduleCat_ratProd_ne_zero :
    (𝟙 (ModuleCat.of ℚ (ℚ × ℚ)) :
      ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ)) ≠ 0 := fun h ↦
  one_ne_zero (congrArg
    (fun (f : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ)) ↦ (f.hom (1, 0)).1) h)

/-- Negative witness: the zero inclusion family on `ModuleCat.of ℚ (ℚ × ℚ)` does not form a split
biproduct system with `ratProdManinProj`. -/
theorem not_isSplitBiproductDecomp_ratProdZero :
    ¬ IsSplitBiproductDecomp
      (fun _ : Bool ↦ (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℚ × ℚ))) ratProdManinProj :=
  fun h ↦ id_moduleCat_rat_ne_zero ((Limits.zero_comp).symm.trans (h.comp_self true)).symm

/-- Negative witness: the zero inclusion family into `ModuleCat.of ℚ (ℚ × ℚ)` does not induce a
universal covariant Yoneda decomposition. -/
theorem not_isCovariantYonedaDecomp_ratProdZero :
    ¬ IsCovariantYonedaDecomp (fun _ : Bool ↦ (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℚ × ℚ))) := by
  intro h; obtain ⟨_, hu⟩ := (h (ModuleCat.of ℚ (ℚ × ℚ))).2 (𝟙 _)
  simp only [covariantYonedaSum_apply, Limits.comp_zero, Finset.sum_const_zero] at hu
  exact id_moduleCat_ratProd_ne_zero hu.symm

/-- Negative witness: the zero projection family from `ModuleCat.of ℚ (ℚ × ℚ)` does not induce a
universal contravariant Yoneda decomposition. -/
theorem not_isContravariantYonedaDecomp_ratProdZero :
    ¬ IsContravariantYonedaDecomp
      (fun _ : Bool ↦ (0 : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ)) := by
  intro h; obtain ⟨_, hv⟩ := (h (ModuleCat.of ℚ (ℚ × ℚ))).2 (𝟙 _)
  simp only [contravariantYonedaSum_apply, Limits.zero_comp, Finset.sum_const_zero] at hv
  exact id_moduleCat_ratProd_ne_zero hv.symm

/-- Negative witness: the constant identity family on `ModuleCat.of ℚ (ℚ × ℚ)` indexed by `Bool`
is idempotent in each slot yet fails to be a complete mutually orthogonal projector family. -/
theorem not_isCompleteOrthogonalProjectors_ratProdId :
    ¬ IsCompleteOrthogonalProjectors (fun _ : Bool ↦
      (𝟙 (ModuleCat.of ℚ (ℚ × ℚ)) : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ))) := fun hp ↦
  id_moduleCat_ratProd_ne_zero
    ((Category.comp_id _).symm.trans (hp.comp_of_ne (i := true) (j := false) (by decide)))

end ModuleCatRatWitnesses

section RigidBaseChangeSharpness

private lemma zmod_two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- Sign action `Multiplicative (ZMod 2) →* End V` on any object `V` of a preadditive category,
sending the nontrivial element to `-1`. -/
@[expose] noncomputable def zmodTwoSignEndHom {C : Type*} [Category* C] [Preadditive C] (V : C) :
    Multiplicative (ZMod 2) →* End V where
  toFun g := if g.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' g h := by
    rcases zmod_two_cases g.toAdd with hg | hg <;>
      rcases zmod_two_cases h.toAdd with hh | hh <;>
      simp [toAdd_mul, hg, hh, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Defining formula for `PaperLib.CategoryTheory.zmodTwoSignEndHom`. -/
theorem zmodTwoSignEndHom_def {C : Type*} [Category* C] [Preadditive C] (V : C) :
    zmodTwoSignEndHom V =
      { toFun := fun g ↦ if g.toAdd = 0 then 1 else -1, map_one' := rfl,
        map_mul' := (zmodTwoSignEndHom V).map_mul' } := rfl

/-- Underlying endomorphism of `zmodTwoSignEndHom V g`. -/
@[simp, grind =] theorem zmodTwoSignEndHom_apply_asHom {C : Type*} [Category* C] [Preadditive C]
    (V : C) (g : Multiplicative (ZMod 2)) :
    (zmodTwoSignEndHom V g).asHom = if g.toAdd = 0 then 𝟙 V else -𝟙 V := by
  change (if g.toAdd = 0 then (1 : End V) else -1).asHom = _; split_ifs <;> simp

/-- The nontrivial one-dimensional sign representation of `Multiplicative (ZMod 2)` over `ℚ` in
`FDRep ℚ (Multiplicative (ZMod 2))`, where the generator acts by `-𝟙`. -/
@[expose, simps] noncomputable def zmodTwoSignFDRep : FDRep ℚ (Multiplicative (ZMod 2)) where
  V := 𝟙_ (FGModuleCat ℚ)
  ρ := zmodTwoSignEndHom (𝟙_ (FGModuleCat ℚ))

private lemma unit_fgModuleCat_id_ne_zero :
    (𝟙 (𝟙_ (FGModuleCat ℚ)) : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun (f : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) ↦ f.hom.hom (1 : ℚ)) h)

private lemma neg_id_tensorHom_neg_id {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] (U : C) :
    (-𝟙 U : U ⟶ U) ⊗ₘ (-𝟙 U : U ⟶ U) = 𝟙 (U ⊗ U) := by
  rw [MonoidalCategory.tensorHom_def]
  change (tensorRight U).map (-𝟙 U) ≫ (tensorLeft U).map (-𝟙 U) = 𝟙 (U ⊗ U)
  rw [Functor.map_neg, Functor.map_neg, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    Category.id_comp]; rfl

/-- The zero endomorphism of `zmodTwoSignFDRep` is not an isomorphism. -/
theorem not_isIso_zero_zmodTwoSignFDRep :
    ¬ IsIso (0 : zmodTwoSignFDRep ⟶ zmodTwoSignFDRep) := by
  intro hIso
  have hid := IsIso.hom_inv_id (0 : zmodTwoSignFDRep ⟶ zmodTwoSignFDRep)
  rw [Limits.zero_comp] at hid
  exact unit_fgModuleCat_id_ne_zero (congrArg Action.Hom.hom hid.symm)

/-- Every equivariant morphism from `𝟙_` to `zmodTwoSignFDRep` vanishes over `ℚ`. -/
theorem eq_zero_of_unit_hom_zmodTwoSignFDRep
    (f : 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) ⟶ zmodTwoSignFDRep) : f = 0 := by
  ext1
  have hcomm := f.comm (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [zmodTwoSignFDRep_ρ] at hcomm
  have htwo : (2 : ℚ) • f.hom = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hcomm
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Sharpness of universal base change (trivial test object `T = 𝟙_`): without base-changing over
all `T`, postcomposition with `𝟙_ ◁ (0 : zmodTwoSignFDRep ⟶ zmodTwoSignFDRep)` IS bijective on
invariants `𝟙_ ⟶ 𝟙_ ⊗ zmodTwoSignFDRep`, even though `0` is not an isomorphism. -/
theorem bijective_unit_whiskerLeft_zero_zmodTwoSignFDRep :
    Function.Bijective (fun u : 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) ⟶
        𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) ⊗ zmodTwoSignFDRep ↦
      u ≫ (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) ◁
        (0 : zmodTwoSignFDRep ⟶ zmodTwoSignFDRep))) := by
  let M := FDRep ℚ (Multiplicative (ZMod 2))
  have hzero : ∀ w : 𝟙_ M ⟶ 𝟙_ M ⊗ zmodTwoSignFDRep, w = 0 := fun w ↦ by
    have hw : w ≫ (λ_ zmodTwoSignFDRep).hom = 0 := eq_zero_of_unit_hom_zmodTwoSignFDRep _
    simpa using hw =≫ (λ_ zmodTwoSignFDRep).inv
  exact ⟨fun u₁ u₂ _ ↦ (hzero u₁).trans (hzero u₂).symm,
    fun v ↦ ⟨0, Limits.zero_comp.trans (hzero v).symm⟩⟩

/-- Sharpness of universal base change (sign test object `T = zmodTwoSignFDRep`): base-changing by
`T = zmodTwoSignFDRep` produces a nonzero invariant in `zmodTwoSignFDRep ⊗ zmodTwoSignFDRep` and
detects that `0 : zmodTwoSignFDRep ⟶ zmodTwoSignFDRep` fails postcomposition bijectivity. -/
theorem not_bijective_sign_whiskerLeft_zero_zmodTwoSignFDRep :
    ¬ Function.Bijective (fun u :
      𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) ⟶ zmodTwoSignFDRep ⊗ zmodTwoSignFDRep ↦
      u ≫ (zmodTwoSignFDRep ◁ (0 : zmodTwoSignFDRep ⟶ zmodTwoSignFDRep))) := by
  intro hbij
  let U := 𝟙_ (FGModuleCat ℚ)
  let v : 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) ⟶ zmodTwoSignFDRep ⊗ zmodTwoSignFDRep :=
    { hom := (λ_ U).inv
      comm := fun g ↦ by
        change 𝟙 U ≫ (λ_ U).inv =
          (λ_ U).inv ≫ ((zmodTwoSignEndHom U g).asHom ⊗ₘ (zmodTwoSignEndHom U g).asHom)
        rw [zmodTwoSignEndHom_apply_asHom]
        split_ifs
        · rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
            Category.id_comp, Category.comp_id]
        · rw [neg_id_tensorHom_neg_id, Category.id_comp, Category.comp_id] }
  obtain ⟨u, hu⟩ := hbij.2 v; dsimp only at hu
  rw [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at hu
  have h0 : (0 : U ⟶ U ⊗ U) = (λ_ U).inv := congrArg Action.Hom.hom hu
  have h01 := h0 =≫ (λ_ U).hom; rw [Limits.zero_comp, Iso.inv_hom_id] at h01
  exact unit_fgModuleCat_id_ne_zero h01.symm

end RigidBaseChangeSharpness

end PaperLib.CategoryTheory

