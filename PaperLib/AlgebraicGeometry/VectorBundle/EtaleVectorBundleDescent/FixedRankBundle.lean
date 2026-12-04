module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal

/-!
# Fixed-Rank Vector Bundle Classes, Étale Trivializability, and Free-Bundle Matrix Coordinates

For a scheme $X$ and a rank $r \in \mathbb{N}$, this module develops isomorphism classes of
constant-rank-$r$ finite locally free $\mathcal{O}_X$-modules, finite étale covers and
étale-trivializable vector bundles, pullback and direct-sum functoriality, triviality in rank $0$
and over local rings, the rank-one Picard comparison, and $\Gamma(X, \mathcal{O}_X)$-algebra and
automorphism-group matrix coordinates on free sheaves:

* `PaperLib.AlgebraicGeometry.IsFiniteEtaleCover`: finite étale surjective morphisms of schemes,
  with identity, composition, pullback, and Zariski-local-at-target permanence together with
  `[Nontrivial]` positive and negative witnesses.
* `PaperLib.AlgebraicGeometry.VectorBundleClass`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.pullback`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.directSum`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsEtaleTrivializable`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsEtaleTrivializable`, and
  `PaperLib.AlgebraicGeometry.VectorBundleClass.etaleTrivializableSet`: pointed isomorphism-class
  sets $\mathrm{Vect}_r(X)$, direct sums, and étale trivializability, together with permanence
  under pullback and direct sums.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.instSubsingletonZero`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.instSubsingletonSpecOfIsLocalRing`, and
  `PaperLib.AlgebraicGeometry.VectorBundleClass.rankOneEquivPicard`: triviality in rank $0$ and
  over local rings, and the pullback-compatible identification $\mathrm{Vect}_1(X) \simeq
  \mathrm{Pic}(X)$.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeMatrixHom`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeEndRingEquivMatrix`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeAutMulEquivGL`, and
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackFreeAutHom`: canonical
  matrix coordinates on endomorphisms and automorphisms of $\mathcal{O}_X^{\oplus r}$ and
  compatibility with pullback.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.IsFiniteEtaleCover`: finite étale surjective scheme morphisms.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeEquivIso`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSumIso`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.biprodCongr`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackFreeIso`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackBiprodIso`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeBiprodIso`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isoFreeZero`: direct-sum,
  reindexing, rank-$0$, and pullback comparisons for finite free and fixed-rank sheaves.
* `PaperLib.AlgebraicGeometry.VectorBundleClass`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.pullback`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.directSum`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.pullbackEquiv`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsEtaleTrivializable`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsEtaleTrivializable`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.etaleTrivializableSet`: fixed-rank isomorphism
  classes and étale trivializability.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.rankOneEquivPicard`: rank-one Picard equivalence
  intertwining scheme pullback.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeHomMatrix`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeMatrixHom`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeHomMatrix`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeEndRingEquivMatrix`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeAutMulEquivGL`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackFreeAutHom`: matrix
  coordinates on free bundles and pullback equivariance.

## Main results

* `PaperLib.AlgebraicGeometry.isFiniteEtaleCover_iff`,
  `PaperLib.AlgebraicGeometry.isFiniteEtaleCover_SpecMap_algebraMap_prod`,
  `PaperLib.AlgebraicGeometry.not_isIso_SpecMap_algebraMap_prod`,
  `PaperLib.AlgebraicGeometry.not_isFiniteEtaleCover_SpecMap_fst`: characterization, permanence
  instances, and `[Nontrivial]` witnesses for finite étale covers.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isZero_obj_of_rank_zero`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.instSubsingletonZero`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.nonempty_iso_free_spec_of_isLocalRing`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.instSubsingletonSpecOfIsLocalRing`: triviality in
  rank $0$ and over local rings.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.pullback_id`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.pullback_comp`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.pullback_one`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.pullback_directSum`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.directSum_one_one`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.rankOneEquivPicard_one`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.rankOneEquivPicard_pullback`: functoriality,
  direct-sum calculus, and rank-one Picard comparison.
* `PaperLib.AlgebraicGeometry.VectorBundleClass.isEtaleTrivializable_one`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsEtaleTrivializable.pullback`,
  `PaperLib.AlgebraicGeometry.VectorBundleClass.IsEtaleTrivializable.directSum`: closure of étale
  trivializability under trivial bundles, pullback, and direct sums.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback_map_freeMatrixHom`:
  pullback compatibility for free-bundle matrix coordinates.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.freeAutMulEquivGL_pullbackFreeAutHom`
  establishes equivariance of free-bundle automorphism matrix coordinates under scheme pullback.

## References

* [A. Grothendieck and M. Raynaud, *Revêtements Étales et Groupe Fondamental
  (SGA 1)*][grothendieck_sga1_1971], Lecture Notes in Mathematics **224**, Springer (1971),
  doi:10.1007/bfb0058656.
* [J. S. Milne, *Étale Cohomology*][milne_1980], Princeton Mathematical Series **33**,
  Princeton University Press (1980), doi:10.1515/9781400883981.
* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli_2004], Fundamental Algebraic Geometry, Mathematical Surveys and Monographs
  **123**, AMS (2005), doi:10.48550/arxiv.math/0412512.
* [S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*][bosch_lutkebohmert_raynaud_1990],
  Ergebnisse der Mathematik und ihrer Grenzgebiete **21**, Springer (1990),
  doi:10.1007/978-3-642-51438-8.
* [R. Hartshorne, *Algebraic Geometry*][hartshorne_1977], Graduate Texts in Mathematics **52**,
  Springer (1977), doi:10.1007/978-1-4757-3849-0.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite TopologicalSpace
  Matrix MonoidalCategory
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

universe u v

/-! ### 1. Finite étale covers of schemes and nontrivial witnesses -/

section FiniteEtaleCover

variable {X Y Z S : Scheme.{u}}

/-- A morphism of schemes $\pi : X \to Y$ is a **finite étale cover** if it is finite, étale, and
surjective. -/
class IsFiniteEtaleCover {X Y : Scheme.{u}} (π : X ⟶ Y) : Prop where
  toIsFinite : IsFinite π := by infer_instance
  toEtale : Etale π := by infer_instance
  toSurjective : Surjective π := by infer_instance

scoped[PaperLib.AlgebraicGeometry] attribute [instance]
  IsFiniteEtaleCover.toIsFinite IsFiniteEtaleCover.toEtale IsFiniteEtaleCover.toSurjective

/-- Characterization of `IsFiniteEtaleCover π` as finite, étale, and surjective. -/
@[grind =]
theorem isFiniteEtaleCover_iff {X Y : Scheme.{u}} (π : X ⟶ Y) :
    IsFiniteEtaleCover π ↔ IsFinite π ∧ Etale π ∧ Surjective π :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- As a `MorphismProperty` on `Scheme`, `IsFiniteEtaleCover` equals
`@IsFinite ⊓ (@Etale ⊓ @Surjective)`. -/
theorem isFiniteEtaleCover_eq :
    @IsFiniteEtaleCover.{u} =
      (@IsFinite.{u} ⊓ (@Etale.{u} ⊓ @Surjective.{u}) : MorphismProperty Scheme.{u}) := by
  ext X Y π; exact isFiniteEtaleCover_iff π

/-- Every isomorphism of schemes is a finite étale cover. -/
instance (priority := 900) IsFiniteEtaleCover.instOfIsIso (π : X ⟶ Y) [IsIso π] :
    IsFiniteEtaleCover π where

/-- The identity morphism of any scheme is a finite étale cover. -/
instance IsFiniteEtaleCover.id (X : Scheme.{u}) : IsFiniteEtaleCover (𝟙 X) where

/-- The composite of two finite étale covers is a finite étale cover. -/
instance IsFiniteEtaleCover.comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFiniteEtaleCover f] [IsFiniteEtaleCover g] : IsFiniteEtaleCover (f ≫ g) where

/-- Finite étale covers are stable under composition. -/
instance IsFiniteEtaleCover.isStableUnderComposition :
    IsStableUnderComposition @IsFiniteEtaleCover.{u} where
  comp_mem f g hf hg := by
    let := hf; let := hg
    exact inferInstance

/-- Finite étale covers form a multiplicative morphism property on `Scheme`. -/
instance IsFiniteEtaleCover.isMultiplicative : IsMultiplicative @IsFiniteEtaleCover.{u} where
  id_mem _ := inferInstance

/-- Being a finite étale cover respects isomorphisms of schemes. -/
instance IsFiniteEtaleCover.respectsIso : RespectsIso @IsFiniteEtaleCover.{u} :=
  respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ inferInstance

/-- Finite étale covers are stable under arbitrary base change. -/
instance IsFiniteEtaleCover.isStableUnderBaseChange :
    IsStableUnderBaseChange @IsFiniteEtaleCover.{u} := by
  rw [isFiniteEtaleCover_eq]
  have : IsStableUnderBaseChange (@Etale.{u} ⊓ @Surjective.{u}) := IsStableUnderBaseChange.inf
  exact IsStableUnderBaseChange.inf

/-- Base change of a finite étale cover along any pullback square is a finite étale cover. -/
theorem IsFiniteEtaleCover.of_isPullback {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) [IsFiniteEtaleCover g] :
    IsFiniteEtaleCover fst :=
  IsStableUnderBaseChange.of_isPullback h.flip ‹_›

/-- The first projection of the fiber product along a finite étale cover is a finite étale cover. -/
instance IsFiniteEtaleCover.pullback_fst (f : X ⟶ S) (g : Y ⟶ S) [IsFiniteEtaleCover g] :
    IsFiniteEtaleCover (pullback.fst f g) :=
  IsFiniteEtaleCover.of_isPullback (IsPullback.of_hasPullback f g)

/-- The second projection of the fiber product along a finite étale cover is a finite étale
cover. -/
instance IsFiniteEtaleCover.pullback_snd (f : X ⟶ S) (g : Y ⟶ S) [IsFiniteEtaleCover f] :
    IsFiniteEtaleCover (pullback.snd f g) :=
  IsFiniteEtaleCover.of_isPullback (IsPullback.of_hasPullback f g).flip

/-- Being a finite étale cover is Zariski-local at the target. -/
instance IsFiniteEtaleCover.isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget @IsFiniteEtaleCover.{u} := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (@Etale.{u})
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (@LocallyQuasiFinite.{u})
  have : IsZariskiLocalAtTarget @IsFinite.{u} := by
    have heq : @IsFinite.{u} =
        (@IsProper.{u} ⊓ @LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}) := by
      ext A B f; exact IsFinite.iff_isProper_and_locallyQuasiFinite f
    rw [heq]
    exact MorphismProperty.IsLocalAtTarget.inf (K := Scheme.zariskiPrecoverage)
      @IsProper.{u} @LocallyQuasiFinite.{u}
  refine .mk' (fun f U hf ↦
    MorphismProperty.of_isPullback (P := @IsFiniteEtaleCover.{u})
      (isPullback_morphismRestrict f U).flip hf) fun _ _ U hU hf ↦
    { toIsFinite := IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun i ↦ (hf i).toIsFinite
      toEtale := IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun i ↦ (hf i).toEtale
      toSurjective := IsZariskiLocalAtTarget.of_iSup_eq_top U hU fun i ↦ (hf i).toSurjective }

/-- Positive `[Nontrivial]` non-isomorphism witness: for any commutative ring $R$, the diagonal
structure morphism $\mathrm{Spec}(R \times R) \to \mathrm{Spec}(R)$ is a finite étale cover. -/
theorem isFiniteEtaleCover_SpecMap_algebraMap_prod (R : Type u) [CommRing R] :
    IsFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap R (R × R)))) := by
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (R × R)))) := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  let e : (Bool → R) ≃ₐ[R] R × R :=
    { Equiv.boolArrowEquivProd R with
      commutes' _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  have : Algebra.Etale R (R × R) := Algebra.Etale.of_equiv e
  have het : Etale (Spec.map (CommRingCat.ofHom (algebraMap R (R × R)))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (R × R)))) := by
    refine ⟨fun P ↦ ⟨PrimeSpectrum.comap (RingHom.fst R R) P, ?_⟩⟩
    change PrimeSpectrum.comap (algebraMap R (R × R)) (PrimeSpectrum.comap (RingHom.fst R R) P) = P
    ext x; rfl
  exact ⟨hfin, het, hsurj⟩

/-- Over any nontrivial commutative ring $R$, the finite étale cover
$\mathrm{Spec}(R \times R) \to \mathrm{Spec}(R)$ is not an isomorphism. -/
theorem not_isIso_SpecMap_algebraMap_prod (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsIso (Spec.map (CommRingCat.ofHom (algebraMap R (R × R)))) := by
  intro hIso
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let m' : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  let P₁ : Spec (.of (R × R)) := PrimeSpectrum.comap (RingHom.fst R R) m'
  let P₂ : Spec (.of (R × R)) := PrimeSpectrum.comap (RingHom.snd R R) m'
  have himg : Spec.map (CommRingCat.ofHom (algebraMap R (R × R))) P₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R (R × R))) P₂ := by
    change PrimeSpectrum.comap (algebraMap R (R × R)) P₁ =
      PrimeSpectrum.comap (algebraMap R (R × R)) P₂
    ext x; simp [P₁, P₂, PrimeSpectrum.comap_asIdeal]
  have hinj := (ConcreteCategory.bijective_of_isIso
    (Scheme.forgetToTop.map (Spec.map (CommRingCat.ofHom (algebraMap R (R × R)))))).1
  have heq : P₁ = P₂ := hinj himg
  have hmem : ((0 : R), (1 : R)) ∈ P₁.asIdeal := by simp [P₁, PrimeSpectrum.comap_asIdeal]
  rw [heq] at hmem
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hmem isUnit_one)

/-- Negative `[Nontrivial]` witness: for any nontrivial commutative ring $R$, the open-and-closed
component inclusion $\mathrm{Spec}(R) \to \mathrm{Spec}(R \times R)$ induced by
$\mathrm{fst} : R \times R \to R$ is finite and étale, but not surjective and hence not a finite
étale cover. -/
theorem not_isFiniteEtaleCover_SpecMap_fst (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsFiniteEtaleCover (Spec.map (CommRingCat.ofHom (RingHom.fst R R))) := by
  intro h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let P : Spec (.of (R × R)) := PrimeSpectrum.comap (RingHom.snd R R) ⟨m, hm.isPrime⟩
  obtain ⟨Q, hQ⟩ := h.toSurjective.surj P
  have h1 : ((1 : R), (0 : R)) ∈ P.asIdeal := by simp [P, PrimeSpectrum.comap_asIdeal]
  rw [← hQ] at h1
  exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

end FiniteEtaleCover

/-! ### 2. Fixed-rank direct sums, vector bundle classes, and étale trivializability -/

noncomputable section

namespace FiniteLocallyFreeSheaf

section FreeIso

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}}

private lemma freeMatrixHom_zero {I J : Type u} [Fintype I] [Fintype J] :
    freeMatrixHom (0 : Matrix J I Γ(X, ⊤)) = 0 := by
  refine free_hom_ext fun i ↦ (ιFree_freeMatrixHom 0 i).trans ?_
  refine (unitHomFreeEquiv X J).symm_apply_eq.2 ?_
  ext j
  change (0 : Matrix J I Γ(X, ⊤)) j i =
    unitHomFreeEquiv X J ((freeBicone X I).ι i ≫ (0 : _ ⟶ _)) j
  rw [comp_zero, map_zero, Pi.zero_apply, Matrix.zero_apply]

private lemma freeMatrixHom_add {I J : Type u} [Fintype I] [Fintype J]
    (A B : Matrix J I Γ(X, ⊤)) :
    freeMatrixHom (A + B) = freeMatrixHom A + freeMatrixHom B := by
  refine free_hom_ext fun i ↦ (ιFree_freeMatrixHom (A + B) i).trans ?_
  refine (unitHomFreeEquiv X J).symm_apply_eq.2 ?_
  have hadd : (freeMatrixHom A + freeMatrixHom B).hom =
      (freeMatrixHom A).hom + (freeMatrixHom B).hom := rfl
  change (fun j ↦ (A + B) j i) =
    unitHomFreeEquiv X J ((freeBicone X I).ι i ≫ (freeMatrixHom A + freeMatrixHom B).hom)
  rw [hadd, Preadditive.comp_add, map_add,
    show (freeBicone X I).ι i ≫ (freeMatrixHom A).hom = _ from ιFree_freeMatrixHom A i,
    show (freeBicone X I).ι i ≫ (freeMatrixHom B).hom = _ from ιFree_freeMatrixHom B i,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

variable (X) in
/-- Reindexing the basis of a finite free sheaf along an equivalence `e : I ≃ J` induces an
isomorphism `𝒪_X^I ≅ 𝒪_X^J` of finite locally free sheaves. -/
def freeEquivIso {I J : Type u} [Finite I] [Finite J] (e : I ≃ J) :
    free X I ≅ free X J :=
  ObjectProperty.isoMk _
    { hom := Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I) fun i ↦
        SheafOfModules.ιFree (e i)
      inv := Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan J) fun j ↦
        SheafOfModules.ιFree (e.symm j)
      hom_inv_id := free_obj_hom_ext fun i ↦ by
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ _)
          (Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) _ i)).trans ?_
        refine (Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan J) _ (e i)).trans ?_
        rw [Equiv.symm_apply_apply]
        exact (Category.comp_id _).symm
      inv_hom_id := free_obj_hom_ext fun j ↦ by
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ _)
          (Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan J) _ j)).trans ?_
        refine (Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) _ (e.symm j)).trans ?_
        rw [Equiv.apply_symm_apply]
        exact (Category.comp_id _).symm }

variable (X) in
/-- Canonical isomorphism `(𝒪_X^I ⊞ 𝒪_X^J) ≅ 𝒪_X^{I ⊕ J}` of finite locally free sheaves. -/
def freeSumIso (I J : Type u) [Fintype I] [Fintype J] :
    Limits.biprod (free X I) (free X J) ≅ free X (I ⊕ J) := by
  classical
  let inlMat : Matrix (I ⊕ J) I Γ(X, ⊤) := Matrix.of fun k i ↦ if Sum.inl i = k then 1 else 0
  let inrMat : Matrix (I ⊕ J) J Γ(X, ⊤) := Matrix.of fun k j ↦ if Sum.inr j = k then 1 else 0
  let fstMat : Matrix I (I ⊕ J) Γ(X, ⊤) := Matrix.of fun i k ↦ if k = Sum.inl i then 1 else 0
  let sndMat : Matrix J (I ⊕ J) Γ(X, ⊤) := Matrix.of fun j k ↦ if k = Sum.inr j then 1 else 0
  refine
    { hom := Limits.biprod.desc (freeMatrixHom inlMat) (freeMatrixHom inrMat)
      inv := freeMatrixHom fstMat ≫ Limits.biprod.inl + freeMatrixHom sndMat ≫ Limits.biprod.inr
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Limits.biprod.hom_ext'
    · rw [Preadditive.comp_add, Preadditive.comp_add, Limits.biprod.inl_desc_assoc,
        Limits.biprod.inl_desc_assoc, ← Category.assoc, ← freeMatrixHom_mul, ← Category.assoc,
        ← freeMatrixHom_mul]
      have h1 : fstMat * inlMat = 1 := by
        ext i i'; simp [fstMat, inlMat, Matrix.mul_apply, Matrix.one_apply, eq_comm]
      have h2 : sndMat * inlMat = 0 := by
        ext j i'; simp [sndMat, inlMat, Matrix.mul_apply]
      rw [h1, h2, freeMatrixHom_one, freeMatrixHom_zero, zero_comp, add_zero, Category.id_comp,
        Category.comp_id]
    · rw [Preadditive.comp_add, Preadditive.comp_add, Limits.biprod.inr_desc_assoc,
        Limits.biprod.inr_desc_assoc, ← Category.assoc, ← freeMatrixHom_mul, ← Category.assoc,
        ← freeMatrixHom_mul]
      have h1 : fstMat * inrMat = 0 := by
        ext i j'; simp [fstMat, inrMat, Matrix.mul_apply]
      have h2 : sndMat * inrMat = 1 := by
        ext j j'; simp [sndMat, inrMat, Matrix.mul_apply, Matrix.one_apply, eq_comm]
      rw [h1, h2, freeMatrixHom_one, freeMatrixHom_zero, zero_comp, zero_add, Category.id_comp,
        Category.comp_id]
  · rw [Preadditive.add_comp, Category.assoc, Limits.biprod.inl_desc, Category.assoc,
      Limits.biprod.inr_desc, ← freeMatrixHom_mul, ← freeMatrixHom_mul, ← freeMatrixHom_add]
    have hsum : inlMat * fstMat + inrMat * sndMat = 1 := by
      ext (i | j) (i' | j') <;>
        simp [inlMat, inrMat, fstMat, sndMat, Matrix.mul_apply, Matrix.one_apply, eq_comm]
    rw [hsum, freeMatrixHom_one]

/-- Pullback of finite locally free sheaves is an additive functor. -/
scoped instance additive_pullback (f : Y ⟶ X) :
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).Additive where
  map_add {A B} {g h} := by
    apply ObjectProperty.hom_ext
    have hgh : (g + h).hom = g.hom + h.hom := rfl
    have hmgh :
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).map g +
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).map h).hom =
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).map g).hom +
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).map h).hom := rfl
    rw [hmgh, pullback_map_hom, pullback_map_hom, pullback_map_hom, hgh, Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

end FreeIso

namespace FixedRank

section FixedRankCalculus

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (FixedRank)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

variable {X Y Z : Scheme.{u}}

/-- Direct sum of fixed-rank bundles transports isomorphisms in both summands. -/
def biprodCongr {r₁ r₂ : ℕ} {E₁ F₁ : FixedRank X r₁} {E₂ F₂ : FixedRank X r₂}
    (e₁ : E₁ ≅ F₁) (e₂ : E₂ ≅ F₂) : E₁.biprod E₂ ≅ F₁.biprod F₂ :=
  ObjectProperty.isoMk _
    (eqToIso (biprod_obj E₁ E₂) ≪≫
      Limits.biprod.mapIso ((toFiniteLocallyFree X r₁).mapIso e₁)
        ((toFiniteLocallyFree X r₂).mapIso e₂) ≪≫
      eqToIso (biprod_obj F₁ F₂).symm)

/-- Canonical isomorphism $f^*(\mathcal{O}_X^{\oplus r}) \cong \mathcal{O}_Y^{\oplus r}$ in
`FixedRank Y r` along a scheme morphism $f : Y \to X$. -/
@[expose]
def pullbackFreeIso (f : Y ⟶ X) (r : ℕ) :
    (FixedRank.pullback f).obj (free X r) ≅ free Y r :=
  ObjectProperty.isoMk _
    (ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree Y)
      (eqToIso (by
          rw [pullback_obj_obj,
            TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj, free_obj]) ≪≫
        (show ((Scheme.Modules.pullback f).obj
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
              X (ULift.{u} (Fin r))).obj : Y.Modules) ≅
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
              Y (ULift.{u} (Fin r))).obj from
          SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin r))) ≪≫
        eqToIso (by rw [free_obj])))

/-- Canonical isomorphism $f^*(\mathcal{E}_1 \oplus \mathcal{E}_2) \cong f^* \mathcal{E}_1 \oplus
f^* \mathcal{E}_2$ in `FixedRank Y (r₁ + r₂)` along a scheme morphism $f : Y \to X$. -/
def pullbackBiprodIso {r₁ r₂ : ℕ} (f : Y ⟶ X) (E₁ : FixedRank X r₁) (E₂ : FixedRank X r₂) :
    (FixedRank.pullback f).obj (E₁.biprod E₂) ≅
      ((FixedRank.pullback f).obj E₁).biprod ((FixedRank.pullback f).obj E₂) :=
  have : PreservesBinaryBiproducts
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  ObjectProperty.isoMk _
    (eqToIso (by rw [pullback_obj_obj, biprod_obj]) ≪≫
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f).mapBiprod E₁.obj E₂.obj ≪≫
      eqToIso (by rw [biprod_obj, pullback_obj_obj, pullback_obj_obj]))

/-- Canonical isomorphism $\mathcal{O}_X^{\oplus r_1} \oplus \mathcal{O}_X^{\oplus r_2} \cong
\mathcal{O}_X^{\oplus (r_1 + r_2)}$ in `FixedRank X (r₁ + r₂)`. -/
def freeBiprodIso (X : Scheme.{u}) (r₁ r₂ : ℕ) :
    (free X r₁).biprod (free X r₂) ≅ free X (r₁ + r₂) :=
  ObjectProperty.isoMk _
    (eqToIso (by rw [biprod_obj, free_obj, free_obj]) ≪≫
      freeSumIso X (ULift.{u} (Fin r₁)) (ULift.{u} (Fin r₂)) ≪≫
      freeEquivIso X ((Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
        (finSumFinEquiv.trans Equiv.ulift.symm)) ≪≫
      eqToIso (free_obj X (r₁ + r₂)).symm)

/-- Every finite locally free sheaf of constant rank $0$ on a scheme $X$ is the zero
$\mathcal{O}_X$-module. -/
theorem isZero_obj_of_rank_zero (E : FixedRank X 0) : Limits.IsZero E.obj.obj := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  change s = 0
  refine TopCat.Presheaf.section_ext
    (⟨E.obj.obj.presheaf, E.obj.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) U s 0 fun x hx ↦ ?_
  rw [map_zero]
  obtain ⟨V, hxV, σ, hσ, hfin⟩ := E.obj.exists_generatingSections x
  have hcard : Nat.card σ.I = 0 :=
    (E.obj.rank_apply_eq_natCard hxV σ).symm.trans (E.rank_apply x)
  have hempty : IsEmpty σ.I :=
    (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr hfin)
  have hid_free : 𝟙 (_root_.SheafOfModules.free (R := X.ringCatSheaf.over V) σ.I) = 0 :=
    Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan σ.I) _ _ fun i ↦ hempty.elim i
  let isoV : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) σ.I ≅ E.obj.obj.over V :=
    @asIso _ _ _ _ σ.π hσ
  have hid_over : 𝟙 (E.obj.obj.over V) = 0 := by
    rw [← isoV.inv_hom_id, ← Category.id_comp isoV.hom, hid_free, zero_comp, comp_zero]
  let j : U ⊓ V ⟶ U := homOfLE inf_le_left
  let k : U ⊓ V ⟶ V := homOfLE inf_le_right
  have hres_zero : E.obj.obj.presheaf.map j.op s = 0 :=
    congrArg (fun α : E.obj.obj.over V ⟶ E.obj.obj.over V ↦
      α.val.app (op (Over.mk k)) (E.obj.obj.presheaf.map j.op s)) hid_over
  rw [← TopCat.Presheaf.germ_res_apply E.obj.obj.presheaf j x ⟨hx, hxV⟩ s, hres_zero, map_zero]

/-- Canonical isomorphism between any constant-rank-$0$ finite locally free sheaf and
`FixedRank.free X 0`. -/
def isoFreeZero (E : FixedRank X 0) : E ≅ free X 0 :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    ((isZero_obj_of_rank_zero E).iso (isZero_obj_of_rank_zero (free X 0))))

/-- A fixed-rank vector bundle $\mathcal{E} \in \mathbf{Vect}_r(X)$ is **étale-trivializable** if
there exist a scheme $Y$ and a finite étale cover $\pi : Y \to X$ such that
$\pi^* \mathcal{E} \cong \mathcal{O}_Y^{\oplus r}$. -/
@[expose]
def IsEtaleTrivializable {r : ℕ} (E : FixedRank X r) : Prop :=
  ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
    IsFiniteEtaleCover π ∧ Nonempty ((FixedRank.pullback π).obj E ≅ free Y r)

/-- Defining formula for `FixedRank.IsEtaleTrivializable`. -/
theorem isEtaleTrivializable_def {r : ℕ} (E : FixedRank X r) :
    IsEtaleTrivializable E =
      ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
        IsFiniteEtaleCover π ∧ Nonempty ((FixedRank.pullback π).obj E ≅ free Y r) :=
  rfl

/-- Characterization of `FixedRank.IsEtaleTrivializable` via a finite étale trivializing cover. -/
@[grind =]
theorem isEtaleTrivializable_iff {r : ℕ} {E : FixedRank X r} :
    IsEtaleTrivializable E ↔
      ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
        IsFiniteEtaleCover π ∧ Nonempty ((FixedRank.pullback π).obj E ≅ free Y r) :=
  Iff.rfl

/-- Étale trivializability of fixed-rank bundles is invariant under isomorphism. -/
theorem isEtaleTrivializable_congr {r : ℕ} {E F : FixedRank X r} (e : E ≅ F) :
    IsEtaleTrivializable E ↔ IsEtaleTrivializable F := by
  refine ⟨fun ⟨Y, π, hπ, ⟨eY⟩⟩ ↦ ⟨Y, π, hπ, ⟨(FixedRank.pullback π).mapIso e.symm ≪≫ eY⟩⟩,
    fun ⟨Y, π, hπ, ⟨eY⟩⟩ ↦ ⟨Y, π, hπ, ⟨(FixedRank.pullback π).mapIso e ≪≫ eY⟩⟩⟩

end FixedRankCalculus

end FixedRank

end FiniteLocallyFreeSheaf

/-- The pointed set $\mathrm{Vect}_r(X)$ of isomorphism classes of finite locally free
$\mathcal{O}_X$-modules of constant rank $r$ on a scheme $X$. -/
@[expose]
def VectorBundleClass (X : Scheme.{u}) (r : ℕ) : Type _ :=
  Skeleton (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r)

namespace VectorBundleClass

variable {X Y Z : Scheme.{u}} {r r₁ r₂ : ℕ}

/-- The isomorphism class $[\mathcal{E}] \in \mathrm{Vect}_r(X)$ of a rank-$r$ vector bundle
$\mathcal{E}$. -/
@[expose]
def mk (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r) :
    VectorBundleClass X r :=
  toSkeleton E

/-- Every class in $\mathrm{Vect}_r(X)$ is represented by a rank-$r$ vector bundle. -/
theorem mk_surjective :
    Function.Surjective
      (mk : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r →
        VectorBundleClass X r) :=
  fun c ↦ Quotient.inductionOn c fun E ↦ ⟨E, rfl⟩

/-- Elimination principle on $\mathrm{Vect}_r(X)$ via representative fixed-rank bundles. -/
@[elab_as_elim]
theorem induction_on {motive : VectorBundleClass X r → Prop} (c : VectorBundleClass X r)
    (mk : ∀ E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r, motive (mk E)) :
    motive c :=
  Quotient.inductionOn c mk

/-- Two rank-$r$ vector bundles represent the same class in $\mathrm{Vect}_r(X)$ if and only if
they are isomorphic. -/
@[simp, grind =]
theorem mk_eq_mk_iff
    {E F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r} :
    mk E = mk F ↔ Nonempty (E ≅ F) :=
  toSkeleton_eq_toSkeleton_iff

/-- Two rank-$r$ vector bundles represent the same class if and only if their underlying
$\mathcal{O}_X$-modules are isomorphic. -/
theorem mk_eq_mk_iff_obj_iso
    {E F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r} :
    mk E = mk F ↔ Nonempty (E.obj.obj ≅ F.obj.obj) := by
  rw [mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree
        X r).mapIso e)⟩,
    fun ⟨e⟩ ↦ ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)⟩⟩

/-- Descend an isomorphism-invariant function on `FixedRank X r` to `VectorBundleClass X r`. -/
@[expose]
def lift {α : Sort v}
    (f : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r → α)
    (hf : ∀ E F, Nonempty (E ≅ F) → f E = f F) : VectorBundleClass X r → α :=
  Quotient.lift f fun E F h ↦ hf E F h

/-- Evaluation of `VectorBundleClass.lift` on a quotient representative `mk E`. -/
@[simp, grind =]
theorem lift_mk {α : Sort v}
    (f : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r → α)
    (hf : ∀ E F, Nonempty (E ≅ F) → f E = f F)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r) :
    lift f hf (mk E) = f E :=
  rfl

/-- The trivial rank-$r$ vector bundle class $1 = [\mathcal{O}_X^{\oplus r}] \in
\mathrm{Vect}_r(X)$. -/
instance instOne : One (VectorBundleClass X r) where
  one := mk (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free X r)

/-- `VectorBundleClass` is inhabited by the trivial vector bundle class. -/
instance instInhabited : Inhabited (VectorBundleClass X r) where
  default := 1

/-- Defining formula for the trivial class `1 : VectorBundleClass X r`. -/
theorem one_def :
    (1 : VectorBundleClass X r) =
      mk (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free X r) :=
  rfl

/-- The isomorphism class of the free rank-`r` bundle equals `1`. -/
@[simp, grind =]
theorem mk_free (X : Scheme.{u}) (r : ℕ) :
    mk (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free X r) = 1 :=
  rfl

/-- The class of a rank-$r$ vector bundle $\mathcal{E}$ equals $1$ if and only if $\mathcal{E}$ is
isomorphic to $\mathcal{O}_X^{\oplus r}$. -/
@[simp, grind =]
theorem mk_eq_one_iff
    {E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r} :
    mk E = 1 ↔
      Nonempty (E ≅ TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free X r) :=
  mk_eq_mk_iff

/-- Contravariant pullback $f^* : \mathrm{Vect}_r(X) \to \mathrm{Vect}_r(Y)$ along a morphism of
schemes $f : Y \to X$. -/
@[expose]
def pullback (f : Y ⟶ X) : VectorBundleClass X r → VectorBundleClass Y r :=
  lift (fun E ↦
      mk ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E))
    fun _ _ ⟨e⟩ ↦ mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).mapIso e⟩

/-- Defining formula for `VectorBundleClass.pullback`. -/
theorem pullback_def (f : Y ⟶ X) (c : VectorBundleClass X r) :
    c.pullback f =
      lift (fun E ↦
          mk ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E))
        (fun _ _ ⟨e⟩ ↦ mk_eq_mk_iff.mpr
          ⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).mapIso e⟩)
        c :=
  rfl

/-- Pulling back the class `mk E` yields the class of `(FixedRank.pullback f).obj E`. -/
@[simp, grind =]
theorem pullback_mk (f : Y ⟶ X)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r) :
    (mk E).pullback f =
      mk ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E) :=
  rfl

/-- Direct-sum operation $\oplus : \mathrm{Vect}_{r_1}(X) \times \mathrm{Vect}_{r_2}(X) \to
\mathrm{Vect}_{r_1 + r_2}(X)$ induced by biproducts of fixed-rank vector bundles. -/
@[expose]
def directSum : VectorBundleClass X r₁ → VectorBundleClass X r₂ → VectorBundleClass X (r₁ + r₂) :=
  Quotient.map₂ (sa := isIsomorphicSetoid _) (sb := isIsomorphicSetoid _)
    (sc := isIsomorphicSetoid _) TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.biprod
    fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨FiniteLocallyFreeSheaf.FixedRank.biprodCongr e₁ e₂⟩

/-- Defining formula for `VectorBundleClass.directSum`. -/
theorem directSum_def (c₁ : VectorBundleClass X r₁) (c₂ : VectorBundleClass X r₂) :
    directSum c₁ c₂ =
      Quotient.map₂ (sa := isIsomorphicSetoid _) (sb := isIsomorphicSetoid _)
        (sc := isIsomorphicSetoid _)
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.biprod
        (fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨FiniteLocallyFreeSheaf.FixedRank.biprodCongr e₁ e₂⟩)
        c₁ c₂ :=
  rfl

/-- Direct sum of classes `mk E₁` and `mk E₂` is the class of the biproduct `E₁.biprod E₂`. -/
@[simp, grind =]
theorem directSum_mk
    (E₁ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r₁)
    (E₂ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r₂) :
    directSum (mk E₁) (mk E₂) = mk (E₁.biprod E₂) :=
  rfl

/-- A vector bundle class $c \in \mathrm{Vect}_r(X)$ is **étale-trivializable** if there exist a
scheme $Y$ and a finite étale cover $\pi : Y \to X$ such that $\pi^* c = 1$ in
$\mathrm{Vect}_r(Y)$. -/
@[expose]
def IsEtaleTrivializable (c : VectorBundleClass X r) : Prop :=
  ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsFiniteEtaleCover π ∧ c.pullback π = 1

/-- Defining formula for `VectorBundleClass.IsEtaleTrivializable`. -/
theorem isEtaleTrivializable_def (c : VectorBundleClass X r) :
    c.IsEtaleTrivializable =
      ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsFiniteEtaleCover π ∧ c.pullback π = 1 :=
  rfl

/-- Characterization of `VectorBundleClass.IsEtaleTrivializable` via a finite étale cover. -/
theorem isEtaleTrivializable_iff {c : VectorBundleClass X r} :
    c.IsEtaleTrivializable ↔
      ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsFiniteEtaleCover π ∧ c.pullback π = 1 :=
  Iff.rfl

/-- A bundle class `mk E` is étale-trivializable iff its representative `E` is. -/
@[simp, grind =]
theorem isEtaleTrivializable_mk_iff
    {E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r} :
    (mk E).IsEtaleTrivializable ↔ FiniteLocallyFreeSheaf.FixedRank.IsEtaleTrivializable E := by
  simp only [isEtaleTrivializable_iff, pullback_mk, mk_eq_one_iff,
    FiniteLocallyFreeSheaf.FixedRank.isEtaleTrivializable_iff]

variable (X r) in
/-- The subset $\mathrm{Vect}_r^{\mathrm{\acute{e}t}}(X) \subseteq \mathrm{Vect}_r(X)$ of
étale-trivializable rank-$r$ vector bundle classes on $X$. -/
@[expose]
def etaleTrivializableSet : Set (VectorBundleClass X r) :=
  {c | c.IsEtaleTrivializable}

/-- Defining formula for `VectorBundleClass.etaleTrivializableSet`. -/
theorem etaleTrivializableSet_def (X : Scheme.{u}) (r : ℕ) :
    etaleTrivializableSet X r = {c | c.IsEtaleTrivializable} :=
  rfl

/-- Membership in `etaleTrivializableSet X r` is equivalent to `c.IsEtaleTrivializable`. -/
@[simp, grind =]
theorem mem_etaleTrivializableSet_iff {c : VectorBundleClass X r} :
    c ∈ etaleTrivializableSet X r ↔ c.IsEtaleTrivializable :=
  Iff.rfl

/-! ### 3. Pullback, direct-sum, local-ring, and rank-one Picard calculus -/

/-- Pullback along the identity morphism $\mathrm{id}_X$ acts as the identity on
$\mathrm{Vect}_r(X)$. -/
@[simp, grind =]
theorem pullback_id (c : VectorBundleClass X r) : c.pullback (𝟙 X) = c := by
  induction c using induction_on with
  | mk E =>
    rw [pullback_mk, mk_eq_mk_iff]
    exact ⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackId X r).app E⟩

/-- Contravariant composition law $(f \circ g)^* = g^* \circ f^*$ (in categorical order
`(f ≫ g)^* c = f^* (g^* c)`) on $\mathrm{Vect}_r$. -/
@[simp, grind =]
theorem pullback_comp (f : Z ⟶ Y) (g : Y ⟶ X) (c : VectorBundleClass X r) :
    (c.pullback g).pullback f = c.pullback (f ≫ g) := by
  induction c using induction_on with
  | mk E =>
    rw [pullback_mk, pullback_mk, pullback_mk, mk_eq_mk_iff]
    exact ⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackComp f g).app E⟩

/-- Scheme isomorphism equivalence $\mathrm{Vect}_r(X) \simeq \mathrm{Vect}_r(Y)$ induced by
$e : Y \cong X$. -/
@[expose]
def pullbackEquiv (e : Y ≅ X) (r : ℕ) : VectorBundleClass X r ≃ VectorBundleClass Y r where
  toFun := pullback e.hom
  invFun := pullback e.inv
  left_inv c := by rw [pullback_comp, e.inv_hom_id, pullback_id]
  right_inv c := by rw [pullback_comp, e.hom_inv_id, pullback_id]

/-- Evaluation of `pullbackEquiv e r` on a bundle class `c`. -/
@[simp, grind =]
theorem pullbackEquiv_apply (e : Y ≅ X) (c : VectorBundleClass X r) :
    pullbackEquiv e r c = c.pullback e.hom :=
  rfl

/-- Evaluation of `(pullbackEquiv e r).symm` on a bundle class `c`. -/
@[simp, grind =]
theorem pullbackEquiv_symm_apply (e : Y ≅ X) (c : VectorBundleClass Y r) :
    (pullbackEquiv e r).symm c = c.pullback e.inv :=
  rfl

/-- Pullback preserves the trivial vector bundle class $1 = [\mathcal{O}_X^{\oplus r}]$. -/
@[simp, grind =]
theorem pullback_one (f : Y ⟶ X) : (1 : VectorBundleClass X r).pullback f = 1 :=
  mk_eq_one_iff.mpr ⟨FiniteLocallyFreeSheaf.FixedRank.pullbackFreeIso f r⟩

/-- Pullback distributes over direct sums: $f^*(c_1 \oplus c_2) = f^* c_1 \oplus f^* c_2$. -/
@[simp, grind =]
theorem pullback_directSum (f : Y ⟶ X) (c₁ : VectorBundleClass X r₁)
    (c₂ : VectorBundleClass X r₂) :
    (directSum c₁ c₂).pullback f = directSum (c₁.pullback f) (c₂.pullback f) := by
  induction c₁ using induction_on with
  | mk E₁ =>
    induction c₂ using induction_on with
    | mk E₂ =>
      rw [directSum_mk, pullback_mk, pullback_mk, pullback_mk, directSum_mk, mk_eq_mk_iff]
      exact ⟨FiniteLocallyFreeSheaf.FixedRank.pullbackBiprodIso f E₁ E₂⟩

/-- The direct sum of trivial vector bundle classes is trivial:
$[\mathcal{O}_X^{\oplus r_1}] \oplus [\mathcal{O}_X^{\oplus r_2}] =
[\mathcal{O}_X^{\oplus (r_1 + r_2)}]$. -/
@[simp, grind =]
theorem directSum_one_one (X : Scheme.{u}) (r₁ r₂ : ℕ) :
    directSum (1 : VectorBundleClass X r₁) (1 : VectorBundleClass X r₂) = 1 :=
  mk_eq_one_iff.mpr ⟨FiniteLocallyFreeSheaf.FixedRank.freeBiprodIso X r₁ r₂⟩

/-- At rank $r = 0$, $\mathrm{Vect}_0(X)$ is a subsingleton consisting solely of $1$. -/
instance instSubsingletonZero (X : Scheme.{u}) : Subsingleton (VectorBundleClass X 0) :=
  ⟨fun c₁ c₂ ↦ by
    induction c₁ using induction_on with
    | mk E₁ =>
      induction c₂ using induction_on with
      | mk E₂ =>
        exact (mk_eq_one_iff.mpr ⟨FiniteLocallyFreeSheaf.FixedRank.isoFreeZero E₁⟩).trans
          (mk_eq_one_iff.mpr ⟨FiniteLocallyFreeSheaf.FixedRank.isoFreeZero E₂⟩).symm⟩

/-- Over any local ring $R$, every finite locally free sheaf of constant rank $r$ on
$\mathrm{Spec}(R)$ is globally free of rank $r$. -/
theorem nonempty_iso_free_spec_of_isLocalRing (R : CommRingCat.{u}) [IsLocalRing R]
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank (Spec R) r) :
    Nonempty (E ≅ TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free (Spec R) r) := by
  have : Subsingleton (MaximalSpectrum R) :=
    ⟨fun m₁ m₂ ↦ MaximalSpectrum.ext <|
      (IsLocalRing.eq_maximalIdeal m₁.isMaximal).trans
        (IsLocalRing.eq_maximalIdeal m₂.isMaximal).symm⟩
  obtain ⟨e⟩ :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum
      E.obj E.rank_apply
  exact ⟨ObjectProperty.isoMk _
    (e ≪≫ eqToIso
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free_obj (Spec R) r).symm)⟩

/-- Over any local ring $R$, $\mathrm{Vect}_r(\mathrm{Spec}(R))$ is a subsingleton consisting
solely of $1 = [\mathcal{O}_{\mathrm{Spec}(R)}^{\oplus r}]$. -/
instance instSubsingletonSpecOfIsLocalRing (R : CommRingCat.{u}) [IsLocalRing R] (r : ℕ) :
    Subsingleton (VectorBundleClass (Spec R) r) :=
  ⟨fun c₁ c₂ ↦ by
    induction c₁ using induction_on with
    | mk E₁ =>
      induction c₂ using induction_on with
      | mk E₂ =>
        exact (mk_eq_one_iff.mpr (nonempty_iso_free_spec_of_isLocalRing R E₁)).trans
          (mk_eq_one_iff.mpr (nonempty_iso_free_spec_of_isLocalRing R E₂)).symm⟩

/-- Over any field $k$, $\mathrm{Vect}_r(\mathrm{Spec}(k))$ is a subsingleton. -/
instance instSubsingletonSpecOfField (k : Type u) [Field k] (r : ℕ) :
    Subsingleton (VectorBundleClass (Spec (.of k)) r) :=
  inferInstance

variable (X) in
/-- Canonical rank-one equivalence $\Phi_{\mathrm{Pic}, X} : \mathrm{Vect}_1(X) \xrightarrow{\sim}
\mathrm{Pic}(X)$ induced by `InvertibleSheaf.fixedRankOneEquiv X`. -/
@[expose]
def rankOneEquivPicard : VectorBundleClass X 1 ≃ LineBundleClass X where
  toFun := lift (fun E ↦ LineBundleClass.mk ((InvertibleSheaf.fixedRankOneEquiv X).inverse.obj E))
    fun _ _ ⟨e⟩ ↦ LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible X).ι.mapIso
        ((InvertibleSheaf.fixedRankOneEquiv X).inverse.mapIso e)⟩
  invFun := LineBundleClass.lift
    (fun L ↦ mk ((InvertibleSheaf.fixedRankOneEquiv X).functor.obj L))
    fun L M ⟨e⟩ ↦ mk_eq_mk_iff.mpr
      ⟨(InvertibleSheaf.fixedRankOneEquiv X).functor.mapIso
        (ObjectProperty.isoMk (SheafOfModules.isInvertible X) e)⟩
  left_inv c := by
    induction c using induction_on with
    | mk E =>
      rw [lift_mk, LineBundleClass.lift_mk, mk_eq_mk_iff]
      exact ⟨(InvertibleSheaf.fixedRankOneEquiv X).counitIso.app E⟩
  right_inv a := by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
    rw [LineBundleClass.lift_mk, lift_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
      ((InvertibleSheaf.fixedRankOneEquiv X).unitIso.app L).symm⟩

/-- Evaluation of `rankOneEquivPicard X` on `mk E`. -/
@[simp, grind =]
theorem rankOneEquivPicard_mk
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X 1) :
    rankOneEquivPicard X (mk E) =
      LineBundleClass.mk ((InvertibleSheaf.fixedRankOneEquiv X).inverse.obj E) :=
  rfl

/-- Evaluation of `(rankOneEquivPicard X).symm` on `LineBundleClass.mk L`. -/
@[simp, grind =]
theorem rankOneEquivPicard_symm_mk (L : InvertibleSheaf X) :
    (rankOneEquivPicard X).symm (LineBundleClass.mk L) =
      mk ((InvertibleSheaf.fixedRankOneEquiv X).functor.obj L) :=
  LineBundleClass.lift_mk L

/-- `rankOneEquivPicard X` maps the trivial rank-one bundle class $1 = [\mathcal{O}_X^{\oplus 1}]$
to the identity element $1 = [\mathcal{O}_X] \in \mathrm{Pic}(X)$. -/
@[simp, grind =]
theorem rankOneEquivPicard_one (X : Scheme.{u}) : rankOneEquivPicard X 1 = 1 := by
  rw [one_def, rankOneEquivPicard_mk, LineBundleClass.mk_eq_one_iff]
  have eFree : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin 1))).obj ≅
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X PUnit).obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      (FiniteLocallyFreeSheaf.freeEquivIso X (Equiv.ofUnique (ULift.{u} (Fin 1)) PUnit))
  have hobj :
      ((InvertibleSheaf.fixedRankOneEquiv X).inverse.obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free X 1)).obj =
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin 1))).obj := by
    rw [InvertibleSheaf.fixedRankOneEquiv_inverse_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.free_obj]
  exact ⟨eqToIso hobj ≪≫ eFree ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf⟩

/-- `(rankOneEquivPicard X).symm` maps the trivial Picard class `1` to `1`. -/
@[simp, grind =]
theorem rankOneEquivPicard_symm_one (X : Scheme.{u}) : (rankOneEquivPicard X).symm 1 = 1 := by
  rw [← rankOneEquivPicard_one X, Equiv.symm_apply_apply]

/-- `rankOneEquivPicard` intertwines scheme pullback on $\mathrm{Vect}_1$ with Picard pullback on
$\mathrm{Pic}$. -/
@[simp, grind =]
theorem rankOneEquivPicard_pullback (f : Y ⟶ X) (c : VectorBundleClass X 1) :
    rankOneEquivPicard Y (c.pullback f) =
      LineBundleClass.pullback f (rankOneEquivPicard X c) := by
  induction c using induction_on with
  | mk E =>
    rw [pullback_mk, rankOneEquivPicard_mk, rankOneEquivPicard_mk, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    refine ⟨eqToIso ?_⟩
    rw [InvertibleSheaf.fixedRankOneEquiv_inverse_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj,
      InvertibleSheaf.pullback_obj_obj,
      InvertibleSheaf.fixedRankOneEquiv_inverse_obj_obj]

end VectorBundleClass

namespace VectorBundleClass

section Permanence

variable {X Y : Scheme.{u}} {r r₁ r₂ : ℕ}

/-- The trivial vector bundle class $1 = [\mathcal{O}_X^{\oplus r}]$ is étale-trivializable (via
$\mathrm{id}_X : X \to X$). -/
@[simp]
theorem isEtaleTrivializable_one (X : Scheme.{u}) (r : ℕ) :
    (1 : VectorBundleClass X r).IsEtaleTrivializable :=
  ⟨X, 𝟙 X, inferInstance, pullback_one (𝟙 X)⟩

/-- Étale trivializability is preserved by contravariant pullback along any morphism of schemes
$f : Y \to X$. -/
theorem IsEtaleTrivializable.pullback {c : VectorBundleClass X r}
    (hc : c.IsEtaleTrivializable) (f : Y ⟶ X) : (c.pullback f).IsEtaleTrivializable := by
  obtain ⟨X', π, hπ, htriv⟩ := hc
  let := hπ
  refine ⟨Limits.pullback f π, Limits.pullback.fst f π, inferInstance, ?_⟩
  rw [pullback_comp, Limits.pullback.condition, ← pullback_comp, htriv, pullback_one]

/-- Étale trivializability is closed under direct sums $\oplus$. -/
theorem IsEtaleTrivializable.directSum {c₁ : VectorBundleClass X r₁}
    {c₂ : VectorBundleClass X r₂} (hc₁ : c₁.IsEtaleTrivializable)
    (hc₂ : c₂.IsEtaleTrivializable) : (directSum c₁ c₂).IsEtaleTrivializable := by
  obtain ⟨Y₁, π₁, hπ₁, htriv₁⟩ := hc₁
  obtain ⟨Y₂, π₂, hπ₂, htriv₂⟩ := hc₂
  let := hπ₁; let := hπ₂
  refine ⟨Limits.pullback π₁ π₂, Limits.pullback.fst π₁ π₂ ≫ π₁, inferInstance, ?_⟩
  rw [pullback_directSum, ← pullback_comp, htriv₁, pullback_one, Limits.pullback.condition,
    ← pullback_comp, htriv₂, pullback_one, directSum_one_one]

end Permanence

end VectorBundleClass

/-! ### 7. Matrix coordinates on free finite locally free sheaves -/

namespace FiniteLocallyFreeSheaf

section FreeHomMatrix

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {I J : Type u} [Fintype I] [Fintype J]

/-- Coordinate matrix `Matrix J I Γ(X, ⊤)` of a morphism `𝒪_X^I ⟶ 𝒪_X^J` of finite free sheaves,
whose `i`-th column is the coordinate vector of the image of the `i`-th basis section. -/
@[expose]
def freeHomMatrix (φ : free X I ⟶ free X J) : Matrix J I Γ(X, ⊤) :=
  fun j i ↦ unitHomFreeEquiv X J ((freeBicone X I).ι i ≫ φ.hom) j

/-- `freeHomMatrix` is a left inverse to `freeMatrixHom` on free sheaves. -/
@[simp]
theorem freeHomMatrix_freeMatrixHom (A : Matrix J I Γ(X, ⊤)) :
    freeHomMatrix (freeMatrixHom A) = A := by
  ext j i
  dsimp only [freeHomMatrix]
  rw [show (freeBicone X I).ι i ≫ (freeMatrixHom A).hom = _ from ιFree_freeMatrixHom A i,
    AddEquiv.apply_symm_apply]

/-- `freeMatrixHom` is a left inverse to `freeHomMatrix` on free sheaves. -/
@[simp]
theorem freeMatrixHom_freeHomMatrix (φ : free X I ⟶ free X J) :
    freeMatrixHom (freeHomMatrix φ) = φ :=
  free_hom_ext fun i ↦
    (ιFree_freeMatrixHom _ i).trans ((unitHomFreeEquiv X J).symm_apply_apply _)

/-- Additivity of `freeHomMatrix` on morphisms of free sheaves. -/
@[simp]
theorem freeHomMatrix_add (φ ψ : free X I ⟶ free X J) :
    freeHomMatrix (φ + ψ) = freeHomMatrix φ + freeHomMatrix ψ := by
  ext j i
  dsimp only [freeHomMatrix, Matrix.add_apply]
  have hcomp : (freeBicone X I).ι i ≫ (φ + ψ).hom =
      ((freeBicone X I).ι i ≫ φ.hom) + ((freeBicone X I).ι i ≫ ψ.hom) :=
    Preadditive.comp_add (C := X.Modules) _ _ _ _ _ _
  rw [hcomp, map_add, Pi.add_apply]

end FreeHomMatrix

namespace FixedRank

section MatrixCoordinates

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  (pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

variable {X Y : Scheme.{u}} {r : ℕ}

/-- Endomorphism of `FixedRank.free X r` defined by an $r \times r$ matrix over $\Gamma(X, \top)$,
acting on basis coordinates via column vectors. -/
@[expose]
def freeMatrixHom (A : Matrix (Fin r) (Fin r) Γ(X, ⊤)) :
    free X r ⟶ free X r :=
  ObjectProperty.homMk
    (eqToHom (free_obj X r) ≫
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom
        (A.submatrix ULift.down ULift.down) ≫
      eqToHom (free_obj X r).symm)

/-- Coordinate matrix `Matrix (Fin r) (Fin r) Γ(X, ⊤)` of an endomorphism of
`FixedRank.free X r`. -/
@[expose]
def freeHomMatrix (φ : free X r ⟶ free X r) : Matrix (Fin r) (Fin r) Γ(X, ⊤) :=
  (FiniteLocallyFreeSheaf.freeHomMatrix
    (eqToHom (free_obj X r).symm ≫ φ.hom ≫ eqToHom (free_obj X r))).submatrix ULift.up ULift.up

/-- `freeHomMatrix` is a left inverse to `freeMatrixHom` in `FixedRank X r`. -/
@[simp, grind =]
theorem freeHomMatrix_freeMatrixHom (A : Matrix (Fin r) (Fin r) Γ(X, ⊤)) :
    freeHomMatrix (freeMatrixHom A) = A := by
  ext i j
  dsimp only [freeHomMatrix, freeMatrixHom, ObjectProperty.homMk_hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp, FiniteLocallyFreeSheaf.freeHomMatrix_freeMatrixHom]
  rfl

/-- `freeMatrixHom` is a left inverse to `freeHomMatrix` in `FixedRank X r`. -/
@[simp, grind =]
theorem freeMatrixHom_freeHomMatrix (φ : free X r ⟶ free X r) :
    freeMatrixHom (freeHomMatrix φ) = φ := by
  apply ObjectProperty.hom_ext
  dsimp only [freeHomMatrix, freeMatrixHom, ObjectProperty.homMk_hom]
  have hsub : ((FiniteLocallyFreeSheaf.freeHomMatrix
      (eqToHom (free_obj X r).symm ≫ φ.hom ≫ eqToHom (free_obj X r))).submatrix
        ULift.up ULift.up).submatrix ULift.down ULift.down =
      FiniteLocallyFreeSheaf.freeHomMatrix
        (eqToHom (free_obj X r).symm ≫ φ.hom ≫ eqToHom (free_obj X r)) := rfl
  rw [hsub, FiniteLocallyFreeSheaf.freeMatrixHom_freeHomMatrix]
  simp

/-- `freeMatrixHom` sends the identity matrix `1` to the identity morphism `𝟙 (free X r)`. -/
@[simp, grind =]
theorem freeMatrixHom_one : freeMatrixHom (1 : Matrix (Fin r) (Fin r) Γ(X, ⊤)) = 𝟙 (free X r) := by
  apply ObjectProperty.hom_ext
  dsimp only [freeMatrixHom, ObjectProperty.homMk_hom]
  have hone : (1 : Matrix (Fin r) (Fin r) Γ(X, ⊤)).submatrix ULift.down ULift.down = 1 := by
    ext ⟨i⟩ ⟨j⟩
    simp [Matrix.one_apply]
  rw [hone, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom_one]
  simp

/-- `freeMatrixHom` sends the zero matrix `0` to the zero morphism. -/
@[simp, grind =]
theorem freeMatrixHom_zero : freeMatrixHom (0 : Matrix (Fin r) (Fin r) Γ(X, ⊤)) = 0 := by
  apply ObjectProperty.hom_ext
  dsimp only [freeMatrixHom, ObjectProperty.homMk_hom]
  have hzero : (0 : Matrix (Fin r) (Fin r) Γ(X, ⊤)).submatrix ULift.down ULift.down = 0 := rfl
  rw [hzero, FiniteLocallyFreeSheaf.freeMatrixHom_zero, zero_comp, comp_zero]
  rfl

/-- Matrix multiplication corresponds contravariantly to categorical morphism composition
(`freeMatrixHom (A * B) = freeMatrixHom B ≫ freeMatrixHom A`), hence covariantly to multiplication
in `End (free X r)` where `(φ * ψ).asHom = ψ.asHom ≫ φ.asHom`. -/
theorem freeMatrixHom_mul (A B : Matrix (Fin r) (Fin r) Γ(X, ⊤)) :
    freeMatrixHom (A * B) = freeMatrixHom B ≫ freeMatrixHom A := by
  apply ObjectProperty.hom_ext
  dsimp only [freeMatrixHom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
  have hmul : (A * B).submatrix ULift.down ULift.down =
      A.submatrix ULift.down ULift.down * B.submatrix ULift.down ULift.down := by
    ext ⟨i⟩ ⟨j⟩
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.ulift.sum_comp (fun k : Fin r ↦ A i k * B k j)).symm
  rw [hmul, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom_mul]
  simp

/-- Additivity of `freeHomMatrix` on endomorphisms of `FixedRank.free X r`. -/
@[simp, grind =]
theorem freeHomMatrix_add (φ ψ : free X r ⟶ free X r) :
    freeHomMatrix (φ + ψ) = freeHomMatrix φ + freeHomMatrix ψ := by
  ext i j
  dsimp only [freeHomMatrix, Matrix.submatrix_apply, Matrix.add_apply]
  have hadd : (φ + ψ).hom = φ.hom + ψ.hom := rfl
  rw [hadd, Preadditive.add_comp, Preadditive.comp_add, FiniteLocallyFreeSheaf.freeHomMatrix_add,
    Matrix.add_apply]

/-- Additivity of `freeMatrixHom` on square matrices over `Γ(X, ⊤)`. -/
theorem freeMatrixHom_add (A B : Matrix (Fin r) (Fin r) Γ(X, ⊤)) :
    freeMatrixHom (A + B) = freeMatrixHom A + freeMatrixHom B := by
  have hinj : Function.Injective (freeHomMatrix (X := X) (r := r)) :=
    Function.LeftInverse.injective freeMatrixHom_freeHomMatrix
  apply hinj
  rw [freeHomMatrix_add, freeHomMatrix_freeMatrixHom, freeHomMatrix_freeMatrixHom,
    freeHomMatrix_freeMatrixHom]

variable (X r) in
/-- Canonical ring isomorphism $\mathrm{End}_{\mathcal{O}_X}(\mathcal{O}_X^{\oplus r})
\xrightarrow{\sim} \mathrm{M}_r(\Gamma(X, \mathcal{O}_X))$ via column-vector coordinates. -/
@[expose]
def freeEndRingEquivMatrix : End (free X r) ≃+* Matrix (Fin r) (Fin r) Γ(X, ⊤) where
  toFun φ := freeHomMatrix φ.asHom
  invFun A := End.of (freeMatrixHom A)
  left_inv φ := by ext : 1; exact freeMatrixHom_freeHomMatrix φ.asHom
  right_inv := freeHomMatrix_freeMatrixHom
  map_mul' φ ψ := by
    have hinj : Function.Injective (freeMatrixHom (X := X) (r := r)) :=
      Function.LeftInverse.injective freeHomMatrix_freeMatrixHom
    apply hinj
    rw [freeMatrixHom_mul, freeMatrixHom_freeHomMatrix, freeMatrixHom_freeHomMatrix,
      ← End.mul_asHom, freeMatrixHom_freeHomMatrix]
  map_add' φ ψ := freeHomMatrix_add φ.asHom ψ.asHom

/-- Forward evaluation of `freeEndRingEquivMatrix X r`. -/
@[simp, grind =]
theorem freeEndRingEquivMatrix_apply (φ : End (free X r)) :
    freeEndRingEquivMatrix X r φ = freeHomMatrix φ.asHom :=
  rfl

/-- Inverse evaluation of `freeEndRingEquivMatrix X r`. -/
@[simp, grind =]
theorem freeEndRingEquivMatrix_symm_apply (A : Matrix (Fin r) (Fin r) Γ(X, ⊤)) :
    (freeEndRingEquivMatrix X r).symm A = End.of (freeMatrixHom A) :=
  rfl

variable (X r) in
/-- Canonical group isomorphism $\mathrm{Aut}_{\mathcal{O}_X}(\mathcal{O}_X^{\oplus r})
\xrightarrow{\sim} \mathrm{GL}_r(\Gamma(X, \mathcal{O}_X))$ restricting `freeEndRingEquivMatrix`
to units. -/
@[expose]
def freeAutMulEquivGL : Aut (free X r) ≃* Matrix.GeneralLinearGroup (Fin r) Γ(X, ⊤) :=
  (Aut.unitsEndEquivAut (free X r)).symm.trans
    (Units.mapEquiv (freeEndRingEquivMatrix X r).toMulEquiv)

/-- Underlying matrix of `freeAutMulEquivGL X r e`. -/
@[simp, grind =]
theorem coe_freeAutMulEquivGL_apply (e : Aut (free X r)) :
    (freeAutMulEquivGL X r e : Matrix (Fin r) (Fin r) Γ(X, ⊤)) = freeHomMatrix e.asIso.hom :=
  rfl

/-- Forward morphism of `(freeAutMulEquivGL X r).symm A`. -/
@[simp, grind =]
theorem freeAutMulEquivGL_symm_apply_hom (A : Matrix.GeneralLinearGroup (Fin r) Γ(X, ⊤)) :
    ((freeAutMulEquivGL X r).symm A).asIso.hom =
      freeMatrixHom (A : Matrix (Fin r) (Fin r) Γ(X, ⊤)) :=
  rfl

/-- Inverse morphism of `(freeAutMulEquivGL X r).symm A`. -/
@[simp, grind =]
theorem freeAutMulEquivGL_symm_apply_inv (A : Matrix.GeneralLinearGroup (Fin r) Γ(X, ⊤)) :
    ((freeAutMulEquivGL X r).symm A).asIso.inv =
      freeMatrixHom ((A⁻¹ : Matrix.GeneralLinearGroup (Fin r) Γ(X, ⊤)) :
        Matrix (Fin r) (Fin r) Γ(X, ⊤)) :=
  rfl

/-- Through `pullbackFreeIso f r`, pulling back `freeMatrixHom A` along $f : Y \to X$ yields
`freeMatrixHom` of the entrywise image of $A$ under $f^\sharp : \Gamma(X, \top) \to
\Gamma(Y, \top)$. -/
@[reassoc]
theorem pullback_map_freeMatrixHom (f : Y ⟶ X) (A : Matrix (Fin r) (Fin r) Γ(X, ⊤)) :
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).map
        (freeMatrixHom A) ≫ (pullbackFreeIso f r).hom =
      (pullbackFreeIso f r).hom ≫ freeMatrixHom (A.map f.appTop.hom) := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  let eMod : ((Scheme.Modules.pullback f).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free
        X (ULift.{u} (Fin r))).obj : Y.Modules) ≅
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free Y (ULift.{u} (Fin r))).obj :=
    SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin r))
  have h : (Scheme.Modules.pullback f).map
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom
        (A.submatrix ULift.down ULift.down)).hom ≫ eMod.hom =
      eMod.hom ≫ (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom
        ((A.map f.appTop.hom).submatrix ULift.down ULift.down)).hom :=
    pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom f (A.submatrix ULift.down ULift.down)
  have hIso : (pullbackFreeIso f r).hom.hom.hom =
      eqToHom (by
        rw [pullback_obj_obj,
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj, free_obj]) ≫
        eMod.hom ≫ eqToHom (by rw [free_obj]) := rfl
  have hL : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).map
        (freeMatrixHom A) ≫ (pullbackFreeIso f r).hom).hom.hom =
      eqToHom (by
        rw [pullback_obj_obj,
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj, free_obj]) ≫
        ((Scheme.Modules.pullback f).map
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom
            (A.submatrix ULift.down ULift.down)).hom ≫
          eMod.hom) ≫
        eqToHom (by rw [free_obj]) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      hIso, pullback_map_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_map_hom]
    dsimp only [freeMatrixHom, ObjectProperty.homMk_hom]
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
      Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have hR : ((pullbackFreeIso f r).hom ≫ freeMatrixHom (A.map f.appTop.hom)).hom.hom =
      eqToHom (by
        rw [pullback_obj_obj,
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj, free_obj]) ≫
        (eMod.hom ≫ (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom
          ((A.map f.appTop.hom).submatrix ULift.down ULift.down)).hom) ≫
        eqToHom (by rw [free_obj]) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hIso]
    dsimp only [freeMatrixHom, ObjectProperty.homMk_hom]
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hL, hR, h]

/-- Group homomorphism $\mathrm{Aut}_{\mathcal{O}_X}(\mathcal{O}_X^{\oplus r}) \to
\mathrm{Aut}_{\mathcal{O}_Y}(\mathcal{O}_Y^{\oplus r})$ induced by pullback along $f : Y \to X$
conjugated by `pullbackFreeIso f r`. -/
@[expose]
def pullbackFreeAutHom (f : Y ⟶ X) (r : ℕ) : Aut (free X r) →* Aut (free Y r) :=
  (Aut.autMulEquivOfIso (pullbackFreeIso f r)).toMonoidHom.comp
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).mapAut (free X r))

/-- Underlying isomorphism of `pullbackFreeAutHom f r e`. -/
@[simp, grind =]
theorem pullbackFreeAutHom_apply_asIso (f : Y ⟶ X) (r : ℕ) (e : Aut (free X r)) :
    (pullbackFreeAutHom f r e).asIso =
      (pullbackFreeIso f r).symm ≪≫
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).mapIso e.asIso ≪≫
          pullbackFreeIso f r :=
  rfl

/-- `freeAutMulEquivGL` intertwines `pullbackFreeAutHom f r` with entrywise application of
$f^\sharp : \Gamma(X, \top) \to \Gamma(Y, \top)$ on general linear groups. -/
@[simp, grind =]
theorem freeAutMulEquivGL_pullbackFreeAutHom (f : Y ⟶ X) (r : ℕ) (e : Aut (free X r)) :
    freeAutMulEquivGL Y r (pullbackFreeAutHom f r e) =
      Matrix.GeneralLinearGroup.map f.appTop.hom (freeAutMulEquivGL X r e) := by
  obtain ⟨A, rfl⟩ := (freeAutMulEquivGL X r).symm.surjective e
  rw [MulEquiv.apply_symm_apply]
  apply (freeAutMulEquivGL Y r).symm.injective
  rw [MulEquiv.symm_apply_apply]
  ext : 1
  apply Iso.ext
  rw [pullbackFreeAutHom_apply_asIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, freeAutMulEquivGL_symm_apply_hom, freeAutMulEquivGL_symm_apply_hom,
    pullback_map_freeMatrixHom, Iso.inv_hom_id_assoc]
  rfl

end MatrixCoordinates

end FixedRank

end FiniteLocallyFreeSheaf

end

end PaperLib.AlgebraicGeometry
