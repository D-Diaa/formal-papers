module

public import PaperLib.AlgebraicGeometry.ArtinModuli.PowerSeriesHull
public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull
public import PaperLib.AlgebraicGeometry.DeformationTheory.CotangentCohomology
public import PaperLib.AlgebraicGeometry.DeformationTheory.EmbeddedHilbert
public import PaperLib.AlgebraicGeometry.DeformationTheory.HullMorphism
public import Mathlib.RingTheory.Derivation.Basic

import PaperLib.AlgebraicGeometry.DeformationTheory.ObstructionTheory

/-!
# Schlessinger Pro-Representability, Cotangent `T^i` Spaces, Kodaira–Spencer, and Equisingularity

This module develops the unified Artin-ring and cotangent deformation theory for algebraic schemes
and singularities over arbitrary rings and fields, strictly under standard Lean axioms:

1. **Pro-represented Artin-ring functors and Schlessinger representability criteria**:
   for an augmented `W`-algebra `(R, [Algebra R k], [IsScalarTower W R k])`, the pro-represented
   functor `PaperLib.AlgebraicGeometry.proRepresentedFunctor W R k : ArtinLocalAlg W k ⥤ Type _`
   satisfies Schlessinger's conditions `(H_0)`, `(H_1)`, `(H_2)`, and `(H_4)` unconditionally via
   `PreservesSchlessingerPullbacks`, its tangent space is canonically `k`-linearly isomorphic to
   `Derivation W R k` (`PaperLib.AlgebraicGeometry.proRepresentedTangentEquivDerivation`),
   `(H_3)` is equivalent to `Module.Finite k (Derivation W R k)`, pro-representability equals
   existence of a pro-representable miniversal hull together with `(H_4)`
   (`PaperLib.AlgebraicGeometry.isProRepresentable_iff_hasProRepresentableHull_and_h4`), and
   formal power series `MvPowerSeries (Fin d) k` pro-represent smooth `d`-dimensional unobstructed
   functors.
2. **Relative cotangent spaces `T^0, T^1, T^2` and embedded-to-abstract connecting sequence**:
   for any closed immersion `Spec (P ⧸ I₀) ↪ Spec P` over `Spec A`, the normal-to-`T^1` linear map
   `PaperLib.Algebra.normalToCotangentT1` connects embedded Hilbert deformations
   `I₀.NormalModule M` to abstract cotangent classes `Algebra.CotangentT1 A (P ⧸ I₀) M`, sits in
   the exact Jacobi–Zariski sequence after `PaperLib.Exal.jacobiZariskiConnectingHom`, is
   surjective whenever `P` is formally smooth over `A`
   (`PaperLib.Algebra.surjective_normalToCotangentT1_of_formallySmooth`), and intertwines
   `Ideal.quotientSpanSingletonIntrinsicNormalEquiv` with `RingTheory.quotientSpanToTjurina` on
   regular hypersurfaces.
3. **Algebraic Kodaira–Spencer maps (`kodairaSpencerOfFamily` and `hypersurfaceKodairaSpencer`)**:
   both the functorial Kodaira–Spencer map `Derivation W R k →ₗ[k] TangentSpace F` of any
   `R`-family (`PaperLib.AlgebraicGeometry.kodairaSpencerOfFamily`), with infinitesimal
   smoothness, hull, and isomorphism criteria for unobstructed functors, and the cotangent
   Kodaira–Spencer map `PaperLib.Algebra.hypersurfaceKodairaSpencer` into `T^1(B₀ / k)` via
   coefficient differentiation `PaperLib.MvPolynomial.coeffDeriv`, proved equal to Tjurina
   projection under `MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars`.
4. **Kas–Schlessinger versal hypersurface families and equisingular / equimultiple subspaces**:
   linear affine families `PaperLib.Algebra.versalHypersurfaceFamily f₀ g` (`f₀ + ∑ i, t_i g_i`),
   exact evaluation of `hypersurfaceKodairaSpencer` on coordinate tangent vectors `∂ / ∂t_i`, the
   Kas–Schlessinger criterion characterizing surjectivity and bijectivity of the Kodaira–Spencer
   map by spanning and basis properties in `MvPolynomial.TjurinaAlgebra f₀`, equisingular and
   equimultiple deformation submodules (`PaperLib.Algebra.equisingularTjurinaSubmodule`,
   `PaperLib.Algebra.equisingularCotangentT1Submodule`), and the explicit cusp-versus-tacnode
   dichotomy (`A_2` cusp `x^3 + y^2` has trivial equimultiple `T^1` subspace while `A_3` tacnode
   `x^4 + y^2` has nontrivial equimultiple deformation `[x^2] ≠ 0`).

## Main definitions

* `PaperLib.AlgebraicGeometry.AugmentedArtinHom`,
  `PaperLib.AlgebraicGeometry.proRepresentedFunctor`,
  `PaperLib.AlgebraicGeometry.proRepresentedTangentEquivDerivation`,
  `PaperLib.AlgebraicGeometry.proRepresentedMap`,
  `PaperLib.AlgebraicGeometry.HasProRepresentableHull`,
  `PaperLib.AlgebraicGeometry.IsProRepresentable`,
  `PaperLib.AlgebraicGeometry.mvPowerSeriesAugAlgebra`,
  `PaperLib.AlgebraicGeometry.mvPowerSeriesProRepEquiv`
* `PaperLib.Algebra.normalToCotangentT1`
* `PaperLib.AlgebraicGeometry.kodairaSpencerOfFamily`,
  `PaperLib.MvPolynomial.coeffDeriv`,
  `PaperLib.Algebra.hypersurfaceKodairaSpencer`
* `PaperLib.Algebra.polyOriginAugAlgebra`,
  `PaperLib.Algebra.versalHypersurfaceFamily`,
  `PaperLib.Algebra.originPartials`,
  `PaperLib.Algebra.equisingularTjurinaSubmodule`,
  `PaperLib.Algebra.equisingularCotangentT1Submodule`,
  `PaperLib.Algebra.equimultipleTjurinaSubmodule`

## Main results

* `PaperLib.AlgebraicGeometry.hasSchlessingerH3_proRepresentedFunctor_iff`,
  `PaperLib.AlgebraicGeometry.isProRepresentable_iff_hasProRepresentableHull_and_h4`,
  `PaperLib.AlgebraicGeometry.unitOrbit_hasHull_not_proRepresentable`
* `PaperLib.Algebra.exact_normalToCotangentT1_pullback`,
  `PaperLib.Algebra.surjective_normalToCotangentT1_of_formallySmooth`,
  `PaperLib.Algebra.hypersurfaceCotangentT1EquivTjurina_normalToCotangentT1`
* `PaperLib.AlgebraicGeometry.isSmallExtSmooth_iff_surjective_kodairaSpencerOfFamily`,
  `PaperLib.AlgebraicGeometry.isHullMorphism_iff_bijective_kodairaSpencerOfFamily`,
  `PaperLib.Algebra.hypersurfaceCotangentT1EquivTjurinaScalars_kodairaSpencer`
* `PaperLib.Algebra.kodairaSpencer_versalHypersurfaceFamily_tjurina`,
  `PaperLib.Algebra.surjective_kodairaSpencer_versalHypersurfaceFamily_iff`,
  `PaperLib.Algebra.bijective_kodairaSpencer_versalHypersurfaceFamily_iff`,
  `PaperLib.Algebra.cusp_equimultiple_eq_bot_and_tacnode_nontrivial`

## References

* S. Lichtenbaum and M. Schlessinger, *The Cotangent Complex of a Morphism*,
  Trans. Amer. Math. Soc. 128 (1967), 41–70. DOI: 10.1090/s0002-9947-1967-0209339-1.
* M. Schlessinger, *Functors of Artin Rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
  DOI: 10.1090/s0002-9947-1968-0217093-3.
* L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Math. 239,
  Springer-Verlag, Berlin, 1971. DOI: 10.1007/bfb0059052.
* A. Kas and M. Schlessinger, *On the Versal Deformation of a Complex Space with an Isolated
  Singularity*, Math. Ann. 196 (1972), 23–29.
* J. Wahl, *Equisingular Deformations of Plane Algebroid Curves*, Amer. J. Math. 96 (1974),
  529–577.
* E. Sernesi, *Deformations of Algebraic Schemes*, Grundlehren Math. Wiss. 334,
  Springer-Verlag, Berlin, 2006. DOI: 10.1007/978-3-540-30615-3.
* R. Hartshorne, *Deformation Theory*, Grad. Texts in Math. 257, Springer, New York, 2009.
  DOI: 10.1007/978-1-4419-1596-2.
* D. Huybrechts and R. P. Thomas, *Deformation-obstruction theory for complexes via Atiyah and
  Kodaira–Spencer classes*, Math. Ann. 346 (2010), 545–569. DOI: 10.1007/s00208-009-0397-6.
-/

public section

noncomputable section

open AlgebraicGeometry
open CategoryTheory Opposite
open TauCeti.Deformation
open scoped PaperLib.Exal

namespace PaperLib

/-! ### 1. Pro-Represented Artin Functors, Derivation Duality, and Schlessinger Criteria -/

namespace AlgebraicGeometry

section ProRepresentability

universe u v w

/-- Augmented `W`-algebra homomorphisms `(R, ε) → (A, π_A)` into an Artin local `W`-algebra
`A : ArtinLocalAlg W k`, where `ε = IsScalarTower.toAlgHom W R k`. -/
@[ext]
structure AugmentedArtinHom (W : Type u) [CommRing W] (R : Type w) [CommRing R] [Algebra W R]
    (k : Type v) [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    (A : ArtinLocalAlg W k) : Type (max v w) where
  /-- The underlying `W`-algebra homomorphism `R →ₐ[W] A.obj.left`. -/
  toAlgHom : R →ₐ[W] A.obj.left
  /-- Compatibility with the residue-field augmentations `A.augmentation ∘ toAlgHom = ε`. -/
  augmentation_comp : A.augmentation.comp toAlgHom = IsScalarTower.toAlgHom W R k

/-- Evaluation of `A.augmentation` on `f.toAlgHom r` recovers `algebraMap R k r`. -/
@[simp, grind =]
theorem AugmentedArtinHom.augmentation_apply {W : Type u} [CommRing W] {R : Type w} [CommRing R]
    [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    {A : ArtinLocalAlg W k} (f : AugmentedArtinHom W R k A) (r : R) :
    A.augmentation (f.toAlgHom r) = algebraMap R k r :=
  AlgHom.congr_fun f.augmentation_comp r

/-- Postcomposing an `AugmentedArtinHom` with a morphism `φ : A ⟶ B` in `ArtinLocalAlg W k`. -/
@[expose]
def AugmentedArtinHom.map {W : Type u} [CommRing W] {R : Type w} [CommRing R] [Algebra W R]
    {k : Type v} [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    {A B : ArtinLocalAlg W k} (φ : A ⟶ B) (f : AugmentedArtinHom W R k A) :
    AugmentedArtinHom W R k B where
  toAlgHom := φ.hom.left.hom.comp f.toAlgHom
  augmentation_comp := by
    ext r
    change B.augmentation (φ.hom.left.hom (f.toAlgHom r)) = algebraMap R k r
    rw [ArtinLocalAlg.augmentation_hom_apply, f.augmentation_apply]

/-- Underlying algebra map of `f.map φ`. -/
@[simp, grind =]
theorem AugmentedArtinHom.map_toAlgHom {W : Type u} [CommRing W] {R : Type w} [CommRing R]
    [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    {A B : ArtinLocalAlg W k} (φ : A ⟶ B) (f : AugmentedArtinHom W R k A) :
    (f.map φ).toAlgHom = φ.hom.left.hom.comp f.toAlgHom := rfl

/-- **Pro-represented functor** `h_R : ArtinLocalAlg W k ⥤ Type (max v w)` associated to an
augmented `W`-algebra `(R, k)`. -/
@[expose]
def proRepresentedFunctor (W : Type u) [CommRing W] (R : Type w) [CommRing R] [Algebra W R]
    (k : Type v) [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k] :
    ArtinLocalAlg W k ⥤ Type (max v w) where
  obj A := AugmentedArtinHom W R k A
  map φ := ↾AugmentedArtinHom.map φ
  map_id A := ConcreteCategory.hom_ext _ _ fun f ↦ AugmentedArtinHom.ext <| by
    ext r; exact ArtinLocalAlg.id_hom_left_hom_apply (f.toAlgHom r)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun f ↦ AugmentedArtinHom.ext rfl

/-- Object evaluation of `proRepresentedFunctor W R k`. -/
@[simp, grind =]
theorem proRepresentedFunctor_obj (W : Type u) [CommRing W] (R : Type w) [CommRing R]
    [Algebra W R] (k : Type v) [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    (A : ArtinLocalAlg W k) :
    (proRepresentedFunctor W R k).obj A = AugmentedArtinHom W R k A := rfl

/-- Morphism action of `proRepresentedFunctor W R k`. -/
@[simp, grind =]
theorem proRepresentedFunctor_map_toAlgHom {W : Type u} [CommRing W] {R : Type w} [CommRing R]
    [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    {A B : ArtinLocalAlg W k} (φ : A ⟶ B) (f : (proRepresentedFunctor W R k).obj A) :
    (dsimp% ((proRepresentedFunctor W R k).map φ f).toAlgHom) =
      φ.hom.left.hom.comp f.toAlgHom := rfl

/-- Unique element of `(proRepresentedFunctor W R k).obj (ArtinLocalAlg.residue W k)`. -/
instance instUniqueProRepresentedResidue (W : Type u) [CommRing W] (R : Type w) [CommRing R]
    [Algebra W R] (k : Type v) [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k] :
    Unique ((proRepresentedFunctor W R k).obj (ArtinLocalAlg.residue W k)) where
  default :=
    { toAlgHom := IsScalarTower.toAlgHom W R k
      augmentation_comp := by
        rw [ArtinLocalAlg.augmentation_residue]
        exact AlgHom.id_comp _ }
  uniq f := AugmentedArtinHom.ext <| AlgHom.ext fun r ↦ by
    have h := f.augmentation_apply r
    rw [ArtinLocalAlg.augmentation_residue] at h
    exact h

/-- Every `proRepresentedFunctor W R k` satisfies Schlessinger's connectedness axiom `(H_0)`. -/
instance instHasSchlessingerH0ProRepresentedFunctor (W : Type u) [CommRing W] (R : Type w)
    [CommRing R] [Algebra W R] (k : Type v) [Field k] [Algebra W k] [Algebra R k]
    [IsScalarTower W R k] :
    HasSchlessingerH0 (proRepresentedFunctor W R k) :=
  ⟨⟨inferInstance⟩⟩

/-- Every `proRepresentedFunctor W R k` preserves all fiber products along surjective morphisms in
`ArtinLocalAlg W k` (hence automatically satisfies `(H_1)`, `(H_2)`, and `(H_4)`). -/
instance instPreservesSchlessingerPullbacksProRepresentedFunctor (W : Type u) [CommRing W]
    (R : Type w) [CommRing R] [Algebra W R] (k : Type v) [Field k] [Algebra W k] [Algebra R k]
    [IsScalarTower W R k] :
    PreservesSchlessingerPullbacks (proRepresentedFunctor W R k) where
  bijective_pullback {A' A'' A} f g hg := by
    constructor
    · intro z₁ z₂ hz
      have h1 : (proRepresentedFunctor W R k).map (ArtinLocalAlg.pullbackFst f g hg) z₁ =
          (proRepresentedFunctor W R k).map (ArtinLocalAlg.pullbackFst f g hg) z₂ := by
        rw [← schlessingerPullbackMap_apply_fst, ← schlessingerPullbackMap_apply_fst, hz]
      have h2 : (proRepresentedFunctor W R k).map (ArtinLocalAlg.pullbackSnd f g hg) z₁ =
          (proRepresentedFunctor W R k).map (ArtinLocalAlg.pullbackSnd f g hg) z₂ := by
        rw [← schlessingerPullbackMap_apply_snd, ← schlessingerPullbackMap_apply_snd, hz]
      refine AugmentedArtinHom.ext (AlgHom.ext fun r ↦ Subtype.ext (Prod.ext ?_ ?_))
      · have hr1 := AlgHom.congr_fun (congrArg AugmentedArtinHom.toAlgHom h1) r
        exact (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _).symm.trans
          (hr1.trans (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _))
      · have hr2 := AlgHom.congr_fun (congrArg AugmentedArtinHom.toAlgHom h2) r
        exact (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _).symm.trans
          (hr2.trans (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _))
    · rintro ⟨⟨x₁, x₂⟩, hfg⟩
      have hcomp : ∀ r : R, f.hom.left.hom (x₁.toAlgHom r) = g.hom.left.hom (x₂.toAlgHom r) :=
        fun r ↦ AlgHom.congr_fun (congrArg AugmentedArtinHom.toAlgHom hfg) r
      let ψ : R →ₐ[W] (ArtinLocalAlg.pullback f g hg).obj.left :=
        { toFun := fun r ↦ ⟨(x₁.toAlgHom r, x₂.toAlgHom r), hcomp r⟩
          map_one' := Subtype.ext (Prod.ext (map_one x₁.toAlgHom) (map_one x₂.toAlgHom))
          map_mul' := fun r s ↦
            Subtype.ext (Prod.ext (map_mul x₁.toAlgHom r s) (map_mul x₂.toAlgHom r s))
          map_zero' := Subtype.ext (Prod.ext (map_zero x₁.toAlgHom) (map_zero x₂.toAlgHom))
          map_add' := fun r s ↦
            Subtype.ext (Prod.ext (map_add x₁.toAlgHom r s) (map_add x₂.toAlgHom r s))
          commutes' := fun w ↦
            Subtype.ext (Prod.ext (x₁.toAlgHom.commutes w) (x₂.toAlgHom.commutes w)) }
      let z : (proRepresentedFunctor W R k).obj (ArtinLocalAlg.pullback f g hg) :=
        { toAlgHom := ψ
          augmentation_comp := AlgHom.ext fun r ↦ by
            rw [AlgHom.comp_apply, ArtinLocalAlg.augmentation_pullback]
            exact (ArtinLocalAlg.pullbackAugmentation_apply f g (ψ r)).trans
              (x₁.augmentation_apply r) }
      refine ⟨z, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (schlessingerPullbackMap_apply_fst (proRepresentedFunctor W R k) f g hg z).trans
          (AugmentedArtinHom.ext (AlgHom.ext fun _ ↦
            ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _))
      · exact (schlessingerPullbackMap_apply_snd (proRepresentedFunctor W R k) f g hg z).trans
          (AugmentedArtinHom.ext (AlgHom.ext fun _ ↦
            ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _))

/-- Canonical **`k`-linear equivalence** identifying the Schlessinger tangent space
`TangentSpace (proRepresentedFunctor W R k)` with `Derivation W R k`. -/
def proRepresentedTangentEquivDerivation (W : Type u) [CommRing W] (R : Type w) [CommRing R]
    [Algebra W R] (k : Type v) [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k] :
    TangentSpace (proRepresentedFunctor W R k) ≃ₗ[k] Derivation W R k where
  toFun v :=
    { toFun := fun r ↦ (v.val.toAlgHom r : DualNumber k).snd
      map_add' := fun r s ↦ by
        change (v.val.toAlgHom (r + s) : DualNumber k).snd = _
        rw [map_add]; rfl
      map_smul' := fun w r ↦ by
        let f : R →ₐ[W] DualNumber k := v.val.toAlgHom
        change (f (w • r)).snd = w • (f r).snd
        rw [AlgHom.map_smul_of_tower, TrivSqZeroExt.snd_smul]
      map_one_eq_zero' := by
        change (v.val.toAlgHom 1 : DualNumber k).snd = 0
        rw [map_one]; rfl
      leibniz' := fun r s ↦ by
        let f : R →ₐ[W] DualNumber k := v.val.toAlgHom
        have hfst_r : (f r).fst = algebraMap R k r :=
          (ArtinLocalAlg.dualNumbers_augmentation_apply _).symm.trans (v.val.augmentation_apply r)
        have hfst_s : (f s).fst = algebraMap R k s :=
          (ArtinLocalAlg.dualNumbers_augmentation_apply _).symm.trans (v.val.augmentation_apply s)
        change (f (r * s)).snd = r • (f s).snd + s • (f r).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst_r, hfst_s, algebraMap_smul,
          op_smul_eq_smul, algebraMap_smul] }
  invFun D :=
    let φ₀ : R →ₐ[W] DualNumber k :=
      { toFun := fun r ↦ TrivSqZeroExt.inl (algebraMap R k r) + TrivSqZeroExt.inr (D r)
        map_one' := by
          rw [map_one, D.map_one_eq_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
        map_mul' := fun r s ↦ by
          apply TrivSqZeroExt.ext
          · simp
          · rw [Derivation.leibniz, _root_.Algebra.smul_def, _root_.Algebra.smul_def]
            simp [mul_comm, add_comm]
        map_zero' := by
          rw [map_zero, map_zero, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]
        map_add' := fun r s ↦ by
          apply TrivSqZeroExt.ext <;> simp
        commutes' := fun w ↦ by
          rw [← IsScalarTower.algebraMap_apply W R k w, D.map_algebraMap, TrivSqZeroExt.inr_zero,
            add_zero, TrivSqZeroExt.algebraMap_eq_inl'] }
    ⟨{ toAlgHom := φ₀
       augmentation_comp := by
         rw [ArtinLocalAlg.augmentation_dualNumbers]
         ext r
         exact add_zero _ }⟩
  left_inv v := by
    refine TangentSpace.ext (AugmentedArtinHom.ext (AlgHom.ext fun r ↦ ?_))
    have hfst : (v.val.toAlgHom r : DualNumber k).fst = algebraMap R k r :=
      (ArtinLocalAlg.dualNumbers_augmentation_apply _).symm.trans (v.val.augmentation_apply r)
    apply TrivSqZeroExt.ext
    · exact (add_zero _).trans hfst.symm
    · exact zero_add _
  right_inv D := by
    ext r
    exact zero_add (D r)
  map_add' u v := by
    ext r
    let toRes := ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k)
    have hsurj := ArtinLocalAlg.toResidue_surjective (ArtinLocalAlg.dualNumbers W k)
    have hcond : ∀ s : R, toRes.hom.left.hom (u.val.toAlgHom s) =
        toRes.hom.left.hom (v.val.toAlgHom s) := fun s ↦ by
      rw [ArtinLocalAlg.toResidue_hom_left_hom_apply, ArtinLocalAlg.toResidue_hom_left_hom_apply,
        u.val.augmentation_apply, v.val.augmentation_apply]
    let zAlg : R →ₐ[W] (ArtinLocalAlg.pullback toRes toRes hsurj).obj.left :=
      { toFun := fun s ↦ ⟨(u.val.toAlgHom s, v.val.toAlgHom s), hcond s⟩
        map_one' := Subtype.ext (Prod.ext (map_one u.val.toAlgHom) (map_one v.val.toAlgHom))
        map_mul' := fun a b ↦
          Subtype.ext (Prod.ext (map_mul u.val.toAlgHom a b) (map_mul v.val.toAlgHom a b))
        map_zero' := Subtype.ext (Prod.ext (map_zero u.val.toAlgHom) (map_zero v.val.toAlgHom))
        map_add' := fun a b ↦
          Subtype.ext (Prod.ext (map_add u.val.toAlgHom a b) (map_add v.val.toAlgHom a b))
        commutes' := fun w ↦
          Subtype.ext (Prod.ext (u.val.toAlgHom.commutes w) (v.val.toAlgHom.commutes w)) }
    let z : (proRepresentedFunctor W R k).obj (ArtinLocalAlg.pullback toRes toRes hsurj) :=
      { toAlgHom := zAlg
        augmentation_comp := by
          ext s
          change (ArtinLocalAlg.pullback toRes toRes hsurj).augmentation (zAlg s) =
            algebraMap R k s
          rw [ArtinLocalAlg.augmentation_pullback_apply]
          exact u.val.augmentation_apply s }
    have h1 : (proRepresentedFunctor W R k).map
        (ArtinLocalAlg.pullbackFst toRes toRes hsurj) z = u.val :=
      AugmentedArtinHom.ext (AlgHom.ext fun _ ↦
        ArtinLocalAlg.pullbackFst_hom_left_hom_apply toRes toRes hsurj _)
    have h2 : (proRepresentedFunctor W R k).map
        (ArtinLocalAlg.pullbackSnd toRes toRes hsurj) z = v.val :=
      AugmentedArtinHom.ext (AlgHom.ext fun _ ↦
        ArtinLocalAlg.pullbackSnd_hom_left_hom_apply toRes toRes hsurj _)
    have hadd := TangentSpace.add_val_of_map (proRepresentedFunctor W R k) h1 h2
    change (((u + v).val.toAlgHom r : DualNumber k)).snd = _
    rw [hadd]
    change ((ArtinLocalAlg.addDualNumbers W k).hom.left.hom (z.toAlgHom r) : DualNumber k).snd = _
    rw [ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, add_apply]
    rfl
  map_smul' c v := by
    ext r
    change (((c • v).val.toAlgHom r : DualNumber k)).snd =
      c * (v.val.toAlgHom r : DualNumber k).snd
    change ((ArtinLocalAlg.scaleDualNumbers W c).hom.left.hom (v.val.toAlgHom r) :
      DualNumber k).snd = _
    rw [ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr]
    simp

/-- Evaluation of `proRepresentedTangentEquivDerivation` extracts the dual-number `ε`-component. -/
@[simp, grind =]
theorem proRepresentedTangentEquivDerivation_apply {W : Type u} [CommRing W] {R : Type w}
    [CommRing R] [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k]
    [IsScalarTower W R k] (v : TangentSpace (proRepresentedFunctor W R k)) (r : R) :
    proRepresentedTangentEquivDerivation W R k v r =
      (v.val.toAlgHom r : DualNumber k).snd := by
  unfold proRepresentedTangentEquivDerivation; rfl

/-- Inverse of `proRepresentedTangentEquivDerivation` evaluates `r ↦ inl (ε r) + inr (D r)`. -/
@[simp, grind =]
theorem proRepresentedTangentEquivDerivation_symm_toAlgHom_apply {W : Type u} [CommRing W]
    {R : Type w} [CommRing R] [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k]
    [IsScalarTower W R k] (D : Derivation W R k) (r : R) :
    (((proRepresentedTangentEquivDerivation W R k).symm D).val.toAlgHom r : DualNumber k) =
      TrivSqZeroExt.inl (algebraMap R k r) + TrivSqZeroExt.inr (D r) := by
  unfold proRepresentedTangentEquivDerivation; rfl

/-- `proRepresentedFunctor W R k` satisfies Schlessinger's finite-dimensional tangent condition
`(H_3)` if and only if `Derivation W R k` is finite-dimensional over `k`. -/
theorem hasSchlessingerH3_proRepresentedFunctor_iff (W : Type u) [CommRing W] (R : Type w)
    [CommRing R] [Algebra W R] (k : Type v) [Field k] [Algebra W k] [Algebra R k]
    [IsScalarTower W R k] :
    HasSchlessingerH3 (proRepresentedFunctor W R k) ↔ Module.Finite k (Derivation W R k) := by
  let e := proRepresentedTangentEquivDerivation W R k
  constructor
  · rintro ⟨hfin⟩
    exact Module.Finite.equiv e
  · intro hfin
    have : Module.Finite k (TangentSpace (proRepresentedFunctor W R k)) :=
      Module.Finite.equiv e.symm
    exact { finite_tangentSpace := this }

/-- Contravariant functoriality of `proRepresentedFunctor` along an augmented `W`-algebra map
`f : R₁ →ₐ[W] R₂`. -/
def proRepresentedMap {W : Type u} [CommRing W] {R₁ R₂ : Type w} [CommRing R₁] [CommRing R₂]
    [Algebra W R₁] [Algebra W R₂] {k : Type v} [Field k] [Algebra W k]
    [Algebra R₁ k] [Algebra R₂ k] [IsScalarTower W R₁ k] [IsScalarTower W R₂ k]
    (f : R₁ →ₐ[W] R₂)
    (hf : (IsScalarTower.toAlgHom W R₂ k).comp f = IsScalarTower.toAlgHom W R₁ k) :
    proRepresentedFunctor W R₂ k ⟶ proRepresentedFunctor W R₁ k where
  app A := ↾fun g ↦
    { toAlgHom := g.toAlgHom.comp f
      augmentation_comp := by
        rw [← AlgHom.comp_assoc, g.augmentation_comp, hf] }
  naturality _ _ _ := rfl

/-- Underlying algebra homomorphism of `(proRepresentedMap f hf).app A g`. -/
@[grind =]
theorem proRepresentedMap_apply {W : Type u} [CommRing W] {R₁ R₂ : Type w} [CommRing R₁]
    [CommRing R₂] [Algebra W R₁] [Algebra W R₂] {k : Type v} [Field k] [Algebra W k]
    [Algebra R₁ k] [Algebra R₂ k] [IsScalarTower W R₁ k] [IsScalarTower W R₂ k]
    (f : R₁ →ₐ[W] R₂)
    (hf : (IsScalarTower.toAlgHom W R₂ k).comp f = IsScalarTower.toAlgHom W R₁ k)
    (A : ArtinLocalAlg W k) (g : AugmentedArtinHom W R₂ k A) :
    ((proRepresentedMap f hf).app A g).toAlgHom = g.toAlgHom.comp f := by
  unfold proRepresentedMap; rfl

/-- `F : ArtinLocalAlg W k ⥤ Type v` **admits a pro-representable miniversal hull** if there exists
a complete Noetherian local `W`-algebra `(R, 𝔪_R)` augmented to `k` with kernel `𝔪_R` and a
miniversal hull `η : proRepresentedFunctor W R k ⟶ F`. -/
@[expose]
def HasProRepresentableHull {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
    (F : ArtinLocalAlg W k ⥤ Type v) [HasSchlessingerH0 F] [HasSchlessingerH2 F] : Prop :=
  ∃ (R : Type v) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
    (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R) (_ : Algebra W R)
    (_ : Algebra R k) (_ : IsScalarTower W R k),
    RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R ∧
      ∃ η : proRepresentedFunctor W R k ⟶ F, IsMiniversalHull η

/-- `F : ArtinLocalAlg W k ⥤ Type v` is **pro-representable** if there exists a complete Noetherian
local `W`-algebra `(R, 𝔪_R)` augmented to `k` with kernel `𝔪_R` and a natural isomorphism
`proRepresentedFunctor W R k ≅ F`. -/
@[expose]
def IsProRepresentable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
    (F : ArtinLocalAlg W k ⥤ Type v) : Prop :=
  ∃ (R : Type v) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
    (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R) (_ : Algebra W R)
    (_ : Algebra R k) (_ : IsScalarTower W R k),
    RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R ∧
      Nonempty (proRepresentedFunctor W R k ≅ F)

/-- **Schlessinger's Pro-Representability Criterion** (`(H_4)` characterization): a functor
`F : ArtinLocalAlg W k ⥤ Type v` satisfying `(H_0)` and `(H_2)` is pro-representable if and only if
it admits a pro-representable miniversal hull and satisfies `(H_4)`. -/
theorem isProRepresentable_iff_hasProRepresentableHull_and_h4 {W : Type u} [CommRing W]
    {k : Type v} [Field k] [Algebra W k] (F : ArtinLocalAlg W k ⥤ Type v)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] :
    IsProRepresentable F ↔ HasProRepresentableHull F ∧ HasSchlessingerH4 F := by
  constructor
  · rintro ⟨R, _, _, _, _, _, _, _, hker, ⟨e⟩⟩
    have hH4 : HasSchlessingerH4 F := by
      rw [hasSchlessingerH4_iff]
      intro A' A f hf
      exact bijective_schlessingerPullbackMap_of_iso e f f hf.surjective
        ((PreservesSchlessingerPullbacks.toHasSchlessingerH4
          (proRepresentedFunctor W R k)).bijective_pullback_self_of_isSmallExtension f hf)
    refine ⟨⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hker, e.hom, ?_⟩, hH4⟩
    have : IsFormallySmoothNatTrans e.hom := isFormallySmoothNatTrans_of_isIso e.hom
    exact { bijective_differential := (schlessingerDifferentialEquiv e).bijective }
  · rintro ⟨⟨R, _, _, _, _, _, _, _, hker, η, _⟩, hH4⟩
    have hIso : IsIso η :=
      (isIso_iff_hasSchlessingerH4_of_isMiniversalHull η).mpr hH4
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hker, ⟨asIso η⟩⟩

/-- Constant-coefficient `R`-algebra structure on `k` over `MvPowerSeries (Fin d) k`. -/
@[expose, instance_reducible]
def mvPowerSeriesAugAlgebra (k : Type v) [Field k] (d : ℕ) :
    Algebra (MvPowerSeries (Fin d) k) k :=
  (MvPowerSeries.constantCoeff : MvPowerSeries (Fin d) k →+* k).toAlgebra

/-- Natural isomorphism identifying `proRepresentedFunctor k (MvPowerSeries (Fin d) k) k` with the
`d`-fold maximal-ideal power functor `A ↦ (Fin d → maximalIdeal A.obj.left)`. -/
def mvPowerSeriesProRepEquiv (k : Type v) [Field k] (d : ℕ) (A : ArtinLocalAlg k k) :
    (let _ := mvPowerSeriesAugAlgebra k d
     have : IsScalarTower k (MvPowerSeries (Fin d) k) k :=
       IsScalarTower.of_algebraMap_eq fun c ↦ (MvPowerSeries.constantCoeff_C c).symm
     (proRepresentedFunctor k (MvPowerSeries (Fin d) k) k).obj A) ≃
      (Fin d → IsLocalRing.maximalIdeal A.obj.left) := by
  let _ := mvPowerSeriesAugAlgebra k d
  have : IsScalarTower k (MvPowerSeries (Fin d) k) k :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (MvPowerSeries.constantCoeff_C c).symm
  let N := (ArtinLocalAlg.isNilpotent_maximalIdeal A).choose
  have hN : IsLocalRing.maximalIdeal A.obj.left ^ N = ⊥ :=
    (ArtinLocalAlg.isNilpotent_maximalIdeal A).choose_spec
  refine
    { toFun := fun f i ↦
        ⟨f.toAlgHom (MvPowerSeries.X i), by
          rw [← A.ker_augmentation, RingHom.mem_ker, f.augmentation_apply]
          exact MvPowerSeries.constantCoeff_X i⟩
      invFun := fun a ↦
        { toAlgHom := mvPowerSeriesEvalOfNilpotent hN (fun i ↦ (a i).1) (fun i ↦ (a i).2)
          augmentation_comp := by
            have hmaxk : IsLocalRing.maximalIdeal k ^ 1 = ⊥ := by
              simp [IsLocalRing.maximalIdeal_eq_bot]
            have h0mem : ∀ _ : Fin d, (0 : k) ∈ IsLocalRing.maximalIdeal k := fun _ ↦ zero_mem _
            refine (mvPowerSeriesEvalOfNilpotent_unique hmaxk (fun _ ↦ 0) h0mem _ fun i ↦ ?_).trans
              (mvPowerSeriesEvalOfNilpotent_unique hmaxk (fun _ ↦ 0) h0mem _ fun i ↦
                MvPowerSeries.constantCoeff_X i).symm
            rw [AlgHom.comp_apply, mvPowerSeriesEvalOfNilpotent_X hN]
            exact A.augmentation_eq_zero_iff.mpr (a i).2 }
      left_inv := fun f ↦ AugmentedArtinHom.ext <| by
        symm
        refine mvPowerSeriesEvalOfNilpotent_unique hN (fun i ↦ f.toAlgHom (MvPowerSeries.X i))
          (fun i ↦ ?_) f.toAlgHom (fun _ ↦ rfl)
        exact A.augmentation_eq_zero_iff.mp
          ((f.augmentation_apply (MvPowerSeries.X i)).trans (MvPowerSeries.constantCoeff_X i))
      right_inv := fun a ↦ by
        funext i
        apply Subtype.ext
        exact mvPowerSeriesEvalOfNilpotent_X hN (fun j ↦ (a j).1) (fun j ↦ (a j).2) i }

/-- Evaluation of `mvPowerSeriesProRepEquiv` extracts the images of the formal variables `X i`. -/
theorem mvPowerSeriesProRepEquiv_apply (k : Type v) [Field k] (d : ℕ) (A : ArtinLocalAlg k k)
    (f : let _ := mvPowerSeriesAugAlgebra k d
         have : IsScalarTower k (MvPowerSeries (Fin d) k) k :=
           IsScalarTower.of_algebraMap_eq fun c ↦ (MvPowerSeries.constantCoeff_C c).symm
         (proRepresentedFunctor k (MvPowerSeries (Fin d) k) k).obj A) (i : Fin d) :
    (let _ := mvPowerSeriesAugAlgebra k d
     have : IsScalarTower k (MvPowerSeries (Fin d) k) k :=
       IsScalarTower.of_algebraMap_eq fun c ↦ (MvPowerSeries.constantCoeff_C c).symm
     ((mvPowerSeriesProRepEquiv k d A f i : IsLocalRing.maximalIdeal A.obj.left) : A.obj.left) =
       f.toAlgHom (MvPowerSeries.X i)) := by
  intro _ _
  unfold mvPowerSeriesProRepEquiv; rfl

/-- Over any field `k`, `unitOrbitDefFunctor k` admits the formal power series miniversal hull
`k⟦X⟧` (`HasProRepresentableHull`), yet fails `(H_4)` and hence is **not** pro-representable! -/
theorem unitOrbit_hasHull_not_proRepresentable (k : Type v) [Field k] :
    HasProRepresentableHull (unitOrbitDefFunctor k) ∧
      ¬ IsProRepresentable (unitOrbitDefFunctor k) := by
  let _ := mvPowerSeriesAugAlgebra k 1
  have : IsScalarTower k (MvPowerSeries (Fin 1) k) k :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (MvPowerSeries.constantCoeff_C c).symm
  have hker : RingHom.ker (algebraMap (MvPowerSeries (Fin 1) k) k) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) k) := by
    rw [maximalIdeal_mvPowerSeries_eq_comap_constantCoeff]
    ext φ
    simp only [RingHom.mem_ker, Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    rfl
  -- Equivalence `proRepresentedFunctor k (MvPowerSeries (Fin 1) k) k ≅ maxIdealDefFunctor k k`
  let eMax : proRepresentedFunctor k (MvPowerSeries (Fin 1) k) k ≅ maxIdealDefFunctor k k :=
    NatIso.ofComponents
      (fun A ↦ Equiv.toIso ((mvPowerSeriesProRepEquiv k 1 A).trans (Equiv.funUnique (Fin 1) _)))
      (fun {A B} φ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext rfl)
  have hHull : HasProRepresentableHull (unitOrbitDefFunctor k) := by
    refine ⟨MvPowerSeries (Fin 1) k, inferInstance, inferInstance, inferInstance,
      isAdicComplete_mvPowerSeries_maximalIdeal 1, inferInstance, inferInstance, inferInstance,
      hker, eMax.hom ≫ toUnitOrbitNatTrans k, ?_⟩
    have hsm1 : IsFormallySmoothNatTrans eMax.hom := isFormallySmoothNatTrans_of_isIso eMax.hom
    have hsm2 : IsFormallySmoothNatTrans (toUnitOrbitNatTrans k) := by
      rw [isFormallySmoothNatTrans_iff_forall_isSmallExtension]
      intro A' A p hp ⟨⟨u, y'⟩, hy'⟩
      obtain ⟨x', hx'⟩ :=
        (instIsFormallySmoothNatTransToUnitOrbitNatTrans k).1 p hp ⟨⟨u, y'⟩, hy'.symm⟩
      exact ⟨x', Subtype.ext (Prod.ext (congrArg (fun q ↦ q.1.1) hx')
        (congrArg (fun q ↦ q.1.2) hx'))⟩
    have : IsFormallySmoothNatTrans (eMax.hom ≫ toUnitOrbitNatTrans k) := inferInstance
    refine { bijective_differential := ?_ }
    rw [schlessingerDifferential_comp]
    exact (instIsHullMorphismToUnitOrbitNatTrans k).bijective_mapLinear.comp
      (schlessingerDifferentialEquiv eMax).bijective
  refine ⟨hHull, fun hPro ↦ not_hasSchlessingerH4_unitOrbitDefFunctor k ?_⟩
  exact ((isProRepresentable_iff_hasProRepresentableHull_and_h4 (unitOrbitDefFunctor k)).mp hPro).2

end ProRepresentability

end AlgebraicGeometry

/-! ### 2. Relative Cotangent Spaces `T^i` and the Normal-to-`T^1` Connecting Map -/

namespace Algebra

section NormalToCotangent

universe u v t

/-- **Embedded-to-abstract first-order connecting map** `I₀.NormalModule M →ₗ[P ⧸ I₀]
CotangentT1 A (P ⧸ I₀) M`, sending a normal homomorphism `φ : I₀ / I₀² →ₗ[P ⧸ I₀] M` to the
`A`-algebra restriction of the pushout extension `(P ⧸ I₀²) ⊔_{I₀/I₀²} M`. -/
def normalToCotangentT1 (A : Type u) {P : Type v} [CommRing A] [CommRing P] [Algebra A P]
    (I₀ : Ideal P) (M : Type t) [AddCommGroup M] [Module (P ⧸ I₀) M] [Module (P ⧸ I₀)ᵐᵒᵖ M]
    [IsCentralScalar (P ⧸ I₀) M] [Module P M] [IsScalarTower P (P ⧸ I₀) M]
    [IsScalarTower P (P ⧸ I₀)ᵐᵒᵖ M] [Module A M] [IsScalarTower A (P ⧸ I₀) M]
    [IsScalarTower A (P ⧸ I₀)ᵐᵒᵖ M] :
    I₀.NormalModule M →ₗ[P ⧸ I₀] _root_.Algebra.CotangentT1 A (P ⧸ I₀) M :=
  PaperLib.Exal.restrictScalarsLinearMap A (B := P) (C := P ⧸ I₀) (M := M) ∘ₗ
    (PaperLib.Exal.quotientEquivHomCotangent I₀).symm.toLinearMap ∘ₗ
    (Ideal.NormalModule.linearEquiv (I₀ := I₀) (Q := M)).toLinearMap

/-- Definitional evaluation of `PaperLib.Algebra.normalToCotangentT1`. -/
@[simp, grind =]
theorem normalToCotangentT1_apply (A : Type u) {P : Type v} [CommRing A] [CommRing P] [Algebra A P]
    (I₀ : Ideal P) (M : Type t) [AddCommGroup M] [Module (P ⧸ I₀) M] [Module (P ⧸ I₀)ᵐᵒᵖ M]
    [IsCentralScalar (P ⧸ I₀) M] [Module P M] [IsScalarTower P (P ⧸ I₀) M]
    [IsScalarTower P (P ⧸ I₀)ᵐᵒᵖ M] [Module A M] [IsScalarTower A (P ⧸ I₀) M]
    [IsScalarTower A (P ⧸ I₀)ᵐᵒᵖ M] (φ : I₀.NormalModule M) :
    normalToCotangentT1 A I₀ M φ =
      PaperLib.Exal.restrictScalars A
        ((PaperLib.Exal.quotientEquivHomCotangent I₀).symm
          (Ideal.NormalModule.linearEquiv φ)) :=
  PaperLib.Exal.restrictScalarsLinearMap_apply A _

/-- Exactness of `normalToCotangentT1 A I₀ M` followed by `PaperLib.Exal.pullbackLinearMap` into
`T^1(P/A, M)`. -/
theorem exact_normalToCotangentT1_pullback (A : Type u) {P : Type v} [CommRing A] [CommRing P]
    [Algebra A P] (I₀ : Ideal P) (M : Type t) [AddCommGroup M] [Module (P ⧸ I₀) M]
    [Module (P ⧸ I₀)ᵐᵒᵖ M] [IsCentralScalar (P ⧸ I₀) M] [Module P M] [Module Pᵐᵒᵖ M]
    [IsCentralScalar P M] [IsScalarTower P (P ⧸ I₀) M] [IsScalarTower P (P ⧸ I₀)ᵐᵒᵖ M]
    [Module A M] [IsScalarTower A P M] [IsScalarTower A Pᵐᵒᵖ M]
    [IsScalarTower A (P ⧸ I₀) M] [IsScalarTower A (P ⧸ I₀)ᵐᵒᵖ M] :
    Function.Exact (normalToCotangentT1 A I₀ M)
      (PaperLib.Exal.pullbackLinearMap P (P ⧸ I₀) (A := A) (M := M)) := by
  let e : I₀.NormalModule M ≃ₗ[P ⧸ I₀] TauCeti.Exal P (P ⧸ I₀) M :=
    Ideal.NormalModule.linearEquiv.trans (PaperLib.Exal.quotientEquivHomCotangent I₀).symm
  have hex := (_root_.Algebra.CotangentT1.exact_six_term_jacobiZariski
    (A := A) (B := P) (C := P ⧸ I₀) (M := M)).2.2.2.2
  intro x
  rw [hex]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨e.symm y, ?_⟩
    change PaperLib.Exal.restrictScalarsLinearMap A (e (e.symm y)) = _
    rw [e.apply_symm_apply]
  · rintro ⟨φ, rfl⟩
    exact ⟨e φ, rfl⟩

/-- **Smooth-ambient surjectivity of `normalToCotangentT1`**: whenever `P` is formally smooth over
`A` (e.g. `P = A[X_i]`), every abstract first-order `A`-deformation class in
`CotangentT1 A (P ⧸ I₀) M` lifts to an embedded normal-bundle homomorphism `I₀.NormalModule M`. -/
theorem surjective_normalToCotangentT1_of_formallySmooth (A : Type u) {P : Type v} [CommRing A]
    [CommRing P] [Algebra A P] [_root_.Algebra.FormallySmooth A P] (I₀ : Ideal P) (M : Type t)
    [AddCommGroup M] [Module (P ⧸ I₀) M] [Module (P ⧸ I₀)ᵐᵒᵖ M] [IsCentralScalar (P ⧸ I₀) M]
    [Module P M] [Module Pᵐᵒᵖ M] [IsCentralScalar P M] [IsScalarTower P (P ⧸ I₀) M]
    [IsScalarTower P (P ⧸ I₀)ᵐᵒᵖ M] [Module A M] [IsScalarTower A P M] [IsScalarTower A Pᵐᵒᵖ M]
    [IsScalarTower A (P ⧸ I₀) M] [IsScalarTower A (P ⧸ I₀)ᵐᵒᵖ M] :
    Function.Surjective (normalToCotangentT1 A I₀ M) := by
  intro x
  have hzero : PaperLib.Exal.pullbackLinearMap P (P ⧸ I₀) (A := A) (M := M) x = 0 :=
    Subsingleton.elim _ _
  exact (exact_normalToCotangentT1_pullback A I₀ M x).mp hzero

/-- On a regular polynomial hypersurface `f ∈ MvPolynomial σ k` (`hf : IsRegular f`),
`normalToCotangentT1` intertwines `Ideal.quotientSpanSingletonIntrinsicNormalEquiv hf` with the
canonical projection `RingTheory.quotientSpanToTjurina` onto the Tjurina algebra! -/
theorem hypersurfaceCotangentT1EquivTjurina_normalToCotangentT1 {k : Type u} {σ : Type v}
    [CommRing k] {f : MvPolynomial σ k} (hf : IsRegular f)
    (φ : (Ideal.span {f}).IntrinsicNormalModule) :
    _root_.MvPolynomial.hypersurfaceCotangentT1EquivTjurina hf
        (normalToCotangentT1 k (Ideal.span {f}) (MvPolynomial σ k ⧸ Ideal.span {f}) φ) =
      RingTheory.quotientSpanToTjurina (_root_.MvPolynomial.pderiv (R := k)) f
        (Ideal.quotientSpanSingletonIntrinsicNormalEquiv hf φ) := by
  rw [normalToCotangentT1_apply,
    _root_.MvPolynomial.hypersurfaceCotangentT1EquivTjurina_restrictScalars,
    PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular_def,
    LinearEquiv.apply_symm_apply, Ideal.NormalModule.linearEquiv_apply,
    ← Ideal.quotientSpanSingletonIntrinsicNormalEquiv_apply]

end NormalToCotangent

end Algebra

/-! ### 3. Algebraic Kodaira–Spencer Maps (Functorial & Hypersurface Cotangent) -/

namespace AlgebraicGeometry

section FunctorialKodairaSpencer

universe u v

/-- **Functorial Kodaira–Spencer map** `Derivation W R k →ₗ[k] TangentSpace F` attached to a
natural transformation `ξ : proRepresentedFunctor W R k ⟶ F`. -/
def kodairaSpencerOfFamily {W : Type u} [CommRing W] {R : Type v} [CommRing R] [Algebra W R]
    {k : Type v} [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    {F : ArtinLocalAlg W k ⥤ Type v} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    (ξ : proRepresentedFunctor W R k ⟶ F) :
    Derivation W R k →ₗ[k] TangentSpace F :=
  TangentSpace.mapLinear ξ ∘ₗ (proRepresentedTangentEquivDerivation W R k).symm.toLinearMap

/-- Definitional formula for `kodairaSpencerOfFamily`. -/
@[simp, grind =]
theorem kodairaSpencerOfFamily_apply {W : Type u} [CommRing W] {R : Type v} [CommRing R]
    [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    {F : ArtinLocalAlg W k ⥤ Type v} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    (ξ : proRepresentedFunctor W R k ⟶ F) (D : Derivation W R k) :
    kodairaSpencerOfFamily ξ D =
      TangentSpace.mapLinear ξ ((proRepresentedTangentEquivDerivation W R k).symm D) := by
  rw [kodairaSpencerOfFamily]; rfl

/-- Postcomposing `ξ : proRepresentedFunctor W R k ⟶ F` with `η : F ⟶ G` composes the
Kodaira–Spencer map with `TangentSpace.mapLinear η`. -/
theorem kodairaSpencerOfFamily_comp {W : Type u} [CommRing W] {R : Type v} [CommRing R]
    [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k] [IsScalarTower W R k]
    {F G : ArtinLocalAlg W k ⥤ Type v} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    (ξ : proRepresentedFunctor W R k ⟶ F) (η : F ⟶ G) :
    kodairaSpencerOfFamily (ξ ≫ η) = TangentSpace.mapLinear η ∘ₗ kodairaSpencerOfFamily ξ := by
  rw [kodairaSpencerOfFamily, kodairaSpencerOfFamily, TangentSpace.mapLinear_comp,
    LinearMap.comp_assoc]

/-- **Infinitesimal Smoothness Criterion via Kodaira–Spencer**: when `proRepresentedFunctor W R k`
is unobstructed and `F` satisfies `(H_0)`, `(H_1)`, and `(H_2)`, `ξ` is formally smooth on small
extensions if and only if `kodairaSpencerOfFamily ξ` is surjective. -/
theorem isSmallExtSmooth_iff_surjective_kodairaSpencerOfFamily {W : Type u} [CommRing W]
    {R : Type v} [CommRing R] [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k]
    [IsScalarTower W R k] [IsUnobstructedFunctor (proRepresentedFunctor W R k)]
    {F : ArtinLocalAlg W k ⥤ Type v} [HasSchlessingerH0 F] [HasSchlessingerH1 F]
    [HasSchlessingerH2 F] (ξ : proRepresentedFunctor W R k ⟶ F) :
    IsSmallExtSmoothNatTrans ξ ↔ Function.Surjective (kodairaSpencerOfFamily ξ) := by
  let e := (proRepresentedTangentEquivDerivation W R k).symm
  constructor
  · intro _
    exact (surjective_mapLinear_of_isFormallySmoothNatTrans ξ).comp e.surjective
  · intro hsurj
    have hdξ : Function.Surjective (TangentSpace.mapLinear ξ) := by
      intro w
      obtain ⟨D, hD⟩ := hsurj w
      exact ⟨e D, hD⟩
    let oF : ObstructionTheory (proRepresentedFunctor W R k) PUnit.{1} :=
      ObstructionTheory.zero (proRepresentedFunctor W R k)
    let oG : ObstructionTheory F PUnit.{1} := ObstructionTheory.zero F
    exact isFormallySmoothNatTrans_of_obstruction oF oG
      ((ObstructionTheory.isComplete_zero_iff _).mpr inferInstance)
      (ObstructionTheory.isCompatible_zero_right oF ξ)
      hdξ
      (fun x y _ ↦ Subsingleton.elim x y)

/-- **Infinitesimal Hull Criterion via Kodaira–Spencer**: when `proRepresentedFunctor W R k` is
unobstructed and `F` satisfies `(H_0)`, `(H_1)`, and `(H_2)`, `ξ` is a miniversal hull morphism if
and only if `kodairaSpencerOfFamily ξ` is bijective! -/
theorem isHullMorphism_iff_bijective_kodairaSpencerOfFamily {W : Type u} [CommRing W]
    {R : Type v} [CommRing R] [Algebra W R] {k : Type v} [Field k] [Algebra W k] [Algebra R k]
    [IsScalarTower W R k] [IsUnobstructedFunctor (proRepresentedFunctor W R k)]
    {F : ArtinLocalAlg W k ⥤ Type v} [HasSchlessingerH0 F] [HasSchlessingerH1 F]
    [HasSchlessingerH2 F] (ξ : proRepresentedFunctor W R k ⟶ F) :
    IsHullMorphism ξ ↔ Function.Bijective (kodairaSpencerOfFamily ξ) := by
  let e := (proRepresentedTangentEquivDerivation W R k).symm
  rw [isHullMorphism_iff]
  constructor
  · rintro ⟨_, hbij⟩
    exact hbij.comp e.bijective
  · intro hbij
    have hdξ : Function.Bijective (TangentSpace.mapLinear ξ) := by
      have : TangentSpace.mapLinear ξ = kodairaSpencerOfFamily ξ ∘ₗ e.symm.toLinearMap := by
        ext v; simp [kodairaSpencerOfFamily, e]
      rw [this]
      exact hbij.comp e.symm.bijective
    exact ⟨(isSmallExtSmooth_iff_surjective_kodairaSpencerOfFamily ξ).mpr hbij.surjective, hdξ⟩

end FunctorialKodairaSpencer

end AlgebraicGeometry

namespace MvPolynomial

private theorem coeff_sum_monomial_deriv {k R M σ : Type*} [CommSemiring k] [CommSemiring R]
    [Algebra k R] [CommSemiring M] [Module k M] [Module R M]
    (v : Derivation k R M) (F : _root_.MvPolynomial σ R) (m : σ →₀ ℕ) :
    (∑ n ∈ F.support, _root_.MvPolynomial.monomial n (v (F.coeff n))).coeff m = v (F.coeff m) := by
  classical
  rw [_root_.MvPolynomial.coeff_sum]
  simp only [_root_.MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ F.support
  · simp [hm]
  · rw [Finset.sum_eq_zero fun n hn ↦ by
      split_ifs with hnm
      · exact absurd (hnm ▸ hn) hm
      · rfl, _root_.MvPolynomial.notMem_support_iff.mp hm, map_zero]

/-- Coefficientwise differentiation `MvPolynomial σ R →ₗ[k] MvPolynomial σ M` along a derivation
`v : Derivation k R M`. -/
def coeffDeriv {k R M σ : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    [CommSemiring M] [Module k M] [Module R M] [IsScalarTower k R M] :
    Derivation k R M →ₗ[R] (_root_.MvPolynomial σ R →ₗ[k] _root_.MvPolynomial σ M) :=
  { toFun := fun v ↦
      { toFun := fun F ↦ ∑ n ∈ F.support, _root_.MvPolynomial.monomial n (v (F.coeff n))
        map_add' := fun F₁ F₂ ↦ _root_.MvPolynomial.ext _ _ fun m ↦ by
          exact (coeff_sum_monomial_deriv v (F₁ + F₂) m).trans
            ((congrArg v (map_add (_root_.MvPolynomial.lcoeff R m) F₁ F₂)).trans
              ((map_add v (F₁.coeff m) (F₂.coeff m)).trans
                ((congrArg₂ (· + ·) (coeff_sum_monomial_deriv v F₁ m).symm
                  (coeff_sum_monomial_deriv v F₂ m).symm).trans
                    (map_add (_root_.MvPolynomial.lcoeff M m) _ _).symm)))
        map_smul' := fun c F ↦ _root_.MvPolynomial.ext _ _ fun m ↦ by
          rw [coeff_sum_monomial_deriv, _root_.MvPolynomial.coeff_smul, RingHom.id_apply,
            _root_.MvPolynomial.coeff_smul, v.map_smul_of_tower, coeff_sum_monomial_deriv] }
    map_add' := fun v₁ v₂ ↦ LinearMap.ext fun F ↦ _root_.MvPolynomial.ext _ _ fun m ↦ by
      rw [LinearMap.add_apply, show ∀ P Q : _root_.MvPolynomial σ M,
        (P + Q).coeff m = P.coeff m + Q.coeff m from
          fun P Q ↦ map_add (_root_.MvPolynomial.lcoeff M m) P Q]
      exact (coeff_sum_monomial_deriv (v₁ + v₂) F m).trans
        ((add_apply v₁ v₂ (F.coeff m)).trans
          (congrArg₂ (· + ·) (coeff_sum_monomial_deriv v₁ F m).symm
            (coeff_sum_monomial_deriv v₂ F m).symm))
    map_smul' := fun r v ↦ LinearMap.ext fun F ↦ _root_.MvPolynomial.ext _ _ fun m ↦ by
      rw [LinearMap.smul_apply, RingHom.id_apply, _root_.MvPolynomial.coeff_smul]
      exact (coeff_sum_monomial_deriv (r • v) F m).trans
        (congrArg (r • ·) (coeff_sum_monomial_deriv v F m).symm) }

/-- Monomial coefficient of `PaperLib.MvPolynomial.coeffDeriv v F`. -/
@[simp, grind =]
theorem coeff_coeffDeriv {k R M σ : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    [CommSemiring M] [Module k M] [Module R M] [IsScalarTower k R M]
    (v : Derivation k R M) (F : _root_.MvPolynomial σ R) (m : σ →₀ ℕ) :
    (coeffDeriv v F).coeff m = v (F.coeff m) :=
  coeff_sum_monomial_deriv v F m

/-- `coeffDeriv v` vanishes on constant base-change polynomials `MvPolynomial.map (algebraMap k R)
f₀`. -/
@[simp, grind =]
theorem coeffDeriv_map_algebraMap {k R M σ : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    [CommSemiring M] [Module k M] [Module R M] [IsScalarTower k R M]
    (v : Derivation k R M) (f₀ : _root_.MvPolynomial σ k) :
    coeffDeriv v (_root_.MvPolynomial.map (algebraMap k R) f₀) = 0 := by
  ext m
  rw [coeff_coeffDeriv, _root_.MvPolynomial.coeff_map, v.map_algebraMap]
  rfl

/-- `coeffDeriv v (C r * map (algebraMap k R) g)` equals `C (v r) * g` when `M = k`. -/
@[simp, grind =]
theorem coeffDeriv_C_mul_map_algebraMap {k R σ : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [Algebra R k] [IsScalarTower k R k]
    (v : Derivation k R k) (r : R) (g : _root_.MvPolynomial σ k) :
    coeffDeriv v (_root_.MvPolynomial.C r * _root_.MvPolynomial.map (algebraMap k R) g) =
      _root_.MvPolynomial.C (v r) * g := by
  ext m
  rw [coeff_coeffDeriv, _root_.MvPolynomial.coeff_C_mul, _root_.MvPolynomial.coeff_C_mul,
    _root_.MvPolynomial.coeff_map, v.leibniz, v.map_algebraMap,
    smul_zero, zero_add, IsScalarTower.algebraMap_smul, smul_eq_mul, mul_comm]

end MvPolynomial

namespace Algebra

section HypersurfaceKodairaSpencerAndVersal

universe u v

/-- **Cotangent Kodaira–Spencer map of a hypersurface family** `F ∈ MvPolynomial σ R` over an
augmented `k`-algebra `(R, [Algebra R k], [IsScalarTower k R k])` with regular central fiber
`f₀ = MvPolynomial.map (algebraMap R k) F`: sends each base tangent derivation
`v : Derivation k R k` to the first-order deformation class of `f₀ + ε · coeffDeriv v F = 0` in
`IntrinsicCotangentT1 k (MvPolynomial σ k ⧸ Ideal.span {f₀})`. -/
def hypersurfaceKodairaSpencer {k : Type u} {R : Type*} {σ : Type v} [CommRing k] [CommRing R]
    [Algebra k R] [Algebra R k] [IsScalarTower k R k] (F : _root_.MvPolynomial σ R)
    (hf₀ : IsRegular (_root_.MvPolynomial.map (algebraMap R k) F)) :
    Derivation k R k →ₗ[k]
      _root_.Algebra.IntrinsicCotangentT1 k
        (_root_.MvPolynomial σ k ⧸ Ideal.span {_root_.MvPolynomial.map (algebraMap R k) F}) :=
  (_root_.MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀).symm.toLinearMap ∘ₗ
    (_root_.MvPolynomial.mkTjurina (_root_.MvPolynomial.map (algebraMap R k) F)).toLinearMap ∘ₗ
    { toFun := fun v ↦ PaperLib.MvPolynomial.coeffDeriv v F
      map_add' := fun v₁ v₂ ↦ by simp
      map_smul' := fun c v ↦ by
        ext m
        simp }

/-- **Tjurina formula for `hypersurfaceKodairaSpencer`**: under
`MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀`, the Kodaira–Spencer class of `v` is
the Tjurina residue class of `PaperLib.MvPolynomial.coeffDeriv v F`! -/
theorem hypersurfaceCotangentT1EquivTjurinaScalars_kodairaSpencer
    {k : Type u} {R : Type*} {σ : Type v} [CommRing k] [CommRing R]
    [Algebra k R] [Algebra R k] [IsScalarTower k R k] (F : _root_.MvPolynomial σ R)
    (hf₀ : IsRegular (_root_.MvPolynomial.map (algebraMap R k) F)) (v : Derivation k R k) :
    _root_.MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀
        (hypersurfaceKodairaSpencer F hf₀ v) =
      _root_.MvPolynomial.mkTjurina (_root_.MvPolynomial.map (algebraMap R k) F)
        (PaperLib.MvPolynomial.coeffDeriv v F) :=
  (_root_.MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀).apply_symm_apply _

/-- Triviality of `hypersurfaceKodairaSpencer` on a constant family
`F = MvPolynomial.map (algebraMap k R) f₀`. -/
theorem hypersurfaceKodairaSpencer_constant {k : Type u} {R : Type*} {σ : Type v}
    [CommRing k] [CommRing R] [Algebra k R] [Algebra R k] [IsScalarTower k R k]
    (f₀ : _root_.MvPolynomial σ k)
    (hf₀ : IsRegular (_root_.MvPolynomial.map (algebraMap R k)
      (_root_.MvPolynomial.map (algebraMap k R) f₀))) :
    hypersurfaceKodairaSpencer (_root_.MvPolynomial.map (algebraMap k R) f₀) hf₀ = 0 := by
  ext v
  apply (_root_.MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀).injective
  rw [hypersurfaceCotangentT1EquivTjurinaScalars_kodairaSpencer,
    PaperLib.MvPolynomial.coeffDeriv_map_algebraMap, map_zero, LinearMap.zero_apply, map_zero]

/-- Origin augmentation `MvPolynomial ι k →+* k` evaluating every parameter `t_i ↦ 0`. -/
@[expose, instance_reducible]
def polyOriginAugAlgebra (k : Type u) [CommRing k] (ι : Type*) :
    Algebra (_root_.MvPolynomial ι k) k :=
  (_root_.MvPolynomial.aeval (0 : ι → k)).toRingHom.toAlgebra

/-- **Linear affine hypersurface deformation family** `f₀(x) + ∑ i, t_i · g_i(x)` over the
polynomial base `MvPolynomial ι k`. -/
def versalHypersurfaceFamily {k : Type u} {σ : Type v} {ι : Type*} [CommRing k] [Fintype ι]
    (f₀ : MvPolynomial σ k) (g : ι → MvPolynomial σ k) :
    MvPolynomial σ (MvPolynomial ι k) :=
  MvPolynomial.map (algebraMap k (MvPolynomial ι k)) f₀ +
    ∑ i : ι, MvPolynomial.C (MvPolynomial.X i) *
      MvPolynomial.map (algebraMap k (MvPolynomial ι k)) (g i)

/-- The central fiber of `versalHypersurfaceFamily f₀ g` at the origin `t = 0` equals `f₀`. -/
@[simp, grind =]
theorem map_originAug_versalHypersurfaceFamily {k : Type u} {σ : Type v} {ι : Type*}
    [CommRing k] [Fintype ι] (f₀ : MvPolynomial σ k) (g : ι → MvPolynomial σ k) :
    (let _ := polyOriginAugAlgebra k ι
     MvPolynomial.map (algebraMap (MvPolynomial ι k) k) (versalHypersurfaceFamily f₀ g)) = f₀ := by
  let _ := polyOriginAugAlgebra k ι
  rw [versalHypersurfaceFamily, map_add, MvPolynomial.map_map]
  have hcomp : (algebraMap (MvPolynomial ι k) k).comp (algebraMap k (MvPolynomial ι k)) =
      RingHom.id k := by
    ext c; exact MvPolynomial.aeval_C (0 : ι → k) c
  rw [hcomp, MvPolynomial.map_id, map_sum]
  have hsum : (∑ i : ι, MvPolynomial.map (algebraMap (MvPolynomial ι k) k)
      (MvPolynomial.C (MvPolynomial.X i) *
        MvPolynomial.map (algebraMap k (MvPolynomial ι k)) (g i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.map_C]
    have hXi : algebraMap (MvPolynomial ι k) k (MvPolynomial.X i) = 0 :=
      MvPolynomial.aeval_X (0 : ι → k) i
    rw [hXi, map_zero, zero_mul]
  rw [hsum, add_zero]

private theorem derivation_sum_apply {R A M α : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M] (s : Finset α)
    (f : α → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

/-- Coordinate tangent vector `∂ / ∂t_i |_0 : Derivation k (MvPolynomial ι k) k` at the origin of
parameter space `MvPolynomial ι k`. -/
def originPartials (k : Type u) [CommRing k] (ι : Type*) (i : ι) :
    let _ := polyOriginAugAlgebra k ι
    Derivation k (MvPolynomial ι k) k := by
  intro _
  exact
    { toLinearMap := (MvPolynomial.aeval (0 : ι → k)).toLinearMap ∘ₗ
        (MvPolynomial.pderiv (R := k) i).toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun P Q ↦ by
        change MvPolynomial.aeval (0 : ι → k) (MvPolynomial.pderiv (R := k) i (P * Q)) =
          MvPolynomial.aeval (0 : ι → k) P *
            MvPolynomial.aeval (0 : ι → k) (MvPolynomial.pderiv (R := k) i Q) +
          MvPolynomial.aeval (0 : ι → k) Q *
            MvPolynomial.aeval (0 : ι → k) (MvPolynomial.pderiv (R := k) i P)
        rw [Derivation.leibniz, map_add]
        simp }

/-- Action of `originPartials k ι i` on a parameter variable `MvPolynomial.X j`. -/
@[simp, grind =]
theorem originPartials_X (k : Type u) [CommRing k] (ι : Type*) [DecidableEq ι] (i j : ι) :
    originPartials k ι i (MvPolynomial.X j) = if j = i then 1 else 0 := by
  change MvPolynomial.aeval (0 : ι → k) (MvPolynomial.pderiv (R := k) i (MvPolynomial.X j)) = _
  rw [MvPolynomial.pderiv_X]
  split_ifs with hji <;> simp [hji]

/-- Under `polyOriginAugAlgebra k ι`, `k ⟶ MvPolynomial ι k ⟶ k` forms a scalar tower. -/
theorem polyOriginScalarTower (k : Type u) [CommRing k] (ι : Type*) :
    let _ := polyOriginAugAlgebra k ι
    IsScalarTower k (MvPolynomial ι k) k := by
  intro _
  exact IsScalarTower.of_algebraMap_eq fun c ↦ (MvPolynomial.aeval_C (0 : ι → k) c).symm

/-- Regularity of the central fiber of `versalHypersurfaceFamily f₀ g` at the origin `t = 0`. -/
theorem isRegular_originAug_versalHypersurfaceFamily {k : Type u} {σ : Type v} {ι : Type*}
    [CommRing k] [Fintype ι] {f₀ : MvPolynomial σ k} (hf₀ : IsRegular f₀)
    (g : ι → MvPolynomial σ k) :
    let _ := polyOriginAugAlgebra k ι
    IsRegular (MvPolynomial.map (algebraMap (MvPolynomial ι k) k)
      (versalHypersurfaceFamily f₀ g)) := by
  have hfib := map_originAug_versalHypersurfaceFamily f₀ g
  intro _
  have hfib' : MvPolynomial.map (algebraMap (MvPolynomial ι k) k)
      (versalHypersurfaceFamily f₀ g) = f₀ := hfib
  exact hfib'.symm ▸ hf₀

/-- Every derivation `D : Derivation k (MvPolynomial ι k) k` at the origin expands uniquely in the
coordinate partials `originPartials k ι i`. -/
theorem eq_sum_originPartials {k : Type u} [CommRing k] {ι : Type*} [Fintype ι]
    (D : let _ := polyOriginAugAlgebra k ι; Derivation k (MvPolynomial ι k) k) :
    let _ := polyOriginAugAlgebra k ι
    D = ∑ i : ι, D (MvPolynomial.X i) • originPartials k ι i := by
  classical
  intro _
  have : IsScalarTower k (MvPolynomial ι k) k := polyOriginScalarTower k ι
  refine MvPolynomial.derivation_ext fun j ↦ ?_
  rw [derivation_sum_apply]
  simp [originPartials_X]

private def originDerEquiv (k : Type u) [CommRing k] (ι : Type*) [Fintype ι] :
    let _ := polyOriginAugAlgebra k ι
    have : IsScalarTower k (MvPolynomial ι k) k := polyOriginScalarTower k ι
    (ι → k) ≃ₗ[k] Derivation k (MvPolynomial ι k) k := by
  intro _ _
  exact
    { toFun := fun c ↦ ∑ i : ι, c i • originPartials k ι i
      invFun := fun D i ↦ D (MvPolynomial.X i)
      left_inv := fun c ↦ by
        classical
        ext j
        change (∑ i : ι, c i • originPartials k ι i) (MvPolynomial.X j) = c j
        rw [derivation_sum_apply]
        simp [originPartials_X]
      right_inv := fun D ↦ (eq_sum_originPartials D).symm
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }

private theorem mkTjurina_eq_cast {k : Type u} {σ : Type v} [CommRing k]
    {f₁ f₀ : MvPolynomial σ k} (h : f₁ = f₀) (p : MvPolynomial σ k) :
    MvPolynomial.mkTjurina f₁ p =
      _root_.cast (congrArg MvPolynomial.TjurinaAlgebra h.symm) (MvPolynomial.mkTjurina f₀ p) := by
  subst h; rfl

private theorem sum_smul_cast_tjurina {k : Type u} {σ : Type v} {ι : Type*}
    [CommRing k] [Fintype ι] {f₁ f₀ : MvPolynomial σ k} (h : f₁ = f₀)
    (g : ι → MvPolynomial σ k) (c : ι → k) :
    (∑ i : ι, c i •
        _root_.cast (congrArg MvPolynomial.TjurinaAlgebra h.symm)
          (MvPolynomial.mkTjurina f₀ (g i))) =
      _root_.cast (congrArg MvPolynomial.TjurinaAlgebra h.symm)
        (Fintype.linearCombination k (fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) c) := by
  subst h
  simp [Fintype.linearCombination_apply]

/-- **Kodaira–Spencer evaluation on `versalHypersurfaceFamily`**: along the `i`-th coordinate
tangent vector `∂ / ∂t_i |_0`, the Kodaira–Spencer class equals `mkTjurina f₀ (g i)`! -/
theorem kodairaSpencer_versalHypersurfaceFamily_tjurina {k : Type u} {σ : Type v} {ι : Type*}
    [CommRing k] [Fintype ι]
    {f₀ : MvPolynomial σ k} (hf₀ : IsRegular f₀) (g : ι → MvPolynomial σ k) (i : ι) :
    let _ := polyOriginAugAlgebra k ι
    have : IsScalarTower k (MvPolynomial ι k) k := polyOriginScalarTower k ι
    have hfF := isRegular_originAug_versalHypersurfaceFamily hf₀ g
    MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF
      (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF (originPartials k ι i)) =
      _root_.cast
        (congrArg MvPolynomial.TjurinaAlgebra (map_originAug_versalHypersurfaceFamily f₀ g).symm)
        (MvPolynomial.mkTjurina f₀ (g i)) := by
  intro _ _ hfF
  have hfib : MvPolynomial.map (algebraMap (MvPolynomial ι k) k)
      (versalHypersurfaceFamily f₀ g) = f₀ :=
    map_originAug_versalHypersurfaceFamily f₀ g
  change _ = _root_.cast (congrArg MvPolynomial.TjurinaAlgebra hfib.symm)
    (MvPolynomial.mkTjurina f₀ (g i))
  rw [hypersurfaceCotangentT1EquivTjurinaScalars_kodairaSpencer]
  have hderiv : MvPolynomial.coeffDeriv (originPartials k ι i) (versalHypersurfaceFamily f₀ g) =
      g i := by
    classical
    rw [versalHypersurfaceFamily, map_add, MvPolynomial.coeffDeriv_map_algebraMap, zero_add,
      map_sum]
    calc
      ∑ j : ι, MvPolynomial.coeffDeriv (originPartials k ι i)
          (MvPolynomial.C (MvPolynomial.X j) *
            MvPolynomial.map (algebraMap k (MvPolynomial ι k)) (g j))
          = ∑ j : ι, MvPolynomial.C (originPartials k ι i (MvPolynomial.X j)) * g j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact MvPolynomial.coeffDeriv_C_mul_map_algebraMap (originPartials k ι i) _ (g j)
      _ = g i := by
            simp [originPartials_X]
  rw [hderiv]
  exact mkTjurina_eq_cast hfib (g i)

private theorem kodairaSpencer_originDerEquiv {k : Type u} {σ : Type v} {ι : Type*}
    [CommRing k] [Fintype ι]
    {f₀ : MvPolynomial σ k} (hf₀ : IsRegular f₀) (g : ι → MvPolynomial σ k) (c : ι → k) :
    let _ := polyOriginAugAlgebra k ι
    have : IsScalarTower k (MvPolynomial ι k) k := polyOriginScalarTower k ι
    have hfF := isRegular_originAug_versalHypersurfaceFamily hf₀ g
    MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF
      (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF
        (originDerEquiv k ι c)) =
      _root_.cast
        (congrArg MvPolynomial.TjurinaAlgebra (map_originAug_versalHypersurfaceFamily f₀ g).symm)
        (Fintype.linearCombination k (fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) c) := by
  have hks_i := fun i : ι ↦ kodairaSpencer_versalHypersurfaceFamily_tjurina hf₀ g i
  intro _ _ hfF
  have hfib : MvPolynomial.map (algebraMap (MvPolynomial ι k) k)
      (versalHypersurfaceFamily f₀ g) = f₀ :=
    map_originAug_versalHypersurfaceFamily f₀ g
  change MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF
    (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF
      (∑ i : ι, c i • originPartials k ι i)) =
    _root_.cast (congrArg MvPolynomial.TjurinaAlgebra hfib.symm)
      (Fintype.linearCombination k (fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) c)
  rw [map_sum, map_sum]
  simp only [LinearMap.map_smul, LinearEquiv.map_smul, hks_i]
  exact sum_smul_cast_tjurina hfib g c

/-- **Kas–Schlessinger Infinitesimal Versality Criterion**: the Kodaira–Spencer map of
`versalHypersurfaceFamily f₀ g` is surjective onto `T^1(B₀ / k)` if and only if the Tjurina classes
`{mkTjurina f₀ (g i)}` span `MvPolynomial.TjurinaAlgebra f₀` over `k`. -/
theorem surjective_kodairaSpencer_versalHypersurfaceFamily_iff
    {k : Type u} {σ : Type v} {ι : Type*} [CommRing k] [Fintype ι]
    {f₀ : MvPolynomial σ k} (hf₀ : IsRegular f₀) (g : ι → MvPolynomial σ k) :
    let _ := polyOriginAugAlgebra k ι
    have : IsScalarTower k (MvPolynomial ι k) k := polyOriginScalarTower k ι
    have hfF := isRegular_originAug_versalHypersurfaceFamily hf₀ g
    Function.Surjective (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF) ↔
      Submodule.span k (Set.range fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) = ⊤ := by
  classical
  have hcomp := fun c : ι → k ↦ kodairaSpencer_originDerEquiv hf₀ g c
  let eDer := originDerEquiv k ι
  intro _ _ hfF
  have hfib : MvPolynomial.map (algebraMap (MvPolynomial ι k) k)
      (versalHypersurfaceFamily f₀ g) = f₀ :=
    map_originAug_versalHypersurfaceFamily f₀ g
  have hT : MvPolynomial.TjurinaAlgebra f₀ =
      MvPolynomial.TjurinaAlgebra
        (MvPolynomial.map (algebraMap (MvPolynomial ι k) k) (versalHypersurfaceFamily f₀ g)) :=
    congrArg MvPolynomial.TjurinaAlgebra hfib.symm
  let ψ := Fintype.linearCombination k fun i ↦ MvPolynomial.mkTjurina f₀ (g i)
  have hran : LinearMap.range ψ =
      Submodule.span k (Set.range fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) :=
    Fintype.range_linearCombination k fun i ↦ MvPolynomial.mkTjurina f₀ (g i)
  rw [← hran, LinearMap.range_eq_top]
  constructor
  · intro hsurj z
    let z' := _root_.cast hT z
    obtain ⟨D, hD⟩ := hsurj ((MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF).symm z')
    refine ⟨eDer.symm D, ?_⟩
    have hDz' : MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF
        (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF (eDer (eDer.symm D))) =
        z' := by
      simp [hD]
    rw [hcomp] at hDz'
    change _root_.cast hT (ψ (eDer.symm D)) = _root_.cast hT z at hDz'
    have hDz := congrArg (_root_.cast hT.symm) hDz'
    rwa [_root_.cast_cast, _root_.cast_cast, Subsingleton.elim (hT.trans hT.symm) rfl,
      _root_.cast_eq, _root_.cast_eq] at hDz
  · intro hψ y
    let z' := MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF y
    obtain ⟨c, hc⟩ := hψ (_root_.cast hT.symm z')
    refine ⟨eDer c, (MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF).injective ?_⟩
    rw [hcomp c, hc]
    change _root_.cast hT (_root_.cast hT.symm z') = z'
    rw [_root_.cast_cast, Subsingleton.elim (hT.symm.trans hT) rfl, _root_.cast_eq]

/-- **Kas–Schlessinger Infinitesimal Miniversality Criterion**: the Kodaira–Spencer map of
`versalHypersurfaceFamily f₀ g` is bijective onto `T^1(B₀ / k)` if and only if the classes
`{mkTjurina f₀ (g i)}` form a `k`-basis of `MvPolynomial.TjurinaAlgebra f₀` (linearly independent
and spanning). -/
theorem bijective_kodairaSpencer_versalHypersurfaceFamily_iff
    {k : Type u} {σ : Type v} {ι : Type*} [CommRing k] [Fintype ι]
    {f₀ : MvPolynomial σ k} (hf₀ : IsRegular f₀) (g : ι → MvPolynomial σ k) :
    let _ := polyOriginAugAlgebra k ι
    have : IsScalarTower k (MvPolynomial ι k) k := polyOriginScalarTower k ι
    have hfF := isRegular_originAug_versalHypersurfaceFamily hf₀ g
    Function.Bijective (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF) ↔
      LinearIndependent k (fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) ∧
        Submodule.span k (Set.range fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) = ⊤ := by
  classical
  have hcomp := fun c : ι → k ↦ kodairaSpencer_originDerEquiv hf₀ g c
  have hsurj_raw := surjective_kodairaSpencer_versalHypersurfaceFamily_iff hf₀ g
  let eDer := originDerEquiv k ι
  intro _ _ hfF
  have hsurj : Function.Surjective
      (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF) ↔
      Submodule.span k (Set.range fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) = ⊤ := hsurj_raw
  have hfib : MvPolynomial.map (algebraMap (MvPolynomial ι k) k)
      (versalHypersurfaceFamily f₀ g) = f₀ :=
    map_originAug_versalHypersurfaceFamily f₀ g
  have hT : MvPolynomial.TjurinaAlgebra f₀ =
      MvPolynomial.TjurinaAlgebra
        (MvPolynomial.map (algebraMap (MvPolynomial ι k) k) (versalHypersurfaceFamily f₀ g)) :=
    congrArg MvPolynomial.TjurinaAlgebra hfib.symm
  let ψ := Fintype.linearCombination k fun i ↦ MvPolynomial.mkTjurina f₀ (g i)
  have hlin : LinearIndependent k (fun i ↦ MvPolynomial.mkTjurina f₀ (g i)) ↔
      Function.Injective ψ :=
    linearIndependent_iff_injective_fintypeLinearCombination
  have hinj_iff :
      Function.Injective (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF) ↔
        Function.Injective ψ := by
    constructor
    · intro hinj c₁ c₂ hc
      apply eDer.injective
      apply hinj
      apply (MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF).injective
      rw [hcomp c₁, hcomp c₂, hc]
    · intro hinj D₁ D₂ hD
      have hc : MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF
          (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF
            (eDer (eDer.symm D₁))) =
        MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hfF
          (hypersurfaceKodairaSpencer (versalHypersurfaceFamily f₀ g) hfF
            (eDer (eDer.symm D₂))) := by
        simp [hD]
      rw [hcomp, hcomp] at hc
      change _root_.cast hT (ψ (eDer.symm D₁)) = _root_.cast hT (ψ (eDer.symm D₂)) at hc
      have hψeq := congrArg (_root_.cast hT.symm) hc
      rw [_root_.cast_cast, _root_.cast_cast, Subsingleton.elim (hT.trans hT.symm) rfl,
        _root_.cast_eq, _root_.cast_eq] at hψeq
      exact eDer.symm.injective (hinj hψeq)
  rw [Function.Bijective, hinj_iff, ← hlin, ← hsurj]

/-! ### 4. Equisingular and Equimultiple Deformation Subspaces -/

/-- **Equisingular Tjurina submodule** `(I_es ⊔ I_T(f₀)) / I_T(f₀) ⊆ MvPolynomial.TjurinaAlgebra
f₀` cut out by an equisingularity ideal `I_es : Ideal (MvPolynomial σ k)`. -/
def equisingularTjurinaSubmodule {k : Type u} {σ : Type v} [CommRing k]
    (f₀ : MvPolynomial σ k) (I_es : Ideal (MvPolynomial σ k)) :
    Submodule k (MvPolynomial.TjurinaAlgebra f₀) :=
  (I_es.restrictScalars k).map (MvPolynomial.mkTjurina f₀).toLinearMap

/-- Membership in `equisingularTjurinaSubmodule f₀ I_es` on a Tjurina residue class
`mkTjurina f₀ p`. -/
@[simp, grind =]
theorem mkTjurina_mem_equisingularTjurinaSubmodule_iff {k : Type u} {σ : Type v} [CommRing k]
    (f₀ : MvPolynomial σ k) (I_es : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    MvPolynomial.mkTjurina f₀ p ∈ equisingularTjurinaSubmodule f₀ I_es ↔
      p ∈ I_es ⊔ MvPolynomial.tjurinaIdeal f₀ := by
  rw [equisingularTjurinaSubmodule, Submodule.mem_map]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hdiff : p - q ∈ MvPolynomial.tjurinaIdeal f₀ := by
      rw [← RingTheory.mkTjurina_eq_zero_iff, map_sub, sub_eq_zero]
      exact hqp.symm
    have hp : p = q + (p - q) := by ring
    rw [hp]
    exact Submodule.add_mem_sup hq hdiff
  · intro hp
    rw [Submodule.mem_sup] at hp
    rcases hp with ⟨q, hq, r, hr, rfl⟩
    refine ⟨q, hq, ?_⟩
    change MvPolynomial.mkTjurina f₀ q = MvPolynomial.mkTjurina f₀ (q + r)
    rw [map_add, (RingTheory.mkTjurina_eq_zero_iff).mpr hr, add_zero]

/-- **Equisingular cotangent `T^1` submodule** inside
`IntrinsicCotangentT1 k (MvPolynomial σ k ⧸ Ideal.span {f₀})`. -/
def equisingularCotangentT1Submodule {k : Type u} {σ : Type v} [CommRing k]
    {f₀ : MvPolynomial σ k} (hf₀ : IsRegular f₀) (I_es : Ideal (MvPolynomial σ k)) :
    Submodule k
      (_root_.Algebra.IntrinsicCotangentT1 k (MvPolynomial σ k ⧸ Ideal.span {f₀})) :=
  (equisingularTjurinaSubmodule f₀ I_es).comap
    (MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀).toLinearMap

/-- Membership in `equisingularCotangentT1Submodule hf₀ I_es` transfers along
`MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀`. -/
@[simp, grind =]
theorem mem_equisingularCotangentT1Submodule_iff {k : Type u} {σ : Type v} [CommRing k]
    {f₀ : MvPolynomial σ k} (hf₀ : IsRegular f₀) (I_es : Ideal (MvPolynomial σ k))
    (x : _root_.Algebra.IntrinsicCotangentT1 k (MvPolynomial σ k ⧸ Ideal.span {f₀})) :
    x ∈ equisingularCotangentT1Submodule hf₀ I_es ↔
      MvPolynomial.hypersurfaceCotangentT1EquivTjurinaScalars hf₀ x ∈
        equisingularTjurinaSubmodule f₀ I_es := by
  unfold equisingularCotangentT1Submodule
  exact Submodule.mem_comap

/-- **Origin-equimultiple Tjurina submodule** preserving multiplicity `≥ m` at the origin `0`
(`I_es = (⟨X_i⟩)^m`). -/
def equimultipleTjurinaSubmodule {k : Type u} {σ : Type v} [CommRing k]
    (f₀ : MvPolynomial σ k) (m : ℕ) :
    Submodule k (MvPolynomial.TjurinaAlgebra f₀) :=
  equisingularTjurinaSubmodule f₀
    (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k)) ^ m)

/-- Unfolding of `equimultipleTjurinaSubmodule` as an `equisingularTjurinaSubmodule`. -/
theorem equimultipleTjurinaSubmodule_eq {k : Type u} {σ : Type v} [CommRing k]
    (f₀ : MvPolynomial σ k) (m : ℕ) :
    equimultipleTjurinaSubmodule f₀ m =
      equisingularTjurinaSubmodule f₀
        (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k)) ^ m) := by
  unfold equimultipleTjurinaSubmodule; rfl

/-- **Cusp-versus-tacnode equimultiple dichotomy** over any field `K` with `(2 : K) ≠ 0` and
`(3 : K) ≠ 0`:
1. For the `A_2` cusp `f_cusp = X_0^3 + X_1^2`, every multiplicity-`≥ 2` perturbation at `(0, 0)`
   lies in the Jacobian ideal, so `equimultipleTjurinaSubmodule f_cusp 2 = ⊥`.
2. For the `A_3` tacnode `f_tac = X_0^4 + X_1^2`, the multiplicity-`2` perturbation `X_0^2` defines
   a nonzero equimultiple first-order deformation class (`equimultipleTjurinaSubmodule f_tac 2 ≠
   ⊥`). -/
theorem cusp_equimultiple_eq_bot_and_tacnode_nontrivial {K : Type u} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    equimultipleTjurinaSubmodule
        (MvPolynomial.brieskornPham ![3, 2] : MvPolynomial (Fin 2) K) 2 = ⊥ ∧
      equimultipleTjurinaSubmodule
        (MvPolynomial.brieskornPham ![4, 2] : MvPolynomial (Fin 2) K) 2 ≠ ⊥ := by
  let fCusp : MvPolynomial (Fin 2) K := MvPolynomial.brieskornPham ![3, 2]
  let fTac : MvPolynomial (Fin 2) K := MvPolynomial.brieskornPham ![4, 2]
  let mIdeal : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) K))
  constructor
  · -- Part 1: On `fCusp = X 0 ^ 3 + X 1 ^ 2`, `mIdeal ^ 2 ≤ tjurinaIdeal fCusp`
    rw [eq_bot_iff]
    rintro z ⟨p, hp, rfl⟩
    change MvPolynomial.mkTjurina fCusp p = 0
    rw [RingTheory.mkTjurina_eq_zero_iff]
    have hbp : fCusp = MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 2 := by
      rw [show fCusp = MvPolynomial.brieskornPham ![3, 2] from rfl,
        MvPolynomial.brieskornPham_def, Fin.sum_univ_two]
      simp
    have hx0sq : MvPolynomial.X 0 ^ 2 ∈ MvPolynomial.tjurinaIdeal fCusp := by
      have hd0 : MvPolynomial.pderiv 0 fCusp = 3 * MvPolynomial.X 0 ^ 2 := by
        rw [hbp, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero, add_zero]
        ring
      have hmem := RingTheory.derivation_mem_tjurinaIdeal (MvPolynomial.pderiv (R := K)) fCusp 0
      change MvPolynomial.pderiv 0 fCusp ∈ MvPolynomial.tjurinaIdeal fCusp at hmem
      rw [hd0] at hmem
      have hinv : MvPolynomial.C (3 : K)⁻¹ *
          (3 * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2) =
          MvPolynomial.X (0 : Fin 2) ^ 2 := by
        rw [← map_ofNat MvPolynomial.C 3, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h3, map_one,
          one_mul]
      rw [← hinv]
      exact Ideal.mul_mem_left _ _ hmem
    have hx1 : MvPolynomial.X 1 ∈ MvPolynomial.tjurinaIdeal fCusp := by
      have hd1 : MvPolynomial.pderiv 1 fCusp = 2 * MvPolynomial.X 1 := by
        rw [hbp, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide),
          mul_zero, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
        ring
      have hmem := RingTheory.derivation_mem_tjurinaIdeal (MvPolynomial.pderiv (R := K)) fCusp 1
      change MvPolynomial.pderiv 1 fCusp ∈ MvPolynomial.tjurinaIdeal fCusp at hmem
      rw [hd1] at hmem
      have hinv : MvPolynomial.C (2 : K)⁻¹ *
          (2 * (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)) =
          MvPolynomial.X (1 : Fin 2) := by
        rw [← map_ofNat MvPolynomial.C 2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one,
          one_mul]
      rw [← hinv]
      exact Ideal.mul_mem_left _ _ hmem
    have hm2_le : mIdeal ^ 2 ≤ MvPolynomial.tjurinaIdeal fCusp := by
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      have hgen : mIdeal ≤ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have ha' := hgen ha
      have hb' := hgen hb
      rw [Ideal.mem_span_pair] at ha' hb'
      rcases ha' with ⟨u₀, u₁, rfl⟩
      rcases hb' with ⟨v₀, v₁, rfl⟩
      have hprod :
          (u₀ * MvPolynomial.X 0 + u₁ * MvPolynomial.X 1) *
            (v₀ * MvPolynomial.X 0 + v₁ * MvPolynomial.X 1) =
          (u₀ * v₀) * MvPolynomial.X 0 ^ 2 +
            (u₀ * v₁ * MvPolynomial.X 0 + u₁ * v₀ * MvPolynomial.X 0 +
              u₁ * v₁ * MvPolynomial.X 1) * MvPolynomial.X 1 := by ring
      rw [hprod]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx0sq) (Ideal.mul_mem_left _ _ hx1)
    exact hm2_le hp
  · -- Part 2: On `fTac = X 0 ^ 4 + X 1 ^ 2`, `mkTjurina fTac (X 0 ^ 2) ≠ 0`
    intro hbot
    have hx0_mem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ∈ mIdeal :=
      Ideal.subset_span ⟨0, rfl⟩
    have hx0sq_mem : MvPolynomial.mkTjurina fTac (MvPolynomial.X 0 ^ 2) ∈
        equimultipleTjurinaSubmodule fTac 2 := by
      rw [equimultipleTjurinaSubmodule, mkTjurina_mem_equisingularTjurinaSubmodule_iff]
      apply Ideal.mem_sup_left
      rw [sq (MvPolynomial.X 0), pow_two mIdeal]
      exact Ideal.mul_mem_mul hx0_mem hx0_mem
    rw [hbot, Submodule.mem_bot] at hx0sq_mem
    let R3 := AdjoinRoot ((Polynomial.X : Polynomial K) ^ 3)
    let t : R3 := AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ 3)
    have ht3 : t ^ 3 = 0 := by
      change AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ 3) ^ 3 = 0
      rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
    let ev : MvPolynomial (Fin 2) K →ₐ[K] R3 := MvPolynomial.aeval ![t, 0]
    have hev_ker : MvPolynomial.tjurinaIdeal fTac ≤ RingHom.ker ev.toRingHom := by
      have hbp : fTac = MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 2 := by
        rw [show fTac = MvPolynomial.brieskornPham ![4, 2] from rfl,
          MvPolynomial.brieskornPham_def, Fin.sum_univ_two]
        simp
      rw [RingTheory.tjurinaIdeal_le_iff]
      refine ⟨?_, fun i ↦ ?_⟩
      · change ev fTac = 0
        rw [hbp, map_add, map_pow, map_pow]
        simp [ev, show t ^ 4 = t ^ 3 * t by ring, ht3]
      · fin_cases i
        · change ev (MvPolynomial.pderiv 0 fTac) = 0
          have hd0 : MvPolynomial.pderiv 0 fTac = 4 * MvPolynomial.X 0 ^ 3 := by
            rw [hbp, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
              MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide), mul_zero, add_zero]
            ring
          rw [hd0, map_mul, map_pow]
          simp [ev, ht3]
        · change ev (MvPolynomial.pderiv 1 fTac) = 0
          have hd1 : MvPolynomial.pderiv 1 fTac = 2 * MvPolynomial.X 1 := by
            rw [hbp, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide),
              mul_zero, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
            ring
          rw [hd1, map_mul]
          simp [ev]
    have ht2_zero : t ^ 2 = 0 := by
      have hmem := hev_ker (RingTheory.mkTjurina_eq_zero_iff.mp hx0sq_mem)
      simpa [ev] using hmem
    have hmonic : ((Polynomial.X : Polynomial K) ^ 3).Monic := Polynomial.monic_X_pow 3
    have hdeg : ((Polynomial.X : Polynomial K) ^ 3).natDegree = 3 := Polynomial.natDegree_X_pow 3
    let pb := AdjoinRoot.powerBasis' hmonic
    have hdim : pb.dim = 3 := (AdjoinRoot.powerBasis'_dim hmonic).trans hdeg
    have hpb2 : pb.basis ⟨2, by omega⟩ = t ^ 2 :=
      (pb.basis_eq_pow ⟨2, by omega⟩).trans (by rw [AdjoinRoot.powerBasis'_gen])
    exact pb.basis.ne_zero ⟨2, by omega⟩ (hpb2.trans ht2_zero)

end HypersurfaceKodairaSpencerAndVersal

end Algebra

end PaperLib
