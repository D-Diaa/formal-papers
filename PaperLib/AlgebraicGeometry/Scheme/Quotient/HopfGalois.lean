module

public import PaperLib.Algebra.Bialgebra.ComoduleAlgebra
public import PaperLib.AlgebraicGeometry.Scheme.ReductiveGroupTorsor.HopfGaloisTorsor.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Etale.Descent
import TauCeti.Algebra.MonoidAlgebra.Etale
import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Fppf

/-!
# Hopf–Galois Affine Group-Scheme Quotients, Universal Base Change, and Diagonalizable Torsors

Develops intrinsic affine coinvariant quotients `coinvariantQuotient R H A = Spec (A^{co H})` for
right `H`-comodule algebras `A`, their contravariant functoriality and unconditional affine-target
universal property, categorical coequalizers in `Scheme.{u}`, faithfully flat descent of geometric
morphism properties (including `Spaces.EtaleAtlas` and `Unramified`), **universal base change**
along arbitrary (possibly non-flat) `B`-algebras `B'` with universal coinvariant commutation and
pullback squares, and `[Nontrivial]` diagonalizable `μ₂` and `ℤ/2ℤ` parity witnesses.

## Main declarations
- `PaperLib.ComoduleAlgebra.coinvariantQuotient`, `coinvariantProjection`,
  `coinvariantQuotientMap`, `coinvariantQuotientCongr`
- `PaperLib.ComoduleAlgebra.coinvariantDesc`, `coinvariantAffineHomEquiv`, `coinvariantQuotientIso`,
  `IsHopfGaloisOver.coinvariantQuotientIso`
- `PaperLib.ComoduleAlgebra.hopfGaloisDesc`, `hopfGaloisHomEquiv`, `isColimitHopfGaloisCofork`
- `PaperLib.ComoduleAlgebra.IsHopfGaloisOver.flat_specMap`, `surjective_specMap`,
  `isFinite_specMap`, `locallyOfFinitePresentation_specMap`, `etale_specMap`,
  `etaleAtlas_yoneda_specMap`, `smooth_specMap`, `unramified_specMap`, `formallyUnramified_specMap`
- `PaperLib.ComoduleAlgebra.IsHopfGaloisOver.baseChange`, `coinvariantsBaseChangeEquiv`,
  `coinvariantQuotientBaseChangeIso`, `isPullback_coinvariantProjection_baseChange`,
  `isColimitHopfGaloisBaseChangeCofork`, `isColimitFppfYonedaBaseChangeCofork`
- `PaperLib.ComoduleAlgebra.isHopfGaloisOver_mu2_zmod2`, `isFinite_specMap_mu2_zmod2`,
  `not_etale_specMap_mu2_zmod2`, `isFinite_specMap_mu2_poly_zmod2`,
  `not_etale_specMap_mu2_poly_zmod2`, `isFinite_specMap_mu2_rat`, `etale_specMap_mu2_rat`,
  `etaleAtlas_yoneda_specMap_mu2_rat`, `not_surjective_galoisMap_zmod2Poly`,
  `not_isHopfGaloisOver_zmod2Poly`
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct PaperLib.ComoduleAlgebra

namespace PaperLib.ComoduleAlgebra

open TauCeti.ComoduleAlgebra

universe u

/-! ### 1. Intrinsic affine coinvariant quotients and contravariant functoriality -/

/-- Commutative ring structure on `coinvariants R H A` for `[CommSemiring R]` and `[CommRing A]`. -/
noncomputable scoped instance instCommRingCoinvariants {R H A : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [CommRing A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A] :
    CommRing (coinvariants R H A) :=
  let _ : Neg (coinvariants R H A) := ⟨fun x ↦ ⟨-x.1, by
    rw [mem_coinvariants, map_neg, mem_coinvariants.mp x.2, TensorProduct.neg_tmul]⟩⟩
  let _ : Sub (coinvariants R H A) := ⟨fun x y ↦ ⟨x.1 - y.1, by
    rw [mem_coinvariants, map_sub, mem_coinvariants.mp x.2, mem_coinvariants.mp y.2,
      ← TensorProduct.sub_tmul]⟩⟩
  let _ : SMul ℤ (coinvariants R H A) := ⟨fun n x ↦ ⟨n • x.1, by
    rw [mem_coinvariants, map_zsmul, mem_coinvariants.mp x.2, TensorProduct.smul_tmul']⟩⟩
  let _ : IntCast (coinvariants R H A) := ⟨fun n ↦ ⟨(n : A), by
    rw [mem_coinvariants, ← coactAlgHom_apply, map_intCast, Algebra.TensorProduct.intCast_def]⟩⟩
  Subtype.coe_injective.commRing Subtype.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

section CoinvariantQuotient
variable (R : Type*) (H A : Type u) [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]

/-- The intrinsic **affine coinvariant quotient** `Spec (A^{co H})` of `Spec A`. -/
noncomputable abbrev coinvariantQuotient : Scheme.{u} := Spec (.of (coinvariants R H A))

/-- Unfolding lemma for `coinvariantQuotient`. -/
theorem coinvariantQuotient_def : coinvariantQuotient R H A = Spec (.of (coinvariants R H A)) :=
  (rfl)

/-- The canonical **coinvariant projection** `Spec A ⟶ coinvariantQuotient R H A`. -/
noncomputable def coinvariantProjection : Spec (.of A) ⟶ coinvariantQuotient R H A :=
  Spec.algebraMap (coinvariants R H A) A

/-- Unfolding lemma for `coinvariantProjection`. -/
theorem coinvariantProjection_def :
    coinvariantProjection R H A = Spec.algebraMap (coinvariants R H A) A := (rfl)

/-- Underlying topological map of `coinvariantProjection R H A` is `PrimeSpectrum.comap`. -/
@[simp] theorem coinvariantProjection_base_apply (x : PrimeSpectrum A) :
    (coinvariantProjection R H A).base x =
      PrimeSpectrum.comap (algebraMap (coinvariants R H A) A) x := by
  rw [coinvariantProjection_def]
  exact Spec.map_apply (CommRingCat.ofHom (algebraMap (coinvariants R H A) A)) x

/-- **Coaction invariance of the coinvariant projection** on `Spec (A ⊗[R] H)`. -/
@[reassoc (attr := simp)] theorem specMap_coact_coinvariantProjection :
    Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫
        coinvariantProjection R H A =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        coinvariantProjection R H A := by
  rw [coinvariantProjection_def, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (by ext x; simpa [coactAlgHom_apply] using mem_coinvariants.mp x.2)

end CoinvariantQuotient

section Functoriality
variable {R : Type*} {H A A' A'' : Type u} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]
  [CommRing A'] [Algebra R A'] [TauCeti.ComoduleAlgebra R H A']
  [CommRing A''] [Algebra R A''] [TauCeti.ComoduleAlgebra R H A'']

/-- Contravariant scheme morphism induced on coinvariant quotients by `φ : Hom R H A A'`. -/
noncomputable def coinvariantQuotientMap (φ : Hom R H A A') :
    coinvariantQuotient R H A' ⟶ coinvariantQuotient R H A :=
  Spec.map (CommRingCat.ofHom φ.coinvariantsMap.toRingHom)

/-- Unfolding lemma for `coinvariantQuotientMap`. -/
theorem coinvariantQuotientMap_def (φ : Hom R H A A') :
    coinvariantQuotientMap φ = Spec.map (CommRingCat.ofHom φ.coinvariantsMap.toRingHom) := (rfl)

/-- `coinvariantQuotientMap φ` intertwines the coinvariant projections of `A'` and `A`. -/
@[reassoc (attr := simp)] theorem coinvariantProjection_map (φ : Hom R H A A') :
    coinvariantProjection R H A' ≫ coinvariantQuotientMap φ =
      Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom) ≫ coinvariantProjection R H A := by
  rw [coinvariantQuotientMap_def, coinvariantProjection_def, coinvariantProjection_def,
    ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (by ext x; simp)

/-- `coinvariantQuotientMap` sends the identity comodule-algebra morphism to the identity. -/
@[simp] theorem coinvariantQuotientMap_id :
    coinvariantQuotientMap (Hom.id R H A) = 𝟙 (coinvariantQuotient R H A) := by
  rw [coinvariantQuotientMap_def, Hom.coinvariantsMap_id]
  exact Spec.map_id (CommRingCat.of (coinvariants R H A))

/-- Contravariant composition law for `coinvariantQuotientMap`. -/
@[reassoc] theorem coinvariantQuotientMap_comp (ψ : Hom R H A' A'') (φ : Hom R H A A') :
    coinvariantQuotientMap (ψ.comp φ) = coinvariantQuotientMap ψ ≫ coinvariantQuotientMap φ := by
  rw [coinvariantQuotientMap_def, coinvariantQuotientMap_def, coinvariantQuotientMap_def,
    ← Spec.map_comp]
  exact congrArg Spec.map (by ext x; simp)

/-- Contravariant scheme isomorphism induced on coinvariant quotients by `e : Equiv R H A A'`. -/
noncomputable def coinvariantQuotientCongr (e : Equiv R H A A') :
    coinvariantQuotient R H A' ≅ coinvariantQuotient R H A where
  hom := coinvariantQuotientMap e.toHom
  inv := coinvariantQuotientMap e.symm.toHom
  hom_inv_id := by
    rw [← coinvariantQuotientMap_comp, e.toHom_comp_symm_toHom, coinvariantQuotientMap_id]
  inv_hom_id := by
    rw [← coinvariantQuotientMap_comp, e.symm_toHom_comp_toHom, coinvariantQuotientMap_id]

/-- Forward morphism of `coinvariantQuotientCongr e` is `coinvariantQuotientMap e.toHom`. -/
@[simp, grind =] theorem coinvariantQuotientCongr_hom (e : Equiv R H A A') :
    (coinvariantQuotientCongr e).hom = coinvariantQuotientMap e.toHom := (rfl)

/-- Inverse morphism of `coinvariantQuotientCongr e` is `coinvariantQuotientMap e.symm.toHom`. -/
@[simp, grind =] theorem coinvariantQuotientCongr_inv (e : Equiv R H A A') :
    (coinvariantQuotientCongr e).inv = coinvariantQuotientMap e.symm.toHom := (rfl)

/-- `(coinvariantQuotientCongr e).hom` intertwines the coinvariant projections of `A'` and `A`. -/
@[reassoc] theorem coinvariantProjection_congr_hom (e : Equiv R H A A') :
    coinvariantProjection R H A' ≫ (coinvariantQuotientCongr e).hom =
      Spec.map (CommRingCat.ofHom e.toAlgEquiv.toAlgHom.toRingHom) ≫
        coinvariantProjection R H A := by
  rw [coinvariantQuotientCongr_hom, coinvariantProjection_map, Equiv.toAlgHom_toHom]

/-- `coinvariantQuotientCongr` sends the identity equivalence to `Iso.refl`. -/
@[simp] theorem coinvariantQuotientCongr_refl :
    coinvariantQuotientCongr (TauCeti.ComoduleAlgebra.Equiv.refl R H A) =
      Iso.refl (coinvariantQuotient R H A) := by
  ext1; simp

/-- `coinvariantQuotientCongr` commutes with inverting equivalences. -/
@[simp] theorem coinvariantQuotientCongr_symm (e : Equiv R H A A') :
    coinvariantQuotientCongr e.symm = (coinvariantQuotientCongr e).symm := by ext1; rfl

/-- Contravariant transitivity law for `coinvariantQuotientCongr`. -/
theorem coinvariantQuotientCongr_trans (e₁ : Equiv R H A A') (e₂ : Equiv R H A' A'') :
    coinvariantQuotientCongr (e₁.trans e₂) =
      (coinvariantQuotientCongr e₂).trans (coinvariantQuotientCongr e₁) := by
  ext1; simp [coinvariantQuotientMap_comp]

end Functoriality

/-! ### 2. Affine-target universal property and coinvariant identification for torsors -/

section AffineUniversal
variable {R : Type*} {H A : Type u} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]

private theorem preimage_mem_coinvariants {Y : Scheme.{u}} [IsAffine Y] (f : Spec (.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f)
    (s : Γ(Y, ⊤)) : (Spec.preimage (f ≫ Y.isoSpec.hom)).hom s ∈ coinvariants R H A := by
  rw [mem_coinvariants]
  have h := congrArg Spec.preimage (congrArg (fun k ↦ k ≫ Y.isoSpec.hom) hf)
  simpa only [Category.assoc, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom, RingHom.comp_apply, RingHom.coe_coe,
    coactAlgHom_apply, Algebra.TensorProduct.includeLeftRingHom_apply] using
    congrArg (fun k ↦ k.hom s) h

/-- **Unconditional affine-target descent** through `coinvariantProjection R H A`. -/
noncomputable def coinvariantDesc {Y : Scheme.{u}} [IsAffine Y] (f : Spec (.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f) :
    coinvariantQuotient R H A ⟶ Y :=
  Spec.map (CommRingCat.ofHom ((Spec.preimage (f ≫ Y.isoSpec.hom)).hom.codRestrict
    (coinvariants R H A) (preimage_mem_coinvariants f hf))) ≫ Y.isoSpec.inv

/-- Universal factorization property of `coinvariantDesc` through `coinvariantProjection`. -/
@[reassoc (attr := simp)]
theorem coinvariantProjection_desc {Y : Scheme.{u}} [IsAffine Y] (f : Spec (.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f) :
    coinvariantProjection R H A ≫ coinvariantDesc f hf = f := by
  rw [coinvariantDesc, coinvariantProjection_def, ← Category.assoc, ← Spec.map_comp]
  have hcomp : CommRingCat.ofHom ((Spec.preimage (f ≫ Y.isoSpec.hom)).hom.codRestrict
      (coinvariants R H A) (preimage_mem_coinvariants f hf)) ≫
      CommRingCat.ofHom (algebraMap (coinvariants R H A) A) =
      Spec.preimage (f ≫ Y.isoSpec.hom) := by ext s; rfl
  rw [hcomp, Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Affine-target uniqueness along `coinvariantProjection R H A`. -/
@[ext] theorem coinvariantQuotient_hom_ext {Y : Scheme.{u}} [IsAffine Y]
    {g₁ g₂ : coinvariantQuotient R H A ⟶ Y}
    (h : coinvariantProjection R H A ≫ g₁ = coinvariantProjection R H A ≫ g₂) : g₁ = g₂ := by
  rw [coinvariantProjection_def] at h
  exact eq_of_SpecMap_comp_eq_of_isAffineOpen
    (CommRingCat.ofHom (algebraMap (coinvariants R H A) A)) Subtype.val_injective ⊤
    (isAffineOpen_top Y) (by simp) (by simp) h

/-- **Unconditional affine-target universal property** of `coinvariantProjection R H A`. -/
theorem existsUnique_coinvariantDesc {Y : Scheme.{u}} [IsAffine Y] (f : Spec (.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f) :
    ∃! g : coinvariantQuotient R H A ⟶ Y, coinvariantProjection R H A ≫ g = f :=
  ⟨coinvariantDesc f hf, coinvariantProjection_desc f hf,
    fun _ hg ↦ coinvariantQuotient_hom_ext (hg.trans (coinvariantProjection_desc f hf).symm)⟩

/-- `coinvariantDesc` recovers `g` when applied to `coinvariantProjection R H A ≫ g`. -/
@[simp] theorem coinvariantDesc_projection {Y : Scheme.{u}} [IsAffine Y]
    (g : coinvariantQuotient R H A ⟶ Y) :
    coinvariantDesc (coinvariantProjection R H A ≫ g)
      (by rw [specMap_coact_coinvariantProjection_assoc]) = g :=
  coinvariantQuotient_hom_ext (coinvariantProjection_desc _ _)

variable (R H A) in
/-- Equivalence `(coinvariantQuotient R H A ⟶ Y) ≃` invariant `Spec A ⟶ Y` (`[IsAffine Y]`). -/
noncomputable def coinvariantAffineHomEquiv (Y : Scheme.{u}) [IsAffine Y] :
    (coinvariantQuotient R H A ⟶ Y) ≃
      {f : Spec (.of A) ⟶ Y //
        Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f} where
  toFun g := ⟨coinvariantProjection R H A ≫ g, by rw [specMap_coact_coinvariantProjection_assoc]⟩
  invFun f := coinvariantDesc f.1 f.2
  left_inv g := coinvariantDesc_projection g
  right_inv f := Subtype.ext (coinvariantProjection_desc f.1 f.2)

/-- Underlying morphism of `coinvariantAffineHomEquiv R H A Y g`. -/
@[simp, grind =] theorem coinvariantAffineHomEquiv_apply_coe {Y : Scheme.{u}} [IsAffine Y]
    (g : coinvariantQuotient R H A ⟶ Y) :
    ((coinvariantAffineHomEquiv R H A Y g) : Spec (.of A) ⟶ Y) =
      coinvariantProjection R H A ≫ g := (rfl)

/-- Inverse of `coinvariantAffineHomEquiv` is given by `coinvariantDesc`. -/
@[simp, grind =] theorem coinvariantAffineHomEquiv_symm_apply {Y : Scheme.{u}} [IsAffine Y]
    (f : {f : Spec (.of A) ⟶ Y //
      Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f}) :
    (coinvariantAffineHomEquiv R H A Y).symm f = coinvariantDesc f.1 f.2 := (rfl)

end AffineUniversal

section CoinvariantIdentification
variable {R : Type*} {H A B : Type u} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

/-- Isomorphism `coinvariantQuotient R H A ≅ Spec (.of B)` from `coinvariantsEquiv hB hinj`. -/
noncomputable def coinvariantQuotientIso [Module.FaithfullyFlat B A]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hinj : Function.Injective (galoisMap B hB)) : coinvariantQuotient R H A ≅ Spec (.of B) where
  hom := Spec.map (CommRingCat.ofHom (coinvariantsEquiv hB hinj).toAlgHom.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (coinvariantsEquiv hB hinj).symm.toAlgHom.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]; exact (congrArg Spec.map (by ext x; simp)).trans (Spec.map_id _)
  inv_hom_id := by
    rw [← Spec.map_comp]; exact (congrArg Spec.map (by ext b; simp)).trans (Spec.map_id _)

/-- Forward morphism of `coinvariantQuotientIso` is induced by `coinvariantsEquiv`. -/
theorem coinvariantQuotientIso_hom [Module.FaithfullyFlat B A]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hinj : Function.Injective (galoisMap B hB)) :
    (coinvariantQuotientIso hB hinj).hom =
      Spec.map (CommRingCat.ofHom (coinvariantsEquiv hB hinj).toAlgHom.toRingHom) := (rfl)

/-- `coinvariantQuotientIso hB hinj` intertwines `coinvariantProjection` and `Spec.map`. -/
@[reassoc (attr := simp)]
theorem coinvariantProjection_coinvariantQuotientIso_hom [Module.FaithfullyFlat B A]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    (hinj : Function.Injective (galoisMap B hB)) :
    coinvariantProjection R H A ≫ (coinvariantQuotientIso hB hinj).hom =
      Spec.map (CommRingCat.ofHom (algebraMap B A)) := by
  rw [coinvariantQuotientIso_hom, coinvariantProjection_def, ← Spec.map_comp]
  exact congrArg Spec.map (by ext b; exact coe_coinvariantsEquiv_apply hB hinj b)

/-- Specialization of `coinvariantQuotientIso` to
`[PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]`. -/
noncomputable def IsHopfGaloisOver.coinvariantQuotientIso
    [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] :
    coinvariantQuotient R H A ≅ Spec (.of B) :=
  PaperLib.ComoduleAlgebra.coinvariantQuotientIso
    h.algebraMap_mem_coinvariants h.bijective_galoisMap.injective

/-- Compatibility of `IsHopfGaloisOver.coinvariantQuotientIso` with `coinvariantProjection`. -/
@[reassoc (attr := simp)] theorem IsHopfGaloisOver.coinvariantProjection_coinvariantQuotientIso_hom
    [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] :
    coinvariantProjection R H A ≫ (IsHopfGaloisOver.coinvariantQuotientIso (R := R) (H := H)
      (B := B) (A := A)).hom = Spec.map (CommRingCat.ofHom (algebraMap B A)) :=
  PaperLib.ComoduleAlgebra.coinvariantProjection_coinvariantQuotientIso_hom
    h.algebraMap_mem_coinvariants h.bijective_galoisMap.injective

end CoinvariantIdentification

/-! ### 3. Scheme coequalizer, morphism-property descent, and universal base change -/

section SchemeCoequalizer
variable {R : Type*} {H B A : Type u} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
  [TauCeti.ComoduleAlgebra R H A]

/-- Coaction invariance of `Spec A ⟶ Spec B` for
`[PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]`. -/
@[reassoc] theorem IsHopfGaloisOver.specMap_coact_specMap
    [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] :
    Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B A)) =
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B A)) :=
  (isPullback_SpecMap_of_bijective_galoisMap
    h.algebraMap_mem_coinvariants h.bijective_galoisMap).w.symm

/-- **Global scheme descent for Hopf–Galois torsors** into an *arbitrary* scheme `Z`. -/
noncomputable def hopfGaloisDesc [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    {Z : Scheme.{u}} (f : Spec (.of A) ⟶ Z)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f) :
    Spec (.of B) ⟶ Z :=
  (existsUnique_SpecMap_comp_eq h.algebraMap_mem_coinvariants h.bijective_galoisMap f hf).choose

/-- Universal factorization property of `hopfGaloisDesc` through `Spec.map (algebraMap B A)`. -/
@[reassoc (attr := simp)]
theorem specMap_hopfGaloisDesc [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    {Z : Scheme.{u}} (f : Spec (.of A) ⟶ Z)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f) :
    Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫
      hopfGaloisDesc (R := R) (H := H) (B := B) f hf = f :=
  (existsUnique_SpecMap_comp_eq
    h.algebraMap_mem_coinvariants h.bijective_galoisMap f hf).choose_spec.1

/-- Uniqueness of global scheme descent along `Spec.map (algebraMap B A)`. -/
theorem hopfGalois_hom_ext [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    {Z : Scheme.{u}} {g₁ g₂ : Spec (.of B) ⟶ Z}
    (hg : Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ g₁ =
      Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ g₂) : g₁ = g₂ := by
  have hw := IsHopfGaloisOver.specMap_coact_specMap (R := R) (H := H) (B := B) (A := A)
  have hinv : Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ g₂) =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ g₂) := by
    rw [← Category.assoc, hw, Category.assoc]
  obtain ⟨_, _, huniq⟩ := existsUnique_SpecMap_comp_eq
    h.algebraMap_mem_coinvariants h.bijective_galoisMap _ hinv
  exact (huniq g₁ hg).trans (huniq g₂ rfl).symm

/-- `hopfGaloisDesc` recovers `g` when applied to `Spec.map (algebraMap B A) ≫ g`. -/
@[simp] theorem hopfGaloisDesc_specMap [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    {Z : Scheme.{u}} (g : Spec (.of B) ⟶ Z) :
    hopfGaloisDesc (R := R) (H := H) (B := B)
      (Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ g) (by
        have hw := IsHopfGaloisOver.specMap_coact_specMap (R := R) (H := H) (B := B) (A := A)
        rw [← Category.assoc, hw, Category.assoc]) = g :=
  hopfGalois_hom_ext (R := R) (H := H) (specMap_hopfGaloisDesc _ _)

variable (R H B A) in
/-- Equivalence between `Spec B ⟶ Z` and `Spec H`-invariant morphisms `Spec A ⟶ Z`. -/
noncomputable def hopfGaloisHomEquiv [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    (Z : Scheme.{u}) :
    (Spec (.of B) ⟶ Z) ≃
      {f : Spec (.of A) ⟶ Z //
        Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f} where
  toFun g := ⟨Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ g, by
    have hw := IsHopfGaloisOver.specMap_coact_specMap (R := R) (H := H) (B := B) (A := A)
    rw [← Category.assoc, hw, Category.assoc]⟩
  invFun f := hopfGaloisDesc (R := R) (H := H) (B := B) f.1 f.2
  left_inv g := hopfGaloisDesc_specMap (R := R) (H := H) g
  right_inv f := Subtype.ext (specMap_hopfGaloisDesc (R := R) (H := H) f.1 f.2)

/-- Underlying morphism of `hopfGaloisHomEquiv R H B A Z g`. -/
@[simp, grind =] theorem hopfGaloisHomEquiv_apply_coe
    [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] {Z : Scheme.{u}}
    (g : Spec (.of B) ⟶ Z) :
    ((hopfGaloisHomEquiv R H B A Z g) : Spec (.of A) ⟶ Z) =
      Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ g := (rfl)

/-- Inverse of `hopfGaloisHomEquiv` is given by `hopfGaloisDesc`. -/
@[simp, grind =] theorem hopfGaloisHomEquiv_symm_apply
    [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] {Z : Scheme.{u}}
    (f : {f : Spec (.of A) ⟶ Z //
      Spec.map (CommRingCat.ofHom (coactAlgHom R H A : A →+* A ⊗[R] H)) ≫ f =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ f}) :
    (hopfGaloisHomEquiv R H B A Z).symm f =
      hopfGaloisDesc (R := R) (H := H) (B := B) f.1 f.2 := (rfl)

variable (R H B A) in
/-- **Categorical coequalizer in `Scheme.{u}`** for
`[PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]`. -/
noncomputable def isColimitHopfGaloisCofork
    [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] :
    IsColimit (Cofork.ofπ (Spec.map (CommRingCat.ofHom (algebraMap B A)))
      (isPullback_SpecMap_of_bijective_galoisMap
        h.algebraMap_mem_coinvariants h.bijective_galoisMap).w :
      Cofork (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
        (Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom))) :=
  Cofork.IsColimit.mk _ (fun s ↦ hopfGaloisDesc (R := R) (H := H) s.π s.condition.symm)
    (fun s ↦ specMap_hopfGaloisDesc (R := R) (H := H) s.π s.condition.symm)
    (fun s _ hm ↦ hopfGalois_hom_ext (R := R) (H := H)
      (hm.trans (specMap_hopfGaloisDesc (R := R) (H := H) s.π s.condition.symm).symm))

end SchemeCoequalizer

section MorphismDescent
section SemiringBase
variable {R : Type*} {H B A : Type u} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
  [TauCeti.ComoduleAlgebra R H A]

/-- The torsor projection `Spec A ⟶ Spec B` of a Hopf–Galois extension is flat. -/
theorem IsHopfGaloisOver.flat_specMap [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap B A))) :=
  ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap B A))).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 (inferInstance : Module.FaithfullyFlat B A))).1

/-- The torsor projection `Spec A ⟶ Spec B` of a Hopf–Galois extension is surjective. -/
theorem IsHopfGaloisOver.surjective_specMap [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap B A))) :=
  ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap B A))).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 (inferInstance : Module.FaithfullyFlat B A))).2

/-- If `H` is module-finite over `R`, then `Spec A ⟶ Spec B` is a finite morphism of schemes. -/
theorem IsHopfGaloisOver.isFinite_specMap [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Module.Finite R H] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap B A))) :=
  isFinite_SpecMap_of_bijective_galoisMap h.algebraMap_mem_coinvariants h.bijective_galoisMap

end SemiringBase

section CommRingBase
variable {R : Type*} {H B A : Type u} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
  [TauCeti.ComoduleAlgebra R H A]

/-- Faithfully flat descent of smoothness from `H / R` to `A / B`. -/
theorem IsHopfGaloisOver.smooth [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.Smooth R H] :
    Algebra.Smooth B A :=
  have : Algebra.Smooth A (A ⊗[B] A) := .of_equiv
    (AlgEquiv.ofBijective (galoisMap B h.algebraMap_mem_coinvariants) h.bijective_galoisMap).symm
  .of_smooth_tensorProduct_of_faithfullyFlat A

/-- Faithfully flat descent of unramifiedness from `H / R` to `A / B`. -/
theorem IsHopfGaloisOver.unramified [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.Unramified R H] :
    Algebra.Unramified B A :=
  have : Algebra.Unramified A (A ⊗[B] A) := .of_equiv
    (AlgEquiv.ofBijective (galoisMap B h.algebraMap_mem_coinvariants) h.bijective_galoisMap).symm
  .of_unramified_tensorProduct_of_faithfullyFlat A

/-- Faithfully flat descent of formal unramifiedness from `H / R` to `A / B`. -/
theorem IsHopfGaloisOver.formallyUnramified
    [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.FormallyUnramified R H] : Algebra.FormallyUnramified B A :=
  have : Algebra.FormallyUnramified A (A ⊗[B] A) := .of_equiv
    (AlgEquiv.ofBijective (galoisMap B h.algebraMap_mem_coinvariants) h.bijective_galoisMap).symm
  .of_formallyUnramified_tensorProduct_of_faithfullyFlat A

/-- Descent of `LocallyOfFinitePresentation` from `H / R` to `Spec A ⟶ Spec B`. -/
theorem IsHopfGaloisOver.locallyOfFinitePresentation_specMap
    [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.FinitePresentation R H] :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap B A))) :=
  locallyOfFinitePresentation_SpecMap_of_bijective_galoisMap
    h.algebraMap_mem_coinvariants h.bijective_galoisMap

/-- If `H` is étale over `R`, then `Spec A ⟶ Spec B` is an étale morphism of schemes. -/
theorem IsHopfGaloisOver.etale_specMap [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.Etale R H] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by
  have : Algebra.Etale B A :=
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver.etale (F := R) (H := H) (K := B) (A := A)
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  infer_instance

/-- If `H` is étale over `R`, then `yoneda.map (Spec A ⟶ Spec B)` is an **étale atlas**. -/
theorem IsHopfGaloisOver.etaleAtlas_yoneda_specMap
    [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A] [Algebra.Etale R H] :
    TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas
      (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap B A)))) :=
  (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff _).2
    ⟨IsHopfGaloisOver.etale_specMap (R := R) (H := H),
     IsHopfGaloisOver.surjective_specMap (R := R) (H := H)⟩

/-- If `H` is smooth over `R`, then `Spec A ⟶ Spec B` is a smooth morphism of schemes. -/
theorem IsHopfGaloisOver.smooth_specMap [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.Smooth R H] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by
  have : Algebra.Smooth B A := IsHopfGaloisOver.smooth (R := R) (H := H)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  infer_instance

/-- Descent of `TauCeti.AlgebraicGeometry.Unramified` from `H / R` to `Spec A ⟶ Spec B`. -/
theorem IsHopfGaloisOver.unramified_specMap [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.Unramified R H] :
    TauCeti.AlgebraicGeometry.Unramified (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by
  have hunr : Algebra.Unramified B A := IsHopfGaloisOver.unramified (R := R) (H := H)
  rw [TauCeti.AlgebraicGeometry.Unramified.Spec_iff]
  convert hunr; exact Algebra.algebra_ext _ _ fun _ ↦ rfl

/-- If `H` is formally unramified over `R`, then `Spec A ⟶ Spec B` is formally unramified. -/
theorem IsHopfGaloisOver.formallyUnramified_specMap
    [PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
    [Algebra.FormallyUnramified R H] :
    FormallyUnramified (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by
  have : Algebra.FormallyUnramified B A := IsHopfGaloisOver.formallyUnramified (R := R) (H := H)
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
    RingHom.formallyUnramified_algebraMap]
  infer_instance

end CommRingBase
end MorphismDescent

section UniversalBaseChange
section SemiringBaseChange
variable {R : Type*} {H B A : Type u} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
  [TauCeti.ComoduleAlgebra R H A]

/-- Equivariant right-factor inclusion `a ↦ 1 ⊗ a : Hom R H A (B' ⊗[B] A)`. -/
noncomputable def baseChangeIncludeRightHom (B' : Type u) [CommRing B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' hB; Hom R H A (B' ⊗[B] A) :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' hB
  { toAlgHom := (Algebra.TensorProduct.includeRight : A →ₐ[B] B' ⊗[B] A).restrictScalars R
    map_coact' := by
      ext a
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, coactAlgHom_apply, coact_baseChange,
        baseChangeCoact_tmul]
      induction TauCeti.Comodule.coact (R := R) (C := H) a using TensorProduct.inductionOn with
      | tmul x y => simp
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv] }

/-- Evaluation of `baseChangeIncludeRightHom B' hB` on `a : A` is `1 ⊗ₜ a`. -/
@[simp]
theorem baseChangeIncludeRightHom_apply (B' : Type u) [CommRing B'] [Algebra R B'] [Algebra B B']
    [IsScalarTower R B B'] (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) (a : A) :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' hB
    baseChangeIncludeRightHom B' hB a = (1 : B') ⊗ₜ[B] a := (rfl)

section HopfGaloisBaseChange
variable [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
  (B' : Type u) [CommRing B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']

/-- **Universal base change of Hopf–Galois extensions**: for *any* commutative `B`-algebra `B'`
(requiring **no flatness** on `B → B'`), `B' ⊗[B] A` is again `H`-Hopf–Galois over `B'`. -/
theorem IsHopfGaloisOver.baseChange :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B' (B' ⊗[B] A) :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  { faithfullyFlat := inferInstance
    algebraMap_mem_coinvariants :=
      algebraMap_mem_coinvariants_baseChange h.algebraMap_mem_coinvariants
    bijective_galoisMap :=
      galoisMap_baseChange_bijective B' h.algebraMap_mem_coinvariants h.bijective_galoisMap }

/-- **Universal coinvariant commutation** `B' ≃ₐ[R] coinvariants R H (B' ⊗[B] A)` for any `B'`. -/
noncomputable def coinvariantsBaseChangeEquiv :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    B' ≃ₐ[R] coinvariants R H (B' ⊗[B] A) :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  have hbc := IsHopfGaloisOver.baseChange (h := h) B'
  coinvariantsEquiv hbc.algebraMap_mem_coinvariants hbc.bijective_galoisMap.injective

/-- Underlying tensor of `coinvariantsBaseChangeEquiv B' b'` is `b' ⊗ₜ 1`. -/
@[simp] theorem coe_coinvariantsBaseChangeEquiv_apply (b' : B') :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    ((coinvariantsBaseChangeEquiv (h := h) B' b') : B' ⊗[B] A) =
      algebraMap B' (B' ⊗[B] A) b' :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  have hbc := IsHopfGaloisOver.baseChange (h := h) B'
  coe_coinvariantsEquiv_apply hbc.algebraMap_mem_coinvariants hbc.bijective_galoisMap.injective b'

/-- Applying `algebraMap B' _` to `(coinvariantsBaseChangeEquiv B').symm x` recovers `x`. -/
theorem algebraMap_coinvariantsBaseChangeEquiv_symm_apply
    (x : let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
      coinvariants R H (B' ⊗[B] A)) :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    algebraMap B' (B' ⊗[B] A) ((coinvariantsBaseChangeEquiv (h := h) B').symm x) = x :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  have hbc := IsHopfGaloisOver.baseChange (h := h) B'
  algebraMap_coinvariantsEquiv_symm_apply
    hbc.algebraMap_mem_coinvariants hbc.bijective_galoisMap.injective x

/-- Pure tensor form of `(coinvariantsBaseChangeEquiv B').symm x ⊗ₜ 1 = x`. -/
@[simp] theorem tmul_one_coinvariantsBaseChangeEquiv_symm_apply
    (x : let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
      coinvariants R H (B' ⊗[B] A)) :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    ((coinvariantsBaseChangeEquiv (h := h) B').symm x) ⊗ₜ[B] (1 : A) = x := by
  simpa only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    using algebraMap_coinvariantsBaseChangeEquiv_symm_apply (h := h) B' x

/-- Scheme isomorphism `coinvariantQuotient R H (B' ⊗[B] A) ≅ Spec (.of B')` for arbitrary `B'`. -/
noncomputable def coinvariantQuotientBaseChangeIso :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    coinvariantQuotient R H (B' ⊗[B] A) ≅ Spec (.of B') :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  have _ := IsHopfGaloisOver.baseChange (h := h) B'
  IsHopfGaloisOver.coinvariantQuotientIso (R := R) (H := H) (B := B') (A := B' ⊗[B] A)

/-- Compatibility of `coinvariantQuotientBaseChangeIso` with `coinvariantProjection`. -/
@[reassoc] theorem coinvariantProjection_coinvariantQuotientBaseChangeIso_hom :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    coinvariantProjection R H (B' ⊗[B] A) ≫ (coinvariantQuotientBaseChangeIso (h := h) B').hom =
      Spec.map (CommRingCat.ofHom (algebraMap B' (B' ⊗[B] A))) :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  have _ := IsHopfGaloisOver.baseChange (h := h) B'
  IsHopfGaloisOver.coinvariantProjection_coinvariantQuotientIso_hom

/-- **Cartesian pullback square of intrinsic coinvariant projections under arbitrary base change**
(requiring **no flatness** on `B → B'`). -/
theorem isPullback_coinvariantProjection_baseChange :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    IsPullback (coinvariantProjection R H (B' ⊗[B] A))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[B] B' ⊗[B] A).toRingHom))
      (coinvariantQuotientMap (baseChangeIncludeRightHom B' h.algebraMap_mem_coinvariants))
      (coinvariantProjection R H A) := by
  intro
  rw [coinvariantProjection_def, coinvariantProjection_def, coinvariantQuotientMap_def]
  apply isPullback_SpecMap_of_isPushout
  refine (CommRingCat.isPushout_tensorProduct B B' A).of_iso
    (coinvariantsEquiv h.algebraMap_mem_coinvariants
      h.bijective_galoisMap.injective).toRingEquiv.toCommRingCatIso
    (coinvariantsBaseChangeEquiv (h := h) B').toRingEquiv.toCommRingCatIso
    (Iso.refl _) (Iso.refl _) (by
      ext b
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        RingEquiv.toCommRingCatIso_hom, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
        AlgHom.toRingHom_eq_coe, Hom.coinvariantsMap_apply, baseChangeIncludeRightHom_apply,
        coe_coinvariantsEquiv_apply, coe_coinvariantsBaseChangeEquiv_apply]
      rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_one_eq_one_tmul])
    (by ext b; simp) (by ext b'; simp) (by ext a; rfl)

/-- Cofork in `Scheme.{u}` for the base-changed projection `Spec (B' ⊗[B] A) ⟶ Spec B'`. -/
noncomputable def hopfGaloisBaseChangeCofork :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    Cofork (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (Spec.map (CommRingCat.ofHom (coactAlgHom R H (B' ⊗[B] A)).toRingHom)) :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  Cofork.ofπ (Spec.map (CommRingCat.ofHom (algebraMap B' (B' ⊗[B] A))))
    (isPullback_SpecMap_of_bijective_galoisMap
      (algebraMap_mem_coinvariants_baseChange h.algebraMap_mem_coinvariants)
      (galoisMap_baseChange_bijective B'
        h.algebraMap_mem_coinvariants h.bijective_galoisMap)).w

/-- Universal base-change persistence of the categorical coequalizer in `Scheme.{u}`. -/
noncomputable def isColimitHopfGaloisBaseChangeCofork :
    IsColimit (hopfGaloisBaseChangeCofork (h := h) B') :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  have _ := IsHopfGaloisOver.baseChange (h := h) B'
  isColimitHopfGaloisCofork R H B' (B' ⊗[B] A)

end HopfGaloisBaseChange
end SemiringBaseChange

section FppfBaseChange
variable {R : Type*} {H B A : Type u} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing B] [Algebra R B] [CommRing A] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
  [TauCeti.ComoduleAlgebra R H A] [h : PaperLib.ComoduleAlgebra.IsHopfGaloisOver R H B A]
  (B' : Type u) [CommRing B'] [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']

/-- Cofork in `fppf` sheaves for `Spec (B' ⊗[B] A) ⟶ Spec B'`. -/
noncomputable def fppfYonedaBaseChangeCofork :
    let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
    Cofork (Scheme.fppfTopology.yoneda.map
        (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)))
      (Scheme.fppfTopology.yoneda.map
        (Spec.map (CommRingCat.ofHom (coactAlgHom R H (B' ⊗[B] A)).toRingHom))) :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  Cofork.ofπ
    (Scheme.fppfTopology.yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap B' (B' ⊗[B] A)))))
    (by simp only [← Functor.map_comp, (isPullback_SpecMap_of_bijective_galoisMap
      (algebraMap_mem_coinvariants_baseChange h.algebraMap_mem_coinvariants)
      (galoisMap_baseChange_bijective B'
        h.algebraMap_mem_coinvariants h.bijective_galoisMap)).w])

/-- Universal base-change persistence of the `fppf` quotient sheaf coequalizer (`B'` arbitrary). -/
noncomputable def isColimitFppfYonedaBaseChangeCofork [Algebra.FinitePresentation R H] :
    IsColimit (fppfYonedaBaseChangeCofork (h := h) B') :=
  let _ := TauCeti.ComoduleAlgebra.baseChange B' h.algebraMap_mem_coinvariants
  have hbc := IsHopfGaloisOver.baseChange (h := h) B'
  isColimitFppfYonedaCofork hbc.algebraMap_mem_coinvariants hbc.bijective_galoisMap

end FppfBaseChange
end UniversalBaseChange

/-! ### 4. Concrete `[Nontrivial]` diagonalizable `μ₂` torsor and parity witnesses -/

section Witnesses

private theorem nontrivial_spec_of_ringHom {A K : Type*} [CommRing A] [CommRing K] [IsDomain K]
    (f g : A →+* K) {x : A} (hf : f x = 0) (hg : g x ≠ 0) : Nontrivial (Spec (.of A)) := by
  refine ⟨PrimeSpectrum.comap f ⊥, PrimeSpectrum.comap g ⊥, fun h ↦ hg ?_⟩
  have hx : x ∈ (PrimeSpectrum.comap f ⊥).asIdeal := by change f x ∈ (⊥ : Ideal K); simp [hf]
  rw [h] at hx; simpa using hx

/-- Faithful flatness of `MonoidAlgebra R G` over `R` via retraction by `Bialgebra.counitAlgHom`. -/
theorem faithfullyFlat_monoidAlgebra (R G : Type*) [CommRing R] [CommGroup G] :
    Module.FaithfullyFlat R (MonoidAlgebra R G) := by
  refine Module.FaithfullyFlat.of_comap_surjective fun p ↦
    ⟨PrimeSpectrum.comap (Bialgebra.counitAlgHom R (MonoidAlgebra R G)).toRingHom p, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  have hcomp : (Bialgebra.counitAlgHom R (MonoidAlgebra R G)).toRingHom.comp
      (algebraMap R (MonoidAlgebra R G)) = RingHom.id R := by
    ext r; exact (Bialgebra.counitAlgHom R (MonoidAlgebra R G)).commutes r
  rw [hcomp, PrimeSpectrum.comap_id]

/-- Every finite commutative group algebra `MonoidAlgebra R G` is finitely presented over `R`. -/
theorem finitePresentation_monoidAlgebra (R G : Type*) [CommRing R] [CommGroup G] [Finite G] :
    Algebra.FinitePresentation R (MonoidAlgebra R G) :=
  (Module.FinitePresentation.iff_finitePresentation_of_finite R (MonoidAlgebra R G)).mp
    (Module.finitePresentation_of_projective R (MonoidAlgebra R G))

/-- Regular `MonoidAlgebra R G` Hopf–Galois witness over `R`. -/
theorem isHopfGaloisOver_monoidAlgebra_self (R G : Type*) [CommRing R] [CommGroup G] :
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver R (MonoidAlgebra R G) R (MonoidAlgebra R G) where
  faithfullyFlat := faithfullyFlat_monoidAlgebra R G
  algebraMap_mem_coinvariants r :=
    (coinvariants R (MonoidAlgebra R G) (MonoidAlgebra R G)).algebraMap_mem r
  bijective_galoisMap := galoisMap_self_bijective

/-! #### (a) Infinitesimal non-étale `μ₂` Hopf–Galois quotients in characteristic two -/

/-- Infinitesimal `μ₂` Hopf–Galois witness over `ZMod 2`. -/
scoped instance isHopfGaloisOver_mu2_zmod2 :
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver (ZMod 2)
      (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
      (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) :=
  isHopfGaloisOver_monoidAlgebra_self (ZMod 2) (Multiplicative (ZMod 2))

/-- `MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))` is a nontrivial ring. -/
theorem nontrivial_mu2_zmod2 :
    Nontrivial (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) := inferInstance

/-- Over `ZMod 2`, the `μ₂` torsor projection is finite, flat, surjective, and locally f.p. -/
theorem isFinite_specMap_mu2_zmod2 :
    let q := Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))))
    IsFinite q ∧ Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q := by
  let H₂ := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
  have _ := finitePresentation_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
  exact ⟨IsHopfGaloisOver.isFinite_specMap (R := ZMod 2) (H := H₂),
    IsHopfGaloisOver.flat_specMap (R := ZMod 2) (H := H₂),
    IsHopfGaloisOver.surjective_specMap (R := ZMod 2) (H := H₂),
    IsHopfGaloisOver.locallyOfFinitePresentation_specMap (R := ZMod 2) (H := H₂)⟩

/-- Over `ZMod 2`, the `μ₂` torsor projection is a categorical coequalizer in `Scheme`. -/
noncomputable def isColimitHopfGaloisCoforkMu2ZMod2 :
    let H₂ := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
    IsColimit (Cofork.ofπ (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) H₂)))
      (isPullback_SpecMap_of_bijective_galoisMap
        isHopfGaloisOver_mu2_zmod2.algebraMap_mem_coinvariants
        isHopfGaloisOver_mu2_zmod2.bijective_galoisMap).w :
      Cofork
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          H₂ →+* H₂ ⊗[ZMod 2] H₂)))
        (Spec.map (CommRingCat.ofHom (coactAlgHom (ZMod 2) H₂ H₂).toRingHom))) :=
  isColimitHopfGaloisCofork (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
    (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))

/-- Over `ZMod 2`, the `μ₂` torsor projection is an `fppf` quotient sheaf coequalizer. -/
noncomputable def isColimitFppfYonedaCoforkMu2ZMod2 :
    let H₂ := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
    IsColimit (Cofork.ofπ
      (Scheme.fppfTopology.yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) H₂))))
      (by simp only [← Functor.map_comp, (isPullback_SpecMap_of_bijective_galoisMap
        isHopfGaloisOver_mu2_zmod2.algebraMap_mem_coinvariants
        isHopfGaloisOver_mu2_zmod2.bijective_galoisMap).w]) :
      Cofork
        (Scheme.fppfTopology.yoneda.map (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : H₂ →+* H₂ ⊗[ZMod 2] H₂))))
        (Scheme.fppfTopology.yoneda.map
          (Spec.map (CommRingCat.ofHom (coactAlgHom (ZMod 2) H₂ H₂).toRingHom)))) :=
  have _ := finitePresentation_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
  isColimitFppfYonedaCofork isHopfGaloisOver_mu2_zmod2.algebraMap_mem_coinvariants
    isHopfGaloisOver_mu2_zmod2.bijective_galoisMap

/-- Over `ZMod 2`, the `μ₂` Hopf–Galois torsor projection is **not** étale. -/
theorem not_etale_specMap_mu2_zmod2 :
    ¬ Etale (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change ¬ Algebra.Etale (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
  rw [TauCeti.MonoidAlgebra.etale_iff_isUnit_card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, ZMod.natCast_self]
  exact not_isUnit_zero

/-- `Spec (Polynomial (ZMod 2) ⊗[ZMod 2] H₂)` has `[Nontrivial]` underlying topological space. -/
theorem nontrivial_spec_mu2_poly_zmod2 :
    Nontrivial (Spec (.of
      (Polynomial (ZMod 2) ⊗[ZMod 2] MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let εH := Bialgebra.counitAlgHom (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
  let ev0 := Algebra.TensorProduct.lift
    (Polynomial.aeval (R := ZMod 2) (0 : ZMod 2)) εH fun _ _ ↦ Commute.all _ _
  let ev1 := Algebra.TensorProduct.lift
    (Polynomial.aeval (R := ZMod 2) (1 : ZMod 2)) εH fun _ _ ↦ Commute.all _ _
  exact nontrivial_spec_of_ringHom ev0.toRingHom ev1.toRingHom
    (x := Polynomial.X ⊗ₜ[ZMod 2] 1) (by simp [ev0]) (by simp [ev1])

/-- Base-changed `μ₂` Hopf–Galois torsor over `Polynomial (ZMod 2)`. -/
theorem isHopfGaloisOver_mu2_poly_zmod2 :
    let _ := TauCeti.ComoduleAlgebra.baseChange (Polynomial (ZMod 2))
      isHopfGaloisOver_mu2_zmod2.algebraMap_mem_coinvariants
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver (ZMod 2)
      (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
      (Polynomial (ZMod 2))
      (Polynomial (ZMod 2) ⊗[ZMod 2] MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) :=
  IsHopfGaloisOver.baseChange (Polynomial (ZMod 2))

/-- Over `Polynomial (ZMod 2)`, the base-changed `μ₂`-torsor projection is finite, flat,
surjective, and locally of finite presentation. -/
theorem isFinite_specMap_mu2_poly_zmod2 :
    let q' := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod 2))
      (Polynomial (ZMod 2) ⊗[ZMod 2] MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))))
    IsFinite q' ∧ Flat q' ∧ Surjective q' ∧ LocallyOfFinitePresentation q' := by
  let H₂ := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
  let _ := TauCeti.ComoduleAlgebra.baseChange (Polynomial (ZMod 2))
    isHopfGaloisOver_mu2_zmod2.algebraMap_mem_coinvariants
  have _ := isHopfGaloisOver_mu2_poly_zmod2
  have _ := finitePresentation_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
  exact ⟨IsHopfGaloisOver.isFinite_specMap (R := ZMod 2) (H := H₂),
    IsHopfGaloisOver.flat_specMap (R := ZMod 2) (H := H₂),
    IsHopfGaloisOver.surjective_specMap (R := ZMod 2) (H := H₂),
    IsHopfGaloisOver.locallyOfFinitePresentation_specMap (R := ZMod 2) (H := H₂)⟩

/-- Over `Polynomial (ZMod 2)`, the base-changed `μ₂`-torsor projection is a scheme coequalizer. -/
noncomputable def isColimitHopfGaloisCoforkMu2PolyZMod2 :
    IsColimit
      (hopfGaloisBaseChangeCofork (h := isHopfGaloisOver_mu2_zmod2) (Polynomial (ZMod 2))) :=
  isColimitHopfGaloisBaseChangeCofork (h := isHopfGaloisOver_mu2_zmod2) (Polynomial (ZMod 2))

/-- Over `Polynomial (ZMod 2)`, the base-changed `μ₂`-torsor projection is an `fppf` coequalizer. -/
noncomputable def isColimitFppfYonedaCoforkMu2PolyZMod2 :
    IsColimit
      (fppfYonedaBaseChangeCofork (h := isHopfGaloisOver_mu2_zmod2) (Polynomial (ZMod 2))) :=
  have _ := finitePresentation_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
  isColimitFppfYonedaBaseChangeCofork (h := isHopfGaloisOver_mu2_zmod2) (Polynomial (ZMod 2))

/-- The base-changed `μ₂`-torsor projection over `Spec (Polynomial (ZMod 2))` is **not** étale. -/
theorem not_etale_specMap_mu2_poly_zmod2 :
    ¬ Etale (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (ZMod 2))
      (Polynomial (ZMod 2) ⊗[ZMod 2] MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))))) := by
  intro het
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H₂ := MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
    RingHom.etale_algebraMap] at het
  change Algebra.Etale (Polynomial (ZMod 2)) (Polynomial (ZMod 2) ⊗[ZMod 2] H₂) at het
  let ev0 : Polynomial (ZMod 2) →ₐ[ZMod 2] ZMod 2 := Polynomial.aeval (R := ZMod 2) (0 : ZMod 2)
  let _ : Algebra (Polynomial (ZMod 2)) (ZMod 2) := ev0.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod 2) (Polynomial (ZMod 2)) (ZMod 2) :=
    .of_algebraMap_eq fun r ↦ (ev0.commutes r).symm
  have _ : Algebra.Etale (ZMod 2)
      (ZMod 2 ⊗[Polynomial (ZMod 2)] (Polynomial (ZMod 2) ⊗[ZMod 2] H₂)) := inferInstance
  have heq : Algebra.Etale (ZMod 2) H₂ :=
    .of_equiv ((Algebra.TensorProduct.cancelBaseChange (ZMod 2) (Polynomial (ZMod 2))
      (ZMod 2) (ZMod 2) H₂).trans (Algebra.TensorProduct.lid (ZMod 2) H₂))
  have hunit := (TauCeti.MonoidAlgebra.etale_iff_isUnit_card
    (Multiplicative (ZMod 2)) (ZMod 2)).mp heq
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ZMod.natCast_self] at hunit
  exact not_isUnit_zero hunit

/-! #### (b) Étale `μ₂` Hopf–Galois quotient and étale atlas over `ℚ` -/

/-- Over `ℚ`, `Spec (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))` is `[Nontrivial]`. -/
theorem nontrivial_spec_mu2_rat :
    Nontrivial (Spec (.of (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))) := by
  let χℤ : Multiplicative (ZMod 2) →* ℤ :=
    { toFun g := (-1 : ℤ) ^ ZMod.val (Multiplicative.toAdd g)
      map_one' := rfl
      map_mul' a b := by
        fin_cases a <;> fin_cases b <;>
          change (-1 : ℤ) ^ ZMod.val _ = (-1 : ℤ) ^ ZMod.val _ * (-1 : ℤ) ^ ZMod.val _ <;>
          decide }
  let χ : Multiplicative (ZMod 2) →* ℚ := (Int.castRingHom ℚ).toMonoidHom.comp χℤ
  let ε₁ := (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).toRingHom
  let ε₂ := MonoidAlgebra.liftNCRingHom (RingHom.id ℚ) χ fun _ _ ↦ Commute.all _ _
  exact nontrivial_spec_of_ringHom ε₁ ε₂
    (x := 1 - MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) (by simp [ε₁]) (by
      rw [map_sub, map_one, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, one_mul]
      change (1 : ℚ) - ((-1 : ℤ) ^ ZMod.val (1 : ZMod 2) : ℤ) ≠ 0; rw [ZMod.val_one]; norm_num)

/-- Étale `μ₂` Hopf–Galois witness over `ℚ`. -/
scoped instance isHopfGaloisOver_mu2_rat :
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
      ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  isHopfGaloisOver_monoidAlgebra_self ℚ (Multiplicative (ZMod 2))

private theorem algebra_etale_mu2_rat :
    Algebra.Etale ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  apply TauCeti.MonoidAlgebra.etale_of_isUnit_card
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num

/-- Over `ℚ`, the `μ₂` Hopf–Galois torsor projection `Spec Hℚ ⟶ Spec ℚ` is finite. -/
theorem isFinite_specMap_mu2_rat :
    IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))))) :=
  IsHopfGaloisOver.isFinite_specMap (R := ℚ) (H := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))

/-- Over `ℚ`, the `μ₂` Hopf–Galois torsor projection `Spec Hℚ ⟶ Spec ℚ` is étale. -/
theorem etale_specMap_mu2_rat :
    Etale (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))))) := by
  have := algebra_etale_mu2_rat
  exact IsHopfGaloisOver.etale_specMap (R := ℚ) (H := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))

/-- Over `ℚ`, the Yoneda image of the `μ₂` Hopf–Galois torsor projection is an **étale atlas**. -/
theorem etaleAtlas_yoneda_specMap_mu2_rat :
    TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas
      (yoneda.map (Spec.map (CommRingCat.ofHom
        (algebraMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))))) := by
  have := algebra_etale_mu2_rat
  exact IsHopfGaloisOver.etaleAtlas_yoneda_specMap (R := ℚ)
    (H := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))

/-! #### (c) Non-torsor `ℤ/2ℤ` parity coinvariant quotient on `Polynomial ℤ` -/

section ParityWitness
attribute [local instance] zmod2PolyComoduleAlgebra

/-- Under `zmod2PolyComoduleAlgebra`, `coinvariantQuotient ℤ H (Polynomial ℤ)` is `[Nontrivial]`. -/
theorem nontrivial_coinvariantQuotient_zmod2Poly :
    Nontrivial
      (coinvariantQuotient ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ)) := by
  let B := coinvariants ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ)
  let ev0 : B →+* ℤ := (Polynomial.evalRingHom 0).comp (algebraMap B (Polynomial ℤ))
  let ev1 : B →+* ℤ := (Polynomial.evalRingHom 1).comp (algebraMap B (Polynomial ℤ))
  exact nontrivial_spec_of_ringHom ev0 ev1
    (x := ⟨Polynomial.X ^ 2, X_sq_mem_coinvariants_zmod2Poly⟩)
    (by change Polynomial.eval 0 (Polynomial.X ^ 2 : Polynomial ℤ) = 0; simp)
    (by change Polynomial.eval 1 (Polynomial.X ^ 2 : Polynomial ℤ) ≠ 0; simp)

/-- Canonical membership proof that `coinvariants R H A` acts on `A` by coinvariants. -/
theorem algebraMap_coinvariants_mem_hopf_galois (R H A : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]
    (b : coinvariants R H A) : algebraMap (coinvariants R H A) A b ∈ coinvariants R H A := b.2

/-- Negative witness: for the `ℤ/2ℤ` parity coaction on `Polynomial ℤ`, the Galois map over
`B = coinvariants ℤ H (Polynomial ℤ)` is **not** surjective (`1 ⊗ σ` is not in its range). -/
theorem not_surjective_galoisMap_zmod2Poly :
    ¬ Function.Surjective
      (galoisMap (R := ℤ) (H := MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (A := Polynomial ℤ)
        (coinvariants ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ))
        (algebraMap_coinvariants_mem_hopf_galois ℤ
          (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ))) := by
  let Hℤ := MonoidAlgebra ℤ (Multiplicative (ZMod 2))
  let B := coinvariants ℤ Hℤ (Polynomial ℤ)
  intro hsurj
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  obtain ⟨z, hz⟩ := hsurj ((1 : Polynomial ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single σ 1)
  let ev0 : Polynomial ℤ ⊗[ℤ] Hℤ →ₐ[ℤ] Hℤ :=
    Algebra.TensorProduct.lift ((Algebra.ofId ℤ Hℤ).comp (Polynomial.aeval 0))
      (AlgHom.id ℤ Hℤ) fun _ _ ↦ Commute.all _ _
  have hzero : ∀ w : Polynomial ℤ ⊗[B] Polynomial ℤ,
      (ev0 (galoisMap (R := ℤ) (H := Hℤ) (A := Polynomial ℤ) B
        (algebraMap_coinvariants_mem_hopf_galois ℤ Hℤ (Polynomial ℤ)) w)).coeff σ = 0 := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hx, hy,
        add_zero]
    | tmul p q =>
      rw [galoisMap_tmul, map_mul, zmod2Poly_coact_apply]
      have hcomp : ev0.comp (Polynomial.aeval
          ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single σ (1 : ℤ))) =
          (Algebra.ofId ℤ Hℤ).comp (Polynomial.aeval 0) := by ext; simp [ev0]
      have hq : ev0 ((Polynomial.aeval
          ((Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single σ (1 : ℤ))) q) =
          algebraMap ℤ Hℤ (Polynomial.eval 0 q) := by simpa using DFunLike.congr_fun hcomp q
      have hp : ev0 (p ⊗ₜ[ℤ] (1 : Hℤ)) = algebraMap ℤ Hℤ (Polynomial.eval 0 p) := by simp [ev0]
      rw [hq, hp, ← map_mul, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
        MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (by decide : σ ≠ 1)]
  have h1 := congrArg (fun u ↦ (ev0 u).coeff σ) hz
  have hrhs : (ev0 ((1 : Polynomial ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single σ 1)).coeff σ = 1 := by simp [ev0]
  rw [hzero z, hrhs] at h1
  exact zero_ne_one h1

/-- Consequently, `Polynomial ℤ` with the `ℤ/2ℤ` parity coaction is **not** Hopf–Galois over its
coinvariant subalgebra `coinvariants ℤ H (Polynomial ℤ)`. -/
theorem not_isHopfGaloisOver_zmod2Poly :
    ¬ PaperLib.ComoduleAlgebra.IsHopfGaloisOver ℤ
      (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
      (coinvariants ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) (Polynomial ℤ))
      (Polynomial ℤ) :=
  fun hgal ↦ not_surjective_galoisMap_zmod2Poly hgal.bijective_galoisMap.surjective

end ParityWitness
end Witnesses
end PaperLib.ComoduleAlgebra
