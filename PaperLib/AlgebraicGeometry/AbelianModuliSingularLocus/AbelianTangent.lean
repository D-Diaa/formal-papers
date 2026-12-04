module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

/-!
# Functorial Differential and Endomorphism Representation on Abelian Varieties

For abelian varieties over an arbitrary field `K`, this module constructs the `K`-linear cotangent
differential `cotangentMap` and dual `K`-linear tangent differential `tangentMap` at the identity
point, proves functoriality, vanishing on the zero homomorphism, and the binary product tangent
space decomposition, establishes additivity with respect to the pointwise group law on
homomorphisms, and packages the resulting endomorphism ring homomorphism
`End A →+* Module.End K A.TangentSpace` and automorphism representation
`Representation K (Aut A) A.TangentSpace`.

We deduce that the multiplication-by-`n` endomorphism `mulBy A n` acts on `A.TangentSpace` by scalar
multiplication by `(n : K)`, that the central inversion automorphism `negOneAut A` acts by `-id` on
`A.TangentSpace` and therefore lies in the kernel of the degree-two symmetric-power representation,
and that in characteristic different from `2` central inversion is nontrivial whenever
`1 ≤ Module.finrank K A.TangentSpace` (in particular on the abelian variety of any elliptic
Weierstrass curve over `K`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.zeroSection_comp_toSchemeHom` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toSchemeHom_zeroPoint`: homomorphisms of abelian
  varieties preserve the zero section and identity point.
* `TauCeti.AlgebraicGeometry.AbelianVariety.cotangentMap` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.tangentMap`: the `K`-linear cotangent and tangent
  differentials at the identity point.
* `TauCeti.AlgebraicGeometry.AbelianVariety.prod.inl`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.prod.inr`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_prod`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.prodTangentLinearEquiv`: factor inclusions, product
  tangent-space dimension, and the canonical `K`-linear isomorphism
  `(prod A B).TangentSpace ≃ₗ[K] A.TangentSpace × B.TangentSpace`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mulHom`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.tangentMap_mulHom`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.tangentMap_mul`: the group multiplication homomorphism
  and additivity of `tangentMap` on `A ⟶ B`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.End.tangentRingHom`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.tangentMap_mulBy`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.tangentMap_mulBy_neg_one`: the unital ring homomorphism
  `End A →+* Module.End K A.TangentSpace` and action of `[n]`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.autTangentRepresentation`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut_mem_ker_symmetricAlgebraHomogeneous_two`:
  the automorphism representation on `A.TangentSpace` and central inversion in the kernel of the
  degree-two symmetric power.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_neg_one_ne_id`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut_ne_one`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_toAbelianVariety`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.negOneAut_toAbelianVariety_ne_one`: nontriviality of
  central inversion in positive dimension away from characteristic `2`, instantiated on elliptic
  curves.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Identity preservation and cotangent/tangent differentials -/

section Differential

variable {A B C : AbelianVariety K}

/-- A homomorphism of abelian varieties preserves the zero section on underlying schemes. -/
@[reassoc]
theorem Hom.zeroSection_comp_toSchemeHom (f : A ⟶ B) :
    A.zeroSection ≫ Hom.toSchemeHom f = B.zeroSection :=
  congrArg Over.Hom.left (Hom.one_hom f)

/-- The underlying scheme morphism of a homomorphism of abelian varieties sends the identity point
of the source to the identity point of the target. -/
@[simp]
theorem Hom.toSchemeHom_zeroPoint (f : A ⟶ B) :
    Hom.toSchemeHom f A.zeroPoint = B.zeroPoint := by
  rw [zeroPoint_def, zeroPoint_def]
  exact congrArg (fun s : Spec (.of K) ⟶ B.toScheme ↦ s (IsLocalRing.closedPoint K))
    (Hom.zeroSection_comp_toSchemeHom f)

private lemma descResidueField_eq_rec_residue {X : Scheme.{u}} {s : Spec (.of K) ⟶ X}
    (x : X) (hx : x = s (IsLocalRing.closedPoint K)) (r : X.presheaf.stalk x) :
    X.descResidueField (Scheme.stalkClosedPointTo s) (hx ▸ IsLocalRing.residue _ r) =
      Scheme.stalkClosedPointTo s ((X.presheaf.stalkCongr (.of_eq hx)).hom r) := by
  subst hx
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    CategoryTheory.id_apply]
  exact ConcreteCategory.congr_hom
    (X.residue_descResidueField (Scheme.stalkClosedPointTo s)) r

private lemma zeroResidueFieldRingEquiv_residue (A : AbelianVariety K)
    (r : A.toScheme.presheaf.stalk A.zeroPoint) :
    A.zeroResidueFieldRingEquiv (IsLocalRing.residue _ r) =
      Scheme.stalkClosedPointTo A.zeroSection
        ((A.toScheme.presheaf.stalkCongr (.of_eq A.zeroPoint_def)).hom r) := by
  rw [zeroResidueFieldRingEquiv_apply,
    descResidueField_eq_rec_residue A.zeroPoint A.zeroPoint_def r]

private lemma descResidueField_zeroSection_algebraMap (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (s : Spec (.of K) ⟶ X) (hs : s ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) (k : K) :
    X.descResidueField (Scheme.stalkClosedPointTo s)
        (algebraMap K (X.residueField (s (IsLocalRing.closedPoint K))) k) = k := by
  have hspec :
      Spec.map (CommRingCat.ofHom
          (algebraMap K (X.residueField (s (IsLocalRing.closedPoint K)))) ≫
        X.descResidueField (Scheme.stalkClosedPointTo s)) =
      Spec.map (𝟙 (CommRingCat.of K)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over,
      reassoc_of% (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X s),
      hs, Spec.map_id]
  exact congr($(Spec.map_injective hspec) k)

private lemma residue_algebraMap_stalk_zeroPoint (A : AbelianVariety K) (k : K) :
    IsLocalRing.residue _ (algebraMap K (A.toScheme.presheaf.stalk A.zeroPoint) k) =
      A.zeroResidueFieldRingEquiv.symm k := by
  apply A.zeroResidueFieldRingEquiv.injective
  rw [RingEquiv.apply_symm_apply, zeroResidueFieldRingEquiv_apply]
  have key : ∀ (x : A.toScheme) (hx : x = A.zeroSection (IsLocalRing.closedPoint K)),
      A.toScheme.descResidueField (Scheme.stalkClosedPointTo A.zeroSection)
        (hx ▸ IsLocalRing.residue _ (algebraMap K (A.toScheme.presheaf.stalk x) k)) = k := by
    rintro _ rfl
    exact descResidueField_zeroSection_algebraMap A.toScheme A.zeroSection
      A.zeroSection_comp_toOver_hom k
  exact key A.zeroPoint A.zeroPoint_def

/-- Ground-field scalar multiplication on the Zariski cotangent space at the identity agrees with
the residue-field action transported along `zeroResidueFieldRingEquiv.symm`. -/
theorem zariskiCotangentSpace_smul_eq (A : AbelianVariety K) (k : K)
    (ω : ZariskiCotangentSpace A.toScheme A.zeroPoint) :
    k • ω = A.zeroResidueFieldRingEquiv.symm k • ω := by
  rw [← residue_algebraMap_stalk_zeroPoint, ← IsLocalRing.ResidueField.algebraMap_eq,
    IsScalarTower.algebraMap_smul,
    IsScalarTower.algebraMap_smul (↑(A.toScheme.presheaf.stalk A.zeroPoint)) k ω]

/-- The local homomorphism of stalks `𝒪_{B, 0} ⟶ 𝒪_{A, 0}` at the identity points induced by a
homomorphism `f : A ⟶ B` of abelian varieties. -/
def zeroStalkCommHom (f : A ⟶ B) :
    B.toScheme.presheaf.stalk B.zeroPoint ⟶ A.toScheme.presheaf.stalk A.zeroPoint :=
  (B.toScheme.presheaf.stalkCongr (.of_eq (Hom.toSchemeHom_zeroPoint f).symm)).hom ≫
    (Hom.toSchemeHom f).stalkMap A.zeroPoint

/-- Unfolded formula for `zeroStalkCommHom` via `stalkCongr` and `stalkMap`. -/
theorem zeroStalkCommHom_def (f : A ⟶ B) :
    zeroStalkCommHom f =
      (B.toScheme.presheaf.stalkCongr (.of_eq (Hom.toSchemeHom_zeroPoint f).symm)).hom ≫
        (Hom.toSchemeHom f).stalkMap A.zeroPoint := by
  rfl

/-- The identity-point stalk homomorphism `zeroStalkCommHom f` is a local ring homomorphism. -/
instance isLocalHom_zeroStalkCommHom (f : A ⟶ B) :
    IsLocalHom (zeroStalkCommHom f).hom := by
  have hIso : IsLocalHom
      ((B.toScheme.presheaf.stalkCongr (.of_eq (Hom.toSchemeHom_zeroPoint f).symm)).hom).hom :=
    IsLocalHom.of_surjective _
      (B.toScheme.presheaf.stalkCongr
        (.of_eq (Hom.toSchemeHom_zeroPoint f).symm)).commRingCatIsoToRingEquiv.surjective
  exact RingHom.isLocalHom_comp ((Hom.toSchemeHom f).stalkMap A.zeroPoint).hom _

private lemma stalkCongr_stalkMap_stalkClosedPointTo {X Y : Scheme.{u}}
    {sX : Spec (.of K) ⟶ X} {sY : Spec (.of K) ⟶ Y} {f : X ⟶ Y}
    (hf : sX ≫ f = sY) (x : X) (y : Y)
    (hx : x = sX (IsLocalRing.closedPoint K))
    (hy : y = sY (IsLocalRing.closedPoint K)) (hxy : f x = y) :
    ((Y.presheaf.stalkCongr (.of_eq hxy.symm)).hom ≫ f.stalkMap x) ≫
        (X.presheaf.stalkCongr (.of_eq hx)).hom ≫ Scheme.stalkClosedPointTo sX =
      (Y.presheaf.stalkCongr (.of_eq hy)).hom ≫ Scheme.stalkClosedPointTo sY := by
  subst hf hx hy
  let pt := IsLocalRing.closedPoint K
  have hu : ((Y.presheaf.stalkCongr (.of_eq hxy.symm)).hom :
      Y.presheaf.stalk (f (sX pt)) ⟶ Y.presheaf.stalk (f (sX pt))) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl Y.presheaf (f (sX pt))
  have hv : ((X.presheaf.stalkCongr (.of_eq rfl)).hom :
      X.presheaf.stalk (sX pt) ⟶ X.presheaf.stalk (sX pt)) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl X.presheaf (sX pt)
  have hw : ((Y.presheaf.stalkCongr (.of_eq rfl)).hom :
      Y.presheaf.stalk ((sX ≫ f) pt) ⟶ Y.presheaf.stalk ((sX ≫ f) pt)) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl Y.presheaf ((sX ≫ f) pt)
  exact (congrArg₂ CategoryStruct.comp
      (congrArg (· ≫ f.stalkMap (sX pt)) hu)
      (congrArg (· ≫ Scheme.stalkClosedPointTo sX) hv)).trans
    ((congrArg₂ CategoryStruct.comp (Category.id_comp _) (Category.id_comp _)).trans
      ((Scheme.stalkClosedPointTo_comp sX f).symm.trans
        ((Category.id_comp _).symm.trans
          (congrArg (· ≫ Scheme.stalkClosedPointTo (sX ≫ f)) hw.symm))))

private lemma zeroStalkCommHom_stalkClosedPointTo (f : A ⟶ B) :
    zeroStalkCommHom f ≫
        (A.toScheme.presheaf.stalkCongr (.of_eq A.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo A.zeroSection =
      (B.toScheme.presheaf.stalkCongr (.of_eq B.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo B.zeroSection :=
  stalkCongr_stalkMap_stalkClosedPointTo (Hom.zeroSection_comp_toSchemeHom f)
    A.zeroPoint B.zeroPoint A.zeroPoint_def B.zeroPoint_def (Hom.toSchemeHom_zeroPoint f)

/-- The residue-field map of `zeroStalkCommHom f` intertwines the canonical ground-field
identifications at `0_B` and `0_A`. -/
theorem map_zeroStalkCommHom_symm (f : A ⟶ B) (k : K) :
    IsLocalRing.ResidueField.map (zeroStalkCommHom f).hom
        (B.zeroResidueFieldRingEquiv.symm k) =
      A.zeroResidueFieldRingEquiv.symm k := by
  apply A.zeroResidueFieldRingEquiv.injective
  rw [RingEquiv.apply_symm_apply]
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (B.zeroResidueFieldRingEquiv.symm k)
  rw [← hr, IsLocalRing.ResidueField.map_residue, zeroResidueFieldRingEquiv_residue]
  have hcomm := ConcreteCategory.congr_hom (zeroStalkCommHom_stalkClosedPointTo f) r
  have hrB : B.zeroResidueFieldRingEquiv (IsLocalRing.residue _ r) = k := by
    rw [hr, RingEquiv.apply_symm_apply]
  rw [zeroResidueFieldRingEquiv_residue] at hrB
  simpa only [ConcreteCategory.comp_apply] using hcomm.trans hrB

private def cotangentPreMap (f : A ⟶ B) :
    IsLocalRing.maximalIdeal (B.toScheme.presheaf.stalk B.zeroPoint) →ₗ[ℤ]
      ZariskiCotangentSpace A.toScheme A.zeroPoint where
  toFun m := (IsLocalRing.maximalIdeal (A.toScheme.presheaf.stalk A.zeroPoint)).toCotangent
    ⟨(zeroStalkCommHom f).hom m.1, map_nonunit (zeroStalkCommHom f).hom m.1 m.2⟩
  map_add' m₁ m₂ := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add (zeroStalkCommHom f).hom m₁.1 m₂.1))
  map_smul' n m := by
    simp only [RingHom.id_apply, ← map_zsmul]
    exact congrArg _ (Subtype.ext (map_zsmul (zeroStalkCommHom f).hom n m.1))

private lemma cotangentPreMap_mul (f : A ⟶ B)
    (x y : IsLocalRing.maximalIdeal (B.toScheme.presheaf.stalk B.zeroPoint)) :
    cotangentPreMap f (x * y) = 0 := by
  rw [cotangentPreMap, LinearMap.coe_mk, AddHom.coe_mk, Ideal.toCotangent_eq_zero, pow_two]
  change (zeroStalkCommHom f).hom (x.1 * y.1) ∈ _
  rw [map_mul]
  exact Ideal.mul_mem_mul (map_nonunit (zeroStalkCommHom f).hom x.1 x.2)
    (map_nonunit (zeroStalkCommHom f).hom y.1 y.2)

/-- The `K`-linear cotangent differential at the identity point induced by a homomorphism of abelian
varieties `f : A ⟶ B`. -/
def cotangentMap (f : A ⟶ B) :
    ZariskiCotangentSpace B.toScheme B.zeroPoint →ₗ[K]
      ZariskiCotangentSpace A.toScheme A.zeroPoint where
  toFun := Ideal.Cotangent.lift (cotangentPreMap f) (cotangentPreMap_mul f)
  map_add' := map_add _
  map_smul' k ω := by
    obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ ω
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (B.zeroResidueFieldRingEquiv.symm k)
    rw [RingHom.id_apply, zariskiCotangentSpace_smul_eq, ← hr,
      ← IsLocalRing.ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul,
      ← map_smul, Ideal.Cotangent.lift_toCotangent, Ideal.Cotangent.lift_toCotangent]
    have hsmul :
        cotangentPreMap f (r • m) =
          IsLocalRing.residue _ ((zeroStalkCommHom f).hom r) • cotangentPreMap f m := by
      rw [← IsLocalRing.ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul]
      dsimp only [cotangentPreMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← map_smul]
      exact congrArg _ (Subtype.ext (map_mul (zeroStalkCommHom f).hom r m.1))
    rw [hsmul, ← IsLocalRing.ResidueField.map_residue, hr, map_zeroStalkCommHom_symm,
      ← zariskiCotangentSpace_smul_eq]

/-- Evaluating `cotangentMap f` on the cotangent class of an element `m` in the maximal ideal at
the identity of `B` returns the cotangent class of `(zeroStalkCommHom f).hom m` at the identity of
`A`. -/
@[simp]
theorem cotangentMap_toCotangent (f : A ⟶ B)
    (m : IsLocalRing.maximalIdeal (B.toScheme.presheaf.stalk B.zeroPoint)) :
    cotangentMap f ((IsLocalRing.maximalIdeal _).toCotangent m) =
      (IsLocalRing.maximalIdeal (A.toScheme.presheaf.stalk A.zeroPoint)).toCotangent
        ⟨(zeroStalkCommHom f).hom m.1, map_nonunit (zeroStalkCommHom f).hom m.1 m.2⟩ := by
  rfl

private lemma stalkCongr_stalkMap_eq_id {X : Scheme.{u}} {g : X ⟶ X} (hg : g = 𝟙 X)
    (x : X) (hx : x = g x) :
    (X.presheaf.stalkCongr (.of_eq hx)).hom ≫ g.stalkMap x = 𝟙 (X.presheaf.stalk x) := by
  subst hg
  have hu : ((X.presheaf.stalkCongr (.of_eq hx)).hom :
      X.presheaf.stalk x ⟶ X.presheaf.stalk x) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl X.presheaf x
  have hv : ((𝟙 X : X ⟶ X).stalkMap x :
      X.presheaf.stalk x ⟶ X.presheaf.stalk x) = 𝟙 _ :=
    Scheme.Hom.stalkMap_id X x
  exact (congrArg₂ CategoryStruct.comp hu hv).trans (Category.id_comp _)

/-- The cotangent differential of the identity homomorphism is the identity map. -/
@[simp]
theorem cotangentMap_id (A : AbelianVariety K) :
    cotangentMap (𝟙 A) = LinearMap.id := by
  ext ω
  obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ ω
  have hid : zeroStalkCommHom (𝟙 A) = 𝟙 (A.toScheme.presheaf.stalk A.zeroPoint) :=
    stalkCongr_stalkMap_eq_id (Hom.toSchemeHom_id A) A.zeroPoint
      (Hom.toSchemeHom_zeroPoint (𝟙 A)).symm
  simp [cotangentMap_toCotangent, hid]

private lemma stalkCongr_stalkMap_comp_eq {X Y Z : Scheme.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg : fg = f ≫ g)
    (x : X) (y : Y) (z : Z) (hy : f x = y) (hz : g y = z) (hxz : fg x = z) :
    (Z.presheaf.stalkCongr (.of_eq hxz.symm)).hom ≫ fg.stalkMap x =
      ((Z.presheaf.stalkCongr (.of_eq hz.symm)).hom ≫ g.stalkMap y) ≫
        ((Y.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ f.stalkMap x) := by
  subst hfg hy hz
  have hu : ((Z.presheaf.stalkCongr (.of_eq hxz.symm)).hom :
      Z.presheaf.stalk (g (f x)) ⟶ Z.presheaf.stalk (g (f x))) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl Z.presheaf (g (f x))
  have hv : ((Z.presheaf.stalkCongr (.of_eq rfl)).hom :
      Z.presheaf.stalk (g (f x)) ⟶ Z.presheaf.stalk (g (f x))) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl Z.presheaf (g (f x))
  have hw : ((Y.presheaf.stalkCongr (.of_eq rfl)).hom :
      Y.presheaf.stalk (f x) ⟶ Y.presheaf.stalk (f x)) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl Y.presheaf (f x)
  have hcomp : ((f ≫ g).stalkMap x :
      Z.presheaf.stalk (g (f x)) ⟶ X.presheaf.stalk x) =
      g.stalkMap (f x) ≫ f.stalkMap x :=
    Scheme.Hom.stalkMap_comp f g x
  calc
    (Z.presheaf.stalkCongr (.of_eq hxz.symm)).hom ≫ (f ≫ g).stalkMap x
      = 𝟙 _ ≫ (g.stalkMap (f x) ≫ f.stalkMap x) :=
        congrArg₂ CategoryStruct.comp hu hcomp
    _ = g.stalkMap (f x) ≫ f.stalkMap x := Category.id_comp _
    _ = (𝟙 _ ≫ g.stalkMap (f x)) ≫ 𝟙 _ ≫ f.stalkMap x := by
        rw [Category.id_comp, Category.id_comp]
    _ = ((Z.presheaf.stalkCongr (.of_eq rfl)).hom ≫ g.stalkMap (f x)) ≫
          ((Y.presheaf.stalkCongr (.of_eq rfl)).hom ≫ f.stalkMap x) :=
        congrArg₂ CategoryStruct.comp
          (congrArg (· ≫ g.stalkMap (f x)) hv.symm)
          (congrArg (· ≫ f.stalkMap x) hw.symm)

/-- The cotangent differential is contravariantly functorial under composition of homomorphisms. -/
@[simp]
theorem cotangentMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    cotangentMap (f ≫ g) = (cotangentMap f).comp (cotangentMap g) := by
  ext ω
  obtain ⟨m, rfl⟩ := Ideal.toCotangent_surjective _ ω
  have hcomp : zeroStalkCommHom (f ≫ g) = zeroStalkCommHom g ≫ zeroStalkCommHom f :=
    stalkCongr_stalkMap_comp_eq (Hom.toSchemeHom_comp f g) A.zeroPoint B.zeroPoint C.zeroPoint
      (Hom.toSchemeHom_zeroPoint f) (Hom.toSchemeHom_zeroPoint g)
      (Hom.toSchemeHom_zeroPoint (f ≫ g))
  simp [cotangentMap_toCotangent, hcomp]

/-- The cotangent differential of the constant zero homomorphism vanishes. -/
@[simp]
theorem cotangentMap_one (A B : AbelianVariety K) :
    cotangentMap (1 : A ⟶ B) = 0 := by
  rw [← toTrivial_comp_fromTrivial A B, cotangentMap_comp]
  have hdim : Module.finrank K (trivial K).TangentSpace = 0 := by
    have h : (Module.finrank K (trivial K).TangentSpace : WithBot ℕ∞) = (0 : WithBot ℕ∞) := by
      rw [finrank_tangentSpace_eq_dim, dim_trivial]
    exact_mod_cast h
  have hcot : Module.finrank
      (IsLocalRing.ResidueField ((trivial K).toScheme.presheaf.stalk (trivial K).zeroPoint))
      (ZariskiCotangentSpace (trivial K).toScheme (trivial K).zeroPoint) = 0 := by
    rwa [← finrank_tangentSpace_eq_finrank_cotangentSpace]
  have : Subsingleton (ZariskiCotangentSpace (trivial K).toScheme (trivial K).zeroPoint) :=
    Module.finrank_zero_iff.mp hcot
  ext ω
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    Subsingleton.elim (cotangentMap (fromTrivial B) ω) 0, map_zero]

/-- Two tangent vectors at the identity of an abelian variety are equal if their `K`-valued
pairings with every Zariski cotangent vector agree. -/
theorem tangentSpace_ext {v₁ v₂ : A.TangentSpace}
    (h : ∀ ω, A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v₁ ω) =
      A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v₂ ω)) :
    v₁ = v₂ := by
  apply A.tangentSpaceLinearEquiv.injective
  ext ω
  exact A.zeroResidueFieldRingEquiv.injective (by simpa only [tangentSpaceEval_apply] using h ω)

private lemma tangentMap_smul_aux (f : A ⟶ B) (v : A.TangentSpace)
    (c : IsLocalRing.ResidueField (B.toScheme.presheaf.stalk B.zeroPoint))
    (ω : ZariskiCotangentSpace B.toScheme B.zeroPoint) :
    B.zeroResidueFieldRingEquiv.symm
        (A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v (cotangentMap f (c • ω)))) =
      c • B.zeroResidueFieldRingEquiv.symm
        (A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v (cotangentMap f ω))) := by
  have hc : c • ω = B.zeroResidueFieldRingEquiv c • ω := by
    rw [zariskiCotangentSpace_smul_eq, RingEquiv.symm_apply_apply]
  rw [hc, map_smul, zariskiCotangentSpace_smul_eq, tangentSpaceEval_apply,
    map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, map_mul,
    RingEquiv.symm_apply_apply, ← smul_eq_mul, ← tangentSpaceEval_apply]

/-- The `K`-linear tangent differential `T₀A →ₗ[K] T₀B` at the identity point induced by a
homomorphism of abelian varieties `f : A ⟶ B`, dual to `cotangentMap f`. -/
def tangentMap (f : A ⟶ B) : A.TangentSpace →ₗ[K] B.TangentSpace where
  toFun v := B.tangentSpaceLinearEquiv.symm
    { toFun := fun ω ↦ B.zeroResidueFieldRingEquiv.symm
        (A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v (cotangentMap f ω)))
      map_add' := fun ω₁ ω₂ ↦ by simp only [map_add, tangentSpaceEval_apply]
      map_smul' := fun c ω ↦ by
        rw [RingHom.id_apply]
        exact tangentMap_smul_aux f v c ω }
  map_add' v₁ v₂ := by
    apply B.tangentSpaceLinearEquiv.injective
    ext ω
    simp only [map_add, LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, tangentSpaceEval_apply]
  map_smul' k v := by
    apply B.tangentSpaceLinearEquiv.injective
    ext ω
    simp only [RingHom.id_apply, tangentSpace_smul_def, map_smul, LinearEquiv.apply_symm_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, map_mul,
      RingEquiv.apply_symm_apply, tangentSpaceEval_apply]

/-- Explicit characterization of `tangentMap` via `tangentSpaceLinearEquiv` and `cotangentMap`. -/
theorem tangentMap_def (f : A ⟶ B) (v : A.TangentSpace)
    (ω : ZariskiCotangentSpace B.toScheme B.zeroPoint) :
    B.tangentSpaceEval (tangentMap f v) ω =
      B.zeroResidueFieldRingEquiv.symm
        (A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v (cotangentMap f ω))) := by
  simp only [tangentMap, LinearMap.coe_mk, AddHom.coe_mk, tangentSpaceEval_apply,
    LinearEquiv.apply_symm_apply]

/-- Applying the underlying Zariski tangent functional of `tangentMap f v` to `ω` evaluates `v` on
`cotangentMap f ω` and transports between residue fields through `K`. -/
@[simp]
theorem tangentSpaceLinearEquiv_tangentMap_apply (f : A ⟶ B)
    (v : A.TangentSpace) (ω : ZariskiCotangentSpace B.toScheme B.zeroPoint) :
    B.tangentSpaceLinearEquiv (tangentMap f v) ω =
      B.zeroResidueFieldRingEquiv.symm
        (A.zeroResidueFieldRingEquiv (A.tangentSpaceLinearEquiv v (cotangentMap f ω))) := by
  simpa only [tangentSpaceEval_apply] using tangentMap_def f v ω

/-- Evaluating `tangentMap f v` on a cotangent vector `ω` at the identity of `B` agrees, after
ground-field identification, with evaluating `v` on `cotangentMap f ω`. -/
-- Top-down `@[simp↓]` fires before `zeroResidueFieldRingEquiv_apply` and `tangentSpaceEval_apply`
-- expand the outer wrappers.
@[simp↓]
theorem zeroResidueFieldRingEquiv_tangentSpaceEval_tangentMap (f : A ⟶ B)
    (v : A.TangentSpace) (ω : ZariskiCotangentSpace B.toScheme B.zeroPoint) :
    B.zeroResidueFieldRingEquiv (B.tangentSpaceEval (tangentMap f v) ω) =
      A.zeroResidueFieldRingEquiv (A.tangentSpaceEval v (cotangentMap f ω)) := by
  rw [tangentMap_def, RingEquiv.apply_symm_apply]

/-- The tangent differential of the identity homomorphism is the identity linear map. -/
@[simp]
theorem tangentMap_id (A : AbelianVariety K) :
    tangentMap (𝟙 A) = LinearMap.id := by
  ext v
  apply tangentSpace_ext
  intro ω
  rw [zeroResidueFieldRingEquiv_tangentSpaceEval_tangentMap, cotangentMap_id, LinearMap.id_apply,
    LinearMap.id_apply]

/-- The tangent differential is covariantly functorial under composition of homomorphisms. -/
@[simp]
theorem tangentMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    tangentMap (f ≫ g) = (tangentMap g).comp (tangentMap f) := by
  ext v
  apply tangentSpace_ext
  intro ω
  rw [zeroResidueFieldRingEquiv_tangentSpaceEval_tangentMap, cotangentMap_comp,
    LinearMap.comp_apply, LinearMap.comp_apply,
    zeroResidueFieldRingEquiv_tangentSpaceEval_tangentMap,
    zeroResidueFieldRingEquiv_tangentSpaceEval_tangentMap]

/-- The tangent differential of the constant zero homomorphism vanishes. -/
@[simp]
theorem tangentMap_one (A B : AbelianVariety K) :
    tangentMap (1 : A ⟶ B) = 0 := by
  ext v
  apply tangentSpace_ext
  intro ω
  rw [zeroResidueFieldRingEquiv_tangentSpaceEval_tangentMap, cotangentMap_one]
  simp only [LinearMap.zero_apply, tangentSpaceEval_apply, map_zero]

end Differential

/-! ### Product inclusions and product tangent space decomposition -/

namespace prod

/-- The first factor inclusion `(𝟙 A, 1) : A ⟶ prod A B` into a product of abelian varieties. -/
def inl (A B : AbelianVariety K) : A ⟶ prod A B :=
  lift (𝟙 A) 1

/-- Unfolded formula for `prod.inl` as `prod.lift (𝟙 A) 1`. -/
theorem inl_def (A B : AbelianVariety K) :
    inl A B = lift (𝟙 A) 1 := by
  rfl

/-- The second factor inclusion `(1, 𝟙 B) : B ⟶ prod A B` into a product of abelian varieties. -/
def inr (A B : AbelianVariety K) : B ⟶ prod A B :=
  lift 1 (𝟙 B)

/-- Unfolded formula for `prod.inr` as `prod.lift 1 (𝟙 B)`. -/
theorem inr_def (A B : AbelianVariety K) :
    inr A B = lift 1 (𝟙 B) := by
  rfl

/-- Composing the first factor inclusion with the first projection gives the identity. -/
@[simp]
theorem inl_fst (A B : AbelianVariety K) :
    inl A B ≫ fst A B = 𝟙 A :=
  lift_fst (𝟙 A) 1

/-- Composing the first factor inclusion with the second projection gives the zero homomorphism. -/
@[simp]
theorem inl_snd (A B : AbelianVariety K) :
    inl A B ≫ snd A B = 1 :=
  lift_snd (𝟙 A) 1

/-- Composing the second factor inclusion with the first projection gives the zero homomorphism. -/
@[simp]
theorem inr_fst (A B : AbelianVariety K) :
    inr A B ≫ fst A B = 1 :=
  lift_fst 1 (𝟙 B)

/-- Composing the second factor inclusion with the second projection gives the identity. -/
@[simp]
theorem inr_snd (A B : AbelianVariety K) :
    inr A B ≫ snd A B = 𝟙 B :=
  lift_snd 1 (𝟙 B)

end prod

section ProductDecomposition

variable {A B C : AbelianVariety K}

private lemma prodTangentForward_comp_backward (A B : AbelianVariety K)
    (p : A.TangentSpace × B.TangentSpace) :
    (tangentMap (prod.fst A B)
        (tangentMap (prod.inl A B) p.1 + tangentMap (prod.inr A B) p.2),
      tangentMap (prod.snd A B)
        (tangentMap (prod.inl A B) p.1 + tangentMap (prod.inr A B) p.2)) = p := by
  ext
  · simp [map_add, ← LinearMap.comp_apply, ← tangentMap_comp]
  · simp [map_add, ← LinearMap.comp_apply, ← tangentMap_comp]

/-- Dimension of the tangent space of a binary product of abelian varieties. -/
@[simp]
theorem finrank_tangentSpace_prod (A B : AbelianVariety K) :
    Module.finrank K (prod A B).TangentSpace =
      Module.finrank K A.TangentSpace + Module.finrank K B.TangentSpace := by
  have h : (Module.finrank K (prod A B).TangentSpace : WithBot ℕ∞) =
      (Module.finrank K A.TangentSpace : WithBot ℕ∞) +
        (Module.finrank K B.TangentSpace : WithBot ℕ∞) := by
    rw [finrank_tangentSpace_eq_dim, dim_prod, ← finrank_tangentSpace_eq_dim,
      ← finrank_tangentSpace_eq_dim]
  exact_mod_cast h

/-- The canonical `K`-linear isomorphism between the tangent space of a binary product of abelian
varieties and the product of their tangent spaces, with forward map `(d fst, d snd)` and explicit
inverse `(u, v) ↦ d inl u + d inr v`. -/
def prodTangentLinearEquiv (A B : AbelianVariety K) :
    (prod A B).TangentSpace ≃ₗ[K] A.TangentSpace × B.TangentSpace := by
  let Φ : (prod A B).TangentSpace →ₗ[K] A.TangentSpace × B.TangentSpace :=
    LinearMap.prod (tangentMap (prod.fst A B)) (tangentMap (prod.snd A B))
  let Ψ : A.TangentSpace × B.TangentSpace →ₗ[K] (prod A B).TangentSpace :=
    (tangentMap (prod.inl A B)).coprod (tangentMap (prod.inr A B))
  have hright : Function.RightInverse Ψ Φ := prodTangentForward_comp_backward A B
  have hfin : Module.finrank K (prod A B).TangentSpace =
      Module.finrank K (A.TangentSpace × B.TangentSpace) := by
    rw [finrank_tangentSpace_prod, Module.finrank_prod]
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hright.surjective
  exact
    { __ := Φ
      invFun := Ψ
      left_inv := fun w ↦ hinj (hright (Φ w))
      right_inv := hright }

/-- Forward formula for `prodTangentLinearEquiv` via the two projection differentials. -/
@[simp]
theorem prodTangentLinearEquiv_apply (A B : AbelianVariety K)
    (w : (prod A B).TangentSpace) :
    prodTangentLinearEquiv A B w =
      (tangentMap (prod.fst A B) w, tangentMap (prod.snd A B) w) := by
  rfl

/-- Inverse formula for `prodTangentLinearEquiv` via the two factor inclusion differentials. -/
@[simp]
theorem prodTangentLinearEquiv_symm_apply (A B : AbelianVariety K)
    (p : A.TangentSpace × B.TangentSpace) :
    (prodTangentLinearEquiv A B).symm p =
      tangentMap (prod.inl A B) p.1 + tangentMap (prod.inr A B) p.2 := by
  rfl

/-- The tangent differential of a product pairing `prod.lift f g` decomposes along the factor
inclusions `prod.inl` and `prod.inr`. -/
theorem tangentMap_lift (f : C ⟶ A) (g : C ⟶ B) (w : C.TangentSpace) :
    tangentMap (prod.lift f g) w =
      tangentMap (prod.inl A B) (tangentMap f w) +
        tangentMap (prod.inr A B) (tangentMap g w) := by
  conv_lhs => rw [← (prodTangentLinearEquiv A B).symm_apply_apply (tangentMap (prod.lift f g) w)]
  simp [← LinearMap.comp_apply, ← tangentMap_comp]

end ProductDecomposition

/-! ### Group multiplication, additivity of differential, and endomorphism ring map -/

section Additivity

variable {A B : AbelianVariety K}

/-- The group multiplication morphism `prod B B ⟶ B` of an abelian variety `B`, packaged as a
homomorphism of abelian varieties. -/
def mulHom (B : AbelianVariety K) : prod B B ⟶ B :=
  prod.fst B B * prod.snd B B

/-- Unfolded formula for `mulHom` as the pointwise product of the two projections. -/
theorem mulHom_def (B : AbelianVariety K) :
    mulHom B = prod.fst B B * prod.snd B B := by
  rfl

/-- The morphism over `Spec K` underlying `mulHom B` is the group-object multiplication `μ[B]`. -/
@[simp]
theorem toOverHom_mulHom (B : AbelianVariety K) :
    Hom.toOverHom (mulHom B) = eqToHom (prod_toOver B B) ≫ μ[B.toOver] := by
  rw [mulHom_def, Hom.toOverHom_mul, prod.toOverHom_fst, prod.toOverHom_snd,
    CategoryTheory.Hom.mul_def, ← CartesianMonoidalCategory.comp_lift_assoc,
    CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]

/-- Restricting group multiplication to the first factor inclusion gives the identity. -/
@[simp]
theorem inl_mulHom (B : AbelianVariety K) :
    prod.inl B B ≫ mulHom B = 𝟙 B := by
  simp [mulHom_def]

/-- Restricting group multiplication to the second factor inclusion gives the identity. -/
@[simp]
theorem inr_mulHom (B : AbelianVariety K) :
    prod.inr B B ≫ mulHom B = 𝟙 B := by
  simp [mulHom_def]

/-- Composing a product pairing `prod.lift f g` with `mulHom B` computes `f * g`. -/
@[simp]
theorem lift_mulHom (f g : A ⟶ B) :
    prod.lift f g ≫ mulHom B = f * g := by
  simp [mulHom_def]

/-- The tangent differential of the group multiplication `mulHom B : prod B B ⟶ B` adds the two
projection differentials. -/
theorem tangentMap_mulHom (w : (prod B B).TangentSpace) :
    tangentMap (mulHom B) w =
      tangentMap (prod.fst B B) w + tangentMap (prod.snd B B) w := by
  conv_lhs => rw [← (prodTangentLinearEquiv B B).symm_apply_apply w]
  simp [map_add, ← LinearMap.comp_apply, ← tangentMap_comp]

/-- The tangent differential takes the pointwise product of two homomorphisms of abelian varieties
to the sum of their tangent differentials. -/
@[simp]
theorem tangentMap_mul (f g : A ⟶ B) :
    tangentMap (f * g) = tangentMap f + tangentMap g := by
  ext v
  rw [← lift_mulHom f g, tangentMap_comp, LinearMap.comp_apply, tangentMap_mulHom]
  simp [← LinearMap.comp_apply, ← tangentMap_comp]

/-- The tangent differential takes the pointwise inverse of a homomorphism to the negation of its
tangent differential. -/
@[simp]
theorem tangentMap_inv (f : A ⟶ B) :
    tangentMap f⁻¹ = -tangentMap f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← tangentMap_mul, inv_mul_cancel, tangentMap_one]

/-- The tangent differential takes the pointwise quotient of two homomorphisms to the difference of
their tangent differentials. -/
@[simp]
theorem tangentMap_div (f g : A ⟶ B) :
    tangentMap (f / g) = tangentMap f - tangentMap g := by
  rw [div_eq_mul_inv, tangentMap_mul, tangentMap_inv, sub_eq_add_neg]

/-- The tangent differential takes `n`-th natural powers for the pointwise group law to `n`-fold
scalar multiples. -/
@[simp]
theorem tangentMap_npow (f : A ⟶ B) (n : ℕ) :
    tangentMap (f ^ n) = n • tangentMap f := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, tangentMap_mul, ih, succ_nsmul]

/-- The tangent differential takes `n`-th integer powers for the pointwise group law to `n`-fold
scalar multiples. -/
@[simp]
theorem tangentMap_zpow (f : A ⟶ B) (n : ℤ) :
    tangentMap (f ^ n) = n • tangentMap f := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, tangentMap_npow, natCast_zsmul]
  | negSucc k => rw [zpow_negSucc, tangentMap_inv, tangentMap_npow, negSucc_zsmul]

end Additivity

/-- The unital ring homomorphism from the endomorphism ring of an abelian variety `A` to the
`K`-linear endomorphism ring of its tangent space `A.TangentSpace`, sending `x` to
`tangentMap x.toHom`. -/
def End.tangentRingHom (A : AbelianVariety K) :
    End A →+* Module.End K A.TangentSpace where
  toFun x := tangentMap x.toHom
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' x y := by simp [Module.End.mul_eq_comp]
  map_zero' := by simp
  map_add' x y := by simp

/-- Evaluating `End.tangentRingHom A` on `x` returns `tangentMap x.toHom`. -/
@[simp]
theorem End.tangentRingHom_apply (A : AbelianVariety K) (x : End A) :
    End.tangentRingHom A x = tangentMap x.toHom := by
  rfl

/-- The multiplication-by-`n` endomorphism `mulBy A n` acts on `A.TangentSpace` by scalar
multiplication by `(n : K)`. -/
@[simp]
theorem tangentMap_mulBy (A : AbelianVariety K) (n : ℤ) :
    tangentMap (mulBy A n) = (n : K) • LinearMap.id := by
  rw [mulBy_eq_zpow, tangentMap_zpow, tangentMap_id, Int.cast_smul_eq_zsmul]

/-- Central inversion `mulBy A (-1)` acts on `A.TangentSpace` as `-LinearMap.id`. -/
-- Deliberately not `@[simp]`: `mulBy_neg` and `mulBy_one` already rewrite `mulBy A (-1)` to
-- `(𝟙 A)⁻¹`, which `tangentMap_inv` and `tangentMap_id` simplify to `-LinearMap.id`.
theorem tangentMap_mulBy_neg_one (A : AbelianVariety K) :
    tangentMap (mulBy A (-1)) = -LinearMap.id := by
  simp

/-! ### Automorphism tangent representation and central inversion -/

/-- The group representation of `Aut A` on `A.TangentSpace` assigning to each automorphism `g` its
tangent differential `tangentMap g.asIso.hom`. -/
def autTangentRepresentation (A : AbelianVariety K) :
    Representation K (Aut A) A.TangentSpace where
  toFun g := tangentMap g.asIso.hom
  map_one' := by
    change tangentMap (𝟙 A) = LinearMap.id
    exact tangentMap_id A
  map_mul' g h := by
    change tangentMap (h.asIso.hom ≫ g.asIso.hom) =
      (tangentMap g.asIso.hom).comp (tangentMap h.asIso.hom)
    exact tangentMap_comp h.asIso.hom g.asIso.hom

/-- Evaluating `autTangentRepresentation A` on `g` returns `tangentMap g.asIso.hom`. -/
@[simp]
theorem autTangentRepresentation_apply (A : AbelianVariety K) (g : Aut A) :
    autTangentRepresentation A g = tangentMap g.asIso.hom := by
  rfl

/-- The central inversion automorphism `[-1]_A : Aut A` of an abelian variety `A`. -/
def negOneAut (A : AbelianVariety K) : Aut A :=
  Aut.of
    { hom := mulBy A (-1)
      inv := mulBy A (-1)
      hom_inv_id := by simp
      inv_hom_id := by simp }

/-- Unfolded formula for `negOneAut A`. -/
theorem negOneAut_def (A : AbelianVariety K) :
    negOneAut A = Aut.of
      { hom := mulBy A (-1)
        inv := mulBy A (-1)
        hom_inv_id := by simp
        inv_hom_id := by simp } := by
  rfl

/-- The forward homomorphism of `negOneAut A` is `mulBy A (-1)`. -/
@[simp]
theorem negOneAut_asIso_hom (A : AbelianVariety K) :
    (negOneAut A).asIso.hom = mulBy A (-1) := by
  rfl

/-- The inverse homomorphism of `negOneAut A` is `mulBy A (-1)`. -/
@[simp]
theorem negOneAut_asIso_inv (A : AbelianVariety K) :
    (negOneAut A).asIso.inv = mulBy A (-1) := by
  rfl

/-- Central inversion `negOneAut A` is an involution in `Aut A`. -/
@[simp]
theorem negOneAut_mul_self (A : AbelianVariety K) :
    negOneAut A * negOneAut A = 1 := by
  ext
  simp

/-- Central inversion `negOneAut A` acts on `A.TangentSpace` as `-LinearMap.id`. -/
-- Deliberately not `@[simp]`: `autTangentRepresentation_apply` and `negOneAut_asIso_hom` already
-- simplify the left-hand side to `-LinearMap.id`.
theorem autTangentRepresentation_negOneAut (A : AbelianVariety K) :
    autTangentRepresentation A (negOneAut A) = -LinearMap.id := by
  simp

/-- Central inversion `negOneAut A` lies in the kernel of the degree-two symmetric-power
representation `((autTangentRepresentation A).symmetricAlgebraHomogeneous 2)` over any field `K`. -/
theorem negOneAut_mem_ker_symmetricAlgebraHomogeneous_two (A : AbelianVariety K) :
    negOneAut A ∈ ((autTangentRepresentation A).symmetricAlgebraHomogeneous 2).ker := by
  rw [MonoidHom.mem_ker]
  ext p
  rw [Representation.coe_symmetricAlgebraHomogeneous_apply, Representation.symmetricAlgebra_apply,
    autTangentRepresentation_negOneAut, Module.End.one_eq_id, LinearMap.id_apply]
  have hpow := AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    (AlgHom.id K (SymmetricAlgebra K A.TangentSpace))
    (SymmetricAlgebra.map K (-LinearMap.id : A.TangentSpace →ₗ[K] A.TangentSpace))
    (-1 : SymmetricAlgebra K A.TangentSpace)
    (fun m ↦ by simp) p.2
  simpa using hpow

/-! ### Nontriviality of central inversion in positive dimension -/

section NontrivialInversion

/-- In characteristic different from `2`, central inversion `mulBy A (-1)` is distinct from the
identity endomorphism whenever `1 ≤ Module.finrank K A.TangentSpace`. -/
theorem mulBy_neg_one_ne_id {A : AbelianVariety K} [NeZero (2 : K)]
    (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    mulBy A (-1) ≠ 𝟙 A := by
  intro heq
  have : Nontrivial A.TangentSpace := Module.finrank_pos_iff.mp hA
  obtain ⟨v, hv⟩ := exists_ne (0 : A.TangentSpace)
  have hv_eq : -v = v := by
    simpa only [tangentMap_mulBy_neg_one, tangentMap_id, LinearMap.neg_apply, LinearMap.id_apply]
      using LinearMap.congr_fun (congrArg tangentMap heq) v
  have htwo : (2 : K) • v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr hv_eq
  exact (smul_eq_zero.mp htwo).elim (NeZero.ne (2 : K)) hv

/-- In characteristic different from `2`, the central inversion automorphism `negOneAut A` is
distinct from `1 : Aut A` whenever `1 ≤ Module.finrank K A.TangentSpace`. -/
theorem negOneAut_ne_one {A : AbelianVariety K} [NeZero (2 : K)]
    (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    negOneAut A ≠ 1 := by
  intro heq
  exact mulBy_neg_one_ne_id hA (congrArg (fun g : Aut A ↦ g.asIso.hom) heq)

/-- In characteristic different from `2`, the central inversion automorphism `negOneAut A` has exact
order `2` in `Aut A` whenever `1 ≤ Module.finrank K A.TangentSpace`. -/
theorem orderOf_negOneAut {A : AbelianVariety K} [NeZero (2 : K)]
    (hA : 1 ≤ Module.finrank K A.TangentSpace) :
    orderOf (negOneAut A) = 2 :=
  orderOf_eq_prime (by rw [sq, negOneAut_mul_self]) (negOneAut_ne_one hA)

/-- The tangent space of the abelian variety attached to any elliptic Weierstrass curve over `K` has
dimension `1` over `K`. -/
@[simp]
theorem finrank_tangentSpace_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    Module.finrank K W.toAbelianVariety.TangentSpace = 1 := by
  have h : (Module.finrank K W.toAbelianVariety.TangentSpace : WithBot ℕ∞) =
      (1 : WithBot ℕ∞) := by
    rw [finrank_tangentSpace_eq_dim, W.dim_toAbelianVariety]
  exact_mod_cast h

/-- On the abelian variety attached to any elliptic Weierstrass curve over a field of characteristic
different from `2`, the central inversion automorphism is nontrivial. -/
theorem negOneAut_toAbelianVariety_ne_one (W : WeierstrassCurve K) [W.IsElliptic]
    [NeZero (2 : K)] :
    negOneAut W.toAbelianVariety ≠ 1 :=
  negOneAut_ne_one (by rw [finrank_tangentSpace_toAbelianVariety])

variable (K) in
/-- On the zero-dimensional trivial abelian variety, central inversion coincides with the identity
automorphism, showing that the positive-dimension hypothesis in `negOneAut_ne_one` is sharp. -/
@[simp]
theorem negOneAut_trivial :
    negOneAut (trivial K) = 1 :=
  Aut.ext (Iso.ext (Subsingleton.elim _ _))

/-- Domain-authentic non-vacuity witness: the elliptic curve $Y^2 = X^3 - X$ over `ℚ` yields a
`1`-dimensional abelian variety whose central inversion automorphism has order `2` and is nontrivial
while lying in the kernel of the degree-two symmetric-power representation. -/
theorem exists_elliptic_rat_negOneAut_ne_one :
    ∃ W : WeierstrassCurve ℚ, ∃ hW : W.IsElliptic,
      @negOneAut ℚ _ (@WeierstrassCurve.toAbelianVariety ℚ _ W hW) ≠ 1 ∧
        @negOneAut ℚ _ (@WeierstrassCurve.toAbelianVariety ℚ _ W hW) ∈
          ((@autTangentRepresentation ℚ _
            (@WeierstrassCurve.toAbelianVariety ℚ _ W hW)).symmetricAlgebraHomogeneous 2).ker := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  exact ⟨W, hW, @negOneAut_toAbelianVariety_ne_one ℚ _ W hW _,
    negOneAut_mem_ker_symmetricAlgebraHomogeneous_two _⟩

end NontrivialInversion

end

end TauCeti.AlgebraicGeometry.AbelianVariety
