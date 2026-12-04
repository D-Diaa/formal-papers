/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveQuotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.TateNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Equalizer
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
import all TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Coordinate Ring, Function Field Comparison, and Diamond Action on `Y₁(L)`

For an integer $L \ge 5$, let `Y1CoordRing L := Γ((EllObj.yOne (Spec (.of ℂ)) L).base, ⊤)` be the
coordinate ring of the fine moduli scheme $Y_1(L)_{\mathbb{C}}$ over $\mathrm{Spec}\,\mathbb{C}$
representing elliptic curves equipped with a point of naive exact order $L$.

## Main definitions

* `Y1CoordRing L`: the $\mathbb{C}$-algebra of global sections of `Y₁(L)` over `Spec ℂ`.
* `y1UniversalA L`, `y1UniversalB L`: the universal Tate normal form parameters in `Y1CoordRing L`.
* `y1CoordRingToMeromorphicX1`: the canonical $\mathbb{C}$-algebra homomorphism
  `Y1CoordRing L →ₐ[ℂ] ℳ(X₁(L))` classifying the meromorphic Tate normal form
  `(tateNormalForm (tateA L) (tateB L), (0, 0))`.
* `y1FunctionFieldEquivMeromorphicX1`: the resulting $\mathbb{C}$-algebra isomorphism
  `FractionRing (Y1CoordRing L) ≃ₐ[ℂ] ℳ(X₁(L))`.
* `algDiamondEndo`, `algDiamondCoordAut`, `algDiamondAut`: the algebraic diamond automorphism
  $(E, P) \mapsto (E, u \cdot P)$ for $u \in (\mathbb{Z}/L\mathbb{Z})^\times$ on `Y₁(L)`,
  `Y1CoordRing L`, and `FractionRing (Y1CoordRing L)`.

## Main results

* `y1CoordRingToMeromorphicX1_injective` and `isDomain_y1CoordRing`: the classifying map into
  $\mathcal{M}(X_1(L))$ is injective, so `Y1CoordRing L` is an integral domain.
* `y1FunctionFieldEquivMeromorphicX1_algDiamondAut`: the comparison isomorphism intertwines
  `algDiamondAut` with `ModularCurveHecke.analyticDiamondAut`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §2.2.3 and Chapter 4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer GTM 228, 2005, §7.7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj WeierstrassCurve
  CongruenceSubgroup TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane ModularGroup
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
  PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny

open scoped Manifold ModularForm UpperHalfPlane WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine

/-! ### Section 1: Affine Scheme Coordinate Rings, Separated Equalizer, and Weierstrass Bridge -/

section SchemeHelpers

/-- The base scheme $\mathrm{Spec}\,\mathbb{C}$. -/
noncomputable abbrev specC : Scheme.{0} := Spec (.of ℂ)

/-- Every positive integer is invertible in every residue field of $\mathrm{Spec}\,\mathbb{C}$. -/
theorem natCast_residueField_specC_ne_zero (N : ℕ) [NeZero N] (b : specC) :
    (N : specC.residueField b) ≠ 0 :=
  AlgebraicGeometry.Spec.natCast_residueField_ne_zero (K := ℂ)
    (Nat.cast_ne_zero.mpr (NeZero.ne N)) b

/-- The canonical $\mathbb{C}$-algebra structure on $\Gamma(X, \top)$ for a scheme over
$\mathrm{Spec}\,\mathbb{C}$. -/
@[expose, instance_reducible]
noncomputable def algebraOfSpecC {X : Scheme.{0}} (f : X ⟶ specC) : Algebra ℂ Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom.toAlgebra

/-- The `Spec R ⟶ X` morphism over `specC` induced by a $\mathbb{C}$-algebra homomorphism
`Γ(X, ⊤) →ₐ[ℂ] R` when `X` is affine. -/
noncomputable def specOfAlgHom {X : Scheme.{0}} [IsAffine X] [Algebra ℂ Γ(X, ⊤)]
    {R : Type} [CommRing R] [Algebra ℂ R] (φ : Γ(X, ⊤) →ₐ[ℂ] R) : Spec (.of R) ⟶ X :=
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv

theorem specOfAlgHom_comp {X : Scheme.{0}} [IsAffine X] {f : X ⟶ specC}
    [Algebra ℂ Γ(X, ⊤)] (hf : algebraMap ℂ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℂ R] (φ : Γ(X, ⊤) →ₐ[ℂ] R) :
    specOfAlgHom φ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
  rw [specOfAlgHom, Category.assoc, ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, ← Spec.map_comp]
  congr 1
  ext c
  have h := congrArg (fun ρ : ℂ →+* Γ(X, ⊤) ↦ φ (ρ c)) hf
  simpa [φ.commutes c] using h.symm

/-- The $\mathbb{C}$-algebra homomorphism `Γ(X, ⊤) →ₐ[ℂ] R` induced by a morphism `g : Spec R ⟶ X`
over `specC`. -/
noncomputable def algHomOfSpec {X : Scheme.{0}} {f : X ⟶ specC}
    [Algebra ℂ Γ(X, ⊤)] (hf : algebraMap ℂ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℂ R] (g : Spec (.of R) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :
    Γ(X, ⊤) →ₐ[ℂ] R where
  toRingHom := (g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  commutes' c := by
    change (g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) (algebraMap ℂ Γ(X, ⊤) c) = algebraMap ℂ R c
    rw [hf]
    change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫ g.appTop ≫
      (Scheme.ΓSpecIso (.of R)).hom) c = algebraMap ℂ R c
    rw [← Scheme.Hom.comp_appTop_assoc, hg, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl

theorem algHomOfSpec_specOfAlgHom {X : Scheme.{0}} [IsAffine X] {f : X ⟶ specC}
    [Algebra ℂ Γ(X, ⊤)] (hf : algebraMap ℂ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℂ R] (φ : Γ(X, ⊤) →ₐ[ℂ] R) :
    algHomOfSpec hf (specOfAlgHom φ) (specOfAlgHom_comp hf φ) = φ := by
  ext x
  change ((specOfAlgHom φ).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) x = φ x
  rw [specOfAlgHom, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  have hinv : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
    have h : X.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom = 𝟙 _ := by
      rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv,
        Scheme.Hom.id_appTop]
    rw [← Category.comp_id X.isoSpec.inv.appTop, ← (Scheme.ΓSpecIso Γ(X, ⊤)).hom_inv_id,
      ← Category.assoc, h, Category.id_comp]
  rw [hinv]
  change ((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).hom ≫
    CommRingCat.ofHom φ.toRingHom) x = φ x
  rw [Iso.inv_hom_id_assoc]; rfl

theorem specOfAlgHom_algHomOfSpec {X : Scheme.{0}} [IsAffine X] {f : X ⟶ specC}
    [Algebra ℂ Γ(X, ⊤)] (hf : algebraMap ℂ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℂ R] (g : Spec (.of R) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :
    specOfAlgHom (algHomOfSpec hf g hg) = g := by
  rw [specOfAlgHom]
  have hhom : CommRingCat.ofHom (algHomOfSpec hf g hg).toRingHom =
      g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := rfl
  rw [hhom, Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem algHomOfSpec_apply {X : Scheme.{0}} {f : X ⟶ specC}
    [Algebra ℂ Γ(X, ⊤)] (hf : algebraMap ℂ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℂ R] (g : Spec (.of R) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (x : Γ(X, ⊤)) :
    algHomOfSpec hf g hg x = (Scheme.ΓSpecIso (.of R)).hom (g.appTop x) := by rfl

theorem algHomOfSpec_congr_base {X : Scheme.{0}} {f : X ⟶ specC}
    [Algebra ℂ Γ(X, ⊤)] (hf : algebraMap ℂ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    {R : Type} [CommRing R] [Algebra ℂ R] {g₁ g₂ : Spec (.of R) ⟶ X}
    (hg₁ : g₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
    (hg₂ : g₂ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (h : g₁ = g₂) :
    algHomOfSpec hf g₁ hg₁ = algHomOfSpec hf g₂ hg₂ := by
  subst h; rfl

theorem algHomOfSpec_comp_specMap {X : Scheme.{0}} {f : X ⟶ specC}
    [Algebra ℂ Γ(X, ⊤)] (hf : algebraMap ℂ Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom)
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (g : Spec (.of R) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
    (ρ : R →ₐ[ℂ] S) :
    algHomOfSpec hf (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g) (by
      rw [Category.assoc, hg, ← Spec.map_comp]; congr 1; ext c; exact ρ.commutes c) =
      ρ.comp (algHomOfSpec hf g hg) := by
  ext x
  change ((Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g).appTop ≫
    (Scheme.ΓSpecIso (.of S)).hom) x = ρ ((g.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) x)
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]; rfl

/-- **Separated equalizer dominance lemma**: two sections of a projective Weierstrass model over
`Spec R` that agree after base change along an injective ring homomorphism `j : R →+* K` are
already equal over `Spec R`. -/
theorem eq_of_comp_specMap_injective {R K : Type} [CommRing R] [CommRing K]
    {j : R →+* K} (hj : Function.Injective j) {W : WeierstrassCurve R} [W.IsElliptic]
    {s₁ s₂ : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap}
    (heq : Spec.map (CommRingCat.ofHom j) ≫ s₁.left = Spec.map (CommRingCat.ofHom j) ≫ s₂.left) :
    s₁ = s₂ := by
  let _ : IsSeparated (Over.mk W.toEllipticCurveGeom.structureMap).hom :=
    inferInstanceAs (IsSeparated W.toEllipticCurveGeom.structureMap)
  let e := equalizer.ι s₁ s₂
  have hce : IsClosedImmersion e.left := isClosedImmersion_equalizer_ι_left s₁ s₂
  have _ : IsAffine (𝟙_ (Over (Spec (.of R)))).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have _haff : IsAffine (equalizer s₁ s₂).left := isAffine_of_isAffineHom e.left
  let k : Over.mk (Spec.map (CommRingCat.ofHom j)) ⟶ 𝟙_ (Over (Spec (.of R))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom j)) (by simp)
  have hk : k ≫ s₁ = k ≫ s₂ := by ext1; exact heq
  let lift : Over.mk (Spec.map (CommRingCat.ofHom j)) ⟶ equalizer s₁ s₂ := equalizer.lift k hk
  have hfac : lift.left ≫ e.left = Spec.map (CommRingCat.ofHom j) :=
    congrArg Over.Hom.left (equalizer.lift_ι k hk)
  have hinj_app : Function.Injective e.left.appTop := by
    have hcomp := congrArg Scheme.Hom.appTop hfac
    rw [Scheme.Hom.comp_appTop] at hcomp
    have hspec_inj : Function.Injective (Spec.map (CommRingCat.ofHom j)).appTop := by
      have h : (Spec.map (CommRingCat.ofHom j)).appTop =
          (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom j ≫ (Scheme.ΓSpecIso (.of K)).inv := by
        rw [← Category.comp_id (Spec.map (CommRingCat.ofHom j)).appTop,
          ← (Scheme.ΓSpecIso (.of K)).hom_inv_id, ← Category.assoc, Scheme.ΓSpecIso_naturality,
          Category.assoc]
      rw [h]
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).1.comp
        (hj.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1)
    intro a b hab; apply hspec_inj; rw [← hcomp]; exact congrArg lift.left.appTop hab
  have hiso : IsIso e.left := IsClosedImmersion.isIso_of_injective_of_isAffine hinj_app
  have : IsIso ((Over.forget (Spec (.of R))).map e) := hiso
  have hiso_over : IsIso e := isIso_of_reflects_iso e (Over.forget (Spec (.of R)))
  exact (cancel_epi e).mp (equalizer.condition s₁ s₂)

/-- An elliptic Weierstrass curve `W` over a $\mathbb{C}$-algebra `R`, packaged as an object of
`Ell/Spec ℂ`. -/
noncomputable abbrev ellObjOfWeierstrass {R : Type} [CommRing R] [Algebra ℂ R]
    (W : WeierstrassCurve R) [W.IsElliptic] : EllObj specC where
  base := Spec (.of R)
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  curve := W.toEllipticCurveGeom

@[reassoc]
theorem eqToHom_projModel_over {R : Type} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) : eqToHom (congrArg projModel h) ≫ W₂.projModelOver = W₁.projModelOver := by
  subst h; simp

@[reassoc]
theorem eqToHom_projModel_zero {R : Type} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) : W₁.projModelZero ≫ eqToHom (congrArg projModel h) = W₂.projModelZero := by
  subst h; simp

/-- The `Spec R`-point of `W.toEllipticCurveGeom` corresponding to an affine solution `(x, y)` of
`W`. -/
noncomputable def affineSection {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    {x y : R} (h : W.toAffine.Equation x y) :
    𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
  Over.homMk (W.projModelAffinePoint h ≫ (toEllipticCurveGeomIso W).inv) (by
    simp [← toEllipticCurveGeomIso_hom_projModelOver])

@[simp]
theorem affineSection_left {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    {x y : R} (h : W.toAffine.Equation x y) :
    (affineSection W h).left = W.projModelAffinePoint h ≫ (toEllipticCurveGeomIso W).inv := by
  rfl

theorem toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection {K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {x y : K} (h : W.toAffine.Nonsingular x y) :
    (W.toEllipticCurveGeomPointsMulEquiv (affineSection W h.1)).toAdd = .some x y h := by
  have heq : W.toAffine.Equation x y := h.1
  have heq' : (W.toProjective.map (RingHom.id K)).toAffine.Equation x y := by simpa using heq
  rw [toAdd_toEllipticCurveGeomPointsMulEquiv]
  have hdef : (⟨(affineSection W heq).left ≫ (toEllipticCurveGeomIso W).hom, by simp⟩ :
      {s : Spec (.of K) ⟶ W.projModel // s ≫ W.projModelOver = 𝟙 _}) =
      ⟨W.projModelPoint (RingHom.id K) ((Projective.equation_some x y).mpr heq')
        (i := 2) (show IsUnit (![x, y, 1] (2 : Fin 3)) from isUnit_one), by simp⟩ :=
    Subtype.ext (by simp [affineSection_left, projModelAffinePoint_def])
  rw [hdef, projModelPointsEquiv_projModelPoint,
    Projective.Point.toAffine_some ((Projective.nonsingular_some x y).mpr h)]

/-- The base-change arrow `ellObjOfWeierstrass (W.map ρ) ⟶ ellObjOfWeierstrass W` induced by a
$\mathbb{C}$-algebra homomorphism `ρ : R →ₐ[ℂ] S`. -/
noncomputable def ellObjMapOfAlgHom {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (W : WeierstrassCurve R) [W.IsElliptic] (ρ : R →ₐ[ℂ] S) :
    ellObjOfWeierstrass (W.map ρ.toRingHom) ⟶ ellObjOfWeierstrass W where
  base := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  base_structureMap := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ S))
    rw [← Spec.map_comp]
    congr 1; ext c; exact ρ.commutes c
  total := (toEllipticCurveGeomIso (W.map ρ.toRingHom)).hom ≫ W.projModelBaseChange ρ.toRingHom ≫
    (toEllipticCurveGeomIso W).inv
  isPullback := by
    have hpb := W.isPullback_projModelBaseChange ρ.toRingHom
    refine hpb.of_iso (toEllipticCurveGeomIso (W.map ρ.toRingHom)).symm
      (toEllipticCurveGeomIso W).symm (.refl _) (.refl _)
      (by simp)
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
          rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc])
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
          rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc])
      (by simp)
  zero_total := by
    change (W.map ρ.toRingHom).toEllipticCurveGeom.zero ≫
      (toEllipticCurveGeomIso (W.map ρ.toRingHom)).hom ≫ W.projModelBaseChange ρ.toRingHom ≫
        (toEllipticCurveGeomIso W).inv =
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ W.toEllipticCurveGeom.zero
    rw [zero_toEllipticCurveGeomIso_hom_assoc, projModelZero_projModelBaseChange_assoc,
      ← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[simp]
theorem ellObjMapOfAlgHom_base {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (W : WeierstrassCurve R) [W.IsElliptic] (ρ : R →ₐ[ℂ] S) :
    (ellObjMapOfAlgHom W ρ).base = Spec.map (CommRingCat.ofHom ρ.toRingHom) := by rfl

theorem pointsPullback_ellObjMapOfAlgHom_affineSection {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (W : WeierstrassCurve R) [W.IsElliptic] (ρ : R →ₐ[ℂ] S)
    {x y : R} (h : W.toAffine.Equation x y) :
    EllipticCurveGeom.pointsPullback (ellObjMapOfAlgHom W ρ).isPullback
        (ellObjMapOfAlgHom W ρ).zero_total (affineSection W h) =
      affineSection (W.map ρ.toRingHom) (h.map ρ.toRingHom) := by
  symm
  rw [EllipticCurveGeom.eq_pointsPullback_iff]
  change (W.map ρ.toRingHom).projModelAffinePoint (h.map ρ.toRingHom) ≫
      (toEllipticCurveGeomIso (W.map ρ.toRingHom)).inv ≫
        (toEllipticCurveGeomIso (W.map ρ.toRingHom)).hom ≫ W.projModelBaseChange ρ.toRingHom ≫
          (toEllipticCurveGeomIso W).inv =
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      W.projModelAffinePoint h ≫ (toEllipticCurveGeomIso W).inv
  rw [Iso.inv_hom_id_assoc, projModelAffinePoint_projModelBaseChange_assoc]

/-- The classifying morphism `ellObjOfWeierstrass (tateNormalForm a b) ⟶ universalTate specC` for
any elliptic Tate normal form over a $\mathbb{C}$-algebra `R`. -/
noncomputable def toUniversalTateOfTate {R : Type} [CommRing R] [Algebra ℂ R]
    {a b : R} (h : (tateNormalForm a b).IsElliptic) :
    ellObjOfWeierstrass (tateNormalForm a b) ⟶ EllObj.universalTate specC := by
  let φ : ULift.{0} UniversalTate.Ring →+* R :=
    (UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom
  have hmap : UniversalTate.curveULift.{0}.map φ = tateNormalForm a b := by
    simp [φ, ULift.ringEquiv]
  refine (EllObj.homProdCurveEquiv (ellObjOfWeierstrass (tateNormalForm a b))).symm
    ⟨(Spec.map (CommRingCat.ofHom φ),
      (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫
        eqToHom (congrArg projModel hmap.symm) ≫
          UniversalTate.curveULift.{0}.projModelBaseChange φ ≫
            (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).inv), ?_, ?_⟩
  · have hpb := UniversalTate.curveULift.{0}.isPullback_projModelBaseChange φ
    refine hpb.of_iso
      ((toEllipticCurveGeomIso (tateNormalForm a b)) ≪≫
        eqToIso (congrArg projModel hmap.symm)).symm
      (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).symm (.refl _) (.refl _)
      (by simp)
      (by
        simp only [Iso.symm_hom, Iso.trans_inv, eqToIso.inv, Category.assoc,
          ← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
        exact (eqToHom_projModel_over hmap).symm)
      (by simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
          rw [← toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc])
      (by simp)
  · change (tateNormalForm a b).toEllipticCurveGeom.zero ≫
      (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫
        eqToHom (congrArg projModel hmap.symm) ≫
          UniversalTate.curveULift.{0}.projModelBaseChange φ ≫
            (toEllipticCurveGeomIso UniversalTate.curveULift.{0}).inv =
      Spec.map (CommRingCat.ofHom φ) ≫ UniversalTate.curveGeom.{0}.zero
    rw [zero_toEllipticCurveGeomIso_hom_assoc, eqToHom_projModel_zero_assoc hmap.symm,
      projModelZero_projModelBaseChange_assoc, ← zero_toEllipticCurveGeomIso_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem toUniversalTateOfTate_base_snd {R : Type} [CommRing R] [Algebra ℂ R]
    {a b : R} (h : (tateNormalForm a b).IsElliptic) :
    (toUniversalTateOfTate h).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom
        ((UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom)) := by
  rw [← EllObj.homProdCurveEquiv_apply_fst]
  dsimp only [toUniversalTateOfTate]
  rw [Equiv.apply_symm_apply]

theorem pointsPullback_toUniversalTateOfTate {R : Type} [CommRing R] [Algebra ℂ R]
    {a b : R} (h : (tateNormalForm a b).IsElliptic) :
    EllipticCurveGeom.pointsPullback (toUniversalTateOfTate h).isPullback
        (toUniversalTateOfTate h).zero_total (EllObj.universalTatePoint specC) =
      affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b) := by
  let φ : ULift.{0} UniversalTate.Ring →+* R :=
    (UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom
  have hmap : UniversalTate.curveULift.{0}.map φ = tateNormalForm a b := by
    simp [φ, ULift.ringEquiv]
  refine (EllObj.pointsPullback_prodCurvePoint_eq_iff (toUniversalTateOfTate h)
    UniversalTate.pointHom _).mpr ?_
  dsimp only [toUniversalTateOfTate]
  rw [Equiv.apply_symm_apply, affineSection_left]
  rw [Category.assoc, Iso.inv_hom_id_assoc, projModelAffinePoint_eqToHom_assoc _ hmap.symm]
  have hpt : (UniversalTate.curveULift.{0}.map φ).projModelAffinePoint
        (hmap.symm ▸ equation_tateNormalForm_zero a b) =
      (UniversalTate.curveULift.{0}.map φ).projModelAffinePoint
        (UniversalTate.equation_curveULift_zero.map φ) :=
    (projModelAffinePoint_inj _).mpr ⟨(map_zero φ).symm, (map_zero φ).symm⟩
  rw [hpt, projModelAffinePoint_projModelBaseChange_assoc, UniversalTate.pointHom_left,
    UniversalTate.point_def]

/-- Checking naive exact order `N` for an affine section `(x, y)` of a regular Weierstrass model
`Wreg` over `RegAt pt`: it suffices that `N • P = 0` generically over the function field and that
`k • P_z ≠ 0` at the specialized complex curve `Wz` for all `0 < k < N`. -/
theorem isOfNaiveExactOrder_affineSection_regAt {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [ConnectedSpace X]
    (pt : X) (Wreg : WeierstrassCurve (RegAt pt)) [Wreg.IsElliptic]
    {x y : RegAt pt} (hxy : Wreg.toAffine.Equation x y)
    (N : ℕ) [NeZero N]
    (hgen : (affineSection (Wreg.map (RegAt pt).val.toRingHom)
      (hxy.map (RegAt pt).val.toRingHom)) ^ N = 1)
    (hspec : ∀ k : ℕ, 0 < k → k < N →
      ((Wreg.map (evalRegAt pt).toRingHom).ψ (k : ℤ)).evalEval
        (evalRegAt pt x) (evalRegAt pt y) ≠ 0) :
    Wreg.toEllipticCurveGeom.IsOfNaiveExactOrder (affineSection Wreg hxy) N := by
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt]
  refine ⟨?_, fun k hk hkN ↦ ?_⟩
  · apply eq_of_comp_specMap_injective (j := (RegAt pt).val.toRingHom) Subtype.val_injective
    have hpb := pointsPullback_ellObjMapOfAlgHom_affineSection Wreg (RegAt pt).val hxy
    have hpow := congrArg (· ^ N) hpb
    rw [← map_pow, hgen] at hpow
    have hpb1 : EllipticCurveGeom.pointsPullback (ellObjMapOfAlgHom Wreg (RegAt pt).val).isPullback
        (ellObjMapOfAlgHom Wreg (RegAt pt).val).zero_total (1 : 𝟙_ (Over (Spec (.of (RegAt pt)))) ⟶
          Over.mk Wreg.toEllipticCurveGeom.structureMap) = 1 := map_one _
    have h1 := (EllipticCurveGeom.eq_pointsPullback_iff _ _).mp hpow.symm
    have h2 := (EllipticCurveGeom.eq_pointsPullback_iff _ _).mp hpb1.symm
    exact h1.symm.trans h2
  · rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem]
    intro s hs
    have hne : evalRegAt pt ((Wreg.ψ (k : ℤ)).evalEval x y) ≠ 0 := by
      have h := Polynomial.map_mapRingHom_evalEval (evalRegAt pt).toRingHom (Wreg.ψ (k : ℤ)) x y
      rw [← WeierstrassCurve.map_ψ] at h
      change (evalRegAt pt).toRingHom ((Wreg.ψ (k : ℤ)).evalEval x y) ≠ 0
      rw [← h]; exact hspec k hk hkN
    have hu : IsUnit ((Wreg.ψ (k : ℤ)).evalEval x y) := (isUnit_RegAt_iff pt _).mpr hne
    have hnot := (Wreg.isUnit_evalEval_ψ_iff (h := hxy) (k : ℤ)).mp hu s
    have hpow_left : (affineSection Wreg hxy ^ k).left =
        Wreg.projModelAffinePoint hxy ≫ Wreg.projModelMulBy k ≫
          (toEllipticCurveGeomIso Wreg).inv := by
      have hmul : affineSection Wreg hxy ^ k =
          affineSection Wreg hxy ≫ Wreg.toEllipticCurveGeom.mulBy k := by
        rw [EllipticCurveGeom.comp_mulBy, zpow_natCast]
      rw [hmul, Over.comp_left, affineSection_left, Wreg.projModelMulBy_eq]; simp [Category.assoc]
    rw [Set.mem_ofPred_eq, hpow_left] at hs
    have hcomp := congrArg (toEllipticCurveGeomIso Wreg).hom hs
    have hlhs : (toEllipticCurveGeomIso Wreg).hom
        ((Wreg.projModelAffinePoint hxy ≫ Wreg.projModelMulBy k ≫
          (toEllipticCurveGeomIso Wreg).inv) s) =
        (Wreg.projModelAffinePoint hxy ≫ Wreg.projModelMulBy k) s := by
      rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hrhs : (toEllipticCurveGeomIso Wreg).hom
        (Wreg.toEllipticCurveGeom.zero ((𝟙_ (Over (Spec (.of (RegAt pt))))).hom s)) =
        Wreg.projModelZero s := by
      rw [← Scheme.Hom.comp_apply, zero_toEllipticCurveGeomIso_hom]; rfl
    exact hnot (hlhs.symm.trans (hcomp.trans hrhs))

end SchemeHelpers

/-! ### Section 2: `Y1CoordRing`, Function Field Isomorphism, and Diamond Equivariance -/

section YOneComparison

private theorem pointsPullback_yOneι_comp {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {X Y : EllObj specC} (f : X ⟶ Y) (g : Y ⟶ EllObj.yOne specC L) :
    EllipticCurveGeom.pointsPullback ((f ≫ g) ≫ EllObj.yOneι specC L).isPullback
        ((f ≫ g) ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback (g ≫ EllObj.yOneι specC L).isPullback
          (g ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC)) := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := specC) hL
  rw [← ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL (f ≫ g),
    R.homEquiv_comp, ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL g]

private theorem pointsPullback_yOnePoint {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {X : EllObj specC} (k : X ⟶ EllObj.yOne specC L) :
    EllipticCurveGeom.pointsPullback k.isPullback k.zero_total EllObj.yOnePoint =
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specC L).isPullback
        (k ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := specC) hL
  have h := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv X α).1 (.ofAdd 1))
    (R.homEquiv_comp k (𝟙 _))
  rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv hL k,
    ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id hL] at h
  exact h.symm

theorem j_eq_of_eq {R : Type} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h; rfl

private theorem pow_affineSection_eq_one_of_eq {R : Type} [CommRing R]
    {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
    {x y : R} (h1 : W₁.toAffine.Equation x y) (h2 : W₂.toAffine.Equation x y) {N : ℕ}
    (hp : affineSection W₂ h2 ^ N = 1) : affineSection W₁ h1 ^ N = 1 := by
  subst h; exact hp

/-- The coordinate ring $\Gamma(Y_1(L)_{\mathbb{C}}, \mathcal{O})$ of the fine moduli scheme
$Y_1(L)$ over $\mathrm{Spec}\,\mathbb{C}$. -/
noncomputable abbrev Y1CoordRing (L : ℕ) [NeZero L] : Type :=
  Γ((EllObj.yOne specC L).base, ⊤)

/-- The canonical $\mathbb{C}$-algebra structure on `Y1CoordRing L`. -/
noncomputable instance instAlgebraY1CoordRing (L : ℕ) [NeZero L] :
    Algebra ℂ (Y1CoordRing L) :=
  algebraOfSpecC (EllObj.yOne specC L).structureMap

theorem y1CoordRing_algebraMap_eq (L : ℕ) [NeZero L] :
    algebraMap ℂ (Y1CoordRing L) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (EllObj.yOne specC L).structureMap.appTop).hom := rfl

/-- The affine instance on the base of `EllObj.yOne specC L`. -/
instance isAffine_yOne_specC (L : ℕ) [NeZero L] : IsAffine (EllObj.yOne specC L).base :=
  EllObj.isAffine_yOne_base specC L (natCast_residueField_specC_ne_zero L)

/-- The universal Tate normal form parameter $A \in \Gamma(Y_1(L)_{\mathbb{C}}, \mathcal{O})$. -/
noncomputable def y1UniversalA (L : ℕ) [NeZero L] : Y1CoordRing L :=
  ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι specC L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.a₁

/-- The universal Tate normal form parameter $B \in \Gamma(Y_1(L)_{\mathbb{C}}, \mathcal{O})$. -/
noncomputable def y1UniversalB (L : ℕ) [NeZero L] : Y1CoordRing L :=
  ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
    ((EllObj.yOneι specC L).base ≫ prod.snd).appTop) UniversalTate.curveULift.{0}.a₃

theorem specOfAlgHom_comp_yOneι_snd {L : ℕ} [NeZero L] {R : Type} [CommRing R] [Algebra ℂ R]
    (φ : Y1CoordRing L →ₐ[ℂ] R) :
    specOfAlgHom φ ≫ (EllObj.yOneι specC L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom (φ.toRingHom.comp
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom))) := by
  rw [specOfAlgHom, Category.assoc, ← Scheme.isoSpec_inv_naturality,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, ← Spec.map_comp]; rfl

theorem map_universalTate_curveULift_yOne {L : ℕ} [NeZero L] {R : Type} [CommRing R] [Algebra ℂ R]
    (φ : Y1CoordRing L →ₐ[ℂ] R) :
    UniversalTate.curveULift.{0}.map (φ.toRingHom.comp
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)) =
      tateNormalForm (φ (y1UniversalA L)) (φ (y1UniversalB L)) := by
  simp [y1UniversalA, y1UniversalB]

/-- Two $\mathbb{C}$-algebra homomorphisms out of `Y1CoordRing L` coincide as soon as they agree on
the universal Tate normal form parameters `y1UniversalA L` and `y1UniversalB L`. -/
theorem y1CoordRing_algHom_ext {L : ℕ} [NeZero L] {R : Type} [CommRing R] [Algebra ℂ R]
    {φ₁ φ₂ : Y1CoordRing L →ₐ[ℂ] R}
    (hA : φ₁ (y1UniversalA L) = φ₂ (y1UniversalA L))
    (hB : φ₁ (y1UniversalB L) = φ₂ (y1UniversalB L)) : φ₁ = φ₂ := by
  have hspec : specOfAlgHom φ₁ = specOfAlgHom φ₂ := by
    rw [← cancel_mono (EllObj.yOneι specC L).base]
    apply prod.hom_ext
    · rw [Category.assoc, ← EllObj.yOne_structureMap,
        specOfAlgHom_comp (y1CoordRing_algebraMap_eq L),
        Category.assoc, ← EllObj.yOne_structureMap,
        specOfAlgHom_comp (y1CoordRing_algebraMap_eq L)]
    · rw [Category.assoc, specOfAlgHom_comp_yOneι_snd φ₁, Category.assoc,
        specOfAlgHom_comp_yOneι_snd φ₂]
      congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun x ↦ ?_
      have hring_eq :
          (φ₁.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
            ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)).comp
              (ULift.ringEquiv.symm : _ ≃+* ULift.{0} UniversalTate.Ring).toRingHom =
          (φ₂.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
            ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)).comp
              (ULift.ringEquiv.symm : _ ≃+* ULift.{0} UniversalTate.Ring).toRingHom := by
        apply UniversalTate.Ring.ringHom_ext
        · have h0 : (ULift.ringEquiv.symm : UniversalTate.Ring ≃+*
              ULift.{0} UniversalTate.Ring).toRingHom
              (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (MvPolynomial.X 0)) =
              UniversalTate.curveULift.{0}.a₁ := by
            rw [UniversalTate.curveULift_a₁]
            simp [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
              ULift.ringEquiv]
          rw [y1UniversalA] at hA
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h0]
            using hA
        · have h1 : (ULift.ringEquiv.symm : UniversalTate.Ring ≃+*
              ULift.{0} UniversalTate.Ring).toRingHom
              (algebraMap (MvPolynomial (Fin 2) ℤ) UniversalTate.Ring (MvPolynomial.X 1)) =
              UniversalTate.curveULift.{0}.a₃ := by
            rw [UniversalTate.curveULift_a₃]
            simp [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
              ULift.ringEquiv]
          rw [y1UniversalB] at hB
          simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, h1]
            using hB
      exact congrArg (fun f : UniversalTate.Ring →+* R ↦ f x.down) hring_eq
  rw [← algHomOfSpec_specOfAlgHom (y1CoordRing_algebraMap_eq L) φ₁,
    ← algHomOfSpec_specOfAlgHom (y1CoordRing_algebraMap_eq L) φ₂]
  exact algHomOfSpec_congr_base (y1CoordRing_algebraMap_eq L) _ _ hspec

/-- The coordinate ring `Y1CoordRing L` is reduced for $L \ge 4$. -/
theorem isReduced_y1CoordRing {L : ℕ} (hL : 4 ≤ L) [NeZero L] : IsReduced (Y1CoordRing L) := by
  have _ : Smooth (EllObj.yOne specC L).structureMap :=
    EllObj.smooth_yOne_structureMap specC L (natCast_residueField_specC_ne_zero L) hL
  have _ : AlgebraicGeometry.IsReduced (EllObj.yOne specC L).base :=
    (EllObj.yOne specC L).structureMap.isReduced_of_smooth
  exact AlgebraicGeometry.IsReduced.component_reduced ⊤

/-- The coordinate ring `Y1CoordRing L` is of finite type over $\mathbb{C}$ for $L \ge 4$. -/
theorem finiteType_y1CoordRing {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    Algebra.FiniteType ℂ (Y1CoordRing L) := by
  have _ : Smooth (EllObj.yOne specC L).structureMap :=
    EllObj.smooth_yOne_structureMap specC L (natCast_residueField_specC_ne_zero L) hL
  have hft : (EllObj.yOne specC L).structureMap.appTop.hom.FiniteType := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (EllObj.yOne specC L).structureMap.finiteType_appLE (isAffineOpen_top _)
      (isAffineOpen_top _) le_top
  rw [← RingHom.finiteType_algebraMap]
  exact hft.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)

/-- For any `k : ellObjOfWeierstrass (tateNormalForm a b) ⟶ EllObj.yOne specC L` classifying the
origin `(0, 0)`, the induced $\mathbb{C}$-algebra homomorphism sends `y1UniversalA L ↦ a` and
`y1UniversalB L ↦ b`. -/
theorem algHomOfSpec_yOne_tate_universalA_B {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {R : Type} [CommRing R] [Algebra ℂ R] {a b : R} (h : (tateNormalForm a b).IsElliptic)
    (hord : (tateNormalForm a b).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) L)
    (k : ellObjOfWeierstrass (tateNormalForm a b) ⟶ EllObj.yOne specC L)
    (hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specC L).isPullback
      (k ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) =
        affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) :
    algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap (y1UniversalA L) = a ∧
    algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap (y1UniversalB L) = b := by
  have hmul_ne (m : ℕ) (hm0 : 0 < m) (hmL : m < L) :
      ∀ s, ((affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)).left ≫
        ((tateNormalForm a b).toEllipticCurveGeom.mulBy m).left) s ≠
        (tateNormalForm a b).toEllipticCurveGeom.zero s := fun s hs ↦ by
    have hnot := (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 m hm0 hmL
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    refine hnot s ?_
    change ((affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) ^ m).left s = _
    rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]; exact hs
  have h1 : ∀ s, (affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)).left s ≠
      (tateNormalForm a b).toEllipticCurveGeom.zero s := fun s hs ↦ by
    have hnot :=
      (EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt.mp hord).2 1 one_pos (by omega)
    rw [← Set.range_eq_empty_iff, EllipticCurveGeom.range_equalizer_ι_left_one,
      Set.eq_empty_iff_forall_notMem] at hnot
    exact hnot s (by simpa using hs)
  have hcomp : k ≫ EllObj.yOneι specC L = toUniversalTateOfTate h :=
    (EllObj.existsUnique_hom_universalTate (X := ellObjOfWeierstrass (tateNormalForm a b))
      _ h1 (hmul_ne 2 two_pos (by omega)) (hmul_ne 3 three_pos (by omega))).unique hk
      (pointsPullback_toUniversalTateOfTate h)
  have hbase : k.base ≫ (EllObj.yOneι specC L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom
        ((UniversalTate.lift h.isUnit).comp ULift.ringEquiv.toRingHom)) := by
    rw [← Category.assoc, ← EllObj.comp_base, hcomp, toUniversalTateOfTate_base_snd]
  have happ (x : ULift.{0} UniversalTate.Ring) :
      algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap
        (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
          ((EllObj.yOneι specC L).base ≫ prod.snd).appTop) x) =
        UniversalTate.lift h.isUnit x.down := by
    change ((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specC L).base ≫ prod.snd).appTop ≫ k.base.appTop ≫
        (Scheme.ΓSpecIso (.of R)).hom) x = _
    rw [← Scheme.Hom.comp_appTop_assoc, hbase, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]; rfl
  refine ⟨?_, ?_⟩
  · rw [y1UniversalA, happ, UniversalTate.curveULift_a₁]
    simp only [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.tateNormalForm_a₁]
    exact UniversalTate.lift_algebraMap_X_zero h.isUnit
  · rw [y1UniversalB, happ, UniversalTate.curveULift_a₃]
    simp only [UniversalTate.curve, UniversalTate.polyCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₃, WeierstrassCurve.tateNormalForm_a₃]
    exact UniversalTate.lift_algebraMap_X_one h.isUnit

private noncomputable def ellObjOfVarChange {K : Type} [Field K] [Algebra ℂ K]
    (W : WeierstrassCurve K) [W.IsElliptic] {a b : K} (C : VariableChange K)
    (hCW : C • W = tateNormalForm a b) :
    let _ : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
    ellObjOfWeierstrass (tateNormalForm a b) ⟶ ellObjOfWeierstrass W :=
  let _ : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
  let e_proj : (tateNormalForm a b).projModel ≅ W.projModel :=
    eqToIso (congrArg projModel hCW.symm) ≪≫ W.projModelVariableChangeIso C
  { base := 𝟙 _
    base_structureMap := Category.id_comp _
    total := (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫ e_proj.hom ≫
      (toEllipticCurveGeomIso W).inv
    isPullback := IsPullback.of_horiz_isIso ⟨by
      have he_over : e_proj.hom ≫ W.projModelOver = (tateNormalForm a b).projModelOver := by
        dsimp only [e_proj]
        rw [Iso.trans_hom, eqToIso.hom, Category.assoc,
          projModelVariableChangeIso_hom_projModelOver, eqToHom_projModel_over hCW.symm]
      simp only [Category.assoc, ← toEllipticCurveGeomIso_hom_projModelOver,
        Iso.inv_hom_id_assoc, Category.comp_id]
      rw [he_over, toEllipticCurveGeomIso_hom_projModelOver]⟩
    zero_total := by
      have he_zero : (tateNormalForm a b).projModelZero ≫ e_proj.hom = W.projModelZero := by
        dsimp only [e_proj]
        rw [Iso.trans_hom, eqToIso.hom, eqToHom_projModel_zero_assoc hCW.symm,
          projModelZero_projModelVariableChangeIso_hom]
      change (tateNormalForm a b).toEllipticCurveGeom.zero ≫
        (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫ e_proj.hom ≫
          (toEllipticCurveGeomIso W).inv = 𝟙 _ ≫ W.toEllipticCurveGeom.zero
      rw [zero_toEllipticCurveGeomIso_hom_assoc, Category.id_comp, ← Category.assoc, he_zero,
        ← zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] }

private theorem ellObjOfVarChange_total {K : Type} [Field K] [Algebra ℂ K]
    (W : WeierstrassCurve K) [W.IsElliptic] {a b : K} (C : VariableChange K)
    (hCW : C • W = tateNormalForm a b) :
    let _ : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
    (ellObjOfVarChange W C hCW).total = (toEllipticCurveGeomIso (tateNormalForm a b)).hom ≫
      eqToHom (congrArg projModel hCW.symm) ≫ (W.projModelVariableChangeIso C).hom ≫
        (toEllipticCurveGeomIso W).inv := by
  intro _; simp only [ellObjOfVarChange, Iso.trans_hom, eqToIso.hom, Category.assoc]

private theorem pointsPullback_ellObjOfVarChange {K : Type} [Field K] [Algebra ℂ K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {a b : K} (C : VariableChange K)
    (hCW : C • W = tateNormalForm a b) {x y : K} (hns : W.toAffine.Nonsingular x y)
    (hCr : C.r = x) (hCt : C.t = y) :
    let _ : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
    EllipticCurveGeom.pointsPullback (ellObjOfVarChange W C hCW).isPullback
      (ellObjOfVarChange W C hCW).zero_total
      (W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some x y hns))) =
      affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b) := by
  intro _
  symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]
  have hsec : W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some x y hns)) =
      affineSection W hns.1 := W.toEllipticCurveGeomPointsMulEquiv.injective
    (Multiplicative.toAdd.injective (by
      rw [MulEquiv.apply_symm_apply, toAdd_ofAdd,
        toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection]))
  rw [hsec, affineSection_left, affineSection_left, ellObjOfVarChange_total]
  have hbase : (ellObjOfVarChange W C hCW).base = 𝟙 _ := rfl
  rw [hbase, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc,
    projModelAffinePoint_eqToHom_assoc _ hCW.symm,
    projModelAffinePoint_projModelVariableChangeIso_hom_assoc]
  congr 1; rw [projModelAffinePoint_inj]; simp [hCr, hCt]

private theorem algHomOfSpec_yOne_field_of_varChange {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {K : Type} [Field K] [Algebra ℂ K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {a b : K} (C : VariableChange K)
    (hCW : C • W = tateNormalForm a b) {x y : K} (hns : W.toAffine.Nonsingular x y)
    (hCr : C.r = x) (hCt : C.t = y)
    (hordP : addOrderOf (Affine.Point.some x y hns : W.toAffine.Point) = L)
    (k : ellObjOfWeierstrass W ⟶ EllObj.yOne specC L)
    (hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specC L).isPullback
      (k ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) =
        W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd (.some x y hns))) :
    algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap (y1UniversalA L) = a ∧
    algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap (y1UniversalB L) = b := by
  have hW_tate_ell : (tateNormalForm a b).IsElliptic := hCW ▸ inferInstance
  let isoHom := ellObjOfVarChange W C hCW
  have hpt_iso := pointsPullback_ellObjOfVarChange W C hCW hns hCr hCt
  have hk_comp : EllipticCurveGeom.pointsPullback
        ((isoHom ≫ k) ≫ EllObj.yOneι specC L).isPullback
      ((isoHom ≫ k) ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) =
      affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b) := by
    rw [pointsPullback_yOneι_comp hL, hk, hpt_iso]
  have hord_tate : (tateNormalForm a b).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateNormalForm a b) (equation_tateNormalForm_zero a b)) L := by
    rw [← hpt_iso]
    refine EllipticCurveGeom.IsOfNaiveExactOrder.pointsPullback isoHom.isPullback
      isoHom.zero_total ?_
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W.toEllipticCurveGeomPointsMulEquiv.injective]
    simpa [orderOf_ofAdd_eq_addOrderOf] using hordP
  have hres := algHomOfSpec_yOne_tate_universalA_B hL hW_tate_ell hord_tate (isoHom ≫ k) hk_comp
  have hbase_eq : (isoHom ≫ k).base = k.base := Category.id_comp k.base
  simpa [algHomOfSpec, hbase_eq] using hres

/-- Over a field `K` (a $\mathbb{C}$-algebra), if `k : ellObjOfWeierstrass W ⟶ EllObj.yOne specC L`
classifies an affine point `P` of exact order `L ≥ 4`, then `algHomOfSpec k.base` sends
`y1UniversalA L` and `y1UniversalB L` to `(PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩).1`
and `.2`. -/
theorem algHomOfSpec_yOne_field_universalA_B {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    {K : Type} [Field K] [Algebra ℂ K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) (hordP : addOrderOf P = L)
    (k : ellObjOfWeierstrass W ⟶ EllObj.yOne specC L)
    (hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι specC L).isPullback
      (k ≫ EllObj.yOneι specC L).zero_total (EllObj.universalTatePoint specC) =
        W.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd P)) :
    algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap (y1UniversalA L) =
      (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩).1 ∧
    algHomOfSpec (y1CoordRing_algebraMap_eq L) k.base k.base_structureMap (y1UniversalB L) =
      (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, P⟩).2 := by
  have hP0 : P ≠ 0 := by intro h0; rw [h0, addOrderOf_zero] at hordP; omega
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  have hψ₂ : IsUnit (W.ψ₂.evalEval x y) := isUnit_iff_ne_zero.mpr
    ((WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero W hns).not.mpr
      (nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)))
  have hΨ₃ : IsUnit (W.Ψ₃.eval x) := isUnit_iff_ne_zero.mpr
    ((WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero W hns).not.mpr
      (nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)))
  let C := WeierstrassCurve.toTateNormalForm hψ₂ hΨ₃
  have hCW : C • W = tateNormalForm
      (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, .some x y hns⟩).1
      (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨W, .some x y hns⟩).2 := by
    simpa [C, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some,
      WeierstrassCurve.toTateNormalForm_s] using
      WeierstrassCurve.toTateNormalForm_smul hψ₂ hΨ₃ hns.1
  exact algHomOfSpec_yOne_field_of_varChange hL W C hCW hns (by simp [C]) (by simp [C])
    hordP k hk

/-- The meromorphic Tate normal form curve $Y^2 + a X Y + b Y = X^3 + b X^2$ over
$\mathcal{M}(X_1(L))$. -/
@[expose] noncomputable def tateCurveX1 (L : ℕ) [NeZero L] :
    WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1 L)) :=
  tateNormalForm (tateA L) (tateB L)

theorem tateCurveX1_eq (L : ℕ) [NeZero L] :
    tateCurveX1 L = tateNormalForm (tateA L) (tateB L) := by rfl

private theorem map_tateCurveX1_comapUpper1ToX1 {L ℓ : ℕ} [NeZero L] [NeZero ℓ] :
    (tateCurveX1 L).map (comapUpper1ToX1 L ℓ).toRingHom = tateCurveUpper1 L ℓ := by
  rw [tateCurveX1_eq, map_tateNormalForm, tateCurveUpper1_eq]; rfl

theorem isElliptic_tateCurveX1 {L : ℕ} (hL : 4 ≤ L) [NeZero L] : (tateCurveX1 L).IsElliptic := by
  have h1 : (tateCurveUpper1 L 1).IsElliptic := isElliptic_tateCurveUpper1 hL
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro hΔ
  exact h1.isUnit.ne_zero (by
    rw [← map_tateCurveX1_comapUpper1ToX1 (L := L) (ℓ := 1), map_Δ, hΔ, map_zero])

theorem addOrderOf_zero_tateCurveX1 {L : ℕ} (hL : 4 ≤ L) [NeZero L]
    [DecidableEq (RiemannSurface.MeromorphicFunction (X1 L))] :
    let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 hL
    have hb : tateB L ≠ 0 :=
      (isUnit_of_isUnit_tateNormalForm_Δ (isElliptic_tateCurveX1 hL).isUnit).ne_zero
    addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero (tateA L) hb) :
      (tateCurveX1 L).toAffine.Point) = L := by
  intro _ hb
  classical
  have hmap : (tateCurveX1 L).map (comapUpper1ToX1 L 1).toRingHom = tateCurveUpper1 L 1 :=
    map_tateCurveX1_comapUpper1ToX1
  have hinj : Function.Injective (comapUpper1ToX1 L 1) := by
    intro f g hfg
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1 L).map sl2zToPSL2R) fun z ↦ ?_
    have h := congrArg (fun k : RiemannSurface.MeromorphicFunction (X1Upper1 L 1) ↦
      k (.ofQuotient (Quotient.mk'' z))) hfg
    simpa [comapUpper1ToX1_apply_ofQuotient_mk] using h
  refine (addOrderOf_eq_iff (by omega)).mpr ⟨?_, fun m hmL hm0 h0 ↦ ?_⟩
  · rw [← natCast_zsmul, ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
      ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveX1 L)
        (nonsingular_tateNormalForm_zero (tateA L) hb)]
    apply hinj
    have h := Polynomial.eval_map_apply (f := (comapUpper1ToX1 L 1).toRingHom)
      (x := (0 : RiemannSurface.MeromorphicFunction (X1 L))) (p := (tateCurveX1 L).ΨSq (L : ℤ))
    rw [← WeierstrassCurve.map_ΨSq, hmap, map_zero] at h
    rw [map_zero]; change (comapUpper1ToX1 L 1).toRingHom _ = 0; rw [← h]
    rw [WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveUpper1 L 1)
      (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := 1) hL),
      WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul,
      ← meromorphicPointP_eq (L := L) (ℓ := 1) hL]
    simpa [addOrderOf_meromorphicPointP (L := L) (ℓ := 1) hL] using
      addOrderOf_nsmul_eq_zero (meromorphicPointP (L := L) (ℓ := 1) hL)
  · rw [← natCast_zsmul, ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
      ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveX1 L)
        (nonsingular_tateNormalForm_zero (tateA L) hb)] at h0
    have h1 : ((tateCurveUpper1 L 1).ΨSq (m : ℤ)).eval 0 = 0 := by
      have h := Polynomial.eval_map_apply (f := (comapUpper1ToX1 L 1).toRingHom)
        (x := (0 : RiemannSurface.MeromorphicFunction (X1 L))) (p := (tateCurveX1 L).ΨSq (m : ℤ))
      rw [← WeierstrassCurve.map_ΨSq, hmap, map_zero] at h; rw [h, h0, map_zero]
    rw [WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveUpper1 L 1)
      (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := 1) hL),
      WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul,
      ← meromorphicPointP_eq (L := L) (ℓ := 1) hL] at h1
    exact nsmul_ne_zero_of_lt_addOrderOf hm0.ne'
      (by rw [addOrderOf_meromorphicPointP (L := L) (ℓ := 1) hL]; exact hmL) h1

theorem tateCurveX1_isOfNaiveExactOrder {L : ℕ} (hL : 4 ≤ L) [NeZero L] :
    let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 hL
    (tateCurveX1 L).toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection (tateCurveX1 L) (equation_tateNormalForm_zero (tateA L) (tateB L))) L := by
  classical
  let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 hL
  have hb : tateB L ≠ 0 :=
    (isUnit_of_isUnit_tateNormalForm_Δ (isElliptic_tateCurveX1 hL).isUnit).ne_zero
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
    ← orderOf_injective (tateCurveX1 L).toEllipticCurveGeomPointsMulEquiv.toMonoidHom
      (tateCurveX1 L).toEllipticCurveGeomPointsMulEquiv.injective,
    show (tateCurveX1 L).toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd _ from
      Multiplicative.toAdd.injective (toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection
        (tateCurveX1 L) (nonsingular_tateNormalForm_zero (tateA L) hb)),
    orderOf_ofAdd_eq_addOrderOf]
  exact addOrderOf_zero_tateCurveX1 hL

/-- The classifying morphism `ellObjOfWeierstrass (tateCurveX1 L) ⟶ EllObj.yOne specC L`
associated to the meromorphic Tate normal form over $\mathcal{M}(X_1(L))$. -/
noncomputable def tateCurveX1ToYOne {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
    ellObjOfWeierstrass (tateCurveX1 L) ⟶ EllObj.yOne specC L :=
  let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
  (EllObj.existsUnique_hom_yOne (B := specC) (N := L) (X := ellObjOfWeierstrass (tateCurveX1 L))
    (by omega) (tateCurveX1_isOfNaiveExactOrder (L := L) (by omega))).choose

theorem tateCurveX1ToYOne_spec {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
    EllipticCurveGeom.pointsPullback
        (tateCurveX1ToYOne hL ≫ EllObj.yOneι specC L).isPullback
        (tateCurveX1ToYOne hL ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      affineSection (tateCurveX1 L) (equation_tateNormalForm_zero (tateA L) (tateB L)) := by
  let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
  exact (EllObj.existsUnique_hom_yOne (B := specC) (N := L)
    (X := ellObjOfWeierstrass (tateCurveX1 L))
    (by omega) (tateCurveX1_isOfNaiveExactOrder (L := L) (by omega))).choose_spec.1

/-- The canonical $\mathbb{C}$-algebra homomorphism
`Y1CoordRing L →ₐ[ℂ] ℳ(X₁(L))` classifying the meromorphic Tate normal form on $X_1(L)$. -/
noncomputable def y1CoordRingToMeromorphicX1 {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    Y1CoordRing L →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
  algHomOfSpec (y1CoordRing_algebraMap_eq L) (tateCurveX1ToYOne hL).base
    (tateCurveX1ToYOne hL).base_structureMap

@[simp]
theorem y1CoordRingToMeromorphicX1_universalA {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    y1CoordRingToMeromorphicX1 hL (y1UniversalA L) = tateA L :=
  (algHomOfSpec_yOne_tate_universalA_B (by omega) (isElliptic_tateCurveX1 (by omega))
    (tateCurveX1_isOfNaiveExactOrder (by omega)) (tateCurveX1ToYOne hL)
    (tateCurveX1ToYOne_spec hL)).1

@[simp]
theorem y1CoordRingToMeromorphicX1_universalB {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    y1CoordRingToMeromorphicX1 hL (y1UniversalB L) = tateB L :=
  (algHomOfSpec_yOne_tate_universalA_B (by omega) (isElliptic_tateCurveX1 (by omega))
    (tateCurveX1_isOfNaiveExactOrder (by omega)) (tateCurveX1ToYOne hL)
    (tateCurveX1ToYOne_spec hL)).2

/-- The regular Tate normal form curve over `RegAt (.ofQuotient (Quotient.mk'' z))`. -/
noncomputable def tateCurveX1RegAt {L : ℕ} (hL : 4 ≤ L) [NeZero L] (z : ℍ) :
    WeierstrassCurve (RegAt (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) : X1 L)) :=
  tateNormalForm
    ⟨tateA L, by rw [mem_RegAt, tateA_ofQuotient_mk (by omega)]; exact OnePoint.coe_ne_infty _⟩
    ⟨tateB L, by rw [mem_RegAt, tateB_ofQuotient_mk (by omega)]; exact OnePoint.coe_ne_infty _⟩

theorem map_val_tateCurveX1RegAt {L : ℕ} (hL : 4 ≤ L) [NeZero L] (z : ℍ) :
    (tateCurveX1RegAt hL z).map (RegAt _).val.toRingHom = tateCurveX1 L := by
  simp [tateCurveX1RegAt, tateCurveX1]

theorem map_evalRegAt_tateCurveX1RegAt {L : ℕ} (hL : 4 ≤ L) [NeZero L] (z : ℍ) :
    (tateCurveX1RegAt hL z).map (evalRegAt _).toRingHom =
      tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
  have hevA : evalRegAt _ (tateCurveX1RegAt hL z).a₁ =
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 :=
    OnePoint.coe_injective (by
      rw [coe_evalRegAt]; simp only [tateCurveX1RegAt, tateNormalForm_a₁]
      exact tateA_ofQuotient_mk (L := L) (by omega) z)
  have hevB : evalRegAt _ (tateCurveX1RegAt hL z).a₃ =
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 :=
    OnePoint.coe_injective (by
      rw [coe_evalRegAt]; simp only [tateCurveX1RegAt, tateNormalForm_a₃]
      exact tateB_ofQuotient_mk (L := L) (by omega) z)
  simp only [tateCurveX1RegAt, map_tateNormalForm] at hevA hevB ⊢
  simpa [tateCurveX1RegAt] using congrArg₂ tateNormalForm hevA hevB

theorem isElliptic_tateCurveX1RegAt {L : ℕ} (hL : 4 ≤ L) [NeZero L] (z : ℍ) :
    (tateCurveX1RegAt hL z).IsElliptic := by
  obtain ⟨_, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L) hL z)
  have hWz_ell : (tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).IsElliptic := by
    simpa [PointedWeierstrassCurve.tateNormalForm_def] using
      ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1
  refine ⟨(isUnit_RegAt_iff _ (tateCurveX1RegAt hL z).Δ).mpr ?_⟩
  change (evalRegAt _).toRingHom (tateCurveX1RegAt hL z).Δ ≠ 0
  rw [← map_Δ, map_evalRegAt_tateCurveX1RegAt]
  exact hWz_ell.isUnit.ne_zero

/-- For every point `z : ℍ`, `y1CoordRingToMeromorphicX1 hL` factors through the local ring
`RegAt (.ofQuotient (Quotient.mk'' z))`, specializing `(y1UniversalA L, y1UniversalB L)` to
`(z.pointedWeierstrassCurve L).tateNormalFormCoeffs`. -/
theorem exists_y1CoordRing_factor_regAt {L : ℕ} (hL : 5 ≤ L) [NeZero L] (z : ℍ) :
    let pt : X1 L := .ofQuotient (Quotient.mk'' z)
    ∃ φr : Y1CoordRing L →ₐ[ℂ] RegAt pt,
      (RegAt pt).val.comp φr = y1CoordRingToMeromorphicX1 hL ∧
      evalRegAt pt (φr (y1UniversalA L)) =
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 ∧
      evalRegAt pt (φr (y1UniversalB L)) =
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
  classical
  intro pt
  let Wreg := tateCurveX1RegAt (L := L) (by omega) z
  let Wz : WeierstrassCurve ℂ := tateNormalForm
    (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
    (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
  have hWval : Wreg.map (RegAt pt).val.toRingHom = tateCurveX1 L :=
    map_val_tateCurveX1RegAt (by omega) z
  have hWev : Wreg.map (evalRegAt pt).toRingHom = Wz :=
    map_evalRegAt_tateCurveX1RegAt (by omega) z
  have hWreg_ell : Wreg.IsElliptic := isElliptic_tateCurveX1RegAt (by omega) z
  obtain ⟨hb, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
      (by omega) z)
  have hordPz : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero _ hb) :
      Wz.toAffine.Point) = L :=
    (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
      (PointedWeierstrassCurve.tateNormalForm_def _ hb)).symm.trans
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
  have hord_reg : Wreg.toEllipticCurveGeom.IsOfNaiveExactOrder
      (affineSection Wreg (equation_tateNormalForm_zero _ _)) L := by
    apply isOfNaiveExactOrder_affineSection_regAt pt Wreg (equation_tateNormalForm_zero _ _) L
    · let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
      exact pow_affineSection_eq_one_of_eq hWval _ _
        (tateCurveX1_isOfNaiveExactOrder (by omega)).pow_eq_one
    · intro k hk hkL hψ
      rw [hWev, map_zero] at hψ
      have hz0 := WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero Wz
        (nonsingular_tateNormalForm_zero _ hb) (k : ℤ) hψ
      rw [WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul] at hz0
      exact nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [hordPz]; exact hkL) hz0
  obtain ⟨kreg, hkreg, -⟩ := EllObj.existsUnique_hom_yOne (B := specC) (N := L)
    (X := ellObjOfWeierstrass Wreg) (by omega) hord_reg
  let φr : Y1CoordRing L →ₐ[ℂ] RegAt pt :=
    algHomOfSpec (y1CoordRing_algebraMap_eq L) kreg.base kreg.base_structureMap
  have hAB := algHomOfSpec_yOne_tate_universalA_B (by omega) hWreg_ell hord_reg kreg hkreg
  refine ⟨φr, ?_, ?_, ?_⟩
  · apply y1CoordRing_algHom_ext
    · change (φr (y1UniversalA L)).1 = y1CoordRingToMeromorphicX1 hL (y1UniversalA L)
      rw [y1CoordRingToMeromorphicX1_universalA, show φr (y1UniversalA L) = _ from hAB.1]
    · change (φr (y1UniversalB L)).1 = y1CoordRingToMeromorphicX1 hL (y1UniversalB L)
      rw [y1CoordRingToMeromorphicX1_universalB, show φr (y1UniversalB L) = _ from hAB.2]
  · rw [show φr (y1UniversalA L) = _ from hAB.1]
    exact OnePoint.coe_injective (by rw [coe_evalRegAt]; exact tateA_ofQuotient_mk (by omega) z)
  · rw [show φr (y1UniversalB L) = _ from hAB.2]
    exact OnePoint.coe_injective (by rw [coe_evalRegAt]; exact tateB_ofQuotient_mk (by omega) z)

/-- **Injectivity of `y1CoordRingToMeromorphicX1`**: the classifying map from the algebraic
coordinate ring $\Gamma(Y_1(L)_{\mathbb{C}}, \mathcal{O})$ to the meromorphic function field
$\mathcal{M}(X_1(L))$ is injective. -/
theorem y1CoordRingToMeromorphicX1_injective {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    Function.Injective (y1CoordRingToMeromorphicX1 hL) := by
  classical
  have _ : IsReduced (Y1CoordRing L) := isReduced_y1CoordRing (by omega)
  have _ : Algebra.FiniteType ℂ (Y1CoordRing L) := finiteType_y1CoordRing (by omega)
  rw [injective_iff_map_eq_zero]; intro f hf
  apply ModularCurveSpan.nullstellensatz_eq_zero; intro ψ
  let g : specC ⟶ (EllObj.yOne specC L).base := specOfAlgHom ψ
  have hg : g ≫ (EllObj.yOne specC L).structureMap = 𝟙 specC := by
    simpa using specOfAlgHom_comp (y1CoordRing_algebraMap_eq L) ψ
  let aψ : ℂ := ψ (y1UniversalA L); let bψ : ℂ := ψ (y1UniversalB L)
  let φψ : ULift.{0} UniversalTate.Ring →+* ℂ :=
    ψ.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)
  have hψ_tate : g ≫ (EllObj.yOneι specC L).base ≫ prod.snd =
      Spec.map (CommRingCat.ofHom φψ) := by
    dsimp only [g, φψ]; rw [specOfAlgHom, Category.assoc, ← Scheme.isoSpec_inv_naturality,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, ← Spec.map_comp]; rfl
  have hWψ_map : UniversalTate.curveULift.{0}.map φψ = tateNormalForm aψ bψ := by
    simp [φψ, aψ, bψ, y1UniversalA, y1UniversalB]
  have hWψ_ell : (tateNormalForm aψ bψ).IsElliptic := by rw [← hWψ_map]; infer_instance
  have hbψ : bψ ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hWψ_ell.isUnit).ne_zero
  have hordψ : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero aψ hbψ) :
      (tateNormalForm aψ bψ).toAffine.Point) = L := by
    let kψ : ellObjOfWeierstrass (tateNormalForm aψ bψ) ⟶ EllObj.yOne specC L := by
      have htot : (toUniversalTateOfTate hWψ_ell).base = g ≫ (EllObj.yOneι specC L).base := by
        apply prod.hom_ext
        · rw [Category.assoc, ← EllObj.yOne_structureMap, hg]
          exact (toUniversalTateOfTate hWψ_ell).base_structureMap.trans (by simp)
        · rw [toUniversalTateOfTate_base_snd, Category.assoc, hψ_tate]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
          have hlift := UniversalTate.eq_lift hWψ_ell.isUnit (f := φψ.comp
            (ULift.ringEquiv.symm : UniversalTate.Ring ≃+* ULift.{0} UniversalTate.Ring).toRingHom)
            (by rw [← map_map, ← UniversalTate.curveULift_eq, hWψ_map])
          exact congrArg (fun ρ : UniversalTate.Ring →+* ℂ ↦ ρ x.down) hlift.symm
      exact EllObj.Hom.lift (EllObj.yOneι specC L) (toUniversalTateOfTate hWψ_ell) g htot.symm
    have hP_pb : EllipticCurveGeom.pointsPullback kψ.isPullback kψ.zero_total EllObj.yOnePoint =
        affineSection (tateNormalForm aψ bψ) (equation_tateNormalForm_zero aψ bψ) := by
      rw [pointsPullback_yOnePoint (by omega), EllObj.Hom.lift_comp,
        pointsPullback_toUniversalTateOfTate]
    have hnaive : (tateNormalForm aψ bψ).toEllipticCurveGeom.IsOfNaiveExactOrder
        (affineSection (tateNormalForm aψ bψ) (equation_tateNormalForm_zero aψ bψ)) L := by
      rw [← hP_pb]
      exact EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback kψ.isPullback kψ.zero_total
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.injective,
      show (tateNormalForm aψ bψ).toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd _ from
        Multiplicative.toAdd.injective (toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection
          (tateNormalForm aψ bψ) (nonsingular_tateNormalForm_zero aψ hbψ)),
      orderOf_ofAdd_eq_addOrderOf] at hnaive
    exact hnaive
  have hmem : (aψ, bψ) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder ℂ L := by
    rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff]; refine ⟨hbψ, ?_⟩
    rw [PointedWeierstrassCurve.mem_exactOrder_iff]
    exact ⟨by simpa [PointedWeierstrassCurve.tateNormalForm_def] using hWψ_ell,
      (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
        (PointedWeierstrassCurve.tateNormalForm_def aψ hbψ)).trans hordψ⟩
  obtain ⟨q, hq⟩ := (gamma1QuotientEquivTateNormalForm L (by omega)).surjective ⟨(aψ, bψ), hmem⟩
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  have hz : (z.pointedWeierstrassCurve L).tateNormalFormCoeffs = (aψ, bψ) := by
    simpa [coe_gamma1QuotientEquivTateNormalForm_mk] using congrArg Subtype.val hq
  obtain ⟨φr, hval, hevA, hevB⟩ := exists_y1CoordRing_factor_regAt hL z
  have hψ_eq : (evalRegAt (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z) : X1 L)).comp
      φr = ψ := by
    apply y1CoordRing_algHom_ext
    · simp only [AlgHom.comp_apply, hevA, congrArg Prod.fst hz, aψ]
    · simp only [AlgHom.comp_apply, hevB, congrArg Prod.snd hz, bψ]
  have hφrf : φr f = 0 := Subtype.ext (by
    simpa [hf] using congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1 L) ↦ ρ f) hval)
  rw [← hψ_eq, AlgHom.comp_apply, hφrf, map_zero]

/-- `Y1CoordRing L` is an integral domain for $L \ge 5$. -/
theorem isDomain_y1CoordRing {L : ℕ} (hL : 5 ≤ L) [NeZero L] : IsDomain (Y1CoordRing L) :=
  (y1CoordRingToMeromorphicX1_injective hL).isDomain

/-- The injective lift of `y1CoordRingToMeromorphicX1` to `FractionRing (Y1CoordRing L)`. -/
noncomputable def y1FunctionFieldToMeromorphicX1 {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    FractionRing (Y1CoordRing L) →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) :=
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  IsFractionRing.liftAlgHom (g := y1CoordRingToMeromorphicX1 hL)
    (y1CoordRingToMeromorphicX1_injective hL)

@[simp]
theorem y1FunctionFieldToMeromorphicX1_algebraMap {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (x : Y1CoordRing L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    y1FunctionFieldToMeromorphicX1 hL (algebraMap (Y1CoordRing L) _ x) =
      y1CoordRingToMeromorphicX1 hL x := by
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  rw [y1FunctionFieldToMeromorphicX1, IsFractionRing.liftAlgHom_apply,
    IsFractionRing.lift_algebraMap]; rfl

/-- **Algebraic-analytic function field isomorphism for `Y₁(L)`**: for $L \ge 5$, the classifying
map induces a $\mathbb{C}$-algebra isomorphism
`FractionRing (Y1CoordRing L) ≃ₐ[ℂ] ℳ(X₁(L))`. -/
noncomputable def y1FunctionFieldEquivMeromorphicX1 {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    FractionRing (Y1CoordRing L) ≃ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) := by
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  refine AlgEquiv.ofBijective (y1FunctionFieldToMeromorphicX1 hL)
    ⟨(y1FunctionFieldToMeromorphicX1 hL).toRingHom.injective, ?_⟩
  -- Surjectivity: `tateA L`, `tateB L`, and `jFuncX1 L = (tateCurveX1 L).j` lie in the field range
  have hA_mem : tateA L ∈ (y1FunctionFieldToMeromorphicX1 hL).fieldRange :=
    ⟨algebraMap (Y1CoordRing L) _ (y1UniversalA L), by simp⟩
  have hB_mem : tateB L ∈ (y1FunctionFieldToMeromorphicX1 hL).fieldRange :=
    ⟨algebraMap (Y1CoordRing L) _ (y1UniversalB L), by simp⟩
  let _ : (tateCurveX1 L).IsElliptic := isElliptic_tateCurveX1 (by omega)
  have hj_eq : jFuncX1 L = (tateCurveX1 L).j := by
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1 L).map sl2zToPSL2R) fun z ↦ ?_
    let pt : X1 L := .ofQuotient (Quotient.mk'' z)
    let Wreg := tateCurveX1RegAt (L := L) (by omega) z
    let Wz : WeierstrassCurve ℂ := tateNormalForm
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
    have hWreg_ell : Wreg.IsElliptic := isElliptic_tateCurveX1RegAt (by omega) z
    have hWz_ell : Wz.IsElliptic := by
      dsimp only [Wz]; rw [← map_evalRegAt_tateCurveX1RegAt (L := L) (by omega) z]; infer_instance
    have hj_val : Wreg.j.1 = (tateCurveX1 L).j := by
      change (RegAt pt).val.toRingHom Wreg.j = (tateCurveX1 L).j
      rw [← WeierstrassCurve.map_j]; exact j_eq_of_eq (map_val_tateCurveX1RegAt (by omega) z)
    have hj_ev : evalRegAt pt Wreg.j = Wz.j := by
      change (evalRegAt pt).toRingHom Wreg.j = Wz.j
      rw [← WeierstrassCurve.map_j]; exact j_eq_of_eq (map_evalRegAt_tateCurveX1RegAt (by omega) z)
    have hWz_j : Wz.j = ModularForm.j z := by
      rw [j_eq_of_eq (tateVarChange_smul_curve (L := L) (by omega) z).symm,
        WeierstrassCurve.variableChange_j]; exact UpperHalfPlane.weierstrassCurve_j_periodPair z
    rw [jFuncX1_apply, jGamma1_ofQuotient_mk, ← hj_val, ← coe_evalRegAt pt Wreg.j, hj_ev, hWz_j]
  have hj_mem : jFuncX1 L ∈ (y1FunctionFieldToMeromorphicX1 hL).fieldRange := by
    let aF : FractionRing (Y1CoordRing L) := algebraMap (Y1CoordRing L) _ (y1UniversalA L)
    let bF : FractionRing (Y1CoordRing L) := algebraMap (Y1CoordRing L) _ (y1UniversalB L)
    have hWmap : (tateNormalForm aF bF).map (y1FunctionFieldToMeromorphicX1 hL).toRingHom =
        tateCurveX1 L := by simp [tateCurveX1, aF, bF]
    have hF_ell : (tateNormalForm aF bF).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
      have h1 : (tateCurveX1 L).Δ = 0 := by
        rw [← hWmap, WeierstrassCurve.map_Δ, h0, map_zero]
      exact (isElliptic_tateCurveX1 (by omega)).isUnit.ne_zero h1
    refine ⟨(tateNormalForm aF bF).j, ?_⟩
    change (y1FunctionFieldToMeromorphicX1 hL).toRingHom (tateNormalForm aF bF).j = jFuncX1 L
    rw [← WeierstrassCurve.map_j, j_eq_of_eq hWmap, ← hj_eq]
  have htop : (y1FunctionFieldToMeromorphicX1 hL).fieldRange = ⊤ := by
    rw [eq_top_iff, ← adjoin_jFuncX1_tateA_tateB_eq_top hL, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl); exacts [hj_mem, hA_mem, hB_mem]
  exact fun f ↦ (by rw [htop]; trivial : f ∈ (y1FunctionFieldToMeromorphicX1 hL).fieldRange)

@[simp]
theorem y1FunctionFieldEquivMeromorphicX1_algebraMap {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (x : Y1CoordRing L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    y1FunctionFieldEquivMeromorphicX1 hL (algebraMap (Y1CoordRing L) _ x) =
      y1CoordRingToMeromorphicX1 hL x := by
  exact y1FunctionFieldToMeromorphicX1_algebraMap hL x

/-! ### Section 3: Algebraic Diamond Automorphism and Analytic Intertwining -/

/-- Multiplying a point of naive exact order `L` by a unit `u : (ZMod L)ˣ` preserves naive exact
order `L`. -/
theorem isOfNaiveExactOrder_pow_unit {S : Scheme.{0}} {E : EllipticCurveGeom S}
    {L : ℕ} [NeZero L] {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : E.IsOfNaiveExactOrder P L) (u : (ZMod L)ˣ) :
    E.IsOfNaiveExactOrder (P ^ (u : ZMod L).val) L := by
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hP ⊢
  refine ⟨by rw [← pow_mul, mul_comm, pow_mul, hP.1, one_pow], fun k hk hkL ↦ ?_⟩
  rw [← pow_mul]
  have hmod : P ^ ((u : ZMod L).val * k) = P ^ (((u : ZMod L).val * k) % L) := by
    have hdiv := (Nat.div_add_mod ((u : ZMod L).val * k) L).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hP.1, one_pow, _root_.one_mul]
  rw [hmod]
  have hcop : Nat.Coprime (u : ZMod L).val L := ZMod.val_coe_unit_coprime u
  have hndvd : ¬ L ∣ (u : ZMod L).val * k := fun hd ↦
    Nat.not_dvd_of_pos_of_lt hk hkL (hcop.symm.dvd_of_dvd_mul_left hd)
  exact hP.2 _ (Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)))
    (Nat.mod_lt _ (NeZero.pos L))

/-- The algebraic diamond endomorphism of `EllObj.yOne specC L` classifying
`(E, P) ↦ (E, u · P)` for `u : (ZMod L)ˣ`. -/
noncomputable def algDiamondEndo {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    EllObj.yOne specC L ⟶ EllObj.yOne specC L :=
  (EllObj.existsUnique_hom_yOne (B := specC) (N := L) (by omega)
    (isOfNaiveExactOrder_pow_unit EllObj.isOfNaiveExactOrder_yOnePoint u)).choose

theorem algDiamondEndo_spec {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    EllipticCurveGeom.pointsPullback
        (algDiamondEndo hL u ≫ EllObj.yOneι specC L).isPullback
        (algDiamondEndo hL u ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      EllObj.yOnePoint ^ (u : ZMod L).val := by
  exact (EllObj.existsUnique_hom_yOne (B := specC) (N := L) (by omega)
    (isOfNaiveExactOrder_pow_unit EllObj.isOfNaiveExactOrder_yOnePoint u)).choose_spec.1

theorem algDiamondEndo_one {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    algDiamondEndo hL 1 = 𝟙 (EllObj.yOne specC L) := by
  refine (EllObj.existsUnique_hom_yOne (B := specC) (N := L) (by omega)
    (isOfNaiveExactOrder_pow_unit EllObj.isOfNaiveExactOrder_yOnePoint 1)).unique
    (algDiamondEndo_spec hL 1) ?_
  rw [show ((1 : (ZMod L)ˣ) : ZMod L).val = 1 by simpa using ZMod.val_one'' (n := L) (by omega),
    pow_one, ← pointsPullback_yOnePoint (by omega) (𝟙 _)]
  symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]; simp

theorem algDiamondEndo_mul {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u₁ u₂ : (ZMod L)ˣ) :
    algDiamondEndo hL (u₁ * u₂) = algDiamondEndo hL u₁ ≫ algDiamondEndo hL u₂ := by
  refine (EllObj.existsUnique_hom_yOne (B := specC) (N := L) (by omega)
    (isOfNaiveExactOrder_pow_unit EllObj.isOfNaiveExactOrder_yOnePoint (u₁ * u₂))).unique
    (algDiamondEndo_spec hL (u₁ * u₂)) ?_
  rw [pointsPullback_yOneι_comp (by omega), algDiamondEndo_spec hL u₂, map_pow,
    pointsPullback_yOnePoint (by omega), algDiamondEndo_spec hL u₁, ← pow_mul,
    Units.val_mul, ZMod.val_mul]
  conv_lhs => rw [← Nat.div_add_mod ((u₁ : ZMod L).val * (u₂ : ZMod L).val) L, pow_add, pow_mul,
    EllObj.isOfNaiveExactOrder_yOnePoint.pow_eq_one, one_pow, _root_.one_mul]

/-- The algebraic diamond $\mathbb{C}$-algebra automorphism of `Y1CoordRing L`. -/
noncomputable def algDiamondCoordAut {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    Y1CoordRing L ≃ₐ[ℂ] Y1CoordRing L := by
  let mkHom (v : (ZMod L)ˣ) : Y1CoordRing L →ₐ[ℂ] Y1CoordRing L :=
    { toRingHom := (algDiamondEndo hL v).base.appTop.hom
      commutes' c := by
        change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (EllObj.yOne specC L).structureMap.appTop ≫
          (algDiamondEndo hL v).base.appTop) c =
          ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (EllObj.yOne specC L).structureMap.appTop) c
        rw [← Scheme.Hom.comp_appTop, (algDiamondEndo hL v).base_structureMap] }
  have hcomp (v₁ v₂ : (ZMod L)ˣ) (h : v₁ * v₂ = 1) :
      (mkHom v₁).comp (mkHom v₂) = AlgHom.id ℂ _ := by
    ext x
    change ((algDiamondEndo hL v₂).base.appTop ≫ (algDiamondEndo hL v₁).base.appTop) x = x
    rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, ← algDiamondEndo_mul, h,
      algDiamondEndo_one, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
  exact AlgEquiv.ofAlgHom (mkHom u) (mkHom u⁻¹) (hcomp u u⁻¹ (mul_inv_cancel u))
    (hcomp u⁻¹ u (inv_mul_cancel u))

/-- The algebraic diamond $\mathbb{C}$-algebra automorphism of `FractionRing (Y1CoordRing L)`. -/
noncomputable def algDiamondAut {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    FractionRing (Y1CoordRing L) ≃ₐ[ℂ] FractionRing (Y1CoordRing L) := by
  let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
  let mk (e : Y1CoordRing L ≃ₐ[ℂ] Y1CoordRing L) :=
    (IsScalarTower.toAlgHom ℂ (Y1CoordRing L) (FractionRing (Y1CoordRing L))).comp e.toAlgHom
  have hmk (e : Y1CoordRing L ≃ₐ[ℂ] Y1CoordRing L) : Function.Injective (mk e) := fun _ _ h ↦
    e.injective (IsFractionRing.injective (Y1CoordRing L) (FractionRing (Y1CoordRing L)) h)
  have hcomp_id (e₁ e₂ : Y1CoordRing L ≃ₐ[ℂ] Y1CoordRing L) (h : ∀ x, e₁ (e₂ x) = x) :
      (IsFractionRing.liftAlgHom (K := FractionRing (Y1CoordRing L)) (hmk e₁)).comp
        (IsFractionRing.liftAlgHom (K := FractionRing (Y1CoordRing L)) (hmk e₂)) =
        AlgHom.id ℂ _ := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (Y1CoordRing L))
    refine AlgHom.ext fun x ↦ ?_
    change IsFractionRing.liftAlgHom (hmk e₁)
      (IsFractionRing.liftAlgHom (hmk e₂) (algebraMap _ _ x)) = _
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    change IsFractionRing.lift (hmk e₁) (algebraMap _ _ (e₂ x)) = _
    rw [IsFractionRing.lift_algebraMap]; change algebraMap _ _ (e₁ (e₂ x)) = _; rw [h]; rfl
  exact AlgEquiv.ofAlgHom (IsFractionRing.liftAlgHom (hmk (algDiamondCoordAut hL u)))
    (IsFractionRing.liftAlgHom (hmk (algDiamondCoordAut hL u).symm))
    (hcomp_id _ _ (algDiamondCoordAut hL u).apply_symm_apply)
    (hcomp_id _ _ (algDiamondCoordAut hL u).symm_apply_apply)

@[simp]
theorem algDiamondAut_algebraMap {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ)
    (x : Y1CoordRing L) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    algDiamondAut hL u (algebraMap (Y1CoordRing L) _ x) =
      algebraMap (Y1CoordRing L) _ (algDiamondCoordAut hL u x) := by
  intro _
  exact IsFractionRing.lift_algebraMap (K := FractionRing (Y1CoordRing L))
    (g := ((IsScalarTower.toAlgHom ℂ (Y1CoordRing L) (FractionRing (Y1CoordRing L))).comp
      (algDiamondCoordAut hL u).toAlgHom).toRingHom)
    (fun a b hab ↦ (algDiamondCoordAut hL u).injective
      (IsFractionRing.injective (Y1CoordRing L) (FractionRing (Y1CoordRing L)) hab)) x

/-- **Diamond intertwining on `Y1CoordRing L`**: `y1CoordRingToMeromorphicX1` intertwines
`algDiamondCoordAut hL u` with `ModularCurveHecke.analyticDiamondAut hL u`. -/
theorem y1CoordRingToMeromorphicX1_algDiamondCoordAut {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (u : (ZMod L)ˣ) (x : Y1CoordRing L) :
    y1CoordRingToMeromorphicX1 hL (algDiamondCoordAut hL u x) =
      analyticDiamondAut hL u (y1CoordRingToMeromorphicX1 hL x) := by
  classical
  have heq : (y1CoordRingToMeromorphicX1 hL).comp (algDiamondCoordAut hL u).toAlgHom =
      (analyticDiamondAut hL u).toAlgHom.comp (y1CoordRingToMeromorphicX1 hL) := by
    -- Both sides agree on `y1UniversalA L` and `y1UniversalB L`, checked pointwise at every `z : ℍ`
    have hpt : ∀ z : ℍ,
        y1CoordRingToMeromorphicX1 hL (algDiamondCoordAut hL u (y1UniversalA L))
          (.ofQuotient (Quotient.mk'' z)) =
        analyticDiamondAut hL u (tateA L) (.ofQuotient (Quotient.mk'' z)) ∧
        y1CoordRingToMeromorphicX1 hL (algDiamondCoordAut hL u (y1UniversalB L))
          (.ofQuotient (Quotient.mk'' z)) =
        analyticDiamondAut hL u (tateB L) (.ofQuotient (Quotient.mk'' z)) := by
      intro z
      let pt : X1 L := .ofQuotient (Quotient.mk'' z)
      obtain ⟨φr, hval, hevA, hevB⟩ := exists_y1CoordRing_factor_regAt hL z
      let Wz := tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
      obtain ⟨hb, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
          (by omega) z)
      have hWz_ell : Wz.IsElliptic := by
        simpa [Wz, PointedWeierstrassCurve.tateNormalForm_def] using
          ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1
      let Pz : Wz.toAffine.Point := .some 0 0 (nonsingular_tateNormalForm_zero _ hb)
      have hordPz : addOrderOf Pz = L :=
        (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
          (PointedWeierstrassCurve.tateNormalForm_def _ hb)).symm.trans
            ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
      have hord_sec : Wz.toEllipticCurveGeom.IsOfNaiveExactOrder
          (affineSection Wz (equation_tateNormalForm_zero _ _)) L := by
        rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
          ← orderOf_injective Wz.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
            Wz.toEllipticCurveGeomPointsMulEquiv.injective]
        have he := toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection Wz
          (nonsingular_tateNormalForm_zero _ hb)
        rw [show Wz.toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd Pz from
          Multiplicative.toAdd.injective he, orderOf_ofAdd_eq_addOrderOf]
        exact hordPz
      obtain ⟨kz, hkz, -⟩ := EllObj.existsUnique_hom_yOne (B := specC) (N := L)
        (X := ellObjOfWeierstrass Wz) (by omega) hord_sec
      have hkz_AB := algHomOfSpec_yOne_tate_universalA_B (by omega) hWz_ell hord_sec kz hkz
      have hφz_eq : (evalRegAt pt).comp φr =
          algHomOfSpec (y1CoordRing_algebraMap_eq L) kz.base kz.base_structureMap := by
        apply y1CoordRing_algHom_ext
        · change evalRegAt pt (φr (y1UniversalA L)) = _; dsimp only [pt]; rw [hevA, hkz_AB.1]
        · change evalRegAt pt (φr (y1UniversalB L)) = _; dsimp only [pt]; rw [hevB, hkz_AB.2]
      have hcomp_pb : EllipticCurveGeom.pointsPullback
            ((kz ≫ algDiamondEndo hL u) ≫ EllObj.yOneι specC L).isPullback
            ((kz ≫ algDiamondEndo hL u) ≫ EllObj.yOneι specC L).zero_total
            (EllObj.universalTatePoint specC) =
          Wz.toEllipticCurveGeomPointsMulEquiv.symm (.ofAdd ((u : ZMod L).val • Pz)) := by
        rw [pointsPullback_yOneι_comp (by omega), algDiamondEndo_spec hL u, map_pow,
          pointsPullback_yOnePoint (by omega), hkz]
        refine Wz.toEllipticCurveGeomPointsMulEquiv.injective (Multiplicative.toAdd.injective ?_)
        rw [map_pow, toAdd_pow, MulEquiv.apply_symm_apply, toAdd_ofAdd,
          toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection]
      have hord_uPz : addOrderOf ((u : ZMod L).val • Pz) = L := by
        have h1 := isOfNaiveExactOrder_pow_unit hord_sec u
        rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
          ← orderOf_injective Wz.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
            Wz.toEllipticCurveGeomPointsMulEquiv.injective, map_pow,
          show Wz.toEllipticCurveGeomPointsMulEquiv.toMonoidHom (affineSection Wz _) = .ofAdd Pz
            from Multiplicative.toAdd.injective
              (toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection Wz
                (nonsingular_tateNormalForm_zero _ hb)),
          ← ofAdd_nsmul, orderOf_ofAdd_eq_addOrderOf] at h1
        exact h1
      have hAB_u := algHomOfSpec_yOne_field_universalA_B (by omega) Wz ((u : ZMod L).val • Pz)
        hord_uPz (kz ≫ algDiamondEndo hL u) hcomp_pb
      have halg_comp : algHomOfSpec (y1CoordRing_algebraMap_eq L) (kz ≫ algDiamondEndo hL u).base
            (kz ≫ algDiamondEndo hL u).base_structureMap =
          ((evalRegAt pt).comp φr).comp (algDiamondCoordAut hL u).toAlgHom := by
        ext y; rw [hφz_eq]
        change (((algDiamondEndo hL u).base.appTop ≫ kz.base.appTop) ≫
          (Scheme.ΓSpecIso (.of ℂ)).hom) y = _; simp [algHomOfSpec, algDiamondCoordAut]
      have hcoeff_u : PointedWeierstrassCurve.tateNormalFormCoeffs ⟨Wz, (u : ZMod L).val • Pz⟩ =
          PointedWeierstrassCurve.tateNormalFormCoeffs
            ⟨z.periodPair.weierstrassCurve,
              (u : ZMod L).val • z.periodPair.weierstrassPoint (1 / (L : ℂ))⟩ := by
        obtain ⟨hb0, hsm⟩ := tateVarChange_smul_pointed (L := L) (by omega) z
        have hC := tateVarChange_smul_curve (L := L) (by omega) z
        have hsm_pt : (tateVarChange (L := L) (by omega) z) •
            (⟨z.periodPair.weierstrassCurve,
              (u : ZMod L).val • z.periodPair.weierstrassPoint (1 / (L : ℂ))⟩ :
              PointedWeierstrassCurve ℂ) = ⟨Wz, (u : ZMod L).val • Pz⟩ := by
          have hP1 : Pz = Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hC)
              ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve
                (tateVarChange (L := L) (by omega) z)).symm
                  (z.periodPair.weierstrassPoint (1 / (L : ℂ)))) := by
            conv_lhs at hsm => rw [UpperHalfPlane.pointedWeierstrassCurve_def]
            rw [PointedWeierstrassCurve.tateNormalForm_def] at hsm
            exact (show ∀ {X Y : PointedWeierstrassCurve ℂ} (h : X = Y),
              Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
                (congrArg PointedWeierstrassCurve.curve h)) X.point = Y.point from
              by rintro X _ rfl; rfl) hsm |>.symm
          have hnsmul : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (R : E₁.toAffine.Point),
              Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
                ((u : ZMod L).val • R) = (u : ZMod L).val • Equiv.cast
                (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) R := by
            rintro E _ rfl R; rfl
          refine (show ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) {P₁ : E₁.toAffine.Point}
            {P₂ : E₂.toAffine.Point},
            Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) P₁ = P₂ →
            (⟨E₁, P₁⟩ : PointedWeierstrassCurve ℂ) = ⟨E₂, P₂⟩ from by rintro E _ rfl P _ rfl; rfl)
            hC ?_
          change Equiv.cast _ ((Affine.Point.equivVariableChange _ _).symm
            ((u : ZMod L).val • _)) = _
          rw [← Affine.Point.coe_addEquivVariableChange_symm, map_nsmul,
            Affine.Point.coe_addEquivVariableChange_symm, hnsmul hC, ← hP1]
        rw [← hsm_pt, PointedWeierstrassCurve.tateNormalFormCoeffs_smul]
      have hval_u (y : Y1CoordRing L) :
          y1CoordRingToMeromorphicX1 hL (algDiamondCoordAut hL u y) pt =
          (evalRegAt pt (φr (algDiamondCoordAut hL u y)) : OnePoint ℂ) := by
        rw [coe_evalRegAt]
        exact (congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ]
          RiemannSurface.MeromorphicFunction (X1 L) ↦ ρ (algDiamondCoordAut hL u y) pt) hval).symm
      refine ⟨?_, ?_⟩
      · rw [hval_u (y1UniversalA L), analyticDiamondAut_tateA_ofQuotient_mk hL u z]; congr 1
        have h := congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ] ℂ ↦ ρ (y1UniversalA L)) halg_comp
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h
        rw [← h, hAB_u.1, congrArg Prod.fst hcoeff_u]
      · rw [hval_u (y1UniversalB L), analyticDiamondAut_tateB_ofQuotient_mk hL u z]; congr 1
        have h := congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ] ℂ ↦ ρ (y1UniversalB L)) halg_comp
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h
        rw [← h, hAB_u.2, congrArg Prod.snd hcoeff_u]
    apply y1CoordRing_algHom_ext
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, y1CoordRingToMeromorphicX1_universalA]
      exact Subgroup.CompactifiedQuotient.meromorphicFunction_ext
        (Γ := (Gamma1 L).map sl2zToPSL2R) fun z ↦ (hpt z).1
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, y1CoordRingToMeromorphicX1_universalB]
      exact Subgroup.CompactifiedQuotient.meromorphicFunction_ext
        (Γ := (Gamma1 L).map sl2zToPSL2R) fun z ↦ (hpt z).2
  exact congrArg (fun ρ : Y1CoordRing L →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1 L) ↦ ρ x) heq

/-- **Algebraic-analytic diamond equivariance on `Y₁(L)`**: the function-field comparison
isomorphism `y1FunctionFieldEquivMeromorphicX1 hL` intertwines `algDiamondAut hL u` with
`ModularCurveHecke.analyticDiamondAut hL u`. -/
theorem y1FunctionFieldEquivMeromorphicX1_algDiamondAut {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing L) := isDomain_y1CoordRing hL
    ∀ x : FractionRing (Y1CoordRing L),
      y1FunctionFieldEquivMeromorphicX1 hL (algDiamondAut hL u x) =
        analyticDiamondAut hL u (y1FunctionFieldEquivMeromorphicX1 hL x) := by
  intro _
  have heq : (y1FunctionFieldEquivMeromorphicX1 hL).toAlgHom.comp (algDiamondAut hL u).toAlgHom =
      (analyticDiamondAut hL u).toAlgHom.comp (y1FunctionFieldEquivMeromorphicX1 hL).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (Y1CoordRing L))
    refine AlgHom.ext fun x ↦ ?_
    change y1FunctionFieldEquivMeromorphicX1 hL (algDiamondAut hL u (algebraMap _ _ x)) =
      analyticDiamondAut hL u (y1FunctionFieldEquivMeromorphicX1 hL (algebraMap _ _ x))
    rw [algDiamondAut_algebraMap, y1FunctionFieldEquivMeromorphicX1_algebraMap,
      y1FunctionFieldEquivMeromorphicX1_algebraMap, y1CoordRingToMeromorphicX1_algDiamondCoordAut]
  exact fun x ↦ congrArg (fun ρ : FractionRing (Y1CoordRing L) →ₐ[ℂ]
    RiemannSurface.MeromorphicFunction (X1 L) ↦ ρ x) heq

end YOneComparison

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
