/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.VectorBundle.Endomorphism.FixedLocus.Basic
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic

import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Infinitesimal Fixed-Point Differentials and Multiplicity-One Criteria

At a fixed point `x` of a scheme endomorphism `f : X ⟶ X`, the stalk pullback induces a local ring
endomorphism `f.fixedStalkEnd hx : 𝒪_{X, x} →+* 𝒪_{X, x}` whose difference ideal equals the kernel
of `f.fixedLocusι.stalkMap z`. At a `k`-rational fixed point `p : Spec (.of k) ⟶ X`, `fixedStalkEnd`
acts as the identity on the residue field and induces contravariant cotangent and covariant Zariski
tangent differentials `f.cotangentEnd` and `f.tangentEnd`. Over `Spec (.of k)`, this module
establishes the canonical `k`-linear identifications
`ZariskiCotangentSpace f.fixedLocus z ≃ₗ[k] coker(1 - df*_x)` and
`ZariskiTangentSpace f.fixedLocus z ≃ₗ[k] ker(1 - df_x)` together with the three-way unramified
multiplicity-one `TFAE` criterion `Scheme.Hom.fixedLocus_unramified_tfae`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicGeometry.FixedLocus.instIsScalarTowerZariskiCotangentSpace`: scoped scalar tower
  compatibility on `ZariskiCotangentSpace X x` over `Spec (.of k)`.
* `AlgebraicGeometry.Scheme.Hom.fixedStalkEnd`: the local ring endomorphism `f^♯_x` on `𝒪_{X, x}`
  at `hx : f x = x`.
* `AlgebraicGeometry.Scheme.Hom.cotangentEnd`: the contravariant `κ(x)`-linear cotangent
  differential `df*_x` at a `k`-rational fixed point `p`.
* `AlgebraicGeometry.Scheme.Hom.tangentEnd`: the covariant `κ(x)`-linear Zariski tangent
  differential `df_x := (df*_x)^∨` at a `k`-rational fixed point `p`.
* `AlgebraicGeometry.Scheme.Hom.fixedLocusCotangentLinearEquiv`: canonical `k`-linear equivalence
  `ZariskiCotangentSpace f.fixedLocus z ≃ₗ[k] coker(1 - df*_x)`.
* `AlgebraicGeometry.Scheme.Hom.fixedLocusTangentLinearEquiv`: canonical `k`-linear equivalence
  `ZariskiTangentSpace f.fixedLocus z ≃ₗ[k] ker(1 - df_x)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.fixedStalkEnd_id`,
  `AlgebraicGeometry.Scheme.Hom.fixedStalkEnd_comp`,
  `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_fixedLocusι`,
  `AlgebraicGeometry.Scheme.Hom.residueField_map_fixedStalkEnd_eq_id`: functoriality of
  `fixedStalkEnd`, difference-ideal identification of `ker (f.fixedLocusι.stalkMap z)`, and
  residue-field triviality at a `k`-rational fixed point.
* `AlgebraicGeometry.Scheme.Hom.cotangentEnd_id`,
  `AlgebraicGeometry.Scheme.Hom.cotangentEnd_comp`,
  `AlgebraicGeometry.Scheme.Hom.tangentEnd_id`,
  `AlgebraicGeometry.Scheme.Hom.tangentEnd_comp`,
  `AlgebraicGeometry.Scheme.Hom.cotangentEnd_smul_base`: functoriality and `k`-linearity laws of
  cotangent and Zariski tangent differentials.
* `AlgebraicGeometry.Scheme.Hom.surjective_one_sub_cotangentEnd_iff_bijective`,
  `AlgebraicGeometry.Scheme.Hom.maximalIdeal_fixedLocus_stalk_eq_bot_iff_isField`,
  `AlgebraicGeometry.Scheme.Hom.surjective_one_sub_cotangentEnd_iff_ker_tangentEnd_eq_bot`,
  `AlgebraicGeometry.Scheme.Hom.surjective_one_sub_cotangentEnd_iff_maximalIdeal_eq_bot`,
  `AlgebraicGeometry.Scheme.Hom.ker_one_sub_tangentEnd_eq_bot_iff_maximalIdeal_eq_bot`,
  `AlgebraicGeometry.Scheme.Hom.fixedLocus_unramified_tfae`: multiplicity-one criteria and the
  three-way unramified `TFAE` equivalence under `LocallyOfFiniteType`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977,
  `doi:10.1007/978-1-4757-3849-0`, ISBN 978-0-387-90244-9.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Quatrième partie*, Publ. Math. IHÉS **32** (1967),
  `doi:10.1007/bf02732123`.
* W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998,
  `doi:10.1007/978-1-4612-1700-8`, ISBN 978-0-387-98549-7.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics **6**,
  Oxford University Press, 2002, `doi:10.1093/oso/9780198502845.001.0001`,
  ISBN 978-0-19-850284-5.

## Tags

scheme endomorphism, fixed locus, Zariski tangent space, Zariski cotangent space, unramified
morphism, multiplicity one
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

/-! ### Infinitesimal cotangent & tangent differentials and multiplicity-one criterion -/

namespace AlgebraicGeometry

section LocalCotangentHelpers

open IsLocalRing

private def cotangentSpaceAddHom {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁]
    [CommRing R₂] [IsLocalRing R₂] (f : R₁ →+* R₂) [IsLocalHom f] :
    CotangentSpace R₁ →+ CotangentSpace R₂ :=
  (Ideal.mapCotangent (maximalIdeal R₁) (maximalIdeal R₂) f.toIntAlgHom
    fun x hx ↦ map_nonunit f x hx).toAddMonoidHom

private def localCotangentSpaceEnd {R : Type*} [CommRing R] [IsLocalRing R]
    (θ : R →+* R) [IsLocalHom θ] (hres : ResidueField.map θ = RingHom.id (ResidueField R)) :
    Module.End (ResidueField R) (CotangentSpace R) where
  toFun := cotangentSpaceAddHom θ
  map_add' := map_add _
  map_smul' c ω := by
    obtain ⟨m, rfl⟩ := (maximalIdeal R).toCotangent_surjective ω
    obtain ⟨r, rfl⟩ := residue_surjective c
    rw [RingHom.id_apply, ← ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul, ← map_smul]
    have hsmul : cotangentSpaceAddHom θ ((maximalIdeal R).toCotangent (r • m)) =
        residue R (θ r) • (maximalIdeal R).toCotangent ⟨θ m.1, map_nonunit θ m.1 m.2⟩ := by
      rw [← ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul, ← map_smul]
      exact congrArg (maximalIdeal R).toCotangent (Subtype.ext (map_mul θ r m.1))
    exact hsmul.trans (by
      rw [← ResidueField.map_residue, hres, RingHom.id_apply, ResidueField.algebraMap_eq]; rfl)

private lemma ker_le_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [Nontrivial S] (φ : R →+* S) : RingHom.ker φ ≤ maximalIdeal R := fun u hu ↦ by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  obtain ⟨v, hv⟩ := hunit.map φ
  have h1 := v.inv_val
  rw [hv.trans hu, mul_zero] at h1
  exact zero_ne_one h1

private def surjectiveLocalCotangentLinearEquiv {k R S : Type*} [CommRing k]
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra k R] [Algebra k S] [IsScalarTower k (ResidueField R) (CotangentSpace R)]
    (π : R →ₐ[k] S) (hsurj : Function.Surjective π)
    {M : Submodule (ResidueField R) (CotangentSpace R)}
    (hker : Submodule.map (R := R) (maximalIdeal R).toCotangent
        (Submodule.comap (maximalIdeal R).subtype (RingHom.ker π.toRingHom)) =
          M.restrictScalars R) :
    (CotangentSpace R ⧸ M) ≃ₗ[k] CotangentSpace S := by
  let _ : Algebra R S := π.toRingHom.toAlgebra
  have hmax : (maximalIdeal S).comap (algebraMap R S) =
      RingHom.ker (algebraMap R S) ⊔ maximalIdeal R := by
    change (maximalIdeal S).comap π.toRingHom = RingHom.ker π.toRingHom ⊔ maximalIdeal R
    rw [← map_maximalIdeal_of_surjective π.toRingHom hsurj,
      Ideal.comap_map_of_surjective' π.toRingHom hsurj, sup_comm]
  have hle : maximalIdeal R ≤ (maximalIdeal S).comap π := le_of_le_of_eq le_sup_right hmax.symm
  let fCotK : CotangentSpace R →ₗ[k] CotangentSpace S :=
    Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) π hle
  let fCotR : CotangentSpace R →ₗ[R] CotangentSpace S :=
    Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) (Algebra.ofId R S) hle
  have hcoe : (fCotK : CotangentSpace R → CotangentSpace S) = fCotR := by
    ext ω
    obtain ⟨m, rfl⟩ := (maximalIdeal R).toCotangent_surjective ω
    rfl
  have hfCot_surj : Function.Surjective fCotK := by
    rw [hcoe]
    exact Ideal.mapCotangent_surjective_of_comap_eq hsurj hmax
  have hfCot_ker : LinearMap.ker fCotK = M.restrictScalars k := by
    ext ω
    change fCotK ω = 0 ↔ ω ∈ M
    rw [hcoe]
    change ω ∈ LinearMap.ker fCotR ↔ ω ∈ M.restrictScalars R
    rw [Ideal.mapCotangent_ker_of_surjective hsurj hmax]
    have hinf : RingHom.ker (algebraMap R S) ⊓ maximalIdeal R = RingHom.ker π.toRingHom :=
      inf_of_le_left (ker_le_maximalIdeal π.toRingHom)
    rw [hinf, hker]
  exact (Submodule.Quotient.restrictScalarsEquiv k M).symm.trans
    ((Submodule.quotEquivOfEq _ _ hfCot_ker.symm).trans
      (fCotK.quotKerEquivOfSurjective hfCot_surj))

private def dualCokerEquivKerTranspose {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L : Module.End K V) :
    Module.Dual K (V ⧸ LinearMap.range ((1 : Module.End K V) - L)) ≃ₗ[K]
      LinearMap.ker ((1 : Module.End K (Module.Dual K V)) - Module.Dual.transpose L) := by
  have h1 : (LinearMap.range ((1 : Module.End K V) - L)).dualAnnihilator =
      LinearMap.ker (Module.Dual.transpose ((1 : Module.End K V) - L)) := by
    ext φ
    rw [Submodule.mem_dualAnnihilator, LinearMap.mem_ker]
    exact ⟨fun h ↦ LinearMap.ext fun v ↦ h _ ⟨v, rfl⟩,
      by rintro h _ ⟨v, rfl⟩; exact LinearMap.congr_fun h v⟩
  have h2 : Module.Dual.transpose ((1 : Module.End K V) - L) = 1 - Module.Dual.transpose L := by
    rw [map_sub]; rfl
  exact (Submodule.dualQuotEquivDualAnnihilator _).trans
    (LinearEquiv.ofEq _ _ (h1.trans (congrArg LinearMap.ker h2)))

end LocalCotangentHelpers

namespace FixedLocus

/-- Scalar tower compatibility on `ZariskiCotangentSpace X x` over `Spec (.of k)`. -/
scoped instance instIsScalarTowerZariskiCotangentSpace
    {k : Type u} [CommRing k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (x : X) :
    IsScalarTower k (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (ZariskiCotangentSpace X x) :=
  IsScalarTower.to₁₃₄ k (X.presheaf.stalk x)
    (IsLocalRing.ResidueField (X.presheaf.stalk x)) (ZariskiCotangentSpace X x)

end FixedLocus

open scoped FixedLocus

namespace Scheme.Hom

section InfinitesimalDifferentials

variable {X : Scheme.{u}}

private lemma stalkCongr_symm_comp {a b : X} (hab : a = b) :
    (X.presheaf.stalkCongr (.of_eq hab.symm)).hom ≫ (X.presheaf.stalkCongr (.of_eq hab)).hom =
      𝟙 (X.presheaf.stalk b) := by
  subst hab
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]

private lemma specMap_stalkCongr_fromSpecStalk {a b : X} (hab : a = b) :
    Spec.map (X.presheaf.stalkCongr (.of_eq hab.symm)).hom ≫ X.fromSpecStalk b =
      X.fromSpecStalk a := by
  subst hab
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Spec.map_id, Category.id_comp]

/-- The local ring endomorphism `f^♯_x : 𝒪_{X, x} →+* 𝒪_{X, x}` at `hx : f x = x`. -/
def fixedStalkEnd (f : X ⟶ X) {x : X} (hx : f x = x) :
    X.presheaf.stalk x →+* X.presheaf.stalk x :=
  ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x).hom

/-- Definitional equation unfolding `f.fixedStalkEnd hx` via `stalkCongr` and `stalkMap`. -/
theorem fixedStalkEnd_def (f : X ⟶ X) {x : X} (hx : f x = x) : f.fixedStalkEnd hx =
    ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x).hom := by rfl

/-- The local stalk endomorphism `f.fixedStalkEnd hx` is a local ring homomorphism. -/
instance instIsLocalHomFixedStalkEnd (f : X ⟶ X) {x : X} (hx : f x = x) :
    IsLocalHom (f.fixedStalkEnd hx) := by
  have : IsLocalHom ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom).hom :=
    IsLocalHom.of_surjective _
      (X.presheaf.stalkCongr (.of_eq hx.symm)).commRingCatIsoToRingEquiv.surjective
  exact RingHom.isLocalHom_comp (f.stalkMap x).hom _

private lemma stalkCongr_stalkMap_eq_id {g : X ⟶ X} (hg : g = 𝟙 X) (x : X) (hx : g x = x) :
    (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ g.stalkMap x = 𝟙 (X.presheaf.stalk x) := by
  subst hg
  exact (congrArg₂ CategoryStruct.comp (TopCat.Presheaf.stalkSpecializes_refl X.presheaf x)
    (Scheme.Hom.stalkMap_id X x)).trans (Category.id_comp _)

/-- The stalk endomorphism induced by `𝟙 X` at any point `x : X` is `RingHom.id`. -/
@[simp, grind =] theorem fixedStalkEnd_id (x : X) :
    fixedStalkEnd (𝟙 X) (rfl : (𝟙 X : X ⟶ X) x = x) = RingHom.id (X.presheaf.stalk x) :=
  RingHom.ext fun u ↦ ConcreteCategory.congr_hom (stalkCongr_stalkMap_eq_id rfl x rfl) u

private lemma stalkCongr_stalkMap_comp_eq {f g fg : X ⟶ X} (hfg_eq : fg = f ≫ g)
    (x y z : X) (hy : f x = y) (hz : g y = z) (hxz : fg x = z) :
    (X.presheaf.stalkCongr (.of_eq hxz.symm)).hom ≫ fg.stalkMap x =
      ((X.presheaf.stalkCongr (.of_eq hz.symm)).hom ≫ g.stalkMap y) ≫
        ((X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ f.stalkMap x) := by
  subst hfg_eq hy hz
  have hu : ((X.presheaf.stalkCongr (.of_eq hxz.symm)).hom :
      X.presheaf.stalk (g (f x)) ⟶ X.presheaf.stalk (g (f x))) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl X.presheaf (g (f x))
  have hv : ((X.presheaf.stalkCongr (.of_eq rfl)).hom :
      X.presheaf.stalk (g (f x)) ⟶ X.presheaf.stalk (g (f x))) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl X.presheaf (g (f x))
  have hw : ((X.presheaf.stalkCongr (.of_eq rfl)).hom :
      X.presheaf.stalk (f x) ⟶ X.presheaf.stalk (f x)) = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl X.presheaf (f x)
  exact (congrArg₂ CategoryStruct.comp hu (Scheme.Hom.stalkMap_comp f g x)).trans <|
    (Category.id_comp _).trans <| (by rw [Category.id_comp, Category.id_comp] :
      g.stalkMap (f x) ≫ f.stalkMap x = (𝟙 _ ≫ g.stalkMap (f x)) ≫ 𝟙 _ ≫ f.stalkMap x).trans <|
      congrArg₂ CategoryStruct.comp (congrArg (· ≫ g.stalkMap (f x)) hv.symm)
        (congrArg (· ≫ f.stalkMap x) hw.symm)

/-- Contravariant functoriality of `fixedStalkEnd` for endomorphisms fixing `x : X`. -/
@[simp] theorem fixedStalkEnd_comp (f g : X ⟶ X) {x : X} (hf : f x = x) (hg : g x = x)
    (hfg : (f ≫ g) x = x) :
    (f ≫ g).fixedStalkEnd hfg = (f.fixedStalkEnd hf).comp (g.fixedStalkEnd hg) :=
  RingHom.ext fun u ↦
    ConcreteCategory.congr_hom (stalkCongr_stalkMap_comp_eq rfl x x x hf hg hfg) u

/-- At `z : f.fixedLocus`, `ker (f.fixedLocusι.stalkMap z)` is the stalk `diffIdeal`. -/
theorem ker_stalkMap_fixedLocusι (f : X ⟶ X) (z : f.fixedLocus) :
    RingHom.ker (f.fixedLocusι.stalkMap z).hom =
      (f.fixedStalkEnd (f.fixedLocusι_apply_fixed z)).diffIdeal := by
  -- Step 1: Inclusion `I_{f^♯_x} ≤ ker (ι_f)^♯_z` from `ι_f ≫ f = ι_f`.
  let ι := f.fixedLocusι
  let x := ι z
  have hx := f.fixedLocusι_apply_fixed z
  let θ := f.fixedStalkEnd hx
  let J := θ.diffIdeal
  have hle : J ≤ RingHom.ker (ι.stalkMap z).hom := by
    apply (θ.comp_eq_iff_diffIdeal_le_ker (ι.stalkMap z).hom).mp
    have hst : f.stalkMap (ι z) ≫ ι.stalkMap z =
        (X.presheaf.stalkCongr (.of_eq hx)).hom ≫ ι.stalkMap z :=
      (Scheme.Hom.stalkMap_comp ι f z).symm.trans
        (Scheme.Hom.stalkMap_congr_hom (ι ≫ f) ι f.fixedLocusι_comp z)
    have hst' : ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x) ≫ ι.stalkMap z =
        ι.stalkMap z := by
      rw [Category.assoc, hst, ← Category.assoc, stalkCongr_symm_comp hx, Category.id_comp]
    exact RingHom.ext fun u ↦ ConcreteCategory.congr_hom hst' u
  refine le_antisymm ?_ hle
  -- Step 2: Factor `Spec (𝒪_{X,x} ⧸ J) ⟶ X` through `f.fixedLocus` via `fixedLocusLift`.
  have : Nontrivial (X.presheaf.stalk x ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr <|
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (hle.trans (ker_le_maximalIdeal _))
  let _ : IsLocalRing (X.presheaf.stalk x ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let q : X.presheaf.stalk x ⟶ .of (X.presheaf.stalk x ⧸ J) :=
    CommRingCat.ofHom (Ideal.Quotient.mk J)
  let g : Spec (.of (X.presheaf.stalk x ⧸ J)) ⟶ X := Spec.map q ≫ X.fromSpecStalk x
  have hgf : g ≫ f = g := by
    have hθ : (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x =
        CommRingCat.ofHom θ := CommRingCat.hom_ext (f.fixedStalkEnd_def hx).symm
    have hfrom : X.fromSpecStalk x ≫ f = Spec.map (CommRingCat.ofHom θ) ≫ X.fromSpecStalk x := by
      rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← specMap_stalkCongr_fromSpecStalk hx,
        ← Category.assoc, ← Spec.map_comp, hθ]
    have hqθ : CommRingCat.ofHom θ ≫ q = q := by
      ext u; exact RingHom.congr_fun θ.quotientMk_diffIdeal_comp u
    rw [Category.assoc, hfrom, ← Category.assoc, ← Spec.map_comp, hqθ]
  let l : Spec (.of (X.presheaf.stalk x ⧸ J)) ⟶ f.fixedLocus := f.fixedLocusLift g hgf
  have hlι : l ≫ ι = g := f.fixedLocusLift_ι g hgf
  let pt : Spec (.of (X.presheaf.stalk x ⧸ J)) :=
    IsLocalRing.closedPoint (X.presheaf.stalk x ⧸ J)
  have hgpt : g pt = x := by
    change (Spec.map q ≫ X.fromSpecStalk x) pt = x
    rw [Scheme.Hom.comp_apply, Spec_closedPoint (f := q), Scheme.fromSpecStalk_closedPoint]
  have hlpt : l pt = z := ι.isEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hlι, hgpt])
  -- Step 3: Evaluate on germs at `x` to conclude any element of `ker (ι.stalkMap z)` lies in `J`.
  intro u hu
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q u = 0
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq u
  have hgptU : g pt ∈ U := hgpt.symm ▸ hxU
  have h1 : q (X.presheaf.germ U x hxU a) =
      Scheme.stalkClosedPointTo g (X.presheaf.germ U (g pt) hgptU a) :=
    (ConcreteCategory.congr_hom
      (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk q U hgptU) a).symm
  have h2 : ∀ (m : Spec (.of (X.presheaf.stalk x ⧸ J)) ⟶ X) (hm : m = l ≫ ι) (hmU : m _ ∈ U),
      Scheme.stalkClosedPointTo m (X.presheaf.germ U (m _) hmU a) =
        Scheme.stalkClosedPointTo l (ι.stalkMap (l pt) (X.presheaf.germ U (ι (l pt)) (by
          change (l ≫ ι) pt ∈ U; rwa [← hm]) a)) := by
    rintro _ rfl _; rw [Scheme.stalkClosedPointTo_comp]; rfl
  have h3 : ∀ (w : f.fixedLocus) (hw : w = z) (hwU : ι w ∈ U),
      ι.stalkMap w (X.presheaf.germ U (ι w) hwU a) =
        (f.fixedLocus.presheaf.stalkCongr (.of_eq hw.symm)).hom
          (ι.stalkMap z (X.presheaf.germ U x hxU a)) := by
    rintro _ rfl _; rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      CategoryTheory.id_apply]
  have hu' : ι.stalkMap z (X.presheaf.germ U x hxU a) = 0 := hu
  rw [h1, h2 g hlι.symm hgptU, h3 (l pt) hlpt _, hu', map_zero, map_zero]

/-- A morphism `p : S ⟶ X` with `p ≫ f = p` maps every point of `S` to a fixed point of `f`. -/
theorem fixedPoint_of_comp_eq {S : Scheme.{u}} (f : X ⟶ X) {p : S ⟶ X} (hfp : p ≫ f = p)
    (s : S) : f (p s) = p s := by rw [← Scheme.Hom.comp_apply, hfp]

/-- At a `k`-rational fixed point `p`, `ResidueField.map` of `f.fixedStalkEnd` is `id`. -/
theorem residueField_map_fixedStalkEnd_eq_id (f : X ⟶ X) {k : Type u} [Field k]
    {π : X ⟶ Spec (.of k)} {p : Spec (.of k) ⟶ X}
    (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    IsLocalRing.ResidueField.map
        (f.fixedStalkEnd (f.fixedPoint_of_comp_eq hfp (IsLocalRing.closedPoint k))) =
      RingHom.id _ := by
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  ext z
  apply (residueFieldRingEquivOfSection hp).injective
  rw [RingHom.id_apply, residueFieldRingEquivOfSection_apply, residueFieldRingEquivOfSection_apply]
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
  rw [IsLocalRing.ResidueField.map_residue]
  have h1 := ConcreteCategory.congr_hom (X.residue_descResidueField (Scheme.stalkClosedPointTo p))
    (f.fixedStalkEnd (f.fixedPoint_of_comp_eq hfp pt) r)
  have h2 := ConcreteCategory.congr_hom (X.residue_descResidueField (Scheme.stalkClosedPointTo p)) r
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hcomp : ((X.presheaf.stalkCongr (.of_eq (f.fixedPoint_of_comp_eq hfp pt).symm)).hom ≫
      f.stalkMap (p pt)) ≫ Scheme.stalkClosedPointTo p = Scheme.stalkClosedPointTo p := by
    rw [Category.assoc, ← Scheme.stalkClosedPointTo_comp p f]
    have key : ∀ (q : Spec (.of k) ⟶ X) (hq : q = p),
        (X.presheaf.stalkCongr (.of_eq (congrArg (fun g : Spec (.of k) ⟶ X ↦ g pt) hq.symm))).hom ≫
          Scheme.stalkClosedPointTo q = Scheme.stalkClosedPointTo p := by
      rintro _ rfl
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
    exact key (p ≫ f) hfp
  exact ConcreteCategory.congr_hom hcomp r

/-- Cotangent differential `df*_x` of `f : X ⟶ X` at a `k`-rational fixed point `p`. -/
def cotangentEnd (f : X ⟶ X) {k : Type u} [Field k] {π : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    Module.End (IsLocalRing.ResidueField (X.presheaf.stalk (p (IsLocalRing.closedPoint k))))
      (ZariskiCotangentSpace X (p (IsLocalRing.closedPoint k))) :=
  localCotangentSpaceEnd (f.fixedStalkEnd (f.fixedPoint_of_comp_eq hfp (IsLocalRing.closedPoint k)))
    (f.residueField_map_fixedStalkEnd_eq_id hp hfp)

/-- Action of `f.cotangentEnd hp hfp` on the cotangent class of an element of the maximal ideal. -/
@[simp, grind =] theorem cotangentEnd_toCotangent (f : X ⟶ X) {k : Type u} [Field k]
    {π : X ⟶ Spec (.of k)} {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (hfp : p ≫ f = p)
    (m : IsLocalRing.maximalIdeal (X.presheaf.stalk (p (IsLocalRing.closedPoint k)))) :
    f.cotangentEnd hp hfp ((IsLocalRing.maximalIdeal _).toCotangent m) =
      (IsLocalRing.maximalIdeal _).toCotangent
        ⟨f.fixedStalkEnd (f.fixedPoint_of_comp_eq hfp (IsLocalRing.closedPoint k)) m.1,
          map_nonunit _ m.1 m.2⟩ := by rfl

/-- The dual Zariski tangent differential `df_x := (df*_x)^∨` of `f : X ⟶ X` at `p`. -/
def tangentEnd (f : X ⟶ X) {k : Type u} [Field k] {π : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    Module.End (IsLocalRing.ResidueField (X.presheaf.stalk (p (IsLocalRing.closedPoint k))))
      (ZariskiTangentSpace X (p (IsLocalRing.closedPoint k))) :=
  Module.Dual.transpose (f.cotangentEnd hp hfp)

/-- Definitional equation expressing `f.tangentEnd` as the dual transpose of `f.cotangentEnd`. -/
theorem tangentEnd_def (f : X ⟶ X) {k : Type u} [Field k] {π : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    f.tangentEnd hp hfp = Module.Dual.transpose (f.cotangentEnd hp hfp) := by rfl

/-- Pairing formula evaluating `f.tangentEnd hp hfp v` on a cotangent vector `ω`. -/
@[simp, grind =] theorem tangentEnd_apply_apply (f : X ⟶ X) {k : Type u} [Field k]
    {π : X ⟶ Spec (.of k)} {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (hfp : p ≫ f = p) (v : ZariskiTangentSpace X (p (IsLocalRing.closedPoint k)))
    (ω : ZariskiCotangentSpace X (p (IsLocalRing.closedPoint k))) :
    f.tangentEnd hp hfp v ω = v (f.cotangentEnd hp hfp ω) := by rfl

/-- Identity functoriality of `cotangentEnd`: `cotangentEnd (𝟙 X) hp _ = 1`. -/
@[simp, grind =] theorem cotangentEnd_id {k : Type u} [Field k] {π : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) :
    cotangentEnd (𝟙 X) hp (Category.comp_id p) = 1 := by
  ext ω
  obtain ⟨m, rfl⟩ := (IsLocalRing.maximalIdeal _).toCotangent_surjective ω
  rw [cotangentEnd_toCotangent, one_apply_eq_self]
  have hid : fixedStalkEnd (𝟙 X)
      (fixedPoint_of_comp_eq (𝟙 X) (Category.comp_id p) (IsLocalRing.closedPoint k)) =
      RingHom.id _ := fixedStalkEnd_id _
  exact congrArg _ (Subtype.ext (by simp [hid]))

/-- Contravariant functoriality of `cotangentEnd`: `d(f ≫ g)*_x = df*_x ∘ dg*_x`. -/
@[simp] theorem cotangentEnd_comp (f g : X ⟶ X) {k : Type u} [Field k] {π : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) (hf : p ≫ f = p) (hg : p ≫ g = p) :
    cotangentEnd (f ≫ g) hp (by rw [← Category.assoc, hf, hg]) =
      (f.cotangentEnd hp hf).comp (g.cotangentEnd hp hg) := by
  ext ω
  obtain ⟨m, rfl⟩ := (IsLocalRing.maximalIdeal _).toCotangent_surjective ω
  rw [LinearMap.comp_apply, cotangentEnd_toCotangent, cotangentEnd_toCotangent,
    cotangentEnd_toCotangent]
  exact congrArg _ (Subtype.ext (RingHom.congr_fun (fixedStalkEnd_comp f g
    (f.fixedPoint_of_comp_eq hf _) (g.fixedPoint_of_comp_eq hg _)
    (fixedPoint_of_comp_eq (f ≫ g) (by rw [← Category.assoc, hf, hg]) _)) m.1))

/-- Identity functoriality of `tangentEnd`: `tangentEnd (𝟙 X) hp _ = 1`. -/
@[simp, grind =] theorem tangentEnd_id {k : Type u} [Field k] {π : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) :
    tangentEnd (𝟙 X) hp (Category.comp_id p) = 1 := by ext v ω; simp

/-- Covariant functoriality of `tangentEnd`: `d(f ≫ g)_x = dg_x ∘ df_x`. -/
@[simp] theorem tangentEnd_comp (f g : X ⟶ X) {k : Type u} [Field k] {π : X ⟶ Spec (.of k)}
    {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) (hf : p ≫ f = p) (hg : p ≫ g = p) :
    tangentEnd (f ≫ g) hp (by rw [← Category.assoc, hf, hg]) =
      (g.tangentEnd hp hg).comp (f.tangentEnd hp hf) := by
  ext v ω
  rw [LinearMap.comp_apply, tangentEnd_apply_apply, tangentEnd_apply_apply,
    tangentEnd_apply_apply, cotangentEnd_comp, LinearMap.comp_apply]

/-- Scalar compatibility of `cotangentEnd` with `k`-scalar multiplication over `Spec (.of k)`. -/
theorem cotangentEnd_smul_base (f : X ⟶ X) {k : Type u} [Field k] [X.Over (Spec (.of k))]
    {p : Spec (.of k) ⟶ X} (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p)
    (c : k) (ω : ZariskiCotangentSpace X (p (IsLocalRing.closedPoint k))) :
    f.cotangentEnd hp hfp (c • ω) = c • f.cotangentEnd hp hfp ω := by
  rw [← IsScalarTower.algebraMap_smul
    (IsLocalRing.ResidueField (X.presheaf.stalk (p (IsLocalRing.closedPoint k)))) c ω,
    map_smul, IsScalarTower.algebraMap_smul]

end InfinitesimalDifferentials

section InfinitesimalCriterion

variable {k : Type u} [Field k] {X : Scheme.{u}}

private def baseHomToStalk (π : X ⟶ Spec (.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  Scheme.baseRingToStalk k X x

private lemma fixedStalkEnd_baseHomToStalk (π : X ⟶ Spec (.of k)) (f : X ⟶ X) (hf : f ≫ π = π)
    {x : X} (hx : f x = x) (c : k) :
    f.fixedStalkEnd hx (baseHomToStalk π x c) = baseHomToStalk π x c := by
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  have hspec : Spec.map (CommRingCat.ofHom (baseHomToStalk π x) ≫
      (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ f.stalkMap x) =
      Spec.map (CommRingCat.ofHom (baseHomToStalk π x)) := by
    have hover : f ≫ (X ↘ Spec (.of k)) = (X ↘ Spec (.of k)) := hf
    have hfrom : Spec.map (CommRingCat.ofHom (baseHomToStalk π x)) =
        X.fromSpecStalk x ≫ (X ↘ Spec (.of k)) := (X.fromSpecStalk_comp_over (k := k) x).symm
    rw [Spec.map_comp, Spec.map_comp, hfrom, Category.assoc,
      reassoc_of% (specMap_stalkCongr_fromSpecStalk hx),
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, hover]
  exact congr($(Spec.map_injective hspec) c)

private lemma residue_comp_baseHomToStalk_eq_symm (π : X ⟶ Spec (.of k)) (p : Spec (.of k) ⟶ X)
    (hp : p ≫ π = 𝟙 (Spec (.of k))) (c : k) :
    IsLocalRing.residue (X.presheaf.stalk (p (IsLocalRing.closedPoint k)))
        (baseHomToStalk π (p (IsLocalRing.closedPoint k)) c) =
      (residueFieldRingEquivOfSection hp).symm c := by
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  apply (residueFieldRingEquivOfSection hp).injective
  rw [RingEquiv.apply_symm_apply, residueFieldRingEquivOfSection_apply]
  have hp_over : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := hp
  have hspec : Spec.map (CommRingCat.ofHom
        (algebraMap k (X.residueField (p (IsLocalRing.closedPoint k)))) ≫
      X.descResidueField (Scheme.stalkClosedPointTo p)) = Spec.map (𝟙 (CommRingCat.of k)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over,
      reassoc_of% (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k X p),
      hp_over, Spec.map_id]
  exact congr($(Spec.map_injective hspec) c)

private lemma map_ker_stalkMap_toCotangent_eq_range {π : X ⟶ Spec (.of k)} (f : X ⟶ X)
    (hf : f ≫ π = π) {p : Spec (.of k) ⟶ X} (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    let z : f.fixedLocus := f.fixedLocusLift p hfp (IsLocalRing.closedPoint k)
    let x : X := p (IsLocalRing.closedPoint k)
    let hzx : f.fixedLocusι z = x := by
      change (f.fixedLocusLift p hfp ≫ f.fixedLocusι) (IsLocalRing.closedPoint k) = _
      rw [f.fixedLocusLift_ι]
    let πz : X.presheaf.stalk x →+* f.fixedLocus.presheaf.stalk z :=
      ((X.presheaf.stalkCongr (.of_eq hzx.symm)).hom ≫ f.fixedLocusι.stalkMap z).hom
    Submodule.map (R := X.presheaf.stalk x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).toCotangent
        (Submodule.comap (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).subtype (RingHom.ker πz)) =
      (LinearMap.range ((1 : Module.End _ _) - f.cotangentEnd hp hfp)).restrictScalars
        (X.presheaf.stalk x) := by
  intro z x hzx πz
  -- Step 1: Identify `ker πz` with `(f.fixedStalkEnd _).diffIdeal ≤ maximalIdeal R`.
  have hker_πz : RingHom.ker πz =
      (f.fixedStalkEnd (f.fixedPoint_of_comp_eq hfp (IsLocalRing.closedPoint k))).diffIdeal := by
    have key : ∀ (w : X) (hw : f.fixedLocusι z = w) (hfw : f w = w),
        RingHom.ker (((X.presheaf.stalkCongr (.of_eq hw.symm)).hom ≫
          f.fixedLocusι.stalkMap z).hom) = (f.fixedStalkEnd hfw).diffIdeal := by
      rintro _ rfl hfw
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
      exact f.ker_stalkMap_fixedLocusι z
    exact key x hzx (f.fixedPoint_of_comp_eq hfp (IsLocalRing.closedPoint k))
  let R := X.presheaf.stalk x
  let α := baseHomToStalk π x
  let θ := f.fixedStalkEnd (f.fixedPoint_of_comp_eq hfp (IsLocalRing.closedPoint k))
  have hθα := fixedStalkEnd_baseHomToStalk π f hf
    (f.fixedPoint_of_comp_eq hfp (IsLocalRing.closedPoint k))
  have hdiff_le_max : Ideal.span (Set.range fun u : R ↦ θ u - u) ≤ IsLocalRing.maximalIdeal R := by
    rw [← RingHom.diffIdeal_def]; exact hker_πz ▸ ker_le_maximalIdeal πz
  -- Step 2: Show the cotangent image of `ker πz ∩ maximalIdeal R` equals `range (1 - df*_x)`.
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨y, hym⟩, hyker, rfl⟩
    have hyspan : y ∈ Ideal.span (Set.range fun u : R ↦ θ u - u) := by
      change y ∈ RingHom.ker πz at hyker; rwa [hker_πz, RingHom.diffIdeal_def] at hyker
    refine Submodule.span_induction
      (p := fun v _ ↦ ∀ (hvm : v ∈ IsLocalRing.maximalIdeal R),
        (IsLocalRing.maximalIdeal R).toCotangent ⟨v, hvm⟩ ∈
          LinearMap.range ((1 : Module.End _ _) - f.cotangentEnd hp hfp))
      (fun v hv hvm ↦ ?_)
      (fun _ ↦ by
        change (IsLocalRing.maximalIdeal R).toCotangent 0 ∈ _; rw [map_zero]; exact zero_mem _)
      (fun v₁ v₂ hv₁ hv₂ ih₁ ih₂ hvm ↦ by
        have heq : (⟨v₁ + v₂, hvm⟩ : IsLocalRing.maximalIdeal R) =
          ⟨v₁, hdiff_le_max hv₁⟩ + ⟨v₂, hdiff_le_max hv₂⟩ := rfl
        rw [heq, map_add]; exact add_mem (ih₁ _) (ih₂ _))
      (fun r v hv ih hvm ↦ by
        have heq : (⟨r • v, hvm⟩ : IsLocalRing.maximalIdeal R) = r • ⟨v, hdiff_le_max hv⟩ := rfl
        rw [heq, map_smul, ← IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField R) r]
        exact Submodule.smul_mem _ _ (ih _))
      hyspan hym
    obtain ⟨u, rfl⟩ := hv
    let c : k := residueFieldRingEquivOfSection hp (IsLocalRing.residue R u)
    have huc : u - α c ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact ((residue_comp_baseHomToStalk_eq_symm π p hp c).trans
        (RingEquiv.symm_apply_apply (residueFieldRingEquivOfSection hp) _)).symm
    let m : IsLocalRing.maximalIdeal R := ⟨-(u - α c), neg_mem huc⟩
    refine ⟨(IsLocalRing.maximalIdeal R).toCotangent m, ?_⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, cotangentEnd_toCotangent, ← map_sub]
    apply (IsLocalRing.maximalIdeal R).toCotangent_eq.mpr
    have hid : (↑(m - ⟨θ m.1, map_nonunit θ m.1 m.2⟩) : R) - (θ u - u) = 0 := by
      change (-(u - α c) - θ (-(u - α c))) - (θ u - u) = 0; rw [map_neg, map_sub, hθα c]; ring
    rw [hid]; exact Ideal.zero_mem _
  · rintro _ ⟨ω, rfl⟩
    obtain ⟨m, rfl⟩ := (IsLocalRing.maximalIdeal R).toCotangent_surjective ω
    rw [LinearMap.sub_apply, one_apply_eq_self, cotangentEnd_toCotangent, ← map_sub]
    refine ⟨m - ⟨θ m.1, map_nonunit θ m.1 m.2⟩, ?_, rfl⟩
    change m.1 - θ m.1 ∈ RingHom.ker πz
    have hneg : m.1 - θ m.1 = -(θ m.1 - m.1) := by ring
    rw [hker_πz, hneg]; exact neg_mem (θ.sub_mem_diffIdeal m.1)

/-- `k`-linear equivalence `ZariskiCotangentSpace f.fixedLocus z ≃ₗ[k] coker(1 - df*_x)`. -/
def fixedLocusCotangentLinearEquiv [X.Over (Spec (.of k))] (f : X ⟶ X)
    [f.IsOver (Spec (.of k))] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    ZariskiCotangentSpace f.fixedLocus (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k)) ≃ₗ[k]
      (ZariskiCotangentSpace X (p (IsLocalRing.closedPoint k)) ⧸
        LinearMap.range ((1 : Module.End _ _) - f.cotangentEnd hp hfp)) := by
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  let z : f.fixedLocus := f.fixedLocusLift p hfp pt
  let x : X := p pt
  have hzx : f.fixedLocusι z = x := by
    change (f.fixedLocusLift p hfp ≫ f.fixedLocusι) pt = p pt; rw [f.fixedLocusLift_ι]
  let πz : X.presheaf.stalk x →+* f.fixedLocus.presheaf.stalk z :=
    ((X.presheaf.stalkCongr (.of_eq hzx.symm)).hom ≫ f.fixedLocusι.stalkMap z).hom
  have hπz_surj : Function.Surjective πz :=
    (f.fixedLocusι.stalkMap_surjective z).comp
      (X.presheaf.stalkCongr (.of_eq hzx.symm)).commRingCatIsoToRingEquiv.surjective
  have hover_f : f ≫ (X ↘ Spec (.of k)) = (X ↘ Spec (.of k)) :=
    HomIsOver.comp_over (f := f) (S := Spec (.of k))
  let πzAlg : X.presheaf.stalk x →ₐ[k] f.fixedLocus.presheaf.stalk z :=
    { πz with
      commutes' := fun c ↦ by
        have hspec : Spec.map (CommRingCat.ofHom (algebraMap k (X.presheaf.stalk x)) ≫
            (X.presheaf.stalkCongr (.of_eq hzx.symm)).hom ≫ f.fixedLocusι.stalkMap z) =
            Spec.map (CommRingCat.ofHom (algebraMap k (f.fixedLocus.presheaf.stalk z))) := by
          rw [Spec.map_comp, Spec.map_comp, ← X.fromSpecStalk_comp_over (k := k) x,
            ← f.fixedLocus.fromSpecStalk_comp_over (k := k) z, Category.assoc,
            reassoc_of% (specMap_stalkCongr_fromSpecStalk hzx),
            Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]; rfl
        exact congr($(Spec.map_injective hspec) c) }
  exact (surjectiveLocalCotangentLinearEquiv πzAlg hπz_surj
    (map_ker_stalkMap_toCotangent_eq_range f hover_f hp hfp)).symm

/-- `fixedLocusCotangentLinearEquiv` maps cotangent classes in `Fix(f)` along the pullback
cotangent quotient of `𝒪_{X, x} ↠ 𝒪_{Fix(f), z}`. -/
@[simp] theorem fixedLocusCotangentLinearEquiv_symm_apply [X.Over (Spec (.of k))] (f : X ⟶ X)
    [f.IsOver (Spec (.of k))] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p)
    (m : IsLocalRing.maximalIdeal (X.presheaf.stalk (p (IsLocalRing.closedPoint k)))) :
    (f.fixedLocusCotangentLinearEquiv hp hfp).symm
        (Submodule.Quotient.mk ((IsLocalRing.maximalIdeal _).toCotangent m)) =
      (IsLocalRing.maximalIdeal _).toCotangent
        ⟨((X.presheaf.stalkCongr (.of_eq (show p (IsLocalRing.closedPoint k) =
            f.fixedLocusι (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k)) by
              change _ = (f.fixedLocusLift p hfp ≫ f.fixedLocusι) (IsLocalRing.closedPoint k)
              rw [f.fixedLocusLift_ι]))).hom ≫
            f.fixedLocusι.stalkMap (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k))).hom m.1,
          map_nonunit _ m.1 m.2⟩ := by
  rfl

private lemma section_equiv_algebraMap [X.Over (Spec (.of k))] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (c : k) :
    residueFieldRingEquivOfSection hp
      (algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk (p (IsLocalRing.closedPoint k))))
        c) = c := by
  change residueFieldRingEquivOfSection hp
    (IsLocalRing.residue _ (baseHomToStalk (X ↘ Spec (.of k)) _ c)) = c
  rw [residue_comp_baseHomToStalk_eq_symm _ p hp, RingEquiv.apply_symm_apply]

private def zariskiTangentDualLinearEquiv [X.Over (Spec (.of k))] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ZariskiTangentSpace X (p (IsLocalRing.closedPoint k)) ≃ₗ[k]
      Module.Dual k (ZariskiCotangentSpace X (p (IsLocalRing.closedPoint k))) where
  toFun v :=
    { toFun := fun ω ↦ residueFieldRingEquivOfSection hp (v ω)
      map_add' := fun ω₁ ω₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c ω ↦ by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul
          (IsLocalRing.ResidueField (X.presheaf.stalk (p (IsLocalRing.closedPoint k)))) c ω,
          map_smul, smul_eq_mul, map_mul, smul_eq_mul, section_equiv_algebraMap hp] }
  invFun φ :=
    { toFun := fun ω ↦ (residueFieldRingEquivOfSection hp).symm (φ ω)
      map_add' := fun ω₁ ω₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c ω ↦ by
        rw [RingHom.id_apply]
        have hc : c • ω = residueFieldRingEquivOfSection hp c • ω := by
          rw [← IsScalarTower.algebraMap_smul
            (IsLocalRing.ResidueField (X.presheaf.stalk (p (IsLocalRing.closedPoint k))))
            (residueFieldRingEquivOfSection hp c) ω,
            (residueFieldRingEquivOfSection hp).injective (section_equiv_algebraMap hp _)]
        rw [hc, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, smul_eq_mul] }
  left_inv v := LinearMap.ext fun ω ↦ RingEquiv.symm_apply_apply _ (v ω)
  right_inv φ := LinearMap.ext fun ω ↦ RingEquiv.apply_symm_apply _ (φ ω)
  map_add' v₁ v₂ := LinearMap.ext fun ω ↦ map_add (residueFieldRingEquivOfSection hp) (v₁ ω) (v₂ ω)
  map_smul' c v := LinearMap.ext fun ω ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    change residueFieldRingEquivOfSection hp (algebraMap k _ c * v ω) =
      c * residueFieldRingEquivOfSection hp (v ω)
    rw [map_mul, section_equiv_algebraMap hp]

/-- Canonical `k`-linear equivalence `ZariskiTangentSpace f.fixedLocus z ≃ₗ[k] ker(1 - df_x)`. -/
def fixedLocusTangentLinearEquiv [X.Over (Spec (.of k))] (f : X ⟶ X)
    [f.IsOver (Spec (.of k))] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    ZariskiTangentSpace f.fixedLocus (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k)) ≃ₗ[k]
      LinearMap.ker ((1 : Module.End _ _) - f.tangentEnd hp hfp) := by
  -- Step 1: Restrict scalars from `κ(x)` to `k` and lift `fixedLocus` section over `Spec (.of k)`.
  have hpLift : f.fixedLocusLift p hfp ≫ (f.fixedLocus ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    change f.fixedLocusLift p hfp ≫ f.fixedLocusι ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))
    rw [f.fixedLocusLift_ι_assoc, hp]
  let eX := zariskiTangentDualLinearEquiv hp
  let L_k : Module.End k (ZariskiCotangentSpace X (p (IsLocalRing.closedPoint k))) :=
    (f.cotangentEnd hp hfp).restrictScalars k
  let eQuotK := (Submodule.Quotient.restrictScalarsEquiv k
      (LinearMap.range ((1 : Module.End _ _) - f.cotangentEnd hp hfp))).symm.trans
      (Submodule.quotEquivOfEq _ _ (rfl :
        (LinearMap.range ((1 : Module.End _ _) - f.cotangentEnd hp hfp)).restrictScalars k =
          LinearMap.range ((1 : Module.End k _) - L_k)))
  -- Step 2: Identify `ker(1 - (L_k)^∨)` with `ker(1 - df_x)` via the section equivalence.
  let eKer : LinearMap.ker ((1 : Module.End k _) - Module.Dual.transpose L_k) ≃ₗ[k]
      LinearMap.ker ((1 : Module.End _ _) - f.tangentEnd hp hfp) :=
    { toFun := fun φ ↦ ⟨eX.symm φ.1, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
        apply eX.injective; rw [LinearEquiv.apply_symm_apply]; refine LinearMap.ext fun ω ↦ ?_
        have hφ := LinearMap.congr_fun (sub_eq_zero.mp (LinearMap.mem_ker.mp φ.2)) ω
        rw [one_apply_eq_self, Module.Dual.transpose_apply, LinearMap.comp_apply] at hφ
        change φ.1 ω = residueFieldRingEquivOfSection hp
          ((residueFieldRingEquivOfSection hp).symm (φ.1 (L_k ω)))
        rw [RingEquiv.apply_symm_apply]; exact hφ⟩
      invFun := fun v ↦ ⟨eX v.1, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
        refine LinearMap.ext fun ω ↦ ?_
        have hv := LinearMap.congr_fun (sub_eq_zero.mp (LinearMap.mem_ker.mp v.2)) ω
        rw [one_apply_eq_self, tangentEnd_apply_apply] at hv
        exact congrArg (residueFieldRingEquivOfSection hp) hv⟩
      left_inv := fun φ ↦ Subtype.ext (eX.apply_symm_apply φ.1)
      right_inv := fun v ↦ Subtype.ext (eX.symm_apply_apply v.1)
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (eX.symm.map_add φ₁.1 φ₂.1)
      map_smul' := fun c φ ↦ Subtype.ext (eX.symm.map_smul c φ.1) }
  -- Step 3: Compose dual cotangent identification with cokernel–kernel duality.
  exact (((zariskiTangentDualLinearEquiv hpLift).trans
    (f.fixedLocusCotangentLinearEquiv hp hfp).symm.dualMap).trans eQuotK.symm.dualMap).trans
      ((dualCokerEquivKerTranspose L_k).trans eKer)

/-- Explicit cotangent-pairing formula for `fixedLocusTangentLinearEquiv`. -/
theorem fixedLocusTangentLinearEquiv_apply_toCotangent [X.Over (Spec (.of k))] (f : X ⟶ X)
    [f.IsOver (Spec (.of k))] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p)
    (v : ZariskiTangentSpace f.fixedLocus (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k)))
    (m : IsLocalRing.maximalIdeal (X.presheaf.stalk (p (IsLocalRing.closedPoint k)))) :
    X.descResidueField (Scheme.stalkClosedPointTo p)
        ((f.fixedLocusTangentLinearEquiv hp hfp v :
            ZariskiTangentSpace X (p (IsLocalRing.closedPoint k)))
          ((IsLocalRing.maximalIdeal _).toCotangent m)) =
      f.fixedLocus.descResidueField (Scheme.stalkClosedPointTo (f.fixedLocusLift p hfp))
        (v ((IsLocalRing.maximalIdeal _).toCotangent
          ⟨((X.presheaf.stalkCongr (.of_eq (show p (IsLocalRing.closedPoint k) =
              f.fixedLocusι (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k)) by
                change _ = (f.fixedLocusLift p hfp ≫ f.fixedLocusι) (IsLocalRing.closedPoint k)
                rw [f.fixedLocusLift_ι]))).hom ≫
              f.fixedLocusι.stalkMap (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k))).hom
              m.1,
            map_nonunit _ m.1 m.2⟩)) := by
  change X.descResidueField (Scheme.stalkClosedPointTo p)
    ((residueFieldRingEquivOfSection hp).symm _) = _
  rw [← residueFieldRingEquivOfSection_apply hp, RingEquiv.apply_symm_apply]
  change (zariskiTangentDualLinearEquiv
      (show f.fixedLocusLift p hfp ≫ (f.fixedLocus ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) by
        change f.fixedLocusLift p hfp ≫ f.fixedLocusι ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))
        rw [f.fixedLocusLift_ι_assoc, hp]) v)
      ((f.fixedLocusCotangentLinearEquiv hp hfp).symm
        (Submodule.Quotient.mk ((IsLocalRing.maximalIdeal _).toCotangent m))) = _
  rw [fixedLocusCotangentLinearEquiv_symm_apply]
  exact residueFieldRingEquivOfSection_apply _ _

/-- `Surjective (1 - df*_x) ↔ Bijective (1 - df*_x)` under `LocallyOfFiniteType`. -/
theorem surjective_one_sub_cotangentEnd_iff_bijective (f : X ⟶ X) {π : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType π] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    Function.Surjective (1 - f.cotangentEnd hp hfp : Module.End _ _) ↔
      Function.Bijective (1 - f.cotangentEnd hp hfp : Module.End _ _) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  exact ⟨fun h ↦ ⟨LinearMap.injective_iff_surjective.mpr h, h⟩, Function.Bijective.surjective⟩

/-- `maximalIdeal 𝒪_{Fix(f), z} = ⊥` iff `𝒪_{Fix(f), z}` is reduced with bijective `residue`. -/
theorem maximalIdeal_fixedLocus_stalk_eq_bot_iff_isField (f : X ⟶ X) (z : f.fixedLocus) :
    IsLocalRing.maximalIdeal (f.fixedLocus.presheaf.stalk z) = ⊥ ↔
      _root_.IsReduced (f.fixedLocus.presheaf.stalk z) ∧
        Function.Bijective (IsLocalRing.residue (f.fixedLocus.presheaf.stalk z)) := by
  refine ⟨fun hbot ↦ ?_, fun ⟨_, hbij⟩ ↦ ?_⟩
  · let _ : Field (f.fixedLocus.presheaf.stalk z) :=
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
    exact ⟨inferInstance, ⟨(RingHom.injective_iff_ker_eq_bot _).mpr
      (IsLocalRing.ker_residue.trans hbot), IsLocalRing.residue_surjective⟩⟩
  · exact IsLocalRing.ker_residue.symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp hbij.1)

/-- `Surjective (1 - df*_x) ↔ ker (1 - df_x) = ⊥` when `π` is locally of finite type. -/
theorem surjective_one_sub_cotangentEnd_iff_ker_tangentEnd_eq_bot (f : X ⟶ X)
    {π : X ⟶ Spec (.of k)} [LocallyOfFiniteType π] {p : Spec (.of k) ⟶ X}
    (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    Function.Surjective (1 - f.cotangentEnd hp hfp : Module.End _ _) ↔
      LinearMap.ker (1 - f.tangentEnd hp hfp : Module.End _ _) = ⊥ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← Module.subsingleton_dual_iff
      (IsLocalRing.ResidueField (X.presheaf.stalk (p (IsLocalRing.closedPoint k)))),
    (dualCokerEquivKerTranspose (f.cotangentEnd hp hfp)).subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot]
  rfl

/-- `Surjective (1 - df*_x) ↔ maximalIdeal 𝒪_{Fix(f), z} = ⊥` under `LocallyOfFiniteType`. -/
theorem surjective_one_sub_cotangentEnd_iff_maximalIdeal_eq_bot (f : X ⟶ X)
    {π : X ⟶ Spec (.of k)} [LocallyOfFiniteType π] (hf : f ≫ π = π) {p : Spec (.of k) ⟶ X}
    (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    Function.Surjective (1 - f.cotangentEnd hp hfp : Module.End _ _) ↔
      IsLocalRing.maximalIdeal
        (f.fixedLocus.presheaf.stalk (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k))) = ⊥ := by
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  have : f.IsOver (Spec (.of k)) := ⟨hf⟩
  have : IsLocallyNoetherian f.fixedLocus :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fixedLocusι ≫ π)
  let hp_over : p ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := hp
  have hcot := Submodule.Quotient.subsingleton_iff
    (p := LinearMap.range (1 - f.cotangentEnd hp_over hfp : Module.End _ _))
  have heq := (f.fixedLocusCotangentLinearEquiv hp_over hfp).subsingleton_congr
  exact LinearMap.range_eq_top.symm.trans <| hcot.symm.trans <| heq.symm.trans <|
    IsLocalRing.subsingleton_cotangentSpace_iff.trans IsLocalRing.isField_iff_maximalIdeal_eq

/-- `ker (1 - df_x) = ⊥ ↔ maximalIdeal 𝒪_{Fix(f), z} = ⊥` under `LocallyOfFiniteType`. -/
theorem ker_one_sub_tangentEnd_eq_bot_iff_maximalIdeal_eq_bot (f : X ⟶ X) {π : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType π] (hf : f ≫ π = π) {p : Spec (.of k) ⟶ X}
    (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    LinearMap.ker (1 - f.tangentEnd hp hfp : Module.End _ _) = ⊥ ↔
      IsLocalRing.maximalIdeal
        (f.fixedLocus.presheaf.stalk (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k))) = ⊥ :=
  (f.surjective_one_sub_cotangentEnd_iff_ker_tangentEnd_eq_bot hp hfp).symm.trans
    (f.surjective_one_sub_cotangentEnd_iff_maximalIdeal_eq_bot hf hp hfp)

/-- Three-way infinitesimal multiplicity-one `TFAE` at a `k`-rational fixed point `p`. -/
theorem fixedLocus_unramified_tfae (f : X ⟶ X) {π : X ⟶ Spec (.of k)} [LocallyOfFiniteType π]
    (hf : f ≫ π = π) {p : Spec (.of k) ⟶ X}
    (hp : p ≫ π = 𝟙 (Spec (.of k))) (hfp : p ≫ f = p) :
    List.TFAE
      [Function.Surjective (1 - f.cotangentEnd hp hfp : Module.End _ _),
       LinearMap.ker (1 - f.tangentEnd hp hfp : Module.End _ _) = ⊥,
       IsLocalRing.maximalIdeal
         (f.fixedLocus.presheaf.stalk
           (f.fixedLocusLift p hfp (IsLocalRing.closedPoint k))) = ⊥] := by
  tfae_have 1 ↔ 2 := f.surjective_one_sub_cotangentEnd_iff_ker_tangentEnd_eq_bot hp hfp
  tfae_have 1 ↔ 3 := f.surjective_one_sub_cotangentEnd_iff_maximalIdeal_eq_bot hf hp hfp
  tfae_finish

end InfinitesimalCriterion

end Scheme.Hom

end AlgebraicGeometry
