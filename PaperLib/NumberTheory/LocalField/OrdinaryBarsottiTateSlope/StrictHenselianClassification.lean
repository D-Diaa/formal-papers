module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CartierDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtale
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleSplit
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.InductiveSystem
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.StandardGroups
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FrobeniusVerschiebung
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Hom
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Classification of Étale and Multiplicative Barsotti-Tate Groups over Strictly Henselian Rings

This module establishes the constant-group equivalence for finite étale commutative group schemes
over a connected ring in which every finite étale algebra splits (`TauCeti.IsFiniteEtaleSplit`),
and deduces the classification of étale and multiplicative Barsotti-Tate (`p`-divisible) groups
over such rings — in particular over strictly Henselian local rings and separably closed fields.

## Main definitions

- `PaperLib.BarsottiTate.FiniteEtalePoint`: the commutative group `H(R)` of `R`-valued points of a
  finite locally free commutative group scheme `H` over `R`, equipped with its convolution group
  structure and `Finite` instance when `H` is étale over a connected finite-étale-split ring.
- `PaperLib.BarsottiTate.finiteEtalePointMap`: functorial homomorphism `H₁(R) →* H₂(R)` induced by
  a morphism `f : H₁ ⟶ H₂` of finite group schemes.
- `PaperLib.BarsottiTate.constantGroupMap`, `PaperLib.BarsottiTate.constantGroupIso`: functorial
  morphisms and isomorphisms of constant finite locally free commutative group schemes.
- `PaperLib.BarsottiTate.finiteEtaleIsoConstantGroup`: canonical isomorphism
  `H ≅ ConstantGroup.finiteLocallyFreeGroupScheme R (FiniteEtalePoint H)` for a finite étale
  commutative group scheme `H` over a connected finite-étale-split ring `R`.
- `PaperLib.BarsottiTate.serreDualIso`: contravariant action of Serre duality on Barsotti-Tate
  group isomorphisms.

## Main results

- `PaperLib.BarsottiTate.finiteEtaleIsoConstantGroup_naturality`: naturality of
  `finiteEtaleIsoConstantGroup` with respect to morphisms of finite étale group schemes.
- `PaperLib.BarsottiTate.card_finiteEtalePoint_eq_finrank`: `Nat.card (FiniteEtalePoint H)` equals
  the fiberwise rank of `H`.
- `PaperLib.BarsottiTate.IsShortExact.finiteEtalePoint_exact`: a short exact sequence of finite
  étale group schemes induces a short exact sequence of finite commutative groups on `R`-points.
- `PaperLib.BarsottiTate.exists_iso_constantEtaleBT_of_isEtale`: every étale Barsotti-Tate group of
  height `h` over a connected finite-étale-split ring `R` is isomorphic to `(ℚ_p / ℤ_p)^h`.
- `PaperLib.BarsottiTate.exists_iso_constantEtaleBT_of_strictlyHenselian`,
  `PaperLib.BarsottiTate.exists_iso_constantEtaleBT_of_sepClosed`: specializations to strictly
  Henselian local rings and separably closed fields.
- `PaperLib.BarsottiTate.exists_iso_multiplicativeBT_of_isMultiplicative`,
  `PaperLib.BarsottiTate.exists_iso_multiplicativeBT_of_strictlyHenselian`,
  `PaperLib.BarsottiTate.exists_iso_multiplicativeBT_of_sepClosed`: classification of
  multiplicative Barsotti-Tate groups as `μ_{p^∞}^h` via Serre duality.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, Ch. I-II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry

universe u

public section

namespace PaperLib.BarsottiTate

section FiniteEtalePoints

private noncomputable abbrev flfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private noncomputable abbrev flfCompιIso (R : Type u) [CommRing R] :=
  functorCompιIso R

variable {R : Type u} [CommRing R]

/-- The commutative group `H(R)` of `R`-valued points of a finite locally free commutative group
scheme `H` over `R`, given by `R`-algebra homomorphisms `O(H) →ₐ[R] R` under the convolution
product. -/
@[ext]
structure FiniteEtalePoint (H : FiniteGroupScheme R) : Type u where
  /-- The underlying `R`-algebra homomorphism `O(H) →ₐ[R] R` viewed with its convolution group
  structure. -/
  toConv : WithConv (coordinateHopfAlgebra R H →ₐ[R] R)

/-- The underlying `R`-algebra homomorphism `O(H) →ₐ[R] R` of an `R`-point of `H`. -/
def FiniteEtalePoint.toAlgHom {H : FiniteGroupScheme R} (p : FiniteEtalePoint H) :
    coordinateHopfAlgebra R H →ₐ[R] R :=
  p.toConv.ofConv

@[simp] theorem FiniteEtalePoint.toAlgHom_mk {H : FiniteGroupScheme R}
    (x : WithConv (coordinateHopfAlgebra R H →ₐ[R] R)) :
    (FiniteEtalePoint.mk x).toAlgHom = x.ofConv := by
  simp only [FiniteEtalePoint.toAlgHom]

theorem FiniteEtalePoint.toAlgHom_injective {H : FiniteGroupScheme R} :
    Function.Injective (FiniteEtalePoint.toAlgHom (H := H)) := by
  intro a b hab
  exact FiniteEtalePoint.ext (WithConv.ofConv_injective hab)

/-- Convolution commutative group structure on `FiniteEtalePoint H`. -/
noncomputable instance instCommGroupFiniteEtalePoint (H : FiniteGroupScheme R) :
    CommGroup (FiniteEtalePoint H) where
  mul a b := ⟨a.toConv * b.toConv⟩
  mul_assoc a b c := FiniteEtalePoint.ext (mul_assoc a.toConv b.toConv c.toConv)
  one := ⟨1⟩
  one_mul a := FiniteEtalePoint.ext (one_mul a.toConv)
  mul_one a := FiniteEtalePoint.ext (mul_one a.toConv)
  inv a := ⟨a.toConv⁻¹⟩
  inv_mul_cancel a := FiniteEtalePoint.ext (inv_mul_cancel a.toConv)
  mul_comm a b := FiniteEtalePoint.ext (mul_comm a.toConv b.toConv)

@[simp] theorem FiniteEtalePoint.toConv_one (H : FiniteGroupScheme R) :
    (1 : FiniteEtalePoint H).toConv = 1 := by
  rfl

@[simp] theorem FiniteEtalePoint.toConv_mul {H : FiniteGroupScheme R}
    (a b : FiniteEtalePoint H) : (a * b).toConv = a.toConv * b.toConv := by
  rfl

@[simp] theorem FiniteEtalePoint.toConv_inv {H : FiniteGroupScheme R}
    (a : FiniteEtalePoint H) : a⁻¹.toConv = a.toConv⁻¹ := by
  rfl

@[simp] theorem FiniteEtalePoint.toConv_pow {H : FiniteGroupScheme R}
    (a : FiniteEtalePoint H) (k : ℕ) : (a ^ k).toConv = a.toConv ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- Multiplicative equivalence identifying `FiniteEtalePoint H` with
`WithConv (coordinateHopfAlgebra R H →ₐ[R] R)`. -/
noncomputable def FiniteEtalePoint.equivWithConv (H : FiniteGroupScheme R) :
    FiniteEtalePoint H ≃* WithConv (coordinateHopfAlgebra R H →ₐ[R] R) where
  toFun := FiniteEtalePoint.toConv
  invFun := FiniteEtalePoint.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem FiniteEtalePoint.equivWithConv_apply {H : FiniteGroupScheme R}
    (p : FiniteEtalePoint H) : FiniteEtalePoint.equivWithConv H p = p.toConv := by
  rfl

theorem FiniteEtalePoint.equivWithConv_symm_apply {H : FiniteGroupScheme R}
    (x : WithConv (coordinateHopfAlgebra R H →ₐ[R] R)) :
    (FiniteEtalePoint.equivWithConv H).symm x = ⟨x⟩ := by
  rfl

/-- The group homomorphism `H₁(R) →* H₂(R)` on `R`-valued points induced by a morphism
`f : H₁ ⟶ H₂` of finite locally free commutative group schemes over `R`. -/
noncomputable def finiteEtalePointMap {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    FiniteEtalePoint H₁ →* FiniteEtalePoint H₂ :=
  ((FiniteEtalePoint.equivWithConv H₂).symm.toMonoidHom.comp
    (BialgHom.mapDomain (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap f)))).comp (FiniteEtalePoint.equivWithConv H₁).toMonoidHom

@[simp] theorem finiteEtalePointMap_toConv {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂)
    (p : FiniteEtalePoint H₁) :
    (finiteEtalePointMap f p).toConv =
      BialgHom.mapDomain (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f))
        p.toConv := by
  rfl

@[simp] theorem finiteEtalePointMap_toAlgHom {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂)
    (p : FiniteEtalePoint H₁) :
    (finiteEtalePointMap f p).toAlgHom =
      p.toAlgHom.comp
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)).toAlgHom := by
  simp [FiniteEtalePoint.toAlgHom, finiteEtalePointMap_toConv, BialgHom.mapDomain_apply]

@[simp] theorem finiteEtalePointMap_id (H : FiniteGroupScheme R) :
    finiteEtalePointMap (𝟙 H) = MonoidHom.id (FiniteEtalePoint H) := by
  apply MonoidHom.ext
  intro p
  apply FiniteEtalePoint.toAlgHom_injective
  apply AlgHom.ext
  intro x
  simp [coordHopfMap_id]

theorem finiteEtalePointMap_comp {H₁ H₂ H₃ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) :
    finiteEtalePointMap (f ≫ g) = (finiteEtalePointMap g).comp (finiteEtalePointMap f) := by
  apply MonoidHom.ext
  intro p
  apply FiniteEtalePoint.toAlgHom_injective
  apply AlgHom.ext
  intro x
  simp [coordHopfMap_comp]

theorem finiteEtalePointMap_eqToHom {H₁ H₂ : FiniteGroupScheme R} (h : H₁ = H₂) :
    finiteEtalePointMap (eqToHom h) =
      (MulEquiv.cast (M := FiniteEtalePoint) h).toMonoidHom := by
  cases h
  apply MonoidHom.ext
  intro p
  simp

/-- The zero morphism of finite group schemes induces the trivial homomorphism on `R`-points. -/
theorem finiteEtalePointMap_zeroHom (H₁ H₂ : FiniteGroupScheme R) (p : FiniteEtalePoint H₁) :
    finiteEtalePointMap (zeroHom H₁ H₂) p = 1 := by
  apply FiniteEtalePoint.toAlgHom_injective
  apply AlgHom.ext
  intro x
  rw [finiteEtalePointMap_toAlgHom, coordHopfMap_zeroHom]
  change p.toAlgHom (algebraMap R (coordinateHopfAlgebra R H₁) (Coalgebra.counit (R := R) x)) =
    (1 : WithConv (coordinateHopfAlgebra R H₂ →ₐ[R] R)).ofConv x
  rw [AlgHom.commutes]
  rfl

open scoped CategoryTheory.Obj CategoryTheory.MonObj in
private lemma coordHopfMap_addHom_toConv {G H : FiniteGroupScheme R} (f g : G ⟶ H) :
    WithConv.toConv
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (addHom f g))).toAlgHom =
      WithConv.toConv
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)).toAlgHom *
        WithConv.toConv
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap g)).toAlgHom := by
  let E := flfEquiv R
  let α := flfCompιIso R
  let HG := coordinateHopfAlgebra R G
  let HH := coordinateHopfAlgebra R H
  let eG : (forgetToGrp R).obj G ≅ (hopfSpec (CommRingCat.of R)).obj (op HG.obj) :=
    (forgetToGrp R).mapIso (E.counitIso.app G).symm ≪≫ α.app (op HG)
  let eH : (forgetToGrp R).obj H ≅ (hopfSpec (CommRingCat.of R)).obj (op HH.obj) :=
    (forgetToGrp R).mapIso (E.counitIso.app H).symm ≪≫ α.app (op HH)
  let eG_inv : ((hopfSpec (CommRingCat.of R)).obj (op HG.obj)).X ⟶ ((forgetToGrp R).obj G).X :=
    eG.inv.hom.hom
  let eH_hom : ((forgetToGrp R).obj H).X ⟶ ((hopfSpec (CommRingCat.of R)).obj (op HH.obj)).X :=
    eH.hom.hom.hom
  have hconj : ∀ u : G ⟶ H,
      ((hopfSpec (CommRingCat.of R)).map (coordHopfMap u).hom.op).hom.hom =
        eG_inv ≫ ((forgetToGrp R).map u).hom.hom ≫ eH_hom := by
    intro u
    have h2 : (forgetToGrp R).map (E.functor.map (coordHopfMap u).op) ≫ (α.app (op HH)).hom =
        (α.app (op HG)).hom ≫ (hopfSpec (CommRingCat.of R)).map (coordHopfMap u).hom.op :=
      α.hom.naturality (coordHopfMap u).op
    have h3 : (forgetToGrp R).map (E.counitIso.app G).inv ≫
        (forgetToGrp R).map (E.functor.map (coordHopfMap u).op) =
        (forgetToGrp R).map u ≫ (forgetToGrp R).map (E.counitIso.app H).inv := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, coordHopfMap_def]
      exact congrArg (forgetToGrp R).map (E.counitIso.inv.naturality u).symm
    have hGrp : eG.hom ≫ (hopfSpec (CommRingCat.of R)).map (coordHopfMap u).hom.op =
        (forgetToGrp R).map u ≫ eH.hom := by
      simp only [eG, eH, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      rw [← h2, ← Category.assoc ((forgetToGrp R).map (E.counitIso.app G).inv), h3,
        Category.assoc]
    have hGrp' : (hopfSpec (CommRingCat.of R)).map (coordHopfMap u).hom.op =
        eG.inv ≫ (forgetToGrp R).map u ≫ eH.hom := by
      rw [← hGrp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact congrArg (fun m ↦ m.hom.hom) hGrp'
  have hspec : ∀ u : G ⟶ H,
      ((hopfSpec (CommRingCat.of R)).map (coordHopfMap u).hom.op).hom.hom =
        AlgebraicGeometry.Spec.mapMulEquiv
          (WithConv.toConv
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap u)).toAlgHom) := by
    intro u
    apply Over.OverMorphism.ext
    rw [CommHopfAlgCat.mapMulEquiv_left]
    exact algSpec_map_left_ofAlgHom R
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap u)).toAlgHom
  have hadd : ((forgetToGrp R).map (addHom f g)).hom.hom =
      ((forgetToGrp R).map f).hom.hom * ((forgetToGrp R).map g).hom.hom := by
    have h1 := CommGrp.add_hom_hom_hom ((toCommGrp R).map f) ((toCommGrp R).map g)
    rw [← toCommGrp_map_addHom, toCommGrp_map_hom_hom_hom, toCommGrp_map_hom_hom_hom,
      toCommGrp_map_hom_hom_hom] at h1
    exact h1
  apply AlgebraicGeometry.Spec.mapMulEquiv.injective
  rw [map_mul, ← hspec, ← hspec, ← hspec, hconj, hconj, hconj, hadd]
  have hmon : CategoryTheory.IsMonHom eH_hom := eH.hom.hom.isMonHom_hom
  rw [@MonObj.mul_comp _ _ _ _ _ _ _ _ _ _ eH_hom hmon, MonObj.comp_mul]
  rfl

/-- Pointwise addition of morphisms of finite group schemes induces pointwise multiplication on
`R`-points. -/
theorem finiteEtalePointMap_addHom {G H : FiniteGroupScheme R} (f g : G ⟶ H)
    (p : FiniteEtalePoint G) :
    finiteEtalePointMap (addHom f g) p =
      finiteEtalePointMap f p * finiteEtalePointMap g p := by
  apply FiniteEtalePoint.ext
  have h1 : ∀ u : G ⟶ H, (finiteEtalePointMap u p).toConv =
      AlgHom.mapValue p.toAlgHom
        (WithConv.toConv
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap u)).toAlgHom) := by
    intro u
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    simp [finiteEtalePointMap_toConv, BialgHom.mapDomain_apply, AlgHom.mapValue_apply,
      FiniteEtalePoint.toAlgHom]
  rw [FiniteEtalePoint.toConv_mul, h1, h1, h1, coordHopfMap_addHom_toConv, map_mul]

/-- Scalar multiplication `nsmulHom k f` induces `k`-th powers on `R`-points. -/
theorem finiteEtalePointMap_nsmulHom {G H : FiniteGroupScheme R} (k : ℕ) (f : G ⟶ H)
    (p : FiniteEtalePoint G) :
    finiteEtalePointMap (nsmulHom k f) p = (finiteEtalePointMap f p) ^ k := by
  induction k with
  | zero =>
    rw [nsmulHom_zero, pow_zero, finiteEtalePointMap_zeroHom]
  | succ k ih =>
    rw [nsmulHom_succ, pow_succ, finiteEtalePointMap_addHom, ih]

/-- Multiplication by `k` on a finite group scheme `H` induces the `k`-th power map on `H(R)`. -/
@[simp] theorem finiteEtalePointMap_mulBy (H : FiniteGroupScheme R) (k : ℕ)
    (p : FiniteEtalePoint H) :
    finiteEtalePointMap (mulBy H k) p = p ^ k := by
  have hm : mulBy H k = nsmulHom k (𝟙 H) := by
    rw [nsmulHom_eq_comp_mulBy, Category.id_comp]
  rw [hm, finiteEtalePointMap_nsmulHom, finiteEtalePointMap_id, MonoidHom.id_apply]

/-- A closed immersion of finite group schemes induces an injective homomorphism on `R`-points. -/
theorem finiteEtalePointMap_injective_of_isClosedImmersion {H₁ H₂ : FiniteGroupScheme R}
    (f : H₁ ⟶ H₂) (hcl : IsClosedImmersion ((forgetToGrp R).map f).hom.hom.left) :
    Function.Injective (finiteEtalePointMap f) := by
  have hsurj := (isClosedImmersion_iff_surjective_coordHopfMap f).mp hcl
  have hinj := BialgHom.mapDomain_injective_of_surjective (A := R) _ hsurj
  intro a b hab
  apply FiniteEtalePoint.ext
  exact hinj (congrArg FiniteEtalePoint.toConv hab)

end FiniteEtalePoints

section ConstantGroupEquivalence

/-- The morphism of constant finite locally free commutative group schemes over `R` induced by a
group homomorphism `f : A →* B`. -/
noncomputable def constantGroupMap (R : Type u) [CommRing R] {A B : Type u}
    [CommGroup A] [Finite A] [CommGroup B] [Finite B] (f : A →* B) :
    ConstantGroup.finiteLocallyFreeGroupScheme R A ⟶
      ConstantGroup.finiteLocallyFreeGroupScheme R B :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R A) ≫
      ConstantGroup.groupSchemeMap R f ≫
      eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R B).symm))

@[simp] theorem constantGroupMap_id (R : Type u) [CommRing R] (A : Type u)
    [CommGroup A] [Finite A] :
    constantGroupMap R (MonoidHom.id A) =
      𝟙 (ConstantGroup.finiteLocallyFreeGroupScheme R A) := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  change eqToHom _ ≫ ConstantGroup.groupSchemeMap R (MonoidHom.id A) ≫ eqToHom _ = 𝟙 _
  rw [ConstantGroup.groupSchemeMap_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem constantGroupMap_comp (R : Type u) [CommRing R] {A B C : Type u}
    [CommGroup A] [Finite A] [CommGroup B] [Finite B] [CommGroup C] [Finite C]
    (f : A →* B) (g : B →* C) :
    constantGroupMap R (g.comp f) = constantGroupMap R f ≫ constantGroupMap R g := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  change eqToHom _ ≫ ConstantGroup.groupSchemeMap R (g.comp f) ≫ eqToHom _ =
    (eqToHom _ ≫ ConstantGroup.groupSchemeMap R f ≫ eqToHom _) ≫
      (eqToHom _ ≫ ConstantGroup.groupSchemeMap R g ≫ eqToHom _)
  rw [ConstantGroup.groupSchemeMap_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The isomorphism of constant finite locally free commutative group schemes over `R` induced by a
group isomorphism `e : A ≃* B`. -/
noncomputable def constantGroupIso (R : Type u) [CommRing R] {A B : Type u}
    [CommGroup A] [Finite A] [CommGroup B] [Finite B] (e : A ≃* B) :
    ConstantGroup.finiteLocallyFreeGroupScheme R A ≅
      ConstantGroup.finiteLocallyFreeGroupScheme R B where
  hom := constantGroupMap R e.toMonoidHom
  inv := constantGroupMap R e.symm.toMonoidHom
  hom_inv_id := by
    rw [← constantGroupMap_comp]
    have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id A := by ext x; simp
    rw [h, constantGroupMap_id]
  inv_hom_id := by
    rw [← constantGroupMap_comp]
    have h : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id B := by ext x; simp
    rw [h, constantGroupMap_id]

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private noncomputable def constHopfSpecIso (R : Type u) [CommRing R] (G : Type u)
    [CommGroup G] [Finite G] :
    (flfEquiv R).functor.obj
        (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R G))) ≅
      ConstantGroup.finiteLocallyFreeGroupScheme R G :=
  functorObjIso R _ ≪≫
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
        (eqToIso (ConstantGroup.groupScheme_def R G).symm ≪≫
          eqToIso (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm))

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma constHopfSpecIso_forgetToGrp_hom (R : Type u) [CommRing R] (G : Type u)
    [CommGroup G] [Finite G] :
    (forgetToGrp R).map (constHopfSpecIso R G).hom =
      (flfCompιIso R).hom.app
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R
            (ConstantGroup.coordinateRing R G))) ≫
        eqToHom (ConstantGroup.groupScheme_def R G).symm ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm := by
  rw [constHopfSpecIso, Iso.trans_hom, Functor.map_comp]
  have h1 : (forgetToGrp R).map (functorObjIso R
      (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R
        (ConstantGroup.coordinateRing R G)))).hom =
      (flfCompιIso R).hom.app _ := functorObjIso_hom_hom_hom R _
  rw [h1]
  simp only [Functor.comp_map, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    eqToIso.hom]

private lemma constHopfSpecIso_naturality (R : Type u) [CommRing R] {G H : Type u}
    [CommGroup G] [Finite G] [CommGroup H] [Finite H] (f : G →* H) :
    (constHopfSpecIso R G).hom ≫ constantGroupMap R f =
      (flfEquiv R).functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
            (ConstantGroup.coordinateBialgHom R G H f)).op ≫
        (constHopfSpecIso R H).hom := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  rw [Functor.map_comp, Functor.map_comp, constHopfSpecIso_forgetToGrp_hom,
    constHopfSpecIso_forgetToGrp_hom]
  change ((flfCompιIso R).hom.app _ ≫ eqToHom _ ≫ eqToHom _) ≫
      (eqToHom _ ≫ ConstantGroup.groupSchemeMap R f ≫ eqToHom _) = _
  rw [ConstantGroup.groupSchemeMap_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hnat := (flfCompιIso R).hom.naturality
    (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      (ConstantGroup.coordinateBialgHom R G H f)).op
  have hnat' : (flfCompιIso R).hom.app _ ≫
      (hopfSpec (CommRingCat.of R)).map
        (_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R G H f)).op =
      (forgetToGrp R).map ((flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (ConstantGroup.coordinateBialgHom R G H f)).op) ≫
        (flfCompιIso R).hom.app _ := hnat.symm
  rw [← Category.assoc ((flfCompιIso R).hom.app _), hnat', Category.assoc]

variable {R : Type u} [CommRing R]

private lemma nontrivial_of_connectedSpace_primeSpectrum [ConnectedSpace (PrimeSpectrum R)] :
    Nontrivial R :=
  PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance

/-- Over a ring with connected prime spectrum, every `R`-algebra homomorphism `(ι → R) →ₐ[R] R`
out of a finite product is evaluation at a unique coordinate. -/
private noncomputable def evalAlgHomEquivOfConnected [ConnectedSpace (PrimeSpectrum R)]
    (ι : Type*) [Finite ι] : ι ≃ ((ι → R) →ₐ[R] R) := by
  classical
  have : Nontrivial R := nontrivial_of_connectedSpace_primeSpectrum
  have : Fintype ι := Fintype.ofFinite ι
  refine Equiv.ofBijective (Pi.evalAlgHom R fun _ : ι ↦ R) ⟨Pi.evalAlgHom_injective R ι, fun φ ↦ ?_⟩
  let e : ι → R := fun i ↦ φ (Pi.single i 1)
  have he_idem : ∀ i, IsIdempotentElem (e i) := fun i ↦ by
    change φ (Pi.single i 1) * φ (Pi.single i 1) = φ (Pi.single i 1)
    rw [← map_mul]
    congr 1
    ext j
    by_cases hji : j = i <;> simp [hji]
  have hsum : ∑ i : ι, e i = 1 := by
    have h1 : (∑ i : ι, Pi.single i (1 : R) : ι → R) = 1 := by
      ext j
      simp
    rw [← map_sum, h1, map_one]
  have hex : ∃ i₀ : ι, e i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : ι, e i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    exact one_ne_zero (hsum.symm.trans h0)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_one : e i₀ = 1 :=
    (he_idem i₀).eq_zero_or_eq_one_of_preconnectedSpace.resolve_left hi₀
  have hother : ∀ j : ι, j ≠ i₀ → e j = 0 := fun j hj ↦ by
    have hprod : (Pi.single i₀ (1 : R) : ι → R) * (Pi.single j (1 : R) : ι → R) = 0 := by
      ext k
      by_cases hki : k = i₀
      · subst hki; simp [Ne.symm hj]
      · simp [hki]
    have hmul : e i₀ * e j = 0 := by
      change φ (Pi.single i₀ (1 : R)) * φ (Pi.single j (1 : R)) = 0
      rw [← map_mul, hprod, map_zero]
    rw [hi₀_one, one_mul] at hmul
    exact hmul
  refine ⟨i₀, ?_⟩
  ext f
  have hf : f = ∑ j : ι, f j • (Pi.single j (1 : R) : ι → R) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hf]
  rw [map_sum]
  rw [Finset.sum_eq_single i₀]
  · rw [map_smul, smul_eq_mul, show φ (Pi.single i₀ (1 : R)) = 1 from hi₀_one, mul_one]
    rfl
  · intro j _ hj
    rw [map_smul, smul_eq_mul, show φ (Pi.single j (1 : R)) = 0 from hother j hj, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- Over a connected finite-étale-split ring, the coordinate Hopf algebra of any finite étale
group scheme is finite split. -/
theorem isFiniteSplit_coordinateHopfAlgebra [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    Algebra.IsFiniteSplit R (coordinateHopfAlgebra R H) := by
  have : Algebra.Etale R (coordinateHopfAlgebra R H) :=
    (etale_hom_iff_algebraEtale H).mp inferInstance
  exact Algebra.IsFiniteSplit.of_isFiniteEtaleSplit (R := R) (coordinateHopfAlgebra R H)

/-- Over a connected finite-étale-split ring, the group `H(R)` of `R`-points of any finite étale
group scheme `H` is finite. -/
instance instFiniteFiniteEtalePoint [IsFiniteEtaleSplit R] [ConnectedSpace (PrimeSpectrum R)]
    (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    Finite (FiniteEtalePoint H) := by
  have : Algebra.IsFiniteSplit R (coordinateHopfAlgebra R H) :=
    isFiniteSplit_coordinateHopfAlgebra H
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R (coordinateHopfAlgebra R H)
  let σ : Fin n ≃ FiniteEtalePoint H :=
    (evalAlgHomEquivOfConnected (R := R) (Fin n)).trans
      ⟨fun φ ↦ ⟨WithConv.toConv (φ.comp e.toAlgHom)⟩,
       fun p ↦ p.toAlgHom.comp e.symm.toAlgHom,
       fun φ ↦ by ext x; simp,
       fun p ↦ by apply FiniteEtalePoint.toAlgHom_injective; ext x; simp⟩
  exact Finite.of_equiv (Fin n) σ

private lemma pi_toAlgHom_bijective [IsFiniteEtaleSplit R] [ConnectedSpace (PrimeSpectrum R)]
    (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    Function.Bijective
      (AlgHom.pi fun p : FiniteEtalePoint H ↦ p.toAlgHom) := by
  have : Algebra.IsFiniteSplit R (coordinateHopfAlgebra R H) :=
    isFiniteSplit_coordinateHopfAlgebra H
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R (coordinateHopfAlgebra R H)
  let σ : Fin n ≃ FiniteEtalePoint H :=
    (evalAlgHomEquivOfConnected (R := R) (Fin n)).trans
      ⟨fun φ ↦ ⟨WithConv.toConv (φ.comp e.toAlgHom)⟩,
       fun p ↦ p.toAlgHom.comp e.symm.toAlgHom,
       fun φ ↦ by ext x; simp,
       fun p ↦ by apply FiniteEtalePoint.toAlgHom_injective; ext x; simp⟩
  have hcomp : ⇑(AlgHom.pi fun p : FiniteEtalePoint H ↦ p.toAlgHom) =
      ⇑(Equiv.piCongrLeft' (fun _ ↦ R) σ) ∘ ⇑e := by
    funext a p
    obtain ⟨i, rfl⟩ := σ.surjective p
    change (σ i).toAlgHom a = e a (σ.symm (σ i))
    rw [Equiv.symm_apply_apply]
    change (evalAlgHomEquivOfConnected (R := R) (Fin n) i) (e a) = e a i
    rfl
  rw [hcomp]
  exact (Equiv.piCongrLeft' (fun _ ↦ R) σ).bijective.comp e.bijective

private noncomputable def coordHopfToConstantBialgHom [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    coordinateHopfAlgebra R H →ₐc[R] ConstantGroup.coordinateRing R (FiniteEtalePoint H) :=
  (ConstantGroup.bialgHomEquiv R (coordinateHopfAlgebra R H) (FiniteEtalePoint H)).symm
    (FiniteEtalePoint.equivWithConv H).toMonoidHom

private lemma coordHopfToConstantBialgHom_functionAlgEquiv [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom]
    (x : coordinateHopfAlgebra R H) (p : FiniteEtalePoint H) :
    ConstantGroup.functionAlgEquiv R (FiniteEtalePoint H)
      (coordHopfToConstantBialgHom H x) p = p.toAlgHom x := by
  rw [ConstantGroup.functionAlgEquiv_apply, coordHopfToConstantBialgHom,
    ConstantGroup.bialgHomEquiv_symm_apply_ofConv_single]
  rfl

private lemma coordHopfToConstantBialgHom_bijective [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    Function.Bijective (coordHopfToConstantBialgHom H) := by
  have hcomp : (ConstantGroup.functionAlgEquiv R (FiniteEtalePoint H)) ∘
      (coordHopfToConstantBialgHom H) =
      (AlgHom.pi fun p : FiniteEtalePoint H ↦ p.toAlgHom) := by
    funext x p
    exact coordHopfToConstantBialgHom_functionAlgEquiv H x p
  have hbij : Function.Bijective
      ((ConstantGroup.functionAlgEquiv R (FiniteEtalePoint H)) ∘
        (coordHopfToConstantBialgHom H)) := by
    rw [hcomp]
    exact pi_toAlgHom_bijective H
  exact ((ConstantGroup.functionAlgEquiv R (FiniteEtalePoint H)).bijective.of_comp_iff'
    (coordHopfToConstantBialgHom H)).mp hbij

private noncomputable def coordHopfIsoConstant [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    coordinateHopfAlgebra R H ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.of R
        (ConstantGroup.coordinateRing R (FiniteEtalePoint H)) := by
  let e : coordinateHopfAlgebra R H ≃ₐc[R]
      ConstantGroup.coordinateRing R (FiniteEtalePoint H) :=
    BialgEquiv.ofBijective (coordHopfToConstantBialgHom H)
      (coordHopfToConstantBialgHom_bijective H)
  exact
    { hom := FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom e.toBialgHom
      inv := FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom e.symm.toBialgHom
      hom_inv_id := by
        apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
        apply BialgHom.ext
        intro x
        exact e.symm_apply_apply x
      inv_hom_id := by
        apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
        apply BialgHom.ext
        intro x
        exact e.apply_symm_apply x }

private lemma coordHopfIsoConstant_naturality [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] {H₁ H₂ : FiniteGroupScheme R}
    [Etale H₁.obj.obj.X.hom] [Etale H₂.obj.obj.X.hom] (f : H₁ ⟶ H₂) :
    coordHopfMap f ≫ (coordHopfIsoConstant H₁).hom =
      (coordHopfIsoConstant H₂).hom ≫
        FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (ConstantGroup.coordinateBialgHom R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
            (finiteEtalePointMap f)) := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro x
  apply (ConstantGroup.functionAlgEquiv R (FiniteEtalePoint H₁)).injective
  funext p
  change ConstantGroup.functionAlgEquiv R (FiniteEtalePoint H₁)
      (coordHopfToConstantBialgHom H₁
        ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)) x)) p =
    ConstantGroup.functionAlgEquiv R (FiniteEtalePoint H₁)
      (ConstantGroup.coordinateBialgHom R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
        (finiteEtalePointMap f) (coordHopfToConstantBialgHom H₂ x)) p
  have hcm : (ConstantGroup.coordinateBialgHom R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
      (finiteEtalePointMap f)).toAlgHom =
      ConstantGroup.coordinateMap R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
        (finiteEtalePointMap f) :=
    ConstantGroup.coordinateBialgHom_toAlgHom R _ _ _
  have hcm_apply : ConstantGroup.coordinateBialgHom R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
      (finiteEtalePointMap f) (coordHopfToConstantBialgHom H₂ x) =
      ConstantGroup.coordinateMap R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
        (finiteEtalePointMap f) (coordHopfToConstantBialgHom H₂ x) :=
    congrArg (fun φ : _ →ₐ[R] _ ↦ φ _) hcm
  rw [hcm_apply, ConstantGroup.functionAlgEquiv_coordinateMap_apply,
    coordHopfToConstantBialgHom_functionAlgEquiv, coordHopfToConstantBialgHom_functionAlgEquiv,
    finiteEtalePointMap_toAlgHom]
  rfl

/-- **Constant group equivalence over connected finite-étale-split rings.** Every finite étale
commutative group scheme `H` over `R` is canonically isomorphic to the constant group scheme
associated to its finite commutative group `FiniteEtalePoint H` of `R`-valued points. -/
noncomputable def finiteEtaleIsoConstantGroup [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    H ≅ ConstantGroup.finiteLocallyFreeGroupScheme R (FiniteEtalePoint H) :=
  ((flfEquiv R).counitIso.app H).symm ≪≫
    (flfEquiv R).functor.mapIso (coordHopfIsoConstant H).symm.op ≪≫
    constHopfSpecIso R (FiniteEtalePoint H)

/-- Naturality of `finiteEtaleIsoConstantGroup` with respect to morphisms of finite étale
commutative group schemes. -/
theorem finiteEtaleIsoConstantGroup_naturality [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] {H₁ H₂ : FiniteGroupScheme R}
    [Etale H₁.obj.obj.X.hom] [Etale H₂.obj.obj.X.hom] (f : H₁ ⟶ H₂) :
    f ≫ (finiteEtaleIsoConstantGroup H₂).hom =
      (finiteEtaleIsoConstantGroup H₁).hom ≫
        constantGroupMap R (finiteEtalePointMap f) := by
  simp only [finiteEtaleIsoConstantGroup, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, Category.assoc]
  rw [constHopfSpecIso_naturality]
  have h1 : ((flfEquiv R).counitIso.app H₁).inv ≫
      (flfEquiv R).functor.map (coordHopfMap f).op =
      f ≫ ((flfEquiv R).counitIso.app H₂).inv := by
    apply (cancel_epi ((flfEquiv R).counitIso.app H₁).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    apply (cancel_mono ((flfEquiv R).counitIso.app H₂).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, coordHopfMap_def]
    exact ((flfEquiv R).counitIso.hom.naturality f)
  have h2 : (coordHopfIsoConstant H₂).inv ≫ coordHopfMap f =
      FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (ConstantGroup.coordinateBialgHom R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
            (finiteEtalePointMap f)) ≫
        (coordHopfIsoConstant H₁).inv := by
    apply (cancel_epi (coordHopfIsoConstant H₂).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    apply (cancel_mono (coordHopfIsoConstant H₁).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact coordHopfIsoConstant_naturality f
  have h3 : (flfEquiv R).functor.map (coordHopfIsoConstant H₁).inv.op ≫
      (flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (ConstantGroup.coordinateBialgHom R (FiniteEtalePoint H₁) (FiniteEtalePoint H₂)
            (finiteEtalePointMap f))).op =
      (flfEquiv R).functor.map (coordHopfMap f).op ≫
        (flfEquiv R).functor.map (coordHopfIsoConstant H₂).inv.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h2]
  rw [← Category.assoc ((flfEquiv R).functor.map (coordHopfIsoConstant H₁).inv.op), h3,
    ← Category.assoc ((flfEquiv R).counitIso.app H₁).inv,
    ← Category.assoc ((flfEquiv R).counitIso.app H₁).inv, h1, Category.assoc, Category.assoc]

private lemma constantGroup_finrank_eq_card (A : Type u) [CommGroup A] [Finite A]
    (x : Spec (CommRingCat.of R)) :
    (ConstantGroup.finiteLocallyFreeGroupScheme R A).obj.obj.X.hom.finrank x = Nat.card A := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
  rw [ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj, ConstantGroup.groupScheme_def]
  rw [finrank_hopfSpec R (_root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R A)) x]
  let b : Module.Basis A R (ConstantGroup.coordinateRing R A) :=
    (Pi.basisFun R A).map (ConstantGroup.functionLinearEquiv R A).symm
  have : Module.Free R (ConstantGroup.coordinateRing R A) := Module.Free.of_basis b
  change Module.rankAtStalk (R := R) (ConstantGroup.coordinateRing R A) x = _
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_eq_card_basis b).trans Nat.card_eq_fintype_card.symm

/-- For a finite étale group scheme `H` over a connected finite-étale-split ring `R`, the number of
`R`-points `Nat.card (FiniteEtalePoint H)` equals its fiberwise rank at any point `x : Spec R`. -/
theorem card_finiteEtalePoint_eq_finrank [IsFiniteEtaleSplit R] [ConnectedSpace (PrimeSpectrum R)]
    (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] (x : Spec (CommRingCat.of R)) :
    Nat.card (FiniteEtalePoint H) = H.obj.obj.X.hom.finrank x := by
  let e := finiteEtaleIsoConstantGroup H
  have he : ((forgetToGrp R).map e.hom).hom.hom.left ≫
      (ConstantGroup.finiteLocallyFreeGroupScheme R (FiniteEtalePoint H)).obj.obj.X.hom =
      H.obj.obj.X.hom := Over.w ((forgetToGrp R).map e.hom).hom.hom
  have hIso : IsIso ((forgetToGrp R).map e.hom).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) e.hom
  have hfin : H.obj.obj.X.hom.finrank x =
      (ConstantGroup.finiteLocallyFreeGroupScheme R (FiniteEtalePoint H)).obj.obj.X.hom.finrank
        x := by
    rw [← he]
    exact congrFun (Scheme.Hom.finrank_comp_left_of_isIso
      ((forgetToGrp R).map e.hom).hom.hom.left
      (ConstantGroup.finiteLocallyFreeGroupScheme R (FiniteEtalePoint H)).obj.obj.X.hom) x
  rw [hfin, constantGroup_finrank_eq_card]

private lemma surjective_of_surjective_constantGroupMap [ConnectedSpace (PrimeSpectrum R)]
    {A B : Type u} [CommGroup A] [Finite A] [CommGroup B] [Finite B] (φ : A →* B)
    (hsurj : Surjective ((forgetToGrp R).map (constantGroupMap R φ)).hom.hom.left) :
    Function.Surjective φ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hspec : Surjective (Spec.map (CommRingCat.ofHom
      (ConstantGroup.coordinateMap R A B φ).toRingHom)) := by
    have hleft : ((forgetToGrp R).map (constantGroupMap R φ)).hom.hom.left =
        ((eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R A)).hom.hom.left ≫
          eqToHom (ConstantGroup.groupScheme_X_left R A)) ≫
        Spec.map (CommRingCat.ofHom (ConstantGroup.coordinateMap R A B φ).toRingHom) ≫
        (eqToHom (ConstantGroup.groupScheme_X_left R B).symm ≫
          (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R B).symm).hom.hom.left)
            := by
      change ((eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R A)).hom.hom.left ≫
          (ConstantGroup.groupSchemeMap R φ).hom.hom.left ≫
          (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R B).symm).hom.hom.left) = _
      rw [ConstantGroup.groupSchemeMap_hom_left]
      simp only [Category.assoc]
      rfl
    have hIsoL : IsIso
        ((eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R A)).hom.hom.left ≫
          eqToHom (ConstantGroup.groupScheme_X_left R A)) := by
      have : IsIso
          (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R A)).hom.hom.left :=
        Functor.map_isIso (Grp.forget _ ⋙ Over.forget _)
          (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R A))
      infer_instance
    have hIsoR : IsIso
        (eqToHom (ConstantGroup.groupScheme_X_left R B).symm ≫
          (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R B).symm).hom.hom.left) :=
      by
      have : IsIso
          (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R B).symm).hom.hom.left :=
        Functor.map_isIso (Grp.forget _ ⋙ Over.forget _)
          (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R B).symm)
      infer_instance
    rw [hleft] at hsurj
    have h1 := (MorphismProperty.cancel_left_of_respectsIso (@AlgebraicGeometry.Surjective)
      _ _).mp hsurj
    exact (MorphismProperty.cancel_right_of_respectsIso (@AlgebraicGeometry.Surjective)
      _ _).mp h1
  have hcomap : Function.Surjective
      (PrimeSpectrum.comap (ConstantGroup.coordinateMap R A B φ).toRingHom) := by
    rw [AlgebraicGeometry.surjective_iff] at hspec
    intro q
    obtain ⟨r, hr⟩ := hspec q
    refine ⟨r, ?_⟩
    exact hr
  intro b
  obtain ⟨𝔭⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  let q : PrimeSpectrum (ConstantGroup.coordinateRing R B) :=
    PrimeSpectrum.comap (ConstantGroup.eval R B b).toRingHom 𝔭
  obtain ⟨r, hr⟩ := hcomap q
  have hsum : ∑ a : A, ConstantGroup.delta R A a = 1 := by
    apply (ConstantGroup.functionAlgEquiv R A).injective
    funext x
    rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply]
    simp
  have hex : ∃ a : A, ConstantGroup.delta R A a ∉ r.asIdeal := by
    by_contra hall
    push Not at hall
    have h1 : (1 : ConstantGroup.coordinateRing R A) ∈ r.asIdeal := by
      rw [← hsum]
      exact Ideal.sum_mem r.asIdeal fun a _ ↦ hall a
    exact r.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem r.asIdeal h1 isUnit_one)
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  by_contra hne
  have hmem_q : (1 - ConstantGroup.delta R B b) ∈ q.asIdeal := by
    change ConstantGroup.eval R B b (1 - ConstantGroup.delta R B b) ∈ 𝔭.asIdeal
    rw [map_sub, map_one, ConstantGroup.eval_apply, ConstantGroup.functionAlgEquiv_delta,
      Pi.single_eq_same, sub_self]
    exact 𝔭.asIdeal.zero_mem
  have hmem_r : ConstantGroup.coordinateMap R A B φ (1 - ConstantGroup.delta R B b) ∈
      r.asIdeal := by
    change (1 - ConstantGroup.delta R B b) ∈
      (PrimeSpectrum.comap (ConstantGroup.coordinateMap R A B φ).toRingHom r).asIdeal
    rw [hr]
    exact hmem_q
  have hmul : ConstantGroup.delta R A a *
      ConstantGroup.coordinateMap R A B φ (1 - ConstantGroup.delta R B b) =
      ConstantGroup.delta R A a := by
    apply (ConstantGroup.functionAlgEquiv R A).injective
    funext x
    rw [map_mul, Pi.mul_apply, ConstantGroup.functionAlgEquiv_coordinateMap_apply,
      map_sub, map_one, Pi.sub_apply, Pi.one_apply, ConstantGroup.functionAlgEquiv_delta,
      ConstantGroup.functionAlgEquiv_delta]
    by_cases hxa : x = a
    · subst hxa
      simp [hne]
    · simp [Pi.single_apply, hxa]
  have ha_mem : ConstantGroup.delta R A a ∈ r.asIdeal := by
    rw [← hmul]
    exact Ideal.mul_mem_left r.asIdeal _ hmem_r
  exact ha ha_mem

/-- A surjective morphism of finite étale group schemes over a connected finite-étale-split ring
induces a surjective homomorphism on `R`-points. -/
theorem finiteEtalePointMap_surjective_of_surjective [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] {H₁ H₂ : FiniteGroupScheme R}
    [Etale H₁.obj.obj.X.hom] [Etale H₂.obj.obj.X.hom] (f : H₁ ⟶ H₂)
    (hsurj : Surjective ((forgetToGrp R).map f).hom.hom.left) :
    Function.Surjective (finiteEtalePointMap f) := by
  apply surjective_of_surjective_constantGroupMap (R := R)
  let e₁ := finiteEtaleIsoConstantGroup H₁
  let e₂ := finiteEtaleIsoConstantGroup H₂
  have hsq : ((forgetToGrp R).map f).hom.hom.left ≫ ((forgetToGrp R).map e₂.hom).hom.hom.left =
      ((forgetToGrp R).map e₁.hom).hom.hom.left ≫
        ((forgetToGrp R).map (constantGroupMap R (finiteEtalePointMap f))).hom.hom.left :=
    congrArg (fun m ↦ ((forgetToGrp R).map m).hom.hom.left)
      (finiteEtaleIsoConstantGroup_naturality f)
  have hIso₁ : IsIso ((forgetToGrp R).map e₁.hom).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) e₁.hom
  have hIso₂ : IsIso ((forgetToGrp R).map e₂.hom).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) e₂.hom
  have h1 : Surjective (((forgetToGrp R).map f).hom.hom.left ≫
      ((forgetToGrp R).map e₂.hom).hom.hom.left) :=
    (MorphismProperty.cancel_right_of_respectsIso (@AlgebraicGeometry.Surjective) _ _).mpr hsurj
  rw [hsq] at h1
  exact (MorphismProperty.cancel_left_of_respectsIso (@AlgebraicGeometry.Surjective) _ _).mp h1

/-- A short exact sequence `0 → K →[i] G →[π] Q → 0` of finite étale commutative group schemes over
a connected finite-étale-split ring induces a short exact sequence of finite commutative groups
`0 → K(R) → G(R) → Q(R) → 0`. -/
theorem IsShortExact.finiteEtalePoint_exact [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] {K G Q : FiniteGroupScheme R}
    [Etale K.obj.obj.X.hom] [Etale G.obj.obj.X.hom] [Etale Q.obj.obj.X.hom]
    {i : K ⟶ G} {π : G ⟶ Q} (hex : IsShortExact i π) :
    Function.Injective (finiteEtalePointMap i) ∧
      Function.Surjective (finiteEtalePointMap π) ∧
      (finiteEtalePointMap i).range = (finiteEtalePointMap π).ker := by
  have hi : Function.Injective (finiteEtalePointMap i) :=
    finiteEtalePointMap_injective_of_isClosedImmersion i hex.isClosedImmersion_left
  have hπ : Function.Surjective (finiteEtalePointMap π) :=
    finiteEtalePointMap_surjective_of_surjective π hex.surjective_right
  refine ⟨hi, hπ, ?_⟩
  have hle : (finiteEtalePointMap i).range ≤ (finiteEtalePointMap π).ker := by
    rintro _ ⟨k, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, ← finiteEtalePointMap_comp, hex.comp_eq_zero,
      finiteEtalePointMap_zeroHom]
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have hcard_mul : Nat.card (FiniteEtalePoint G) =
      Nat.card (FiniteEtalePoint K) * Nat.card (FiniteEtalePoint Q) := by
    rw [card_finiteEtalePoint_eq_finrank G x, card_finiteEtalePoint_eq_finrank K x,
      card_finiteEtalePoint_eq_finrank Q x]
    exact hex.finrank_eq_mul x
  have hcard_quot : Nat.card (FiniteEtalePoint G ⧸ (finiteEtalePointMap π).ker) =
      Nat.card (FiniteEtalePoint Q) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (finiteEtalePointMap π) hπ).toEquiv
  have hlag : Nat.card (FiniteEtalePoint G) =
      Nat.card (finiteEtalePointMap π).ker *
        Nat.card (FiniteEtalePoint G ⧸ (finiteEtalePointMap π).ker) := by
    have hidx := Subgroup.card_mul_index (finiteEtalePointMap π).ker
    rw [Subgroup.index_eq_card] at hidx
    exact hidx.symm
  rw [hcard_quot] at hlag
  have hQpos : 0 < Nat.card (FiniteEtalePoint Q) := Nat.card_pos
  have hker_card : Nat.card (finiteEtalePointMap π).ker = Nat.card (FiniteEtalePoint K) :=
    Nat.eq_of_mul_eq_mul_right hQpos (hlag.symm.trans hcard_mul)
  have hrange_card : Nat.card (finiteEtalePointMap i).range = Nat.card (FiniteEtalePoint K) :=
    Nat.card_congr (Equiv.ofBijective (finiteEtalePointMap i).rangeRestrict
      ⟨fun a b hab ↦ hi (congrArg Subtype.val hab),
       (finiteEtalePointMap i).rangeRestrict_surjective⟩).symm
  have hset : ((finiteEtalePointMap i).range : Set (FiniteEtalePoint G)) =
      ((finiteEtalePointMap π).ker : Set (FiniteEtalePoint G)) :=
    Set.eq_of_subset_of_ncard_le hle (by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (hker_card.trans hrange_card.symm).le)
      (Set.toFinite _)
  exact SetLike.coe_injective hset

end ConstantGroupEquivalence

section EtaleClassification

variable {R : Type u} [CommRing R]

private def pMulEmbed (p : ℕ) [Fact p.Prime] (h n : ℕ) :
    Multiplicative (Fin h → ZMod (p ^ n)) →* Multiplicative (Fin h → ZMod (p ^ (n + 1))) where
  toFun x := Multiplicative.ofAdd fun i ↦
    ((p * (Multiplicative.toAdd x i).val : ℕ) : ZMod (p ^ (n + 1)))
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    funext i
    simp
  map_mul' x y := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext i
    have hne : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    have hval : (Multiplicative.toAdd (x * y) i).val =
        ((Multiplicative.toAdd x i).val + (Multiplicative.toAdd y i).val) % p ^ n := by
      change (Multiplicative.toAdd x i + Multiplicative.toAdd y i).val = _
      exact ZMod.val_add _ _
    rw [hval, ← Nat.mul_mod_mul_left p _ (p ^ n), ← pow_succ', ZMod.natCast_mod, mul_add,
      Nat.cast_add]
    rfl

private lemma pow_mod_eq_pow {M : Type*} [CommGroup M] {m : ℕ} {x : M} (hx : x ^ m = 1) (k : ℕ) :
    x ^ (k % m) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

private lemma exists_zmod_basis_of_module (p : ℕ) [Fact p.Prime] (h : ℕ)
    (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hcard : Nat.card V = p ^ h) :
    ∃ e : Fin h → V, ∀ c : Fin h → ℕ, (∀ i, c i < p) →
      (∑ i : Fin h, c i • e i) = 0 → ∀ i, c i = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : Fintype V := Fintype.ofFinite V
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hfinrank : Module.finrank (ZMod p) V = h := by
    have h1 : Fintype.card V = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) V :=
      Module.card_eq_pow_finrank (K := ZMod p) (V := V)
    rw [ZMod.card p] at h1
    have h2 : Fintype.card V = p ^ h := by
      rw [← Nat.card_eq_fintype_card, hcard]
    exact Nat.pow_right_injective hp.two_le (h1.symm.trans h2)
  let b : Module.Basis (Fin h) (ZMod p) V :=
    Module.finBasisOfFinrankEq (ZMod p) V hfinrank
  refine ⟨fun i ↦ b i, fun c hc hsum i ↦ ?_⟩
  have hsum' : ∑ j : Fin h, ((c j : ℕ) : ZMod p) • b j = 0 := by
    have hcast : ∀ j : Fin h, ((c j : ℕ) : ZMod p) • b j = c j • b j := fun j ↦ by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    simp_rw [hcast]
    exact hsum
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
    (fun j ↦ ((c j : ℕ) : ZMod p)) hsum' i
  exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hlin) (hc i)

private lemma exists_zmod_basis_of_card_pow (p : ℕ) [Fact p.Prime] (h : ℕ)
    (G : Type u) [CommGroup G] [Finite G] (hcard : Nat.card G = p ^ h)
    (hkill : ∀ x : G, x ^ p = 1) :
    ∃ e : Fin h → G, ∀ c : Fin h → ℕ, (∀ i, c i < p) →
      (∏ i : Fin h, (e i) ^ c i) = 1 → ∀ i, c i = 0 := by
  have hsmul : ∀ x : Additive G, p • x = 0 := fun x ↦ by
    change Additive.ofMul (Additive.toMul x ^ p) = Additive.ofMul 1
    rw [hkill (Additive.toMul x)]
  have hcardAdd : Nat.card (Additive G) = p ^ h := by
    rw [Nat.card_congr Additive.toMul, hcard]
  obtain ⟨e, he⟩ := @exists_zmod_basis_of_module p _ h (Additive G) _
    (AddCommGroup.zmodModule hsmul) _ hcardAdd
  refine ⟨fun i ↦ Additive.toMul (e i), fun c hc hprod i ↦ he c hc ?_ i⟩
  change Additive.ofMul (∏ j : Fin h, (Additive.toMul (e j)) ^ c j) = Additive.ofMul 1
  exact congrArg Additive.ofMul hprod

/-- Classification of inductive systems of finite abelian `p`-groups of height `h`: any sequence
`(A n)` of finite commutative groups of order `p^(n * h)` with injections `ι n : A n →* A (n + 1)`
and surjections `π n : A (n + 1) →* A n` satisfying `ι n (π n x) = x ^ p` is isomorphic as an
inductive system to `(Multiplicative (Fin h → ZMod (p ^ n)), pMulEmbed p h n)`. -/
private theorem exists_mulEquiv_pPowerSystem (p : ℕ) [Fact p.Prime] (h : ℕ)
    (A : ℕ → Type u) [∀ n, CommGroup (A n)] [∀ n, Finite (A n)]
    (ι : ∀ n, A n →* A (n + 1)) (π : ∀ n, A (n + 1) →* A n)
    (hcard : ∀ n, Nat.card (A n) = p ^ (n * h))
    (hι : ∀ n, Function.Injective (ι n))
    (hπ : ∀ n, Function.Surjective (π n))
    (hpow : ∀ n (x : A (n + 1)), ι n (π n x) = x ^ p) :
    ∃ Φ : ∀ n, Multiplicative (Fin h → ZMod (p ^ n)) ≃* A n,
      ∀ n x, ι n (Φ n x) = Φ (n + 1) (pMulEmbed p h n x) := by
  classical
  have hp : p.Prime := Fact.out
  have hsub0 : Subsingleton (A 0) :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [hcard 0]; simp)
  have hkill : ∀ n (x : A n), x ^ (p ^ n) = 1 := fun n ↦ by
    induction n with
    | zero => intro x; exact Subsingleton.elim _ _
    | succ n ih =>
      intro x
      rw [pow_succ', pow_mul, ← hpow n x, ← map_pow, ih (π n x), map_one]
  -- Extract a `ZMod p`-basis `e₁ : Fin h → A 1`.
  obtain ⟨e₁, he₁_indep⟩ := exists_zmod_basis_of_card_pow p h (A 1)
    (by simpa only [one_mul] using hcard 1)
    (fun x ↦ by simpa only [pow_one] using hkill 1 x)
  -- Recursively lift `e₁` along the surjections `π n`.
  let liftGen : ∀ n, Fin h → A n :=
    Nat.rec (fun _ ↦ 1) (fun n prev ↦
      match n with
      | 0 => e₁
      | k + 1 => fun i ↦ Classical.choose (hπ (k + 1) (prev i)))
  have hlift_π : ∀ n (i : Fin h), π n (liftGen (n + 1) i) = liftGen n i := fun n i ↦ by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ k => exact Classical.choose_spec (hπ (k + 1) (liftGen (k + 1) i))
  have hlift_ι : ∀ n (i : Fin h), ι n (liftGen n i) = (liftGen (n + 1) i) ^ p := fun n i ↦ by
    rw [← hlift_π n i, hpow]
  -- Define homomorphisms `φ n : Multiplicative (Fin h → ZMod (p ^ n)) →* A n`.
  let φ : ∀ n, Multiplicative (Fin h → ZMod (p ^ n)) →* A n := fun n ↦
    { toFun := fun f ↦ ∏ i : Fin h, (liftGen n i) ^ (Multiplicative.toAdd f i).val
      map_one' := by
        apply Finset.prod_eq_one
        intro i _
        change (liftGen n i) ^ (0 : ZMod (p ^ n)).val = 1
        simp
      map_mul' := fun x y ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
        have hval : (Multiplicative.toAdd (x * y) i).val =
            ((Multiplicative.toAdd x i).val + (Multiplicative.toAdd y i).val) % p ^ n := by
          change (Multiplicative.toAdd x i + Multiplicative.toAdd y i).val = _
          exact ZMod.val_add _ _
        rw [hval, pow_mod_eq_pow (hkill n (liftGen n i)), pow_add] }
  -- Iterated inclusions `J n : A 1 →* A (n + 1)`.
  let J : ∀ n, A 1 →* A (n + 1) :=
    Nat.rec (MonoidHom.id (A 1)) (fun n prev ↦ (ι (n + 1)).comp prev)
  have hJ_inj : ∀ n, Function.Injective (J n) := fun n ↦ by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih => exact (hι (n + 1)).comp ih
  have hJ_gen : ∀ n (i : Fin h), J n (e₁ i) = (liftGen (n + 1) i) ^ (p ^ n) := fun n i ↦ by
    induction n with
    | zero =>
      change e₁ i = (e₁ i) ^ 1
      rw [pow_one]
    | succ n ih =>
      change ι (n + 1) (J n (e₁ i)) = (liftGen (n + 2) i) ^ (p ^ (n + 1))
      rw [ih, map_pow, hlift_ι (n + 1) i, ← pow_mul, ← pow_succ']
  -- Base case: `φ 1` is injective since `e₁` is a `ZMod p`-basis of `A 1`.
  have hφ1_inj : Function.Injective (φ 1) := by
    rw [injective_iff_map_eq_one]
    intro f hf
    have hne1 : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
    have hlt : ∀ i : Fin h, (Multiplicative.toAdd f i).val < p := fun i ↦ by
      have h0 := ZMod.val_lt (Multiplicative.toAdd f i)
      simpa only [pow_one] using h0
    have hval0 : ∀ i : Fin h, (Multiplicative.toAdd f i).val = 0 :=
      he₁_indep (fun i ↦ (Multiplicative.toAdd f i).val) hlt hf
    change f = Multiplicative.ofAdd 0
    apply Multiplicative.toAdd.injective
    funext i
    exact (ZMod.val_eq_zero _).mp (hval0 i)
  -- Inductive proof that every `φ n` is injective.
  have hφ_inj : ∀ n, Function.Injective (φ n) := fun n ↦ by
    induction n with
    | zero =>
      have : Subsingleton (Multiplicative (Fin h → ZMod (p ^ 0))) := by
        rw [pow_zero]; infer_instance
      exact Function.injective_of_subsingleton _
    | succ n ih =>
      rw [injective_iff_map_eq_one]
      intro f hf
      have hne_succ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
      have hne_n : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
      let fred : Multiplicative (Fin h → ZMod (p ^ n)) :=
        Multiplicative.ofAdd fun i ↦ ((Multiplicative.toAdd f i).val : ZMod (p ^ n))
      have hfred : φ n fred = 1 := by
        have h1 : π n (φ (n + 1) f) = 1 := by rw [hf, map_one]
        rw [← h1]
        change ∏ i : Fin h, (liftGen n i) ^ ((Multiplicative.toAdd f i).val : ZMod (p ^ n)).val =
          π n (∏ i : Fin h, (liftGen (n + 1) i) ^ (Multiplicative.toAdd f i).val)
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow, hlift_π n i, ZMod.val_natCast, pow_mod_eq_pow (hkill n (liftGen n i))]
      have hfred0 : fred = 1 := ih (hfred.trans (map_one (φ n)).symm)
      have hdvd : ∀ i : Fin h, p ^ n ∣ (Multiplicative.toAdd f i).val := fun i ↦ by
        have hi : ((Multiplicative.toAdd f i).val : ZMod (p ^ n)) = 0 :=
          congrFun (congrArg Multiplicative.toAdd hfred0) i
        exact (ZMod.natCast_eq_zero_iff _ _).mp hi
      let c : Fin h → ℕ := fun i ↦ (Multiplicative.toAdd f i).val / p ^ n
      have hc_eq : ∀ i, p ^ n * c i = (Multiplicative.toAdd f i).val := fun i ↦
        Nat.mul_div_cancel' (hdvd i)
      have hc_lt : ∀ i, c i < p := fun i ↦ by
        have hlt : (Multiplicative.toAdd f i).val < p ^ n * p := by
          have h0 := ZMod.val_lt (Multiplicative.toAdd f i)
          exact lt_of_lt_of_eq h0 (pow_succ p n)
        rw [← hc_eq i] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      let g : Multiplicative (Fin h → ZMod (p ^ 1)) :=
        Multiplicative.ofAdd fun i ↦ ((c i : ℕ) : ZMod (p ^ 1))
      have hJg : J n (φ 1 g) = 1 := by
        rw [← hf]
        change J n (∏ i : Fin h, (e₁ i) ^ ((c i : ℕ) : ZMod (p ^ 1)).val) =
          ∏ i : Fin h, (liftGen (n + 1) i) ^ (Multiplicative.toAdd f i).val
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow, hJ_gen n i, ← pow_mul, ZMod.val_natCast, pow_one,
          Nat.mod_eq_of_lt (hc_lt i), hc_eq i]
      have hg1 : φ 1 g = 1 := hJ_inj n (hJg.trans (map_one (J n)).symm)
      have hg0 : g = 1 := hφ1_inj (hg1.trans (map_one (φ 1)).symm)
      apply Multiplicative.toAdd.injective
      funext i
      have hi : ((c i : ℕ) : ZMod (p ^ 1)) = 0 :=
        congrFun (congrArg Multiplicative.toAdd hg0) i
      rw [pow_one] at hi
      have hci0 : c i = 0 :=
        Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hi) (hc_lt i)
      have hval0 : (Multiplicative.toAdd f i).val = 0 := by
        rw [← hc_eq i, hci0, mul_zero]
      exact (ZMod.val_eq_zero _).mp hval0
  -- Upgrade each `φ n` to a `MulEquiv` by cardinality equality.
  have hφ_bij : ∀ n, Function.Bijective (φ n) := fun n ↦ by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have : Fintype (A n) := Fintype.ofFinite (A n)
    refine (Fintype.bijective_iff_injective_and_card (φ n)).mpr ⟨hφ_inj n, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard n]
    rw [Nat.card_eq_fintype_card]
    simp [ZMod.card, ← pow_mul, mul_comm]
  refine ⟨fun n ↦ MulEquiv.ofBijective (φ n) (hφ_bij n), fun n x ↦ ?_⟩
  change ι n (∏ i : Fin h, (liftGen n i) ^ (Multiplicative.toAdd x i).val) =
    ∏ i : Fin h, (liftGen (n + 1) i) ^
      ((p * (Multiplicative.toAdd x i).val : ℕ) : ZMod (p ^ (n + 1))).val
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
  have hlt : p * (Multiplicative.toAdd x i).val < p ^ (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (Multiplicative.toAdd x i)) hp.pos
  rw [map_pow, hlift_ι n i, ← pow_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private noncomputable def barsottiTateIsoOfLevelIso {p h₁ h₂ : ℕ} [Fact p.Prime]
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (e : ∀ n, G.level n ≅ H.level n)
    (hcomm : ∀ n, (e n).hom ≫ H.incl n = G.incl n ≫ (e (n + 1)).hom) : BarsottiTateIso G H where
  hom := { app := fun n ↦ (e n).hom, comm_incl := hcomm }
  inv :=
    { app := fun n ↦ (e n).inv
      comm_incl := fun n ↦ by
        apply (cancel_epi (e n).hom).mp
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc, hcomm n,
          Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  hom_inv_id := BarsottiTateHom.ext fun n ↦ (e n).hom_inv_id
  inv_hom_id := BarsottiTateHom.ext fun n ↦ (e n).inv_hom_id

private theorem exists_pPowerSystem_of_isEtale [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] {p h : ℕ} [Fact p.Prime]
    (G : BarsottiTateGroup R p h) (hEt : G.IsEtale) :
    have : ∀ n, Etale (G.level n).obj.obj.X.hom := (BarsottiTateGroup.isEtale_def G).mp hEt
    ∃ Φ : ∀ n, Multiplicative (Fin h → ZMod (p ^ n)) ≃* FiniteEtalePoint (G.level n),
      ∀ n x, finiteEtalePointMap (G.incl n) (Φ n x) = Φ (n + 1) (pMulEmbed p h n x) := by
  have hEtLevel : ∀ n, Etale (G.level n).obj.obj.X.hom :=
    (BarsottiTateGroup.isEtale_def G).mp hEt
  let π₁ : ∀ n, FiniteEtalePoint (G.level (n + 1)) →* FiniteEtalePoint (G.level n) := fun n ↦
    finiteEtalePointMap (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n)
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  refine exists_mulEquiv_pPowerSystem p h (fun n ↦ FiniteEtalePoint (G.level n))
    (fun n ↦ finiteEtalePointMap (G.incl n)) π₁ ?_ ?_ ?_ ?_
  · intro n
    rw [card_finiteEtalePoint_eq_finrank (G.level n) x, G.order_eq n x]
  · intro n
    have hex := G.exact_seq n 1
    rw [inclAdd_one] at hex
    exact finiteEtalePointMap_injective_of_isClosedImmersion (G.incl n) hex.isClosedImmersion_left
  · intro n
    have hsurj : Surjective ((forgetToGrp R).map (G.proj 1 n)).hom.hom.left :=
      (G.exact_seq 1 n).surjective_right
    have hsurj_eq : Surjective
        ((forgetToGrp R).map (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫
          G.proj 1 n)).hom.hom.left := by
      have hIso : IsIso ((forgetToGrp R).map
          (eqToHom (congrArg G.level (Nat.add_comm n 1)))).hom.hom.left :=
        Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) _
      rw [Functor.map_comp]
      change Surjective (((forgetToGrp R).map
          (eqToHom (congrArg G.level (Nat.add_comm n 1)))).hom.hom.left ≫
        ((forgetToGrp R).map (G.proj 1 n)).hom.hom.left)
      exact (MorphismProperty.cancel_left_of_respectsIso (@AlgebraicGeometry.Surjective)
        _ _).mpr hsurj
    exact finiteEtalePointMap_surjective_of_surjective _ hsurj_eq
  · intro n a
    dsimp only [π₁]
    rw [← MonoidHom.comp_apply, ← finiteEtalePointMap_comp]
    have hcomp : (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n) ≫ G.incl n =
        mulBy (G.level (n + 1)) p := by
      have hp1 := G.proj_comp_inclAdd 1 n
      rw [pow_one, inclAdd_one] at hp1
      have h1 : (eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫ G.proj 1 n) ≫ G.incl n =
          eqToHom (congrArg G.level (Nat.add_comm n 1)) ≫
            (G.proj 1 n ≫ G.incl n ≫ eqToHom (congrArg G.level (Nat.add_comm n 1))) ≫
            eqToHom (congrArg G.level (Nat.add_comm 1 n)) := by
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [h1, hp1, ← Category.assoc, mulBy_naturality, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    rw [hcomp, finiteEtalePointMap_mulBy]

/-- Any two étale Barsotti-Tate groups of the same height `h` over a connected finite-étale-split
ring are isomorphic. -/
theorem exists_iso_of_isEtale [IsFiniteEtaleSplit R] [ConnectedSpace (PrimeSpectrum R)]
    {p h : ℕ} [Fact p.Prime] (G₁ G₂ : BarsottiTateGroup R p h)
    (hEt₁ : G₁.IsEtale) (hEt₂ : G₂.IsEtale) :
    Nonempty (BarsottiTateIso G₁ G₂) := by
  have : ∀ n, Etale (G₁.level n).obj.obj.X.hom := (BarsottiTateGroup.isEtale_def G₁).mp hEt₁
  have : ∀ n, Etale (G₂.level n).obj.obj.X.hom := (BarsottiTateGroup.isEtale_def G₂).mp hEt₂
  obtain ⟨Φ₁, hΦ₁⟩ := exists_pPowerSystem_of_isEtale G₁ hEt₁
  obtain ⟨Φ₂, hΦ₂⟩ := exists_pPowerSystem_of_isEtale G₂ hEt₂
  let ψ : ∀ n, FiniteEtalePoint (G₁.level n) ≃* FiniteEtalePoint (G₂.level n) :=
    fun n ↦ (Φ₁ n).symm.trans (Φ₂ n)
  have hψ : ∀ n, (finiteEtalePointMap (G₂.incl n)).comp (ψ n).toMonoidHom =
      (ψ (n + 1)).toMonoidHom.comp (finiteEtalePointMap (G₁.incl n)) := fun n ↦ by
    ext a
    obtain ⟨x, rfl⟩ := (Φ₁ n).surjective a
    simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
    rw [hΦ₂ n x, hΦ₁ n x, MulEquiv.symm_apply_apply]
  let e : ∀ n, G₁.level n ≅ G₂.level n := fun n ↦
    finiteEtaleIsoConstantGroup (G₁.level n) ≪≫
      constantGroupIso R (ψ n) ≪≫
      (finiteEtaleIsoConstantGroup (G₂.level n)).symm
  refine ⟨barsottiTateIsoOfLevelIso e fun n ↦ ?_⟩
  simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  apply (cancel_mono (finiteEtaleIsoConstantGroup (G₂.level (n + 1))).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [finiteEtaleIsoConstantGroup_naturality (G₂.incl n),
    ← Category.assoc (finiteEtaleIsoConstantGroup (G₂.level n)).inv, Iso.inv_hom_id,
    Category.id_comp,
    ← Category.assoc (G₁.incl n), finiteEtaleIsoConstantGroup_naturality (G₁.incl n)]
  simp only [constantGroupIso, Category.assoc]
  rw [← constantGroupMap_comp, ← constantGroupMap_comp, hψ n]

/-- **Classification of étale Barsotti-Tate groups over connected finite-étale-split rings.** Every
étale Barsotti-Tate group `G` of height `h` over `R` is isomorphic to the constant étale
Barsotti-Tate group `(ℚ_p / ℤ_p)^h`. -/
theorem exists_iso_constantEtaleBT_of_isEtale [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] {p h : ℕ} [Fact p.Prime]
    (G : BarsottiTateGroup R p h) (hEt : G.IsEtale) :
    Nonempty (BarsottiTateIso G (constantEtaleBT R p h)) :=
  exists_iso_of_isEtale G (constantEtaleBT R p h) hEt (BarsottiTateGroup.isEtale_constantEtaleBT h)

private lemma connectedSpace_primeSpectrum_of_isLocalRing [IsLocalRing R] :
    ConnectedSpace (PrimeSpectrum R) :=
  (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one).mpr fun _ he ↦
    he.eq_zero_or_eq_one_of_isLocalRing

/-- Every étale Barsotti-Tate group of height `h` over a strictly Henselian local ring `R` is
isomorphic to `(ℚ_p / ℤ_p)^h`. -/
theorem exists_iso_constantEtaleBT_of_strictlyHenselian [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] {p h : ℕ} [Fact p.Prime]
    (G : BarsottiTateGroup R p h) (hEt : G.IsEtale) :
    Nonempty (BarsottiTateIso G (constantEtaleBT R p h)) := by
  have : ConnectedSpace (PrimeSpectrum R) := connectedSpace_primeSpectrum_of_isLocalRing
  exact exists_iso_constantEtaleBT_of_isEtale G hEt

/-- Every étale Barsotti-Tate group of height `h` over a separably closed field `k` is isomorphic
to `(ℚ_p / ℤ_p)^h`. -/
theorem exists_iso_constantEtaleBT_of_sepClosed {k : Type u} [Field k] [IsSepClosed k]
    {p h : ℕ} [Fact p.Prime] (G : BarsottiTateGroup k p h) (hEt : G.IsEtale) :
    Nonempty (BarsottiTateIso G (constantEtaleBT k p h)) := by
  have : ConnectedSpace (PrimeSpectrum k) := connectedSpace_primeSpectrum_of_isLocalRing
  exact exists_iso_constantEtaleBT_of_isEtale G hEt

end EtaleClassification

section MultiplicativeClassification

variable {R : Type u} [CommRing R]

/-- Contravariant action of Serre duality on Barsotti-Tate group isomorphisms. -/
noncomputable def serreDualIso {p h₁ h₂ : ℕ} [Fact p.Prime]
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    (e : BarsottiTateIso G H) : BarsottiTateIso (serreDual H) (serreDual G) where
  hom := serreDualMap e.hom
  inv := serreDualMap e.inv
  hom_inv_id := by rw [← serreDualMap_comp, e.inv_hom_id, serreDualMap_id]
  inv_hom_id := by rw [← serreDualMap_comp, e.hom_inv_id, serreDualMap_id]

/-- Any two multiplicative Barsotti-Tate groups of the same height `h` over a connected
finite-étale-split ring are isomorphic. -/
theorem exists_iso_of_isMultiplicative [IsFiniteEtaleSplit R] [ConnectedSpace (PrimeSpectrum R)]
    {p h : ℕ} [Fact p.Prime] (G₁ G₂ : BarsottiTateGroup R p h)
    (hM₁ : G₁.IsMultiplicative) (hM₂ : G₂.IsMultiplicative) :
    Nonempty (BarsottiTateIso G₁ G₂) := by
  have hEt₁ : (serreDual G₁).IsEtale := (BarsottiTateGroup.isMultiplicative_def G₁).mp hM₁
  have hEt₂ : (serreDual G₂).IsEtale := (BarsottiTateGroup.isMultiplicative_def G₂).mp hM₂
  obtain ⟨e⟩ := exists_iso_of_isEtale (serreDual G₁) (serreDual G₂) hEt₁ hEt₂
  exact ⟨(serreDualDualIso G₁).trans ((serreDualIso e).symm.trans (serreDualDualIso G₂).symm)⟩

/-- **Classification of multiplicative Barsotti-Tate groups over connected finite-étale-split
rings.** Every multiplicative Barsotti-Tate group `G` of height `h` over `R` is isomorphic to
`μ_{p^∞}^h`. -/
theorem exists_iso_multiplicativeBT_of_isMultiplicative [IsFiniteEtaleSplit R]
    [ConnectedSpace (PrimeSpectrum R)] {p h : ℕ} [Fact p.Prime]
    (G : BarsottiTateGroup R p h) (hM : G.IsMultiplicative) :
    Nonempty (BarsottiTateIso G (multiplicativeBT R p h)) := by
  have hEt : (serreDual G).IsEtale := (BarsottiTateGroup.isMultiplicative_def G).mp hM
  obtain ⟨e⟩ := exists_iso_constantEtaleBT_of_isEtale (serreDual G) hEt
  exact ⟨(serreDualDualIso G).trans
    ((serreDualIso e).symm.trans (constantEtaleSerreDualIso R p h))⟩

/-- Every multiplicative Barsotti-Tate group of height `h` over a strictly Henselian local ring `R`
is isomorphic to `μ_{p^∞}^h`. -/
theorem exists_iso_multiplicativeBT_of_strictlyHenselian [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] {p h : ℕ} [Fact p.Prime]
    (G : BarsottiTateGroup R p h) (hM : G.IsMultiplicative) :
    Nonempty (BarsottiTateIso G (multiplicativeBT R p h)) := by
  have : ConnectedSpace (PrimeSpectrum R) := connectedSpace_primeSpectrum_of_isLocalRing
  exact exists_iso_multiplicativeBT_of_isMultiplicative G hM

/-- Every multiplicative Barsotti-Tate group of height `h` over a separably closed field `k` is
isomorphic to `μ_{p^∞}^h`. -/
theorem exists_iso_multiplicativeBT_of_sepClosed {k : Type u} [Field k] [IsSepClosed k]
    {p h : ℕ} [Fact p.Prime] (G : BarsottiTateGroup k p h) (hM : G.IsMultiplicative) :
    Nonempty (BarsottiTateIso G (multiplicativeBT k p h)) := by
  have : ConnectedSpace (PrimeSpectrum k) := connectedSpace_primeSpectrum_of_isLocalRing
  exact exists_iso_multiplicativeBT_of_isMultiplicative G hM

end MultiplicativeClassification

end PaperLib.BarsottiTate
