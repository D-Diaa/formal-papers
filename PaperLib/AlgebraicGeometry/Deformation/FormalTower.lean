module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.FormalCompletion
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import PaperLib.AlgebraicGeometry.Deformation.ArtinianThickening
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Henselian.Basic

/-!
# Infinitesimal Subscheme Towers, Adic Formal Deformations, and Henselian Kummer Covers

Global and affine tower infrastructure for formal deformation theory on schemes, two-chart Čech
module gluing and cohomology, and equivariant Kummer cyclic cover re-trivialization:

1. **Adic thickening functors and formal-completion towers**
   (`TauCeti.AlgebraicGeometry.AdicThickeningSystem`, `AlgebraicGeometry.Scheme`): functor
   `toFunctor : ℕ ⥤ Scheme.{u}` on `AdicThickeningSystem`, composite transition compatibility and
   `isFirstOrderThickening_formalCompletion_transition_iff` on `X.formalCompletion I`, and
   `[Nontrivial R]` origin witnesses on `Spec R[X]`.
2. **Adic formal deformation towers** (`TauCeti.AlgebraicGeometry.AdicThickeningSystem`,
   `TauCeti.Deformation`): `spfZeroIso`, flat Cartesian towers `FormalDeformationTower` over
   `(AdicThickeningSystem.spf I).X n`, `ofFlatFamily`, `baseChange` along `spfMap`, and
   `IsEquivariantTowerAction` / `EquivariantTowerAction`.
3. **Two-chart Čech cohomology** (`AlgebraicGeometry.Scheme.Modules`): `Γ(X, ⊤)`-linear `δ⁰`, `Ȟ⁰`,
   `Ȟ¹`, `twoChartCocycleMap`, and binary sheaf gluing `twoChartUnionLinearEquiv`.
4. **Henselian Kummer covers** (`HenselianLocalRing`, `TauCeti`,
   `TauCeti.Deformation.ArtinLocalAlg`): tame unit roots (`exists_unit_pow_eq_of_isAlgClosed`) and
   `rootsOfUnity n`-equivariant re-trivialization of `TauCeti.standardTameCover`.

## Main declarations
- `TauCeti.AlgebraicGeometry.AdicThickeningSystem`: `toFunctor`,
  `instIsFirstOrderThickeningTransitionSucc`, `instIsThickeningToFunctorMap`,
  `instIsFirstOrderThickeningToFunctorMapSucc`, `isFirstOrderThickening_spf_transition_iff`,
  `spfZeroIso`, `spfCentralMap`.
- `AlgebraicGeometry.Scheme`: `formalCompletion.transition_toScheme`,
  `isFirstOrderThickening_formalCompletion_transition_iff`,
  `IdealSheafData.affineOriginIdealSheaf`,
  `IdealSheafData.instIsFirstOrderThickeningAffineOriginZeroOne`,
  `IdealSheafData.not_isFirstOrderThickening_affineOrigin_zero_two`.
- `TauCeti.Deformation`: `FormalDeformationTower`, `FormalDeformationTower.instIsThickeningMap`,
  `FormalDeformationTower.instIsFirstOrderThickeningMapSucc`,
  `FormalDeformationTower.ofFlatFamily`, `FormalDeformationTower.baseChange`,
  `IsEquivariantTowerAction`, `EquivariantTowerAction`.
- `AlgebraicGeometry.Scheme.Modules`: `instModuleTop`, `resLinearMap`, `twoChartCoboundary`,
  `twoChartH0`, `twoChartH1`, `twoChartCocycleMap`, `twoChartCocycleMap_surjective`,
  `twoChartUnionLinearEquiv`.
- `HenselianLocalRing`: `exists_unit_pow_eq_of_isAlgClosed`, `not_exists_rat_units_sq_eq_two`.
- `TauCeti`: `standardTameCoverScaleAlgHom`, `standardTameCoverScaleAlgEquiv`,
  `eq_standardTameCoverScaleAlgEquiv_of_map_root`, `existsUnique_standardTameCoverScaleAlgEquiv`,
  `standardTameCoverScaleAlgEquiv_comp_standardTameCoverAut`, `standardTameCoverProj`,
  `standardTameCoverDeckIso`, `exists_equivariant_standardTameCoverAlgEquiv_of_henselian`,
  `exists_equivariant_standardTameCoverSpecIso_of_henselian`.
- `TauCeti.Deformation.ArtinLocalAlg`: `exists_unit_pow_eq_of_isAlgClosed`,
  `exists_equivariant_standardTameCoverSpecIso_of_isAlgClosed`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace IsLocalRing AlgebraicGeometry
  TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u v

/-! ### Adic thickening tower functors, formal completions, and affine `spf` bases -/

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem
section Functor
variable (T : AdicThickeningSystem.{u})

/-- Underlying inductive tower functor `ℕ ⥤ Scheme.{u}` of an `AdicThickeningSystem`, sending `n`
to `T.X n` and `f : m ⟶ n` to `T.transition (leOfHom f)`. -/
def toFunctor : ℕ ⥤ Scheme.{u} where
  obj n := T.X n
  map f := T.transition (leOfHom f)
  map_id n := T.transition_refl n
  map_comp f g := (T.transition_comp (leOfHom f) (leOfHom g)).symm

/-- Explicit structural unfolding of `AdicThickeningSystem.toFunctor`. -/
theorem toFunctor_def : T.toFunctor =
    { obj := fun n ↦ T.X n
      map := fun f ↦ T.transition (leOfHom f)
      map_id := fun n ↦ T.transition_refl n
      map_comp := fun f g ↦ (T.transition_comp (leOfHom f) (leOfHom g)).symm } := rfl

/-- Object assignment of `AdicThickeningSystem.toFunctor`. -/
@[simp, grind =] theorem toFunctor_obj (n : ℕ) : T.toFunctor.obj n = T.X n := rfl

/-- Morphism assignment of `AdicThickeningSystem.toFunctor`. -/
@[simp, grind =] theorem toFunctor_map {m n : ℕ} (f : m ⟶ n) :
    T.toFunctor.map f = T.transition (leOfHom f) := rfl

/-- Every single-step composite transition `T.transition (Nat.le_succ n)` is first-order. -/
instance instIsFirstOrderThickeningTransitionSucc (n : ℕ) :
    IsFirstOrderThickening (T.transition (Nat.le_succ n)) := by
  rw [T.transition_self_succ n]; infer_instance

/-- Every transition morphism in the image of `T.toFunctor` is a thickening of schemes. -/
instance instIsThickeningToFunctorMap {m n : ℕ} (f : m ⟶ n) : IsThickening (T.toFunctor.map f) :=
  T.isThickening_transition (leOfHom f)

/-- Every single-step morphism `T.toFunctor.map (homOfLE (Nat.le_succ n))` is first-order. -/
instance instIsFirstOrderThickeningToFunctorMapSucc (n : ℕ) :
    IsFirstOrderThickening (T.toFunctor.map (homOfLE (Nat.le_succ n))) :=
  instIsFirstOrderThickeningTransitionSucc T n

end Functor

section SpfBase

/-- Every level inclusion `(spfToSpec I).app n : (spf I).X n ⟶ Spec A` is a closed immersion. -/
instance instIsClosedImmersionSpfToSpecApp {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ) :
    IsClosedImmersion ((spfToSpec I).app n) :=
  (spfToSpec_app I n).symm ▸
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))
      Ideal.Quotient.mk_surjective

/-- Compatibility of composite transitions `(spf I).transition h` (`m ≤ n`) with the closed
immersions `(spfToSpec I).app` into `Spec A`. -/
@[grind =, reassoc]
theorem spf_transition_spfToSpec_app {A : Type u} [CommRing A] (I : Ideal A) {m n : ℕ}
    (h : m ≤ n) :
    (spf I).transition h ≫ (spfToSpec I).app n = (spfToSpec I).app m := by
  induction n, h using Nat.le_induction with
  | base =>
    exact (congrArg (· ≫ (spfToSpec I).app m) ((spf I).transition_refl m)).trans
      (Category.id_comp _)
  | succ k hk ih =>
    have hnat : (spf I).ι k ≫ (spfToSpec I).app (k + 1) = (spfToSpec I).app k :=
      ((spfToSpec I).naturality k).trans (Category.comp_id _)
    exact (congrArg (· ≫ (spfToSpec I).app (k + 1)) ((spf I).transition_succ_of_le hk)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat).trans ih))

/-- For `m ≤ n`, the composite affine transition `(spf I).transition h` is a first-order
thickening of schemes if and only if `(I ^ (m + 1)) ^ 2 ≤ I ^ (n + 1)`. -/
@[simp, grind =]
theorem isFirstOrderThickening_spf_transition_iff {A : Type u} [CommRing A] (I : Ideal A)
    {m n : ℕ} (h : m ≤ n) :
    IsFirstOrderThickening ((spf I).transition h) ↔ (I ^ (m + 1)) ^ 2 ≤ I ^ (n + 1) := by
  rw [spf_transition]
  exact IsFirstOrderThickening.SpecMap_quotient_factor_iff
    (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))

/-- Canonical central-fiber isomorphism `(spf I).X 0 ≅ Spec (A ⧸ I)` induced by `I ^ 1 = I`. -/
noncomputable def spfZeroIso (A : Type u) [CommRing A] (I : Ideal A) :
    (spf I).X 0 ≅ Spec (.of (A ⧸ I)) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (Ideal.quotEquivOfEq (pow_one I).symm)).op

/-- Explicit definition of `spfZeroIso`. -/
theorem spfZeroIso_def (A : Type u) [CommRing A] (I : Ideal A) : spfZeroIso A I =
    Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (Ideal.quotEquivOfEq (pow_one I).symm)).op :=
  rfl

/-- Composing `(spfZeroIso A I).hom` with `Spec (A ⧸ I) ⟶ Spec A` recovers `(spfToSpec I).app 0`.
-/
@[simp, grind =, reassoc]
theorem spfZeroIso_hom_comp_mk (A : Type u) [CommRing A] (I : Ideal A) :
    (spfZeroIso A I).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      (spfToSpec I).app 0 :=
  ((Spec.map_comp (CommRingCat.ofHom (Ideal.Quotient.mk I))
    (CommRingCat.ofHom (Ideal.quotEquivOfEq (pow_one I).symm).toRingHom)).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)))).trans
    (spfToSpec_app I 0).symm

/-- Composing `(spfZeroIso A I).inv` with `(spfToSpec I).app 0` yields `Spec (A ⧸ I) ⟶ Spec A`. -/
@[grind =, reassoc]
theorem spfZeroIso_inv_comp_spfToSpec_zero (A : Type u) [CommRing A] (I : Ideal A) :
    (spfZeroIso A I).inv ≫ (spfToSpec I).app 0 =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  (Iso.inv_comp_eq _).mpr (spfZeroIso_hom_comp_mk A I).symm

/-- Central-fiber affine scheme morphism `Spec (B ⧸ J) ⟶ Spec (A ⧸ I)` induced by `φ : A →+* B`
satisfying `I ≤ J.comap φ`. -/
noncomputable def spfCentralMap {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
    {J : Ideal B} (φ : A →+* B) (hIJ : I ≤ J.comap φ) :
    Spec (.of (B ⧸ J)) ⟶ Spec (.of (A ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap J φ hIJ))

/-- Explicit definition of `spfCentralMap`. -/
theorem spfCentralMap_def {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
    (φ : A →+* B) (hIJ : I ≤ J.comap φ) :
    spfCentralMap φ hIJ = Spec.map (CommRingCat.ofHom (Ideal.quotientMap J φ hIJ)) := rfl

/-- Compatibility of `(spfMap φ hIJ).app 0` with `spfZeroIso` and `spfCentralMap`. -/
@[grind =, reassoc]
theorem spfMap_app_zero_comp_spfZeroIso {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
    {J : Ideal B} (φ : A →+* B) (hIJ : I ≤ J.comap φ) :
    (spfMap φ hIJ).app 0 ≫ (spfZeroIso A I).hom =
      (spfZeroIso B J).hom ≫ spfCentralMap φ hIJ :=
  (congrArg (· ≫ (spfZeroIso A I).hom) (spfMap_app φ hIJ 0)).trans <|
    (Spec.map_comp (CommRingCat.ofHom (Ideal.quotEquivOfEq (pow_one I).symm).toRingHom)
      _).symm.trans <|
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Quot.ind fun _ ↦ rfl)))).trans
        (Spec.map_comp (CommRingCat.ofHom (Ideal.quotientMap J φ hIJ))
          (CommRingCat.ofHom (Ideal.quotEquivOfEq (pow_one J).symm).toRingHom))

end SpfBase
end TauCeti.AlgebraicGeometry.AdicThickeningSystem

namespace AlgebraicGeometry.Scheme

/-- Compatibility of composite formal-completion transitions `(X.formalCompletion I).transition h`
(`m ≤ n`) with the closed immersions `formalCompletion.toScheme X I` into `X`. -/
@[simp, grind =, reassoc]
theorem formalCompletion.transition_toScheme (X : Scheme.{u}) (I : X.IdealSheafData) {m n : ℕ}
    (h : m ≤ n) :
    (X.formalCompletion I).transition h ≫ formalCompletion.toScheme X I n =
      formalCompletion.toScheme X I m := by
  rw [formalCompletion_transition, formalCompletion.toScheme_def, formalCompletion.toScheme_def]
  exact IdealSheafData.inclusion_subschemeι _

/-- Compatibility of `(X.formalCompletion I).toFunctor.map f` with `formalCompletion.toScheme`. -/
@[grind =, reassoc]
theorem formalCompletion.toFunctor_map_toScheme (X : Scheme.{u}) (I : X.IdealSheafData) {m n : ℕ}
    (f : m ⟶ n) :
    (X.formalCompletion I).toFunctor.map f ≫ formalCompletion.toScheme X I n =
      formalCompletion.toScheme X I m :=
  formalCompletion.transition_toScheme X I (leOfHom f)

/-- For `m ≤ n`, the composite transition `(X.formalCompletion I).transition h` of the formal
completion along `V(I)` is first-order if and only if `(I ^ (m + 1)) ^ 2 ≤ I ^ (n + 1)`. -/
@[simp, grind =]
theorem isFirstOrderThickening_formalCompletion_transition_iff (X : Scheme.{u})
    (I : X.IdealSheafData) {m n : ℕ} (h : m ≤ n) :
    IsFirstOrderThickening ((X.formalCompletion I).transition h) ↔
      (I ^ (m + 1)) ^ 2 ≤ I ^ (n + 1) := by
  rw [formalCompletion_transition]
  exact IsFirstOrderThickening.inclusion_iff _

namespace IdealSheafData

/-- Quasi-coherent ideal sheaf on the affine line `Spec R[X]` generated by the coordinate `X`. -/
noncomputable def affineOriginIdealSheaf (R : Type u) [CommRing R] :
    (Spec (.of R[X])).IdealSheafData :=
  ofIdealTop ((Ideal.span {(Polynomial.X : R[X])}).map (Scheme.ΓSpecIso (.of R[X])).inv.hom)

/-- Explicit definition of `affineOriginIdealSheaf`. -/
theorem affineOriginIdealSheaf_def (R : Type u) [CommRing R] : affineOriginIdealSheaf R =
    ofIdealTop ((Ideal.span {(Polynomial.X : R[X])}).map (Scheme.ΓSpecIso (.of R[X])).inv.hom) :=
  rfl

/-- Positive witness: on `Spec R[X]`, `0 → 1` of `formalCompletion` at `⟨X⟩` is first-order. -/
instance instIsFirstOrderThickeningAffineOriginZeroOne (R : Type u) [CommRing R] :
    IsFirstOrderThickening
      (((Spec (.of R[X])).formalCompletion (affineOriginIdealSheaf R)).transition
        (Nat.zero_le 1)) :=
  AdicThickeningSystem.instIsFirstOrderThickeningTransitionSucc _ 0

/-- Negative `[Nontrivial]` witness: over any nontrivial commutative ring `R`, the two-step
transition `0 → 2` of the formal completion of `Spec R[X]` along `⟨X⟩` is not first-order. -/
theorem not_isFirstOrderThickening_affineOrigin_zero_two (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsFirstOrderThickening
      (((Spec (.of R[X])).formalCompletion (affineOriginIdealSheaf R)).transition
        (Nat.zero_le 2)) := by
  rw [isFirstOrderThickening_formalCompletion_transition_iff, pow_one, affineOriginIdealSheaf_def,
    ← ofIdealTop_pow, ← ofIdealTop_pow, ← Ideal.map_pow, ← Ideal.map_pow]
  intro hle
  have hker : ofIdealTop ((Ideal.span {(Polynomial.X : R[X])} ^ 2).map
      (Scheme.ΓSpecIso (.of R[X])).inv.hom) ≤ (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X])} ^ 3)))).ker := by
    rwa [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  rw [Ideal.ofIdealTop_le_ker_Spec_map_iff, CommRingCat.hom_ofHom, Ideal.mk_ker] at hker
  have hmem := hker (Ideal.pow_mem_pow (Ideal.subset_span rfl) 2)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff 2) hq
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul'] at hcoeff; simp at hcoeff

end IdealSheafData
end AlgebraicGeometry.Scheme

/-! ### Adic formal deformation towers and equivariant actions -/

namespace TauCeti.Deformation

/-- Adic formal deformation tower of `p₀ : X₀ ⟶ Spec (A ⧸ I)` over `(A, I)` with flat levels
and Cartesian transition squares over `AdicThickeningSystem.spf I`. -/
structure FormalDeformationTower (A : Type u) [CommRing A] (I : Ideal A) {X₀ : Scheme.{u}}
    (p₀ : X₀ ⟶ Spec (.of (A ⧸ I))) where
  /-- Underlying inductive tower functor `ℕ ⥤ Scheme.{u}`. -/
  tower : ℕ ⥤ Scheme.{u}
  /-- Levelwise structure morphisms `tower.obj n ⟶ (AdicThickeningSystem.spf I).X n`. -/
  proj : ∀ n : ℕ, tower.obj n ⟶ (AdicThickeningSystem.spf I).X n
  /-- Flatness of each level projection `proj n`. -/
  flat_proj : ∀ n : ℕ, Flat (proj n)
  /-- Cartesian base-change squares `tower.obj m ≅ tower.obj n ×_{S_n} S_m` for all `m ≤ n`. -/
  isPullback_transition : ∀ {m n : ℕ} (h : m ≤ n),
    IsPullback (tower.map (homOfLE h)) (proj m) (proj n)
      ((AdicThickeningSystem.spf I).transition h)
  /-- Identification of `tower.obj 0` with the central fiber `X₀`. -/
  isoZero : tower.obj 0 ≅ X₀
  /-- Compatibility of `isoZero` with `p₀` and `AdicThickeningSystem.spfZeroIso A I`. -/
  isoZero_hom_comp : isoZero.hom ≫ p₀ = proj 0 ≫ (AdicThickeningSystem.spfZeroIso A I).hom

namespace FormalDeformationTower
section Basic
variable {A : Type u} [CommRing A] {I : Ideal A} {X₀ : Scheme.{u}} {p₀ : X₀ ⟶ Spec (.of (A ⧸ I))}

/-- Typeclass instance registering flatness of `D.proj n`. -/
instance instFlatProj (D : FormalDeformationTower A I p₀) (n : ℕ) : Flat (D.proj n) := D.flat_proj n

/-- Compatibility of tower transition morphisms with the level projections `D.proj`. -/
@[simp, grind =, reassoc]
theorem map_comp_proj (D : FormalDeformationTower A I p₀) {m n : ℕ} (h : m ≤ n) :
    D.tower.map (homOfLE h) ≫ D.proj n = D.proj m ≫ (AdicThickeningSystem.spf I).transition h :=
  (D.isPullback_transition h).w

/-- Compatibility of `D.isoZero.inv` with `D.proj 0`, `p₀`, and `(spfZeroIso A I).inv`. -/
@[simp, grind =, reassoc]
theorem isoZero_inv_comp_proj (D : FormalDeformationTower A I p₀) :
    D.isoZero.inv ≫ D.proj 0 = p₀ ≫ (AdicThickeningSystem.spfZeroIso A I).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, D.isoZero_hom_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The central fiber `p₀ : X₀ ⟶ Spec (A ⧸ I)` of any formal deformation tower is flat. -/
theorem flat_centralFiber (D : FormalDeformationTower A I p₀) : Flat p₀ := by
  have heq : p₀ = D.isoZero.inv ≫ D.proj 0 ≫ (AdicThickeningSystem.spfZeroIso A I).hom := by
    rw [← D.isoZero_hom_comp, Iso.inv_hom_id_assoc]
  rw [heq]; infer_instance

/-- Every transition `D.tower.map (homOfLE h)` (`m ≤ n`) in `D` is a thickening of schemes. -/
instance instIsThickeningMap (D : FormalDeformationTower A I p₀) {m n : ℕ} (h : m ≤ n) :
    IsThickening (D.tower.map (homOfLE h)) :=
  MorphismProperty.of_isPullback (D.isPullback_transition h).flip inferInstance

/-- Every single-step transition `D.tower.map (homOfLE (Nat.le_succ n))` is first-order. -/
instance instIsFirstOrderThickeningMapSucc (D : FormalDeformationTower A I p₀) (n : ℕ) :
    IsFirstOrderThickening (D.tower.map (homOfLE (Nat.le_succ n))) :=
  MorphismProperty.of_isPullback (D.isPullback_transition (Nat.le_succ n)).flip inferInstance

end Basic

section OfFlatFamily
variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- Algebraic formal deformation tower `n ↦ X ×_{Spec A} (spf I).X n` of a flat `f : X ⟶ Spec A`. -/
noncomputable def ofFlatFamily [hf : Flat f] : FormalDeformationTower A I
    (pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) where
  tower :=
    { obj := fun n ↦ pullback f ((AdicThickeningSystem.spfToSpec I).app n)
      map := fun {m n} g ↦ pullback.lift
        (pullback.fst f ((AdicThickeningSystem.spfToSpec I).app m))
        (pullback.snd f ((AdicThickeningSystem.spfToSpec I).app m) ≫
          (AdicThickeningSystem.spf I).transition (leOfHom g))
        (pullback.condition.trans
          ((congrArg (_ ≫ ·)
            (AdicThickeningSystem.spf_transition_spfToSpec_app I (leOfHom g)).symm).trans
            (Category.assoc _ _ _).symm))
      map_id := fun n ↦ pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((pullback.lift_snd _ _ _).trans <| (congrArg (_ ≫ ·)
          (AdicThickeningSystem.transition_refl _ n)).trans <|
          (Category.comp_id _).trans (Category.id_comp _).symm)
      map_comp := fun {k m n} g₁ g₂ ↦ pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans <| (pullback.lift_fst _ _ _).symm.trans <|
          (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm)
        ((pullback.lift_snd _ _ _).trans <| (congrArg (_ ≫ ·)
          (AdicThickeningSystem.transition_comp _ (leOfHom g₁) (leOfHom g₂)).symm).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
            (pullback.lift_snd _ _ _).symm).trans <| (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm) }
  proj n := pullback.snd f ((AdicThickeningSystem.spfToSpec I).app n)
  flat_proj n := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback f ((AdicThickeningSystem.spfToSpec I).app n)) hf
  isPullback_transition {m n} h := by
    let g := pullback.lift (pullback.fst f ((AdicThickeningSystem.spfToSpec I).app m))
      (pullback.snd f ((AdicThickeningSystem.spfToSpec I).app m) ≫
        (AdicThickeningSystem.spf I).transition h)
      (pullback.condition.trans ((congrArg (_ ≫ ·)
        (AdicThickeningSystem.spf_transition_spfToSpec_app I h).symm).trans
        (Category.assoc _ _ _).symm))
    have hfst : g ≫ pullback.fst f ((AdicThickeningSystem.spfToSpec I).app n) =
        pullback.fst f ((AdicThickeningSystem.spfToSpec I).app m) := pullback.lift_fst _ _ _
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f ((AdicThickeningSystem.spfToSpec I).app n))
    exact hfst.symm ▸ (AdicThickeningSystem.spf_transition_spfToSpec_app I h).symm ▸
      IsPullback.of_hasPullback f ((AdicThickeningSystem.spfToSpec I).app m)
  isoZero :=
    { hom := pullback.lift
        (pullback.fst f ((AdicThickeningSystem.spfToSpec I).app 0))
        (pullback.snd f ((AdicThickeningSystem.spfToSpec I).app 0) ≫
          (AdicThickeningSystem.spfZeroIso A I).hom)
        (pullback.condition.trans
          ((congrArg (_ ≫ ·) (AdicThickeningSystem.spfZeroIso_hom_comp_mk A I).symm).trans
            (Category.assoc _ _ _).symm))
      inv := pullback.lift (pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
        (pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≫
          (AdicThickeningSystem.spfZeroIso A I).inv)
        (pullback.condition.trans
          ((congrArg (_ ≫ ·)
            (AdicThickeningSystem.spfZeroIso_inv_comp_spfToSpec_zero A I).symm).trans
            (Category.assoc _ _ _).symm))
      hom_inv_id := pullback.hom_ext
        ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans <|
          (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
            (AdicThickeningSystem.spfZeroIso A I).hom_inv_id).trans <|
          (Category.comp_id _).trans (Category.id_comp _).symm)
      inv_hom_id := pullback.hom_ext
        ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans <|
          (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
        ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans <|
          (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans <|
          (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
            (AdicThickeningSystem.spfZeroIso A I).inv_hom_id).trans <|
          (Category.comp_id _).trans (Category.id_comp _).symm) }
  isoZero_hom_comp := pullback.lift_snd _ _ _

/-- Level `n` object of `ofFlatFamily I f` is the pullback along `(spfToSpec I).app n`. -/
@[simp, grind =] theorem ofFlatFamily_tower_obj [Flat f] (n : ℕ) :
    (ofFlatFamily I f).tower.obj n =
      pullback f ((AdicThickeningSystem.spfToSpec I).app n) := rfl

/-- Level `n` projection of `ofFlatFamily I f` is `pullback.snd`. -/
@[simp, grind =] theorem ofFlatFamily_proj [Flat f] (n : ℕ) :
    (ofFlatFamily I f).proj n =
      pullback.snd f ((AdicThickeningSystem.spfToSpec I).app n) := rfl

end OfFlatFamily

section BaseChange
variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

/-- Base change of `D : FormalDeformationTower A I p₀` along `φ : A →+* B` with `I ≤ J.comap φ`,
pulling each level back along `(AdicThickeningSystem.spfMap φ hIJ).app n`. -/
noncomputable def baseChange {X₀ : Scheme.{u}} {p₀ : X₀ ⟶ Spec (.of (A ⧸ I))}
    (D : FormalDeformationTower A I p₀) (φ : A →+* B) (hIJ : I ≤ J.comap φ) :
    FormalDeformationTower B J (pullback.snd p₀ (AdicThickeningSystem.spfCentralMap φ hIJ)) where
  tower :=
    { obj := fun n ↦ pullback (D.proj n) ((AdicThickeningSystem.spfMap φ hIJ).app n)
      map := fun {m n} g ↦ pullback.lift
        (pullback.fst (D.proj m) ((AdicThickeningSystem.spfMap φ hIJ).app m) ≫
          D.tower.map (homOfLE (leOfHom g)))
        (pullback.snd (D.proj m) ((AdicThickeningSystem.spfMap φ hIJ).app m) ≫
          (AdicThickeningSystem.spf J).transition (leOfHom g))
        (by rw [Category.assoc, D.map_comp_proj, ← Category.assoc, pullback.condition,
          Category.assoc, ← (AdicThickeningSystem.spfMap φ hIJ).transition_app (leOfHom g),
          Category.assoc])
      map_id := fun n ↦ pullback.hom_ext
        (by
          rw [pullback.lift_fst, Category.id_comp]
          have hid : homOfLE (leOfHom (𝟙 n)) = 𝟙 n := rfl
          rw [hid, D.tower.map_id, Category.comp_id])
        (by rw [pullback.lift_snd, AdicThickeningSystem.transition_refl, Category.comp_id,
          Category.id_comp])
      map_comp := fun {k m n} g₁ g₂ ↦ pullback.hom_ext
        (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc, ← D.tower.map_comp]; rfl)
        (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc,
          pullback.lift_snd, Category.assoc, AdicThickeningSystem.transition_comp]) }
  proj n := pullback.snd (D.proj n) ((AdicThickeningSystem.spfMap φ hIJ).app n)
  flat_proj n := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (D.proj n) ((AdicThickeningSystem.spfMap φ hIJ).app n))
    (D.flat_proj n)
  isPullback_transition {m n} h := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback (D.proj n) ((AdicThickeningSystem.spfMap φ hIJ).app n))
    rw [pullback.lift_fst, (AdicThickeningSystem.spfMap φ hIJ).transition_app h]
    exact (IsPullback.of_hasPullback (D.proj m)
      ((AdicThickeningSystem.spfMap φ hIJ).app m)).paste_horiz (D.isPullback_transition h)
  isoZero :=
    { hom := pullback.lift
        (pullback.fst (D.proj 0) ((AdicThickeningSystem.spfMap φ hIJ).app 0) ≫ D.isoZero.hom)
        (pullback.snd (D.proj 0) ((AdicThickeningSystem.spfMap φ hIJ).app 0) ≫
          (AdicThickeningSystem.spfZeroIso B J).hom)
        (by rw [Category.assoc, D.isoZero_hom_comp, ← Category.assoc, pullback.condition,
          Category.assoc, AdicThickeningSystem.spfMap_app_zero_comp_spfZeroIso, Category.assoc])
      inv := pullback.lift
        (pullback.fst p₀ (AdicThickeningSystem.spfCentralMap φ hIJ) ≫ D.isoZero.inv)
        (pullback.snd p₀ (AdicThickeningSystem.spfCentralMap φ hIJ) ≫
          (AdicThickeningSystem.spfZeroIso B J).inv)
        (by
          have hinv : AdicThickeningSystem.spfCentralMap φ hIJ ≫
              (AdicThickeningSystem.spfZeroIso A I).inv =
              (AdicThickeningSystem.spfZeroIso B J).inv ≫
                (AdicThickeningSystem.spfMap φ hIJ).app 0 := by
            rw [Iso.comp_inv_eq, Category.assoc,
              AdicThickeningSystem.spfMap_app_zero_comp_spfZeroIso, Iso.inv_hom_id_assoc]
          rw [Category.assoc, D.isoZero_inv_comp_proj, ← Category.assoc, pullback.condition,
            Category.assoc, hinv, Category.assoc])
      hom_inv_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
      inv_hom_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]) }
  isoZero_hom_comp := pullback.lift_snd _ _ _

/-- Level `n` object of `D.baseChange φ hIJ` is the pullback along `(spfMap φ hIJ).app n`. -/
@[simp, grind =] theorem baseChange_tower_obj {X₀ : Scheme.{u}} {p₀ : X₀ ⟶ Spec (.of (A ⧸ I))}
    (D : FormalDeformationTower A I p₀) (φ : A →+* B) (hIJ : I ≤ J.comap φ) (n : ℕ) :
    (D.baseChange φ hIJ).tower.obj n =
      pullback (D.proj n) ((AdicThickeningSystem.spfMap φ hIJ).app n) := rfl

/-- Level `n` projection of `D.baseChange φ hIJ` is `pullback.snd`. -/
@[simp, grind =] theorem baseChange_proj {X₀ : Scheme.{u}} {p₀ : X₀ ⟶ Spec (.of (A ⧸ I))}
    (D : FormalDeformationTower A I p₀) (φ : A →+* B) (hIJ : I ≤ J.comap φ) (n : ℕ) :
    (D.baseChange φ hIJ).proj n =
      pullback.snd (D.proj n) ((AdicThickeningSystem.spfMap φ hIJ).app n) := rfl

end BaseChange
end FormalDeformationTower

section EquivariantTower
variable {A : Type u} [CommRing A] {I : Ideal A} {X₀ : Scheme.{u}} {p₀ : X₀ ⟶ Spec (.of (A ⧸ I))}

/-- Mixin asserting that `action` on `D.tower` commutes with `D.proj` and all transitions over
`(AdicThickeningSystem.spf I).X n`. -/
class IsEquivariantTowerAction {G : Type*} [Monoid G] (D : FormalDeformationTower A I p₀)
    (baseAction : ∀ n : ℕ, G →* Aut ((AdicThickeningSystem.spf I).X n))
    (action : ∀ n : ℕ, G →* Aut (D.tower.obj n)) : Prop where
  /-- Every level automorphism commutes with `D.proj n`. -/
  hom_comp_proj : ∀ (g : G) (n : ℕ),
    (action n g).asIso.hom ≫ D.proj n = D.proj n ≫ (baseAction n g).asIso.hom
  /-- Level automorphisms commute with all transition morphisms of `D.tower`. -/
  hom_comp_map : ∀ (g : G) {m n : ℕ} (h : m ≤ n),
    (action m g).asIso.hom ≫ D.tower.map (homOfLE h) =
      D.tower.map (homOfLE h) ≫ (action n g).asIso.hom

/-- Characterization of `IsEquivariantTowerAction` by projection and transition equivariance. -/
@[grind =] theorem isEquivariantTowerAction_iff {G : Type*} [Monoid G]
    (D : FormalDeformationTower A I p₀)
    (baseAction : ∀ n : ℕ, G →* Aut ((AdicThickeningSystem.spf I).X n))
    (action : ∀ n : ℕ, G →* Aut (D.tower.obj n)) : IsEquivariantTowerAction D baseAction action ↔
      (∀ (g : G) (n : ℕ),
        (action n g).asIso.hom ≫ D.proj n = D.proj n ≫ (baseAction n g).asIso.hom) ∧
      (∀ (g : G) {m n : ℕ} (h : m ≤ n), (action m g).asIso.hom ≫ D.tower.map (homOfLE h) =
        D.tower.map (homOfLE h) ≫ (action n g).asIso.hom) :=
  ⟨fun h ↦ ⟨h.hom_comp_proj, h.hom_comp_map⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Bundled `G`-equivariant structure on `D : FormalDeformationTower A I p₀` over `baseAction`. -/
@[ext]
structure EquivariantTowerAction (G : Type*) [Monoid G] (D : FormalDeformationTower A I p₀)
    (baseAction : ∀ n : ℕ, G →* Aut ((AdicThickeningSystem.spf I).X n)) where
  /-- Levelwise monoid homomorphisms `G →* Aut (D.tower.obj n)`. -/
  action : ∀ n : ℕ, G →* Aut (D.tower.obj n)
  /-- Compatibility of `action` with `D.proj n`. -/
  hom_comp_proj : ∀ (g : G) (n : ℕ),
    (action n g).asIso.hom ≫ D.proj n = D.proj n ≫ (baseAction n g).asIso.hom
  /-- Compatibility of `action` with all transition morphisms of `D.tower`. -/
  hom_comp_map : ∀ (g : G) {m n : ℕ} (h : m ≤ n),
    (action m g).asIso.hom ≫ D.tower.map (homOfLE h) =
      D.tower.map (homOfLE h) ≫ (action n g).asIso.hom

namespace EquivariantTowerAction
/-- Every bundled `EquivariantTowerAction` satisfies `IsEquivariantTowerAction`. -/
instance instIsEquivariantTowerAction {G : Type*} [Monoid G] {D : FormalDeformationTower A I p₀}
    {baseAction : ∀ n : ℕ, G →* Aut ((AdicThickeningSystem.spf I).X n)}
    (E : EquivariantTowerAction G D baseAction) :
    IsEquivariantTowerAction D baseAction E.action := ⟨E.hom_comp_proj, E.hom_comp_map⟩

/-- Trivial `G`-equivariant action on `D` over the trivial base action. -/
def trivial (G : Type*) [Monoid G] (D : FormalDeformationTower A I p₀) :
    EquivariantTowerAction G D (fun _ ↦ 1) where
  action _ := 1
  hom_comp_proj _ _ := by simp
  hom_comp_map _ _ := by simp

/-- Level `n` action homomorphism of `EquivariantTowerAction.trivial` is `1`. -/
@[simp, grind =] theorem trivial_action (G : Type*) [Monoid G] (D : FormalDeformationTower A I p₀)
    (n : ℕ) : (trivial G D).action n = 1 := rfl
end EquivariantTowerAction
end EquivariantTower

end TauCeti.Deformation

/-! ### Two-chart Čech differential, $H^0$ gluing, and $H^1$ module -/

namespace AlgebraicGeometry.Scheme.Modules
section TwoChartCech
variable {X : Scheme.{u}} (M : X.Modules)

/-- Canonical `Γ(X, ⊤)`-module structure on sections `Γ(M, U)` over any open `U : X.Opens`. -/
noncomputable instance (priority := 900) instModuleTop (U : X.Opens) : Module Γ(X, ⊤) Γ(M, U) :=
  Module.compHom Γ(M, U) (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- Restriction of sections of `M : X.Modules` along `U ≤ V`, bundled as a `Γ(X, ⊤)`-linear map. -/
noncomputable def resLinearMap {U V : X.Opens} (h : U ≤ V) : Γ(M, V) →ₗ[Γ(X, ⊤)] Γ(M, U) where
  toFun := M.presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' r s := by
    change M.presheaf.map (homOfLE h).op
        ((X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r) • s) =
      (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) • M.presheaf.map (homOfLE h).op s
    rw [M.map_smul, ← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

/-- Explicit structural unfolding of `resLinearMap`. -/
theorem resLinearMap_def {U V : X.Opens} (h : U ≤ V) : resLinearMap M h =
    { toFun := M.presheaf.map (homOfLE h).op, map_add' := map_add _,
      map_smul' := (resLinearMap M h).map_smul' } := rfl

/-- Applying `resLinearMap M h` restricts sections along `M.presheaf.map (homOfLE h).op`. -/
@[simp, grind =] theorem resLinearMap_apply {U V : X.Opens} (h : U ≤ V) (s : Γ(M, V)) :
    resLinearMap M h s = M.presheaf.map (homOfLE h).op s := rfl

/-- Two-chart Čech differential `δ⁰ : Γ(M, U₀) × Γ(M, U₁) →ₗ[Γ(X, ⊤)] Γ(M, U₀ ⊓ U₁)`. -/
noncomputable def twoChartCoboundary (U₀ U₁ : X.Opens) :
    (Γ(M, U₀) × Γ(M, U₁)) →ₗ[Γ(X, ⊤)] Γ(M, U₀ ⊓ U₁) :=
  (resLinearMap M inf_le_left).comp (LinearMap.fst Γ(X, ⊤) Γ(M, U₀) Γ(M, U₁)) -
    (resLinearMap M inf_le_right).comp (LinearMap.snd Γ(X, ⊤) Γ(M, U₀) Γ(M, U₁))

/-- Explicit definition of `twoChartCoboundary`. -/
theorem twoChartCoboundary_def (U₀ U₁ : X.Opens) : twoChartCoboundary M U₀ U₁ =
    (resLinearMap M inf_le_left).comp (LinearMap.fst Γ(X, ⊤) Γ(M, U₀) Γ(M, U₁)) -
      (resLinearMap M inf_le_right).comp (LinearMap.snd Γ(X, ⊤) Γ(M, U₀) Γ(M, U₁)) := rfl

/-- Applying `twoChartCoboundary M U₀ U₁` computes the difference of restrictions to `U₀ ⊓ U₁`. -/
@[simp, grind =] theorem twoChartCoboundary_apply (U₀ U₁ : X.Opens) (p : Γ(M, U₀) × Γ(M, U₁)) :
    twoChartCoboundary M U₀ U₁ p =
      M.presheaf.map (homOfLE inf_le_left).op p.1 -
        M.presheaf.map (homOfLE inf_le_right).op p.2 := rfl

/-- Zeroth two-chart Čech submodule `Ȟ⁰({U₀, U₁}, M) = ker(δ⁰)`. -/
noncomputable def twoChartH0 (U₀ U₁ : X.Opens) : Submodule Γ(X, ⊤) (Γ(M, U₀) × Γ(M, U₁)) :=
  LinearMap.ker (twoChartCoboundary M U₀ U₁)

/-- Explicit definition of `twoChartH0`. -/
theorem twoChartH0_def (U₀ U₁ : X.Opens) :
    twoChartH0 M U₀ U₁ = LinearMap.ker (twoChartCoboundary M U₀ U₁) := rfl

/-- Membership in `twoChartH0 M U₀ U₁` means agreement of restrictions on `U₀ ⊓ U₁`. -/
@[simp, grind =] theorem mem_twoChartH0_iff (U₀ U₁ : X.Opens) (p : Γ(M, U₀) × Γ(M, U₁)) :
    p ∈ twoChartH0 M U₀ U₁ ↔ M.presheaf.map (homOfLE inf_le_left).op p.1 =
      M.presheaf.map (homOfLE inf_le_right).op p.2 := by
  rw [twoChartH0_def, LinearMap.mem_ker, twoChartCoboundary_apply, sub_eq_zero]

/-- First two-chart Čech `Γ(X, ⊤)`-module `Ȟ¹({U₀, U₁}, M) = Γ(M, U₀ ⊓ U₁) ⧸ im(δ⁰)`. -/
abbrev twoChartH1 (U₀ U₁ : X.Opens) : Type u :=
  Γ(M, U₀ ⊓ U₁) ⧸ LinearMap.range (twoChartCoboundary M U₀ U₁)

/-- Quotient projection `Γ(M, U₀ ⊓ U₁) →ₗ[Γ(X, ⊤)] twoChartH1 M U₀ U₁`. -/
noncomputable def twoChartCocycleMap (U₀ U₁ : X.Opens) :
    Γ(M, U₀ ⊓ U₁) →ₗ[Γ(X, ⊤)] twoChartH1 M U₀ U₁ :=
  Submodule.mkQ (LinearMap.range (twoChartCoboundary M U₀ U₁))

/-- Explicit definition of `twoChartCocycleMap`. -/
theorem twoChartCocycleMap_def (U₀ U₁ : X.Opens) :
    twoChartCocycleMap M U₀ U₁ = Submodule.mkQ (LinearMap.range (twoChartCoboundary M U₀ U₁)) := rfl

/-- The quotient map `twoChartCocycleMap M U₀ U₁` onto `twoChartH1 M U₀ U₁` is surjective. -/
theorem twoChartCocycleMap_surjective (U₀ U₁ : X.Opens) :
    Function.Surjective (twoChartCocycleMap M U₀ U₁) := Submodule.mkQ_surjective _

/-- A section on `U₀ ⊓ U₁` vanishes in `twoChartH1 M U₀ U₁` iff it is a difference of restrictions
from `U₀` and `U₁`. -/
@[grind =] theorem twoChartCocycleMap_eq_zero_iff (U₀ U₁ : X.Opens) (z : Γ(M, U₀ ⊓ U₁)) :
    twoChartCocycleMap M U₀ U₁ z = 0 ↔ ∃ (s₀ : Γ(M, U₀)) (s₁ : Γ(M, U₁)),
      M.presheaf.map (homOfLE inf_le_left).op s₀ -
        M.presheaf.map (homOfLE inf_le_right).op s₁ = z := by
  rw [twoChartCocycleMap_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range]
  exact ⟨fun ⟨⟨s₀, s₁⟩, h⟩ ↦ ⟨s₀, s₁, h⟩, fun ⟨s₀, s₁, h⟩ ↦ ⟨⟨s₀, s₁⟩, h⟩⟩

/-- Every Čech coboundary `twoChartCoboundary M U₀ U₁ p` maps to `0` in `twoChartH1 M U₀ U₁`. -/
@[grind =]
theorem twoChartCocycleMap_twoChartCoboundary (U₀ U₁ : X.Opens) (p : Γ(M, U₀) × Γ(M, U₁)) :
    twoChartCocycleMap M U₀ U₁ (twoChartCoboundary M U₀ U₁ p) = 0 := by
  rw [twoChartCocycleMap_eq_zero_iff]; exact ⟨p.1, p.2, rfl⟩

/-- Sheaf gluing `Γ(X, ⊤)`-linear isomorphism `Γ(M, U₀ ⊔ U₁) ≃ₗ[Γ(X, ⊤)] twoChartH0 M U₀ U₁`. -/
noncomputable def twoChartUnionLinearEquiv (U₀ U₁ : X.Opens) :
    Γ(M, U₀ ⊔ U₁) ≃ₗ[Γ(X, ⊤)] twoChartH0 M U₀ U₁ :=
  let fwd : Γ(M, U₀ ⊔ U₁) →ₗ[Γ(X, ⊤)] twoChartH0 M U₀ U₁ :=
    LinearMap.codRestrict (twoChartH0 M U₀ U₁)
      ((resLinearMap M le_sup_left).prod (resLinearMap M le_sup_right)) fun s ↦ by
        rw [mem_twoChartH0_iff]
        change M.presheaf.map (homOfLE inf_le_left).op (M.presheaf.map (homOfLE le_sup_left).op s) =
          M.presheaf.map (homOfLE inf_le_right).op (M.presheaf.map (homOfLE le_sup_right).op s)
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
          ← M.presheaf.map_comp]; rfl
  let c : PullbackCone (M.presheaf.map (homOfLE inf_le_left : U₀ ⊓ U₁ ⟶ U₀).op)
      (M.presheaf.map (homOfLE inf_le_right : U₀ ⊓ U₁ ⟶ U₁).op) :=
    PullbackCone.mk (W := AddCommGrpCat.of (twoChartH0 M U₀ U₁))
      (AddCommGrpCat.ofHom { toFun := fun p ↦ p.1.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
      (AddCommGrpCat.ofHom { toFun := fun p ↦ p.1.2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
      (by ext p; exact (mem_twoChartH0_iff M U₀ U₁ p.1).mp p.2)
  let hc := TopCat.Sheaf.isLimitPullbackCone ⟨M.presheaf, M.isSheaf⟩ U₀ U₁
  LinearEquiv.mk fwd (hc.lift c)
    (fun s ↦ by
      let toH0Cat : (TopCat.Sheaf.interUnionPullbackCone ⟨M.presheaf, M.isSheaf⟩ U₀ U₁).pt ⟶
          AddCommGrpCat.of (twoChartH0 M U₀ U₁) := AddCommGrpCat.ofHom fwd.toAddMonoidHom
      have hid : toH0Cat ≫ hc.lift c = 𝟙 _ := PullbackCone.IsLimit.hom_ext hc
        (by rw [Category.assoc, hc.fac c WalkingCospan.left, Category.id_comp]; rfl)
        (by rw [Category.assoc, hc.fac c WalkingCospan.right, Category.id_comp]; rfl)
      exact ConcreteCategory.congr_hom hid s)
    (fun p ↦ by
      have h₁ : M.presheaf.map (homOfLE le_sup_left).op (hc.lift c p) = p.1.1 :=
        ConcreteCategory.congr_hom (hc.fac c WalkingCospan.left) p
      have h₂ : M.presheaf.map (homOfLE le_sup_right).op (hc.lift c p) = p.1.2 :=
        ConcreteCategory.congr_hom (hc.fac c WalkingCospan.right) p
      exact Subtype.ext (Prod.ext h₁ h₂))

/-- Explicit description of the underlying linear map of `twoChartUnionLinearEquiv`. -/
theorem twoChartUnionLinearEquiv_def (U₀ U₁ : X.Opens) :
    (twoChartUnionLinearEquiv M U₀ U₁).toLinearMap = LinearMap.codRestrict (twoChartH0 M U₀ U₁)
      ((resLinearMap M le_sup_left).prod (resLinearMap M le_sup_right))
      (fun s ↦ (twoChartUnionLinearEquiv M U₀ U₁ s).2) := rfl

/-- First component of `twoChartUnionLinearEquiv M U₀ U₁ s` is the restriction of `s` to `U₀`. -/
@[simp, grind =] theorem twoChartUnionLinearEquiv_apply_fst (U₀ U₁ : X.Opens) (s : Γ(M, U₀ ⊔ U₁)) :
    (twoChartUnionLinearEquiv M U₀ U₁ s).1.1 = M.presheaf.map (homOfLE le_sup_left).op s := rfl

/-- Second component of `twoChartUnionLinearEquiv M U₀ U₁ s` is the restriction of `s` to `U₁`. -/
@[simp, grind =] theorem twoChartUnionLinearEquiv_apply_snd (U₀ U₁ : X.Opens) (s : Γ(M, U₀ ⊔ U₁)) :
    (twoChartUnionLinearEquiv M U₀ U₁ s).1.2 = M.presheaf.map (homOfLE le_sup_right).op s := rfl

/-- Restricting the glued section `(twoChartUnionLinearEquiv M U₀ U₁).symm p` to `U₀` gives
`p.1.1`. -/
@[simp, grind =]
theorem presheaf_map_le_sup_left_twoChartUnionLinearEquiv_symm (U₀ U₁ : X.Opens)
    (p : twoChartH0 M U₀ U₁) :
    M.presheaf.map (homOfLE le_sup_left).op ((twoChartUnionLinearEquiv M U₀ U₁).symm p) = p.1.1 :=
  congrArg (fun q : twoChartH0 M U₀ U₁ ↦ q.1.1)
    ((twoChartUnionLinearEquiv M U₀ U₁).apply_symm_apply p)

/-- Restricting the glued section `(twoChartUnionLinearEquiv M U₀ U₁).symm p` to `U₁` gives
`p.1.2`. -/
@[simp, grind =]
theorem presheaf_map_le_sup_right_twoChartUnionLinearEquiv_symm (U₀ U₁ : X.Opens)
    (p : twoChartH0 M U₀ U₁) :
    M.presheaf.map (homOfLE le_sup_right).op ((twoChartUnionLinearEquiv M U₀ U₁).symm p) = p.1.2 :=
  congrArg (fun q : twoChartH0 M U₀ U₁ ↦ q.1.2)
    ((twoChartUnionLinearEquiv M U₀ U₁).apply_symm_apply p)
end TwoChartCech
end AlgebraicGeometry.Scheme.Modules

/-! ### Henselian unit root extraction and `standardTameCover` re-trivialization -/

namespace HenselianLocalRing

/-- Over a Henselian local ring `R` with algebraically closed residue field and invertible
exponent `n : R`, every unit `u : Rˣ` admits an `n`-th root in `Rˣ`. -/
theorem exists_unit_pow_eq_of_isAlgClosed {R : Type*} [CommRing R] [HenselianLocalRing R]
    [IsAlgClosed (ResidueField R)] {n : ℕ} (hn : IsUnit (n : R)) (u : Rˣ) :
    ∃ z : Rˣ, z ^ n = u := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦
    not_isUnit_zero (by rwa [h0, Nat.cast_zero] at hn)
  let u₀ : (ResidueField R)ˣ := Units.map (residue R).toMonoidHom u
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (u₀ : ResidueField R) hn_pos
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ u₀.ne_zero (by rw [← hc₀, h0, zero_pow hn_pos.ne'])
  obtain ⟨x₀, hx₀_res⟩ := residue_surjective (R := R) c₀
  have hx₀_unit : IsUnit x₀ := (residue_ne_zero_iff_isUnit x₀).mp (hx₀_res.symm ▸ hc₀_ne)
  obtain ⟨x, hx_pow, -⟩ :=
    TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq (u := (u : R)) hn hx₀_unit
      (by rw [hx₀_res]; exact hc₀)
  have hx_unit : IsUnit x := IsUnit.of_mul_eq_one (x ^ (n - 1) * ↑u⁻¹)
    (by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn_pos, hx_pow, Units.mul_inv])
  exact ⟨hx_unit.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hx_pow])⟩

/-- Negative `[Nontrivial]` witness: over Henselian `ℚ`, `2 : ℚˣ` has no square root in `ℚˣ`. -/
theorem not_exists_rat_units_sq_eq_two : ¬ ∃ z : ℚˣ, z ^ 2 = Units.mk0 2 two_ne_zero := by
  rintro ⟨z, hz⟩
  have hval : (z.val : ℚ) ^ 2 = 2 := by rw [← Units.val_pow_eq_pow_val, hz]; rfl
  have hint : z.val.num ^ 2 = 2 * (z.val.den : ℤ) ^ 2 := by
    rw [← Rat.num_div_den z.val, div_pow] at hval
    exact_mod_cast (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr z.val.den_nz))).mp hval
  have hnat : z.val.num.natAbs ^ 2 = 2 * z.val.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨z.val.den ^ 2, hnat⟩
  have hb_eq : z.val.den ^ 2 = 2 * k ^ 2 := by
    refine (Nat.mul_right_inj (by omega : 2 ≠ 0)).mp ?_
    calc 2 * z.val.den ^ 2 = (2 * k) ^ 2 := by rw [← hk, hnat]
      _ = 2 * (2 * k ^ 2) := by ring
  exact Nat.not_coprime_of_dvd_of_dvd (by omega) ⟨k, hk⟩
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hb_eq⟩) z.val.reduced

end HenselianLocalRing

namespace TauCeti
section StandardTameCoverScale
open Polynomial
variable {R : Type u} [CommRing R]

/-- When `z ^ n * u = v`, `z * root (X ^ n - C u)` is a root of `X ^ n - C v` in
`standardTameCover R u n`. -/
theorem eval₂_mul_root_X_pow_sub_C {u v : R} {n : ℕ} (z : R) (hz : z ^ n * u = v) :
    eval₂ (Algebra.ofId R (standardTameCover R u n)).toRingHom
      (algebraMap R (standardTameCover R u n) z * AdjoinRoot.root (X ^ n - C u))
      (X ^ n - C v) = 0 := by
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]
  change (algebraMap R (standardTameCover R u n) z * AdjoinRoot.root (X ^ n - C u)) ^ n -
      algebraMap R (standardTameCover R u n) v = 0
  rw [mul_pow, ← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
    ← map_mul, hz, sub_self]

/-- `R`-algebra homomorphism `standardTameCover R v n →ₐ[R] standardTameCover R u n` sending the
canonical root `t_v` to `z * t_u` whenever `z ^ n * u = v`. -/
noncomputable def standardTameCoverScaleAlgHom {u v : R} {n : ℕ} (z : R) (hz : z ^ n * u = v) :
    standardTameCover R v n →ₐ[R] standardTameCover R u n :=
  AdjoinRoot.liftAlgHom (X ^ n - C v) (Algebra.ofId R (standardTameCover R u n))
    (algebraMap R (standardTameCover R u n) z * AdjoinRoot.root (X ^ n - C u))
    (eval₂_mul_root_X_pow_sub_C z hz)

/-- Explicit definition of `standardTameCoverScaleAlgHom`. -/
theorem standardTameCoverScaleAlgHom_def {u v : R} {n : ℕ} (z : R) (hz : z ^ n * u = v) :
    standardTameCoverScaleAlgHom z hz =
      AdjoinRoot.liftAlgHom (X ^ n - C v) (Algebra.ofId R (standardTameCover R u n))
        (algebraMap R (standardTameCover R u n) z * AdjoinRoot.root (X ^ n - C u))
        (eval₂_mul_root_X_pow_sub_C z hz) := rfl

/-- Evaluating `standardTameCoverScaleAlgHom z hz` on the canonical root scales by `z`. -/
@[simp, grind =] theorem standardTameCoverScaleAlgHom_root {u v : R} {n : ℕ} (z : R)
    (hz : z ^ n * u = v) :
    standardTameCoverScaleAlgHom z hz (AdjoinRoot.root (X ^ n - C v)) =
      algebraMap R (standardTameCover R u n) z * AdjoinRoot.root (X ^ n - C u) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `R`-algebra isomorphism `standardTameCover R v n ≃ₐ[R] standardTameCover R u n` induced by a
unit `z : Rˣ` satisfying `(z : R) ^ n * u = v`. -/
noncomputable def standardTameCoverScaleAlgEquiv {u v : R} {n : ℕ} (z : Rˣ)
    (hz : (z : R) ^ n * u = v) : standardTameCover R v n ≃ₐ[R] standardTameCover R u n :=
  AlgEquiv.ofAlgHom (standardTameCoverScaleAlgHom (z : R) hz)
    (standardTameCoverScaleAlgHom ((z⁻¹ : Rˣ) : R)
      (by rw [← hz, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, standardTameCoverScaleAlgHom_root, map_mul,
        AlgHom.commutes]
      rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, standardTameCoverScaleAlgHom_root, map_mul,
        AlgHom.commutes]
      rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]))

/-- Underlying `AlgHom` of `standardTameCoverScaleAlgEquiv z hz`. -/
theorem standardTameCoverScaleAlgEquiv_def {u v : R} {n : ℕ} (z : Rˣ) (hz : (z : R) ^ n * u = v) :
    (standardTameCoverScaleAlgEquiv z hz).toAlgHom = standardTameCoverScaleAlgHom (z : R) hz := rfl

/-- Evaluating `standardTameCoverScaleAlgEquiv z hz` on the canonical root scales by `z`. -/
@[simp, grind =] theorem standardTameCoverScaleAlgEquiv_root {u v : R} {n : ℕ} (z : Rˣ)
    (hz : (z : R) ^ n * u = v) :
    standardTameCoverScaleAlgEquiv z hz (AdjoinRoot.root (X ^ n - C v)) =
      algebraMap R (standardTameCover R u n) (z : R) * AdjoinRoot.root (X ^ n - C u) :=
  standardTameCoverScaleAlgHom_root (z : R) hz

/-- Evaluating `(standardTameCoverScaleAlgEquiv z hz).symm` on the canonical root scales by `z⁻¹`.
-/
@[simp, grind =] theorem standardTameCoverScaleAlgEquiv_symm_root {u v : R} {n : ℕ} (z : Rˣ)
    (hz : (z : R) ^ n * u = v) :
    (standardTameCoverScaleAlgEquiv z hz).symm (AdjoinRoot.root (X ^ n - C u)) =
      algebraMap R (standardTameCover R v n) ((z⁻¹ : Rˣ) : R) * AdjoinRoot.root (X ^ n - C v) :=
  standardTameCoverScaleAlgHom_root (u := v) (v := u) ((z⁻¹ : Rˣ) : R)
    (by rw [← hz, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul])

/-- Uniqueness of `standardTameCoverScaleAlgEquiv z hz` among `R`-algebra isomorphisms sending
`t_v` to `z * t_u`. -/
theorem eq_standardTameCoverScaleAlgEquiv_of_map_root {u v : R} {n : ℕ} (z : Rˣ)
    (hz : (z : R) ^ n * u = v) (e : standardTameCover R v n ≃ₐ[R] standardTameCover R u n)
    (he : e (AdjoinRoot.root (X ^ n - C v)) =
      algebraMap R (standardTameCover R u n) (z : R) * AdjoinRoot.root (X ^ n - C u)) :
    e = standardTameCoverScaleAlgEquiv z hz := by
  ext x
  have hhom : e.toAlgHom = (standardTameCoverScaleAlgEquiv z hz).toAlgHom :=
    AdjoinRoot.algHom_ext (by
      simp only [AlgEquiv.coe_toAlgHom]; rw [he, standardTameCoverScaleAlgEquiv_root])
  exact AlgHom.congr_fun hhom x

/-- Existence and uniqueness of an `R`-algebra isomorphism
`standardTameCover R v n ≃ₐ[R] standardTameCover R u n` sending `t_v` to `z * t_u`. -/
theorem existsUnique_standardTameCoverScaleAlgEquiv {u v : R} {n : ℕ} (z : Rˣ)
    (hz : (z : R) ^ n * u = v) :
    ∃! e : standardTameCover R v n ≃ₐ[R] standardTameCover R u n,
      e (AdjoinRoot.root (X ^ n - C v)) =
        algebraMap R (standardTameCover R u n) (z : R) * AdjoinRoot.root (X ^ n - C u) :=
  ⟨standardTameCoverScaleAlgEquiv z hz, standardTameCoverScaleAlgEquiv_root z hz,
    eq_standardTameCoverScaleAlgEquiv_of_map_root z hz⟩

/-- Every unit-scaling isomorphism `standardTameCoverScaleAlgEquiv` commutes with the
`rootsOfUnity n R`-action `TauCeti.standardTameCoverAut`. -/
theorem standardTameCoverScaleAlgEquiv_comp_standardTameCoverAut {u v : R} {n : ℕ} (z : Rˣ)
    (hz : (z : R) ^ n * u = v) (ζ : rootsOfUnity n R) :
    (standardTameCoverScaleAlgEquiv z hz).toAlgHom.comp (standardTameCoverAut v ζ).toAlgHom =
      (standardTameCoverAut u ζ).toAlgHom.comp
        (standardTameCoverScaleAlgEquiv z hz).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, standardTameCoverAut_root, map_mul,
    AlgEquiv.commutes, standardTameCoverScaleAlgEquiv_root]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm ((ζ : Rˣ) : R) (z : R)]

/-- Pointwise equivariance of `standardTameCoverScaleAlgEquiv` with respect to
`standardTameCoverAut`. -/
@[simp, grind =] theorem standardTameCoverScaleAlgEquiv_standardTameCoverAut_apply {u v : R}
    {n : ℕ} (z : Rˣ) (hz : (z : R) ^ n * u = v) (ζ : rootsOfUnity n R)
    (x : standardTameCover R v n) :
    standardTameCoverScaleAlgEquiv z hz (standardTameCoverAut v ζ x) =
      standardTameCoverAut u ζ (standardTameCoverScaleAlgEquiv z hz x) :=
  AlgHom.congr_fun (standardTameCoverScaleAlgEquiv_comp_standardTameCoverAut z hz ζ) x

/-- Affine Kummer cyclic cover projection `Spec (standardTameCover R u n) ⟶ Spec R`. -/
noncomputable def standardTameCoverProj (u : R) (n : ℕ) :
    Spec (.of (standardTameCover R u n)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (standardTameCover R u n)))

/-- Explicit definition of `standardTameCoverProj`. -/
theorem standardTameCoverProj_def (u : R) (n : ℕ) : standardTameCoverProj u n =
    Spec.map (CommRingCat.ofHom (algebraMap R (standardTameCover R u n))) := rfl

/-- Contravariant deck automorphism on `Spec (standardTameCover R u n)` over `Spec R` induced by
`TauCeti.standardTameCoverAut u ζ` for `ζ : rootsOfUnity n R`. -/
noncomputable def standardTameCoverDeckIso (u : R) {n : ℕ} (ζ : rootsOfUnity n R) :
    Spec (.of (standardTameCover R u n)) ≅ Spec (.of (standardTameCover R u n)) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (standardTameCoverAut u ζ).toRingEquiv).op

/-- Explicit definition of `standardTameCoverDeckIso`. -/
theorem standardTameCoverDeckIso_def (u : R) {n : ℕ} (ζ : rootsOfUnity n R) :
    standardTameCoverDeckIso u ζ =
      Scheme.Spec.mapIso
        (RingEquiv.toCommRingCatIso (standardTameCoverAut u ζ).toRingEquiv).op := rfl

/-- Every deck automorphism `standardTameCoverDeckIso u ζ` commutes with
`standardTameCoverProj u n`. -/
@[simp, grind =, reassoc]
theorem standardTameCoverDeckIso_hom_comp_proj (u : R) {n : ℕ} (ζ : rootsOfUnity n R) :
    (standardTameCoverDeckIso u ζ).hom ≫ standardTameCoverProj u n = standardTameCoverProj u n := by
  change Spec.map (CommRingCat.ofHom (standardTameCoverAut u ζ).toRingEquiv.toRingHom) ≫ _ = _
  rw [standardTameCoverProj_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
    (RingHom.ext (standardTameCoverAut u ζ).commutes)

/-- The deck automorphism for `1 : rootsOfUnity n R` is the identity isomorphism. -/
@[simp, grind =] theorem standardTameCoverDeckIso_one (u : R) (n : ℕ) :
    standardTameCoverDeckIso u (1 : rootsOfUnity n R) = Iso.refl _ := by
  ext : 1
  change Spec.map (CommRingCat.ofHom
    (standardTameCoverAut u (1 : rootsOfUnity n R)).toRingEquiv.toRingHom) = _
  rw [map_one]; exact Spec.map_id (CommRingCat.of (standardTameCover R u n))

/-- The inverse of `standardTameCoverDeckIso u ζ` is `standardTameCoverDeckIso u ζ⁻¹`. -/
@[simp, grind =] theorem standardTameCoverDeckIso_symm (u : R) {n : ℕ} (ζ : rootsOfUnity n R) :
    (standardTameCoverDeckIso u ζ).symm = standardTameCoverDeckIso u ζ⁻¹ := by
  ext : 1
  change Spec.map (CommRingCat.ofHom (standardTameCoverAut u ζ).symm.toRingEquiv.toRingHom) =
    Spec.map (CommRingCat.ofHom (standardTameCoverAut u ζ⁻¹).toRingEquiv.toRingHom)
  rw [map_inv, AlgEquiv.aut_inv]

/-- Deck composition law on `Spec (standardTameCover R u n)`. -/
theorem standardTameCoverDeckIso_mul (u : R) {n : ℕ} (ζ₁ ζ₂ : rootsOfUnity n R) :
    (standardTameCoverDeckIso u (ζ₁ * ζ₂)).hom =
      (standardTameCoverDeckIso u ζ₁).hom ≫ (standardTameCoverDeckIso u ζ₂).hom := by
  change Spec.map (CommRingCat.ofHom
      (standardTameCoverAut u (ζ₁ * ζ₂)).toRingEquiv.toRingHom) =
    Spec.map (CommRingCat.ofHom (standardTameCoverAut u ζ₁).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (standardTameCoverAut u ζ₂).toRingEquiv.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, map_mul]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun _ ↦ rfl)

end StandardTameCoverScale

section StandardTameCoverHenselian
variable {R : Type u} [CommRing R] [HenselianLocalRing R] [IsAlgClosed (ResidueField R)]

/-- Over a Henselian local ring `R` with algebraically closed residue field and invertible
exponent `n : R`, any two unit Kummer covers `standardTameCover R v n` and
`standardTameCover R u n` admit a `rootsOfUnity n R`-equivariant `R`-algebra isomorphism. -/
theorem exists_equivariant_standardTameCoverAlgEquiv_of_henselian {n : ℕ} (hn : IsUnit (n : R))
    (u v : Rˣ) :
    ∃ e : standardTameCover R (v : R) n ≃ₐ[R] standardTameCover R (u : R) n,
      ∀ (ζ : rootsOfUnity n R) (x : standardTameCover R (v : R) n),
        e (standardTameCoverAut (v : R) ζ x) = standardTameCoverAut (u : R) ζ (e x) := by
  obtain ⟨z, hz⟩ := HenselianLocalRing.exists_unit_pow_eq_of_isAlgClosed hn (v * u⁻¹)
  have hzu : (z : R) ^ n * (u : R) = (v : R) := by
    have hval : ((z ^ n * u : Rˣ) : R) = (v : R) := by rw [hz, inv_mul_cancel_right]
    rwa [Units.val_mul, Units.val_pow_eq_pow_val] at hval
  exact ⟨standardTameCoverScaleAlgEquiv z hzu,
    standardTameCoverScaleAlgEquiv_standardTameCoverAut_apply z hzu⟩

/-- Over a Henselian local ring `R` with algebraically closed residue field and invertible
exponent `n : R`, any two unit Kummer covers `Spec (standardTameCover R u n)` and
`Spec (standardTameCover R v n)` are `rootsOfUnity n R`-equivariantly isomorphic over `Spec R`. -/
theorem exists_equivariant_standardTameCoverSpecIso_of_henselian {n : ℕ} (hn : IsUnit (n : R))
    (u v : Rˣ) :
    ∃ e : Spec (.of (standardTameCover R (u : R) n)) ≅
        Spec (.of (standardTameCover R (v : R) n)),
      e.hom ≫ standardTameCoverProj (v : R) n = standardTameCoverProj (u : R) n ∧
        ∀ ζ : rootsOfUnity n R,
          (standardTameCoverDeckIso (u : R) ζ).hom ≫ e.hom =
            e.hom ≫ (standardTameCoverDeckIso (v : R) ζ).hom := by
  obtain ⟨eAlg, heq⟩ := exists_equivariant_standardTameCoverAlgEquiv_of_henselian hn u v
  refine ⟨Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso eAlg.toRingEquiv).op, ?_, fun ζ ↦ ?_⟩
  · change Spec.map (CommRingCat.ofHom eAlg.toRingEquiv.toRingHom) ≫ _ = _
    rw [standardTameCoverProj_def, standardTameCoverProj_def, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext eAlg.commutes)
  · change Spec.map (CommRingCat.ofHom (standardTameCoverAut (u : R) ζ).toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom eAlg.toRingEquiv.toRingHom) =
      Spec.map (CommRingCat.ofHom eAlg.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (standardTameCoverAut (v : R) ζ).toRingEquiv.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun x ↦ (heq ζ x).symm)

end StandardTameCoverHenselian
end TauCeti

namespace TauCeti.Deformation.ArtinLocalAlg

/-- Tame unit `n`-th root extraction in `A : ArtinLocalAlg W k` over an algebraically closed
residue field `k` when `(n : k)` is invertible. -/
theorem exists_unit_pow_eq_of_isAlgClosed {W : Type u} [CommRing W] {k : Type v} [Field k]
    [IsAlgClosed k] [Algebra W k] {n : ℕ} (hn : IsUnit (n : k)) (A : ArtinLocalAlg W k)
    (u : A.obj.leftˣ) : ∃ z : A.obj.leftˣ, z ^ n = u := by
  have hn_A : IsUnit (n : A.obj.left) :=
    isUnit_iff_augmentation_ne_zero.mpr (by rw [map_natCast]; exact hn.ne_zero)
  have : IsAlgClosed (ResidueField A.obj.left) :=
    IsAlgClosed.of_ringEquiv k _ A.residueFieldAlgEquiv.symm.toRingEquiv
  exact HenselianLocalRing.exists_unit_pow_eq_of_isAlgClosed hn_A u

/-- `rootsOfUnity n`-equivariant re-trivialization of unit Kummer covers
`Spec (standardTameCover A.obj.left u n)` over `A : ArtinLocalAlg W k` when `k` is algebraically
closed and `(n : k)` is invertible. -/
theorem exists_equivariant_standardTameCoverSpecIso_of_isAlgClosed {W : Type u} [CommRing W]
    {k : Type v} [Field k] [IsAlgClosed k] [Algebra W k] {n : ℕ} (hn : IsUnit (n : k))
    (A : ArtinLocalAlg W k) (u v : A.obj.leftˣ) :
    ∃ e : Spec (.of (standardTameCover A.obj.left (u : A.obj.left) n)) ≅
        Spec (.of (standardTameCover A.obj.left (v : A.obj.left) n)),
      e.hom ≫ standardTameCoverProj (v : A.obj.left) n =
        standardTameCoverProj (u : A.obj.left) n ∧
        ∀ ζ : rootsOfUnity n A.obj.left,
          (standardTameCoverDeckIso (u : A.obj.left) ζ).hom ≫ e.hom =
            e.hom ≫ (standardTameCoverDeckIso (v : A.obj.left) ζ).hom := by
  have hn_A : IsUnit (n : A.obj.left) :=
    isUnit_iff_augmentation_ne_zero.mpr (by rw [map_natCast]; exact hn.ne_zero)
  have : IsAlgClosed (ResidueField A.obj.left) :=
    IsAlgClosed.of_ringEquiv k _ A.residueFieldAlgEquiv.symm.toRingEquiv
  exact exists_equivariant_standardTameCoverSpecIso_of_henselian hn_A u v

end TauCeti.Deformation.ArtinLocalAlg
