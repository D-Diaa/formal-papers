module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtale
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.OrzechProperty
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Quotient

/-!
# Cotangent Spaces and Lie Algebras of Finite Group Schemes

This module develops the cotangent space and Lie algebra of finite locally free commutative group
schemes over a commutative ring `R`.

## Main definitions

- `PaperLib.BarsottiTate.cotangentSpace`, `PaperLib.BarsottiTate.lieAlgebra`,
  `PaperLib.BarsottiTate.cotangentSpaceMap`, `PaperLib.BarsottiTate.lieAlgebraMap`: the cotangent
  space `ω_H` and Lie algebra `Lie(H)` of a finite group scheme `H` and their functorial maps.
- `PaperLib.BarsottiTate.lieAlgebraEquivDualCotangent`,
  `PaperLib.BarsottiTate.cotangentSpaceBaseChangeEquiv`,
  `PaperLib.BarsottiTate.cotangentSpaceProdEquiv`: duality with `ω_H^*`, base change, and binary
  product decompositions.
- `PaperLib.BarsottiTate.cotangentSpaceConnectedEquiv`,
  `PaperLib.BarsottiTate.lieAlgebraConnectedEquiv`: invariance under passage to the identity
  connected component over a Henselian local ring.

## Main results

- `PaperLib.BarsottiTate.subsingleton_cotangentSpace_of_etale`,
  `PaperLib.BarsottiTate.cotangentSpaceMap_addHom`,
  `PaperLib.BarsottiTate.cotangentSpaceMap_mulBy`,
  `PaperLib.BarsottiTate.lieAlgebraMap_addHom`, `PaperLib.BarsottiTate.lieAlgebraMap_mulBy`:
  vanishing on étale group schemes and additivity on morphisms and multiplication by `n`.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, Ch. II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

private noncomputable abbrev hopfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

/-! ## Section 1: Cotangent Space and Lie Algebra of Finite Group Schemes -/

section CotangentAndLie

variable {R : Type u} [CommRing R]

/-- The cotangent space `ω_H = I_H / I_H^2` at the identity of a finite locally free commutative
group scheme `H` over `R`. -/
noncomputable abbrev cotangentSpace (H : FiniteGroupScheme R) : Type u :=
  TauCeti.Bialgebra.CotangentSpace R (coordinateHopfAlgebra R H)

/-- The Lie algebra `Lie(H) = Der_R(O(H), R)` of a finite locally free commutative group scheme
`H` over `R`. -/
noncomputable abbrev lieAlgebra (H : FiniteGroupScheme R) : Type u :=
  Derivation R (coordinateHopfAlgebra R H)
    (TauCeti.Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R H) R)

/-- Contravariant `R`-linear map on cotangent spaces induced by a morphism `f : G ⟶ H`. -/
noncomputable def cotangentSpaceMap {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    cotangentSpace H →ₗ[R] cotangentSpace G :=
  TauCeti.Bialgebra.cotangentSpaceMap
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f))

/-- Canonical `R`-linear equivalence `Lie(H) ≃ₗ[R] Hom_R(ω_H, R)`. -/
noncomputable def lieAlgebraEquivDualCotangent (H : FiniteGroupScheme R) :
    lieAlgebra H ≃ₗ[R] Module.Dual R (cotangentSpace H) :=
  (Derivation.cotangentLinearEquiv (R := R) (A := coordinateHopfAlgebra R H) (B := R)).symm

/-- Covariant `R`-linear map on Lie algebras induced by a morphism `f : G ⟶ H`. -/
noncomputable def lieAlgebraMap {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    lieAlgebra G →ₗ[R] lieAlgebra H :=
  (lieAlgebraEquivDualCotangent H).symm.toLinearMap ∘ₗ
    Derivation.dualCotangentMap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)) ∘ₗ
    (lieAlgebraEquivDualCotangent G).toLinearMap

theorem cotangentSpaceMap_cotangentMap {G H : FiniteGroupScheme R} (f : G ⟶ H)
    (a : coordinateHopfAlgebra R H) :
    cotangentSpaceMap f (TauCeti.Bialgebra.cotangentMap R (coordinateHopfAlgebra R H) a) =
      TauCeti.Bialgebra.cotangentMap R (coordinateHopfAlgebra R G)
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f) a) :=
  TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap _ a

@[simp] theorem cotangentSpaceMap_id (H : FiniteGroupScheme R) :
    cotangentSpaceMap (𝟙 H) = LinearMap.id := by
  ext x
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R (coordinateHopfAlgebra R H) x
  rw [cotangentSpaceMap_cotangentMap, coordHopfMap_id]
  rfl

theorem cotangentSpaceMap_comp {G H K : FiniteGroupScheme R} (f : G ⟶ H) (g : H ⟶ K) :
    cotangentSpaceMap (f ≫ g) = cotangentSpaceMap f ∘ₗ cotangentSpaceMap g := by
  ext x
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R (coordinateHopfAlgebra R K) x
  simp only [LinearMap.comp_apply, cotangentSpaceMap_cotangentMap, coordHopfMap_comp,
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply]

private lemma dualCotangentMap_eq_comp {A A' : Type u} [CommRing A] [CommRing A']
    [Bialgebra R A] [Bialgebra R A'] (φ : A →ₐc[R] A')
    (f : Module.Dual R (TauCeti.Bialgebra.CotangentSpace R A')) :
    Derivation.dualCotangentMap φ f = f ∘ₗ TauCeti.Bialgebra.cotangentSpaceMap φ := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := A) (B := R)).injective
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap,
    Derivation.cotangentLinearEquiv_comp_cotangentSpaceMap]

@[simp] theorem lieAlgebraMap_id (H : FiniteGroupScheme R) :
    lieAlgebraMap (𝟙 H) = LinearMap.id := by
  ext D a
  simp only [lieAlgebraMap, coordHopfMap_id,
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id, Derivation.dualCotangentMap_id,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, LinearEquiv.symm_apply_apply]

theorem lieAlgebraMap_comp {G H K : FiniteGroupScheme R} (f : G ⟶ H) (g : H ⟶ K) :
    lieAlgebraMap (f ≫ g) = lieAlgebraMap g ∘ₗ lieAlgebraMap f := by
  ext D a
  simp only [lieAlgebraMap, coordHopfMap_comp,
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, Derivation.dualCotangentMap_comp,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- Cotangent space equivalence induced by an isomorphism `e : G ≅ H`. -/
noncomputable def cotangentSpaceIso {G H : FiniteGroupScheme R} (e : G ≅ H) :
    cotangentSpace H ≃ₗ[R] cotangentSpace G :=
  LinearEquiv.ofLinearMap (cotangentSpaceMap e.hom) (cotangentSpaceMap e.inv)
    (by rw [← cotangentSpaceMap_comp, Iso.hom_inv_id, cotangentSpaceMap_id])
    (by rw [← cotangentSpaceMap_comp, Iso.inv_hom_id, cotangentSpaceMap_id])

/-- Lie algebra equivalence induced by an isomorphism `e : G ≅ H`. -/
noncomputable def lieAlgebraIso {G H : FiniteGroupScheme R} (e : G ≅ H) :
    lieAlgebra G ≃ₗ[R] lieAlgebra H :=
  LinearEquiv.ofLinearMap (lieAlgebraMap e.hom) (lieAlgebraMap e.inv)
    (by rw [← lieAlgebraMap_comp, Iso.inv_hom_id, lieAlgebraMap_id])
    (by rw [← lieAlgebraMap_comp, Iso.hom_inv_id, lieAlgebraMap_id])

@[simp] theorem cotangentSpaceIso_apply {G H : FiniteGroupScheme R} (e : G ≅ H)
    (x : cotangentSpace H) : cotangentSpaceIso e x = cotangentSpaceMap e.hom x := by
  simp [cotangentSpaceIso]

@[simp] theorem cotangentSpaceIso_symm_apply {G H : FiniteGroupScheme R} (e : G ≅ H)
    (x : cotangentSpace G) : (cotangentSpaceIso e).symm x = cotangentSpaceMap e.inv x := by
  simp [cotangentSpaceIso]

@[simp] theorem lieAlgebraIso_apply {G H : FiniteGroupScheme R} (e : G ≅ H)
    (D : lieAlgebra G) : lieAlgebraIso e D = lieAlgebraMap e.hom D := by
  simp [lieAlgebraIso]

@[simp] theorem lieAlgebraIso_symm_apply {G H : FiniteGroupScheme R} (e : G ≅ H)
    (D : lieAlgebra H) : (lieAlgebraIso e).symm D = lieAlgebraMap e.inv D := by
  simp [lieAlgebraIso]

/-- The cotangent space of a zero group scheme is trivial. -/
theorem subsingleton_cotangentSpace_of_isZero {G : FiniteGroupScheme R} (hG : IsZero G) :
    Subsingleton (cotangentSpace G) := by
  let A := coordinateHopfAlgebra R G
  let uc : A ⟶ A := ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom R A.obj).comp (Bialgebra.counitBialgHom R A.obj)))
  have huc : uc = 𝟙 A := by
    apply Quiver.Hom.op_inj
    apply (hopfEquiv R).functor.map_injective
    have hZ : IsZero ((hopfEquiv R).functor.obj (op A)) :=
      IsZero.of_iso hG ((hopfEquiv R).counitIso.app G)
    exact hZ.eq_of_src _ _
  have hmap : ∀ a : A, algebraMap R A (Coalgebra.counit (R := R) a) = a := fun a ↦ by
    have hx := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m a) huc
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_id, BialgHom.id_apply] at hx
    exact hx
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A x
  obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A y
  rw [TauCeti.Bialgebra.cotangentMap_apply, TauCeti.Bialgebra.cotangentMap_apply]
  congr 1; apply Subtype.ext; dsimp only; rw [hmap a, hmap b, sub_self, sub_self]

@[simp] theorem cotangentSpaceMap_zeroHom (G H : FiniteGroupScheme R) :
    cotangentSpaceMap (zeroHom G H) = 0 := by
  have hfac : zeroHom G H = (isZero_trivialObj R).from_ G ≫ (isZero_trivialObj R).to_ H := by
    have h1 : (isZero_trivialObj R).from_ G = zeroHom G (trivialObj R) :=
      (isZero_trivialObj R).eq_of_tgt _ _
    rw [h1, zeroHom_comp]
  have : Subsingleton (cotangentSpace (trivialObj R)) :=
    subsingleton_cotangentSpace_of_isZero (isZero_trivialObj R)
  rw [hfac, cotangentSpaceMap_comp]
  ext x
  rw [LinearMap.comp_apply, Subsingleton.elim (cotangentSpaceMap ((isZero_trivialObj R).to_ H) x) 0,
    map_zero, LinearMap.zero_apply]

@[simp] theorem lieAlgebraMap_zeroHom (G H : FiniteGroupScheme R) :
    lieAlgebraMap (zeroHom G H) = 0 := by
  ext D a
  simp only [lieAlgebraMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
  have hzero : Derivation.dualCotangentMap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (zeroHom G H))) = 0 := by
    ext f x
    rw [dualCotangentMap_eq_comp]
    change f (cotangentSpaceMap (zeroHom G H) x) = 0
    rw [cotangentSpaceMap_zeroHom, LinearMap.zero_apply, map_zero]
  rw [hzero, LinearMap.zero_apply, map_zero]

/-- If `H` is finite étale over `Spec R`, then its cotangent space vanishes. -/
theorem subsingleton_cotangentSpace_of_etale (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    Subsingleton (cotangentSpace H) := by
  let A := coordinateHopfAlgebra R H
  have hEt : Algebra.Etale R A := (etale_hom_iff_algebraEtale H).mp inferInstance
  have hSubΩ : Subsingleton Ω[A⁄R] := hEt.formallyEtale.subsingleton_kaehlerDifferential
  have hsmul : ∀ (a : A) (x : cotangentSpace H),
      a • x = Coalgebra.counit (R := R) a • x := by
    intro a x
    obtain ⟨y, rfl⟩ := (TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent_surjective x
    rw [← map_smul, ← algebraMap_smul A (Coalgebra.counit (R := R) a), ← map_smul,
      Ideal.toCotangent_eq]
    have hmem : a - algebraMap R A (Coalgebra.counit (R := R) a) ∈
        TauCeti.Bialgebra.AugmentationIdeal R A := by
      change Coalgebra.counit (R := R) (a - algebraMap R A (Coalgebra.counit (R := R) a)) = 0
      simp
    have hdiff : (a * y.1) - (algebraMap R A (Coalgebra.counit (R := R) a) * y.1) =
        (a - algebraMap R A (Coalgebra.counit (R := R) a)) * y.1 := by ring
    change (a * y.1) - (algebraMap R A (Coalgebra.counit (R := R) a) * y.1) ∈
      TauCeti.Bialgebra.AugmentationIdeal R A ^ 2
    rw [hdiff, sq]
    exact Ideal.mul_mem_mul hmem y.2
  let D : Derivation R A (cotangentSpace H) :=
    { toLinearMap := TauCeti.Bialgebra.cotangentMap R A
      map_one_eq_zero' := TauCeti.Bialgebra.cotangentMap_one R A
      leibniz' := fun a b ↦ by
        rw [TauCeti.Bialgebra.cotangentMap_mul, hsmul a, hsmul b] }
  have hD : ∀ a : A, D a = 0 := fun a ↦ by
    have hdesc : D.liftKaehlerDifferential (KaehlerDifferential.D R A a) = D a :=
      D.liftKaehlerDifferential_comp_D a
    rw [← hdesc, Subsingleton.elim (KaehlerDifferential.D R A a) 0, map_zero]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A x
  obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A y
  exact (hD a).trans (hD b).symm

/-- If `H` is finite étale over `Spec R`, then its Lie algebra vanishes. -/
theorem subsingleton_lieAlgebra_of_etale (H : FiniteGroupScheme R) [Etale H.obj.obj.X.hom] :
    Subsingleton (lieAlgebra H) := by
  have : Subsingleton (cotangentSpace H) := subsingleton_cotangentSpace_of_etale H
  exact (lieAlgebraEquivDualCotangent H).injective.subsingleton

/-- A surjective bialgebra homomorphism whose kernel lies inside the square of the augmentation
ideal induces a linear isomorphism on cotangent spaces. -/
theorem bijective_cotangentSpaceMap_of_surjective_of_ker_le_sq
    {A B : Type u} [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]
    (q : A →ₐc[R] B) (hsurj : Function.Surjective q)
    (hker : RingHom.ker q.toAlgHom.toRingHom ≤ TauCeti.Bialgebra.AugmentationIdeal R A ^ 2) :
    Function.Bijective (TauCeti.Bialgebra.cotangentSpaceMap q) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, ha⟩, rfl⟩ := (TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent_surjective x
    have hqa : q a ∈ TauCeti.Bialgebra.AugmentationIdeal R B := by
      have hc := LinearMap.congr_fun (CoalgHom.counit_comp q.toCoalgHom) a
      exact hc.trans ha
    rw [← TauCeti.Bialgebra.cotangentMap_augmentation R A ⟨a, ha⟩,
      TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap,
      TauCeti.Bialgebra.cotangentMap_augmentation R B ⟨q a, hqa⟩,
      Ideal.toCotangent_eq_zero] at hx
    have hIB_le : TauCeti.Bialgebra.AugmentationIdeal R B ≤
        Ideal.map q.toAlgHom.toRingHom (TauCeti.Bialgebra.AugmentationIdeal R A) := by
      intro b hb
      obtain ⟨c, rfl⟩ := hsurj b
      have hc : c - algebraMap R A (Coalgebra.counit (R := R) c) ∈
          TauCeti.Bialgebra.AugmentationIdeal R A := by
        change Coalgebra.counit (R := R) (c - algebraMap R A (Coalgebra.counit (R := R) c)) = 0
        simp
      have hqc : q (c - algebraMap R A (Coalgebra.counit (R := R) c)) = q c := by
        rw [map_sub, AlgHomClass.commutes]
        have hco : Coalgebra.counit (R := R) (q c) = Coalgebra.counit (R := R) c :=
          LinearMap.congr_fun (CoalgHom.counit_comp q.toCoalgHom) c
        rw [← hco, show Coalgebra.counit (R := R) (q c) = 0 from hb, map_zero, sub_zero]
      rw [← hqc]
      exact Ideal.mem_map_of_mem _ hc
    have hmem : q a ∈ Ideal.map q.toAlgHom.toRingHom
        (TauCeti.Bialgebra.AugmentationIdeal R A ^ 2) := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hIB_le 2 hx
    rw [Ideal.mem_map_iff_of_surjective q.toAlgHom.toRingHom hsurj] at hmem
    obtain ⟨z, hz, hqz⟩ := hmem
    have hdiff : a - z ∈ RingHom.ker q.toAlgHom.toRingHom := by
      change q (a - z) = 0
      rw [map_sub, show q z = q a from hqz, sub_self]
    rw [Ideal.toCotangent_eq_zero]
    change a ∈ TauCeti.Bialgebra.AugmentationIdeal R A ^ 2
    have : a = (a - z) + z := by ring
    rw [this]
    exact Ideal.add_mem _ (hker hdiff) hz
  · intro y
    obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R B y
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨TauCeti.Bialgebra.cotangentMap R A a,
      TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap q a⟩

private noncomputable def bialgCotangentEquivOfIso {A B : Type u} [CommRing A] [CommRing B]
    [Bialgebra R A] [Bialgebra R B] (e : A ≃ₐc[R] B) :
    TauCeti.Bialgebra.CotangentSpace R A ≃ₗ[R] TauCeti.Bialgebra.CotangentSpace R B :=
  LinearEquiv.ofLinearMap
    (TauCeti.Bialgebra.cotangentSpaceMap (e : A →ₐc[R] B))
    (TauCeti.Bialgebra.cotangentSpaceMap (e.symm : B →ₐc[R] A))
    (by
      ext y
      obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R B y
      simp [TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap])
    (by
      ext x
      obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A x
      simp [TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap])

private lemma bialgCotangentBaseChange_proj_eq {S A : Type u} [CommRing S]
    [CommRing A] [Algebra R S] [Bialgebra R A] (w : S ⊗[R] A)
    (hw : w ∈ TauCeti.Bialgebra.AugmentationIdeal S (S ⊗[R] A)) :
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S)
      (LinearMap.id - (Algebra.linearMap R A).comp (Coalgebra.counit (R := R))) w = w := by
  let pA : A →ₗ[R] A :=
    LinearMap.id - (Algebra.linearMap R A).comp (Coalgebra.counit (R := R))
  have hdiff : ∀ z : S ⊗[R] A,
      z - TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) pA z =
        (Coalgebra.counit (R := S) z) ⊗ₜ[R] (1 : A) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, ← sub_add_sub_comm, hx, hy, TensorProduct.add_tmul]
    | tmul s a =>
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, pA,
        LinearMap.sub_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
        TensorProduct.tmul_sub, sub_sub_cancel, TensorProduct.counit_tmul,
        Algebra.algebraMap_eq_smul_one]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rfl
  have hdiffw := hdiff w
  have hw0 : Coalgebra.counit (R := S) w = 0 := hw
  rw [hw0, TensorProduct.zero_tmul] at hdiffw
  exact (sub_eq_zero.mp hdiffw).symm

private lemma bialgCotangentBaseChange_mul_proj_zero {S A : Type u} [CommRing S]
    [CommRing A] [Algebra R S] [Bialgebra R A] (u v : S ⊗[R] A) :
    let pA : A →ₗ[R] A :=
      LinearMap.id - (Algebra.linearMap R A).comp (Coalgebra.counit (R := R))
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S)
      (TauCeti.Bialgebra.cotangentMap R A)
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) pA u *
        TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) pA v) = 0 := by
  intro pA
  have hpA_mem : ∀ a : A, pA a ∈ TauCeti.Bialgebra.AugmentationIdeal R A := fun a ↦ by
    change Coalgebra.counit (R := R) (a - algebraMap R A (Coalgebra.counit (R := R) a)) = 0
    simp
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => rw [map_add, add_mul, map_add, hu₁, hu₂, add_zero]
  | tmul s a =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, add_zero]
    | tmul t b =>
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
      have hsq : pA a * pA b ∈ TauCeti.Bialgebra.AugmentationIdeal R A ^ 2 := by
        rw [sq]; exact Ideal.mul_mem_mul (hpA_mem a) (hpA_mem b)
      have h0 : TauCeti.Bialgebra.cotangentMap R A (pA a * pA b) = 0 := by
        rw [TauCeti.Bialgebra.cotangentMap_augmentation R A
          ⟨pA a * pA b, Ideal.mul_mem_left _ _ (hpA_mem b)⟩, Ideal.toCotangent_eq_zero]
        exact hsq
      rw [h0, TensorProduct.tmul_zero]

private lemma bialgBaseChange_sub_counit_tmul {S A : Type u} [CommRing S]
    [CommRing A] [Algebra R S] [Bialgebra R A] (s : S) (a : A) :
    s ⊗ₜ[R] a - algebraMap S (S ⊗[R] A) (Coalgebra.counit (R := S) (s ⊗ₜ[R] a)) =
      s ⊗ₜ[R] (a - algebraMap R A (Coalgebra.counit (R := R) a)) := by
  rw [TensorProduct.counit_tmul, TensorProduct.tmul_sub, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one (R := R) (A := A), TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  congr 1

private noncomputable def bialgCotangentBaseChangeEquiv {S A : Type u} [CommRing S] [CommRing A]
    [Algebra R S] [Bialgebra R A] :
    S ⊗[R] TauCeti.Bialgebra.CotangentSpace R A ≃ₗ[S]
      TauCeti.Bialgebra.CotangentSpace S (S ⊗[R] A) := by
  let IA := TauCeti.Bialgebra.AugmentationIdeal R A
  let ISA := TauCeti.Bialgebra.AugmentationIdeal S (S ⊗[R] A)
  let inc : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  have hle : IA ≤ ISA.comap inc := fun a ha ↦ by
    change Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] a) = 0
    change Coalgebra.counit (R := R) a = 0 at ha
    rw [TensorProduct.counit_tmul, ha, zero_smul]
  let j : IA.Cotangent →ₗ[R] ISA.Cotangent := Ideal.mapCotangent IA ISA inc hle
  let fwd : S ⊗[R] IA.Cotangent →ₗ[S] ISA.Cotangent :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s ↦ s • j
        map_add' := fun s₁ s₂ ↦ by ext x; simp [add_smul]
        map_smul' := fun r s ↦ by
          ext x
          change (r • s) • j x = r • (s • j x)
          rw [smul_assoc] }
  let gA : S ⊗[R] A →ₗ[S] S ⊗[R] IA.Cotangent :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id (TauCeti.Bialgebra.cotangentMap R A)
  let bwd : ISA.Cotangent →ₗ[S] S ⊗[R] IA.Cotangent :=
    Ideal.Cotangent.lift ((gA.comp (ISA.restrictScalars S).subtype))
      (fun u v ↦ by
        change gA (u.1 * v.1) = 0
        rw [← bialgCotangentBaseChange_proj_eq u.1 u.2, ← bialgCotangentBaseChange_proj_eq v.1 v.2]
        exact bialgCotangentBaseChange_mul_proj_zero u.1 v.1)
  have hbwd_mk : ∀ (s : S) (a : A),
      bwd (TauCeti.Bialgebra.cotangentMap S (S ⊗[R] A) (s ⊗ₜ[R] a)) =
        s ⊗ₜ[R] TauCeti.Bialgebra.cotangentMap R A a := fun s a ↦ by
    rw [TauCeti.Bialgebra.cotangentMap_apply, Ideal.Cotangent.lift_toCotangent]
    change gA (s ⊗ₜ[R] a - algebraMap S (S ⊗[R] A) (Coalgebra.counit (R := S) (s ⊗ₜ[R] a))) = _
    rw [bialgBaseChange_sub_counit_tmul]
    simp only [gA, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
      TauCeti.Bialgebra.cotangentMap_augmentation R A
        ⟨a - algebraMap R A (Coalgebra.counit (R := R) a), by simp⟩,
      TauCeti.Bialgebra.cotangentMap_apply]
  have hfwd_tmul : ∀ (s : S) (a : A),
      fwd (s ⊗ₜ[R] TauCeti.Bialgebra.cotangentMap R A a) =
        TauCeti.Bialgebra.cotangentMap S (S ⊗[R] A) (s ⊗ₜ[R] a) := fun s a ↦ by
    rw [TauCeti.Bialgebra.cotangentMap_apply, TauCeti.Bialgebra.cotangentMap_apply]
    change s • j (IA.toCotangent ⟨a - algebraMap R A (Coalgebra.counit (R := R) a), _⟩) = _
    rw [Ideal.mapCotangent_toCotangent, ← algebraMap_smul (S ⊗[R] A) s, ← map_smul]
    congr 1; apply Subtype.ext
    change algebraMap S (S ⊗[R] A) s *
        (1 ⊗ₜ[R] (a - algebraMap R A (Coalgebra.counit (R := R) a))) = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
    exact (bialgBaseChange_sub_counit_tmul s a).symm
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext y
    obtain ⟨z, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective S (S ⊗[R] A) y
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at hu hv ⊢
      rw [hu, hv]
    | tmul s a =>
      rw [LinearMap.comp_apply, LinearMap.id_apply, hbwd_mk, hfwd_tmul]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R A x
    rw [LinearMap.comp_apply, LinearMap.id_apply, hfwd_tmul, hbwd_mk]

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private noncomputable def coordHopfBaseChangeIso {S : Type u} [CommRing S] (φ : R →+* S)
    (H : FiniteGroupScheme R) :
    let _ : Algebra R S := φ.toAlgebra
    coordinateHopfAlgebra S ((baseChangeFiniteGroupScheme φ).obj H) ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S (coordinateHopfAlgebra R H) := by
  let _ : Algebra R S := φ.toAlgebra
  let A := coordinateHopfAlgebra R H
  let eH : (hopfEquiv R).functor.obj (op A) ≅ H := (hopfEquiv R).counitIso.app H
  let eSpec : (baseChangeFiniteGroupScheme φ).obj ((hopfEquiv R).functor.obj (op A)) ≅
      (hopfEquiv S).functor.obj (op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A)) :=
    (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp S)).preimageIso
      (((baseChangeForgetToGrpIso φ).app ((hopfEquiv R).functor.obj (op A))) ≪≫
        (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.mapIso
          ((functorCompιIso R).app (op A)) ≪≫
        AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := S) A.obj ≪≫
        ((functorCompιIso S).app
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A))).symm)
  let eG : (baseChangeFiniteGroupScheme φ).obj H ≅
      (hopfEquiv S).functor.obj (op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A)) :=
    (baseChangeFiniteGroupScheme φ).mapIso eH.symm ≪≫ eSpec
  exact ((hopfEquiv S).inverse.mapIso eG).unop.symm ≪≫
    ((hopfEquiv S).unitIso.app (op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A))).unop

/-- Base change compatibility of the cotangent space along any ring homomorphism `φ : R →+* S`:
`S ⊗[R] ω_H ≃ₗ[S] ω_{H_S}`. -/
noncomputable def cotangentSpaceBaseChangeEquiv {S : Type u} [CommRing S] (φ : R →+* S)
    (H : FiniteGroupScheme R) :
    let _ : Algebra R S := φ.toAlgebra
    S ⊗[R] cotangentSpace H ≃ₗ[S] cotangentSpace ((baseChangeFiniteGroupScheme φ).obj H) := by
  let _ : Algebra R S := φ.toAlgebra
  let eIso := (coordHopfBaseChangeIso φ H).symm
  let eBialg : (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S
      (coordinateHopfAlgebra R H)) ≃ₐc[S]
      coordinateHopfAlgebra S ((baseChangeFiniteGroupScheme φ).obj H) :=
    BialgEquiv.ofBijective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eIso.hom)
      (ConcreteCategory.bijective_of_isIso eIso.hom)
  exact (bialgCotangentBaseChangeEquiv (R := R) (S := S)
    (A := coordinateHopfAlgebra R H)).trans (bialgCotangentEquivOfIso eBialg)

private noncomputable def biproductInl (G H : FiniteGroupScheme R) :
    G ⟶ prodFiniteGroupScheme G H := prodLift (𝟙 G) (zeroHom G H)

private noncomputable def biproductInr (G H : FiniteGroupScheme R) :
    H ⟶ prodFiniteGroupScheme G H := prodLift (zeroHom H G) (𝟙 H)

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma prodCoordLift_surjective (G H : FiniteGroupScheme R) :
    Function.Surjective (Algebra.TensorProduct.lift
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap (prodFst G H))).toAlgHom
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap (prodSnd G H))).toAlgHom
      (fun _ _ ↦ Commute.all _ _)) := by
  let A := coordinateHopfAlgebra R G
  let B := coordinateHopfAlgebra R H
  let C := coordinateHopfAlgebra R (prodFiniteGroupScheme G H)
  let ψ : A ⊗[R] B →ₐ[R] C := Algebra.TensorProduct.lift
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (prodFst G H))).toAlgHom
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (prodSnd G H))).toAlgHom
    (fun _ _ ↦ Commute.all _ _)
  suffices IsIso (CommRingCat.ofHom ψ.toRingHom) by
    exact (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom ψ.toRingHom)).2
  suffices hSpecIso : IsIso (Spec.map (CommRingCat.ofHom ψ.toRingHom)) by
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom ψ.toRingHom).op) := hSpecIso
    have : IsIso (CommRingCat.ofHom ψ.toRingHom).op :=
      isIso_of_fully_faithful Scheme.Spec (CommRingCat.ofHom ψ.toRingHom).op
    exact isIso_of_op (CommRingCat.ofHom ψ.toRingHom)
  let specIso : ∀ X : FiniteGroupScheme R,
      X.obj.obj.X.left ≅ Spec (CommRingCat.of (coordinateHopfAlgebra R X).obj) := fun X ↦
    (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _).mapIso ((hopfEquiv R).counitIso.app X).symm ≪≫
      (Grp.forget _ ⋙ Over.forget _).mapIso
        ((functorCompιIso R).app (op (coordinateHopfAlgebra R X)))
  have hspec_hom : ∀ (X : FiniteGroupScheme R),
      X.obj.obj.X.hom = (specIso X).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R X))) := fun X ↦ by
    have h1 : ((forgetToGrp R).map ((hopfEquiv R).counitIso.app X).inv).hom.hom.left ≫
        ((hopfEquiv R).functor.obj (op (coordinateHopfAlgebra R X))).obj.obj.X.hom =
        X.obj.obj.X.hom := Over.w ((forgetToGrp R).map ((hopfEquiv R).counitIso.app X).inv).hom.hom
    have h2 : ((functorCompιIso R).app (op (coordinateHopfAlgebra R X))).hom.hom.hom.left ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R X))) =
        ((hopfEquiv R).functor.obj (op (coordinateHopfAlgebra R X))).obj.obj.X.hom :=
      Over.w ((functorCompιIso R).app (op (coordinateHopfAlgebra R X))).hom.hom.hom
    rw [← h1, ← h2]; exact (Category.assoc _ _ _).symm
  have hspec_nat : ∀ {X Y : FiniteGroupScheme R} (f : X ⟶ Y),
      ((forgetToGrp R).map f).hom.hom.left ≫ (specIso Y).hom =
        (specIso X).hom ≫ Spec.map (CommRingCat.ofHom
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap f)).toAlgHom.toRingHom) := fun {X Y} f ↦ by
    let F := forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _
    let G := Grp.forget (Over (Spec (CommRingCat.of R))) ⋙ Over.forget (Spec (CommRingCat.of R))
    have h1 : F.map f ≫ F.map ((hopfEquiv R).counitIso.app Y).inv =
        F.map ((hopfEquiv R).counitIso.app X).inv ≫
          F.map ((hopfEquiv R).functor.map (coordHopfMap f).op) := by
      rw [← F.map_comp, ← F.map_comp, coordHopfMap_def]
      exact congrArg F.map ((hopfEquiv R).counitIso.inv.naturality f)
    have h2 : F.map ((hopfEquiv R).functor.map (coordHopfMap f).op) ≫
          G.map ((functorCompιIso R).app (op (coordinateHopfAlgebra R Y))).hom =
        G.map ((functorCompιIso R).app (op (coordinateHopfAlgebra R X))).hom ≫
          Spec.map (CommRingCat.ofHom
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              (coordHopfMap f)).toAlgHom.toRingHom) :=
      congrArg (fun m ↦ m.hom.hom.left) ((functorCompιIso R).hom.naturality (coordHopfMap f).op)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G.map ((functorCompιIso R).app
          (op (coordinateHopfAlgebra R Y))).hom) h1).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (F.map ((hopfEquiv R).counitIso.app X).inv ≫ ·) h2).trans
            (Category.assoc _ _ _).symm)))
  let ePb0 : pullback G.obj.obj.X.hom H.obj.obj.X.hom ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    { hom := pullback.map G.obj.obj.X.hom H.obj.obj.X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (specIso G).hom (specIso H).hom (𝟙 _)
        (by simpa using hspec_hom G) (by simpa using hspec_hom H)
      inv := pullback.map
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        G.obj.obj.X.hom H.obj.obj.X.hom
        (specIso G).inv (specIso H).inv (𝟙 _)
        (by rw [Category.comp_id, hspec_hom G, Iso.inv_hom_id_assoc])
        (by rw [Category.comp_id, hspec_hom H, Iso.inv_hom_id_assoc])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  let ePb : (prodFiniteGroupScheme G H).obj.obj.X.left ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) := ePb0
  let eTot : Spec (CommRingCat.of C.obj) ≅ Spec (CommRingCat.of (A ⊗[R] B)) :=
    (specIso (prodFiniteGroupScheme G H)).symm ≪≫ ePb ≪≫ pullbackSpecIso R A B
  have heq : Spec.map (CommRingCat.ofHom ψ.toRingHom) = eTot.hom := by
    apply (cancel_mono (pullbackSpecIso R A B).inv).mp
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
        show CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B :=
          B)) ≫
          CommRingCat.ofHom ψ.toRingHom =
          CommRingCat.ofHom (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap (prodFst G H))).toAlgHom.toRingHom from by ext a; simp [ψ]]
      dsimp only [eTot, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        show ePb.hom ≫ pullback.fst _ _ =
          ((forgetToGrp R).map (prodFst G H)).hom.hom.left ≫ (specIso G).hom from
            pullback.lift_fst _ _ _,
        hspec_nat (prodFst G H), ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
        show CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B))) ≫
          CommRingCat.ofHom ψ.toRingHom =
          CommRingCat.ofHom (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap (prodSnd G H))).toAlgHom.toRingHom from by ext b; simp [ψ]]
      dsimp only [eTot, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        show ePb.hom ≫ pullback.snd _ _ =
          ((forgetToGrp R).map (prodSnd G H)).hom.hom.left ≫ (specIso H).hom from
            pullback.lift_snd _ _ _,
        hspec_nat (prodSnd G H), ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [heq]; infer_instance

/-- Canonical product decomposition `ω_{G × H} ≃ₗ[R] ω_G × ω_H` of cotangent spaces. -/
noncomputable def cotangentSpaceProdEquiv (G H : FiniteGroupScheme R) :
    cotangentSpace (prodFiniteGroupScheme G H) ≃ₗ[R] cotangentSpace G × cotangentSpace H := by
  let fwd : cotangentSpace (prodFiniteGroupScheme G H) →ₗ[R] cotangentSpace G × cotangentSpace H :=
    LinearMap.prod (cotangentSpaceMap (biproductInl G H)) (cotangentSpaceMap (biproductInr G H))
  let bwd : cotangentSpace G × cotangentSpace H →ₗ[R] cotangentSpace (prodFiniteGroupScheme G H) :=
    (cotangentSpaceMap (prodFst G H)).coprod (cotangentSpaceMap (prodSnd G H))
  have hfb : fwd ∘ₗ bwd = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    apply Prod.ext
    · change cotangentSpaceMap (biproductInl G H)
        (cotangentSpaceMap (prodFst G H) x + cotangentSpaceMap (prodSnd G H) y) = x
      rw [map_add, ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, biproductInl, prodLift_fst,
        cotangentSpaceMap_id, LinearMap.id_apply, ← LinearMap.comp_apply, ← cotangentSpaceMap_comp,
        prodLift_snd, cotangentSpaceMap_zeroHom, LinearMap.zero_apply, add_zero]
    · change cotangentSpaceMap (biproductInr G H)
        (cotangentSpaceMap (prodFst G H) x + cotangentSpaceMap (prodSnd G H) y) = y
      rw [map_add, ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, biproductInr, prodLift_fst,
        cotangentSpaceMap_zeroHom, LinearMap.zero_apply, zero_add, ← LinearMap.comp_apply,
        ← cotangentSpaceMap_comp, prodLift_snd, cotangentSpaceMap_id, LinearMap.id_apply]
  have hbf : bwd ∘ₗ fwd = LinearMap.id := by
    ext z
    obtain ⟨c, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R _ z
    obtain ⟨t, rfl⟩ := prodCoordLift_surjective G H c
    have hmem : ∀ w : coordinateHopfAlgebra R G ⊗[R] coordinateHopfAlgebra R H,
        TauCeti.Bialgebra.cotangentMap R _ (Algebra.TensorProduct.lift
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap (prodFst G H))).toAlgHom
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap (prodSnd G H))).toAlgHom
          (fun _ _ ↦ Commute.all _ _) w) ∈ LinearMap.range bwd := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
      | tmul a b =>
        rw [Algebra.TensorProduct.lift_tmul, TauCeti.Bialgebra.cotangentMap_mul]
        refine Submodule.add_mem _ ?_ ?_
        · refine ⟨(0, Coalgebra.counit (R := R)
              (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
                (coordHopfMap (prodFst G H)) a) • TauCeti.Bialgebra.cotangentMap R _ b), ?_⟩
          change cotangentSpaceMap (prodFst G H) 0 + cotangentSpaceMap (prodSnd G H)
            (Coalgebra.counit (R := R) _ • TauCeti.Bialgebra.cotangentMap R _ b) = _
          rw [map_zero, zero_add, map_smul, cotangentSpaceMap_cotangentMap]
          rfl
        · refine ⟨(Coalgebra.counit (R := R)
              (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
                (coordHopfMap (prodSnd G H)) b) • TauCeti.Bialgebra.cotangentMap R _ a, 0), ?_⟩
          change cotangentSpaceMap (prodFst G H)
            (Coalgebra.counit (R := R) _ • TauCeti.Bialgebra.cotangentMap R _ a) +
            cotangentSpaceMap (prodSnd G H) 0 = _
          rw [map_zero, add_zero, map_smul, cotangentSpaceMap_cotangentMap]
          rfl
    obtain ⟨p, hp⟩ := hmem t
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← hp]
    have h1 := LinearMap.congr_fun hfb p
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
  exact LinearEquiv.ofLinearMap fwd bwd hfb hbf

@[simp] theorem cotangentSpaceProdEquiv_apply (G H : FiniteGroupScheme R)
    (z : cotangentSpace (prodFiniteGroupScheme G H)) :
    cotangentSpaceProdEquiv G H z =
      (cotangentSpaceMap (prodLift (𝟙 G) (zeroHom G H)) z,
        cotangentSpaceMap (prodLift (zeroHom H G) (𝟙 H)) z) := by
  simp [cotangentSpaceProdEquiv, biproductInl, biproductInr]

@[simp] theorem cotangentSpaceProdEquiv_symm_apply (G H : FiniteGroupScheme R)
    (p : cotangentSpace G × cotangentSpace H) :
    (cotangentSpaceProdEquiv G H).symm p =
      cotangentSpaceMap (prodFst G H) p.1 + cotangentSpaceMap (prodSnd G H) p.2 := by
  simp [cotangentSpaceProdEquiv]

/-- `cotangentSpaceMap` is additive on morphisms of commutative group schemes. -/
theorem cotangentSpaceMap_addHom {G H : FiniteGroupScheme R} (f g : G ⟶ H) :
    cotangentSpaceMap (addHom f g) = cotangentSpaceMap f + cotangentSpaceMap g := by
  let μ : prodFiniteGroupScheme H H ⟶ H := addHom (prodFst H H) (prodSnd H H)
  have hfac : addHom f g = prodLift f g ≫ μ := by
    rw [comp_addHom, prodLift_fst, prodLift_snd]
  have hinl : prodLift (𝟙 H) (zeroHom H H) ≫ μ = 𝟙 H := by
    rw [comp_addHom, prodLift_fst, prodLift_snd, addHom_zeroHom]
  have hinr : prodLift (zeroHom H H) (𝟙 H) ≫ μ = 𝟙 H := by
    rw [comp_addHom, prodLift_fst, prodLift_snd, zeroHom_addHom]
  ext z
  have hμ : cotangentSpaceMap μ z =
      cotangentSpaceMap (prodFst H H) z + cotangentSpaceMap (prodSnd H H) z := by
    apply (cotangentSpaceProdEquiv H H).injective
    rw [cotangentSpaceProdEquiv_apply]
    have h1 : cotangentSpaceMap (prodLift (𝟙 H) (zeroHom H H)) (cotangentSpaceMap μ z) = z := by
      rw [← LinearMap.comp_apply, ← cotangentSpaceMap_comp, hinl, cotangentSpaceMap_id,
        LinearMap.id_apply]
    have h2 : cotangentSpaceMap (prodLift (zeroHom H H) (𝟙 H)) (cotangentSpaceMap μ z) = z := by
      rw [← LinearMap.comp_apply, ← cotangentSpaceMap_comp, hinr, cotangentSpaceMap_id,
        LinearMap.id_apply]
    rw [h1, h2]
    symm
    simpa only [cotangentSpaceProdEquiv_symm_apply] using
      (cotangentSpaceProdEquiv H H).apply_symm_apply (z, z)
  rw [hfac, cotangentSpaceMap_comp, LinearMap.comp_apply, hμ, map_add,
    ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, prodLift_fst,
    ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, prodLift_snd, LinearMap.add_apply]

/-- `cotangentSpaceMap` preserves natural-number scalar multiples. -/
theorem cotangentSpaceMap_nsmulHom {G H : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) :
    cotangentSpaceMap (nsmulHom n f) = n • cotangentSpaceMap f := by
  induction n with
  | zero => rw [nsmulHom_zero, cotangentSpaceMap_zeroHom, zero_smul]
  | succ n ih => rw [nsmulHom_succ, cotangentSpaceMap_addHom, ih, succ_nsmul]

/-- Multiplication by `n` acts as scalar multiplication by `n` on the cotangent space. -/
@[simp] theorem cotangentSpaceMap_mulBy (H : FiniteGroupScheme R) (n : ℕ) :
    cotangentSpaceMap (mulBy H n) = n • LinearMap.id := by
  have hmul : mulBy H n = nsmulHom n (𝟙 H) := by
    rw [nsmulHom_eq_mulBy_comp, Category.comp_id]
  rw [hmul, cotangentSpaceMap_nsmulHom, cotangentSpaceMap_id]

/-- `lieAlgebraMap` is additive on morphisms of commutative group schemes. -/
theorem lieAlgebraMap_addHom {G H : FiniteGroupScheme R} (f g : G ⟶ H) :
    lieAlgebraMap (addHom f g) = lieAlgebraMap f + lieAlgebraMap g := by
  apply LinearMap.ext; intro D
  apply (lieAlgebraEquivDualCotangent H).injective
  rw [LinearMap.add_apply, map_add]
  simp only [lieAlgebraMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [dualCotangentMap_eq_comp, dualCotangentMap_eq_comp, dualCotangentMap_eq_comp]
  ext x
  change (lieAlgebraEquivDualCotangent G D) (cotangentSpaceMap (addHom f g) x) =
    (lieAlgebraEquivDualCotangent G D) (cotangentSpaceMap f x) +
      (lieAlgebraEquivDualCotangent G D) (cotangentSpaceMap g x)
  rw [cotangentSpaceMap_addHom, LinearMap.add_apply, map_add]

/-- Multiplication by `n` acts as scalar multiplication by `n` on the Lie algebra. -/
@[simp] theorem lieAlgebraMap_mulBy (H : FiniteGroupScheme R) (n : ℕ) :
    lieAlgebraMap (mulBy H n) = n • LinearMap.id := by
  have hmul : ∀ m : ℕ, mulBy H m = nsmulHom m (𝟙 H) := fun m ↦ by
    rw [nsmulHom_eq_mulBy_comp, Category.comp_id]
  rw [hmul n]
  induction n with
  | zero => rw [nsmulHom_zero, lieAlgebraMap_zeroHom, zero_smul]
  | succ n ih => rw [nsmulHom_succ, lieAlgebraMap_addHom, ih, lieAlgebraMap_id, succ_nsmul]

section HenselianConnected

variable [HenselianLocalRing R]

private lemma identityComponentIdeal_le_augmentation_sq (H : FiniteGroupScheme R) :
    identityComponentIdeal H ≤
      TauCeti.Bialgebra.AugmentationIdeal R (coordinateHopfAlgebra R H) ^ 2 := by
  rw [identityComponentIdeal_eq_span, Ideal.span_singleton_le_iff_mem]
  have hmem : 1 - identityIdempotent H ∈
      TauCeti.Bialgebra.AugmentationIdeal R (coordinateHopfAlgebra R H) := by
    change Coalgebra.counit (R := R) (1 - identityIdempotent H) = 0
    have h1 : Coalgebra.counit (R := R) (1 : coordinateHopfAlgebra R H) = 1 :=
      map_one (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R H))
    rw [map_sub, h1, counit_identityIdempotent H, sub_self]
  have hidem : (1 - identityIdempotent H) * (1 - identityIdempotent H) =
      1 - identityIdempotent H := by
    have he := (isIdempotentElem_identityIdempotent H).eq
    calc (1 - identityIdempotent H) * (1 - identityIdempotent H)
        = 1 - 2 * identityIdempotent H + identityIdempotent H * identityIdempotent H := by ring
      _ = 1 - identityIdempotent H := by rw [he]; ring
  rw [← hidem, sq]
  exact Ideal.mul_mem_mul hmem hmem

private lemma ker_coordHopfMap_connectedIncl (H : FiniteGroupScheme R) :
    RingHom.ker (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap (connectedIncl H))).toAlgHom.toRingHom = identityComponentIdeal H := by
  let A := coordinateHopfAlgebra R H
  let B := coordinateHopfAlgebra R (connectedComponent H)
  let q : A →ₐc[R] B :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (connectedIncl H))
  have hsurj : Function.Surjective q :=
    (isClosedImmersion_iff_surjective_coordHopfMap (connectedIncl H)).mp
      (isClosedImmersion_connectedIncl H)
  have hloc : IsLocalRing B :=
    (henselianLocalRing_coordinateHopfAlgebra_connectedComponent H).toIsLocalRing
  have hqe0 : q (identityIdempotent H) = 1 := by
    have hidem : IsIdempotentElem (q (identityIdempotent H)) :=
      (isIdempotentElem_identityIdempotent H).map q.toAlgHom.toRingHom
    have hcases : q (identityIdempotent H) = 0 ∨ q (identityIdempotent H) = 1 := by
      have hmul : q (identityIdempotent H) * (1 - q (identityIdempotent H)) = 0 := by
        rw [mul_sub, mul_one, hidem.eq, sub_self]
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (q (identityIdempotent H)) with hu | hu
      · right
        have h0 : 1 - q (identityIdempotent H) = 0 := hu.mul_right_eq_zero.mp hmul
        exact (sub_eq_zero.mp h0).symm
      · left
        exact hu.mul_left_eq_zero.mp hmul
    rcases hcases with h0 | h1
    · exfalso
      have hco : Coalgebra.counit (R := R) (q (identityIdempotent H)) = 1 := by
        have hc := LinearMap.congr_fun (CoalgHom.counit_comp q.toCoalgHom) (identityIdempotent H)
        exact hc.trans (counit_identityIdempotent H)
      rw [h0, map_zero] at hco
      exact zero_ne_one hco
    · exact h1
  have hle : identityComponentIdeal H ≤ RingHom.ker q.toAlgHom.toRingHom := by
    rw [identityComponentIdeal_eq_span, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change q (1 - identityIdempotent H) = 0
    rw [map_sub, map_one, hqe0, sub_self]
  let qBar : (A ⧸ identityComponentIdeal H) →ₐ[R] B :=
    Ideal.Quotient.liftₐ (identityComponentIdeal H) q.toAlgHom (fun a ha ↦ hle ha)
  have hqBar_surj : Function.Surjective qBar := fun b ↦ by
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  let e1 : B ≃ₗ[R] connectedHopfAlg H :=
    LinearEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (connectedComponentHopfIso H).hom).toLinearMap
      (ConcreteCategory.bijective_of_isIso (connectedComponentHopfIso H).hom)
  let isoObj := eqToIso (connectedHopfAlg_obj_eq H)
  let e2a : connectedHopfAlg H ≃ₗ[R]
      CommHopfAlgCat.quotient A.obj (identityComponentHopfIdeal H) :=
    LinearEquiv.ofBijective isoObj.hom.hom.toLinearMap
      (ConcreteCategory.bijective_of_isIso isoObj.hom)
  let e2b : (A ⧸ (identityComponentHopfIdeal H).toIdeal) ≃ₗ[R] (A ⧸ identityComponentIdeal H) :=
    (Ideal.quotientEquivAlgOfEq R (identityComponentHopfIdeal_toIdeal H)).toLinearEquiv
  let e2 : connectedHopfAlg H ≃ₗ[R] (A ⧸ identityComponentIdeal H) := e2a.trans e2b
  have hfin : Module.Finite R (A ⧸ identityComponentIdeal H) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (identityComponentIdeal H)).toLinearMap
      Ideal.Quotient.mk_surjective
  let endMap : (A ⧸ identityComponentIdeal H) →ₗ[R] (A ⧸ identityComponentIdeal H) :=
    e2.toLinearMap ∘ₗ e1.toLinearMap ∘ₗ qBar.toLinearMap
  have hend_surj : Function.Surjective endMap :=
    e2.surjective.comp (e1.surjective.comp hqBar_surj)
  have hend_inj : Function.Injective endMap :=
    OrzechProperty.injective_of_surjective_endomorphism endMap hend_surj
  have hqBar_inj : Function.Injective qBar := fun x y hxy ↦
    hend_inj (by simp [endMap, hxy])
  apply le_antisymm _ hle
  intro a ha
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hqBar_inj
  rw [map_zero]
  exact ha

/-- Over a Henselian local ring `R`, passage to the identity connected component `H^0 ↪ H`
induces a canonical `R`-linear isomorphism on cotangent spaces `ω_H ≃ₗ[R] ω_{H^0}`. -/
noncomputable def cotangentSpaceConnectedEquiv (H : FiniteGroupScheme R) :
    cotangentSpace H ≃ₗ[R] cotangentSpace (connectedComponent H) := by
  have hbij : Function.Bijective (cotangentSpaceMap (connectedIncl H)) := by
    refine bijective_cotangentSpaceMap_of_surjective_of_ker_le_sq _ ?_ ?_
    · exact (isClosedImmersion_iff_surjective_coordHopfMap (connectedIncl H)).mp
        (isClosedImmersion_connectedIncl H)
    · rw [ker_coordHopfMap_connectedIncl H]
      exact identityComponentIdeal_le_augmentation_sq H
  exact LinearEquiv.ofBijective (cotangentSpaceMap (connectedIncl H)) hbij

@[simp] theorem cotangentSpaceConnectedEquiv_apply (H : FiniteGroupScheme R)
    (x : cotangentSpace H) :
    cotangentSpaceConnectedEquiv H x = cotangentSpaceMap (connectedIncl H) x := by
  simp [cotangentSpaceConnectedEquiv]
  rfl

/-- Over a Henselian local ring `R`, passage to the identity connected component `H^0 ↪ H`
induces a canonical `R`-linear isomorphism on Lie algebras `Lie(H^0) ≃ₗ[R] Lie(H)`. -/
noncomputable def lieAlgebraConnectedEquiv (H : FiniteGroupScheme R) :
    lieAlgebra (connectedComponent H) ≃ₗ[R] lieAlgebra H :=
  (lieAlgebraEquivDualCotangent (connectedComponent H)).trans
    ((cotangentSpaceConnectedEquiv H).dualMap.trans (lieAlgebraEquivDualCotangent H).symm)

@[simp] theorem lieAlgebraConnectedEquiv_apply (H : FiniteGroupScheme R)
    (D : lieAlgebra (connectedComponent H)) :
    lieAlgebraConnectedEquiv H D = lieAlgebraMap (connectedIncl H) D := by
  apply (lieAlgebraEquivDualCotangent H).injective
  simp only [lieAlgebraConnectedEquiv, lieAlgebraMap, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [dualCotangentMap_eq_comp]
  rfl

end HenselianConnected

end CotangentAndLie


end PaperLib.BarsottiTate
