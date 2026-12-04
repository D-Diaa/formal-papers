module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CartierDuality
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.HopfFlatness
import PaperLib.RingTheory.Henselian.LocalAlgebra.Decomposition
import PaperLib.RingTheory.Frobenius.Perfect.Etale
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Fiber
import TauCeti.RingTheory.Etale.Idempotent
import TauCeti.RingTheory.Henselian.FiniteEtale
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Idempotents.Connected.Components

/-!
# Identity Connected Component of Finite Group Schemes over Henselian Local Rings

This module develops the coordinate Hopf algebra bridge for finite locally free commutative group
schemes and constructs the canonical identity connected component `H^0 ↪ H` of any finite locally
free commutative group scheme `H` over a Henselian local ring `R` (in particular, any complete
local ring). The étale quotient `H ↠ H^{et}`, the connected-étale short exact sequence, its lift
to Barsotti-Tate (`p`-divisible) groups, and its canonical splitting over perfect fields are built
on top of this module in `EtaleQuotient`, `ConnectedEtaleSplit`, and `ConnectedEtaleBT`.

## Main definitions

- `PaperLib.BarsottiTate.coordHopfMap`,
  `PaperLib.BarsottiTate.isClosedImmersion_iff_surjective_coordHopfMap`,
  `PaperLib.BarsottiTate.flat_iff_flat_coordHopfMap`,
  `PaperLib.BarsottiTate.surjective_iff_surjective_comap_coordHopfMap`,
  `PaperLib.BarsottiTate.etale_hom_iff_algebraEtale`: coordinate Hopf algebra translation of
  scheme-theoretic
  morphism properties.
- `PaperLib.BarsottiTate.identityComponent`, `PaperLib.BarsottiTate.identityIdempotent`,
  `PaperLib.BarsottiTate.identityComponentIdeal`,
  `PaperLib.BarsottiTate.identityComponentHopfIdeal`,
  `PaperLib.BarsottiTate.connectedHopfAlg`: the connected-component idempotent, defining Hopf
  ideal, and
  quotient Hopf algebra over a Henselian local ring `R`.
- `PaperLib.BarsottiTate.connectedComponent`, `PaperLib.BarsottiTate.connectedIncl`,
  `PaperLib.BarsottiTate.connectedMap`:
  the identity connected component `H^0 ↪ H`, its closed immersion and monomorphism properties,
  locality of its coordinate ring, functoriality, additivity, and
  `PaperLib.BarsottiTate.isIso_connectedIncl_of_isLocalRing`.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

section HopfCoordHelpers

variable {R : Type u} [CommRing R]

/-- The contravariant morphism on coordinate Hopf algebras induced by a morphism `f : G ⟶ H` of
finite locally free commutative group schemes over `R`. -/
noncomputable def coordHopfMap {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).rightOp.inverse.map f.op

theorem coordHopfMap_def {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    coordHopfMap f =
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map f.op := by
  simp only [coordHopfMap]

/-- `coordHopfMap` sends the identity morphism to the identity morphism. -/
@[simp] theorem coordHopfMap_id (G : FiniteGroupScheme R) :
    coordHopfMap (𝟙 G) = 𝟙 (coordinateHopfAlgebra R G) := by
  simp [coordHopfMap]

/-- `coordHopfMap` is contravariantly functorial under composition. -/
theorem coordHopfMap_comp {G H K : FiniteGroupScheme R} (f : G ⟶ H) (g : H ⟶ K) :
    coordHopfMap (f ≫ g) = coordHopfMap g ≫ coordHopfMap f := by
  simp [coordHopfMap]

/-- `coordHopfMap` is injective on morphisms of finite locally free commutative group schemes. -/
theorem coordHopfMap_injective {G H : FiniteGroupScheme R} {f g : G ⟶ H}
    (h : coordHopfMap f = coordHopfMap g) : f = g := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  exact Quiver.Hom.op_inj (E.rightOp.inverse.map_injective h)

private lemma morphismProperty_of_iso_square (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X₁ Y₁ X₂ Y₂ : Scheme.{u}} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    {eX : X₁ ⟶ X₂} {eY : Y₁ ⟶ Y₂} [IsIso eX] [IsIso eY]
    (hsq : f₁ ≫ eY = eX ≫ f₂) : P f₁ ↔ P f₂ := by
  have h1 : P (f₁ ≫ eY) ↔ P f₁ := P.cancel_right_of_respectsIso f₁ eY
  have h2 : P (eX ≫ f₂) ↔ P f₂ := P.cancel_left_of_respectsIso eX f₂
  rw [← h1, hsq, h2]

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma morphismProperty_hopfSpec_map_left_iff
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (φ : H ⟶ K) :
    P (((forgetToGrp R).map
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor.map φ.op)).hom.hom.left) ↔
      P (Spec.map (CommRingCat.ofHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ).toAlgHom.toRingHom)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let α := functorCompιIso R
  let eH : ((forgetToGrp R).obj (E.functor.obj (Opposite.op H))).X.left ⟶
      Spec (CommRingCat.of H.obj) := (α.hom.app (Opposite.op H)).hom.hom.left
  let eK : ((forgetToGrp R).obj (E.functor.obj (Opposite.op K))).X.left ⟶
      Spec (CommRingCat.of K.obj) := (α.hom.app (Opposite.op K)).hom.hom.left
  have hleft :
      ((forgetToGrp R).map (E.functor.map φ.op)).hom.hom.left ≫ eH =
        eK ≫ Spec.map (CommRingCat.ofHom
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ).toAlgHom.toRingHom) :=
    congrArg (fun m ↦ m.hom.hom.left) (α.hom.naturality φ.op)
  have hH : IsIso eH :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (Opposite.op H))
  have hK : IsIso eK :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (Opposite.op K))
  exact morphismProperty_of_iso_square P hleft

private lemma morphismProperty_forgetToGrp_left_iff
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    P (((forgetToGrp R).map f).hom.hom.left) ↔
      P (Spec.map (CommRingCat.ofHom
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap f)).toAlgHom.toRingHom)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  have hleft : ((forgetToGrp R).map (E.functor.map (coordHopfMap f).op)).hom.hom.left ≫
      ((forgetToGrp R).map (E.counitIso.hom.app H)).hom.hom.left =
      ((forgetToGrp R).map (E.counitIso.hom.app G)).hom.hom.left ≫
        ((forgetToGrp R).map f).hom.hom.left :=
    congrArg (fun m ↦ ((forgetToGrp R).map m).hom.hom.left) (E.counitIso.hom.naturality f)
  have : IsIso ((forgetToGrp R).map (E.counitIso.hom.app H)).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) (E.counitIso.hom.app H)
  have : IsIso ((forgetToGrp R).map (E.counitIso.hom.app G)).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) (E.counitIso.hom.app G)
  exact (morphismProperty_of_iso_square P hleft).symm.trans
    (morphismProperty_hopfSpec_map_left_iff P (coordHopfMap f))

/-- A morphism `f : G ⟶ H` of finite group schemes is a closed immersion if and only if its
coordinate Hopf algebra homomorphism `coordHopfMap f` is surjective. -/
theorem isClosedImmersion_iff_surjective_coordHopfMap {G H : FiniteGroupScheme R}
    (f : G ⟶ H) :
    IsClosedImmersion ((forgetToGrp R).map f).hom.hom.left ↔
      Function.Surjective
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)) :=
  (morphismProperty_forgetToGrp_left_iff (@IsClosedImmersion) f).trans
    (IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd RingHom.surjective_respectsIso _)

/-- A morphism `f : G ⟶ H` of finite group schemes is flat if and only if the underlying ring
homomorphism of `coordHopfMap f` is flat. -/
theorem flat_iff_flat_coordHopfMap {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    Flat ((forgetToGrp R).map f).hom.hom.left ↔
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap f)).toAlgHom.toRingHom.Flat :=
  (morphismProperty_forgetToGrp_left_iff (@Flat) f).trans Flat.SpecMap_iff

private lemma surjective_specMap_iff {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) :
    Surjective (Spec.map (CommRingCat.ofHom ψ)) ↔ Function.Surjective (PrimeSpectrum.comap ψ) := by
  rw [AlgebraicGeometry.surjective_iff]
  have h : ∀ x, Spec.map (CommRingCat.ofHom ψ) x = PrimeSpectrum.comap ψ x := fun x ↦ by
    rw [Spec.map_base]; rfl
  exact ⟨fun hs p ↦ by obtain ⟨q, hq⟩ := hs p; exact ⟨q, (h q).symm.trans hq⟩,
    fun hs p ↦ by obtain ⟨q, hq⟩ := hs p; exact ⟨q, (h q).trans hq⟩⟩

/-- A morphism `f : G ⟶ H` of finite group schemes is surjective if and only if the induced map on
prime spectra `PrimeSpectrum.comap` of `coordHopfMap f` is surjective. -/
theorem surjective_iff_surjective_comap_coordHopfMap {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    Surjective ((forgetToGrp R).map f).hom.hom.left ↔
      Function.Surjective (PrimeSpectrum.comap
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap f)).toAlgHom.toRingHom) :=
  (morphismProperty_forgetToGrp_left_iff (@Surjective) f).trans (surjective_specMap_iff _)

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
/-- A finite group scheme `G` over `R` is étale over `Spec R` if and only if its coordinate Hopf
algebra is an étale `R`-algebra. -/
theorem etale_hom_iff_algebraEtale (G : FiniteGroupScheme R) :
    Etale G.obj.obj.X.hom ↔ Algebra.Etale R (coordinateHopfAlgebra R G) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let eG := (E.counitIso.app G).symm
  let αG := (functorCompιIso R).app (Opposite.op (coordinateHopfAlgebra R G))
  let isoLeft : G.obj.obj.X.left ≅ Spec (CommRingCat.of (coordinateHopfAlgebra R G).obj) :=
    (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _).mapIso eG ≪≫
      (Grp.forget _ ⋙ Over.forget _).mapIso αG
  have hsq : G.obj.obj.X.hom = isoLeft.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R G))) := by
    have h1 : ((forgetToGrp R).map eG.hom).hom.hom.left ≫
        (E.functor.obj (Opposite.op (coordinateHopfAlgebra R G))).obj.obj.X.hom =
        G.obj.obj.X.hom := Over.w ((forgetToGrp R).map eG.hom).hom.hom
    have h2 : αG.hom.hom.hom.left ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R G))) =
        (E.functor.obj (Opposite.op (coordinateHopfAlgebra R G))).obj.obj.X.hom :=
      Over.w αG.hom.hom.hom
    exact h1.symm.trans ((congrArg (fun m ↦ ((forgetToGrp R).map eG.hom).hom.hom.left ≫ m)
      h2.symm).trans (Category.assoc _ _ _).symm)
  have hiff : Etale G.obj.obj.X.hom ↔
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R G)))) := by
    have h := morphismProperty_of_iso_square (@Etale)
      (eX := isoLeft.hom) (eY := 𝟙 (Spec (CommRingCat.of R)))
      (f₁ := G.obj.obj.X.hom)
      (f₂ := Spec.map (CommRingCat.ofHom (algebraMap R (coordinateHopfAlgebra R G))))
      (by simp [hsq])
    exact h
  rw [hiff, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap

/-- The quotient of a cocommutative commutative Hopf algebra by a Hopf ideal is cocommutative. -/
theorem isCocomm_quotient {H : Type u} [CommRing H] [HopfAlgebra R H]
    [Coalgebra.IsCocomm R H] (I : HopfIdeal R H) :
    Coalgebra.IsCocomm R (CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) I) := ⟨by
  let Q := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H) I
  let q := CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of R H) I
  ext y
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective (_root_.CommHopfAlgCat.of R H) I y
  have hm : TensorProduct.map q.hom.toLinearMap q.hom.toLinearMap (Coalgebra.comul (R := R) x) =
      Coalgebra.comul (R := R) (q.hom x) :=
    LinearMap.congr_fun (CoalgHom.map_comp_comul q.hom.toCoalgHom) x
  change TensorProduct.comm R Q Q (Coalgebra.comul (R := R) (q.hom x)) = _
  rw [← hm]
  have hcomm_map : ∀ t : H ⊗[R] H,
      TensorProduct.comm R Q Q (TensorProduct.map q.hom.toLinearMap q.hom.toLinearMap t) =
      TensorProduct.map q.hom.toLinearMap q.hom.toLinearMap (TensorProduct.comm R H H t) :=
    fun t ↦ TensorProduct.inductionOn t (fun a b ↦ by simp)
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  rw [hcomm_map, Coalgebra.comm_comul R x]⟩

end HopfCoordHelpers

section ConnectedComponent

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

private lemma isIdempotentElem_eq_zero_or_one_of_isLocalRing {S : Type*} [CommRing S]
    [IsLocalRing S] {e : S} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := e) (b := 1 - e) (by ring) with hu | hu
  · right; exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)).symm
  · left; exact hu.mul_left_eq_zero.mp hmul

private lemma isNilpotent_of_local_field_ker {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [IsLocalRing B] (ε : B →ₐ[k] k) {b : B} (hb : ε b = 0) :
    IsNilpotent b := by
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have hmax : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective ε.toRingHom fun c ↦ ⟨algebraMap k B c, ε.commutes c⟩)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson B
  have hjac : IsLocalRing.maximalIdeal B = Ring.jacobson B := by
    rw [← Ideal.jacobson_bot]
    exact (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal B) bot_ne_top).symm
  refine ⟨n, Ideal.mem_bot.mp ?_⟩
  rw [← Ideal.zero_eq_bot, ← hn]
  exact Ideal.pow_mem_pow (hjac ▸ hmax ▸ RingHom.mem_ker.mpr hb) n

private lemma idempotent_eq_zero_of_isNilpotent {S : Type*} [CommRing S] {e : S}
    (he : IsIdempotentElem e) (hn : IsNilpotent e) : e = 0 := by
  obtain ⟨n, hn⟩ := hn
  cases n with
  | zero =>
    simp only [pow_zero] at hn
    have : Subsingleton S := subsingleton_of_zero_eq_one hn.symm
    exact Subsingleton.elim _ _
  | succ m => rwa [he.pow_succ_eq] at hn

private lemma idempotent_eq_algebraMap_tensor_of_local_field
    {k B₁ B₂ : Type u} [Field k] [CommRing B₁] [CommRing B₂] [Algebra k B₁] [Algebra k B₂]
    [Module.Finite k B₁] [Module.Finite k B₂] [IsLocalRing B₁] [IsLocalRing B₂]
    (ε₁ : B₁ →ₐ[k] k) (ε₂ : B₂ →ₐ[k] k)
    {u : B₁ ⊗[k] B₂} (hu : IsIdempotentElem u) :
    u = algebraMap k (B₁ ⊗[k] B₂)
      (Algebra.TensorProduct.lift ε₁ ε₂ (fun _ _ ↦ mul_comm _ _) u) := by
  let φ : B₁ ⊗[k] B₂ →ₐ[k] k := Algebra.TensorProduct.lift ε₁ ε₂ (fun _ _ ↦ mul_comm _ _)
  have hsub_nil : ∀ z : B₁ ⊗[k] B₂,
      z - algebraMap k (B₁ ⊗[k] B₂) (φ z) ∈ nilradical (B₁ ⊗[k] B₂) := by
    intro z
    refine TensorProduct.inductionOn z (fun b₁ b₂ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
    · let c₁ := ε₁ b₁; let c₂ := ε₂ b₂
      let n₁ := b₁ - algebraMap k B₁ c₁; let n₂ := b₂ - algebraMap k B₂ c₂
      have hn₁ : IsNilpotent n₁ := isNilpotent_of_local_field_ker ε₁ (by simp [n₁, c₁])
      have hn₂ : IsNilpotent n₂ := isNilpotent_of_local_field_ker ε₂ (by simp [n₂, c₂])
      have h1 : algebraMap k (B₁ ⊗[k] B₂) (φ (b₁ ⊗ₜ[k] b₂)) =
          algebraMap k B₁ c₁ ⊗ₜ[k] algebraMap k B₂ c₂ := by
        change algebraMap k (B₁ ⊗[k] B₂) (c₁ * c₂) = _
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul,
          TensorProduct.smul_tmul']
      have hsplit : b₁ ⊗ₜ[k] b₂ - algebraMap k (B₁ ⊗[k] B₂) (φ (b₁ ⊗ₜ[k] b₂)) =
          (n₁ ⊗ₜ[k] (1 : B₂)) * ((1 : B₁) ⊗ₜ[k] b₂) +
          (algebraMap k B₁ c₁ ⊗ₜ[k] (1 : B₂)) * ((1 : B₁) ⊗ₜ[k] n₂) := by
        rw [h1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, mul_one, one_mul]
        have hb₁ : b₁ = algebraMap k B₁ c₁ + n₁ := by simp [n₁]
        have hb₂ : b₂ = algebraMap k B₂ c₂ + n₂ := by simp [n₂]
        conv_lhs => rw [hb₁]
        rw [TensorProduct.add_tmul]
        conv_lhs => arg 1; arg 1; rw [hb₂]
        rw [TensorProduct.tmul_add]; abel
      rw [hsplit]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (hn₁.map (Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (A := B₁) (B := B₂)).toRingHom))
        (Ideal.mul_mem_left _ _ (hn₂.map (Algebra.TensorProduct.includeRight (R := k)
          (A := B₁) (B := B₂)).toRingHom))
    · have h : (z₁ + z₂) - algebraMap k (B₁ ⊗[k] B₂) (φ (z₁ + z₂)) =
          (z₁ - algebraMap k (B₁ ⊗[k] B₂) (φ z₁)) + (z₂ - algebraMap k (B₁ ⊗[k] B₂) (φ z₂)) := by
        rw [map_add, map_add]; abel
      rw [h]; exact Ideal.add_mem _ h₁ h₂
  change u = algebraMap k (B₁ ⊗[k] B₂) (φ u)
  rcases isIdempotentElem_eq_zero_or_one_of_isLocalRing (hu.map φ.toRingHom) with h0 | h1
  · change φ u = 0 at h0
    have hnil : u ∈ nilradical (B₁ ⊗[k] B₂) := by
      have hsub := hsub_nil u
      rwa [h0, map_zero, sub_zero] at hsub
    rw [h0, map_zero]; exact idempotent_eq_zero_of_isNilpotent hu hnil
  · change φ u = 1 at h1
    have hnil : 1 - u ∈ nilradical (B₁ ⊗[k] B₂) := by
      have hsub := neg_mem (hsub_nil u)
      rwa [h1, map_one, neg_sub] at hsub
    rw [h1, map_one]
    exact (sub_eq_zero.mp (idempotent_eq_zero_of_isNilpotent hu.one_sub hnil)).symm

private lemma isIdempotentElem_eq_zero_or_one_tensor_local
    {A₀ : Type u} [CommRing A₀] [Algebra R A₀] [Module.Finite R A₀] [IsLocalRing A₀]
    (ε₀ : A₀ →ₐ[R] R)
    {u : A₀ ⊗[R] A₀} (hu : IsIdempotentElem u)
    (hεu : Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) u = 1) :
    u = 1 := by
  let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
  let k := R ⧸ 𝔪
  let : Field k := Ideal.Quotient.field 𝔪
  let J₀ : Ideal A₀ := 𝔪.map (algebraMap R A₀)
  let B := A₀ ⧸ J₀
  let mkB : A₀ →ₐ[R] B := Ideal.Quotient.mkₐ R J₀
  let εk : A₀ →ₐ[R] k := (Ideal.Quotient.mkₐ R 𝔪).comp ε₀
  have hJ₀_le : J₀ ≤ RingHom.ker εk.toRingHom := Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
    change Ideal.Quotient.mk 𝔪 (ε₀ (algebraMap R A₀ r)) = 0
    rwa [ε₀.commutes, Ideal.Quotient.eq_zero_iff_mem]
  let εB_R : B →ₐ[R] k := Ideal.Quotient.liftₐ J₀ εk hJ₀_le
  let : Algebra k B := (Ideal.Quotient.lift 𝔪 ((Ideal.Quotient.mk J₀).comp (algebraMap R A₀))
    (fun r hr ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hr))).toAlgebra
  have : IsScalarTower R k B := IsScalarTower.of_algebraMap_eq fun r ↦ rfl
  let εB : B →ₐ[k] k :=
    { toRingHom := εB_R.toRingHom
      commutes' := fun c ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        change εB_R (algebraMap k B (algebraMap R k r)) = Ideal.Quotient.mk 𝔪 r
        rw [← IsScalarTower.algebraMap_apply R k B r]
        change Ideal.Quotient.mk 𝔪 (ε₀ (algebraMap R A₀ r)) = Ideal.Quotient.mk 𝔪 r
        rw [ε₀.commutes]; rfl }
  have : Module.Finite k B :=
    have : Module.Finite R B := Module.Finite.of_surjective mkB.toLinearMap
      Ideal.Quotient.mk_surjective
    Module.Finite.of_restrictScalars_finite R k B
  have : Nontrivial B := εB.toRingHom.domain_nontrivial
  have : IsLocalRing B :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J₀) Ideal.Quotient.mk_surjective
  let πT : A₀ ⊗[R] A₀ →ₐ[R] B ⊗[k] B :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := B) (B := B)).restrictScalars R
        |>.comp mkB)
      ((Algebra.TensorProduct.includeRight (R := k) (A := B) (B := B)).restrictScalars R
        |>.comp mkB)
      (fun _ _ ↦ mul_comm _ _)
  have hπT_tmul : ∀ a₁ a₂ : A₀, πT (a₁ ⊗ₜ[R] a₂) = mkB a₁ ⊗ₜ[k] mkB a₂ := fun a₁ a₂ ↦ by
    change (mkB a₁ ⊗ₜ[k] (1 : B)) * ((1 : B) ⊗ₜ[k] mkB a₂) = mkB a₁ ⊗ₜ[k] mkB a₂
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hφ_πT : ∀ t : A₀ ⊗[R] A₀,
      Algebra.TensorProduct.lift εB εB (fun _ _ ↦ mul_comm _ _) (πT t) =
      Ideal.Quotient.mk 𝔪 (Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) t) := fun t ↦
    TensorProduct.inductionOn t (fun a₁ a₂ ↦ by
      rw [hπT_tmul]; change Ideal.Quotient.mk 𝔪 (ε₀ a₁) * Ideal.Quotient.mk 𝔪 (ε₀ a₂) =
        Ideal.Quotient.mk 𝔪 (ε₀ a₁ * ε₀ a₂); rw [map_mul])
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
  have hπTu_idem : IsIdempotentElem (πT u) := hu.map πT.toRingHom
  have hπTu_eq_one : πT u = 1 := by
    rw [idempotent_eq_algebraMap_tensor_of_local_field εB εB hπTu_idem,
      hφ_πT u, hεu, map_one, map_one]
  let JT : Ideal (A₀ ⊗[R] A₀) := 𝔪.map (algebraMap R (A₀ ⊗[R] A₀))
  let Q := (A₀ ⊗[R] A₀) ⧸ JT
  let : Algebra k Q := (Ideal.Quotient.lift 𝔪
    ((Ideal.Quotient.mk JT).comp (algebraMap R (A₀ ⊗[R] A₀)))
    (fun r hr ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hr))).toAlgebra
  have : IsScalarTower R k Q := IsScalarTower.of_algebraMap_eq fun r ↦ rfl
  let mkQ : A₀ ⊗[R] A₀ →ₐ[R] Q := Ideal.Quotient.mkₐ R JT
  have hiL_le : J₀ ≤ RingHom.ker
      (mkQ.comp (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A₀)
        (B := A₀))).toRingHom :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      change Ideal.Quotient.mk JT (algebraMap R A₀ r ⊗ₜ[R] (1 : A₀)) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hr)
  let iL_R : B →ₐ[R] Q := Ideal.Quotient.liftₐ J₀
    (mkQ.comp (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A₀) (B := A₀))) hiL_le
  have hiR_le : J₀ ≤ RingHom.ker
      (mkQ.comp (Algebra.TensorProduct.includeRight (R := R) (A := A₀) (B := A₀))).toRingHom :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      change Ideal.Quotient.mk JT ((1 : A₀) ⊗ₜ[R] algebraMap R A₀ r) = 0
      have h : (1 : A₀) ⊗ₜ[R] algebraMap R A₀ r = algebraMap R (A₀ ⊗[R] A₀) r := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [h]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hr)
  let iR_R : B →ₐ[R] Q := Ideal.Quotient.liftₐ J₀
    (mkQ.comp (Algebra.TensorProduct.includeRight (R := R) (A := A₀) (B := A₀))) hiR_le
  let mkK (g : B →ₐ[R] Q) : B →ₐ[k] Q :=
    { toRingHom := g.toRingHom
      commutes' := fun c ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        change g (algebraMap k B (algebraMap R k r)) = algebraMap k Q (algebraMap R k r)
        rw [← IsScalarTower.algebraMap_apply R k B r, ← IsScalarTower.algebraMap_apply R k Q r]
        exact g.commutes r }
  let inv : B ⊗[k] B →ₐ[k] Q :=
    Algebra.TensorProduct.lift (mkK iL_R) (mkK iR_R) (fun _ _ ↦ mul_comm _ _)
  have hinv_πT : ∀ t : A₀ ⊗[R] A₀, inv (πT t) = Ideal.Quotient.mk JT t := fun t ↦
    TensorProduct.inductionOn t (fun a₁ a₂ ↦ by
      rw [hπT_tmul]
      change Ideal.Quotient.mk JT (a₁ ⊗ₜ[R] (1 : A₀)) *
        Ideal.Quotient.mk JT ((1 : A₀) ⊗ₜ[R] a₂) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂])
  have hmk_eq : Ideal.Quotient.mk JT u = Ideal.Quotient.mk JT (1 : A₀ ⊗[R] A₀) := by
    rw [← hinv_πT u, ← hinv_πT 1, hπTu_eq_one, map_one (f := πT)]
  have : Algebra.IsIntegral R (A₀ ⊗[R] A₀) := Algebra.IsIntegral.of_finite R (A₀ ⊗[R] A₀)
  exact TauCeti.HenselianRing.injOn_quotient_mk_map_isIdempotentElem
    (S := R) (T := A₀ ⊗[R] A₀) 𝔪 hu IsIdempotentElem.one hmk_eq

/-- The connected component of `Spec O(H)` containing the image of the closed point of `R` under
the identity section (counit). -/
noncomputable def identityComponent (H : FiniteGroupScheme R) :
    ConnectedComponents (PrimeSpectrum (coordinateHopfAlgebra R H)) :=
  ConnectedComponents.mk
    (PrimeSpectrum.comap (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R H)).toRingHom
      (IsLocalRing.closedPoint R))

/-- The clopen idempotent of `O(H)` cutting out the identity connected component `H^0`. -/
noncomputable def identityIdempotent (H : FiniteGroupScheme R) :
    coordinateHopfAlgebra R H :=
  have := TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
    R (coordinateHopfAlgebra R H)
  PrimeSpectrum.connectedComponentsIdempotent (identityComponent H)

/-- The defining ideal of the identity connected component `H^0` in `O(H)`. -/
noncomputable def identityComponentIdeal (H : FiniteGroupScheme R) :
    Ideal (coordinateHopfAlgebra R H) :=
  have := TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
    R (coordinateHopfAlgebra R H)
  PrimeSpectrum.connectedComponentsIdeal (identityComponent H)

/-- The identity connected component element `identityIdempotent H` is idempotent. -/
theorem isIdempotentElem_identityIdempotent (H : FiniteGroupScheme R) :
    IsIdempotentElem (identityIdempotent H) := by
  have := TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
    R (coordinateHopfAlgebra R H)
  exact PrimeSpectrum.isIdempotentElem_connectedComponentsIdempotent (identityComponent H)

/-- The counit evaluates to `1` on `identityIdempotent H`. -/
theorem counit_identityIdempotent (H : FiniteGroupScheme R) :
    Coalgebra.counit (R := R) (identityIdempotent H) = 1 := by
  let A := coordinateHopfAlgebra R H
  let ε := Bialgebra.counitAlgHom R A
  have := TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
    R A
  have hidem : IsIdempotentElem (ε (identityIdempotent H)) :=
    (isIdempotentElem_identityIdempotent H).map ε.toRingHom
  rcases isIdempotentElem_eq_zero_or_one_of_isLocalRing hidem with h0 | h1
  · exfalso
    let x₀ : PrimeSpectrum A := PrimeSpectrum.comap ε.toRingHom (IsLocalRing.closedPoint R)
    have hmem : x₀ ∈ PrimeSpectrum.basicOpen (identityIdempotent H) :=
      (PrimeSpectrum.mem_basicOpen_connectedComponentsIdempotent (identityComponent H) x₀).mpr rfl
    have hnot : ε (identityIdempotent H) ∉ IsLocalRing.maximalIdeal R := hmem
    rw [h0] at hnot
    exact hnot (IsLocalRing.maximalIdeal R).zero_mem
  · exact h1

/-- Membership in `identityComponentIdeal H` is equivalent to annihilation by
`identityIdempotent H`. -/
theorem mem_identityComponentIdeal_iff (H : FiniteGroupScheme R)
    (a : coordinateHopfAlgebra R H) :
    a ∈ identityComponentIdeal H ↔ identityIdempotent H * a = 0 := by
  let A := coordinateHopfAlgebra R H
  have hfin := TauCeti.HenselianLocalRing.finite_connectedComponents_primeSpectrum_of_finite R A
  have hdisc :=
    TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite R A
  let C₀ := identityComponent H
  let e₀ := identityIdempotent H
  let I₀ := identityComponentIdeal H
  constructor
  · intro ha
    let eqv :=
      TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal (R := R) (S := A)
    apply eqv.injective
    rw [map_zero]
    ext C
    rw [TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal_apply,
      Pi.zero_apply, map_mul]
    by_cases hC : C = C₀
    · subst hC
      have ha' : Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C₀) a = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr ha
      rw [ha', mul_zero]
    · have heC : Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C) e₀ = 0 := by
        have hmul : e₀ * PrimeSpectrum.connectedComponentsIdempotent C = 0 :=
          PrimeSpectrum.connectedComponentsIdempotent_mul_eq_zero (Ne.symm hC)
        have h1 := congrArg (Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C)) hmul
        rw [map_mul, PrimeSpectrum.quotientMk_connectedComponentsIdempotent_eq_one C, mul_one,
          map_zero] at h1
        exact h1
      rw [heC, zero_mul]
  · intro ha
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := congrArg (Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C₀)) ha
    have hmk : Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal C₀) e₀ = 1 :=
      PrimeSpectrum.quotientMk_connectedComponentsIdempotent_eq_one C₀
    rw [map_mul, hmk, one_mul, map_zero] at h1
    exact h1

/-- `identityComponentIdeal H` is the principal ideal generated by `1 - identityIdempotent H`. -/
theorem identityComponentIdeal_eq_span (H : FiniteGroupScheme R) :
    identityComponentIdeal H = Ideal.span {1 - identityIdempotent H} := by
  ext a
  rw [mem_identityComponentIdeal_iff, Ideal.mem_span_singleton']
  constructor
  · intro ha
    refine ⟨a, ?_⟩
    calc a * (1 - identityIdempotent H) = a - identityIdempotent H * a := by ring
      _ = a := by rw [ha, sub_zero]
  · rintro ⟨b, rfl⟩
    have he := isIdempotentElem_identityIdempotent H
    calc identityIdempotent H * (b * (1 - identityIdempotent H))
        = b * (identityIdempotent H - identityIdempotent H * identityIdempotent H) := by ring
      _ = 0 := by rw [he.eq, sub_self, mul_zero]

/-- The quotient of `O(H)` by `identityComponentIdeal H` is a Henselian local ring. -/
theorem henselianLocalRing_quotient_identityComponentIdeal (H : FiniteGroupScheme R) :
    HenselianLocalRing (coordinateHopfAlgebra R H ⧸ identityComponentIdeal H) := by
  have := TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
    R (coordinateHopfAlgebra R H)
  exact TauCeti.HenselianLocalRing.henselianLocalRing_quotient_connectedComponentsIdeal_of_finite
    R (coordinateHopfAlgebra R H) (identityComponent H)

/-- `identityComponentIdeal H` upgraded to a Hopf ideal of `O(H)`. -/
noncomputable def identityComponentHopfIdeal (H : FiniteGroupScheme R) :
    HopfIdeal R (coordinateHopfAlgebra R H) := by
  let A := coordinateHopfAlgebra R H
  let I₀ := identityComponentIdeal H
  let e₀ := identityIdempotent H
  let A₀ := A ⧸ I₀
  have hHens : HenselianLocalRing A₀ := henselianLocalRing_quotient_identityComponentIdeal H
  have hfinA₀ : Module.Finite R A₀ := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ R I₀).toLinearMap Ideal.Quotient.mk_surjective
  have hcounit : ∀ x ∈ I₀, Coalgebra.counit (R := R) x = 0 := fun x hx ↦ by
    have hmul : e₀ * x = 0 := (mem_identityComponentIdeal_iff H x).mp hx
    have h1 := congrArg (Bialgebra.counitAlgHom R A) hmul
    rw [map_mul, map_zero] at h1
    change Coalgebra.counit (R := R) e₀ * Coalgebra.counit (R := R) x = 0 at h1
    rwa [counit_identityIdempotent H, one_mul] at h1
  let ε₀ : A₀ →ₐ[R] R := Ideal.Quotient.liftₐ I₀ (Bialgebra.counitAlgHom R A)
    fun x hx ↦ RingHom.mem_ker.mpr (hcounit x hx)
  have hmk_e₀ : Ideal.Quotient.mk I₀ e₀ = 1 := by
    have := TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
      R A
    exact PrimeSpectrum.quotientMk_connectedComponentsIdempotent_eq_one (identityComponent H)
  have hS_e₀ : Ideal.Quotient.mk I₀ (HopfAlgebra.antipode R e₀) = 1 := by
    have hidem : IsIdempotentElem (Ideal.Quotient.mk I₀ (HopfAlgebra.antipode R e₀)) :=
      ((isIdempotentElem_identityIdempotent H).map (HopfAlgebra.antipodeAlgHom R A).toRingHom).map
        (Ideal.Quotient.mk I₀)
    rcases isIdempotentElem_eq_zero_or_one_of_isLocalRing hidem with h0 | h1
    · exfalso
      have hε : ε₀ (Ideal.Quotient.mk I₀ (HopfAlgebra.antipode R e₀)) = 1 := by
        change Coalgebra.counit (R := R) (HopfAlgebra.antipode R e₀) = 1
        rw [HopfAlgebra.counit_antipode, counit_identityIdempotent H]
      rw [h0, map_zero] at hε
      exact zero_ne_one hε
    · exact h1
  have hantipode : ∀ x ∈ I₀, HopfAlgebra.antipode R x ∈ I₀ := by
    intro x hx
    change x ∈ identityComponentIdeal H at hx
    rw [identityComponentIdeal_eq_span, Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I₀ (HopfAlgebra.antipodeAlgHom R A (y * (1 - e₀))) = 0
    rw [map_mul, map_sub, map_one, map_mul, map_sub, map_one]
    change Ideal.Quotient.mk I₀ (HopfAlgebra.antipode R y) *
      (1 - Ideal.Quotient.mk I₀ (HopfAlgebra.antipode R e₀)) = 0
    rw [hS_e₀, sub_self, mul_zero]
  let q2 : A ⊗[R] A →ₐ[R] A₀ ⊗[R] A₀ :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I₀) (Ideal.Quotient.mkₐ R I₀)
  have hcomul_e₀ : q2 (Coalgebra.comul (R := R) e₀) = 1 := by
    let u : A₀ ⊗[R] A₀ := q2 (Coalgebra.comul (R := R) e₀)
    have hu : IsIdempotentElem u :=
      (isIdempotentElem_identityIdempotent H).map (q2.comp (Bialgebra.comulAlgHom R A)).toRingHom
    have hεu : Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) u = 1 := by
      have hcomp : ∀ t : A ⊗[R] A,
          Algebra.TensorProduct.lift ε₀ ε₀ (fun _ _ ↦ mul_comm _ _) (q2 t) =
            Algebra.TensorProduct.lift (Bialgebra.counitAlgHom R A) (Bialgebra.counitAlgHom R A)
              (fun _ _ ↦ mul_comm _ _) t := fun t ↦
        TensorProduct.inductionOn t (fun a b ↦ by
          simp only [q2, Algebra.TensorProduct.map_tmul, ε₀]
          rfl)
          (fun t₁ t₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂])
      rw [hcomp (Coalgebra.comul (R := R) e₀)]
      have hlid : Algebra.TensorProduct.lift (Bialgebra.counitAlgHom R A)
          (Bialgebra.counitAlgHom R A) (fun _ _ ↦ mul_comm _ _) (Coalgebra.comul (R := R) e₀) =
          Coalgebra.counit (R := R) (TensorProduct.lid R A
            (LinearMap.rTensor A (Coalgebra.counit (R := R)) (Coalgebra.comul (R := R) e₀))) := by
        generalize Coalgebra.comul (R := R) e₀ = t
        refine TensorProduct.inductionOn t (fun a b ↦ ?_)
          (fun t₁ t₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
        rfl
      rw [hlid]
      have hrc : LinearMap.rTensor A (Coalgebra.counit (R := R)) (Coalgebra.comul (R := R) e₀) =
          (1 : R) ⊗ₜ[R] e₀ :=
        LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := R) (A := A)) e₀
      rw [hrc, TensorProduct.lid_tmul, one_smul, counit_identityIdempotent H]
    exact isIdempotentElem_eq_zero_or_one_tensor_local ε₀ hu hεu
  have hcomul : ∀ x ∈ I₀, Coalgebra.comul (R := R) x ∈
      Ideal.leftTensorIdeal R A I₀ ⊔ Ideal.rightTensorIdeal R A I₀ := by
    intro x hx
    change x ∈ identityComponentIdeal H at hx
    rw [identityComponentIdeal_eq_span, Ideal.mem_span_singleton'] at hx
    obtain ⟨y, rfl⟩ := hx
    have hq2_zero : q2 (Coalgebra.comul (R := R) (y * (1 - e₀))) = 0 := by
      change q2 (Bialgebra.comulAlgHom R A (y * (1 - e₀))) = 0
      rw [map_mul, map_sub, map_one, map_mul, map_sub, map_one]
      change q2 (Coalgebra.comul (R := R) y) * (1 - q2 (Coalgebra.comul (R := R) e₀)) = 0
      rw [hcomul_e₀, sub_self, mul_zero]
    let s : A₀ →ₗ[R] A := Submodule.liftQ (I₀.restrictScalars R)
      { toFun := fun a ↦ e₀ * a
        map_add' := fun a b ↦ mul_add e₀ a b
        map_smul' := fun r a ↦ by simp }
      (fun a ha ↦ (mem_identityComponentIdeal_iff H a).mp ha)
    have hss : ∀ t : A ⊗[R] A, TensorProduct.map s s (q2 t) = (e₀ ⊗ₜ[R] e₀) * t := by
      intro t
      refine TensorProduct.inductionOn t (fun a b ↦ ?_)
        (fun t₁ t₂ h₁ h₂ ↦ by rw [map_add, map_add, mul_add, h₁, h₂])
      simp only [q2, Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      rfl
    have hmul0 : (e₀ ⊗ₜ[R] e₀) * Coalgebra.comul (R := R) (y * (1 - e₀)) = 0 := by
      rw [← hss, hq2_zero, map_zero]
    have h1 : (1 - e₀) ⊗ₜ[R] (1 : A) ∈ Ideal.leftTensorIdeal R A I₀ := by
      have hmem : 1 - e₀ ∈ I₀ := by
        change 1 - e₀ ∈ identityComponentIdeal H
        rw [identityComponentIdeal_eq_span]
        exact Ideal.subset_span rfl
      rw [Ideal.leftTensorIdeal_def]
      exact Ideal.mem_map_of_mem
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := A)).toRingHom hmem
    have h2 : (1 : A) ⊗ₜ[R] (1 - e₀) ∈ Ideal.rightTensorIdeal R A I₀ := by
      have hmem : 1 - e₀ ∈ I₀ := by
        change 1 - e₀ ∈ identityComponentIdeal H
        rw [identityComponentIdeal_eq_span]
        exact Ideal.subset_span rfl
      rw [Ideal.rightTensorIdeal_def]
      exact Ideal.mem_map_of_mem
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A)).toRingHom hmem
    have hsplit : (1 : A ⊗[R] A) - e₀ ⊗ₜ[R] e₀ =
        (1 - e₀) ⊗ₜ[R] (1 : A) + (e₀ ⊗ₜ[R] (1 : A)) * ((1 : A) ⊗ₜ[R] (1 - e₀)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      change (1 : A) ⊗ₜ[R] (1 : A) - e₀ ⊗ₜ[R] e₀ = _
      abel
    have hmem_one : (1 : A ⊗[R] A) - e₀ ⊗ₜ[R] e₀ ∈
        Ideal.leftTensorIdeal R A I₀ ⊔ Ideal.rightTensorIdeal R A I₀ := by
      rw [hsplit]
      exact Ideal.add_mem _ (Ideal.mem_sup_left h1)
        (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right h2))
    have heq : Coalgebra.comul (R := R) (y * (1 - e₀)) =
        ((1 : A ⊗[R] A) - e₀ ⊗ₜ[R] e₀) * Coalgebra.comul (R := R) (y * (1 - e₀)) := by
      rw [sub_mul, one_mul, hmul0, sub_zero]
    rw [heq]
    exact Ideal.mul_mem_right _ _ hmem_one
  exact HopfIdeal.ofIdeal I₀ hcomul hcounit hantipode

/-- The underlying ideal of `identityComponentHopfIdeal H` is `identityComponentIdeal H`. -/
@[simp] theorem identityComponentHopfIdeal_toIdeal (H : FiniteGroupScheme R) :
    (identityComponentHopfIdeal H).toIdeal = identityComponentIdeal H := by
  unfold identityComponentHopfIdeal; rfl

/-- The quotient of `O(H)` by `identityComponentIdeal H` is projective as an `R`-module. -/
theorem projective_quotient_identityComponentIdeal (H : FiniteGroupScheme R) :
    Module.Projective R (coordinateHopfAlgebra R H ⧸ identityComponentIdeal H) := by
  let A := coordinateHopfAlgebra R H
  let I₀ := identityComponentIdeal H
  let e₀ := identityIdempotent H
  let A₀ := A ⧸ I₀
  let f : A →ₗ[R] A₀ := (Ideal.Quotient.mkₐ R I₀).toLinearMap
  let s : A₀ →ₗ[R] A := Submodule.liftQ (I₀.restrictScalars R)
    { toFun := fun a ↦ e₀ * a
      map_add' := fun a b ↦ mul_add e₀ a b
      map_smul' := fun r a ↦ by simp }
    (fun a ha ↦ (mem_identityComponentIdeal_iff H a).mp ha)
  have hfs : f.comp s = LinearMap.id := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I₀ (e₀ * a) = Ideal.Quotient.mk I₀ a
    have := TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
      R A
    have hmk : Ideal.Quotient.mk I₀ e₀ = 1 :=
      PrimeSpectrum.quotientMk_connectedComponentsIdempotent_eq_one (identityComponent H)
    rw [map_mul, hmk, one_mul]
  exact Module.Projective.of_split s f hfs

/-- The coordinate Hopf algebra `O(H) / identityComponentHopfIdeal H` of the identity connected
component `H^0`. -/
noncomputable def connectedHopfAlg (H : FiniteGroupScheme R) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R := by
  let A := coordinateHopfAlgebra R H
  let I₀ := identityComponentHopfIdeal H
  let Q := CommHopfAlgCat.quotient A.obj I₀
  have hto : I₀.toIdeal = identityComponentIdeal H := rfl
  have hfin : Module.Finite R Q := Module.Finite.of_surjective
    (CommHopfAlgCat.mkQuotient A.obj I₀).hom.toLinearMap
    (CommHopfAlgCat.mkQuotient_surjective A.obj I₀)
  have hproj : Module.Projective R Q := by
    change Module.Projective R (A ⧸ I₀.toIdeal)
    rw [hto]
    exact projective_quotient_identityComponentIdeal H
  have hcocomm : Coalgebra.IsCocomm R Q := isCocomm_quotient I₀
  exact ⟨Q, (TauCeti.finiteLocallyFreeBicommutativeHopfAlgProperty_iff R Q).mpr
    ⟨hfin, hproj, hcocomm⟩⟩

/-- The underlying commutative Hopf algebra of `connectedHopfAlg H` is the Hopf quotient of `O(H)`
by `identityComponentHopfIdeal H`. -/
theorem connectedHopfAlg_obj_eq (H : FiniteGroupScheme R) :
    (connectedHopfAlg H).obj =
      CommHopfAlgCat.quotient (coordinateHopfAlgebra R H).obj (identityComponentHopfIdeal H) := by
  unfold connectedHopfAlg; rfl

/-- The canonical surjective quotient homomorphism `O(H) ⟶ connectedHopfAlg H`. -/
noncomputable def connectedHopfProj (H : FiniteGroupScheme R) :
    coordinateHopfAlgebra R H ⟶ connectedHopfAlg H :=
  ObjectProperty.homMk
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R H).obj (identityComponentHopfIdeal H))

/-- The quotient homomorphism `connectedHopfProj H` is surjective. -/
theorem connectedHopfProj_surjective (H : FiniteGroupScheme R) :
    Function.Surjective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (connectedHopfProj H)) :=
  CommHopfAlgCat.mkQuotient_surjective (coordinateHopfAlgebra R H).obj
    (identityComponentHopfIdeal H)

/-- The identity connected component `H^0` of a finite locally free commutative group scheme `H`
over a Henselian local ring `R`. -/
noncomputable def connectedComponent (H : FiniteGroupScheme R) : FiniteGroupScheme R :=
  (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).functor.obj (Opposite.op (connectedHopfAlg H))

/-- The canonical closed immersion `H^0 ↪ H` of the identity connected component into `H`. -/
noncomputable def connectedIncl (H : FiniteGroupScheme R) : connectedComponent H ⟶ H :=
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  E.functor.map (connectedHopfProj H).op ≫ E.counitIso.hom.app H

/-- Canonical Hopf algebra isomorphism `O(H^0) ≅ connectedHopfAlg H`. -/
noncomputable def connectedComponentHopfIso (H : FiniteGroupScheme R) :
    coordinateHopfAlgebra R (connectedComponent H) ≅ connectedHopfAlg H :=
  ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
    R).unitIso.app (Opposite.op (connectedHopfAlg H))).unop

/-- When the coordinate ring `O(H)` is local, `identityIdempotent H = 1`. -/
theorem identityIdempotent_eq_one_of_isLocalRing (H : FiniteGroupScheme R)
    [IsLocalRing (coordinateHopfAlgebra R H)] :
    identityIdempotent H = 1 := by
  rcases isIdempotentElem_eq_zero_or_one_of_isLocalRing
      (isIdempotentElem_identityIdempotent H) with h0 | h1
  · exfalso
    have hε := counit_identityIdempotent H
    rw [h0, map_zero] at hε
    exact zero_ne_one hε
  · exact h1

/-- When the coordinate ring `O(H)` is local, `identityComponentIdeal H = ⊥`. -/
theorem identityComponentIdeal_eq_bot_of_isLocalRing (H : FiniteGroupScheme R)
    [IsLocalRing (coordinateHopfAlgebra R H)] :
    identityComponentIdeal H = ⊥ := by
  rw [identityComponentIdeal_eq_span, identityIdempotent_eq_one_of_isLocalRing, sub_self,
    Ideal.span_singleton_eq_bot]

/-- When the coordinate ring `O(H)` is local, the canonical inclusion `H^0 ↪ H` is an
isomorphism. -/
theorem isIso_connectedIncl_of_isLocalRing (H : FiniteGroupScheme R)
    [IsLocalRing (coordinateHopfAlgebra R H)] :
    IsIso (connectedIncl H) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let A := coordinateHopfAlgebra R H
  let I₀ := identityComponentHopfIdeal H
  have hbot : I₀.toIdeal = ⊥ := identityComponentIdeal_eq_bot_of_isLocalRing H
  let qInv : connectedHopfAlg H ⟶ A :=
    ObjectProperty.homMk (CommHopfAlgCat.liftQuotient I₀ (𝟙 A.obj) (by rw [hbot]; exact bot_le))
  have hcomp1 : connectedHopfProj H ≫ qInv = 𝟙 A := by
    apply ObjectProperty.hom_ext
    exact CommHopfAlgCat.mkQuotient_comp_liftQuotient I₀ (𝟙 A.obj) (by rw [hbot]; exact bot_le)
  have hq_epi : Epi (connectedHopfProj H) := ⟨fun {Z} f g hfg ↦ by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := connectedHopfProj_surjective H y
    have hx := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x) hfg
    simpa [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] using hx⟩
  have hcomp2 : qInv ≫ connectedHopfProj H = 𝟙 (connectedHopfAlg H) := by
    apply (cancel_epi (connectedHopfProj H)).mp
    rw [← Category.assoc, hcomp1, Category.id_comp, Category.comp_id]
  have hIsoQ : IsIso (connectedHopfProj H) := ⟨⟨qInv, hcomp1, hcomp2⟩⟩
  change IsIso (E.functor.map (connectedHopfProj H).op ≫ E.counitIso.hom.app H)
  infer_instance

theorem isClosedImmersion_connectedIncl (H : FiniteGroupScheme R) :
    IsClosedImmersion ((forgetToGrp R).map (connectedIncl H)).hom.hom.left := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let q : coordinateHopfAlgebra R H ⟶ connectedHopfAlg H :=
    ObjectProperty.homMk
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R H).obj (identityComponentHopfIdeal H))
  have hq_surj : Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom q) :=
    CommHopfAlgCat.mkQuotient_surjective (coordinateHopfAlgebra R H).obj
      (identityComponentHopfIdeal H)
  have h1 : IsClosedImmersion ((forgetToGrp R).map (E.functor.map q.op)).hom.hom.left :=
    (morphismProperty_hopfSpec_map_left_iff (@IsClosedImmersion) q).mpr
      ((IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd
        RingHom.surjective_respectsIso _).mpr hq_surj)
  have h2 : IsIso ((forgetToGrp R).map (E.counitIso.hom.app H)).hom.hom.left :=
    Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) (E.counitIso.hom.app H)
  change IsClosedImmersion (((forgetToGrp R).map (E.functor.map q.op)).hom.hom.left ≫
    ((forgetToGrp R).map (E.counitIso.hom.app H)).hom.hom.left)
  infer_instance

theorem mono_connectedIncl (H : FiniteGroupScheme R) : Mono (connectedIncl H) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let q : coordinateHopfAlgebra R H ⟶ connectedHopfAlg H :=
    ObjectProperty.homMk
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R H).obj (identityComponentHopfIdeal H))
  have hq_surj : Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom q) :=
    CommHopfAlgCat.mkQuotient_surjective (coordinateHopfAlgebra R H).obj
      (identityComponentHopfIdeal H)
  have hq_epi : Epi q := ⟨fun {Z} f g hfg ↦ by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hq_surj y
    have hx := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m x) hfg
    simpa [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] using hx⟩
  have hmono_qop : Mono q.op := inferInstance
  have hmono_map : Mono (E.functor.map q.op) := inferInstance
  change Mono (E.functor.map q.op ≫ E.counitIso.hom.app H)
  infer_instance

theorem henselianLocalRing_coordinateHopfAlgebra_connectedComponent (H : FiniteGroupScheme R) :
    HenselianLocalRing (coordinateHopfAlgebra R (connectedComponent H)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let iso : connectedHopfAlg H ≅ coordinateHopfAlgebra R (connectedComponent H) :=
    (E.unitIso.app (Opposite.op (connectedHopfAlg H))).unop.symm
  have hHens : HenselianLocalRing (connectedHopfAlg H) :=
    henselianLocalRing_quotient_identityComponentIdeal H
  let eRing : connectedHopfAlg H ≃+* coordinateHopfAlgebra R (connectedComponent H) :=
    RingEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom iso.hom).toAlgHom.toRingHom
      (ConcreteCategory.bijective_of_isIso iso.hom)
  let : IsLocalRing (coordinateHopfAlgebra R (connectedComponent H)) :=
    eRing.isLocalRing
  have hmax : (IsLocalRing.maximalIdeal (connectedHopfAlg H)).map eRing.toRingHom =
      IsLocalRing.maximalIdeal (coordinateHopfAlgebra R (connectedComponent H)) := by
    apply IsLocalRing.eq_maximalIdeal
    exact Ideal.map_isMaximal_of_equiv eRing
  refine ⟨?_⟩
  intro f hf a₀ hfa₀ hunit
  let f' : Polynomial (connectedHopfAlg H) := f.map eRing.symm.toRingHom
  have hf' : f'.Monic := hf.map eRing.symm.toRingHom
  have h1 : f'.eval (eRing.symm a₀) ∈ IsLocalRing.maximalIdeal (connectedHopfAlg H) := by
    have heval : f'.eval (eRing.symm a₀) = eRing.symm (f.eval a₀) := by
      simpa [f', Polynomial.eval_map] using (Polynomial.hom_eval₂ f (RingHom.id _)
        eRing.symm.toRingHom a₀).symm
    rw [heval]
    have hmem : f.eval a₀ ∈ (IsLocalRing.maximalIdeal (connectedHopfAlg H)).map eRing.toRingHom :=
      hmax ▸ hfa₀
    rw [Ideal.mem_map_iff_of_surjective eRing.toRingHom eRing.surjective] at hmem
    obtain ⟨y, hy, hy'⟩ := hmem
    rw [← hy']
    simpa using hy
  have h2 : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (connectedHopfAlg H))
      (f'.derivative.eval (eRing.symm a₀))) := by
    have heval : f'.derivative.eval (eRing.symm a₀) = eRing.symm (f.derivative.eval a₀) := by
      simpa [f', Polynomial.derivative_map, Polynomial.eval_map] using
        (Polynomial.hom_eval₂ f.derivative (RingHom.id _) eRing.symm.toRingHom a₀).symm
    rw [heval]
    exact (hunit.map eRing.symm.toRingHom).map (Ideal.Quotient.mk _)
  obtain ⟨a, ha_root, ha_sub⟩ := HenselianRing.is_henselian f' hf' (eRing.symm a₀) h1 h2
  refine ⟨eRing a, ?_, ?_⟩
  · have hfa : eRing (f'.eval a) = f.eval (eRing a) := by
      have h := Polynomial.hom_eval₂ f eRing.symm.toRingHom eRing.toRingHom a
      have hcomp : eRing.toRingHom.comp eRing.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun x ↦ eRing.apply_symm_apply x
      simpa [f', Polynomial.eval_map, hcomp, Polynomial.eval₂_id] using h
    change f.eval (eRing a) = 0
    rw [← hfa, ha_root, map_zero]
  · rw [← hmax, Ideal.mem_map_iff_of_surjective eRing.toRingHom eRing.surjective]
    exact ⟨a - eRing.symm a₀, ha_sub, by simp⟩

private lemma identityComponentHopfIdeal_map_le {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    (identityComponentHopfIdeal H₂).map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap f)) ≤
      identityComponentHopfIdeal H₁ := by
  let φ := coordHopfMap f
  change ((identityComponentHopfIdeal H₂).map
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ)).toIdeal ≤
      (identityComponentHopfIdeal H₁).toIdeal
  rw [HopfIdeal.map_toIdeal]
  change Ideal.map (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ).toAlgHom.toRingHom
      (identityComponentIdeal H₂) ≤ identityComponentIdeal H₁
  rw [identityComponentIdeal_eq_span H₂, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
    map_sub, map_one, sub_eq_zero]
  have hHens := henselianLocalRing_quotient_identityComponentIdeal H₁
  let b := Ideal.Quotient.mk (identityComponentIdeal H₁)
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ (identityIdempotent H₂))
  have hb_idem : IsIdempotentElem b :=
    ((isIdempotentElem_identityIdempotent H₂).map
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ).toAlgHom.toRingHom).map _
  rcases isIdempotentElem_eq_zero_or_one_of_isLocalRing hb_idem with h0 | h1
  · exfalso
    have hcounit : ∀ x ∈ identityComponentIdeal H₁, Coalgebra.counit (R := R) x = 0 :=
      fun x hx ↦ (identityComponentHopfIdeal H₁).counit_eq_zero hx
    let ε₁ : (coordinateHopfAlgebra R H₁ ⧸ identityComponentIdeal H₁) →ₐ[R] R :=
      Ideal.Quotient.liftₐ (identityComponentIdeal H₁)
        (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R H₁))
        fun x hx ↦ RingHom.mem_ker.mpr (hcounit x hx)
    have hε : ε₁ b = 1 := by
      change Coalgebra.counit (R := R)
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom φ (identityIdempotent H₂)) = 1
      simp [counit_identityIdempotent H₂]
    rw [h0, map_zero] at hε
    exact zero_ne_one hε
  · exact h1.symm

/-- Functorial induced morphism `H₁^0 ⟶ H₂^0` on identity connected components. -/
noncomputable def connectedMap {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    connectedComponent H₁ ⟶ connectedComponent H₂ :=
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let ψ : connectedHopfAlg H₂ ⟶ connectedHopfAlg H₁ :=
    ObjectProperty.homMk
      (CommHopfAlgCat.quotientMap (identityComponentHopfIdeal H₂) (identityComponentHopfIdeal H₁)
        (coordHopfMap f).hom (identityComponentHopfIdeal_map_le f))
  E.functor.map ψ.op

theorem connectedMap_comp_incl {H₁ H₂ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) :
    connectedMap f ≫ connectedIncl H₂ = connectedIncl H₁ ≫ f := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let φ := coordHopfMap f
  let q₁ : coordinateHopfAlgebra R H₁ ⟶ connectedHopfAlg H₁ :=
    ObjectProperty.homMk
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R H₁).obj (identityComponentHopfIdeal H₁))
  let q₂ : coordinateHopfAlgebra R H₂ ⟶ connectedHopfAlg H₂ :=
    ObjectProperty.homMk
      (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R H₂).obj (identityComponentHopfIdeal H₂))
  let ψ : connectedHopfAlg H₂ ⟶ connectedHopfAlg H₁ :=
    ObjectProperty.homMk
      (CommHopfAlgCat.quotientMap (identityComponentHopfIdeal H₂) (identityComponentHopfIdeal H₁)
        φ.hom (identityComponentHopfIdeal_map_le f))
  have hcomp : q₂ ≫ ψ = φ ≫ q₁ :=
    ObjectProperty.hom_ext _ (CommHopfAlgCat.mkQuotient_comp_quotientMap _ _ _ _)
  have hnat : E.functor.map φ.op ≫ E.counitIso.hom.app H₂ =
      E.counitIso.hom.app H₁ ≫ f := E.counitIso.hom.naturality f
  change E.functor.map ψ.op ≫ (E.functor.map q₂.op ≫ E.counitIso.hom.app H₂) =
    (E.functor.map q₁.op ≫ E.counitIso.hom.app H₁) ≫ f
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, hcomp, op_comp,
    Functor.map_comp, Category.assoc, hnat, ← Category.assoc]

@[simp] theorem connectedMap_id (H : FiniteGroupScheme R) :
    connectedMap (𝟙 H) = 𝟙 (connectedComponent H) := by
  have : Mono (connectedIncl H) := mono_connectedIncl H
  apply (cancel_mono (connectedIncl H)).mp
  rw [connectedMap_comp_incl, Category.comp_id, Category.id_comp]

theorem connectedMap_comp {H₁ H₂ H₃ : FiniteGroupScheme R} (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) :
    connectedMap (f ≫ g) = connectedMap f ≫ connectedMap g := by
  have : Mono (connectedIncl H₃) := mono_connectedIncl H₃
  apply (cancel_mono (connectedIncl H₃)).mp
  rw [connectedMap_comp_incl, Category.assoc, connectedMap_comp_incl,
    ← Category.assoc (connectedMap f), connectedMap_comp_incl, Category.assoc]

@[simp] theorem connectedMap_zeroHom (H₁ H₂ : FiniteGroupScheme R) :
    connectedMap (zeroHom H₁ H₂) = zeroHom (connectedComponent H₁) (connectedComponent H₂) := by
  have : Mono (connectedIncl H₂) := mono_connectedIncl H₂
  apply (cancel_mono (connectedIncl H₂)).mp
  rw [connectedMap_comp_incl, comp_zeroHom, zeroHom_comp]

theorem connectedMap_addHom {H₁ H₂ : FiniteGroupScheme R} (f g : H₁ ⟶ H₂) :
    connectedMap (addHom f g) = addHom (connectedMap f) (connectedMap g) := by
  have : Mono (connectedIncl H₂) := mono_connectedIncl H₂
  apply (cancel_mono (connectedIncl H₂)).mp
  rw [connectedMap_comp_incl, comp_addHom, addHom_comp, connectedMap_comp_incl,
    connectedMap_comp_incl]

theorem connectedMap_nsmulHom {H₁ H₂ : FiniteGroupScheme R} (n : ℕ) (f : H₁ ⟶ H₂) :
    connectedMap (nsmulHom n f) = nsmulHom n (connectedMap f) := by
  have : Mono (connectedIncl H₂) := mono_connectedIncl H₂
  apply (cancel_mono (connectedIncl H₂)).mp
  rw [connectedMap_comp_incl, comp_nsmulHom, nsmulHom_comp, connectedMap_comp_incl]

theorem connectedMap_mulBy (H : FiniteGroupScheme R) (n : ℕ) :
    connectedMap (mulBy H n) = mulBy (connectedComponent H) n := by
  have h1 : mulBy H n = nsmulHom n (𝟙 H) := by
    rw [nsmulHom_eq_mulBy_comp, Category.comp_id]
  have h2 : mulBy (connectedComponent H) n = nsmulHom n (𝟙 (connectedComponent H)) := by
    rw [nsmulHom_eq_mulBy_comp, Category.comp_id]
  rw [h1, h2, connectedMap_nsmulHom, connectedMap_id]

theorem connectedMap_eqToHom {H₁ H₂ : FiniteGroupScheme R} (h : H₁ = H₂) :
    connectedMap (eqToHom h) = eqToHom (congrArg connectedComponent h) := by
  cases h; simp

end ConnectedComponent

end PaperLib.BarsottiTate
