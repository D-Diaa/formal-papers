module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Ideal.Cotangent.Localization
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness
import TauCeti.RingTheory.Smooth.Regular

/-!
# Open-Immersion Proof for the Dynamic Big Cell

This module proves that for a smooth finite-type commutative Hopf algebra `H` over a field `k`
and a cocharacter `l : H →ₐc[k] LaurentPolynomial k`, the dynamic big cell morphism
`U(l⁻¹) × P(l) ⟶ G` is an open immersion (`dynamicBigCellMorphism_isOpenImmersion_aux`).

The proof uses `AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono`:
1. `LocallyOfFinitePresentation` holds since the source and target are finite-type over `k`.
2. `Mono` holds on affine schemes from `U(l⁻¹)(A) ∩ P(l)(A) = 1` over every `k`-algebra `A`.
3. Over an algebraically closed field, flatness at `(1, 1)` follows from Miracle Flatness
   (`TauCeti.Algebra.flat_of_isCohenMacaulay`) together with the Lie-algebra weight decomposition
   `Lie(U(l⁻¹)) ⊕ Lie(P(l)) = Lie(G)`; flatness at every maximal ideal reduces to `(1, 1)` via
   left and right Hopf translations.
4. Faithfully flat descent along `k → AlgebraicClosure k` yields flatness over any field `k`.

## Main declarations

* `AlgebraicGeometry.Parahoric.dynamicBigCellMorphism_isOpenImmersion_aux`: open-immersion theorem
  for the dynamic big cell multiplication morphism `U(l⁻¹) × P(l) ⟶ G`.
-/

open CategoryTheory WithConv TauCeti
open scoped TensorProduct

namespace AlgebraicGeometry.Parahoric

universe u

section Helpers

/-- Coordinate algebra of the opposite dynamic unipotent subgroup `U(l⁻¹)`. -/
private abbrev bigCellU {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) :=
  H ⧸ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal

/-- Coordinate algebra of the dynamic parabolic subgroup `P(l)`. -/
private abbrev bigCellP {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) :=
  H ⧸ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal

/-- Coordinate algebra of `U(l⁻¹) × P(l)`. -/
private abbrev bigCellSource {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) :=
  bigCellU l ⊗[R] bigCellP l

/-- Coordinate homomorphism corepresenting dynamic big cell multiplication
`U(l⁻¹) × P(l) ⟶ G`. Definitionally identical to `dynamicBigCellAlgHom`. -/
private noncomputable abbrev bigCellAlgHom {R H : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐ[R] bigCellSource l :=
  (Algebra.TensorProduct.map
    (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
    (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)).comp
    (Bialgebra.comulAlgHom R H)

/-- The augmentation ideal of a commutative bialgebra over a field is maximal. -/
private theorem isMaximal_augmentationIdeal {k A : Type*} [Field k] [CommRing A] [Bialgebra k A] :
    (Bialgebra.AugmentationIdeal k A).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (Bialgebra.counitAlgHom k A).toRingHom
    fun r ↦ ⟨algebraMap k A r, (Bialgebra.counitAlgHom k A).commutes r⟩

/-- The coordinate algebra of `U(l⁻¹) × P(l)` is of finite type over `k`. -/
private theorem bigCellSource_finiteType {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (l : H →ₐc[k] LaurentPolynomial k) :
    Algebra.FiniteType k (bigCellSource l) := by
  have : Algebra.FiniteType k (bigCellU l) :=
    Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ k l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
      Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k (bigCellP l) :=
    Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ k (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
      Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType (bigCellU l) (bigCellSource l) :=
    Algebra.FiniteType.baseChange (bigCellU l)
  exact Algebra.FiniteType.trans (S := bigCellU l) inferInstance inferInstance

/-- Any `k`-algebra map between finite-type `k`-algebras over a field is finitely presented. -/
private theorem ringHom_finitePresentation_of_finiteType {k R S : Type*} [Field k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (f : R →ₐ[k] S) :
    f.toRingHom.FinitePresentation := by
  let : Algebra R S := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap k S r = f (algebraMap k R r)
    exact (f.commutes r).symm
  have : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType k R S
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- Flatness of a ring homomorphism may be checked after localizing at every maximal ideal of
the target. -/
private theorem ringHom_flat_of_forall_maximal {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S)
    (h : ∀ (m : Ideal S) [m.IsMaximal], (Localization.localRingHom (m.comap f) m f rfl).Flat) :
    f.Flat := by
  let : Algebra R S := f.toAlgebra
  rw [RingHom.Flat]
  apply Module.flat_of_isLocalized_maximal S S (fun m ↦ Localization.AtPrime m)
    (fun m ↦ Algebra.linearMap S _)
  intro m hm
  let : Algebra (Localization.AtPrime (m.comap f)) (Localization.AtPrime m) :=
    (Localization.localRingHom (m.comap f) m f rfl).toAlgebra
  have : IsScalarTower R (Localization.AtPrime (m.comap f)) (Localization.AtPrime m) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (Localization.localRingHom_to_map (m.comap f) m f rfl x).symm
  have : Module.Flat (Localization.AtPrime (m.comap f)) (Localization.AtPrime m) := h m
  exact Module.Flat.trans R (Localization.AtPrime (m.comap f)) (Localization.AtPrime m)

/-- In `WithConv (H →ₐ[R] U ⊗[R] P)`, the big cell coordinate map is the convolution product
of the left and right quotient inclusions. -/
private theorem toConv_bigCellAlgHom {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) :
    toConv (bigCellAlgHom l) =
      toConv (Algebra.TensorProduct.includeLeft.comp
        (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)) *
      toConv ((Algebra.TensorProduct.includeRight (R := R)).comp
        (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) := by
  apply WithConv.ofConv_injective
  ext h
  rw [ofConv_toConv, AlgHom.convMul_apply]
  change Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
      (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
      (Coalgebra.comul (R := R) h) = _
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- Over every commutative `R`-algebra `A`, `U(l⁻¹)(A) ∩ P(l)(A) = 1`. -/
private theorem unipotent_opp_inf_parabolic_eq_bot {R H A : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommRing A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R) :
    TauCeti.Cocharacter.unipotent A l.oppositeCocharacter ⊓
      TauCeti.Cocharacter.parabolic A l = ⊥ := by
  refine le_antisymm (fun g hg ↦ ?_) bot_le
  have hgP : g ∈ TauCeti.Cocharacter.parabolic A l ⊓
      TauCeti.Cocharacter.parabolic A l.oppositeCocharacter :=
    ⟨hg.2, TauCeti.Cocharacter.unipotent_le_parabolic hg.1⟩
  rw [TauCeti.Cocharacter.parabolic_inf_oppositeCocharacter,
    ← TauCeti.Cocharacter.levi_oppositeCocharacter l] at hgP
  exact Subgroup.mem_bot.mpr
    (TauCeti.Cocharacter.eq_one_of_mem_unipotent_of_mem_levi hg.1 hgP)

/-- The big cell coordinate map respects counits. -/
private theorem counitAlgHom_comp_bigCellAlgHom {R H : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) :
    (Bialgebra.counitAlgHom R (bigCellSource l)).comp (bigCellAlgHom l) =
      Bialgebra.counitAlgHom R H := by
  apply toConv_injective
  have hmap := congrArg (AlgHom.mapValue (Bialgebra.counitAlgHom R (bigCellSource l)))
    (toConv_bigCellAlgHom l)
  rw [map_mul, AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
    ofConv_toConv, ofConv_toConv, ofConv_toConv] at hmap
  have hL :
      toConv ((Bialgebra.counitAlgHom R (bigCellSource l)).comp
        ((Algebra.TensorProduct.includeLeft (R := R) (A := bigCellU l) (B := bigCellP l)).comp
          (Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))) =
      1 := by
    apply WithConv.ofConv_injective
    ext x
    change Coalgebra.counit (R := R)
      (Ideal.Quotient.mk l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal x ⊗ₜ[R]
        (1 : bigCellP l)) =
      Coalgebra.counit (R := R) x
    simp [TensorProduct.counit_tmul]
  have hR :
      toConv ((Bialgebra.counitAlgHom R (bigCellSource l)).comp
        ((Algebra.TensorProduct.includeRight (R := R) (A := bigCellU l) (B := bigCellP l)).comp
          (Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal))) =
      1 := by
    apply WithConv.ofConv_injective
    ext x
    change Coalgebra.counit (R := R)
      ((1 : bigCellU l) ⊗ₜ[R]
        Ideal.Quotient.mk (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal x) =
      Coalgebra.counit (R := R) x
    simp [TensorProduct.counit_tmul]
  rw [hL, hR, one_mul] at hmap
  exact hmap

/-- The augmentation ideal of `H` is the pullback along `bigCellAlgHom l` of the augmentation ideal
of `U(l⁻¹) × P(l)`. -/
private theorem augmentationIdeal_eq_comap_bigCellAlgHom {R H : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) :
    Bialgebra.AugmentationIdeal R H =
      (Bialgebra.AugmentationIdeal R (bigCellSource l)).comap (bigCellAlgHom l).toRingHom := by
  ext x
  simp only [Bialgebra.AugmentationIdeal, RingHom.mem_ker, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hc : Bialgebra.counitAlgHom R (bigCellSource l) (bigCellAlgHom l x) =
      Bialgebra.counitAlgHom R H x :=
    AlgHom.congr_fun (counitAlgHom_comp_bigCellAlgHom l) x
  rw [hc]

/-! ### Part 1: `LocallyOfFinitePresentation` and `Mono` -/

/-- The dynamic big cell morphism is locally of finite presentation over a field `k`. -/
private theorem bigCellMorphism_locallyOfFinitePresentation {k : Type u} [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) (l : H →ₐc[k] LaurentPolynomial k) :
    AlgebraicGeometry.LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (bigCellAlgHom l).toRingHom)) := by
  rw [AlgebraicGeometry.LocallyOfFinitePresentation.SpecMap_iff]
  have : Algebra.FiniteType k (bigCellSource l) := bigCellSource_finiteType l
  exact ringHom_finitePresentation_of_finiteType (bigCellAlgHom l)

/-- The dynamic big cell morphism is a monomorphism of schemes. -/
private theorem bigCellMorphism_mono {R : Type u} [CommRing R]
    {H : Type u} [CommRing H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) :
    Mono (Spec.map (CommRingCat.ofHom (bigCellAlgHom l).toRingHom)) := by
  let ψ : H →ₐ[R] bigCellSource l := bigCellAlgHom l
  constructor
  intro Z g₁ g₂ h
  apply Z.affineCover.hom_ext
  intro i
  have : AlgebraicGeometry.IsAffine (Z.affineCover.X i) := inferInstance
  apply (cancel_epi (Z.affineCover.X i).isoSpec.inv).mp
  obtain ⟨α₁, hα₁⟩ := Spec.map_surjective
    ((Z.affineCover.X i).isoSpec.inv ≫ Z.affineCover.f i ≫ g₁)
  obtain ⟨α₂, hα₂⟩ := Spec.map_surjective
    ((Z.affineCover.X i).isoSpec.inv ≫ Z.affineCover.f i ≫ g₂)
  rw [← hα₁, ← hα₂]
  congr 1
  have hspec : Spec.map (CommRingCat.ofHom ψ.toRingHom ≫ α₁) =
      Spec.map (CommRingCat.ofHom ψ.toRingHom ≫ α₂) := by
    rw [Spec.map_comp, Spec.map_comp, hα₁, hα₂]
    simp only [Category.assoc, h]
  have hcomp :
      CommRingCat.ofHom ψ.toRingHom ≫ α₁ = CommRingCat.ofHom ψ.toRingHom ≫ α₂ :=
    Spec.map_injective hspec
  have hring : α₁.hom.comp ψ.toRingHom = α₂.hom.comp ψ.toRingHom :=
    congrArg CommRingCat.Hom.hom hcomp
  let S : Type u := Γ(Z.affineCover.X i, ⊤)
  have halg_eq :
      α₁.hom.comp (algebraMap R (bigCellSource l)) =
        α₂.hom.comp (algebraMap R (bigCellSource l)) := by
    have h1 : ψ.toRingHom.comp (algebraMap R H) = algebraMap R (bigCellSource l) := by
      ext r
      exact ψ.commutes r
    rw [← h1, ← RingHom.comp_assoc, hring, RingHom.comp_assoc]
  let : Algebra R S := (α₁.hom.comp (algebraMap R (bigCellSource l))).toAlgebra
  let β₁ : bigCellSource l →ₐ[R] S :=
    { α₁.hom with commutes' := fun _ ↦ rfl }
  let β₂ : bigCellSource l →ₐ[R] S :=
    { α₂.hom with commutes' := fun r ↦ (DFunLike.congr_fun halg_eq r).symm }
  have hβcomp : β₁.comp ψ = β₂.comp ψ := by
    ext x
    exact DFunLike.congr_fun hring x
  let mkU := Ideal.Quotient.mkₐ R l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
  let mkP := Ideal.Quotient.mkₐ R (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal
  let u₁ : WithConv (H →ₐ[R] S) :=
    toConv ((β₁.comp Algebra.TensorProduct.includeLeft).comp mkU)
  let p₁ : WithConv (H →ₐ[R] S) :=
    toConv ((β₁.comp (Algebra.TensorProduct.includeRight (R := R))).comp mkP)
  let u₂ : WithConv (H →ₐ[R] S) :=
    toConv ((β₂.comp Algebra.TensorProduct.includeLeft).comp mkU)
  let p₂ : WithConv (H →ₐ[R] S) :=
    toConv ((β₂.comp (Algebra.TensorProduct.includeRight (R := R))).comp mkP)
  have hu_mem : ∀ (β : bigCellSource l →ₐ[R] S),
      toConv ((β.comp Algebra.TensorProduct.includeLeft).comp mkU) ∈
        TauCeti.Cocharacter.unipotent S l.oppositeCocharacter := by
    intro β
    rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal (A := S)
        l.oppositeCocharacter,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    change β
      (Ideal.Quotient.mk l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal x ⊗ₜ[R]
        (1 : bigCellP l)) = 0
    have hx' : x ∈ l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal := hx
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx', TensorProduct.zero_tmul, map_zero]
  have hp_mem : ∀ (β : bigCellSource l →ₐ[R] S),
      toConv ((β.comp (Algebra.TensorProduct.includeRight (R := R))).comp mkP) ∈
        TauCeti.Cocharacter.parabolic S l := by
    intro β
    rw [← TauCeti.Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal (A := S) l,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    change β ((1 : bigCellU l) ⊗ₜ[R]
      Ideal.Quotient.mk (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal x) = 0
    have hx' : x ∈ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal := hx
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx', TensorProduct.tmul_zero, map_zero]
  have hmul_eq : ∀ (β : bigCellSource l →ₐ[R] S),
      toConv ((β.comp Algebra.TensorProduct.includeLeft).comp mkU) *
        toConv ((β.comp (Algebra.TensorProduct.includeRight (R := R))).comp mkP) =
      toConv (β.comp ψ) := by
    intro β
    have hmap := congrArg (AlgHom.mapValue β) (toConv_bigCellAlgHom l)
    rw [map_mul] at hmap
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc] using hmap.symm
  have hup : u₁ * p₁ = u₂ * p₂ := by
    rw [hmul_eq β₁, hmul_eq β₂, hβcomp]
  have hcross : u₂⁻¹ * u₁ = p₂ * p₁⁻¹ := by
    have h' := congrArg (fun t ↦ u₂⁻¹ * t * p₁⁻¹) hup
    simpa [mul_assoc] using h'
  have hbot : u₂⁻¹ * u₁ ∈
      TauCeti.Cocharacter.unipotent S l.oppositeCocharacter ⊓
        TauCeti.Cocharacter.parabolic S l :=
    ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (hu_mem β₂)) (hu_mem β₁),
      hcross ▸ Subgroup.mul_mem _ (hp_mem β₂) (Subgroup.inv_mem _ (hp_mem β₁))⟩
  rw [unipotent_opp_inf_parabolic_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at hbot
  have hu_eq : u₁ = u₂ := hbot.symm
  have hp_eq : p₁ = p₂ := mul_left_cancel (hu_eq ▸ hup)
  have hβ_eq : β₁ = β₂ := by
    apply Algebra.TensorProduct.ext
    · apply Ideal.Quotient.algHom_ext R
      exact congrArg WithConv.ofConv hu_eq
    · apply Ideal.Quotient.algHom_ext R
      exact congrArg WithConv.ofConv hp_eq
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact AlgHom.congr_fun hβ_eq x

/-! ### Part 2: Cotangent Isomorphism at `(1, 1)` -/

/-- First projection of a counit-valued derivation on `U ⊗[k] P` onto `U`. -/
private noncomputable def derivationTensorFst {k U P : Type*} [CommRing k] [CommRing U]
    [CommRing P] [Bialgebra k U] [Bialgebra k P]
    (d : Derivation k (U ⊗[k] P) (Bialgebra.CounitAlgebra k (U ⊗[k] P) k)) :
    Derivation k U (Bialgebra.CounitAlgebra k U k) :=
  Derivation.mk'
    ((Bialgebra.CounitAlgebra.algEquivSelf k U k).symm.toLinearMap.comp
      ((Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k).toLinearMap.comp
        ((d : (U ⊗[k] P) →ₗ[k] _).comp Algebra.TensorProduct.includeLeft.toLinearMap)))
    (fun a b ↦ by
      apply (Bialgebra.CounitAlgebra.algEquivSelf k U k).injective
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
        AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply, Derivation.coeFn_coe,
        map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul]
      rw [show (a * b) ⊗ₜ[k] (1 : P) = (a ⊗ₜ[k] (1 : P)) * (b ⊗ₜ[k] (1 : P)) by simp,
        d.leibniz, map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul,
        Bialgebra.CounitAlgebra.algEquivSelf_smul]
      simp [TensorProduct.counit_tmul])

/-- Second projection of a counit-valued derivation on `U ⊗[k] P` onto `P`. -/
private noncomputable def derivationTensorSnd {k U P : Type*} [CommRing k] [CommRing U]
    [CommRing P] [Bialgebra k U] [Bialgebra k P]
    (d : Derivation k (U ⊗[k] P) (Bialgebra.CounitAlgebra k (U ⊗[k] P) k)) :
    Derivation k P (Bialgebra.CounitAlgebra k P k) :=
  Derivation.mk'
    ((Bialgebra.CounitAlgebra.algEquivSelf k P k).symm.toLinearMap.comp
      ((Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k).toLinearMap.comp
        ((d : (U ⊗[k] P) →ₗ[k] _).comp
          (Algebra.TensorProduct.includeRight (R := k)).toLinearMap)))
    (fun a b ↦ by
      apply (Bialgebra.CounitAlgebra.algEquivSelf k P k).injective
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
        AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply, Derivation.coeFn_coe,
        map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul]
      rw [show (1 : U) ⊗ₜ[k] (a * b) = ((1 : U) ⊗ₜ[k] a) * ((1 : U) ⊗ₜ[k] b) by simp,
        d.leibniz, map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul,
        Bialgebra.CounitAlgebra.algEquivSelf_smul]
      simp [TensorProduct.counit_tmul])

/-- Combining a pair of counit-valued derivations on `U` and `P` into one on `U ⊗[k] P`. -/
private noncomputable def derivationTensorInv {k U P : Type*} [CommRing k] [CommRing U]
    [CommRing P] [Bialgebra k U] [Bialgebra k P]
    (dp : Derivation k U (Bialgebra.CounitAlgebra k U k) ×
      Derivation k P (Bialgebra.CounitAlgebra k P k)) :
    Derivation k (U ⊗[k] P) (Bialgebra.CounitAlgebra k (U ⊗[k] P) k) :=
  Derivation.mk'
    ((Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k).symm.toLinearMap.comp
      (TensorProduct.lift
        (LinearMap.mk₂ k
          (fun u p ↦
            Coalgebra.counit (R := k) u * Bialgebra.CounitAlgebra.algEquivSelf k P k (dp.2 p) +
            Coalgebra.counit (R := k) p * Bialgebra.CounitAlgebra.algEquivSelf k U k (dp.1 u))
          (fun u₁ u₂ p ↦ by simp only [map_add]; ring)
          (fun c u p ↦ by simp only [map_smul, dp.1.map_smul, smul_eq_mul]; ring)
          (fun u p₁ p₂ ↦ by simp only [map_add]; ring)
          (fun c u p ↦ by simp only [dp.2.map_smul, map_smul, smul_eq_mul]; ring))))
    (fun x y ↦ by
      apply (Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k).injective
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [add_mul, map_add, add_smul, smul_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
        abel
      | tmul u₁ p₁ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [mul_add, map_add, add_smul, smul_add] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]
          abel
        | tmul u₂ p₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
            AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply, map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul,
            TensorProduct.counit_tmul, Bialgebra.counit_mul, Derivation.leibniz,
            Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
          ring)

private theorem algEquivSelf_derivationTensorFst {k U P : Type*} [CommRing k] [CommRing U]
    [CommRing P] [Bialgebra k U] [Bialgebra k P]
    (d : Derivation k (U ⊗[k] P) (Bialgebra.CounitAlgebra k (U ⊗[k] P) k)) (u : U) :
    Bialgebra.CounitAlgebra.algEquivSelf k U k (derivationTensorFst d u) =
      Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k (d (u ⊗ₜ[k] 1)) := by
  simp only [derivationTensorFst, Derivation.coe_mk', LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeLeft_apply, Derivation.coeFn_coe]

private theorem algEquivSelf_derivationTensorSnd {k U P : Type*} [CommRing k] [CommRing U]
    [CommRing P] [Bialgebra k U] [Bialgebra k P]
    (d : Derivation k (U ⊗[k] P) (Bialgebra.CounitAlgebra k (U ⊗[k] P) k)) (p : P) :
    Bialgebra.CounitAlgebra.algEquivSelf k P k (derivationTensorSnd d p) =
      Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k (d (1 ⊗ₜ[k] p)) := by
  simp only [derivationTensorSnd, Derivation.coe_mk', LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeRight_apply, Derivation.coeFn_coe]

private theorem algEquivSelf_derivationTensorInv_tmul {k U P : Type*} [CommRing k] [CommRing U]
    [CommRing P] [Bialgebra k U] [Bialgebra k P]
    (dp : Derivation k U (Bialgebra.CounitAlgebra k U k) ×
      Derivation k P (Bialgebra.CounitAlgebra k P k)) (u : U) (p : P) :
    Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k (derivationTensorInv dp (u ⊗ₜ[k] p)) =
      Coalgebra.counit (R := k) u * Bialgebra.CounitAlgebra.algEquivSelf k P k (dp.2 p) +
        Coalgebra.counit (R := k) p * Bialgebra.CounitAlgebra.algEquivSelf k U k (dp.1 u) := by
  simp only [derivationTensorInv, Derivation.coe_mk', LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply]

/-- A counit-valued derivation on a tensor product `U ⊗[k] P` of commutative bialgebras splits
into a pair of counit-valued derivations on `U` and `P`. -/
private noncomputable def derivationTensorEquiv {k U P : Type*} [CommRing k] [CommRing U]
    [CommRing P] [Bialgebra k U] [Bialgebra k P] :
    Derivation k (U ⊗[k] P) (Bialgebra.CounitAlgebra k (U ⊗[k] P) k) ≃
      Derivation k U (Bialgebra.CounitAlgebra k U k) ×
        Derivation k P (Bialgebra.CounitAlgebra k P k) where
  toFun d := (derivationTensorFst d, derivationTensorSnd d)
  invFun := derivationTensorInv
  left_inv d := by
    ext x
    apply (Bialgebra.CounitAlgebra.algEquivSelf k (U ⊗[k] P) k).injective
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add]
      exact congrArg₂ (· + ·) hx hy
    | tmul u p =>
      have hprod : u ⊗ₜ[k] p = (u ⊗ₜ[k] (1 : P)) * ((1 : U) ⊗ₜ[k] p) := by simp
      conv_rhs => rw [hprod, d.leibniz]
      rw [algEquivSelf_derivationTensorInv_tmul, algEquivSelf_derivationTensorFst,
        algEquivSelf_derivationTensorSnd]
      simp only [map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul, TensorProduct.counit_tmul,
        Bialgebra.counit_one, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
        mul_one, one_mul]
  right_inv dp := by
    refine Prod.ext ?_ ?_
    · ext u
      apply (Bialgebra.CounitAlgebra.algEquivSelf k U k).injective
      rw [algEquivSelf_derivationTensorFst, algEquivSelf_derivationTensorInv_tmul]
      simp only [Derivation.map_one_eq_zero, map_zero, mul_zero, Bialgebra.counit_one,
        one_mul, zero_add]
    · ext p
      apply (Bialgebra.CounitAlgebra.algEquivSelf k P k).injective
      rw [algEquivSelf_derivationTensorSnd, algEquivSelf_derivationTensorInv_tmul]
      simp only [Derivation.map_one_eq_zero, map_zero, mul_zero, Bialgebra.counit_one,
        one_mul, add_zero]

/-- The Lie algebras of `U(l⁻¹)` and `P(l)` have trivial intersection in `Lie(G)`. -/
private theorem disjoint_lieSubalgebra_unipotentOpp_parabolic {R H : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] (l : H →ₐc[R] LaurentPolynomial R) :
    Disjoint (l.oppositeCocharacter.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule
      ((TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).lieSubalgebra (B := R)).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro d hu hp
  have hu' : (derivationMulEquivTangentKer R H R (.ofAdd d)).val ∈
      TauCeti.Cocharacter.unipotent (DualNumber (Bialgebra.CounitAlgebra R H R))
        l.oppositeCocharacter := by
    rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal l.oppositeCocharacter]
    exact (HopfIdeal.mem_quotientPointsSubgroup_derivationMulEquivTangentKer_iff _ d).mpr hu
  have hp' : (derivationMulEquivTangentKer R H R (.ofAdd d)).val ∈
      TauCeti.Cocharacter.parabolic (DualNumber (Bialgebra.CounitAlgebra R H R)) l := by
    rw [← TauCeti.Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal l]
    exact (HopfIdeal.mem_quotientPointsSubgroup_derivationMulEquivTangentKer_iff _ d).mpr hp
  have hbot : (derivationMulEquivTangentKer R H R (.ofAdd d)).val ∈
      TauCeti.Cocharacter.unipotent (DualNumber (Bialgebra.CounitAlgebra R H R))
        l.oppositeCocharacter ⊓
      TauCeti.Cocharacter.parabolic (DualNumber (Bialgebra.CounitAlgebra R H R)) l :=
    ⟨hu', hp'⟩
  rw [unipotent_opp_inf_parabolic_eq_bot, Subgroup.mem_bot] at hbot
  have hzero : derivationMulEquivTangentKer R H R (.ofAdd d) = 1 := Subtype.ext hbot
  exact Multiplicative.ofAdd.injective
    ((derivationMulEquivTangentKer R H R).injective (hzero.trans (map_one _).symm))

/-- Reversing the cocharacter negates adjoint weights. -/
private theorem adjointWeightSpace_oppositeCocharacter {k H : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    (l : H →ₐc[k] LaurentPolynomial k) (n : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp
          l.oppositeCocharacter)
        (Multiplicative.ofAdd n) =
      Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd (-n)) := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  let negM : Multiplicative ℤ ≃* Multiplicative ℤ :=
    AddEquiv.toMultiplicative (AddEquiv.neg ℤ)
  have hcomp : e.toBialgHom.comp l.oppositeCocharacter =
      (MonoidAlgebra.domCongrBialgEquiv k k negM).toBialgHom.comp (e.toBialgHom.comp l) := by
    apply BialgHom.ext
    intro h
    rw [BialgHom.comp_apply, BialgHom.comp_apply, BialgHom.comp_apply,
      BialgHom.oppositeCocharacter_apply]
    change e (LaurentPolynomial.invert (l h)) =
      MonoidAlgebra.domCongrBialgEquiv k k negM (e (l h))
    induction l h using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul, map_smul, map_smul,
        map_smul, LaurentPolynomial.invert_T]
      congr 1
      change e (AddMonoidAlgebra.single (-n) (1 : k)) =
        MonoidAlgebra.domCongrBialgEquiv k k negM (e (AddMonoidAlgebra.single n (1 : k)))
      rw [AddMonoidAlgebra.toMultiplicativeBialgEquiv_single,
        AddMonoidAlgebra.toMultiplicativeBialgEquiv_single]
      change MonoidAlgebra.single (Multiplicative.ofAdd (-n)) (1 : k) =
        MonoidAlgebra.domCongr k k negM (MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : k))
      rw [MonoidAlgebra.domCongr_single]
      simp [negM]
  rw [hcomp]
  have hn : Multiplicative.ofAdd n = negM (Multiplicative.ofAdd (-n)) := by
    simp [negM]
  rw [hn]
  exact Derivation.adjointWeightSpace_domCongr negM (e.toBialgHom.comp l)
    (Multiplicative.ofAdd (-n))

/-- Every tangent derivation of a finite-type affine group over a field decomposes as a sum of
a derivation in `Lie(U(l⁻¹))` and a derivation in `Lie(P(l))`. -/
private theorem exists_add_lieSubalgebra_unipotentOpp_parabolic {k : Type u} [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) (l : H →ₐc[k] LaurentPolynomial k)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∃ d₁ ∈ l.oppositeCocharacter.unipotentDefiningHopfIdeal.lieSubalgebra (B := k),
      ∃ d₂ ∈ (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).lieSubalgebra (B := k),
        d = d₁ + d₂ := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  let π := e.toBialgHom.comp l
  let W : Multiplicative ℤ → Submodule k (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    Derivation.adjointWeightSpace π
  let x : Module.Dual k (Bialgebra.CotangentSpace k H) :=
    (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).symm d
  let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  let : DirectSum.Decomposition W :=
    (Derivation.isInternal_adjointWeightSpace π).chooseDecomposition
  let : ∀ (i : Multiplicative ℤ) (v : W i), Decidable (v ≠ 0) := fun _ _ ↦ Classical.dec _
  let s := (DirectSum.decompose W x).support
  let xNeg : Module.Dual k (Bialgebra.CotangentSpace k H) :=
    ∑ α ∈ s.filter (fun α : Multiplicative ℤ ↦ α.toAdd < 0),
      (DirectSum.decompose W x α : Module.Dual k (Bialgebra.CotangentSpace k H))
  let xNonneg : Module.Dual k (Bialgebra.CotangentSpace k H) :=
    ∑ α ∈ s.filter (fun α : Multiplicative ℤ ↦ ¬(α.toAdd < 0)),
      (DirectSum.decompose W x α : Module.Dual k (Bialgebra.CotangentSpace k H))
  have hx : xNeg + xNonneg = x := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact DirectSum.sum_support_decompose W x
  refine ⟨Derivation.cotangentLinearEquiv xNeg, ?_,
    Derivation.cotangentLinearEquiv xNonneg, ?_, ?_⟩
  · rw [← LieSubalgebra.mem_toSubmodule,
      BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule l.oppositeCocharacter,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    apply Submodule.sum_mem
    intro α hα
    have hlt : α.toAdd < 0 := (Finset.mem_filter.mp hα).2
    have hpos : 0 < -α.toAdd := neg_pos.mpr hlt
    refine Submodule.mem_iSup_of_mem (-α.toAdd) (Submodule.mem_iSup_of_mem hpos ?_)
    rw [adjointWeightSpace_oppositeCocharacter l (-α.toAdd), neg_neg, ofAdd_toAdd]
    exact (DirectSum.decompose W x α).property
  · rw [← LieSubalgebra.mem_toSubmodule,
      BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule l,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    apply Submodule.sum_mem
    intro α hα
    have hge : 0 ≤ α.toAdd := not_lt.mp (Finset.mem_filter.mp hα).2
    refine Submodule.mem_iSup_of_mem α.toAdd (Submodule.mem_iSup_of_mem hge ?_)
    rw [ofAdd_toAdd]
    exact (DirectSum.decompose W x α).property
  · rw [← map_add, hx, LinearEquiv.apply_symm_apply]

/-- Under cotangent duality and `derivationTensorEquiv`, the dual of the cotangent map of
`bigCellAlgHom l` is the addition map `Lie(U(l⁻¹)) × Lie(P(l)) → Lie(G)`. -/
private theorem cotangentLinearEquiv_dualMap_bigCellAlgHom {k H : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] (l : H →ₐc[k] LaurentPolynomial k)
    (hle : Bialgebra.AugmentationIdeal k H ≤
      (Bialgebra.AugmentationIdeal k (bigCellSource l)).comap (bigCellAlgHom l))
    (y : Module.Dual k (Bialgebra.CotangentSpace k (bigCellSource l))) :
    Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
        (((Bialgebra.AugmentationIdeal k H).mapCotangent
          (Bialgebra.AugmentationIdeal k (bigCellSource l)) (bigCellAlgHom l) hle).dualMap y) =
      HopfIdeal.quotientLieHom l.oppositeCocharacter.unipotentDefiningHopfIdeal
          (derivationTensorEquiv (Derivation.cotangentLinearEquiv y)).1 +
        HopfIdeal.quotientLieHom (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l)
          (derivationTensorEquiv (Derivation.cotangentLinearEquiv y)).2 := by
  let mH := Bialgebra.AugmentationIdeal k H
  let mB := Bialgebra.AugmentationIdeal k (bigCellSource l)
  let T := mH.mapCotangent mB (bigCellAlgHom l) hle
  let d := Derivation.cotangentLinearEquiv (R := k) (A := bigCellSource l) (B := k) y
  let d₁ := (derivationTensorEquiv d).1
  let d₂ := (derivationTensorEquiv d).2
  have hTcot : ∀ h : H, T (Bialgebra.cotangentMap k H h) =
      Bialgebra.cotangentMap k (bigCellSource l) (bigCellAlgHom l h) := by
    intro h
    rw [Bialgebra.cotangentMap_apply, Bialgebra.cotangentMap_apply]
    change mH.mapCotangent mB (bigCellAlgHom l) hle (mH.toCotangent _) = mB.toCotangent _
    rw [Ideal.mapCotangent_toCotangent]
    congr 1
    ext
    have hc : Coalgebra.counit (R := k) (bigCellAlgHom l h) = Coalgebra.counit (R := k) h :=
      AlgHom.congr_fun (counitAlgHom_comp_bigCellAlgHom l) h
    change bigCellAlgHom l (h - algebraMap k H (Coalgebra.counit (R := k) h)) =
      bigCellAlgHom l h - algebraMap k (bigCellSource l)
        (Coalgebra.counit (R := k) (bigCellAlgHom l h))
    rw [map_sub, AlgHom.commutes, hc]
  have hd_split : ∀ (u : bigCellU l) (p : bigCellP l),
      Bialgebra.CounitAlgebra.algEquivSelf k (bigCellSource l) k (d (u ⊗ₜ[k] p)) =
        Coalgebra.counit (R := k) u *
          Bialgebra.CounitAlgebra.algEquivSelf k (bigCellP l) k (d₂ p) +
        Coalgebra.counit (R := k) p *
          Bialgebra.CounitAlgebra.algEquivSelf k (bigCellU l) k (d₁ u) := by
    intro u p
    conv_lhs => rw [← derivationTensorEquiv.symm_apply_apply d]
    exact algEquivSelf_derivationTensorInv_tmul (derivationTensorEquiv d) u p
  ext h
  apply (Bialgebra.CounitAlgebra.algEquivSelf k H k).injective
  rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearMap.dualMap_apply, hTcot,
    ← Derivation.algEquivSelf_cotangentLinearEquiv_apply]
  change Bialgebra.CounitAlgebra.algEquivSelf k (bigCellSource l) k (d (bigCellAlgHom l h)) = _
  conv_rhs =>
    rw [add_apply, map_add, Bialgebra.CounitAlgebra.algEquivSelf_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_apply,
      HopfIdeal.quotientLieHom_apply_apply, HopfIdeal.quotientLieHom_apply_apply]
  let fP : H →ₗ[k] k :=
    (Bialgebra.CounitAlgebra.algEquivSelf k (bigCellP l) k).toLinearMap.comp
      ((d₂ : bigCellP l →ₗ[k] _).comp
        (Ideal.Quotient.mkₐ k
          (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal).toLinearMap)
  let fU : H →ₗ[k] k :=
    (Bialgebra.CounitAlgebra.algEquivSelf k (bigCellU l) k).toLinearMap.comp
      ((d₁ : bigCellU l →ₗ[k] _).comp
        (Ideal.Quotient.mkₐ k
          l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal).toLinearMap)
  have hlin :
      Bialgebra.CounitAlgebra.algEquivSelf k (bigCellSource l) k
        (d (Algebra.TensorProduct.map
          (Ideal.Quotient.mkₐ k l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
          (Ideal.Quotient.mkₐ k (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
          (Coalgebra.comul (R := k) h))) =
      fP (TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H (Coalgebra.comul h))) +
      fU (TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H (Coalgebra.comul h))) := by
    induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      abel
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, hd_split, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        map_smul, smul_eq_mul, fP, fU, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        Derivation.coeFn_coe, AlgHom.toLinearMap_apply]
      rfl
  change Bialgebra.CounitAlgebra.algEquivSelf k (bigCellSource l) k
    (d (Algebra.TensorProduct.map _ _ (Coalgebra.comul (R := k) h))) = fU h + fP h
  have hL : (Coalgebra.counit (R := k)).rTensor H (Coalgebra.comul h) = (1 : k) ⊗ₜ[k] h :=
    LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H)) h
  have hR : (Coalgebra.counit (R := k)).lTensor H (Coalgebra.comul h) = h ⊗ₜ[k] (1 : k) :=
    LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H)) h
  rw [hlin, hL, hR, TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul, add_comm]

/-- The induced map on augmentation cotangent spaces of `bigCellAlgHom l` is bijective. -/
private theorem mapCotangent_bigCellAlgHom_bijective {k : Type u} [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) (l : H →ₐc[k] LaurentPolynomial k)
    (hle : Bialgebra.AugmentationIdeal k H ≤
      (Bialgebra.AugmentationIdeal k (bigCellSource l)).comap (bigCellAlgHom l)) :
    Function.Bijective
      ((Bialgebra.AugmentationIdeal k H).mapCotangent
        (Bialgebra.AugmentationIdeal k (bigCellSource l)) (bigCellAlgHom l) hle) := by
  have : Algebra.FiniteType k (bigCellSource l) := bigCellSource_finiteType l
  let T := (Bialgebra.AugmentationIdeal k H).mapCotangent
    (Bialgebra.AugmentationIdeal k (bigCellSource l)) (bigCellAlgHom l) hle
  rw [← LinearMap.dualMap_bijective_iff]
  constructor
  · intro y₁ y₂ hy
    have hdiff : T.dualMap (y₁ - y₂) = 0 := by
      rw [map_sub, hy, sub_self]
    have h0 := cotangentLinearEquiv_dualMap_bigCellAlgHom l hle (y₁ - y₂)
    rw [hdiff, map_zero] at h0
    let p := derivationTensorEquiv
      (Derivation.cotangentLinearEquiv (R := k) (A := bigCellSource l) (B := k) (y₁ - y₂))
    have hneg :
        HopfIdeal.quotientLieHom l.oppositeCocharacter.unipotentDefiningHopfIdeal p.1 =
          -(HopfIdeal.quotientLieHom (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l) p.2) :=
      eq_neg_of_add_eq_zero_left h0.symm
    have hmemU :
        HopfIdeal.quotientLieHom l.oppositeCocharacter.unipotentDefiningHopfIdeal p.1 ∈
          (l.oppositeCocharacter.unipotentDefiningHopfIdeal.lieSubalgebra
            (B := k)).toSubmodule := by
      rw [← HopfIdeal.quotientLieEquiv_apply_coe]
      exact (HopfIdeal.quotientLieEquiv (B := k) _ p.1).2
    have hmemP :
        HopfIdeal.quotientLieHom l.oppositeCocharacter.unipotentDefiningHopfIdeal p.1 ∈
          ((TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).lieSubalgebra
            (B := k)).toSubmodule := by
      rw [hneg, ← HopfIdeal.quotientLieEquiv_apply_coe]
      exact Submodule.neg_mem _ (HopfIdeal.quotientLieEquiv (B := k) _ p.2).2
    have hd1_zero :
        HopfIdeal.quotientLieHom l.oppositeCocharacter.unipotentDefiningHopfIdeal p.1 = 0 :=
      Submodule.disjoint_def.mp (disjoint_lieSubalgebra_unipotentOpp_parabolic l) _ hmemU hmemP
    have hd2_zero :
        HopfIdeal.quotientLieHom (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l) p.2 = 0 := by
      rw [hd1_zero, zero_add] at h0
      exact h0.symm
    have h1 : p.1 = 0 :=
      HopfIdeal.quotientLieHom_injective _ (hd1_zero.trans (map_zero _).symm)
    have h2 : p.2 = 0 :=
      HopfIdeal.quotientLieHom_injective _ (hd2_zero.trans (map_zero _).symm)
    have hzero :
        derivationTensorEquiv
          (0 : Derivation k (bigCellSource l) (Bialgebra.CounitAlgebra k (bigCellSource l) k)) =
          0 := by
      refine Prod.ext ?_ ?_
      · ext u
        change derivationTensorFst (0 : Derivation k (bigCellSource l) _) u = 0
        apply (Bialgebra.CounitAlgebra.algEquivSelf k (bigCellU l) k).injective
        rw [algEquivSelf_derivationTensorFst]
        simp only [zero_apply, map_zero]
      · ext q
        change derivationTensorSnd (0 : Derivation k (bigCellSource l) _) q = 0
        apply (Bialgebra.CounitAlgebra.algEquivSelf k (bigCellP l) k).injective
        rw [algEquivSelf_derivationTensorSnd]
        simp only [zero_apply, map_zero]
    have hd0 : Derivation.cotangentLinearEquiv (R := k) (A := bigCellSource l) (B := k)
        (y₁ - y₂) = 0 :=
      derivationTensorEquiv.injective ((Prod.ext h1 h2).trans hzero.symm)
    have hsub : y₁ - y₂ = 0 :=
      (Derivation.cotangentLinearEquiv (R := k) (A := bigCellSource l) (B := k)).injective
        (hd0.trans (map_zero _).symm)
    exact sub_eq_zero.mp hsub
  · intro z
    let d := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) z
    obtain ⟨du, hdu, dp, hdp, hsum⟩ :=
      exists_add_lieSubalgebra_unipotentOpp_parabolic H l d
    let d₁ := (HopfIdeal.quotientLieEquiv (B := k)
      l.oppositeCocharacter.unipotentDefiningHopfIdeal).symm ⟨du, hdu⟩
    let d₂ := (HopfIdeal.quotientLieEquiv (B := k)
      (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l)).symm ⟨dp, hdp⟩
    have hd₁ :
        HopfIdeal.quotientLieHom l.oppositeCocharacter.unipotentDefiningHopfIdeal d₁ = du := by
      rw [← HopfIdeal.quotientLieEquiv_apply_coe, LieEquiv.apply_symm_apply]
    have hd₂ :
        HopfIdeal.quotientLieHom (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l) d₂ = dp := by
      rw [← HopfIdeal.quotientLieEquiv_apply_coe, LieEquiv.apply_symm_apply]
    let y : Module.Dual k (Bialgebra.CotangentSpace k (bigCellSource l)) :=
      (Derivation.cotangentLinearEquiv (R := k) (A := bigCellSource l) (B := k)).symm
        (derivationTensorEquiv.symm (d₁, d₂))
    refine ⟨y, ?_⟩
    apply (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective
    rw [cotangentLinearEquiv_dualMap_bigCellAlgHom]
    simp only [y, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hd₁, hd₂, ← hsum]

/-! ### Part 3: Miracle Flatness at the Identity `(1, 1)` -/

/-- The `A ⧸ ker ε`-finrank of the augmentation cotangent space equals its `k`-finrank. -/
private theorem finrank_quotient_augmentation_cotangent {k A : Type*} [Field k] [CommRing A]
    [Bialgebra k A] :
    Module.finrank (A ⧸ Bialgebra.AugmentationIdeal k A) (Bialgebra.CotangentSpace k A) =
      Module.finrank k (Bialgebra.CotangentSpace k A) := by
  let ε : A →+* k := (Bialgebra.counitAlgHom k A).toRingHom
  have hε : Function.Surjective ε :=
    fun r ↦ ⟨algebraMap k A r, (Bialgebra.counitAlgHom k A).commutes r⟩
  let e : (A ⧸ Bialgebra.AugmentationIdeal k A) ≃+* k :=
    RingHom.quotientKerEquivOfSurjective hε
  have hsmul : ∀ (r : A ⧸ Bialgebra.AugmentationIdeal k A) (x : Bialgebra.CotangentSpace k A),
      r • x = e r • x := by
    intro r x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    have ha : e (Ideal.Quotient.mk (Bialgebra.AugmentationIdeal k A) a) = ε a :=
      RingHom.quotientKerEquivOfSurjective_apply_mk hε a
    rw [ha]
    have hdiff : a - algebraMap k A (ε a) ∈ Bialgebra.AugmentationIdeal k A := by
      simp [Bialgebra.AugmentationIdeal, ε]
    have hmk : Ideal.Quotient.mk (Bialgebra.AugmentationIdeal k A) a =
        Ideal.Quotient.mk (Bialgebra.AugmentationIdeal k A) (algebraMap k A (ε a)) :=
      Ideal.Quotient.eq.mpr hdiff
    rw [hmk]
    change (algebraMap A (A ⧸ Bialgebra.AugmentationIdeal k A) (algebraMap k A (ε a))) • x =
      ε a • x
    rw [algebraMap_smul, algebraMap_smul]
  have h := lift_rank_eq_of_equiv_equiv (R' := k) (M' := Bialgebra.CotangentSpace k A)
    e (AddEquiv.refl _) e.bijective hsmul
  rw [Module.finrank, Module.finrank, ← Cardinal.toNat_lift, h, Cardinal.toNat_lift]

/-- Miracle flatness at `(1, 1)`: the localization of `bigCellAlgHom l` at the augmentation ideals
is flat. -/
private theorem bigCellAlgHom_flat_at_one {k : Type u} [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k)
    [hmH : (Bialgebra.AugmentationIdeal k H).IsPrime]
    [hmB : (Bialgebra.AugmentationIdeal k (bigCellSource l)).IsPrime]
    (hcomap : Bialgebra.AugmentationIdeal k H =
      (Bialgebra.AugmentationIdeal k (bigCellSource l)).comap (bigCellAlgHom l).toRingHom) :
    (Localization.localRingHom (Bialgebra.AugmentationIdeal k H)
      (Bialgebra.AugmentationIdeal k (bigCellSource l))
      (bigCellAlgHom l).toRingHom hcomap).Flat := by
  let mH := Bialgebra.AugmentationIdeal k H
  let mB := Bialgebra.AugmentationIdeal k (bigCellSource l)
  have hsmU : smoothCommHopfAlgProperty k
      (CommHopfAlgCat.quotient H.obj l.oppositeCocharacter.unipotentDefiningHopfIdeal) :=
    BialgHom.smoothCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l.oppositeCocharacter
  have hsmP : smoothCommHopfAlgProperty k
      (CommHopfAlgCat.quotient H.obj (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l)) :=
    BialgHom.smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal l
  have hsmB : Algebra.Smooth k (bigCellSource l) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty.tensorProduct _ _ hsmU hsmP)
  have hregH : IsRegularRing H := TauCeti.IsRegularRing.of_smooth (R := k)
  have hregB : IsRegularRing (bigCellSource l) := TauCeti.IsRegularRing.of_smooth (R := k)
  have hmH_max : mH.IsMaximal := isMaximal_augmentationIdeal
  have hmB_max : mB.IsMaximal := isMaximal_augmentationIdeal
  let R := Localization.AtPrime mH
  let S := Localization.AtPrime mB
  have : IsRegularLocalRing R := hregH.isRegularLocalRing_localization mH
  have : IsRegularLocalRing S := hregB.isRegularLocalRing_localization mB
  have hCM : Module.IsCohenMacaulay S S := TauCeti.IsRegularLocalRing.isCohenMacaulay
  let φ : R →+* S := Localization.localRingHom mH mB (bigCellAlgHom l).toRingHom hcomap
  let : Algebra R S := φ.toAlgebra
  have : IsLocalHom (algebraMap R S) :=
    Localization.isLocalHom_localRingHom mH mB (bigCellAlgHom l).toRingHom hcomap
  have hle : mH ≤ mB.comap (bigCellAlgHom l) := hcomap.le
  have hTbij : Function.Bijective (mH.mapCotangent mB (bigCellAlgHom l) hle) :=
    mapCotangent_bigCellAlgHom_bijective H l hle
  have hfin_eq : Module.finrank k (Bialgebra.CotangentSpace k H) =
      Module.finrank k (Bialgebra.CotangentSpace k (bigCellSource l)) :=
    (LinearEquiv.ofBijective _ hTbij).finrank_eq
  have hdimR : (Module.finrank (H ⧸ mH) mH.Cotangent : WithBot ℕ∞) = ringKrullDim R :=
    (Ideal.isRegularLocalRing_iff_finrank_cotangent mH R).mp inferInstance
  have hdimS :
      (Module.finrank (bigCellSource l ⧸ mB) mB.Cotangent : WithBot ℕ∞) = ringKrullDim S :=
    (Ideal.isRegularLocalRing_iff_finrank_cotangent mB S).mp inferInstance
  have hdim_eq : ringKrullDim S = ringKrullDim R := by
    rw [← hdimS, ← hdimR, finrank_quotient_augmentation_cotangent,
      finrank_quotient_augmentation_cotangent, hfin_eq]
  have hmax_map : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      IsLocalRing.maximalIdeal S := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
        (IsLocalRing.mem_maximalIdeal _).mp hx (IsLocalHom.map_nonunit _ hu)
    · let M : Submodule S (IsLocalRing.maximalIdeal S) :=
        Submodule.comap (IsLocalRing.maximalIdeal S).subtype
          ((IsLocalRing.maximalIdeal R).map (algebraMap R S))
      have hMtop : M = ⊤ := by
        rw [← IsLocalRing.CotangentSpace.map_eq_top_iff, eq_top_iff]
        intro y _
        obtain ⟨z, rfl⟩ := (Ideal.cotangentLocalizationEquiv mB S).surjective y
        obtain ⟨w, rfl⟩ := hTbij.surjective z
        obtain ⟨x, rfl⟩ := mH.toCotangent_surjective w
        rw [Ideal.mapCotangent_toCotangent, Ideal.cotangentLocalizationEquiv_toCotangent]
        have hxR : algebraMap H R x.1 ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff R mH x.1).mpr x.2
        have hmap_x :
            algebraMap (bigCellSource l) S (bigCellAlgHom l x.1) =
              algebraMap R S (algebraMap H R x.1) :=
          (Localization.localRingHom_to_map mH mB (bigCellAlgHom l).toRingHom hcomap x.1).symm
        have hmemM : (⟨algebraMap (bigCellSource l) S (bigCellAlgHom l x.1),
            (IsLocalization.AtPrime.to_map_mem_maximal_iff S mB (bigCellAlgHom l x.1)).mpr
              (hle x.2)⟩ : IsLocalRing.maximalIdeal S) ∈ M := by
          change algebraMap (bigCellSource l) S (bigCellAlgHom l x.1) ∈
            (IsLocalRing.maximalIdeal R).map (algebraMap R S)
          rw [hmap_x]
          exact Ideal.mem_map_of_mem _ hxR
        exact ⟨_, hmemM, rfl⟩
      intro s hs
      have hmem : (⟨s, hs⟩ : IsLocalRing.maximalIdeal S) ∈ M := hMtop ▸ trivial
      exact hmem
  have hfib_dim : ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) = 0 := by
    rw [hmax_map]
    let : Field (S ⧸ IsLocalRing.maximalIdeal S) :=
      Ideal.Quotient.field (IsLocalRing.maximalIdeal S)
    exact ringKrullDim_eq_zero_of_isField (Field.toIsField _)
  have hdim_formula : ringKrullDim S =
      ringKrullDim R + ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
    rw [hdim_eq, hfib_dim, add_zero]
  exact RingHom.flat_algebraMap_iff.mpr (TauCeti.Algebra.flat_of_isCohenMacaulay hCM hdim_formula)

/-! ### Part 4: Translation Reduction over an Algebraically Closed Field -/

/-- Evaluating the counit after left translation by a point recovers that point. -/
private theorem counitAlgHom_comp_leftTranslationAlgEquiv {k H : Type*} [CommRing k] [CommRing H]
    [HopfAlgebra k H] (g : WithConv (H →ₐ[k] k)) :
    (Bialgebra.counitAlgHom k H).comp (HopfAlgebra.leftTranslationAlgEquiv g).toAlgHom =
      g.ofConv := by
  apply toConv_injective
  have h := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv g
    (toConv (Bialgebra.counitAlgHom k H))
  rw [ofConv_toConv] at h
  have h1 : toConv (Bialgebra.counitAlgHom k H) = 1 := rfl
  rw [h1, mul_one] at h
  have h2 : AlgHom.mapValue (Algebra.ofId k k) g = g := by
    apply WithConv.ofConv_injective
    ext x
    simp
  rw [h, h2, toConv_ofConv]

/-- The local ring homomorphism induced by a ring equivalence is bijective. -/
private theorem localRingHom_bijective_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (h : p = q.comap e.toRingHom) :
    Function.Bijective (Localization.localRingHom p q e.toRingHom h) := by
  have hsymm : q = p.comap e.symm.toRingHom := by
    rw [h, Ideal.comap_comap,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id S from RingHom.ext e.apply_symm_apply,
      Ideal.comap_id]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨Localization.localRingHom q p e.symm.toRingHom hsymm, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext e.symm_apply_apply
    have hcomp :
        (Localization.localRingHom q p e.symm.toRingHom hsymm).comp
          (Localization.localRingHom p q e.toRingHom h) =
        RingHom.id (Localization.AtPrime p) := by
      rw [← Localization.localRingHom_comp]
      have hloc : Localization.localRingHom p p (e.symm.toRingHom.comp e.toRingHom)
          (by rw [hc, Ideal.comap_id]) = Localization.localRingHom p p (RingHom.id R) rfl := by
        congr 1
      rw [hloc, Localization.localRingHom_id]
    exact DFunLike.congr_fun hcomp x
  · have hc : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := RingHom.ext e.apply_symm_apply
    have hcomp :
        (Localization.localRingHom p q e.toRingHom h).comp
          (Localization.localRingHom q p e.symm.toRingHom hsymm) =
        RingHom.id (Localization.AtPrime q) := by
      rw [← Localization.localRingHom_comp]
      have hloc : Localization.localRingHom q q (e.toRingHom.comp e.symm.toRingHom)
          (by rw [hc, Ideal.comap_id]) = Localization.localRingHom q q (RingHom.id S) rfl := by
        congr 1
      rw [hloc, Localization.localRingHom_id]
    exact DFunLike.congr_fun hcomp y

/-- Over an algebraically closed field `k`, `bigCellAlgHom l` is flat at every maximal ideal, hence
flat everywhere. -/
private theorem bigCellAlgHom_flat_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) :
    (bigCellAlgHom l).toRingHom.Flat := by
  let ψ : H →ₐ[k] bigCellSource l := bigCellAlgHom l
  let mH := Bialgebra.AugmentationIdeal k H
  let mB := Bialgebra.AugmentationIdeal k (bigCellSource l)
  have hmH_max : mH.IsMaximal := isMaximal_augmentationIdeal
  have hmB_max : mB.IsMaximal := isMaximal_augmentationIdeal
  have : mH.IsPrime := hmH_max.isPrime
  have : mB.IsPrime := hmB_max.isPrime
  have hcomap0 : mH = mB.comap ψ.toRingHom := augmentationIdeal_eq_comap_bigCellAlgHom l
  have hflat0 : (Localization.localRingHom mH mB ψ.toRingHom hcomap0).Flat :=
    bigCellAlgHom_flat_at_one H l hcomap0
  have : Algebra.FiniteType k (bigCellSource l) := bigCellSource_finiteType l
  refine ringHom_flat_of_forall_maximal ψ.toRingHom fun m hm ↦ ?_
  have h1_not_rad : (1 : bigCellSource l) ∉ m.radical := by
    intro h1
    rw [Ideal.IsPrime.radical hm.isPrime] at h1
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  obtain ⟨φ, hm_le, _⟩ :=
    TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k) m h1_not_rad
  have hm_eq : m = RingHom.ker φ.toRingHom :=
    hm.eq_of_le (RingHom.ker_ne_top φ.toRingHom) hm_le
  let u : WithConv (bigCellU l →ₐ[k] k) := toConv (φ.comp Algebra.TensorProduct.includeLeft)
  let p : WithConv (bigCellP l →ₐ[k] k) :=
    toConv (φ.comp (Algebra.TensorProduct.includeRight (R := k)))
  let qU : H →ₐc[k] bigCellU l :=
    Bialgebra.Quotient.mkBialgHom l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal
  let qP : H →ₐc[k] bigCellP l :=
    Bialgebra.Quotient.mkBialgHom (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal
  let uH : WithConv (H →ₐ[k] k) := BialgHom.mapDomain qU u
  let pH : WithConv (H →ₐ[k] k) := BialgHom.mapDomain qP p
  let τB : bigCellSource l ≃ₐ[k] bigCellSource l :=
    Algebra.TensorProduct.congr
      (HopfAlgebra.leftTranslationAlgEquiv u) (HopfAlgebra.rightTranslationAlgEquiv p)
  let τH : H ≃ₐ[k] H :=
    (HopfAlgebra.leftTranslationAlgEquiv uH).trans (HopfAlgebra.rightTranslationAlgEquiv pH)
  have hcomm : τB.toAlgHom.comp ψ = ψ.comp τH.toAlgHom := by
    apply toConv_injective
    have hlhs : toConv (τB.toAlgHom.comp ψ) =
        AlgHom.mapValue (Algebra.ofId k (bigCellSource l)) uH * toConv ψ *
          AlgHom.mapValue (Algebra.ofId k (bigCellSource l)) pH := by
      have h1 := congrArg (AlgHom.mapValue τB.toAlgHom) (toConv_bigCellAlgHom l)
      rw [map_mul, AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
        ofConv_toConv, ofConv_toConv, ofConv_toConv] at h1
      have hL_eq : τB.toAlgHom.comp
          (Algebra.TensorProduct.includeLeft.comp
            (Ideal.Quotient.mkₐ k l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)) =
          (Algebra.TensorProduct.includeLeft.comp
            (HopfAlgebra.leftTranslationAlgEquiv u).toAlgHom).comp
              (Ideal.Quotient.mkₐ k
                l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal) := by
        ext x
        change τB (Ideal.Quotient.mk _ x ⊗ₜ[k] (1 : bigCellP l)) =
          HopfAlgebra.leftTranslationAlgEquiv u (Ideal.Quotient.mk _ x) ⊗ₜ[k] (1 : bigCellP l)
        simp [τB]
      have hR_eq : τB.toAlgHom.comp
          ((Algebra.TensorProduct.includeRight (R := k)).comp
            (Ideal.Quotient.mkₐ k (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) =
          ((Algebra.TensorProduct.includeRight (R := k)).comp
            (HopfAlgebra.rightTranslationAlgEquiv p).toAlgHom).comp
              (Ideal.Quotient.mkₐ k
                (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal) := by
        ext x
        change τB ((1 : bigCellU l) ⊗ₜ[k] Ideal.Quotient.mk _ x) =
          (1 : bigCellU l) ⊗ₜ[k] HopfAlgebra.rightTranslationAlgEquiv p (Ideal.Quotient.mk _ x)
        simp only [τB, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
          AlgEquiv.coe_toAlgHom, map_one]
      have hL : toConv (τB.toAlgHom.comp
          (Algebra.TensorProduct.includeLeft.comp
            (Ideal.Quotient.mkₐ k l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal))) =
          AlgHom.mapValue (Algebra.ofId k (bigCellSource l)) uH *
            toConv (Algebra.TensorProduct.includeLeft.comp
              (Ideal.Quotient.mkₐ k
                l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)) := by
        rw [hL_eq]
        have hu' := congrArg (fun f ↦ BialgHom.mapDomain qU
          (AlgHom.mapValue (Algebra.TensorProduct.includeLeft
            (R := k) (A := bigCellU l) (B := bigCellP l)) f))
          (HopfAlgebra.toConv_leftTranslationAlgEquiv u)
        rw [map_mul, map_mul] at hu'
        simp only [AlgHom.mapValue_apply, BialgHom.mapDomain_apply,
          AlgHom.comp_assoc, AlgHom.comp_id, uH] at hu' ⊢
        rw [← AlgHom.comp_assoc Algebra.TensorProduct.includeLeft (Algebra.ofId k (bigCellU l)),
          Algebra.comp_ofId] at hu'
        exact hu'
      have hR : toConv (τB.toAlgHom.comp
          ((Algebra.TensorProduct.includeRight (R := k)).comp
            (Ideal.Quotient.mkₐ k (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal))) =
          toConv ((Algebra.TensorProduct.includeRight (R := k)).comp
              (Ideal.Quotient.mkₐ k (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)) *
            AlgHom.mapValue (Algebra.ofId k (bigCellSource l)) pH := by
        rw [hR_eq]
        have hp' := congrArg (fun f ↦ BialgHom.mapDomain qP
          (AlgHom.mapValue (Algebra.TensorProduct.includeRight
            (R := k) (A := bigCellU l) (B := bigCellP l)) f))
          (HopfAlgebra.toConv_rightTranslationAlgEquiv p)
        rw [map_mul, map_mul] at hp'
        simp only [AlgHom.mapValue_apply, BialgHom.mapDomain_apply,
          AlgHom.comp_assoc, AlgHom.comp_id, pH] at hp' ⊢
        rw [← AlgHom.comp_assoc (Algebra.TensorProduct.includeRight (R := k))
          (Algebra.ofId k (bigCellP l)), Algebra.comp_ofId] at hp'
        exact hp'
      rw [h1, hL, hR, toConv_bigCellAlgHom l]
      simp only [mul_assoc]
    have hrhs : toConv (ψ.comp τH.toAlgHom) =
        AlgHom.mapValue (Algebra.ofId k (bigCellSource l)) uH * toConv ψ *
          AlgHom.mapValue (Algebra.ofId k (bigCellSource l)) pH := by
      have hτH : toConv τH.toAlgHom =
          AlgHom.mapValue (Algebra.ofId k H) uH *
            (toConv (AlgHom.id k H) * AlgHom.mapValue (Algebra.ofId k H) pH) := by
        change toConv ((HopfAlgebra.rightTranslationAlgEquiv pH).toAlgHom.comp
          (HopfAlgebra.leftTranslationAlgEquiv uH).toAlgHom) = _
        rw [← ofConv_toConv (HopfAlgebra.rightTranslationAlgEquiv pH).toAlgHom,
          HopfAlgebra.toConv_comp_leftTranslationAlgEquiv,
          HopfAlgebra.toConv_rightTranslationAlgEquiv]
      have h2 := congrArg (AlgHom.mapValue ψ) hτH
      rw [map_mul, map_mul] at h2
      simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, ← AlgHom.comp_assoc,
        Algebra.comp_ofId, mul_assoc] using h2
    rw [hlhs, hrhs]
  have hcounit_τB : (Bialgebra.counitAlgHom k (bigCellSource l)).comp τB.toAlgHom = φ := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change Coalgebra.counit (R := k)
      (HopfAlgebra.leftTranslationAlgEquiv u a ⊗ₜ[k]
        HopfAlgebra.rightTranslationAlgEquiv p b) = φ (a ⊗ₜ[k] b)
    rw [TensorProduct.counit_tmul]
    have ha : Coalgebra.counit (R := k) (HopfAlgebra.leftTranslationAlgEquiv u a) =
        φ (a ⊗ₜ[k] 1) := by
      simpa [u] using AlgHom.congr_fun (counitAlgHom_comp_leftTranslationAlgEquiv u) a
    have hb : Coalgebra.counit (R := k) (HopfAlgebra.rightTranslationAlgEquiv p b) =
        φ (1 ⊗ₜ[k] b) := by
      have h := AlgHom.congr_fun (HopfAlgebra.counitAlgHom_comp_rightTranslationAlgHom p) b
      rw [AlgHom.comp_apply, ← HopfAlgebra.rightTranslationAlgEquiv_toAlgHom] at h
      exact h
    rw [ha, hb, smul_eq_mul, ← map_mul]
    simp
  have hmB_comap : m = mB.comap τB.toRingEquiv.toRingHom := by
    rw [hm_eq, ← hcounit_τB]
    rfl
  have hmH_comap : m.comap ψ.toRingHom = mH.comap τH.toRingEquiv.toRingHom := by
    have hring_comm : τB.toRingEquiv.toRingHom.comp ψ.toRingHom =
        ψ.toRingHom.comp τH.toRingEquiv.toRingHom := by
      apply RingHom.ext
      intro x
      exact AlgHom.congr_fun hcomm x
    rw [hcomap0, Ideal.comap_comap, ← hring_comm, ← Ideal.comap_comap, ← hmB_comap]
  have hmB_symm : mB = m.comap τB.symm.toRingEquiv.toRingHom := by
    rw [hmB_comap, Ideal.comap_comap]
    have hc : τB.toRingEquiv.toRingHom.comp τB.symm.toRingEquiv.toRingHom =
        RingHom.id (bigCellSource l) := by
      apply RingHom.ext
      intro x
      exact τB.apply_symm_apply x
    rw [hc, Ideal.comap_id]
  let eH := Localization.localRingHom (m.comap ψ.toRingHom) mH τH.toRingEquiv.toRingHom hmH_comap
  let eB := Localization.localRingHom m mB τB.toRingEquiv.toRingHom hmB_comap
  let eBInv := Localization.localRingHom mB m τB.symm.toRingEquiv.toRingHom hmB_symm
  have heH_bij : Function.Bijective eH :=
    localRingHom_bijective_of_ringEquiv τH.toRingEquiv (m.comap ψ.toRingHom) mH hmH_comap
  have heBInv_bij : Function.Bijective eBInv :=
    localRingHom_bijective_of_ringEquiv τB.symm.toRingEquiv mB m hmB_symm
  have hloc_comm :
      Localization.localRingHom (m.comap ψ.toRingHom) m ψ.toRingHom rfl =
        eBInv.comp ((Localization.localRingHom mH mB ψ.toRingHom hcomap0).comp eH) := by
    have hsq : eB.comp (Localization.localRingHom (m.comap ψ.toRingHom) m ψ.toRingHom rfl) =
        (Localization.localRingHom mH mB ψ.toRingHom hcomap0).comp eH := by
      rw [← Localization.localRingHom_comp, ← Localization.localRingHom_comp]
      congr 1
      apply RingHom.ext
      intro x
      exact AlgHom.congr_fun hcomm x
    rw [← hsq, ← RingHom.comp_assoc]
    have hcomp : eBInv.comp eB = RingHom.id (Localization.AtPrime m) := by
      rw [← Localization.localRingHom_comp]
      have hc : τB.symm.toRingEquiv.toRingHom.comp τB.toRingEquiv.toRingHom =
          RingHom.id (bigCellSource l) := by
        apply RingHom.ext
        intro x
        exact τB.symm_apply_apply x
      have hloc :
          Localization.localRingHom m m
              (τB.symm.toRingEquiv.toRingHom.comp τB.toRingEquiv.toRingHom)
              (by rw [hc, Ideal.comap_id]) =
            Localization.localRingHom m m (RingHom.id (bigCellSource l)) rfl := by
        congr 1
      rw [hloc, Localization.localRingHom_id]
    rw [hcomp, RingHom.id_comp]
  rw [hloc_comm]
  exact RingHom.Flat.comp (RingHom.Flat.comp (RingHom.Flat.of_bijective heH_bij) hflat0)
    (RingHom.Flat.of_bijective heBInv_bij)

/-! ### Part 5: Faithfully Flat Descent from `AlgebraicClosure k` to `k` -/

/-- Base change of a cocharacter commutes with taking the opposite cocharacter. -/
private theorem oppositeCocharacter_baseChangeCocharacter {R S H : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.baseChangeCocharacter S).oppositeCocharacter =
      l.oppositeCocharacter.baseChangeCocharacter S := by
  apply BialgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add]
    exact congrArg₂ (· + ·) ha hb
  | tmul s h =>
    rw [BialgHom.oppositeCocharacter_apply, BialgHom.baseChangeCocharacter_tmul,
      BialgHom.baseChangeCocharacter_tmul, BialgHom.oppositeCocharacter_apply, map_smul]
    congr 1
    ext n
    simp [LaurentPolynomial.invert_apply, AddMonoidAlgebra.coeff_mapAlgHom]

/-- Distributivity equivalence
`(K ⊗[k] U) ⊗[K] (K ⊗[k] P) ≃ₐ[K] K ⊗[k] (U ⊗[k] P)`. -/
private noncomputable def tensorBaseChangeProdEquiv (k K U P : Type*) [CommRing k] [CommRing K]
    [Algebra k K] [CommRing U] [Algebra k U] [CommRing P] [Algebra k P] :
    ((K ⊗[k] U) ⊗[K] (K ⊗[k] P)) ≃ₐ[K] (K ⊗[k] (U ⊗[k] P)) :=
  let fwd : ((K ⊗[k] U) ⊗[K] (K ⊗[k] P)) →ₐ[K] (K ⊗[k] (U ⊗[k] P)) :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (AlgHom.id K K)
        (Algebra.TensorProduct.includeLeft (R := k) (A := U) (B := P)))
      (Algebra.TensorProduct.map (AlgHom.id K K)
        (Algebra.TensorProduct.includeRight (R := k) (A := U) (B := P)))
      fun _ _ ↦ Commute.all _ _
  let iL : U →ₐ[k] ((K ⊗[k] U) ⊗[K] (K ⊗[k] P)) :=
    (Algebra.TensorProduct.includeLeft
      (R := K) (S := K) (A := K ⊗[k] U) (B := K ⊗[k] P)).restrictScalars k
      |>.comp (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := U))
  let iR : P →ₐ[k] ((K ⊗[k] U) ⊗[K] (K ⊗[k] P)) :=
    (Algebra.TensorProduct.includeRight
      (R := K) (A := K ⊗[k] U) (B := K ⊗[k] P)).restrictScalars k
      |>.comp (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := P))
  let bwd : (K ⊗[k] (U ⊗[k] P)) →ₐ[K] ((K ⊗[k] U) ⊗[K] (K ⊗[k] P)) :=
    Algebra.TensorProduct.lift
      (Algebra.ofId K ((K ⊗[k] U) ⊗[K] (K ⊗[k] P)))
      (Algebra.TensorProduct.lift iL iR fun _ _ ↦ Commute.all _ _)
      fun _ _ ↦ Commute.all _ _
  AlgEquiv.ofAlgHom fwd bwd
    (by
      have hiL : ∀ u : U, iL u = ((1 : K) ⊗ₜ[k] u) ⊗ₜ[K] (1 : K ⊗[k] P) := fun _ ↦ rfl
      have hiR : ∀ p : P, iR p = (1 : K ⊗[k] U) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] p) := fun _ ↦ rfl
      apply Algebra.TensorProduct.ext'
      intro s x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
      | tmul u p =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, Algebra.TensorProduct.lift_tmul,
          hiL, hiR, Algebra.ofId_apply, fwd, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    (by
      have hiL : ∀ u : U, iL u = ((1 : K) ⊗ₜ[k] u) ⊗ₜ[K] (1 : K ⊗[k] P) := fun _ ↦ rfl
      have hiR : ∀ p : P, iR p = (1 : K ⊗[k] U) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] p) := fun _ ↦ rfl
      apply Algebra.TensorProduct.ext'
      intro x y
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
      | tmul s₁ u =>
        induction y using TensorProduct.inductionOn with
        | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
        | tmul s₂ p =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd,
            Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hiL, hiR, Algebra.ofId_apply]
          rw [← Algebra.smul_def, mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
            mul_one, mul_one])

/-- Evaluation of `tensorBaseChangeProdEquiv` on a pure tensor. -/
private theorem tensorBaseChangeProdEquiv_tmul (k K U P : Type*) [CommRing k] [CommRing K]
    [Algebra k K] [CommRing U] [Algebra k U] [CommRing P] [Algebra k P]
    (s₁ s₂ : K) (u : U) (p : P) :
    tensorBaseChangeProdEquiv k K U P ((s₁ ⊗ₜ[k] u) ⊗ₜ[K] (s₂ ⊗ₜ[k] p)) =
      (s₁ * s₂) ⊗ₜ[k] (u ⊗ₜ[k] p) := by
  simp [tensorBaseChangeProdEquiv, Algebra.TensorProduct.tmul_mul_tmul]

/-- Faithfully flat descent of flatness for a `k`-algebra map `ψ : H →ₐ[k] B` along a field
extension `k → K`: if `id_K ⊗ ψ : K ⊗[k] H → K ⊗[k] B` is flat, then `ψ` is flat. -/
private theorem flat_of_baseChange_flat {k K H B : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing H] [Algebra k H] [CommRing B] [Algebra k B] (ψ : H →ₐ[k] B)
    (hK : (Algebra.TensorProduct.map (AlgHom.id k K) ψ).toRingHom.Flat) :
    ψ.toRingHom.Flat := by
  let : Algebra H B := ψ.toRingHom.toAlgebra
  have : IsScalarTower k H B := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap k B r = ψ (algebraMap k H r)
    exact (ψ.commutes r).symm
  have : Module.FaithfullyFlat k K := inferInstance
  have : Module.FaithfullyFlat H (H ⊗[k] K) := inferInstance
  let ψK : (K ⊗[k] H) →ₐ[k] (K ⊗[k] B) := Algebra.TensorProduct.map (AlgHom.id k K) ψ
  let eDom : (H ⊗[k] K) ≃ₐ[k] (K ⊗[k] H) := Algebra.TensorProduct.comm k H K
  let : Algebra H (K ⊗[k] B) :=
    ((Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B)).comp ψ).toRingHom.toAlgebra
  let fHK : (H ⊗[k] K) →ₐ[H] (K ⊗[k] B) :=
    { (ψK.comp (Algebra.TensorProduct.comm k H K).toAlgHom).toRingHom with
      commutes' := fun h ↦ by
        change ψK (1 ⊗ₜ[k] h) = (1 : K) ⊗ₜ[k] ψ h
        simp [ψK] }
  let fB : B →ₐ[H] (K ⊗[k] B) :=
    { (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := B)).toRingHom with
      commutes' := fun _ ↦ rfl }
  let fCod : ((H ⊗[k] K) ⊗[H] B) →ₐ[H] (K ⊗[k] B) :=
    Algebra.TensorProduct.lift fHK fB fun _ _ ↦ Commute.all _ _
  let gCod : (K ⊗[k] B) →ₐ[k] ((H ⊗[k] K) ⊗[H] B) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft
          (R := H) (S := H) (A := H ⊗[k] K) (B := B)).restrictScalars k
        |>.comp (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := K)))
      ((Algebra.TensorProduct.includeRight (R := H) (A := H ⊗[k] K) (B := B)).restrictScalars k)
      fun _ _ ↦ Commute.all _ _
  let eCod : ((H ⊗[k] K) ⊗[H] B) ≃+* (K ⊗[k] B) :=
    RingEquiv.ofRingHom fCod.toRingHom gCod.toRingHom
      (by
        apply RingHom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | add a c ha hc =>
          simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at ha hc ⊢
          rw [ha, hc]
        | tmul s b =>
          simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
            fCod, gCod, fHK, fB, Algebra.TensorProduct.lift_tmul, AlgHom.coe_mk, RingHom.coe_coe,
            AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, map_one, AlgHom.restrictScalars_apply,
            Algebra.TensorProduct.includeLeft_apply, ψK])
      (by
        apply RingHom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | add a c ha hc =>
          simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at ha hc ⊢
          rw [ha, hc]
        | tmul x b =>
          induction x using TensorProduct.inductionOn with
          | add a c ha hc =>
            rw [TensorProduct.add_tmul]
            simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at ha hc ⊢
            rw [ha, hc]
          | tmul h s =>
            simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
              fCod, gCod, fHK, fB, Algebra.TensorProduct.lift_tmul, AlgHom.coe_mk, RingHom.coe_coe,
              AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul,
              Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
              Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul, AlgHom.restrictScalars_apply,
              Algebra.TensorProduct.includeLeft_apply, ψK]
            change ((1 : H) ⊗ₜ[k] s) ⊗ₜ[H] (h • b) = (h ⊗ₜ[k] s) ⊗ₜ[H] b
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
  have hbase_comm :
      algebraMap (H ⊗[k] K) ((H ⊗[k] K) ⊗[H] B) =
        eCod.symm.toRingHom.comp (ψK.toRingHom.comp eDom.toRingHom) := by
    apply RingHom.ext
    intro x
    apply eCod.injective
    change fCod ((algebraMap (H ⊗[k] K) ((H ⊗[k] K) ⊗[H] B)) x) =
      eCod (eCod.symm (ψK (eDom x)))
    rw [RingEquiv.apply_symm_apply]
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul h s =>
      change fCod ((h ⊗ₜ[k] s) ⊗ₜ[H] (1 : B)) = ψK (s ⊗ₜ[k] h)
      simp [fCod, fHK, fB, ψK]
  have hbase_flat : Module.Flat (H ⊗[k] K) ((H ⊗[k] K) ⊗[H] B) := by
    rw [← RingHom.flat_algebraMap_iff, hbase_comm]
    exact RingHom.Flat.comp (RingHom.Flat.comp (RingHom.Flat.of_bijective eDom.bijective) hK)
      (RingHom.Flat.of_bijective eCod.symm.bijective)
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_tensorProduct H B (H ⊗[k] K))

/-- Scalar extension descends flatness of `bigCellAlgHom l` from `AlgebraicClosure k` to `k`. -/
private theorem bigCellAlgHom_flat {k : Type u} [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) :
    (bigCellAlgHom l).toRingHom.Flat := by
  let K : Type u := AlgebraicClosure k
  have : Algebra.FiniteType K (K ⊗[k] H) := Algebra.FiniteType.baseChange K
  have : Algebra.Smooth K (K ⊗[k] H) := Algebra.Smooth.baseChange k H K
  let HK : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} K :=
    TauCeti.FiniteTypeCommHopfAlgCat.of K (K ⊗[k] H)
  let lK : HK →ₐc[K] LaurentPolynomial K := l.baseChangeCocharacter K
  have hflatK : (bigCellAlgHom lK).toRingHom.Flat :=
    bigCellAlgHom_flat_of_isAlgClosed HK lK
  have hIuK : lK.oppositeCocharacter.unipotentDefiningHopfIdeal =
      CommHopfAlgCat.baseChangeHopfIdeal (H := H.obj) (K := K)
        l.oppositeCocharacter.unipotentDefiningHopfIdeal := by
    rw [oppositeCocharacter_baseChangeCocharacter,
      ← TauCeti.Cocharacter.baseChangeHopfIdeal_unipotentDefiningHopfIdeal]
  have hIpK : TauCeti.Cocharacter.parabolicDefiningHopfIdeal lK =
      CommHopfAlgCat.baseChangeHopfIdeal (H := H.obj) (K := K)
        (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l) :=
    (TauCeti.Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal l).symm
  let eU_iso :=
    CommHopfAlgCat.quotientBaseChangeIso (H := H.obj) (K := K)
      l.oppositeCocharacter.unipotentDefiningHopfIdeal
  let eP_iso :=
    CommHopfAlgCat.quotientBaseChangeIso (H := H.obj) (K := K)
      (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l)
  let eU : bigCellU lK ≃ₐ[K] (K ⊗[k] bigCellU l) :=
    (Ideal.quotientEquivAlgOfEq K (congrArg HopfIdeal.toIdeal hIuK)).trans
      (AlgEquiv.ofAlgHom eU_iso.hom.hom.toAlgHom eU_iso.inv.hom.toAlgHom
        (AlgHom.ext fun x ↦
          DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom eU_iso.inv_hom_id) x)
        (AlgHom.ext fun x ↦
          DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom eU_iso.hom_inv_id) x))
  let eP : bigCellP lK ≃ₐ[K] (K ⊗[k] bigCellP l) :=
    (Ideal.quotientEquivAlgOfEq K (congrArg HopfIdeal.toIdeal hIpK)).trans
      (AlgEquiv.ofAlgHom eP_iso.hom.hom.toAlgHom eP_iso.inv.hom.toAlgHom
        (AlgHom.ext fun x ↦
          DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom eP_iso.inv_hom_id) x)
        (AlgHom.ext fun x ↦
          DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom eP_iso.hom_inv_id) x))
  let E : bigCellSource lK ≃ₐ[K] (K ⊗[k] bigCellSource l) :=
    (Algebra.TensorProduct.congr eU eP).trans
      (tensorBaseChangeProdEquiv k K (bigCellU l) (bigCellP l))
  let ψK : (K ⊗[k] H) →ₐ[k] (K ⊗[k] bigCellSource l) :=
    Algebra.TensorProduct.map (AlgHom.id k K) (bigCellAlgHom l)
  have hE_comm : E.toRingHom.comp (bigCellAlgHom lK).toRingHom = ψK.toRingHom := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
    | tmul s h =>
      have heU_mk : ∀ (t : K) (a : H),
          eU (Ideal.Quotient.mk _ (t ⊗ₜ[k] a)) =
            t ⊗ₜ[k] Ideal.Quotient.mk
              l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal a := by
        intro t a
        have hq := CommHopfAlgCat.quotientBaseChangeIso_hom_apply (H := H.obj) (K := K)
          l.oppositeCocharacter.unipotentDefiningHopfIdeal (t ⊗ₜ[k] a)
        simpa [eU, eU_iso, CommHopfAlgCat.baseChangeMap_apply_tmul] using hq
      have heP_mk : ∀ (t : K) (b : H),
          eP (Ideal.Quotient.mk _ (t ⊗ₜ[k] b)) =
            t ⊗ₜ[k] Ideal.Quotient.mk
              (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal b := by
        intro t b
        have hq := CommHopfAlgCat.quotientBaseChangeIso_hom_apply (H := H.obj) (K := K)
          (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l) (t ⊗ₜ[k] b)
        simpa [eP, eP_iso, CommHopfAlgCat.baseChangeMap_apply_tmul] using hq
      change E (Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ K _) (Ideal.Quotient.mkₐ K _)
        (Coalgebra.comul (R := K) (s ⊗ₜ[k] h))) =
        s ⊗ₜ[k] (Algebra.TensorProduct.map
          (Ideal.Quotient.mkₐ k l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
          (Ideal.Quotient.mkₐ k (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)
          (Coalgebra.comul (R := k) h))
      rw [TauCeti.Coalgebra.baseChange_comul_tmul]
      induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
      | add y z hy hz =>
        simp only [map_add, TensorProduct.tmul_add]
        exact congrArg₂ (· + ·) hy hz
      | tmul a b =>
        rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
        simp only [E, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk,
          heU_mk, heP_mk, tensorBaseChangeProdEquiv_tmul, mul_one]
  have hψK_flat : ψK.toRingHom.Flat := by
    rw [← hE_comm]
    exact RingHom.Flat.comp hflatK (RingHom.Flat.of_bijective E.bijective)
  exact flat_of_baseChange_flat (K := K) (bigCellAlgHom l) hψK_flat

end Helpers

public section

/-- **Dynamic big cell open immersion**: for a smooth finite-type commutative Hopf algebra `H`
over a field `k` and a cocharacter `l : H →ₐc[k] LaurentPolynomial k`, the multiplication map
`U(l⁻¹) × P(l) ⟶ G` is an open immersion of affine schemes. -/
theorem dynamicBigCellMorphism_isOpenImmersion_aux (k : Type u) [Field k]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k H]
    (l : H →ₐc[k] LaurentPolynomial k) :
    AlgebraicGeometry.IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.map
          (Ideal.Quotient.mkₐ k l.oppositeCocharacter.unipotentDefiningHopfIdeal.toIdeal)
          (Ideal.Quotient.mkₐ k
            (TauCeti.Cocharacter.parabolicDefiningHopfIdeal l).toIdeal)).comp
          (Bialgebra.comulAlgHom k H)).toRingHom)) := by
  have : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (bigCellAlgHom l).toRingHom)) :=
    AlgebraicGeometry.Flat.SpecMap_iff.mpr (bigCellAlgHom_flat H l)
  have : AlgebraicGeometry.LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (bigCellAlgHom l).toRingHom)) :=
    bigCellMorphism_locallyOfFinitePresentation H l
  have : Mono (Spec.map (CommRingCat.ofHom (bigCellAlgHom l).toRingHom)) :=
    bigCellMorphism_mono l
  exact AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono _

end

end AlgebraicGeometry.Parahoric
