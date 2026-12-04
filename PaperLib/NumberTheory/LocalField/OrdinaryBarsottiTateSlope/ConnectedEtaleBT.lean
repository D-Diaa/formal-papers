module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtale
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleSplit
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.EtaleQuotient
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Henselian
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Connected-Étale Short Exact Sequence for Barsotti-Tate Groups

This module proves exactness of the identity-component and étale-quotient functors on short exact
sequences of finite locally free commutative group schemes over Henselian local rings, constructs
the canonical connected-étale short exact sequence `0 → G^0 → G → G^{et} → 0` for any
Barsotti-Tate (`p`-divisible) group `G` over a Henselian local ring, and establishes its unique
canonical splitting `G^0 × G^{et} ≅ G` over any perfect field.

## Main definitions

- `PaperLib.BarsottiTate.connectedHeight`, `PaperLib.BarsottiTate.etaleHeight`: heights of the
  connected component and étale quotient of `G`.
- `PaperLib.BarsottiTate.connectedBT`, `PaperLib.BarsottiTate.etaleBT`,
  `PaperLib.BarsottiTate.connectedBTIncl`, `PaperLib.BarsottiTate.etaleBTProj`,
  `PaperLib.BarsottiTate.connectedBTMap`, `PaperLib.BarsottiTate.etaleBTMap`: the connected
  component and étale quotient Barsotti-Tate groups and their functorial morphisms.
- `PaperLib.BarsottiTate.etaleBTSection`, `PaperLib.BarsottiTate.connectedEtaleBTSplitIso`:
  canonical splitting section and product decomposition `G^0 × G^{et} ≅ G` over perfect fields.

## Main results

- `PaperLib.BarsottiTate.IsShortExact.connectedComponent`,
  `PaperLib.BarsottiTate.IsShortExact.etaleQuotient`: exactness of the identity-component and
  étale-quotient functors on short exact sequences over Henselian local rings.
- `PaperLib.BarsottiTate.BarsottiTateGroup.isConnected_iff_level_one`: connectedness criterion at
  level `1`.
- `PaperLib.BarsottiTate.connectedHeight_add_etaleHeight`: height additivity `h^0 + h^{et} = h`.
- `PaperLib.BarsottiTate.connectedEtaleBT_isShortExact`,
  `PaperLib.BarsottiTate.etaleBTSection_unique`: exactness of `0 → G^0 → G → G^{et} → 0` and
  uniqueness of the perfect-field splitting section.

## References

- J. Tate (1967), *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, Ch. I-II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.GrpObj

universe u

public section

namespace PaperLib.BarsottiTate

section ExactnessAndConnectedEtaleBT

private lemma flat_of_surjective_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (q : A →+* B) (φ : B →+* C) (hq : Function.Surjective q) (hfl : (φ.comp q).Flat) :
    φ.Flat := by
  let : Algebra A B := q.toAlgebra
  let : Algebra B C := φ.toAlgebra
  let : Algebra A C := (φ.comp q).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat A C := hfl
  change Module.Flat B C; rw [Module.Flat.iff_lTensor_injective]; intro I _
  have hI_inj : Function.Injective (LinearMap.lTensor C ((I.restrictScalars A).subtype)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  let toA : ∀ (M : Type u) [AddCommGroup M] [Module B M],
      let _ : Module A M := Module.compHom M q; (C ⊗[B] M) →ₗ[A] (C ⊗[A] M) := fun M _ _ ↦ by
    let : Module A M := Module.compHom M q
    refine (TensorProduct.lift
      { toFun := fun c ↦
          { toFun := fun m ↦ c ⊗ₜ[A] m
            map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
            map_smul' := fun b m ↦ by
              obtain ⟨a, rfl⟩ := hq b
              change c ⊗ₜ[A] (a • m) = φ (q a) • (c ⊗ₜ[A] m)
              rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']; rfl }
        map_add' := fun _ _ ↦ by ext m; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun b c ↦ by
          ext m; obtain ⟨a, rfl⟩ := hq b
          change (φ (q a) * c) ⊗ₜ[A] m = φ (q a) • (c ⊗ₜ[A] m)
          rw [TensorProduct.smul_tmul']; rfl }).restrictScalars A
  let : Module A I := Module.compHom I q
  have htoA_inj : Function.Injective (toA I) := by
    let fromA : (C ⊗[A] I) →ₗ[A] (C ⊗[B] I) := TensorProduct.lift
      { toFun := fun c ↦
          { toFun := fun m ↦ c ⊗ₜ[B] m
            map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
            map_smul' := fun a m ↦ by
              change c ⊗ₜ[B] (q a • m) = (φ (q a) * c) ⊗ₜ[B] m
              rw [← TensorProduct.smul_tmul]; rfl }
        map_add' := fun _ _ ↦ by ext m; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun a c ↦ by ext m; exact TensorProduct.smul_tmul' _ _ _ }
    exact Function.LeftInverse.injective (g := fromA) fun t ↦
      TensorProduct.inductionOn t (fun _ _ ↦ rfl) (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
  intro x y hxy; apply htoA_inj; apply hI_inj
  let fI : (C ⊗[A] I) →ₗ[A] (C ⊗[A] B) := LinearMap.lTensor C (I.restrictScalars A).subtype
  have hcomm : ∀ t : C ⊗[B] I,
      fI (toA I t) = toA B (LinearMap.lTensor C I.subtype t) := fun t ↦
    TensorProduct.inductionOn t (fun _ _ ↦ rfl)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
  exact (hcomm x).trans ((congrArg (toA B) hxy).trans (hcomm y).symm)

private lemma ker_coordHopfMap_connectedIncl {R : Type u} [CommRing R] [HenselianLocalRing R]
    (H : FiniteGroupScheme R) :
    RingHom.ker (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap (connectedIncl H))).toAlgHom.toRingHom = identityComponentIdeal H := by
  let A := coordinateHopfAlgebra R H
  let B := coordinateHopfAlgebra R (connectedComponent H)
  let ψ := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (connectedIncl H))
  have hsurj : Function.Surjective ψ :=
    (isClosedImmersion_iff_surjective_coordHopfMap _).mp (isClosedImmersion_connectedIncl H)
  have hlocB := henselianLocalRing_coordinateHopfAlgebra_connectedComponent H
  have hle : identityComponentIdeal H ≤ RingHom.ker ψ.toAlgHom.toRingHom := by
    rw [identityComponentIdeal_eq_span, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      map_sub, map_one, sub_eq_zero]
    have hidem := (isIdempotentElem_identityIdempotent H).map ψ.toAlgHom.toRingHom
    have hmul : ψ.toAlgHom.toRingHom (identityIdempotent H) *
        (1 - ψ.toAlgHom.toRingHom (identityIdempotent H)) = 0 := by
      rw [mul_sub, mul_one, hidem.eq, sub_self]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one
        (a := ψ.toAlgHom.toRingHom (identityIdempotent H))
        (b := 1 - ψ.toAlgHom.toRingHom (identityIdempotent H)) (by ring) with hu | hu
    · exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)
    · exfalso
      have h0 : ψ (identityIdempotent H) = 0 := hu.mul_left_eq_zero.mp hmul
      have hε : Coalgebra.counit (R := R) (ψ (identityIdempotent H)) = 1 :=
        (LinearMap.congr_fun (CoalgHom.counit_comp ψ.toCoalgHom) _).trans
          (counit_identityIdempotent H)
      rw [h0, map_zero] at hε; exact zero_ne_one hε
  let Q0 := A ⧸ identityComponentIdeal H
  let qψ : Q0 →ₐ[R] B := Ideal.Quotient.liftₐ (identityComponentIdeal H) ψ.toAlgHom hle
  have hqψ_surj : Function.Surjective qψ := fun b ↦ by
    obtain ⟨a, rfl⟩ := hsurj b; exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  let eB : B ≃ₗ[R] Q0 :=
    ((LinearEquiv.ofBijective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (connectedComponentHopfIso H).hom).toLinearMap
      (ConcreteCategory.bijective_of_isIso (connectedComponentHopfIso H).hom)).trans
      (LinearEquiv.ofBijective (eqToIso (connectedHopfAlg_obj_eq H)).hom.hom.toLinearMap
        (ConcreteCategory.bijective_of_isIso (eqToIso (connectedHopfAlg_obj_eq H)).hom))).trans
      (Ideal.quotientEquivAlgOfEq R (identityComponentHopfIdeal_toIdeal H)).toLinearEquiv
  have : Module.Finite R Q0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ R (identityComponentIdeal H)).toLinearMap Ideal.Quotient.mk_surjective
  have hinj := OrzechProperty.injective_of_surjective_endomorphism
    (eB.toLinearMap.comp qψ.toLinearMap) (eB.surjective.comp hqψ_surj)
  refine le_antisymm (fun a ha ↦ ?_) hle
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hinj (congrArg eB (by
    rw [show qψ.toLinearMap (Ideal.Quotient.mk _ a) = ψ a from rfl, map_zero]; exact ha))

private lemma flat_connectedIncl {R : Type u} [CommRing R] [HenselianLocalRing R]
    (H : FiniteGroupScheme R) :
    Flat ((forgetToGrp R).map (connectedIncl H)).hom.hom.left := by
  rw [flat_iff_flat_coordHopfMap]
  let A := coordinateHopfAlgebra R H
  let B := coordinateHopfAlgebra R (connectedComponent H)
  let ψ := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (connectedIncl H))
  have hsurj : Function.Surjective ψ :=
    (isClosedImmersion_iff_surjective_coordHopfMap _).mp (isClosedImmersion_connectedIncl H)
  have hker := ker_coordHopfMap_connectedIncl H
  let : Algebra A B := ψ.toAlgHom.toRingHom.toAlgebra
  let e0 := identityIdempotent H
  let eQ : (A ⧸ identityComponentIdeal H) ≃ₐ[R] B :=
    (Ideal.quotientEquivAlgOfEq R hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := ψ.toAlgHom) hsurj)
  have heQ_mk : ∀ x : A, eQ (Ideal.Quotient.mk (identityComponentIdeal H) x) = ψ x := fun _ ↦ rfl
  let mulE0 : (A ⧸ identityComponentIdeal H) →ₗ[A] A :=
    Submodule.liftQ (identityComponentIdeal H) (LinearMap.mulLeft A e0)
      fun a ha ↦ LinearMap.mem_ker.mpr ((mem_identityComponentIdeal_iff H a).mp ha)
  let secMap : B →ₗ[A] A :=
    { toFun := fun b ↦ mulE0 (eQ.symm b)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a b ↦ by
        obtain ⟨x, rfl⟩ := hsurj b
        have hx : eQ.symm (ψ x) = Ideal.Quotient.mk _ x := eQ.injective (by simp [heQ_mk])
        have hax : eQ.symm (ψ a * ψ x) = Ideal.Quotient.mk _ (a * x) :=
          eQ.injective (by simp [heQ_mk, map_mul])
        change mulE0 (eQ.symm (ψ a * ψ x)) = a * mulE0 (eQ.symm (ψ x))
        rw [hax, hx]; change e0 * (a * x) = a * (e0 * x); ring }
  let ρ : A →ₗ[A] B := Algebra.linearMap A B
  have hret : ρ.comp secMap = LinearMap.id := by
    ext b; obtain ⟨x, rfl⟩ := hsurj b
    have hx : eQ.symm (ψ x) = Ideal.Quotient.mk _ x := eQ.injective (by simp [heQ_mk])
    change ψ (mulE0 (eQ.symm (ψ x))) = ψ x; rw [hx]
    change ψ (e0 * x) = ψ x
    rw [← sub_eq_zero, ← map_sub]
    have hmem : e0 * x - x ∈ RingHom.ker ψ.toAlgHom.toRingHom := by
      rw [hker, identityComponentIdeal_eq_span, show e0 * x - x = -(1 - e0) * x by ring]
      exact Ideal.mul_mem_right x _ (Submodule.neg_mem _ (Ideal.subset_span rfl))
    exact hmem
  exact Module.Flat.of_retract secMap ρ hret

private lemma map_identityIdempotent_of_closedImmersion {R : Type u} [CommRing R]
    [HenselianLocalRing R] {K G : FiniteGroupScheme R} (i : K ⟶ G)
    (hcl : IsClosedImmersion ((forgetToGrp R).map i).hom.hom.left) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i) (identityIdempotent G) =
      identityIdempotent K := by
  let φ := (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i)).toAlgHom
  have hsurj : Function.Surjective φ := (isClosedImmersion_iff_surjective_coordHopfMap i).mp hcl
  have hle1 : (identityComponentIdeal G).map φ.toRingHom ≤ identityComponentIdeal K := by
    rw [identityComponentIdeal_eq_span G, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
      map_sub, map_one, map_sub, map_one, sub_eq_zero]
    have hloc := henselianLocalRing_quotient_identityComponentIdeal K
    let b := Ideal.Quotient.mk (identityComponentIdeal K) (φ (identityIdempotent G))
    have hb : IsIdempotentElem b := ((isIdempotentElem_identityIdempotent G).map φ.toRingHom).map _
    change 1 = b
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := b) (b := 1 - b) (by ring) with hu | hu
    · exact (sub_eq_zero.mp
        (hu.mul_right_eq_zero.mp (by rw [mul_sub, mul_one, hb.eq, sub_self]))).symm
    · exfalso
      have hb0 : b = 0 := hu.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, hb.eq, sub_self])
      let εK : (coordinateHopfAlgebra R K ⧸ identityComponentIdeal K) →ₐ[R] R :=
        Ideal.Quotient.liftₐ _ (Bialgebra.counitAlgHom R _) fun x hx ↦ by
          rw [← identityComponentHopfIdeal_toIdeal K] at hx
          exact RingHom.mem_ker.mpr ((identityComponentHopfIdeal K).counit_eq_zero hx)
      have hε : εK b = 1 :=
        (LinearMap.congr_fun (CoalgHom.counit_comp
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i)).toCoalgHom)
          (identityIdempotent G)).trans (counit_identityIdempotent G)
      rw [hb0, map_zero] at hε; exact zero_ne_one hε
  let J : Ideal (coordinateHopfAlgebra R K) := Ideal.span {1 - φ (identityIdempotent G)}
  have hlocG := henselianLocalRing_quotient_identityComponentIdeal G
  have hsurjQ : Function.Surjective (Ideal.Quotient.lift (identityComponentIdeal G)
      ((Ideal.Quotient.mk J).comp φ.toRingHom) fun a ha ↦ by
        rw [identityComponentIdeal_eq_span G, Ideal.mem_span_singleton'] at ha
        obtain ⟨y, rfl⟩ := ha
        rw [RingHom.comp_apply, map_mul, map_sub, map_one]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr
          (Ideal.mul_mem_left J _ (Ideal.subset_span rfl))) := by
    intro z; obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, rfl⟩ := hsurj k; exact ⟨Ideal.Quotient.mk _ g, rfl⟩
  have hεJ : ∀ x ∈ J, Coalgebra.counit (R := R) x = 0 := fun x hx ↦ by
    rw [Ideal.mem_span_singleton'] at hx; obtain ⟨y, rfl⟩ := hx
    have hc : Coalgebra.counit (R := R) (φ (identityIdempotent G)) = 1 :=
      (LinearMap.congr_fun (CoalgHom.counit_comp
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i)).toCoalgHom)
        (identityIdempotent G)).trans (counit_identityIdempotent G)
    change Bialgebra.counitAlgHom R _ (y * (1 - φ (identityIdempotent G))) = 0
    rw [map_mul, map_sub, map_one]; change _ * (1 - Coalgebra.counit (R := R) _) = 0; rw [hc]; ring
  let εJ : (coordinateHopfAlgebra R K ⧸ J) →ₐ[R] R :=
    Ideal.Quotient.liftₐ J (Bialgebra.counitAlgHom R _) fun x hx ↦ RingHom.mem_ker.mpr (hεJ x hx)
  have : Nontrivial (coordinateHopfAlgebra R K ⧸ J) := εJ.toRingHom.domain_nontrivial
  have : IsLocalRing (coordinateHopfAlgebra R K ⧸ J) := IsLocalRing.of_surjective' _ hsurjQ
  have hle2 : identityComponentIdeal K ≤ J := by
    rw [identityComponentIdeal_eq_span K, Ideal.span_singleton_le_iff_mem,
      ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    let c := Ideal.Quotient.mk J (identityIdempotent K)
    have hc : IsIdempotentElem c := (isIdempotentElem_identityIdempotent K).map _
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := c) (b := 1 - c) (by ring) with hu | hu
    · exact (sub_eq_zero.mp
        (hu.mul_right_eq_zero.mp (by rw [mul_sub, mul_one, hc.eq, sub_self]))).symm
    · exfalso
      have hc0 : c = 0 := hu.mul_left_eq_zero.mp (by rw [mul_sub, mul_one, hc.eq, sub_self])
      have h1 : εJ c = 1 := counit_identityIdempotent K
      rw [hc0, map_zero] at h1; exact zero_ne_one h1
  have hmul1 : identityIdempotent K * (1 - φ (identityIdempotent G)) = 0 := by
    have h1m : φ.toRingHom (1 - identityIdempotent G) = 1 - φ (identityIdempotent G) := by simp
    rw [← h1m]
    exact (mem_identityComponentIdeal_iff K _).mp (hle1 (Ideal.mem_map_of_mem φ.toRingHom
      (by rw [identityComponentIdeal_eq_span G]; exact Ideal.subset_span rfl)))
  have hmem2 : 1 - identityIdempotent K ∈ J :=
    hle2 (by rw [identityComponentIdeal_eq_span K]; exact Ideal.subset_span rfl)
  rw [Ideal.mem_span_singleton'] at hmem2; obtain ⟨y, hy⟩ := hmem2
  have hφidem : φ (identityIdempotent G) * φ (identityIdempotent G) = φ (identityIdempotent G) :=
    ((isIdempotentElem_identityIdempotent G).map φ.toRingHom).eq
  have hmul2 : φ (identityIdempotent G) * (1 - identityIdempotent K) = 0 := by
    rw [← hy, mul_left_comm, mul_sub, mul_one, hφidem, sub_self, mul_zero]
  have h1 : identityIdempotent K = identityIdempotent K * φ (identityIdempotent G) := by
    rw [mul_sub, mul_one] at hmul1; exact (sub_eq_zero.mp hmul1)
  have h2 : φ (identityIdempotent G) = φ (identityIdempotent G) * identityIdempotent K := by
    rw [mul_sub, mul_one] at hmul2; exact (sub_eq_zero.mp hmul2)
  calc φ (identityIdempotent G) = φ (identityIdempotent G) * identityIdempotent K := h2
    _ = identityIdempotent K * φ (identityIdempotent G) := mul_comm _ _
    _ = identityIdempotent K := h1.symm

private lemma factors_connectedIncl_of_comp_closedImmersion {R : Type u} [CommRing R]
    [HenselianLocalRing R] {W K G : FiniteGroupScheme R} {i : K ⟶ G}
    (hcl : IsClosedImmersion ((forgetToGrp R).map i).hom.hom.left)
    (v : W ⟶ K) (hv : v ≫ i ≫ etaleProj G = zeroHom W (etaleQuotient G)) :
    v ≫ etaleProj K = zeroHom W (etaleQuotient K) := by
  obtain ⟨u, hu, _⟩ := (connectedEtale_isShortExact G).isKernel (v ≫ i) (by rwa [Category.assoc])
  have hker_v : identityComponentIdeal K ≤ RingHom.ker
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap v)).toAlgHom.toRingHom := by
    rw [identityComponentIdeal_eq_span K, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      ← map_identityIdempotent_of_closedImmersion i hcl]
    have h1 := congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m
      (1 - identityIdempotent G)) (by rw [← coordHopfMap_comp, ← hu, coordHopfMap_comp] :
        coordHopfMap i ≫ coordHopfMap v = coordHopfMap (connectedIncl G) ≫ coordHopfMap u)
    have h0 : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (connectedIncl G))
        (1 - identityIdempotent G) = 0 := by
      change (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap (connectedIncl G))).toAlgHom.toRingHom (1 - identityIdempotent G) = 0
      rw [← RingHom.mem_ker, ker_coordHopfMap_connectedIncl G, identityComponentIdeal_eq_span G]
      exact Ideal.subset_span rfl
    simp only [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
      BialgHom.comp_apply] at h1
    rw [h0, map_zero, map_sub, map_one] at h1
    simpa [map_sub, map_one] using h1
  have hsurjK : Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap (connectedIncl K))).toAlgHom :=
    (isClosedImmersion_iff_surjective_coordHopfMap _).mp (isClosedImmersion_connectedIncl K)
  let φK := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap (connectedIncl K))
  let φv := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap v)
  let eQ := Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom) hsurjK
  have hker_le : RingHom.ker φK.toAlgHom.toRingHom ≤ RingHom.ker φv.toAlgHom.toRingHom := by
    rw [ker_coordHopfMap_connectedIncl K]; exact hker_v
  let ψalg := (Ideal.Quotient.liftₐ _ φv.toAlgHom fun a ha ↦ hker_le ha).comp eQ.symm.toAlgHom
  have hψK : ∀ a, ψalg (φK a) = φv a := fun a ↦ by
    have h1 : eQ.symm (φK a) = Ideal.Quotient.mk _ a := eQ.injective (by simp [eQ])
    change (Ideal.Quotient.liftₐ _ φv.toAlgHom fun a ha ↦ hker_le ha) (eQ.symm (φK a)) = φv a
    rw [h1]; rfl
  let w : W ⟶ connectedComponent K := ofCoordHopfMap <| ObjectProperty.homMk
    (_root_.CommHopfAlgCat.ofHom
      { ψalg with
        map_smul' := fun r x ↦ map_smul ψalg r x
        counit_comp := by
          ext x; obtain ⟨a, rfl⟩ := hsurjK x
          change Coalgebra.counit (R := R) (ψalg (φK a)) = Coalgebra.counit (R := R) (φK a)
          have hc1 : Coalgebra.counit (R := R) (φv a) = Coalgebra.counit (R := R) a :=
            LinearMap.congr_fun (CoalgHom.counit_comp φv.toCoalgHom) a
          have hc2 : Coalgebra.counit (R := R) (φK a) = Coalgebra.counit (R := R) a :=
            LinearMap.congr_fun (CoalgHom.counit_comp φK.toCoalgHom) a
          rw [hψK a, hc1, hc2]
        map_comp_comul := by
          ext x; obtain ⟨a, rfl⟩ := hsurjK x
          change TensorProduct.map ψalg.toLinearMap ψalg.toLinearMap
              (Coalgebra.comul (R := R) (φK a)) = Coalgebra.comul (R := R) (ψalg (φK a))
          have hmK : TensorProduct.map φK.toLinearMap φK.toLinearMap
              (Coalgebra.comul (R := R) a) = Coalgebra.comul (R := R) (φK a) :=
            LinearMap.congr_fun (CoalgHom.map_comp_comul φK.toCoalgHom) a
          have hmv : TensorProduct.map φv.toLinearMap φv.toLinearMap
              (Coalgebra.comul (R := R) a) = Coalgebra.comul (R := R) (φv a) :=
            LinearMap.congr_fun (CoalgHom.map_comp_comul φv.toCoalgHom) a
          rw [hψK a, ← hmK, ← hmv]
          change ((TensorProduct.map ψalg.toLinearMap ψalg.toLinearMap).comp
            (TensorProduct.map φK.toLinearMap φK.toLinearMap)) _ = _
          rw [← TensorProduct.map_comp, show ψalg.toLinearMap.comp φK.toLinearMap =
            φv.toLinearMap from LinearMap.ext hψK] })
  have hw : w ≫ connectedIncl K = v := by
    apply coordHopfMap_injective; rw [coordHopfMap_comp, coordHopfMap_ofCoordHopfMap]
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; exact hψK
  rw [← hw, Category.assoc, (connectedEtale_isShortExact K).comp_eq_zero, comp_zeroHom]

/-- Exactness of the identity connected component functor on any short exact sequence of finite
locally free commutative group schemes over a Henselian local ring `R`. -/
theorem IsShortExact.connectedComponent {R : Type u} [CommRing R] [HenselianLocalRing R]
    {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q} (h : IsShortExact i π) :
    IsShortExact (connectedMap i) (connectedMap π) := by
  have hcomp : connectedMap i ≫ connectedMap π =
    zeroHom (BarsottiTate.connectedComponent K)
      (BarsottiTate.connectedComponent Q) := by
    rw [← connectedMap_comp, h.comp_eq_zero, connectedMap_zeroHom]
  have hcl : IsClosedImmersion ((forgetToGrp R).map (connectedMap i)).hom.hom.left := by
    rw [isClosedImmersion_iff_surjective_coordHopfMap]
    have h1 : Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap (connectedIncl K ≫ i))) := by
      rw [coordHopfMap_comp, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp]
      exact ((isClosedImmersion_iff_surjective_coordHopfMap _).mp
        (isClosedImmersion_connectedIncl K)).comp
        ((isClosedImmersion_iff_surjective_coordHopfMap _).mp h.isClosedImmersion_left)
    rw [← connectedMap_comp_incl, coordHopfMap_comp,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] at h1
    exact Function.Surjective.of_comp h1
  have hflat : Flat ((forgetToGrp R).map (connectedMap π)).hom.hom.left := by
    rw [flat_iff_flat_coordHopfMap]
    have hfl_comp : ((FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap (connectedMap π))).toAlgHom.toRingHom.comp
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap (connectedIncl Q))).toAlgHom.toRingHom).Flat := by
      have hsq : coordHopfMap (connectedIncl Q) ≫ coordHopfMap (connectedMap π) =
          coordHopfMap π ≫ coordHopfMap (connectedIncl G) := by
        rw [← coordHopfMap_comp, ← coordHopfMap_comp, connectedMap_comp_incl]
      have hring : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap (connectedMap π))).toAlgHom.toRingHom.comp
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap (connectedIncl Q))).toAlgHom.toRingHom =
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap (connectedIncl G))).toAlgHom.toRingHom.comp
          (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (coordHopfMap π)).toAlgHom.toRingHom := by
        ext a; exact congrArg (fun m ↦ FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom m a) hsq
      rw [hring]
      exact RingHom.Flat.comp ((flat_iff_flat_coordHopfMap π).mp h.flat_right)
        ((flat_iff_flat_coordHopfMap _).mp (flat_connectedIncl G))
    exact flat_of_surjective_comp _ _
      ((isClosedImmersion_iff_surjective_coordHopfMap _).mp (isClosedImmersion_connectedIncl Q))
      hfl_comp
  have hsurj : Surjective ((forgetToGrp R).map (connectedMap π)).hom.hom.left := by
    rw [surjective_iff_surjective_comap_coordHopfMap]
    have := henselianLocalRing_coordinateHopfAlgebra_connectedComponent Q
    have := henselianLocalRing_coordinateHopfAlgebra_connectedComponent G
    let φc := (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (coordHopfMap (connectedMap π))).toAlgHom
    let : Algebra (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G)) :=
          φc.toRingHom.toAlgebra
    have : IsScalarTower R (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G)) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ (φc.commutes r).symm
    have : Module.Finite (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G)) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have : Algebra.IsIntegral (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G)) :=
      Algebra.IsIntegral.of_finite _ _
    have : Module.Flat (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G)) :=
      (flat_iff_flat_coordHopfMap _).mp hflat
    have : IsLocalHom (algebraMap (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G))) :=
      (IsLocalRing.local_hom_tfae (algebraMap
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G)))).out 5 1 |>.mp
        (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
          (fun x ↦ Algebra.IsIntegral.isIntegral x) _))
    have hff : Module.FaithfullyFlat (coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (coordinateHopfAlgebra R (BarsottiTate.connectedComponent G)) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
      ((RingHom.faithfullyFlat_algebraMap_iff
        (R := coordinateHopfAlgebra R (BarsottiTate.connectedComponent Q))
        (S := coordinateHopfAlgebra R (BarsottiTate.connectedComponent G))).mpr hff)).2
  refine ⟨hcomp, hcl, hflat, hsurj, fun {W} u hu ↦ ?_⟩
  have hmono_i0 : Mono (connectedMap i) := by
    have : Mono (connectedIncl K) := mono_connectedIncl K; have : Mono i := h.mono_left
    have : Mono (connectedMap i ≫ connectedIncl G) := by rw [connectedMap_comp_incl]; infer_instance
    exact mono_of_mono (connectedMap i) (connectedIncl G)
  have hu' : (u ≫ connectedIncl G) ≫ π = zeroHom W Q := by
    rw [Category.assoc, ← connectedMap_comp_incl, ← Category.assoc, hu, zeroHom_comp]
  obtain ⟨v, hv, _⟩ := h.isKernel (u ≫ connectedIncl G) hu'
  have hv_et : v ≫ etaleProj K = zeroHom W (etaleQuotient K) :=
    factors_connectedIncl_of_comp_closedImmersion h.isClosedImmersion_left v <| by
      rw [← Category.assoc, hv, Category.assoc, (connectedEtale_isShortExact G).comp_eq_zero,
        comp_zeroHom]
  obtain ⟨w, hw, _⟩ := (connectedEtale_isShortExact K).isKernel v hv_et
  have : Mono (connectedIncl G) := mono_connectedIncl G
  have hw' : w ≫ connectedMap i = u := (cancel_mono (connectedIncl G)).mp <| by
    rw [Category.assoc, connectedMap_comp_incl, ← Category.assoc, hw, hv]
  exact ⟨w, hw', fun w' h' ↦ (cancel_mono (connectedMap i)).mp (h'.trans hw'.symm)⟩

/-- Exactness of the étale quotient functor on any short exact sequence of finite locally free
commutative group schemes over a Henselian local ring `R`. -/
theorem IsShortExact.etaleQuotient {R : Type u} [CommRing R] [HenselianLocalRing R]
    {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q} (h : IsShortExact i π) :
    IsShortExact (etaleMap i) (etaleMap π) := by
  have hcomp : etaleMap i ≫ etaleMap π = zeroHom (BarsottiTate.etaleQuotient K)
      (BarsottiTate.etaleQuotient Q) := by
        rw [← etaleMap_comp, h.comp_eq_zero, etaleMap_zeroHom]
  have hflat := flat_of_etale_hom (etale_etaleQuotient G) (etale_etaleQuotient Q) (etaleMap π)
  have hsurj : Surjective ((forgetToGrp R).map (etaleMap π)).hom.hom.left := by
    have : Surjective ((forgetToGrp R).map π).hom.hom.left := h.surjective_right
    have : Surjective ((forgetToGrp R).map (etaleProj Q)).hom.hom.left :=
      (connectedEtale_isShortExact Q).surjective_right
    have : Surjective (((forgetToGrp R).map (etaleProj G)).hom.hom.left ≫
        ((forgetToGrp R).map (etaleMap π)).hom.hom.left) := by
      have h2 : ((forgetToGrp R).map (etaleProj G)).hom.hom.left ≫
          ((forgetToGrp R).map (etaleMap π)).hom.hom.left =
          ((forgetToGrp R).map π).hom.hom.left ≫ ((forgetToGrp R).map (etaleProj Q)).hom.hom.left :=
        congrArg (fun m ↦ ((forgetToGrp R).map m).hom.hom.left) (etaleProj_comp_etaleMap π)
      rw [h2]; infer_instance
    exact Surjective.of_comp ((forgetToGrp R).map (etaleProj G)).hom.hom.left
      ((forgetToGrp R).map (etaleMap π)).hom.hom.left
  have hexKer := isShortExact_kerι (etaleMap π) hsurj
  obtain ⟨α, hα, _⟩ := hexKer.isKernel (etaleMap i) hcomp
  have het_ker : Etale (kerObj (etaleMap π)).obj.obj.X.hom := by
    have : Etale (BarsottiTate.etaleQuotient Q).obj.obj.X.hom := etale_etaleQuotient Q
    have hcompQ : ((forgetToGrp R).map (etaleMap π)).hom.hom.left ≫
        (BarsottiTate.etaleQuotient Q).obj.obj.X.hom =
        (BarsottiTate.etaleQuotient G).obj.obj.X.hom :=
      Over.w ((forgetToGrp R).map (etaleMap π)).hom.hom
    have : Etale (((forgetToGrp R).map (etaleMap π)).hom.hom.left ≫
        (BarsottiTate.etaleQuotient Q).obj.obj.X.hom) :=
          hcompQ.symm ▸ etale_etaleQuotient G
    have hEtπ : Etale ((forgetToGrp R).map (etaleMap π)).hom.hom.left :=
      Etale.of_comp _ (BarsottiTate.etaleQuotient Q).obj.obj.X.hom
    exact MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left
      ((forgetToGrp R).map (etaleMap π))) hEtπ
  have het_α : Etale ((forgetToGrp R).map α).hom.hom.left := by
    have : Etale (kerObj (etaleMap π)).obj.obj.X.hom := het_ker
    have hcomp' : ((forgetToGrp R).map α).hom.hom.left ≫ (kerObj (etaleMap π)).obj.obj.X.hom =
        (BarsottiTate.etaleQuotient K).obj.obj.X.hom :=
          Over.w ((forgetToGrp R).map α).hom.hom
    have : Etale (((forgetToGrp R).map α).hom.hom.left ≫ (kerObj (etaleMap π)).obj.obj.X.hom) :=
      hcomp'.symm ▸ etale_etaleQuotient K
    exact Etale.of_comp _ (kerObj (etaleMap π)).obj.obj.X.hom
  have hZ_kerα : IsZero (kerObj α) := by
    let W := kerObj α; let u := kerι α
    let δ : prodFiniteGroupScheme W K ⟶ BarsottiTate.etaleQuotient K :=
      addHom (prodFst W K ≫ u) (negHom (prodSnd W K ≫ etaleProj K))
    let shearHom : prodFiniteGroupScheme W (BarsottiTate.etaleQuotient K) ⟶
        prodFiniteGroupScheme W (BarsottiTate.etaleQuotient K) :=
      prodLift (prodFst _ _) (addHom (prodFst _ _ ≫ u) (negHom (prodSnd _ _)))
    have hshear_sq : shearHom ≫ shearHom = 𝟙 _ := by
      apply prod_hom_ext
      · rw [Category.assoc, prodLift_fst, prodLift_fst, Category.id_comp]
      · rw [Category.assoc, prodLift_snd, Category.id_comp]
        apply toCommGrp_map_injective
        rw [CategoryTheory.Functor.map_comp, toCommGrp_map_addHom, Preadditive.comp_add,
          CategoryTheory.Functor.map_comp, ← Category.assoc,
          ← (toCommGrp R).map_comp shearHom (prodFst _ _), prodLift_fst,
          toCommGrp_map_negHom, Preadditive.comp_neg,
          ← (toCommGrp R).map_comp shearHom (prodSnd _ _), prodLift_snd,
          toCommGrp_map_addHom, toCommGrp_map_negHom, CategoryTheory.Functor.map_comp]
        abel
    let shear : prodFiniteGroupScheme W (BarsottiTate.etaleQuotient K) ≅
        prodFiniteGroupScheme W (BarsottiTate.etaleQuotient K) :=
      ⟨shearHom, shearHom, hshear_sq, hshear_sq⟩
    have hδ_fac : δ = prodMap (𝟙 W) (etaleProj K) ≫ shear.hom ≫ prodSnd _ _ := by
      apply toCommGrp_map_injective
      change (toCommGrp R).map (addHom (prodFst W K ≫ u) (negHom (prodSnd W K ≫ etaleProj K))) =
        (toCommGrp R).map (prodMap (𝟙 W) (etaleProj K) ≫ shearHom ≫ prodSnd _ _)
      rw [CategoryTheory.Functor.map_comp, prodLift_snd,
        toCommGrp_map_addHom, toCommGrp_map_addHom, toCommGrp_map_negHom, toCommGrp_map_negHom,
        Preadditive.comp_add, Preadditive.comp_neg,
        ← (toCommGrp R).map_comp (prodMap _ _) (prodFst _ _ ≫ u), ← Category.assoc, prodMap_fst,
        Category.comp_id, ← (toCommGrp R).map_comp (prodMap _ _) (prodSnd _ _), prodMap_snd]
    have hfl_δ : Flat ((forgetToGrp R).map δ).hom.hom.left := by
      have hid_fl : Flat ((forgetToGrp R).map (𝟙 W)).hom.hom.left := by
        change Flat (𝟙 W.obj.obj.X.left); infer_instance
      have hid_surj : Surjective ((forgetToGrp R).map (𝟙 W)).hom.hom.left := by
        change Surjective (𝟙 W.obj.obj.X.left); infer_instance
      have hfl1 : Flat ((forgetToGrp R).map (prodMap (𝟙 W) (etaleProj K))).hom.hom.left :=
        (IsShortExact.prod (isShortExact_kerι (𝟙 W) hid_surj)
          (connectedEtale_isShortExact K)).flat_right
      have hfl2 : Flat ((forgetToGrp R).map shear.hom).hom.hom.left := by
        have : IsIso ((forgetToGrp R).map shear.hom).hom.hom.left :=
          inferInstanceAs
            (IsIso ((forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _).mapIso shear).hom)
        infer_instance
      have hfl3 : Flat ((forgetToGrp R).map
          (prodSnd W (BarsottiTate.etaleQuotient K))).hom.hom.left := by
        have hW : Flat W.obj.obj.X.hom :=
          ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp W.property).2.1
        change Flat (pullback.snd W.obj.obj.X.hom (BarsottiTate.etaleQuotient K).obj.obj.X.hom)
        infer_instance
      have hcompL : ((forgetToGrp R).map δ).hom.hom.left =
          ((forgetToGrp R).map (prodMap (𝟙 W) (etaleProj K))).hom.hom.left ≫
          ((forgetToGrp R).map shear.hom).hom.hom.left ≫
          ((forgetToGrp R).map (prodSnd W (BarsottiTate.etaleQuotient K))).hom.hom.left := by
        simpa using congrArg (fun m ↦ ((forgetToGrp R).map m).hom.hom.left) hδ_fac
      rw [hcompL]; exact Flat.comp _ _
    have hp_eq : (kerι δ ≫ prodFst W K) ≫ u = (kerι δ ≫ prodSnd W K) ≫ etaleProj K := by
      have h0 : kerι δ ≫ δ = zeroHom (kerObj δ) (BarsottiTate.etaleQuotient K) :=
        kerι_comp δ
      apply toCommGrp_map_injective
      have h1 := congrArg (toCommGrp R).map h0
      simp only [δ, CategoryTheory.Functor.map_comp, toCommGrp_map_addHom, toCommGrp_map_negHom,
        Preadditive.comp_add, Preadditive.comp_neg, toCommGrp_map_zeroHom, ← Category.assoc] at h1
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)
    have hpb_δ : IsPullback ((forgetToGrp R).map (kerι δ ≫ prodFst W K)).hom.hom.left
        ((forgetToGrp R).map (kerι δ ≫ prodSnd W K)).hom.hom.left
        ((forgetToGrp R).map u).hom.hom.left ((forgetToGrp R).map (etaleProj K)).hom.hom.left := by
      have hsq : ((forgetToGrp R).map (kerι δ ≫ prodFst W K)).hom.hom.left ≫
          ((forgetToGrp R).map u).hom.hom.left =
          ((forgetToGrp R).map (kerι δ ≫ prodSnd W K)).hom.hom.left ≫
          ((forgetToGrp R).map (etaleProj K)).hom.hom.left := by
        simpa using congrArg (fun m ↦ ((forgetToGrp R).map m).hom.hom.left) hp_eq
      have hpb_ker := GroupScheme.isPullback_kernel_left ((forgetToGrp R).map δ)
      have hlift : ∀ s : PullbackCone ((forgetToGrp R).map u).hom.hom.left
          ((forgetToGrp R).map (etaleProj K)).hom.hom.left,
          ∃ l : s.pt ⟶ (kerObj δ).obj.obj.X.left,
            l ≫ ((forgetToGrp R).map (kerι δ ≫ prodFst W K)).hom.hom.left = s.fst ∧
            l ≫ ((forgetToGrp R).map (kerι δ ≫ prodSnd W K)).hom.hom.left = s.snd := fun s ↦ by
        have huW : ((forgetToGrp R).map u).hom.hom.left ≫
            (BarsottiTate.etaleQuotient K).obj.obj.X.hom = W.obj.obj.X.hom :=
          Over.w ((forgetToGrp R).map u).hom.hom
        have heW : ((forgetToGrp R).map (etaleProj K)).hom.hom.left ≫
            (BarsottiTate.etaleQuotient K).obj.obj.X.hom = K.obj.obj.X.hom :=
          Over.w ((forgetToGrp R).map (etaleProj K)).hom.hom
        have hsW : s.fst ≫ W.obj.obj.X.hom = s.snd ≫ K.obj.obj.X.hom := by
          rw [← huW, ← Category.assoc, s.condition, Category.assoc, heW]
        let pL : s.pt ⟶ (prodFiniteGroupScheme W K).obj.obj.X.left :=
          pullback.lift s.fst s.snd hsW
        let Z : Over (Spec (CommRingCat.of R)) := Over.mk (s.fst ≫ W.obj.obj.X.hom)
        let pOver : Z ⟶ ((forgetToGrp R).obj (prodFiniteGroupScheme W K)).X := Over.homMk pL (by
          change pullback.lift s.fst s.snd hsW ≫ (pullback.fst _ _ ≫ W.obj.obj.X.hom) =
            s.fst ≫ W.obj.obj.X.hom
          rw [← Category.assoc, pullback.lift_fst])
        have hpδ : pOver ≫ ((forgetToGrp R).map δ).hom.hom =
            (1 : Z ⟶ ((forgetToGrp R).obj (BarsottiTate.etaleQuotient K)).X) := by
          have h1 : pOver ≫ ((forgetToGrp R).map (prodFst W K ≫ u)).hom.hom =
              pOver ≫ ((forgetToGrp R).map (prodSnd W K ≫ etaleProj K)).hom.hom := by
            apply Over.OverMorphism.ext
            have hfL : pL ≫ ((forgetToGrp R).map (prodFst W K)).hom.hom.left = s.fst :=
              pullback.lift_fst s.fst s.snd hsW
            have hsL : pL ≫ ((forgetToGrp R).map (prodSnd W K)).hom.hom.left = s.snd :=
              pullback.lift_snd s.fst s.snd hsW
            change pL ≫ (((forgetToGrp R).map (prodFst W K)).hom.hom.left ≫
                ((forgetToGrp R).map u).hom.hom.left) =
              pL ≫ (((forgetToGrp R).map (prodSnd W K)).hom.hom.left ≫
                ((forgetToGrp R).map (etaleProj K)).hom.hom.left)
            rw [← Category.assoc, hfL, ← Category.assoc, hsL, s.condition]
          have hδ_eq : ((forgetToGrp R).map δ).hom.hom =
              ((forgetToGrp R).map (prodFst W K ≫ u)).hom.hom *
                (((forgetToGrp R).map (prodSnd W K ≫ etaleProj K)).hom.hom)⁻¹ := by
            rw [← toCommGrp_map_hom_hom_hom]
            change ((toCommGrp R).map (addHom (prodFst W K ≫ u)
              (negHom (prodSnd W K ≫ etaleProj K)))).hom.hom.hom = _
            rw [toCommGrp_map_addHom, CommGrp.add_hom_hom_hom, toCommGrp_map_negHom,
              CommGrp.neg_hom_hom_hom, toCommGrp_map_hom_hom_hom, toCommGrp_map_hom_hom_hom]
            rfl
          rw [hδ_eq, MonObj.comp_mul, GrpObj.comp_inv, h1, mul_inv_cancel]
        let l : s.pt ⟶ (kernel ((forgetToGrp R).map δ)).X.left :=
          (GroupScheme.kernelLift (f := (forgetToGrp R).map δ) pOver hpδ).left
        have hι : l ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left = pL :=
          congrArg Over.Hom.left (GroupScheme.kernelLift_ι pOver hpδ)
        refine ⟨l, ?_, ?_⟩
        · change l ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left ≫
            ((forgetToGrp R).map (prodFst W K)).hom.hom.left = s.fst
          rw [← Category.assoc, hι]
          exact pullback.lift_fst s.fst s.snd hsW
        · change l ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left ≫
            ((forgetToGrp R).map (prodSnd W K)).hom.hom.left = s.snd
          rw [← Category.assoc, hι]
          exact pullback.lift_snd s.fst s.snd hsW
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hsq (fun s ↦ (hlift s).choose)
        (fun s ↦ (hlift s).choose_spec.1) (fun s ↦ (hlift s).choose_spec.2) ?_)
      intro s m hm1 hm2
      let m' : s.pt ⟶ (kernel ((forgetToGrp R).map δ)).X.left := m
      let c' : s.pt ⟶ (kernel ((forgetToGrp R).map δ)).X.left := (hlift s).choose
      have hm1' : m' ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left ≫
          pullback.fst W.obj.obj.X.hom K.obj.obj.X.hom = s.fst := hm1
      have hm2' : m' ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left ≫
          pullback.snd W.obj.obj.X.hom K.obj.obj.X.hom = s.snd := hm2
      have hc1' : c' ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left ≫
          pullback.fst W.obj.obj.X.hom K.obj.obj.X.hom = s.fst := (hlift s).choose_spec.1
      have hc2' : c' ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left ≫
          pullback.snd W.obj.obj.X.hom K.obj.obj.X.hom = s.snd := (hlift s).choose_spec.2
      have hm_ker : m' ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left =
          c' ≫ (kernel.ι ((forgetToGrp R).map δ)).hom.hom.left := by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans
            (hm1'.trans (hc1'.symm.trans (Category.assoc _ _ _).symm))
        · exact (Category.assoc _ _ _).trans
            (hm2'.trans (hc2'.symm.trans (Category.assoc _ _ _).symm))
      change m' = c'
      apply hpb_ker.hom_ext hm_ker
      have hw := Over.w (kernel.ι ((forgetToGrp R).map δ)).hom.hom
      rw [← hw, ← Category.assoc, ← Category.assoc, hm_ker]
    have hsurj_p1 : Surjective ((forgetToGrp R).map (kerι δ ≫ prodFst W K)).hom.hom.left :=
      MorphismProperty.of_isPullback hpb_δ.flip (connectedEtale_isShortExact K).surjective_right
    have hfl_p1 : Flat ((forgetToGrp R).map (kerι δ ≫ prodFst W K)).hom.hom.left :=
      MorphismProperty.of_isPullback hpb_δ.flip (connectedEtale_isShortExact K).flat_right
    have hp1_epi : Epi (kerι δ ≫ prodFst W K) := (isShortExact_kerι (kerι δ ≫ prodFst W K)
      hsurj_p1).epi_right
    have hp2_0 : (kerι δ ≫ prodSnd W K) ≫ etaleProj K =
        zeroHom (kerObj δ) (BarsottiTate.etaleQuotient K) :=
      factors_connectedIncl_of_comp_closedImmersion h.isClosedImmersion_left _ <| by
        rw [Category.assoc, ← etaleProj_comp_etaleMap, ← Category.assoc (kerι δ),
          ← Category.assoc (kerι δ ≫ prodSnd W K), ← hp_eq, Category.assoc, Category.assoc,
          ← hα, ← Category.assoc u, kerι_comp, zeroHom_comp, comp_zeroHom, comp_zeroHom]
    have hu0 : u = zeroHom W (BarsottiTate.etaleQuotient K) :=
      (cancel_epi (kerι δ ≫ prodFst W K)).mp (by rw [hp_eq, hp2_0, comp_zeroHom])
    have : Mono u := (forgetToGrp R).mono_of_mono_map equalizer.ι_mono
    exact isZero_of_id_eq_zeroHom <| (cancel_mono u).mp <|
      by rw [Category.id_comp, zeroHom_comp, hu0]
  have hUI_α : UniversallyInjective ((forgetToGrp R).map α).hom.hom.left := by
    refine (tfae_universallyInjective (f := ((forgetToGrp R).map α).hom.hom.left)).out 2 1 |>.mp ?_
    intro L _ g₁ g₂ hg
    dsimp only at hg
    have hw : ((forgetToGrp R).map α).hom.hom.left ≫ (kerObj (etaleMap π)).obj.obj.X.hom =
        (BarsottiTate.etaleQuotient K).obj.obj.X.hom :=
          Over.w ((forgetToGrp R).map α).hom.hom
    have hs : g₁ ≫ (BarsottiTate.etaleQuotient K).obj.obj.X.hom =
        g₂ ≫ (BarsottiTate.etaleQuotient K).obj.obj.X.hom := by
      rw [← hw, ← Category.assoc, hg, Category.assoc]
    let Z : Over (Spec (CommRingCat.of R)) :=
      Over.mk (g₁ ≫ (BarsottiTate.etaleQuotient K).obj.obj.X.hom)
    let x₁ : Z ⟶ ((forgetToGrp R).obj (BarsottiTate.etaleQuotient K)).X :=
      Over.homMk g₁ rfl
    let x₂ : Z ⟶ ((forgetToGrp R).obj (BarsottiTate.etaleQuotient K)).X :=
      Over.homMk g₂ hs.symm
    have hxm : (x₁ * x₂⁻¹) ≫ ((forgetToGrp R).map α).hom.hom =
        (1 : Z ⟶ ((forgetToGrp R).obj (kerObj (etaleMap π))).X) := by
      have h1 : x₁ ≫ ((forgetToGrp R).map α).hom.hom = x₂ ≫ ((forgetToGrp R).map α).hom.hom :=
        Over.OverMorphism.ext hg
      change (IsMonHom.monoidHom ((forgetToGrp R).map α).hom.hom Z) (x₁ * x₂⁻¹) = 1
      rw [map_mul, map_inv]; change (x₁ ≫ _) * (x₂ ≫ _)⁻¹ = 1; rw [h1, mul_inv_cancel]
    let l := GroupScheme.kernelLift (f := (forgetToGrp R).map α) (x₁ * x₂⁻¹) hxm
    have hl : l ≫ (kernel.ι ((forgetToGrp R).map α)).hom.hom = x₁ * x₂⁻¹ :=
      GroupScheme.kernelLift_ι _ hxm
    have hker_triv : (kernel.ι ((forgetToGrp R).map α)).hom.hom =
        CartesianMonoidalCategory.toUnit _ ≫ MonObj.one := by
      have h0 : kerι α = zeroHom (kerObj α) (BarsottiTate.etaleQuotient K) :=
        hZ_kerα.eq_of_src _ _
      have h1 := congrArg (fun m ↦ ((forgetToGrp R).map m).hom.hom) h0
      rw [forgetToGrp_kerι, forgetToGrp_map_zeroHom] at h1; exact h1
    have hmul1 : x₁ * x₂⁻¹ = 1 := by
      rw [← hl, hker_triv, ← Category.assoc,
        CartesianMonoidalCategory.toUnit_unique (l ≫ CartesianMonoidalCategory.toUnit _)
          (CartesianMonoidalCategory.toUnit Z)]
      rfl
    exact congrArg Over.Hom.left (mul_inv_eq_one.mp hmul1)
  have hcl_α : IsClosedImmersion ((forgetToGrp R).map α).hom.hom.left := by
    have : IsOpenImmersion ((forgetToGrp R).map α).hom.hom.left :=
      (isOpenImmersion_iff_etale_and_universallyInjective _).mpr ⟨het_α, hUI_α⟩
    have : IsFinite ((forgetToGrp R).map α).hom.hom.left := isFinite_forgetToGrp_map α
    exact IsClosedImmersion.of_isPreimmersion _
      (Scheme.Hom.isClosedMap ((forgetToGrp R).map α).hom.hom.left).isClosed_range
  have hα_iso : IsIso α := by
    have hα_surj := (isClosedImmersion_iff_surjective_coordHopfMap α).mp hcl_α
    let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
    have hrk_eq : (kerObj (etaleMap π)).obj.obj.X.hom.finrank x₀ =
        (BarsottiTate.etaleQuotient K).obj.obj.X.hom.finrank x₀ := by
      have hG := h.finrank_eq_mul x₀
      have hK := (connectedEtale_isShortExact K).finrank_eq_mul x₀
      have hG' := (connectedEtale_isShortExact G).finrank_eq_mul x₀
      have hQ := (connectedEtale_isShortExact Q).finrank_eq_mul x₀
      have h0 := h.connectedComponent.finrank_eq_mul x₀
      have hE := hexKer.finrank_eq_mul x₀
      have hmul : ((BarsottiTate.connectedComponent K).obj.obj.X.hom.finrank x₀ *
            (BarsottiTate.connectedComponent Q).obj.obj.X.hom.finrank x₀ *
            (BarsottiTate.etaleQuotient Q).obj.obj.X.hom.finrank x₀) *
          (kerObj (etaleMap π)).obj.obj.X.hom.finrank x₀ =
          ((BarsottiTate.connectedComponent K).obj.obj.X.hom.finrank x₀ *
            (BarsottiTate.connectedComponent Q).obj.obj.X.hom.finrank x₀ *
            (BarsottiTate.etaleQuotient Q).obj.obj.X.hom.finrank x₀) *
          (BarsottiTate.etaleQuotient K).obj.obj.X.hom.finrank x₀ := by
        calc _ = ((BarsottiTate.connectedComponent K).obj.obj.X.hom.finrank x₀ *
                (BarsottiTate.connectedComponent Q).obj.obj.X.hom.finrank x₀) *
              ((kerObj (etaleMap π)).obj.obj.X.hom.finrank x₀ *
                (BarsottiTate.etaleQuotient Q).obj.obj.X.hom.finrank x₀) := by ring
          _ = G.obj.obj.X.hom.finrank x₀ := by rw [← h0, ← hE, ← hG']
          _ = K.obj.obj.X.hom.finrank x₀ * Q.obj.obj.X.hom.finrank x₀ := hG
          _ = _ := by rw [hK, hQ]; ring
      have hpos : 0 < (BarsottiTate.connectedComponent K).obj.obj.X.hom.finrank x₀ *
          (BarsottiTate.connectedComponent Q).obj.obj.X.hom.finrank x₀ *
          (BarsottiTate.etaleQuotient Q).obj.obj.X.hom.finrank x₀ :=
        Nat.mul_pos (Nat.mul_pos (finrank_pos_of_isLocalRing _ x₀)
          (finrank_pos_of_isLocalRing _ x₀)) (finrank_pos_of_isLocalRing _ x₀)
      exact Nat.mul_left_cancel hpos hmul
    rw [finrank_eq_coordHopf_finrank, finrank_eq_coordHopf_finrank] at hrk_eq
    have : Module.Free R (coordinateHopfAlgebra R (BarsottiTate.etaleQuotient K)) :=
      Module.free_of_flat_of_isLocalRing
    have : Module.Free R (coordinateHopfAlgebra R (kerObj (etaleMap π))) :=
      Module.free_of_flat_of_isLocalRing
    let b1 := Module.Free.chooseBasis R (coordinateHopfAlgebra R (kerObj (etaleMap π)))
    let b2 := Module.Free.chooseBasis R (coordinateHopfAlgebra R (BarsottiTate.etaleQuotient K))
    have hcard : Fintype.card
        (Module.Free.ChooseBasisIndex R (coordinateHopfAlgebra R (kerObj (etaleMap π)))) =
        Fintype.card (Module.Free.ChooseBasisIndex R
          (coordinateHopfAlgebra R (BarsottiTate.etaleQuotient K))) := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
        hrk_eq]
    let eLin := b2.equiv b1 (Fintype.equivOfCardEq hcard).symm
    have hα_inj : Function.Injective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap α)) := fun x y hxy ↦
      OrzechProperty.injective_of_surjective_endomorphism
        (eLin.toLinearMap.comp (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
          (coordHopfMap α)).toLinearMap) (eLin.surjective.comp hα_surj) (congrArg eLin hxy)
    exact isIso_of_bijective_coordHopfMap α ⟨hα_inj, hα_surj⟩
  exact hexKer.of_iso (asIso α).symm (Iso.refl _) (Iso.refl _) (by simp [← hα]) (by simp)

/-- Over any local ring `R`, a Barsotti-Tate group `G` is connected if and only if its first
truncation `G[p]` has a local coordinate Hopf algebra. -/
theorem BarsottiTateGroup.isConnected_iff_level_one {R : Type u} [CommRing R] [IsLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsConnected ↔ IsLocalRing (coordinateHopfAlgebra R (G.level 1)) := by
  rw [BarsottiTateGroup.isConnected_def]
  refine ⟨fun hC ↦ hC 1, fun h1 n ↦ ?_⟩
  let k := IsLocalRing.ResidueField R; let Gk := G.baseChange (IsLocalRing.residue R)
  have h1k : IsLocalRing (coordinateHopfAlgebra k (Gk.level 1)) := by
    let 𝔪 := IsLocalRing.maximalIdeal R
    let A := coordinateHopfAlgebra R (G.level 1)
    have hle : 𝔪.map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A :=
      Ideal.map_le_iff_le_comap.mpr <| (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R A)
          (fun x ↦ (Algebra.IsIntegral.of_finite R A).isIntegral x)
          (IsLocalRing.maximalIdeal A))).ge
    have : Nontrivial (A ⧸ 𝔪.map (algebraMap R A)) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle)
    have : IsLocalRing (A ⧸ 𝔪.map (algebraMap R A)) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    let eRk : (R ⧸ 𝔪) ≃ₐ[R] k := (Ideal.quotientEquivAlgOfEq R IsLocalRing.ker_residue.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) IsLocalRing.residue_surjective)
    have hloc_t : IsLocalRing (k ⊗[R] A) :=
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).toRingEquiv.trans
        (Algebra.TensorProduct.congr (R := R) eRk
          (AlgEquiv.refl : A ≃ₐ[R] A)).toRingEquiv).isLocalRing
    let eIso := coordHopfBaseChangeIso (R := R) (S := k) (G.level 1)
    have : IsLocalRing (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange k A) := hloc_t
    exact (RingEquiv.ofBijective
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eIso.hom).toAlgHom.toRingHom
      (ConcreteCategory.bijective_of_isIso eIso.hom)).symm.isLocalRing
  have hloc_all : ∀ m : ℕ, IsLocalRing (coordinateHopfAlgebra k (Gk.level m)) := fun m ↦ by
    induction m with
    | zero =>
      have hZ := Gk.isZero_level_zero
      have : Epi (etaleProj (Gk.level 0)) := (connectedEtale_isShortExact _).epi_right
      exact (isIso_connectedIncl_iff_isLocalRing _).mp <| isIso_of_isShortExact_isZero_right
        (connectedEtale_isShortExact _) (isZero_of_id_eq_zeroHom <|
          (cancel_epi (etaleProj (Gk.level 0))).mp (hZ.eq_of_src _ _))
    | succ m ih =>
      have : IsIso (etaleMap (Gk.proj m 1)) := isIso_of_isShortExact_isZero_left
        (Gk.exact_seq m 1).etaleQuotient (isZero_etaleQuotient_of_isLocalRing (Gk.level m))
      exact (isIso_connectedIncl_iff_isLocalRing _).mp <| isIso_of_isShortExact_isZero_right
        (connectedEtale_isShortExact _)
        (IsZero.of_iso (isZero_etaleQuotient_of_isLocalRing (Gk.level 1))
          (asIso (etaleMap (Gk.proj m 1))))
  have : IsLocalRing (coordinateHopfAlgebra k ((baseChangeFiniteGroupScheme (algebraMap R k)).obj
      (G.level n))) := hloc_all n
  let eIso := coordHopfBaseChangeIso (R := R) (S := k) (G.level n)
  exact isLocalRing_of_tensor_residueField <| (RingEquiv.ofBijective
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eIso.hom).toAlgHom.toRingHom
    (ConcreteCategory.bijective_of_isIso eIso.hom)).isLocalRing

private lemma connected_etale_level_one_finrank {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
    ∃ h₀ h₁ : ℕ, h₀ + h₁ = h ∧
      (connectedComponent (G.level 1)).obj.obj.X.hom.finrank x₀ = p ^ h₀ ∧
      (etaleQuotient (G.level 1)).obj.obj.X.hom.finrank x₀ = p ^ h₁ := by
  let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hmul := (connectedEtale_isShortExact (G.level 1)).finrank_eq_mul x₀
  rw [G.order_eq 1 x₀, one_mul] at hmul
  obtain ⟨h₀, _, hh₀⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp ⟨_, hmul⟩
  obtain ⟨h₁, _, hh₁⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    ⟨_, by rw [mul_comm] at hmul; exact hmul⟩
  rw [hh₀, hh₁, ← pow_add] at hmul
  exact ⟨h₀, h₁, (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hmul).symm, hh₀, hh₁⟩

/-- The height `h^0` of the identity connected component `G^0` of a Barsotti-Tate group `G` over a
Henselian local ring `R`. -/
noncomputable def connectedHeight {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) : ℕ :=
  (connected_etale_level_one_finrank G).choose

/-- The height `h^{et}` of the étale quotient `G^{et}` of a Barsotti-Tate group `G` over a
Henselian local ring `R`. -/
noncomputable def etaleHeight {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) : ℕ :=
  (connected_etale_level_one_finrank G).choose_spec.choose

/-- Height additivity `h^0 + h^{et} = h` for the connected-étale sequence of `G`. -/
theorem connectedHeight_add_etaleHeight {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    connectedHeight G + etaleHeight G = h :=
  (connected_etale_level_one_finrank G).choose_spec.choose_spec.1

private lemma inclAdd_connectedMap {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) (a b : ℕ) :
    inclAdd (fun k ↦ connectedMap (G.incl k)) a b = connectedMap (G.inclAdd a b) := by
  induction b with
  | zero => simp [BarsottiTate.inclAdd_zero]
  | succ b ih => simp [ih, connectedMap_comp]

private lemma inclAdd_etaleMap {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) (a b : ℕ) :
    inclAdd (fun k ↦ etaleMap (G.incl k)) a b = etaleMap (G.inclAdd a b) := by
  induction b with
  | zero => simp [BarsottiTate.inclAdd_zero]
  | succ b ih => simp [ih, etaleMap_comp]

/-- The identity connected component Barsotti-Tate group `G^0` of a Barsotti-Tate group `G` over a
Henselian local ring `R`. -/
@[expose] noncomputable def connectedBT {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    BarsottiTateGroup R p (connectedHeight G) where
  level n := connectedComponent (G.level n)
  incl n := connectedMap (G.incl n)
  proj n m := connectedMap (G.proj n m)
  order_eq n x := by
    let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
    rw [finrank_eq_coordHopf_finrank _ x, ← finrank_eq_coordHopf_finrank _ x₀]
    induction n with
    | zero =>
      have hmul := (connectedEtale_isShortExact (G.level 0)).finrank_eq_mul x₀
      rw [G.order_eq 0 x₀, zero_mul, pow_zero] at hmul
      simpa using Nat.eq_one_of_mul_eq_one_right hmul.symm
    | succ n ih =>
      have hmul := (G.exact_seq n 1).connectedComponent.finrank_eq_mul x₀
      have h1 : (connectedComponent (G.level 1)).obj.obj.X.hom.finrank x₀ =
          p ^ connectedHeight G :=
        (connected_etale_level_one_finrank G).choose_spec.choose_spec.2.1
      rw [hmul, ih, h1, ← pow_add, Nat.succ_mul]
  proj_comp_inclAdd n m := by
    rw [inclAdd_connectedMap, ← connectedMap_eqToHom (congrArg G.level (Nat.add_comm m n)),
      ← connectedMap_comp, ← connectedMap_comp, G.proj_comp_inclAdd n m, connectedMap_mulBy]
  exact_seq n m := by rw [inclAdd_connectedMap]; exact (G.exact_seq n m).connectedComponent

/-- The étale quotient Barsotti-Tate group `G^{et}` of a Barsotti-Tate group `G` over a Henselian
local ring `R`. -/
@[expose] noncomputable def etaleBT {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    BarsottiTateGroup R p (etaleHeight G) where
  level n := etaleQuotient (G.level n)
  incl n := etaleMap (G.incl n)
  proj n m := etaleMap (G.proj n m)
  order_eq n x := by
    let x₀ : Spec (CommRingCat.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
    rw [finrank_eq_coordHopf_finrank _ x, ← finrank_eq_coordHopf_finrank _ x₀]
    induction n with
    | zero =>
      have hmul := (connectedEtale_isShortExact (G.level 0)).finrank_eq_mul x₀
      rw [G.order_eq 0 x₀, zero_mul, pow_zero] at hmul
      simpa using Nat.eq_one_of_mul_eq_one_left hmul.symm
    | succ n ih =>
      have hmul := (G.exact_seq n 1).etaleQuotient.finrank_eq_mul x₀
      have h1 : (etaleQuotient (G.level 1)).obj.obj.X.hom.finrank x₀ = p ^ etaleHeight G :=
        (connected_etale_level_one_finrank G).choose_spec.choose_spec.2.2
      rw [hmul, ih, h1, ← pow_add, Nat.succ_mul]
  proj_comp_inclAdd n m := by
    rw [inclAdd_etaleMap, ← etaleMap_eqToHom (congrArg G.level (Nat.add_comm m n)),
      ← etaleMap_comp, ← etaleMap_comp, G.proj_comp_inclAdd n m, etaleMap_mulBy]
  exact_seq n m := by rw [inclAdd_etaleMap]; exact (G.exact_seq n m).etaleQuotient

/-- Canonical inclusion morphism `G^0 ↪ G` of Barsotti-Tate groups. -/
@[expose] noncomputable def connectedBTIncl {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    BarsottiTateHom (connectedBT G) G where
  app n := connectedIncl (G.level n)
  comm_incl n := (connectedMap_comp_incl (G.incl n)).symm

/-- Canonical projection morphism `G ↠ G^{et}` of Barsotti-Tate groups. -/
@[expose] noncomputable def etaleBTProj {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    BarsottiTateHom G (etaleBT G) where
  app n := etaleProj (G.level n)
  comm_incl n := etaleProj_comp_etaleMap (G.incl n)

/-- The canonical connected-étale short exact sequence `0 → G^0 → G → G^{et} → 0` for any
Barsotti-Tate group `G` over a Henselian local ring `R`. -/
theorem connectedEtaleBT_isShortExact {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    IsShortExactBT (connectedBTIncl G) (etaleBTProj G) :=
  (isShortExactBT_iff _ _).mpr fun n ↦ connectedEtale_isShortExact (G.level n)

/-- `connectedBT G` is a connected Barsotti-Tate group. -/
theorem isConnected_connectedBT {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    (connectedBT G).IsConnected :=
  (BarsottiTateGroup.isConnected_def _).mpr fun n ↦
    (henselianLocalRing_coordinateHopfAlgebra_connectedComponent (G.level n)).toIsLocalRing

/-- `etaleBT G` is an étale Barsotti-Tate group. -/
theorem isEtale_etaleBT {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) :
    (etaleBT G).IsEtale :=
  (BarsottiTateGroup.isEtale_def _).mpr fun n ↦ etale_etaleQuotient (G.level n)

/-- Every morphism from a connected Barsotti-Tate group to an étale Barsotti-Tate group over a
Henselian local ring `R` is zero. -/
theorem barsottiTateHom_eq_zero_of_connected_to_etale {R : Type u} [CommRing R]
    [HenselianLocalRing R] {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ}
    {G₁ : BarsottiTateGroup R p h₁} {G₂ : BarsottiTateGroup R p h₂}
    (h₁ : G₁.IsConnected) (h₂ : G₂.IsEtale) (f : BarsottiTateHom G₁ G₂) : f = 0 := by
  rw [BarsottiTateGroup.isConnected_def] at h₁
  rw [BarsottiTateGroup.isEtale_def] at h₂
  exact BarsottiTateHom.ext fun n ↦ have := h₁ n; hom_eq_zero_of_connected_to_etale (h₂ n) (f.app n)

/-- Functorial induced morphism `G₁^0 ⟶ G₂^0` on connected components of Barsotti-Tate groups. -/
@[expose] noncomputable def connectedBTMap {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G₁ G₂) :
    BarsottiTateHom (connectedBT G₁) (connectedBT G₂) where
  app n := connectedMap (f.app n)
  comm_incl n := by
    change connectedMap (f.app n) ≫ connectedMap (G₂.incl n) =
      connectedMap (G₁.incl n) ≫ connectedMap (f.app (n + 1))
    rw [← connectedMap_comp, ← connectedMap_comp, f.comm_incl]

/-- Functorial induced morphism `G₁^{et} ⟶ G₂^{et}` on étale quotients of Barsotti-Tate groups. -/
@[expose] noncomputable def etaleBTMap {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G₁ G₂) :
    BarsottiTateHom (etaleBT G₁) (etaleBT G₂) where
  app n := etaleMap (f.app n)
  comm_incl n := by
    change etaleMap (f.app n) ≫ etaleMap (G₂.incl n) =
      etaleMap (G₁.incl n) ≫ etaleMap (f.app (n + 1))
    rw [← etaleMap_comp, ← etaleMap_comp, f.comm_incl]

theorem connectedBTMap_comp_incl {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G₁ G₂) :
    (connectedBTMap f).comp (connectedBTIncl G₂) = (connectedBTIncl G₁).comp f :=
  BarsottiTateHom.ext fun n ↦ by
    change connectedMap (f.app n) ≫ connectedIncl (G₂.level n) =
      connectedIncl (G₁.level n) ≫ f.app n
    exact connectedMap_comp_incl (f.app n)

theorem etaleBTProj_comp_etaleBTMap {R : Type u} [CommRing R] [HenselianLocalRing R]
    {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ} {G₁ : BarsottiTateGroup R p h₁}
    {G₂ : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G₁ G₂) :
    (etaleBTProj G₁).comp (etaleBTMap f) = f.comp (etaleBTProj G₂) :=
  BarsottiTateHom.ext fun n ↦ by
    change etaleProj (G₁.level n) ≫ etaleMap (f.app n) =
      f.app n ≫ etaleProj (G₂.level n)
    exact etaleProj_comp_etaleMap (f.app n)

/-- Canonical splitting section `G^{et} ⟶ G` of `etaleBTProj G : G ↠ G^{et}` over any perfect
field `k`. -/
@[expose] noncomputable def etaleBTSection {k : Type u} [Field k] [PerfectField k] {p : ℕ}
    [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup k p h) : BarsottiTateHom (etaleBT G) G where
  app n := etaleSection (G.level n)
  comm_incl n := etaleSection_naturality (G.incl n)

/-- `etaleBTSection G` is a right inverse to `etaleBTProj G`. -/
@[simp] theorem etaleBTSection_comp_proj {k : Type u} [Field k] [PerfectField k] {p : ℕ}
    [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup k p h) :
    (etaleBTSection G).comp (etaleBTProj G) = BarsottiTateHom.id (etaleBT G) :=
  BarsottiTateHom.ext fun n ↦ etaleSection_comp_etaleProj (G.level n)

/-- Uniqueness of the splitting section `G^{et} ⟶ G` over any perfect field `k`. -/
theorem etaleBTSection_unique {k : Type u} [Field k] [PerfectField k] {p : ℕ} [Fact p.Prime]
    {h : ℕ} (G : BarsottiTateGroup k p h) (s : BarsottiTateHom (etaleBT G) G)
    (hs : s.comp (etaleBTProj G) = BarsottiTateHom.id (etaleBT G)) : s = etaleBTSection G :=
  BarsottiTateHom.ext fun n ↦ etaleSection_unique (G.level n) (s.app n) (congrArg (·.app n) hs)

/-- Canonical product decomposition `G^0 × G^{et} ≅ G` of any Barsotti-Tate group `G` over a
perfect field `k`. -/
noncomputable def connectedEtaleBTSplitIso {k : Type u} [Field k] [PerfectField k] {p : ℕ}
    [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup k p h) :
    BarsottiTateIso ((connectedBT G).prod (etaleBT G)) G where
  hom :=
    { app := fun n ↦ (connectedEtaleSplitIso (G.level n)).hom
      comm_incl := fun n ↦ (connectedEtaleSplitIso_naturality (G.incl n)).symm }
  inv :=
    { app := fun n ↦ (connectedEtaleSplitIso (G.level n)).inv
      comm_incl := fun n ↦ by
        change (connectedEtaleSplitIso (G.level n)).inv ≫
            prodMap (connectedMap (G.incl n)) (etaleMap (G.incl n)) =
          G.incl n ≫ (connectedEtaleSplitIso (G.level (n + 1))).inv
        apply (cancel_epi (connectedEtaleSplitIso (G.level n)).hom).mp
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
          ← connectedEtaleSplitIso_naturality (G.incl n), Category.assoc, Iso.hom_inv_id,
          Category.comp_id] }
  hom_inv_id := BarsottiTateHom.ext fun n ↦ (connectedEtaleSplitIso (G.level n)).hom_inv_id
  inv_hom_id := BarsottiTateHom.ext fun n ↦ (connectedEtaleSplitIso (G.level n)).inv_hom_id

end ExactnessAndConnectedEtaleBT

end PaperLib.BarsottiTate
