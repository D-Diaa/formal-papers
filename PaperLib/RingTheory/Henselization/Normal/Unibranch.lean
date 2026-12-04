module

public import TauCeti.RingTheory.Henselization.Local
public import TauCeti.RingTheory.LocalRing.Unibranch

import PaperLib.RingTheory.Henselization.Normal.Basic
import PaperLib.RingTheory.Henselization.Reduced
import TauCeti.RingTheory.Henselization.IndEtale
import TauCeti.RingTheory.Henselization.Integral
import TauCeti.RingTheory.Henselization.Radical

/-!
# Raynaud's Unibranch Criterion for Local Henselizations

For any commutative local ring `R` without Noetherian hypotheses, this module establishes the
invariance of `IsLocalRing.IsUnibranch` under ring isomorphism and reduction modulo the nilradical,
proves Raynaud's characterization of unibranch local rings via the reduction of the local
henselization, and deduces unibranchness for Henselian local rings with integral reduction:

1. **Reduction functoriality and invariance**: Any ring equivalence `e : A ≃+* B` induces a
   canonical ring equivalence
   `RingEquiv.quotientNilradical e : A ⧸ nilradical A ≃+* B ⧸ nilradical B`.
   Consequently, `IsLocalRing.IsUnibranch` is invariant under ring isomorphism
   (`IsLocalRing.isUnibranch_congr`) and under passing to the reduced quotient
   (`IsLocalRing.isUnibranch_quotient_nilradical_iff`).
2. **Raynaud's unibranch criterion**: A local ring `R` is unibranch (`IsLocalRing.IsUnibranch R`)
   if and only if the reduction
   `algebra (IsLocalRing.maximalIdeal R) ⧸ nilradical (algebra (IsLocalRing.maximalIdeal R))` of
   its local henselization is an integral domain
   (`TauCeti.Henselization.isUnibranch_iff_isDomain_quotient_nilradical`), and for reduced local
   rings `R` if and only if `algebra (IsLocalRing.maximalIdeal R)` is an integral domain
   (`TauCeti.Henselization.isUnibranch_iff_isDomain_of_isReduced`). In particular, local
   henselization preserves and reflects unibranchness
   (`TauCeti.Henselization.isUnibranch_maximalIdeal_iff`), and every Henselian local ring whose
   reduction is a domain is unibranch
   (`IsLocalRing.IsUnibranch.of_henselianLocalRing_of_isDomain_quotient_nilradical`,
   `IsLocalRing.IsUnibranch.of_henselianLocalRing`).

## Main declarations

- `RingEquiv.quotientNilradical`, `RingEquiv.quotientNilradical_def`,
  `RingEquiv.quotientNilradical_apply_mk`, `RingEquiv.quotientNilradical_symm_apply_mk`: ring
  equivalence induced on reduced quotients `A ⧸ nilradical A ≃+* B ⧸ nilradical B` by a ring
  equivalence `A ≃+* B`.
- `IsLocalRing.isUnibranch_congr`, `IsLocalRing.isUnibranch_quotient_nilradical_iff`:
  isomorphism and nilradical-reduction invariance of `IsLocalRing.IsUnibranch`.
- `TauCeti.Henselization.isUnibranch_iff_isDomain_quotient_nilradical`,
  `TauCeti.Henselization.isUnibranch_iff_isDomain_of_isReduced`,
  `TauCeti.Henselization.isUnibranch_maximalIdeal_iff`,
  `IsLocalRing.IsUnibranch.of_henselianLocalRing_of_isDomain_quotient_nilradical`,
  `IsLocalRing.IsUnibranch.of_henselianLocalRing`: Raynaud's unibranch characterization and
  invariance under local henselization.
-/

public section

open Polynomial
open scoped TensorProduct nonZeroDivisors

universe u

/-- The ring equivalence `A ⧸ nilradical A ≃+* B ⧸ nilradical B` induced on reduced quotients by a
ring equivalence `e : A ≃+* B`. -/
noncomputable def RingEquiv.quotientNilradical {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : A ⧸ nilradical A ≃+* B ⧸ nilradical B :=
  Ideal.quotientEquiv (nilradical A) (nilradical B) e <| by
    ext y
    constructor
    · intro hy
      rw [← e.apply_symm_apply y]
      exact Ideal.mem_map_of_mem e.toRingHom
        (mem_nilradical.mpr ((mem_nilradical.mp hy).map e.symm.toRingHom))
    · intro hy
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
      exact mem_nilradical.mpr ((mem_nilradical.mp hx).map e.toRingHom)

/-- Explicit description of `RingEquiv.quotientNilradical` via `Ideal.quotientEquiv`. -/
theorem RingEquiv.quotientNilradical_def {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) :
    e.quotientNilradical = Ideal.quotientEquiv (nilradical A) (nilradical B) e (by
      ext y
      constructor
      · intro hy
        rw [← e.apply_symm_apply y]
        exact Ideal.mem_map_of_mem e.toRingHom
          (mem_nilradical.mpr ((mem_nilradical.mp hy).map e.symm.toRingHom))
      · intro hy
        obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
        exact mem_nilradical.mpr ((mem_nilradical.mp hx).map e.toRingHom)) := by
  rfl

/-- `RingEquiv.quotientNilradical` maps the class of `a : A` modulo `nilradical A` to the class of
`e a` modulo `nilradical B`. -/
@[simp, grind =]
theorem RingEquiv.quotientNilradical_apply_mk {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    e.quotientNilradical (Ideal.Quotient.mk (nilradical A) a) =
      Ideal.Quotient.mk (nilradical B) (e a) := by
  rfl

/-- The inverse of `RingEquiv.quotientNilradical` maps the class of `b : B` modulo `nilradical B`
to the class of `e.symm b` modulo `nilradical A`. -/
@[simp, grind =]
theorem RingEquiv.quotientNilradical_symm_apply_mk {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (b : B) :
    e.quotientNilradical.symm (Ideal.Quotient.mk (nilradical B) b) =
      Ideal.Quotient.mk (nilradical A) (e.symm b) := by
  rfl

namespace IsLocalRing

private theorem isIntegral_ringEquivOfRingEquiv {U V : Type*} [CommRing U] [CommRing V]
    (g : U ≃+* V) {z : FractionRing U} (hz : IsIntegral U z) :
    IsIntegral V
      (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing U) (L := FractionRing V) g z) := by
  obtain ⟨P, hPm, hPz⟩ := hz
  refine ⟨P.map g.toRingHom, hPm.map g.toRingHom, ?_⟩
  let ψ : FractionRing U →+* FractionRing V :=
    (IsFractionRing.ringEquivOfRingEquiv
      (K := FractionRing U) (L := FractionRing V) g).toRingHom
  rw [eval₂_map]
  have hcomp :
      (algebraMap V (FractionRing V)).comp g.toRingHom =
        ψ.comp (algebraMap U (FractionRing U)) := by
    ext u
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K := FractionRing U) (L := FractionRing V) g u).symm
  rw [hcomp]
  change eval₂ (ψ.comp (algebraMap U (FractionRing U))) (ψ z) P = 0
  rw [← hom_eval₂, show eval₂ (algebraMap U (FractionRing U)) z P = 0 from hPz, map_zero]

private theorem isUnibranch_of_ringEquiv {A : Type*} {B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (hA : IsUnibranch A) : IsUnibranch B := by
  let fRed : A ⧸ nilradical A ≃+* B ⧸ nilradical B := f.quotientNilradical
  have : IsDomain (A ⧸ nilradical A) := hA.isDomain
  have : IsLocalRing (integralClosure (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A))) :=
    hA.isLocalRing
  have hDomB : IsDomain (B ⧸ nilradical B) := fRed.symm.toMulEquiv.isDomain _
  let fFrac : FractionRing (A ⧸ nilradical A) ≃+* FractionRing (B ⧸ nilradical B) :=
    IsFractionRing.ringEquivOfRingEquiv
      (K := FractionRing (A ⧸ nilradical A)) (L := FractionRing (B ⧸ nilradical B)) fRed
  let fInt :
      integralClosure (A ⧸ nilradical A) (FractionRing (A ⧸ nilradical A)) ≃+*
        integralClosure (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B)) :=
    { toFun z := ⟨fFrac z.1, isIntegral_ringEquivOfRingEquiv fRed z.2⟩
      invFun w := ⟨fFrac.symm w.1, isIntegral_ringEquivOfRingEquiv fRed.symm w.2⟩
      left_inv z := Subtype.ext (fFrac.symm_apply_apply z.1)
      right_inv w := Subtype.ext (fFrac.apply_symm_apply w.1)
      map_mul' z₁ z₂ := Subtype.ext (map_mul fFrac z₁.1 z₂.1)
      map_add' z₁ z₂ := Subtype.ext (map_add fFrac z₁.1 z₂.1) }
  exact ⟨hDomB, fInt.isLocalRing⟩

/-- Being unibranch is invariant under ring isomorphism. -/
theorem isUnibranch_congr {A : Type*} {B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsUnibranch A ↔ IsUnibranch B :=
  ⟨isUnibranch_of_ringEquiv e, isUnibranch_of_ringEquiv e.symm⟩

/-- A commutative ring `A` is unibranch if and only if its reduction `A ⧸ nilradical A` is
unibranch. -/
@[simp]
theorem isUnibranch_quotient_nilradical_iff (A : Type*) [CommRing A] :
    IsUnibranch (A ⧸ nilradical A) ↔ IsUnibranch A := by
  let B := A ⧸ nilradical A
  have hRed : IsReduced B := ⟨fun x ⟨n, hn⟩ ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hn
    obtain ⟨m, hm⟩ := hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_nilradical.mpr ⟨n * m, by rw [pow_mul]; exact hm⟩)⟩
  have hnilB : nilradical B = ⊥ := nilradical_eq_zero B
  let eB : B ≃+* B ⧸ nilradical B :=
    (RingEquiv.quotientBot B).symm.trans (Ideal.quotEquivOfEq hnilB.symm)
  constructor
  · intro hB
    have hDomB' : IsDomain (B ⧸ nilradical B) := hB.isDomain
    have hDomB : IsDomain B := eB.toMulEquiv.isDomain _
    exact ⟨hDomB, (isUnibranch_iff_isLocalRing_integralClosure (A := B)).mp hB⟩
  · intro hA
    have hDomB : IsDomain B := hA.isDomain
    exact (isUnibranch_iff_isLocalRing_integralClosure (A := B)).mpr hA.isLocalRing

end IsLocalRing

namespace TauCeti.Henselization

section Unibranch

private theorem exists_idempotent_quotient_of_ne {R R' : Type*} [CommRing R] [IsLocalRing R]
    [CommRing R'] [Algebra R R'] [Algebra.IsIntegral R R']
    {m₁ m₂ : Ideal R'} [hm₁ : m₁.IsMaximal] [hm₂ : m₂.IsMaximal] (hne : m₁ ≠ m₂) :
    ∃ e : R' ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R R'),
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  let m := IsLocalRing.maximalIdeal R
  let J := m.map (algebraMap R R')
  have hJm₁ : J ≤ m₁ := Ideal.map_le_iff_le_comap.mpr
    (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) m₁)).ge
  have hJm₂ : J ≤ m₂ := Ideal.map_le_iff_le_comap.mpr
    (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) m₂)).ge
  have hnot_le : ¬ m₁ ≤ m₂ := fun hle ↦ hne (hm₁.eq_of_le hm₂.ne_top hle)
  obtain ⟨z, hzm₁, hzm₂⟩ := Set.not_subset.mp hnot_le
  let k := R ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  let Rbar := R' ⧸ J
  let _ : Algebra k Rbar := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower R k Rbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let zbar : Rbar := Ideal.Quotient.mk J z
  have hz_int : IsIntegral k zbar :=
    ((Algebra.IsIntegral.isIntegral (R := R) z).map
      (IsScalarTower.toAlgHom R R' Rbar)).tower_top
  let C : Subalgebra k Rbar := Algebra.adjoin k {zbar}
  have : Module.Finite k C := Algebra.finite_adjoin_simple_of_isIntegral hz_int
  have : IsArtinianRing C := IsArtinianRing.of_finite k C
  have : m₁.IsPrime := hm₁.isPrime
  have : m₂.IsPrime := hm₂.isPrime
  let f₁ : C →+* R' ⧸ m₁ := (Ideal.Quotient.factor hJm₁).comp C.val.toRingHom
  let f₂ : C →+* R' ⧸ m₂ := (Ideal.Quotient.factor hJm₂).comp C.val.toRingHom
  let q₁ : Ideal C := RingHom.ker f₁
  let q₂ : Ideal C := RingHom.ker f₂
  have hq₁Prime : q₁.IsPrime := RingHom.ker_isPrime f₁
  have hq₂Prime : q₂.IsPrime := RingHom.ker_isPrime f₂
  let zC : C := ⟨zbar, Algebra.self_mem_adjoin_singleton k zbar⟩
  have hz_q₁ : zC ∈ q₁ := by
    rw [RingHom.mem_ker]
    simpa [f₁, zC, zbar] using Ideal.Quotient.eq_zero_iff_mem.mpr hzm₁
  have hz_not_q₂ : zC ∉ q₂ := by
    rw [RingHom.mem_ker]
    simpa [f₂, zC, zbar, Ideal.Quotient.eq_zero_iff_mem] using hzm₂
  have hq_ne : q₁ ≠ q₂ := fun heq ↦ hz_not_q₂ (heq ▸ hz_q₁)
  have hq₁Max : q₁.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q₁
  have hq₂Max : q₂.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q₂
  have : Nontrivial C :=
    ⟨⟨1, 0, fun h10 ↦ hq₁Prime.ne_top ((Ideal.eq_top_iff_one q₁).mpr (h10.symm ▸ q₁.zero_mem))⟩⟩
  have hnotLocC : ¬ IsLocalRing C := fun hLocC ↦ by
    have := hLocC
    exact hq_ne
      ((IsLocalRing.eq_maximalIdeal hq₁Max).trans (IsLocalRing.eq_maximalIdeal hq₂Max).symm)
  have hex : ∃ e₀ : C, IsIdempotentElem e₀ ∧ e₀ ≠ 0 ∧ e₀ ≠ 1 := by
    by_contra hall
    refine hnotLocC (TauCeti.IsArtinianRing.isLocalRing_of_forall_isIdempotentElem fun e he ↦ ?_)
    exact Classical.or_iff_not_imp_left.mpr fun he0 ↦ by_contra fun he1 ↦ hall ⟨e, he, he0, he1⟩
  obtain ⟨e₀, he₀_idem, he₀_ne0, he₀_ne1⟩ := hex
  exact ⟨e₀.1, he₀_idem.map C.val.toRingHom,
    fun h0 ↦ he₀_ne0 (Subtype.ext h0), fun h1 ↦ he₀_ne1 (Subtype.ext h1)⟩

private theorem isDomain_tensor_of_injective {R H A B : Type*} [CommRing R]
    [CommRing H] [Algebra R H] [Module.Flat R H]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [IsDomain (H ⊗[R] B)]
    (f : A →ₐ[R] B) (hf : Function.Injective f) :
    IsDomain (H ⊗[R] A) := by
  let φ : H ⊗[R] A →+* H ⊗[R] B := (Algebra.TensorProduct.map (.id R H) f).toRingHom
  have hlin : (Algebra.TensorProduct.map (.id R H) f).toLinearMap =
      LinearMap.lTensor H f.toLinearMap := by
    apply TensorProduct.ext'
    intro h a
    rfl
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h1 : (Algebra.TensorProduct.map (.id R H) f).toLinearMap x =
        (Algebra.TensorProduct.map (.id R H) f).toLinearMap y := hxy
    rw [hlin] at h1
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := H) f.toLinearMap hf h1
  exact Function.Injective.isDomain φ hφ

private theorem isUnibranch_iff_isDomain_of_isDomain (R : Type u) [CommRing R] [IsLocalRing R]
    [IsDomain R] :
    IsLocalRing.IsUnibranch R ↔ IsDomain (algebra (IsLocalRing.maximalIdeal R)) := by
  rw [IsLocalRing.isUnibranch_iff_isLocalRing_integralClosure]
  let m := IsLocalRing.maximalIdeal R
  let H := algebra m
  let K := FractionRing R
  let R' := integralClosure R K
  let _ : Algebra R' (H ⊗[R] R') := Algebra.TensorProduct.rightAlgebra
  have hIC_R' : IsIntegrallyClosed R' :=
    IsIntegrallyClosed.of_isIntegrallyClosedIn R' K
  constructor
  · intro hLocR'
    let m' := IsLocalRing.maximalIdeal R'
    have hDomH' : IsDomain (algebra m') := isDomain_maximalIdeal (R := R')
    have hrad : (m.map (algebraMap R R')).radical = m'.radical := by
      apply le_antisymm
      · refine Ideal.radical_mono (Ideal.map_le_iff_le_comap.mpr ?_)
        exact (IsLocalRing.eq_maximalIdeal
          (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) m')).ge
      · rw [Ideal.radical_eq_sInf m', Ideal.radical_eq_sInf (m.map (algebraMap R R'))]
        refine le_sInf fun P ⟨hPm, hPprime⟩ ↦ ?_
        have : P.IsPrime := hPprime
        have hmle : m ≤ P.under R := Ideal.map_le_iff_le_comap.mp hPm
        have hPunder_ne_top : P.under R ≠ ⊤ :=
          (Ideal.comap_isPrime (algebraMap R R') P).ne_top
        have hPunder_eq : P.under R = m :=
          ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hPunder_ne_top hmle).symm
        have hPmax : P.IsMaximal :=
          Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) P
            (by rw [hPunder_eq]; exact IsLocalRing.maximalIdeal.isMaximal R)
        have hPeq : P = m' := IsLocalRing.eq_maximalIdeal hPmax
        exact sInf_le ⟨hPeq.ge, hPprime⟩
    let eTensor : H ⊗[R] R' ≃+* algebra m' :=
      (integralBaseChangeEquiv m R').toRingEquiv.trans (algEquivOfRadicalEq hrad).toRingEquiv
    have hDomTensor : IsDomain (H ⊗[R] R') := eTensor.toMulEquiv.isDomain _
    have hinjRR' : Function.Injective (algebraMap R R') := fun x y hxy ↦
      IsFractionRing.injective R K (congrArg Subtype.val hxy)
    have hinjLin : Function.Injective (LinearMap.lTensor H (Algebra.linearMap R R')) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := H) (Algebra.linearMap R R') hinjRR'
    have hinjLeft :
        Function.Injective (Algebra.TensorProduct.includeLeftRingHom : H →+* H ⊗[R] R') := by
      intro x y hxy
      have h1 : LinearMap.lTensor H (Algebra.linearMap R R') ((TensorProduct.rid R H).symm x) =
          LinearMap.lTensor H (Algebra.linearMap R R') ((TensorProduct.rid R H).symm y) := by
        simpa [TensorProduct.rid_symm_apply] using hxy
      exact (TensorProduct.rid R H).symm.injective (hinjLin h1)
    exact hinjLeft.isDomain _
  · intro hDomH
    obtain ⟨m₁, hm₁⟩ := Ideal.exists_maximal R'
    refine IsLocalRing.of_unique_max_ideal ⟨m₁, hm₁, fun m₂ hm₂ ↦ ?_⟩
    by_contra hne
    let J := m.map (algebraMap R R')
    have : m₁.IsMaximal := hm₁
    have : m₂.IsMaximal := hm₂
    obtain ⟨ebar, hebar_idem, he₀_ne_zero, he₀_ne_one⟩ :=
      exists_idempotent_quotient_of_ne (R := R) (m₁ := m₁) (m₂ := m₂) (Ne.symm hne)
    let eRes : R' ⧸ J ≃+* algebra J ⧸ extended J :=
      RingEquiv.ofBijective (reducedMap J (algebra J)) (quotient_bijective J)
    have ht_idem : IsIdempotentElem (eRes ebar) := hebar_idem.map eRes.toRingHom
    obtain ⟨eJ, ⟨heJ_idem, heJ_mk⟩, -⟩ :=
      TauCeti.HenselianRing.existsUnique_isIdempotentElem_mk_eq (extended J) ht_idem
    have heJ_ne_zero : eJ ≠ 0 := fun h0 ↦ he₀_ne_zero <| eRes.injective <| by
      rw [← heJ_mk, h0, map_zero, map_zero]
    have heJ_ne_one : eJ ≠ 1 := fun h1 ↦ he₀_ne_one <| eRes.injective <| by
      rw [← heJ_mk, h1, map_one, map_one]
    let eB : H ⊗[R] R' := (integralBaseChangeEquiv m R').symm eJ
    have heB_idem : IsIdempotentElem eB :=
      heJ_idem.map (integralBaseChangeEquiv m R').symm.toRingHom
    have heB_ne_zero : eB ≠ 0 := fun h0 ↦ heJ_ne_zero <|
      (integralBaseChangeEquiv m R').symm.injective (by rwa [map_zero])
    have heB_ne_one : eB ≠ 1 := fun h1 ↦ heJ_ne_one <|
      (integralBaseChangeEquiv m R').symm.injective (by rwa [map_one])
    have : Module.FaithfullyFlat R H := Module.FaithfullyFlat.of_flat_of_isLocalHom
    let MH : Submonoid H := Algebra.algebraMapSubmonoid H R⁰
    have hMH_le : MH ≤ H⁰ := by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero <|
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R H)).mpr
          (nonZeroDivisors.ne_zero hr)
    have : IsLocalization MH (H ⊗[R] K) := IsLocalization.tensor (S := H) K R⁰
    have hDomHK : IsDomain (H ⊗[R] K) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (H ⊗[R] K) hMH_le
    have hDomHR' : IsDomain (H ⊗[R] R') :=
      isDomain_tensor_of_injective (H := H) R'.val Subtype.val_injective
    have hmul0 : eB * (1 - eB) = 0 := by
      rw [mul_sub, mul_one, heB_idem.eq, sub_self]
    rcases mul_eq_zero.mp hmul0 with h0 | h1
    · exact heB_ne_zero h0
    · exact heB_ne_one (sub_eq_zero.mp h1).symm

/-- **Raynaud's unibranch characterization via henselization** (Stacks Tag 0CB4): a local ring `R`
(without Noetherian assumptions) is unibranch if and only if the reduction
`algebra (IsLocalRing.maximalIdeal R) ⧸ nilradical (algebra (IsLocalRing.maximalIdeal R))` of its
local henselization is an integral domain. -/
theorem isUnibranch_iff_isDomain_quotient_nilradical (R : Type u) [CommRing R] [IsLocalRing R] :
    IsLocalRing.IsUnibranch R ↔
      IsDomain
        (algebra (IsLocalRing.maximalIdeal R) ⧸
          nilradical (algebra (IsLocalRing.maximalIdeal R))) := by
  let m := IsLocalRing.maximalIdeal R
  let Rred := R ⧸ nilradical R
  have : Nontrivial Rred := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    obtain ⟨n, hn⟩ := mem_nilradical.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ nilradical R)
    exact one_ne_zero (by rwa [one_pow] at hn)
  have : IsLocalRing Rred :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective
  have hmRed : m.map (Ideal.Quotient.mk (nilradical R)) = IsLocalRing.maximalIdeal Rred :=
    IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (nilradical R))
      Ideal.Quotient.mk_surjective
  let eRed : algebra m ⧸ nilradical (algebra m) ≃+* algebra (IsLocalRing.maximalIdeal Rred) :=
    (reductionEquiv m).trans
      (algEquivOfRadicalEq (congrArg Ideal.radical hmRed)).toRingEquiv
  rw [← IsLocalRing.isUnibranch_quotient_nilradical_iff R]
  constructor
  · intro hUni
    have hDomRred : IsDomain Rred :=
      ((IsLocalRing.isUnibranch_quotient_nilradical_iff R).mp hUni).isDomain
    have hDomAlg : IsDomain (algebra (IsLocalRing.maximalIdeal Rred)) :=
      (isUnibranch_iff_isDomain_of_isDomain Rred).mp hUni
    exact eRed.toMulEquiv.isDomain _
  · intro hDomQuot
    have hDomAlg : IsDomain (algebra (IsLocalRing.maximalIdeal Rred)) :=
      eRed.symm.toMulEquiv.isDomain _
    have : Module.FaithfullyFlat Rred (algebra (IsLocalRing.maximalIdeal Rred)) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hDomRred : IsDomain Rred :=
      IsDomain.of_faithfulSMul Rred (algebra (IsLocalRing.maximalIdeal Rred))
    exact (isUnibranch_iff_isDomain_of_isDomain Rred).mpr hDomAlg

/-- For a reduced local ring `R` (without Noetherian assumptions), `R` is unibranch if and only if
its local henselization `algebra (IsLocalRing.maximalIdeal R)` is an integral domain. -/
theorem isUnibranch_iff_isDomain_of_isReduced (R : Type u) [CommRing R] [IsLocalRing R]
    [IsReduced R] :
    IsLocalRing.IsUnibranch R ↔ IsDomain (algebra (IsLocalRing.maximalIdeal R)) := by
  let H := algebra (IsLocalRing.maximalIdeal R)
  have hnil : nilradical H = ⊥ := nilradical_eq_zero H
  let eH : H ≃+* H ⧸ nilradical H :=
    (RingEquiv.quotientBot H).symm.trans (Ideal.quotEquivOfEq hnil.symm)
  rw [isUnibranch_iff_isDomain_quotient_nilradical R]
  exact ⟨fun _ ↦ eH.toMulEquiv.isDomain _, fun _ ↦ eH.symm.toMulEquiv.isDomain _⟩

/-- The local henselization of a local ring `R` is unibranch if and only if `R` is unibranch. -/
@[simp]
theorem isUnibranch_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R] :
    IsLocalRing.IsUnibranch (algebra (IsLocalRing.maximalIdeal R)) ↔
      IsLocalRing.IsUnibranch R := by
  let H := algebra (IsLocalRing.maximalIdeal R)
  let eHHred :=
    RingEquiv.quotientNilradical (algEquivOfHenselianRing (IsLocalRing.maximalIdeal H)).toRingEquiv
  rw [isUnibranch_iff_isDomain_quotient_nilradical H,
    isUnibranch_iff_isDomain_quotient_nilradical R]
  exact ⟨fun _ ↦ eHHred.symm.toMulEquiv.isDomain _, fun _ ↦ eHHred.toMulEquiv.isDomain _⟩

end Unibranch

end TauCeti.Henselization

namespace IsLocalRing

/-- Every Henselian local ring whose reduction `R ⧸ nilradical R` is an integral domain is
unibranch. -/
theorem IsUnibranch.of_henselianLocalRing_of_isDomain_quotient_nilradical
    (R : Type u) [CommRing R] [HenselianLocalRing R] [IsDomain (R ⧸ nilradical R)] :
    IsUnibranch R := by
  let ered := RingEquiv.quotientNilradical
    (TauCeti.Henselization.algEquivOfHenselianRing (maximalIdeal R)).toRingEquiv
  have : IsDomain
      (TauCeti.Henselization.algebra (maximalIdeal R) ⧸
        nilradical (TauCeti.Henselization.algebra (maximalIdeal R))) :=
    ered.toMulEquiv.isDomain _
  exact (TauCeti.Henselization.isUnibranch_iff_isDomain_quotient_nilradical R).mpr inferInstance

/-- Every Henselian local integral domain is unibranch. -/
theorem IsUnibranch.of_henselianLocalRing (R : Type u) [CommRing R] [HenselianLocalRing R]
    [IsDomain R] : IsUnibranch R := by
  let e : TauCeti.Henselization.algebra (maximalIdeal R) ≃ₐ[R] R :=
    TauCeti.Henselization.algEquivOfHenselianRing (maximalIdeal R)
  have : IsDomain (TauCeti.Henselization.algebra (maximalIdeal R)) :=
    e.toRingEquiv.toMulEquiv.isDomain _
  exact (TauCeti.Henselization.isUnibranch_iff_isDomain_of_isReduced R).mpr inferInstance

end IsLocalRing
