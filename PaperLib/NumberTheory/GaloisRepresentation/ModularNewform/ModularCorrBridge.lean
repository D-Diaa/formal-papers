module

public import Mathlib.RingTheory.Localization.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

/-!
# Prime-to-`ℓ` Coefficient Ring, Abundant Rational Places, and `CorrZero` Transfer

This module supplies the algebraic and function-field bridges connecting Castelnuovo Frobenius
scalarization (`CastelnuovoSemisimplicity`) to the Coleman–Edixhoven correspondence framework
(`ColemanEdixhovenSemisimplicity`) under standard Lean axioms:

1. **Prime-to-`ℓ` localized coefficient ring (`CoeffRingAtPrime f ℓ`)**: localization of the
   integer ring `𝓞 (TauCeti.CoefficientField f)` inverting all natural numbers not divisible by `ℓ`,
   unconditionally discharging all three ring hypotheses of
   `coleman_edixhoven_weight_two_of_corrZero_frobenius_rel`.
2. **Abundant degree-one places (`exists_finset_degree_one_places_ge`)**: over any algebraically
   closed field `k`, every algebraic function field `F / k` has infinitely many degree-one places,
   unconditionally yielding reduced nonspecial divisors of degree `genus k F` disjoint from any
   prescribed finite set.
3. **Correspondence-ring transfer (`geomEndToColemanCorrZero`,
   `castelnuovoToColemanCorrZero_frobenius_rel`)**: under the canonical isomorphism
   `GeomPicZero ≃+ PicZero`, the relative Verschiebung endomorphism `relVerschiebungEnd` agrees
   unconditionally with `(frobeniusCorr ℓ F).toEnd K` (via `frobeniusCorr_pow_cusp_diff` at
   `s = 1`), transferring `ξ * Frob^s = ℓ^{s/2} • ξ` across the `CastelnuovoCorrespondence` and
   `ColemanEdixhovenSemisimplicity` correspondence interfaces.

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open AlgebraicGeometry CategoryTheory HeckeRing.GL2 IsDedekindDomain
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open scoped BigOperators IntermediateField NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback

universe u v

/-! ### 1. Prime-to-`ℓ` Localized Coefficient Ring -/

section PrimeToLocalizedCoeffRing

/-- Multiplicative submonoid of natural numbers not divisible by a prime `ℓ` inside a commutative
semiring `A`. -/
@[expose]
def primeToNatSubmonoid (A : Type*) [CommSemiring A] (ℓ : ℕ) (hℓ : ℓ.Prime) : Submonoid A where
  carrier := {x : A | ∃ u : ℕ, ¬ ℓ ∣ u ∧ (u : A) = x}
  one_mem' := ⟨1, hℓ.not_dvd_one, Nat.cast_one⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, fun hd ↦ (hℓ.dvd_mul.mp hd).elim hu hv, Nat.cast_mul u v⟩

theorem mem_primeToNatSubmonoid_iff {A : Type*} [CommSemiring A] {ℓ : ℕ} (hℓ : ℓ.Prime) {x : A} :
    x ∈ primeToNatSubmonoid A ℓ hℓ ↔ ∃ u : ℕ, ¬ ℓ ∣ u ∧ (u : A) = x :=
  Iff.rfl

/-- Prime-to-`ℓ` localization of the ring of integers `𝓞 (TauCeti.CoefficientField f)` of a
weight-`2` normalized newform `f`, inverting all natural numbers not divisible by `ℓ`. -/
abbrev CoeffRingAtPrime {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ)
    [Fact ℓ.Prime] : Type :=
  Localization (primeToNatSubmonoid (𝓞 (TauCeti.CoefficientField f)) ℓ Fact.out)

/-- Canonical ring homomorphism `CoeffRingAtPrime f ℓ →+* TauCeti.CoefficientField f` extending
the inclusion `𝓞 (TauCeti.CoefficientField f) →+* TauCeti.CoefficientField f`. -/
noncomputable def coeffRingAtPrimeHom {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ)
    [Fact ℓ.Prime] : CoeffRingAtPrime f ℓ →+* TauCeti.CoefficientField f :=
  IsLocalization.lift (M := primeToNatSubmonoid (𝓞 (TauCeti.CoefficientField f)) ℓ Fact.out)
    (g := algebraMap (𝓞 (TauCeti.CoefficientField f)) (TauCeti.CoefficientField f))
    fun ⟨s, u, hu, hs⟩ ↦ by
      have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ dvd_zero ℓ)
      have hval : algebraMap (𝓞 (TauCeti.CoefficientField f)) (TauCeti.CoefficientField f) s =
          (u : TauCeti.CoefficientField f) := by
        rw [← hs, map_natCast]
      rw [hval]
      exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hu0)

@[simp]
theorem coeffRingAtPrimeHom_algebraMap {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ : ℕ) [Fact ℓ.Prime] (x : 𝓞 (TauCeti.CoefficientField f)) :
    coeffRingAtPrimeHom f ℓ (algebraMap (𝓞 (TauCeti.CoefficientField f))
      (CoeffRingAtPrime f ℓ) x) = (x : TauCeti.CoefficientField f) :=
  IsLocalization.lift_eq _ x

/-- Every prime `q ≠ ℓ` is a unit in `CoeffRingAtPrime f ℓ`. -/
theorem isUnit_natCast_coeffRingAtPrime {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ : ℕ) [Fact ℓ.Prime] {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ) :
    IsUnit (q : CoeffRingAtPrime f ℓ) := by
  have hℓ : ℓ.Prime := Fact.out
  have hndvd : ¬ ℓ ∣ q := fun hd ↦ hqℓ ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hd).symm
  let qSub : primeToNatSubmonoid (𝓞 (TauCeti.CoefficientField f)) ℓ hℓ :=
    ⟨(q : 𝓞 (TauCeti.CoefficientField f)), q, hndvd, rfl⟩
  simpa only [qSub, map_natCast] using IsLocalization.map_units (CoeffRingAtPrime f ℓ) qSub

/-- Every element of `CoeffRingAtPrime f ℓ` becomes integral over `ℤ` after clearing a natural
number denominator not divisible by `ℓ`. -/
theorem exists_not_dvd_mul_isIntegral_coeffRingAtPrime {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) [Fact ℓ.Prime] (d : CoeffRingAtPrime f ℓ) :
    ∃ u : ℕ, ¬ ℓ ∣ u ∧
      IsIntegral ℤ ((u : TauCeti.CoefficientField f) * coeffRingAtPrimeHom f ℓ d) := by
  obtain ⟨⟨a, ⟨s, u, hu, hs⟩⟩, hsd⟩ :=
    IsLocalization.surj (primeToNatSubmonoid (𝓞 (TauCeti.CoefficientField f)) ℓ Fact.out) d
  refine ⟨u, hu, ?_⟩
  have hmap := congrArg (coeffRingAtPrimeHom f ℓ) hsd
  rw [map_mul, coeffRingAtPrimeHom_algebraMap, coeffRingAtPrimeHom_algebraMap] at hmap
  have hs_coe : (s : TauCeti.CoefficientField f) = (u : TauCeti.CoefficientField f) := by
    rw [← hs]; simp
  rw [mul_comm, ← hs_coe, hmap]
  exact a.2

/-- The canonical embedding `CoeffRingAtPrime f ℓ →+* TauCeti.CoefficientField f` is injective. -/
theorem coeffRingAtPrimeHom_injective {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (ℓ : ℕ) [Fact ℓ.Prime] : Function.Injective (coeffRingAtPrimeHom f ℓ) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro d hd
  obtain ⟨⟨a, sSub⟩, hsd⟩ :=
    IsLocalization.surj (primeToNatSubmonoid (𝓞 (TauCeti.CoefficientField f)) ℓ Fact.out) d
  have hmap := congrArg (coeffRingAtPrimeHom f ℓ) hsd
  rw [map_mul, hd, zero_mul, coeffRingAtPrimeHom_algebraMap] at hmap
  have ha0 : a = 0 := Subtype.ext hmap.symm
  dsimp only at hsd
  rw [ha0, map_zero] at hsd
  have hu_unit : IsUnit (algebraMap (𝓞 (TauCeti.CoefficientField f))
      (CoeffRingAtPrime f ℓ) sSub.1) :=
    IsLocalization.map_units (CoeffRingAtPrime f ℓ) sSub
  exact hu_unit.mul_left_eq_zero.mp hsd

end PrimeToLocalizedCoeffRing

/-! ### 2. Abundant Degree-One Places Over Algebraically Closed Fields & `CorrZero` Bridge -/

section DegreeOnePlacesAndCorrBridge

/-- Over an algebraically closed field `k`, every algebraic function field `F / k` admits a finite
set of degree-one places disjoint from any prescribed finite set `B` and of cardinality at least
any given `n : ℕ`. -/
theorem exists_finset_degree_one_places_disjoint_ge {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (B : Finset (Place k F)) (n : ℕ) :
    ∃ T_pts : Finset (Place k F),
      Disjoint T_pts B ∧ (∀ P ∈ T_pts, P.degree = 1) ∧ n ≤ T_pts.card := by
  have _ : Infinite (Place k F) := Place.infinite hF
  have hinf : ((Set.univ : Set (Place k F)) \ (B : Set (Place k F))).Infinite :=
    Set.infinite_univ.sdiff B.finite_toSet
  obtain ⟨T_pts, hTsub, hTcard⟩ := hinf.exists_subset_card_eq n
  refine ⟨T_pts, Finset.disjoint_left.mpr fun P hPT hPB ↦ (hTsub hPT).2 hPB,
    fun P _ ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, hTcard.ge⟩

/-- **Abundant Degree-One Places Over Algebraically Closed Fields**: for any algebraic function
field `F / k` over an algebraically closed field `k` and any `n : ℕ` (in particular
`2 * genus k F`), there exists `T_pts : Finset (Place k F)` with `∀ P ∈ T_pts, P.degree = 1` and
`n ≤ T_pts.card`. -/
theorem exists_finset_degree_one_places_ge {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (n : ℕ) :
    ∃ T_pts : Finset (Place k F), (∀ P ∈ T_pts, P.degree = 1) ∧ n ≤ T_pts.card := by
  obtain ⟨T_pts, _, hdeg, hcard⟩ := exists_finset_degree_one_places_disjoint_ge hF ∅ n
  exact ⟨T_pts, hdeg, hcard⟩

/-- Over an algebraically closed field `k`, every algebraic function field `F / k` admits a reduced
nonspecial divisor `WeilDivisor.ofFinset S` of degree `genus k F` disjoint from any prescribed
finite set `B`. -/
theorem exists_nonspecial_ofFinset_of_isAlgClosed {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (B : Finset (Place k F)) :
    ∃ S : Finset (Place k F),
      Disjoint S B ∧ S.card = genus k F ∧
      Divisor.degree (WeilDivisor.ofFinset S : Divisor k F) = genus k F ∧
      Divisor.dim (WeilDivisor.ofFinset S : Divisor k F) = 1 ∧
      Divisor.indexOfSpecialty (WeilDivisor.ofFinset S : Divisor k F) = 0 := by
  obtain ⟨T_pts, hdisj, hdeg, hcard⟩ :=
    exists_finset_degree_one_places_disjoint_ge hF B (2 * genus k F)
  obtain ⟨S, hST, hScard, hSdeg, hSdim, hSspec⟩ :=
    exists_ofFinset_degree_eq_genus_dim_eq_one hF isIntegrallyClosedIn_of_isAlgClosed hdeg hcard
  exact ⟨S, Finset.disjoint_of_subset_left hST hdisj, hScard, hSdeg, hSdim, hSspec⟩

/-- Canonical isomorphism `PicZero K E ≃+ (Divisor.degreeClass hE).ker` identifying the
`ColemanEdixhovenSemisimplicity` degree-zero Picard quotient with the TauCeti degree-zero divisor
class group. -/
noncomputable def picZeroEquivDegreeClassKer {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] (hE : IsFunctionField K E) :
    PicZero K E ≃+ (Divisor.degreeClass hE).ker :=
  let toFunHom : PicZero K E →+ (Divisor.degreeClass hE).ker :=
    QuotientAddGroup.lift _
      { toFun := fun D ↦ ⟨(Place.orderSystem hE).divisorClass D.1, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact D.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      (fun D hD ↦ Subtype.ext <| by
        have hzero : picZeroMk D.1 D.2 = 0 := (QuotientAddGroup.eq_zero_iff D).mpr hD
        obtain ⟨z, hz⟩ := (picZeroMk_eq_zero_iff hE D.2).mp hzero
        exact (Divisor.divisorClass_eq_zero_iff hE).mpr ⟨z, hz⟩)
  AddEquiv.ofBijective toFunHom
    ⟨(injective_iff_map_eq_zero toFunHom).mpr fun x hx ↦ by
        obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
        have hcls : (Place.orderSystem hE).divisorClass D = 0 := congrArg Subtype.val hx
        obtain ⟨z, hz⟩ := (Divisor.divisorClass_eq_zero_iff hE).mp hcls
        exact (picZeroMk_eq_zero_iff hE hD).mpr ⟨z, hz⟩,
      fun ⟨c, hc⟩ ↦ by
        obtain ⟨D, rfl⟩ := (Place.orderSystem hE).divisorClass_surjective c
        have hdeg : Divisor.degree D = 0 := by
          rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
        exact ⟨picZeroMk D hdeg, Subtype.ext rfl⟩⟩

@[simp]
theorem coe_picZeroEquivDegreeClassKer_picZeroMk {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] (hE : IsFunctionField K E) (D : Divisor K E) (hdeg : Divisor.degree D = 0) :
    (picZeroEquivDegreeClassKer hE (picZeroMk D hdeg) : (Place.orderSystem hE).ClassGroup) =
      (Place.orderSystem hE).divisorClass D := by
  rw [picZeroEquivDegreeClassKer]; rfl

/-- Package for indexing constant-field components of `ColemanEdixhovenSemisimplicity.CorrZero`. -/
private structure PerfectConstExt (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] where
  K : Type v
  instField : Field K
  instPerf : PerfectField K
  instAlg : Algebra k K
  instDom : IsDomain (K ⊗[k] F)

private noncomputable def mkSingletonCorrZero {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] (p₀ : PerfectConstExt k F)
    (f₀ : AddMonoid.End (let _ := p₀.instField; let _ := p₀.instAlg; let _ := p₀.instDom
      PicZero p₀.K (FractionRing (p₀.K ⊗[k] F)))) :
    ColemanEdixhovenSemisimplicity.CorrZero k F where
  toEnd K iF iP iA iD := by
    classical
    let p : PerfectConstExt k F := ⟨K, iF, iP, iA, iD⟩
    exact if h : p = p₀ then
      @Eq.rec (PerfectConstExt k F) p₀
        (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
          PicZero q.K (FractionRing (q.K ⊗[k] F))))
        f₀ p h.symm
    else 0

private theorem mkSingletonCorrZero_toEnd_self {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] {K₀ : Type v} [Field K₀] [PerfectField K₀] [Algebra k K₀]
    [IsDomain (K₀ ⊗[k] F)] (f₀ : AddMonoid.End (PicZero K₀ (FractionRing (K₀ ⊗[k] F)))) :
    (mkSingletonCorrZero ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance⟩ f₀).toEnd
      K₀ = f₀ := by
  classical
  dsimp only [mkSingletonCorrZero]
  simp

private theorem mkSingletonCorrZero_nsmul {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] (p₀ : PerfectConstExt k F)
    (f₀ : AddMonoid.End (let _ := p₀.instField; let _ := p₀.instAlg; let _ := p₀.instDom
      PicZero p₀.K (FractionRing (p₀.K ⊗[k] F)))) (n : ℕ) :
    mkSingletonCorrZero p₀ (n • f₀) = n • mkSingletonCorrZero p₀ f₀ := by
  classical
  have haux : ∀ p : PerfectConstExt k F,
      (if h : p = p₀ then
          @Eq.rec (PerfectConstExt k F) p₀
            (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
              PicZero q.K (FractionRing (q.K ⊗[k] F)))) (n • f₀) p h.symm
        else 0) =
      n • (if h : p = p₀ then
          @Eq.rec (PerfectConstExt k F) p₀
            (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
              PicZero q.K (FractionRing (q.K ⊗[k] F)))) f₀ p h.symm
        else 0) := fun p ↦ by
    by_cases h : p = p₀
    · subst h; simp
    · simp [h]
  apply ColemanEdixhovenSemisimplicity.CorrZero.ext
  funext K iF iP iA iD
  exact haux ⟨K, iF, iP, iA, iD⟩

private theorem mkSingletonCorrZero_mul_right {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] (p₀ : PerfectConstExt k F)
    (f₀ : AddMonoid.End (let _ := p₀.instField; let _ := p₀.instAlg; let _ := p₀.instDom
      PicZero p₀.K (FractionRing (p₀.K ⊗[k] F))))
    (C : ColemanEdixhovenSemisimplicity.CorrZero k F) :
    mkSingletonCorrZero p₀
      (f₀ * (@ColemanEdixhovenSemisimplicity.CorrZero.toEnd k F _ _ _ C
        p₀.K p₀.instField p₀.instPerf p₀.instAlg p₀.instDom)) =
      mkSingletonCorrZero p₀ f₀ * C := by
  classical
  have haux : ∀ p : PerfectConstExt k F,
      (if h : p = p₀ then
          @Eq.rec (PerfectConstExt k F) p₀
            (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
              PicZero q.K (FractionRing (q.K ⊗[k] F))))
            (f₀ * (@ColemanEdixhovenSemisimplicity.CorrZero.toEnd k F _ _ _ C
              p₀.K p₀.instField p₀.instPerf p₀.instAlg p₀.instDom)) p h.symm
        else 0) =
      (if h : p = p₀ then
          @Eq.rec (PerfectConstExt k F) p₀
            (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
              PicZero q.K (FractionRing (q.K ⊗[k] F)))) f₀ p h.symm
        else 0) *
      (@ColemanEdixhovenSemisimplicity.CorrZero.toEnd k F _ _ _ C
        p.K p.instField p.instPerf p.instAlg p.instDom) := fun p ↦ by
    by_cases h : p = p₀
    · subst h; simp
    · simp [h]
  apply ColemanEdixhovenSemisimplicity.CorrZero.ext
  funext K iF iP iA iD
  exact haux ⟨K, iF, iP, iA, iD⟩

section CorrZeroBridge

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

variable {ℓ : ℕ} [Fact ℓ.Prime] {F : Type v} [Field F] [Algebra (ZMod ℓ) F]
  (hF : IsFunctionField (ZMod ℓ) F) (hex : IsIntegrallyClosedIn (ZMod ℓ) F)

/-- Ring isomorphism `(F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) ≃+* (K ⊗[ZMod ℓ] F)` induced by a
`ZMod ℓ`-algebra isomorphism `eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K`. -/
noncomputable def geomTensorRingEquiv {K : Type v} [Field K] [Algebra (ZMod ℓ) K]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K) :
    (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) ≃+* (K ⊗[ZMod ℓ] F) :=
  ((Algebra.TensorProduct.comm (ZMod ℓ) F (AlgebraicClosure (ZMod ℓ))).trans
    (Algebra.TensorProduct.congr eK (AlgEquiv.refl : F ≃ₐ[ZMod ℓ] F))).toRingEquiv

@[simp]
theorem geomTensorRingEquiv_tmul {K : Type v} [Field K] [Algebra (ZMod ℓ) K]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K) (a : F) (c : AlgebraicClosure (ZMod ℓ)) :
    geomTensorRingEquiv (F := F) eK (a ⊗ₜ[ZMod ℓ] c) = (eK c) ⊗ₜ[ZMod ℓ] a := by
  rw [geomTensorRingEquiv]; rfl

include hF hex in
/-- If `K ≃ₐ[ZMod ℓ] AlgebraicClosure (ZMod ℓ)`, then `K ⊗[ZMod ℓ] F` is an integral domain. -/
theorem isDomain_tensorProduct_of_algEquiv_algebraicClosure {K : Type v} [Field K]
    [Algebra (ZMod ℓ) K] (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K) :
    IsDomain (K ⊗[ZMod ℓ] F) := by
  let _ := isDomain_tensorProduct_algebraicClosure hF hex
  exact (geomTensorRingEquiv (F := F) eK).symm.toMulEquiv.isDomain _

/-- Ring isomorphism `GeomFunctionField (ZMod ℓ) F hF hex ≃+* FractionRing (K ⊗[ZMod ℓ] F)`
induced by `eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K`. -/
noncomputable def geomFunctionFieldRingEquiv {K : Type v} [Field K] [Algebra (ZMod ℓ) K]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K) :
    GeomFunctionField (ZMod ℓ) F hF hex ≃+* FractionRing (K ⊗[ZMod ℓ] F) :=
  IsFractionRing.ringEquivOfRingEquiv (geomTensorRingEquiv (F := F) eK)

theorem geomFunctionFieldRingEquiv_algebraMap {K : Type v} [Field K] [Algebra (ZMod ℓ) K]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K) (a : F) (c : AlgebraicClosure (ZMod ℓ)) :
    geomFunctionFieldRingEquiv hF hex eK
        (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ))
          (GeomFunctionField (ZMod ℓ) F hF hex) (a ⊗ₜ[ZMod ℓ] c)) =
      algebraMap (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F)) ((eK c) ⊗ₜ[ZMod ℓ] a) := by
  rw [geomFunctionFieldRingEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    geomTensorRingEquiv_tmul]

theorem geomFunctionFieldRingEquiv_comm {K : Type v} [Field K] [Algebra (ZMod ℓ) K]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K) (c : AlgebraicClosure (ZMod ℓ)) :
    geomFunctionFieldRingEquiv hF hex eK
        (algebraMap (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex) c) =
      algebraMap K (FractionRing (K ⊗[ZMod ℓ] F)) (eK.toRingEquiv c) := by
  rw [IsScalarTower.algebraMap_apply (AlgebraicClosure (ZMod ℓ))
      (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex),
    IsScalarTower.algebraMap_apply K (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F))]
  change geomFunctionFieldRingEquiv hF hex eK
      (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) _ (1 ⊗ₜ[ZMod ℓ] c)) =
    algebraMap (K ⊗[ZMod ℓ] F) _ ((eK c) ⊗ₜ[ZMod ℓ] 1)
  exact geomFunctionFieldRingEquiv_algebraMap hF hex eK 1 c

/-- Canonical isomorphism `GeomPicZero hF hex ≃+ PicZero K (FractionRing (K ⊗[ZMod ℓ] F))` for
any `ZMod ℓ`-algebra isomorphism `eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K`. -/
noncomputable def geomPicZeroEquivPicZero {K : Type v} [Field K] [Algebra (ZMod ℓ) K]
    [IsDomain (K ⊗[ZMod ℓ] F)] (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K) :
    GeomPicZero hF hex ≃+ PicZero K (FractionRing (K ⊗[ZMod ℓ] F)) :=
  (Divisor.degreeZeroClassGroupEquivOfRingEquiv eK.toRingEquiv
      (geomFunctionFieldRingEquiv hF hex eK)
      (geomFunctionFieldRingEquiv_comm hF hex eK)
      (isFunctionField_geomFunctionField hF hex)
      (isFunctionField_fractionRing_tensorProduct hF K)).trans
    (picZeroEquivDegreeClassKer (isFunctionField_fractionRing_tensorProduct hF K)).symm

/-- Explicit relative `ℓ`-power Frobenius `a ⊗ c ↦ a^ℓ ⊗ c` on
`GeomFunctionField (ZMod ℓ) F hF hex` over `AlgebraicClosure (ZMod ℓ)`. -/
noncomputable def relFrobAlgHom :
    GeomFunctionField (ZMod ℓ) F hF hex →ₐ[AlgebraicClosure (ZMod ℓ)]
      GeomFunctionField (ZMod ℓ) F hF hex := by
  let _ : CharP F ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) F).injective ℓ
  let _ : ExpChar F ℓ := .prime Fact.out
  let fF : F →ₐ[ZMod ℓ] F :=
    { frobenius F ℓ with
      commutes' c := by
        change (algebraMap (ZMod ℓ) F c) ^ ℓ = algebraMap (ZMod ℓ) F c
        rw [← map_pow, ZMod.pow_card] }
  let j := RingEquiv.ofBijective
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  let φT := (Algebra.TensorProduct.map fF
    (AlgHom.id (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)))).toRingHom
  refine { j.toRingHom.comp (φT.comp j.symm.toRingHom) with commutes' := fun c ↦ ?_ }
  have hc : algebraMap (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex) c =
      j (1 ⊗ₜ[ZMod ℓ] c) :=
    IsScalarTower.algebraMap_apply (AlgebraicClosure (ZMod ℓ))
      (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex) c
  rw [hc]
  change j (φT (j.symm (j (1 ⊗ₜ[ZMod ℓ] c)))) = j (1 ⊗ₜ[ZMod ℓ] c)
  rw [RingEquiv.symm_apply_apply]
  change j (fF 1 ⊗ₜ[ZMod ℓ] c) = j (1 ⊗ₜ[ZMod ℓ] c)
  rw [map_one]

theorem relFrobAlgHom_algebraMap (a : F) (c : AlgebraicClosure (ZMod ℓ)) :
    relFrobAlgHom hF hex
        (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ))
          (GeomFunctionField (ZMod ℓ) F hF hex) (a ⊗ₜ[ZMod ℓ] c)) =
      algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ))
        (GeomFunctionField (ZMod ℓ) F hF hex) ((a ^ ℓ) ⊗ₜ[ZMod ℓ] c) := by
  let j := RingEquiv.ofBijective
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  change j ((Algebra.TensorProduct.map _ _) (j.symm (j (a ⊗ₜ[ZMod ℓ] c)))) =
    j ((a ^ ℓ) ⊗ₜ[ZMod ℓ] c)
  rw [RingEquiv.symm_apply_apply]; rfl

/-- `relFrobAlgHom hF hex` is finite purely inseparable of degree `ℓ`. -/
theorem finrank_and_purelyInseparable_relFrob :
    let φ := relFrobAlgHom hF hex
    FiniteDimensional φ.fieldRange (GeomFunctionField (ZMod ℓ) F hF hex) ∧
      IsPurelyInseparable φ.fieldRange (GeomFunctionField (ZMod ℓ) F hF hex) ∧
      Module.finrank φ.fieldRange (GeomFunctionField (ZMod ℓ) F hF hex) = ℓ := by
  have hℓ : ℓ.Prime := Fact.out
  let φ := relFrobAlgHom hF hex
  let j := RingEquiv.ofBijective
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  let _ : CharP (GeomFunctionField (ZMod ℓ) F hF hex) ℓ :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod ℓ) (GeomFunctionField (ZMod ℓ) F hF hex)).injective ℓ
  let _ : ExpChar (GeomFunctionField (ZMod ℓ) F hF hex) ℓ := .prime hℓ
  let _ : CharP (AlgebraicClosure (ZMod ℓ)) ℓ :=
    charP_of_injective_algebraMap (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))).injective ℓ
  let _ : ExpChar (AlgebraicClosure (ZMod ℓ)) ℓ := .prime hℓ
  have hpow_mem : ∀ z : GeomFunctionField (ZMod ℓ) F hF hex, z ^ ℓ ∈ φ.fieldRange := fun z ↦ by
    obtain ⟨t, rfl⟩ := j.surjective z
    change frobenius (GeomFunctionField (ZMod ℓ) F hF hex) ℓ (j t) ∈ φ.fieldRange
    refine TensorProduct.inductionOn t (fun a c ↦ ⟨j (a ⊗ₜ[ZMod ℓ] (c ^ ℓ)), ?_⟩)
      (fun _ _ hx hy ↦ by rw [map_add, map_add]; exact φ.fieldRange.add_mem hx hy)
    change φ (algebraMap _ _ (a ⊗ₜ[ZMod ℓ] (c ^ ℓ))) = (j (a ⊗ₜ[ZMod ℓ] c)) ^ ℓ
    rw [relFrobAlgHom_algebraMap hF hex, ← Algebra.TensorProduct.tmul_pow, ← map_pow]; rfl
  have hrange_eq : φ.fieldRange.toSubfield =
      (frobenius (GeomFunctionField (ZMod ℓ) F hF hex) ℓ).fieldRange := by
    ext w
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ hpow_mem z⟩
    rw [← hz]; obtain ⟨t, rfl⟩ := j.surjective z
    refine TensorProduct.inductionOn t (fun a c ↦ ?_) (fun _ _ hx hy ↦ by
      rw [map_add, map_add]
      exact (frobenius (GeomFunctionField (ZMod ℓ) F hF hex) ℓ).fieldRange.add_mem hx hy)
    obtain ⟨d, rfl⟩ := surjective_frobenius (AlgebraicClosure (ZMod ℓ)) ℓ c
    refine ⟨j (a ⊗ₜ[ZMod ℓ] d), ?_⟩
    change (j (a ⊗ₜ[ZMod ℓ] d)) ^ ℓ = relFrobAlgHom hF hex (algebraMap _ _ (a ⊗ₜ[ZMod ℓ] (d ^ ℓ)))
    rw [relFrobAlgHom_algebraMap hF hex, ← Algebra.TensorProduct.tmul_pow, ← map_pow]; rfl
  have hfin_eq : Module.finrank φ.fieldRange (GeomFunctionField (ZMod ℓ) F hF hex) = ℓ := by
    change Module.finrank φ.fieldRange.toSubfield (GeomFunctionField (ZMod ℓ) F hF hex) = ℓ
    rw [hrange_eq]
    exact (isFunctionField_geomFunctionField hF hex).finrank_fieldRange_frobenius ℓ
  exact ⟨FiniteDimensional.of_finrank_pos (by rw [hfin_eq]; exact hℓ.pos),
    (isPurelyInseparable_iff_pow_mem φ.fieldRange ℓ).mpr fun z ↦ ⟨1, ⟨z ^ ℓ, hpow_mem z⟩, by simp⟩,
    hfin_eq⟩

private noncomputable def relFrobEquivRange :
    GeomFunctionField (ZMod ℓ) F hF hex ≃ₐ[AlgebraicClosure (ZMod ℓ)]
      (relFrobAlgHom hF hex).fieldRange :=
  AlgEquiv.ofBijective
    { toFun := fun z ↦ ⟨relFrobAlgHom hF hex z, ⟨z, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext ((relFrobAlgHom hF hex).commutes c) }
    ⟨fun _ _ h ↦ (relFrobAlgHom hF hex).injective (congrArg Subtype.val h),
      fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩

private theorem relFrobEquivRange_comm (c : AlgebraicClosure (ZMod ℓ)) :
    (relFrobEquivRange hF hex).toRingEquiv
        (algebraMap (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex) c) =
      algebraMap (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange
        ((RingEquiv.refl (AlgebraicClosure (ZMod ℓ))) c) :=
  (relFrobEquivRange hF hex).commutes c

/-- Relative Frobenius endomorphism `conorm(φ_rel) ∘ e_φ` on `GeomPicZero hF hex`. -/
noncomputable def relFrobEnd : AddMonoid.End (GeomPicZero hF hex) :=
  let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
  let hFbar := isFunctionField_geomFunctionField hF hex
  let hφ : IsFunctionField (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange :=
    hFbar.of_isAlgebraic_top
  (PaperLib.FunctionField.conormDegreeZeroClassGroup hφ hFbar).comp
    (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl (AlgebraicClosure (ZMod ℓ)))
      (relFrobEquivRange hF hex).toRingEquiv (relFrobEquivRange_comm hF hex) hFbar
      hφ).toAddMonoidHom

private theorem relFrobEnd_apply (x : GeomPicZero hF hex) :
    let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
    let hFbar := isFunctionField_geomFunctionField hF hex
    let hφ : IsFunctionField (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange :=
      hFbar.of_isAlgebraic_top
    relFrobEnd hF hex x =
      PaperLib.FunctionField.conormDegreeZeroClassGroup hφ hFbar
        (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl (AlgebraicClosure (ZMod ℓ)))
          (relFrobEquivRange hF hex).toRingEquiv (relFrobEquivRange_comm hF hex) hFbar hφ x) :=
  rfl

/-- Relative Verschiebung endomorphism `e_φ⁻¹ ∘ norm(φ_rel)` on `GeomPicZero hF hex`. -/
noncomputable def relVerschiebungEnd : AddMonoid.End (GeomPicZero hF hex) :=
  let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
  let hFbar := isFunctionField_geomFunctionField hF hex
  let hφ : IsFunctionField (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange :=
    hFbar.of_isAlgebraic_top
  (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl (AlgebraicClosure (ZMod ℓ)))
    (relFrobEquivRange hF hex).toRingEquiv
    (relFrobEquivRange_comm hF hex) hFbar hφ).symm.toAddMonoidHom.comp
    (Divisor.normDegreeZeroClassGroup (relFrobAlgHom hF hex).fieldRange hφ hFbar)

private theorem relVerschiebungEnd_apply (x : GeomPicZero hF hex) :
    let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
    let hFbar := isFunctionField_geomFunctionField hF hex
    let hφ : IsFunctionField (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange :=
      hFbar.of_isAlgebraic_top
    relVerschiebungEnd hF hex x =
      (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl (AlgebraicClosure (ZMod ℓ)))
        (relFrobEquivRange hF hex).toRingEquiv (relFrobEquivRange_comm hF hex) hFbar hφ).symm
        (Divisor.normDegreeZeroClassGroup (relFrobAlgHom hF hex).fieldRange hφ hFbar x) :=
  rfl

/-- Frobenius–Verschiebung identity for `relFrobEnd` and `relVerschiebungEnd` in
`AddMonoid.End (GeomPicZero hF hex)`. -/
theorem relVerschiebungEnd_mul_relFrobEnd :
    relVerschiebungEnd hF hex * relFrobEnd hF hex = (ℓ : AddMonoid.End (GeomPicZero hF hex)) ∧
      relFrobEnd hF hex * relVerschiebungEnd hF hex = (ℓ : AddMonoid.End (GeomPicZero hF hex)) := by
  obtain ⟨hfd, hpi, hfin⟩ := finrank_and_purelyInseparable_relFrob hF hex
  let _ := hfd; let _ := hpi
  let hFbar := isFunctionField_geomFunctionField hF hex
  let hφ : IsFunctionField (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange :=
    hFbar.of_isAlgebraic_top
  refine ⟨AddMonoidHom.ext fun x ↦ ?_, AddMonoidHom.ext fun x ↦ ?_⟩
  · change relVerschiebungEnd hF hex (relFrobEnd hF hex x) = ℓ • x
    rw [relVerschiebungEnd_apply, relFrobEnd_apply,
      PaperLib.FunctionField.normDegreeZeroClassGroup_conormDegreeZeroClassGroup,
      map_nsmul, AddEquiv.symm_apply_apply, hfin]
  · change relFrobEnd hF hex (relVerschiebungEnd hF hex x) = ℓ • x
    rw [relFrobEnd_apply, relVerschiebungEnd_apply, AddEquiv.apply_symm_apply,
      conormDegreeZeroClassGroup_normDegreeZeroClassGroup_of_isPurelyInseparable hφ hFbar, hfin]

private noncomputable def coeffFrobOnGeom :
    GeomFunctionField (ZMod ℓ) F hF hex ≃+* GeomFunctionField (ZMod ℓ) F hF hex :=
  let _ : CharP (AlgebraicClosure (ZMod ℓ)) ℓ :=
    charP_of_injective_algebraMap (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))).injective ℓ
  let _ : ExpChar (AlgebraicClosure (ZMod ℓ)) ℓ := .prime Fact.out
  let σ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] AlgebraicClosure (ZMod ℓ) :=
    { __ := frobeniusEquiv (AlgebraicClosure (ZMod ℓ)) ℓ
      commutes' c := by
        change (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) c) ^ ℓ = _
        rw [← map_pow, ZMod.pow_card] }
  IsFractionRing.ringEquivOfRingEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[ZMod ℓ] F) σ).toRingEquiv

private theorem coeffFrobOnGeom_algebraMap (a : F) (c : AlgebraicClosure (ZMod ℓ)) :
    coeffFrobOnGeom hF hex
        (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ))
          (GeomFunctionField (ZMod ℓ) F hF hex) (a ⊗ₜ[ZMod ℓ] c)) =
      algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ))
        (GeomFunctionField (ZMod ℓ) F hF hex) (a ⊗ₜ[ZMod ℓ] (c ^ ℓ)) := by
  rw [coeffFrobOnGeom, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl

private theorem relFrob_comp_coeffFrobOnGeom (z : GeomFunctionField (ZMod ℓ) F hF hex) :
    relFrobAlgHom hF hex (coeffFrobOnGeom hF hex z) = z ^ ℓ := by
  let _ : CharP (GeomFunctionField (ZMod ℓ) F hF hex) ℓ :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod ℓ) (GeomFunctionField (ZMod ℓ) F hF hex)).injective ℓ
  let _ : ExpChar (GeomFunctionField (ZMod ℓ) F hF hex) ℓ := .prime Fact.out
  let j := RingEquiv.ofBijective
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  obtain ⟨t, rfl⟩ := j.surjective z
  refine TensorProduct.inductionOn t (fun a c ↦ ?_)
    (fun x y hx hy ↦ by rw [map_add, map_add, map_add, add_pow_expChar, hx, hy])
  change relFrobAlgHom hF hex (coeffFrobOnGeom hF hex
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) _ (a ⊗ₜ[ZMod ℓ] c))) = _
  rw [coeffFrobOnGeom_algebraMap, relFrobAlgHom_algebraMap, ← Algebra.TensorProduct.tmul_pow,
    map_pow]; rfl

private theorem geomFunctionFieldRingEquiv_conj_frob {K : Type v} [Field K] [PerfectField K]
    [Algebra (ZMod ℓ) K] (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K)
    (z : GeomFunctionField (ZMod ℓ) F hF hex) :
    geomFunctionFieldRingEquiv hF hex eK (coeffFrobOnGeom hF hex z) =
      coeffFrobeniusEquiv ℓ F K (geomFunctionFieldRingEquiv hF hex eK z) := by
  let j := RingEquiv.ofBijective
    (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex))
    (algebraMap_tensor_geomFunctionField_bijective hF hex)
  obtain ⟨t, rfl⟩ := j.surjective z
  refine TensorProduct.inductionOn t (fun a c ↦ ?_)
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, map_add, map_add, hx, hy])
  change geomFunctionFieldRingEquiv hF hex eK (coeffFrobOnGeom hF hex
      (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) _ (a ⊗ₜ[ZMod ℓ] c))) =
    coeffFrobeniusEquiv ℓ F K (geomFunctionFieldRingEquiv hF hex eK
      (algebraMap (F ⊗[ZMod ℓ] AlgebraicClosure (ZMod ℓ)) _ (a ⊗ₜ[ZMod ℓ] c)))
  rw [coeffFrobOnGeom_algebraMap, geomFunctionFieldRingEquiv_algebraMap,
    geomFunctionFieldRingEquiv_algebraMap, coeffFrobeniusEquiv_algebraMap, map_pow]

private theorem divisor_eq_sum_ofPoint {k E : Type*} [Field k] [Field E] [Algebra k E]
    (D : Divisor k E) :
    D = ∑ P ∈ D.support, D.coeff P • WeilDivisor.ofPoint P := by
  classical
  have hcoeff_sum : ∀ (s : Finset (Place k E)) (f : Place k E → Divisor k E) (Q : Place k E),
      (∑ P ∈ s, f P).coeff Q = ∑ P ∈ s, (f P).coeff Q := fun s f Q ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [hcoeff_sum]
  have hof : ∀ P : Place k E, (WeilDivisor.ofPoint P).coeff Q = if Q = P then 1 else 0 := fun P ↦ by
    split_ifs with hQP
    · subst hQP; exact WeilDivisor.coeff_ofPoint_self Q
    · exact WeilDivisor.coeff_ofPoint_of_ne hQP
  simp only [WeilDivisor.coeff_zsmul, hof, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hQ
  · rfl
  · exact not_not.mp (WeilDivisor.mem_support_iff.not.mp hQ)

private theorem picZeroMk_sum_sub_ofPoint {K E : Type*} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] (hFE : IsFunctionField K E) {ι : Type*}
    (s : Finset ι) (c : ι → ℤ) (p : ι → Place K E) (Q_inf : Place K E)
    (D : Divisor K E) (hdeg : Divisor.degree D = 0)
    (hD : D = ∑ i ∈ s, c i • (WeilDivisor.ofPoint (p i) - WeilDivisor.ofPoint Q_inf)) :
    picZeroMk D hdeg = ∑ i ∈ s, c i •
      picZeroMk (WeilDivisor.ofPoint (p i) - WeilDivisor.ofPoint Q_inf)
        (by simp [(p i).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE,
          Q_inf.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE]) := by
  apply (picZeroEquivDegreeClassKer hFE).injective
  apply Subtype.ext
  have hval : ∀ y : (Divisor.degreeClass hFE).ker,
      (y : (Place.orderSystem hFE).ClassGroup) = (Divisor.degreeClass hFE).ker.subtype y :=
    fun _ ↦ rfl
  rw [coe_picZeroEquivDegreeClassKer_picZeroMk, map_sum, hval, map_sum, hD, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, map_zsmul, AddSubgroup.coe_subtype, AddSubgroup.coe_zsmul,
    coe_picZeroEquivDegreeClassKer_picZeroMk]

private theorem coeffFrobeniusEquiv_comm_frobenius {K : Type v} [Field K] [PerfectField K]
    [Algebra (ZMod ℓ) K] [ExpChar K ℓ] (c : K) :
    coeffFrobeniusEquiv ℓ F K (algebraMap K (FractionRing (K ⊗[ZMod ℓ] F)) c) =
      algebraMap K (FractionRing (K ⊗[ZMod ℓ] F)) (frobeniusEquiv K ℓ c) := by
  rw [IsScalarTower.algebraMap_apply K (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F)),
    IsScalarTower.algebraMap_apply K (K ⊗[ZMod ℓ] F) (FractionRing (K ⊗[ZMod ℓ] F)),
    Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, coeffFrobeniusEquiv_algebraMap]
  rfl

private theorem relVerschiebung_place_match {K : Type v} [Field K] [PerfectField K]
    [Algebra (ZMod ℓ) K] [IsDomain (K ⊗[ZMod ℓ] F)] [ExpChar K ℓ]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K)
    (P : Place (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
    let ePlaceE := Place.equivOfRingEquiv eK.toRingEquiv (geomFunctionFieldRingEquiv hF hex eK)
      (geomFunctionFieldRingEquiv_comm hF hex eK)
    let ePlaceK := Place.equivOfRingEquiv (frobeniusEquiv K ℓ) (coeffFrobeniusEquiv ℓ F K)
      (coeffFrobeniusEquiv_comm_frobenius (F := F))
    ePlaceE ((Place.equivOfRingEquiv (RingEquiv.refl (AlgebraicClosure (ZMod ℓ)))
        (relFrobEquivRange hF hex).toRingEquiv (relFrobEquivRange_comm hF hex)).symm
      (P.restrict (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange)) =
      ePlaceK (ePlaceE P) := by
  have hℓ : ℓ.Prime := Fact.out
  let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
  let τE := geomFunctionFieldRingEquiv hF hex eK
  let τK := coeffFrobeniusEquiv ℓ F K
  dsimp only
  refine Place.eq_of_integers_le fun w hw ↦ ?_
  set z : GeomFunctionField (ZMod ℓ) F hF hex := τE.symm w
  have hw_eq : w = τE z := (τE.apply_symm_apply w).symm
  have hLHS : relFrobAlgHom hF hex z ∈ P.integers := by
    rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv,
      Place.valuation_equivOfRingEquiv_symm] at hw
    have hw' : relFrobEquivRange hF hex z ∈
        (P.restrict (AlgebraicClosure (ZMod ℓ)) (relFrobAlgHom hF hex).fieldRange).integers :=
      (P.restrict (AlgebraicClosure (ZMod ℓ))
        (relFrobAlgHom hF hex).fieldRange).mem_integers_iff.mpr hw
    exact (Place.mem_integers_restrict_iff (AlgebraicClosure (ZMod ℓ))
      (relFrobAlgHom hF hex).fieldRange P (relFrobEquivRange hF hex z)).mp hw'
  have hconj_symm : τE.symm (τK.symm w) = (coeffFrobOnGeom hF hex).symm z := by
    apply τE.injective; apply τK.injective
    rw [τE.apply_symm_apply, τK.apply_symm_apply, ← geomFunctionFieldRingEquiv_conj_frob hF hex eK,
      RingEquiv.apply_symm_apply, ← hw_eq]
  have hpow_eq : ((coeffFrobOnGeom hF hex).symm z) ^ ℓ = relFrobAlgHom hF hex z := by
    rw [← relFrob_comp_coeffFrobOnGeom hF hex ((coeffFrobOnGeom hF hex).symm z),
      RingEquiv.apply_symm_apply]
  have hz_int : (coeffFrobOnGeom hF hex).symm z ∈ P.integers := by
    have hpow_int : ((coeffFrobOnGeom hF hex).symm z) ^ ℓ ∈ P.integers := hpow_eq ▸ hLHS
    rw [Place.mem_integers_iff_ord_nonneg] at hpow_int ⊢
    by_cases h0 : (coeffFrobOnGeom hF hex).symm z = 0
    · simp [h0]
    · rw [P.ord_pow] at hpow_int
      have hℓpos : (0 : ℤ) < ℓ := Int.natCast_pos.mpr hℓ.pos
      nlinarith
  rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv, Place.valuation_equivOfRingEquiv]
  simpa [τE, τK, hconj_symm] using P.mem_integers_iff.mp hz_int

private theorem relVerschiebung_div_match {K : Type v} [Field K] [PerfectField K]
    [Algebra (ZMod ℓ) K] [IsDomain (K ⊗[ZMod ℓ] F)] [ExpChar K ℓ]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K)
    (D : Divisor (AlgebraicClosure (ZMod ℓ)) (GeomFunctionField (ZMod ℓ) F hF hex)) :
    let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
    let ePlaceE := Place.equivOfRingEquiv eK.toRingEquiv (geomFunctionFieldRingEquiv hF hex eK)
      (geomFunctionFieldRingEquiv_comm hF hex eK)
    let ePlaceK := Place.equivOfRingEquiv (frobeniusEquiv K ℓ) (coeffFrobeniusEquiv ℓ F K)
      (coeffFrobeniusEquiv_comm_frobenius (F := F))
    Finsupp.domCongr ePlaceE
        (Finsupp.domCongr (Place.equivOfRingEquiv (RingEquiv.refl (AlgebraicClosure (ZMod ℓ)))
          (relFrobEquivRange hF hex).toRingEquiv (relFrobEquivRange_comm hF hex)).symm
          (Divisor.norm (relFrobAlgHom hF hex).fieldRange D)) =
      Finsupp.domCongr ePlaceK (Finsupp.domCongr ePlaceE D) := by
  classical
  let kbar := AlgebraicClosure (ZMod ℓ)
  let Fbar := GeomFunctionField (ZMod ℓ) F hF hex
  let hFbar : IsFunctionField kbar Fbar := isFunctionField_geomFunctionField hF hex
  let φ := relFrobAlgHom hF hex
  let _ := (finrank_and_purelyInseparable_relFrob hF hex).1
  let _ePlaceE := Place.equivOfRingEquiv eK.toRingEquiv (geomFunctionFieldRingEquiv hF hex eK)
    (geomFunctionFieldRingEquiv_comm hF hex eK)
  let _ePlaceK := Place.equivOfRingEquiv (frobeniusEquiv K ℓ) (coeffFrobeniusEquiv ℓ F K)
    (coeffFrobeniusEquiv_comm_frobenius (F := F))
  dsimp only
  conv_lhs => rw [divisor_eq_sum_ofPoint D]
  conv_rhs => rw [divisor_eq_sum_ofPoint D]
  rw [map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  congr 1
  have hnorm_P : Divisor.norm φ.fieldRange (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint (P.restrict kbar φ.fieldRange) := by
    refine WeilDivisor.ext fun R ↦ ?_
    rw [Divisor.coeff_norm]
    have hrel1 : Place.relativeDegree kbar φ.fieldRange P = 1 := by
      have hmul := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict kbar
        φ.fieldRange P
      rw [Module.finrank_self, one_mul,
        P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFbar,
        (P.restrict kbar φ.fieldRange).degree_eq_one_of_isAlgClosed_of_isFunctionField
          hFbar.of_isAlgebraic_top, mul_one] at hmul
      exact hmul.symm
    by_cases hPR : P.restrict kbar φ.fieldRange = R
    · subst hPR
      have hflt : {Q ∈ (WeilDivisor.ofPoint P).support | Q.restrict kbar φ.fieldRange =
          P.restrict kbar φ.fieldRange} = {P} := by
        ext Q; simp only [Finset.mem_filter, Finset.mem_singleton, WeilDivisor.support_ofPoint]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rw [h]⟩⟩
      rw [hflt, Finset.sum_singleton, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_self, hrel1]; simp
    · have hflt : {Q ∈ (WeilDivisor.ofPoint P).support | Q.restrict kbar φ.fieldRange = R} =
          ∅ := by
        ext Q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
          WeilDivisor.support_ofPoint, Finset.mem_singleton]
        rintro rfl; exact hPR
      rw [hflt, Finset.sum_empty, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPR)]
  rw [hnorm_P, WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint,
    WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint]
  exact congrArg WeilDivisor.ofPoint (relVerschiebung_place_match hF hex eK P)

/-- **Unconditional Verschiebung–Frobenius Identification Across `PicZero` Interfaces**: given a
Frobenius-fixed rational place `Q_inf` on `FractionRing (K ⊗[ZMod ℓ] F)` over an algebraically
closed field `K ≃ₐ[ZMod ℓ] AlgebraicClosure (ZMod ℓ)`, the canonical isomorphism
`geomPicZeroEquivPicZero` intertwines `relVerschiebungEnd hF hex` identically with
`(frobeniusCorr ℓ F).toEnd K` on the entire degree-zero Picard group. -/
theorem geomPicZeroEquivPicZero_relVerschiebungEnd {K : Type v} [Field K] [PerfectField K]
    [IsAlgClosed K] [Algebra (ZMod ℓ) K] [IsDomain (K ⊗[ZMod ℓ] F)]
    (eK : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K)
    {Q_inf : Place K (FractionRing (K ⊗[ZMod ℓ] F))}
    (hinf : ∀ g : FractionRing (K ⊗[ZMod ℓ] F),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F K g ∈ Q_inf.integers)
    (x : GeomPicZero hF hex) :
    geomPicZeroEquivPicZero hF hex eK (relVerschiebungEnd hF hex x) =
      (frobeniusCorr ℓ F).toEnd K (geomPicZeroEquivPicZero hF hex eK x) := by
  classical
  let _ : CharP K ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) K).injective ℓ
  let _ : ExpChar K ℓ := .prime Fact.out
  let hFbar := isFunctionField_geomFunctionField hF hex
  let hFK := isFunctionField_fractionRing_tensorProduct hF K
  let ePlaceE := Place.equivOfRingEquiv eK.toRingEquiv (geomFunctionFieldRingEquiv hF hex eK)
    (geomFunctionFieldRingEquiv_comm hF hex eK)
  let ePlaceK := Place.equivOfRingEquiv (frobeniusEquiv K ℓ) (coeffFrobeniusEquiv ℓ F K)
    (coeffFrobeniusEquiv_comm_frobenius (F := F))
  rcases x with ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := (Place.orderSystem hFbar).divisorClass_surjective c
  have hdeg : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  set D' : Divisor K (FractionRing (K ⊗[ZMod ℓ] F)) := Finsupp.domCongr ePlaceE D
  have hdeg' : Divisor.degree D' = 0 := by
    rw [Divisor.degree_domCongr_equivOfRingEquiv, hdeg]
  have hdeg_K' : Divisor.degree (Finsupp.domCongr ePlaceK D') = 0 := by
    rw [Divisor.degree_domCongr_equivOfRingEquiv, hdeg']
  have hx_eq : geomPicZeroEquivPicZero hF hex eK
      ⟨(Place.orderSystem hFbar).divisorClass D, hc⟩ = picZeroMk D' hdeg' := by
    apply (picZeroEquivDegreeClassKer hFK).injective
    apply Subtype.ext
    rw [geomPicZeroEquivPicZero, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
      Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
      Divisor.classGroupEquivOfRingEquiv_divisorClass, coe_picZeroEquivDegreeClassKer_picZeroMk]
  have hlhs_eq : geomPicZeroEquivPicZero hF hex eK
      (relVerschiebungEnd hF hex ⟨(Place.orderSystem hFbar).divisorClass D, hc⟩) =
      picZeroMk (Finsupp.domCongr ePlaceK D') hdeg_K' := by
    apply (picZeroEquivDegreeClassKer hFK).injective
    apply Subtype.ext
    rw [geomPicZeroEquivPicZero, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
      Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
      coe_picZeroEquivDegreeClassKer_picZeroMk, relVerschiebungEnd_apply,
      Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_symm_apply,
      Divisor.coe_normDegreeZeroClassGroup_apply, Divisor.normClassGroup_divisorClass,
      Divisor.classGroupEquivOfRingEquiv_symm_divisorClass,
      Divisor.classGroupEquivOfRingEquiv_divisorClass]
    exact congrArg (Place.orderSystem hFK).divisorClass (relVerschiebung_div_match hF hex eK D)
  rw [hlhs_eq, hx_eq]
  have hQinf_fix : ePlaceK Q_inf = Q_inf := Place.eq_of_integers_le fun z hz ↦ by
    rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv] at hz
    have h1 := (hinf ((coeffFrobeniusEquiv ℓ F K).symm z)).mp (Q_inf.mem_integers_iff.mpr hz)
    rwa [RingEquiv.apply_symm_apply] at h1
  have hdecomp : D' = ∑ Q ∈ D'.support, D'.coeff Q •
      (WeilDivisor.ofPoint Q - WeilDivisor.ofPoint Q_inf) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hsum_coeff : ∑ Q ∈ D'.support, D'.coeff Q = 0 := by
      have h0 := hdeg'
      rw [Divisor.degree_apply] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun Q _ ↦ by
        dsimp only
        rw [Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFK, Nat.cast_one, mul_one]; rfl
    rw [hsum_coeff, zero_smul, sub_zero]
    exact divisor_eq_sum_ofPoint D'
  have hdecomp_e : Finsupp.domCongr ePlaceK D' = ∑ Q ∈ D'.support, D'.coeff Q •
      (WeilDivisor.ofPoint (ePlaceK Q) - WeilDivisor.ofPoint Q_inf) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ by
      rw [map_zsmul, map_sub, WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint, hQinf_fix]
  have hmk_D' :=
    picZeroMk_sum_sub_ofPoint hFK D'.support D'.coeff id Q_inf D' hdeg' hdecomp
  have hmk_eD' :=
    picZeroMk_sum_sub_ofPoint hFK D'.support D'.coeff ePlaceK Q_inf
      (Finsupp.domCongr ePlaceK D') hdeg_K' hdecomp_e
  rw [hmk_D', hmk_eD', map_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [map_zsmul]
  congr 1
  have hstep1 := frobeniusCorr_pow_cusp_diff hF K
    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFK)
    ((ePlaceK Q).degree_eq_one_of_isAlgClosed_of_isFunctionField hFK)
    (Q_inf.degree_eq_one_of_isAlgClosed_of_isFunctionField hFK) 1
    (fun g ↦ by
      simp only [Function.iterate_one, Place.mem_integers_iff, ePlaceK,
        Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply])
    hinf
  rw [pow_one] at hstep1
  exact hstep1.symm

/-- **Frobenius-to-Verschiebung Power Transfer via Castelnuovo Positivity**: in any
Castelnuovo-positive ring `(R, star, d')`, if `F * V = ℓ = V * F`, `Even s`, and
`ξ * F^s = (ℓ^(s/2)) • ξ`, then `ξ * V^s = (ℓ^(s/2)) • ξ`. -/
theorem verschiebung_pow_of_frob_pow_of_castelnuovo_pos {R : Type*} [Ring R] [StarRing R]
    (d' : R →+ ℤ) (hd'_pos : ∀ ζ : R, ζ ≠ 0 → 0 < d' (star ζ * ζ))
    {ℓ s : ℕ} (hℓ : ℓ.Prime) (hs : Even s) (F_op V_op ξ : R)
    (hVF : V_op * F_op = (ℓ : R)) (hFV : F_op * V_op = (ℓ : R))
    (hrel : ξ * F_op ^ s = (ℓ ^ (s / 2) : ℕ) • ξ) :
    ξ * V_op ^ s = (ℓ ^ (s / 2) : ℕ) • ξ := by
  obtain ⟨_, _, hinj_R, _, _, _⟩ := castelnuovo_positivity_int_and_rat d' hd'_pos
  have hcomm : Commute F_op V_op := hFV.trans hVF.symm
  have hmul := congrArg (fun x ↦ x * V_op ^ s) hrel
  rw [mul_assoc, ← hcomm.mul_pow, hFV, ← Nat.cast_pow, smul_mul_assoc] at hmul
  have hpow_nat : ξ * ((ℓ ^ s : ℕ) : R) = ((ℓ ^ (s / 2) : ℕ) • ((ℓ ^ (s / 2) : ℕ) • ξ)) := by
    rw [smul_smul, ← pow_add, show s / 2 + s / 2 = s by obtain ⟨k, rfl⟩ := hs; omega,
      nsmul_eq_mul, (Nat.cast_commute (ℓ ^ s) ξ).eq]
  have hscaled : (ℓ ^ (s / 2) : ℕ) • (ξ * V_op ^ s - (ℓ ^ (s / 2) : ℕ) • ξ) = 0 := by
    rw [smul_sub, ← hmul, hpow_nat, sub_self]
  have htmul0 : ((ξ * V_op ^ s - (ℓ ^ (s / 2) : ℕ) • ξ) ⊗ₜ[ℤ] (1 : ℚ) : R ⊗[ℤ] ℚ) = 0 := by
    have h0 := congrArg (fun x : R ↦ (x ⊗ₜ[ℤ] (1 : ℚ) : R ⊗[ℤ] ℚ)) hscaled
    rw [TensorProduct.zero_tmul, ← natCast_zsmul, TensorProduct.smul_tmul, zsmul_eq_mul,
      Int.cast_natCast, mul_one] at h0
    have hq0 : ((ℓ ^ (s / 2) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hℓ.ne_zero)
    have hsmul0 : (((ℓ ^ (s / 2) : ℕ) : ℚ)⁻¹) • (0 : R ⊗[ℤ] ℚ) = 0 :=
      @smul_zero ℚ (R ⊗[ℤ] ℚ) _ _ _
    have hcancel := congrArg (fun z : R ⊗[ℤ] ℚ ↦ (((ℓ ^ (s / 2) : ℕ) : ℚ)⁻¹) • z) h0
    rwa [hsmul0, rat_smul_tmul_int, inv_mul_cancel₀ hq0] at hcancel
  exact sub_eq_zero.mp (hinj_R (htmul0.trans (TensorProduct.zero_tmul _ _).symm))

/-- Transport any endomorphism `ξ : AddMonoid.End (GeomPicZero hF hex)` into a
`ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F` supported on `K₀` via
`eK₀ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K₀`. -/
noncomputable def geomEndToColemanCorrZero {K₀ : Type v} [Field K₀] [PerfectField K₀]
    [Algebra (ZMod ℓ) K₀] [IsDomain (K₀ ⊗[ZMod ℓ] F)]
    (eK₀ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K₀)
    (ξ : AddMonoid.End (GeomPicZero hF hex)) :
    ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F :=
  mkSingletonCorrZero ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance⟩
    ((geomPicZeroEquivPicZero hF hex eK₀).toAddMonoidHom.comp
      ((ξ : GeomPicZero hF hex →+ GeomPicZero hF hex).comp
        (geomPicZeroEquivPicZero hF hex eK₀).symm.toAddMonoidHom))

@[simp]
theorem geomEndToColemanCorrZero_toEnd {K₀ : Type v} [Field K₀] [PerfectField K₀]
    [Algebra (ZMod ℓ) K₀] [IsDomain (K₀ ⊗[ZMod ℓ] F)]
    (eK₀ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K₀)
    (ξ : AddMonoid.End (GeomPicZero hF hex)) (x : PicZero K₀ (FractionRing (K₀ ⊗[ZMod ℓ] F))) :
    (geomEndToColemanCorrZero hF hex eK₀ ξ).toEnd K₀ x =
      geomPicZeroEquivPicZero hF hex eK₀ (ξ ((geomPicZeroEquivPicZero hF hex eK₀).symm x)) := by
  let conjξ : AddMonoid.End (PicZero K₀ (FractionRing (K₀ ⊗[ZMod ℓ] F))) :=
    (geomPicZeroEquivPicZero hF hex eK₀).toAddMonoidHom.comp
      ((ξ : GeomPicZero hF hex →+ GeomPicZero hF hex).comp
        (geomPicZeroEquivPicZero hF hex eK₀).symm.toAddMonoidHom)
  exact congrArg (fun g : AddMonoid.End (PicZero K₀ (FractionRing (K₀ ⊗[ZMod ℓ] F))) ↦ g x)
    (mkSingletonCorrZero_toEnd_self (k := ZMod ℓ) (F := F) conjξ)

/-- **Full `CorrZero` Relation Transfer**: transfers `ξ * relVerschiebungEnd^s = (ℓ^(s/2)) • ξ`
from `AddMonoid.End (GeomPicZero hF hex)` directly into
`geomEndToColemanCorrZero eK₀ ξ * frobeniusCorr ℓ F ^ s = (ℓ^(s/2)) • ...` in
`ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F`. -/
theorem geomEndToColemanCorrZero_frobenius_rel_of_verschiebung {K₀ : Type v} [Field K₀]
    [PerfectField K₀] [IsAlgClosed K₀] [Algebra (ZMod ℓ) K₀] [IsDomain (K₀ ⊗[ZMod ℓ] F)]
    (eK₀ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K₀)
    {Q_inf : Place K₀ (FractionRing (K₀ ⊗[ZMod ℓ] F))}
    (hinf : ∀ g : FractionRing (K₀ ⊗[ZMod ℓ] F),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F K₀ g ∈ Q_inf.integers)
    (ξ : AddMonoid.End (GeomPicZero hF hex)) (s : ℕ)
    (hrel : ξ * relVerschiebungEnd hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • ξ) :
    geomEndToColemanCorrZero hF hex eK₀ ξ * frobeniusCorr ℓ F ^ s =
      (ℓ ^ (s / 2) : ℕ) • geomEndToColemanCorrZero hF hex eK₀ ξ := by
  let p₀ : PerfectConstExt (ZMod ℓ) F :=
    ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hstep : ∀ k (x : PicZero K₀ (FractionRing (K₀ ⊗[ZMod ℓ] F))),
      (frobeniusCorr ℓ F ^ k).toEnd K₀ x =
        geomPicZeroEquivPicZero hF hex eK₀
          ((relVerschiebungEnd hF hex ^ k) ((geomPicZeroEquivPicZero hF hex eK₀).symm x)) := by
    intro k; induction k with
    | zero => intro x; simp [pow_zero]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', ColemanEdixhovenSemisimplicity.CorrZero.toEnd_mul_apply, ih,
        ← geomPicZeroEquivPicZero_relVerschiebungEnd hF hex eK₀ hinf, pow_succ']; rfl
  let conjξ : AddMonoid.End (PicZero K₀ (FractionRing (K₀ ⊗[ZMod ℓ] F))) :=
    (geomPicZeroEquivPicZero hF hex eK₀).toAddMonoidHom.comp
      ((ξ : GeomPicZero hF hex →+ GeomPicZero hF hex).comp
        (geomPicZeroEquivPicZero hF hex eK₀).symm.toAddMonoidHom)
  have hmul_eq : conjξ * (frobeniusCorr ℓ F ^ s).toEnd K₀ = (ℓ ^ (s / 2) : ℕ) • conjξ := by
    have hmul_apply : ∀ (a b : AddMonoid.End (GeomPicZero hF hex)) (y : GeomPicZero hF hex),
        (a * b) y = a (b y) := fun _ _ _ ↦ rfl
    have hnsmul_apply : ∀ (n : ℕ) (a : AddMonoid.End (GeomPicZero hF hex))
        (y : GeomPicZero hF hex), (n • a) y = n • a y := fun n a y ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
    ext x
    change geomPicZeroEquivPicZero hF hex eK₀
        (ξ ((geomPicZeroEquivPicZero hF hex eK₀).symm ((frobeniusCorr ℓ F ^ s).toEnd K₀ x))) =
      (ℓ ^ (s / 2) : ℕ) • conjξ x
    rw [hstep s x, AddEquiv.symm_apply_apply]
    have hval := congrArg (fun g : AddMonoid.End (GeomPicZero hF hex) ↦
      geomPicZeroEquivPicZero hF hex eK₀ (g ((geomPicZeroEquivPicZero hF hex eK₀).symm x))) hrel
    rw [hmul_apply, hnsmul_apply, map_nsmul] at hval
    exact hval
  rw [geomEndToColemanCorrZero, ← mkSingletonCorrZero_mul_right p₀ conjξ (frobeniusCorr ℓ F ^ s),
    hmul_eq, mkSingletonCorrZero_nsmul]

/-- Transfer from `CastelnuovoCorrespondence.CorrZero hF hex` (with Castelnuovo positivity `d'`)
into `ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F`. -/
theorem castelnuovoToColemanCorrZero_frobenius_rel [StarRing (CorrZero hF hex)]
    (d' : CorrZero hF hex →+ ℤ) (hd'_pos : ∀ ζ : CorrZero hF hex, ζ ≠ 0 → 0 < d' (star ζ * ζ))
    {K₀ : Type v} [Field K₀] [PerfectField K₀] [IsAlgClosed K₀] [Algebra (ZMod ℓ) K₀]
    [IsDomain (K₀ ⊗[ZMod ℓ] F)] (eK₀ : AlgebraicClosure (ZMod ℓ) ≃ₐ[ZMod ℓ] K₀)
    {Q_inf : Place K₀ (FractionRing (K₀ ⊗[ZMod ℓ] F))}
    (hinf : ∀ g : FractionRing (K₀ ⊗[ZMod ℓ] F),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F K₀ g ∈ Q_inf.integers)
    (hV_eq : corrZeroToEnd hF hex (verschiebungCorr hF hex) = relVerschiebungEnd hF hex)
    (ξ : CastelnuovoCorrespondence.CorrZero hF hex) {s : ℕ} (hs : Even s)
    (hrel : ξ * frobCorr hF hex ^ s = (ℓ ^ (s / 2) : ℕ) • ξ) :
    geomEndToColemanCorrZero hF hex eK₀ (corrZeroToEnd hF hex ξ) * frobeniusCorr ℓ F ^ s =
      (ℓ ^ (s / 2) : ℕ) • geomEndToColemanCorrZero hF hex eK₀ (corrZeroToEnd hF hex ξ) := by
  obtain ⟨hVF, hFV⟩ := verschiebungCorr_mul_frobCorr hF hex
  have hv := verschiebung_pow_of_frob_pow_of_castelnuovo_pos d' hd'_pos Fact.out hs
    (frobCorr hF hex) (verschiebungCorr hF hex) ξ hVF hFV hrel
  have hv_end : corrZeroToEnd hF hex ξ * relVerschiebungEnd hF hex ^ s =
      (ℓ ^ (s / 2) : ℕ) • corrZeroToEnd hF hex ξ := by
    rw [← hV_eq, ← map_pow, ← map_mul, hv, map_nsmul]
  exact geomEndToColemanCorrZero_frobenius_rel_of_verschiebung hF hex eK₀ hinf
    (corrZeroToEnd hF hex ξ) s hv_end

end CorrZeroBridge

end DegreeOnePlacesAndCorrBridge

end PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
