module

public import PaperLib.RingTheory.Perfectoid.IntegralPermanence.Permanence
public import PaperLib.RingTheory.Perfectoid.IntegralPermanence.PreTilt
public import Mathlib.RingTheory.Perfectoid.BDeRham

import Mathlib.Algebra.CharP.Subring
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Regular

/-!
# Principal-Maximal Adic Completions and Fontaine's de Rham Period Rings

1. **Principal-maximal completions**: for `π ∈ D⁰` with
   `(π)` maximal in a commutative ring `D`, every nonzero `x ∈ AdicCompletion (span {π}) D` factors
   uniquely as `u * π̂ ^ k`, making the completion a `(π̂)`-adically complete DVR with uniformizer
   `π̂` and residue field `≃+* D ⧸ (π)`.
2. **Fontaine's `(B_dR⁺, B_dR)`**: (a) `ker θ_R = (ξ)` gives
   `ker(fontaineThetaInvertP R p) = (ξ_{1/p})`, and `fontaineThetaDeRham` extends `θ[1/p]` with
   kernel `(of(ξ_{1/p}))` and is surjective when Frobenius surjects on `ModP R p`; (b) for
   `[CharZero K] [IsPerfectoidField p K]`, `¬IsUnit (p : K°)`, `K°[1/p] ≃+* K`, `BDeRhamPlus K° p`
   is a DVR with residue field `≃+* K`, and `BDeRham K° p` is its fraction field (specialized to
   `ℂ_[p]`); (c) for `[CharP L p]`, `BDeRhamPlus L° p` and `BDeRham L° p` are subsingletons.

## Main declarations

* `AdicCompletion.isAdicComplete_span_algebraMap`, `AdicCompletion.quotientSpanAlgebraMapEquiv`,
  `AdicCompletion.isLocalRing_of_isMaximal`, `AdicCompletion.maximalIdeal_of_isMaximal`,
  `AdicCompletion.residueFieldEquivOfIsMaximal`, `AdicCompletion.unit_eq_of_mul_pow_eq`,
  `AdicCompletion.existsUnique_unit_mul_pow_of_mem_nonZeroDivisors_of_isMaximal`,
  `AdicCompletion.isDomain_of_mem_nonZeroDivisors_of_isMaximal`,
  `AdicCompletion.irreducible_algebraMap_of_mem_nonZeroDivisors_of_isMaximal`,
  `AdicCompletion.isDiscreteValuationRing_of_mem_nonZeroDivisors_of_isMaximal`
* `fontaineThetaInvertP_algebraMap`, `ker_fontaineThetaInvertP_eq_span`,
  `isPrincipal_ker_fontaineThetaInvertP`, `surjective_fontaineThetaInvertP`, `fontaineThetaDeRham`,
  `fontaineThetaDeRham_of`, `surjective_fontaineThetaDeRham`, `ker_fontaineThetaDeRham_eq_span`
* In `TauCeti.Perfectoid.IsPerfectoidField`: `not_isUnit_natCast_powerBoundedSubring`,
  `instFactNotIsUnitNatCastPowerBoundedSubring`, `isLocalizationAway_powerBoundedSubring`,
  `powerBoundedSubringInvertPEquiv`, `instIsDomainBDeRhamPlusPowerBoundedSubring`,
  `instIsDiscreteValuationRingBDeRhamPlusPowerBoundedSubring`, `fontaineThetaDeRhamField`,
  `surjective_fontaineThetaDeRhamField`, `ker_fontaineThetaDeRhamField_eq_maximalIdeal`,
  `bDeRhamPlusQuotientKerEquiv`, `bDeRhamPlusResidueFieldEquiv`,
  `instIsFractionRingBDeRhamPowerBoundedSubring`, `isField_bDeRham_powerBoundedSubring`,
  `bDeRhamEquivFractionRing`, `subsingleton_bDeRhamPlus_powerBoundedSubring_of_charP`,
  `subsingleton_bDeRham_powerBoundedSubring_of_charP`
* `TauCeti.Perfectoid.bDeRham_structure_padicComplex`
-/

public section

open Ideal IsLocalRing TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

namespace AdicCompletion

private abbrev PComp (D : Type*) [CommRing D] (π : D) := AdicCompletion (span {π}) D

section PrincipalCompletion

variable {D : Type*} [CommRing D] {π : D}

private lemma map_span_singleton_algebraMap :
    (span {π}).map (algebraMap D (PComp D π)) = span {algebraMap D (PComp D π) π} := by
  rw [Ideal.map_span, Set.image_singleton]

private lemma ker_evalOneₐ_span_singleton :
    RingHom.ker (evalOneₐ (span {π})).toRingHom = span {algebraMap D (PComp D π) π} := by
  rw [ker_evalOneₐ_eq_map (span {π}) (Submodule.fg_span_singleton π), map_span_singleton_algebraMap]

private lemma eval_span_singleton_eq_zero_iff {n : ℕ} {x : PComp D π} :
    eval (span {π}) D n x = 0 ↔ (algebraMap D (PComp D π) π) ^ n ∣ x := by
  rw [← LinearMap.mem_ker, ← pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton π),
    Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow,
    map_span_singleton_algebraMap, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- `AdicCompletion (Ideal.span {π}) D` is `(algebraMap D _ π)`-adically complete and separated. -/
instance isAdicComplete_span_algebraMap :
    IsAdicComplete (span {algebraMap D (AdicCompletion (span {π}) D) π})
      (AdicCompletion (span {π}) D) :=
  map_span_singleton_algebraMap (π := π) ▸
    isAdicComplete_self (span {π}) (Submodule.fg_span_singleton π)

/-- Canonical ring isomorphism `(AdicCompletion (Ideal.span {π}) D) ⧸ (π̂) ≃+* D ⧸ (π)`. -/
noncomputable def quotientSpanAlgebraMapEquiv :
    AdicCompletion (span {π}) D ⧸ span {algebraMap D (AdicCompletion (span {π}) D) π} ≃+*
      D ⧸ span {π} :=
  (Ideal.quotEquivOfEq (ker_evalOneₐ_span_singleton (π := π)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (evalOneₐ_surjective (span {π})))

/-- Defining evaluation formula for `AdicCompletion.quotientSpanAlgebraMapEquiv`. -/
@[simp, grind =]
theorem quotientSpanAlgebraMapEquiv_mk (x : AdicCompletion (span {π}) D) :
    quotientSpanAlgebraMapEquiv (π := π) (Ideal.Quotient.mk _ x) = evalOneₐ (span {π}) x := by rfl

/-- Inverse evaluation formula for `AdicCompletion.quotientSpanAlgebraMapEquiv` on classes of `D`.
-/
@[simp, grind =]
theorem quotientSpanAlgebraMapEquiv_symm_mk (d : D) :
    (quotientSpanAlgebraMapEquiv (π := π)).symm (Ideal.Quotient.mk _ d) =
      Ideal.Quotient.mk _ (algebraMap D (AdicCompletion (span {π}) D) d) :=
  (quotientSpanAlgebraMapEquiv (π := π)).injective <| by
    rw [RingEquiv.apply_symm_apply, quotientSpanAlgebraMapEquiv_mk, algebraMap_apply, evalOneₐ_of]
    rfl

/-- If `(π)` is maximal in `D`, so is `Ideal.span {algebraMap D _ π}` in the completion. -/
theorem isMaximal_span_algebraMap (hπ_max : (span {π}).IsMaximal) :
    (span {algebraMap D (AdicCompletion (span {π}) D) π}).IsMaximal :=
  map_span_singleton_algebraMap (π := π) ▸
    isMaximal_map_of_le (span {π}) (span {π}) le_rfl (Submodule.fg_span_singleton π)

/-- If `Ideal.span {π}` is maximal in `D`, `AdicCompletion (Ideal.span {π}) D` is a local ring. -/
theorem isLocalRing_of_isMaximal (hπ_max : (span {π}).IsMaximal) :
    IsLocalRing (AdicCompletion (span {π}) D) :=
  let := isMaximal_span_algebraMap hπ_max
  isLocalRing_of_isAdicComplete_maximal (span {algebraMap D (PComp D π) π})

/-- If `Ideal.span {π}` is maximal in `D`, the maximal ideal of `AdicCompletion (Ideal.span {π}) D`
is `Ideal.span {algebraMap D _ π}`. -/
theorem maximalIdeal_of_isMaximal (hπ_max : (span {π}).IsMaximal) :
    let := isLocalRing_of_isMaximal hπ_max
    maximalIdeal (AdicCompletion (span {π}) D) =
      span {algebraMap D (AdicCompletion (span {π}) D) π} :=
  let := isLocalRing_of_isMaximal hπ_max
  (IsLocalRing.eq_maximalIdeal (isMaximal_span_algebraMap hπ_max)).symm

/-- Canonical ring isomorphism `ResidueField (AdicCompletion (Ideal.span {π}) D) ≃+* D ⧸ (π)`. -/
noncomputable def residueFieldEquivOfIsMaximal (hπ_max : (span {π}).IsMaximal) :
    let := isLocalRing_of_isMaximal hπ_max
    ResidueField (AdicCompletion (span {π}) D) ≃+* D ⧸ span {π} :=
  let := isLocalRing_of_isMaximal hπ_max
  (Ideal.quotEquivOfEq (maximalIdeal_of_isMaximal hπ_max)).trans (quotientSpanAlgebraMapEquiv)

/-- Defining formula for `AdicCompletion.residueFieldEquivOfIsMaximal` on residues. -/
@[simp]
theorem residueFieldEquivOfIsMaximal_residue (hπ_max : (span {π}).IsMaximal)
    (x : AdicCompletion (span {π}) D) :
    let := isLocalRing_of_isMaximal hπ_max
    residueFieldEquivOfIsMaximal hπ_max (residue _ x) = evalOneₐ (span {π}) x := by rfl

/-- Inverse evaluation formula for `AdicCompletion.residueFieldEquivOfIsMaximal` on classes of `D`.
-/
@[simp]
theorem residueFieldEquivOfIsMaximal_symm_mk (hπ_max : (span {π}).IsMaximal) (d : D) :
    let := isLocalRing_of_isMaximal hπ_max
    (residueFieldEquivOfIsMaximal hπ_max).symm (Ideal.Quotient.mk _ d) =
      residue _ (algebraMap D _ d) := by
  let := isLocalRing_of_isMaximal hπ_max
  exact (residueFieldEquivOfIsMaximal hπ_max).injective <| by
    rw [RingEquiv.apply_symm_apply, residueFieldEquivOfIsMaximal_residue, algebraMap_apply,
      evalOneₐ_of]
    rfl

private lemma isUnit_iff_not_dvd_of_isMaximal (hπ_max : (span {π}).IsMaximal) {x : PComp D π} :
    IsUnit x ↔ ¬(algebraMap D (PComp D π) π) ∣ x := by
  let := isLocalRing_of_isMaximal hπ_max
  rw [← notMem_maximalIdeal, maximalIdeal_of_isMaximal hπ_max, Ideal.mem_span_singleton]

/-- For `π ∈ D⁰` with `(π)` maximal, every nonzero `x ∈ AdicCompletion (Ideal.span {π}) D` factors
as `u * π̂ ^ k` for a unique `k : ℕ` and a unit `u`. -/
theorem existsUnique_unit_mul_pow_of_mem_nonZeroDivisors_of_isMaximal
    (hπ_reg : π ∈ D⁰) (hπ_max : (span {π}).IsMaximal)
    {x : AdicCompletion (span {π}) D} (hx : x ≠ 0) :
    ∃! k : ℕ, ∃ u : (AdicCompletion (span {π}) D)ˣ,
      x = (u : AdicCompletion (span {π}) D) *
        (algebraMap D (AdicCompletion (span {π}) D) π) ^ k := by
  classical
  set π' := algebraMap D (PComp D π) π
  have hreg : IsRegular π' := (isRegular_iff_mem_nonZeroDivisors.mpr hπ_reg).adicCompletion
  have hex : ∃ n : ℕ, eval (span {π}) D n x ≠ 0 := by
    by_contra! h0; exact hx (AdicCompletion.ext h0)
  let m := Nat.find hex
  have hm_spec : eval (span {π}) D m x ≠ 0 := Nat.find_spec hex
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · exfalso; apply hm_spec; rw [hm0]
      have : Subsingleton (D ⧸ ((span {π}) ^ 0 • ⊤ : Submodule D D)) :=
        Submodule.Quotient.subsingleton_iff.mpr (by simp)
      exact Subsingleton.elim _ _
    · exact hpos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hk_zero : eval (span {π}) D k x = 0 := by
    by_contra hkz; exact Nat.find_min hex (show k < Nat.find hex by omega) hkz
  have hk1_ne : eval (span {π}) D (k + 1) x ≠ 0 := by rwa [show k + 1 = m by omega]
  obtain ⟨u₀, hu₀⟩ := eval_span_singleton_eq_zero_iff.mp hk_zero
  have hu₀_unit : IsUnit u₀ := by
    rw [isUnit_iff_not_dvd_of_isMaximal hπ_max]
    rintro ⟨v, rfl⟩
    exact hk1_ne (eval_span_singleton_eq_zero_iff.mpr ⟨v, by rw [hu₀, pow_succ]; ring⟩)
  have hnot_unit_of_pow_mul {w : (PComp D π)ˣ} {y : PComp D π} {n d : ℕ}
      (heq : π' ^ n * (w : PComp D π) = π' ^ n * (π' ^ (d + 1) * y)) : False := by
    have hw_eq := (hreg.pow n).left heq
    exact (isUnit_iff_not_dvd_of_isMaximal hπ_max).mp w.isUnit
      (hw_eq ▸ pow_succ' π' d ▸ ⟨π' ^ d * y, by ring⟩)
  refine ⟨k, ⟨hu₀_unit.unit, by rw [IsUnit.unit_spec, mul_comm]; exact hu₀⟩, ?_⟩
  rintro j ⟨v, hv⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    refine (hnot_unit_of_pow_mul (w := v) (y := u₀) (n := j) (d := d) ?_).elim
    calc π' ^ j * (v : PComp D π) = x := (mul_comm _ _).trans hv.symm
      _ = π' ^ (j + (d + 1)) * u₀ := by rw [show j + (d + 1) = j + d + 1 by omega]; exact hu₀
      _ = π' ^ j * (π' ^ (d + 1) * u₀) := by rw [pow_add, mul_assoc]
  · rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkj
    refine (hnot_unit_of_pow_mul (w := hu₀_unit.unit) (y := v) (n := k) (d := d) ?_).elim
    calc π' ^ k * (hu₀_unit.unit : PComp D π) = x := by rw [IsUnit.unit_spec]; exact hu₀.symm
      _ = (v : _) * π' ^ (k + (d + 1)) := by rw [show k + (d + 1) = k + d + 1 by omega]; exact hv
      _ = π' ^ k * (π' ^ (d + 1) * (v : _)) := by rw [pow_add]; ring

/-- If `π ∈ D⁰` and `u * π̂ ^ k = v * π̂ ^ k` in `AdicCompletion (span {π}) D`, then `u = v`. -/
theorem unit_eq_of_mul_pow_eq (hπ_reg : π ∈ D⁰) {k : ℕ} {u v : (AdicCompletion (span {π}) D)ˣ}
    (h : (u : AdicCompletion (span {π}) D) * (algebraMap D (AdicCompletion (span {π}) D) π) ^ k =
      (v : AdicCompletion (span {π}) D) * (algebraMap D (AdicCompletion (span {π}) D) π) ^ k) :
    u = v :=
  Units.ext (((isRegular_iff_mem_nonZeroDivisors.mpr hπ_reg).adicCompletion.pow k).right h)

/-- If `π ∈ D⁰` and `(π)` is maximal in `D`, `AdicCompletion (Ideal.span {π}) D` is a domain. -/
theorem isDomain_of_mem_nonZeroDivisors_of_isMaximal
    (hπ_reg : π ∈ D⁰) (hπ_max : (span {π}).IsMaximal) :
    IsDomain (AdicCompletion (span {π}) D) := by
  have : Nontrivial (D ⧸ span {π}) := Ideal.Quotient.nontrivial_iff.mpr hπ_max.ne_top
  have : Nontrivial (PComp D π) := (evalOneₐ (span {π})).toRingHom.domain_nontrivial
  have hreg : IsRegular (algebraMap D (PComp D π) π) :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hπ_reg).adicCompletion
  have : NoZeroDivisors (PComp D π) :=
    ⟨fun {x y} hxy ↦ by
      by_contra! hne
      obtain ⟨k, ⟨u, rfl⟩, -⟩ :=
        existsUnique_unit_mul_pow_of_mem_nonZeroDivisors_of_isMaximal hπ_reg hπ_max hne.1
      obtain ⟨m, ⟨v, rfl⟩, -⟩ :=
        existsUnique_unit_mul_pow_of_mem_nonZeroDivisors_of_isMaximal hπ_reg hπ_max hne.2
      set π' := algebraMap D (PComp D π) π
      have hprod : ((u * v : (PComp D π)ˣ) : PComp D π) * π' ^ (k + m) = 0 := by
        rw [Units.val_mul, pow_add, show (u : PComp D π) * (v : PComp D π) * (π' ^ k * π' ^ m) =
          (u * π' ^ k) * (v * π' ^ m) by ring, hxy]
      have hpow0 : π' ^ (k + m) = 0 := (u * v).isUnit.mul_right_eq_zero.mp hprod
      exact one_ne_zero
        ((hreg.pow (k + m)).left ((mul_one _).trans (hpow0.trans (mul_zero _).symm)))⟩
  exact NoZeroDivisors.to_isDomain _

/-- If `π ∈ D⁰` and `(π)` is maximal in `D`, `algebraMap D _ π` is irreducible in the completion. -/
theorem irreducible_algebraMap_of_mem_nonZeroDivisors_of_isMaximal
    (hπ_reg : π ∈ D⁰) (hπ_max : (span {π}).IsMaximal) :
    Irreducible (algebraMap D (AdicCompletion (span {π}) D) π) :=
  let := isLocalRing_of_isMaximal hπ_max
  let := isDomain_of_mem_nonZeroDivisors_of_isMaximal hπ_reg hπ_max
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    (isRegular_iff_mem_nonZeroDivisors.mpr hπ_reg).adicCompletion.ne_zero
    (maximalIdeal_of_isMaximal hπ_max)

/-- If `π ∈ D⁰` and `(π)` is maximal in `D`, `AdicCompletion (Ideal.span {π}) D` is a DVR. -/
theorem isDiscreteValuationRing_of_mem_nonZeroDivisors_of_isMaximal
    (hπ_reg : π ∈ D⁰) (hπ_max : (span {π}).IsMaximal) :
    let := isDomain_of_mem_nonZeroDivisors_of_isMaximal hπ_reg hπ_max
    IsDiscreteValuationRing (AdicCompletion (span {π}) D) := by
  let := isDomain_of_mem_nonZeroDivisors_of_isMaximal hπ_reg hπ_max
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨algebraMap D (PComp D π) π,
      irreducible_algebraMap_of_mem_nonZeroDivisors_of_isMaximal hπ_reg hπ_max, fun {x} hx ↦ ?_⟩
  obtain ⟨k, ⟨u, rfl⟩, -⟩ :=
    existsUnique_unit_mul_pow_of_mem_nonZeroDivisors_of_isMaximal hπ_reg hπ_max hx
  exact ⟨k, u, mul_comm _ _⟩

end PrincipalCompletion

end AdicCompletion

section BDeRhamGeneral

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

private noncomputable abbrev WittTiltInvP := Localization.Away (p : WittVector p (PreTilt R p))

private noncomputable abbrev bDeRhamSubmonoid : Submonoid (BDeRhamPlus R p) :=
  Submonoid.closure (M := BDeRhamPlus R p)
    (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
      {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}})

namespace TauCeti.Perfectoid

/-- Canonical `W(R♭)[1/p]`-algebra structure on `BDeRhamPlus R p`. -/
noncomputable instance instAlgebraLocalizationAwayBDeRhamPlus :
    Algebra (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) :=
  inferInstanceAs <| Algebra (Localization.Away (p : WittVector p (PreTilt R p)))
    (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))))

/-- Canonical commutative ring structure on `BDeRham R p`. -/
noncomputable instance instCommRingBDeRham : CommRing (BDeRham R p) :=
  inferInstanceAs <| CommRing <| Localization <| Submonoid.closure (M := BDeRhamPlus R p) <|
    AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
      {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}}

/-- Canonical `BDeRhamPlus R p`-algebra structure on `BDeRham R p`. -/
noncomputable instance instAlgebraBDeRhamPlusBDeRham : Algebra (BDeRhamPlus R p) (BDeRham R p) :=
  inferInstanceAs <| Algebra (BDeRhamPlus R p) <| Localization <|
    Submonoid.closure (M := BDeRhamPlus R p) <|
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
        {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}}

/-- Characteristic localization instance on `BDeRham R p` over `BDeRhamPlus R p`. -/
noncomputable instance instIsLocalizationBDeRham :
    IsLocalization (Submonoid.closure (M := BDeRhamPlus R p)
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
        {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}})) (BDeRham R p) :=
  inferInstanceAs <| IsLocalization (Submonoid.closure (M := BDeRhamPlus R p) <|
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
        {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}}) <|
    Localization <| Submonoid.closure (M := BDeRhamPlus R p) <|
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
        {a | RingHom.ker (fontaineThetaInvertP R p) = span {a}}

end TauCeti.Perfectoid

/-- Compatibility of `fontaineThetaInvertP R p` with `WittVector.fontaineTheta R p` on `W(R♭)`. -/
@[simp, grind =]
theorem fontaineThetaInvertP_algebraMap (w : WittVector p (PreTilt R p)) :
    fontaineThetaInvertP R p
        (algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p))) w) =
      algebraMap R (Localization.Away (p : R)) (WittVector.fontaineTheta R p w) :=
  IsLocalization.Away.lift_eq (p : WittVector p (PreTilt R p))
    (by simpa using IsLocalization.Away.algebraMap_isUnit (p : R)) w

/-- Fontaine's de Rham map `θ_dR : BDeRhamPlus R p →+* Localization.Away (p : R)`. -/
noncomputable def fontaineThetaDeRham : BDeRhamPlus R p →+* Localization.Away (p : R) :=
  (RingHom.kerLift (fontaineThetaInvertP R p)).comp
    (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p))).toRingHom

/-- Defining formula for `fontaineThetaDeRham`. -/
theorem fontaineThetaDeRham_def : fontaineThetaDeRham R p =
    (RingHom.kerLift (fontaineThetaInvertP R p)).comp
      (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p))).toRingHom := by rfl

/-- `fontaineThetaDeRham R p` extends `fontaineThetaInvertP R p` along `AdicCompletion.of`. -/
@[simp, grind =]
theorem fontaineThetaDeRham_of (z : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThetaDeRham R p (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ z) =
      fontaineThetaInvertP R p z :=
  RingHom.kerLift_mk (fontaineThetaInvertP R p) z

/-- `fontaineThetaDeRham R p` agrees with `fontaineThetaInvertP R p` on `algebraMap`. -/
@[simp, grind =]
theorem fontaineThetaDeRham_algebraMap (z : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThetaDeRham R p (algebraMap _ (BDeRhamPlus R p) z) = fontaineThetaInvertP R p z := by
  exact RingHom.kerLift_mk (fontaineThetaInvertP R p) z

variable {R p}

/-- Whenever `ker(fontaineTheta R p) = (ξ)`, `ker(fontaineThetaInvertP R p)` is generated by the
image of `ξ` in `W(R♭)[1/p]`. -/
theorem ker_fontaineThetaInvertP_eq_span {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ}) :
    RingHom.ker (fontaineThetaInvertP R p) =
      span {(algebraMap (WittVector p (PreTilt R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) ξ)} := by
  let jW := algebraMap (WittVector p (PreTilt R p)) (WittTiltInvP R p)
  let jR := algebraMap R (Localization.Away (p : R))
  refine le_antisymm (fun z hz ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rw [RingHom.mem_ker] at hz
    obtain ⟨m, w, hzw⟩ := IsLocalization.Away.surj (p : WittVector p (PreTilt R p)) z
    have hθw : jR (WittVector.fontaineTheta R p w) = 0 := by
      have := congrArg (fontaineThetaInvertP R p) hzw
      rw [map_mul, hz, zero_mul, fontaineThetaInvertP_algebraMap] at this
      exact this.symm
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (p : R) (hθw.trans (map_zero _).symm)
    rw [mul_zero] at hk
    have hpw_ker : (p : WittVector p (PreTilt R p)) ^ k * w ∈
        RingHom.ker (WittVector.fontaineTheta R p) := by
      rw [RingHom.mem_ker, map_mul, map_pow, map_natCast]; exact hk
    obtain ⟨y, hy⟩ := mem_span_singleton.mp (hξ ▸ hpw_ker)
    have hp_unit : IsUnit (jW (p : WittVector p (PreTilt R p))) :=
      IsLocalization.Away.algebraMap_isUnit (p : WittVector p (PreTilt R p))
    obtain ⟨u, hu⟩ := hp_unit.pow (m + k)
    refine mem_span_singleton.mpr ⟨jW y * ↑u⁻¹, (hp_unit.pow (m + k)).mul_right_inj.mp ?_⟩
    calc jW (p : _) ^ (m + k) * z
      _ = jW (p : _) ^ k * (z * jW (p : _) ^ m) := by rw [pow_add]; ring
      _ = jW ((p : _) ^ k * w) := by rw [hzw, map_mul, map_pow]
      _ = jW (ξ * y) := by rw [hy]
      _ = jW (p : _) ^ (m + k) * (jW ξ * (jW y * ↑u⁻¹)) := by
          rw [← hu, map_mul]
          calc jW ξ * jW y = jW ξ * jW y * (↑u * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
            _ = ↑u * (jW ξ * (jW y * ↑u⁻¹)) := by ring
  · have hξ0 : WittVector.fontaineTheta R p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ mem_span_singleton_self ξ)
    rw [RingHom.mem_ker, fontaineThetaInvertP_algebraMap, hξ0, map_zero]

/-- Principality of `ker(fontaineTheta R p)` implies principality of `ker(fontaineThetaInvertP)`. -/
theorem isPrincipal_ker_fontaineThetaInvertP
    (h : (RingHom.ker (WittVector.fontaineTheta R p)).IsPrincipal) :
    (RingHom.ker (fontaineThetaInvertP R p)).IsPrincipal := by
  obtain ⟨ξ, hξ⟩ := h
  exact ⟨⟨_, ker_fontaineThetaInvertP_eq_span hξ⟩⟩

/-- Surjectivity of Frobenius on `ModP R p` implies surjectivity of `fontaineThetaInvertP R p`. -/
theorem surjective_fontaineThetaInvertP (hF : Function.Surjective (fun x : ModP R p ↦ x ^ p)) :
    Function.Surjective (fontaineThetaInvertP R p) := by
  have hsurj : Function.Surjective (WittVector.fontaineTheta R p) :=
    _root_.surjective_fontaineTheta (fun y ↦ by simpa only [frobenius_def] using hF y)
  intro z
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (p : R) z
  obtain ⟨w, rfl⟩ := hsurj r
  let jW := algebraMap (WittVector p (PreTilt R p)) (WittTiltInvP R p)
  let jR := algebraMap R (Localization.Away (p : R))
  obtain ⟨u, hu⟩ :=
    (IsLocalization.Away.algebraMap_isUnit (S := WittTiltInvP R p)
      (p : WittVector p (PreTilt R p))).pow m
  refine ⟨jW w * ↑u⁻¹, (IsLocalization.Away.algebraMap_pow_isUnit
    (S := Localization.Away (p : R)) (p : R) m).mul_left_inj.mp ?_⟩
  have hmap_u : fontaineThetaInvertP R p ↑u = jR (p : R) ^ m := by
    rw [hu, map_pow, fontaineThetaInvertP_algebraMap, map_natCast]
  calc fontaineThetaInvertP R p (jW w * ↑u⁻¹) * jR (p : R) ^ m
    _ = fontaineThetaInvertP R p (jW w * (↑u⁻¹ * ↑u)) := by rw [← hmap_u, ← map_mul, mul_assoc]
    _ = jR (WittVector.fontaineTheta R p w) := by
        rw [u.inv_mul, mul_one, fontaineThetaInvertP_algebraMap]
    _ = z * jR (p : R) ^ m := hr.symm

/-- Surjectivity of Frobenius on `ModP R p` implies surjectivity of `fontaineThetaDeRham R p`. -/
theorem surjective_fontaineThetaDeRham (hF : Function.Surjective (fun x : ModP R p ↦ x ^ p)) :
    Function.Surjective (fontaineThetaDeRham R p) := fun z ↦
  let ⟨w, hw⟩ := surjective_fontaineThetaInvertP hF z
  ⟨AdicCompletion.of _ _ w, (fontaineThetaDeRham_of R p w).trans hw⟩

/-- Whenever `ker(fontaineTheta R p) = (ξ)`, `ker(fontaineThetaDeRham R p)` is generated by the
completion image of `ξ_{1/p}` in `BDeRhamPlus R p`. -/
theorem ker_fontaineThetaDeRham_eq_span {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta R p) = span {ξ}) :
    RingHom.ker (fontaineThetaDeRham R p) =
      span {(AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _
        (algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p))) ξ))} := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let D := WittTiltInvP R p
  have hfg : I.FG := by
    rw [show I = _ from ker_fontaineThetaInvertP_eq_span hξ]; exact Submodule.fg_span_singleton _
  have hmap : RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom =
      span {(AdicCompletion.of I D (algebraMap (WittVector p (PreTilt R p)) D ξ))} := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map I hfg]
    conv_lhs => arg 2; rw [show I = _ from ker_fontaineThetaInvertP_eq_span hξ]
    rw [Ideal.map_span, Set.image_singleton]; rfl
  refine Ideal.ext fun x ↦ ?_
  have h1 : x ∈ RingHom.ker (fontaineThetaDeRham R p) ↔
      (AdicCompletion.evalOneₐ I).toRingHom x = 0 :=
    map_eq_zero_iff (RingHom.kerLift (fontaineThetaInvertP R p))
      (RingHom.kerLift_injective (fontaineThetaInvertP R p))
  exact h1.trans (Ideal.ext_iff.mp hmap x)

end BDeRhamGeneral

section Helpers

private lemma isDomain_adicCompletion_of_eq_span {D : Type*} [CommRing D] {I : Ideal D} {π : D}
    (hI : I = span {π}) (hreg : π ∈ D⁰) (hmax : (span {π}).IsMaximal) :
    IsDomain (AdicCompletion I D) :=
  hI ▸ AdicCompletion.isDomain_of_mem_nonZeroDivisors_of_isMaximal hreg hmax

private lemma isDVR_adicCompletion_of_eq_span {D : Type*} [CommRing D] {I : Ideal D} {π : D}
    (hI : I = span {π}) (hreg : π ∈ D⁰) (hmax : (span {π}).IsMaximal)
    [IsDomain (AdicCompletion I D)] : IsDiscreteValuationRing (AdicCompletion I D) := by
  subst hI
  exact AdicCompletion.isDiscreteValuationRing_of_mem_nonZeroDivisors_of_isMaximal hreg hmax

private lemma irreducible_of_adicCompletion_of_eq_span {D : Type*} [CommRing D] {I : Ideal D}
    {π : D} (hI : I = span {π}) (hreg : π ∈ D⁰) (hmax : (span {π}).IsMaximal) :
    Irreducible (AdicCompletion.of I D π) :=
  hI ▸ AdicCompletion.irreducible_algebraMap_of_mem_nonZeroDivisors_of_isMaximal hreg hmax

private lemma of_ne_zero_of_eq_span {D : Type*} [CommRing D] {I : Ideal D} {π a : D}
    (hI : I = span {π}) (hreg : π ∈ D⁰) (hmax : (span {π}).IsMaximal) (ha : I = span {a}) :
    AdicCompletion.of I D a ≠ 0 := by
  subst hI
  have hϖ := AdicCompletion.irreducible_algebraMap_of_mem_nonZeroDivisors_of_isMaximal hreg hmax
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (ha ▸ mem_span_singleton_self π)
  intro h0
  have hc_eq : algebraMap D (AdicCompletion (span {π}) D) π =
      algebraMap D (AdicCompletion (span {π}) D) a *
        algebraMap D (AdicCompletion (span {π}) D) c := by rw [← map_mul, ← hc]
  have ha0 : algebraMap D (AdicCompletion (span {π}) D) a = 0 := h0
  exact hϖ.ne_zero (by rw [hc_eq, ha0, zero_mul])

end Helpers

namespace TauCeti.Perfectoid.IsPerfectoidField

section AnyChar

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsPerfectoidField p K]

/-- In `K° = powerBoundedSubring K` of any perfectoid field `K` at `p`, `p` is not a unit. -/
theorem not_isUnit_natCast_powerBoundedSubring : ¬IsUnit (p : powerBoundedSubring K) :=
  IsIntegralPerfectoid.not_isUnit_natCast (p := p) (A := powerBoundedSubring K)

/-- `Fact` instance supplying `¬IsUnit (p : powerBoundedSubring K)` for `BDeRhamPlus`/`BDeRham`. -/
instance instFactNotIsUnitNatCastPowerBoundedSubring :
    Fact (¬IsUnit (p : powerBoundedSubring K)) :=
  ⟨not_isUnit_natCast_powerBoundedSubring⟩

end AnyChar
private abbrev IntRing (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  powerBoundedSubring K

section CharZero

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [CharZero K] [IsPerfectoidField p K]

/-- If `CharZero K`, `K` is the localization of `K° = powerBoundedSubring K` away from `p`. -/
theorem isLocalizationAway_powerBoundedSubring :
    IsLocalization.Away (p : powerBoundedSubring K) K :=
  have hpu : IsPseudoUniformizer (p : K) := isPseudoUniformizer_iff_norm_lt_one.mpr
    ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, norm_natCast_lt_one p K⟩
  (powerBoundedSubring K).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring K)
    (p : powerBoundedSubring K) hpu.isTopologicallyNilpotent hpu.isUnit

/-- Canonical ring isomorphism `K°[1/p] ≃+* K` for a characteristic-zero perfectoid field `K`. -/
noncomputable def powerBoundedSubringInvertPEquiv :
    Localization.Away (p : powerBoundedSubring K) ≃+* K :=
  let := isLocalizationAway_powerBoundedSubring (p := p) (K := K)
  (IsLocalization.algEquiv (Submonoid.powers (p : powerBoundedSubring K))
    (Localization.Away (p : powerBoundedSubring K)) K).toRingEquiv

/-- Defining relation for `powerBoundedSubringInvertPEquiv` via `IsLocalization.algEquiv`. -/
theorem powerBoundedSubringInvertPEquiv_def :
    powerBoundedSubringInvertPEquiv (p := p) (K := K) =
      let := isLocalizationAway_powerBoundedSubring (p := p) (K := K)
      (IsLocalization.algEquiv (Submonoid.powers (p : powerBoundedSubring K)) _ K).toRingEquiv := by
  rfl

/-- Evaluating `powerBoundedSubringInvertPEquiv` on `algebraMap _ _ x` yields `(x : K)`. -/
@[simp, grind =]
theorem powerBoundedSubringInvertPEquiv_algebraMap (x : powerBoundedSubring K) :
    powerBoundedSubringInvertPEquiv (p := p) (K := K) (algebraMap _ _ x) = (x : K) :=
  let := isLocalizationAway_powerBoundedSubring (p := p) (K := K)
  (IsLocalization.algEquiv (Submonoid.powers (p : IntRing K)) _ K).commutes x

/-- Evaluating `powerBoundedSubringInvertPEquiv.symm` on `(x : K)` yields `algebraMap _ _ x`. -/
@[simp, grind =]
theorem powerBoundedSubringInvertPEquiv_symm_coe (x : powerBoundedSubring K) :
    (powerBoundedSubringInvertPEquiv (p := p) (K := K)).symm (x : K) = algebraMap _ _ x :=
  (powerBoundedSubringInvertPEquiv (p := p) (K := K)).injective <| by
    rw [RingEquiv.apply_symm_apply, powerBoundedSubringInvertPEquiv_algebraMap]

private lemma exists_regular_maximal_generator_ker_fontaineThetaInvertP :
    ∃ π : WittTiltInvP (IntRing K) p, RingHom.ker (fontaineThetaInvertP (IntRing K) p) = span {π} ∧
      π ∈ (WittTiltInvP (IntRing K) p)⁰ ∧ (span {π}).IsMaximal := by
  obtain ⟨ξ, hξ⟩ := IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := p) (A := IntRing K)
  have hker_eq := ker_fontaineThetaInvertP_eq_span hξ
  refine ⟨algebraMap _ _ ξ, hker_eq, IsLocalization.nonZeroDivisors_le_comap
    (Submonoid.powers (p : WittVector p (PreTilt (IntRing K) p))) (WittTiltInvP (IntRing K) p)
    (IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξ), ?_⟩
  let e := powerBoundedSubringInvertPEquiv (p := p) (K := K)
  let φ : WittTiltInvP (IntRing K) p →+* K := e.toRingHom.comp (fontaineThetaInvertP (IntRing K) p)
  have hF : Function.Surjective (fun x : ModP (IntRing K) p ↦ x ^ p) :=
    @IsIntegralPerfectoid.frobenius_surjective p ‹_› (IntRing K) _ inferInstance
  have hker : RingHom.ker φ = span {algebraMap _ _ ξ} :=
    (Ideal.ext fun _ ↦ map_eq_zero_iff e e.injective).trans hker_eq
  exact hker ▸ RingHom.ker_isMaximal_of_surjective φ
    (e.surjective.comp (surjective_fontaineThetaInvertP hF))

/-- Over a characteristic-zero perfectoid field `K`, `BDeRhamPlus K° p` is an integral domain. -/
instance instIsDomainBDeRhamPlusPowerBoundedSubring :
    IsDomain (BDeRhamPlus (powerBoundedSubring K) p) := by
  obtain ⟨_, hI, hreg, hmax⟩ :=
    exists_regular_maximal_generator_ker_fontaineThetaInvertP (p := p) (K := K)
  exact isDomain_adicCompletion_of_eq_span hI hreg hmax

/-- Over a characteristic-zero perfectoid field `K`, `BDeRhamPlus K° p` is a DVR. -/
instance instIsDiscreteValuationRingBDeRhamPlusPowerBoundedSubring :
    IsDiscreteValuationRing (BDeRhamPlus (powerBoundedSubring K) p) := by
  obtain ⟨π, hI, hreg, hmax⟩ :=
    exists_regular_maximal_generator_ker_fontaineThetaInvertP (p := p) (K := K)
  have : IsDomain (AdicCompletion (RingHom.ker (fontaineThetaInvertP (powerBoundedSubring K) p))
      (WittTiltInvP (powerBoundedSubring K) p)) :=
    instIsDomainBDeRhamPlusPowerBoundedSubring (p := p) (K := K)
  exact isDVR_adicCompletion_of_eq_span hI hreg hmax

/-- Fontaine's field-valued de Rham homomorphism `θ_dR : BDeRhamPlus K° p →+* K`. -/
noncomputable def fontaineThetaDeRhamField : BDeRhamPlus (powerBoundedSubring K) p →+* K :=
  (powerBoundedSubringInvertPEquiv (p := p) (K := K)).toRingHom.comp
    (fontaineThetaDeRham (powerBoundedSubring K) p)

/-- Defining formula for `fontaineThetaDeRhamField`. -/
theorem fontaineThetaDeRhamField_def : fontaineThetaDeRhamField (p := p) (K := K) =
    (powerBoundedSubringInvertPEquiv (p := p) (K := K)).toRingHom.comp
      (fontaineThetaDeRham (powerBoundedSubring K) p) := by rfl

/-- Evaluating `fontaineThetaDeRhamField` applies `powerBoundedSubringInvertPEquiv` to
`fontaineThetaDeRham`. -/
@[grind =]
theorem fontaineThetaDeRhamField_apply (x : BDeRhamPlus (powerBoundedSubring K) p) :
    fontaineThetaDeRhamField (p := p) (K := K) x =
      powerBoundedSubringInvertPEquiv (p := p) (K := K)
        (fontaineThetaDeRham (powerBoundedSubring K) p x) := by rfl

/-- Evaluating `fontaineThetaDeRhamField` on `AdicCompletion.of _ _ z` applies
`powerBoundedSubringInvertPEquiv` to `fontaineThetaInvertP _ p z`. -/
@[simp, grind =]
theorem fontaineThetaDeRhamField_of
    (z : Localization.Away (p : WittVector p (PreTilt (powerBoundedSubring K) p))) :
    fontaineThetaDeRhamField (p := p) (K := K) (AdicCompletion.of _ _ z) =
      powerBoundedSubringInvertPEquiv (p := p) (K := K)
        (fontaineThetaInvertP (powerBoundedSubring K) p z) :=
  congrArg (powerBoundedSubringInvertPEquiv (p := p) (K := K)) (fontaineThetaDeRham_of _ p z)

/-- `fontaineThetaDeRhamField` is surjective onto `K`. -/
theorem surjective_fontaineThetaDeRhamField :
    Function.Surjective (fontaineThetaDeRhamField (p := p) (K := K)) :=
  have hF : Function.Surjective (fun x : ModP (powerBoundedSubring K) p ↦ x ^ p) :=
    @IsIntegralPerfectoid.frobenius_surjective p ‹_› (powerBoundedSubring K) _ inferInstance
  (powerBoundedSubringInvertPEquiv (p := p) (K := K)).surjective.comp
    (surjective_fontaineThetaDeRham hF)

/-- `ker(fontaineThetaDeRhamField)` is the maximal ideal of `BDeRhamPlus K° p`. -/
theorem ker_fontaineThetaDeRhamField_eq_maximalIdeal :
    RingHom.ker (fontaineThetaDeRhamField (p := p) (K := K)) = maximalIdeal _ :=
  IsLocalRing.ker_eq_maximalIdeal _ surjective_fontaineThetaDeRhamField

/-- Canonical ring isomorphism `(BDeRhamPlus K° p) ⧸ ker(θ_dR) ≃+* K`. -/
noncomputable def bDeRhamPlusQuotientKerEquiv :
    BDeRhamPlus (powerBoundedSubring K) p ⧸
      RingHom.ker (fontaineThetaDeRhamField (p := p) (K := K)) ≃+* K :=
  RingHom.quotientKerEquivOfSurjective surjective_fontaineThetaDeRhamField

/-- Defining evaluation formula for `bDeRhamPlusQuotientKerEquiv`. -/
@[simp, grind =]
theorem bDeRhamPlusQuotientKerEquiv_mk (x : BDeRhamPlus (powerBoundedSubring K) p) :
    bDeRhamPlusQuotientKerEquiv (p := p) (K := K) (Ideal.Quotient.mk _ x) =
      fontaineThetaDeRhamField (p := p) (K := K) x := by rfl

/-- Applying `bDeRhamPlusQuotientKerEquiv.symm` to `fontaineThetaDeRhamField x` recovers the
quotient class of `x`. -/
@[simp, grind =]
theorem bDeRhamPlusQuotientKerEquiv_symm_fontaineThetaDeRhamField
    (x : BDeRhamPlus (powerBoundedSubring K) p) :
    (bDeRhamPlusQuotientKerEquiv (p := p) (K := K)).symm
      (fontaineThetaDeRhamField (p := p) (K := K) x) = Ideal.Quotient.mk _ x :=
  (bDeRhamPlusQuotientKerEquiv (p := p) (K := K)).symm_apply_apply (Ideal.Quotient.mk _ x)

/-- Canonical ring isomorphism `ResidueField (BDeRhamPlus K° p) ≃+* K`. -/
noncomputable def bDeRhamPlusResidueFieldEquiv :
    ResidueField (BDeRhamPlus (powerBoundedSubring K) p) ≃+* K :=
  (Ideal.quotEquivOfEq (ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := p) (K := K)).symm).trans
    (bDeRhamPlusQuotientKerEquiv (p := p) (K := K))

/-- Defining evaluation formula for `bDeRhamPlusResidueFieldEquiv` on residues. -/
@[simp, grind =]
theorem bDeRhamPlusResidueFieldEquiv_residue (x : BDeRhamPlus (powerBoundedSubring K) p) :
    bDeRhamPlusResidueFieldEquiv (p := p) (K := K) (residue _ x) =
      fontaineThetaDeRhamField (p := p) (K := K) x := by rfl

/-- Applying `bDeRhamPlusResidueFieldEquiv.symm` to `fontaineThetaDeRhamField x` recovers the
residue class of `x`. -/
@[simp, grind =]
theorem bDeRhamPlusResidueFieldEquiv_symm_fontaineThetaDeRhamField
    (x : BDeRhamPlus (powerBoundedSubring K) p) :
    (bDeRhamPlusResidueFieldEquiv (p := p) (K := K)).symm
      (fontaineThetaDeRhamField (p := p) (K := K) x) = residue _ x :=
  (bDeRhamPlusResidueFieldEquiv (p := p) (K := K)).symm_apply_apply (residue _ x)

/-- Over a characteristic-zero perfectoid field `K`, `BDeRham K° p` is the fraction ring of
`BDeRhamPlus K° p`. -/
noncomputable instance instIsFractionRingBDeRhamPowerBoundedSubring :
    IsFractionRing (BDeRhamPlus (powerBoundedSubring K) p) (BDeRham (powerBoundedSubring K) p) := by
  let I := RingHom.ker (fontaineThetaInvertP (powerBoundedSubring K) p)
  obtain ⟨π, hI, hreg, hmax⟩ :=
    exists_regular_maximal_generator_ker_fontaineThetaInvertP (p := p) (K := K)
  let ϖ : BDeRhamPlus (powerBoundedSubring K) p := AdicCompletion.of I _ π
  have hϖ : Irreducible ϖ := irreducible_of_adicCompletion_of_eq_span hI hreg hmax
  have hpow : Submonoid.powers ϖ ≤ bDeRhamSubmonoid (powerBoundedSubring K) p :=
    Submonoid.powers_le.mpr (Submonoid.subset_closure ⟨π, hI, rfl⟩)
  have hle : bDeRhamSubmonoid (powerBoundedSubring K) p ≤
      (BDeRhamPlus (powerBoundedSubring K) p)⁰ := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (of_ne_zero_of_eq_span hI hreg hmax ha)
  refine IsLocalization.of_le_of_exists_dvd (bDeRhamSubmonoid (powerBoundedSubring K) p)
    (BDeRhamPlus (powerBoundedSubring K) p)⁰ hle fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero hx) hϖ
  exact ⟨ϖ ^ n, hpow ⟨n, rfl⟩, hn.dvd⟩

/-- Over a characteristic-zero perfectoid field `K`, `BDeRham K° p` is a field. -/
theorem isField_bDeRham_powerBoundedSubring : IsField (BDeRham (powerBoundedSubring K) p) :=
  (IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring K) p)).toIsField

/-- Canonical `BDeRhamPlus K° p`-algebra isomorphism with `FractionRing (BDeRhamPlus K° p)`. -/
noncomputable def bDeRhamEquivFractionRing :
    BDeRham (powerBoundedSubring K) p ≃ₐ[BDeRhamPlus (powerBoundedSubring K) p]
      FractionRing (BDeRhamPlus (powerBoundedSubring K) p) :=
  IsLocalization.algEquiv (BDeRhamPlus (powerBoundedSubring K) p)⁰
    (BDeRham (powerBoundedSubring K) p) (FractionRing (BDeRhamPlus (powerBoundedSubring K) p))

/-- Defining formula for `bDeRhamEquivFractionRing`. -/
theorem bDeRhamEquivFractionRing_def : bDeRhamEquivFractionRing (p := p) (K := K) =
    IsLocalization.algEquiv (BDeRhamPlus (powerBoundedSubring K) p)⁰ _ (FractionRing _) := by rfl

/-- `bDeRhamEquivFractionRing` commutes with the canonical `BDeRhamPlus K° p`-algebra maps. -/
@[grind =]
theorem bDeRhamEquivFractionRing_algebraMap (x : BDeRhamPlus (powerBoundedSubring K) p) :
    bDeRhamEquivFractionRing (p := p) (K := K) (algebraMap _ _ x) = algebraMap _ _ x :=
  (bDeRhamEquivFractionRing (p := p) (K := K)).commutes x

/-- `bDeRhamEquivFractionRing.symm` commutes with the canonical `BDeRhamPlus K° p`-algebra maps. -/
@[grind =]
theorem bDeRhamEquivFractionRing_symm_algebraMap (x : BDeRhamPlus (powerBoundedSubring K) p) :
    (bDeRhamEquivFractionRing (p := p) (K := K)).symm (algebraMap _ _ x) = algebraMap _ _ x :=
  (bDeRhamEquivFractionRing (p := p) (K := K)).symm.commutes x

end CharZero

section CharP

variable {p : ℕ} [Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CompleteSpace L] [CharP L p] [IsPerfectoidField p L]

/-- Over a characteristic-`p` perfectoid field `L`, `BDeRhamPlus L° p` is a subsingleton. -/
instance subsingleton_bDeRhamPlus_powerBoundedSubring_of_charP :
    Subsingleton (BDeRhamPlus (powerBoundedSubring L) p) := by
  have : IsReduced (powerBoundedSubring L) :=
    isReduced_of_injective (powerBoundedSubring L).subtype (powerBoundedSubring L).subtype_injective
  have hker_theta : RingHom.ker (WittVector.fontaineTheta (powerBoundedSubring L) p) =
      span {(p : WittVector p (PreTilt (powerBoundedSubring L) p))} :=
    WittVector.ker_fontaineTheta_eq_span_p
  have hker_inv : RingHom.ker (fontaineThetaInvertP (powerBoundedSubring L) p) = ⊤ := by
    rw [ker_fontaineThetaInvertP_eq_span hker_theta, Ideal.span_singleton_eq_top]
    exact IsLocalization.Away.algebraMap_isUnit (S := WittTiltInvP (powerBoundedSubring L) p)
      (p : WittVector p (PreTilt (powerBoundedSubring L) p))
  have hhaus : IsHausdorff (⊤ : Ideal (WittTiltInvP (powerBoundedSubring L) p))
      (AdicCompletion (RingHom.ker (fontaineThetaInvertP (powerBoundedSubring L) p))
        (WittTiltInvP (powerBoundedSubring L) p)) := by
    rw [← hker_inv]; infer_instance
  exact hhaus.subsingleton

/-- Over a characteristic-`p` perfectoid field `L`, `BDeRham L° p` is a subsingleton. -/
instance subsingleton_bDeRham_powerBoundedSubring_of_charP :
    Subsingleton (BDeRham (powerBoundedSubring L) p) :=
  have h0 : (0 : BDeRhamPlus (powerBoundedSubring L) p) = 1 := Subsingleton.elim _ _
  IsLocalization.subsingleton (R := BDeRhamPlus (powerBoundedSubring L) p)
    (S := BDeRham (powerBoundedSubring L) p) (M := bDeRhamSubmonoid (powerBoundedSubring L) p)
    (h0 ▸ Submonoid.one_mem _)

end CharP

end TauCeti.Perfectoid.IsPerfectoidField

namespace TauCeti.Perfectoid

/-- Explicit `[Nontrivial]` specialization of the de Rham period-ring structure to `ℂ_[p]`:
`BDeRhamPlus (powerBoundedSubring ℂ_[p]) p` is a DVR with residue field `≃+* ℂ_[p]` and
`BDeRham (powerBoundedSubring ℂ_[p]) p` is its fraction field. -/
theorem bDeRham_structure_padicComplex (p : ℕ) [Fact p.Prime] :
    Nontrivial (BDeRhamPlus (powerBoundedSubring ℂ_[p]) p) ∧
    IsDomain (BDeRhamPlus (powerBoundedSubring ℂ_[p]) p) ∧
    IsDiscreteValuationRing (BDeRhamPlus (powerBoundedSubring ℂ_[p]) p) ∧
    Nonempty (ResidueField (BDeRhamPlus (powerBoundedSubring ℂ_[p]) p) ≃+* ℂ_[p]) ∧
    Nontrivial (BDeRham (powerBoundedSubring ℂ_[p]) p) ∧
    IsFractionRing (BDeRhamPlus (powerBoundedSubring ℂ_[p]) p)
      (BDeRham (powerBoundedSubring ℂ_[p]) p) ∧
    IsField (BDeRham (powerBoundedSubring ℂ_[p]) p) := by
  have hfield := IsPerfectoidField.isField_bDeRham_powerBoundedSubring (p := p) (K := ℂ_[p])
  exact ⟨inferInstance, inferInstance, inferInstance,
    ⟨IsPerfectoidField.bDeRhamPlusResidueFieldEquiv (p := p) (K := ℂ_[p])⟩,
    hfield.toField.toNontrivial, inferInstance, hfield⟩

end TauCeti.Perfectoid
