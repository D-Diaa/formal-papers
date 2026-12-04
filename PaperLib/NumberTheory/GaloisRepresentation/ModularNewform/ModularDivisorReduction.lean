module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurvePicard
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.RingTheory.Henselian.Section

import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Smooth Proper Point and Divisor Reduction on `X₁(L)`

For an integer level `L ≥ 4`, a rational prime `ℓ ∤ L`, and a prime ideal `Q` of
`𝓞 (AlgebraicClosure ℚ)` lying over `(ℓ)` with residue field `k_Q := ResidueFieldAt Q` and
strict Henselian local ring `W_Q := LocalRingAt Q`, this module constructs the smooth proper
specialization of points and divisors on `X₁(L)`:

1. **Valuation-ring structure on `W_Q` and algebraically closed residue field `k_Q`**:
   - `zLocAtToLocalRingAt`, `localRingAtToResidueFieldAt`, `localRingAtResidueEquiv`.
   - `isFractionRing_localRingAt` and `valuationRing_localRingAt`: `W_Q` is a valuation ring with
     fraction field `AlgebraicClosure ℚ`.
   - `isAlgClosed_residueFieldAt_quot`: `k_Q` (with Mathlib's `Ideal.Quotient.field Q`) is
     algebraically closed.
2. **Smooth Henselian lifting**:
   - `exists_lift_smooth_localRingAt`, `exists_lift_x1Model_localRingAt`, and
     `exists_lift_y1CoordRing_algHom_localRingAt`.
3. **Point and divisor reduction (`redPlace`, `redDivisor`)**:
   - Using the valuative criterion for the proper `W_Q`-model `X₁(L)_{W_Q}`, every place `v` of
     `Y1FunctionField (AlgebraicClosure ℚ) L` lifts uniquely to a `W_Q`-section `s̃_v` and
     reduces to a place `redPlace Q v` of `Y1FunctionField k_Q L`.
   - `redPlace_surjective`, `redPlace_affinePoint_compat`, `redDivisor_nonneg`, and
     `degree_redDivisor`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Order IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard
open scoped NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction

/-! ### 1. Valuation Ring `LocalRingAt Q` and Residue Field `ResidueFieldAt Q` -/

/-- Scoped diamond-free `Field` instance on `ResidueFieldAt Q := 𝓞 ℚ̄ ⧸ Q` via
`Ideal.Quotient.field Q`, whose underlying `CommRing` is `Ideal.Quotient.commRing Q`. -/
@[instance_reducible]
noncomputable scoped instance instFieldResidueFieldAt (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsMaximal] : Field (ResidueFieldAt Q) :=
  Ideal.Quotient.field Q

section ValuationRingAndResidue

variable {ℓ : ℕ} [Fact ℓ.Prime] (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]

/-- Canonical ring homomorphism `ℤ_{(ℓ)} →+* LocalRingAt Q`. -/
noncomputable def zLocAtToLocalRingAt : ZLocAt ℓ →+* LocalRingAt Q :=
  IsLocalization.lift (M := (intPrimeIdeal ℓ).primeCompl)
    (g := (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q)).comp
      (algebraMap ℤ (𝓞 (AlgebraicClosure ℚ))))
    fun s ↦ by
      have hsQ : algebraMap ℤ (𝓞 (AlgebraicClosure ℚ)) s.1 ∉ Q := by
        intro hmem
        have hunder : s.1 ∈ Q.under ℤ := hmem
        rw [← Ideal.LiesOver.over (P := Q) (p := Ideal.span {(ℓ : ℤ)})] at hunder
        rw [Ideal.mem_span_singleton] at hunder
        obtain ⟨k, hk⟩ := hunder
        have hu : IsUnit (zLocAtToZMod ℓ (algebraMap ℤ (ZLocAt ℓ) s.1)) :=
          (IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) s).map
            (zLocAtToZMod ℓ)
        have h0 : zLocAtToZMod ℓ (algebraMap ℤ (ZLocAt ℓ) s.1) = 0 := by
          rw [eq_intCast, map_intCast, hk, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero,
            zero_mul]
        exact hu.ne_zero h0
      exact IsLocalization.map_units (LocalRingAt Q) (⟨_, hsQ⟩ : Q.primeCompl)

theorem zLocAtToLocalRingAt_comp_toAlgClosure :
    (localRingAtToAlgClosure Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q) =
      algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) := by
  refine IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl ?_
  ext n
  simp

theorem algebraMap_zLocAt_algClosure_eq :
    algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) = zLocAtToCharZero ℓ (AlgebraicClosure ℚ) := by
  refine IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl ?_
  ext n
  simp

/-- Canonical quotient map `LocalRingAt Q →+* ResidueFieldAt Q`. -/
noncomputable def localRingAtToResidueFieldAt [Q.IsMaximal] :
    LocalRingAt Q →+* ResidueFieldAt Q :=
  IsLocalization.lift (M := Q.primeCompl) (g := Ideal.Quotient.mk Q) fun s ↦
    isUnit_iff_ne_zero.mpr (by
      intro h0
      exact s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0))

@[simp]
theorem localRingAtToResidueFieldAt_algebraMap [Q.IsMaximal] (x : 𝓞 (AlgebraicClosure ℚ)) :
    localRingAtToResidueFieldAt Q (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x) =
      Ideal.Quotient.mk Q x := by
  unfold localRingAtToResidueFieldAt
  exact IsLocalization.lift_eq (M := Q.primeCompl) _ x

theorem localRingAtToResidueFieldAt_surjective [Q.IsMaximal] :
    Function.Surjective (localRingAtToResidueFieldAt Q) := fun y ↦ by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap _ _ x, localRingAtToResidueFieldAt_algebraMap Q x⟩

theorem zLocAtToLocalRingAt_comp_toResidueFieldAt [Q.IsMaximal] :
    let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
    (localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q) =
      zLocAtToCharP (ResidueFieldAt Q) ℓ := by
  let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  refine IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl ?_
  ext n
  simp

/-- Canonical ring equivalence `IsLocalRing.ResidueField (LocalRingAt Q) ≃+* ResidueFieldAt Q`. -/
noncomputable def localRingAtResidueEquiv [Q.IsMaximal] :
    IsLocalRing.ResidueField (LocalRingAt Q) ≃+* ResidueFieldAt Q :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal Q (LocalRingAt Q)).symm.toRingEquiv

@[simp]
theorem localRingAtResidueEquiv_residue [Q.IsMaximal] (x : LocalRingAt Q) :
    localRingAtResidueEquiv Q (IsLocalRing.residue (LocalRingAt Q) x) =
      localRingAtToResidueFieldAt Q x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl x
  have hsne : Ideal.Quotient.mk Q s.1 ≠ 0 :=
    fun h0 ↦ s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hmul : (localRingAtResidueEquiv Q) (IsLocalRing.residue (LocalRingAt Q)
        (IsLocalization.mk' (LocalRingAt Q) a s)) * Ideal.Quotient.mk Q s.1 =
      Ideal.Quotient.mk Q a := by
    change (IsLocalization.AtPrime.equivQuotMaximalIdeal Q (LocalRingAt Q)).symm
        (Ideal.Quotient.mk (maximalIdeal (LocalRingAt Q))
          (IsLocalization.mk' (LocalRingAt Q) a s)) * Ideal.Quotient.mk Q s.1 =
      Ideal.Quotient.mk Q a
    rw [IsLocalization.AtPrime.equivQuotMaximalIdeal_symm_apply_mk Q (LocalRingAt Q) a s,
      mul_assoc, inv_mul_cancel₀ hsne, mul_one]
  have hmul' : localRingAtToResidueFieldAt Q (IsLocalization.mk' (LocalRingAt Q) a s) *
      Ideal.Quotient.mk Q s.1 = Ideal.Quotient.mk Q a := by
    rw [← localRingAtToResidueFieldAt_algebraMap Q s.1, ← map_mul,
      IsLocalization.mk'_spec, localRingAtToResidueFieldAt_algebraMap]
  exact mul_right_cancel₀ hsne (hmul.trans hmul'.symm)

omit [Q.IsPrime] in
/-- Diamond-free `IsAlgClosed (ResidueFieldAt Q)` with Mathlib's `Ideal.Quotient.field Q`. -/
theorem isAlgClosed_residueFieldAt_quot [Q.IsMaximal] :
    IsAlgClosed (ResidueFieldAt Q) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr ↦ ?_
  let d := p.natDegree
  let F : Polynomial (𝓞 (AlgebraicClosure ℚ)) :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d,
      Polynomial.C (Quotient.out (p.coeff i)) * Polynomial.X ^ i
  have hF_lt : (∑ i ∈ Finset.range d,
      Polynomial.C (Quotient.out (p.coeff i)) * Polynomial.X ^ i :
        Polynomial (𝓞 (AlgebraicClosure ℚ))).degree < d := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (by exact_mod_cast Finset.mem_range.mp hi)
  have hFmonic : F.Monic := Polynomial.monic_X_pow_add hF_lt
  have hFdeg : F.natDegree = d :=
    Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_add_eq_left_of_degree_lt
        (by simpa [Polynomial.degree_X_pow] using hF_lt)).trans (Polynomial.degree_X_pow d))
  have hFmap : F.map (Ideal.Quotient.mk Q) = p := by
    have h1 : F.map (Ideal.Quotient.mk Q) =
        Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
      simp only [F, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hout : Ideal.Quotient.mk Q (Quotient.out (p.coeff i)) = p.coeff i := Quotient.out_eq _
      rw [hout]
    rw [h1]
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    rcases lt_trichotomy k d with hkd | rfl | hkd
    · have hkmem : k ∈ Finset.range d := Finset.mem_range.mpr hkd
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd.ne, zero_add,
        Finset.sum_eq_single k (fun i _ hik ↦ by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hik, mul_zero])
        (fun h ↦ absurd hkmem h),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        mul_one]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_zero (fun i hi ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_range.mp hi).ne, mul_zero]),
        add_zero, hp.coeff_natDegree]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkd.ne', zero_add,
        Finset.sum_eq_zero (fun i hi ↦ by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm ((Finset.mem_range.mp hi).trans hkd).ne,
            mul_zero]),
        Polynomial.coeff_eq_zero_of_natDegree_lt hkd]
  let fK : Polynomial (AlgebraicClosure ℚ) :=
    F.map (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
  have hfK_deg : fK.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hFmonic.map _).ne_zero, hFmonic.natDegree_map, hFdeg]
    exact ne_of_gt (by exact_mod_cast hirr.natDegree_pos)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root fK hfK_deg
  have hint_over : _root_.IsIntegral (𝓞 (AlgebraicClosure ℚ)) α :=
    ⟨F, hFmonic, by rw [← Polynomial.eval_map]; exact hα⟩
  have hint_Z : _root_.IsIntegral ℤ α :=
    isIntegral_trans (R := ℤ) (A := 𝓞 (AlgebraicClosure ℚ)) α hint_over
  let r : 𝓞 (AlgebraicClosure ℚ) :=
    NumberField.RingOfIntegers.restrict (fun _ : Unit ↦ α) (fun _ ↦ hint_Z) ()
  have hr : F.IsRoot r := NumberField.RingOfIntegers.coe_injective (by
    rw [map_zero, ← Polynomial.eval_map_apply]
    exact hα)
  refine ⟨Ideal.Quotient.mk Q r, ?_⟩
  rw [← hFmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]

/-- For any intermediate field `K` of `AlgebraicClosure ℚ / ℚ`, the canonical injective ring
homomorphism `𝓞 K →+* 𝓞 (AlgebraicClosure ℚ)`. -/
noncomputable def ringOfIntegersSubfieldMap (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    𝓞 K →+* 𝓞 (AlgebraicClosure ℚ) :=
  NumberField.RingOfIntegers.mapRingHom (K.val : K →+* AlgebraicClosure ℚ)

theorem injective_ringOfIntegersSubfieldMap (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Function.Injective (ringOfIntegersSubfieldMap K) := fun _ _ hab ↦
  Subtype.ext (Subtype.ext (congrArg (fun x : 𝓞 (AlgebraicClosure ℚ) ↦ (x : AlgebraicClosure ℚ))
    hab))

/-- The contraction `Q ∩ 𝓞 K` of `Q` to a finite intermediate field `K ⊂ ℚ̄`. -/
noncomputable abbrev subfieldPrime (K : IntermediateField ℚ (AlgebraicClosure ℚ)) : Ideal (𝓞 K) :=
  Q.comap (ringOfIntegersSubfieldMap K)

instance isPrime_subfieldPrime (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    (subfieldPrime Q K).IsPrime :=
  Ideal.IsPrime.comap _

omit [Q.IsPrime] in
include ℓ in
theorem subfieldPrime_ne_bot (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    subfieldPrime Q K ≠ ⊥ := by
  intro hbot
  have hmem : (ℓ : 𝓞 K) ∈ subfieldPrime Q K := by
    change (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ Q
    exact (natCast_mem_prime_iff_dvd Q ℓ).mpr dvd_rfl
  rw [hbot, Ideal.mem_bot] at hmem
  exact (Fact.out : ℓ.Prime).ne_zero (Nat.cast_eq_zero.mp hmem)

include ℓ in
/-- For any finite intermediate field `K ⊂ ℚ̄`, `Localization.AtPrime (Q ∩ 𝓞 K)` is a DVR. -/
theorem isDiscreteValuationRing_subfieldLocal (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ K] :
    IsDiscreteValuationRing (Localization.AtPrime (subfieldPrime Q K)) := by
  have : NumberField K := ⟨⟩
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K)
    (subfieldPrime_ne_bot (ℓ := ℓ) Q K) (Localization.AtPrime (subfieldPrime Q K))

/-- Canonical local homomorphism `Localization.AtPrime (Q ∩ 𝓞 K) →+* LocalRingAt Q`. -/
noncomputable def subfieldLocalToLocalRingAt (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Localization.AtPrime (subfieldPrime Q K) →+* LocalRingAt Q :=
  Localization.localRingHom (subfieldPrime Q K) Q (ringOfIntegersSubfieldMap K) rfl

/-- Canonical embedding `Localization.AtPrime (Q ∩ 𝓞 K) →+* K`. -/
noncomputable def subfieldLocalToField (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Localization.AtPrime (subfieldPrime Q K) →+* K :=
  IsLocalization.lift (M := (subfieldPrime Q K).primeCompl) (g := algebraMap (𝓞 K) K) fun s ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 <| by
      have : s.1 = 0 := Subtype.ext h0
      exact this ▸ (subfieldPrime Q K).zero_mem

theorem isFractionRing_subfieldLocal (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ K] :
    let _ : Algebra (Localization.AtPrime (subfieldPrime Q K)) K :=
      (subfieldLocalToField Q K).toAlgebra
    IsFractionRing (Localization.AtPrime (subfieldPrime Q K)) K := by
  have : NumberField K := ⟨⟩
  let _ : Algebra (Localization.AtPrime (subfieldPrime Q K)) K :=
    (subfieldLocalToField Q K).toAlgebra
  have hinj : Function.Injective (subfieldLocalToField Q K) :=
    (IsLocalization.lift_injective_iff _).mpr fun a b ↦
      ⟨fun h ↦ by simpa [subfieldLocalToField] using congrArg (subfieldLocalToField Q K) h,
        fun h ↦ congrArg _ (Subtype.ext h)⟩
  refine ⟨fun s ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
      nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero _).symm)),
    fun x ↦ ?_, fun {a b} h ↦ ⟨1, by simpa using hinj h⟩⟩
  obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  refine ⟨⟨algebraMap (𝓞 K) _ a, ⟨algebraMap (𝓞 K) _ s.1, ?_⟩⟩, ?_⟩
  · refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    have h0' : (algebraMap (𝓞 K) K) s.1 = 0 := by
      have := congrArg (subfieldLocalToField Q K) h0
      simp [subfieldLocalToField] at this
    exact nonZeroDivisors.ne_zero s.2 (Subtype.ext h0')
  · change x * subfieldLocalToField Q K (algebraMap (𝓞 K) _ s.1) =
      subfieldLocalToField Q K (algebraMap (𝓞 K) _ a)
    simpa [subfieldLocalToField] using hax

theorem subfieldLocalToLocalRingAt_comp_toAlgClosure
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    (localRingAtToAlgClosure Q).comp (subfieldLocalToLocalRingAt Q K) =
      (K.val : K →+* AlgebraicClosure ℚ).comp (subfieldLocalToField Q K) := by
  refine IsLocalization.ringHom_ext (subfieldPrime Q K).primeCompl ?_
  ext a
  simp only [RingHom.comp_apply, subfieldLocalToLocalRingAt, Localization.localRingHom_to_map,
    subfieldLocalToField, IsLocalization.lift_eq]
  exact IsLocalization.lift_eq (M := Q.primeCompl) _ _

include ℓ in
/-- Every element `x ∈ ℚ̄` or its inverse `x⁻¹` lies in the image of `LocalRingAt Q`. -/
theorem exists_localRingAt_eq_or_inv_eq (x : AlgebraicClosure ℚ) :
    (∃ a : LocalRingAt Q, localRingAtToAlgClosure Q a = x) ∨
      (∃ a : LocalRingAt Q, localRingAtToAlgClosure Q a = x⁻¹) := by
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hxK : x ∈ K := IntermediateField.subset_adjoin ℚ {x} rfl
  let V := Localization.AtPrime (subfieldPrime Q K)
  have : IsDiscreteValuationRing V := isDiscreteValuationRing_subfieldLocal (ℓ := ℓ) Q K
  let _ : Algebra V K := (subfieldLocalToField Q K).toAlgebra
  have := isFractionRing_subfieldLocal Q K
  rcases ValuationRing.isInteger_or_isInteger V (⟨x, hxK⟩ : K) with ⟨a, ha⟩ | ⟨a, ha⟩
  · left
    refine ⟨subfieldLocalToLocalRingAt Q K a, ?_⟩
    rw [← RingHom.comp_apply, subfieldLocalToLocalRingAt_comp_toAlgClosure, RingHom.comp_apply]
    exact congrArg Subtype.val ha
  · right
    refine ⟨subfieldLocalToLocalRingAt Q K a, ?_⟩
    rw [← RingHom.comp_apply, subfieldLocalToLocalRingAt_comp_toAlgClosure, RingHom.comp_apply]
    exact congrArg Subtype.val ha

include ℓ in
/-- `AlgebraicClosure ℚ` is the field of fractions of `LocalRingAt Q`. -/
theorem isFractionRing_localRingAt :
    let _ : Algebra (LocalRingAt Q) (AlgebraicClosure ℚ) := (localRingAtToAlgClosure Q).toAlgebra
    IsFractionRing (LocalRingAt Q) (AlgebraicClosure ℚ) := by
  let _ : Algebra (LocalRingAt Q) (AlgebraicClosure ℚ) := (localRingAtToAlgClosure Q).toAlgebra
  refine isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective ?_
    (injective_localRingAtToAlgClosure Q)
  intro x
  rcases exists_localRingAt_eq_or_inv_eq (ℓ := ℓ) Q x with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a, Or.inl ha.symm⟩
  · exact ⟨a, Or.inr ha.symm⟩

include ℓ in
/-- `LocalRingAt Q` is a valuation ring. -/
theorem valuationRing_localRingAt : ValuationRing (LocalRingAt Q) := by
  let _ : Algebra (LocalRingAt Q) (AlgebraicClosure ℚ) := (localRingAtToAlgClosure Q).toAlgebra
  have := isFractionRing_localRingAt (ℓ := ℓ) Q
  exact (ValuationRing.iff_isInteger_or_isInteger (LocalRingAt Q) (AlgebraicClosure ℚ)).mpr
    (exists_localRingAt_eq_or_inv_eq (ℓ := ℓ) Q)

end ValuationRingAndResidue

/-! ### 2. Smooth Henselian Lifting over `LocalRingAt Q` -/

section HenselianLifting

variable {ℓ : ℕ} [Fact ℓ.Prime] (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]

/-- Every `k_Q`-point of a smooth scheme `X ⟶ Spec ℤ_{(ℓ)}` lifts to a `LocalRingAt Q`-point. -/
theorem exists_lift_smooth_localRingAt {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (ZLocAt ℓ))) [Smooth f]
    (x₀ : Spec (.of (ResidueFieldAt Q)) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom
      ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q)))) :
    ∃ x : Spec (.of (LocalRingAt Q)) ⟶ X,
      x ≫ f = Spec.map (CommRingCat.ofHom (zLocAtToLocalRingAt (ℓ := ℓ) Q)) ∧
      Spec.map (CommRingCat.ofHom (localRingAtToResidueFieldAt Q)) ≫ x = x₀ := by
  let p : X := x₀ (closedPoint (ResidueFieldAt Q))
  obtain ⟨U, hU, V, hV, hpV, e, hstd⟩ := (Smooth.iff_forall_exists_isStandardSmooth f).mp ‹_› p
  obtain ⟨n, φ, hφC, hφ⟩ := hstd.exists_etale_mvPolynomial
  have hrange : Set.range x₀ ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (closedPoint (ResidueFieldAt Q))]
  let x₀V : Spec (.of (ResidueFieldAt Q)) ⟶ V.toScheme := IsOpenImmersion.lift V.ι x₀ hrange
  have hx₀V : x₀V ≫ V.ι = x₀ := IsOpenImmersion.lift_fac V.ι x₀ hrange
  -- Since `f p = closedPoint (ZLocAt ℓ) ∈ U`, `U = ⊤` on the local ring `Spec (ZLocAt ℓ)`.
  have hf_closed : f p = closedPoint (ZLocAt ℓ) := by
    have h1 : f p = (x₀ ≫ f) (closedPoint (ResidueFieldAt Q)) := rfl
    rw [h1, hx₀]
    apply PrimeSpectrum.ext
    ext a
    change a ∈ Ideal.comap ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q))
        (maximalIdeal (ResidueFieldAt Q)) ↔ a ∈ maximalIdeal (ZLocAt ℓ)
    rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
    have hcomp := zLocAtToLocalRingAt_comp_toResidueFieldAt (ℓ := ℓ) Q
    rw [hcomp]
    have hfac : zLocAtToCharP (ResidueFieldAt Q) ℓ =
        (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).comp (zLocAtToZMod ℓ) := by
      refine IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl ?_
      ext m
      simp
    have hsurj_zmod : Function.Surjective (zLocAtToZMod ℓ) := fun z ↦ by
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨(m : ZLocAt ℓ), map_intCast _ m⟩
    have hker_max : RingHom.ker (zLocAtToZMod ℓ) = maximalIdeal (ZLocAt ℓ) :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj_zmod)
    rw [hfac, RingHom.comp_apply, map_eq_zero_iff _ (RingHom.injective _)]
    exact (RingHom.mem_ker (f := zLocAtToZMod ℓ)).symm.trans (by rw [hker_max])
  have hUtop : U = ⊤ := by
    refine le_antisymm le_top fun z _ ↦ ?_
    have hsp : z ⤳ closedPoint (ZLocAt ℓ) := IsLocalRing.specializes_closedPoint z
    exact hsp.mem_open U.isOpen (hf_closed ▸ e hpV)
  -- Since `U = ⊤`, `hU.fromSpec : Spec Γ(Spec (ZLocAt ℓ), U) ⟶ Spec (ZLocAt ℓ)` is an iso.
  have : IsIso hU.fromSpec := by
    have : IsIso U.ι :=
      isIso_of_isOpenImmersion_of_opensRange_eq_top U.ι (by rw [Scheme.Opens.opensRange_ι, hUtop])
    change IsIso (hU.isoSpec.inv ≫ U.ι)
    infer_instance
  have : IsIso (Spec.preimage hU.fromSpec) := by
    have hpre : Spec.map (Spec.preimage hU.fromSpec) = hU.fromSpec := Spec.map_preimage _
    have : IsIso (Scheme.Spec.map (Spec.preimage hU.fromSpec).op) := by
      change IsIso (Spec.map (Spec.preimage hU.fromSpec))
      rw [hpre]; infer_instance
    have : IsIso (Spec.preimage hU.fromSpec).op := isIso_of_reflects_iso _ Scheme.Spec
    exact isIso_of_op _
  let eU_iso : CommRingCat.of (ZLocAt ℓ) ≅ Γ(Spec (.of (ZLocAt ℓ)), U) :=
    asIso (Spec.preimage hU.fromSpec)
  have heU_inv : Spec.map eU_iso.inv ≫ hU.fromSpec = 𝟙 (Spec (.of (ZLocAt ℓ))) := by
    have h1 : Spec.map eU_iso.hom = hU.fromSpec := Spec.map_preimage hU.fromSpec
    rw [← h1, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  let eU : Γ(Spec (.of (ZLocAt ℓ)), U) →+* ZLocAt ℓ := eU_iso.inv.hom
  let ψ₀ : Γ(X, V) →+* ResidueFieldAt Q := (Spec.preimage (x₀V ≫ hV.isoSpec.hom)).hom
  have hψ₀_spec : Spec.map (CommRingCat.ofHom ψ₀) ≫ hV.fromSpec = x₀ := by
    have h1 : Spec.map (CommRingCat.ofHom ψ₀) = x₀V ≫ hV.isoSpec.hom := Spec.map_preimage _
    rw [h1, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, hx₀V]
  have hψ₀_comp : ψ₀.comp (f.appLE U V e).hom =
      ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q)).comp eU := by
    have hspec : Spec.map (f.appLE U V e ≫ CommRingCat.ofHom ψ₀) =
        Spec.map (eU_iso.inv ≫ CommRingCat.ofHom
          ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q))) := by
      rw [← cancel_mono hU.fromSpec, Spec.map_comp, Category.assoc,
        IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, ← Category.assoc, hψ₀_spec, hx₀,
        Spec.map_comp, Category.assoc, heU_inv, Category.comp_id]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  -- Lift the polynomial coordinates from `ResidueFieldAt Q` to `LocalRingAt Q`.
  let baseToW : Γ(Spec (.of (ZLocAt ℓ)), U) →+* LocalRingAt Q :=
    (zLocAtToLocalRingAt (ℓ := ℓ) Q).comp eU
  let wCoord : Fin n → LocalRingAt Q := fun i ↦
    (localRingAtToResidueFieldAt_surjective Q (ψ₀ (φ (MvPolynomial.X i)))).choose
  let η : MvPolynomial (Fin n) Γ(Spec (.of (ZLocAt ℓ)), U) →+* LocalRingAt Q :=
    MvPolynomial.eval₂Hom baseToW wCoord
  have hη_red : (localRingAtToResidueFieldAt Q).comp η = ψ₀.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, η, MvPolynomial.eval₂Hom_C, baseToW]
      have h := RingHom.congr_fun hψ₀_comp a
      rw [← hφC] at h
      exact h.symm
    · intro i
      simp only [RingHom.comp_apply, η, MvPolynomial.eval₂Hom_X']
      exact (localRingAtToResidueFieldAt_surjective Q (ψ₀ (φ (MvPolynomial.X i)))).choose_spec
  -- Apply Henselian lifting for the étale algebra `φ : MvPolynomial (Fin n) Γ(S, U) →+* Γ(X, V)`.
  let R := MvPolynomial (Fin n) Γ(Spec (.of (ZLocAt ℓ)), U)
  let _ : Algebra R Γ(X, V) := φ.toAlgebra
  have : Algebra.Etale R Γ(X, V) := RingHom.etale_algebraMap.mp hφ
  let _ : Algebra R (LocalRingAt Q) := η.toAlgebra
  let ψbar : Γ(X, V) →ₐ[R] IsLocalRing.ResidueField (LocalRingAt Q) :=
    { toRingHom := (localRingAtResidueEquiv Q).symm.toRingHom.comp ψ₀
      commutes' := fun r ↦ by
        apply (localRingAtResidueEquiv Q).injective
        change (localRingAtResidueEquiv Q) ((localRingAtResidueEquiv Q).symm (ψ₀ (φ r))) =
          localRingAtResidueEquiv Q (IsLocalRing.residue (LocalRingAt Q) (η r))
        rw [RingEquiv.apply_symm_apply, localRingAtResidueEquiv_residue]
        exact (RingHom.congr_fun hη_red r).symm }
  obtain ⟨ψW, hψW⟩ :=
    (TauCeti.HenselianRing.comp_bijective_of_algebra (R := R) (S := LocalRingAt Q)
      (maximalIdeal (LocalRingAt Q)) (A := Γ(X, V))).2 ψbar
  refine ⟨Spec.map (CommRingCat.ofHom ψW.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e, ← Spec.map_comp_assoc]
    have hring : f.appLE U V e ≫ CommRingCat.ofHom ψW.toRingHom =
        eU_iso.inv ≫ CommRingCat.ofHom (zLocAtToLocalRingAt (ℓ := ℓ) Q) := by
      apply CommRingCat.hom_ext
      ext a
      change ψW ((f.appLE U V e).hom a) = zLocAtToLocalRingAt (ℓ := ℓ) Q (eU a)
      rw [← hφC, RingHom.comp_apply]
      exact (ψW.commutes (MvPolynomial.C a)).trans (MvPolynomial.eval₂Hom_C baseToW wCoord a)
    rw [hring, Spec.map_comp, Category.assoc, heU_inv, Category.comp_id]
  · rw [← Spec.map_comp_assoc]
    have hred : CommRingCat.ofHom ψW.toRingHom ≫
        CommRingCat.ofHom (localRingAtToResidueFieldAt Q) = CommRingCat.ofHom ψ₀ := by
      apply CommRingCat.hom_ext
      ext a
      change localRingAtToResidueFieldAt Q (ψW a) = ψ₀ a
      rw [← localRingAtResidueEquiv_residue Q (ψW a)]
      have ha := AlgHom.congr_fun hψW a
      change IsLocalRing.residue (LocalRingAt Q) (ψW a) = (localRingAtResidueEquiv Q).symm (ψ₀ a)
        at ha
      rw [ha, RingEquiv.apply_symm_apply]
    rw [hred, hψ₀_spec]

/-- Every `k_Q`-point of `X1Model L ℓ h4 hℓL` lifts to a `LocalRingAt Q`-point. -/
theorem exists_lift_x1Model_localRingAt {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (x₀ : Spec (.of (ResidueFieldAt Q)) ⟶ X1Model L ℓ h4 hℓL)
    (hx₀ : x₀ ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
      Spec.map (CommRingCat.ofHom
        ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q)))) :
    ∃ x : Spec (.of (LocalRingAt Q)) ⟶ X1Model L ℓ h4 hℓL,
      x ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
        Spec.map (CommRingCat.ofHom (zLocAtToLocalRingAt (ℓ := ℓ) Q)) ∧
      Spec.map (CommRingCat.ofHom (localRingAtToResidueFieldAt Q)) ≫ x = x₀ :=
  exists_lift_smooth_localRingAt Q (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) x₀ hx₀

/-- Every `k_Q`-algebra point `Y1CoordRing k_Q L →ₐ[k_Q] k_Q` lifts to a `LocalRingAt Q`-algebra
point `Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q`. -/
theorem exists_lift_y1CoordRing_algHom_localRingAt {L : ℕ} [NeZero L] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (φ₀ : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q) :
    ∃ φ : Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q,
      ∀ a : Y1CoordRing (LocalRingAt Q) L,
        localRingAtToResidueFieldAt Q (φ a) =
          φ₀ (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 a) := by
  have : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L)))) := by
    rw [← x1ChartAffine_over L ℓ h4 hℓL]
    infer_instance
  let ψ₀ : Y1CoordRing (ZLocAt ℓ) L →+* ResidueFieldAt Q :=
    φ₀.toRingHom.comp (y1CoordRingMap
      ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q)) L h4)
  have hx₀ : Spec.map (CommRingCat.ofHom ψ₀) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L))) =
      Spec.map (CommRingCat.ofHom
        ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    change φ₀ (y1CoordRingMap _ L h4 (algebraMap (ZLocAt ℓ) _ r)) = _
    rw [y1CoordRingMap_algebraMap, φ₀.commutes]
    rfl
  obtain ⟨x, hx_over, hx_red⟩ := exists_lift_smooth_localRingAt Q
    (Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L))))
    (Spec.map (CommRingCat.ofHom ψ₀)) hx₀
  let ψW : Y1CoordRing (ZLocAt ℓ) L →+* LocalRingAt Q := (Spec.preimage x).hom
  have hψW_spec : Spec.map (CommRingCat.ofHom ψW) = x := Spec.map_preimage x
  have hψW_comp : ψW.comp (algebraMap (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L)) =
      zLocAtToLocalRingAt (ℓ := ℓ) Q := by
    rw [← hψW_spec, ← Spec.map_comp] at hx_over
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hx_over)
  have hψW_red : (localRingAtToResidueFieldAt Q).comp ψW = ψ₀ := by
    rw [← hψW_spec, ← Spec.map_comp] at hx_red
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hx_red)
  let _ : Algebra (ZLocAt ℓ) (LocalRingAt Q) := (zLocAtToLocalRingAt (ℓ := ℓ) Q).toAlgebra
  let eW := y1CoordRingBaseChangeEquiv (ZLocAt ℓ) (LocalRingAt Q) L h4
    (isUnit_natCast_zLocAt ℓ L hℓL)
  let ψW_alg : Y1CoordRing (ZLocAt ℓ) L →ₐ[ZLocAt ℓ] LocalRingAt Q :=
    { toRingHom := ψW
      commutes' := fun r ↦ RingHom.congr_fun hψW_comp r }
  let liftZ : LocalRingAt Q ⊗[ZLocAt ℓ] Y1CoordRing (ZLocAt ℓ) L →ₐ[ZLocAt ℓ] LocalRingAt Q :=
    Algebra.TensorProduct.lift (AlgHom.id (ZLocAt ℓ) (LocalRingAt Q)) ψW_alg
      fun _ _ ↦ Commute.all _ _
  let φT : LocalRingAt Q ⊗[ZLocAt ℓ] Y1CoordRing (ZLocAt ℓ) L →ₐ[LocalRingAt Q] LocalRingAt Q :=
    { toRingHom := liftZ.toRingHom
      commutes' := fun w ↦ by
        change liftZ (w ⊗ₜ[ZLocAt ℓ] 1) = w
        simp [liftZ] }
  let φ' : Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q := φT.comp eW.symm.toAlgHom
  refine ⟨φ', fun a ↦ ?_⟩
  obtain ⟨t, rfl⟩ := eW.surjective a
  induction t using TensorProduct.inductionOn with
  | tmul w b =>
    have h1 : φ' (eW (w ⊗ₜ[ZLocAt ℓ] b)) = w * ψW b := by
      change φT (eW.symm (eW (w ⊗ₜ[ZLocAt ℓ] b))) = w * ψW b
      rw [AlgEquiv.symm_apply_apply]
      simp [φT, liftZ, ψW_alg]
    rw [h1, map_mul, y1CoordRingBaseChangeEquiv_tmul, map_mul, map_mul,
      y1CoordRingMap_algebraMap, AlgHom.commutes]
    congr 1
    change localRingAtToResidueFieldAt Q (ψW b) =
      φ₀ (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4
        (y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4 b))
    have hcomp : y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4
          (y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4 b) =
        y1CoordRingMap ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q))
          L h4 b :=
      (RingHom.congr_fun (y1CoordRingMap_comp _ _ L h4) b).symm
    rw [hcomp]
    exact RingHom.congr_fun hψW_red b
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end HenselianLifting

/-! ### 3. Point and Divisor Reduction (`redPlace`, `redDivisor`) -/

section PointAndDivisorReduction

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]

/-- On an integral fiber `X₁(L)_K`, codimension-one points are canonically equivalent to places of
`Y1FunctionField K L`. -/
noncomputable def codimOneEquivY1Place (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)] :
    CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K) ≃
      Place K (ModularCurveReduction.Y1FunctionField K L) := by
  have : (X1Fiber L ℓ h4 hℓL K).IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)))).1
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  exact (CodimensionOnePoint.equivPlace hex (coheight_le_one_x1Fiber L ℓ h4 hℓL K)).trans
    (Place.mapEquiv (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K))

theorem codimOneEquivY1Place_apply (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    [(X1Fiber L ℓ h4 hℓL K).IsSeparated]
    [∀ y : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K),
      IsDiscreteValuationRing ((X1Fiber L ℓ h4 hℓL K).presheaf.stalk y)]
    (hex : ValuativeCriterion.Existence (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)))
    (x : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K)) :
    codimOneEquivY1Place L ℓ h4 hℓL K x =
      Place.mapEquiv (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K)
        (CodimensionOnePoint.equivPlace hex (coheight_le_one_x1Fiber L ℓ h4 hℓL K) x) := by
  rfl

/-- On an integral curve `X₁(L)_K`, a point is closed if and only if its coheight is `1`. -/
theorem isClosed_singleton_iff_coheight_eq_one (K : Type) [Field K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] (x : X1Fiber L ℓ h4 hℓL K) :
    IsClosed ({x} : Set (X1Fiber L ℓ h4 hℓL K)) ↔ Order.coheight x = 1 := by
  have hle := coheight_le_one_x1Fiber L ℓ h4 hℓL K
  have hdim : topologicalKrullDim (X1Fiber L ℓ h4 hℓL K) = 1 := by
    exact_mod_cast (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (k := K) (n := 1) (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)))
  constructor
  · intro hcl
    have hne : x ≠ genericPoint (X1Fiber L ℓ h4 hℓL K) := by
      intro hEq
      have hsub : ∀ z : X1Fiber L ℓ h4 hℓL K, z = x := fun z ↦ by
        have hsp : x ⤳ z := hEq ▸ (genericPoint_spec _).specializes trivial
        have hmem : z ∈ closure ({x} : Set (X1Fiber L ℓ h4 hℓL K)) :=
          specializes_iff_mem_closure.mp hsp
        rwa [hcl.closure_eq] at hmem
      have : DiscreteTopology (X1Fiber L ℓ h4 hℓL K) :=
        discreteTopology_iff_forall_isClosed.mpr fun s ↦ by
          rcases Set.eq_empty_or_nonempty s with rfl | ⟨z, hz⟩
          · exact isClosed_empty
          · have : s = {x} := Set.ext fun w ↦
              ⟨fun _ ↦ hsub w, fun hw ↦ by rwa [hw, ← hsub z]⟩
            rw [this]; exact hcl
      have h0 : topologicalKrullDim (X1Fiber L ℓ h4 hℓL K) ≤ 0 :=
        topologicalKrullDim_zero_of_discreteTopology _
      rw [hdim] at h0
      exact absurd h0 (by decide)
    have hpos : 0 < Order.coheight x := by
      rw [Order.coheight_pos]
      intro hmax
      exact hne (Inseparable.eq <| inseparable_iff_specializes_and.mpr
        ⟨hmax (genericPoint_specializes x), genericPoint_specializes x⟩)
    exact le_antisymm (hle x) (Order.one_le_iff_pos.mpr hpos)
  · intro h1
    exact TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hle h1

/-- Over an algebraically closed field `K`, `K`-sections of `X₁(L)_K` are canonically equivalent
to codimension-one points of `X₁(L)_K`. -/
noncomputable def sectionEquivCodimOne (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] :
    {s : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K //
      s ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K))} ≃
      CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K) :=
  (pointEquivClosedPoint (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K))).trans
    (Equiv.subtypeEquivRight fun x ↦ isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL K x)

@[simp]
theorem coe_sectionEquivCodimOne_apply (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)]
    (s : {s : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K //
      s ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K))}) :
    (sectionEquivCodimOne L ℓ h4 hℓL K s : X1Fiber L ℓ h4 hℓL K) = s.1 (closedPoint K) := by
  rfl

/-- Over an algebraically closed field `K`, `K`-sections of `X₁(L)_K` are canonically equivalent
to places of `Y1FunctionField K L`. -/
noncomputable def sectionEquivY1Place (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)] :
    {s : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K //
      s ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K))} ≃
      Place K (ModularCurveReduction.Y1FunctionField K L) :=
  (sectionEquivCodimOne L ℓ h4 hℓL K).trans (codimOneEquivY1Place L ℓ h4 hℓL K)

theorem sectionEquivY1Place_apply (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (s : {s : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K //
      s ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K))}) :
    sectionEquivY1Place L ℓ h4 hℓL K s =
      codimOneEquivY1Place L ℓ h4 hℓL K (sectionEquivCodimOne L ℓ h4 hℓL K s) := by
  rfl

/-- **Valuative lifting of sections**: over any valuation ring `V` with fraction field `K`, every
`K`-section of `X₁(L)_K` extends uniquely to a `V`-section of `X₁(L)_V`. -/
theorem existsUnique_section_lift_x1Fiber_of_valuationRing
    (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra (ZLocAt ℓ) V]
    [Field K] [Algebra (ZLocAt ℓ) K] [Algebra V K] [IsScalarTower (ZLocAt ℓ) V K]
    [IsFractionRing V K]
    (sK : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K)
    (hsK : sK ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    ∃! sV : {s : Spec (.of V) ⟶ X1Fiber L ℓ h4 hℓL V //
        s ≫ (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V)) = 𝟙 (Spec (.of V))},
      sectionBaseChange L ℓ h4 hℓL V K sV.1 sV.2 = sK := by
  let S : ValuativeCommSq (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V)) :=
    { R := V
      K := K
      i₁ := sK ≫ x1FiberBaseChange L ℓ h4 hℓL V K
      i₂ := 𝟙 (Spec (.of V))
      commSq := ⟨by
        rw [Category.assoc, x1FiberBaseChange_comp_over, ← Category.assoc, hsK,
          Category.id_comp, Category.comp_id]⟩ }
  have hex : S.commSq.HasLift :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance).1 S
  have huniq : Subsingleton S.commSq.LiftStruct :=
    IsSeparated.valuativeCriterion (X1Fiber L ℓ h4 hℓL V ↘ Spec (.of V)) S
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := hex
  refine ⟨⟨l, hl₂⟩, ?_, ?_⟩
  · refine (isPullback_x1FiberBaseChange L ℓ h4 hℓL V K).hom_ext ?_ ?_
    · rw [sectionBaseChange_comp_baseChange, hl₁]
    · rw [sectionBaseChange_over, hsK]
  · rintro ⟨l', hl'₂⟩ hl'K
    have hl'₁ : Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ l' = S.i₁ := by
      rw [← sectionBaseChange_comp_baseChange L ℓ h4 hℓL V K l' hl'₂, hl'K]
    exact Subtype.ext (congrArg CommSq.LiftStruct.l
      (Subsingleton.elim (⟨l', hl'₁, hl'₂⟩ : S.commSq.LiftStruct) ⟨l, hl₁, hl₂⟩))

/-- Place associated to an affine `K`-point `φ : Y1CoordRing K L →ₐ[K] K` over an algebraically
closed field `K`. -/
noncomputable def affinePointToPlace (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (φ : Y1CoordRing K L →ₐ[K] K) :
    Place K (ModularCurveReduction.Y1FunctionField K L) :=
  sectionEquivY1Place L ℓ h4 hℓL K
    ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x1FiberAffineChart L ℓ h4 hℓL K, by
      rw [Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have h1 : φ.toRingHom.comp (algebraMap K (Y1CoordRing K L)) = RingHom.id K := by
        ext c; exact φ.commutes c
      rw [h1, CommRingCat.ofHom_id, Spec.map_id]⟩

variable (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]

/-- Scoped `Algebra` instances for `LocalRingAt Q` and `ResidueFieldAt Q`. -/
@[instance_reducible]
noncomputable scoped instance instAlgebraZLocAtLocalRingAt :
    Algebra (ZLocAt ℓ) (LocalRingAt Q) :=
  (zLocAtToLocalRingAt (ℓ := ℓ) Q).toAlgebra

/-- Canonical `LocalRingAt Q`-algebra structure on `AlgebraicClosure ℚ`. -/
@[instance_reducible]
noncomputable scoped instance instAlgebraLocalRingAtAlgClosure :
    Algebra (LocalRingAt Q) (AlgebraicClosure ℚ) :=
  (localRingAtToAlgClosure Q).toAlgebra

scoped instance instIsScalarTowerZLocAtLocalRingAtAlgClosure :
    IsScalarTower (ZLocAt ℓ) (LocalRingAt Q) (AlgebraicClosure ℚ) :=
  IsScalarTower.of_algebraMap_eq fun r ↦
    (RingHom.congr_fun (zLocAtToLocalRingAt_comp_toAlgClosure (ℓ := ℓ) Q) r).symm

scoped instance instIsIntegralX1FiberAlgClosure :
    IsIntegral (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)) :=
  isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL (AlgebraicClosure ℚ)
    (algebraMap_zLocAt_algClosure_eq (ℓ := ℓ))

variable [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]

/-- Unique `LocalRingAt Q`-section of `X₁(L)_{LocalRingAt Q}` lifting a place `v` of
`Y1FunctionField (AlgebraicClosure ℚ) L`. -/
noncomputable def placeToLocalSection
    (v : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    {s : Spec (.of (LocalRingAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (LocalRingAt Q) //
      s ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) =
        𝟙 (Spec (.of (LocalRingAt Q)))} := by
  have : ValuationRing (LocalRingAt Q) := valuationRing_localRingAt (ℓ := ℓ) Q
  have : IsFractionRing (LocalRingAt Q) (AlgebraicClosure ℚ) :=
    isFractionRing_localRingAt (ℓ := ℓ) Q
  let sK := (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v
  exact (existsUnique_section_lift_x1Fiber_of_valuationRing L ℓ h4 hℓL (LocalRingAt Q)
    (AlgebraicClosure ℚ) sK.1 sK.2).choose

theorem placeToLocalSection_generic
    (v : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ)
        (placeToLocalSection L ℓ h4 hℓL Q v).1 (placeToLocalSection L ℓ h4 hℓL Q v).2 =
      ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v).1 := by
  have : ValuationRing (LocalRingAt Q) := valuationRing_localRingAt (ℓ := ℓ) Q
  have : IsFractionRing (LocalRingAt Q) (AlgebraicClosure ℚ) :=
    isFractionRing_localRingAt (ℓ := ℓ) Q
  let sK := (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v
  exact (existsUnique_section_lift_x1Fiber_of_valuationRing L ℓ h4 hℓL (LocalRingAt Q)
    (AlgebraicClosure ℚ) sK.1 sK.2).choose_spec.1

theorem placeToLocalSection_unique
    (t : Spec (.of (LocalRingAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (LocalRingAt Q))
    (ht : t ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) =
      𝟙 (Spec (.of (LocalRingAt Q)))) :
    placeToLocalSection L ℓ h4 hℓL Q
        (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)
          ⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht,
            sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht⟩) =
      ⟨t, ht⟩ := by
  have : ValuationRing (LocalRingAt Q) := valuationRing_localRingAt (ℓ := ℓ) Q
  have : IsFractionRing (LocalRingAt Q) (AlgebraicClosure ℚ) :=
    isFractionRing_localRingAt (ℓ := ℓ) Q
  let sK := sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht
  let hsK := sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht
  let v := sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ) ⟨sK, hsK⟩
  have hv : (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v = ⟨sK, hsK⟩ :=
    Equiv.symm_apply_apply _ _
  refine (existsUnique_section_lift_x1Fiber_of_valuationRing L ℓ h4 hℓL (LocalRingAt Q)
    (AlgebraicClosure ℚ) sK hsK).unique ?_ rfl
  have h1 := placeToLocalSection_generic L ℓ h4 hℓL Q v
  rw [hv] at h1
  exact h1

variable [Q.IsMaximal]

/-- Canonical `ZLocAt ℓ`-algebra structure on `ResidueFieldAt Q`. -/
@[instance_reducible]
noncomputable scoped instance instAlgebraZLocAtResidueFieldAt :
    Algebra (ZLocAt ℓ) (ResidueFieldAt Q) :=
  let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  (zLocAtToCharP (ResidueFieldAt Q) ℓ).toAlgebra

/-- Canonical `LocalRingAt Q`-algebra structure on `ResidueFieldAt Q`. -/
@[instance_reducible]
noncomputable scoped instance instAlgebraLocalRingAtResidueFieldAt :
    Algebra (LocalRingAt Q) (ResidueFieldAt Q) :=
  (localRingAtToResidueFieldAt Q).toAlgebra

scoped instance instIsScalarTowerZLocAtLocalRingAtResidueFieldAt :
    IsScalarTower (ZLocAt ℓ) (LocalRingAt Q) (ResidueFieldAt Q) :=
  IsScalarTower.of_algebraMap_eq fun r ↦
    (RingHom.congr_fun (zLocAtToLocalRingAt_comp_toResidueFieldAt (ℓ := ℓ) Q) r).symm

scoped instance instIsAlgClosedResidueFieldAt :
    IsAlgClosed (ResidueFieldAt Q) :=
  isAlgClosed_residueFieldAt_quot Q

scoped instance instIsIntegralX1FiberResidueFieldAt :
    IsIntegral (X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)) :=
  let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  isIntegral_x1Fiber_of_charP (ResidueFieldAt Q) h4 hℓL rfl

variable [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]

/-- **Smooth proper point reduction map** `redPlace Q` from places of
`Y1FunctionField (AlgebraicClosure ℚ) L` to places of `Y1FunctionField (ResidueFieldAt Q) L`. -/
noncomputable def redPlace
    (v : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    Place (ResidueFieldAt Q) (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L) :=
  let t := placeToLocalSection L ℓ h4 hℓL Q v
  sectionEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)
    ⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t.1 t.2,
      sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t.1 t.2⟩

/-- **Characterization of `redPlace Q` on `LocalRingAt Q`-sections**: for any `LocalRingAt Q`
section `t` of `X₁(L)_{LocalRingAt Q}`, `redPlace Q` sends its generic fiber place to its special
fiber place. -/
theorem redPlace_of_localSection
    (t : Spec (.of (LocalRingAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (LocalRingAt Q))
    (ht : t ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) =
      𝟙 (Spec (.of (LocalRingAt Q)))) :
    redPlace L ℓ h4 hℓL Q
        (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)
          ⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht,
            sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht⟩) =
      sectionEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)
        ⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht,
          sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht⟩ := by
  simp only [redPlace, placeToLocalSection_unique L ℓ h4 hℓL Q t ht]

/-- **Surjectivity of point lifts**: every place `w` of `Y1FunctionField (ResidueFieldAt Q) L`
lifts to a place `v` of `Y1FunctionField (AlgebraicClosure ℚ) L` with `redPlace Q v = w`. -/
theorem redPlace_surjective :
    Function.Surjective (redPlace L ℓ h4 hℓL Q) := by
  intro w
  let s₀ := (sectionEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)).symm w
  have hx₀ : (s₀.1 ≫ x1FiberFst L ℓ h4 hℓL (ResidueFieldAt Q)) ≫
      (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
      Spec.map (CommRingCat.ofHom
        ((localRingAtToResidueFieldAt Q).comp (zLocAtToLocalRingAt (ℓ := ℓ) Q))) := by
    rw [Category.assoc, (isPullback_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)).w, ← Category.assoc,
      s₀.2, Category.id_comp, zLocAtToLocalRingAt_comp_toResidueFieldAt (ℓ := ℓ) Q]
  obtain ⟨x, hx_over, hx_red⟩ := exists_lift_x1Model_localRingAt Q h4 hℓL
    (s₀.1 ≫ x1FiberFst L ℓ h4 hℓL (ResidueFieldAt Q)) hx₀
  let t : Spec (.of (LocalRingAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (LocalRingAt Q) :=
    (isPullback_x1Fiber L ℓ h4 hℓL (LocalRingAt Q)).lift x (𝟙 (Spec (.of (LocalRingAt Q))))
      (by rw [hx_over, Category.id_comp])
  have ht : t ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) =
      𝟙 (Spec (.of (LocalRingAt Q))) := IsPullback.lift_snd _ _ _ _
  have ht_red : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht = s₀.1 := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)).hom_ext ?_ ?_
    · conv_lhs => rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q)]
      rw [← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc,
        IsPullback.lift_fst, hx_red]
    · rw [sectionBaseChange_over, s₀.2]
  let v := sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)
    ⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht,
      sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht⟩
  refine ⟨v, ?_⟩
  rw [redPlace_of_localSection L ℓ h4 hℓL Q t ht]
  have hsub : (⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht,
      sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht⟩ :
      {s : Spec (.of (ResidueFieldAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q) //
        s ≫ (X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q) ↘ Spec (.of (ResidueFieldAt Q))) =
          𝟙 (Spec (.of (ResidueFieldAt Q)))}) = s₀ :=
    Subtype.ext ht_red
  rw [hsub, Equiv.apply_symm_apply]

/-- **Compatibility of `redPlace Q` with `AlgHom` reduction of affine modular points**: if
`φ : Y1CoordRing W_Q L →ₐ[W_Q] W_Q` represents an integral elliptic curve with level-`L` point
`(Ẽ, P̃_L)` over `W_Q`, whose generic fiber is `φ_ℚ̄` and special fiber is `φ_{k_Q}`, then
`redPlace Q` sends the place of `φ_ℚ̄` to the place of `φ_{k_Q}`. -/
theorem redPlace_affinePoint_compat
    (φ : Y1CoordRing (LocalRingAt Q) L →ₐ[LocalRingAt Q] LocalRingAt Q)
    (φK : Y1CoordRing (AlgebraicClosure ℚ) L →ₐ[AlgebraicClosure ℚ] AlgebraicClosure ℚ)
    (hφK : ∀ a : Y1CoordRing (LocalRingAt Q) L,
      localRingAtToAlgClosure Q (φ a) =
        φK (y1CoordRingMap (localRingAtToAlgClosure Q) L h4 a))
    (φk : Y1CoordRing (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q] ResidueFieldAt Q)
    (hφk : ∀ a : Y1CoordRing (LocalRingAt Q) L,
      localRingAtToResidueFieldAt Q (φ a) =
        φk (y1CoordRingMap (localRingAtToResidueFieldAt Q) L h4 a)) :
    redPlace L ℓ h4 hℓL Q (affinePointToPlace L ℓ h4 hℓL (AlgebraicClosure ℚ) φK) =
      affinePointToPlace L ℓ h4 hℓL (ResidueFieldAt Q) φk := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let t : Spec (.of (LocalRingAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (LocalRingAt Q) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x1FiberAffineChart L ℓ h4 hℓL (LocalRingAt Q)
  have ht : t ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) =
      𝟙 (Spec (.of (LocalRingAt Q))) := by
    rw [Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h1 : φ.toRingHom.comp (algebraMap (LocalRingAt Q) (Y1CoordRing (LocalRingAt Q) L)) =
        RingHom.id (LocalRingAt Q) := by ext c; exact φ.commutes c
    rw [h1, CommRingCat.ofHom_id, Spec.map_id]
  have hbase_K : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht =
      Spec.map (CommRingCat.ofHom φK.toRingHom) ≫
        x1FiberAffineChart L ℓ h4 hℓL (AlgebraicClosure ℚ) := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)).hom_ext ?_ ?_
    · conv_lhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ)]
      rw [← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc, Category.assoc,
        ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL (LocalRingAt Q)).w,
        Category.assoc, ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL (AlgebraicClosure ℚ)).w,
        ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply CommRingCat.hom_ext; ext a
      change localRingAtToAlgClosure Q
          (φ (y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4 a)) =
        φK (y1CoordRingMap (algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ)) L h4 a)
      rw [hφK, ← RingHom.comp_apply, ← y1CoordRingMap_comp,
        zLocAtToLocalRingAt_comp_toAlgClosure (ℓ := ℓ) Q]
    · rw [sectionBaseChange_over, Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      have h1 : φK.toRingHom.comp
          (algebraMap (AlgebraicClosure ℚ) (Y1CoordRing (AlgebraicClosure ℚ) L)) =
          RingHom.id (AlgebraicClosure ℚ) := by ext c; exact φK.commutes c
      rw [h1, CommRingCat.ofHom_id, Spec.map_id]
  have hbase_k : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht =
      Spec.map (CommRingCat.ofHom φk.toRingHom) ≫
        x1FiberAffineChart L ℓ h4 hℓL (ResidueFieldAt Q) := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)).hom_ext ?_ ?_
    · conv_lhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q)]
      rw [← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc, Category.assoc,
        ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL (LocalRingAt Q)).w,
        Category.assoc, ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL (ResidueFieldAt Q)).w,
        ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply CommRingCat.hom_ext; ext a
      change localRingAtToResidueFieldAt Q
          (φ (y1CoordRingMap (zLocAtToLocalRingAt (ℓ := ℓ) Q) L h4 a)) =
        φk (y1CoordRingMap (zLocAtToCharP (ResidueFieldAt Q) ℓ) L h4 a)
      rw [hφk, ← RingHom.comp_apply, ← y1CoordRingMap_comp,
        zLocAtToLocalRingAt_comp_toResidueFieldAt (ℓ := ℓ) Q]
    · rw [sectionBaseChange_over, Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      have h1 : φk.toRingHom.comp
          (algebraMap (ResidueFieldAt Q) (Y1CoordRing (ResidueFieldAt Q) L)) =
          RingHom.id (ResidueFieldAt Q) := by ext c; exact φk.commutes c
      rw [h1, CommRingCat.ofHom_id, Spec.map_id]
  have hspec := redPlace_of_localSection L ℓ h4 hℓL Q t ht
  have hsubK : (⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht,
      sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t ht⟩ :
      {s : Spec (.of (AlgebraicClosure ℚ)) ⟶ X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) //
        s ≫ (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) ↘ Spec (.of (AlgebraicClosure ℚ))) =
          𝟙 (Spec (.of (AlgebraicClosure ℚ)))}) =
      ⟨Spec.map (CommRingCat.ofHom φK.toRingHom) ≫
        x1FiberAffineChart L ℓ h4 hℓL (AlgebraicClosure ℚ), by
        rw [Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have h1 : φK.toRingHom.comp
            (algebraMap (AlgebraicClosure ℚ) (Y1CoordRing (AlgebraicClosure ℚ) L)) =
            RingHom.id (AlgebraicClosure ℚ) := by ext c; exact φK.commutes c
        rw [h1, CommRingCat.ofHom_id, Spec.map_id]⟩ :=
    Subtype.ext hbase_K
  have hsubk : (⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht,
      sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t ht⟩ :
      {s : Spec (.of (ResidueFieldAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q) //
        s ≫ (X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q) ↘ Spec (.of (ResidueFieldAt Q))) =
          𝟙 (Spec (.of (ResidueFieldAt Q)))}) =
      ⟨Spec.map (CommRingCat.ofHom φk.toRingHom) ≫
        x1FiberAffineChart L ℓ h4 hℓL (ResidueFieldAt Q), by
        rw [Category.assoc, x1FiberAffineChart_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have h1 : φk.toRingHom.comp
            (algebraMap (ResidueFieldAt Q) (Y1CoordRing (ResidueFieldAt Q) L)) =
            RingHom.id (ResidueFieldAt Q) := by ext c; exact φk.commutes c
        rw [h1, CommRingCat.ofHom_id, Spec.map_id]⟩ :=
    Subtype.ext hbase_k
  rw [hsubK, hsubk] at hspec
  exact hspec

/-- **Smooth proper divisor reduction homomorphism** `redDivisor Q` on `X₁(L)`. -/
noncomputable def redDivisor :
    Divisor (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) →+
      Divisor (ResidueFieldAt Q) (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L) :=
  WeilDivisor.pushforward (redPlace L ℓ h4 hℓL Q)

@[simp]
theorem redDivisor_ofPoint
    (v : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    redDivisor L ℓ h4 hℓL Q (WeilDivisor.ofPoint v) =
      WeilDivisor.ofPoint (redPlace L ℓ h4 hℓL Q v) :=
  WeilDivisor.pushforward_ofPoint (redPlace L ℓ h4 hℓL Q) v

/-- `redDivisor Q` preserves effective divisors (`hred_nonneg`). -/
theorem redDivisor_nonneg
    {D : Divisor (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)}
    (hD : 0 ≤ D) :
    0 ≤ redDivisor L ℓ h4 hℓL Q D := by
  classical
  intro w
  rw [redDivisor, WeilDivisor.pushforward_apply, Finsupp.zero_apply, Finsupp.mapDomain,
    Finsupp.sum_apply]
  exact Finsupp.sum_nonneg fun v _ ↦ by
    rw [Finsupp.single_apply]
    split_ifs
    · exact hD v
    · exact le_rfl

/-- `redDivisor Q` preserves divisor degree (`deg (redDivisor Q D) = deg D`). -/
theorem degree_redDivisor
    (D : Divisor (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    Divisor.degree (redDivisor L ℓ h4 hℓL Q D) = Divisor.degree D := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  have hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) :=
    isFunctionField_y1FunctionField_of_isDomain (AlgebraicClosure ℚ) L h4
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L)))
  have hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L) :=
    isFunctionField_y1FunctionField_of_charP (ResidueFieldAt Q) h4 hℓL
  rw [redDivisor, Divisor.degree_eq_weightedDegree, Divisor.degree_eq_weightedDegree,
    WeilDivisor.weightedDegree_pushforward, WeilDivisor.weightedDegree_apply,
    WeilDivisor.weightedDegree_apply]
  refine Finsupp.sum_congr fun v _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [(redPlace L ℓ h4 hℓL Q v).degree_eq_one_of_isAlgClosed_of_isFunctionField hFk,
    v.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]

end PointAndDivisorReduction

end PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction
