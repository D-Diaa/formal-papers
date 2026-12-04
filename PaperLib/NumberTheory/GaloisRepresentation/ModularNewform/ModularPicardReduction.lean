/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDivisorDescent

/-!
# Divisor Class Group and `Pic⁰` Reduction on `X₁(L)`

Using the number-field descent and order comparison results of `ModularDivisorDescent` together with
the DVR Picard specialization homomorphism of `ModularCurvePicard`, this module proves:
1. Subfield DVR localization `SubfieldLocalRing Q K` for every finite number field `K ⊂ ℚ̄`,
   together with its flatness over `ℤ_{(ℓ)}`, fraction field `K`, and residue field embedding into
   `ResidueFieldAt Q`.
2. Exact compatibility (`redDivisor_compat_picardSpecialization`) between `redDivisor Q` and
   `pullback (k_P → k_Q) ∘ picardSpecializationHom V K k_P` on divisors descended to `K`.
3. Preservation of principal divisors (`redDivisor_principal`), yielding the induced reduction
   homomorphisms `redClassGroup Q : Cl(Y₁(L)_{ℚ̄}) →+ Cl(Y₁(L)_{k_Q})` and
   `redPicZero Q : Pic⁰(Y₁(L)_{ℚ̄}) →+ Pic⁰(Y₁(L)_{k_Q})`.
4. Transport of `redPicZero Q` along `ResidueFieldAt Q ≃ₐ[ZMod ℓ] AlgebraicClosure (ZMod ℓ)` to
   `redPicZeroAlgClosure Q : Pic⁰(Y₁(L)_{ℚ̄}) →+ Pic⁰(Y₁(L)_{𝔽̄_ℓ})`.

## Main Declarations

* `subfieldPrimeIdeal`, `SubfieldLocalRing`, `SubfieldResidueField`,
  `isDiscreteValuationRing_subfieldLocalRing`, `subfieldLocalRing_flat_zLocAt`,
  `subfieldLocalRingToField_isFractionRing`, `subfieldResidueFieldToResidueFieldAt`
* `redDivisor_compat_picardSpecialization`
* `redDivisor_principal`, `redClassGroup`, `redPicZero`, `coe_redPicZero_apply`
* `isAlgClosure_residueFieldAt`, `residueFieldAtAlgEquivAlgClosure`,
  `y1FunctionFieldResidueEquivAlgClosure`, `redPicZeroAlgClosure`
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard
open PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorDescent
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction NumberField

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularPicardReduction

/-! ### 1. Subfield DVR Localization -/

section SubfieldLocalization

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]

/-- Prime ideal of `𝓞 K` lying under `Q` for an intermediate field `K ⊂ ℚ̄`. -/
noncomputable abbrev subfieldPrimeIdeal
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) : Ideal (𝓞 K) :=
  Q.comap (NumberField.RingOfIntegers.mapRingHom (K.val : K →+* AlgebraicClosure ℚ))

instance isPrime_subfieldPrimeIdeal (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    (subfieldPrimeIdeal Q K).IsPrime :=
  Ideal.IsPrime.comap _

omit [Q.IsPrime] in
include ℓ in
theorem subfieldPrimeIdeal_ne_bot (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    subfieldPrimeIdeal Q K ≠ ⊥ := by
  intro hbot
  have hℓQ : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ Q := by
    have hmem : (ℓ : ℤ) ∈ Ideal.span {(ℓ : ℤ)} := Ideal.subset_span rfl
    have hlo := Ideal.LiesOver.over (p := Ideal.span {(ℓ : ℤ)}) (P := Q)
    rw [hlo, Ideal.mem_comap] at hmem
    simpa using hmem
  have hℓP : (ℓ : 𝓞 K) ∈ subfieldPrimeIdeal Q K := by
    rw [subfieldPrimeIdeal, Ideal.mem_comap]
    simpa using hℓQ
  rw [hbot, Ideal.mem_bot] at hℓP
  exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) hℓP

/-- Localization of `𝓞 K` at the prime ideal `subfieldPrimeIdeal Q K` lying under `Q`. -/
abbrev SubfieldLocalRing (K : IntermediateField ℚ (AlgebraicClosure ℚ)) : Type :=
  Localization.AtPrime (subfieldPrimeIdeal Q K)

/-- Residue field of `SubfieldLocalRing Q K`. -/
abbrev SubfieldResidueField (K : IntermediateField ℚ (AlgebraicClosure ℚ)) : Type :=
  IsLocalRing.ResidueField (SubfieldLocalRing Q K)

include ℓ in
/-- For a finite number field `K ⊂ ℚ̄`, `SubfieldLocalRing Q K` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_subfieldLocalRing
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] :
    IsDiscreteValuationRing (SubfieldLocalRing Q K) := by
  have : NumberField K := ⟨⟩
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K)
    (subfieldPrimeIdeal_ne_bot ℓ Q K) (SubfieldLocalRing Q K)

/-- Canonical ring homomorphism `ZLocAt ℓ →+* SubfieldLocalRing Q K`. -/
noncomputable def zLocAtToSubfieldLocalRing (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    ZLocAt ℓ →+* SubfieldLocalRing Q K :=
  IsLocalization.lift (M := (intPrimeIdeal ℓ).primeCompl)
    (g := (algebraMap (𝓞 K) (SubfieldLocalRing Q K)).comp (algebraMap ℤ (𝓞 K)))
    fun s ↦ by
      have hsP : algebraMap ℤ (𝓞 K) s.1 ∉ subfieldPrimeIdeal Q K := by
        intro hmem
        have hunder : s.1 ∈ Q.under ℤ := by
          change algebraMap ℤ (𝓞 (AlgebraicClosure ℚ)) s.1 ∈ Q
          simpa [subfieldPrimeIdeal] using hmem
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
      exact IsLocalization.map_units (SubfieldLocalRing Q K)
        (⟨_, hsP⟩ : (subfieldPrimeIdeal Q K).primeCompl)

/-- Canonical local homomorphism `SubfieldLocalRing Q K →+* LocalRingAt Q`. -/
noncomputable def subfieldLocalRingToLocalRingAt
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    SubfieldLocalRing Q K →+* LocalRingAt Q :=
  Localization.localRingHom (subfieldPrimeIdeal Q K) Q
    (NumberField.RingOfIntegers.mapRingHom (K.val : K →+* AlgebraicClosure ℚ)) rfl

instance isLocalHom_subfieldLocalRingToLocalRingAt
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    IsLocalHom (subfieldLocalRingToLocalRingAt Q K) := by
  unfold subfieldLocalRingToLocalRingAt
  infer_instance

/-- Canonical embedding `SubfieldLocalRing Q K →+* K`. -/
noncomputable def subfieldLocalRingToField (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    SubfieldLocalRing Q K →+* K :=
  IsLocalization.lift (M := (subfieldPrimeIdeal Q K).primeCompl) (g := algebraMap (𝓞 K) K) fun s ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 <| by
      have : s.1 = 0 := Subtype.ext h0
      exact this ▸ (subfieldPrimeIdeal Q K).zero_mem

theorem subfieldLocalRingToField_isFractionRing (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ K] :
    let _ : Algebra (SubfieldLocalRing Q K) K := (subfieldLocalRingToField Q K).toAlgebra
    IsFractionRing (SubfieldLocalRing Q K) K := by
  have : NumberField K := ⟨⟩
  let _ : Algebra (SubfieldLocalRing Q K) K := (subfieldLocalRingToField Q K).toAlgebra
  have hinj : Function.Injective (subfieldLocalRingToField Q K) :=
    (IsLocalization.lift_injective_iff _).mpr fun a b ↦
      ⟨fun h ↦ by simpa [subfieldLocalRingToField] using congrArg (subfieldLocalRingToField Q K) h,
        fun h ↦ congrArg _ (Subtype.ext h)⟩
  refine ⟨fun s ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
      nonZeroDivisors.ne_zero s.2 (hinj (h0.trans (map_zero _).symm)),
    fun x ↦ ?_, fun {a b} h ↦ ⟨1, by simpa using hinj h⟩⟩
  obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  refine ⟨⟨algebraMap (𝓞 K) _ a, ⟨algebraMap (𝓞 K) _ s.1, ?_⟩⟩, ?_⟩
  · refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    have h0' : (algebraMap (𝓞 K) K) s.1 = 0 := by
      have := congrArg (subfieldLocalRingToField Q K) h0
      simp only [subfieldLocalRingToField, IsLocalization.lift_eq, map_zero] at this
      exact this
    exact nonZeroDivisors.ne_zero s.2 (Subtype.ext h0')
  · change x * subfieldLocalRingToField Q K (algebraMap (𝓞 K) _ s.1) =
      subfieldLocalRingToField Q K (algebraMap (𝓞 K) _ a)
    simpa [subfieldLocalRingToField] using hax

theorem subfieldLocalRingToLocalRingAt_comp_toAlgClosure
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    (localRingAtToAlgClosure Q).comp (subfieldLocalRingToLocalRingAt Q K) =
      (K.val : K →+* AlgebraicClosure ℚ).comp (subfieldLocalRingToField Q K) := by
  refine IsLocalization.ringHom_ext (subfieldPrimeIdeal Q K).primeCompl ?_
  ext a
  change localRingAtToAlgClosure Q
      (subfieldLocalRingToLocalRingAt Q K (algebraMap (𝓞 K) _ a)) =
    (K.val : K →+* AlgebraicClosure ℚ) (subfieldLocalRingToField Q K (algebraMap (𝓞 K) _ a))
  rw [subfieldLocalRingToLocalRingAt, Localization.localRingHom_to_map,
    subfieldLocalRingToField, IsLocalization.lift_eq]
  exact IsLocalization.lift_eq (M := Q.primeCompl) _ _

theorem zLocAtToSubfieldLocalRing_comp_toField (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    (subfieldLocalRingToField Q K).comp (zLocAtToSubfieldLocalRing ℓ Q K) =
      zLocAtToCharZero ℓ K :=
  IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (RingHom.ext fun n ↦ by
    simp only [eq_intCast])

theorem subfieldLocalRing_flat_zLocAt (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    let _ : Algebra (ZLocAt ℓ) (SubfieldLocalRing Q K) :=
      (zLocAtToSubfieldLocalRing ℓ Q K).toAlgebra
    Module.Flat (ZLocAt ℓ) (SubfieldLocalRing Q K) := by
  let _ : Algebra (ZLocAt ℓ) (SubfieldLocalRing Q K) :=
    (zLocAtToSubfieldLocalRing ℓ Q K).toAlgebra
  have hcomp := zLocAtToSubfieldLocalRing_comp_toField ℓ Q K
  have hinj : Function.Injective (zLocAtToSubfieldLocalRing ℓ Q K) := by
    have h1 : Function.Injective (zLocAtToCharZero ℓ K) := by
      intro x y hxy
      obtain ⟨⟨a, s⟩, hx_eq⟩ := IsLocalization.mk'_surjective (intPrimeIdeal ℓ).primeCompl x
      obtain ⟨⟨b, t⟩, hy_eq⟩ := IsLocalization.mk'_surjective (intPrimeIdeal ℓ).primeCompl y
      dsimp only at hx_eq hy_eq
      rw [← hx_eq, ← hy_eq] at hxy ⊢
      have hs : zLocAtToCharZero ℓ K (IsLocalization.mk' _ a s) * (s : K) = (a : K) := by
        rw [← show zLocAtToCharZero ℓ K (algebraMap ℤ (ZLocAt ℓ) s) = (s : K) by
              simp only [eq_intCast, map_intCast],
          ← map_mul, IsLocalization.mk'_spec]
        simp only [eq_intCast, map_intCast]
      have ht : zLocAtToCharZero ℓ K (IsLocalization.mk' _ b t) * (t : K) = (b : K) := by
        rw [← show zLocAtToCharZero ℓ K (algebraMap ℤ (ZLocAt ℓ) t) = (t : K) by
              simp only [eq_intCast, map_intCast],
          ← map_mul, IsLocalization.mk'_spec]
        simp only [eq_intCast, map_intCast]
      have hab : ((a * t : ℤ) : K) = ((b * s : ℤ) : K) := by
        push_cast
        rw [← hs, ← ht, hxy, mul_assoc, mul_comm (s : K), ← mul_assoc]
      have hab' : (t : ℤ) * a = (s : ℤ) * b := by
        rw [mul_comm, mul_comm (s : ℤ)]
        exact Int.cast_injective hab
      exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap ℤ (ZLocAt ℓ)) hab')
    rw [← hcomp] at h1
    exact Function.Injective.of_comp (f := subfieldLocalRingToField Q K) h1
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.eq_bot_iff]
  rintro x ⟨r, hr⟩
  have hr0 : (r : ZLocAt ℓ) ≠ 0 := nonZeroDivisors.ne_zero r.2
  have hrx : zLocAtToSubfieldLocalRing ℓ Q K r * x = 0 := hr
  rcases mul_eq_zero.mp hrx with h | h
  · exact absurd (hinj (h.trans (map_zero _).symm)) hr0
  · exact h

variable [Q.IsMaximal]

/-- Canonical embedding of residue fields `SubfieldResidueField Q K →+* ResidueFieldAt Q`. -/
noncomputable def subfieldResidueFieldToResidueFieldAt
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    SubfieldResidueField Q K →+* ResidueFieldAt Q :=
  (localRingAtResidueEquiv Q).toRingHom.comp
    (IsLocalRing.ResidueField.map (subfieldLocalRingToLocalRingAt Q K))

theorem subfieldResidueFieldToResidueFieldAt_residue
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (x : SubfieldLocalRing Q K) :
    subfieldResidueFieldToResidueFieldAt Q K (IsLocalRing.residue _ x) =
      localRingAtToResidueFieldAt Q (subfieldLocalRingToLocalRingAt Q K x) := by
  change localRingAtResidueEquiv Q
      (IsLocalRing.ResidueField.map (subfieldLocalRingToLocalRingAt Q K)
        (IsLocalRing.residue _ x)) = _
  rw [IsLocalRing.ResidueField.map_residue, localRingAtResidueEquiv_residue]

omit [Fact ℓ.Prime] in
theorem charP_subfieldResidueField (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    CharP (SubfieldResidueField Q K) ℓ := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  exact (RingHom.charP_iff_charP (subfieldResidueFieldToResidueFieldAt Q K) ℓ).mpr this

end SubfieldLocalization

/-! ### 2. Compatibility with DVR Picard Specialization, `redDivisor_principal`, and `redPicZero` -/

section PicardSpecializationBridge

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]
  (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]

/-- Multiplicativity of `toLineBundleClass` on finite sums of `ℤ`-multiples of Weil divisors. -/
private theorem toLineBundleClass_finset_sum_zsmul {X : Scheme.{0}} [IsIntegral X]
    [IsNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    {ι : Type*} (s : Finset ι) (c : ι → ℤ) (f : ι → SchemeWeilDivisor X) :
    SchemeWeilDivisor.toLineBundleClass hX (∑ i ∈ s, c i • f i) =
      ∏ i ∈ s, (SchemeWeilDivisor.toLineBundleClass hX (f i)) ^ c i := by
  have : Fact (∀ y : X, Order.coheight y ≤ 1) := ⟨hX⟩
  have hzsmul : ∀ (n : ℤ) (D : SchemeWeilDivisor X),
      SchemeWeilDivisor.toLineBundleClass hX (n • D) =
        (SchemeWeilDivisor.toLineBundleClass hX D) ^ n := fun n D ↦ by
    have h1 := map_zsmul (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X) n
      ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D)
    have h2 := congrArg Additive.toMul h1
    simpa [SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply, ← map_zsmul,
      SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass] using h2
  induction s using Finset.cons_induction with
  | empty => simp [SchemeWeilDivisor.toLineBundleClass_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons, SchemeWeilDivisor.toLineBundleClass_add, hzsmul, ih]

/-- **Master compatibility theorem between `redDivisor Q` and DVR Picard specialization**: for any
finite number field `K ⊂ ℚ̄`, finite set of places `S` descended to `K`-sections `s_v`, and integer
coefficients `c : Place ℚ̄ _ → ℤ` supported in `S`, applying `pullback (k_P → k_Q) ∘ sp_V` to the
descended divisor `D_K = ∑_{v ∈ S} c(v) • [p_v]` on `X₁(L)_K` gives the line bundle class of
`redDivisor Q (∑_{v ∈ S} c(v) • [v])` on `X₁(L)_{k_Q}`. -/
theorem redDivisor_compat_picardSpecialization
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K]
    (S : Finset (Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)))
    (c : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) → ℤ)
    (sK : ∀ v ∈ S,
      Spec (.of K) ⟶
        let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
        X1Fiber L ℓ h4 hℓL K)
    (hsK : ∀ v (hv : v ∈ S),
      let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
      sK v hv ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hsK_bc : ∀ v (hv : v ∈ S),
      let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
      let _ : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
        IsScalarTower.of_algebraMap_eq fun r ↦
          (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
      sectionBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ) (sK v hv) (hsK v hv) =
        ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v).1) :
    let V := SubfieldLocalRing Q K
    let kP := SubfieldResidueField Q K
    let _ : IsDiscreteValuationRing V := isDiscreteValuationRing_subfieldLocalRing ℓ Q K
    let _ : Algebra (ZLocAt ℓ) V := (zLocAtToSubfieldLocalRing ℓ Q K).toAlgebra
    let _ : Module.Flat (ZLocAt ℓ) V := subfieldLocalRing_flat_zLocAt ℓ Q K
    let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
    let _ : Algebra V K := (subfieldLocalRingToField Q K).toAlgebra
    let _ : IsScalarTower (ZLocAt ℓ) V K := IsScalarTower.of_algebraMap_eq fun r ↦
      (RingHom.congr_fun (zLocAtToSubfieldLocalRing_comp_toField ℓ Q K) r).symm
    let _ : IsFractionRing V K := subfieldLocalRingToField_isFractionRing Q K
    let _ : CharP kP ℓ := charP_subfieldResidueField ℓ Q K
    let _ : Algebra (ZLocAt ℓ) kP := (zLocAtToCharP kP ℓ).toAlgebra
    let _ : IsScalarTower (ZLocAt ℓ) V kP := IsScalarTower.of_algebraMap_eq fun r ↦ by
      have h : (IsLocalRing.residue V).comp (zLocAtToSubfieldLocalRing ℓ Q K) =
          zLocAtToCharP kP ℓ :=
        IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
          (RingHom.ext fun n ↦ by simp only [eq_intCast])
      exact (RingHom.congr_fun h r).symm
    let _ : Algebra kP (ResidueFieldAt Q) := (subfieldResidueFieldToResidueFieldAt Q K).toAlgebra
    let _ : IsScalarTower (ZLocAt ℓ) kP (ResidueFieldAt Q) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
        have h : (subfieldResidueFieldToResidueFieldAt Q K).comp (zLocAtToCharP kP ℓ) =
            zLocAtToCharP (ResidueFieldAt Q) ℓ :=
          IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
            (RingHom.ext fun n ↦ by simp only [eq_intCast])
        exact (RingHom.congr_fun h r).symm
    let _ : IsIntegral (X1Fiber L ℓ h4 hℓL K) := isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL K rfl
    let _ := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
    let _ := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)
    let DK : SchemeWeilDivisor (X1Fiber L ℓ h4 hℓL K) :=
      ∑ v ∈ S.attach, c v.1 •
        WeilDivisor.ofPoint (⟨sK v.1 v.2 (closedPoint K),
          (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL K _).mp
            (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (hsK v.1 v.2))⟩ :
          CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K))
    let DΩ : Divisor (AlgebraicClosure ℚ)
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) :=
      ∑ v ∈ S, c v • WeilDivisor.ofPoint v
    LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL kP (ResidueFieldAt Q))
        (picardSpecializationHom L ℓ h4 hℓL V K kP rfl (RingEquiv.refl kP) (fun _ ↦ rfl)
          (SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K) DK)) =
      SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q))
        ((schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).symm
          (redDivisor L ℓ h4 hℓL Q DΩ)) := by
  intro V kP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DK DΩ
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  have : IsIntegral (X1Fiber L ℓ h4 hℓL kP) := isIntegral_x1Fiber_of_charP kP h4 hℓL rfl
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL kP
  let _ : Algebra V (LocalRingAt Q) := (subfieldLocalRingToLocalRingAt Q K).toAlgebra
  have : IsScalarTower (ZLocAt ℓ) V (LocalRingAt Q) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    have h : (subfieldLocalRingToLocalRingAt Q K).comp (zLocAtToSubfieldLocalRing ℓ Q K) =
        zLocAtToLocalRingAt (ℓ := ℓ) Q :=
      IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
        (RingHom.ext fun n ↦ by simp only [eq_intCast])
    exact (RingHom.congr_fun h r).symm
  have htower_gen : ∀ x : V,
      (algebraMap K (AlgebraicClosure ℚ)) (subfieldLocalRingToField Q K x) =
        localRingAtToAlgClosure Q (subfieldLocalRingToLocalRingAt Q K x) := fun x ↦
    (RingHom.congr_fun (subfieldLocalRingToLocalRingAt_comp_toAlgClosure Q K) x).symm
  have htower_spec : ∀ x : V,
      subfieldResidueFieldToResidueFieldAt Q K (IsLocalRing.residue V x) =
        localRingAtToResidueFieldAt Q (subfieldLocalRingToLocalRingAt Q K x) :=
    subfieldResidueFieldToResidueFieldAt_residue Q K
  -- Rewrite both sides as products over `v ∈ S.attach` and prove equality termwise.
  have hD_rhs : (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).symm
      (redDivisor L ℓ h4 hℓL Q DΩ) =
      ∑ v ∈ S.attach, c v.1 •
        WeilDivisor.ofPoint ((codimOneEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)).symm
          (redPlace L ℓ h4 hℓL Q v.1)) := by
    dsimp only [DΩ]
    rw [map_sum, map_sum, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_zsmul, map_zsmul, redDivisor_ofPoint]
    congr 1
    apply (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).injective
    rw [AddEquiv.apply_symm_apply, schemeWeilDivisorEquivY1Divisor_ofPoint,
      Equiv.apply_symm_apply]
  rw [toLineBundleClass_finset_sum_zsmul, map_prod,
    ← LineBundleClass.pullbackHom_apply, map_prod, hD_rhs,
    toLineBundleClass_finset_sum_zsmul]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [map_zpow, map_zpow, LineBundleClass.pullbackHom_apply]
  congr 1
  -- Lift `sK v.1 v.2` to a `V`-section `tV` via valuative criterion over the DVR `V`.
  obtain ⟨⟨tV, htV⟩, htV_gen, -⟩ := existsUnique_section_lift_x1Fiber_of_valuationRing L ℓ h4 hℓL
    V K (sK v.1 v.2) (hsK v.1 v.2)
  let pkP : CodimensionOnePoint (X1Fiber L ℓ h4 hℓL kP) :=
    ⟨sectionBaseChange L ℓ h4 hℓL V kP tV htV (closedPoint kP),
      (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL kP _).mp
        (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
          (sectionBaseChange_over L ℓ h4 hℓL V kP tV htV))⟩
  let tW := sectionBaseChange L ℓ h4 hℓL V (LocalRingAt Q) tV htV
  have htW := sectionBaseChange_over L ℓ h4 hℓL V (LocalRingAt Q) tV htV
  have htW_bc := sectionBaseChange_comp_baseChange L ℓ h4 hℓL V (LocalRingAt Q) tV htV
  have : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
  have htW_gen : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) tW htW =
      ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1).1 := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)).hom_ext ?_ ?_
    · rw [← hsK_bc v.1 v.2]
      conv_lhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ),
          ← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc,
          ← x1FiberBaseChange_comp_fst L ℓ h4 hℓL V (LocalRingAt Q),
          ← Category.assoc tW, htW_bc, ← Category.assoc, ← Category.assoc]
      conv_rhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL K (AlgebraicClosure ℚ),
          ← Category.assoc, sectionBaseChange_comp_baseChange, ← htV_gen, Category.assoc,
          ← x1FiberBaseChange_comp_fst L ℓ h4 hℓL V K,
          ← Category.assoc (sectionBaseChange L ℓ h4 hℓL V K tV htV),
          sectionBaseChange_comp_baseChange, ← Category.assoc, ← Category.assoc]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      ext x
      exact (htower_gen x).symm
    · rw [sectionBaseChange_over,
        ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1).2]
  have htW_spec : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) tW htW =
      sectionBaseChange L ℓ h4 hℓL kP (ResidueFieldAt Q)
        (sectionBaseChange L ℓ h4 hℓL V kP tV htV)
        (sectionBaseChange_over L ℓ h4 hℓL V kP tV htV) := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)).hom_ext ?_ ?_
    · conv_lhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q),
          ← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc,
          ← x1FiberBaseChange_comp_fst L ℓ h4 hℓL V (LocalRingAt Q),
          ← Category.assoc tW, htW_bc, ← Category.assoc, ← Category.assoc]
      conv_rhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL kP (ResidueFieldAt Q),
          ← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc,
          ← x1FiberBaseChange_comp_fst L ℓ h4 hℓL V kP,
          ← Category.assoc (sectionBaseChange L ℓ h4 hℓL V kP tV htV),
          sectionBaseChange_comp_baseChange, ← Category.assoc, ← Category.assoc]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      ext x
      exact (htower_spec x).symm
    · rw [sectionBaseChange_over, sectionBaseChange_over]
  have hred_v : redPlace L ℓ h4 hℓL Q v.1 =
      sectionEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)
        ⟨sectionBaseChange L ℓ h4 hℓL kP (ResidueFieldAt Q)
            (sectionBaseChange L ℓ h4 hℓL V kP tV htV)
            (sectionBaseChange_over L ℓ h4 hℓL V kP tV htV),
          sectionBaseChange_over L ℓ h4 hℓL kP (ResidueFieldAt Q) _ _⟩ := by
    have h1 := redPlace_of_localSection L ℓ h4 hℓL Q tW htW
    have hsub1 : (⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) tW htW,
        sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) tW htW⟩ :
        {s : Spec (.of (AlgebraicClosure ℚ)) ⟶ X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) //
          s ≫ (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) ↘ Spec (.of (AlgebraicClosure ℚ))) = 𝟙 _}) =
        (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1 := Subtype.ext htW_gen
    have hsub2 : (⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) tW htW,
        sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) tW htW⟩ :
        {s : Spec (.of (ResidueFieldAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q) //
          s ≫ (X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q) ↘ Spec (.of (ResidueFieldAt Q))) = 𝟙 _}) =
        ⟨sectionBaseChange L ℓ h4 hℓL kP (ResidueFieldAt Q)
            (sectionBaseChange L ℓ h4 hℓL V kP tV htV)
            (sectionBaseChange_over L ℓ h4 hℓL V kP tV htV),
          sectionBaseChange_over L ℓ h4 hℓL kP (ResidueFieldAt Q) _ _⟩ := Subtype.ext htW_spec
    rw [hsub1, Equiv.apply_symm_apply, hsub2] at h1
    exact h1
  have hpt_eq : ((codimOneEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)).symm
      (redPlace L ℓ h4 hℓL Q v.1) : X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)) =
      sectionBaseChange L ℓ h4 hℓL kP (ResidueFieldAt Q)
        (sectionBaseChange L ℓ h4 hℓL V kP tV htV)
        (sectionBaseChange_over L ℓ h4 hℓL V kP tV htV) (closedPoint (ResidueFieldAt Q)) := by
    rw [hred_v, sectionEquivY1Place_apply, Equiv.symm_apply_apply, coe_sectionEquivCodimOne_apply]
  rw [picardSpecializationHom_section L ℓ h4 hℓL V K kP rfl (RingEquiv.refl kP) (fun _ ↦ rfl)
      tV htV _ (by dsimp only; rw [htV_gen]) pkP rfl,
    pullback_toLineBundleClass_ofPoint L ℓ h4 hℓL kP (ResidueFieldAt Q)
      (sectionBaseChange L ℓ h4 hℓL V kP tV htV) (sectionBaseChange_over L ℓ h4 hℓL V kP tV htV)
      pkP rfl _ hpt_eq]

/-- **Principal divisor preservation (`hred_prin`)**: `redDivisor Q` carries principal divisors of
`Y1FunctionField (AlgebraicClosure ℚ) L` to principal divisors of
`Y1FunctionField (ResidueFieldAt Q) L`. -/
theorem redDivisor_principal
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (f : (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)ˣ) :
    redDivisor L ℓ h4 hℓL Q (Divisor.principal hF f) ∈
      (Place.orderSystem hFk).principalSubgroup := by
  let S := (Divisor.principal hF f).support
  obtain ⟨K, hFinK, -, hf_desc, hS_desc⟩ :=
    exists_descent_numberField_of_unit_and_places L ℓ h4 hℓL f S ∅
  let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
  let _ : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_charZero L h4 K
  let _ : IsIntegral (X1Fiber L ℓ h4 hℓL K) := isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL K rfl
  obtain ⟨fK, hfK⟩ := hf_desc
  choose sK hsK hsK_bc using hS_desc
  have hcomp := redDivisor_compat_picardSpecialization L ℓ h4 hℓL Q K S
    (fun v ↦ Divisor.principal hF f v) sK hsK hsK_bc
  have hDΩ : ∑ v ∈ S, (Divisor.principal hF f v) • WeilDivisor.ofPoint v =
      Divisor.principal hF f := by
    refine Finsupp.ext fun v ↦ ?_
    rw [← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply]
    by_cases hv : v ∈ S
    · rw [Finset.sum_eq_single v
        (fun w _ hw ↦ by
          rw [Finsupp.smul_apply, smul_eq_mul]
          change (Divisor.principal hF f w) * WeilDivisor.coeff (WeilDivisor.ofPoint w) v = 0
          rw [WeilDivisor.coeff_ofPoint_of_ne hw.symm, mul_zero])
        (fun h ↦ absurd hv h)]
      rw [Finsupp.smul_apply, smul_eq_mul]
      change (Divisor.principal hF f v) * WeilDivisor.coeff (WeilDivisor.ofPoint v) v = _
      rw [WeilDivisor.coeff_ofPoint_self, mul_one]
    · rw [Finset.sum_eq_zero fun w hw ↦ by
        rw [Finsupp.smul_apply, smul_eq_mul]
        change (Divisor.principal hF f w) * WeilDivisor.coeff (WeilDivisor.ofPoint w) v = 0
        have hwv : v ≠ w := fun h ↦ hv (h ▸ hw)
        rw [WeilDivisor.coeff_ofPoint_of_ne hwv, mul_zero]]
      exact (Finsupp.notMem_support_iff.mp hv).symm
  have hDK_prin := principalDivisor_descent_eq_sum L ℓ h4 hℓL K f hF fK hfK sK hsK hsK_bc
  dsimp only [S] at hDΩ hDK_prin
  dsimp only at hcomp
  rw [hDΩ, ← hDK_prin] at hcomp
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)
  have hDK_one : ∀ g, SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K)
      ((WeilDivisor.OrderSystem.ofScheme (X1Fiber L ℓ h4 hℓL K)).principalDivisor g) = 1 :=
    fun g ↦ by
      rw [← SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor,
        SchemeWeilDivisor.classGroupToLineBundleClass_zero]
  rw [hDK_one, map_one, LineBundleClass.pullback_one] at hcomp
  have hcls :
      (WeilDivisor.OrderSystem.ofScheme (X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q))).divisorClass
        ((schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).symm
          (redDivisor L ℓ h4 hℓL Q (Divisor.principal hF f))) = 0 := by
    apply SchemeWeilDivisor.classGroupToLineBundleClass_injective
      (coheight_le_one_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q))
    rw [SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
      SchemeWeilDivisor.classGroupToLineBundleClass_zero]
    exact hcomp.symm
  obtain ⟨z, hz⟩ :=
    (WeilDivisor.OrderSystem.mem_principalSubgroup _).mp
      ((WeilDivisor.OrderSystem.divisorClass_eq_zero_iff _).mp hcls)
  rw [← (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).apply_symm_apply
    (redDivisor L ℓ h4 hℓL Q (Divisor.principal hF f)), ← hz]
  have hz' := schemeWeilDivisorEquivY1Divisor_principal L ℓ h4 hℓL (ResidueFieldAt Q) hFk
    (Additive.toMul z)
  rw [ofMul_toMul] at hz'
  rw [hz']
  exact (WeilDivisor.OrderSystem.mem_principalSubgroup _).mpr
    ⟨Additive.ofMul ((Units.map (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL
      (ResidueFieldAt Q) : _ →* _)) (Additive.toMul z)),
      by rw [Divisor.principalDivisor_eq hFk, toMul_ofMul]⟩

/-- **Divisor class group reduction homomorphism**
`redClassGroup Q : Cl(Y₁(L)_{ℚ̄}) →+ Cl(Y₁(L)_{k_Q})`. -/
noncomputable def redClassGroup
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L)) :
    (Place.orderSystem hF).ClassGroup →+ (Place.orderSystem hFk).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF)
    ((Place.orderSystem hFk).divisorClass.comp (redDivisor L ℓ h4 hℓL Q))
    (fun z ↦ by
      rw [AddMonoidHom.comp_apply, Divisor.principalDivisor_eq hF,
        WeilDivisor.OrderSystem.divisorClass_eq_zero_iff]
      exact redDivisor_principal L ℓ h4 hℓL Q hF hFk (Additive.toMul z))

@[simp]
theorem redClassGroup_divisorClass
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (D : Divisor (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    redClassGroup L ℓ h4 hℓL Q hF hFk ((Place.orderSystem hF).divisorClass D) =
      (Place.orderSystem hFk).divisorClass (redDivisor L ℓ h4 hℓL Q D) := by
  exact WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass (Place.orderSystem hF) _ _ D

theorem degreeClass_redClassGroup
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (c : (Place.orderSystem hF).ClassGroup) :
    Divisor.degreeClass hFk (redClassGroup L ℓ h4 hℓL Q hF hFk c) =
      Divisor.degreeClass hF c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [redClassGroup_divisorClass, Divisor.degreeClass_divisorClass,
    Divisor.degreeClass_divisorClass, degree_redDivisor]

/-- **Degree-zero Picard reduction homomorphism**
`redPicZero Q : Pic⁰(Y₁(L)_{ℚ̄}) →+ Pic⁰(Y₁(L)_{k_Q})`. -/
noncomputable def redPicZero
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L)) :
    (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hFk).ker :=
  ((redClassGroup L ℓ h4 hℓL Q hF hFk).comp (Divisor.degreeClass hF).ker.subtype).codRestrict
    (Divisor.degreeClass hFk).ker fun c ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        degreeClass_redClassGroup]
      exact c.2

@[simp]
theorem coe_redPicZero_apply
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (c : (Divisor.degreeClass hF).ker) :
    (redPicZero L ℓ h4 hℓL Q hF hFk c : (Place.orderSystem hFk).ClassGroup) =
      redClassGroup L ℓ h4 hℓL Q hF hFk c.1 := by
  rfl

end PicardSpecializationBridge

/-! ### 3. Transport to `AlgebraicClosure (ZMod ℓ)` -/

section AlgClosureTransport

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]
  (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]

omit [Q.IsPrime] in
/-- Every element of `ResidueFieldAt Q` is algebraic over `ZMod ℓ`, so `ResidueFieldAt Q` is an
algebraic closure of `ZMod ℓ`. -/
theorem isAlgClosure_residueFieldAt :
    have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
    let _ : Algebra (ZMod ℓ) (ResidueFieldAt Q) :=
      (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).toAlgebra
    IsAlgClosure (ZMod ℓ) (ResidueFieldAt Q) := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ : Algebra (ZMod ℓ) (ResidueFieldAt Q) :=
    (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).toAlgebra
  refine
    { isAlgClosed := isAlgClosed_residueFieldAt_quot Q
      isAlgebraic := ⟨fun y ↦ ?_⟩ }
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp_monic, hp_eval⟩ := x.2
  have hq_monic : (p.map (Int.castRingHom (ZMod ℓ))).Monic := hp_monic.map _
  refine ⟨p.map (Int.castRingHom (ZMod ℓ)), hq_monic.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap (ZMod ℓ) (ResidueFieldAt Q)).comp (Int.castRingHom (ZMod ℓ)) =
      (Ideal.Quotient.mk Q).comp (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) := by
    ext; simp
  rw [hcomp, ← Polynomial.hom_eval₂]
  have hx0 : Polynomial.eval₂ (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) x p = 0 := by
    apply Subtype.ext
    change algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ) _ = 0
    rw [Polynomial.hom_eval₂]
    have hc : (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)).comp
        (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) = algebraMap ℤ (AlgebraicClosure ℚ) := by
      ext; simp
    rw [hc]
    exact hp_eval
  rw [hx0, map_zero]

/-- Chosen `ZMod ℓ`-algebra isomorphism `ResidueFieldAt Q ≃ₐ[ZMod ℓ] AlgebraicClosure (ZMod ℓ)`. -/
noncomputable def residueFieldAtAlgEquivAlgClosure :
    have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
    let _ : Algebra (ZMod ℓ) (ResidueFieldAt Q) :=
      (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).toAlgebra
    ResidueFieldAt Q ≃ₐ[ZMod ℓ] AlgebraicClosure (ZMod ℓ) := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ : Algebra (ZMod ℓ) (ResidueFieldAt Q) :=
    (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).toAlgebra
  have : IsAlgClosure (ZMod ℓ) (ResidueFieldAt Q) := isAlgClosure_residueFieldAt ℓ Q
  exact IsAlgClosure.equiv (ZMod ℓ) (ResidueFieldAt Q) (AlgebraicClosure (ZMod ℓ))

/-- Induced ring isomorphism between function fields over `ResidueFieldAt Q` and
`AlgebraicClosure (ZMod ℓ)`. -/
noncomputable def y1FunctionFieldResidueEquivAlgClosure :
    ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L ≃+*
      ModularCurveReduction.Y1FunctionField (AlgebraicClosure (ZMod ℓ)) L := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ : Algebra (ZMod ℓ) (ResidueFieldAt Q) :=
    (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).toAlgebra
  let σ : ResidueFieldAt Q ≃+* AlgebraicClosure (ZMod ℓ) :=
    (residueFieldAtAlgEquivAlgClosure ℓ Q).toRingEquiv
  let eCoord :
      Y1CoordRing (ResidueFieldAt Q) L ≃+* Y1CoordRing (AlgebraicClosure (ZMod ℓ)) L :=
    RingEquiv.ofRingHom (y1CoordRingMap σ.toRingHom L h4) (y1CoordRingMap σ.symm.toRingHom L h4)
      (by
        have hid : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id _ := by
          ext x; exact σ.apply_symm_apply x
        rw [← y1CoordRingMap_comp, hid, y1CoordRingMap_id])
      (by
        have hid : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ := by
          ext x; exact σ.symm_apply_apply x
        rw [← y1CoordRingMap_comp, hid, y1CoordRingMap_id])
  exact IsFractionRing.ringEquivOfRingEquiv eCoord

/-- Reduction homomorphism `Pic⁰(Y₁(L)_{ℚ̄}) →+ Pic⁰(Y₁(L)_{𝔽̄_ℓ})` transported to
`AlgebraicClosure (ZMod ℓ)`. -/
noncomputable def redPicZeroAlgClosure
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    [IsDomain (Y1CoordRing (AlgebraicClosure (ZMod ℓ)) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (hFbar : TauCeti.IsFunctionField (AlgebraicClosure (ZMod ℓ))
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure (ZMod ℓ)) L)) :
    (Divisor.degreeClass hF).ker →+ (Divisor.degreeClass hFbar).ker := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ : Algebra (ZMod ℓ) (ResidueFieldAt Q) :=
    (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).toAlgebra
  let σ : ResidueFieldAt Q ≃+* AlgebraicClosure (ZMod ℓ) :=
    (residueFieldAtAlgEquivAlgClosure ℓ Q).toRingEquiv
  let τ := y1FunctionFieldResidueEquivAlgClosure L ℓ h4 Q
  have hστ : ∀ c : ResidueFieldAt Q,
      τ (algebraMap (ResidueFieldAt Q) _ c) =
        algebraMap (AlgebraicClosure (ZMod ℓ)) _ (σ c) := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (ResidueFieldAt Q) (Y1CoordRing (ResidueFieldAt Q) L),
      IsScalarTower.algebraMap_apply (AlgebraicClosure (ZMod ℓ))
        (Y1CoordRing (AlgebraicClosure (ZMod ℓ)) L)]
    change IsFractionRing.ringEquivOfRingEquiv _ (algebraMap _ _ _) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    exact y1CoordRingMap_algebraMap σ.toRingHom L h4 c
  exact (Divisor.degreeZeroClassGroupEquivOfRingEquiv σ τ hστ hFk hFbar).toAddMonoidHom.comp
    (redPicZero L ℓ h4 hℓL Q hF hFk)

/-- The kernel of `redPicZeroAlgClosure Q` coincides with the kernel of `redPicZero Q`. -/
theorem redPicZeroAlgClosure_eq_zero_iff
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    [IsDomain (Y1CoordRing (AlgebraicClosure (ZMod ℓ)) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (hFbar : TauCeti.IsFunctionField (AlgebraicClosure (ZMod ℓ))
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure (ZMod ℓ)) L))
    (c : (Divisor.degreeClass hF).ker) :
    redPicZeroAlgClosure L ℓ h4 hℓL Q hF hFk hFbar c = 0 ↔
      redPicZero L ℓ h4 hℓL Q hF hFk c = 0 := by
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ : Algebra (ZMod ℓ) (ResidueFieldAt Q) :=
    (ZMod.castHom (dvd_refl ℓ) (ResidueFieldAt Q)).toAlgebra
  let σ : ResidueFieldAt Q ≃+* AlgebraicClosure (ZMod ℓ) :=
    (residueFieldAtAlgEquivAlgClosure ℓ Q).toRingEquiv
  let τ := y1FunctionFieldResidueEquivAlgClosure L ℓ h4 Q
  have hστ : ∀ x : ResidueFieldAt Q,
      τ (algebraMap (ResidueFieldAt Q) _ x) =
        algebraMap (AlgebraicClosure (ZMod ℓ)) _ (σ x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply (ResidueFieldAt Q) (Y1CoordRing (ResidueFieldAt Q) L),
      IsScalarTower.algebraMap_apply (AlgebraicClosure (ZMod ℓ))
        (Y1CoordRing (AlgebraicClosure (ZMod ℓ)) L)]
    change IsFractionRing.ringEquivOfRingEquiv _ (algebraMap _ _ _) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    exact y1CoordRingMap_algebraMap σ.toRingHom L h4 x
  change (Divisor.degreeZeroClassGroupEquivOfRingEquiv σ τ hστ hFk hFbar)
      (redPicZero L ℓ h4 hℓL Q hF hFk c) = 0 ↔ _
  exact map_eq_zero_iff (Divisor.degreeZeroClassGroupEquivOfRingEquiv σ τ hστ hFk hFbar)
    (AddEquiv.injective _)

end AlgClosureTransport

end PaperLib.GaloisRepresentation.ModularNewform.ModularPicardReduction
