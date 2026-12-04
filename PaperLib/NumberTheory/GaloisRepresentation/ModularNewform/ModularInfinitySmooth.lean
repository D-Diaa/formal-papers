module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularFiberRegularity

import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.IntegralClosure
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.RegularLocalRing.Descent

/-!
# Smoothness of the Infinity Chart `Y1InfRing` over `ℤ_{(ℓ)}`

This module constructs the local ring `ZLocAt ℓ = ℤ_{(ℓ)}` and proves
`smooth_y1InfRing_zLocAt : Algebra.Smooth (ZLocAt ℓ) (Y1InfRing (ZLocAt ℓ) ℚ L)` for every
`4 ≤ L` and prime `ℓ ∤ L`, by cyclotomic étale descent from
`isRegularRing_residueField_tensor_y1InfRing` together with generic-fiber Dedekind regularity
and `Algebra.Smooth.of_formallySmooth_fiber`.

## Main Declarations

* `intPrimeIdeal`, `ZLocAt`: the localization `ℤ_{(ℓ)}` at a prime `ℓ`.
* `smooth_y1InfRing_zLocAt`: `Algebra.Smooth (ZLocAt ℓ) (Y1InfRing (ZLocAt ℓ) ℚ L)`.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial PowerSeries TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSections
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateEquivariance
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspAlgebra
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspInvariants
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspCompletion
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberRegularity

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth

universe u

/-! ### 3. The Local Ring `ℤ_{(ℓ)}` and Smoothness of `Y1InfRing (ZLocAt ℓ) ℚ L` -/

section ZLocAtSmooth

/-- The prime ideal `(ℓ) ⊂ ℤ` for a prime natural number `ℓ`. -/
def intPrimeIdeal (ℓ : ℕ) : Ideal ℤ := Ideal.span {(ℓ : ℤ)}

@[simp]
theorem mem_intPrimeIdeal_iff (ℓ : ℕ) (n : ℤ) : n ∈ intPrimeIdeal ℓ ↔ (ℓ : ℤ) ∣ n :=
  Ideal.mem_span_singleton

instance isPrime_intPrimeIdeal (ℓ : ℕ) [Fact ℓ.Prime] : (intPrimeIdeal ℓ).IsPrime := by
  rw [intPrimeIdeal, Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)]
  exact Nat.prime_iff_prime_int.mp Fact.out

/-- The localization `ℤ_{(ℓ)}` of `ℤ` at the prime `(ℓ)`. -/
abbrev ZLocAt (ℓ : ℕ) [Fact ℓ.Prime] : Type := Localization.AtPrime (intPrimeIdeal ℓ)

instance isDiscreteValuationRing_zLocAt (ℓ : ℕ) [Fact ℓ.Prime] :
    IsDiscreteValuationRing (ZLocAt ℓ) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (P := intPrimeIdeal ℓ)
    (fun hbot ↦ (Fact.out : ℓ.Prime).ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp
      (hbot ▸ Ideal.mem_span_singleton_self (ℓ : ℤ)))))
    (ZLocAt ℓ)

/-- Canonical algebra embedding `ℤ_{(ℓ)} →+* ℚ`. -/
noncomputable instance instAlgebraZLocAtRat (ℓ : ℕ) [Fact ℓ.Prime] : Algebra (ZLocAt ℓ) ℚ :=
  (IsLocalization.lift (M := (intPrimeIdeal ℓ).primeCompl) (g := algebraMap ℤ ℚ) fun ⟨n, hn⟩ ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ hn (by rw [Int.cast_eq_zero.mp h0]; exact Ideal.zero_mem _))
    |>.toAlgebra

instance instIsScalarTowerIntZLocAtRat (ℓ : ℕ) [Fact ℓ.Prime] :
    IsScalarTower ℤ (ZLocAt ℓ) ℚ :=
  ⟨fun n r q ↦ by simp [Algebra.smul_def, mul_assoc]⟩

instance isFractionRing_zLocAt_rat (ℓ : ℕ) [Fact ℓ.Prime] : IsFractionRing (ZLocAt ℓ) ℚ := by
  have hcomp : ∀ n : ℤ, algebraMap (ZLocAt ℓ) ℚ (algebraMap ℤ (ZLocAt ℓ) n) = algebraMap ℤ ℚ n :=
    fun n ↦ IsLocalization.lift_eq (M := (intPrimeIdeal ℓ).primeCompl) _ n
  have hinj : Function.Injective (algebraMap (ZLocAt ℓ) ℚ) := by
    intro x y hxy
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (intPrimeIdeal ℓ).primeCompl x
    obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj (intPrimeIdeal ℓ).primeCompl y
    have hmul : algebraMap (ZLocAt ℓ) ℚ (x * algebraMap ℤ _ (s : ℤ) * algebraMap ℤ _ (t : ℤ)) =
        algebraMap (ZLocAt ℓ) ℚ (y * algebraMap ℤ _ (t : ℤ) * algebraMap ℤ _ (s : ℤ)) := by
      simp only [map_mul, hxy]; ring
    rw [ha, hb, ← map_mul, ← map_mul, hcomp, hcomp] at hmul
    have hab : a * (t : ℤ) = b * (s : ℤ) := Int.cast_injective hmul
    have hu_s : IsUnit (algebraMap ℤ (ZLocAt ℓ) s) :=
      IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) s
    have hu_t : IsUnit (algebraMap ℤ (ZLocAt ℓ) t) :=
      IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) t
    apply (hu_s.mul hu_t).mul_right_cancel
    rw [← mul_assoc, ha, ← map_mul, hab, map_mul, ← hb]
    ring
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero hx
      (hinj (h0.trans (map_zero _).symm))
  · intro q
    obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors ℤ) q
    have hb' : algebraMap ℤ (ZLocAt ℓ) b ∈ nonZeroDivisors (ZLocAt ℓ) :=
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hb
        (Int.cast_injective (α := ℚ) (show (algebraMap ℤ ℚ) b = (algebraMap ℤ ℚ) 0 by
          rw [← hcomp b, h0, map_zero, map_zero]))
    refine ⟨⟨algebraMap ℤ (ZLocAt ℓ) a, ⟨algebraMap ℤ (ZLocAt ℓ) b, hb'⟩⟩, ?_⟩
    simpa only [hcomp] using h
  · intro x y hxy
    exact ⟨1, by simp [hinj hxy]⟩

theorem isUnit_natCast_zLocAt (ℓ L : ℕ) [Fact ℓ.Prime] (hℓL : ¬ ℓ ∣ L) :
    IsUnit (L : ZLocAt ℓ) := by
  have hnot : (L : ℤ) ∉ intPrimeIdeal ℓ := by
    rw [intPrimeIdeal, Ideal.mem_span_singleton]
    exact fun h ↦ hℓL (Int.ofNat_dvd.mp h)
  have hu := IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) ⟨L, hnot⟩
  simpa using hu

/-- The residue field of `ℤ_{(ℓ)}` is isomorphic to `ZMod ℓ`, hence finite and perfect. -/
noncomputable def residueFieldZLocAtEquivZMod (ℓ : ℕ) [Fact ℓ.Prime] :
    IsLocalRing.ResidueField (ZLocAt ℓ) ≃+* ZMod ℓ := by
  let φ : ZLocAt ℓ →+* ZMod ℓ :=
    IsLocalization.lift (M := (intPrimeIdeal ℓ).primeCompl) (g := Int.castRingHom (ZMod ℓ)) (by
      rintro ⟨n, hn⟩
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ hn (by
        rw [SetLike.mem_coe, intPrimeIdeal, Ideal.mem_span_singleton]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd n ℓ).mp h0))
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨algebraMap ℤ (ZLocAt ℓ) n, IsLocalization.lift_eq _ n⟩
  have hker : RingHom.ker φ = IsLocalRing.maximalIdeal (ZLocAt ℓ) :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hsurj)
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

instance perfectField_residueField_zLocAt (ℓ : ℕ) [Fact ℓ.Prime] :
    PerfectField (IsLocalRing.ResidueField (ZLocAt ℓ)) := by
  have : Finite (IsLocalRing.ResidueField (ZLocAt ℓ)) :=
    Finite.of_equiv (ZMod ℓ) (residueFieldZLocAtEquivZMod ℓ).symm.toEquiv
  exact inferInstance

/-- Separability of `Polynomial.cyclotomic L R` whenever `IsUnit (L : R)`. -/
private theorem separable_cyclotomic_of_isUnit {R : Type*} [CommRing R] {L : ℕ} [NeZero L]
    (hLR : IsUnit (L : R)) : (Polynomial.cyclotomic L R).Separable := by
  have hsepX : (Polynomial.X ^ L - 1 : R[X]).Separable := by
    rw [Polynomial.Separable, show Polynomial.derivative (Polynomial.X ^ L - 1 : R[X]) =
        Polynomial.C (L : R) * Polynomial.X ^ (L - 1) by simp [Polynomial.derivative_X_pow]]
    refine ⟨-1, Polynomial.C ((hLR.unit⁻¹ : Rˣ) : R) * Polynomial.X, ?_⟩
    have hinv : ((hLR.unit⁻¹ : Rˣ) : R) * (L : R) = 1 := by simp
    have hmul : Polynomial.C ((hLR.unit⁻¹ : Rˣ) : R) * Polynomial.X *
        (Polynomial.C (L : R) * Polynomial.X ^ (L - 1)) = Polynomial.X ^ L := by
      calc _ = Polynomial.C (((hLR.unit⁻¹ : Rˣ) : R) * (L : R)) *
                (Polynomial.X * Polynomial.X ^ (L - 1)) := by rw [map_mul]; ring
        _ = Polynomial.X ^ L := by
              rw [hinv, map_one, one_mul, ← pow_succ', Nat.sub_add_cancel
                (Nat.pos_of_ne_zero (NeZero.ne L))]
    rw [hmul]; ring
  exact hsepX.of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one L R)

/-- Ring embedding of the `L`-th cyclotomic field `AdjoinRoot (Polynomial.cyclotomic L ℚ)` into
`ℂ`. -/
private noncomputable def cyclotomicRatToComplex (L : ℕ) [NeZero L] :
    AdjoinRoot (Polynomial.cyclotomic L ℚ) →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (Complex.exp (2 * Real.pi * Complex.I / L)) (by
    have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / L)) L :=
      Complex.isPrimitiveRoot_exp L (NeZero.ne L)
    have hroot : (Polynomial.cyclotomic L ℂ).IsRoot
        (Complex.exp (2 * Real.pi * Complex.I / L)) :=
      hprim.isRoot_cyclotomic (Nat.pos_of_ne_zero (NeZero.ne L))
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hroot)

/-- Diamond-free ring equivalence `(C ⊗[R] S) ⊗[S] B ≃+* C ⊗[R] B` (with `S` acting on `C ⊗[R] S`
via `rightAlgebra`), sending `(c ⊗ₜ s) ⊗ₜ b ↦ c ⊗ₜ (algebraMap S B s * b)` and
`c ⊗ₜ b ↦ (c ⊗ₜ 1) ⊗ₜ b`. -/
private noncomputable def tensorCancelMidEquiv {R C S B : Type*} [CommRing R] [CommRing C]
    [CommRing S] [CommRing B] [Algebra R C] [Algebra R S] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] :
    let : Algebra S (C ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    (C ⊗[R] S) ⊗[S] B ≃+* C ⊗[R] B := by
  let : Algebra S (C ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  let fL : C ⊗[R] S →+* C ⊗[R] B :=
    (Algebra.TensorProduct.map (AlgHom.id R C) (IsScalarTower.toAlgHom R S B)).toRingHom
  let fR : B →+* C ⊗[R] B :=
    (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := B)).toRingHom
  have hcommF : fL.comp (algebraMap S (C ⊗[R] S)) = fR.comp (algebraMap S B) := by
    ext s; rfl
  let fwd : (C ⊗[R] S) ⊗[S] B →+* C ⊗[R] B := ringHomTensorLift fL fR hcommF
  let gL : C →+* (C ⊗[R] S) ⊗[S] B :=
    (Algebra.TensorProduct.includeLeftRingHom (R := S) (A := C ⊗[R] S) (B := B)).comp
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := S))
  let gR : B →+* (C ⊗[R] S) ⊗[S] B :=
    (Algebra.TensorProduct.includeRight (R := S) (A := C ⊗[R] S) (B := B)).toRingHom
  have hcommG : gL.comp (algebraMap R C) = gR.comp (algebraMap R B) := by
    ext r
    simp only [RingHom.comp_apply, gL, gR, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    have h1 : algebraMap R C r ⊗ₜ[R] (1 : S) = (1 : C) ⊗ₜ[R] algebraMap R S r := by
      rw [← mul_one (algebraMap R C r), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    rw [h1]
    change algebraMap S (C ⊗[R] S) (algebraMap R S r) ⊗ₜ[S] (1 : B) =
      (1 : C ⊗[R] S) ⊗ₜ[S] algebraMap R B r
    rw [← mul_one (algebraMap S (C ⊗[R] S) (algebraMap R S r)), ← Algebra.smul_def,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply R S B]
  let bwd : C ⊗[R] B →+* (C ⊗[R] S) ⊗[S] B := ringHomTensorLift gL gR hcommG
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c b =>
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, fwd, ringHomTensorLift_tmul,
        gL, gR, fL, fR, Algebra.TensorProduct.includeLeftRingHom_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul]
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul u b =>
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, RingHom.comp_apply, map_add, map_add, RingHom.id_apply]
        simpa [RingHom.comp_apply, RingHom.id_apply] using congrArg₂ (· + ·) h₁ h₂
      | tmul c s =>
        simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, ringHomTensorLift_tmul,
          fL, fR, gL, gR, Algebra.TensorProduct.includeLeftRingHom_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
        change (c ⊗ₜ[R] (1 : S)) ⊗ₜ[S] (algebraMap S B s * b) = (c ⊗ₜ[R] s) ⊗ₜ[S] b
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul]
        congr 1
        change ((1 : C) ⊗ₜ[R] s) * (c ⊗ₜ[R] (1 : S)) = c ⊗ₜ[R] s
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Diamond-free ring equivalence `C ⊗[T] (T ⊗[R] B) ≃+* C ⊗[R] B` (for `R → T → C`), sending
`c ⊗ₜ (t ⊗ₜ b) ↦ (c * algebraMap T C t) ⊗ₜ b` and `c ⊗ₜ b ↦ c ⊗ₜ (1 ⊗ₜ b)`. -/
private noncomputable def tensorCancelLeftEquiv {R T C B : Type*} [CommRing R] [CommRing T]
    [CommRing C] [CommRing B] [Algebra R T] [Algebra R C] [Algebra T C] [Algebra R B]
    [IsScalarTower R T C] :
    C ⊗[T] (T ⊗[R] B) ≃+* C ⊗[R] B := by
  let fL : C →+* C ⊗[R] B :=
    Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := B)
  let fR : T ⊗[R] B →+* C ⊗[R] B :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R T C) (AlgHom.id R B)).toRingHom
  have hcommF : fL.comp (algebraMap T C) = fR.comp (algebraMap T (T ⊗[R] B)) := by
    ext t; rfl
  let fwd : C ⊗[T] (T ⊗[R] B) →+* C ⊗[R] B := ringHomTensorLift fL fR hcommF
  let gL : C →+* C ⊗[T] (T ⊗[R] B) :=
    Algebra.TensorProduct.includeLeftRingHom (R := T) (A := C) (B := T ⊗[R] B)
  let gR : B →+* C ⊗[T] (T ⊗[R] B) :=
    (Algebra.TensorProduct.includeRight (R := T) (A := C) (B := T ⊗[R] B)).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := B)).toRingHom
  have hcommG : gL.comp (algebraMap R C) = gR.comp (algebraMap R B) := by
    ext r
    simp only [RingHom.comp_apply, gL, gR, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    have h1 : (1 : T) ⊗ₜ[R] algebraMap R B r = algebraMap R T r ⊗ₜ[R] (1 : B) := by
      rw [← mul_one (algebraMap R B r), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    rw [h1]
    change algebraMap R C r ⊗ₜ[T] (1 : T ⊗[R] B) =
      (1 : C) ⊗ₜ[T] algebraMap T (T ⊗[R] B) (algebraMap R T r)
    rw [← mul_one (algebraMap T (T ⊗[R] B) (algebraMap R T r)), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply R T C]
  let bwd : C ⊗[R] B →+* C ⊗[T] (T ⊗[R] B) := ringHomTensorLift gL gR hcommG
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c b =>
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, fwd, ringHomTensorLift_tmul,
        gL, gR, fL, fR, Algebra.TensorProduct.includeLeftRingHom_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul]
  · refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul c u =>
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ =>
        rw [TensorProduct.tmul_add, RingHom.comp_apply, map_add, map_add, RingHom.id_apply]
        simpa [RingHom.comp_apply, RingHom.id_apply] using congrArg₂ (· + ·) h₁ h₂
      | tmul t b =>
        simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, ringHomTensorLift_tmul,
          fL, fR, gL, gR, Algebra.TensorProduct.includeLeftRingHom_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one]
        change (c * algebraMap T C t) ⊗ₜ[T] ((1 : T) ⊗ₜ[R] b) = c ⊗ₜ[T] (t ⊗ₜ[R] b)
        rw [mul_comm c, ← Algebra.smul_def, TensorProduct.smul_tmul]
        congr 1
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Abstract base change of fraction fields `K ⊗[k] F₀ ≃+* F₁` from a finite field extension `K/k`
and a base-change equivalence `K ⊗[k] Y₀ ≃+* Y₁` of integral domains. -/
private theorem exists_field_tensor_fractionRing_equiv {k K Y₀ Y₁ F₀ F₁ : Type*}
    [Field k] [Field K] [Algebra k K] [Module.Finite k K]
    [CommRing Y₀] [IsDomain Y₀] [Algebra k Y₀]
    [CommRing Y₁] [IsDomain Y₁] [Algebra K Y₁]
    [Field F₀] [Algebra k F₀] (ι₀ : Y₀ →+* F₀)
    (hι₀_alg : ∀ c, ι₀ (algebraMap k Y₀ c) = algebraMap k F₀ c)
    (hι₀_inj : Function.Injective ι₀)
    (hι₀_surj : ∀ x : F₀, ∃ a b : Y₀, b ≠ 0 ∧ x * ι₀ b = ι₀ a)
    [Field F₁] [Algebra K F₁] (ι₁ : Y₁ →+* F₁)
    (hι₁_alg : ∀ c, ι₁ (algebraMap K Y₁ c) = algebraMap K F₁ c)
    (hι₁_inj : Function.Injective ι₁)
    (hι₁_surj : ∀ x : F₁, ∃ a b : Y₁, b ≠ 0 ∧ x * ι₁ b = ι₁ a)
    (φY : Y₀ →+* Y₁) (hφY_alg : ∀ c, φY (algebraMap k Y₀ c) = algebraMap K Y₁ (algebraMap k K c))
    (eBC : K ⊗[k] Y₀ ≃+* Y₁) (heBC : ∀ c y, eBC (c ⊗ₜ[k] y) = algebraMap K Y₁ c * φY y) :
    ∃ e : K ⊗[k] F₀ ≃+* F₁,
      (∀ c : K, e (c ⊗ₜ[k] 1) = algebraMap K F₁ c) ∧
      (∀ y : Y₀, e (1 ⊗ₜ[k] ι₀ y) = ι₁ (φY y)) := by
  let : Algebra Y₀ F₀ := ι₀.toAlgebra
  have : IsScalarTower k Y₀ F₀ := IsScalarTower.of_algebraMap_eq fun c ↦ (hι₀_alg c).symm
  have : IsFractionRing Y₀ F₀ :=
    ⟨⟨fun ⟨b, hb⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero hb
        (hι₀_inj (h0.trans (map_zero _).symm)),
      fun x ↦ let ⟨a, b, hb, h⟩ := hι₀_surj x; ⟨⟨a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩⟩, h⟩,
      fun h ↦ ⟨1, by simp [hι₀_inj h]⟩⟩⟩
  let : Algebra Y₁ F₁ := ι₁.toAlgebra
  have : IsScalarTower K Y₁ F₁ := IsScalarTower.of_algebraMap_eq fun c ↦ (hι₁_alg c).symm
  have : IsFractionRing Y₁ F₁ :=
    ⟨⟨fun ⟨b, hb⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero hb
        (hι₁_inj (h0.trans (map_zero _).symm)),
      fun x ↦ let ⟨a, b, hb, h⟩ := hι₁_surj x; ⟨⟨a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩⟩, h⟩,
      fun h ↦ ⟨1, by simp [hι₁_inj h]⟩⟩⟩
  have hφY_inj : Function.Injective φY := by
    have hcomp : φY = eBC.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := Y₀)).toRingHom := by
      ext y
      change φY y = eBC ((1 : K) ⊗ₜ[k] y)
      rw [heBC, map_one, one_mul]
    rw [hcomp]
    refine eBC.injective.comp ?_
    have hlin : Function.Injective (LinearMap.rTensor Y₀ (Algebra.linearMap k K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap k K).injective
    intro x y hxy
    have h1 := hlin (show LinearMap.rTensor Y₀ (Algebra.linearMap k K) ((1 : k) ⊗ₜ[k] x) =
        LinearMap.rTensor Y₀ (Algebra.linearMap k K) ((1 : k) ⊗ₜ[k] y) by
      simpa [LinearMap.rTensor_tmul] using hxy)
    simpa using congrArg (TensorProduct.lid k Y₀) h1
  let φF : F₀ →+* F₁ :=
    IsFractionRing.lift (g := (algebraMap Y₁ F₁).comp φY)
      ((IsFractionRing.injective Y₁ F₁).comp hφY_inj)
  have hcomm : (algebraMap K F₁).comp (algebraMap k K) = φF.comp (algebraMap k F₀) := by
    ext q
    rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply k Y₀ F₀,
      IsFractionRing.lift_algebraMap, RingHom.comp_apply, hφY_alg,
      ← IsScalarTower.algebraMap_apply K Y₁ F₁]
  let ψ : K ⊗[k] F₀ →+* F₁ := ringHomTensorLift (algebraMap K F₁) φF hcomm
  let : Algebra Y₀ (K ⊗[k] Y₀) := Algebra.TensorProduct.rightAlgebra
  let : Algebra (K ⊗[k] Y₀) (K ⊗[k] F₀) :=
    (Algebra.TensorProduct.map (AlgHom.id k K)
      (IsScalarTower.toAlgHom k Y₀ F₀)).toRingHom.toAlgebra
  have hψ_comp : ψ.comp (algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀)) =
      (algebraMap Y₁ F₁).comp eBC.toRingHom := by
    refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [RingHom.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul c y =>
      change ψ (c ⊗ₜ[k] algebraMap Y₀ F₀ y) = algebraMap Y₁ F₁ (eBC (c ⊗ₜ[k] y))
      rw [ringHomTensorLift_tmul, heBC, map_mul, ← IsScalarTower.algebraMap_apply K Y₁ F₁,
        IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  have hψ_inj : Function.Injective ψ := by
    let M : Submonoid (K ⊗[k] Y₀) :=
      Algebra.algebraMapSubmonoid (K ⊗[k] Y₀) (nonZeroDivisors Y₀)
    have hloc2 : IsLocalization M (K ⊗[k] F₀) :=
      isLocalization_tensorLeft (R := k) (C := K) (B := Y₀) (S := F₀) (nonZeroDivisors Y₀)
    have hψ_base_inj : Function.Injective (ψ.comp (algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀))) := by
      rw [hψ_comp]
      exact (IsFractionRing.injective Y₁ F₁).comp eBC.injective
    intro x y hxy
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj M x
    obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj M y
    have h1 : (ψ.comp (algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀))) (a * t) =
        (ψ.comp (algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀))) (b * s) := by
      simp only [RingHom.comp_apply, map_mul, ← ha, ← hb, hxy]
      ring
    have h2 : a * (t : K ⊗[k] Y₀) = b * (s : K ⊗[k] Y₀) := hψ_base_inj h1
    have hs : IsUnit (algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀) s) :=
      IsLocalization.map_units (K ⊗[k] F₀) s
    have ht : IsUnit (algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀) t) :=
      IsLocalization.map_units (K ⊗[k] F₀) t
    apply (hs.mul ht).mul_right_cancel
    rw [← mul_assoc, ha, ← map_mul, h2, map_mul, ← hb]
    ring
  have hDomTens : IsDomain (K ⊗[k] F₀) := hψ_inj.isDomain ψ
  let : Algebra F₀ (K ⊗[k] F₀) := Algebra.TensorProduct.rightAlgebra
  have hfin : Module.Finite F₀ (K ⊗[k] F₀) := by
    let eComm : (F₀ ⊗[k] K) ≃ₗ[F₀] (K ⊗[k] F₀) :=
      { TensorProduct.comm k F₀ K with
        map_smul' := fun f z ↦ by
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ =>
            change (TensorProduct.comm k F₀ K) (f • (z₁ + z₂)) =
              f • (TensorProduct.comm k F₀ K) (z₁ + z₂)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂
          | tmul f' c =>
            change c ⊗ₜ[k] (f * f') = ((1 : K) ⊗ₜ[k] f) * (c ⊗ₜ[k] f')
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] }
    exact Module.Finite.equiv eComm
  have hFieldTens : IsField (K ⊗[k] F₀) :=
    Algebra.IsIntegral.isField_iff_isField (R := F₀) (S := K ⊗[k] F₀)
      (algebraMap F₀ (K ⊗[k] F₀)).injective |>.mp (Field.toIsField F₀)
  have hψ_surj : Function.Surjective ψ := by
    have hY₁_mem : ∀ y : Y₁, algebraMap Y₁ F₁ y ∈ Set.range ψ := fun y ↦ by
      refine ⟨algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀) (eBC.symm y), ?_⟩
      change (ψ.comp (algebraMap (K ⊗[k] Y₀) (K ⊗[k] F₀))) (eBC.symm y) = algebraMap Y₁ F₁ y
      rw [hψ_comp, RingHom.comp_apply]
      exact congrArg (algebraMap Y₁ F₁) (eBC.apply_symm_apply y)
    intro w
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Y₁) w
    obtain ⟨ua, hua⟩ := hY₁_mem a
    obtain ⟨ub, hub⟩ := hY₁_mem b
    have hub_ne : ub ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb
      (IsFractionRing.injective Y₁ F₁ (by rw [← hub, h0, map_zero, map_zero]))
    obtain ⟨ub_inv, hub_inv⟩ := hFieldTens.mul_inv_cancel hub_ne
    refine ⟨ua * ub_inv, ?_⟩
    have hb_ne : algebraMap Y₁ F₁ b ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb
      (IsFractionRing.injective Y₁ F₁ (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hb_ne
    rw [hab, ← hub, ← map_mul, mul_assoc, mul_comm ub_inv ub, hub_inv, mul_one, hua]
  refine ⟨RingEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, fun c ↦ ?_, fun y ↦ ?_⟩
  · change ψ (c ⊗ₜ[k] 1) = algebraMap K F₁ c
    rw [ringHomTensorLift_tmul, map_one, mul_one]
  · change ψ (1 ⊗ₜ[k] algebraMap Y₀ F₀ y) = algebraMap Y₁ F₁ (φY y)
    rw [ringHomTensorLift_tmul, map_one, one_mul, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply]

/-- Base change of function fields `K₁ ⊗[ℚ] Y1FunctionField ℚ L ≃+* Y1FunctionField K₁ L` for
`K₁ = AdjoinRoot (Polynomial.cyclotomic L ℚ)`. -/
private theorem exists_cyclotomic_tensor_y1FuncField_equiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [Fact (Irreducible (Polynomial.cyclotomic L ℚ))]
    [IsDomain (Y1CoordRing ℚ L)]
    [IsDomain (Y1CoordRing (AdjoinRoot (Polynomial.cyclotomic L ℚ)) L)] :
    let K₁ := AdjoinRoot (Polynomial.cyclotomic L ℚ)
    ∃ e : K₁ ⊗[ℚ] ModularCurveReduction.Y1FunctionField ℚ L ≃+*
        ModularCurveReduction.Y1FunctionField K₁ L,
      (∀ k : K₁, e (k ⊗ₜ[ℚ] 1) = algebraMap K₁ _ k) ∧
      (∀ y : Y1CoordRing ℚ L,
        e (1 ⊗ₜ[ℚ] y1ToFuncField ℚ ℚ L h4 y) =
          y1ToFuncField K₁ K₁ L h4 (y1CoordRingMap (algebraMap ℚ K₁) L h4 y)) := by
  intro K₁
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hLK₁ : IsUnit (L : K₁) := by simpa [map_natCast] using hLℚ.map (algebraMap ℚ K₁)
  have : Module.Finite ℚ K₁ := PowerBasis.finite (AdjoinRoot.powerBasis
    (Polynomial.cyclotomic.monic L ℚ).ne_zero)
  have hsurj₀ : ∀ x : ModularCurveReduction.Y1FunctionField ℚ L,
      ∃ a b : Y1CoordRing ℚ L, b ≠ 0 ∧ x * y1ToFuncField ℚ ℚ L h4 b = y1ToFuncField ℚ ℚ L h4 a := by
    let : Algebra (Y1CoordRing ℚ L) (ModularCurveReduction.Y1FunctionField ℚ L) :=
      (y1ToFuncField ℚ ℚ L h4).toAlgebra
    have : IsFractionRing (Y1CoordRing ℚ L) (ModularCurveReduction.Y1FunctionField ℚ L) :=
      isFractionRing_y1ToFuncField (R := ℚ) (K := ℚ) h4 hLℚ rfl
    intro x
    obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (Y1CoordRing ℚ L)) x
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, h⟩
  have hsurj₁ : ∀ x : ModularCurveReduction.Y1FunctionField K₁ L,
      ∃ a b : Y1CoordRing K₁ L,
        b ≠ 0 ∧ x * y1ToFuncField K₁ K₁ L h4 b = y1ToFuncField K₁ K₁ L h4 a := by
    let : Algebra (Y1CoordRing K₁ L) (ModularCurveReduction.Y1FunctionField K₁ L) :=
      (y1ToFuncField K₁ K₁ L h4).toAlgebra
    have : IsFractionRing (Y1CoordRing K₁ L) (ModularCurveReduction.Y1FunctionField K₁ L) :=
      isFractionRing_y1ToFuncField (R := K₁) (K := K₁) h4 hLK₁ rfl
    intro x
    obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (Y1CoordRing K₁ L)) x
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, h⟩
  exact exists_field_tensor_fractionRing_equiv
    (ι₀ := y1ToFuncField ℚ ℚ L h4)
    (fun q ↦ by rw [y1ToFuncField_algebraMap, Algebra.algebraMap_self, RingHom.id_apply])
    (y1ToFuncField_injective (R := ℚ) (K := ℚ) h4 hLℚ) hsurj₀
    (ι₁ := y1ToFuncField K₁ K₁ L h4)
    (fun k ↦ by rw [y1ToFuncField_algebraMap, Algebra.algebraMap_self, RingHom.id_apply])
    (y1ToFuncField_injective (R := K₁) (K := K₁) h4 hLK₁) hsurj₁
    (φY := y1CoordRingMap (algebraMap ℚ K₁) L h4)
    (fun q ↦ y1CoordRingMap_algebraMap (algebraMap ℚ K₁) L h4 q)
    (y1CoordRingBaseChangeEquiv ℚ K₁ L h4 hLℚ).toRingEquiv
    (fun k y ↦ y1CoordRingBaseChangeEquiv_tmul ℚ K₁ L h4 hLℚ k y)

/-- Evaluation of `(polyEquivTensor R S).symm` on `1 ⊗ₜ p`. -/
private theorem polyEquivTensor_symm_one_tmul {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : R[X]) :
    (polyEquivTensor R S).symm ((1 : S) ⊗ₜ[R] p) = p.map (algebraMap R S) := by
  rw [polyEquivTensor_symm_apply_tmul]
  ext n
  rw [Polynomial.sum_def]
  change (Polynomial.lcoeff S n) (∑ i ∈ p.support,
    Polynomial.monomial i (1 * algebraMap R S (p.coeff i))) = _
  rw [map_sum, Polynomial.coeff_map]
  simp only [Polynomial.lcoeff_apply, one_mul, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n (fun b _ hbn ↦ by simp [hbn]) (fun h ↦ (h hn).elim)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb ↦ by simp [show b ≠ n from fun h ↦ hn (h ▸ hb)]),
      Polynomial.notMem_support_iff.mp hn, map_zero]

/-- Evaluation of `(polyEquivTensor R S).symm` on `s ⊗ₜ 1`. -/
private theorem polyEquivTensor_symm_tmul_one {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (s : S) :
    (polyEquivTensor R S).symm (s ⊗ₜ[R] (1 : R[X])) = Polynomial.C s := by
  rw [← Polynomial.C_1, polyEquivTensor_symm_apply_tmul, Polynomial.sum_C_index (by simp)]
  simp

/-- Abstract polynomial-base-change swap `V[X] ⊗[R₀[X]] F₀ ≃+* F₁` through `V ⊗[R₀] Q ≃+* K₁`
and `K₁ ⊗[Q] F₀ ≃+* F₁`. -/
private noncomputable def tensorSwapBaseEquiv {R₀ Q V F₀ F₁ K₁ : Type*}
    [CommRing R₀] [CommRing Q] [CommRing V] [CommRing F₀] [CommRing F₁] [CommRing K₁]
    [Algebra R₀ Q] [Algebra R₀ V] [Algebra Q F₀] [Algebra R₀ F₀] [IsScalarTower R₀ Q F₀]
    [Algebra R₀[X] F₀] [IsScalarTower R₀ R₀[X] F₀] [Algebra R₀[X] V[X]]
    (hmap : ∀ p : R₀[X], algebraMap R₀[X] V[X] p = p.map (algebraMap R₀ V))
    [Algebra Q K₁] (eVQ : V ⊗[R₀] Q ≃+* K₁)
    (heVQ_q : ∀ q : Q, eVQ (1 ⊗ₜ[R₀] q) = algebraMap Q K₁ q)
    (eK₁F : K₁ ⊗[Q] F₀ ≃+* F₁) :
    V[X] ⊗[R₀[X]] F₀ ≃+* F₁ := by
  let : Algebra R₀[X] (V ⊗[R₀] R₀[X]) := Algebra.TensorProduct.rightAlgebra
  let eP : V[X] ≃ₐ[R₀[X]] (V ⊗[R₀] R₀[X]) :=
    { polyEquivTensor R₀ V with
      commutes' := fun p ↦ by
        apply (polyEquivTensor R₀ V).symm.injective
        change (polyEquivTensor R₀ V).symm ((polyEquivTensor R₀ V) (algebraMap R₀[X] V[X] p)) =
          (polyEquivTensor R₀ V).symm ((1 : V) ⊗ₜ[R₀] p)
        rw [(polyEquivTensor R₀ V).symm_apply_apply, polyEquivTensor_symm_one_tmul, hmap] }
  let s1 : V[X] ⊗[R₀[X]] F₀ ≃+* V ⊗[R₀] F₀ :=
    ((Algebra.TensorProduct.congr eP (AlgEquiv.refl (R := R₀[X]) (A₁ := F₀))).toRingEquiv).trans
      (tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := F₀))
  let : Algebra Q (V ⊗[R₀] Q) := Algebra.TensorProduct.rightAlgebra
  let s2 : V ⊗[R₀] F₀ ≃+* (V ⊗[R₀] Q) ⊗[Q] F₀ :=
    (tensorCancelMidEquiv (R := R₀) (C := V) (S := Q) (B := F₀)).symm
  let eVQ_Q : (V ⊗[R₀] Q) ≃ₐ[Q] K₁ := { eVQ with commutes' := heVQ_q }
  let s3 : (V ⊗[R₀] Q) ⊗[Q] F₀ ≃+* K₁ ⊗[Q] F₀ :=
    (Algebra.TensorProduct.congr eVQ_Q (AlgEquiv.refl (R := Q) (A₁ := F₀))).toRingEquiv
  exact ((s1.trans s2).trans s3).trans eK₁F

private theorem tensorSwapBaseEquiv_C_tmul_one {R₀ Q V F₀ F₁ K₁ : Type*}
    [CommRing R₀] [CommRing Q] [CommRing V] [CommRing F₀] [CommRing F₁] [CommRing K₁]
    [Algebra R₀ Q] [Algebra R₀ V] [Algebra Q F₀] [Algebra R₀ F₀] [IsScalarTower R₀ Q F₀]
    [Algebra R₀[X] F₀] [IsScalarTower R₀ R₀[X] F₀] [Algebra R₀[X] V[X]]
    (hmap : ∀ p : R₀[X], algebraMap R₀[X] V[X] p = p.map (algebraMap R₀ V))
    [Algebra Q K₁] (eVQ : V ⊗[R₀] Q ≃+* K₁)
    (heVQ_q : ∀ q : Q, eVQ (1 ⊗ₜ[R₀] q) = algebraMap Q K₁ q)
    (eK₁F : K₁ ⊗[Q] F₀ ≃+* F₁) (v : V) :
    tensorSwapBaseEquiv hmap eVQ heVQ_q eK₁F (Polynomial.C v ⊗ₜ[R₀[X]] (1 : F₀)) =
      eK₁F (eVQ (v ⊗ₜ[R₀] 1) ⊗ₜ[Q] (1 : F₀)) := by
  have h1 : polyEquivTensor R₀ V (Polynomial.C v) = v ⊗ₜ[R₀] (1 : R₀[X]) := by
    apply (polyEquivTensor R₀ V).symm.injective
    rw [(polyEquivTensor R₀ V).symm_apply_apply, polyEquivTensor_symm_tmul_one]
  let : Algebra R₀[X] (V ⊗[R₀] R₀[X]) := Algebra.TensorProduct.rightAlgebra
  have hs1 : tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := F₀)
      ((v ⊗ₜ[R₀] (1 : R₀[X])) ⊗ₜ[R₀[X]] (1 : F₀)) = v ⊗ₜ[R₀] (1 : F₀) := by
    dsimp only [tensorCancelMidEquiv]
    change ringHomTensorLift _ _ _ _ = _
    rw [ringHomTensorLift_tmul, map_one, mul_one]
    exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (by simp)
  let : Algebra Q (V ⊗[R₀] Q) := Algebra.TensorProduct.rightAlgebra
  have hs2 : (tensorCancelMidEquiv (R := R₀) (C := V) (S := Q) (B := F₀)).symm
      (v ⊗ₜ[R₀] (1 : F₀)) = (v ⊗ₜ[R₀] (1 : Q)) ⊗ₜ[Q] (1 : F₀) := by
    dsimp only [tensorCancelMidEquiv]
    change ringHomTensorLift _ _ _ _ = _
    rw [ringHomTensorLift_tmul, map_one, mul_one]
    rfl
  dsimp only [tensorSwapBaseEquiv, RingEquiv.trans_apply]
  change eK₁F (Algebra.TensorProduct.congr
      ({ eVQ with commutes' := heVQ_q } : (V ⊗[R₀] Q) ≃ₐ[Q] K₁) (AlgEquiv.refl)
      ((tensorCancelMidEquiv (R := R₀) (C := V) (S := Q) (B := F₀)).symm
        (tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := F₀)
          (polyEquivTensor R₀ V (Polynomial.C v) ⊗ₜ[R₀[X]] (1 : F₀))))) = _
  rw [h1, hs1, hs2]
  rfl

private theorem tensorSwapBaseEquiv_X_tmul_one {R₀ Q V F₀ F₁ K₁ : Type*}
    [CommRing R₀] [CommRing Q] [CommRing V] [CommRing F₀] [CommRing F₁] [CommRing K₁]
    [Algebra R₀ Q] [Algebra R₀ V] [Algebra Q F₀] [Algebra R₀ F₀] [IsScalarTower R₀ Q F₀]
    [Algebra R₀[X] F₀] [IsScalarTower R₀ R₀[X] F₀] [Algebra R₀[X] V[X]]
    (hmap : ∀ p : R₀[X], algebraMap R₀[X] V[X] p = p.map (algebraMap R₀ V))
    [Algebra Q K₁] (eVQ : V ⊗[R₀] Q ≃+* K₁)
    (heVQ_q : ∀ q : Q, eVQ (1 ⊗ₜ[R₀] q) = algebraMap Q K₁ q)
    (eK₁F : K₁ ⊗[Q] F₀ ≃+* F₁) :
    tensorSwapBaseEquiv hmap eVQ heVQ_q eK₁F (Polynomial.X ⊗ₜ[R₀[X]] (1 : F₀)) =
      eK₁F (eVQ ((1 : V) ⊗ₜ[R₀] (1 : Q)) ⊗ₜ[Q] algebraMap R₀[X] F₀ Polynomial.X) := by
  have h1 : polyEquivTensor R₀ V (Polynomial.X : V[X]) = (1 : V) ⊗ₜ[R₀] (Polynomial.X : R₀[X]) := by
    apply (polyEquivTensor R₀ V).symm.injective
    rw [(polyEquivTensor R₀ V).symm_apply_apply, polyEquivTensor_symm_one_tmul, Polynomial.map_X]
  let : Algebra R₀[X] (V ⊗[R₀] R₀[X]) := Algebra.TensorProduct.rightAlgebra
  have hs1 : tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := F₀)
      (((1 : V) ⊗ₜ[R₀] (Polynomial.X : R₀[X])) ⊗ₜ[R₀[X]] (1 : F₀)) =
      (1 : V) ⊗ₜ[R₀] algebraMap R₀[X] F₀ Polynomial.X := by
    dsimp only [tensorCancelMidEquiv]
    change ringHomTensorLift _ _ _ _ = _
    rw [ringHomTensorLift_tmul, map_one, mul_one]
    exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans rfl
  let : Algebra Q (V ⊗[R₀] Q) := Algebra.TensorProduct.rightAlgebra
  have hs2 : (tensorCancelMidEquiv (R := R₀) (C := V) (S := Q) (B := F₀)).symm
      ((1 : V) ⊗ₜ[R₀] algebraMap R₀[X] F₀ Polynomial.X) =
      ((1 : V) ⊗ₜ[R₀] (1 : Q)) ⊗ₜ[Q] algebraMap R₀[X] F₀ Polynomial.X := by
    dsimp only [tensorCancelMidEquiv]
    change ringHomTensorLift _ _ _ _ = _
    rw [ringHomTensorLift_tmul, map_one, one_mul]
    rfl
  dsimp only [tensorSwapBaseEquiv, RingEquiv.trans_apply]
  change eK₁F (Algebra.TensorProduct.congr
      ({ eVQ with commutes' := heVQ_q } : (V ⊗[R₀] Q) ≃ₐ[Q] K₁) (AlgEquiv.refl)
      ((tensorCancelMidEquiv (R := R₀) (C := V) (S := Q) (B := F₀)).symm
        (tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := F₀)
          (polyEquivTensor R₀ V Polynomial.X ⊗ₜ[R₀[X]] (1 : F₀))))) = _
  rw [h1, hs1, hs2]
  rfl

/-- Upgrade `tensorSwapBaseEquiv` to a `V[X]`-algebra equivalence from its values on `C v` and
`X`. -/
private noncomputable def tensorSwapBaseAlgEquiv {R₀ V Q K₁ F₀ F₁ : Type*}
    [CommRing R₀] [CommRing V] [CommRing Q] [CommRing K₁] [CommRing F₀] [CommRing F₁]
    [Algebra R₀ V] [Algebra R₀ Q] [Algebra Q K₁] [Algebra R₀ F₀] [Algebra Q F₀]
    [IsScalarTower R₀ Q F₀] [Algebra R₀[X] F₀] [IsScalarTower R₀ R₀[X] F₀]
    [Algebra R₀[X] V[X]] (hmap : ∀ p, algebraMap R₀[X] V[X] p = p.map (algebraMap R₀ V))
    [Algebra V[X] F₁]
    (eVQ : V ⊗[R₀] Q ≃+* K₁) (heVQ_q : ∀ q, eVQ (1 ⊗ₜ[R₀] q) = algebraMap Q K₁ q)
    (eK₁F : K₁ ⊗[Q] F₀ ≃+* F₁)
    (hC : ∀ v : V, eK₁F (eVQ (v ⊗ₜ[R₀] (1 : Q)) ⊗ₜ[Q] (1 : F₀)) = algebraMap V[X] F₁ (C v))
    (hX : eK₁F (eVQ ((1 : V) ⊗ₜ[R₀] (1 : Q)) ⊗ₜ[Q] algebraMap R₀[X] F₀ X) =
      algebraMap V[X] F₁ X) :
    (V[X] ⊗[R₀[X]] F₀) ≃ₐ[V[X]] F₁ :=
  let e := tensorSwapBaseEquiv hmap eVQ heVQ_q eK₁F
  { e with
    commutes' := fun p ↦ show e (algebraMap V[X] _ p) = algebraMap V[X] F₁ p by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | monomial n v =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, map_mul,
          map_pow]
        congr 1
        · exact (tensorSwapBaseEquiv_C_tmul_one hmap eVQ heVQ_q eK₁F v).trans (hC v)
        · congr 1
          exact (tensorSwapBaseEquiv_X_tmul_one hmap eVQ heVQ_q eK₁F).trans hX }

/-- Identifying `integralClosure A F` with `integralClosure S F` along a ring equivalence
`e : A ≃+* S` compatible with the inclusions into `F`. -/
private theorem integralClosure_toSubring_eq_of_ringEquiv {A F : Type*} [CommRing A] [CommRing F]
    (S : Subring F) (e : A ≃+* S) [Algebra A F]
    (h : algebraMap A F = (algebraMap S F).comp e.toRingHom) :
    (integralClosure A F).toSubring = (integralClosure S F).toSubring := by
  ext x
  simp only [Subalgebra.mem_toSubring, mem_integralClosure_iff, _root_.IsIntegral]
  constructor
  · rintro ⟨p, hp, hev⟩
    refine ⟨p.map e.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]; simpa only [← h] using hev
  · rintro ⟨p, hp, hev⟩
    refine ⟨p.map e.symm.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap A F).comp e.symm.toRingHom = algebraMap S F := by ext s; simp [h]
    simpa only [hcomp] using hev

/-- Abstract localization base change of the integral closure of `R₀[X]` in `F₀`:
`K ⊗[R₀] integralClosure R₀[X] F₀ ≃+* integralClosure K[X] F₀`. -/
private theorem exists_frac_tensor_integralClosure_poly_equiv {R₀ K F₀ : Type*}
    [CommRing R₀] [IsDomain R₀] [Field K] [Algebra R₀ K] [IsFractionRing R₀ K]
    [Field F₀] [Algebra K F₀] [Algebra R₀ F₀] [IsScalarTower R₀ K F₀]
    [Algebra R₀[X] F₀] [Algebra K[X] F₀]
    (hmap : ∀ p : R₀[X], algebraMap R₀[X] F₀ p = algebraMap K[X] F₀ (p.map (algebraMap R₀ K)))
    (hC : ∀ r : R₀, algebraMap R₀[X] F₀ (Polynomial.C r) = algebraMap R₀ F₀ r)
    [Algebra R₀ (integralClosure R₀[X] F₀)]
    (hR₀_ic : ∀ r : R₀, (algebraMap R₀ (integralClosure R₀[X] F₀) r : F₀) = algebraMap R₀ F₀ r) :
    ∃ e : K ⊗[R₀] integralClosure R₀[X] F₀ ≃+* integralClosure K[X] F₀,
      ∀ q : K, ((e (q ⊗ₜ[R₀] 1) : integralClosure K[X] F₀) : F₀) =
        algebraMap K[X] F₀ (Polynomial.C q) := by
  let : Algebra R₀[X] K[X] := (Polynomial.mapRingHom (algebraMap R₀ K)).toAlgebra
  have htower : IsScalarTower R₀[X] K[X] F₀ := IsScalarTower.of_algebraMap_eq hmap
  have hloc_poly : IsLocalization
      (Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀)) K[X] := by
    let : Algebra R₀[X] (K ⊗[R₀] R₀[X]) := Algebra.TensorProduct.rightAlgebra
    have h1 : IsLocalization (Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀))
        (K ⊗[R₀] R₀[X]) :=
      IsLocalization.tensorRight (S := R₀[X]) K (nonZeroDivisors R₀)
    let eP : (K ⊗[R₀] R₀[X]) ≃ₐ[R₀[X]] K[X] :=
      { (polyEquivTensor R₀ K).symm with commutes' := polyEquivTensor_symm_one_tmul }
    exact IsLocalization.isLocalization_of_algEquiv _ eP
  have hbij := TensorProduct.toIntegralClosure_bijective_of_isLocalization (R := R₀[X]) (S := K[X])
    (B := F₀) (Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀))
  let eIC : K[X] ⊗[R₀[X]] integralClosure R₀[X] F₀ ≃ₐ[K[X]]
      integralClosure K[X] (K[X] ⊗[R₀[X]] F₀) :=
    AlgEquiv.ofBijective (TensorProduct.toIntegralClosure R₀[X] K[X] F₀) hbij
  let : Algebra F₀ (K[X] ⊗[R₀[X]] F₀) := Algebra.TensorProduct.rightAlgebra
  have hlocF : IsLocalization (Algebra.algebraMapSubmonoid F₀ (nonZeroDivisors R₀))
      (K[X] ⊗[R₀[X]] F₀) := by
    have h1 : IsLocalization (Algebra.algebraMapSubmonoid F₀
        (Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀))) (K[X] ⊗[R₀[X]] F₀) :=
      IsLocalization.tensorRight (S := F₀) K[X]
        (Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀))
    have hsub : Algebra.algebraMapSubmonoid F₀
        (Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀)) =
        Algebra.algebraMapSubmonoid F₀ (nonZeroDivisors R₀) := by
      ext x
      change x ∈ Submonoid.map (algebraMap R₀[X] F₀)
          (Submonoid.map (algebraMap R₀ R₀[X]) (nonZeroDivisors R₀)) ↔
        x ∈ Submonoid.map (algebraMap R₀ F₀) (nonZeroDivisors R₀)
      simp only [Submonoid.mem_map]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        exact ⟨r, hr, (hC r).symm⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨Polynomial.C r, ⟨r, hr, rfl⟩, hC r⟩
    rwa [hsub] at h1
  have hunitsF : Algebra.algebraMapSubmonoid F₀ (nonZeroDivisors R₀) ≤ IsUnit.submonoid F₀ := by
    rintro _ ⟨r, hr, rfl⟩
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero hr
      (IsFractionRing.injective R₀ K ((algebraMap K F₀).injective
        (by simpa [IsScalarTower.algebraMap_apply R₀ K F₀] using h0)))
  let eF_raw : F₀ ≃ₐ[F₀] (K[X] ⊗[R₀[X]] F₀) :=
    IsLocalization.atUnits F₀ _ hunitsF
  let eF : (K[X] ⊗[R₀[X]] F₀) ≃ₐ[K[X]] F₀ :=
    { eF_raw.symm.toRingEquiv with
      commutes' := fun p ↦ by
        apply eF_raw.injective
        change eF_raw (eF_raw.symm (p ⊗ₜ[R₀[X]] (1 : F₀))) = eF_raw (algebraMap K[X] F₀ p)
        rw [eF_raw.apply_symm_apply]
        have h1 : eF_raw (algebraMap K[X] F₀ p) = (1 : K[X]) ⊗ₜ[R₀[X]] algebraMap K[X] F₀ p :=
          eF_raw.commutes (algebraMap K[X] F₀ p)
        rw [h1]
        obtain ⟨⟨q₀, ⟨_, r, hr, rfl⟩⟩, hqr⟩ :=
          IsLocalization.surj (Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀)) p
        change p * algebraMap R₀[X] K[X] (Polynomial.C r) = algebraMap R₀[X] K[X] q₀ at hqr
        have hu : IsUnit (algebraMap R₀[X] (K[X] ⊗[R₀[X]] F₀) (Polynomial.C r)) := by
          have : IsUnit (algebraMap R₀[X] K[X] (Polynomial.C r)) :=
            IsLocalization.map_units (M := Algebra.algebraMapSubmonoid R₀[X] (nonZeroDivisors R₀))
              K[X] ⟨Polynomial.C r, r, hr, rfl⟩
          exact this.map
            (Algebra.TensorProduct.includeLeftRingHom (R := R₀[X]) (A := K[X]) (B := F₀))
        apply hu.mul_right_cancel
        have hL : (p ⊗ₜ[R₀[X]] (1 : F₀)) *
            algebraMap R₀[X] (K[X] ⊗[R₀[X]] F₀) (Polynomial.C r) =
            (algebraMap R₀[X] K[X] q₀) ⊗ₜ[R₀[X]] (1 : F₀) := by
          change (p ⊗ₜ[R₀[X]] (1 : F₀)) *
            (algebraMap R₀[X] K[X] (Polynomial.C r) ⊗ₜ[R₀[X]] (1 : F₀)) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hqr]
        have hR : ((1 : K[X]) ⊗ₜ[R₀[X]] algebraMap K[X] F₀ p) *
            algebraMap R₀[X] (K[X] ⊗[R₀[X]] F₀) (Polynomial.C r) =
            (algebraMap R₀[X] K[X] q₀) ⊗ₜ[R₀[X]] (1 : F₀) := by
          change ((1 : K[X]) ⊗ₜ[R₀[X]] algebraMap K[X] F₀ p) *
              (algebraMap R₀[X] K[X] (Polynomial.C r) ⊗ₜ[R₀[X]] (1 : F₀)) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
            ← mul_one (algebraMap R₀[X] K[X] (Polynomial.C r)), ← Algebra.smul_def,
            TensorProduct.smul_tmul, Algebra.smul_def,
            IsScalarTower.algebraMap_apply R₀[X] K[X] F₀, ← map_mul, mul_comm _ p, hqr,
            ← IsScalarTower.algebraMap_apply R₀[X] K[X] F₀, ← mul_one (algebraMap R₀[X] F₀ q₀),
            ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        exact hL.trans hR.symm }
  have : IsScalarTower R₀ R₀[X] (integralClosure R₀[X] F₀) := IsScalarTower.of_algebraMap_eq
    fun r ↦ Subtype.ext ((hR₀_ic r).trans (hC r).symm)
  let : Algebra R₀[X] (K ⊗[R₀] R₀[X]) := Algebra.TensorProduct.rightAlgebra
  let eP : (K ⊗[R₀] R₀[X]) ≃ₐ[R₀[X]] K[X] :=
    { (polyEquivTensor R₀ K).symm with commutes' := polyEquivTensor_symm_one_tmul }
  have heP_apply : ∀ z, eP z = (polyEquivTensor R₀ K).symm z := fun _ ↦ rfl
  let step1 : K ⊗[R₀] integralClosure R₀[X] F₀ ≃+*
      (K ⊗[R₀] R₀[X]) ⊗[R₀[X]] integralClosure R₀[X] F₀ :=
    (tensorCancelMidEquiv (R := R₀) (C := K) (S := R₀[X]) (B := integralClosure R₀[X] F₀)).symm
  let eSwap : K ⊗[R₀] integralClosure R₀[X] F₀ ≃+*
      K[X] ⊗[R₀[X]] integralClosure R₀[X] F₀ :=
    step1.trans
      (Algebra.TensorProduct.congr eP (AlgEquiv.refl (R := R₀[X])
        (A₁ := integralClosure R₀[X] F₀))).toRingEquiv
  let eAll : K ⊗[R₀] integralClosure R₀[X] F₀ ≃+* integralClosure K[X] F₀ :=
    (eSwap.trans eIC.toRingEquiv).trans (AlgEquiv.mapIntegralClosure eF).toRingEquiv
  refine ⟨eAll, fun q ↦ ?_⟩
  change (eF (TensorProduct.toIntegralClosure R₀[X] K[X] F₀ (eSwap (q ⊗ₜ[R₀] 1))).1 : F₀) = _
  have h1 : eSwap (q ⊗ₜ[R₀] 1) = Polynomial.C q ⊗ₜ[R₀[X]] (1 : integralClosure R₀[X] F₀) := by
    have hs1 : step1 (q ⊗ₜ[R₀] 1) =
        (q ⊗ₜ[R₀] (1 : R₀[X])) ⊗ₜ[R₀[X]] (1 : integralClosure R₀[X] F₀) := by
      let _ : CommSemiring ((K ⊗[R₀] R₀[X]) ⊗[R₀[X]] integralClosure R₀[X] F₀) :=
        Algebra.TensorProduct.instCommSemiring
      dsimp only [step1, tensorCancelMidEquiv]
      change ringHomTensorLift _ _ _ (q ⊗ₜ[R₀] 1) = _
      rw [ringHomTensorLift_tmul, map_one, mul_one]
      rfl
    change Algebra.TensorProduct.congr eP _ (step1 (q ⊗ₜ[R₀] 1)) = _
    rw [hs1]
    change eP (q ⊗ₜ[R₀] (1 : R₀[X])) ⊗ₜ[R₀[X]] (1 : integralClosure R₀[X] F₀) = _
    rw [heP_apply, polyEquivTensor_symm_tmul_one]
  rw [h1]
  have h2 : (TensorProduct.toIntegralClosure R₀[X] K[X] F₀
      (Polynomial.C q ⊗ₜ[R₀[X]] (1 : integralClosure R₀[X] F₀))).1 =
      Polynomial.C q ⊗ₜ[R₀[X]] (1 : F₀) := by
    simp [TensorProduct.toIntegralClosure]
  rw [h2]
  exact eF.commutes (Polynomial.C q)

/-- Generic-fiber base change: `ℚ ⊗[ZLocAt ℓ] Y1InfRing (ZLocAt ℓ) ℚ L ≃+* Y1InfRing ℚ ℚ L`. -/
private theorem exists_rat_tensor_y1InfRing_equiv (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    ∃ e : ℚ ⊗[ZLocAt ℓ] Y1InfRing (ZLocAt ℓ) ℚ L ≃+* Y1InfRing ℚ ℚ L,
      ∀ q : ℚ, e (q ⊗ₜ[ZLocAt ℓ] 1) = algebraMap ℚ (Y1InfRing ℚ ℚ L) q := by
  let R₀ := ZLocAt ℓ
  let F₀ := ModularCurveReduction.Y1FunctionField ℚ L
  let : Algebra R₀ F₀ := ((algebraMap ℚ F₀).comp (algebraMap R₀ ℚ)).toAlgebra
  have : IsScalarTower R₀ ℚ F₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hR₀ℚ : Function.Injective (algebraMap R₀ ℚ) := IsFractionRing.injective R₀ ℚ
  let eS₀ : R₀[X] ≃+* y1InvJSubring R₀ ℚ L := polyEquivY1InvJSubring R₀ ℚ L h4 hLℚ hR₀ℚ
  let eSℚ : ℚ[X] ≃+* y1InvJSubring ℚ ℚ L :=
    polyEquivY1InvJSubring ℚ ℚ L h4 hLℚ Function.injective_id
  let : Algebra R₀[X] F₀ := ((Subring.subtype _).comp eS₀.toRingHom).toAlgebra
  let : Algebra ℚ[X] F₀ := ((Subring.subtype _).comp eSℚ.toRingHom).toAlgebra
  have hmap : ∀ p : R₀[X], algebraMap R₀[X] F₀ p =
      algebraMap ℚ[X] F₀ (p.map (algebraMap R₀ ℚ)) := fun p ↦ by
    change ((eS₀ p : y1InvJSubring R₀ ℚ L) : F₀) =
      ((eSℚ (p.map (algebraMap R₀ ℚ)) : y1InvJSubring ℚ ℚ L) : F₀)
    rw [polyEquivY1InvJSubring_apply, polyEquivY1InvJSubring_apply, Polynomial.eval₂_map]
    rfl
  have hC : ∀ r : R₀, algebraMap R₀[X] F₀ (Polynomial.C r) = algebraMap R₀ F₀ r := fun r ↦ by
    change ((eS₀ (Polynomial.C r) : y1InvJSubring R₀ ℚ L) : F₀) = algebraMap R₀ F₀ r
    rw [polyEquivY1InvJSubring_apply, Polynomial.eval₂_C]
    rfl
  let : Algebra R₀ (integralClosure R₀[X] F₀) :=
    ((algebraMap R₀[X] (integralClosure R₀[X] F₀)).comp Polynomial.C).toAlgebra
  obtain ⟨eCore, heCore⟩ :=
    exists_frac_tensor_integralClosure_poly_equiv (R₀ := R₀) (K := ℚ) (F₀ := F₀) hmap hC hC
  have hic_eq0 :
      (integralClosure R₀[X] F₀).toSubring =
        (integralClosure (y1InvJSubring R₀ ℚ L) F₀).toSubring :=
    integralClosure_toSubring_eq_of_ringEquiv (y1InvJSubring R₀ ℚ L) eS₀ rfl
  have hic_eqℚ :
      (integralClosure ℚ[X] F₀).toSubring =
        (integralClosure (y1InvJSubring ℚ ℚ L) F₀).toSubring :=
    integralClosure_toSubring_eq_of_ringEquiv (y1InvJSubring ℚ ℚ L) eSℚ rfl
  let eB₀ : Y1InfRing R₀ ℚ L ≃ₐ[R₀] integralClosure R₀[X] F₀ :=
    { (y1InfRingEquiv R₀ ℚ L).trans (RingEquiv.subringCongr hic_eq0.symm) with
      commutes' := fun r ↦ Subtype.ext (by
        change ((y1InfRingEquiv R₀ ℚ L (algebraMap R₀ _ r)).1 : F₀) =
          algebraMap R₀[X] F₀ (Polynomial.C r)
        rw [← y1InfToFuncField_apply, y1InfToFuncField_algebraMap, hC,
          IsScalarTower.algebraMap_apply R₀ ℚ F₀]) }
  let eBℚ : integralClosure ℚ[X] F₀ ≃+* Y1InfRing ℚ ℚ L :=
    (RingEquiv.subringCongr hic_eqℚ).trans (y1InfRingEquiv ℚ ℚ L).symm
  let eAll : ℚ ⊗[R₀] Y1InfRing R₀ ℚ L ≃+* Y1InfRing ℚ ℚ L :=
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := R₀) (A₁ := ℚ)) eB₀).toRingEquiv.trans
      eCore).trans eBℚ
  refine ⟨eAll, fun q ↦ ?_⟩
  apply y1InfToFuncField_injective ℚ ℚ L
  rw [y1InfToFuncField_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  rw [y1InfToFuncField_apply]
  have h1 : (Algebra.TensorProduct.congr (AlgEquiv.refl (R := R₀) (A₁ := ℚ)) eB₀)
      (q ⊗ₜ[R₀] (1 : Y1InfRing R₀ ℚ L)) = q ⊗ₜ[R₀] (1 : integralClosure R₀[X] F₀) := by
    change q ⊗ₜ[R₀] eB₀ 1 = _
    rw [map_one]
  change ((y1InfRingEquiv ℚ ℚ L ((y1InfRingEquiv ℚ ℚ L).symm
    (RingEquiv.subringCongr hic_eqℚ (eCore ((Algebra.TensorProduct.congr
      (AlgEquiv.refl (R := R₀) (A₁ := ℚ)) eB₀) (q ⊗ₜ[R₀] 1)))))).1 : F₀) = algebraMap ℚ F₀ q
  rw [(y1InfRingEquiv ℚ ℚ L).apply_symm_apply, h1]
  change ((eCore (q ⊗ₜ[R₀] 1) : integralClosure ℚ[X] F₀) : F₀) = algebraMap ℚ F₀ q
  rw [heCore]
  change ((eSℚ (Polynomial.C q) : y1InvJSubring ℚ ℚ L) : F₀) = algebraMap ℚ F₀ q
  rw [polyEquivY1InvJSubring_apply, Polynomial.eval₂_C]
  rfl

/-- Helper extracting `IsRegularRing` from `IsDedekindDomain` without typeclass search timeout. -/
private theorem isRegularRing_of_isDedekindDomain {R : Type*} [CommRing R] [IsDedekindDomain R] :
    IsRegularRing R := inferInstance

/-- Generic fiber regularity: `Y1InfRing ℚ ℚ L` is a Dedekind domain, hence a regular ring. -/
private theorem isRegularRing_y1InfRing_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    IsRegularRing (Y1InfRing ℚ ℚ L) := by
  classical
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  let F₀ := ModularCurveReduction.Y1FunctionField ℚ L
  let S := y1InvJSubring ℚ ℚ L
  let E : IntermediateField ℚ F₀ := IntermediateField.adjoin ℚ {y1InvJFunc ℚ L}
  let eS : ℚ[X] ≃+* S := polyEquivY1InvJSubring ℚ ℚ L h4 hLℚ Function.injective_id
  have hS_le_E : ∀ s : S, (s : F₀) ∈ E := by
    intro s
    have hs : (s : F₀) = Polynomial.eval₂ ((algebraMap ℚ F₀).comp (RingHom.id ℚ))
        (y1InvJFunc ℚ L) (eS.symm s) := by
      have h1 := polyEquivY1InvJSubring_apply ℚ ℚ L h4 hLℚ Function.injective_id (eS.symm s)
      have h2 : eS (eS.symm s) = s := eS.apply_symm_apply s
      simpa [eS, h2] using h1
    rw [hs]
    induction eS.symm s using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [Polynomial.eval₂_add]; exact E.add_mem h₁ h₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      exact E.mul_mem (E.algebraMap_mem c)
        (E.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (y1InvJFunc ℚ L)) n)
  let embSE : S →+* E := (Subring.subtype S).codRestrict E.toSubring fun x ↦ hS_le_E ⟨x, x.2⟩
  let : Algebra S E := embSE.toAlgebra
  have : IsFractionRing S E := isFractionRing_y1InvJSubring ℚ ℚ L fun _ ↦ rfl
  have : IsPrincipalIdealRing S := IsPrincipalIdealRing.of_surjective eS.toRingHom eS.surjective
  have : IsDedekindDomain S := inferInstance
  have : FiniteDimensional E F₀ :=
    (isFunctionField_y1FunctionField_of_isDomain ℚ L h4 hLℚ).finiteDimensional_adjoin
      (transcendental_y1InvJFunc ℚ L h4 hLℚ)
  have : IsScalarTower S E F₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsDedekindDomain (integralClosure S F₀) := integralClosure.isDedekindDomain S E F₀
  have : IsRegularRing (integralClosure S F₀) := isRegularRing_of_isDedekindDomain
  exact IsRegularRing.of_ringEquiv (y1InfRingEquiv ℚ ℚ L).symm

/-- For a fraction ring `Q` of `R₀` and an `R₀`-algebra `V` injecting into `AdjoinRoot f`
whose image contains `AdjoinRoot.root f`, `V ⊗[R₀] Q ≃+* AdjoinRoot f`. -/
private theorem exists_dvr_tensor_frac_equiv_adjoinRoot
    {R₀ Q V : Type*} [CommRing R₀] [Field Q] [CommRing V]
    [Algebra R₀ Q] [IsFractionRing R₀ Q] [Algebra R₀ V]
    {f : Q[X]} (ζ : V)
    [Algebra V (AdjoinRoot f)] [IsScalarTower R₀ V (AdjoinRoot f)]
    (hVK : Function.Injective (algebraMap V (AdjoinRoot f)))
    (hζ : algebraMap V (AdjoinRoot f) ζ = AdjoinRoot.root f) :
    ∃ e : V ⊗[R₀] Q ≃+* AdjoinRoot f,
      (∀ v : V, e (v ⊗ₜ[R₀] 1) = algebraMap V (AdjoinRoot f) v) ∧
      (∀ q : Q, e (1 ⊗ₜ[R₀] q) = algebraMap Q (AdjoinRoot f) q) := by
  have hcomm : (algebraMap V (AdjoinRoot f)).comp (algebraMap R₀ V) =
      (algebraMap Q (AdjoinRoot f)).comp (algebraMap R₀ Q) := by
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R₀ V,
      ← IsScalarTower.algebraMap_apply R₀ Q]
  let φ : V ⊗[R₀] Q →+* AdjoinRoot f :=
    ringHomTensorLift (algebraMap V (AdjoinRoot f)) (algebraMap Q (AdjoinRoot f)) hcomm
  have hφ_inj : Function.Injective φ := by
    let : Algebra V (Q ⊗[R₀] V) := Algebra.TensorProduct.rightAlgebra
    have : IsLocalization (Algebra.algebraMapSubmonoid V (nonZeroDivisors R₀)) (Q ⊗[R₀] V) :=
      IsLocalization.tensorRight (S := V) Q (nonZeroDivisors R₀)
    let eComm : (Q ⊗[R₀] V) ≃ₐ[V] (V ⊗[R₀] Q) :=
      { (Algebra.TensorProduct.comm R₀ Q V).toRingEquiv with commutes' := fun _ ↦ rfl }
    have : IsLocalization (Algebra.algebraMapSubmonoid V (nonZeroDivisors R₀)) (V ⊗[R₀] Q) :=
      IsLocalization.isLocalization_of_algEquiv _ eComm
    have hbase : ∀ v : V, φ (algebraMap V (V ⊗[R₀] Q) v) = algebraMap V (AdjoinRoot f) v :=
      fun v ↦ by
        change φ (v ⊗ₜ[R₀] (1 : Q)) = algebraMap V (AdjoinRoot f) v
        rw [ringHomTensorLift_tmul, map_one, mul_one]
    intro x y hxy
    obtain ⟨⟨a, s⟩, ha⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid V (nonZeroDivisors R₀)) x
    obtain ⟨⟨b, t⟩, hb⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid V (nonZeroDivisors R₀)) y
    have h1 : algebraMap V (AdjoinRoot f) (a * t) = algebraMap V (AdjoinRoot f) (b * s) := by
      rw [← hbase, ← hbase, map_mul, map_mul, map_mul, map_mul, ← ha, ← hb]
      simp only [map_mul, hxy]; ring
    have h2 : a * (t : V) = b * (s : V) := hVK h1
    have hs : IsUnit (algebraMap V (V ⊗[R₀] Q) s) := IsLocalization.map_units (V ⊗[R₀] Q) s
    have ht : IsUnit (algebraMap V (V ⊗[R₀] Q) t) := IsLocalization.map_units (V ⊗[R₀] Q) t
    apply (hs.mul ht).mul_right_cancel
    rw [← mul_assoc, ha, ← map_mul, h2, map_mul, ← hb]
    ring
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := f) z
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, map_add]⟩
    | monomial n q =>
      refine ⟨(ζ ^ n) ⊗ₜ[R₀] q, ?_⟩
      dsimp only [φ]
      rw [ringHomTensorLift_tmul, map_pow, hζ, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
        map_pow, mul_comm, AdjoinRoot.mk_C]
      rfl
  refine ⟨RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, fun v ↦ ?_, fun q ↦ ?_⟩
  · change ringHomTensorLift _ _ _ (v ⊗ₜ[R₀] 1) = algebraMap V (AdjoinRoot f) v
    rw [ringHomTensorLift_tmul, map_one, mul_one]
  · change ringHomTensorLift _ _ _ (1 ⊗ₜ[R₀] q) = algebraMap Q (AdjoinRoot f) q
    rw [ringHomTensorLift_tmul, map_one, one_mul]

/-- Given a smooth `ℤ_{(ℓ)}`-algebra `R₁` and its localization `V` at a prime `𝔪₁` with fraction
field `K₁ = AdjoinRoot (cyclotomic L ℚ)` whose image contains `AdjoinRoot.root (cyclotomic L ℚ)`,
`V ⊗[ℤ_{(ℓ)}] Y1InfRing ℤ_{(ℓ)} ℚ L ≃+* Y1InfRing V K₁ L`. -/
private theorem exists_y1InfRing_baseChange_of_smooth_loc (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) [IsDomain (Y1CoordRing ℚ L)]
    [Fact (Irreducible (Polynomial.cyclotomic L ℚ))]
    [IsDomain (Y1CoordRing (AdjoinRoot (Polynomial.cyclotomic L ℚ)) L)]
    {R₁ V : Type} [CommRing R₁] [CommRing V]
    [Algebra (ZLocAt ℓ) R₁] [Algebra.Smooth (ZLocAt ℓ) R₁]
    [Algebra R₁ V] [Algebra (ZLocAt ℓ) V] [IsScalarTower (ZLocAt ℓ) R₁ V]
    (𝔪₁ : Ideal R₁) [𝔪₁.IsPrime] [IsLocalization 𝔪₁.primeCompl V]
    [Algebra V (AdjoinRoot (Polynomial.cyclotomic L ℚ))]
    [IsFractionRing V (AdjoinRoot (Polynomial.cyclotomic L ℚ))]
    [IsScalarTower (ZLocAt ℓ) V (AdjoinRoot (Polynomial.cyclotomic L ℚ))]
    (ζ : V)
    (hζ_root : algebraMap V (AdjoinRoot (Polynomial.cyclotomic L ℚ)) ζ =
      AdjoinRoot.root (Polynomial.cyclotomic L ℚ)) :
    ∃ e : V ⊗[ZLocAt ℓ] Y1InfRing (ZLocAt ℓ) ℚ L ≃+*
        Y1InfRing V (AdjoinRoot (Polynomial.cyclotomic L ℚ)) L,
      ∀ v : V, e (v ⊗ₜ[ZLocAt ℓ] 1) =
        algebraMap V (Y1InfRing V (AdjoinRoot (Polynomial.cyclotomic L ℚ)) L) v := by
  let R₀ := ZLocAt ℓ
  let K₁ := AdjoinRoot (Polynomial.cyclotomic L ℚ)
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hLK₁ : IsUnit (L : K₁) := by simpa [map_natCast] using hLℚ.map (algebraMap ℚ K₁)
  let F₀ := ModularCurveReduction.Y1FunctionField ℚ L
  let F₁ := ModularCurveReduction.Y1FunctionField K₁ L
  let : Algebra R₀ F₀ := ((algebraMap ℚ F₀).comp (algebraMap R₀ ℚ)).toAlgebra
  have : IsScalarTower R₀ ℚ F₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hR₀ℚ : Function.Injective (algebraMap R₀ ℚ) := IsFractionRing.injective R₀ ℚ
  have hVK₁ : Function.Injective (algebraMap V K₁) := IsFractionRing.injective V K₁
  let eS₀ : R₀[X] ≃+* y1InvJSubring R₀ ℚ L := polyEquivY1InvJSubring R₀ ℚ L h4 hLℚ hR₀ℚ
  let eSV : V[X] ≃+* y1InvJSubring V K₁ L := polyEquivY1InvJSubring V K₁ L h4 hLK₁ hVK₁
  let : Algebra R₀[X] F₀ := ((Subring.subtype _).comp eS₀.toRingHom).toAlgebra
  let : Algebra V[X] F₁ := ((Subring.subtype _).comp eSV.toRingHom).toAlgebra
  let : Algebra R₀[X] R₁[X] := (Polynomial.mapRingHom (algebraMap R₀ R₁)).toAlgebra
  let : Algebra R₁[X] V[X] := (Polynomial.mapRingHom (algebraMap R₁ V)).toAlgebra
  let : Algebra R₀[X] V[X] := (Polynomial.mapRingHom (algebraMap R₀ V)).toAlgebra
  have : IsScalarTower R₀[X] R₁[X] V[X] := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change p.map (algebraMap R₀ V) = (p.map (algebraMap R₀ R₁)).map (algebraMap R₁ V)
    rw [Polynomial.map_map]
    congr 1; ext r; exact IsScalarTower.algebraMap_apply R₀ R₁ V r
  have hSmoothR₁X : Algebra.Smooth R₀[X] R₁[X] := by
    let : Algebra R₀[X] (R₁ ⊗[R₀] R₀[X]) := Algebra.TensorProduct.rightAlgebra
    have : Algebra.Smooth R₀[X] (R₀[X] ⊗[R₀] R₁) := inferInstance
    let _ : CommRing R₀[X] := inferInstance
    let _ : CommRing (R₀[X] ⊗[R₀] R₁) := Algebra.TensorProduct.instCommRing
    let _ : CommRing (R₁ ⊗[R₀] R₀[X]) := Algebra.TensorProduct.instCommRing
    let eComm : (R₀[X] ⊗[R₀] R₁) ≃ₐ[R₀[X]] (R₁ ⊗[R₀] R₀[X]) :=
      { (Algebra.TensorProduct.comm R₀ R₀[X] R₁).toRingEquiv with commutes' := fun _ ↦ rfl }
    have : Algebra.Smooth R₀[X] (R₁ ⊗[R₀] R₀[X]) := Algebra.Smooth.of_equiv eComm
    let eP : (R₁ ⊗[R₀] R₀[X]) ≃ₐ[R₀[X]] R₁[X] :=
      { (polyEquivTensor R₀ R₁).symm with commutes' := polyEquivTensor_symm_one_tmul }
    exact Algebra.Smooth.of_equiv eP
  have hLocVX : IsLocalization (Algebra.algebraMapSubmonoid R₁[X] 𝔪₁.primeCompl) V[X] := by
    let : Algebra R₁[X] (V ⊗[R₁] R₁[X]) := Algebra.TensorProduct.rightAlgebra
    have : IsLocalization (Algebra.algebraMapSubmonoid R₁[X] 𝔪₁.primeCompl) (V ⊗[R₁] R₁[X]) :=
      IsLocalization.tensorRight (S := R₁[X]) V 𝔪₁.primeCompl
    let eP : (V ⊗[R₁] R₁[X]) ≃ₐ[R₁[X]] V[X] :=
      { (polyEquivTensor R₁ V).symm with commutes' := polyEquivTensor_symm_one_tmul }
    exact IsLocalization.isLocalization_of_algEquiv _ eP
  have hbij := TensorProduct.toIntegralClosure_bijective_of_tower (R := R₀[X]) (S := R₁[X])
    (T := V[X]) (B := F₀)
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R₀[X]) (S := R₁[X]) (B := F₀))
    (TensorProduct.toIntegralClosure_bijective_of_isLocalization (R := R₁[X]) (S := V[X])
      (B := R₁[X] ⊗[R₀[X]] F₀) (Algebra.algebraMapSubmonoid R₁[X] 𝔪₁.primeCompl))
  let eIC : V[X] ⊗[R₀[X]] integralClosure R₀[X] F₀ ≃ₐ[V[X]]
      integralClosure V[X] (V[X] ⊗[R₀[X]] F₀) :=
    AlgEquiv.ofBijective (TensorProduct.toIntegralClosure R₀[X] V[X] F₀) hbij
  obtain ⟨eK₁F, heK₁F_k, heK₁F_y⟩ := exists_cyclotomic_tensor_y1FuncField_equiv L h4
  have heK₁F_j : eK₁F (1 ⊗ₜ[ℚ] y1InvJFunc ℚ L) = y1InvJFunc K₁ L := by
    have hj : eK₁F (1 ⊗ₜ[ℚ] y1JFunc ℚ L) = y1JFunc K₁ L := by
      have h := heK₁F_y (y1JInvariant ℚ L)
      rwa [y1ToFuncField_y1JInvariant, y1CoordRingMap_y1JInvariant,
        y1ToFuncField_y1JInvariant] at h
    apply mul_right_cancel₀ (y1JFunc_ne_zero K₁ L h4 hLK₁)
    rw [y1InvJFunc_mul_y1JFunc K₁ L h4 hLK₁, ← hj, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, y1InvJFunc_mul_y1JFunc ℚ L h4 hLℚ]
    exact (heK₁F_k 1).trans (map_one _)
  obtain ⟨eVQ, heVQ_v, heVQ_q⟩ :=
    exists_dvr_tensor_frac_equiv_adjoinRoot (R₀ := R₀) (Q := ℚ) (V := V) ζ hVK₁ hζ_root
  have : IsScalarTower R₀ R₀[X] F₀ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R₀ F₀ r = ((eS₀ (Polynomial.C r) : y1InvJSubring R₀ ℚ L) : F₀)
    rw [polyEquivY1InvJSubring_apply, Polynomial.eval₂_C]; rfl
  let eF : (V[X] ⊗[R₀[X]] F₀) ≃ₐ[V[X]] F₁ :=
    tensorSwapBaseAlgEquiv (fun _ ↦ rfl) eVQ heVQ_q eK₁F
      (fun v ↦ by
        rw [heVQ_v, heK₁F_k]
        change algebraMap K₁ F₁ (algebraMap V K₁ v) = ((eSV (C v) : y1InvJSubring V K₁ L) : F₁)
        rw [polyEquivY1InvJSubring_apply, Polynomial.eval₂_C]; rfl)
      (by
        have hX₀ : algebraMap R₀[X] F₀ Polynomial.X = y1InvJFunc ℚ L := by
          change ((eS₀ Polynomial.X : y1InvJSubring R₀ ℚ L) : F₀) = y1InvJFunc ℚ L
          rw [polyEquivY1InvJSubring_apply, Polynomial.eval₂_X]
        rw [hX₀, heVQ_v, map_one, heK₁F_j]
        change y1InvJFunc K₁ L = ((eSV Polynomial.X : y1InvJSubring V K₁ L) : F₁)
        rw [polyEquivY1InvJSubring_apply, Polynomial.eval₂_X])
  have hic_eq0 :
      (integralClosure R₀[X] F₀).toSubring =
        (integralClosure (y1InvJSubring R₀ ℚ L) F₀).toSubring :=
    integralClosure_toSubring_eq_of_ringEquiv (y1InvJSubring R₀ ℚ L) eS₀ rfl
  have hic_eqV :
      (integralClosure V[X] F₁).toSubring =
        (integralClosure (y1InvJSubring V K₁ L) F₁).toSubring :=
    integralClosure_toSubring_eq_of_ringEquiv (y1InvJSubring V K₁ L) eSV rfl
  let eB₀ : Y1InfRing R₀ ℚ L ≃+* integralClosure R₀[X] F₀ :=
    (y1InfRingEquiv R₀ ℚ L).trans (RingEquiv.subringCongr hic_eq0.symm)
  let eBV : integralClosure V[X] F₁ ≃+* Y1InfRing V K₁ L :=
    (RingEquiv.subringCongr hic_eqV).trans (y1InfRingEquiv V K₁ L).symm
  let : Algebra R₀[X] (Y1InfRing R₀ ℚ L) := (y1InfPolyHom R₀ ℚ L).toRingHom.toAlgebra
  have heB₀_poly : ∀ p : R₀[X], eB₀ (algebraMap R₀[X] (Y1InfRing R₀ ℚ L) p) =
      algebraMap R₀[X] (integralClosure R₀[X] F₀) p := fun p ↦ by
    apply Subtype.ext
    change ((y1InfRingEquiv R₀ ℚ L (y1InfPolyHom R₀ ℚ L p)).1 : F₀) =
      ((eS₀ p : y1InvJSubring R₀ ℚ L) : F₀)
    rw [← y1InfToFuncField_apply, y1InfToFuncField_y1InfPolyHom, polyEquivY1InvJSubring_apply]
  let eB₀Alg : Y1InfRing R₀ ℚ L ≃ₐ[R₀[X]] integralClosure R₀[X] F₀ :=
    { eB₀ with commutes' := heB₀_poly }
  have : IsScalarTower R₀ R₀[X] (Y1InfRing R₀ ℚ L) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R₀ (Y1InfRing R₀ ℚ L) r = y1InfPolyHom R₀ ℚ L (Polynomial.C r)
    exact ((y1InfPolyHom R₀ ℚ L).commutes r).symm
  let : Algebra R₀[X] (V ⊗[R₀] R₀[X]) := Algebra.TensorProduct.rightAlgebra
  let eP : (V ⊗[R₀] R₀[X]) ≃ₐ[R₀[X]] V[X] :=
    { (polyEquivTensor R₀ V).symm with commutes' := polyEquivTensor_symm_one_tmul }
  let _ : CommSemiring R₀[X] := inferInstance
  let _ : IsScalarTower R₀[X] R₀[X] (V ⊗[R₀] R₀[X]) := IsScalarTower.left R₀[X]
  let eSwap : V ⊗[R₀] Y1InfRing R₀ ℚ L ≃+* V[X] ⊗[R₀[X]] integralClosure R₀[X] F₀ :=
    (tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := Y1InfRing R₀ ℚ L)).symm.trans
      (Algebra.TensorProduct.congr eP eB₀Alg).toRingEquiv
  let eAll : V ⊗[R₀] Y1InfRing R₀ ℚ L ≃+* Y1InfRing V K₁ L :=
    ((eSwap.trans eIC.toRingEquiv).trans (AlgEquiv.mapIntegralClosure eF).toRingEquiv).trans eBV
  refine ⟨eAll, fun v ↦ ?_⟩
  apply y1InfToFuncField_injective V K₁ L
  rw [y1InfToFuncField_algebraMap, y1InfToFuncField_apply]
  have h1 : eSwap (v ⊗ₜ[R₀] 1) = Polynomial.C v ⊗ₜ[R₀[X]] (1 : integralClosure R₀[X] F₀) := by
    have hs1 : (tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := Y1InfRing R₀ ℚ L)).symm
        (v ⊗ₜ[R₀] (1 : Y1InfRing R₀ ℚ L)) =
        (v ⊗ₜ[R₀] (1 : R₀[X])) ⊗ₜ[R₀[X]] (1 : Y1InfRing R₀ ℚ L) := by
      dsimp only [tensorCancelMidEquiv]
      change ringHomTensorLift _ _ _ (v ⊗ₜ[R₀] 1) = _
      rw [ringHomTensorLift_tmul, map_one, mul_one]; rfl
    change Algebra.TensorProduct.congr eP eB₀Alg
      ((tensorCancelMidEquiv (R := R₀) (C := V) (S := R₀[X]) (B := Y1InfRing R₀ ℚ L)).symm
        (v ⊗ₜ[R₀] (1 : Y1InfRing R₀ ℚ L))) = _
    rw [hs1]
    change (polyEquivTensor R₀ V).symm (v ⊗ₜ[R₀] (1 : R₀[X])) ⊗ₜ[R₀[X]] eB₀Alg 1 = _
    rw [map_one]
    congr 1
    exact polyEquivTensor_symm_tmul_one v
  change ((y1InfRingEquiv V K₁ L ((y1InfRingEquiv V K₁ L).symm
    (RingEquiv.subringCongr hic_eqV (AlgEquiv.mapIntegralClosure eF
      (eIC (eSwap (v ⊗ₜ[R₀] 1))))))).1 : F₁) = algebraMap K₁ F₁ (algebraMap V K₁ v)
  rw [(y1InfRingEquiv V K₁ L).apply_symm_apply]
  change (eF (TensorProduct.toIntegralClosure R₀[X] V[X] F₀ (eSwap (v ⊗ₜ[R₀] 1))).1 : F₁) = _
  rw [h1]
  have h2 : (TensorProduct.toIntegralClosure R₀[X] V[X] F₀
      (Polynomial.C v ⊗ₜ[R₀[X]] (1 : integralClosure R₀[X] F₀))).1 =
      Polynomial.C v ⊗ₜ[R₀[X]] (1 : F₀) := by
    simp [TensorProduct.toIntegralClosure]
  rw [h2]
  have h3 : eF (Polynomial.C v ⊗ₜ[R₀[X]] (1 : F₀)) = algebraMap V[X] F₁ (Polynomial.C v) :=
    eF.commutes (Polynomial.C v)
  rw [h3]
  change ((eSV (Polynomial.C v) : y1InvJSubring V K₁ L) : F₁) = algebraMap K₁ F₁ (algebraMap V K₁ v)
  rw [polyEquivY1InvJSubring_apply, Polynomial.eval₂_C]; rfl

/-- Base change of `Y1InfRing` along the cyclotomic DVR extension `ℤ_{(ℓ)} → V`, where
`V = Localization.AtPrime 𝔪₁` of `R₁ = AdjoinRoot (Polynomial.cyclotomic L (ZLocAt ℓ))`. -/
private theorem exists_cyclotomic_dvr_baseChange_y1InfRing (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    [Fact (Irreducible (Polynomial.cyclotomic L ℚ))]
    [IsDomain (Y1CoordRing (AdjoinRoot (Polynomial.cyclotomic L ℚ)) L)] :
    let R₀ := ZLocAt ℓ
    let K₁ := AdjoinRoot (Polynomial.cyclotomic L ℚ)
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : Algebra R₀ V) (_ : IsLocalHom (algebraMap R₀ V))
      (_ : Algebra V K₁) (_ : IsFractionRing V K₁)
      (ζ : V) (_ : IsPrimitiveRoot ζ L)
      (e : V ⊗[R₀] Y1InfRing R₀ ℚ L ≃+* Y1InfRing V K₁ L),
      ∀ v : V, e (v ⊗ₜ[R₀] 1) = algebraMap V (Y1InfRing V K₁ L) v := by
  intro R₀ K₁
  have hLR₀ : IsUnit (L : R₀) := isUnit_natCast_zLocAt ℓ L hℓL
  have hLℚ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have _hLK₁ : IsUnit (L : K₁) := by simpa [map_natCast] using hLℚ.map (algebraMap ℚ K₁)
  let R₁ := AdjoinRoot (Polynomial.cyclotomic L R₀)
  have hmonic : (Polynomial.cyclotomic L R₀).Monic := Polynomial.cyclotomic.monic L R₀
  have hsep : (Polynomial.cyclotomic L R₀).Separable := separable_cyclotomic_of_isUnit hLR₀
  have : Algebra.IsStandardEtale R₀ R₁ := hmonic.isStandardEtale_adjoinRoot hsep
  have : Algebra.Etale R₀ R₁ := inferInstance
  have : Algebra.Smooth R₀ R₁ := inferInstance
  let embR₁K₁ : R₁ →ₐ[R₀] K₁ :=
    AdjoinRoot.liftAlgHom (Polynomial.cyclotomic L R₀) (Algebra.ofId R₀ K₁)
      (AdjoinRoot.root (Polynomial.cyclotomic L ℚ)) (by
        rw [Polynomial.eval₂_eq_eval_map]
        change Polynomial.eval (AdjoinRoot.root (Polynomial.cyclotomic L ℚ))
          ((Polynomial.cyclotomic L R₀).map (algebraMap R₀ K₁)) = 0
        rw [Polynomial.map_cyclotomic, ← Polynomial.map_cyclotomic L (algebraMap ℚ K₁),
          ← Polynomial.eval₂_eq_eval_map]
        exact AdjoinRoot.eval₂_root (Polynomial.cyclotomic L ℚ))
  have hemb_inj : Function.Injective embR₁K₁ := by
    let pb₀ : PowerBasis R₀ R₁ := AdjoinRoot.powerBasis' hmonic
    let pbℚ : PowerBasis ℚ K₁ :=
      AdjoinRoot.powerBasis (Polynomial.cyclotomic.monic L ℚ).ne_zero
    have hdim : pb₀.dim = pbℚ.dim := by
      simp [pb₀, pbℚ, AdjoinRoot.powerBasis', AdjoinRoot.powerBasis_dim,
        Polynomial.natDegree_cyclotomic]
    intro x y hxy
    have hsub : embR₁K₁ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hcoeff : ∀ i : Fin pb₀.dim, pb₀.basis.repr (x - y) i = 0 := fun i ↦ by
      have hexp : x - y = ∑ j : Fin pb₀.dim, (pb₀.basis.repr (x - y) j) • pb₀.gen ^ (j : ℕ) := by
        simpa [pb₀.basis_eq_pow] using (pb₀.basis.sum_repr (x - y)).symm
      have hmap := congrArg embR₁K₁ hexp
      rw [hsub, map_sum] at hmap
      have hsum : ∑ j : Fin pbℚ.dim,
          (algebraMap R₀ ℚ (pb₀.basis.repr (x - y) (Fin.cast hdim.symm j))) •
            pbℚ.gen ^ (j : ℕ) = 0 := by
        rw [hmap]
        refine Finset.sum_equiv (finCongr hdim.symm) (by simp) fun j _ ↦ ?_
        simp only [finCongr_apply, Fin.val_cast]
        have hgen : embR₁K₁ pb₀.gen = pbℚ.gen := by
          change embR₁K₁ (AdjoinRoot.root _) = AdjoinRoot.root _
          exact AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [map_smul, map_pow, hgen, Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R₀ ℚ K₁]
      have hlin := Fintype.linearIndependent_iff.mp pbℚ.basis.linearIndependent
        (fun j ↦ algebraMap R₀ ℚ (pb₀.basis.repr (x - y) (Fin.cast hdim.symm j)))
        (by simpa [pbℚ.basis_eq_pow] using hsum) (Fin.cast hdim i)
      exact IsFractionRing.injective R₀ ℚ (by simpa using hlin)
    have hzero : x - y = 0 := by
      apply pb₀.basis.repr.injective
      ext i
      simpa using hcoeff i
    exact sub_eq_zero.mp hzero
  have : IsDomain R₁ := hemb_inj.isDomain embR₁K₁.toRingHom
  let : Algebra R₁ K₁ := embR₁K₁.toRingHom.toAlgebra
  have : IsScalarTower R₀ R₁ K₁ := ⟨fun r x y ↦ by
    change embR₁K₁ (r • x) * y = r • (embR₁K₁ x * y)
    rw [map_smul, smul_mul_assoc]⟩
  have : IsIntegrallyClosed R₁ := TauCeti.Algebra.Etale.isIntegrallyClosed R₀ R₁
  have hR₁_fin : Module.Finite R₀ R₁ := PowerBasis.finite (AdjoinRoot.powerBasis' hmonic)
  have hR₁_frac : IsFractionRing R₁ K₁ := by
    have hsurj : ∀ z : K₁, ∃ (a : R₁) (b : nonZeroDivisors R₀),
        z * algebraMap R₁ K₁ (algebraMap R₀ R₁ b) = algebraMap R₁ K₁ a := by
      let pbℚ : PowerBasis ℚ K₁ :=
        AdjoinRoot.powerBasis (Polynomial.cyclotomic.monic L ℚ).ne_zero
      intro z
      have hcoeff : ∀ i : Fin pbℚ.dim, ∃ (n : R₀) (d : nonZeroDivisors R₀),
          pbℚ.basis.repr z i * algebraMap R₀ ℚ d = algebraMap R₀ ℚ n := fun i ↦ by
        obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors R₀) (pbℚ.basis.repr z i)
        exact ⟨n, d, hnd⟩
      choose num den hnd using hcoeff
      let D : nonZeroDivisors R₀ := ∏ i : Fin pbℚ.dim, den i
      let a : R₁ := ∑ i : Fin pbℚ.dim,
        algebraMap R₀ R₁ (num i * ∏ j ∈ Finset.univ.erase i, (den j : R₀)) *
          AdjoinRoot.root (Polynomial.cyclotomic L R₀) ^ (i : ℕ)
      refine ⟨a, D, ?_⟩
      have hz : z = ∑ i : Fin pbℚ.dim, (pbℚ.basis.repr z i) • pbℚ.gen ^ (i : ℕ) := by
        simpa [pbℚ.basis_eq_pow] using (pbℚ.basis.sum_repr z).symm
      conv_lhs => rw [hz, Finset.sum_mul]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply R₀ R₁ K₁,
        IsScalarTower.algebraMap_apply R₀ ℚ K₁, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply R₀ R₁ K₁, IsScalarTower.algebraMap_apply R₀ ℚ K₁]
      have hgen : algebraMap R₁ K₁ (AdjoinRoot.root (Polynomial.cyclotomic L R₀)) = pbℚ.gen :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hgen]
      have hD : (D : R₀) = (den i : R₀) * ∏ j ∈ Finset.univ.erase i, (den j : R₀) := by
        change (nonZeroDivisors R₀).subtype (∏ j : Fin pbℚ.dim, den j) = _
        rw [map_prod]
        exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (den j : R₀)) (Finset.mem_univ i)).symm
      rw [hD, map_mul, map_mul, map_mul]
      have hnd' := congrArg (algebraMap ℚ K₁) (hnd i)
      rw [map_mul] at hnd'
      calc algebraMap ℚ K₁ (pbℚ.basis.repr z i) * pbℚ.gen ^ (i : ℕ) *
            (algebraMap ℚ K₁ (algebraMap R₀ ℚ (den i)) *
              algebraMap ℚ K₁ (algebraMap R₀ ℚ (∏ j ∈ Finset.univ.erase i, (den j : R₀))))
          = (algebraMap ℚ K₁ (pbℚ.basis.repr z i) * algebraMap ℚ K₁ (algebraMap R₀ ℚ (den i))) *
              algebraMap ℚ K₁ (algebraMap R₀ ℚ (∏ j ∈ Finset.univ.erase i, (den j : R₀))) *
              pbℚ.gen ^ (i : ℕ) := by ring
        _ = algebraMap ℚ K₁ (algebraMap R₀ ℚ (num i)) *
              algebraMap ℚ K₁ (algebraMap R₀ ℚ (∏ j ∈ Finset.univ.erase i, (den j : R₀))) *
              pbℚ.gen ^ (i : ℕ) := by rw [hnd']
        _ = _ := by rw [← map_mul]
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨a, ha⟩
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero ha
        (hemb_inj (h0.trans (map_zero _).symm))
    · intro z
      obtain ⟨a, b, hab⟩ := hsurj z
      have hb' : algebraMap R₀ R₁ b ∈ nonZeroDivisors R₁ :=
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero b.2
          (IsFractionRing.injective R₀ ℚ ((algebraMap ℚ K₁).injective
            (by rw [← IsScalarTower.algebraMap_apply R₀ ℚ K₁,
              IsScalarTower.algebraMap_apply R₀ R₁ K₁, h0, map_zero, map_zero, map_zero])))
      exact ⟨⟨a, ⟨algebraMap R₀ R₁ b, hb'⟩⟩, hab⟩
    · intro x y hxy
      exact ⟨1, by simp [hemb_inj hxy]⟩
  have hR₁_ded : IsDedekindDomain R₁ := by
    have : Algebra.IsIntegral R₀ R₁ := inferInstance
    have : IsIntegralClosure R₁ R₀ K₁ :=
      ⟨hemb_inj, fun {x} ↦ ⟨fun hx ↦ IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top),
        fun ⟨y, hy⟩ ↦ hy ▸
          (Algebra.IsIntegral.isIntegral (R := R₀) y).map (IsScalarTower.toAlgHom R₀ R₁ K₁)⟩⟩
    exact IsIntegralClosure.isDedekindDomain R₀ ℚ K₁ R₁
  -- Pick a maximal ideal `𝔪₁` of `R₁` lying over `maximalIdeal R₀`
  have hker_le : RingHom.ker (algebraMap R₀ R₁) ≤ IsLocalRing.maximalIdeal R₀ := by
    intro r hr
    have hr0 : r = 0 := IsFractionRing.injective R₀ ℚ ((algebraMap ℚ K₁).injective (by
      rw [← IsScalarTower.algebraMap_apply R₀ ℚ K₁, IsScalarTower.algebraMap_apply R₀ R₁ K₁,
        RingHom.mem_ker.mp hr, map_zero, map_zero, map_zero]))
    rw [hr0]; exact Ideal.zero_mem _
  obtain ⟨𝔪₁, h𝔪₁_max, h𝔪₁_under⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := R₀) (S := R₁)
      (IsLocalRing.maximalIdeal R₀) hker_le
  have h𝔪₁_ne_bot : 𝔪₁ ≠ ⊥ := by
    intro hbot
    have hmax_ne : IsLocalRing.maximalIdeal R₀ ≠ ⊥ :=
      IsDiscreteValuationRing.not_a_field R₀
    apply hmax_ne
    rw [← h𝔪₁_under, hbot]
    ext r
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun hr ↦ IsFractionRing.injective R₀ ℚ ((algebraMap ℚ K₁).injective (by
      rw [← IsScalarTower.algebraMap_apply R₀ ℚ K₁, IsScalarTower.algebraMap_apply R₀ R₁ K₁,
        hr, map_zero, map_zero, map_zero])), fun hr ↦ by rw [hr, map_zero]⟩
  let V := Localization.AtPrime 𝔪₁
  have hV_dvr : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R₁ h𝔪₁_ne_bot V
  let : Algebra V K₁ :=
    (IsLocalization.lift (M := 𝔪₁.primeCompl) (g := algebraMap R₁ K₁) (by
      rintro ⟨a, ha⟩
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ ha (by
        have ha0 : a = 0 := hemb_inj (h0.trans (map_zero _).symm)
        rw [ha0]; exact 𝔪₁.zero_mem))).toAlgebra
  have : IsScalarTower R₁ V K₁ := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.lift_eq (M := 𝔪₁.primeCompl) _ a).symm
  have : IsScalarTower R₀ V K₁ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R₀ R₁ V, ← IsScalarTower.algebraMap_apply R₁ V K₁,
      ← IsScalarTower.algebraMap_apply R₀ R₁ K₁]
  have hV_frac : IsFractionRing V K₁ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔪₁.primeCompl V K₁
  have hV_local : IsLocalHom (algebraMap R₀ V) := IsLocalHom.mk fun r hr ↦ by
    by_contra hnu
    have hrm : r ∈ IsLocalRing.maximalIdeal R₀ := IsLocalRing.mem_maximalIdeal _ |>.mpr hnu
    rw [← h𝔪₁_under, Ideal.mem_comap] at hrm
    have hvm : algebraMap R₀ V r ∈ IsLocalRing.maximalIdeal V := by
      rw [IsScalarTower.algebraMap_apply R₀ R₁ V]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V 𝔪₁ _).mpr hrm
    exact (IsLocalRing.mem_maximalIdeal _ |>.mp hvm) hr
  let ζ : V := algebraMap R₁ V (AdjoinRoot.root (Polynomial.cyclotomic L R₀))
  have hζ : IsPrimitiveRoot ζ L := by
    have hroot : (Polynomial.cyclotomic L V).IsRoot ζ := by
      have h1 : Polynomial.aeval (AdjoinRoot.root (Polynomial.cyclotomic L R₀))
          (Polynomial.cyclotomic L R₀) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have h2 := congrArg (algebraMap R₁ V) h1
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h2
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic L (algebraMap R₀ V),
        ← Polynomial.eval₂_eq_eval_map]
      exact h2
    have : CharZero V := charZero_of_inj_zero fun n hn ↦ by
      have h0 : (n : K₁) = 0 := by simpa [map_natCast] using congrArg (algebraMap V K₁) hn
      exact Nat.cast_eq_zero.mp h0
    exact (Polynomial.isRoot_cyclotomic_iff_charZero (Nat.pos_of_ne_zero (NeZero.ne L))).mp hroot
  have hζ_root : algebraMap V K₁ ζ = AdjoinRoot.root (Polynomial.cyclotomic L ℚ) := by
    change algebraMap V K₁ (algebraMap R₁ V (AdjoinRoot.root (Polynomial.cyclotomic L R₀))) = _
    rw [← IsScalarTower.algebraMap_apply R₁ V K₁]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  obtain ⟨eAll, heAll⟩ := exists_y1InfRing_baseChange_of_smooth_loc L ℓ h4 𝔪₁ ζ hζ_root
  exact ⟨V, inferInstance, inferInstance, hV_dvr, inferInstance, hV_local, inferInstance, hV_frac,
    ζ, hζ, eAll, heAll⟩

/-- **Smoothness of the infinity chart `Y1InfRing (ZLocAt ℓ) ℚ L` over `ℤ_{(ℓ)}`**: for every
`4 ≤ L` and prime `ℓ ∤ L`, `Y1InfRing (ZLocAt ℓ) ℚ L` is smooth over `ZLocAt ℓ`. -/
theorem smooth_y1InfRing_zLocAt (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    Algebra.Smooth (ZLocAt ℓ) (Y1InfRing (ZLocAt ℓ) ℚ L) := by
  classical
  let R₀ := ZLocAt ℓ
  let B₀ := Y1InfRing R₀ ℚ L
  have hLR₀ : IsUnit (L : R₀) := isUnit_natCast_zLocAt ℓ L hℓL
  -- 1. Flatness: `B₀` is torsion-free over the Dedekind domain `R₀`
  have hFlat : Module.Flat R₀ B₀ := by
    have hinj : Function.Injective (algebraMap R₀ B₀) := by
      intro x y hxy
      have h1 := congrArg (y1InfToFuncField R₀ ℚ L) hxy
      rw [y1InfToFuncField_algebraMap, y1InfToFuncField_algebraMap] at h1
      exact IsFractionRing.injective R₀ ℚ ((algebraMap ℚ _).injective h1)
    have : Module.IsTorsionFree R₀ B₀ := by
      refine Module.IsTorsionFree.of_smul_eq_zero fun {r b} hrb ↦ ?_
      rw [Algebra.smul_def, mul_eq_zero] at hrb
      rcases hrb with hr | hb
      · left; exact hinj (hr.trans (map_zero _).symm)
      · right; exact hb
    exact inferInstance
  -- 2. Finite presentation: `B₀` is finite over `R₀[X]`, hence finite type over Noetherian `R₀`
  have hFP : Algebra.FinitePresentation R₀ B₀ := by
    let : Algebra R₀[X] B₀ := (y1InfPolyHom R₀ ℚ L).toRingHom.toAlgebra
    have : IsScalarTower R₀ R₀[X] B₀ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R₀ B₀ r = y1InfPolyHom R₀ ℚ L (Polynomial.C r)
      exact ((y1InfPolyHom R₀ ℚ L).commutes r).symm
    have : Module.Finite R₀[X] B₀ := finite_y1InfRing R₀ ℚ L h4 hLR₀ rfl
    have : Algebra.FiniteType R₀[X] B₀ := inferInstance
    have : Algebra.FiniteType R₀ B₀ :=
      Algebra.FiniteType.trans (S := R₀[X]) inferInstance inferInstance
    exact (Algebra.FinitePresentation.of_finiteType (R := R₀) (A := B₀)).mp inferInstance
  -- 3. Check smoothness of both fibers `I = ⊥` and `I = maximalIdeal R₀`
  refine Algebra.Smooth.of_formallySmooth_fiber (R := R₀) (S := B₀) fun I hI ↦ ?_
  by_cases hIbot : I = ⊥
  · -- Generic fiber `I = ⊥`: `I.ResidueField ≃ ℚ` and `ℚ ⊗[R₀] B₀ ≃ Y1InfRing ℚ ℚ L` is regular.
    subst hIbot
    let eQ : (⊥ : Ideal R₀).ResidueField ≃ₐ[R₀] ℚ :=
      IsLocalization.algEquiv (nonZeroDivisors R₀) (⊥ : Ideal R₀).ResidueField ℚ
    have : CharZero (⊥ : Ideal R₀).ResidueField := by
      let : Algebra ℚ (⊥ : Ideal R₀).ResidueField := eQ.symm.toRingHom.toAlgebra
      exact charZero_of_injective_algebraMap eQ.symm.injective
    have : PerfectField (⊥ : Ideal R₀).ResidueField := inferInstance
    obtain ⟨eRat, -⟩ := exists_rat_tensor_y1InfRing_equiv L ℓ h4
    have hreg_rat : IsRegularRing (Y1InfRing ℚ ℚ L) := isRegularRing_y1InfRing_rat L h4
    have hreg_fib : IsRegularRing ((⊥ : Ideal R₀).Fiber B₀) := by
      let eFib : (⊥ : Ideal R₀).Fiber B₀ ≃+* Y1InfRing ℚ ℚ L :=
        (Algebra.TensorProduct.congr eQ (AlgEquiv.refl (R := R₀) (A₁ := B₀))).toRingEquiv.trans eRat
      exact IsRegularRing.of_ringEquiv eFib.symm
    exact formallySmooth_of_isRegularRing_of_perfectField
  · -- Special fiber `I ≠ ⊥`: in DVR `R₀`, `I = maximalIdeal R₀`; descend regularity from `V`.
    have hImax_isMax : I.IsMaximal := Ideal.IsPrime.isMaximal hI hIbot
    have hImax : I = IsLocalRing.maximalIdeal R₀ := IsLocalRing.eq_maximalIdeal hImax_isMax
    let eRes : I.ResidueField ≃+* IsLocalRing.ResidueField R₀ :=
      (RingEquiv.ofBijective _ (Ideal.bijective_algebraMap_quotient_residueField I)).symm.trans
        (Ideal.quotEquivOfEq hImax)
    have : PerfectField I.ResidueField := by
      have : Finite I.ResidueField :=
        Finite.of_equiv (ZMod ℓ)
          ((eRes.trans (residueFieldZLocAtEquivZMod ℓ)).symm.toEquiv)
      exact inferInstance
    let K₁ := AdjoinRoot (Polynomial.cyclotomic L ℚ)
    have : Fact (Irreducible (Polynomial.cyclotomic L ℚ)) :=
      ⟨Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne L))⟩
    have : IsDomain (Y1CoordRing K₁ L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cyclotomicRatToComplex L) L h4
    obtain ⟨V, _, _, _, _, _, _, _, ζ, hζ, eVB, heVB⟩ :=
      exists_cyclotomic_dvr_baseChange_y1InfRing L ℓ h4 hℓL
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
    have hLV : IsUnit (L : V) := by simpa [map_natCast] using hLR₀.map (algebraMap R₀ V)
    let κ₁ := V ⧸ Ideal.span {ϖ}
    have hmaxϖ : (Ideal.span {ϖ}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hϖ
    have hmaxϖ_eq : Ideal.span {ϖ} = IsLocalRing.maximalIdeal V :=
      IsLocalRing.eq_maximalIdeal hmaxϖ
    let : Field κ₁ := Ideal.Quotient.field (Ideal.span {ϖ})
    have hreg_κ₁ : IsRegularRing (κ₁ ⊗[V] Y1InfRing V K₁ L) :=
      isRegularRing_residueField_tensor_y1InfRing ζ h4 hLV hζ ϖ hϖ
    -- Map `I.ResidueField →+* κ₁` (a field extension, hence faithfully flat)
    have hker_le :
        I ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {ϖ})).comp (algebraMap R₀ V)) := by
      rw [hImax]
      intro r hr
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmaxϖ_eq]
      exact (map_nonunit (algebraMap R₀ V) r) hr
    have hψκ_units : I.primeCompl ≤
        (IsUnit.submonoid κ₁).comap ((Ideal.Quotient.mk (Ideal.span {ϖ})).comp (algebraMap R₀ V)) :=
      fun x hx ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ by
        have hx_not : x ∉ I := hx
        apply hx_not
        rw [hImax, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        have hu' : IsUnit ((Ideal.Quotient.mk (Ideal.span {ϖ})) (algebraMap R₀ V x)) :=
          (hu.map (algebraMap R₀ V)).map _
        rw [RingHom.comp_apply] at h0
        rw [h0] at hu'
        exact not_isUnit_zero hu'
    let ψκ : I.ResidueField →+* κ₁ :=
      Ideal.ResidueField.lift I ((Ideal.Quotient.mk (Ideal.span {ϖ})).comp (algebraMap R₀ V))
        hker_le hψκ_units
    let : Algebra I.ResidueField κ₁ := ψκ.toAlgebra
    have : IsScalarTower R₀ I.ResidueField κ₁ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (Ideal.Quotient.mk (Ideal.span {ϖ})) (algebraMap R₀ V r) =
        Ideal.ResidueField.lift I ((Ideal.Quotient.mk (Ideal.span {ϖ})).comp (algebraMap R₀ V))
          hker_le hψκ_units (algebraMap R₀ I.ResidueField r)
      rw [Ideal.ResidueField.lift_algebraMap]
      rfl
    have : Module.FaithfullyFlat I.ResidueField κ₁ := inferInstance
    -- Identify `κ₁ ⊗[R₀] B₀ ≃+* κ₁ ⊗[V] Y1InfRing V K₁ L`
    let eVBAlg : (V ⊗[R₀] B₀) ≃ₐ[V] Y1InfRing V K₁ L := { eVB with commutes' := heVB }
    let eκ₁B : κ₁ ⊗[R₀] B₀ ≃+* κ₁ ⊗[V] Y1InfRing V K₁ L :=
      (tensorCancelLeftEquiv (R := R₀) (T := V) (C := κ₁) (B := B₀)).symm.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := V) (A₁ := κ₁)) eVBAlg).toRingEquiv
    have : IsRegularRing (κ₁ ⊗[R₀] B₀) := IsRegularRing.of_ringEquiv eκ₁B.symm
    have hreg_fib : IsRegularRing (I.Fiber B₀) := by
      have hreg_comm : IsRegularRing (B₀ ⊗[R₀] κ₁) :=
        IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm R₀ κ₁ B₀).toRingEquiv
      have hreg_desc : IsRegularRing (B₀ ⊗[R₀] I.ResidueField) :=
        TauCeti.IsRegularRing.tensorProduct_of_faithfullyFlat (R := R₀) B₀ κ₁
      exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm R₀ B₀ I.ResidueField).toRingEquiv
    exact formallySmooth_of_isRegularRing_of_perfectField

end ZLocAtSmooth

end PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
