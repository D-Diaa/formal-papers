module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Discriminant
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ModularCurveFiniteness

import Mathlib.NumberTheory.Cyclotomic.Discriminant
import Mathlib.RingTheory.Trace.Basic

/-!
# Cyclotomic Base Ring, Trace-Dual Basis, and Unramified DVRs

For an integer level `L ≥ 1`, this module establishes the arithmetic base infrastructure for
formal Tate cusp expansions of `Y₁(L)`:

1. **Cyclotomic Dedekind base `CycloBase L := Localization.Away (L : 𝓞 (CyclotomicField L ℚ))`**:
   domain, Dedekind domain, fraction field `CycloField L`, primitive `L`-th root `cycloZeta L`,
   and unit criterion `isUnit_one_sub_cycloZeta_pow` (`1 - ζ^a ∣ L`).
2. **Unit cyclotomic discriminant and trace-dual `ℤ[1/L]`-basis**: `isUnit_discr_cycloPowerBasis`
   and `exists_traceDual_basis_cycloBase`.
3. **Unramified DVRs over good primes `p ∤ L`**: `exists_unramified_dvr_over_prime` constructs a
   prime `𝔭 ∣ p` of `CycloBase L` whose localization `R₀ := Localization.AtPrime 𝔭` is a DVR with
   uniformizer `p` and finite residue field of characteristic `p`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, GTM **83**, Ch. 2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
-/

public section

open Polynomial
open scoped NumberField

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 3. Cyclotomic Base Ring, Trace-Dual Basis, and Unramified DVRs -/

section CyclotomicBaseRing

/-- The `L`-th cyclotomic field `ℚ(ζ_L)`. -/
abbrev CycloField (L : ℕ) : Type := CyclotomicField L ℚ

/-- The cyclotomic base ring `D := (𝓞 (CyclotomicField L ℚ))[1/L]`, a Dedekind domain over
`ℤ[1/L]` containing a primitive `L`-th root of unity. -/
abbrev CycloBase (L : ℕ) : Type := Localization.Away (L : 𝓞 (CycloField L))

theorem powers_le_nonZeroDivisors_cyclo (L : ℕ) [NeZero L] :
    Submonoid.powers (L : 𝓞 (CycloField L)) ≤ nonZeroDivisors (𝓞 (CycloField L)) := by
  rintro x ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne L)))

instance instIsDomainCycloBase (L : ℕ) [NeZero L] : IsDomain (CycloBase L) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_cyclo L)

/-- Canonical ring embedding `CycloBase L →+* CycloField L`. -/
noncomputable def cycloBaseToField (L : ℕ) [NeZero L] : CycloBase L →+* CycloField L :=
  IsLocalization.Away.lift (L : 𝓞 (CycloField L))
    (g := algebraMap (𝓞 (CycloField L)) (CycloField L))
    (by
      rw [map_natCast]
      exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L)))

noncomputable instance instAlgebraCycloBaseField (L : ℕ) [NeZero L] :
    Algebra (CycloBase L) (CycloField L) :=
  (cycloBaseToField L).toAlgebra

instance instIsScalarTowerCycloBase (L : ℕ) [NeZero L] :
    IsScalarTower (𝓞 (CycloField L)) (CycloBase L) (CycloField L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq (x := (L : 𝓞 (CycloField L)))
      (g := algebraMap (𝓞 (CycloField L)) (CycloField L))
      (by
        rw [map_natCast]
        exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))) x).symm

instance instIsFractionRingCycloBase (L : ℕ) [NeZero L] :
    IsFractionRing (CycloBase L) (CycloField L) where
  map_units := fun ⟨y, hy⟩ ↦ by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Submonoid.powers (L : 𝓞 (CycloField L))) y
    have ha0 : algebraMap (𝓞 (CycloField L)) (CycloField L) a = 0 := by
      have := congrArg (algebraMap (CycloBase L) (CycloField L)) has
      rw [map_mul, h0, zero_mul, ← IsScalarTower.algebraMap_apply (𝓞 (CycloField L))] at this
      exact this.symm
    have ha : a = 0 :=
      IsFractionRing.injective (𝓞 (CycloField L)) (CycloField L) (by simpa using ha0)
    have hy0 : y = 0 := by
      have hu := IsLocalization.map_units (CycloBase L) s
      exact hu.mul_right_cancel (by simpa [ha] using has)
    exact mem_nonZeroDivisors_iff_ne_zero.mp hy hy0
  surj z := by
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 (CycloField L))) z
    have hs : algebraMap (𝓞 (CycloField L)) (CycloBase L) s.1 ∈ nonZeroDivisors (CycloBase L) := by
      refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
      have hinj := IsLocalization.injective (CycloBase L) (powers_le_nonZeroDivisors_cyclo L)
      exact mem_nonZeroDivisors_iff_ne_zero.mp s.2 (hinj (by simp [h0]))
    refine ⟨(algebraMap (𝓞 (CycloField L)) (CycloBase L) a, ⟨_, hs⟩), ?_⟩
    simpa only [← IsScalarTower.algebraMap_apply (𝓞 (CycloField L)) (CycloBase L) (CycloField L)]
      using has
  exists_of_eq {x y} hxy := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Submonoid.powers (L : 𝓞 (CycloField L))) x
    obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj (Submonoid.powers (L : 𝓞 (CycloField L))) y
    have hK : algebraMap (𝓞 (CycloField L)) (CycloField L) (a * t.1) =
        algebraMap (𝓞 (CycloField L)) (CycloField L) (b * s.1) := by
      have hx := congrArg (algebraMap (CycloBase L) (CycloField L)) has
      have hy := congrArg (algebraMap (CycloBase L) (CycloField L)) hbt
      simp only [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 (CycloField L))] at hx hy ⊢
      rw [← hx, ← hy, hxy]
      ring
    have hO : a * t.1 = b * s.1 :=
      IsFractionRing.injective (𝓞 (CycloField L)) (CycloField L) hK
    have hD := congrArg (algebraMap (𝓞 (CycloField L)) (CycloBase L)) hO
    rw [map_mul, map_mul] at hD
    have has' : algebraMap (𝓞 (CycloField L)) (CycloBase L) a =
        x * algebraMap (𝓞 (CycloField L)) (CycloBase L) s.1 := has.symm
    have hbt' : algebraMap (𝓞 (CycloField L)) (CycloBase L) b =
        y * algebraMap (𝓞 (CycloField L)) (CycloBase L) t.1 := hbt.symm
    rw [has', hbt'] at hD
    have hu : IsUnit (algebraMap (𝓞 (CycloField L)) (CycloBase L) s.1 *
        algebraMap (𝓞 (CycloField L)) (CycloBase L) t.1) :=
      (IsLocalization.map_units (CycloBase L) s).mul (IsLocalization.map_units (CycloBase L) t)
    exact hu.mul_right_cancel (by linear_combination hD)

instance instIsDedekindDomainCycloBase (L : ℕ) [NeZero L] : IsDedekindDomain (CycloBase L) :=
  IsLocalization.isDedekindDomain (𝓞 (CycloField L)) (powers_le_nonZeroDivisors_cyclo L)
    (CycloBase L)

instance instIsCyclotomicExtensionCycloField (L : ℕ) [NeZero L] :
    IsCyclotomicExtension {L} ℚ (CycloField L) :=
  have : NeZero (L : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne L)⟩
  CyclotomicField.isCyclotomicExtension L ℚ

/-- Canonical primitive `L`-th root of unity in `𝓞 (CycloField L)`. -/
noncomputable def cycloZetaInt (L : ℕ) [NeZero L] : 𝓞 (CycloField L) :=
  ⟨IsCyclotomicExtension.zeta L ℚ (CycloField L),
    (IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)).isIntegral (NeZero.pos L)⟩

/-- Canonical primitive `L`-th root of unity in `CycloBase L`. -/
noncomputable def cycloZeta (L : ℕ) [NeZero L] : CycloBase L :=
  algebraMap (𝓞 (CycloField L)) (CycloBase L) (cycloZetaInt L)

theorem algebraMap_cycloZeta (L : ℕ) [NeZero L] :
    algebraMap (CycloBase L) (CycloField L) (cycloZeta L) =
      IsCyclotomicExtension.zeta L ℚ (CycloField L) := by
  rw [cycloZeta, ← IsScalarTower.algebraMap_apply (𝓞 (CycloField L)) (CycloBase L) (CycloField L)]
  rfl

theorem isPrimitiveRoot_cycloZetaInt (L : ℕ) [NeZero L] :
    IsPrimitiveRoot (cycloZetaInt L) L := by
  have hζ := IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)
  have hinj : Function.Injective (algebraMap (𝓞 (CycloField L)) (CycloField L)) :=
    Subtype.val_injective
  exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hζ

theorem isPrimitiveRoot_cycloZeta (L : ℕ) [NeZero L] :
    IsPrimitiveRoot (cycloZeta L) L := by
  have hζ := IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)
  have hinj : Function.Injective (algebraMap (CycloBase L) (CycloField L)) :=
    IsFractionRing.injective (CycloBase L) (CycloField L)
  refine (IsPrimitiveRoot.map_iff_of_injective hinj).mp ?_
  rwa [algebraMap_cycloZeta]

/-- For every `0 < a < L`, `1 - ζ^a` divides `L` in `CycloBase L`, hence is a unit. -/
theorem isUnit_one_sub_cycloZeta_pow (L : ℕ) [NeZero L] {a : ℕ} (ha0 : 0 < a) (haL : a < L) :
    IsUnit (1 - cycloZeta L ^ a) := by
  let ζ := cycloZeta L
  have hprod : ∏ i ∈ Finset.Ico 1 L, (1 - ζ ^ i) = (L : CycloBase L) := by
    apply IsFractionRing.injective (CycloBase L) (CycloField L)
    rw [map_prod, map_natCast]
    have hζK := IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)
    let ζK := IsCyclotomicExtension.zeta L ℚ (CycloField L)
    have hpoly : (Polynomial.X ^ L - 1 : (CycloField L)[X]) =
        (Polynomial.X - 1) * (∑ j ∈ Finset.range L, Polynomial.X ^ j) := by
      have h := geom_sum_mul (Polynomial.X : (CycloField L)[X]) L
      linear_combination -h
    have hfac : (Polynomial.X ^ L - 1 : (CycloField L)[X]) =
        ∏ i ∈ Finset.range L, (Polynomial.X - Polynomial.C (ζK ^ i)) := by
      have hroot : ∀ i ∈ Finset.range L,
          (Polynomial.X ^ L - 1 : (CycloField L)[X]).IsRoot (ζK ^ i) := by
        intro i _
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
        rw [← pow_mul, mul_comm i L, pow_mul, hζK.pow_eq_one, one_pow, sub_self]
      have hmon : (Polynomial.X ^ L - 1 : (CycloField L)[X]).Monic :=
        Polynomial.monic_X_pow_sub_C 1 (NeZero.ne L)
      have hdeg : (Polynomial.X ^ L - 1 : (CycloField L)[X]).natDegree = L := by
        simpa only [map_one] using
          (Polynomial.natDegree_X_pow_sub_C (n := L) (a := (1 : CycloField L)))
      have hdvd : (∏ i ∈ Finset.range L, (Polynomial.X - Polynomial.C (ζK ^ i))) ∣
          (Polynomial.X ^ L - 1 : (CycloField L)[X]) := by
        refine Finset.prod_dvd_of_coprime ?_ (fun i hi ↦ Polynomial.dvd_iff_isRoot.mpr (hroot i hi))
        intro i hi j hj hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_))
        intro h
        exact hij (hζK.injOn_pow hi hj h)
      have hmon_p : (∏ i ∈ Finset.range L, (Polynomial.X - Polynomial.C (ζK ^ i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hdeg_p :
          (∏ i ∈ Finset.range L, (Polynomial.X - Polynomial.C (ζK ^ i))).natDegree = L := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one]
      obtain ⟨Q, hQ⟩ := hdvd
      have hQ1 : Q = 1 := by
        have hQm : Q.Monic := hmon_p.of_mul_monic_left (hQ ▸ hmon)
        have hQd : Q.natDegree = 0 := by
          have := hmon_p.natDegree_mul hQm
          rw [← hQ, hdeg, hdeg_p] at this
          omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQd, ← hQd, hQm.coeff_natDegree, map_one]
      rw [hQ, hQ1, mul_one]
    have hsplit : (∏ i ∈ Finset.range L, (Polynomial.X - Polynomial.C (ζK ^ i))) =
        (Polynomial.X - 1) * ∏ i ∈ Finset.Ico 1 L, (Polynomial.X - Polynomial.C (ζK ^ i)) := by
      have hrange : Finset.range L = insert 0 (Finset.Ico 1 L) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one]
    have hsum_eq : (∑ j ∈ Finset.range L, Polynomial.X ^ j : (CycloField L)[X]) =
        ∏ i ∈ Finset.Ico 1 L, (Polynomial.X - Polynomial.C (ζK ^ i)) := by
      have hX1 : (Polynomial.X - 1 : (CycloField L)[X]) ≠ 0 :=
        (Polynomial.monic_X_sub_C 1).ne_zero
      apply mul_left_cancel₀ hX1
      rw [← hpoly, hfac, hsplit]
    have hev := congrArg (Polynomial.evalRingHom (1 : CycloField L)) hsum_eq
    simp only [map_sum, map_pow, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hev
    rw [hev]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [ζ, ζK, algebraMap_cycloZeta]
  have hmem : a ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨ha0, haL⟩
  have hdvd : (1 - ζ ^ a) ∣ (L : CycloBase L) := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hmem
  have hLu : IsUnit (L : CycloBase L) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := CycloBase L) (L : 𝓞 (CycloField L)))
  exact isUnit_of_dvd_unit hdvd hLu

/-- Canonical injective ring homomorphism `ℤ[1/L] →+* CycloBase L`. -/
noncomputable def awayIntToCycloBase (L : ℕ) :
    Localization.Away (L : ℤ) →+* CycloBase L :=
  IsLocalization.Away.lift (L : ℤ)
    (g := (algebraMap (𝓞 (CycloField L)) (CycloBase L)).comp (Int.castRingHom _)) <| by
      change IsUnit (algebraMap (𝓞 (CycloField L)) (CycloBase L) ((L : ℤ) : 𝓞 (CycloField L)))
      rw [Int.cast_natCast]
      exact IsLocalization.Away.algebraMap_isUnit (S := CycloBase L) (L : 𝓞 (CycloField L))

theorem awayIntToCycloBase_injective (L : ℕ) [NeZero L] :
    Function.Injective (awayIntToCycloBase L) := by
  have hcomp : (algebraMap (CycloBase L) (CycloField L)).comp (awayIntToCycloBase L) =
      (algebraMap ℚ (CycloField L)).comp (localizationAwayIntToRat L) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext fun n ↦ ?_)
    change algebraMap (CycloBase L) (CycloField L) (awayIntToCycloBase L (algebraMap ℤ _ n)) =
      algebraMap ℚ (CycloField L) (localizationAwayIntToRat L (algebraMap ℤ _ n))
    rw [eq_intCast, map_intCast, map_intCast, map_intCast, map_intCast]
  refine Function.Injective.of_comp (f := algebraMap (CycloBase L) (CycloField L)) ?_
  change Function.Injective ((algebraMap (CycloBase L) (CycloField L)).comp (awayIntToCycloBase L))
  rw [hcomp]
  exact (algebraMap ℚ (CycloField L)).injective.comp (localizationAwayIntToRat_injective L)

/-- The discriminant of the cyclotomic power basis `{1, ζ, ..., ζ^{φ(L)-1}}` over `ℚ` is a
nonzero integer whose image in `ℤ[1/L]` is a unit. -/
theorem isUnit_discr_cycloPowerBasis (L : ℕ) [NeZero L] :
    let hζ := IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)
    ∃ d : ℤ, (d : ℚ) = Algebra.discr ℚ (hζ.powerBasis ℚ).basis ∧
      IsUnit (algebraMap ℤ (Localization.Away (L : ℤ)) d) := by
  let hζ := IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)
  let ζ := IsCyclotomicExtension.zeta L ℚ (CycloField L)
  have : Module.Finite ℚ (CycloField L) := IsCyclotomicExtension.finiteDimensional {L} ℚ _
  have : Algebra.IsSeparable ℚ (CycloField L) := IsCyclotomicExtension.isSeparable {L} ℚ _
  have hirr : Irreducible (Polynomial.cyclotomic L ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos L)
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic L ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hfin : Module.finrank ℚ (CycloField L) = L.totient :=
    IsCyclotomicExtension.finrank (CycloField L) hirr
  have hd_eq : Algebra.discr ℚ (hζ.powerBasis ℚ).basis =
      (-1 : ℚ) ^ (L.totient * (L.totient - 1) / 2) *
        Algebra.norm ℚ
          (Polynomial.aeval ζ (Polynomial.derivative (Polynomial.cyclotomic L ℚ))) := by
    rw [Algebra.discr_powerBasis_eq_norm, hfin, hζ.powerBasis_gen ℚ, hmin]
  obtain ⟨Q, hQ⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one L ℤ
  have hderiv := congrArg Polynomial.derivative hQ
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
    Polynomial.derivative_mul] at hderiv
  have heval := congrArg (Polynomial.aeval ζ) hderiv
  have hΦ0 : Polynomial.aeval ζ (Polynomial.cyclotomic L ℤ) = 0 := by
    have := Polynomial.aeval_map_algebraMap ℚ ζ (Polynomial.cyclotomic L ℤ)
    rw [Polynomial.map_cyclotomic, ← hmin, minpoly.aeval] at this
    exact this.symm
  simp only [map_mul, map_add, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hΦ0, zero_mul,
    add_zero] at heval
  have hnorm_eq := congrArg (Algebra.norm ℚ) heval
  have hLnorm : Algebra.norm ℚ ((L : ℚ) : CycloField L) = (L : ℚ) ^ L.totient := by
    rw [show ((L : ℚ) : CycloField L) = algebraMap ℚ (CycloField L) (L : ℚ) from rfl,
      Algebra.norm_algebraMap, hfin]
  have hΦ' : Polynomial.aeval ζ (Polynomial.derivative (Polynomial.cyclotomic L ℚ)) =
      Polynomial.aeval ζ (Polynomial.derivative (Polynomial.cyclotomic L ℤ)) := by
    rw [← Polynomial.map_cyclotomic L (algebraMap ℤ ℚ), Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap]
  have haeval_int (P : ℤ[X]) : IsIntegral ℤ (Polynomial.aeval ζ P) := by
    have heq : Polynomial.aeval ζ P =
        algebraMap (𝓞 (CycloField L)) (CycloField L) (Polynomial.aeval (cycloZetaInt L) P) := by
      have hζeq : ζ = algebraMap (𝓞 (CycloField L)) (CycloField L) (cycloZetaInt L) := rfl
      rw [hζeq, Polynomial.aeval_algebraMap_apply]
    rw [heq]
    exact NumberField.RingOfIntegers.isIntegral_coe _
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (NeZero.pos L)
  have hΦ'_int :
      IsIntegral ℤ (Polynomial.aeval ζ (Polynomial.derivative (Polynomial.cyclotomic L ℤ))) :=
    haeval_int _
  have hQ_int : IsIntegral ℤ (Polynomial.aeval ζ Q) := haeval_int Q
  obtain ⟨nΦ, hnΦ⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hΦ'_int)
  obtain ⟨nQ, hnQ⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hQ_int)
  obtain ⟨nζ, hnζ⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hζ_int)
  have hnζ_pow : nζ ^ L = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_pow, Int.cast_one]
    change (algebraMap ℤ ℚ nζ) ^ L = 1
    rw [hnζ, ← map_pow, hζ.pow_eq_one, map_one]
  have hnζ_u : IsUnit nζ :=
    isUnit_iff_exists_inv.mpr ⟨nζ ^ (L - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos L), hnζ_pow]⟩
  have hmul_int : (L : ℤ) ^ L.totient * nζ ^ (L - 1) = nΦ * nQ := by
    apply Int.cast_injective (α := ℚ)
    change algebraMap ℤ ℚ ((L : ℤ) ^ L.totient * nζ ^ (L - 1)) = algebraMap ℤ ℚ (nΦ * nQ)
    simp only [map_mul, map_pow, map_natCast, hnζ, hnΦ, hnQ]
    rw [← hLnorm, ← map_pow (Algebra.norm ℚ), ← map_mul (Algebra.norm ℚ),
      ← map_mul (Algebra.norm ℚ)]
    simpa [map_mul, map_pow, map_natCast] using hnorm_eq
  have hnΦ_dvd : nΦ ∣ (L : ℤ) ^ L.totient := by
    obtain ⟨v, hv⟩ := hnζ_u.pow (L - 1)
    refine ⟨nQ * (v⁻¹ : ℤˣ), ?_⟩
    calc (L : ℤ) ^ L.totient = (L : ℤ) ^ L.totient * (v : ℤ) * (v⁻¹ : ℤˣ) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (nΦ * nQ) * (v⁻¹ : ℤˣ) := by rw [hv, hmul_int]
      _ = nΦ * (nQ * (v⁻¹ : ℤˣ)) := mul_assoc _ _ _
  let s : ℤ := (-1 : ℤ) ^ (L.totient * (L.totient - 1) / 2)
  refine ⟨s * nΦ, ?_, ?_⟩
  · rw [hd_eq, hΦ', Int.cast_mul]
    change (s : ℚ) * algebraMap ℤ ℚ nΦ = _
    rw [hnΦ]
    simp [s]
  · rw [map_mul]
    have hsu : IsUnit (algebraMap ℤ (Localization.Away (L : ℤ)) s) :=
      ((isUnit_one.neg).pow _).map _
    have hLu : IsUnit (algebraMap ℤ (Localization.Away (L : ℤ)) ((L : ℤ) ^ L.totient)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ)).pow _
    exact hsu.mul (isUnit_of_dvd_unit (map_dvd _ hnΦ_dvd) hLu)

/-- Trace-dual `ℤ[1/L]`-basis of `CycloBase L`: `CycloBase L` is spanned over `ℤ[1/L]` by
`{1, ζ, ..., ζ^{φ(L)-1}}` with explicit trace-dual elements `e_j* ∈ CycloBase L`. -/
theorem exists_traceDual_basis_cycloBase (L : ℕ) [NeZero L] :
    let d := L.totient
    ∃ dual : Fin d → CycloBase L,
      (∀ i j : Fin d,
        Algebra.trace ℚ (CycloField L)
          (algebraMap (CycloBase L) (CycloField L) (cycloZeta L ^ (i : ℕ) * dual j)) =
          if i = j then 1 else 0) ∧
      (∀ x : CycloBase L, ∃ c : Fin d → Localization.Away (L : ℤ),
        x = ∑ i : Fin d, awayIntToCycloBase L (c i) * cycloZeta L ^ (i : ℕ)) := by
  classical
  let R := Localization.Away (L : ℤ)
  let hζ := IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)
  let ζK := IsCyclotomicExtension.zeta L ℚ (CycloField L)
  have : Module.Finite ℚ (CycloField L) := IsCyclotomicExtension.finiteDimensional {L} ℚ _
  have : Algebra.IsSeparable ℚ (CycloField L) := IsCyclotomicExtension.isSeparable {L} ℚ _
  have hirr : Irreducible (Polynomial.cyclotomic L ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos L)
  let pb := hζ.powerBasis ℚ
  have hdim : pb.dim = L.totient := by
    rw [← PowerBasis.finrank pb, IsCyclotomicExtension.finrank (CycloField L) hirr]
  let e : Fin L.totient ≃ Fin pb.dim := finCongr hdim.symm
  let b : Module.Basis (Fin L.totient) ℚ (CycloField L) := pb.basis.reindex e.symm
  have hb_apply (i : Fin L.totient) : b i = ζK ^ (i : ℕ) := by
    simp [b, e, pb, ζK]
  have hM_int (i j : Fin L.totient) :
      ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ (CycloField L) (b i * b j) := by
    have hint : IsIntegral ℤ (b i * b j) := by
      rw [hb_apply, hb_apply]
      exact ((hζ.isIntegral (NeZero.pos L)).pow _).mul ((hζ.isIntegral (NeZero.pos L)).pow _)
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hint)
  choose Mℤ hMℤ using hM_int
  let M : Matrix (Fin L.totient) (Fin L.totient) R := fun i j ↦ algebraMap ℤ R (Mℤ i j)
  have hdet_M : localizationAwayIntToRat L M.det = Algebra.discr ℚ pb.basis := by
    rw [RingHom.map_det]
    have hmap : (localizationAwayIntToRat L).mapMatrix M = Algebra.traceMatrix ℚ b := by
      ext i j
      change localizationAwayIntToRat L (algebraMap ℤ R (Mℤ i j)) =
        Algebra.trace ℚ (CycloField L) (b i * b j)
      rw [eq_intCast, map_intCast, hMℤ i j]
    rw [hmap]
    change Algebra.discr ℚ b = Algebra.discr ℚ pb.basis
    simpa [b] using Algebra.discr_reindex ℚ pb.basis e.symm
  obtain ⟨dℤ, hdℤ_eq, hdℤ_u⟩ := isUnit_discr_cycloPowerBasis L
  have hM_det_eq : M.det = algebraMap ℤ R dℤ := by
    apply localizationAwayIntToRat_injective L
    rw [hdet_M, ← hdℤ_eq, eq_intCast, map_intCast]
  have hM_det_u : IsUnit M.det := hM_det_eq ▸ hdℤ_u
  let MInv : Matrix (Fin L.totient) (Fin L.totient) R := M⁻¹
  have hMMInv : M * MInv = 1 := Matrix.mul_nonsing_inv M hM_det_u
  let dual : Fin L.totient → CycloBase L := fun j ↦
    ∑ k : Fin L.totient, awayIntToCycloBase L (MInv k j) * cycloZeta L ^ (k : ℕ)
  have hcomp_R (r : R) : algebraMap (CycloBase L) (CycloField L) (awayIntToCycloBase L r) =
      algebraMap ℚ (CycloField L) (localizationAwayIntToRat L r) := by
    have hc : (algebraMap (CycloBase L) (CycloField L)).comp (awayIntToCycloBase L) =
        (algebraMap ℚ (CycloField L)).comp (localizationAwayIntToRat L) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext fun n ↦ ?_)
      change algebraMap (CycloBase L) (CycloField L) (awayIntToCycloBase L (algebraMap ℤ _ n)) =
        algebraMap ℚ (CycloField L) (localizationAwayIntToRat L (algebraMap ℤ _ n))
      rw [eq_intCast, map_intCast, map_intCast, map_intCast, map_intCast]
    exact RingHom.congr_fun hc r
  have hdual_tr (i j : Fin L.totient) :
      Algebra.trace ℚ (CycloField L)
        (algebraMap (CycloBase L) (CycloField L) (cycloZeta L ^ (i : ℕ) * dual j)) =
        if i = j then 1 else 0 := by
    simp only [dual, map_mul, map_pow, algebraMap_cycloZeta, map_sum, hcomp_R, Finset.mul_sum]
    have hsum : ∑ k : Fin L.totient,
        Algebra.trace ℚ (CycloField L)
          (ζK ^ (i : ℕ) * (algebraMap ℚ (CycloField L) (localizationAwayIntToRat L (MInv k j)) *
            ζK ^ (k : ℕ))) =
        localizationAwayIntToRat L ((M * MInv) i j) := by
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
        map_mul (localizationAwayIntToRat L), mul_comm, ← hb_apply i, ← hb_apply k, ← hMℤ i k]
      change _ = localizationAwayIntToRat L (algebraMap ℤ R (Mℤ i k)) *
        localizationAwayIntToRat L (MInv k j)
      rw [eq_intCast, map_intCast]
    rw [hsum, hMMInv, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨dual, hdual_tr, fun x ↦ ?_⟩
  let xK : CycloField L := algebraMap (CycloBase L) (CycloField L) x
  have hx_repr : xK = ∑ i : Fin L.totient, b.repr xK i • b i := (b.sum_repr xK).symm
  have hcoeff_tr (j : Fin L.totient) :
      b.repr xK j = Algebra.trace ℚ (CycloField L)
        (algebraMap (CycloBase L) (CycloField L) (x * dual j)) := by
    rw [map_mul]
    change b.repr xK j =
      Algebra.trace ℚ (CycloField L) (xK * algebraMap (CycloBase L) (CycloField L) (dual j))
    conv_rhs => rw [hx_repr, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single j]
    · have hsmul : (b.repr xK j • b j) * algebraMap (CycloBase L) (CycloField L) (dual j) =
          b.repr xK j • (b j * algebraMap (CycloBase L) (CycloField L) (dual j)) :=
        (LinearMap.mulRight ℚ (algebraMap (CycloBase L) (CycloField L) (dual j))).map_smul _ _
      rw [hsmul, map_smul, smul_eq_mul, hb_apply j]
      change b.repr xK j = b.repr xK j *
        Algebra.trace ℚ (CycloField L)
          (IsCyclotomicExtension.zeta L ℚ (CycloField L) ^ (j : ℕ) *
            algebraMap (CycloBase L) (CycloField L) (dual j))
      rw [← algebraMap_cycloZeta, ← map_pow, ← map_mul, hdual_tr j j,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    · intro i _ hij
      have hsmul : (b.repr xK i • b i) * algebraMap (CycloBase L) (CycloField L) (dual j) =
          b.repr xK i • (b i * algebraMap (CycloBase L) (CycloField L) (dual j)) :=
        (LinearMap.mulRight ℚ (algebraMap (CycloBase L) (CycloField L) (dual j))).map_smul _ _
      rw [hsmul, map_smul, smul_eq_mul, hb_apply i]
      change b.repr xK i *
        Algebra.trace ℚ (CycloField L)
          (IsCyclotomicExtension.zeta L ℚ (CycloField L) ^ (i : ℕ) *
            algebraMap (CycloBase L) (CycloField L) (dual j)) = 0
      rw [← algebraMap_cycloZeta, ← map_pow, ← map_mul, hdual_tr i j,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hcoeff_mem (j : Fin L.totient) : ∃ r : R, localizationAwayIntToRat L r = b.repr xK j := by
    obtain ⟨⟨y, ⟨_, m, rfl⟩⟩, hym⟩ :=
      IsLocalization.surj (Submonoid.powers (L : 𝓞 (CycloField L))) (x * dual j)
    have hy_int : IsIntegral ℤ (algebraMap (𝓞 (CycloField L)) (CycloField L) y) :=
      NumberField.RingOfIntegers.isIntegral_coe y
    have ht_ex : ∃ tℤ : ℤ, (tℤ : ℚ) =
        Algebra.trace ℚ (CycloField L) (algebraMap (𝓞 (CycloField L)) (CycloField L) y) :=
      IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hy_int)
    obtain ⟨tℤ, htℤ⟩ := ht_ex
    have hLpow : (L : ℚ) ^ m * b.repr xK j = (tℤ : ℚ) := by
      have hm := congrArg (algebraMap (CycloBase L) (CycloField L)) hym
      change algebraMap (CycloBase L) (CycloField L)
          (x * dual j * algebraMap (𝓞 (CycloField L)) (CycloBase L) ((L : 𝓞 (CycloField L)) ^ m)) =
        algebraMap (CycloBase L) (CycloField L) (algebraMap (𝓞 (CycloField L)) (CycloBase L) y)
        at hm
      rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 (CycloField L)),
        ← IsScalarTower.algebraMap_apply (𝓞 (CycloField L)), map_pow, map_natCast] at hm
      have hLm_eq : ((L : CycloField L) ^ m) = algebraMap ℚ (CycloField L) ((L : ℚ) ^ m) := by
        simp [map_pow, map_natCast]
      rw [hLm_eq, mul_comm, ← Algebra.smul_def] at hm
      have htr_m := congrArg (Algebra.trace ℚ (CycloField L)) hm
      rw [map_smul, smul_eq_mul] at htr_m
      rw [hcoeff_tr j, htr_m]
      exact htℤ.symm
    let sL : Submonoid.powers (L : ℤ) := ⟨(L : ℤ) ^ m, ⟨m, rfl⟩⟩
    refine ⟨IsLocalization.mk' R tℤ sL, ?_⟩
    have hspec : localizationAwayIntToRat L (IsLocalization.mk' R tℤ sL) *
        ((L : ℚ) ^ m) = (tℤ : ℚ) := by
      have h := congrArg (localizationAwayIntToRat L) (IsLocalization.mk'_spec R tℤ sL)
      rw [map_mul, eq_intCast, eq_intCast, map_intCast, map_intCast] at h
      simpa [sL] using h
    apply mul_right_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L : ℚ) ≠ 0))
    rw [hspec, mul_comm, hLpow]
  choose c hc using hcoeff_mem
  refine ⟨c, IsFractionRing.injective (CycloBase L) (CycloField L) ?_⟩
  change xK = _
  rw [map_sum, hx_repr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, algebraMap_cycloZeta, hcomp_R, hc i, hb_apply i]
  exact Algebra.smul_def (R := ℚ) (A := CycloField L) (b.repr xK i) (ζK ^ (i : ℕ))

/-- For every prime `p ∤ L`, there exists a nonzero prime ideal `𝔭` of `CycloBase L` lying over
`(p)` whose localization `R₀ := Localization.AtPrime 𝔭` is a DVR with uniformizer `p` (i.e.
`Ideal.span {(p : R₀)} = IsLocalRing.maximalIdeal R₀`), fraction field `CycloField L`, and finite
residue field of characteristic `p`. -/
theorem exists_unramified_dvr_over_prime (L : ℕ) [NeZero L] (p : ℕ) [hp : Fact p.Prime]
    (hpL : ¬ p ∣ L) :
    ∃ (𝔭 : Ideal (CycloBase L)) (_ : 𝔭.IsPrime),
      let R₀ := Localization.AtPrime 𝔭
      IsDiscreteValuationRing R₀ ∧
      (∃ _ : Algebra R₀ (CycloField L), IsFractionRing R₀ (CycloField L)) ∧
      Ideal.span {(p : R₀)} = IsLocalRing.maximalIdeal R₀ ∧
      Finite (R₀ ⧸ IsLocalRing.maximalIdeal R₀) ∧
      CharP (R₀ ⧸ IsLocalRing.maximalIdeal R₀) p := by
  let R := Localization.Away (L : ℤ)
  let _ : Algebra R (CycloBase L) := (awayIntToCycloBase L).toAlgebra
  have hpinR : ¬ IsUnit (p : R) := by
    rintro ⟨u, hu⟩
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hm⟩ :=
      IsLocalization.surj (Submonoid.powers (L : ℤ)) ((u⁻¹ : Rˣ) : R)
    have hmul : (p : ℤ) * a = (L : ℤ) ^ m := by
      have h1 : localizationAwayIntToRat L (((u⁻¹ : Rˣ) : R) * (p : R) *
          algebraMap ℤ R ((L : ℤ) ^ m)) =
          localizationAwayIntToRat L (algebraMap ℤ R ((L : ℤ) ^ m)) := by
        rw [← hu, Units.inv_mul, one_mul]
      rw [mul_right_comm, hm, ← map_natCast (algebraMap ℤ R), ← map_mul, eq_intCast, eq_intCast,
        map_intCast, map_intCast] at h1
      have h1' : ((a * (p : ℤ) : ℤ) : ℚ) = (((L : ℤ) ^ m : ℤ) : ℚ) := by simpa using h1
      have h2 := Int.cast_injective (α := ℚ) h1'
      linarith
    have hdvd : (p : ℤ) ∣ (L : ℤ) ^ m := ⟨a, hmul.symm⟩
    have hdvdN : p ∣ L ^ m := Int.ofNat_dvd.mp (by simpa using hdvd)
    exact hpL (hp.out.dvd_of_dvd_pow hdvdN)
  have hp_notUnit_D : ¬ IsUnit (p : CycloBase L) := by
    rintro ⟨u, hu⟩
    obtain ⟨dual, htr, hspan⟩ := exists_traceDual_basis_cycloBase L
    obtain ⟨c, hc⟩ := hspan ((u⁻¹ : (CycloBase L)ˣ) : CycloBase L)
    have h1 : (1 : CycloBase L) =
        ∑ i, awayIntToCycloBase L ((p : R) * c i) * cycloZeta L ^ (i : ℕ) := by
      have hp1 : (p : CycloBase L) * ((u⁻¹ : (CycloBase L)ˣ) : CycloBase L) = 1 := by
        rw [← hu, Units.mul_inv]
      rw [← hp1, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_natCast, mul_assoc]
    have hc0 : (p : R) * c ⟨0, Nat.totient_pos.mpr (NeZero.pos L)⟩ = 1 := by
      apply localizationAwayIntToRat_injective L
      have hcomp_R (r : R) : algebraMap (CycloBase L) (CycloField L) (awayIntToCycloBase L r) =
          algebraMap ℚ (CycloField L) (localizationAwayIntToRat L r) := by
        have h : (algebraMap (CycloBase L) (CycloField L)).comp (awayIntToCycloBase L) =
            (algebraMap ℚ (CycloField L)).comp (localizationAwayIntToRat L) := by
          refine IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext fun n ↦ ?_)
          change algebraMap (CycloBase L) (CycloField L) (awayIntToCycloBase L (algebraMap ℤ _ n)) =
            algebraMap ℚ (CycloField L) (localizationAwayIntToRat L (algebraMap ℤ _ n))
          rw [eq_intCast, map_intCast, map_intCast, map_intCast, map_intCast]
        exact RingHom.congr_fun h r
      have htr1 : Algebra.trace ℚ (CycloField L)
          (algebraMap (CycloBase L) (CycloField L)
            (1 * dual ⟨0, Nat.totient_pos.mpr (NeZero.pos L)⟩)) = 1 := by
        simpa using htr ⟨0, Nat.totient_pos.mpr (NeZero.pos L)⟩
          ⟨0, Nat.totient_pos.mpr (NeZero.pos L)⟩
      conv_lhs at htr1 => rw [h1, Finset.sum_mul, map_sum, map_sum]
      rw [Finset.sum_eq_single ⟨0, Nat.totient_pos.mpr (NeZero.pos L)⟩] at htr1
      · rw [mul_assoc, map_mul, hcomp_R, ← Algebra.smul_def, map_smul, smul_eq_mul,
          htr _ _, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at htr1
        simpa using htr1
      · intro i _ hi0
        rw [mul_assoc, map_mul, hcomp_R, ← Algebra.smul_def, map_smul, smul_eq_mul,
          htr i _, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact hpinR (isUnit_iff_exists_inv.mpr ⟨c ⟨0, Nat.totient_pos.mpr (NeZero.pos L)⟩, hc0⟩)
  obtain ⟨𝔭, h𝔭max, hp𝔭⟩ :=
    Ideal.exists_le_maximal (Ideal.span {(p : CycloBase L)})
      (Ideal.span_singleton_ne_top hp_notUnit_D)
  have : 𝔭.IsMaximal := h𝔭max
  have : 𝔭.IsPrime := h𝔭max.isPrime
  have hp_mem : (p : CycloBase L) ∈ 𝔭 := hp𝔭 (Ideal.subset_span rfl)
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem
    have h0 := congrArg (algebraMap (CycloBase L) (CycloField L)) hp_mem
    rw [map_natCast, map_zero] at h0
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) h0
  let R₀ := Localization.AtPrime 𝔭
  have hle_nzd : 𝔭.primeCompl ≤ nonZeroDivisors (CycloBase L) :=
    fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun hx0 ↦ hx (hx0 ▸ 𝔭.zero_mem)
  have : IsDomain R₀ := IsLocalization.isDomain_localization hle_nzd
  have hDVR : IsDiscreteValuationRing R₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (CycloBase L) h𝔭_ne_bot R₀
  let φ₀ : R₀ →+* CycloField L :=
    IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap (CycloBase L) (CycloField L))
      fun s ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
        s.2 ((IsFractionRing.injective (CycloBase L) (CycloField L) (by simpa using h0)) ▸
          𝔭.zero_mem)
  have hFrac : ∃ _ : Algebra R₀ (CycloField L), IsFractionRing R₀ (CycloField L) := by
    let _ : Algebra R₀ (CycloField L) := φ₀.toAlgebra
    have : IsScalarTower (CycloBase L) R₀ (CycloField L) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq _ x).symm
    refine ⟨inferInstance, ?_⟩
    exact {
      map_units := fun ⟨y, hy⟩ ↦ by
        refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
        obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj 𝔭.primeCompl y
        have ha0 : algebraMap (CycloBase L) (CycloField L) a = 0 := by
          have := congrArg (algebraMap R₀ (CycloField L)) has
          rw [map_mul, h0, zero_mul, ← IsScalarTower.algebraMap_apply (CycloBase L)] at this
          exact this.symm
        have ha : a = 0 :=
          IsFractionRing.injective (CycloBase L) (CycloField L) (by simpa using ha0)
        have hy0 : y = 0 :=
          (IsLocalization.map_units R₀ s).mul_right_cancel (by simpa [ha] using has)
        exact mem_nonZeroDivisors_iff_ne_zero.mp hy hy0
      surj := fun z ↦ by
        obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (CycloBase L)) z
        have hs : algebraMap (CycloBase L) R₀ s.1 ∈ nonZeroDivisors R₀ :=
          mem_nonZeroDivisors_of_ne_zero fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp s.2
            (IsLocalization.injective R₀ hle_nzd (by rw [h0, map_zero]))
        refine ⟨(algebraMap (CycloBase L) R₀ a, ⟨_, hs⟩), ?_⟩
        simpa only [← IsScalarTower.algebraMap_apply (CycloBase L) R₀ (CycloField L)] using has
      exists_of_eq := fun {x y} hxy ↦ by
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul]
        obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj 𝔭.primeCompl x
        obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj 𝔭.primeCompl y
        have hK : algebraMap (CycloBase L) (CycloField L) (a * t.1) =
            algebraMap (CycloBase L) (CycloField L) (b * s.1) := by
          have hx := congrArg (algebraMap R₀ (CycloField L)) has
          have hy := congrArg (algebraMap R₀ (CycloField L)) hbt
          simp only [map_mul, ← IsScalarTower.algebraMap_apply (CycloBase L)] at hx hy ⊢
          rw [← hx, ← hy, hxy]
          ring
        have hD := congrArg (algebraMap (CycloBase L) R₀)
          (IsFractionRing.injective (CycloBase L) (CycloField L) hK)
        rw [map_mul, map_mul] at hD
        have has' : algebraMap (CycloBase L) R₀ a = x * algebraMap (CycloBase L) R₀ s.1 := has.symm
        have hbt' : algebraMap (CycloBase L) R₀ b = y * algebraMap (CycloBase L) R₀ t.1 := hbt.symm
        rw [has', hbt'] at hD
        exact ((IsLocalization.map_units R₀ s).mul (IsLocalization.map_units R₀ t)).mul_right_cancel
          (by linear_combination hD) }
  let zmodToQuot : ZMod p →+* CycloBase L ⧸ Ideal.span {(p : CycloBase L)} :=
    (Ideal.Quotient.lift (Ideal.span {(p : ℤ)})
      ((Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)})).comp (Int.castRingHom (CycloBase L)))
      (fun a ha ↦ by
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨k, rfl⟩ := ha
        change Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)})
          (((p : ℤ) * k : ℤ) : CycloBase L) = 0
        rw [Int.cast_mul, Int.cast_natCast, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
        exact ⟨(k : CycloBase L), rfl⟩)).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have hzmodToQuot_int (n : ℤ) : zmodToQuot (n : ZMod p) =
      Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)}) (n : CycloBase L) := by
    have heq : (Int.quotientSpanNatEquivZMod p).symm (n : ZMod p) =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) n := by
      apply (Int.quotientSpanNatEquivZMod p).injective
      rw [RingEquiv.apply_symm_apply]
      change (n : ZMod p) = (Int.quotientSpanNatEquivZMod p) (Ideal.Quotient.mk _ n)
      simp
    simp only [zmodToQuot, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, heq, Ideal.Quotient.lift_mk]
    rfl
  let ψ : (ZMod p)[X] →+* CycloBase L ⧸ Ideal.span {(p : CycloBase L)} :=
    Polynomial.eval₂RingHom zmodToQuot (Ideal.Quotient.mk _ (cycloZeta L))
  have hR_surj (r : R) : ∃ z : ZMod p,
      Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)}) (awayIntToCycloBase L r) =
        ψ (Polynomial.C z) := by
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ham⟩ := IsLocalization.surj (Submonoid.powers (L : ℤ)) r
    have hLp : ((L : ZMod p) ^ m) ≠ 0 :=
      pow_ne_zero m (by rwa [Ne, ZMod.natCast_eq_zero_iff])
    let z : ZMod p := (a : ZMod p) * ((L : ZMod p) ^ m)⁻¹
    refine ⟨z, ?_⟩
    have hmul_z : z * (L : ZMod p) ^ m = (a : ZMod p) := by
      simp [z, mul_assoc, inv_mul_cancel₀ hLp]
    have hLu : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)})
        (awayIntToCycloBase L (algebraMap ℤ R ((L : ℤ) ^ m)))) := by
      have : IsUnit (algebraMap ℤ R ((L : ℤ) ^ m)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)).pow _
      exact (this.map (awayIntToCycloBase L)).map _
    apply hLu.mul_right_cancel
    rw [← map_mul, ← map_mul, ham]
    have hpsi_int (n : ℤ) : ψ (Polynomial.C (n : ZMod p)) =
        Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)}) (n : CycloBase L) := by
      simp [ψ]
    have hLm : Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)})
        (awayIntToCycloBase L (algebraMap ℤ R ((L : ℤ) ^ m))) =
        ψ (Polynomial.C ((L : ZMod p) ^ m)) := by
      have h1 : awayIntToCycloBase L (algebraMap ℤ R ((L : ℤ) ^ m)) =
          (((L : ℤ) ^ m : ℤ) : CycloBase L) := by
        rw [eq_intCast, map_intCast]
      rw [h1, ← hpsi_int ((L : ℤ) ^ m)]
      simp
    rw [hLm, ← map_mul, ← Polynomial.C_mul, hmul_z, hpsi_int a]
    rw [eq_intCast, map_intCast]
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨_, _, hspan⟩ := exists_traceDual_basis_cycloBase L
    obtain ⟨c, rfl⟩ := hspan x
    choose z hz using fun i ↦ hR_surj (c i)
    refine ⟨∑ i : Fin L.totient, Polynomial.C (z i) * Polynomial.X ^ (i : ℕ), ?_⟩
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, ← hz i]
    simp [ψ]
  have hred : IsReduced (CycloBase L ⧸ Ideal.span {(p : CycloBase L)}) := by
    have hψ_cyc : ψ (Polynomial.cyclotomic L (ZMod p)) = 0 := by
      have hΦ0 : Polynomial.aeval (cycloZeta L) (Polynomial.cyclotomic L ℤ) = 0 := by
        apply IsFractionRing.injective (CycloBase L) (CycloField L)
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hζ := IsCyclotomicExtension.zeta_spec L ℚ (CycloField L)
        have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos L)
        have hmin := (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
        have h1 := Polynomial.aeval_map_algebraMap ℚ (IsCyclotomicExtension.zeta L ℚ (CycloField L))
          (Polynomial.cyclotomic L ℤ)
        rw [Polynomial.map_cyclotomic, ← hmin, minpoly.aeval] at h1
        have hcompZ : (algebraMap (CycloBase L) (CycloField L)).comp (algebraMap ℤ (CycloBase L)) =
            algebraMap ℤ (CycloField L) := RingHom.ext fun n ↦ by simp
        rw [hcompZ, algebraMap_cycloZeta]
        simpa [Polynomial.aeval_def] using h1.symm
      have hmap : Polynomial.cyclotomic L (ZMod p) =
          (Polynomial.cyclotomic L ℤ).map (Int.castRingHom (ZMod p)) :=
        (Polynomial.map_cyclotomic L (Int.castRingHom (ZMod p))).symm
      rw [hmap]
      have hcomp : ψ.comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
          (Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)})).comp
            (Polynomial.aeval (cycloZeta L)).toRingHom := by
        refine Polynomial.ringHom_ext (fun n ↦ ?_) ?_
        · simp [ψ]
        · simp [ψ]
      have h2 := RingHom.congr_fun hcomp (Polynomial.cyclotomic L ℤ)
      simpa [hΦ0] using h2
    have hsep : (Polynomial.cyclotomic L (ZMod p)).Separable := by
      have hXsep : (Polynomial.X ^ L - 1 : (ZMod p)[X]).Separable := by
        rw [show (1 : (ZMod p)[X]) = Polynomial.C 1 from rfl]
        exact Polynomial.separable_X_pow_sub_C 1
          (by rwa [Ne, ZMod.natCast_eq_zero_iff]) one_ne_zero
      exact hXsep.of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one L (ZMod p))
    have hsq : Squarefree (Polynomial.cyclotomic L (ZMod p)) := hsep.squarefree
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (RingHom.ker ψ)
    have hgdvd : g ∣ Polynomial.cyclotomic L (ZMod p) := by
      rw [← Ideal.mem_span_singleton]
      change Polynomial.cyclotomic L (ZMod p) ∈ Submodule.span (ZMod p)[X] {g}
      rw [← hg]
      exact hψ_cyc
    have hgsq : Squarefree g := hsq.squarefree_of_dvd hgdvd
    have hg0 : g ≠ 0 := hgsq.ne_zero
    refine ⟨fun x ⟨n, hxn⟩ ↦ ?_⟩
    obtain ⟨f, rfl⟩ := hψ_surj x
    have hgfn : g ∣ f ^ n := by
      rw [← Ideal.mem_span_singleton]
      change f ^ n ∈ Submodule.span (ZMod p)[X] {g}
      rw [← hg, RingHom.mem_ker, map_pow, hxn]
    have hgf : g ∣ f := by
      classical
      by_cases hf0 : f = 0
      · simp [hf0]
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg0 hf0]
      rw [Multiset.le_iff_count]
      intro q
      by_cases hqg : q ∈ UniqueFactorizationMonoid.normalizedFactors g
      · have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqg
        have hcount_g : Multiset.count q (UniqueFactorizationMonoid.normalizedFactors g) = 1 := by
          have h1 : 1 ≤ Multiset.count q (UniqueFactorizationMonoid.normalizedFactors g) :=
            Multiset.one_le_count_iff_mem.mpr hqg
          by_contra hne
          have h2 : 2 ≤ Multiset.count q (UniqueFactorizationMonoid.normalizedFactors g) := by omega
          have hle2 : ({q, q} : Multiset (ZMod p)[X]) ≤
              UniqueFactorizationMonoid.normalizedFactors g := by
            rw [Multiset.le_iff_count]
            intro r
            by_cases hrq : r = q
            · subst hrq; simpa using h2
            · simp [hrq]
          have hqq_dvd_prod : q * q ∣ (UniqueFactorizationMonoid.normalizedFactors g).prod := by
            have := Multiset.prod_dvd_prod_of_le hle2
            simpa using this
          have hqq_dvd_g : q * q ∣ g :=
            hqq_dvd_prod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hg0).dvd
          exact hqp.not_isUnit (hgsq q hqq_dvd_g)
        have hq_dvd_fn : q ∣ f ^ n :=
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqg).trans hgfn
        have hq_dvd_f : q ∣ f := hqp.dvd_of_dvd_pow hq_dvd_fn
        have hq_mem_f : q ∈ UniqueFactorizationMonoid.normalizedFactors f := by
          obtain ⟨r, hr, hqr⟩ :=
            UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
              hf0 hqp.irreducible hq_dvd_f
          have hnorm_q : normalize q = q :=
            UniqueFactorizationMonoid.normalize_normalized_factor q hqg
          have hnorm_r : normalize r = r :=
            UniqueFactorizationMonoid.normalize_normalized_factor r hr
          rwa [hqr.eq_of_normalized hnorm_q hnorm_r]
        rw [hcount_g]
        exact Multiset.one_le_count_iff_mem.mpr hq_mem_f
      · rw [Multiset.count_eq_zero_of_notMem hqg]
        exact Nat.zero_le _
    have hfker : f ∈ RingHom.ker ψ := by
      rw [hg]
      exact Ideal.mem_span_singleton.mpr hgf
    exact RingHom.mem_ker.mp hfker
  have hfin_quot : Finite (CycloBase L ⧸ Ideal.span {(p : CycloBase L)}) := by
    have hcard_le : ∀ x : CycloBase L ⧸ Ideal.span {(p : CycloBase L)},
        ∃ c : Fin L.totient → ZMod p,
          x = ∑ i : Fin L.totient,
            ψ (Polynomial.C (c i)) * (Ideal.Quotient.mk _ (cycloZeta L)) ^ (i : ℕ) := by
      intro q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨_, _, hspan⟩ := exists_traceDual_basis_cycloBase L
      obtain ⟨c, rfl⟩ := hspan x
      choose z hz using fun i ↦ hR_surj (c i)
      refine ⟨z, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, ← hz i]
    exact Finite.of_surjective
      (fun c : Fin L.totient → ZMod p ↦
        ∑ i : Fin L.totient,
          ψ (Polynomial.C (c i)) * (Ideal.Quotient.mk _ (cycloZeta L)) ^ (i : ℕ))
      fun x ↦ let ⟨c, hc⟩ := hcard_le x; ⟨c, hc.symm⟩
  have hp_unif : Ideal.span {(p : R₀)} = IsLocalRing.maximalIdeal R₀ := by
    have : IsDiscreteValuationRing R₀ := hDVR
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R₀
    have hmax : IsLocalRing.maximalIdeal R₀ = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
    have hp_mem_max : (p : R₀) ∈ IsLocalRing.maximalIdeal R₀ := by
      rw [← map_natCast (algebraMap (CycloBase L) R₀),
        IsLocalization.AtPrime.to_map_mem_maximal_iff (I := 𝔭) (S := R₀) (p : CycloBase L)]
      exact hp_mem
    have hp_ne0 : (p : R₀) ≠ 0 := by
      intro h0
      have := congrArg φ₀ h0
      rw [map_natCast, map_zero] at this
      exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) this
    obtain ⟨e, u, hpu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp_ne0 hϖ
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [pow_zero, mul_one] at hpu
      have hu_p : IsUnit (p : R₀) := hpu ▸ u.isUnit
      exact (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hp_mem_max hu_p)
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj 𝔭.primeCompl ϖ
    have hϖe : (p : R₀) ∣ ϖ ^ e :=
      ⟨(u⁻¹ : R₀ˣ), by rw [hpu, mul_right_comm, Units.mul_inv, one_mul]⟩
    obtain ⟨b, hb⟩ := hϖe
    obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj 𝔭.primeCompl b
    have heq_R0 : algebraMap (CycloBase L) R₀ (a ^ e * t.1) =
        algebraMap (CycloBase L) R₀ ((p : CycloBase L) * c * s.1 ^ e) := by
      simp only [map_mul, map_pow, map_natCast]
      have h1 :
          algebraMap (CycloBase L) R₀ a ^ e = ϖ ^ e * algebraMap (CycloBase L) R₀ s.1 ^ e := by
        rw [← mul_pow, has]
      rw [h1, mul_right_comm, hb, mul_assoc (p : R₀), hct]
    have heq_D : a ^ e * t.1 = (p : CycloBase L) * c * s.1 ^ e :=
      IsLocalization.injective R₀ hle_nzd heq_R0
    have hat_pow : Ideal.Quotient.mk (Ideal.span {(p : CycloBase L)}) (a * t.1) ^ e = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨c * s.1 ^ e * t.1 ^ (e - 1), ?_⟩
      calc (a * t.1) ^ e = a ^ e * t.1 * t.1 ^ (e - 1) := by
            rw [mul_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero he0)]
        _ = (p : CycloBase L) * c * s.1 ^ e * t.1 ^ (e - 1) := by rw [heq_D]
        _ = (p : CycloBase L) * (c * s.1 ^ e * t.1 ^ (e - 1)) := by ring
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (hred.eq_zero _ ⟨e, hat_pow⟩))
    have hsu : IsUnit (algebraMap (CycloBase L) R₀ s.1) := IsLocalization.map_units R₀ s
    have htu : IsUnit (algebraMap (CycloBase L) R₀ t.1) := IsLocalization.map_units R₀ t
    obtain ⟨us, hus⟩ := hsu
    obtain ⟨ut, hut⟩ := htu
    have hp_dvd_ϖ : (p : R₀) ∣ ϖ := by
      refine ⟨algebraMap (CycloBase L) R₀ w * ((us⁻¹ : R₀ˣ) : R₀) * ((ut⁻¹ : R₀ˣ) : R₀), ?_⟩
      have hwR := congrArg (algebraMap (CycloBase L) R₀) hw
      rw [map_mul, map_mul, map_natCast, ← has] at hwR
      apply (us.isUnit.mul ut.isUnit).mul_right_cancel
      have hs1 : ((us⁻¹ : R₀ˣ) : R₀) * algebraMap (CycloBase L) R₀ s.1 = 1 := by
        rw [← hus]; exact Units.inv_mul us
      have ht1 : ((ut⁻¹ : R₀ˣ) : R₀) * algebraMap (CycloBase L) R₀ t.1 = 1 := by
        rw [← hut]; exact Units.inv_mul ut
      calc ϖ * (us * ut)
            = ϖ * (algebraMap (CycloBase L) R₀ s.1 * algebraMap (CycloBase L) R₀ t.1) := by
                rw [hus, hut]
        _ = (p : R₀) * algebraMap (CycloBase L) R₀ w := by rw [← mul_assoc, hwR]
        _ = (p : R₀) * algebraMap (CycloBase L) R₀ w *
              (((us⁻¹ : R₀ˣ) : R₀) * algebraMap (CycloBase L) R₀ s.1) *
              (((ut⁻¹ : R₀ˣ) : R₀) * algebraMap (CycloBase L) R₀ t.1) := by
            rw [hs1, ht1, mul_one, mul_one]
        _ = (p : R₀) * (algebraMap (CycloBase L) R₀ w * ((us⁻¹ : R₀ˣ) : R₀) * ((ut⁻¹ : R₀ˣ) : R₀)) *
              (us * ut) := by rw [hus, hut]; ring
    exact le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_max)) (by
      rw [hmax]
      exact Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hp_dvd_ϖ)))
  have hres_fin : Finite (R₀ ⧸ IsLocalRing.maximalIdeal R₀) := by
    have hsurj : Function.Surjective (Ideal.Quotient.factor hp𝔭) :=
      Ideal.Quotient.factor_surjective hp𝔭
    have : Finite (CycloBase L ⧸ 𝔭) := Finite.of_surjective _ hsurj
    exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔭 R₀).toEquiv
  have hres_charP : CharP (R₀ ⧸ IsLocalRing.maximalIdeal R₀) p := by
    let _ : Field (R₀ ⧸ IsLocalRing.maximalIdeal R₀) :=
      Ideal.Quotient.field (IsLocalRing.maximalIdeal R₀)
    have hp0 : ((p : ℕ) : R₀ ⧸ IsLocalRing.maximalIdeal R₀) = 0 := by
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀) (p : R₀) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hp_unif]
      exact Ideal.subset_span rfl
    refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
    by_contra hndvd
    have hcop : IsCoprime (p : ℤ) (n : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by
        simpa using (hp.out.coprime_iff_not_dvd.mpr hndvd))
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (1 : R₀ ⧸ IsLocalRing.maximalIdeal R₀) = 0 := by
      have hcast := congrArg (Int.cast : ℤ → R₀ ⧸ IsLocalRing.maximalIdeal R₀) huv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, hp0, hn,
        mul_zero, add_zero] at hcast
      exact hcast.symm
    exact one_ne_zero h1
  exact ⟨𝔭, inferInstance, hDVR, hFrac, hp_unif, hres_fin, hres_charP⟩

end CyclotomicBaseRing

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
