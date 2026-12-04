module

public import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Fractional Ideal Powers, Inverse Differents, and Serre's Trace Valuation Formula

This module develops fractional ideal powers and inverse differents in discrete valuation rings,
the valuation of the different ideal as the multiplicity of the maximal ideal, its divisibility and
ramification-index lower bounds, and Serre's floor formula for the field trace of fractional ideal
powers together with its specializations when $v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$.

## Main declarations

- `IsDiscreteValuationRing.maximalIdeal_pow_le_maximalIdeal_pow_iff`: order reversal
  $\mathfrak{p}_B^m \le \mathfrak{p}_B^n \iff n \le m$ for maximal ideal powers in a discrete
  valuation ring.
- `IsDiscreteValuationRing.differentValuation`,
  `IsDiscreteValuationRing.differentValuation_self`,
  `IsDiscreteValuationRing.pow_dvd_differentIdeal_iff_le_differentValuation`,
  `IsDiscreteValuationRing.ramificationIdx_sub_one_le_differentValuation`,
  `IsDiscreteValuationRing.differentIdeal_eq_maximalIdeal_pow`: the valuation
  $v_B(\mathfrak{D}_{B/A}) \in \mathbb{N}$ of the different ideal, Dedekind's lower bound, and the
  factorization $\mathfrak{D}_{B/A} = \mathfrak{p}_B^{v_B(\mathfrak{D}_{B/A})}$.
- `FractionalIdeal.spanSingleton_zpow`, `FractionalIdeal.maximalIdeal_zpow_eq_spanSingleton`,
  `FractionalIdeal.maximalIdeal_ne_zero`,
  `FractionalIdeal.maximalIdeal_zpow_le_maximalIdeal_zpow_iff`,
  `FractionalIdeal.spanSingleton_algebraMap_zpow_eq_maximalIdeal_zpow`,
  `FractionalIdeal.inv_mul_mem_maximalIdeal_zpow_iff`: integer-exponent fractional ideal powers and
  uniformizer valuation shifts in discrete valuation rings.
- `FractionalIdeal.inverseDifferent`, `FractionalIdeal.mem_inverseDifferent_iff`,
  `FractionalIdeal.coe_inverseDifferent`,
  `FractionalIdeal.inverseDifferent_eq_maximalIdeal_zpow`: the inverse different
  $\mathfrak{D}_{B/A}^{-1}$ as the trace dual of $1$ and its factorization
  $\mathfrak{D}_{B/A}^{-1} = \mathfrak{p}_B^{-v_B(\mathfrak{D}_{B/A})}$.
- `FractionalIdeal.trace_maximalIdeal_zpow_le_iff`,
  `FractionalIdeal.map_trace_maximalIdeal_zpow`, `FractionalIdeal.map_trace_one`,
  `FractionalIdeal.map_trace_maximalIdeal_zpow_one_sub`,
  `FractionalIdeal.map_trace_maximalIdeal_zpow_two_sub`: Serre's trace valuation formula
  $\mathrm{Tr}_{L/K}(\mathfrak{p}_B^{-d+i}) = \mathfrak{p}_A^{\lfloor i / e \rfloor}$ and its
  specializations when $v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$.
-/

public section

open scoped nonZeroDivisors

namespace IsDiscreteValuationRing

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- In a discrete valuation ring $B$, $\mathfrak{p}_B^m \le \mathfrak{p}_B^n$ if and only if
$n \le m$. -/
@[simp]
theorem maximalIdeal_pow_le_maximalIdeal_pow_iff {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] (m n : ℕ) :
    IsLocalRing.maximalIdeal B ^ m ≤ IsLocalRing.maximalIdeal B ^ n ↔ n ≤ m := by
  rw [← idealOrderIsoENat_symm_apply_coe B m, ← idealOrderIsoENat_symm_apply_coe B n,
    (idealOrderIsoENat B).symm.le_iff_le]
  exact ENat.natCast_le_natCast

/-- The valuation $v_B(\mathfrak{D}_{B/A}) \in \mathbb{N}$ of the different ideal
$\mathfrak{D}_{B/A}$ in a discrete valuation ring $B$, defined as the multiplicity of
$\mathfrak{p}_B$ in $\mathfrak{D}_{B/A}$. -/
noncomputable def differentValuation (A B : Type*) [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B] : ℕ :=
  multiplicity (IsLocalRing.maximalIdeal B) (differentIdeal A B)

/-- Unfolding characterization of `differentValuation` as the multiplicity of $\mathfrak{p}_B$ in
$\mathfrak{D}_{B/A}$. -/
theorem differentValuation_def (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B] :
    differentValuation A B = multiplicity (IsLocalRing.maximalIdeal B) (differentIdeal A B) :=
  (rfl)

/-- For the identity extension $B/B$ of a discrete valuation ring $B$,
$v_B(\mathfrak{D}_{B/B}) = 0$. -/
@[simp]
theorem differentValuation_self (B : Type*) [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] : differentValuation B B = 0 := by
  rw [differentValuation_def, TauCeti.differentIdeal_self, Ideal.multiplicity_top_right]

/-- In a finite separable extension of Dedekind domains where $B$ is a discrete valuation ring,
$\mathfrak{p}_B^n$ divides $\mathfrak{D}_{B/A}$ if and only if $n \le v_B(\mathfrak{D}_{B/A})$. -/
@[simp]
theorem pow_dvd_differentIdeal_iff_le_differentValuation (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [IsDedekindDomain A] [IsDomain B] [IsDiscreteValuationRing B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)] {n : ℕ} :
    IsLocalRing.maximalIdeal B ^ n ∣ differentIdeal A B ↔ n ≤ differentValuation A B :=
  TauCeti.pow_dvd_differentIdeal_iff_le_multiplicity A
    (IsLocalRing.maximalIdeal.isMaximal B).ne_top

/-- Dedekind's lower bound on the different valuation: $e(\mathfrak{p}_B / A) - 1 \le
v_B(\mathfrak{D}_{B/A})$. -/
theorem ramificationIdx_sub_one_le_differentValuation (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [IsDedekindDomain A] [IsDomain B] [IsDiscreteValuationRing B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)] :
    (IsLocalRing.maximalIdeal B).ramificationIdx A - 1 ≤ differentValuation A B :=
  TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal A (IsLocalRing.maximalIdeal B)

/-- In a discrete valuation ring $B$ that is the integral closure of an integrally closed domain $A$
in a finite separable extension $L/K$, $\mathfrak{D}_{B/A} =
\mathfrak{p}_B^{v_B(\mathfrak{D}_{B/A})}$. -/
theorem differentIdeal_eq_maximalIdeal_pow (A K L B : Type*) [CommRing A] [Field K] [Field L]
    [CommRing B] [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsFractionRing A K] [IsIntegralClosure B A L] [IsFractionRing B L]
    [IsIntegrallyClosed A] [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B] :
    differentIdeal A B = IsLocalRing.maximalIdeal B ^ differentValuation A B := by
  have hne : differentIdeal A B ≠ ⊥ := by
    rw [ne_eq, ← FractionalIdeal.coeIdeal_inj (K := L), coeIdeal_differentIdeal A K L B,
      FractionalIdeal.coeIdeal_bot, inv_eq_zero]
    exact FractionalIdeal.dual_ne_zero A K one_ne_zero
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal B inferInstance (differentIdeal A B) hne
  have hnot_unit : ¬ IsUnit (IsLocalRing.maximalIdeal B) :=
    mt Ideal.isUnit_iff.mp (IsLocalRing.maximalIdeal.isMaximal B).ne_top
  rw [differentValuation_def, hn,
    multiplicity_pow_self (not_a_field B) hnot_unit n]

end IsDiscreteValuationRing

namespace FractionalIdeal

/-- Over a Dedekind domain $R$ with fraction field $K$, the principal fractional ideal generated by
$x^n$ equals $(R x)^n$ for all $x \in K$ and $n \in \mathbb{Z}$. -/
theorem spanSingleton_zpow {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : K) (n : ℤ) :
    spanSingleton R⁰ (x ^ n) = (spanSingleton R⁰ x) ^ n :=
  map_zpow₀ (spanSingleton R⁰) x n

/-- For an irreducible uniformizer $\varpi \in B$ of a discrete valuation ring $B$ with fraction
field $L$ and $n \in \mathbb{Z}$, $\mathfrak{p}_B^n = B \varpi^n$. -/
theorem maximalIdeal_zpow_eq_spanSingleton {B L : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Field L] [Algebra B L] [IsFractionRing B L] {ϖ : B}
    (hϖ : Irreducible ϖ) (n : ℤ) :
    (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ n =
      spanSingleton B⁰ ((algebraMap B L ϖ) ^ n) := by
  rw [hϖ.maximalIdeal_eq, coeIdeal_span_singleton, map_zpow₀]

/-- In a discrete valuation ring $B$ with fraction field $L$, the maximal ideal $\mathfrak{p}_B$ is
nonzero as a fractional ideal. -/
theorem maximalIdeal_ne_zero (L B : Type*) [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Field L] [Algebra B L] [IsFractionRing B L] :
    (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  rw [hϖ.maximalIdeal_eq, coeIdeal_span_singleton, ne_eq, spanSingleton_eq_zero_iff,
    ← (algebraMap B L).map_zero, (IsFractionRing.injective B L).eq_iff]
  exact hϖ.ne_zero

/-- For fractional ideal powers in a discrete valuation ring $B$,
$\mathfrak{p}_B^m \le \mathfrak{p}_B^n$ if and only if $n \le m$. -/
@[simp]
theorem maximalIdeal_zpow_le_maximalIdeal_zpow_iff {B L : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Field L] [Algebra B L] [IsFractionRing B L] (m n : ℤ) :
    (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ m ≤
      (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ n ↔ n ≤ m := by
  have h0 := maximalIdeal_ne_zero L B
  set k : ℕ := m.natAbs + n.natAbs
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m + (k : ℤ) by omega)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + (k : ℤ) by omega)
  have hmul : (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ m ≤
      (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ n ↔
      (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ (m + (k : ℤ)) ≤
        (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ (n + (k : ℤ)) := by
    rw [zpow_add₀ h0, zpow_add₀ h0]
    refine ⟨fun h ↦ mul_le_mul_left h _, fun h ↦ ?_⟩
    have h1 := mul_le_mul_left h ((IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ (-(k : ℤ)))
    rwa [mul_assoc, mul_assoc, ← zpow_add₀ h0, add_neg_cancel, zpow_zero, mul_one, mul_one] at h1
  rw [hmul, ha, hb, zpow_natCast, zpow_natCast, ← coeIdeal_pow, ← coeIdeal_pow,
    coeIdeal_le_coeIdeal, IsDiscreteValuationRing.maximalIdeal_pow_le_maximalIdeal_pow_iff]
  omega

/-- For an irreducible uniformizer $\pi \in A$ in an extension of discrete valuation rings $B/A$
with $\mathfrak{p}_A B = \mathfrak{p}_B^e$, $B \pi^n = \mathfrak{p}_B^{n e}$ for all
$n \in \mathbb{Z}$. -/
theorem spanSingleton_algebraMap_zpow_eq_maximalIdeal_zpow {A B L : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Field L] [Algebra A L] [Algebra B L] [IsScalarTower A B L]
    [IsDomain A] [IsDiscreteValuationRing A] [IsDomain B] [IsDiscreteValuationRing B]
    [IsFractionRing B L] {π : A} (hπ : Irreducible π) {e : ℕ}
    (hram : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ^ e)
    (n : ℤ) :
    spanSingleton B⁰ ((algebraMap A L π) ^ n) =
      (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ (n * (e : ℤ)) := by
  have h1 : spanSingleton B⁰ (algebraMap A L π) =
      (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ (e : ℤ) := by
    rw [IsScalarTower.algebraMap_apply A B L π, ← coeIdeal_span_singleton,
      ← Set.image_singleton, ← Ideal.map_span, ← hπ.maximalIdeal_eq, hram, coeIdeal_pow,
      zpow_natCast]
  rw [map_zpow₀, h1, ← zpow_mul, mul_comm]

/-- For an irreducible uniformizer $\pi \in A$ in an extension of discrete valuation rings $B/A$
with $\mathfrak{p}_A B = \mathfrak{p}_B^e$, $\pi^{-1} x \in \mathfrak{p}_B^{n - e}$ if and only if
$x \in \mathfrak{p}_B^n$. -/
theorem inv_mul_mem_maximalIdeal_zpow_iff (A M B : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field M] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra B M] [Algebra A B] [Algebra A M] [IsScalarTower A B M] [IsFractionRing B M]
    {e : ℕ}
    (hram : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ^ e)
    {π : A} (hπ : Irreducible π) (n : ℤ) (x : M) :
    (algebraMap A M π)⁻¹ * x ∈ (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ M) ^ (n - (e : ℤ)) ↔
      x ∈ (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ M) ^ n := by
  have h0 := maximalIdeal_ne_zero M B
  have hspan := spanSingleton_algebraMap_zpow_eq_maximalIdeal_zpow (L := M) hπ hram 1
  rw [zpow_one, one_mul] at hspan
  have hspan_inv := spanSingleton_algebraMap_zpow_eq_maximalIdeal_zpow (L := M) hπ hram (-1)
  rw [zpow_neg_one, neg_one_mul] at hspan_inv
  have hπM : algebraMap A M π ≠ 0 := by
    rw [ne_eq, ← spanSingleton_eq_zero_iff (S := B⁰), hspan]
    exact zpow_ne_zero _ h0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := mul_mem_mul (mem_spanSingleton_self B⁰ (algebraMap A M π)) h
    rwa [mul_inv_cancel_left₀ hπM, hspan, ← zpow_add₀ h0, add_sub_cancel] at hmul
  · have hmul := mul_mem_mul (mem_spanSingleton_self B⁰ (algebraMap A M π)⁻¹) h
    rwa [hspan_inv, ← zpow_add₀ h0, neg_add_eq_sub] at hmul

section InverseDifferent

variable (A K L B : Type*) [CommRing A] [Field K] [Field L] [CommRing B]
  [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [Algebra A B] [IsScalarTower A B L] [IsDomain A] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [IsFractionRing A K] [IsIntegralClosure B A L] [IsFractionRing B L]
  [IsIntegrallyClosed A] [IsDomain B]

/-- The inverse different $\mathfrak{D}_{B/A}^{-1}$ as the trace dual of the unit fractional ideal
$1 = B$ in $L$. -/
noncomputable def inverseDifferent : FractionalIdeal B⁰ L :=
  FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)

/-- Unfolding characterization of `inverseDifferent` as `FractionalIdeal.dual A K 1`. -/
theorem inverseDifferent_def :
    inverseDifferent A K L B = FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) :=
  (rfl)

variable {A K L B} in
/-- Coercion of `inverseDifferent A K L B` to a $B$-submodule of $L$ agrees with
`Submodule.traceDual A K 1`. -/
@[simp]
theorem coe_inverseDifferent :
    (↑(inverseDifferent A K L B) : Submodule B L) = Submodule.traceDual A K (1 : Submodule B L) :=
  TauCeti.FractionalIdeal.coe_dual_one_of_isDomain

variable {A K L B} in
/-- Trace duality characterization of membership in `inverseDifferent A K L B`:
$x \in \mathfrak{D}_{B/A}^{-1}$ if and only if $\mathrm{Tr}_{L/K}(x b) \in A$ for all $b \in B$. -/
@[simp, grind =]
theorem mem_inverseDifferent_iff {x : L} :
    x ∈ inverseDifferent A K L B ↔
      ∀ b : B, Algebra.trace K L (x * algebraMap B L b) ∈ (algebraMap A K).range := by
  rw [← mem_coeToSubmodule, coe_inverseDifferent, Submodule.mem_traceDual]
  refine ⟨fun h b ↦ h (algebraMap B L b) (Submodule.mem_one.mpr ⟨b, rfl⟩), fun h a ha ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
  exact h b

end InverseDifferent

/-- In a discrete valuation ring $B$ that is the integral closure of an integrally closed domain $A$
in a finite separable extension $L/K$,
$\mathfrak{D}_{B/A}^{-1} = \mathfrak{p}_B^{-v_B(\mathfrak{D}_{B/A})}$. -/
theorem inverseDifferent_eq_maximalIdeal_zpow (A K L B : Type*) [CommRing A] [Field K] [Field L]
    [CommRing B] [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsFractionRing A K] [IsIntegralClosure B A L] [IsFractionRing B L]
    [IsIntegrallyClosed A] [IsDomain B] [IsDiscreteValuationRing B] [Module.IsTorsionFree A B] :
    inverseDifferent A K L B =
      (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^
        (-(IsDiscreteValuationRing.differentValuation A B : ℤ)) := by
  rw [inverseDifferent_def, ← inv_inv (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)),
    ← coeIdeal_differentIdeal A K L B,
    IsDiscreteValuationRing.differentIdeal_eq_maximalIdeal_pow A K L B,
    coeIdeal_pow, zpow_neg, zpow_natCast]

section SerreTraceFormula

variable (A K L B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Field K] [Field L]
  [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsScalarTower A B L] [IsFractionRing A K] [IsIntegralClosure B A L]
  [IsDomain A] [IsDiscreteValuationRing A] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsDomain B] [IsDiscreteValuationRing B] [IsFractionRing B L] [Module.IsTorsionFree A B]

/-- For an extension of discrete valuation rings $B/A$ with $\mathfrak{p}_A B = \mathfrak{p}_B^e$
($e > 0$) and $d = v_B(\mathfrak{D}_{B/A})$, $\mathrm{Tr}_{L/K}(\mathfrak{p}_B^{-d+i}) \subseteq
\mathfrak{p}_A^m$ if and only if $m \le \lfloor i / e \rfloor$. -/
theorem trace_maximalIdeal_zpow_le_iff {e : ℕ} (he : 0 < e)
    (hram : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ^ e)
    (i m : ℤ) :
    (((IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^
        (-(IsDiscreteValuationRing.differentValuation A B : ℤ) + i)).coeToSubmodule.restrictScalars
        A).map ((Algebra.trace K L).restrictScalars A) ≤
      ((IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ m).coeToSubmodule ↔
        m ≤ i / (e : ℤ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπK : algebraMap A K π ≠ 0 := by
    rw [ne_eq, ← (algebraMap A K).map_zero, (IsFractionRing.injective A K).eq_iff]
    exact hπ.ne_zero
  have hπL_eq : algebraMap A L π = algebraMap K L (algebraMap A K π) :=
    IsScalarTower.algebraMap_apply A K L π
  have hπL : algebraMap A L π ≠ 0 := by
    rw [hπL_eq, ne_eq, map_eq_zero]
    exact hπK
  have htr_mul (x : L) (n : ℤ) :
      Algebra.trace K L ((algebraMap A L π) ^ n * x) =
        (algebraMap A K π) ^ n * Algebra.trace K L x := by
    rw [hπL_eq, ← map_zpow₀, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have hmem_m (y : K) :
      y ∈ (IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ m ↔
        (algebraMap A K π) ^ (-m) * y ∈ (1 : FractionalIdeal A⁰ K) := by
    rw [maximalIdeal_zpow_eq_spanSingleton hπ m, mem_spanSingleton, mem_one_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
    · rw [Algebra.smul_def] at ha
      rw [← ha, mul_left_comm, ← zpow_add₀ hπK, neg_add_cancel, zpow_zero, mul_one]
    · rw [Algebra.smul_def, ha, mul_right_comm, ← zpow_add₀ hπK, neg_add_cancel, zpow_zero, one_mul]
  set I : FractionalIdeal B⁰ L :=
    (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^
      (-(IsDiscreteValuationRing.differentValuation A B : ℤ) + i)
  have hiff :
      (∀ x ∈ I, Algebra.trace K L x ∈ (IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ m) ↔
        (IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^ (-m * (e : ℤ)) * I ≤
          inverseDifferent A K L B := by
    rw [← spanSingleton_algebraMap_zpow_eq_maximalIdeal_zpow hπ hram (-m)]
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [mem_inverseDifferent_iff]
      intro b
      have hyb : y * algebraMap B L b ∈ spanSingleton B⁰ ((algebraMap A L π) ^ (-m)) * I := by
        rw [mul_comm y, ← Algebra.smul_def]
        exact Submodule.smul_mem
          (spanSingleton B⁰ ((algebraMap A L π) ^ (-m)) * I).coeToSubmodule b hy
      have hxy : (algebraMap A L π) ^ m * (y * algebraMap B L b) ∈ I := by
        have hmul := mul_mem_mul (mem_spanSingleton_self B⁰ ((algebraMap A L π) ^ m)) hyb
        rwa [← mul_assoc, ← map_mul, ← zpow_add₀ hπL, add_neg_cancel, zpow_zero, map_one,
          one_mul] at hmul
      have h1 := (hmem_m _).mp (h _ hxy)
      rw [← htr_mul, ← mul_assoc, ← zpow_add₀ hπL, neg_add_cancel, zpow_zero, one_mul] at h1
      exact (mem_one_iff _).mp h1
    · rw [hmem_m, ← htr_mul, mem_one_iff]
      simpa using mem_inverseDifferent_iff.mp
        (h (mul_mem_mul (mem_spanSingleton_self _ _) hx)) 1
  rw [Submodule.map_le_iff_le_comap]
  simp only [IsConcreteLE.le_iff, Submodule.mem_comap, Submodule.restrictScalars_mem,
    LinearMap.restrictScalars_apply, mem_coeToSubmodule]
  rw [hiff, inverseDifferent_eq_maximalIdeal_zpow A K L B, ← zpow_add₀ (maximalIdeal_ne_zero L B),
    maximalIdeal_zpow_le_maximalIdeal_zpow_iff, Int.le_ediv_iff_mul_le (by positivity), neg_mul]
  omega

/-- Serre's trace valuation formula: for an extension of discrete valuation rings $B/A$ with
$\mathfrak{p}_A B = \mathfrak{p}_B^e$ ($e > 0$) and $d = v_B(\mathfrak{D}_{B/A})$,
$\mathrm{Tr}_{L/K}(\mathfrak{p}_B^{-d+i}) = \mathfrak{p}_A^{\lfloor i / e \rfloor}$ for every
$i \in \mathbb{Z}$. -/
theorem map_trace_maximalIdeal_zpow {e : ℕ} (he : 0 < e)
    (hram : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ^ e)
    (i : ℤ) :
    (((IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^
        (-(IsDiscreteValuationRing.differentValuation A B : ℤ) + i)).coeToSubmodule.restrictScalars
        A).map ((Algebra.trace K L).restrictScalars A) =
      ((IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ (i / (e : ℤ))).coeToSubmodule := by
  set J := (((IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^
    (-(IsDiscreteValuationRing.differentValuation A B : ℤ) + i)).coeToSubmodule.restrictScalars
    A).map ((Algebra.trace K L).restrictScalars A)
  set n := i / (e : ℤ)
  have hle : J ≤ ((IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ n).coeToSubmodule :=
    (trace_maximalIdeal_zpow_le_iff A K L B he hram i n).mpr le_rfl
  have hnot :
      ¬ (J ≤ ((IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ (n + 1)).coeToSubmodule) := by
    rw [trace_maximalIdeal_zpow_le_iff A K L B he hram i (n + 1)]
    omega
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπ0 : algebraMap A K π ≠ 0 := by
    rw [ne_eq, ← (algebraMap A K).map_zero, (IsFractionRing.injective A K).eq_iff]
    exact hπ.ne_zero
  obtain ⟨z, hzJ, hznot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hzn : z ∈ (IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ n := hle hzJ
  rw [maximalIdeal_zpow_eq_spanSingleton hπ n, mem_spanSingleton] at hzn
  obtain ⟨a, rfl⟩ := hzn
  have ha_unit : IsUnit a := by
    rw [← IsLocalRing.notMem_maximalIdeal, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    rintro ⟨c, rfl⟩
    apply hznot
    rw [mem_coeToSubmodule, maximalIdeal_zpow_eq_spanSingleton hπ (n + 1), mem_spanSingleton]
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_comm (algebraMap A K π),
      mul_assoc, ← zpow_one_add₀ hπ0, add_comm 1 n]
  apply le_antisymm hle
  intro y hy
  rw [mem_coeToSubmodule, maximalIdeal_zpow_eq_spanSingleton hπ n, mem_spanSingleton] at hy
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨u, rfl⟩ := ha_unit
  exact (by rw [← mul_smul, mul_assoc, Units.inv_mul, mul_one] :
    b • (algebraMap A K π) ^ n = (b * ↑u⁻¹) • ((u : A) • (algebraMap A K π) ^ n)) ▸
    J.smul_mem (b * ↑u⁻¹) hzJ

/-- When $v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$ and $e \ge 2$, $\mathrm{Tr}_{L/K}(B) =
\mathfrak{p}_A$. -/
theorem map_trace_one {e : ℕ} (he : 2 ≤ e)
    (hram : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ^ e)
    (hd : IsDiscreteValuationRing.differentValuation A B = 2 * (e - 1)) :
    (((1 : FractionalIdeal B⁰ L)).coeToSubmodule.restrictScalars A).map
      ((Algebra.trace K L).restrictScalars A) =
      ((IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ (1 : ℤ)).coeToSubmodule := by
  have h := map_trace_maximalIdeal_zpow A K L B (by omega) hram ((2 * (e - 1) : ℕ) + 0)
  rw [hd, neg_add_cancel_left, zpow_zero] at h
  rw [h]
  congr 2
  rw [(by omega : ((2 * (e - 1) : ℕ) : ℤ) + 0 = ((e : ℤ) - 2) + 1 * (e : ℤ)),
    Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- When $v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$ and $e > 0$,
$\mathrm{Tr}_{L/K}(\mathfrak{p}_B^{1-e}) = A$. -/
theorem map_trace_maximalIdeal_zpow_one_sub {e : ℕ} (he : 0 < e)
    (hram : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ^ e)
    (hd : IsDiscreteValuationRing.differentValuation A B = 2 * (e - 1)) :
    (((IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^
        (1 - (e : ℤ))).coeToSubmodule.restrictScalars A).map
      ((Algebra.trace K L).restrictScalars A) =
      ((1 : FractionalIdeal A⁰ K)).coeToSubmodule := by
  have h := map_trace_maximalIdeal_zpow A K L B he hram ((2 * (e - 1) : ℕ) + (1 - (e : ℤ)))
  rw [hd, neg_add_cancel_left] at h
  rw [h, ← zpow_zero (IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K)]
  congr 2
  rw [(by omega : ((2 * (e - 1) : ℕ) : ℤ) + (1 - (e : ℤ)) = (e : ℤ) - 1),
    Int.ediv_eq_zero_of_lt (by omega) (by omega)]

/-- When $v_B(\mathfrak{D}_{B/A}) = 2(e - 1)$ and $e > 0$,
$\mathrm{Tr}_{L/K}(\mathfrak{p}_B^{2-e}) = \mathfrak{p}_A$. -/
theorem map_trace_maximalIdeal_zpow_two_sub {e : ℕ} (he : 0 < e)
    (hram : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B ^ e)
    (hd : IsDiscreteValuationRing.differentValuation A B = 2 * (e - 1)) :
    (((IsLocalRing.maximalIdeal B : FractionalIdeal B⁰ L) ^
        (2 - (e : ℤ))).coeToSubmodule.restrictScalars A).map
      ((Algebra.trace K L).restrictScalars A) =
      ((IsLocalRing.maximalIdeal A : FractionalIdeal A⁰ K) ^ (1 : ℤ)).coeToSubmodule := by
  have h := map_trace_maximalIdeal_zpow A K L B he hram ((2 * (e - 1) : ℕ) + (2 - (e : ℤ)))
  rw [hd, neg_add_cancel_left] at h
  rw [h]
  congr 2
  rw [(by omega : ((2 * (e - 1) : ℕ) : ℤ) + (2 - (e : ℤ)) = (e : ℤ)), Int.ediv_self (by positivity)]

end SerreTraceFormula

end FractionalIdeal

end
