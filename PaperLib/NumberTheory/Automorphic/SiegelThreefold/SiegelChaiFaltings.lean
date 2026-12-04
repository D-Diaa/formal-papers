/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelIgusaLift
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.ToroidalBailyBorel
public import PaperLib.NumberTheory.ShimuraVarieties.AlgebraicQexpansionPrinciple
public import PaperLib.NumberTheory.ShimuraVarieties.ToroidalCuspChart
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chai--Faltings Arithmetic Compactification and Integral $q$-Expansion Principle

This module formalizes the arithmetic toroidal boundary datum over $\mathbb{Z}[1/N]$, the integral
Fourier--Jacobi / Siegel $q$-expansion algebra indexed by the half-integral positive semi-definite
cone $\Lambda_2^+$, the algebraic $q$-expansion homomorphism on sections of the genus-$2$
automorphic vector bundle $\omega^{(k_1, k_2)}$ ($k_2 \le k_1$), and the **Chai--Faltings
Arithmetic $q$-Expansion Principle** (Faltings--Chai 1990, Ch. V, Thm. 1.5) unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Arithmetic Base Ring $\mathbb{Z}[1/N]$ and Toroidal Boundary Datum**:
   constructs `SiegelBaseRing N := Localization.Away (N : ℤ)`, establishes exact invertibility of
   primes $p$ in $\mathbb{Z}[1/N]$ iff $p \mid N$, builds the exact bijection
   `halfIntSym2PosEquiv` bridging `SiegelQExpansion.HalfIntSym2Pos` with
   `ToroidalBailyBorel.HalfIntegralSymForm` and `ToroidalCuspChart.siegelTwoLattice`, and certifies
   the smooth unimodular toroidal boundary datum `IsArithmeticToroidalDatum` at neat levels
   $N \ge 3$ using `siegelTwoCone` and `siegelFlipCone`.
2. **Integral Fourier--Jacobi / Vector-Valued Siegel $q$-Expansions and Bundle Sections**:
   identifies `SiegelQExp R` with Fourier--Jacobi graded tables, defines vector-valued
   $\omega^{(k_1, k_2)}$-expansions `SiegelVecQExp k₁ k₂ R`, proves the ideal congruence principle
   `vecQExpIdeal_eq_smul_top_of_fg` for finitely generated ideals, and constructs the base-changed
   algebraic $q$-expansion homomorphism `bundleQExp` / `bundleQExpAlg` on `M₀ ⊗[S] R` directly
   from any base section map `qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S`.
3. **Chai--Faltings $q$-Expansion Principle (Injectivity, Base Change, Descent, Mod $\varpi^r$)**:
   proves universal injectivity over arbitrary $S$-modules (`chaiFaltings_qExp_injective`), flat
   base-change injectivity (`chaiFaltings_flat_baseChange_injective`), exact unique descent (`∃!`)
   over any $S$-submodule `R₀ ≤ R` and subring `S ↪ R`
   (`chaiFaltings_qExp_submodule_existsUnique`, `chaiFaltings_qExp_subring_descent_iff`), exact
   commutation with reduction modulo $\varpi^r$ (`chaiFaltings_qExp_mod_pow_comm`,
   `chaiFaltings_qExp_vanish_mod_pow_iff`), and the canonical bridge to
   `NumberTheory.ShimuraVarieties.PelCuspAtlas`.
4. **Concrete Ground Realizations and Sharpness Counterexamples**:
   constructs the positive-definite genus-$2$ $A_2$ theta series `thetaA2QExp : SiegelQExp ℤ`
   ($a(0) = 1$, $a(1,0,0) = 6$, $a(1,1,1) = 12$, $a(1,0,1) = 0$, $a(1,2,1) = 6$), pairs it with
   Igusa's cusp form `igusaChi10QExp` to build a faithful rank-$2$ section map over
   $\mathbb{Z}[1/N]$ and a faithful vector-valued weight-$(6, 3)$ section map, and proves three
   sharpness counterexamples: failure of $\mathbb{Z}$-integrality at bad primes $p \mid N$,
   failure of cone-dual positivity on the indefinite matrix
   $\bigl(\begin{smallmatrix} 1 & 3/2 \\ 3/2 & 1 \end{smallmatrix}\bigr)$, and failure of mod-$2$
   injectivity for the non-saturated sublattice $2\mathbb{Z} \subset \mathbb{Z}$.

## Main definitions

* `SiegelBaseRing`, `intToSiegelBase`, `siegelBaseLift`, `siegelBaseToRat`,
  `IsArithmeticToroidalDatum`, `halfIntSym2PosToForm`, `halfIntSym2PosEquiv`,
  `halfIntegralFormToUpperMat`, `halfIntSym2PosToUpperMat`.
* `SiegelWeightFiber`, `SiegelVecQExp`, `siegelVecQExpScalarEquiv`, `toFourierJacobiTable`,
  `vecQExpMap`, `IsVecCuspidal`, `vecPhi1`, `vecPhi0`, `vecQExpIdeal`, `IsChaiFaltingsFaithful`,
  `bundleQExp`, `bundleQExpAlg`, `bundleSubmoduleLift`, `bundleBaseChange`, `toPelCuspAtlas`.
* `thetaA2QExp`, `igusaThetaQExpMap`, `regularWeight63QExpMap`.

## Main results

* `isUnit_prime_siegelBase_iff`, `intToSiegelBase_injective`, `siegelBaseToRat_injective`,
  `isArithmeticToroidalDatum_canonical`, `cuspPairing_rankOneRay_halfIntSym2PosToUpperMat`,
  `isHalfIntegralPsd_iff_forall_rankOneRay_nonneg`, `inDualCone_siegelTwoCone_halfIntSym2Pos`.
* `vecQExpIdeal_eq_smul_top_of_fg`, `isChaiFaltingsFaithful_of_basis_modes`,
  `chaiFaltings_qExp_injective`, `chaiFaltings_qExpAlg_injective`,
  `chaiFaltings_flat_baseChange_injective`, `chaiFaltings_qExp_submodule_descent_iff`,
  `chaiFaltings_qExp_submodule_existsUnique`, `chaiFaltings_qExp_subring_descent_iff`,
  `chaiFaltings_qExp_mod_pow_comm`, `chaiFaltings_qExp_vanish_mod_pow_iff`,
  `hasFaithfulCusps_toPelCuspAtlas`.
* `thetaA2QExp_coeff_values`, `igusaThetaQExpMap_ground_realization`,
  `regularWeight63QExpMap_ground_realization`, `badPrime_fails_int_descent`,
  `indefiniteMatrix_fails_psd_and_cone`, `nonSaturatedSublattice_fails_modTwo_injectivity`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. **22**, Springer, Berlin, 1990, Ch. IV--V (Theorem V.1.5).
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London Mathematical
  Society Monographs, Vol. **36**, Princeton University Press, 2013, Ch. 6--7.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Lecture Notes in
  Mathematics **350**, Springer, Berlin, 1973, pp. 69--190.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, 1983.
-/

public section

open scoped BigOperators Matrix TensorProduct NumberTheory.ShimuraVarieties
open NumberTheory.ShimuraVarieties
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelIgusaLift
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.ToroidalBailyBorel

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u v w

/-! ### 1. Arithmetic Base Ring $\mathbb{Z}[1/N]$ and Toroidal Boundary Datum -/

section ArithmeticBaseAndToroidalDatum

/-- Canonical arithmetic base ring $\mathbb{Z}[1/N] = \mathrm{Localization.Away}\,(N : \mathbb{Z})$
over which the neat genus-$2$ Siegel moduli scheme and Chai--Faltings toroidal compactification
are smooth. -/
abbrev SiegelBaseRing (N : ℕ) : Type :=
  Localization.Away (N : ℤ)

/-- Canonical ring homomorphism $\mathbb{Z} \to \mathbb{Z}[1/N]$. -/
@[expose]
noncomputable def intToSiegelBase (N : ℕ) : ℤ →+* SiegelBaseRing N :=
  algebraMap ℤ (SiegelBaseRing N)

/-- The level integer $N$ is invertible in $\mathbb{Z}[1/N]$. -/
theorem isUnit_level_siegelBase (N : ℕ) : IsUnit (intToSiegelBase N (N : ℤ)) :=
  IsLocalization.Away.algebraMap_isUnit (N : ℤ)

/-- Every divisor $d \mid N$ becomes a unit in $\mathbb{Z}[1/N]$. -/
theorem isUnit_siegelBase_of_dvd {N d : ℕ} (hd : d ∣ N) :
    IsUnit (intToSiegelBase N (d : ℤ)) :=
  IsLocalization.Away.isUnit_of_dvd (N : ℤ) (Int.natCast_dvd_natCast.mpr hd)

/-- **Sharp Prime-Invertibility Criterion over $\mathbb{Z}[1/N]$**: a prime $p$ becomes a unit in
$\mathbb{Z}[1/N]$ if and only if $p \mid N$. -/
theorem isUnit_prime_siegelBase_iff {N p : ℕ} (hp : p.Prime) :
    IsUnit (intToSiegelBase N (p : ℤ)) ↔ p ∣ N := by
  rw [intToSiegelBase, IsLocalization.Away.algebraMap_isUnit_iff (x := (N : ℤ))]
  constructor
  · rintro ⟨n, hn⟩
    have hd : p ∣ N ^ n := by
      have : ((p : ℕ) : ℤ) ∣ ((N ^ n : ℕ) : ℤ) := by simpa only [Nat.cast_pow] using hn
      exact Int.natCast_dvd_natCast.mp this
    exact hp.dvd_of_dvd_pow hd
  · intro hd
    exact ⟨1, by simpa only [pow_one] using Int.natCast_dvd_natCast.mpr hd⟩

/-- For every nonzero level $N \ge 1$, $\mathbb{Z} \to \mathbb{Z}[1/N]$ is injective. -/
theorem intToSiegelBase_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (intToSiegelBase N) := by
  intro a b hab
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (x := (N : ℤ)) hab
  have hNn : ((N : ℤ)) ^ n ≠ 0 := pow_ne_zero n (Int.natCast_ne_zero.mpr (by omega))
  exact mul_left_cancel₀ hNn hn

/-- Universal property of $\mathbb{Z}[1/N]$: any ring homomorphism $g : \mathbb{Z} \to R$ sending
$N$ to a unit factors uniquely through $\mathbb{Z}[1/N] \to R$. -/
@[expose]
noncomputable def siegelBaseLift {R : Type*} [CommRing R] (N : ℕ) (hN : IsUnit (N : R)) :
    SiegelBaseRing N →+* R :=
  IsLocalization.Away.lift (x := (N : ℤ)) (g := Int.castRingHom R) (by simpa using hN)

theorem siegelBaseLift_int {R : Type*} [CommRing R] (N : ℕ) (hN : IsUnit (N : R)) (a : ℤ) :
    siegelBaseLift N hN (intToSiegelBase N a) = (a : R) := by
  change IsLocalization.Away.lift (x := (N : ℤ)) (g := Int.castRingHom R) _ (algebraMap ℤ _ a) = _
  rw [IsLocalization.Away.lift_eq]; rfl

/-- Canonical embedding of $\mathbb{Z}[1/N]$ into $\mathbb{Q}$ for $N \ge 1$. -/
@[expose]
noncomputable def siegelBaseToRat {N : ℕ} (hN : 1 ≤ N) : SiegelBaseRing N →+* ℚ :=
  siegelBaseLift N (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))

/-- The embedding $\mathbb{Z}[1/N] \hookrightarrow \mathbb{Q}$ is injective for $N \ge 1$. -/
theorem siegelBaseToRat_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (siegelBaseToRat hN) := by
  intro x y hxy
  obtain ⟨n₁, a₁, h₁⟩ := IsLocalization.Away.surj (x := (N : ℤ)) x
  obtain ⟨n₂, a₂, h₂⟩ := IsLocalization.Away.surj (x := (N : ℤ)) y
  change x * intToSiegelBase N (N : ℤ) ^ n₁ = intToSiegelBase N a₁ at h₁
  change y * intToSiegelBase N (N : ℤ) ^ n₂ = intToSiegelBase N a₂ at h₂
  have hu₁ : IsUnit ((intToSiegelBase N (N : ℤ)) ^ n₁) := (isUnit_level_siegelBase N).pow n₁
  have hu₂ : IsUnit ((intToSiegelBase N (N : ℤ)) ^ n₂) := (isUnit_level_siegelBase N).pow n₂
  have h1' : siegelBaseToRat hN (intToSiegelBase N a₁) =
      siegelBaseToRat hN x * siegelBaseToRat hN (intToSiegelBase N (N : ℤ)) ^ n₁ := by
    rw [← h₁, map_mul, map_pow]
  have h2' : siegelBaseToRat hN (intToSiegelBase N a₂) =
      siegelBaseToRat hN y * siegelBaseToRat hN (intToSiegelBase N (N : ℤ)) ^ n₂ := by
    rw [← h₂, map_mul, map_pow]
  have hprod : siegelBaseToRat hN (intToSiegelBase N (a₁ * (N : ℤ) ^ n₂)) =
      siegelBaseToRat hN (intToSiegelBase N (a₂ * (N : ℤ) ^ n₁)) := by
    simp only [map_mul, map_pow, h1', h2', hxy]; ring
  have hq : ((a₁ * (N : ℤ) ^ n₂ : ℤ) : ℚ) = ((a₂ * (N : ℤ) ^ n₁ : ℤ) : ℚ) := by
    simpa only [siegelBaseToRat, siegelBaseLift_int] using hprod
  have hz : a₁ * (N : ℤ) ^ n₂ = a₂ * (N : ℤ) ^ n₁ := Int.cast_injective hq
  have heq : x * ((intToSiegelBase N (N : ℤ)) ^ n₁ * (intToSiegelBase N (N : ℤ)) ^ n₂) =
      y * ((intToSiegelBase N (N : ℤ)) ^ n₁ * (intToSiegelBase N (N : ℤ)) ^ n₂) := by
    calc x * ((intToSiegelBase N (N : ℤ)) ^ n₁ * (intToSiegelBase N (N : ℤ)) ^ n₂)
        = (x * (intToSiegelBase N (N : ℤ)) ^ n₁) * (intToSiegelBase N (N : ℤ)) ^ n₂ := by ring
      _ = intToSiegelBase N (a₁ * (N : ℤ) ^ n₂) := by rw [h₁, map_mul, map_pow]
      _ = intToSiegelBase N (a₂ * (N : ℤ) ^ n₁) := by rw [hz]
      _ = (y * (intToSiegelBase N (N : ℤ)) ^ n₂) * (intToSiegelBase N (N : ℤ)) ^ n₁ := by
            rw [h₂, map_mul, map_pow]
      _ = y * ((intToSiegelBase N (N : ℤ)) ^ n₁ * (intToSiegelBase N (N : ℤ)) ^ n₂) := by ring
  exact (hu₁.mul hu₂).mul_right_cancel heq

private lemma discrimBinarySymForm_eq (Q : BinarySymForm ℝ) :
    discrimBinarySymForm Q = Q.q00 * Q.q11 - Q.q01 ^ 2 := by
  have h := discrimBinarySymForm_igusaPrincipalCone (Q.q00 + Q.q01) (Q.q11 + Q.q01) (-Q.q01)
  rw [igusaPrincipalCone_recover] at h
  linarith

/-- Explicit coordinate characterization of `ToroidalBailyBorel.IsHalfIntegralPsd`. -/
theorem isHalfIntegralPsd_iff_coords (T : HalfIntegralSymForm) :
    IsHalfIntegralPsd T ↔
      0 ≤ T.diag0 ∧ 0 ≤ T.diag1 ∧ T.twoOffDiag ^ 2 ≤ 4 * T.diag0 * T.diag1 := by
  have h00 : (toRealBinarySymForm T).q00 = (T.diag0 : ℝ) := rfl
  have h01 : (toRealBinarySymForm T).q01 = (T.twoOffDiag : ℝ) / 2 := rfl
  have h11 : (toRealBinarySymForm T).q11 = (T.diag1 : ℝ) := rfl
  rw [isHalfIntegralPsd_iff_real_isPsd, isPsd_iff, h00, h01, h11]
  constructor
  · rintro ⟨h0, h1, hdisc⟩
    have h4 : ((T.twoOffDiag : ℝ)) ^ 2 ≤ 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) := by linarith
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h4⟩
  · rintro ⟨h0, h1, hdisc⟩
    have h0r : (0 : ℝ) ≤ (T.diag0 : ℝ) := by exact_mod_cast h0
    have h1r : (0 : ℝ) ≤ (T.diag1 : ℝ) := by exact_mod_cast h1
    have h4 : ((T.twoOffDiag : ℝ)) ^ 2 ≤ 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) := by
      exact_mod_cast hdisc
    exact ⟨h0r, h1r, by linarith⟩

/-- Explicit coordinate characterization of `ToroidalBailyBorel.IsStrictlyPosDefInt`. -/
theorem isStrictlyPosDefInt_iff_coords (T : HalfIntegralSymForm) :
    IsStrictlyPosDefInt T ↔
      0 < T.diag0 ∧ 0 < 4 * T.diag0 * T.diag1 - T.twoOffDiag ^ 2 := by
  have h00 : (toRealBinarySymForm T).q00 = (T.diag0 : ℝ) := rfl
  have h01 : (toRealBinarySymForm T).q01 = (T.twoOffDiag : ℝ) / 2 := rfl
  have h11 : (toRealBinarySymForm T).q11 = (T.diag1 : ℝ) := rfl
  rw [isStrictlyPosDefInt_iff_real_isPosDef, isPosDef_iff, discrimBinarySymForm_eq, h00, h01, h11]
  constructor
  · rintro ⟨h0, hdisc⟩
    have h4 : (0 : ℝ) < 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) - ((T.twoOffDiag : ℝ)) ^ 2 := by linarith
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h4⟩
  · rintro ⟨h0, hdisc⟩
    have h0r : (0 : ℝ) < (T.diag0 : ℝ) := by exact_mod_cast h0
    have h4 : (0 : ℝ) < 4 * (T.diag0 : ℝ) * (T.diag1 : ℝ) - ((T.twoOffDiag : ℝ)) ^ 2 := by
      exact_mod_cast hdisc
    exact ⟨h0r, by linarith⟩

/-- Canonical map from `SiegelQExpansion.HalfIntSym2Pos` ($\Lambda_2^+$) to
`ToroidalBailyBorel.HalfIntegralSymForm`. -/
@[expose]
def halfIntSym2PosToForm (T : HalfIntSym2Pos) : HalfIntegralSymForm :=
  ⟨(T.n : ℤ), T.r, (T.m : ℤ)⟩

@[simp] theorem halfIntSym2PosToForm_diag0 (T : HalfIntSym2Pos) :
    (halfIntSym2PosToForm T).diag0 = (T.n : ℤ) := rfl
@[simp] theorem halfIntSym2PosToForm_twoOffDiag (T : HalfIntSym2Pos) :
    (halfIntSym2PosToForm T).twoOffDiag = T.r := rfl
@[simp] theorem halfIntSym2PosToForm_diag1 (T : HalfIntSym2Pos) :
    (halfIntSym2PosToForm T).diag1 = (T.m : ℤ) := rfl

/-- Every element of $\Lambda_2^+$ maps into `ToroidalBailyBorel.IsHalfIntegralPsd`. -/
theorem isHalfIntegralPsd_halfIntSym2PosToForm (T : HalfIntSym2Pos) :
    IsHalfIntegralPsd (halfIntSym2PosToForm T) :=
  (isHalfIntegralPsd_iff_coords _).mpr ⟨Int.natCast_nonneg T.n, Int.natCast_nonneg T.m, T.r_sq_le⟩

/-- Exact equivalence bridging `SiegelQExpansion.HalfIntSym2Pos` and
`{ T : HalfIntegralSymForm // IsHalfIntegralPsd T }` from `ToroidalBailyBorel`. -/
@[expose]
def halfIntSym2PosEquiv : HalfIntSym2Pos ≃ { T : HalfIntegralSymForm // IsHalfIntegralPsd T } where
  toFun T := ⟨halfIntSym2PosToForm T, isHalfIntegralPsd_halfIntSym2PosToForm T⟩
  invFun T :=
    have hT := (isHalfIntegralPsd_iff_coords T.1).mp T.2
    HalfIntSym2Pos.mk T.1.diag0.toNat T.1.twoOffDiag T.1.diag1.toNat (by
      have h0 : (T.1.diag0.toNat : ℤ) = T.1.diag0 := Int.toNat_of_nonneg hT.1
      have h1 : (T.1.diag1.toNat : ℤ) = T.1.diag1 := Int.toNat_of_nonneg hT.2.1
      rw [h0, h1]; exact hT.2.2)
  left_inv T := by
    ext
    · exact Int.toNat_natCast T.n
    · rfl
    · exact Int.toNat_natCast T.m
  right_inv T := by
    have hT := (isHalfIntegralPsd_iff_coords T.1).mp T.2
    apply Subtype.ext
    ext
    · exact Int.toNat_of_nonneg hT.1
    · rfl
    · exact Int.toNat_of_nonneg hT.2.1

/-- Strict positive-definiteness matches across `SiegelQExpansion` and `ToroidalBailyBorel`. -/
theorem isPosDef_iff_isStrictlyPosDefInt (T : HalfIntSym2Pos) :
    T.IsPosDef ↔ IsStrictlyPosDefInt (halfIntSym2PosToForm T) := by
  rw [isStrictlyPosDefInt_iff_coords]
  constructor
  · intro hT
    exact ⟨Int.natCast_pos.mpr (HalfIntSym2Pos.pos_of_isPosDef hT).1, hT⟩
  · intro hT
    exact hT.2

/-- Upper-triangular integer representative `![![n, r], ![0, m]]` in the Faltings--Chai cusp
character quotient `Mat_2(ℤ) / Skew_2(ℤ)` attached to
$T = (n, r, m) \in \mathrm{Sym}_2^*(\mathbb{Z})$. -/
@[expose]
def halfIntegralFormToUpperMat (T : HalfIntegralSymForm) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![T.diag0, T.twoOffDiag], ![0, T.diag1]]

/-- Upper-triangular integer representative attached to $T \in \Lambda_2^+$. -/
@[expose]
def halfIntSym2PosToUpperMat (T : HalfIntSym2Pos) : Matrix (Fin 2) (Fin 2) ℤ :=
  halfIntegralFormToUpperMat (halfIntSym2PosToForm T)

theorem halfIntSym2PosToUpperMat_injective : Function.Injective halfIntSym2PosToUpperMat := by
  intro T₁ T₂ h
  have h00 : (T₁.n : ℤ) = (T₂.n : ℤ) := congrFun (congrFun h 0) 0
  have h01 : T₁.r = T₂.r := congrFun (congrFun h 0) 1
  have h11 : (T₁.m : ℤ) = (T₂.m : ℤ) := congrFun (congrFun h 1) 1
  exact HalfIntSym2Pos.ext (Int.natCast_inj.mp h00) h01 (Int.natCast_inj.mp h11)

/-- Exact evaluation of the PEL cusp pairing (`ToroidalCuspChart.cuspPairing`) on rank-one rays
`rankOneRay ![u, v]` against `halfIntegralFormToUpperMat T`: recovers the binary quadratic form
$n u^2 + r u v + m v^2$. -/
theorem cuspPairing_rankOneRay_halfIntegralForm (T : HalfIntegralSymForm) (u v : ℤ) :
    cuspPairing siegelTwoLattice (rankOneRay ![u, v]) (halfIntegralFormToUpperMat T) =
      T.diag0 * u ^ 2 + T.twoOffDiag * u * v + T.diag1 * v ^ 2 := by
  rw [cuspPairing_rankOneRay]
  change (∑ i : Fin 2, ∑ j : Fin 2,
    star (![u, v] i) * halfIntegralFormToUpperMat T i j * ![u, v] j) = _
  simp only [Fin.sum_univ_two, star_trivial, halfIntegralFormToUpperMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul]
  ring

/-- Specialization of `cuspPairing_rankOneRay_halfIntegralForm` to $T \in \Lambda_2^+$. -/
theorem cuspPairing_rankOneRay_halfIntSym2PosToUpperMat (T : HalfIntSym2Pos) (u v : ℤ) :
    cuspPairing siegelTwoLattice (rankOneRay ![u, v]) (halfIntSym2PosToUpperMat T) =
      (T.n : ℤ) * u ^ 2 + T.r * u * v + (T.m : ℤ) * v ^ 2 :=
  cuspPairing_rankOneRay_halfIntegralForm (halfIntSym2PosToForm T) u v

/-- **Koecher Cone-Dual Positivity Theorem**: a half-integral symmetric form $T$ lies in
$\Lambda_2^+$ (`IsHalfIntegralPsd T`) if and only if its PEL cusp pairing against every integer
rank-one ray `rankOneRay ![u, v]` is nonnegative. -/
theorem isHalfIntegralPsd_iff_forall_rankOneRay_nonneg (T : HalfIntegralSymForm) :
    IsHalfIntegralPsd T ↔
      ∀ u v : ℤ, 0 ≤ cuspPairing siegelTwoLattice (rankOneRay ![u, v])
        (halfIntegralFormToUpperMat T) := by
  rw [isHalfIntegralPsd_iff_coords]
  simp_rw [cuspPairing_rankOneRay_halfIntegralForm]
  constructor
  · rintro ⟨hn, hm, hdisc⟩ u v
    by_cases h0 : T.diag0 = 0
    · have hr0 : T.twoOffDiag = 0 := by
        have : T.twoOffDiag ^ 2 ≤ 0 := by simpa only [h0, mul_zero, zero_mul] using hdisc
        nlinarith [sq_nonneg T.twoOffDiag]
      rw [h0, hr0]; nlinarith [sq_nonneg v]
    · have hn_pos : 0 < T.diag0 := lt_of_le_of_ne hn (Ne.symm h0)
      have hmul : 0 ≤ 4 * T.diag0 * (T.diag0 * u ^ 2 + T.twoOffDiag * u * v + T.diag1 * v ^ 2) := by
        have hid : 4 * T.diag0 * (T.diag0 * u ^ 2 + T.twoOffDiag * u * v + T.diag1 * v ^ 2) =
            (2 * T.diag0 * u + T.twoOffDiag * v) ^ 2 +
              (4 * T.diag0 * T.diag1 - T.twoOffDiag ^ 2) * v ^ 2 := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg v))
      nlinarith
  · intro hall
    have hn : 0 ≤ T.diag0 := by simpa using hall 1 0
    have hm : 0 ≤ T.diag1 := by simpa using hall 0 1
    refine ⟨hn, hm, ?_⟩
    by_cases h0 : T.diag0 = 0
    · have hr0 : T.twoOffDiag = 0 := by
        by_contra hne
        have h2 := hall (-(T.diag1 + 1)) T.twoOffDiag
        have hpos : 0 < T.twoOffDiag ^ 2 := sq_pos_of_ne_zero hne
        rw [h0] at h2; nlinarith
      rw [h0, hr0]; norm_num
    · have hn_pos : 0 < T.diag0 := lt_of_le_of_ne hn (Ne.symm h0)
      have htest := hall (-T.twoOffDiag) (2 * T.diag0)
      have hid : T.diag0 * (-T.twoOffDiag) ^ 2 + T.twoOffDiag * (-T.twoOffDiag) * (2 * T.diag0) +
          T.diag1 * (2 * T.diag0) ^ 2 = T.diag0 * (4 * T.diag0 * T.diag1 - T.twoOffDiag ^ 2) := by
        ring
      rw [hid] at htest
      nlinarith

/-- Standalone admissibility predicate certifying that `(L, σ₁, σ₂, s)` forms a smooth
Chai--Faltings arithmetic toroidal boundary datum at neat level $N \ge 3$ over $\mathbb{Z}[1/N]$:
both Voronoi cones $\sigma_1, \sigma_2$ are unimodular over `L`, the toroidal boundary divisor has
codimension $1$, and the Baily--Borel boundary stratum has codimension $\ge 2$. -/
@[expose]
def IsArithmeticToroidalDatum (N : ℕ) (L : PelCuspLattice ℤ 2)
    (σ₁ σ₂ : ToroidalConeChart ℤ 2 3) (s : SiegelBailyBorelStratum) : Prop :=
  3 ≤ N ∧
  IsUnimodularChart L σ₁ ∧
  IsUnimodularChart L σ₂ ∧
  toroidalPreimageCodim s = 1 ∧
  2 ≤ complexCodim s

/-- At every neat level $N \ge 3$, the canonical genus-$2$ Voronoi boundary datum
`(siegelTwoLattice, siegelTwoCone, siegelFlipCone, .siegelZeroCusp)` satisfies
`IsArithmeticToroidalDatum N`. -/
theorem isArithmeticToroidalDatum_canonical {N : ℕ} (hN : 3 ≤ N) :
    IsArithmeticToroidalDatum N siegelTwoLattice siegelTwoCone siegelFlipCone .siegelZeroCusp :=
  ⟨hN, isUnimodular_siegelTwoCones.1, isUnimodular_siegelTwoCones.2, rfl, by simp⟩

/-- Exact cone-coordinate formula of `halfIntSym2PosToUpperMat T` along `siegelTwoCone`:
`coord 0 = n`, `coord 1 = m`, `coord 2 = n + r + m`. -/
theorem coneCoord_siegelTwoCone_halfIntSym2Pos (T : HalfIntSym2Pos) :
    coneCoord siegelTwoLattice siegelTwoCone (halfIntSym2PosToUpperMat T) 0 = (T.n : ℤ) ∧
    coneCoord siegelTwoLattice siegelTwoCone (halfIntSym2PosToUpperMat T) 1 = (T.m : ℤ) ∧
    coneCoord siegelTwoLattice siegelTwoCone (halfIntSym2PosToUpperMat T) 2 =
      (T.n : ℤ) + T.r + (T.m : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · change cuspPairing siegelTwoLattice (rankOneRay ![1, 0]) (halfIntSym2PosToUpperMat T) = _
    rw [cuspPairing_rankOneRay_halfIntSym2PosToUpperMat]; ring
  · change cuspPairing siegelTwoLattice (rankOneRay ![0, 1]) (halfIntSym2PosToUpperMat T) = _
    rw [cuspPairing_rankOneRay_halfIntSym2PosToUpperMat]; ring
  · change cuspPairing siegelTwoLattice (rankOneRay ![1, 1]) (halfIntSym2PosToUpperMat T) = _
    rw [cuspPairing_rankOneRay_halfIntSym2PosToUpperMat]; ring

/-- Every $T \in \Lambda_2^+$ lies in the dual Voronoi cone `InDualCone` of `siegelTwoCone`
(hence defines a regular monomial on the smooth toroidal compactification). -/
theorem inDualCone_siegelTwoCone_halfIntSym2Pos (T : HalfIntSym2Pos) :
    InDualCone siegelTwoLattice siegelTwoCone (halfIntSym2PosToUpperMat T) := by
  intro a
  have hpos := (isHalfIntegralPsd_iff_forall_rankOneRay_nonneg
    (halfIntSym2PosToForm T)).mp (isHalfIntegralPsd_halfIntSym2PosToForm T)
  fin_cases a
  · exact hpos 1 0
  · exact hpos 0 1
  · exact hpos 1 1

end ArithmeticBaseAndToroidalDatum

/-! ### 2. Integral Fourier--Jacobi / Vector-Valued $q$-Expansions and Bundle Maps -/

section VectorValuedQExpAndBundle

/-- Algebraic fiber $\omega^{(k_1, k_2)}(R) := \mathrm{Sym}^{k_1 - k_2}(R^2) \otimes \det^{k_2}$
of the genus-$2$ automorphic vector bundle at dominant weight $(k_1, k_2)$ ($k_2 \le k_1$),
realized as homogeneous degree-$(k_1 - k_2)$ vectors `Fin (k₁ - k₂ + 1) → R`. -/
abbrev SiegelWeightFiber (k₁ k₂ : ℕ) (R : Type*) : Type _ :=
  Fin (k₁ - k₂ + 1) → R

/-- Vector-valued formal genus-$2$ Siegel $q$-expansion module
`SiegelVecQExp k₁ k₂ R := Fin (k₁ - k₂ + 1) → SiegelQExp R` attached to $\omega^{(k_1, k_2)}$. -/
abbrev SiegelVecQExp (k₁ k₂ : ℕ) (R : Type*) : Type _ :=
  Fin (k₁ - k₂ + 1) → SiegelQExp R

/-- At scalar weight $(k, k)$, `SiegelVecQExp k k R` is canonically $R$-linearly isomorphic to the
commutative $q$-expansion algebra `SiegelQExp R`. -/
@[expose]
def siegelVecQExpScalarEquiv (k : ℕ) (R : Type*) [CommRing R] :
    SiegelVecQExp k k R ≃ₗ[R] SiegelQExp R where
  toFun F := F ⟨0, by omega⟩
  invFun G _ := G
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv F := funext fun j ↦ by
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
    rw [hj]
  right_inv _ := rfl

/-- Fourier--Jacobi expansion representation `SiegelQExp R →ₗ[R] (ℕ → ℕ → ℤ → R)` sending $F$ to
its $m$-th Fourier--Jacobi coefficient table `(m, n, r) ↦ a(n, r, m; F)`. -/
@[expose]
def toFourierJacobiTable (R : Type*) [CommRing R] :
    SiegelQExp R →ₗ[R] (ℕ → ℕ → ℤ → R) where
  toFun F m n r :=
    if h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) then F.coeff (HalfIntSym2Pos.mk n r m h) else 0
  map_add' F G := by
    funext m n r
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c F := by
    funext m n r
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- `toFourierJacobiTable` coincides identically with `SiegelQExp.fourierJacobiCoeff`. -/
theorem toFourierJacobiTable_eq_fourierJacobiCoeff {R : Type*} [CommRing R]
    (F : SiegelQExp R) (m n : ℕ) (r : ℤ) :
    toFourierJacobiTable R F m n r = SiegelQExp.fourierJacobiCoeff F m n r :=
  rfl

/-- `toFourierJacobiTable` is injective: the Fourier--Jacobi coefficients determine $F$ uniquely. -/
theorem toFourierJacobiTable_injective (R : Type*) [CommRing R] :
    Function.Injective (toFourierJacobiTable R) := by
  intro F G h
  ext T
  have hT := congrFun (congrFun (congrFun h T.m) T.n) T.r
  simp only [toFourierJacobiTable, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left T.r_sq_le] at hT
  exact hT

/-- Coefficientwise base change on vector-valued Siegel $q$-expansions induced by a ring
homomorphism `φ : R →+* S`. -/
@[expose]
def vecQExpMap {k₁ k₂ : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    SiegelVecQExp k₁ k₂ R →+ SiegelVecQExp k₁ k₂ S where
  toFun F j := SiegelQExp.map φ (F j)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' F G := funext fun j ↦ map_add _ (F j) (G j)

@[simp]
theorem vecQExpMap_apply {k₁ k₂ : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : SiegelVecQExp k₁ k₂ R) (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos) :
    (vecQExpMap φ F j).coeff T = φ ((F j).coeff T) :=
  rfl

/-- Scalar compatibility of `vecQExpMap` with `R`-scalar multiplication. -/
theorem vecQExpMap_smul {k₁ k₂ : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : R) (F : SiegelVecQExp k₁ k₂ R) :
    vecQExpMap φ (c • F) = φ c • vecQExpMap φ F := by
  funext j; ext T
  simp only [vecQExpMap_apply, Pi.smul_apply, SiegelQExp.coeff_smul, map_mul]

/-- Functorial composition law for `vecQExpMap`. -/
theorem vecQExpMap_comp {k₁ k₂ : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) (F : SiegelVecQExp k₁ k₂ R) :
    vecQExpMap (ψ.comp φ) F = vecQExpMap ψ (vecQExpMap φ F) := by
  funext j; ext M; rfl

/-- Injectivity of `vecQExpMap φ` when `φ : R →+* S` is injective. -/
theorem vecQExpMap_injective {k₁ k₂ : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (vecQExpMap (k₁ := k₁) (k₂ := k₂) φ) := by
  intro F G h
  funext j; ext T
  exact hφ (congrArg (fun H : SiegelVecQExp k₁ k₂ S ↦ (H j).coeff T) h)

/-- Componentwise cuspidality predicate on vector-valued Siegel $q$-expansions. -/
@[expose]
def IsVecCuspidal {k₁ k₂ : ℕ} {R : Type*} [CommRing R] (F : SiegelVecQExp k₁ k₂ R) : Prop :=
  ∀ j : Fin (k₁ - k₂ + 1), SiegelQExp.IsCuspidal (F j)

/-- Componentwise Klingen boundary map $\Phi_1$ on `SiegelVecQExp k₁ k₂ R`. -/
@[expose]
def vecPhi1 (k₁ k₂ : ℕ) (R : Type*) [CommRing R] :
    SiegelVecQExp k₁ k₂ R →ₗ[R] (Fin (k₁ - k₂ + 1) → PowerSeries R) where
  toFun F j := SiegelQExp.phi1 (F j)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c F := funext fun j ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

/-- Componentwise Siegel constant-term map $\Phi_0$ on `SiegelVecQExp k₁ k₂ R`. -/
@[expose]
def vecPhi0 (k₁ k₂ : ℕ) (R : Type*) [CommRing R] :
    SiegelVecQExp k₁ k₂ R →ₗ[R] SiegelWeightFiber k₁ k₂ R where
  toFun F j := SiegelQExp.phi0 (F j)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c F := funext fun j ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

/-- Coefficientwise congruence submodule `ker(vecQExpMap (Quotient.mk I))` on `SiegelVecQExp`. -/
@[expose]
def vecQExpIdeal (k₁ k₂ : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    Submodule R (SiegelVecQExp k₁ k₂ R) where
  carrier := {F | ∀ (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos), (F j).coeff T ∈ I}
  add_mem' hF hG j T := I.add_mem (hF j T) (hG j T)
  zero_mem' _ _ := I.zero_mem
  smul_mem' c _ hF j T := I.mul_mem_left c (hF j T)

theorem mem_vecQExpIdeal_iff {k₁ k₂ : ℕ} {R : Type*} [CommRing R] (I : Ideal R)
    (F : SiegelVecQExp k₁ k₂ R) :
    F ∈ vecQExpIdeal k₁ k₂ I ↔ vecQExpMap (Ideal.Quotient.mk I) F = 0 := by
  constructor
  · intro hF
    funext j; ext T
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hF j T)
  · intro h0 j T
    have h := congrArg (fun H : SiegelVecQExp k₁ k₂ (R ⧸ I) ↦ (H j).coeff T) h0
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h

/-- **Vector-Valued $q$-Expansion Submodule Ideal Equality**: for any finitely generated ideal
$I \trianglelefteq R$, `vecQExpIdeal k₁ k₂ I = I • ⊤` on `SiegelVecQExp k₁ k₂ R`. -/
theorem vecQExpIdeal_eq_smul_top_of_fg {k₁ k₂ : ℕ} {R : Type*} [CommRing R]
    {I : Ideal R} (hI : I.FG) :
    vecQExpIdeal k₁ k₂ I = I • (⊤ : Submodule R (SiegelVecQExp k₁ k₂ R)) := by
  apply le_antisymm
  · intro F hF
    have hdecomp : F = ∑ j : Fin (k₁ - k₂ + 1), Pi.single j (F j) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Pi.single_eq_of_ne hji.symm _
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hj_mem : F j ∈ I • (⊤ : Submodule R (SiegelQExp R)) := by
      rw [← SiegelQExp.qExpIdeal_eq_smul_top_of_fg hI]
      exact (SiegelQExp.mem_qExpIdeal_iff I (F j)).mpr (hF j)
    refine Submodule.smul_induction_on hj_mem ?_ ?_
    · intro c hc G _
      have hsing : Pi.single j (c • G) = c • (Pi.single j G : SiegelVecQExp k₁ k₂ R) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      rw [hsing]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    · intro G₁ G₂ h₁ h₂
      rw [Pi.single_add]
      exact Submodule.add_mem _ h₁ h₂
  · intro F hF
    refine Submodule.smul_induction_on hF ?_ ?_
    · intro c hc G _ j T
      exact I.mul_mem_right ((G j).coeff T) hc
    · intro G₁ G₂ h₁ h₂
      exact (vecQExpIdeal k₁ k₂ I).add_mem h₁ h₂

/-- Standalone Chai--Faltings faithfulness predicate on a base algebraic $q$-expansion
homomorphism `qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S`: finitely many jet evaluation modes
`(jetComp α, jetIndex α)` reconstruct every base integral section $f \in M_0$ $S$-linearly
(satisfied automatically by every saturated finite free integral lattice). -/
@[expose]
def IsChaiFaltingsFaithful {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S) : Prop :=
  ∃ (d : ℕ) (jetComp : Fin d → Fin (k₁ - k₂ + 1)) (jetIndex : Fin d → HalfIntSym2Pos)
    (jetBasis : Fin d → M₀),
    ∀ f : M₀, ∑ α : Fin d, ((qExp f (jetComp α)).coeff (jetIndex α)) • jetBasis α = f

/-- **Saturated Basis Criterion**: if $M_0$ admits a finite $S$-basis `b : Fin d → M₀` and jet
modes `(jetComp α, jetIndex α)` evaluating to the Kronecker delta on `b`, then `qExp` satisfies
`IsChaiFaltingsFaithful`. -/
theorem isChaiFaltingsFaithful_of_basis_modes {k₁ k₂ d : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S)
    (b : Module.Basis (Fin d) S M₀)
    (jetComp : Fin d → Fin (k₁ - k₂ + 1)) (jetIndex : Fin d → HalfIntSym2Pos)
    (hdelta : ∀ α β : Fin d,
      (qExp (b β) (jetComp α)).coeff (jetIndex α) = if α = β then 1 else 0) :
    IsChaiFaltingsFaithful qExp := by
  refine ⟨d, jetComp, jetIndex, b, fun f ↦ ?_⟩
  have hcoeff : ∀ α : Fin d, (qExp f (jetComp α)).coeff (jetIndex α) = b.repr f α := by
    intro α
    conv_lhs => rw [← b.sum_repr f]
    rw [map_sum, Finset.sum_apply, SiegelQExp.coeff_sum]
    rw [Finset.sum_eq_single α]
    · rw [map_smul, Pi.smul_apply, SiegelQExp.coeff_smul, hdelta α α, ite_eq_left rfl, mul_one]
    · intro β _ hβα
      rw [map_smul, Pi.smul_apply, SiegelQExp.coeff_smul, hdelta α β, ite_eq_right hβα.symm,
        mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
  simp_rw [hcoeff]
  exact b.sum_repr f

/-- Module-valued $q$-expansion space `Fin (k₁ - k₂ + 1) → HalfIntSym2Pos → M` for any $S$-module
`M`. -/
abbrev SiegelModuleQExp (k₁ k₂ : ℕ) (M : Type*) : Type _ :=
  Fin (k₁ - k₂ + 1) → HalfIntSym2Pos → M

/-- Coefficientwise pushforward of `SiegelModuleQExp k₁ k₂ M` along an $S$-linear map
`φ : M →ₗ[S] M'`. -/
@[expose]
def moduleQExpMap {k₁ k₂ : ℕ} {S M M' : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (φ : M →ₗ[S] M') : SiegelModuleQExp k₁ k₂ M →ₗ[S] SiegelModuleQExp k₁ k₂ M' where
  toFun F j T := φ (F j T)
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ map_add φ _ _
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ map_smul φ _ _

@[simp]
theorem moduleQExpMap_apply {k₁ k₂ : ℕ} {S M M' : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (φ : M →ₗ[S] M') (F : SiegelModuleQExp k₁ k₂ M) (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos) :
    moduleQExpMap φ F j T = φ (F j T) :=
  rfl

theorem moduleQExpMap_injective {k₁ k₂ : ℕ} {S M M' : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    {φ : M →ₗ[S] M'} (hφ : Function.Injective φ) :
    Function.Injective (moduleQExpMap (k₁ := k₁) (k₂ := k₂) φ) := by
  intro F G h
  funext j T
  exact hφ (congrFun (congrFun h j) T)

/-- Algebraic $q$-expansion homomorphism on base-changed bundle sections `M₀ ⊗[S] M` for any
$S$-module `M`, sending `f ⊗ₜ m` to `(j, T) ↦ a_j(T; f) • m`. -/
@[expose]
noncomputable def bundleQExp {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S) (M : Type w) [AddCommGroup M] [Module S M] :
    (M₀ ⊗[S] M) →ₗ[S] SiegelModuleQExp k₁ k₂ M :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun m j T ↦ ((qExp f j).coeff T) • m
          map_add' := fun m₁ m₂ ↦ funext fun j ↦ funext fun T ↦ smul_add _ m₁ m₂
          map_smul' := fun s m ↦ funext fun j ↦ funext fun T ↦ smul_comm _ s m }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro m; funext j T
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, map_add,
          SiegelQExp.coeff_add, add_smul]
      map_smul' := fun s f ↦ by
        apply LinearMap.ext; intro m; funext j T
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, map_smul,
          SiegelQExp.coeff_smul, mul_smul, RingHom.id_apply] }

@[simp]
theorem bundleQExp_tmul {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S) (M : Type w) [AddCommGroup M] [Module S M]
    (f : M₀) (m : M) (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos) :
    bundleQExp qExp M (f ⊗ₜ[S] m) j T = ((qExp f j).coeff T) • m :=
  rfl

/-- Functoriality of `bundleQExp` under `LinearMap.lTensor M₀ φ` for any $S$-linear map
`φ : M →ₗ[S] M'`. -/
theorem bundleQExp_lTensor {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S)
    {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (φ : M →ₗ[S] M') (x : M₀ ⊗[S] M) :
    bundleQExp qExp M' (LinearMap.lTensor M₀ φ x) = moduleQExpMap φ (bundleQExp qExp M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f m =>
    funext j T
    simp only [LinearMap.lTensor_tmul, bundleQExp_tmul, moduleQExpMap_apply, map_smul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Algebraic $q$-expansion homomorphism on base-changed sections `M₀ ⊗[S] R` landing in the
genuine vector-valued $q$-expansion ring `SiegelVecQExp k₁ k₂ R`, for any $S$-algebra `R`. -/
@[expose]
noncomputable def bundleQExpAlg {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S)
    (R : Type w) [CommRing R] [Algebra S R] :
    (M₀ ⊗[S] R) →+ SiegelVecQExp k₁ k₂ R where
  toFun x j := ⟨fun T ↦ bundleQExp qExp R x j T⟩
  map_zero' := by funext j; ext T; simp
  map_add' x y := by funext j; ext T; simp [map_add]

@[simp]
theorem coeff_bundleQExpAlg {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S)
    (R : Type w) [CommRing R] [Algebra S R]
    (x : M₀ ⊗[S] R) (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos) :
    (bundleQExpAlg qExp R x j).coeff T = bundleQExp qExp R x j T :=
  rfl

theorem coeff_bundleQExpAlg_tmul {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S)
    (R : Type w) [CommRing R] [Algebra S R]
    (f : M₀) (r : R) (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos) :
    (bundleQExpAlg qExp R (f ⊗ₜ[S] r) j).coeff T =
      algebraMap S R ((qExp f j).coeff T) * r := by
  rw [coeff_bundleQExpAlg, bundleQExp_tmul, Algebra.smul_def]

/-- Exact base-change commutation of `bundleQExpAlg` along any $S$-algebra homomorphism
`φ : R₁ →ₐ[S] R₂`. -/
theorem bundleQExpAlg_baseChange {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S)
    {R₁ R₂ : Type*} [CommRing R₁] [Algebra S R₁] [CommRing R₂] [Algebra S R₂]
    (φ : R₁ →ₐ[S] R₂) (x : M₀ ⊗[S] R₁) :
    bundleQExpAlg qExp R₂ (LinearMap.lTensor M₀ φ.toLinearMap x) =
      vecQExpMap φ.toRingHom (bundleQExpAlg qExp R₁ x) := by
  funext j; ext T
  rw [coeff_bundleQExpAlg, vecQExpMap_apply, coeff_bundleQExpAlg, bundleQExp_lTensor]
  rfl

/-- Canonical pushforward of sections over an $S$-submodule `R₀ ≤ R` into sections over `R`. -/
@[expose]
noncomputable def bundleSubmoduleLift {S : Type u} [CommRing S]
    (M₀ : Type v) [AddCommGroup M₀] [Module S M₀]
    {R : Type*} [AddCommGroup R] [Module S R] (R₀ : Submodule S R) :
    (M₀ ⊗[S] R₀) →ₗ[S] (M₀ ⊗[S] R) :=
  LinearMap.lTensor M₀ R₀.subtype

/-- Canonical scalar-extension map `M₀ → M₀ ⊗[S] R` sending `f ↦ f ⊗ₜ 1`. -/
@[expose]
noncomputable def bundleBaseChange {S : Type u} [CommRing S]
    (M₀ : Type v) [AddCommGroup M₀] [Module S M₀]
    (R : Type*) [CommRing R] [Algebra S R] :
    M₀ →ₗ[S] (M₀ ⊗[S] R) where
  toFun f := f ⊗ₜ[S] (1 : R)
  map_add' f₁ f₂ := TensorProduct.add_tmul f₁ f₂ 1
  map_smul' s f := by simp [TensorProduct.smul_tmul']

@[simp]
theorem bundleBaseChange_apply {S : Type u} [CommRing S]
    (M₀ : Type v) [AddCommGroup M₀] [Module S M₀]
    (R : Type*) [CommRing R] [Algebra S R] (f : M₀) :
    bundleBaseChange M₀ R f = f ⊗ₜ[S] (1 : R) :=
  rfl

end VectorValuedQExpAndBundle

/-! ### 3. The Chai--Faltings Arithmetic $q$-Expansion Principle -/

section ChaiFaltingsQExpansionPrinciple

/-- **Chai--Faltings Universal Injectivity Theorem**: under `IsChaiFaltingsFaithful qExp`, the
algebraic $q$-expansion homomorphism `bundleQExp qExp M` is injective for **every** $S$-module `M`
(arbitrary characteristic, flat, torsion, or quotient $R / \varpi^r R$). -/
theorem chaiFaltings_qExp_injective {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    (M : Type w) [AddCommGroup M] [Module S M] :
    Function.Injective (bundleQExp qExp M) := by
  obtain ⟨d, jetComp, jetIndex, jetBasis, hrec⟩ := hq
  let retract : SiegelModuleQExp k₁ k₂ M →ₗ[S] (M₀ ⊗[S] M) :=
    { toFun := fun F ↦ ∑ α : Fin d, (jetBasis α) ⊗ₜ[S] (F (jetComp α) (jetIndex α))
      map_add' := fun F G ↦ by
        simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun s F ↦ by
        simp only [Pi.smul_apply, TensorProduct.tmul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hleft : retract.comp (bundleQExp qExp M) = LinearMap.id := by
    apply TensorProduct.ext'
    intro f m
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, retract,
      LinearMap.coe_mk, AddHom.coe_mk, bundleQExp_tmul]
    have hsmul : ∀ α : Fin d,
        (jetBasis α) ⊗ₜ[S] (((qExp f (jetComp α)).coeff (jetIndex α)) • m) =
          (((qExp f (jetComp α)).coeff (jetIndex α)) • jetBasis α) ⊗ₜ[S] m :=
      fun α ↦ by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp_rw [hsmul, ← TensorProduct.sum_tmul, hrec f]
  intro x y hxy
  have hret := congrArg retract hxy
  simpa using (LinearMap.congr_fun hleft x).symm.trans (hret.trans (LinearMap.congr_fun hleft y))

/-- Universal injectivity of `bundleQExpAlg qExp R : (M₀ ⊗[S] R) →+ SiegelVecQExp k₁ k₂ R` for
every $S$-algebra `R`. -/
theorem chaiFaltings_qExpAlg_injective {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    (R : Type w) [CommRing R] [Algebra S R] :
    Function.Injective (bundleQExpAlg qExp R) := by
  intro x y hxy
  refine chaiFaltings_qExp_injective hq R ?_
  funext j T
  exact congrArg (fun H : SiegelVecQExp k₁ k₂ R ↦ (H j).coeff T) hxy

/-- **Flat Base-Change Injectivity Theorem**: for any injective finitely supported $q$-expansion
map `ι : M₀ →ₗ[S] ((Fin (k₁ - k₂ + 1) × HalfIntSym2Pos) →₀ S)` and any flat $S$-module `M`
(`[Module.Flat S M]`), base change `LinearMap.rTensor M ι` remains injective automatically
without requiring a finite jet retraction. -/
theorem chaiFaltings_flat_baseChange_injective {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {ι : M₀ →ₗ[S] ((Fin (k₁ - k₂ + 1) × HalfIntSym2Pos) →₀ S)} (hι : Function.Injective ι)
    (M : Type w) [AddCommGroup M] [Module S M] [Module.Flat S M] :
    Function.Injective (LinearMap.rTensor M ι) :=
  Module.Flat.rTensor_preserves_injective_linearMap ι hι

/-- Injectivity of `bundleSubmoduleLift M₀ R₀ : (M₀ ⊗[S] R₀) → (M₀ ⊗[S] R)` for EVERY submodule
`R₀ ≤ R` (without any flatness assumption on `R` or `R₀`) under `IsChaiFaltingsFaithful qExp`. -/
theorem bundleSubmoduleLift_injective {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    {R : Type*} [AddCommGroup R] [Module S R] (R₀ : Submodule S R) :
    Function.Injective (bundleSubmoduleLift M₀ R₀) := by
  intro x y hxy
  have hqxy := congrArg (bundleQExp qExp R) hxy
  rw [bundleSubmoduleLift, bundleQExp_lTensor, bundleQExp_lTensor] at hqxy
  exact chaiFaltings_qExp_injective hq R₀
    (moduleQExpMap_injective (Submodule.injective_subtype R₀) hqxy)

/-- **Chai--Faltings Arithmetic $q$-Expansion Descent Principle** (Faltings--Chai 1990, Thm. V.1.5):
for any faithful section map `qExp` over $S$ (e.g. $S = \mathbb{Z}[1/N]$), any $S$-module `R`
(in particular any $\mathbb{Z}[1/N]$-algebra `R`), and any $S$-submodule `R₀ ≤ R`, a section
`F : M₀ ⊗[S] R` descends to `M₀ ⊗[S] R₀` if and only if EVERY Fourier coefficient
`bundleQExp qExp R F j T` lies in `R₀`. -/
theorem chaiFaltings_qExp_submodule_descent_iff {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    {R : Type*} [AddCommGroup R] [Module S R] (R₀ : Submodule S R) (F : M₀ ⊗[S] R) :
    (∃ F₀ : M₀ ⊗[S] R₀, bundleSubmoduleLift M₀ R₀ F₀ = F) ↔
      ∀ (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos), bundleQExp qExp R F j T ∈ R₀ := by
  constructor
  · rintro ⟨F₀, rfl⟩ j T
    rw [bundleSubmoduleLift, bundleQExp_lTensor, moduleQExpMap_apply]
    exact (bundleQExp qExp R₀ F₀ j T).2
  · intro hmem
    have hvan : LinearMap.lTensor M₀ R₀.mkQ F = 0 := by
      apply chaiFaltings_qExp_injective hq (R ⧸ R₀)
      rw [map_zero, bundleQExp_lTensor]
      funext j T
      rw [moduleQExpMap_apply, Pi.zero_apply, Pi.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hmem j T
    have hker : F ∈ LinearMap.ker (LinearMap.lTensor M₀ R₀.mkQ) := LinearMap.mem_ker.mpr hvan
    rw [lTensor_mkQ] at hker
    exact LinearMap.mem_range.mp hker

/-- **Unique Descent (`∃!`) over any $\mathbb{Z}[1/N]$-Submodule `R₀ ≤ R`**: whenever every
$q$-expansion coefficient of `F : M₀ ⊗[S] R` belongs to `R₀`, there exists a **unique** section
`F₀ : M₀ ⊗[S] R₀` lifting `F`. -/
theorem chaiFaltings_qExp_submodule_existsUnique {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    {R : Type*} [AddCommGroup R] [Module S R] (R₀ : Submodule S R) {F : M₀ ⊗[S] R}
    (hmem : ∀ (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos), bundleQExp qExp R F j T ∈ R₀) :
    ∃! F₀ : M₀ ⊗[S] R₀, bundleSubmoduleLift M₀ R₀ F₀ = F := by
  obtain ⟨F₀, hF₀⟩ := (chaiFaltings_qExp_submodule_descent_iff hq R₀ F).mpr hmem
  exact ⟨F₀, hF₀, fun G hG ↦ bundleSubmoduleLift_injective hq R₀ (hG.trans hF₀.symm)⟩

/-- **Algebra-Valued Unique Submodule Descent**: specialization of
`chaiFaltings_qExp_submodule_existsUnique` to `bundleQExpAlg qExp R` for any $S$-algebra `R` and
$S$-submodule `R₀ ≤ R`. -/
theorem chaiFaltings_qExpAlg_submodule_existsUnique {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    {R : Type*} [CommRing R] [Algebra S R] (R₀ : Submodule S R) {F : M₀ ⊗[S] R}
    (hmem : ∀ (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos),
      (bundleQExpAlg qExp R F j).coeff T ∈ R₀) :
    ∃! F₀ : M₀ ⊗[S] R₀, bundleSubmoduleLift M₀ R₀ F₀ = F :=
  chaiFaltings_qExp_submodule_existsUnique hq R₀ hmem

/-- **Integral Subalgebra Descent (`S ↪ R`, e.g., $\mathbb{Z}[1/N] \hookrightarrow \mathbb{Q}$)**:
when `algebraMap S R` is injective, a section `F : M₀ ⊗[S] R` descends uniquely to a base integral
section `f₀ : M₀` (`f₀ ⊗ₜ 1 = F`) if and only if every Fourier coefficient of `F` lies in the
image of `S → R`. -/
theorem chaiFaltings_qExp_subring_descent_iff {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    {R : Type*} [CommRing R] [Algebra S R] (hinj : Function.Injective (algebraMap S R))
    (F : M₀ ⊗[S] R) :
    (∃ f₀ : M₀, bundleBaseChange M₀ R f₀ = F) ↔
      ∀ (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos),
        (bundleQExpAlg qExp R F j).coeff T ∈ Set.range (algebraMap S R) := by
  let R₀ : Submodule S R := LinearMap.range (Algebra.linearMap S R)
  have hrange : ∀ r : R, r ∈ R₀ ↔ r ∈ Set.range (algebraMap S R) := fun _ ↦ LinearMap.mem_range
  have hconv : ∀ (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos),
      (bundleQExpAlg qExp R F j).coeff T = bundleQExp qExp R F j T := fun _ _ ↦ rfl
  simp_rw [hconv, ← hrange]
  rw [← chaiFaltings_qExp_submodule_descent_iff hq R₀ F]
  let eS : S ≃ₗ[S] R₀ := LinearEquiv.ofInjective (Algebra.linearMap S R) hinj
  have hsub_eq : R₀.subtype.comp eS.toLinearMap = Algebra.linearMap S R := by ext1; rfl
  have heS_comp : eS.toLinearMap.comp eS.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ eS.apply_symm_apply x
  have hbase : ∀ f₀ : M₀,
      LinearMap.lTensor M₀ (Algebra.linearMap S R) ((TensorProduct.rid S M₀).symm f₀) =
        bundleBaseChange M₀ R f₀ := fun f₀ ↦ by
    change LinearMap.lTensor M₀ (Algebra.linearMap S R) (f₀ ⊗ₜ[S] (1 : S)) = f₀ ⊗ₜ[S] (1 : R)
    simp
  constructor
  · rintro ⟨f₀, rfl⟩
    refine ⟨LinearMap.lTensor M₀ eS.toLinearMap ((TensorProduct.rid S M₀).symm f₀), ?_⟩
    rw [bundleSubmoduleLift, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hsub_eq, hbase]
  · rintro ⟨F₀, rfl⟩
    refine ⟨TensorProduct.rid S M₀ (LinearMap.lTensor M₀ eS.symm.toLinearMap F₀), ?_⟩
    rw [← hbase, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← hsub_eq, LinearMap.comp_assoc, heS_comp, LinearMap.comp_id]
    rfl

/-- Uniqueness of integral descent along any injective algebra map `S ↪ R`. -/
theorem bundleBaseChange_injective {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    {R : Type*} [CommRing R] [Algebra S R] (hinj : Function.Injective (algebraMap S R)) :
    Function.Injective (bundleBaseChange (S := S) M₀ R) := by
  intro f₁ f₂ h
  have hqeq := congrArg (bundleQExpAlg qExp R) h
  have h1 : bundleQExp qExp S (f₁ ⊗ₜ[S] (1 : S)) = bundleQExp qExp S (f₂ ⊗ₜ[S] (1 : S)) := by
    funext j T
    have hc := congrArg (fun H : SiegelVecQExp k₁ k₂ R ↦ (H j).coeff T) hqeq
    simp only [bundleBaseChange_apply, coeff_bundleQExpAlg_tmul, mul_one] at hc
    simpa only [bundleQExp_tmul, smul_eq_mul, mul_one] using hinj hc
  have htmul := chaiFaltings_qExp_injective hq S h1
  simpa using congrArg (TensorProduct.rid S M₀) htmul

/-- **Exact Commutation of Reduction Mod $\varpi^r$ with $q$-Expansion**: for any $S$-algebra `R`,
any element `ϖ : R`, and any exponent `r : ℕ`, reducing bundle sections modulo $(\varpi^r)$
commutes identically with coefficientwise reduction of Siegel $q$-expansions modulo $(\varpi^r)$.
-/
theorem chaiFaltings_qExp_mod_pow_comm {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S)
    {R : Type*} [CommRing R] [Algebra S R] (ϖ : R) (r : ℕ) (F : M₀ ⊗[S] R) :
    bundleQExpAlg qExp (R ⧸ Ideal.span {ϖ ^ r})
        (LinearMap.lTensor M₀ (Ideal.Quotient.mkₐ S (Ideal.span {ϖ ^ r})).toLinearMap F) =
      vecQExpMap (Ideal.Quotient.mk (Ideal.span {ϖ ^ r})) (bundleQExpAlg qExp R F) :=
  bundleQExpAlg_baseChange qExp (Ideal.Quotient.mkₐ S (Ideal.span {ϖ ^ r})) F

/-- **Mod-$\varpi^r$ Vanishing and Congruence Equivalence**: under `IsChaiFaltingsFaithful qExp`,
a section `F : M₀ ⊗[S] R` vanishes modulo $(\varpi^r)$ if and only if every Fourier coefficient
$a_j(T; F)$ is divisible by $\varpi^r$. -/
theorem chaiFaltings_qExp_vanish_mod_pow_iff {k₁ k₂ : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k₁ k₂ S} (hq : IsChaiFaltingsFaithful qExp)
    {R : Type*} [CommRing R] [Algebra S R] (ϖ : R) (r : ℕ) (F : M₀ ⊗[S] R) :
    LinearMap.lTensor M₀ (Ideal.Quotient.mkₐ S (Ideal.span {ϖ ^ r})).toLinearMap F = 0 ↔
      ∀ (j : Fin (k₁ - k₂ + 1)) (T : HalfIntSym2Pos),
        ϖ ^ r ∣ (bundleQExpAlg qExp R F j).coeff T := by
  constructor
  · intro h0 j T
    have hq0 := congrArg (bundleQExpAlg qExp (R ⧸ Ideal.span {ϖ ^ r})) h0
    rw [chaiFaltings_qExp_mod_pow_comm, map_zero] at hq0
    have hmem : (bundleQExpAlg qExp R F j).coeff T ∈ Ideal.span {ϖ ^ r} :=
      ((mem_vecQExpIdeal_iff (Ideal.span {ϖ ^ r}) (bundleQExpAlg qExp R F)).mpr hq0) j T
    exact Ideal.mem_span_singleton.mp hmem
  · intro hdvd
    apply chaiFaltings_qExpAlg_injective hq (R ⧸ Ideal.span {ϖ ^ r})
    rw [chaiFaltings_qExp_mod_pow_comm, map_zero]
    exact (mem_vecQExpIdeal_iff (Ideal.span {ϖ ^ r}) (bundleQExpAlg qExp R F)).mp fun j T ↦
      Ideal.mem_span_singleton.mpr (hdvd j T)

/-- **Scalar-Weight Bridge to Lan's `PelCuspAtlas`**: every scalar-weight $(k, k)$ section map
`qExp : M₀ →ₗ[S] SiegelVecQExp k k S` induces a canonical genus-$2$
`PelCuspAtlas ℤ 2 S Unit Unit M₀` whose Fourier--Jacobi coefficients at
`halfIntSym2PosToUpperMat T` recover `(qExp f 0).coeff T`. -/
@[expose]
noncomputable def toPelCuspAtlas {k : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k k S) : PelCuspAtlas ℤ 2 S Unit Unit M₀ where
  cuspComp _ := ()
  fjBase _ :=
    { toFun := fun f ↦
        ⟨fun M ↦
          if h : 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ M 1 0 = 0 ∧ M 0 1 ^ 2 ≤ 4 * M 0 0 * M 1 1 then
            (qExp f ⟨0, by omega⟩).coeff
              (HalfIntSym2Pos.mk (M 0 0).toNat (M 0 1) (M 1 1).toNat (by
                rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.1]; exact h.2.2.2))
          else 0⟩
      map_add' := fun f₁ f₂ ↦ by
        apply ext_expansion; intro M
        rw [coeff_add_expansion]
        by_cases h : 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ M 1 0 = 0 ∧ M 0 1 ^ 2 ≤ 4 * M 0 0 * M 1 1
        · simp only [dite_eq_left h, map_add, Pi.add_apply, SiegelQExp.coeff_add]
        · simp only [dite_eq_right h, add_zero]
      map_smul' := fun s f ↦ by
        apply ext_expansion; intro M
        rw [RingHom.id_apply, coeff_smul_expansion]
        by_cases h : 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ M 1 0 = 0 ∧ M 0 1 ^ 2 ≤ 4 * M 0 0 * M 1 1
        · simp only [dite_eq_left h, map_smul, Pi.smul_apply, SiegelQExp.coeff_smul, smul_eq_mul]
        · simp only [dite_eq_right h, smul_zero] }

@[simp]
theorem toPelCuspAtlas_coeff_halfInt {k : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    (qExp : M₀ →ₗ[S] SiegelVecQExp k k S) (f : M₀) (T : HalfIntSym2Pos) :
    ((toPelCuspAtlas qExp).fjBase () f).coeff (halfIntSym2PosToUpperMat T) =
      (qExp f ⟨0, by omega⟩).coeff T := by
  have hcond : 0 ≤ halfIntSym2PosToUpperMat T 0 0 ∧ 0 ≤ halfIntSym2PosToUpperMat T 1 1 ∧
      halfIntSym2PosToUpperMat T 1 0 = 0 ∧
      halfIntSym2PosToUpperMat T 0 1 ^ 2 ≤
        4 * halfIntSym2PosToUpperMat T 0 0 * halfIntSym2PosToUpperMat T 1 1 :=
    ⟨Int.natCast_nonneg T.n, Int.natCast_nonneg T.m, rfl, T.r_sq_le⟩
  dsimp only [toPelCuspAtlas, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_left hcond]
  congr 1

/-- Faithfulness transfer: every Chai--Faltings faithful scalar-weight section map satisfies
`NumberTheory.ShimuraVarieties.HasFaithfulCusps` on `toPelCuspAtlas qExp`. -/
theorem hasFaithfulCusps_toPelCuspAtlas {k : ℕ} {S : Type u} [CommRing S]
    {M₀ : Type v} [AddCommGroup M₀] [Module S M₀]
    {qExp : M₀ →ₗ[S] SiegelVecQExp k k S} (hq : IsChaiFaltingsFaithful qExp) :
    HasFaithfulCusps (toPelCuspAtlas qExp) (fun _ ↦ ()) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
  obtain ⟨d, jetComp, jetIndex, jetBasis, hrec⟩ := hq
  refine ⟨d, fun α ↦ halfIntSym2PosToUpperMat (jetIndex α), jetBasis, fun f ↦ ?_⟩
  have hcomp : ∀ α : Fin d, jetComp α = ⟨0, by omega⟩ := fun α ↦
    Fin.ext (by have := (jetComp α).isLt; omega)
  simp_rw [toPelCuspAtlas_coeff_halfInt]
  simpa only [hcomp] using hrec f

end ChaiFaltingsQExpansionPrinciple

/-! ### 4. Concrete Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Even $A_2$-lattice quadratic form $Q_{A_2}(x, y) = x^2 + x y + y^2$ (positive definite,
discriminant $3$). -/
@[expose]
def quadA2 (x y : ℤ) : ℤ :=
  x ^ 2 + x * y + y ^ 2

/-- Associated bilinear form $B_{A_2}((x_1, y_1), (x_2, y_2)) = 2 x_1 x_2 + x_1 y_2 + y_1 x_2 +
2 y_1 y_2$. -/
@[expose]
def bilinA2 (x₁ y₁ x₂ y₂ : ℤ) : ℤ :=
  2 * x₁ * x₂ + x₁ * y₂ + y₁ * x₂ + 2 * y₁ * y₂

/-- Coordinate bound for the positive-definite $A_2$ lattice: $x^2 + x y + y^2 = n \implies
|x|, |y| \le 2 n$. -/
theorem abs_le_of_quadA2_eq {x y : ℤ} {n : ℕ} (h : quadA2 x y = (n : ℤ)) :
    -(2 * (n : ℤ)) ≤ x ∧ x ≤ 2 * (n : ℤ) ∧ -(2 * (n : ℤ)) ≤ y ∧ y ≤ 2 * (n : ℤ) := by
  have h1 : 3 * x ^ 2 ≤ 4 * (n : ℤ) := by
    have : (2 * y + x) ^ 2 + 3 * x ^ 2 = 4 * quadA2 x y := by unfold quadA2; ring
    nlinarith [sq_nonneg (2 * y + x)]
  have h2 : 3 * y ^ 2 ≤ 4 * (n : ℤ) := by
    have : (2 * x + y) ^ 2 + 3 * y ^ 2 = 4 * quadA2 x y := by unfold quadA2; ring
    nlinarith [sq_nonneg (2 * x + y)]
  have hsqx : x ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [Int.natCast_nonneg n]
  have hsqy : y ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [Int.natCast_nonneg n]
  have hnn : (0 : ℤ) ≤ 2 * (n : ℤ) := by positivity
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Finite representation shell `{(x, y) ∈ ℤ² | x² + x y + y² = n}` of the $A_2$ lattice. -/
@[expose]
def shellA2 (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
    fun v ↦ quadA2 v.1 v.2 = (n : ℤ)

/-- **Genus-$2$ Positive-Definite Theta Series of the $A_2$ Lattice**
$\Theta_{A_2}^{(2)}(Z) = \sum_{T \in \Lambda_2^+} r_{A_2}(T) q^T \in \mathbb{Z}\llbracket
\Lambda_2^+ \rrbracket$, where $r_{A_2}(n, r, m) = \#\{(v_1, v_2) \in A_2^2 \mid
Q_{A_2}(v_1) = n,\ B_{A_2}(v_1, v_2) = r,\ Q_{A_2}(v_2) = m\}$. -/
@[expose]
def thetaA2QExp : SiegelQExp ℤ :=
  ⟨fun T ↦
    ((((shellA2 T.n) ×ˢ (shellA2 T.m)).filter
      fun p ↦ bilinA2 p.1.1 p.1.2 p.2.1 p.2.2 = T.r).card : ℤ)⟩

/-- Exact leading integral Fourier coefficients of the genus-$2$ $A_2$-lattice theta series:
$a(0) = 1$, $a(1, 0, 0) = 6$, $a(1, 1, 1) = 12$, $a(1, 0, 1) = 0$ (no orthogonal root pairs in
$A_2$), and $a(1, 2, 1) = 6$. -/
theorem thetaA2QExp_coeff_values :
    thetaA2QExp.coeff 0 = 1 ∧
    thetaA2QExp.coeff (HalfIntSym2Pos.klingenDiag 1) = 6 ∧
    thetaA2QExp.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) = 12 ∧
    thetaA2QExp.coeff HalfIntSym2Pos.diagOne = 0 ∧
    thetaA2QExp.coeff (HalfIntSym2Pos.mk 1 2 1 (by norm_num)) = 6 ∧
    SiegelQExp.phi0 thetaA2QExp = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete rank-$2$ integral $q$-expansion map over $\mathbb{Z}[1/N]$ spanned by the genus-$2$
$A_2$-theta series `thetaA2QExp` ($\Phi_0 = 1$, $a(1, 1, 1) = 12$) and Igusa's cusp form
`igusaChi10QExp` ($\Phi_0 = 0$, $a(1, 1, 1) = 1$). -/
@[expose]
noncomputable def igusaThetaQExpMap (N : ℕ) :
    (Fin 2 → SiegelBaseRing N) →ₗ[SiegelBaseRing N] SiegelVecQExp 10 10 (SiegelBaseRing N) where
  toFun v _ :=
    v 0 • SiegelQExp.map (intToSiegelBase N) thetaA2QExp +
    v 1 • SiegelQExp.map (intToSiegelBase N) igusaChi10QExp
  map_add' v w := by
    funext _; ext T
    simp only [Pi.add_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul]
    ring
  map_smul' c v := by
    funext _; ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SiegelQExp.coeff_add,
      SiegelQExp.coeff_smul]
    ring

/-- **Zero-Hypothesis Ground Realization 1 (Rank-$2$ Chai--Faltings Model over $\mathbb{Z}[1/N]$)**:
for every neat level $N \ge 3$:
1. `(siegelTwoLattice, siegelTwoCone, siegelFlipCone, .siegelZeroCusp)` is an admissible smooth
   toroidal boundary datum over $\mathbb{Z}[1/N]$;
2. `igusaThetaQExpMap N` is `IsChaiFaltingsFaithful` over $\mathbb{Z}[1/N]$;
3. `bundleQExpAlg (igusaThetaQExpMap N) R` is injective for EVERY $\mathbb{Z}[1/N]$-algebra $R$;
4. reduction mod $\varpi^r$ vanishes iff every Fourier coefficient is divisible by $\varpi^r$. -/
theorem igusaThetaQExpMap_ground_realization {N : ℕ} (hN : 3 ≤ N) :
    IsArithmeticToroidalDatum N siegelTwoLattice siegelTwoCone siegelFlipCone .siegelZeroCusp ∧
    IsChaiFaltingsFaithful (igusaThetaQExpMap N) ∧
    (∀ (R : Type) [CommRing R] [Algebra (SiegelBaseRing N) R],
      Function.Injective (bundleQExpAlg (igusaThetaQExpMap N) R)) ∧
    (∀ (R : Type) [CommRing R] [Algebra (SiegelBaseRing N) R] (ϖ : R) (r : ℕ)
      (F : (Fin 2 → SiegelBaseRing N) ⊗[SiegelBaseRing N] R),
      LinearMap.lTensor (Fin 2 → SiegelBaseRing N)
          (Ideal.Quotient.mkₐ (SiegelBaseRing N) (Ideal.span {ϖ ^ r})).toLinearMap F = 0 ↔
        ∀ (j : Fin 1) (T : HalfIntSym2Pos),
          ϖ ^ r ∣ (bundleQExpAlg (igusaThetaQExpMap N) R F j).coeff T) := by
  have hθ := thetaA2QExp_coeff_values
  have hχ := igusaChi10QExp_coeff_values
  have hχ0 : igusaChi10QExp.coeff 0 = 0 := isCuspidal_igusaChi10QExp.2.2
  have hfaith : IsChaiFaltingsFaithful (igusaThetaQExpMap N) := by
    let T₀ : HalfIntSym2Pos := 0
    let T₁ : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
    let e₀ : Fin 2 → SiegelBaseRing N := ![1, -12]
    let e₁ : Fin 2 → SiegelBaseRing N := ![0, 1]
    refine ⟨2, fun _ ↦ ⟨0, by omega⟩, ![T₀, T₁], ![e₀, e₁], fun v ↦ ?_⟩
    rw [Fin.sum_univ_two]
    have hc0 : (igusaThetaQExpMap N v ⟨0, by omega⟩).coeff T₀ = v 0 := by
      change v 0 * intToSiegelBase N (thetaA2QExp.coeff 0) +
        v 1 * intToSiegelBase N (igusaChi10QExp.coeff 0) = v 0
      rw [hθ.1, hχ0, map_one, map_zero, mul_one, mul_zero, add_zero]
    have hc1 : (igusaThetaQExpMap N v ⟨0, by omega⟩).coeff T₁ =
        v 0 * (12 : SiegelBaseRing N) + v 1 := by
      change v 0 * intToSiegelBase N (thetaA2QExp.coeff T₁) +
        v 1 * intToSiegelBase N (igusaChi10QExp.coeff T₁) = _
      rw [hθ.2.2.1, hχ.1, map_one, mul_one]
      have h12 : intToSiegelBase N (12 : ℤ) = (12 : SiegelBaseRing N) := by rw [map_ofNat]
      rw [h12]
    funext i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc0, hc1, e₀, e₁]
    fin_cases i <;> simp
  exact ⟨isArithmeticToroidalDatum_canonical hN, hfaith,
    fun R _ _ ↦ chaiFaltings_qExpAlg_injective hfaith R,
    fun R _ _ ϖ r F ↦ chaiFaltings_qExp_vanish_mod_pow_iff hfaith ϖ r F⟩

/-- Concrete vector-valued regular-weight `(6, 3)` (`Fin 4` fiber = `Sym³ ⊗ det³`) integral
$q$-expansion map over $\mathbb{Z}[1/N]$, with fiber-graded `igusaChi10QExp` sections. -/
@[expose]
noncomputable def regularWeight63QExpMap (N : ℕ) :
    (Fin 4 → SiegelBaseRing N) →ₗ[SiegelBaseRing N] SiegelVecQExp 6 3 (SiegelBaseRing N) where
  toFun v j := v j • SiegelQExp.map (intToSiegelBase N) igusaChi10QExp
  map_add' v w := by
    funext j; ext T
    simp only [Pi.add_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul]; ring
  map_smul' c v := by
    funext j; ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SiegelQExp.coeff_smul]; ring

/-- **Zero-Hypothesis Ground Realization 2 (Vector-Valued Regular Weight `(6, 3)` Descent)**:
for every level $N : \mathbb{N}$, `regularWeight63QExpMap N` is `IsChaiFaltingsFaithful`, every
section in its image is cuspidal, and `bundleQExpAlg` is universally injective over every
$\mathbb{Z}[1/N]$-algebra $R$. -/
theorem regularWeight63QExpMap_ground_realization (N : ℕ) :
    IsChaiFaltingsFaithful (regularWeight63QExpMap N) ∧
    (∀ v : Fin 4 → SiegelBaseRing N, IsVecCuspidal (regularWeight63QExpMap N v)) ∧
    (∀ (R : Type) [CommRing R] [Algebra (SiegelBaseRing N) R],
      Function.Injective (bundleQExpAlg (regularWeight63QExpMap N) R)) := by
  have hχ1 := igusaChi10QExp_coeff_values.1
  have hfaith : IsChaiFaltingsFaithful (regularWeight63QExpMap N) := by
    let T₁ : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 1 1 (by norm_num)
    refine isChaiFaltingsFaithful_of_basis_modes (regularWeight63QExpMap N)
      (Pi.basisFun (SiegelBaseRing N) (Fin 4)) id (fun _ ↦ T₁) fun α β ↦ ?_
    change Pi.basisFun (SiegelBaseRing N) (Fin 4) β α *
        intToSiegelBase N (igusaChi10QExp.coeff T₁) = if α = β then 1 else 0
    rw [hχ1, map_one, mul_one, Pi.basisFun_apply, Pi.single_apply]
  have hcusp : ∀ v : Fin 4 → SiegelBaseRing N,
      IsVecCuspidal (regularWeight63QExpMap N v) := fun v j T hT ↦ by
    change v j * intToSiegelBase N (igusaChi10QExp.coeff T) = 0
    rw [isCuspidal_igusaChi10QExp.1 T hT, map_zero, mul_zero]
  exact ⟨hfaith, hcusp, fun R _ _ ↦ chaiFaltings_qExpAlg_injective hfaith R⟩

/-- **Sharpness Counterexample 1 (Bad Prime $p \mid N$ Fails $\mathbb{Z}$-Integrality)**:
for EVERY prime $p$ dividing the level $N$ ($N \ge 1$), the element $1/p \in \mathbb{Z}[1/N]$
produces a $\mathbb{Z}[1/N]$-integral section of `igusaThetaQExpMap N` whose $q$-expansion
coefficient $a(0) = 1/p \in \mathbb{Z}[1/N]$ does NOT lie in $\mathbb{Z}$ (demonstrating why
Chai--Faltings integrality requires inverting bad primes dividing $N$). -/
theorem badPrime_fails_int_descent {N p : ℕ} (hN : 1 ≤ N) (hp : p.Prime) (hpN : p ∣ N) :
    ∃ u : SiegelBaseRing N,
      u * intToSiegelBase N (p : ℤ) = 1 ∧
      let v : Fin 2 → SiegelBaseRing N := ![u, 0]
      (igusaThetaQExpMap N v ⟨0, by omega⟩).coeff 0 = u ∧
      u ∉ Set.range (intToSiegelBase N) := by
  obtain ⟨u, hu⟩ := (isUnit_prime_siegelBase_iff hp).mpr hpN
  refine ⟨(u⁻¹ : (SiegelBaseRing N)ˣ), ?_, ?_, ?_⟩
  · rw [← hu]; exact Units.inv_mul u
  · change (u⁻¹ : (SiegelBaseRing N)ˣ).1 * intToSiegelBase N (thetaA2QExp.coeff 0) +
      0 * intToSiegelBase N (igusaChi10QExp.coeff 0) = _
    rw [thetaA2QExp_coeff_values.1, map_one, mul_one, zero_mul, add_zero]
  · rintro ⟨a, ha⟩
    have h1 : intToSiegelBase N (a * (p : ℤ)) = intToSiegelBase N 1 := by
      rw [map_mul, ha, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hz : a * (p : ℤ) = 1 := intToSiegelBase_injective hN h1
    have hdvd : (p : ℤ) ∣ 1 := ⟨a, by linarith⟩
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

/-- **Sharpness Counterexample 2 (Indefinite Half-Integral Matrix Fails Koecher/Cone Positivity)**:
the half-integral symmetric matrix
$T_{\mathrm{indef}} = \bigl(\begin{smallmatrix} 1 & 3/2 \\ 3/2 & 1 \end{smallmatrix}\bigr)$
has positive diagonal entries $1, 1$ yet fails `IsHalfIntegralPsd`, fails `IsPsd`, and pairs
negatively ($-1 < 0$) against the rank-one ray `rankOneRay ![1, -1]`. -/
theorem indefiniteMatrix_fails_psd_and_cone :
    let T : HalfIntegralSymForm := ⟨1, 3, 1⟩
    ¬ IsHalfIntegralPsd T ∧
    ¬ IsPsd (toRealBinarySymForm T) ∧
    cuspPairing siegelTwoLattice (rankOneRay ![1, -1]) (halfIntegralFormToUpperMat T) = -1 := by
  intro T
  have hpair : cuspPairing siegelTwoLattice (rankOneRay ![1, -1])
      (halfIntegralFormToUpperMat T) = -1 := by
    rw [cuspPairing_rankOneRay_halfIntegralForm]; norm_num [T]
  have hnotpsd : ¬ IsHalfIntegralPsd T := by
    intro h
    have hnn := (isHalfIntegralPsd_iff_forall_rankOneRay_nonneg T).mp h 1 (-1)
    rw [hpair] at hnn; omega
  exact ⟨hnotpsd, fun hr ↦ hnotpsd ((isHalfIntegralPsd_iff_real_isPsd T).mpr hr), hpair⟩

/-- **Sharpness Counterexample 3 (Non-Saturated Sublattice Fails Mod-$2$ Injectivity)**:
for the rank-$1$ section map over $\mathbb{Z}$ sending $m \mapsto (2m) \cdot \chi_{10}$ (which IS
injective over $\mathbb{Z}$ and over the flat algebra $\mathbb{Q}$), base change to
$\mathbb{Z}/2\mathbb{Z}$ kills the entire $q$-expansion map so `bundleQExpAlg` fails injectivity
and `IsChaiFaltingsFaithful` fails (confirming sharpness of saturation for non-flat base change). -/
theorem nonSaturatedSublattice_fails_modTwo_injectivity :
    let qExp : ℤ →ₗ[ℤ] SiegelVecQExp 10 10 ℤ :=
      { toFun := fun m _ ↦ (2 * m) • igusaChi10QExp
        map_add' := fun a b ↦ by
          funext _; ext T
          simp only [Pi.add_apply, SiegelQExp.coeff_add, SiegelQExp.coeff_smul]; ring
        map_smul' := fun c a ↦ by
          funext _; ext T
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SiegelQExp.coeff_smul]; ring }
    Function.Injective qExp ∧
    ¬ Function.Injective (bundleQExpAlg qExp (ZMod 2)) ∧
    ¬ IsChaiFaltingsFaithful qExp := by
  intro qExp
  have hinjZ : Function.Injective qExp := by
    intro a b hab
    have h1 := congrArg (fun F : SiegelVecQExp 10 10 ℤ ↦
      (F ⟨0, by omega⟩).coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num))) hab
    change (2 * a) * igusaChi10QExp.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) =
      (2 * b) * igusaChi10QExp.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) at h1
    rw [igusaChi10QExp_coeff_values.1, mul_one, mul_one] at h1
    omega
  have hnotZ2 : ¬ Function.Injective (bundleQExpAlg qExp (ZMod 2)) := by
    intro hinj
    have hzero : bundleQExpAlg qExp (ZMod 2) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) =
        bundleQExpAlg qExp (ZMod 2) 0 := by
      funext j; ext T
      rw [map_zero, Pi.zero_apply, SiegelQExp.coeff_zero, coeff_bundleQExpAlg_tmul, mul_one]
      change (((2 * 1) * igusaChi10QExp.coeff T : ℤ) : ZMod 2) = 0
      simp only [mul_one, Int.cast_mul, Int.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    have h10 : ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0 := hinj hzero
    have h2 : (1 : ZMod 2) = 0 := by
      have := congrArg (TensorProduct.lid ℤ (ZMod 2)) h10
      simp at this
    exact one_ne_zero h2
  exact ⟨hinjZ, hnotZ2, fun hfaith ↦ hnotZ2 (chaiFaltings_qExpAlg_injective hfaith (ZMod 2))⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
