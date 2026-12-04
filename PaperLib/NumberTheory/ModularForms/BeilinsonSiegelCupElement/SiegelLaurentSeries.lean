/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelUnit
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.RingTheory.Cyclotomic.Basic
public import TauCeti.RingTheory.HahnSeries.Map

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Algebraic Laurent `q`-Expansions of Smoothed Siegel Units

This module constructs algebraic Laurent series representations over
`Localization.Away (N : TauCeti.Cyclotomic N)` for smoothed Siegel functions
`smoothedSiegelFunction c ![(a₀ : ℝ) / N, (a₁ : ℝ) / N]` at level `N ≥ 1`, and proves
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that under the
canonical complex embedding they agree identically with the analytic Laurent `q`-expansions at
`∞` (and at any cusp datum of scaling `1` and width `N`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.zetaUnit`: `ζ_N` as a unit in `TauCeti.Cyclotomic N`.
* `PaperLib.NumberTheory.ModularForms.cyclotomicAwayToComplex`: canonical embedding
  `Localization.Away (N : TauCeti.Cyclotomic N) →+* ℂ`.
* `PaperLib.NumberTheory.ModularForms.qProdSeries`: formal infinite `q`-product power series.
* `PaperLib.NumberTheory.ModularForms.smoothedSiegelOrder`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelPowerSeries`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelLaurentSeries`: algebraic Laurent series of a
  smoothed Siegel function and its valuation order.

## Main results

* `PaperLib.NumberTheory.ModularForms.zeta_pow_self`,
  `PaperLib.NumberTheory.ModularForms.isUnit_one_sub_zeta_zpow_away`: `ζ_N ^ N = 1` and
  invertibility of `1 - ζ_N ^ a` away from `N` whenever `¬ (N : ℤ) ∣ a`.
* `PaperLib.NumberTheory.ModularForms.isUnit_qProdSeries`,
  `PaperLib.NumberTheory.ModularForms.qExpansion_gProd`: invertibility for `b < N` and exact
  `q`-expansion matching.
* `PaperLib.NumberTheory.ModularForms.isUnit_smoothedSiegelLaurentSeries`: invertibility of
  `smoothedSiegelLaurentSeries`.
* `PaperLib.NumberTheory.ModularForms.map_smoothedSiegelLaurentSeries_eq_laurentQExpansion`,
  `map_smoothedSiegelLaurentSeries_eq_cuspDatum_laurentQExpansion`:
  matching with `TauCeti.UpperHalfPlane.laurentQExpansion` and
  `Subgroup.CompactifiedQuotient.laurentQExpansion`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Polynomial
open UpperHalfPlane hiding I
open TauCeti.RiemannSurface
open scoped MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ModularForms

/-! ### Cyclotomic Units and Localization Away from `N` -/

/-- The distinguished generator `ζ_N` in `TauCeti.Cyclotomic N` satisfies `ζ_N ^ N = 1`. -/
theorem zeta_pow_self (N : ℕ) [NeZero N] : TauCeti.Cyclotomic.zeta N ^ N = 1 :=
  TauCeti.Cyclotomic.complexEmbedding_injective <| by
    rw [map_pow, TauCeti.Cyclotomic.complexEmbedding_zeta, map_one]
    exact TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot.pow_eq_one

/-- The distinguished generator `ζ_N` bundled as a unit in `(TauCeti.Cyclotomic N)ˣ`. -/
def zetaUnit (N : ℕ) [NeZero N] : (TauCeti.Cyclotomic N)ˣ where
  val := TauCeti.Cyclotomic.zeta N
  inv := TauCeti.Cyclotomic.zeta N ^ (N - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos N), zeta_pow_self]
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos N), zeta_pow_self]

@[simp]
theorem coe_zetaUnit (N : ℕ) [NeZero N] :
    (zetaUnit N : TauCeti.Cyclotomic N) = TauCeti.Cyclotomic.zeta N := by
  rw [zetaUnit]

@[simp]
theorem zetaUnit_pow_self (N : ℕ) [NeZero N] : zetaUnit N ^ N = 1 :=
  Units.ext (by simp [zeta_pow_self])

private theorem zetaUnit_zpow_add_natCast_mul (N : ℕ) [NeZero N] (a k : ℤ) :
    zetaUnit N ^ (a + (N : ℤ) * k) = zetaUnit N ^ a := by
  rw [_root_.zpow_add, zpow_mul, zpow_natCast, zetaUnit_pow_self, one_zpow, mul_one]

/-- Norm-type factorization of `N` in `TauCeti.Cyclotomic N`:
`N = ∏_{1 ≤ j < N} (1 - ζ_N ^ j)`. -/
theorem natCast_eq_prod_one_sub_zeta_pow (N : ℕ) [NeZero N] :
    (N : TauCeti.Cyclotomic N) =
      ∏ j ∈ Finset.Ico 1 N, (1 - TauCeti.Cyclotomic.zeta N ^ j) := by
  let ζ := TauCeti.Cyclotomic.complexRoot N
  have hζ : IsPrimitiveRoot ζ N := TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot
  have hpos : 0 < N := NeZero.pos N
  have hfac := Polynomial.X_pow_sub_one_eq_prod hpos hζ
  have hbij :
      ∏ μ ∈ nthRootsFinset N (1 : ℂ), (Polynomial.X - Polynomial.C μ) =
        ∏ j ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    symm
    refine Finset.prod_bij (fun j _ ↦ ζ ^ j)
      (fun j _ ↦ (mem_nthRootsFinset hpos (1 : ℂ)).mpr (by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]))
      (fun j₁ hj₁ j₂ hj₂ h ↦
        hζ.pow_inj (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) h)
      (fun μ hμ ↦ by
        obtain ⟨j, hj, hj_eq⟩ :=
          hζ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hpos (1 : ℂ)).mp hμ)
        exact ⟨j, Finset.mem_range.mpr hj, hj_eq⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hpos] at hfac
  have hgeom : (Polynomial.X ^ N - 1 : ℂ[X]) =
      (Polynomial.X - 1) * ∑ j ∈ Finset.range N, Polynomial.X ^ j := by
    rw [mul_comm, geom_sum_mul]
  have hpoly : ∑ j ∈ Finset.range N, Polynomial.X ^ j =
      ∏ j ∈ Finset.Ico 1 N, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    refine mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ)) ?_
    calc (Polynomial.X - Polynomial.C (1 : ℂ)) * ∑ j ∈ Finset.range N, Polynomial.X ^ j
        = Polynomial.X ^ N - 1 := by simpa only [map_one] using hgeom.symm
      _ = (Polynomial.X - Polynomial.C (1 : ℂ)) *
            ∏ j ∈ Finset.Ico 1 N, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
          simpa only [pow_zero, map_one] using hfac
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hpoly
  have hlhs : Polynomial.eval (1 : ℂ) (∑ j ∈ Finset.range N, Polynomial.X ^ j) = (N : ℂ) := by
    simp [Polynomial.eval_finsetSum]
  have hrhs : Polynomial.eval (1 : ℂ)
      (∏ j ∈ Finset.Ico 1 N, (Polynomial.X - Polynomial.C (ζ ^ j))) =
      ∏ j ∈ Finset.Ico 1 N, (1 - ζ ^ j) := by
    simp [Polynomial.eval_prod]
  rw [hlhs, hrhs] at heval
  apply TauCeti.Cyclotomic.complexEmbedding_injective
  simpa only [map_natCast, map_prod, map_sub, map_one, map_pow,
    TauCeti.Cyclotomic.complexEmbedding_zeta] using heval

/-- Whenever `¬ (N : ℤ) ∣ a`, the element `1 - ζ_N ^ a` is a unit in
`Localization.Away (N : TauCeti.Cyclotomic N)`. -/
theorem isUnit_one_sub_zeta_zpow_away (N : ℕ) [NeZero N] {a : ℤ} (ha : ¬ (N : ℤ) ∣ a) :
    IsUnit (algebraMap (TauCeti.Cyclotomic N)
      (Localization.Away (N : TauCeti.Cyclotomic N))
      (1 - ((zetaUnit N ^ a : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N))) := by
  have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  have hmod_ne : a.emod N ≠ 0 := fun h0 ↦ ha (Int.dvd_of_emod_eq_zero h0)
  have hmod_nonneg : 0 ≤ a.emod N := Int.emod_nonneg a hNpos.ne'
  have hmod_lt : a.emod N < N := Int.emod_lt_of_pos a hNpos
  set j : ℕ := (a.emod N).toNat
  have hj_mem : j ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hj_eq : (j : ℤ) = a.emod N := Int.toNat_of_nonneg hmod_nonneg
  have ha_eq : a = (j : ℤ) + (N : ℤ) * a.ediv N := by
    rw [hj_eq, add_comm, mul_comm]
    exact (Int.ediv_mul_add_emod a N).symm
  have hpow : ((zetaUnit N ^ a : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N) =
      TauCeti.Cyclotomic.zeta N ^ j := by
    rw [ha_eq, zetaUnit_zpow_add_natCast_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      coe_zetaUnit]
  rw [hpow]
  refine IsLocalization.Away.isUnit_of_dvd (N : TauCeti.Cyclotomic N) ?_
  rw [natCast_eq_prod_one_sub_zeta_pow N]
  exact Finset.dvd_prod_of_mem _ hj_mem

/-- The canonical embedding `Localization.Away (N : TauCeti.Cyclotomic N) →+* ℂ` extending
`TauCeti.Cyclotomic.complexEmbedding`. -/
def cyclotomicAwayToComplex (N : ℕ) [NeZero N] :
    Localization.Away (N : TauCeti.Cyclotomic N) →+* ℂ :=
  IsLocalization.Away.lift (N : TauCeti.Cyclotomic N)
    (g := TauCeti.Cyclotomic.complexEmbedding)
    (by
      rw [map_natCast]
      exact Ne.isUnit (Nat.cast_ne_zero.mpr (NeZero.ne N)))

@[simp]
theorem cyclotomicAwayToComplex_algebraMap (N : ℕ) [NeZero N] (x : TauCeti.Cyclotomic N) :
    cyclotomicAwayToComplex N (algebraMap (TauCeti.Cyclotomic N)
        (Localization.Away (N : TauCeti.Cyclotomic N)) x) =
      TauCeti.Cyclotomic.complexEmbedding x := by
  rw [cyclotomicAwayToComplex, IsLocalization.Away.lift_eq]

private theorem cyclotomicAwayToComplex_zetaUnit_zpow (N : ℕ) [NeZero N] (a : ℤ) :
    cyclotomicAwayToComplex N (algebraMap (TauCeti.Cyclotomic N)
        (Localization.Away (N : TauCeti.Cyclotomic N))
        ((zetaUnit N ^ a : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)) =
      TauCeti.Cyclotomic.complexRoot N ^ a := by
  rw [cyclotomicAwayToComplex_algebraMap]
  have h1 : TauCeti.Cyclotomic.complexEmbedding
      ((zetaUnit N ^ a : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N) =
      ((Units.map TauCeti.Cyclotomic.complexEmbedding.toMonoidHom
        (zetaUnit N ^ a) : ℂˣ) : ℂ) :=
    rfl
  rw [h1, map_zpow, Units.val_zpow_eq_zpow_val]
  simp [TauCeti.Cyclotomic.complexEmbedding_zeta]

/-! ### Formal Infinite-Product Power Series and Analytic Matching -/

/-- The `M`-th finite truncation of the infinite `q`-product
`∏_{n ≥ 0} (1 - u X^{(n+1)N + b}) (1 - u⁻¹ X^{(n+1)N - b})` over a commutative ring `R`. -/
def qProdPartial {R : Type*} [CommRing R] (N b : ℕ) (u : Rˣ) (M : ℕ) : PowerSeries R :=
  ∏ n ∈ Finset.range M,
    (1 - PowerSeries.C (u : R) * PowerSeries.X ^ ((n + 1) * N + b)) *
      (1 - PowerSeries.C ((u⁻¹ : Rˣ) : R) * PowerSeries.X ^ ((n + 1) * N - b))

private theorem qProdPartial_def {R : Type*} [CommRing R] (N b : ℕ) (u : Rˣ) (M : ℕ) :
    qProdPartial N b u M =
      ∏ n ∈ Finset.range M,
        (1 - PowerSeries.C (u : R) * PowerSeries.X ^ ((n + 1) * N + b)) *
          (1 - PowerSeries.C ((u⁻¹ : Rˣ) : R) * PowerSeries.X ^ ((n + 1) * N - b)) := by
  rw [qProdPartial]

/-- Formal power series `∏_{n ≥ 0} (1 - u X^{(n+1)N + b}) (1 - u⁻¹ X^{(n+1)N - b})` over a
commutative ring `R`, defined coefficientwise via stabilizing finite truncations. -/
def qProdSeries {R : Type*} [CommRing R] (N b : ℕ) (u : Rˣ) : PowerSeries R :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff m (qProdPartial N b u (m + 1))

private theorem qProdSeries_def {R : Type*} [CommRing R] (N b : ℕ) (u : Rˣ) :
    qProdSeries N b u =
      PowerSeries.mk fun m ↦ PowerSeries.coeff m (qProdPartial N b u (m + 1)) := by
  rw [qProdSeries]

@[simp]
theorem coeff_qProdSeries {R : Type*} [CommRing R] (N b : ℕ) (u : Rˣ) (m : ℕ) :
    PowerSeries.coeff m (qProdSeries N b u) =
      PowerSeries.coeff m (qProdPartial N b u (m + 1)) := by
  rw [qProdSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem map_qProdSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N b : ℕ) (u : Rˣ) :
    PowerSeries.map f (qProdSeries N b u) =
      qProdSeries N b (Units.map f.toMonoidHom u) := by
  ext m
  have hpart (M : ℕ) : PowerSeries.map f (qProdPartial N b u M) =
      qProdPartial N b (Units.map f.toMonoidHom u) M := by
    rw [qProdPartial_def, qProdPartial_def, map_prod]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    simp [map_mul, map_sub, map_one, map_pow]
  rw [PowerSeries.coeff_map, coeff_qProdSeries, coeff_qProdSeries, ← PowerSeries.coeff_map, hpart]

@[simp]
theorem constantCoeff_qProdSeries {R : Type*} [CommRing R] {N b : ℕ} (hb : b < N) (u : Rˣ) :
    PowerSeries.constantCoeff (qProdSeries N b u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_qProdSeries, qProdPartial_def,
    Finset.prod_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub,
    map_sub, map_one, map_mul, map_mul, map_pow, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega), zero_pow (by omega)]
  simp

/-- When `b < N`, `qProdSeries N b u` has constant coefficient `1` and is therefore a unit in
`PowerSeries R`. -/
theorem isUnit_qProdSeries {R : Type*} [CommRing R] {N b : ℕ} (hb : b < N) (u : Rˣ) :
    IsUnit (qProdSeries N b u) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_qProdSeries hb u]; exact isUnit_one)

/-- Analytic infinite product `∏_{n ≥ 0} (1 - q^{(n+1)N + b} u) (1 - q^{(n+1)N - b} u⁻¹)`
on the unit disc. -/
def gProd (N b : ℕ) (u q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ ((n + 1) * N + b) * u) * (1 - q ^ ((n + 1) * N - b) * u⁻¹)

private theorem gProd_def (N b : ℕ) (u q : ℂ) :
    gProd N b u q =
      ∏' n : ℕ, (1 - q ^ ((n + 1) * N + b) * u) * (1 - q ^ ((n + 1) * N - b) * u⁻¹) := by
  rw [gProd]

private noncomputable def qProdPartialPoly {R : Type*} [CommRing R]
    (N b : ℕ) (u : Rˣ) (M : ℕ) : R[X] :=
  ∏ n ∈ Finset.range M,
    (1 - Polynomial.C (u : R) * Polynomial.X ^ ((n + 1) * N + b)) *
      (1 - Polynomial.C ((u⁻¹ : Rˣ) : R) * Polynomial.X ^ ((n + 1) * N - b))

private theorem coe_qProdPartialPoly {R : Type*} [CommRing R] (N b : ℕ) (u : Rˣ) (M : ℕ) :
    (qProdPartialPoly N b u M : PowerSeries R) = qProdPartial N b u M := by
  rw [qProdPartialPoly, qProdPartial_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

private theorem coeff_qProdPartialPoly {R : Type*} [CommRing R]
    (N b : ℕ) (u : Rˣ) (M m : ℕ) :
    (qProdPartialPoly N b u M).coeff m = PowerSeries.coeff m (qProdPartial N b u M) := by
  rw [← coe_qProdPartialPoly, Polynomial.coeff_coe]

private theorem pow_add_mul_eq (q : ℂ) (N b n : ℕ) :
    q ^ ((n + 1) * N + b) = (q ^ N) ^ (n + 1) * q ^ b := by
  rw [pow_add, ← pow_mul, mul_comm N (n + 1)]

private theorem pow_succ_succ_sub_eq (q : ℂ) {N b : ℕ} (hb : b < N) (n : ℕ) :
    q ^ (((n + 1) + 1) * N - b) = (q ^ N) ^ (n + 1) * q ^ (N - b) := by
  have hexp : ((n + 1) + 1) * N - b = (n + 1) * N + (N - b) := by
    rw [add_mul, one_mul, Nat.add_sub_assoc hb.le]
  rw [hexp, pow_add, ← pow_mul, mul_comm N (n + 1)]

private theorem multipliable_gProd_left {N b : ℕ} (hb : b < N) (u q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ ((n + 1) * N + b) * u := by
  have hqN : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  refine (TauCeti.multipliable_one_sub_pow_mul hqN (q ^ b * u)).congr fun n ↦ ?_
  rw [pow_add_mul_eq, mul_assoc]

private theorem multipliable_gProd_right_shift {N b : ℕ} (hb : b < N) (u q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ ((n + 1 + 1) * N - b) * u⁻¹ := by
  have hqN : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  refine (TauCeti.multipliable_one_sub_pow_mul hqN (q ^ (N - b) * u⁻¹)).congr fun n ↦ ?_
  rw [pow_succ_succ_sub_eq q hb n, mul_assoc]

private theorem multipliable_gProd_right {N b : ℕ} (hb : b < N) (u q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ ((n + 1) * N - b) * u⁻¹ :=
  (HasProd.prod_range_mul (f := fun n : ℕ ↦ 1 - q ^ ((n + 1) * N - b) * u⁻¹) (k := 1)
    (multipliable_gProd_right_shift hb u q hq).hasProd).multipliable

private theorem gProd_eq_mul_tprod {N b : ℕ} (hb : b < N) (u : ℂˣ) {q : ℂ} (hq : ‖q‖ < 1) :
    gProd N b (u : ℂ) q =
      (∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * (q ^ b * (u : ℂ)))) *
        ((1 - q ^ (N - b) * (u : ℂ)⁻¹) *
          ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * (q ^ (N - b) * (u : ℂ)⁻¹))) := by
  have hm₁ := multipliable_gProd_left hb (u : ℂ) q hq
  have hm₂_shift := multipliable_gProd_right_shift hb (u : ℂ) q hq
  have hm₂ := multipliable_gProd_right hb (u : ℂ) q hq
  rw [gProd_def, hm₁.tprod_mul hm₂,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ ((n + 1) * N - b) * (u : ℂ)⁻¹) hm₂_shift]
  congr 1
  · refine tprod_congr fun n ↦ ?_
    rw [pow_add_mul_eq, mul_assoc]
  · congr 1
    · simp
    · refine tprod_congr fun n ↦ ?_
      rw [pow_succ_succ_sub_eq q hb n, mul_assoc]

private theorem analyticAt_gProd {N b : ℕ} (hb : b < N) (u : ℂˣ) :
    AnalyticAt ℂ (gProd N b (u : ℂ)) 0 := by
  have hq₁ : ∀ q ∈ Metric.ball (0 : ℂ) 1, ‖q ^ N‖ < 1 := fun q hq ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hq
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hd₁ : DifferentiableOn ℂ
      (fun q : ℂ ↦ ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * (q ^ b * (u : ℂ))))
      (Metric.ball 0 1) :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball (by fun_prop) hq₁
      (by fun_prop)
  have hd₂ : DifferentiableOn ℂ
      (fun q : ℂ ↦ (1 - q ^ (N - b) * (u : ℂ)⁻¹) *
        ∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * (q ^ (N - b) * (u : ℂ)⁻¹)))
      (Metric.ball 0 1) :=
    (by fun_prop : DifferentiableOn ℂ (fun q : ℂ ↦ 1 - q ^ (N - b) * (u : ℂ)⁻¹)
      (Metric.ball 0 1)).mul
      (TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball (by fun_prop) hq₁
        (by fun_prop))
  have hd : DifferentiableOn ℂ (gProd N b (u : ℂ)) (Metric.ball 0 1) :=
    (hd₁.mul hd₂).congr fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hq
      exact gProd_eq_mul_tprod hb u hq
  exact hd.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)

private theorem isBigO_tprod_shift {N d M : ℕ} (hN : 0 < N) (hdN : N ≤ d) (hdM : M ≤ d)
    (hM : M ≠ 0) (v : ℂ) :
    (fun q : ℂ ↦ (∏' n : ℕ, (1 - q ^ (n * N + d) * v)) - 1) =O[𝓝 0] fun q : ℂ ↦ q ^ M := by
  let y : ℂ → ℝ := fun q ↦ ‖q ^ N‖ * ‖q ^ (d - N) * v‖ / (1 - ‖q ^ N‖)
  have hy_O : y =O[𝓝 0] fun q : ℂ ↦ q ^ M := by
    have hnorm : (fun q : ℂ ↦ ‖q ^ N‖ * ‖q ^ (d - N) * v‖) =O[𝓝 0] fun q : ℂ ↦ q ^ M := by
      refine IsBigO.of_bound ‖v‖ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
      rw [Metric.mem_ball, dist_zero_right] at hq
      have hpow : ‖q‖ ^ (N + (d - N)) ≤ ‖q‖ ^ M :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_pow, norm_pow, ← mul_assoc,
        ← pow_add]
      calc ‖q‖ ^ (N + (d - N)) * ‖v‖ ≤ ‖q‖ ^ M * ‖v‖ := by gcongr
        _ = ‖v‖ * ‖q ^ M‖ := by rw [norm_pow, mul_comm]
    have hden_lim : Tendsto (fun q : ℂ ↦ (1 - ‖q ^ N‖)⁻¹) (𝓝 0) (𝓝 1) := by
      have hq0 : Tendsto (fun q : ℂ ↦ 1 - ‖q ^ N‖) (𝓝 0) (𝓝 (1 - ‖(0 : ℂ) ^ N‖)) :=
        (continuous_const.sub ((continuous_pow N).norm)).tendsto 0
      rw [zero_pow hN.ne', norm_zero, sub_zero] at hq0
      simpa using hq0.inv₀ one_ne_zero
    have hden_O : (fun q : ℂ ↦ (1 - ‖q ^ N‖)⁻¹) =O[𝓝 0] fun _ : ℂ ↦ (1 : ℂ) :=
      hden_lim.norm.isBoundedUnder_le.isBigO_one ℂ
    simpa only [y, div_eq_mul_inv, mul_one] using hnorm.mul hden_O
  have hy_tend : Tendsto y (𝓝 0) (𝓝 0) :=
    hy_O.trans_tendsto ((continuous_pow M).tendsto 0 |>.trans (by simp [zero_pow hM]))
  have hexp_O : (fun q : ℂ ↦ Real.exp (y q) - 1) =O[𝓝 0] y :=
    ((Real.hasDerivAt_exp 0).isBigO_sub.comp_tendsto hy_tend).congr'
      (.of_forall fun q ↦ by simp [Function.comp_apply]) (.of_forall fun q ↦ by simp)
  have hexp_M : (fun q : ℂ ↦ Real.exp (y q) - 1) =O[𝓝 0] fun q : ℂ ↦ q ^ M :=
    hexp_O.trans hy_O
  refine IsBigO.trans ?_ hexp_M
  refine IsBigO.of_norm_left <| IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  have hqN : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hN.ne'
  have hbd := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hqN (q ^ (d - N) * v)
  have hcongr : (∏' n : ℕ, (1 - (q ^ N) ^ (n + 1) * (q ^ (d - N) * v))) =
      ∏' n : ℕ, (1 - q ^ (n * N + d) * v) := by
    refine tprod_congr fun n ↦ ?_
    have hex : (n + 1) * N + (d - N) = n * N + d := by
      rw [add_mul, one_mul, add_assoc, Nat.add_sub_cancel' hdN]
    rw [← pow_mul, ← mul_assoc, ← pow_add, mul_comm N (n + 1), hex]
  rw [hcongr] at hbd
  rw [one_mul, norm_norm, Real.norm_eq_abs]
  exact hbd.trans (le_abs_self _)

private theorem gProd_eq_prod_mul_tprod {N b : ℕ} (hb : b < N) (u : ℂˣ) (m : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    gProd N b (u : ℂ) q =
      (qProdPartialPoly N b u (m + 1)).eval q *
        ((∏' n : ℕ, (1 - q ^ (n * N + ((m + 2) * N + b)) * (u : ℂ))) *
          (∏' n : ℕ, (1 - q ^ (n * N + ((m + 1) * N + (N - b))) * (u : ℂ)⁻¹))) := by
  have hqN : ‖q ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hm₁ := multipliable_gProd_left hb (u : ℂ) q hq
  have hm₂ := multipliable_gProd_right hb (u : ℂ) q hq
  have hm₁_shift : Multipliable fun n : ℕ ↦ 1 - q ^ ((n + (m + 1) + 1) * N + b) * (u : ℂ) := by
    refine (TauCeti.multipliable_one_sub_pow_mul hqN (q ^ ((m + 1) * N + b) * (u : ℂ))).congr
      fun n ↦ ?_
    have hex : (n + 1) * N + ((m + 1) * N + b) = (n + (m + 1) + 1) * N + b := by ring
    rw [← pow_mul, ← mul_assoc, ← pow_add, mul_comm N (n + 1), hex]
  have hm₂_shift : Multipliable fun n : ℕ ↦
      1 - q ^ ((n + (m + 1) + 1) * N - b) * (u : ℂ)⁻¹ := by
    refine (TauCeti.multipliable_one_sub_pow_mul hqN
      (q ^ (m * N + (N - b)) * (u : ℂ)⁻¹)).congr fun n ↦ ?_
    have hex : (n + 1) * N + (m * N + (N - b)) = (n + (m + 1) + 1) * N - b := by
      have hex' : (n + (m + 1) + 1) * N = (n + 1) * N + m * N + N := by ring
      rw [hex', Nat.add_sub_assoc hb.le, add_assoc]
    rw [← pow_mul, ← mul_assoc, ← pow_add, mul_comm N (n + 1), hex]
  have hp₁ := Multipliable.prod_mul_tprod_nat_mul' (k := m + 1)
    (f := fun n : ℕ ↦ 1 - q ^ ((n + 1) * N + b) * (u : ℂ)) hm₁_shift
  have hp₂ := Multipliable.prod_mul_tprod_nat_mul' (k := m + 1)
    (f := fun n : ℕ ↦ 1 - q ^ ((n + 1) * N - b) * (u : ℂ)⁻¹) hm₂_shift
  have hT₁ : (∏' n : ℕ, (1 - q ^ ((n + (m + 1) + 1) * N + b) * (u : ℂ))) =
      ∏' n : ℕ, (1 - q ^ (n * N + ((m + 2) * N + b)) * (u : ℂ)) :=
    tprod_congr fun n ↦ by
      rw [show (n + (m + 1) + 1) * N + b = n * N + ((m + 2) * N + b) by ring]
  have hT₂ : (∏' n : ℕ, (1 - q ^ ((n + (m + 1) + 1) * N - b) * (u : ℂ)⁻¹)) =
      ∏' n : ℕ, (1 - q ^ (n * N + ((m + 1) * N + (N - b))) * (u : ℂ)⁻¹) :=
    tprod_congr fun n ↦ by
      have hex' : (n + (m + 1) + 1) * N = n * N + (m + 1) * N + N := by ring
      rw [hex', Nat.add_sub_assoc hb.le, add_assoc]
  have hev : (qProdPartialPoly N b u (m + 1)).eval q =
      (∏ n ∈ Finset.range (m + 1), (1 - q ^ ((n + 1) * N + b) * (u : ℂ))) *
        (∏ n ∈ Finset.range (m + 1), (1 - q ^ ((n + 1) * N - b) * (u : ℂ)⁻¹)) := by
    simp only [qProdPartialPoly, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Units.val_inv_eq_inv_val]
    rw [Finset.prod_mul_distrib]
    congr 1 <;> refine Finset.prod_congr rfl fun n _ ↦ ?_ <;> ring
  rw [gProd_def, hm₁.tprod_mul hm₂, ← hp₁, ← hp₂, mul_mul_mul_comm, ← hev, hT₁, hT₂]

private theorem gProd_sub_qProdPartialPoly_isBigO {N b : ℕ} (hb : b < N) (u : ℂˣ) (m : ℕ) :
    (fun q : ℂ ↦ gProd N b (u : ℂ) q - (qProdPartialPoly N b u (m + 1)).eval q) =O[𝓝 0]
      fun q : ℂ ↦ q ^ (m + 1) := by
  let M := m + 1
  have hN : 0 < N := by omega
  have hdN₁ : N ≤ (m + 2) * N + b :=
    (Nat.le_mul_of_pos_left N (Nat.succ_pos (m + 1))).trans (Nat.le_add_right _ _)
  have hdM₁ : M ≤ (m + 2) * N + b :=
    (Nat.le_mul_of_pos_right M hN).trans
      ((Nat.mul_le_mul_right N (by omega : M ≤ m + 2)).trans (Nat.le_add_right _ _))
  have hdN₂ : N ≤ M * N + (N - b) :=
    (Nat.le_mul_of_pos_left N (Nat.succ_pos m)).trans (Nat.le_add_right _ _)
  have hdM₂ : M ≤ M * N + (N - b) :=
    (Nat.le_mul_of_pos_right M hN).trans (Nat.le_add_right _ _)
  have hT₁ := isBigO_tprod_shift hN hdN₁ hdM₁ (Nat.succ_ne_zero m) (u : ℂ)
  have hT₂ := isBigO_tprod_shift hN hdN₂ hdM₂ (Nat.succ_ne_zero m) (u : ℂ)⁻¹
  have hT₂_one : (fun q : ℂ ↦
      (∏' n : ℕ, (1 - q ^ (n * N + (M * N + (N - b))) * (u : ℂ)⁻¹)) - 1) =O[𝓝 0]
      fun _ : ℂ ↦ (1 : ℂ) :=
    hT₂.trans (isBigO_iff.mpr ⟨1, by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
      rw [Metric.mem_ball, dist_zero_right] at hq
      simpa using pow_le_one₀ (norm_nonneg q) hq.le⟩)
  have hmul : (fun q : ℂ ↦
      ((∏' n : ℕ, (1 - q ^ (n * N + ((m + 2) * N + b)) * (u : ℂ))) - 1) *
        ((∏' n : ℕ, (1 - q ^ (n * N + (M * N + (N - b))) * (u : ℂ)⁻¹)) - 1)) =O[𝓝 0]
      fun q : ℂ ↦ q ^ M := by
    simpa only [mul_one] using hT₁.mul hT₂_one
  have hprod := (hmul.add hT₁).add hT₂
  have hP_one : (fun q ↦ (qProdPartialPoly N b u M).eval q) =O[𝓝 0] fun _ : ℂ ↦ (1 : ℂ) :=
    (qProdPartialPoly N b u M).continuous.continuousAt.norm.isBoundedUnder_le.isBigO_one ℂ
  have hmain := hP_one.mul hprod
  simp only [one_mul] at hmain
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  rw [gProd_eq_prod_mul_tprod hb u m hq]
  ring

private theorem cuspFunction_comp_qParam_eventuallyEq_nhds {N : ℕ} [NeZero N] {F : ℂ → ℂ}
    (hF : ContinuousAt F 0) :
    UpperHalfPlane.cuspFunction (N : ℝ)
        (fun τ : ℍ ↦ F (Function.Periodic.qParam N τ)) =ᶠ[𝓝 0] F := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt ?_ hF
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
  rw [Metric.mem_ball, dist_zero_right] at hqn
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq]
  exact congrArg F (by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos
      (Function.Periodic.im_invQParam_pos_of_norm_lt_one hNpos hqn hq),
      Function.Periodic.qParam_right_inv hNpos.ne' hq])

private theorem analyticAt_cuspFunction_gProd {N b : ℕ} (hb : b < N) (u : ℂˣ) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (N : ℝ)
      (fun τ : ℍ ↦ gProd N b (u : ℂ) (Function.Periodic.qParam N τ))) 0 := by
  have : NeZero N := ⟨by omega⟩
  have hF_an : AnalyticAt ℂ (gProd N b (u : ℂ)) 0 := analyticAt_gProd hb u
  exact hF_an.congr (cuspFunction_comp_qParam_eventuallyEq_nhds hF_an.continuousAt).symm

/-- The `q`-expansion of `gProd N b u (𝕢 N τ)` at period `N` equals `qProdSeries N b u`
whenever `b < N`. -/
theorem qExpansion_gProd {N b : ℕ} (hb : b < N) (u : ℂˣ) :
    UpperHalfPlane.qExpansion (N : ℝ)
        (fun τ ↦ gProd N b (u : ℂ) (Function.Periodic.qParam N τ)) =
      qProdSeries N b u := by
  have : NeZero N := ⟨by omega⟩
  let f : ℍ → ℂ := fun τ ↦ gProd N b (u : ℂ) (Function.Periodic.qParam N τ)
  let F : ℂ → ℂ := gProd N b (u : ℂ)
  have hF_an : AnalyticAt ℂ F 0 := analyticAt_gProd hb u
  have hcusp : UpperHalfPlane.cuspFunction (N : ℝ) f =ᶠ[𝓝 0] F :=
    cuspFunction_comp_qParam_eventuallyEq_nhds hF_an.continuousAt
  ext m
  let P := qProdPartialPoly N b u (m + 1)
  have hP_an : AnalyticAt ℂ (fun q ↦ P.eval q) 0 := P.differentiable.analyticAt 0
  have hO := gProd_sub_qProdPartialPoly_isBigO hb u m
  have hord_le : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun q ↦ F q - P.eval q) 0 := by
    have h1 := (hF_an.sub hP_an).analyticOrderAt_le_of_isBigO hO
    have hpow : analyticOrderAt (fun q : ℂ ↦ q ^ (m + 1)) 0 = ((m + 1 : ℕ) : ℕ∞) := by
      have : (fun q : ℂ ↦ q ^ (m + 1)) = (· - (0 : ℂ)) ^ (m + 1) := funext fun q ↦ by simp
      rw [this, analyticOrderAt_centeredMonomial]
    rwa [hpow] at h1
  have hderiv0 : iteratedDeriv m (fun q ↦ F q - P.eval q) 0 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF_an.sub hP_an)).mp
      hord_le m (Nat.lt_succ_self m)
  have hderiv_sub : iteratedDeriv m (fun q ↦ F q - P.eval q) 0 =
      iteratedDeriv m F 0 - iteratedDeriv m (fun q ↦ P.eval q) 0 :=
    iteratedDeriv_sub (hF_an.contDiffAt.of_le le_top) (hP_an.contDiffAt.of_le le_top)
  have hderiv_eq : iteratedDeriv m F 0 = iteratedDeriv m (fun q ↦ P.eval q) 0 :=
    sub_eq_zero.mp (hderiv_sub.symm.trans hderiv0)
  rw [UpperHalfPlane.qExpansion_coeff, hcusp.iteratedDeriv_eq, hderiv_eq,
    Polynomial.iteratedDeriv_eval_zero,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero),
    coeff_qProdPartialPoly, coeff_qProdSeries]

/-! ### Smoothed Siegel Laurent Series and Exact `q`-Expansion Matching -/

/-- The integer `q_N`-valuation order of the smoothed Siegel function `{}_c g_{(a₀/N, a₁/N)}` at
`∞`:
`((p₀ * (p₀ - 1)) / 2) * N + p₀ * b₀ - (c * (c - 1) / 2) * a₀ + N * ((c^2 - 1) / 12)`,
where `c * a₀ = N * p₀ + b₀` with `0 ≤ b₀ < N`. -/
def smoothedSiegelOrder (N : ℕ) (c a₀ : ℤ) : ℤ :=
  let p₀ := (c * a₀).ediv N
  let b₀ := (c * a₀).emod N
  (p₀ * (p₀ - 1) / 2) * N + p₀ * b₀ - (c * (c - 1) / 2) * a₀ + N * ((c ^ 2 - 1) / 12)

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.smoothedSiegelOrder`. -/
theorem smoothedSiegelOrder_def (N : ℕ) (c a₀ : ℤ) :
    smoothedSiegelOrder N c a₀ =
      let p₀ := (c * a₀).ediv N
      let b₀ := (c * a₀).emod N
      (p₀ * (p₀ - 1) / 2) * N + p₀ * b₀ - (c * (c - 1) / 2) * a₀ + N * ((c ^ 2 - 1) / 12) := by
  rw [smoothedSiegelOrder]

private theorem twelve_dvd_int_sq_sub_one {c : ℤ} (hc6 : IsCoprime c 6) :
    (12 : ℤ) ∣ c ^ 2 - 1 := by
  have hcop : Nat.Coprime c.natAbs 6 := Int.isCoprime_iff_nat_coprime.mp hc6
  have h2 : ¬ 2 ∣ c.natAbs := fun h ↦ by
    have : 2 ∣ Nat.gcd c.natAbs 6 := Nat.dvd_gcd h (by norm_num)
    rw [hcop] at this; omega
  have h3 : ¬ 3 ∣ c.natAbs := fun h ↦ by
    have : 3 ∣ Nat.gcd c.natAbs 6 := Nat.dvd_gcd h (by norm_num)
    rw [hcop] at this; omega
  have hm : c.natAbs % 6 = 1 ∨ c.natAbs % 6 = 5 := by omega
  rcases hm with h1 | h5
  · obtain ⟨k, hk⟩ : ∃ k, c.natAbs = 6 * k + 1 := ⟨c.natAbs / 6, by omega⟩
    have hsq : c ^ 2 = ((6 * k + 1 : ℕ) : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq c, hk]
    rw [hsq]
    refine ⟨3 * (k : ℤ) ^ 2 + k, ?_⟩
    push_cast; ring
  · obtain ⟨k, hk⟩ : ∃ k, c.natAbs = 6 * k + 5 := ⟨c.natAbs / 6, by omega⟩
    have hsq : c ^ 2 = ((6 * k + 5 : ℕ) : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq c, hk]
    rw [hsq]
    refine ⟨3 * (k : ℤ) ^ 2 + 5 * k + 2, ?_⟩
    push_cast; ring

/-- Bernoulli polynomial identity `(N / 2) * (c² * B₂(a₀ / N) - B₂(((c * a₀) % N) / N))` for
`smoothedSiegelOrder N c a₀` when `IsCoprime c 6`. -/
theorem coe_smoothedSiegelOrder (N : ℕ) [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6) (a₀ : ℤ) :
    (smoothedSiegelOrder N c a₀ : ℝ) =
      (N : ℝ) / 2 * ((c : ℝ) ^ 2 * bernoulliFun 2 ((a₀ : ℝ) / N) -
        bernoulliFun 2 (((c * a₀).emod N : ℝ) / N)) := by
  rw [smoothedSiegelOrder_def]
  dsimp only
  set p₀ := (c * a₀).ediv N
  set b₀ := (c * a₀).emod N
  have hdiv : (N : ℤ) * p₀ + b₀ = c * a₀ := by
    rw [mul_comm]
    exact Int.ediv_mul_add_emod (c * a₀) N
  have hb₀_eq : (b₀ : ℝ) = (c : ℝ) * a₀ - p₀ * N := by
    have := congrArg (Int.cast (R := ℝ)) hdiv
    push_cast at this
    linarith
  have hp2 : (2 : ℤ) ∣ p₀ * (p₀ - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self p₀)
  have hc2 : (2 : ℤ) ∣ c * (c - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self c)
  have hc12 : (12 : ℤ) ∣ c ^ 2 - 1 := twelve_dvd_int_sq_sub_one hc6
  have hp2' : ((p₀ * (p₀ - 1) / 2 : ℤ) : ℝ) = (p₀ : ℝ) * (p₀ - 1) / 2 := by
    have h := Int.ediv_mul_cancel hp2
    have hr := congrArg (Int.cast (R := ℝ)) h
    push_cast at hr
    linarith
  have hc2' : ((c * (c - 1) / 2 : ℤ) : ℝ) = (c : ℝ) * (c - 1) / 2 := by
    have h := Int.ediv_mul_cancel hc2
    have hr := congrArg (Int.cast (R := ℝ)) h
    push_cast at hr
    linarith
  have hc12' : (((c ^ 2 - 1) / 12 : ℤ) : ℝ) = ((c : ℝ) ^ 2 - 1) / 12 := by
    have h := Int.ediv_mul_cancel hc12
    have hr := congrArg (Int.cast (R := ℝ)) h
    push_cast at hr
    linarith
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [bernoulliFun_two, bernoulliFun_two]
  push_cast
  rw [hp2', hc2', hc12', hb₀_eq]
  field_simp [hNr]
  ring

private def invSeriesOfUnit {R : Type*} [CommRing R] (d : PowerSeries R) : PowerSeries R := by
  classical
  exact if h : IsUnit (PowerSeries.constantCoeff d) then PowerSeries.invOfUnit d h.unit else 0

private theorem isUnit_invSeriesOfUnit {R : Type*} [CommRing R] {d : PowerSeries R}
    (hd : IsUnit (PowerSeries.constantCoeff d)) :
    IsUnit (invSeriesOfUnit d) := by
  rw [invSeriesOfUnit, dite_eq_left_of_eq_true (eq_true hd),
    PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
  exact Units.isUnit _

private theorem mul_invSeriesOfUnit {R : Type*} [CommRing R] {d : PowerSeries R}
    (hd : IsUnit (PowerSeries.constantCoeff d)) :
    d * invSeriesOfUnit d = 1 := by
  rw [invSeriesOfUnit, dite_eq_left_of_eq_true (eq_true hd)]
  exact PowerSeries.mul_invOfUnit d _ (IsUnit.unit_spec _).symm

/-- The unit power series factor over `Localization.Away (N : TauCeti.Cyclotomic N)` attached to
the smoothed Siegel function `{}_c g_{(a₀/N, a₁/N)}`. -/
def smoothedSiegelPowerSeries (N : ℕ) [NeZero N] (c a₀ a₁ : ℤ) :
    PowerSeries (Localization.Away (N : TauCeti.Cyclotomic N)) :=
  let R := Localization.Away (N : TauCeti.Cyclotomic N)
  let ι : TauCeti.Cyclotomic N →+* R := algebraMap (TauCeti.Cyclotomic N) R
  let p₀ : ℤ := (c * a₀).ediv N
  let b₀ : ℤ := (c * a₀).emod N
  let e : ℤ := p₀ * c * a₁ - (c * (c - 1) / 2) * a₁
  let u₁ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ a₁)
  let u₂ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ (c * a₁))
  let pref : R := (((-1 : Rˣ) ^ p₀ : Rˣ) : R) *
    ι ((zetaUnit N ^ e : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)
  let numF : PowerSeries R :=
    (1 - PowerSeries.C (u₁ : R) * PowerSeries.X ^ a₀.toNat) * qProdSeries N a₀.toNat u₁
  let denF : PowerSeries R :=
    (1 - PowerSeries.C (u₂ : R) * PowerSeries.X ^ b₀.toNat) * qProdSeries N b₀.toNat u₂
  let invDen : PowerSeries R := by
    classical
    exact if h : IsUnit (PowerSeries.constantCoeff denF) then
      PowerSeries.invOfUnit denF h.unit else 0
  PowerSeries.C pref * numF ^ (c.natAbs ^ 2) * invDen

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.smoothedSiegelPowerSeries`. -/
theorem smoothedSiegelPowerSeries_def (N : ℕ) [NeZero N] (c a₀ a₁ : ℤ) :
    smoothedSiegelPowerSeries N c a₀ a₁ =
      let R := Localization.Away (N : TauCeti.Cyclotomic N)
      let ι : TauCeti.Cyclotomic N →+* R := algebraMap (TauCeti.Cyclotomic N) R
      let p₀ : ℤ := (c * a₀).ediv N
      let b₀ : ℤ := (c * a₀).emod N
      let e : ℤ := p₀ * c * a₁ - (c * (c - 1) / 2) * a₁
      let u₁ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ a₁)
      let u₂ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ (c * a₁))
      let pref : R := (((-1 : Rˣ) ^ p₀ : Rˣ) : R) *
        ι ((zetaUnit N ^ e : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)
      let numF : PowerSeries R :=
        (1 - PowerSeries.C (u₁ : R) * PowerSeries.X ^ a₀.toNat) * qProdSeries N a₀.toNat u₁
      let denF : PowerSeries R :=
        (1 - PowerSeries.C (u₂ : R) * PowerSeries.X ^ b₀.toNat) * qProdSeries N b₀.toNat u₂
      let invDen : PowerSeries R := by
        classical
        exact if h : IsUnit (PowerSeries.constantCoeff denF) then
          PowerSeries.invOfUnit denF h.unit else 0
      PowerSeries.C pref * numF ^ (c.natAbs ^ 2) * invDen := by
  rw [smoothedSiegelPowerSeries]

private theorem smoothedSiegelPowerSeries_eq_invSeriesOfUnit (N : ℕ) [NeZero N] (c a₀ a₁ : ℤ) :
    smoothedSiegelPowerSeries N c a₀ a₁ =
      let R := Localization.Away (N : TauCeti.Cyclotomic N)
      let ι : TauCeti.Cyclotomic N →+* R := algebraMap (TauCeti.Cyclotomic N) R
      let p₀ : ℤ := (c * a₀).ediv N
      let b₀ : ℤ := (c * a₀).emod N
      let e : ℤ := p₀ * c * a₁ - (c * (c - 1) / 2) * a₁
      let u₁ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ a₁)
      let u₂ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ (c * a₁))
      let pref : R := (((-1 : Rˣ) ^ p₀ : Rˣ) : R) *
        ι ((zetaUnit N ^ e : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)
      let numF : PowerSeries R :=
        (1 - PowerSeries.C (u₁ : R) * PowerSeries.X ^ a₀.toNat) * qProdSeries N a₀.toNat u₁
      let denF : PowerSeries R :=
        (1 - PowerSeries.C (u₂ : R) * PowerSeries.X ^ b₀.toNat) * qProdSeries N b₀.toNat u₂
      PowerSeries.C pref * numF ^ (c.natAbs ^ 2) * invSeriesOfUnit denF := by
  rw [smoothedSiegelPowerSeries]
  rfl

/-- The formal Laurent series over `Localization.Away (N : TauCeti.Cyclotomic N)` attached to
the smoothed Siegel function `{}_c g_{(a₀/N, a₁/N)}`. -/
def smoothedSiegelLaurentSeries (N : ℕ) [NeZero N] (c a₀ a₁ : ℤ) :
    LaurentSeries (Localization.Away (N : TauCeti.Cyclotomic N)) :=
  HahnSeries.single (smoothedSiegelOrder N c a₀) 1 *
    (smoothedSiegelPowerSeries N c a₀ a₁ :
      LaurentSeries (Localization.Away (N : TauCeti.Cyclotomic N)))

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.smoothedSiegelLaurentSeries`. -/
theorem smoothedSiegelLaurentSeries_def (N : ℕ) [NeZero N] (c a₀ a₁ : ℤ) :
    smoothedSiegelLaurentSeries N c a₀ a₁ =
      HahnSeries.single (smoothedSiegelOrder N c a₀) 1 *
        (smoothedSiegelPowerSeries N c a₀ a₁ :
          LaurentSeries (Localization.Away (N : TauCeti.Cyclotomic N))) := by
  rw [smoothedSiegelLaurentSeries]

private theorem isUnit_linearFactor (N : ℕ) [NeZero N] {b a : ℤ}
    (hb_lo : 0 ≤ b) (hb_hi : b < N) (h : ¬ ((N : ℤ) ∣ b ∧ (N : ℤ) ∣ a)) :
    IsUnit (PowerSeries.constantCoeff
      ((1 - PowerSeries.C ((Units.map (algebraMap (TauCeti.Cyclotomic N)
          (Localization.Away (N : TauCeti.Cyclotomic N))).toMonoidHom
          (zetaUnit N ^ a) : Localization.Away (N : TauCeti.Cyclotomic N))) *
          PowerSeries.X ^ b.toNat) *
        qProdSeries N b.toNat (Units.map (algebraMap (TauCeti.Cyclotomic N)
          (Localization.Away (N : TauCeti.Cyclotomic N))).toMonoidHom (zetaUnit N ^ a)))) := by
  have hb_nat : b.toNat < N := by omega
  rw [map_mul, constantCoeff_qProdSeries hb_nat, mul_one, map_sub, map_one, map_mul,
    PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X]
  by_cases hb0 : b = 0
  · have hna : ¬ (N : ℤ) ∣ a := fun hda ↦ h ⟨by rw [hb0]; exact dvd_zero _, hda⟩
    have hunit := isUnit_one_sub_zeta_zpow_away N hna
    rw [map_sub, map_one] at hunit
    rw [hb0, Int.toNat_zero, pow_zero, mul_one, Units.coe_map]
    exact hunit
  · have hbt : b.toNat ≠ 0 := by omega
    simp [zero_pow hbt]

private theorem not_dvd_and_emod_of_not_dvd {N : ℕ} [NeZero N] {x y : ℤ}
    (h : ¬ ((N : ℤ) ∣ x ∧ (N : ℤ) ∣ y)) :
    ¬ ((N : ℤ) ∣ x.emod N ∧ (N : ℤ) ∣ y) := by
  rintro ⟨h1, h2⟩
  apply h ⟨?_, h2⟩
  have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  have hb0 : 0 ≤ x.emod N := Int.emod_nonneg _ hNpos.ne'
  have hb1 : x.emod N < N := Int.emod_lt_of_pos _ hNpos
  obtain ⟨k, hk⟩ := h1
  rw [hk] at hb0 hb1
  have hk0 : k = 0 := by nlinarith
  have hxm : x.emod N = 0 := by rw [hk, hk0, mul_zero]
  exact Int.dvd_of_emod_eq_zero hxm

/-- For non-integral `r = (a₀/N, a₁/N)` and `c r` with `0 ≤ a₀ < N`,
`smoothedSiegelLaurentSeries N c a₀ a₁` is a unit in
`LaurentSeries (Localization.Away (N : TauCeti.Cyclotomic N))`. -/
theorem isUnit_smoothedSiegelLaurentSeries (N : ℕ) [NeZero N] {c a₀ a₁ : ℤ}
    (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < N)
    (hr : ¬ ((N : ℤ) ∣ a₀ ∧ (N : ℤ) ∣ a₁))
    (hcr : ¬ ((N : ℤ) ∣ c * a₀ ∧ (N : ℤ) ∣ c * a₁)) :
    IsUnit (smoothedSiegelLaurentSeries N c a₀ a₁) := by
  have hsingle : IsUnit (HahnSeries.single (smoothedSiegelOrder N c a₀)
      (1 : Localization.Away (N : TauCeti.Cyclotomic N))) := by
    refine ⟨⟨HahnSeries.single (smoothedSiegelOrder N c a₀) 1,
      HahnSeries.single (-smoothedSiegelOrder N c a₀) 1, ?_, ?_⟩, rfl⟩ <;>
      simp [HahnSeries.single_mul_single]
  rw [smoothedSiegelLaurentSeries_def]
  refine hsingle.mul (IsUnit.map (HahnSeries.ofPowerSeries ℤ _) ?_)
  rw [smoothedSiegelPowerSeries_eq_invSeriesOfUnit]
  dsimp only
  have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  have hb₀_lo : 0 ≤ (c * a₀).emod N := Int.emod_nonneg _ hNpos.ne'
  have hb₀_hi : (c * a₀).emod N < N := Int.emod_lt_of_pos _ hNpos
  have hden_const := isUnit_linearFactor N hb₀_lo hb₀_hi (not_dvd_and_emod_of_not_dvd hcr)
  have hnum_unit := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_linearFactor N ha₀_lo ha₀_hi hr)
  have hpref_unit : IsUnit (PowerSeries.C (R := Localization.Away (N : TauCeti.Cyclotomic N))
      ((((-1 : (Localization.Away (N : TauCeti.Cyclotomic N))ˣ) ^ (c * a₀).ediv N :
          (Localization.Away (N : TauCeti.Cyclotomic N))ˣ) :
          Localization.Away (N : TauCeti.Cyclotomic N)) *
        algebraMap (TauCeti.Cyclotomic N) (Localization.Away (N : TauCeti.Cyclotomic N))
          ((zetaUnit N ^ ((c * a₀).ediv N * c * a₁ - c * (c - 1) / 2 * a₁) :
            (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N))) :=
    IsUnit.map PowerSeries.C (IsUnit.mul (Units.isUnit _)
      (IsUnit.map (algebraMap (TauCeti.Cyclotomic N) _) (Units.isUnit _)))
  exact (hpref_unit.mul (hnum_unit.pow _)).mul (isUnit_invSeriesOfUnit hden_const)

private theorem meromorphicAt_cuspFunction_qParam_zpow (N : ℕ) (k : ℤ) :
    _root_.MeromorphicAt (UpperHalfPlane.cuspFunction (N : ℝ)
      (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k)) 0 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have hfun : (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ (m : ℤ)) =
        fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ m := by
      funext τ; rw [zpow_natCast]
    rw [hfun]
    exact (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (N : ℝ) m).meromorphicAt
  · have hfun : (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ (-(m : ℤ))) =
        (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ m)⁻¹ := by
      funext τ; rw [Pi.inv_apply, _root_.zpow_neg, zpow_natCast]
    rw [hfun]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv
      (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (N : ℝ) m).meromorphicAt

private theorem laurentQExpansion_qParam_zpow (N : ℕ) [NeZero N] (k : ℤ) :
    TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k) =
      HahnSeries.single k 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have han := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (N : ℝ) m
    have hfun : (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ (m : ℤ)) =
        fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ m := by
      funext τ; rw [zpow_natCast]
    rw [hfun, TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han,
      TauCeti.UpperHalfPlane.qExpansion_qParam_pow hN m, HahnSeries.ofPowerSeries_X_pow]
  · have han := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (N : ℝ) m
    have hfun : (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ (-(m : ℤ))) =
        (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ m)⁻¹ := by
      funext τ; rw [Pi.inv_apply, _root_.zpow_neg, zpow_natCast]
    rw [hfun, TauCeti.UpperHalfPlane.laurentQExpansion_inv han.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han,
      TauCeti.UpperHalfPlane.qExpansion_qParam_pow hN m, HahnSeries.ofPowerSeries_X_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    simp [HahnSeries.single_mul_single]

private theorem siegelFunction_eq_qFactor {N : ℕ} [NeZero N] {b : ℕ} (hb : b < N) (a : ℤ)
    (τ : ℍ) :
    TauCeti.ModularForm.siegelFunction ![(b : ℝ) / N, (a : ℝ) / N] τ =
      -cexp (π * I * bernoulliFun 2 ((b : ℝ) / N) * τ) *
        cexp (π * I * ((a : ℝ) / N) * ((b : ℝ) / N - 1)) *
        ((1 - (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ) *
            Function.Periodic.qParam N τ ^ b) *
          gProd N b (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ)
            (Function.Periodic.qParam N τ)) := by
  have hq_eq : cexp (2 * π * I * (τ : ℂ)) = Function.Periodic.qParam N τ ^ N := by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    push_cast
    field_simp [hN]
  have hroot : (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ) = cexp (2 * π * I * a / N) := by
    rw [TauCeti.Cyclotomic.complexRoot_def, ← Complex.exp_int_mul]
    congr 1; ring
  have hw_eq : cexp (2 * π * I * (((b : ℝ) / N : ℝ) * (τ : ℂ) + ((a : ℝ) / N : ℝ))) =
      (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ) * Function.Periodic.qParam N τ ^ b := by
    rw [hroot, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hq0 : Function.Periodic.qParam N τ ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [TauCeti.ModularForm.siegelFunction_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast]
  have hw_eq' : cexp (2 * π * I * ((b : ℂ) / N * (τ : ℂ) + (a : ℂ) / N)) =
      (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ) * Function.Periodic.qParam N τ ^ b := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast] using hw_eq
  rw [hw_eq', hq_eq, mul_assoc _ (1 - _), gProd_def]
  congr 2
  refine tprod_congr fun n ↦ ?_
  have h1 : (Function.Periodic.qParam N τ ^ N) ^ (n + 1) *
      ((TauCeti.Cyclotomic.complexRoot N ^ a : ℂ) * Function.Periodic.qParam N τ ^ b) =
      Function.Periodic.qParam N τ ^ ((n + 1) * N + b) *
        (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ) := by
    rw [← pow_mul, mul_comm N (n + 1), pow_add]
    ring
  have h2 : (Function.Periodic.qParam N τ ^ N) ^ (n + 1) *
      cexp (-(2 * π * I * ((b : ℂ) / N * (τ : ℂ) + (a : ℂ) / N))) =
      Function.Periodic.qParam N τ ^ ((n + 1) * N - b) *
        (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ)⁻¹ := by
    rw [Complex.exp_neg, hw_eq', ← pow_mul, mul_comm N (n + 1), mul_inv]
    have hsub : Function.Periodic.qParam N τ ^ ((n + 1) * N) *
        (Function.Periodic.qParam N τ ^ b)⁻¹ =
        Function.Periodic.qParam N τ ^ ((n + 1) * N - b) := by
      have hle : b ≤ (n + 1) * N := le_trans hb.le (Nat.le_mul_of_pos_left N (Nat.succ_pos n))
      calc Function.Periodic.qParam N τ ^ ((n + 1) * N) *
            (Function.Periodic.qParam N τ ^ b)⁻¹
          = Function.Periodic.qParam N τ ^ (((n + 1) * N - b) + b) *
              (Function.Periodic.qParam N τ ^ b)⁻¹ := by rw [Nat.sub_add_cancel hle]
        _ = Function.Periodic.qParam N τ ^ ((n + 1) * N - b) := by
            rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hq0)]
    calc Function.Periodic.qParam N τ ^ ((n + 1) * N) *
          ((TauCeti.Cyclotomic.complexRoot N ^ a : ℂ)⁻¹ *
            (Function.Periodic.qParam N τ ^ b)⁻¹)
        = (Function.Periodic.qParam N τ ^ ((n + 1) * N) *
            (Function.Periodic.qParam N τ ^ b)⁻¹) *
            (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ)⁻¹ := by ring
      _ = Function.Periodic.qParam N τ ^ ((n + 1) * N - b) *
            (TauCeti.Cyclotomic.complexRoot N ^ a : ℂ)⁻¹ := by rw [hsub]
  rw [h1, h2]

private theorem smoothedSiegelFunction_eq_qParam_zpow_mul
    (N : ℕ) [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6) {a₀ a₁ : ℤ}
    (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < N) (τ : ℍ) :
    smoothedSiegelFunction c ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] τ =
      Function.Periodic.qParam (N : ℝ) τ ^ smoothedSiegelOrder N c a₀ *
        (((-1 : ℂ) ^ ((c * a₀).ediv N) *
            TauCeti.Cyclotomic.complexRoot N ^
              ((c * a₀).ediv N * c * a₁ - c * (c - 1) / 2 * a₁)) *
          ((1 - (TauCeti.Cyclotomic.complexRoot N ^ a₁ : ℂ) *
              Function.Periodic.qParam N τ ^ a₀.toNat) *
            gProd N a₀.toNat (TauCeti.Cyclotomic.complexRoot N ^ a₁ : ℂ)
              (Function.Periodic.qParam N τ)) ^ (c.natAbs ^ 2) /
          ((1 - (TauCeti.Cyclotomic.complexRoot N ^ (c * a₁) : ℂ) *
              Function.Periodic.qParam N τ ^ ((c * a₀).emod N).toNat) *
            gProd N ((c * a₀).emod N).toNat (TauCeti.Cyclotomic.complexRoot N ^ (c * a₁) : ℂ)
              (Function.Periodic.qParam N τ))) := by
  let p₀ := (c * a₀).ediv N
  let b₀ := (c * a₀).emod N
  let e := p₀ * c * a₁ - (c * (c - 1) / 2) * a₁
  have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have ha₀_nat : a₀.toNat < N := by omega
  have hb₀_lo : 0 ≤ b₀ := Int.emod_nonneg _ hNpos.ne'
  have hb₀_hi : b₀ < N := Int.emod_lt_of_pos _ hNpos
  have hb₀_nat : b₀.toNat < N := by omega
  have ha₀_eq : ((a₀.toNat : ℕ) : ℝ) = (a₀ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg ha₀_lo
  have hb₀_eq : ((b₀.toNat : ℕ) : ℝ) = (b₀ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hb₀_lo
  have hshift : c • ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] =
      ![(b₀.toNat : ℝ) / N, ((c * a₁ : ℤ) : ℝ) / N] +
        fun i ↦ ((![p₀, 0] : Fin 2 → ℤ) i : ℝ) := by
    have hdiv : p₀ * (N : ℤ) + b₀ = c * a₀ := Int.ediv_mul_add_emod (c * a₀) N
    have hdivr : (b₀ : ℝ) + (N : ℝ) * p₀ = (c : ℝ) * a₀ := by
      exact_mod_cast (by rw [add_comm, mul_comm] at hdiv; exact hdiv : b₀ + (N : ℤ) * p₀ = c * a₀)
    ext i
    fin_cases i <;> dsimp <;> simp only [zsmul_eq_mul, Int.cast_mul]
    · rw [hb₀_eq]
      field_simp [hNr]
      linarith
    · push_cast; ring
  have hden_trans := TauCeti.ModularForm.siegelFunction_add_intCast
    ![(b₀.toNat : ℝ) / N, ((c * a₁ : ℤ) : ℝ) / N] ![p₀, 0] τ.im_pos
  rw [← hshift] at hden_trans
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, mul_zero, zero_mul,
    zero_add, add_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_intCast] at hden_trans
  have hnum_fac := siegelFunction_eq_qFactor ha₀_nat a₁ τ
  have hden_fac := siegelFunction_eq_qFactor hb₀_nat (c * a₁) τ
  rw [ha₀_eq] at hnum_fac
  rw [smoothedSiegelFunction_def, hnum_fac, hden_trans, hden_fac, hb₀_eq]
  have hcop : Nat.Coprime c.natAbs 6 := Int.isCoprime_iff_nat_coprime.mp hc6
  have hodd : Odd (c.natAbs ^ 2) := by
    have h2 : ¬ 2 ∣ c.natAbs := fun h ↦ by
      have : 2 ∣ Nat.gcd c.natAbs 6 := Nat.dvd_gcd h (by norm_num)
      rw [hcop] at this; omega
    exact (Nat.not_even_iff_odd.mp fun he ↦ h2 (even_iff_two_dvd.mp he)).pow
  have hsgn_num : (-1 : ℂ) ^ (c.natAbs ^ 2) = -1 := hodd.neg_one_pow
  have hc2_eq_c : (c.natAbs : ℂ) ^ 2 = (c : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hexp_tau :
      cexp (π * I * bernoulliFun 2 ((a₀ : ℝ) / N) * (τ : ℂ)) ^ (c.natAbs ^ 2) /
        cexp (π * I * bernoulliFun 2 ((b₀ : ℝ) / N) * (τ : ℂ)) =
      Function.Periodic.qParam (N : ℝ) τ ^ smoothedSiegelOrder N c a₀ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_sub, Function.Periodic.qParam, ← Complex.exp_int_mul]
    congr 1
    have hord := congrArg (Complex.ofReal) (coe_smoothedSiegelOrder N hc6 a₀)
    rw [← Complex.ofReal_intCast, hord]
    push_cast
    rw [hc2_eq_c]
    field_simp [hNc]
    ring
  have hc2_div : ((c * (c - 1) / 2 : ℤ) : ℂ) = (c : ℂ) * (c - 1) / 2 := by
    have hc2 : (2 : ℤ) ∣ c * (c - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self c)
    have h := congrArg (Int.cast (R := ℂ)) (Int.ediv_mul_cancel hc2)
    push_cast at h
    exact eq_div_of_mul_eq (by norm_num) h
  have hexp_phase :
      cexp (π * I * ((a₁ : ℝ) / N) * ((a₀ : ℝ) / N - 1)) ^ (c.natAbs ^ 2) /
        (cexp (-(π * I * (p₀ * (((c * a₁ : ℤ) : ℂ) / N)))) *
          cexp (π * I * (((c * a₁ : ℤ) : ℝ) / N) * ((b₀ : ℝ) / N - 1))) =
      TauCeti.Cyclotomic.complexRoot N ^ e := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub,
      TauCeti.Cyclotomic.complexRoot_def, ← Complex.exp_int_mul]
    congr 1
    have hdivc : (b₀ : ℂ) = (c : ℂ) * a₀ - p₀ * N := by
      have h := congrArg (Int.cast (R := ℂ)) (Int.ediv_mul_add_emod (c * a₀) N)
      push_cast at h
      exact eq_sub_of_add_eq' h
    simp only [e]
    push_cast
    rw [hc2_div, hdivc, hc2_eq_c]
    field_simp [hNc]
    ring
  have hneg_inv : ((-1 : ℂ) ^ p₀)⁻¹ = (-1 : ℂ) ^ p₀ := by
    have hsq : (-1 : ℂ) ^ p₀ * (-1 : ℂ) ^ p₀ = 1 := by
      rw [← zpow_add₀ (by norm_num)]
      exact Even.neg_one_zpow ⟨p₀, rfl⟩
    exact inv_eq_of_mul_eq_one_right hsq
  set numG := (1 - (TauCeti.Cyclotomic.complexRoot N ^ a₁ : ℂ) *
      Function.Periodic.qParam N τ ^ a₀.toNat) *
    gProd N a₀.toNat (TauCeti.Cyclotomic.complexRoot N ^ a₁ : ℂ)
      (Function.Periodic.qParam N τ)
  set denG := (1 - (TauCeti.Cyclotomic.complexRoot N ^ (c * a₁) : ℂ) *
      Function.Periodic.qParam N τ ^ b₀.toNat) *
    gProd N b₀.toNat (TauCeti.Cyclotomic.complexRoot N ^ (c * a₁) : ℂ)
      (Function.Periodic.qParam N τ)
  have hnum_split : (-cexp (π * I * bernoulliFun 2 ((a₀ : ℝ) / N) * (τ : ℂ)) *
      cexp (π * I * ((a₁ : ℝ) / N) * ((a₀ : ℝ) / N - 1)) * numG) ^ (c.natAbs ^ 2) =
      (-1) * cexp (π * I * bernoulliFun 2 ((a₀ : ℝ) / N) * (τ : ℂ)) ^ (c.natAbs ^ 2) *
        cexp (π * I * ((a₁ : ℝ) / N) * ((a₀ : ℝ) / N - 1)) ^ (c.natAbs ^ 2) *
        numG ^ (c.natAbs ^ 2) := by
    have : -cexp (π * I * bernoulliFun 2 ((a₀ : ℝ) / N) * (τ : ℂ)) *
        cexp (π * I * ((a₁ : ℝ) / N) * ((a₀ : ℝ) / N - 1)) * numG =
      (-1) * cexp (π * I * bernoulliFun 2 ((a₀ : ℝ) / N) * (τ : ℂ)) *
        cexp (π * I * ((a₁ : ℝ) / N) * ((a₀ : ℝ) / N - 1)) * numG := by ring
    rw [this, mul_pow, mul_pow, mul_pow, hsgn_num]
  have hden_split : (-1 : ℂ) ^ p₀ * cexp (-(π * I * (p₀ * (((c * a₁ : ℤ) : ℂ) / N)))) *
      (-cexp (π * I * bernoulliFun 2 ((b₀ : ℝ) / N) * (τ : ℂ)) *
        cexp (π * I * (((c * a₁ : ℤ) : ℝ) / N) * ((b₀ : ℝ) / N - 1)) * denG) =
      (-((-1 : ℂ) ^ p₀)) * cexp (π * I * bernoulliFun 2 ((b₀ : ℝ) / N) * (τ : ℂ)) *
        (cexp (-(π * I * (p₀ * (((c * a₁ : ℤ) : ℂ) / N)))) *
          cexp (π * I * (((c * a₁ : ℤ) : ℝ) / N) * ((b₀ : ℝ) / N - 1))) * denG := by
    ring
  rw [hnum_split, hden_split]
  set E1 := cexp (π * I * bernoulliFun 2 ((a₀ : ℝ) / N) * (τ : ℂ)) ^ (c.natAbs ^ 2)
  set E2 := cexp (π * I * bernoulliFun 2 ((b₀ : ℝ) / N) * (τ : ℂ))
  set P1 := cexp (π * I * ((a₁ : ℝ) / N) * ((a₀ : ℝ) / N - 1)) ^ (c.natAbs ^ 2)
  set P2 := cexp (-(π * I * (p₀ * (((c * a₁ : ℤ) : ℂ) / N)))) *
    cexp (π * I * (((c * a₁ : ℤ) : ℝ) / N) * ((b₀ : ℝ) / N - 1))
  have hE2 : E2 ≠ 0 := Complex.exp_ne_zero _
  have hP2 : P2 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  calc ((-1 : ℂ) * E1 * P1 * numG ^ (c.natAbs ^ 2)) /
        ((-((-1 : ℂ) ^ p₀)) * E2 * P2 * denG)
      = (E1 / E2) * ((((-1 : ℂ) ^ p₀)⁻¹ * (P1 / P2)) * numG ^ (c.natAbs ^ 2) / denG) := by
          field_simp [hE2, hP2, zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)]
    _ = Function.Periodic.qParam (N : ℝ) τ ^ smoothedSiegelOrder N c a₀ *
          (((-1 : ℂ) ^ p₀ * TauCeti.Cyclotomic.complexRoot N ^ e) *
            numG ^ (c.natAbs ^ 2) / denG) := by
          rw [hexp_tau, hexp_phase, hneg_inv]

private theorem analyticAt_linearMulGProd {N b : ℕ} [NeZero N] (hb : b < N) (u : ℂˣ) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (N : ℝ)
        (fun τ : ℍ ↦ (1 - (u : ℂ) * Function.Periodic.qParam N τ ^ b) *
          gProd N b (u : ℂ) (Function.Periodic.qParam N τ))) 0 := by
  have hF : AnalyticAt ℂ
      (fun q : ℂ ↦ (1 - (u : ℂ) * q ^ b) * gProd N b (u : ℂ) q) 0 :=
    ((analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow b))).mul
      (analyticAt_gProd hb u))
  exact hF.congr (cuspFunction_comp_qParam_eventuallyEq_nhds hF.continuousAt).symm

private theorem laurentQExpansion_linearMulGProd {N b : ℕ} [NeZero N] (hb : b < N) (u : ℂˣ) :
    TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (fun τ : ℍ ↦ (1 - (u : ℂ) * Function.Periodic.qParam N τ ^ b) *
          gProd N b (u : ℂ) (Function.Periodic.qParam N τ)) =
      (((1 - PowerSeries.C (u : ℂ) * PowerSeries.X ^ b) * qProdSeries N b u : PowerSeries ℂ) :
        LaurentSeries ℂ) := by
  have hq_an := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow (N : ℝ) b
  have hg_an := analyticAt_cuspFunction_gProd hb u
  have hlin_mero : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction (N : ℝ)
      (fun τ : ℍ ↦ 1 - (u : ℂ) * Function.Periodic.qParam N τ ^ b)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 1)
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (u : ℂ)) hq_an.meromorphicAt)
  have hlin_eq : TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
      (fun τ : ℍ ↦ 1 - (u : ℂ) * Function.Periodic.qParam N τ ^ b) =
      ((1 - PowerSeries.C (u : ℂ) * PowerSeries.X ^ b : PowerSeries ℂ) : LaurentSeries ℂ) := by
    change TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
      ((fun _ : ℍ ↦ (1 : ℂ)) - (fun _ : ℍ ↦ (u : ℂ)) *
        (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ b)) = _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 1)
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
          (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (u : ℂ)) hq_an.meromorphicAt),
      TauCeti.UpperHalfPlane.laurentQExpansion_mul
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (u : ℂ)) hq_an.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_const,
      TauCeti.UpperHalfPlane.laurentQExpansion_const]
    have hqp : TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ b) =
        ((PowerSeries.X ^ b : PowerSeries ℂ) : LaurentSeries ℂ) := by
      have h := laurentQExpansion_qParam_zpow N (b : ℤ)
      simpa only [zpow_natCast, HahnSeries.ofPowerSeries_X_pow] using h
    rw [hqp]
    simp only [map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C]
  have hg_eq : TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
      (fun τ : ℍ ↦ gProd N b (u : ℂ) (Function.Periodic.qParam N τ)) =
      (qProdSeries N b u : LaurentSeries ℂ) := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hg_an, qExpansion_gProd hb u]
  rw [show (fun τ : ℍ ↦ (1 - (u : ℂ) * Function.Periodic.qParam N τ ^ b) *
      gProd N b (u : ℂ) (Function.Periodic.qParam N τ)) =
      (fun τ : ℍ ↦ 1 - (u : ℂ) * Function.Periodic.qParam N τ ^ b) *
      (fun τ : ℍ ↦ gProd N b (u : ℂ) (Function.Periodic.qParam N τ)) from rfl,
    TauCeti.UpperHalfPlane.laurentQExpansion_mul hlin_mero hg_an.meromorphicAt,
    hlin_eq, hg_eq, map_mul]

/-- Mapping `smoothedSiegelLaurentSeries N c a₀ a₁` to `LaurentSeries ℂ` along
`cyclotomicAwayToComplex N` recovers `TauCeti.UpperHalfPlane.laurentQExpansion` of the
smoothed Siegel function `{}_c g_{(a₀/N, a₁/N)}`. -/
theorem map_smoothedSiegelLaurentSeries_eq_laurentQExpansion
    (N : ℕ) [NeZero N] {c : ℤ} (hc6 : IsCoprime c 6) {a₀ a₁ : ℤ}
    (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < N)
    (_hr : ¬ ((N : ℤ) ∣ a₀ ∧ (N : ℤ) ∣ a₁))
    (hcr : ¬ ((N : ℤ) ∣ c * a₀ ∧ (N : ℤ) ∣ c * a₁)) :
    HahnSeries.mapRingHom (cyclotomicAwayToComplex N)
        (smoothedSiegelLaurentSeries N c a₀ a₁) =
      TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
        (fun τ : ℍ ↦ smoothedSiegelFunction c ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] τ) := by
  let R := Localization.Away (N : TauCeti.Cyclotomic N)
  let ι : TauCeti.Cyclotomic N →+* R := algebraMap (TauCeti.Cyclotomic N) R
  let φ : R →+* ℂ := cyclotomicAwayToComplex N
  let p₀ : ℤ := (c * a₀).ediv N
  let b₀ : ℤ := (c * a₀).emod N
  let e : ℤ := p₀ * c * a₁ - (c * (c - 1) / 2) * a₁
  have hNpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  have ha₀_nat : a₀.toNat < N := by omega
  have hb₀_lo : 0 ≤ b₀ := Int.emod_nonneg _ hNpos.ne'
  have hb₀_hi : b₀ < N := Int.emod_lt_of_pos _ hNpos
  have hb₀_nat : b₀.toNat < N := by omega
  let u₁ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ a₁)
  let u₂ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ (c * a₁))
  let v₁ : ℂˣ := Units.map φ.toMonoidHom u₁
  let v₂ : ℂˣ := Units.map φ.toMonoidHom u₂
  have hv₁ : (v₁ : ℂ) = TauCeti.Cyclotomic.complexRoot N ^ a₁ := by
    change φ (ι ((zetaUnit N ^ a₁ : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)) = _
    exact cyclotomicAwayToComplex_zetaUnit_zpow N a₁
  have hv₂ : (v₂ : ℂ) = TauCeti.Cyclotomic.complexRoot N ^ (c * a₁) := by
    change φ (ι ((zetaUnit N ^ (c * a₁) : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)) = _
    exact cyclotomicAwayToComplex_zetaUnit_zpow N (c * a₁)
  let f_num : ℍ → ℂ := fun τ ↦ (1 - (v₁ : ℂ) * Function.Periodic.qParam N τ ^ a₀.toNat) *
    gProd N a₀.toNat (v₁ : ℂ) (Function.Periodic.qParam N τ)
  let f_den : ℍ → ℂ := fun τ ↦ (1 - (v₂ : ℂ) * Function.Periodic.qParam N τ ^ b₀.toNat) *
    gProd N b₀.toNat (v₂ : ℂ) (Function.Periodic.qParam N τ)
  let pref : R := (((-1 : Rˣ) ^ p₀ : Rˣ) : R) *
    ι ((zetaUnit N ^ e : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)
  let const_pref : ℂ := (-1 : ℂ) ^ p₀ * TauCeti.Cyclotomic.complexRoot N ^ e
  have hpref : φ pref = const_pref := by
    dsimp only [pref, const_pref]
    rw [map_mul, cyclotomicAwayToComplex_zetaUnit_zpow]
    congr 1
    have h1 : φ (((-1 : Rˣ) ^ p₀ : Rˣ) : R) =
        ((Units.map φ.toMonoidHom ((-1 : Rˣ) ^ p₀) : ℂˣ) : ℂ) := rfl
    rw [h1, map_zpow, Units.val_zpow_eq_zpow_val]
    simp
  have hfn_an := analyticAt_linearMulGProd ha₀_nat v₁
  have hfd_an := analyticAt_linearMulGProd hb₀_nat v₂
  have hfn_eq := laurentQExpansion_linearMulGProd ha₀_nat v₁
  have hfd_eq := laurentQExpansion_linearMulGProd hb₀_nat v₂
  let numF : PowerSeries R :=
    (1 - PowerSeries.C (u₁ : R) * PowerSeries.X ^ a₀.toNat) * qProdSeries N a₀.toNat u₁
  let denF : PowerSeries R :=
    (1 - PowerSeries.C (u₂ : R) * PowerSeries.X ^ b₀.toNat) * qProdSeries N b₀.toNat u₂
  have hden_const : IsUnit (PowerSeries.constantCoeff denF) :=
    isUnit_linearFactor N hb₀_lo hb₀_hi (not_dvd_and_emod_of_not_dvd hcr)
  have hmap_num : HahnSeries.mapRingHom φ (numF : LaurentSeries R) =
      TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f_num := by
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries, hfn_eq]
    congr 1
    simp only [numF, v₁, map_mul, map_sub, map_one, PowerSeries.map_C, map_pow,
      PowerSeries.map_X, map_qProdSeries]
    rfl
  have hmap_den : HahnSeries.mapRingHom φ (denF : LaurentSeries R) =
      TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f_den := by
    rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries, hfd_eq]
    congr 1
    simp only [denF, v₂, map_mul, map_sub, map_one, PowerSeries.map_C, map_pow,
      PowerSeries.map_X, map_qProdSeries]
    rfl
  have hmap_inv : HahnSeries.mapRingHom φ (invSeriesOfUnit denF : LaurentSeries R) =
      (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f_den)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hmap_den, ← map_mul, ← map_mul (HahnSeries.ofPowerSeries ℤ R),
      mul_invSeriesOfUnit hden_const, map_one, map_one]
  have hlhs : HahnSeries.mapRingHom φ (smoothedSiegelLaurentSeries N c a₀ a₁) =
      HahnSeries.single (smoothedSiegelOrder N c a₀) 1 *
        (HahnSeries.C const_pref *
          TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f_num ^ (c.natAbs ^ 2) *
          (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f_den)⁻¹) := by
    have hsingle_map : HahnSeries.mapRingHom φ
        (HahnSeries.single (smoothedSiegelOrder N c a₀) (1 : R)) =
        HahnSeries.single (smoothedSiegelOrder N c a₀) (1 : ℂ) := by
      ext g
      simp only [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single]
      split_ifs <;> simp
    have hC_map : HahnSeries.mapRingHom φ (HahnSeries.C pref : LaurentSeries R) =
        HahnSeries.C (φ pref) := by
      ext g
      simp only [HahnSeries.coeff_mapRingHom, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs <;> simp
    rw [smoothedSiegelLaurentSeries_def, smoothedSiegelPowerSeries_eq_invSeriesOfUnit]
    dsimp only
    rw [map_mul, hsingle_map, map_mul (HahnSeries.ofPowerSeries ℤ R),
      map_mul (HahnSeries.ofPowerSeries ℤ R), map_mul, map_mul,
      map_pow (HahnSeries.ofPowerSeries ℤ R), map_pow, hmap_num, hmap_inv,
      HahnSeries.ofPowerSeries_C, hC_map, hpref]
  have hrhs : TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ)
      (fun τ : ℍ ↦ smoothedSiegelFunction c ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] τ) =
      HahnSeries.single (smoothedSiegelOrder N c a₀) 1 *
        (HahnSeries.C const_pref *
          TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f_num ^ (c.natAbs ^ 2) *
          (TauCeti.UpperHalfPlane.laurentQExpansion (N : ℝ) f_den)⁻¹) := by
    have hfun : (fun τ : ℍ ↦ smoothedSiegelFunction c ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] τ) =
        (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ smoothedSiegelOrder N c a₀) *
          (((fun _ : ℍ ↦ const_pref) * f_num ^ (c.natAbs ^ 2)) / f_den) := by
      funext τ
      simpa only [f_num, f_den, hv₁, hv₂, const_pref, Pi.mul_apply, Pi.div_apply,
        Pi.pow_apply] using smoothedSiegelFunction_eq_qParam_zpow_mul N hc6 ha₀_lo ha₀_hi τ
    rw [hfun]
    have hm_q := meromorphicAt_cuspFunction_qParam_zpow N (smoothedSiegelOrder N c a₀)
    have hm_pref := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (h := (N : ℝ))
      const_pref
    have hm_npow := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hfn_an.meromorphicAt
      (c.natAbs ^ 2)
    have hm_num := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hm_pref hm_npow
    have hm_div := TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div hm_num
      hfd_an.meromorphicAt
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul hm_q hm_div,
      laurentQExpansion_qParam_zpow N (smoothedSiegelOrder N c a₀),
      TauCeti.UpperHalfPlane.laurentQExpansion_div hm_num hfd_an.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_mul hm_pref hm_npow,
      TauCeti.UpperHalfPlane.laurentQExpansion_const,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hfn_an.meromorphicAt (c.natAbs ^ 2),
      div_eq_mul_inv]
  exact hlhs.trans hrhs.symm

private theorem not_dvd_pair_of_vec_ne {N : ℕ} [NeZero N] {x₀ x₁ : ℤ}
    (h : ∀ s : Fin 2 → ℤ, ![(x₀ : ℝ) / N, (x₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ)) :
    ¬ ((N : ℤ) ∣ x₀ ∧ (N : ℤ) ∣ x₁) := by
  rintro ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine h ![k₀, k₁] ?_
  ext i
  fin_cases i
  · have : (x₀ : ℝ) = (N : ℝ) * k₀ := by exact_mod_cast hk₀
    simp [this, hNr]
  · have : (x₁ : ℝ) = (N : ℝ) * k₁ := by exact_mod_cast hk₁
    simp [this, hNr]

/-- Corollary at any cusp datum `D` of scaling `1` and width `N`: the complexified algebraic
Laurent series agrees with `Subgroup.CompactifiedQuotient.laurentQExpansion D` applied to
`smoothedSiegelUnit hr hcr hinv`. -/
theorem map_smoothedSiegelLaurentSeries_eq_cuspDatum_laurentQExpansion
    {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] (D : (H.map sl2zToPSL2R).CuspDatum)
    (N : ℕ) [NeZero N] (hσ : D.scaling = 1) (hw : D.width = N)
    {c : ℤ} (hc6 : IsCoprime c 6) {a₀ a₁ : ℤ}
    (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < N)
    (hr : ∀ s : Fin 2 → ℤ, ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] ↑(γ • τ) =
        smoothedSiegelFunction c ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] τ) :
    HahnSeries.mapRingHom (cyclotomicAwayToComplex N)
        (smoothedSiegelLaurentSeries N c a₀ a₁) =
      Subgroup.CompactifiedQuotient.laurentQExpansion D
        (smoothedSiegelUnit hr hcr hinv :
          MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  have hr' : ¬ ((N : ℤ) ∣ a₀ ∧ (N : ℤ) ∣ a₁) := not_dvd_pair_of_vec_ne hr
  have hcr' : ¬ ((N : ℤ) ∣ c * a₀ ∧ (N : ℤ) ∣ c * a₁) := not_dvd_pair_of_vec_ne fun s hs ↦
    hcr s (by
      ext i
      fin_cases i
      · have hs0 := congrFun hs 0
        simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using hs0
      · have hs1 := congrFun hs 1
        simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using hs1)
  rw [map_smoothedSiegelLaurentSeries_eq_laurentQExpansion N hc6 ha₀_lo ha₀_hi hr' hcr',
    Subgroup.CompactifiedQuotient.laurentQExpansion_apply, hw]
  simp only [hσ, inv_one, one_smul, finitePart_smoothedSiegelUnit]

/-! ### Explicit Non-Trivial Level-Three Witness -/

private theorem coeff_one_mul_series {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ]

private theorem coeff_one_pow_of_constantCoeff_eq_one {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 1) (k : ℕ) :
    PowerSeries.coeff 1 (f ^ k) = (k : R) * PowerSeries.coeff 1 f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfk : PowerSeries.constantCoeff (f ^ k) = 1 := by rw [map_pow, hf, one_pow]
    rw [pow_succ, coeff_one_mul_series, hfk, hf, ih]
    push_cast; ring

private theorem coeff_one_sub_C_mul_X_pow {R : Type*} [CommRing R] (a : R) {k : ℕ}
    (hk : 2 ≤ k) :
    PowerSeries.coeff 1 (1 - PowerSeries.C a * PowerSeries.X ^ k) = 0 := by
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  have h1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have h2 : (1 : ℕ) ≠ k := by omega
  simp [h1, h2]

private theorem constantCoeff_sub_C_mul_X_pow {R : Type*} [CommRing R] (a : R) {k : ℕ}
    (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X ^ k) = 1 := by
  rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega)]
  simp

private theorem coeff_one_sub_one_mul_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff 1 (1 - (1 : PowerSeries R) * PowerSeries.X ^ k) = 0 := by
  rw [one_mul]
  simpa only [map_one, one_mul] using coeff_one_sub_C_mul_X_pow (1 : R) hk

private theorem constantCoeff_one_sub_one_mul_X_pow {R : Type*} [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (1 - (1 : PowerSeries R) * PowerSeries.X ^ k) = 1 := by
  rw [one_mul]
  simpa only [map_one, one_mul] using constantCoeff_sub_C_mul_X_pow (1 : R) hk

/-- Concrete level-three witness for `N = 3`, `c = 5`, `a₀ = 1`, `a₁ = 0`:
the smoothed Siegel Laurent series has order `-2`, leading coefficient `-1 ≠ 0`, `q⁻¹`
coefficient `24 ≠ 0`, and is therefore non-zero and non-constant. -/
private theorem smoothedSiegelLaurentSeries_levelThree_witness :
    smoothedSiegelOrder 3 5 1 = -2 ∧
      (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-2) = -1 ∧
      (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-1) = 24 ∧
      (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-2) ≠ 0 ∧
      (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-1) ≠ 0 ∧
      smoothedSiegelLaurentSeries 3 5 1 0 ≠
        HahnSeries.C ((smoothedSiegelLaurentSeries 3 5 1 0).coeff 0) := by
  have hord : smoothedSiegelOrder 3 5 1 = -2 := by
    norm_num [smoothedSiegelOrder_def]
  let R := Localization.Away ((3 : ℕ) : TauCeti.Cyclotomic 3)
  let numF : PowerSeries R :=
    (1 - PowerSeries.C (1 : R) * PowerSeries.X ^ 1) * qProdSeries 3 1 1
  let denF : PowerSeries R :=
    (1 - PowerSeries.C (1 : R) * PowerSeries.X ^ 2) * qProdSeries 3 2 1
  have hq1_c0 : PowerSeries.constantCoeff (qProdSeries 3 1 (1 : Rˣ)) = 1 :=
    constantCoeff_qProdSeries (by decide) 1
  have hq2_c0 : PowerSeries.constantCoeff (qProdSeries 3 2 (1 : Rˣ)) = 1 :=
    constantCoeff_qProdSeries (by decide) 1
  have hq1_c1 : PowerSeries.coeff 1 (qProdSeries 3 1 (1 : Rˣ)) = 0 := by
    rw [coeff_qProdSeries, qProdPartial_def, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Units.val_one, inv_one, map_one]
    have hcA : PowerSeries.constantCoeff
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 + 1)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 - 1))) = 1 := by
      rw [map_mul, constantCoeff_one_sub_one_mul_X_pow (by decide),
        constantCoeff_one_sub_one_mul_X_pow (by decide), one_mul]
    have hcB : PowerSeries.constantCoeff
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 + 1)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 - 1))) = 1 := by
      rw [map_mul, constantCoeff_one_sub_one_mul_X_pow (by decide),
        constantCoeff_one_sub_one_mul_X_pow (by decide), one_mul]
    have h1A : PowerSeries.coeff 1
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 + 1)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 - 1))) = 0 := by
      rw [coeff_one_mul_series, constantCoeff_one_sub_one_mul_X_pow (by decide),
        constantCoeff_one_sub_one_mul_X_pow (by decide),
        coeff_one_sub_one_mul_X_pow (by decide), coeff_one_sub_one_mul_X_pow (by decide)]
      ring
    have h1B : PowerSeries.coeff 1
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 + 1)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 - 1))) = 0 := by
      rw [coeff_one_mul_series, constantCoeff_one_sub_one_mul_X_pow (by decide),
        constantCoeff_one_sub_one_mul_X_pow (by decide),
        coeff_one_sub_one_mul_X_pow (by decide), coeff_one_sub_one_mul_X_pow (by decide)]
      ring
    rw [coeff_one_mul_series, hcA, hcB, h1A, h1B]
    ring
  have hq2_c1 : PowerSeries.coeff 1 (qProdSeries 3 2 (1 : Rˣ)) = -1 := by
    rw [coeff_qProdSeries, qProdPartial_def, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Units.val_one, inv_one, map_one]
    have hcA : PowerSeries.constantCoeff
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 + 2)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 - 2))) = 1 := by
      rw [map_mul, constantCoeff_one_sub_one_mul_X_pow (by decide),
        constantCoeff_one_sub_one_mul_X_pow (by decide), one_mul]
    have hcB : PowerSeries.constantCoeff
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 + 2)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 - 2))) = 1 := by
      rw [map_mul, constantCoeff_one_sub_one_mul_X_pow (by decide),
        constantCoeff_one_sub_one_mul_X_pow (by decide), one_mul]
    have hlin1 : PowerSeries.coeff 1 (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 - 2)) =
        -1 := by
      rw [show ((0 + 1) * 3 - 2 : ℕ) = 1 by decide, one_mul, pow_one, map_sub,
        PowerSeries.coeff_one, PowerSeries.coeff_one_X]
      norm_num
    have h1A : PowerSeries.coeff 1
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 + 2)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((0 + 1) * 3 - 2))) = -1 := by
      rw [coeff_one_mul_series, hlin1, constantCoeff_one_sub_one_mul_X_pow (by decide),
        coeff_one_sub_one_mul_X_pow (by decide), constantCoeff_one_sub_one_mul_X_pow (by decide)]
      ring
    have h1B : PowerSeries.coeff 1
        ((1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 + 2)) *
          (1 - (1 : PowerSeries R) * PowerSeries.X ^ ((1 + 1) * 3 - 2))) = 0 := by
      rw [coeff_one_mul_series, constantCoeff_one_sub_one_mul_X_pow (by decide),
        constantCoeff_one_sub_one_mul_X_pow (by decide),
        coeff_one_sub_one_mul_X_pow (by decide), coeff_one_sub_one_mul_X_pow (by decide)]
      ring
    rw [coeff_one_mul_series, hcA, hcB, h1A, h1B]
    ring
  have hnum_c0 : PowerSeries.constantCoeff numF = 1 := by
    dsimp only [numF]
    rw [map_mul, constantCoeff_sub_C_mul_X_pow _ (by decide), hq1_c0, one_mul]
  have hnum_c1 : PowerSeries.coeff 1 numF = -1 := by
    dsimp only [numF]
    rw [coeff_one_mul_series, constantCoeff_sub_C_mul_X_pow _ (by decide), hq1_c0, hq1_c1]
    simp only [map_one, one_mul, pow_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_one_X]
    norm_num
  have hden_c0 : PowerSeries.constantCoeff denF = 1 := by
    dsimp only [denF]
    rw [map_mul, constantCoeff_sub_C_mul_X_pow _ (by decide), hq2_c0, one_mul]
  have hden_c1 : PowerSeries.coeff 1 denF = -1 := by
    dsimp only [denF]
    rw [coeff_one_mul_series, constantCoeff_sub_C_mul_X_pow _ (by decide), hq2_c0, hq2_c1,
      coeff_one_sub_C_mul_X_pow _ (by decide)]
    ring
  have hinv_c0 : PowerSeries.constantCoeff (invSeriesOfUnit denF) = 1 := by
    classical
    have hdu : IsUnit (PowerSeries.constantCoeff denF) := by rw [hden_c0]; exact isUnit_one
    rw [invSeriesOfUnit]
    split_ifs with h
    · have h1 : h.unit = 1 := Units.ext (h.unit_spec.trans hden_c0)
      rw [PowerSeries.constantCoeff_invOfUnit, h1, inv_one, Units.val_one]
    · exact absurd hdu h
  have hinv_c1 : PowerSeries.coeff 1 (invSeriesOfUnit denF) = 1 := by
    have hdu : IsUnit (PowerSeries.constantCoeff denF) := by rw [hden_c0]; exact isUnit_one
    have hmul := congrArg (PowerSeries.coeff 1) (mul_invSeriesOfUnit hdu)
    rw [coeff_one_mul_series, hden_c0, hden_c1, hinv_c0, PowerSeries.coeff_one] at hmul
    norm_num at hmul
    linear_combination hmul
  have hps_eq : smoothedSiegelPowerSeries 3 5 1 0 =
      PowerSeries.C (-1 : R) * numF ^ 25 * invSeriesOfUnit denF := by
    rw [smoothedSiegelPowerSeries_eq_invSeriesOfUnit]
    dsimp only
    have hp0 : (5 * 1 : ℤ).ediv (3 : ℕ) = 1 := by decide
    have hb0 : (5 * 1 : ℤ).emod (3 : ℕ) = 2 := by decide
    have he0 : (1 : ℤ) * 5 * 0 - 5 * (5 - 1) / 2 * 0 = 0 := by decide
    have hna : (5 : ℤ).natAbs ^ 2 = 25 := by decide
    have h1 : (1 : ℤ).toNat = 1 := by decide
    have h2 : (2 : ℤ).toNat = 2 := by decide
    rw [hp0, hb0, he0, hna, h1, h2]
    simp [numF, denF]
  have hps_c0 : PowerSeries.constantCoeff (smoothedSiegelPowerSeries 3 5 1 0) = -1 := by
    rw [hps_eq, map_mul, map_mul, map_pow, PowerSeries.constantCoeff_C, hnum_c0, one_pow,
      hinv_c0, mul_one, mul_one]
  have hps_c1 : PowerSeries.coeff 1 (smoothedSiegelPowerSeries 3 5 1 0) = 24 := by
    rw [hps_eq, coeff_one_mul_series, map_mul, PowerSeries.constantCoeff_C, map_pow, hnum_c0,
      one_pow, mul_one, hinv_c1, coeff_one_mul_series, PowerSeries.constantCoeff_C,
      coeff_one_pow_of_constantCoeff_eq_one hnum_c0 25, hnum_c1, PowerSeries.coeff_succ_C,
      zero_mul, add_zero, hinv_c0]
    norm_num
  have hc_m2 : (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-2) = -1 := by
    rw [smoothedSiegelLaurentSeries_def, hord, HahnSeries.coeff_single_mul, one_mul]
    have h0 : (-2 : ℤ) - (-2) = ((0 : ℕ) : ℤ) := by decide
    rw [h0, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hps_c0]
  have hc_m1 : (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-1) = 24 := by
    rw [smoothedSiegelLaurentSeries_def, hord, HahnSeries.coeff_single_mul, one_mul]
    have h1 : (-1 : ℤ) - (-2) = ((1 : ℕ) : ℤ) := by decide
    rw [h1, HahnSeries.ofPowerSeries_apply_coeff, hps_c1]
  have hne_m2 : (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-2) ≠ 0 := by
    intro h
    have h' := congrArg (cyclotomicAwayToComplex 3) h
    rw [hc_m2, map_neg, map_one, map_zero] at h'
    norm_num at h'
  have hne_m1 : (smoothedSiegelLaurentSeries 3 5 1 0).coeff (-1) ≠ 0 := by
    intro h
    have h' := congrArg (cyclotomicAwayToComplex 3) h
    rw [hc_m1, map_ofNat, map_zero] at h'
    norm_num at h'
  refine ⟨hord, hc_m2, hc_m1, hne_m2, hne_m1, fun hconst ↦ ?_⟩
  have h0 := congrArg (fun s : LaurentSeries R ↦ s.coeff (-2)) hconst
  simp [HahnSeries.C_apply, hne_m2] at h0

end PaperLib.NumberTheory.ModularForms
