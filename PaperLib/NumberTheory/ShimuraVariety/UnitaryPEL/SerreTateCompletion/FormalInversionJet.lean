/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.FormalTorusJet
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.HasseDivisibility
public import PaperLib.NumberTheory.UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal-Logarithm vs Serre–Tate Exponential Inversion Jet Rounding Bounds

Formal-inversion and $p$-adic Taylor jet-rounding bounds comparing formal-logarithm coordinates of
height-2 formal groups against Serre–Tate exponential coordinates over $p$-adic fields:

1. **Serre–Tate Embedding & Lagrange–Bürmann Inversion**: `serreTateCoordEmbed` into
   `SerreTateRing R a b` atop `FormalTorusJet`, `HasseDivisibility`, and `PrimitiveSeriesNorm`,
   plus `lagrangeBurmann_coeff`, `lagrangeInversion_coeff`, and `lagrangeBurmann_serreTate_jet`.
2. **Slope-$1/d$ Inversion Stability & Height-2 Lubin–Tate Laws**: closure of
   `HasSlopeCoeffBound p d` under composition/inversion (`hasSlopeCoeffBound_substInv`), Hasse
   compatibility, `lubinTateHeightTwoFormalGroup`, and transition comparison with `𝔾ₘ`.
3. **Prime-Summed Rounding Error $O(\sqrt{a/w})$**: dyadic Chebyshev tail `sum_log_div_sq_of_gt_le`,
   `primeSummedRoundingError_le`, and `formalInversion_jet_rounding_bound`.
4. **Ground Evaluations & Drop-One Sharpness**: closed evaluations at `p = 2, 3`, height-1 failure,
   sharp degree-`p²` non-integrality, non-unit/composite failures, and $\Omega(\sqrt{a/w})$ rate.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. (2) 81
  (1965), 380–387, DOI 10.2307/1970622, MR0172878.
* N. M. Katz, *Serre–Tate local moduli*, in *Surfaces Algébriques* (Orsay, 1976–78), LNM 868,
  Springer, Berlin, 1981, pp. 138–202, DOI 10.1007/BFb0090648, MR0638600.
* B. H. Gross and M. J. Hopkins, *Equivariant vector bundles on the Lubin–Tate moduli space*,
  Contemp. Math. 158, Amer. Math. Soc., Providence, RI, 1994, pp. 23–88,
  DOI 10.1090/conm/158/01453, MR1263712.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion.FormalInversionJet

open Finsupp Finset
open UnitaryShimura.SerreTateCompletion.FormalTorusJet
open UnitaryShimura.SerreTateCompletion.HasseDivisibility
open UnitaryShimura.SerreTateCompletion.PrimitiveSeriesNorm

/-! ### 1. Serre–Tate Coordinate Embedding and Algebraic Lagrange–Bürmann Inversion -/

section SerreTateCoordinateEmbedding

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- Embedding of `R⟦X⟧` into `SerreTateRing R a b` along `T_{i,j} = serreTateVar R a b i j`. -/
@[expose] def serreTateCoordEmbed (i : Fin a) (j : Fin b) :
    PowerSeries R →ₐ[R] SerreTateRing R a b :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X ((i, j) : Fin a × Fin b))

/-- `serreTateCoordEmbed` sends `PowerSeries.X` to `serreTateVar R a b i j`. -/
@[simp]
theorem serreTateCoordEmbed_X (i : Fin a) (j : Fin b) :
    serreTateCoordEmbed R a b i j PowerSeries.X = serreTateVar R a b i j := by
  simp only [serreTateCoordEmbed, serreTateVar_def, PowerSeries.coe_substAlgHom]
  exact PowerSeries.subst_X (PowerSeries.HasSubst.X ((i, j) : Fin a × Fin b))

variable {R a b}

/-- Extracting the `single (i, j) n` coefficient of `serreTateCoordEmbed` recovers `coeff n`. -/
@[simp]
theorem coeff_serreTateCoordEmbed_single (i : Fin a) (j : Fin b) (n : ℕ) (f : PowerSeries R) :
    MvPowerSeries.coeff (Finsupp.single (i, j) n) (serreTateCoordEmbed R a b i j f) =
      PowerSeries.coeff n f := by
  classical
  rw [serreTateCoordEmbed, PowerSeries.coe_substAlgHom,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.X ((i, j) : Fin a × Fin b)) f,
    finsum_eq_single _ n]
  · simp [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same]
  · intro k hk
    have hne : Finsupp.single ((i, j) : Fin a × Fin b) n ≠ Finsupp.single (i, j) k := fun heq ↦ by
      have hnk := congrArg (fun ν : (Fin a × Fin b) →₀ ℕ ↦ ν (i, j)) heq
      simp only [Finsupp.single_eq_same] at hnk; exact hk hnk.symm
    simp [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, hne]

/-- Every multi-index outside `{single (i, j) n}` has zero coefficient in `serreTateCoordEmbed`. -/
theorem coeff_serreTateCoordEmbed_eq_zero_of_ne_single (i : Fin a) (j : Fin b)
    {ν : (Fin a × Fin b) →₀ ℕ} (hν : ∀ n : ℕ, ν ≠ Finsupp.single (i, j) n) (f : PowerSeries R) :
    MvPowerSeries.coeff ν (serreTateCoordEmbed R a b i j f) = 0 := by
  classical
  rw [serreTateCoordEmbed, PowerSeries.coe_substAlgHom,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.X ((i, j) : Fin a × Fin b)) f]
  exact finsum_eq_zero_of_forall_eq_zero fun k ↦ by
    simp [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, hν k]

/-- Origin Hasse–Schmidt Taylor jet recovery along `serreTateCoordEmbed`. -/
@[simp]
theorem taylorCoeffAtOrigin_serreTateCoordEmbed_single (i : Fin a) (j : Fin b) (n : ℕ)
    (f : PowerSeries R) :
    taylorCoeffAtOrigin (Finsupp.single (i, j) n) (serreTateCoordEmbed R a b i j f) =
      PowerSeries.coeff n f := by
  rw [taylorCoeffAtOrigin_eq_coeff, coeff_serreTateCoordEmbed_single]

/-- `serreTateCoordEmbed R a b i j f` lies in `cmAugIdeal R a b` iff `constantCoeff f = 0`. -/
theorem serreTateCoordEmbed_mem_cmAugIdeal_iff (i : Fin a) (j : Fin b) (f : PowerSeries R) :
    serreTateCoordEmbed R a b i j f ∈ cmAugIdeal R a b ↔ PowerSeries.constantCoeff f = 0 := by
  rw [mem_cmAugIdeal_iff_coeff_zero, ← Finsupp.single_zero (a := ((i, j) : Fin a × Fin b)),
    coeff_serreTateCoordEmbed_single, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Univariate shifted powers `(1 + X) ^ m` map to single-coordinate `torusCharSeries`. -/
theorem serreTateCoordEmbed_one_add_X_pow (i : Fin a) (j : Fin b) (m : ℕ) :
    serreTateCoordEmbed R a b i j ((1 + PowerSeries.X) ^ m) =
      torusCharSeries R a b (Finsupp.single (i, j) m) := by
  rw [map_pow, map_add, map_one, serreTateCoordEmbed_X, torusCharSeries_single]

/-- `serreTateCoordEmbed R a b i j f` is ordinary iff `constantCoeff f` is a unit. -/
theorem isOrdinaryHasseSeries_serreTateCoordEmbed_iff (i : Fin a) (j : Fin b) (f : PowerSeries R) :
    IsOrdinaryHasseSeries (serreTateCoordEmbed R a b i j f) ↔
      IsUnit (PowerSeries.constantCoeff f) := by
  rw [isOrdinaryHasseSeries_iff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← Finsupp.single_zero (a := ((i, j) : Fin a × Fin b)), coeff_serreTateCoordEmbed_single,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Ideal congruence on `SerreTateRing` along `serreTateCoordEmbed` matches univariate series. -/
theorem seriesCongruentMod_serreTateCoordEmbed_iff (I : Ideal R) (i : Fin a) (j : Fin b)
    (f g : PowerSeries R) :
    SeriesCongruentMod I (serreTateCoordEmbed R a b i j f) (serreTateCoordEmbed R a b i j g) ↔
      ∀ n : ℕ, PowerSeries.coeff n (f - g) ∈ I := by
  rw [SeriesCongruentMod_def]; constructor
  · intro h n; simpa [map_sub] using h (Finsupp.single (i, j) n)
  · intro h ν; rw [← map_sub]
    by_cases hν : ∃ n : ℕ, ν = Finsupp.single (i, j) n
    · obtain ⟨n, rfl⟩ := hν; rw [coeff_serreTateCoordEmbed_single]; exact h n
    · push Not at hν
      rw [coeff_serreTateCoordEmbed_eq_zero_of_ne_single i j hν]; exact I.zero_mem

end SerreTateCoordinateEmbedding

section LagrangeBurmannInversion

variable {R : Type*} [CommRing R]

/-- Canonical unit `u = f(X) / X ∈ (PowerSeries R)ˣ` for `f` with unit linear coefficient. -/
@[expose] def formalQuotientUnit (f : PowerSeries R) (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f))
      by rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk])).unit

/-- Factorization identity `X * (formalQuotientUnit f hf1) = f` when `constantCoeff f = 0`. -/
theorem X_mul_val_formalQuotientUnit (f : PowerSeries R) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    PowerSeries.X * (formalQuotientUnit f hf1 : PowerSeries R) = f := by
  rw [formalQuotientUnit, IsUnit.unit_spec]; ext n; cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0]
  | succ k => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

private lemma derivative_val_inv_pow (u : (PowerSeries R)ˣ) (m : ℕ) :
    PowerSeries.derivative (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ m) =
      -((m : PowerSeries R) * (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ (m + 1)) *
        PowerSeries.derivative (u : PowerSeries R)) := by
  cases m with
  | zero => simp
  | succ k =>
    set v : PowerSeries R := ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)
    set w : PowerSeries R := (u : PowerSeries R)
    have hwv : w * v = 1 := Units.mul_inv u
    have h1 : v ^ (k + 1) * w ^ (k + 1) = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
    have hd := congrArg (fun p : PowerSeries R ↦ p * v ^ (k + 1))
      (congrArg (PowerSeries.derivative (R := R)) h1)
    rw [Derivation.leibniz, PowerSeries.derivative_one, PowerSeries.derivative_pow] at hd
    simp only [zero_mul, add_mul, smul_eq_mul, Nat.add_sub_cancel] at hd
    have hpow : w ^ (k + 1) * v ^ (k + 1) = 1 := by rw [← mul_pow, hwv, one_pow]
    have hpow2 : v ^ (k + 1) * w ^ k * v ^ (k + 1) = v ^ (k + 2) := by
      calc v ^ (k + 1) * w ^ k * v ^ (k + 1)
          = v ^ (k + 1) * (w ^ k * v ^ k) * v := by rw [pow_succ v k]; ring
        _ = v ^ (k + 2) := by rw [← mul_pow, hwv, one_pow, mul_one, ← pow_succ]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← mul_one (PowerSeries.derivative (v ^ (k + 1))), ← hpow, ← hpow2]; linear_combination hd

private lemma coeff_lagrange_basis {K : Type*} [CommRing K] [Algebra ℚ K]
    (u : (PowerSeries K)ˣ) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    PowerSeries.coeff (n - 1) ((PowerSeries.X * (u : PowerSeries K)) ^ (k - 1) *
        PowerSeries.derivative (PowerSeries.X * (u : PowerSeries K)) *
        (((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) ^ n)) = if k = n then 1 else 0 := by
  set m : ℕ := n - k; set v : PowerSeries K := ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K)
  set w : PowerSeries K := (u : PowerSeries K); have hwv : w * v = 1 := Units.mul_inv u
  have hwc : w ^ (k - 1) * v ^ (k - 1) = 1 := by rw [← mul_pow, hwv, one_pow]
  have hsplit : (PowerSeries.X * w) ^ (k - 1) * PowerSeries.derivative (PowerSeries.X * w) *
      v ^ n = PowerSeries.X ^ (k - 1) * v ^ m +
        PowerSeries.X ^ k * (v ^ (m + 1) * PowerSeries.derivative w) := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, mul_pow,
      show n = (k - 1) + (m + 1) by omega, pow_add]
    calc PowerSeries.X ^ (k - 1) * w ^ (k - 1) * (PowerSeries.X * PowerSeries.derivative w + w) *
            (v ^ (k - 1) * v ^ (m + 1))
        = PowerSeries.X ^ (k - 1) * (w ^ (k - 1) * v ^ (k - 1)) * (w * v) * v ^ m +
            (PowerSeries.X ^ (k - 1) * PowerSeries.X) * (w ^ (k - 1) * v ^ (k - 1)) *
              (v ^ (m + 1) * PowerSeries.derivative w) := by rw [pow_succ v m]; ring
      _ = _ := by rw [hwc, hwv, mul_one, mul_one, mul_one, ← pow_succ, Nat.sub_add_cancel hk1]
  rw [hsplit, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
    show n - 1 - (k - 1) = m by omega, PowerSeries.coeff_X_pow_mul']
  by_cases heq : k = n
  · subst heq; rw [ite_eq_right (by omega)]; simp [m]
  · have hm_pos : 1 ≤ m := by omega
    rw [ite_eq_left (by omega), ite_eq_right heq, show n - 1 - k = m - 1 by omega]
    have hd := congrArg (PowerSeries.coeff (m - 1)) (derivative_val_inv_pow u m)
    rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel hm_pos, map_neg,
      show ((m : PowerSeries K) * v ^ (m + 1) * PowerSeries.derivative w) =
        PowerSeries.C (m : K) * (v ^ (m + 1) * PowerSeries.derivative w) by rw [map_natCast]; ring,
      PowerSeries.coeff_C_mul, show ((m - 1 : ℕ) : K) + 1 = (m : K) by
        have h := congrArg (Nat.cast (R := K)) (Nat.sub_add_cancel hm_pos)
        simpa [Nat.cast_add, Nat.cast_one] using h] at hd
    have hinv := congrArg ((m : ℚ)⁻¹ • ·) (show (m : ℚ) • (PowerSeries.coeff m (v ^ m) +
        PowerSeries.coeff (m - 1) (v ^ (m + 1) * PowerSeries.derivative w)) = 0 by
      rw [Algebra.smul_def, map_natCast, mul_add, mul_comm (m : K), hd]; ring)
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul, smul_zero] at hinv

/-- **Algebraic Lagrange–Bürmann Inversion Theorem**: over any commutative `ℚ`-algebra `K`, for
`f` with `f(0) = 0` and unit `f'(0)`, every `H : PowerSeries K`, and `n ≥ 1`,
`n * coeff n (H.subst (f.substInvOfIsUnit hf1)) = coeff (n - 1) (H' * (f / X)⁻¹ ^ n)`. -/
theorem lagrangeBurmann_coeff {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : PowerSeries K) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (H : PowerSeries K) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * PowerSeries.coeff n (H.subst (f.substInvOfIsUnit hf1)) =
      PowerSeries.coeff (n - 1) (PowerSeries.derivative H *
          (((formalQuotientUnit f hf1)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) ^ n) := by
  set u := formalQuotientUnit f hf1
  set v : PowerSeries K := ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K)
  set G : PowerSeries K := PowerSeries.subst (f.substInvOfIsUnit hf1) H
  have hf_subst := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hg_subst := PowerSeries.HasSubst.substInvOfIsUnit f hf1
  have hXu : PowerSeries.X * (u : PowerSeries K) = f := X_mul_val_formalQuotientUnit f hf0 hf1
  set P := ∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k G) * PowerSeries.X ^ k
  set Q : PowerSeries K := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + (n + 1)) G
  have hGQ : G = P + PowerSeries.X ^ (n + 1) * Q := by
    ext j; rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
    by_cases hj : j < n + 1
    · rw [ite_eq_right (by omega), add_zero, Finset.sum_eq_single j (fun k _ hkj ↦ by
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hkj.symm])
        (fun h ↦ False.elim (h (Finset.mem_range.mpr hj)))]
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    · rw [ite_eq_left (by omega), Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero]]
      simp [Q, Nat.sub_add_cancel (by omega : n + 1 ≤ j)]
  have hH_eq : H = (∑ k ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff k G) * f ^ k) +
      f ^ (n + 1) * PowerSeries.subst f Q := by
    have hGf : PowerSeries.subst f G = H := by
      rw [PowerSeries.subst_comp_subst_apply hg_subst hf_subst,
        PowerSeries.subst_substInvOfIsUnit_left f hf0 hf1, PowerSeries.X_subst]
    conv_lhs => rw [← hGf, hGQ]
    rw [PowerSeries.subst_add hf_subst, PowerSeries.subst_mul hf_subst,
      PowerSeries.subst_pow hf_subst, PowerSeries.subst_X hf_subst,
      ← PowerSeries.coe_substAlgHom hf_subst, map_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_pow, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
        ← PowerSeries.C_eq_algebraMap, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hf_subst]
  have hdH : PowerSeries.derivative H * v ^ n =
      (∑ k ∈ Finset.range (n + 1), PowerSeries.C ((k : K) * PowerSeries.coeff k G) *
          (f ^ (k - 1) * PowerSeries.derivative f * v ^ n)) +
      PowerSeries.X ^ n * (((n + 1 : ℕ) : PowerSeries K) * (u : PowerSeries K) ^ n * v ^ n *
            PowerSeries.derivative f * PowerSeries.subst f Q +
          PowerSeries.X * (u : PowerSeries K) ^ (n + 1) * v ^ n *
            PowerSeries.derivative (PowerSeries.subst f Q)) := by
    conv_lhs => rw [hH_eq]
    rw [map_add, add_mul, map_sum, Finset.sum_mul]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
          PowerSeries.derivative_pow]
        cases k with
        | zero => simp
        | succ m => rw [Nat.succ_sub_one, map_mul, map_natCast]; simp; ring
    · rw [Derivation.leibniz, PowerSeries.derivative_pow, Nat.add_sub_cancel, ← hXu, mul_pow]
      simp only [smul_eq_mul, pow_succ]; ring
  rw [hdH, map_add, map_sum, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero,
    Finset.sum_eq_single n (fun k hk hkn ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      cases k with
      | zero => simp
      | succ m => rw [PowerSeries.coeff_C_mul, ← hXu,
          coeff_lagrange_basis u (Nat.succ_pos m) hk_le, ite_eq_right hkn, mul_zero])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self n))))]
  rw [PowerSeries.coeff_C_mul, ← hXu, coeff_lagrange_basis u hn le_rfl, ite_eq_left rfl, mul_one]

/-- **Lagrange Inversion Formula**: `n * coeff n (f⁻¹) = coeff (n - 1) ((f / X)⁻¹ ^ n)`. -/
theorem lagrangeInversion_coeff {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : PowerSeries K) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * PowerSeries.coeff n (f.substInvOfIsUnit hf1) =
      PowerSeries.coeff (n - 1)
        ((((formalQuotientUnit f hf1)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) ^ n) := by
  have h := lagrangeBurmann_coeff f hf0 hf1 PowerSeries.X hn
  rwa [PowerSeries.subst_X (PowerSeries.HasSubst.substInvOfIsUnit f hf1),
    PowerSeries.derivative_X, one_mul] at h

private lemma exp_eq_substInvOfIsUnit {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : FormalGroup K) :
    F.exp = F.log.substInvOfIsUnit (by rw [F.coeff_one_log]; exact isUnit_one) :=
  PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X F.log F.constantCoeff_log
    (by rw [F.coeff_one_log]; exact isUnit_one)
    (PowerSeries.HasSubst.of_constantCoeff_zero' F.constantCoeff_exp) F.subst_exp_log

/-- **Lagrange Inversion for Formal Group Exponentials**: `n * coeff n F.exp` via `F.log / X`. -/
theorem lagrangeInversion_formalGroup_exp {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : FormalGroup K) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * PowerSeries.coeff n F.exp =
      PowerSeries.coeff (n - 1) ((((formalQuotientUnit F.log
            (by rw [F.coeff_one_log]; exact isUnit_one))⁻¹ : (PowerSeries K)ˣ) :
          PowerSeries K) ^ n) := by
  rw [exp_eq_substInvOfIsUnit F]
  exact lagrangeInversion_coeff F.log F.constantCoeff_log
    (by rw [F.coeff_one_log]; exact isUnit_one) hn

/-- **Lagrange–Bürmann Taylor Jet Formula on `SerreTateRing`**: `(i, j)`-slice jet of `H ∘ f⁻¹`. -/
theorem lagrangeBurmann_serreTate_jet {K : Type*} [CommRing K] [Algebra ℚ K]
    {a b : ℕ} (i : Fin a) (j : Fin b) (f : PowerSeries K) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (H : PowerSeries K) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * taylorCoeffAtOrigin (Finsupp.single (i, j) n)
        (serreTateCoordEmbed K a b i j (H.subst (f.substInvOfIsUnit hf1))) =
      PowerSeries.coeff (n - 1) (PowerSeries.derivative H *
          (((formalQuotientUnit f hf1)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) ^ n) := by
  rw [taylorCoeffAtOrigin_serreTateCoordEmbed_single]
  exact lagrangeBurmann_coeff f hf0 hf1 H hn

end LagrangeBurmannInversion

/-! ### 2. Slope-`1/d` `p`-Adic Inversion Stability, Height-2 Lubin–Tate Laws, and Comparison -/

section SlopeInversionStability

private lemma norm_sum_le_of_forall_le_ultra {K ι : Type*} [SeminormedAddCommGroup K]
    [IsUltrametricDist K] {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ s, ‖f x‖ ≤ B) : ‖∑ x ∈ s, f x‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

private lemma nat_div_add_div_le (a b d : ℕ) : a / d + b / d ≤ (a + b) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd, add_mul]
    exact add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

private lemma norm_coeff_pow_le_of_bounded_prefix {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p d N : ℕ} (hp : 1 ≤ p) {g : PowerSeries K} (hg0 : PowerSeries.constantCoeff g = 0)
    (hg : ∀ r, 1 ≤ r → r < N → ‖PowerSeries.coeff r g‖ ≤ (p : ℝ) ^ ((r - 1) / d)) :
    ∀ {m r : ℕ}, 1 ≤ m → m ≤ r → r - m + 1 < N →
      ‖PowerSeries.coeff r (g ^ m)‖ ≤ (p : ℝ) ^ ((r - m) / d) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  intro m; induction m with
  | zero => intro _ h0; omega
  | succ m' ih =>
    intro r _ hmr hlt; cases m' with
    | zero => rw [zero_add, pow_one]; exact hg r (by omega) (by omega)
    | succ m'' =>
      rw [pow_succ, PowerSeries.coeff_mul]
      refine norm_sum_le_of_forall_le_ultra (by positivity) fun x hx ↦ ?_
      have hxsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < m'' + 1
      · rw [PowerSeries.coeff_of_lt_order (φ := g ^ (m'' + 1)) x.1 ((Nat.cast_lt.mpr h1).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (m'' + 1) hg0)), zero_mul, norm_zero]
        positivity
      · by_cases h2 : x.2 = 0
        · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, mul_zero, norm_zero]
          positivity
        · rw [norm_mul]
          refine (mul_le_mul (ih (Nat.succ_pos m'') (by omega) (by omega))
            (hg x.2 (by omega) (by omega)) (norm_nonneg _) (by positivity)).trans ?_
          rw [← pow_add]; refine pow_le_pow_right₀ hp1 ?_
          rw [show r - (m'' + 1 + 1) = (x.1 - (m'' + 1)) + (x.2 - 1) by omega]
          exact nat_div_add_div_le _ _ d

/-- Slope-`1/d` `p`-adic coefficient growth bound: `constantCoeff f = 0` and
`‖coeff n f‖ ≤ p ^ ((n - 1) / d)` for all `n ≥ 1`. -/
@[expose] def HasSlopeCoeffBound {K : Type*} [NormedField K] (p d : ℕ) (f : PowerSeries K) :
    Prop :=
  PowerSeries.constantCoeff f = 0 ∧
    ∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n f‖ ≤ (p : ℝ) ^ ((n - 1) / d)

/-- Unfolding characterization of `HasSlopeCoeffBound`. -/
theorem hasSlopeCoeffBound_iff {K : Type*} [NormedField K] {p d : ℕ} {f : PowerSeries K} :
    HasSlopeCoeffBound p d f ↔ PowerSeries.constantCoeff f = 0 ∧
      ∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n f‖ ≤ (p : ℝ) ^ ((n - 1) / d) := Iff.rfl

/-- Monotonicity of `HasSlopeCoeffBound` in `d₁ ≤ d₂`. -/
theorem HasSlopeCoeffBound.mono {K : Type*} [NormedField K] {p d₁ d₂ : ℕ}
    (hp : 1 ≤ p) (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂) {f : PowerSeries K}
    (hf : HasSlopeCoeffBound p d₂ f) : HasSlopeCoeffBound p d₁ f :=
  ⟨hf.1, fun n hn ↦ (hf.2 n hn).trans
    (pow_le_pow_right₀ (by exact_mod_cast hp) (Nat.div_le_div_left hd hd₁))⟩

/-- Power coefficient norm bound: `‖coeff n (f ^ m)‖ ≤ p ^ ((n - m) / d)` for `1 ≤ m ≤ n`. -/
theorem norm_coeff_pow_le_of_hasSlopeCoeffBound {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p d : ℕ} (hp : 1 ≤ p) {f : PowerSeries K} (hf : HasSlopeCoeffBound p d f)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ‖PowerSeries.coeff n (f ^ m)‖ ≤ (p : ℝ) ^ ((n - m) / d) :=
  norm_coeff_pow_le_of_bounded_prefix (N := n + 1) hp hf.1 (fun r hr _ ↦ hf.2 r hr) hm hmn
    (by omega)

/-- Stability of `HasSlopeCoeffBound p d` under formal composition `f.subst g`. -/
theorem hasSlopeCoeffBound_subst {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p d : ℕ} (hp : 1 ≤ p) {f g : PowerSeries K}
    (hf : HasSlopeCoeffBound p d f) (hg : HasSlopeCoeffBound p d g) :
    HasSlopeCoeffBound p d (f.subst g) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range f hg.1]; simp [hf.1], fun n hn ↦ ?_⟩
  rw [PowerSeries.coeff_subst_eq_sum_range f hg.1]
  refine norm_sum_le_of_forall_le_ultra (by positivity) fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf.1]
  | succ k' =>
    rw [smul_eq_mul, norm_mul]
    refine (mul_le_mul (hf.2 (k' + 1) (Nat.succ_pos k'))
      (norm_coeff_pow_le_of_hasSlopeCoeffBound hp hg (Nat.succ_pos k') hkn)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; refine pow_le_pow_right₀ hp1 ?_
    rw [show n - 1 = (k' + 1 - 1) + (n - (k' + 1)) by omega]; exact nat_div_add_div_le _ _ d

/-- **Formal-Inversion `p`-Adic Valuation Stability**: if `HasSlopeCoeffBound p d f` and
`‖coeff 1 f‖ = 1`, then `HasSlopeCoeffBound p d (f.substInvOfIsUnit hf1)`. -/
theorem hasSlopeCoeffBound_substInv {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p d : ℕ} (hp : 1 ≤ p) {f : PowerSeries K} (hf : HasSlopeCoeffBound p d f)
    (hf1_norm : ‖PowerSeries.coeff 1 f‖ = 1)
    (hf1 : IsUnit (PowerSeries.coeff 1 f) := isUnit_iff_ne_zero.mpr (by
      intro h0; rw [h0, norm_zero] at hf1_norm; norm_num at hf1_norm)) :
    HasSlopeCoeffBound p d (f.substInvOfIsUnit hf1) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set g := f.substInvOfIsUnit hf1
  have hg0 : PowerSeries.constantCoeff g = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f hf1
  refine ⟨hg0, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn; by_cases hn1 : n = 1
    · subst hn1
      have hnm := congrArg norm (by
        rw [PowerSeries.coeff_one_substInvOfIsUnit f hf1]; exact hf1.mul_val_inv :
        PowerSeries.coeff 1 f * PowerSeries.coeff 1 g = 1)
      rw [norm_mul, hf1_norm, one_mul, norm_one] at hnm; simp [hnm]
    · have hfg : PowerSeries.coeff n (f.subst g) = 0 := by
        rw [PowerSeries.subst_substInvOfIsUnit_right f hf.1 hf1, PowerSeries.coeff_X,
          ite_eq_right (by omega)]
      rw [PowerSeries.coeff_subst_eq_sum_range f hg0,
        show Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfg
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf.1, pow_one, smul_eq_mul,
        zero_mul, zero_add] at hfg
      have hnorm_eq := congrArg norm (eq_neg_of_add_eq_zero_left hfg)
      rw [norm_mul, hf1_norm, one_mul, norm_neg] at hnorm_eq; rw [hnorm_eq]
      refine norm_sum_le_of_forall_le_ultra (by positivity) fun k hk ↦ ?_
      have hk2 := (Finset.mem_Icc.mp hk).1; have hkn := (Finset.mem_Icc.mp hk).2
      rw [norm_mul]
      have hpow_bd := norm_coeff_pow_le_of_bounded_prefix (N := n) hp hg0
        (fun r hr hlt ↦ ih r hlt hr) (by omega) hkn (by omega)
      refine (mul_le_mul (hf.2 k (by omega)) hpow_bd (norm_nonneg _) (by positivity)).trans ?_
      rw [← pow_add]; refine pow_le_pow_right₀ hp1 ?_
      rw [show n - 1 = (k - 1) + (n - k) by omega]; exact nat_div_add_div_le _ _ d

/-- **Integral Jet Transfer Bound**: if `‖coeff k H‖ ≤ C` and `HasSlopeCoeffBound p d g`, then
`‖coeff n (H.subst g)‖ ≤ C * p ^ ((n - 1) / d)` for all `n ≥ 1`. -/
theorem norm_coeff_subst_le_of_integral {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p d : ℕ} (hp : 1 ≤ p) {H g : PowerSeries K} {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ k : ℕ, ‖PowerSeries.coeff k H‖ ≤ C) (hg : HasSlopeCoeffBound p d g)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖PowerSeries.coeff n (H.subst g)‖ ≤ C * (p : ℝ) ^ ((n - 1) / d) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [PowerSeries.coeff_subst_eq_sum_range H hg.1]
  refine norm_sum_le_of_forall_le_ultra (by positivity) fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  cases k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega), smul_zero, norm_zero]; positivity
  | succ k' =>
    rw [smul_eq_mul, norm_mul]
    exact (mul_le_mul (hH (k' + 1)) (norm_coeff_pow_le_of_hasSlopeCoeffBound hp hg
      (Nat.succ_pos k') hkn) (norm_nonneg _) hC).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 (Nat.div_le_div_right (by omega))) hC)

/-- `serreTateCoordEmbed` intertwines `hasseFormalDiv` with univariate formal unit division. -/
theorem hasseFormalDiv_serreTateCoordEmbed {R : Type*} [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) {h f : PowerSeries R} (hh : IsUnit (PowerSeries.constantCoeff h))
    (m : ℕ) :
    hasseFormalDiv (serreTateCoordEmbed R a b i j h)
        ((isOrdinaryHasseSeries_serreTateCoordEmbed_iff i j h).mpr hh) m
        (serreTateCoordEmbed R a b i j f) =
      serreTateCoordEmbed R a b i j
        (f * (((PowerSeries.isUnit_iff_constantCoeff.mpr hh).unit⁻¹ : (PowerSeries R)ˣ) :
          PowerSeries R) ^ m) := by
  set u := (PowerSeries.isUnit_iff_constantCoeff.mpr hh).unit
  set φ := serreTateCoordEmbed R a b i j
  set h_ord := (isOrdinaryHasseSeries_serreTateCoordEmbed_iff i j h).mpr hh
  set U := (((hasseSeriesUnit (φ h) h_ord)⁻¹ : (SerreTateRing R a b)ˣ) : SerreTateRing R a b)
  have hinv : U = φ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
    have hmul : φ h * φ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
      rw [← map_mul, show h * ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1 by simp [u], map_one]
    calc U = U * (φ h * φ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by rw [hmul, mul_one]
      _ = (φ h * U) * φ ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by ring
      _ = _ := by rw [mul_val_inv_hasseSeriesUnit, one_mul]
  rw [hasseFormalDiv_def, Units.val_pow_eq_pow_val, map_mul, map_pow, ← hinv]

end SlopeInversionStability

section LubinTateHeightTwo

/-- Height-2 Lubin–Tate formal logarithm coordinate
`∑_{k ≥ 0} p⁻ᵏ u^((p^(2k) - 1) / (p^2 - 1)) X^(p^(2k))`. -/
@[expose] def lubinTateHeightTwoLog {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ) (u : K) :
    TauCeti.FormalCoordinate K where
  toPowerSeries := PowerSeries.mk fun n ↦
    if (p ^ 2) ^ Nat.log (p ^ 2) n = n then
      ((p : ℚ) ^ Nat.log (p ^ 2) n)⁻¹ • u ^ (((p ^ 2) ^ Nat.log (p ^ 2) n - 1) / (p ^ 2 - 1))
    else 0
  constantCoeff_toPowerSeries := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    by_cases hp0 : p = 0 <;> simp [hp0]
  isUnit_coeff_one := by rw [PowerSeries.coeff_mk]; simp [Nat.log_one_right]

/-- Canonical height-2 Lubin–Tate formal group law `F_u = (lubinTateHeightTwoLog p u)⁻¹ • 𝔾ₐ`. -/
@[expose] def lubinTateHeightTwoFormalGroup {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ) (u : K) :
    FormalGroup K :=
  (lubinTateHeightTwoLog p u)⁻¹ • FormalGroup.𝔾ₐ

/-- The formal logarithm of `lubinTateHeightTwoFormalGroup p u` is
`(lubinTateHeightTwoLog p u).toPowerSeries`. -/
@[simp]
theorem log_lubinTateHeightTwoFormalGroup {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ) (u : K) :
    (lubinTateHeightTwoFormalGroup p u).log = (lubinTateHeightTwoLog p u).toPowerSeries := by
  set φ := lubinTateHeightTwoLog p u
  have h :=
    ((FormalGroup.smulIso φ⁻¹ (FormalGroup.𝔾ₐ (R := K))).invHom).toPowerSeries_eq_coeff_one_smul_log
  rw [FormalGroup.smulIso_invHom_toPowerSeries, inv_inv,
    show PowerSeries.coeff 1 φ.toPowerSeries = 1 by simp [φ, lubinTateHeightTwoLog], one_smul] at h
  exact h.symm

/-- Closed-form coefficient of `X ^ (p ^ (2 * k))` in `(lubinTateHeightTwoFormalGroup p u).log`. -/
theorem coeff_lubinTateHeightTwo_log_pow_two_mul {K : Type*} [CommRing K] [Algebra ℚ K]
    {p : ℕ} (hp : 1 < p) (u : K) (k : ℕ) :
    PowerSeries.coeff (p ^ (2 * k)) (lubinTateHeightTwoFormalGroup p u).log =
      ((p : ℚ) ^ k)⁻¹ • u ^ ((p ^ (2 * k) - 1) / (p ^ 2 - 1)) := by
  have hp2 : 1 < p ^ 2 := by nlinarith
  rw [log_lubinTateHeightTwoFormalGroup, lubinTateHeightTwoLog, PowerSeries.coeff_mk,
    show p ^ (2 * k) = (p ^ 2) ^ k by rw [pow_mul], Nat.log_pow hp2, ite_eq_left rfl]

/-- All coefficients of `(lubinTateHeightTwoFormalGroup p u).log` outside `p ^ (2 * k)` vanish. -/
theorem coeff_lubinTateHeightTwo_log_eq_zero_of_not_even_pow {K : Type*} [CommRing K] [Algebra ℚ K]
    {p : ℕ} (u : K) {n : ℕ} (hn : ∀ k : ℕ, p ^ (2 * k) ≠ n) :
    PowerSeries.coeff n (lubinTateHeightTwoFormalGroup p u).log = 0 := by
  rw [log_lubinTateHeightTwoFormalGroup, lubinTateHeightTwoLog, PowerSeries.coeff_mk, ite_eq_right]
  exact fun heq ↦ hn (Nat.log (p ^ 2) n) (by simpa [pow_mul] using heq)

/-- **Lubin–Tate Height-2 Functional Equation**: for `u = 1` and `1 < p`,
`log_{F_1}(X) - p⁻¹ • log_{F_1}(X ^ (p ^ 2)) = X`. -/
theorem lubinTateHeightTwo_log_functional_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    {p : ℕ} (hp : 1 < p) :
    (lubinTateHeightTwoFormalGroup p (1 : K)).log -
        PowerSeries.C ((p : ℚ)⁻¹ • (1 : K)) *
          (lubinTateHeightTwoFormalGroup p (1 : K)).log.subst (PowerSeries.X ^ (p ^ 2)) =
      PowerSeries.X := by
  have hp2_ne : p ^ 2 ≠ 0 := by nlinarith
  ext n; rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_subst_X_pow hp2_ne,
    PowerSeries.coeff_X]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases hn : ∃ k : ℕ, p ^ (2 * k) = n
  · obtain ⟨k, rfl⟩ := hn
    cases k with
    | zero =>
      rw [mul_zero, pow_zero, ite_eq_right (fun h ↦ by have := Nat.le_of_dvd one_pos h; nlinarith),
        ite_eq_left rfl, FormalGroup.coeff_one_log, mul_zero, sub_zero]
    | succ k' =>
      have hdvd : p ^ 2 ∣ p ^ (2 * (k' + 1)) := by
        rw [show 2 * (k' + 1) = 2 + 2 * k' by omega, pow_add]; exact dvd_mul_right _ _
      have hdiv : p ^ (2 * (k' + 1)) / p ^ 2 = p ^ (2 * k') := by
        rw [show 2 * (k' + 1) = 2 * k' + 2 by omega, pow_add, Nat.mul_div_cancel _ (by nlinarith)]
      rw [ite_eq_left hdvd, hdiv, ite_eq_right (by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 2 ≤ 2 * (k' + 1)); nlinarith),
        coeff_lubinTateHeightTwo_log_pow_two_mul hp (1 : K) (k' + 1),
        coeff_lubinTateHeightTwo_log_pow_two_mul hp (1 : K) k', one_pow, one_pow,
        smul_mul_assoc, one_mul, smul_smul, ← mul_inv, ← pow_succ', sub_self]
  · push Not at hn; have hne1 : n ≠ 1 := fun h1 ↦ hn 0 (by simpa using h1.symm)
    rw [coeff_lubinTateHeightTwo_log_eq_zero_of_not_even_pow (1 : K) hn, zero_sub,
      ite_eq_right hne1]
    split_ifs with hdvd
    · rw [coeff_lubinTateHeightTwo_log_eq_zero_of_not_even_pow (1 : K) (fun k hk ↦ hn (k + 1) (by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, hk, Nat.div_mul_cancel hdvd])),
        mul_zero, neg_zero]
    · simp

private lemma base_sub_one_mul_le_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (b - 1) * k ≤ b ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : b ^ (k + 1) - 1 = (b ^ k - 1) * b + (b - 1) := by
      zify [Nat.one_le_pow k b (by omega), Nat.one_le_pow (k + 1) b (by omega),
        show 1 ≤ b by omega]; rw [pow_succ]; ring
    have := ih.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < b))
    rw [hstep, mul_add, mul_one]; omega

/-- **Height-2 Formal-Logarithm Slope Bound**: `(lubinTateHeightTwoFormalGroup p u).log` satisfies
`HasSlopeCoeffBound p (p ^ 2 - 1)` whenever `‖u‖ ≤ 1`. -/
theorem hasSlopeCoeffBound_lubinTateHeightTwo_log {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
    {u : K} (hu : ‖u‖ ≤ 1) :
    HasSlopeCoeffBound p (p ^ 2 - 1) (lubinTateHeightTwoFormalGroup p u).log := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
  refine ⟨(lubinTateHeightTwoFormalGroup p u).constantCoeff_log, fun n _ ↦ ?_⟩
  by_cases heven : ∃ k : ℕ, p ^ (2 * k) = n
  · obtain ⟨k, rfl⟩ := heven
    rw [coeff_lubinTateHeightTwo_log_pow_two_mul hp.out.one_lt u k,
      show ((p : ℚ) ^ k)⁻¹ • u ^ ((p ^ (2 * k) - 1) / (p ^ 2 - 1)) =
        (((p : ℚ_[p]) ^ k)⁻¹ : ℚ_[p]) • u ^ ((p ^ (2 * k) - 1) / (p ^ 2 - 1)) by
        simp [Algebra.smul_def],
      norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv, norm_pow]
    have hk_le : k ≤ (p ^ (2 * k) - 1) / (p ^ 2 - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm,
        show p ^ (2 * k) = (p ^ 2) ^ k by rw [pow_mul]]
      exact base_sub_one_mul_le_pow_sub_one (by omega) k
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg u) hu)).trans
      (pow_le_pow_right₀ hp1.le hk_le)
  · push Not at heven
    rw [coeff_lubinTateHeightTwo_log_eq_zero_of_not_even_pow u heven, norm_zero]; positivity

/-- **Height-2 Formal-Exponential Slope Bound**: `(lubinTateHeightTwoFormalGroup p u).exp` satisfies
`HasSlopeCoeffBound p (p ^ 2 - 1)` whenever `‖u‖ ≤ 1`. -/
theorem hasSlopeCoeffBound_lubinTateHeightTwo_exp {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {u : K} (hu : ‖u‖ ≤ 1) :
    HasSlopeCoeffBound p (p ^ 2 - 1) (lubinTateHeightTwoFormalGroup p u).exp := by
  rw [exp_eq_substInvOfIsUnit (lubinTateHeightTwoFormalGroup p u)]
  exact hasSlopeCoeffBound_substInv hp.out.one_le (hasSlopeCoeffBound_lubinTateHeightTwo_log hu)
    (by rw [FormalGroup.coeff_one_log, norm_one])

private lemma not_even_pow_of_lt_sq {p k : ℕ} (hp : 1 < p) (hk1 : 1 < k) (hklt : k < p ^ 2) :
    ∀ j : ℕ, p ^ (2 * j) ≠ k := fun j ↦ by
  cases j with
  | zero => simp; omega
  | succ j' =>
    have := Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 2 ≤ 2 * (j' + 1)); omega

private lemma coeff_self_pow_exp {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : FormalGroup K) (m : ℕ) : PowerSeries.coeff m (F.exp ^ m) = 1 := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (m, 1)]
    · rw [ihm, F.coeff_one_exp, mul_one]
    · intro x hx hne; have hxsum : x.1 + x.2 = m + 1 := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < m
      · rw [PowerSeries.coeff_of_lt_order (φ := F.exp ^ m) x.1 ((Nat.cast_lt.mpr h1).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero m F.constantCoeff_exp)), zero_mul]
      · have hx2 : x.2 = 0 := by
          have : x.1 ≠ m ∨ x.2 ≠ 1 := by
            by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
          omega
        rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_exp, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

/-- **Low-Degree Vanishing of Height-2 Lubin–Tate Formal Exponential**: for `2 ≤ n < p ^ 2`,
`coeff n (lubinTateHeightTwoFormalGroup p u).exp = 0`. -/
theorem coeff_lubinTateHeightTwo_exp_eq_zero_of_lt_sq {K : Type*} [CommRing K] [Algebra ℚ K]
    {p : ℕ} (hp : 1 < p) (u : K) {n : ℕ} (hn2 : 2 ≤ n) (hnlt : n < p ^ 2) :
    PowerSeries.coeff n (lubinTateHeightTwoFormalGroup p u).exp = 0 := by
  set F := lubinTateHeightTwoFormalGroup p u
  have hfg : PowerSeries.coeff n (F.log.subst F.exp) = 0 := by
    rw [F.subst_exp_log, PowerSeries.coeff_X, ite_eq_right (by omega)]
  rw [PowerSeries.coeff_subst_eq_sum_range F.log F.constantCoeff_exp,
    show Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfg
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_log, zero_smul,
    zero_add, F.coeff_one_log, one_smul, pow_one] at hfg
  rw [Finset.sum_eq_zero fun k hk ↦ by
    have h := Finset.mem_Icc.mp hk
    rw [coeff_lubinTateHeightTwo_log_eq_zero_of_not_even_pow u
      (not_even_pow_of_lt_sq hp (by omega) (by omega)), zero_smul], add_zero] at hfg
  exact hfg

/-- **Exact Leading Non-Integral Lagrange-Inversion Coefficient**: at degree `p ^ 2`,
`coeff (p ^ 2) (lubinTateHeightTwoFormalGroup p u).exp = -((p : ℚ)⁻¹ • u)`. -/
theorem coeff_lubinTateHeightTwo_exp_prime_sq {K : Type*} [CommRing K] [Algebra ℚ K]
    {p : ℕ} (hp : 1 < p) (u : K) :
    PowerSeries.coeff (p ^ 2) (lubinTateHeightTwoFormalGroup p u).exp = -((p : ℚ)⁻¹ • u) := by
  set F := lubinTateHeightTwoFormalGroup p u; have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hfg : PowerSeries.coeff (p ^ 2) (F.log.subst F.exp) = 0 := by
    rw [F.subst_exp_log, PowerSeries.coeff_X, ite_eq_right (by omega)]
  rw [PowerSeries.coeff_subst_eq_sum_range F.log F.constantCoeff_exp,
    show Finset.range (p ^ 2 + 1) = insert 0 (insert 1 (insert (p ^ 2) (Finset.Ioo 1 (p ^ 2)))) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp)] at hfg
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, F.constantCoeff_log, zero_smul,
    zero_add, F.coeff_one_log, one_smul, pow_one] at hfg
  have hlog_p2 : PowerSeries.coeff (p ^ 2) F.log = (p : ℚ)⁻¹ • u := by
    simpa only [mul_one, pow_one, Nat.div_self (by omega : 0 < p ^ 2 - 1)] using
      coeff_lubinTateHeightTwo_log_pow_two_mul hp u 1
  rw [Finset.sum_eq_zero fun k hk ↦ by
    have h := Finset.mem_Ioo.mp hk
    rw [coeff_lubinTateHeightTwo_log_eq_zero_of_not_even_pow u
      (not_even_pow_of_lt_sq hp h.1 h.2), zero_smul],
    add_zero, coeff_self_pow_exp F (p ^ 2), hlog_p2, smul_eq_mul, mul_one] at hfg
  exact eq_neg_of_add_eq_zero_left hfg

end LubinTateHeightTwo

section SerreTateComparison

/-- Formal coordinate transition from `F` to the Serre–Tate coordinate `T = e^(log_F(X)) - 1`. -/
@[expose] def formalLogToSerreTateExp {K : Type*} [CommRing K] [Algebra ℚ K] (F : FormalGroup K) :
    PowerSeries K :=
  (FormalGroup.𝔾ₘ (R := K)).exp.subst F.log

/-- Definitional unfolding of `formalLogToSerreTateExp`. -/
theorem formalLogToSerreTateExp_def {K : Type*} [CommRing K] [Algebra ℚ K] (F : FormalGroup K) :
    formalLogToSerreTateExp F = (FormalGroup.𝔾ₘ (R := K)).exp.subst F.log := rfl

/-- Formal coordinate transition from the Serre–Tate coordinate `T` to `F`: `exp_F(log(1 + T))`. -/
@[expose] def serreTateExpToFormalLog {K : Type*} [CommRing K] [Algebra ℚ K] (F : FormalGroup K) :
    PowerSeries K :=
  F.exp.subst (FormalGroup.𝔾ₘ (R := K)).log

/-- Definitional unfolding of `serreTateExpToFormalLog`. -/
theorem serreTateExpToFormalLog_def {K : Type*} [CommRing K] [Algebra ℚ K] (F : FormalGroup K) :
    serreTateExpToFormalLog F = F.exp.subst (FormalGroup.𝔾ₘ (R := K)).log := rfl

/-- `formalLogToSerreTateExp F` and `serreTateExpToFormalLog F` are compositional inverses. -/
theorem subst_formalLogToSerreTateExp_serreTateExpToFormalLog
    {K : Type*} [CommRing K] [Algebra ℚ K] (F : FormalGroup K) :
    (formalLogToSerreTateExp F).subst (serreTateExpToFormalLog F) = PowerSeries.X ∧
      (serreTateExpToFormalLog F).subst (formalLogToSerreTateExp F) = PowerSeries.X := by
  set G := FormalGroup.𝔾ₘ (R := K)
  have hFlog := PowerSeries.HasSubst.of_constantCoeff_zero' F.constantCoeff_log
  have hGlog := PowerSeries.HasSubst.of_constantCoeff_zero' G.constantCoeff_log
  have h1 : PowerSeries.HasSubst (serreTateExpToFormalLog F) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [serreTateExpToFormalLog, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_subst_eq_sum_range _ G.constantCoeff_log]; simp)
  have h2 : PowerSeries.HasSubst (formalLogToSerreTateExp F) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [formalLogToSerreTateExp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_subst_eq_sum_range _ F.constantCoeff_log]; simp)
  exact ⟨by rw [formalLogToSerreTateExp, PowerSeries.subst_comp_subst_apply hFlog h1,
      serreTateExpToFormalLog,
      ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero'
        F.constantCoeff_exp) hGlog, F.subst_exp_log, PowerSeries.subst_X hGlog, G.subst_log_exp],
    by rw [serreTateExpToFormalLog, PowerSeries.subst_comp_subst_apply hGlog h2,
      formalLogToSerreTateExp,
      ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero'
        G.constantCoeff_exp) hFlog, G.subst_exp_log, PowerSeries.subst_X hFlog, F.subst_log_exp]⟩

/-- Height-1 slope bound for the Serre–Tate formal logarithm `log(1 + T)`. -/
theorem hasSlopeCoeffBound_serreTateLog {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] :
    HasSlopeCoeffBound p (p - 1) (FormalGroup.𝔾ₘ (R := K)).log := by
  have hp2 : 2 ≤ p := hp.out.two_le; have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine ⟨(FormalGroup.𝔾ₘ (R := K)).constantCoeff_log, fun n hn ↦ ?_⟩
  rw [FormalGroup.log_𝔾ₘ, PowerSeries.coeff_log, ite_eq_right (by omega), map_div₀, map_pow,
    map_neg, map_one, map_natCast,
    show (-1 : K) ^ (n + 1) / (n : K) = (-1 : K) ^ (n + 1) * algebraMap ℚ_[p] K ((n : ℚ_[p])⁻¹)
      by rw [map_inv₀, map_natCast, div_eq_mul_inv],
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_algebraMap' K, norm_inv,
    Padic.norm_natCast_eq_zpow (by omega : n ≠ 0), zpow_neg, inv_inv, zpow_natCast]
  refine pow_le_pow_right₀ hp1.le ?_
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm, Nat.padicValNat_def]
  have hle : p ^ multiplicity p n ≤ n := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p n)
  exact (base_sub_one_mul_le_pow_sub_one hp2 (multiplicity p n)).trans (by omega)

/-- Height-1 slope bound for the Serre–Tate formal exponential `e^z - 1`. -/
theorem hasSlopeCoeffBound_serreTateExp {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] :
    HasSlopeCoeffBound p (p - 1) (FormalGroup.𝔾ₘ (R := K)).exp := by
  rw [exp_eq_substInvOfIsUnit (FormalGroup.𝔾ₘ (R := K))]
  exact hasSlopeCoeffBound_substInv hp.out.one_le
    (hasSlopeCoeffBound_serreTateLog (p := p) (K := K))
    (by rw [FormalGroup.coeff_one_log, norm_one])

/-- Both coordinate transitions between a height-2 formal group `F` and `𝔾ₘ` satisfy
`HasSlopeCoeffBound p (p - 1)`. -/
theorem hasSlopeCoeffBound_formalLogToSerreTateExp {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    (F : FormalGroup K) (hF : HasSlopeCoeffBound p (p ^ 2 - 1) F.log) :
    HasSlopeCoeffBound p (p - 1) (formalLogToSerreTateExp F) ∧
      HasSlopeCoeffBound p (p - 1) (serreTateExpToFormalLog F) := by
  have hp2 : 2 ≤ p := hp.out.two_le; have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hFexp2 : HasSlopeCoeffBound p (p ^ 2 - 1) F.exp := by
    rw [exp_eq_substInvOfIsUnit F]
    exact hasSlopeCoeffBound_substInv hp.out.one_le hF (by rw [F.coeff_one_log, norm_one])
  exact ⟨hasSlopeCoeffBound_subst hp.out.one_le hasSlopeCoeffBound_serreTateExp
      (hF.mono hp.out.one_le (by omega) (by omega)),
    hasSlopeCoeffBound_subst hp.out.one_le
      (hFexp2.mono hp.out.one_le (by omega) (by omega)) hasSlopeCoeffBound_serreTateLog⟩

/-- **Formal-Logarithm vs Serre–Tate Exponential Jet Discrepancy**: bounds both `H(exp_F) - H`
(height-2 slope) and `H(exp_F) - H(exp_{𝔾ₘ})` (height-1 slope) for integral `H`. -/
theorem norm_coeff_serreTateExp_sub_heightTwoExp_le {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    (F : FormalGroup K) (hF : HasSlopeCoeffBound p (p ^ 2 - 1) F.log)
    {H : PowerSeries K} (hH : ∀ k : ℕ, ‖PowerSeries.coeff k H‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖PowerSeries.coeff n (H.subst F.exp - H)‖ ≤ (p : ℝ) ^ ((n - 1) / (p ^ 2 - 1)) ∧
      ‖PowerSeries.coeff n (H.subst F.exp - H.subst (FormalGroup.𝔾ₘ (R := K)).exp)‖ ≤
        (p : ℝ) ^ ((n - 1) / (p - 1)) := by
  have hp2 : 2 ≤ p := hp.out.two_le; have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hFexp : HasSlopeCoeffBound p (p ^ 2 - 1) F.exp := by
    rw [exp_eq_substInvOfIsUnit F]
    exact hasSlopeCoeffBound_substInv hp.out.one_le hF (by rw [F.coeff_one_log, norm_one])
  have hHF2 : ‖PowerSeries.coeff n (H.subst F.exp)‖ ≤ (p : ℝ) ^ ((n - 1) / (p ^ 2 - 1)) := by
    simpa only [one_mul] using norm_coeff_subst_le_of_integral hp.out.one_le zero_le_one hH hFexp hn
  have hHG1 : ‖PowerSeries.coeff n (H.subst (FormalGroup.𝔾ₘ (R := K)).exp)‖ ≤
      (p : ℝ) ^ ((n - 1) / (p - 1)) := by
    simpa only [one_mul] using norm_coeff_subst_le_of_integral hp.out.one_le zero_le_one hH
      (hasSlopeCoeffBound_serreTateExp (p := p) (K := K)) hn
  constructor
  · rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hHF2 (by rw [norm_neg]; exact (hH n).trans (one_le_pow₀ hp1)))
  · rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (hHF2.trans (pow_le_pow_right₀ hp1 (Nat.div_le_div_left (by omega) (by omega))))
      (by rw [norm_neg]; exact hHG1))

end SerreTateComparison

/-! ### 3. Prime-Summed Rounding Error `O(√(a / w))` and Main Jet Rounding Theorem -/

section PrimeSummedRounding

/-- Nonnegative logarithmic norm `log⁺ ‖x‖ = max 0 (Real.log ‖x‖)`. -/
@[expose] def logPlusNorm {K : Type*} [NormedAddCommGroup K] (x : K) : ℝ := max 0 (Real.log ‖x‖)

/-- Continuous height-2 slope main term `a / (w * (p² - 1))` at prime `p`. -/
@[expose] def heightTwoSlopeMain (p : ℕ) (a w : ℝ) : ℝ := a / (w * ((p : ℝ) ^ 2 - 1))

/-- Integer-rounded height-2 inversion exponent `⌊a / (w * (p² - 1))⌋₊` at prime `p`. -/
@[expose] def heightTwoInversionFloor (p : ℕ) (a w : ℝ) : ℕ := ⌊heightTwoSlopeMain p a w⌋₊

/-- Per-prime log-weighted rounding discrepancy `(a / (w(p² - 1)) - ⌊a / (w(p² - 1))⌋₊) log p`. -/
@[expose] def heightTwoRoundingTerm (p : ℕ) (a w : ℝ) : ℝ :=
  (heightTwoSlopeMain p a w - (heightTwoInversionFloor p a w : ℝ)) * Real.log p

/-- Prime-summed rounding error over a finite set `S` of primes. -/
@[expose] def primeSummedRoundingError (S : Finset ℕ) (a w : ℝ) : ℝ :=
  ∑ p ∈ S, heightTwoRoundingTerm p a w

/-- Per-prime Serre–Tate Taylor jet log-norm along the `(i, j)`-coordinate slice. -/
@[expose] def primeJetLogNorm (r s : ℕ) (i : Fin r) (j : Fin s)
    (G : ∀ p : ℕ, [Fact p.Prime] → PowerSeries ℚ_[p]) (N p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    logPlusNorm (taylorCoeffAtOrigin (Finsupp.single (i, j) N)
      (serreTateCoordEmbed ℚ_[p] r s i j (G p)))
  else 0

/-- On any prime `p`, `primeJetLogNorm` simplifies to `logPlusNorm (coeff N (G p))`. -/
@[simp]
theorem primeJetLogNorm_of_prime (r s : ℕ) (i : Fin r) (j : Fin s)
    (G : ∀ p : ℕ, [Fact p.Prime] → PowerSeries ℚ_[p]) (N p : ℕ) [hp : Fact p.Prime] :
    primeJetLogNorm r s i j G N p = logPlusNorm (PowerSeries.coeff N (G p)) := by
  rw [primeJetLogNorm, dite_eq_left hp.out]; dsimp only
  rw [taylorCoeffAtOrigin_serreTateCoordEmbed_single]

private lemma primeJetLogNorm_le_of_prime {r s : ℕ} (i : Fin r) (j : Fin s)
    (G : ∀ p : ℕ, [Fact p.Prime] → PowerSeries ℚ_[p]) {N p m : ℕ} (hp : p.Prime)
    (h : let _ : Fact p.Prime := ⟨hp⟩; ‖PowerSeries.coeff N (G p)‖ ≤ (p : ℝ) ^ m) :
    primeJetLogNorm r s i j G N p ≤ (m : ℝ) * Real.log p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [primeJetLogNorm_of_prime, logPlusNorm]
  have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  refine max_le (mul_nonneg (Nat.cast_nonneg m) hlogp) ?_
  by_cases h0 : ‖PowerSeries.coeff N (G p)‖ = 0
  · rw [h0, Real.log_zero]; exact mul_nonneg (Nat.cast_nonneg m) hlogp
  · exact (Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) h).trans_eq
      (Real.log_pow (p : ℝ) m)

private lemma nat_div_floor_eq_floor_div {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w)
    {d : ℕ} (hd : 1 ≤ d) : ⌊a / w⌋₊ / d = ⌊a / (w * (d : ℝ))⌋₊ := by
  have hwd : 0 < w * (d : ℝ) := mul_pos hw (by exact_mod_cast hd)
  refine le_antisymm ?_ ?_
  · rw [Nat.le_floor_iff (div_nonneg ha hwd.le), le_div_iff₀ hwd]
    have h1 : ((⌊a / w⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊a / w⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊a / w⌋₊ d
    calc ((⌊a / w⌋₊ / d : ℕ) : ℝ) * (w * (d : ℝ))
        = w * (((⌊a / w⌋₊ / d : ℕ) : ℝ) * (d : ℝ)) := by ring
      _ ≤ w * (a / w) :=
          mul_le_mul_of_nonneg_left (h1.trans (Nat.floor_le (div_nonneg ha hw.le))) hw.le
      _ = a := mul_div_cancel₀ a hw.ne'
  · rw [Nat.le_div_iff_mul_le hd, Nat.le_floor_iff (div_nonneg ha hw.le), le_div_iff₀ hw]
    have := (le_div_iff₀ hwd).mp (Nat.floor_le (div_nonneg ha hwd.le)); push_cast; linarith

private lemma exists_dyadic_shell {Y x : ℝ} {K : ℕ} (hgt : Y < x) (hle : x ≤ (2 : ℝ) ^ K * Y) :
    ∃ k < K, (2 : ℝ) ^ k * Y < x ∧ x ≤ (2 : ℝ) ^ (k + 1) * Y := by
  induction K with
  | zero => simp at hle; linarith
  | succ K ih =>
    by_cases hmid : x ≤ (2 : ℝ) ^ K * Y
    · obtain ⟨k, hk, h1, h2⟩ := ih hmid; exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · push Not at hmid; exact ⟨K, Nat.lt_succ_self K, hmid, hle⟩

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

/-- **Elementary Dyadic Chebyshev Tail Bound**: for any finite set `S` of primes exceeding `Y > 0`,
`∑ p ∈ S, log p / p² ≤ 4 log 4 / Y`. -/
theorem sum_log_div_sq_of_gt_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {Y : ℝ} (hY : 0 < Y) (hgt : ∀ p ∈ S, Y < (p : ℝ)) :
    ∑ p ∈ S, Real.log p / (p : ℝ) ^ 2 ≤ 4 * Real.log 4 / Y := by
  classical
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_ge ((S.sup id : ℕ) / Y)
  let B : ℕ → Finset ℕ := fun k ↦
    S.filter fun p ↦ (2 : ℝ) ^ k * Y < (p : ℝ) ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1) * Y
  have hsub : S ⊆ (Finset.range K).biUnion B := fun p hp ↦ by
    have hsup : (p : ℝ) ≤ (S.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hp
    have hK2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    obtain ⟨k, hk, h1, h2⟩ := exists_dyadic_shell (hgt p hp)
      (hsup.trans (((div_le_iff₀ hY).mp hK).trans (mul_le_mul_of_nonneg_right hK2 hY.le)))
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨hp, h1, h2⟩⟩
  have hnn : ∀ p : ℕ, 0 ≤ Real.log p / (p : ℝ) ^ 2 := fun p ↦
    div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _)
  have hshell : ∀ k ∈ Finset.range K,
      ∑ p ∈ B k, Real.log p / (p : ℝ) ^ 2 ≤ (2 * Real.log 4 / Y) * ((1 : ℝ) / 2) ^ k :=
    fun k _ ↦ by
    have h2kY : 0 < (2 : ℝ) ^ k * Y := by positivity
    have hterm : ∑ p ∈ B k, Real.log p / (p : ℝ) ^ 2 ≤
        (∑ p ∈ B k, Real.log p) / ((2 : ℝ) ^ k * Y) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun p hp ↦
        div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (sq_pos_of_pos h2kY)
          (sq_le_sq' (by linarith [(Finset.mem_filter.mp hp).2.1]) (Finset.mem_filter.mp hp).2.1.le)
    have htheta : ∑ p ∈ B k, Real.log p ≤ Real.log 4 * ((2 : ℝ) ^ (k + 1) * Y) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hS p (Finset.mem_filter.mp hp).1).pos,
          Nat.le_floor (Finset.mem_filter.mp hp).2.2⟩, hS p (Finset.mem_filter.mp hp).1⟩)
        fun p _ _ ↦ Real.log_natCast_nonneg p).trans (Chebyshev.theta_le_log4_mul_x (by positivity))
    refine (hterm.trans (div_le_div_of_nonneg_right htheta (sq_nonneg _))).trans_eq ?_
    rw [pow_succ, mul_pow, one_div, inv_pow]; field_simp
  have hgeom : ∑ k ∈ Finset.range K, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1) K,
      show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, div_neg, div_div_eq_mul_div, div_one]
    linarith [show (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K by positivity]
  exact (((Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnn p).trans
    (sum_biUnion_le_of_nonneg (Finset.range K) B hnn)).trans (Finset.sum_le_sum hshell)).trans
    (by rw [← Finset.mul_sum]
        have hpos : 0 ≤ 2 * Real.log 4 / Y := by positivity
        exact (mul_le_mul_of_nonneg_left hgeom hpos).trans_eq (by ring))

/-- **Explicit `O(√(a / w))` Prime-Summed Height-2 Rounding Error Bound**: for every finite set
`S` of primes and all `0 ≤ a`, `0 < w`,
`0 ≤ primeSummedRoundingError S a w ≤ (19 * Real.log 4 / 3) * √(a / w)`. -/
theorem primeSummedRoundingError_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w) :
    0 ≤ primeSummedRoundingError S a w ∧
      primeSummedRoundingError S a w ≤ (19 * Real.log 4 / 3) * Real.sqrt (a / w) := by
  classical
  refine ⟨Finset.sum_nonneg fun p hp ↦ ?_, ?_⟩
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    exact mul_nonneg (sub_nonneg.mpr (Nat.floor_le (div_nonneg ha (mul_pos hw (by nlinarith)).le)))
      (Real.log_natCast_nonneg p)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [primeSummedRoundingError, Finset.sum_eq_zero fun p _ ↦ by
      simp [heightTwoRoundingTerm, heightTwoInversionFloor, heightTwoSlopeMain],
      zero_div, Real.sqrt_zero, mul_zero]
  · set Y : ℝ := Real.sqrt (a / w)
    have hY_pos : 0 < Y := Real.sqrt_pos.mpr (div_pos ha_pos hw)
    have hY_sq : Y ^ 2 = a / w := Real.sq_sqrt (div_nonneg ha hw.le)
    set Sle := S.filter fun p : ℕ ↦ (p : ℝ) ≤ Y; set Sgt := S.filter fun p : ℕ ↦ ¬ (p : ℝ) ≤ Y
    rw [primeSummedRoundingError,
      ← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ ↦ (p : ℝ) ≤ Y)]
    have hsmall : ∑ p ∈ Sle, heightTwoRoundingTerm p a w ≤ Real.log 4 * Y :=
      (Finset.sum_le_sum fun p _ ↦ by
        have hlt : heightTwoSlopeMain p a w - (heightTwoInversionFloor p a w : ℝ) ≤ 1 := by
          have := Nat.lt_floor_add_one (heightTwoSlopeMain p a w)
          dsimp only [heightTwoInversionFloor]; linarith
        rw [heightTwoRoundingTerm]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hlt (Real.log_natCast_nonneg p)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hS p (Finset.mem_filter.mp hp).1).pos,
            Nat.le_floor (Finset.mem_filter.mp hp).2⟩, hS p (Finset.mem_filter.mp hp).1⟩)
          fun p _ _ ↦ Real.log_natCast_nonneg p).trans (Chebyshev.theta_le_log4_mul_x hY_pos.le))
    have hlarge : ∑ p ∈ Sgt, heightTwoRoundingTerm p a w ≤ (16 * Real.log 4 / 3) * Y := by
      have hSgt_p : ∀ p ∈ Sgt, p.Prime := fun p hp ↦ hS p (Finset.mem_filter.mp hp).1
      have hle_sum : ∑ p ∈ Sgt, heightTwoRoundingTerm p a w ≤
          (4 / 3 * (a / w)) * ∑ p ∈ Sgt, Real.log p / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hSgt_p p hp).two_le
        have hden : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
        have h34 : (1 : ℝ) / ((p : ℝ) ^ 2 - 1) ≤ (4 / 3) * (1 / (p : ℝ) ^ 2) := by
          rw [div_le_iff₀ hden]; field_simp; nlinarith
        have hdrop : heightTwoRoundingTerm p a w ≤
            (a / w) * (1 / ((p : ℝ) ^ 2 - 1)) * Real.log p :=
          (mul_le_mul_of_nonneg_right
            (sub_le_self (heightTwoSlopeMain p a w) (Nat.cast_nonneg _))
            (Real.log_natCast_nonneg p)).trans_eq (by simp only [heightTwoSlopeMain]; field_simp)
        exact hdrop.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h34 (div_nonneg ha hw.le))
          (Real.log_natCast_nonneg p)).trans_eq (by ring))
      exact (hle_sum.trans (mul_le_mul_of_nonneg_left (sum_log_div_sq_of_gt_le Sgt hSgt_p hY_pos
        fun p hp ↦ lt_of_not_ge (Finset.mem_filter.mp hp).2) (by positivity))).trans_eq
        (by rw [← hY_sq]; field_simp [hY_pos.ne']; ring)
    change ∑ p ∈ Sle, heightTwoRoundingTerm p a w + ∑ p ∈ Sgt, heightTwoRoundingTerm p a w ≤ _
    linarith

/-- **Formal-Inversion Taylor Jet Rounding Bound**: unifies height-2 Lagrange-inversion jet
valuations, Serre–Tate exponential discrepancy, and the `O(√(a / w))` prime-summed rounding error
for any finite set `S` of primes, `0 ≤ a`, `0 < w`, jet order `N = ⌊a / w⌋₊ + 1`, height-2 formal
group family `F p` over `ℚ_[p]`, and `p`-adically integral `H p` on `SerreTateRing ℚ_[p] r s`. -/
theorem formalInversion_jet_rounding_bound
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w)
    {r s : ℕ} (i : Fin r) (j : Fin s)
    (F : ∀ p : ℕ, [Fact p.Prime] → FormalGroup ℚ_[p])
    (hF : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → HasSlopeCoeffBound p (p ^ 2 - 1) (F p).log)
    (H : ∀ p : ℕ, [Fact p.Prime] → PowerSeries ℚ_[p])
    (hH : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ k : ℕ, ‖PowerSeries.coeff k (H p)‖ ≤ 1) :
    let N := ⌊a / w⌋₊ + 1
    (∑ p ∈ S, primeJetLogNorm r s i j (fun p _ ↦ (H p).subst (F p).exp) N p ≤
      ∑ p ∈ S, (heightTwoInversionFloor p a w : ℝ) * Real.log p) ∧
    (∑ p ∈ S, primeJetLogNorm r s i j (fun p _ ↦ (H p).subst (F p).exp - H p) N p ≤
      ∑ p ∈ S, (heightTwoInversionFloor p a w : ℝ) * Real.log p) ∧
    (∑ p ∈ S, primeJetLogNorm r s i j
        (fun p _ ↦ (H p).subst (F p).exp - (H p).subst (FormalGroup.𝔾ₘ (R := ℚ_[p])).exp) N p ≤
      ∑ p ∈ S, (⌊a / (w * ((p : ℝ) - 1))⌋₊ : ℝ) * Real.log p) ∧
    (0 ≤ (∑ p ∈ S, heightTwoSlopeMain p a w * Real.log p) -
        (∑ p ∈ S, (heightTwoInversionFloor p a w : ℝ) * Real.log p) ∧
      (∑ p ∈ S, heightTwoSlopeMain p a w * Real.log p) -
        (∑ p ∈ S, (heightTwoInversionFloor p a w : ℝ) * Real.log p) ≤
        (19 * Real.log 4 / 3) * Real.sqrt (a / w)) := by
  intro N
  have hN1 : 1 ≤ N := Nat.succ_pos _; have hNsub : N - 1 = ⌊a / w⌋₊ := Nat.add_sub_cancel _ 1
  have hfloor2 : ∀ p ∈ S, ⌊a / w⌋₊ / (p ^ 2 - 1) = heightTwoInversionFloor p a w := fun p hp ↦ by
    have hp2 : 2 ≤ p := (hS p hp).two_le; have : 4 ≤ p ^ 2 := by nlinarith
    rw [nat_div_floor_eq_floor_div ha hw (by omega : 1 ≤ p ^ 2 - 1),
      Nat.cast_sub (by omega : 1 ≤ p ^ 2), Nat.cast_pow, Nat.cast_one]; rfl
  have hfloor1 : ∀ p ∈ S, ⌊a / w⌋₊ / (p - 1) = ⌊a / (w * ((p : ℝ) - 1))⌋₊ := fun p hp ↦ by
    have hp2 : 2 ≤ p := (hS p hp).two_le
    rw [nat_div_floor_eq_floor_div ha hw (by omega : 1 ≤ p - 1),
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hround_eq : (∑ p ∈ S, heightTwoSlopeMain p a w * Real.log p) -
      (∑ p ∈ S, (heightTwoInversionFloor p a w : ℝ) * Real.log p) =
      primeSummedRoundingError S a w := by
    rw [primeSummedRoundingError, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [heightTwoRoundingTerm, sub_mul]
  refine ⟨Finset.sum_le_sum fun p hp ↦ primeJetLogNorm_le_of_prime i j _ (hS p hp) (by
      let _ : Fact p.Prime := ⟨hS p hp⟩
      have hFexp : HasSlopeCoeffBound p (p ^ 2 - 1) (F p).exp := by
        rw [exp_eq_substInvOfIsUnit (F p)]
        exact hasSlopeCoeffBound_substInv (hS p hp).one_le (hF p hp)
          (by rw [(F p).coeff_one_log, norm_one])
      rw [← hfloor2 p hp, ← hNsub]
      simpa only [one_mul] using
        norm_coeff_subst_le_of_integral (hS p hp).one_le zero_le_one (hH p hp) hFexp hN1),
    Finset.sum_le_sum fun p hp ↦ primeJetLogNorm_le_of_prime i j _ (hS p hp) (by
      let _ : Fact p.Prime := ⟨hS p hp⟩
      simpa only [hNsub, hfloor2 p hp] using
        (norm_coeff_serreTateExp_sub_heightTwoExp_le (p := p) (F p) (hF p hp) (hH p hp) hN1).1),
    Finset.sum_le_sum fun p hp ↦ primeJetLogNorm_le_of_prime i j _ (hS p hp) (by
      let _ : Fact p.Prime := ⟨hS p hp⟩
      simpa only [hNsub, hfloor1 p hp] using
        (norm_coeff_serreTateExp_sub_heightTwoExp_le (p := p) (F p) (hF p hp) (hH p hp) hN1).2),
    by rw [hround_eq]; exact primeSummedRoundingError_le S hS ha hw⟩

end PrimeSummedRounding

/-! ### 4. Ground Numerical Evaluations and Drop-One Sharpness Counterexamples -/

section GroundEvaluationsAndSharpness

/-- Closed `0`-binder ground evaluation at `p = 2`: height-2 Lubin–Tate exponential vanishes at
degrees `2, 3` and attains norm `2` at degree `4`, whereas `𝔾ₘ.exp` attains norm `2` at `2`. -/
theorem lubinTateHeightTwo_p2_eval :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    PowerSeries.coeff 2 (lubinTateHeightTwoFormalGroup 2 (1 : ℚ_[2])).exp = 0 ∧
      PowerSeries.coeff 3 (lubinTateHeightTwoFormalGroup 2 (1 : ℚ_[2])).exp = 0 ∧
      PowerSeries.coeff 4 (lubinTateHeightTwoFormalGroup 2 (1 : ℚ_[2])).exp = -(2 : ℚ_[2])⁻¹ ∧
      ‖PowerSeries.coeff 4 (lubinTateHeightTwoFormalGroup 2 (1 : ℚ_[2])).exp‖ = 2 ∧
      ‖PowerSeries.coeff 2 (FormalGroup.𝔾ₘ (R := ℚ_[2])).exp‖ = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : PowerSeries.coeff 4 (lubinTateHeightTwoFormalGroup 2 (1 : ℚ_[2])).exp =
      -(2 : ℚ_[2])⁻¹ := by
    simpa [Algebra.smul_def] using
      coeff_lubinTateHeightTwo_exp_prime_sq (K := ℚ_[2]) (p := 2) (by decide) 1
  refine ⟨coeff_lubinTateHeightTwo_exp_eq_zero_of_lt_sq (by decide) 1 (by decide) (by decide),
    coeff_lubinTateHeightTwo_exp_eq_zero_of_lt_sq (by decide) 1 (by decide) (by decide), h4,
    by rw [h4, norm_neg, norm_inv,
      show ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ by simpa using Padic.norm_p (p := 2), inv_inv], ?_⟩
  rw [FormalGroup.exp_𝔾ₘ, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    ite_eq_right (by decide), sub_zero, show (2 : ℕ).factorial = 2 by decide, map_div₀, map_one,
    map_natCast, one_div, norm_inv, Padic.norm_p, inv_inv]; norm_num

/-- Closed `0`-binder ground evaluation at `p = 3`: vanishing at degree `3`, exact degree-`9`
coefficient `-(3 : ℚ_[3])⁻¹` of norm `3`, and exact recovery via `taylorCoeffAtOrigin`. -/
theorem lubinTateHeightTwo_p3_eval :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    PowerSeries.coeff 3 (lubinTateHeightTwoFormalGroup 3 (1 : ℚ_[3])).exp = 0 ∧
      PowerSeries.coeff 9 (lubinTateHeightTwoFormalGroup 3 (1 : ℚ_[3])).exp = -(3 : ℚ_[3])⁻¹ ∧
      ‖PowerSeries.coeff 9 (lubinTateHeightTwoFormalGroup 3 (1 : ℚ_[3])).exp‖ = 3 ∧
      taylorCoeffAtOrigin (Finsupp.single ((0 : Fin 1), (0 : Fin 1)) 9)
        (serreTateCoordEmbed ℚ_[3] 1 1 0 0 (lubinTateHeightTwoFormalGroup 3 (1 : ℚ_[3])).exp) =
        -(3 : ℚ_[3])⁻¹ := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h9 : PowerSeries.coeff 9 (lubinTateHeightTwoFormalGroup 3 (1 : ℚ_[3])).exp =
      -(3 : ℚ_[3])⁻¹ := by
    simpa [Algebra.smul_def] using
      coeff_lubinTateHeightTwo_exp_prime_sq (K := ℚ_[3]) (p := 3) (by decide) 1
  exact ⟨coeff_lubinTateHeightTwo_exp_eq_zero_of_lt_sq (by decide) 1 (by decide) (by decide), h9,
    by rw [h9, norm_neg, norm_inv,
      show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ by simpa using Padic.norm_p (p := 3), inv_inv],
    by rw [taylorCoeffAtOrigin_serreTateCoordEmbed_single, h9]⟩

/-- Closed `0`-binder evaluation of `primeSummedRoundingError {2, 3} 10 1`. -/
theorem primeSummedRoundingError_p2_p3_eval :
    heightTwoInversionFloor 2 10 1 = 3 ∧ heightTwoInversionFloor 3 10 1 = 1 ∧
      primeSummedRoundingError ({2, 3} : Finset ℕ) 10 1 =
        (1 / 3 : ℝ) * Real.log 2 + (1 / 4 : ℝ) * Real.log 3 := by
  have hf2 : heightTwoInversionFloor 2 10 1 = 3 := by
    rw [heightTwoInversionFloor, heightTwoSlopeMain, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hf3 : heightTwoInversionFloor 3 10 1 = 1 := by
    rw [heightTwoInversionFloor, heightTwoSlopeMain, Nat.floor_eq_iff (by norm_num)]; norm_num
  refine ⟨hf2, hf3, ?_⟩
  rw [primeSummedRoundingError, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), heightTwoRoundingTerm,
    heightTwoRoundingTerm, hf2, hf3, heightTwoSlopeMain, heightTwoSlopeMain]; norm_num

/-- **Drop-One Sharpness (Height-1 Fails Height-2 Slope)**: `𝔾ₘ.exp` fails slope `1/(p² - 1)`. -/
theorem not_hasSlopeCoeffBound_heightTwo_serreTateExp (p : ℕ) [hp : Fact p.Prime] :
    ¬ HasSlopeCoeffBound p (p ^ 2 - 1) (FormalGroup.𝔾ₘ (R := ℚ_[p])).exp := by
  intro h; have hp2 : 2 ≤ p := hp.out.two_le; have hp_lt : p < p ^ 2 := by nlinarith
  have hbd := h.2 p hp.out.one_le
  rw [Nat.div_eq_of_lt (by omega : p - 1 < p ^ 2 - 1), pow_zero, FormalGroup.exp_𝔾ₘ, map_sub,
    PowerSeries.coeff_exp, PowerSeries.coeff_one, ite_eq_right hp.out.ne_zero, sub_zero, map_div₀,
    map_one, map_natCast, one_div, norm_inv,
    Padic.norm_natCast_eq_zpow (Nat.factorial_ne_zero p)] at hbd
  have hval : padicValNat p p.factorial = 1 := by
    have hleg := TauCeti.sub_one_mul_padicValNat_factorial_pow p 1
    rw [pow_one] at hleg; exact mul_left_cancel₀ (by omega : p - 1 ≠ 0) (by rw [hleg, mul_one])
  rw [hval, Nat.cast_one, zpow_neg_one, inv_inv] at hbd
  linarith [show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt]

/-- **Drop-One Sharpness (Exact `p²` Integrality Threshold)**: for every prime `p` and `‖u‖ = 1`,
`coeff (p ^ 2) (lubinTateHeightTwoFormalGroup p u).exp` is strictly non-integral. -/
theorem not_integral_lubinTateHeightTwo_exp_at_prime_sq (p : ℕ) [hp : Fact p.Prime]
    {u : ℚ_[p]} (hu : ‖u‖ = 1) :
    ¬ ‖PowerSeries.coeff (p ^ 2) (lubinTateHeightTwoFormalGroup p u).exp‖ ≤ 1 := by
  rw [coeff_lubinTateHeightTwo_exp_prime_sq hp.out.one_lt u, norm_neg, Algebra.smul_def,
    map_inv₀, map_natCast, norm_mul, norm_inv, Padic.norm_p, inv_inv, hu, mul_one]
  linarith [show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt]

/-- **Drop-One Sharpness (Unit-Norm Linear Coefficient)**: dropping `‖coeff 1 f‖ = 1` breaks
slope preservation under compositional inversion. -/
theorem not_hasSlopeCoeffBound_substInv_of_nonunit_linear_coeff (p : ℕ) [hp : Fact p.Prime] :
    ∃ (f : PowerSeries ℚ_[p]) (hf1 : IsUnit (PowerSeries.coeff 1 f)),
      HasSlopeCoeffBound p (p ^ 2 - 1) f ∧
        ¬ HasSlopeCoeffBound p (p ^ 2 - 1) (f.substInvOfIsUnit hf1) := by
  set f : PowerSeries ℚ_[p] := PowerSeries.C (p : ℚ_[p]) * PowerSeries.X
  have hf1_eq : PowerSeries.coeff 1 f = (p : ℚ_[p]) := by simp [f]
  have hf1 : IsUnit (PowerSeries.coeff 1 f) := by
    rw [hf1_eq]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨f, hf1, ⟨by simp [f], fun n _ ↦ ?_⟩, fun hinv ↦ ?_⟩
  · rw [show PowerSeries.coeff n f = if n = 1 then (p : ℚ_[p]) else 0 by
      simp [f, PowerSeries.coeff_X]]
    split_ifs with h1
    · subst h1; rw [Padic.norm_p]; simp only [Nat.sub_self, Nat.zero_div, pow_zero]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)
    · rw [norm_zero]; positivity
  · have h1 := hinv.2 1 le_rfl
    have hnm := congrArg (fun x : ℚ_[p] ↦ (p : ℝ) * ‖x‖) (by
      rw [← hf1_eq, PowerSeries.coeff_one_substInvOfIsUnit f hf1]; exact hf1.mul_val_inv :
      (p : ℚ_[p]) * PowerSeries.coeff 1 (f.substInvOfIsUnit hf1) = 1)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    rw [norm_mul, Padic.norm_p, norm_one, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul,
      mul_one] at hnm
    rw [hnm, Nat.sub_self, Nat.zero_div, pow_zero] at h1
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith

/-- **Drop-One Sharpness (Invertible Linear Coefficient)**: over any nontrivial commutative ring,
`X²` admits no formal right compositional inverse. -/
theorem not_exists_subst_rightInv_of_coeff_one_eq_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∃ g : PowerSeries R, PowerSeries.HasSubst g ∧
      (PowerSeries.X ^ 2 : PowerSeries R).subst g = PowerSeries.X := by
  rintro ⟨g, hg, hfg⟩
  rw [PowerSeries.subst_pow hg, PowerSeries.subst_X hg, sq] at hfg
  have h0 := congrArg (PowerSeries.coeff 0) hfg; have h1 := congrArg (PowerSeries.coeff 1) hfg
  rw [PowerSeries.coeff_X, ite_eq_right (by decide), PowerSeries.coeff_mul,
    show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton] at h0
  rw [PowerSeries.coeff_X, ite_eq_left rfl, PowerSeries.coeff_mul,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))] at h1
  set a : R := PowerSeries.coeff 0 g; set b : R := PowerSeries.coeff 1 g
  have ha0 : a = 0 := by
    calc a = a * (a * b + b * a) := by rw [h1, mul_one]
      _ = (a * a) * (b + b) := by ring
      _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero (by rw [← h1, ha0, zero_mul, mul_zero, add_zero] : (1 : R) = 0)

/-- **Drop-One Sharpness (Primality Hypothesis `hS` Essential)**: dropping primality breaks
`O(√(a / w))` by a `log (a / w)` factor on composite intervals `Icc (M + 1) (2 * M)`. -/
theorem not_roundingBound_of_composite_set (C : ℝ) :
    ∃ (M : ℕ), 1 ≤ M ∧
      C * Real.sqrt ((M : ℝ) ^ 2 / 1) <
        primeSummedRoundingError (Finset.Icc (M + 1) (2 * M)) ((M : ℝ) ^ 2) 1 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (Real.exp (4 * max C 0)))
  have hM1 : 1 ≤ M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM).le
  have hlogM : 4 * max C 0 < Real.log M := by
    rw [← Real.log_exp (4 * max C 0)]
    exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hM)
  refine ⟨M, hM1, ?_⟩; have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hsum_ge : (M : ℝ) * ((1 / 4 : ℝ) * Real.log M) ≤
      primeSummedRoundingError (Finset.Icc (M + 1) (2 * M)) ((M : ℝ) ^ 2) 1 :=
    (by rw [Finset.sum_const, Nat.card_Icc, show 2 * M + 1 - (M + 1) = M by omega,
        nsmul_eq_mul] : (M : ℝ) * ((1 / 4 : ℝ) * Real.log M) =
        ∑ _k ∈ Finset.Icc (M + 1) (2 * M), (1 / 4 : ℝ) * Real.log M).trans_le <|
      Finset.sum_le_sum fun k hk ↦ by
        have hk_gt : (M : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk_le : (k : ℝ) ≤ 2 * M := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hden_pos : 0 < (k : ℝ) ^ 2 - 1 := by nlinarith
        rw [heightTwoRoundingTerm, show heightTwoInversionFloor k ((M : ℝ) ^ 2) 1 = 0 by
          rw [heightTwoInversionFloor, heightTwoSlopeMain, one_mul, Nat.floor_eq_zero]
          exact (div_lt_one hden_pos).mpr (by nlinarith), Nat.cast_zero, sub_zero,
          heightTwoSlopeMain, one_mul]
        have hlog_le : Real.log M ≤ Real.log k := Real.log_le_log hM_pos (by linarith)
        exact (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans
          (mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by norm_num) hden_pos).mpr (by nlinarith))
            ((Real.log_natCast_nonneg M).trans hlog_le))
  rw [div_one, Real.sqrt_sq (Nat.cast_nonneg M)]; nlinarith [le_max_left C 0]

/-- **Asymptotic Optimality of the `√(a / w)` Rate**: for all sufficiently large `M`, the prime set
`S = (Ioc M (3 * M)).filter Nat.Prime` attains
`(Real.log 2 / 18) * √(M² / 1) ≤ primeSummedRoundingError S (M²) 1`. -/
theorem exists_primeSummedRoundingError_ge_const_mul_sqrt :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      (Real.log 2 / 18) * Real.sqrt ((M : ℝ) ^ 2 / 1) ≤
        primeSummedRoundingError ((Finset.Ioc M (3 * M)).filter Nat.Prime) ((M : ℝ) ^ 2) 1 := by
  refine ⟨192 ^ 4, fun M hM ↦ ?_⟩
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast le_trans (by decide : 1 ≤ 192 ^ 4) hM
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set y : ℝ := Real.sqrt (Real.sqrt (4 * (M : ℝ)))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hy2 : y ^ 2 = Real.sqrt (4 * (M : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy4 : y ^ 4 = 4 * (M : ℝ) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, Real.sq_sqrt (by positivity)]
  have hy_ge : (192 : ℝ) ≤ y := by
    have hMr : ((192 ^ 4 : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    push_cast at hMr; by_contra hlt; push Not at hlt; have : y ^ 4 < (192 : ℝ) ^ 4 := by gcongr
    linarith
  have hlog4M : Real.log (4 * (M : ℝ)) ≤ 4 * y := by
    rw [← hy4, Real.log_pow]; push_cast
    linarith [(Real.log_le_sub_one_of_pos hy_pos).trans (by linarith : y - 1 ≤ y)]
  have hsmall_mul : Real.log (3 * (M : ℝ) + 1) +
      2 * Real.sqrt (3 * (M : ℝ)) * Real.log (3 * (M : ℝ)) ≤ (Real.log 2 / 2) * (M : ℝ) := by
    have h1 := (Real.log_le_log (by positivity) (by linarith : 3 * (M : ℝ) + 1 ≤ 4 * M)).trans
      hlog4M
    have h2 : 2 * Real.sqrt (3 * (M : ℝ)) * Real.log (3 * (M : ℝ)) ≤ 8 * y ^ 3 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (by linarith)).trans_eq hy2.symm)
        (by norm_num)) ((Real.log_le_log (by positivity) (by linarith)).trans hlog4M)
        (Real.log_nonneg (by linarith)) (by positivity)).trans_eq (by ring)
    have : y ≤ y ^ 3 := by nlinarith
    have : 12 * y ^ 3 ≤ (1 / 16 : ℝ) * y ^ 4 := by nlinarith
    have : (1 / 16 : ℝ) * y ^ 4 ≤ (Real.log 2 / 2) * (M : ℝ) := by rw [hy4]; nlinarith
    linarith
  have hdiff_set : ∑ p ∈ (Finset.Ioc M (3 * M)).filter Nat.Prime, Real.log p =
      Chebyshev.theta (3 * M) - Chebyshev.theta M := by
    have hsplit : (Finset.Ioc 0 (3 * M)).filter Nat.Prime =
        (Finset.Ioc 0 M).filter Nat.Prime ∪ (Finset.Ioc M (3 * M)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
      exact ⟨fun ⟨⟨h0, h3⟩, hp⟩ ↦ if h : p ≤ M then Or.inl ⟨⟨h0, h⟩, hp⟩
          else Or.inr ⟨⟨by omega, h3⟩, hp⟩,
        fun h ↦ h.elim (fun ⟨⟨h0, _⟩, hp⟩ ↦ ⟨⟨h0, by omega⟩, hp⟩)
          (fun ⟨⟨_, h3⟩, hp⟩ ↦ ⟨⟨by omega, h3⟩, hp⟩)⟩
    unfold Chebyshev.theta
    rw [show (3 * (M : ℝ)) = ((3 * M : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
      Nat.floor_natCast, hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega), add_sub_cancel_left]
  have hsum : (1 / 9 : ℝ) * (Chebyshev.theta (3 * M) - Chebyshev.theta M) ≤
      primeSummedRoundingError ((Finset.Ioc M (3 * M)).filter Nat.Prime) ((M : ℝ) ^ 2) 1 := by
    rw [← hdiff_set, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpr : (M : ℝ) + 1 ≤ p := by exact_mod_cast hm.1
    have hpr2 : (p : ℝ) ≤ 3 * M := by exact_mod_cast hm.2
    have hden_pos : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    rw [heightTwoRoundingTerm, show heightTwoInversionFloor p ((M : ℝ) ^ 2) 1 = 0 by
      rw [heightTwoInversionFloor, heightTwoSlopeMain, one_mul, Nat.floor_eq_zero]
      exact (div_lt_one hden_pos).mpr (by nlinarith), Nat.cast_zero, sub_zero,
      heightTwoSlopeMain, one_mul]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by norm_num) hden_pos).mpr (by nlinarith)) (Real.log_natCast_nonneg p)
  have hge := Chebyshev.theta_ge (3 * M)
  have hle := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)
  rw [show ((3 * M : ℕ) : ℝ) = 3 * (M : ℝ) by push_cast; ring] at hge
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at hle
  rw [div_one, Real.sqrt_sq (Nat.cast_nonneg M)]; linarith

end GroundEvaluationsAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.SerreTateCompletion.FormalInversionJet

end
