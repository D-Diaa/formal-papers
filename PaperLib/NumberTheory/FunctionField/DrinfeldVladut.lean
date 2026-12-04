/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FunctionField.HasseWeilSerre
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.LiminfLimsup

import PaperLib.FieldTheory.FunctionField.ArtinSchreier
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Place Bounds, Ihara's Constant, and the Drinfeld--Vlăduț Bound

For an algebraic function field `F / k` of one variable over an exact finite constant field `k`
of cardinality `q = |k|` and genus `g = genus k F`, this module establishes:

* **Hasse--Weil bound (real square-root form)**:
  `|(N_1(F / k) : ℝ) - (q + 1)| ≤ 2 * g * Real.sqrt q`.
* **Higher-degree place counts** `degreePlaceCount k F r` (`B_r(F / k)`) and the divisor-sum
  identity `N_r(F / k) = ∑ d ∈ r.divisors, d * B_d(F / k)`.
* **Higher-degree place bound**: for all `r ≥ 1`,
  `|(B_r(F / k) : ℝ) - q^r / r| < (2 + 7 * g) * q^(r / 2) / r`.
* **Existence of function fields of every genus `g : ℕ`** realized as intermediate fields of
  `AlgebraicClosure (RatFunc k)` with exact constant field `k`.
* **Maximum rational places `maxRationalPlaces k g` (`N_q(g)`)** and **Ihara's constant**
  `iharaConstant k = Filter.limsup (fun g ↦ (N_q(g) : ℝ) / g) Filter.atTop`.
* **The Drinfeld--Vlăduț bound**: `iharaConstant k ≤ Real.sqrt q - 1`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `FunctionField.DrinfeldVladut.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt`,
  `FunctionField.DrinfeldVladut.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt`.
* `FunctionField.DrinfeldVladut.degreePlaceCount`, `_def`, `_one`, `_zero`,
  `FunctionField.DrinfeldVladut.placeDegreeDivSum_eq_sum_divisors`,
  `FunctionField.DrinfeldVladut.abs_degreePlaceCount_sub_div_lt`.
* `FunctionField.DrinfeldVladut.exists_functionField_genus_eq`,
  `FunctionField.DrinfeldVladut.maxRationalPlaces`, `_def`,
  `FunctionField.DrinfeldVladut.bddAbove_rationalPlaces`,
  `FunctionField.DrinfeldVladut.natCard_rationalPlaces_le_maxRationalPlaces`,
  `FunctionField.DrinfeldVladut.exists_functionField_natCard_rationalPlaces_eq_maxRationalPlaces`,
  `FunctionField.DrinfeldVladut.maxRationalPlaces_le_hasseWeil`,
  `FunctionField.DrinfeldVladut.maxRationalPlaces_zero`,
  `FunctionField.DrinfeldVladut.iharaConstant`, `_def`, `_nonneg`,
  `FunctionField.DrinfeldVladut.iharaConstant_le_sqrt_sub_one`.
-/

public section

open Polynomial TauCeti
open scoped BigOperators IntermediateField

namespace FunctionField.DrinfeldVladut

universe u v w

/-! ### 1. Hasse--Weil bound in square-root form -/

section HasseWeil

/-- **Hasse--Weil bound (real square-root form)**: for an algebraic function field `F / k` of one
variable over a finite exact constant field `k`,
`|(N_1(F / k) : ℝ) - (|k| + 1)| ≤ 2 * g * √|k|`. -/
theorem abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(Nat.card {P : Place k F // P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) := by
  have hserre := TauCeti.abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul hF hex
  have hm : (Nat.sqrt (4 * Nat.card k) : ℝ) ≤ 2 * Real.sqrt (Nat.card k : ℝ) := by
    rw [TauCeti.natSqrt_four_mul_eq_floor_two_sqrt]; exact Nat.floor_le (by positivity)
  calc |(Nat.card {P : Place k F // P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)|
      ≤ (genus k F : ℝ) * (Nat.sqrt (4 * Nat.card k) : ℝ) := hserre
    _ ≤ (genus k F : ℝ) * (2 * Real.sqrt (Nat.card k : ℝ)) :=
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ = 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) := by ring

/-- **Hasse--Weil bound** expressed using `TauCeti.rationalPlaceCount`. -/
theorem abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(rationalPlaceCount k F : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k : ℝ) := by
  rw [rationalPlaceCount_def]
  exact abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hF hex

end HasseWeil

/-! ### 2. Higher-degree place counts and divisor-sum decomposition -/

section DegreePlaceCount

/-- The number `B_r(F / k)` of places of degree `r` of an algebraic function field `F / k`. -/
noncomputable def degreePlaceCount (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
    (r : ℕ) : ℕ :=
  Nat.card {P : Place k F // P.degree = r}

/-- Definitional unfolding of `degreePlaceCount`. -/
theorem degreePlaceCount_def (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
    (r : ℕ) :
    degreePlaceCount k F r = Nat.card {P : Place k F // P.degree = r} :=
  (rfl)

/-- At degree `1`, `degreePlaceCount` coincides with `TauCeti.rationalPlaceCount`. -/
@[simp, grind =]
theorem degreePlaceCount_one (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] :
    degreePlaceCount k F 1 = rationalPlaceCount k F := by
  rw [degreePlaceCount_def, rationalPlaceCount_def]; exact Nat.card_congr (Equiv.refl _)

/-- Every place of an algebraic function field has positive degree, so there are no places of
degree `0`. -/
theorem degreePlaceCount_zero {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) :
    degreePlaceCount k F 0 = 0 := by
  rw [degreePlaceCount_def]
  have _ : IsEmpty {P : Place k F // P.degree = 0} :=
    ⟨fun ⟨P, hP⟩ ↦ by have := P.one_le_degree_of_isFunctionField hF; omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- **Divisor-sum decomposition** for higher-degree places: for every `r ≥ 1` over a finite
constant field, `placeDegreeDivSum k F r = ∑ d ∈ r.divisors, d * degreePlaceCount k F d`. -/
theorem placeDegreeDivSum_eq_sum_divisors
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {r : ℕ} (hr : 1 ≤ r) :
    placeDegreeDivSum k F r = ∑ d ∈ r.divisors, d * degreePlaceCount k F d := by
  classical
  have hfinS : {P : Place k F | P.degree ∣ r}.Finite :=
    (Place.finite_setOf_degree_le hF r).subset fun P hP ↦ Nat.le_of_dvd hr hP
  have hsupp : (Function.support fun P : Place k F ↦ if P.degree ∣ r then P.degree else 0) ⊆
      hfinS.toFinset := fun P hP ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact hfinS.mem_toFinset.mpr hP.1
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp]
  have hsum_deg : ∑ P ∈ hfinS.toFinset, (if P.degree ∣ r then P.degree else 0) =
      ∑ P ∈ hfinS.toFinset, P.degree := Finset.sum_congr rfl fun P hP ↦
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hfinS.mem_toFinset.mp hP))
  have hmaps : ∀ P ∈ hfinS.toFinset, P.degree ∈ r.divisors := fun P hP ↦
    Nat.mem_divisors.mpr ⟨hfinS.mem_toFinset.mp hP, by omega⟩
  rw [hsum_deg, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
  have hfib_sum : ∑ P ∈ hfinS.toFinset.filter (fun P ↦ P.degree = d), P.degree =
      (hfinS.toFinset.filter (fun P ↦ P.degree = d)).card * d := by
    rw [Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.mp hP).2,
      Finset.sum_const, smul_eq_mul]
  rw [hfib_sum, mul_comm]; congr 1
  have hfin_d : {P : Place k F | P.degree = d}.Finite :=
    (Place.finite_setOf_degree_le hF d).subset fun _ hP ↦ le_of_eq hP
  have hset_eq : hfinS.toFinset.filter (fun P ↦ P.degree = d) = hfin_d.toFinset := by
    ext P; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hd_dvd, h⟩⟩
  rw [hset_eq, degreePlaceCount_def, ← Set.ncard_eq_toFinset_card _ hfin_d,
    ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.refl _)).symm

end DegreePlaceCount

/-! ### 3. Bound on the number of degree-`r` places -/

section DegreePlaceBound

private lemma norm_multiset_map_pow_sum_le (S : Multiset ℂ) (m : ℕ) :
    ‖(S.map (· ^ m)).sum‖ ≤ (S.map fun α ↦ ‖α ^ m‖).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma abs_placeDegreeDivSum_sub_le
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {m : ℕ} (hm : 1 ≤ m) :
    |(placeDegreeDivSum k F m : ℝ) - ((Nat.card k : ℝ) ^ m + 1)| ≤
      2 * (genus k F : ℝ) * (Nat.card k : ℝ) ^ ((m : ℝ) / 2) := by
  obtain ⟨R, hRcard, hRne, hRprod, htrace⟩ :=
    TauCeti.exists_reciprocalRoots_and_trace_formula hF hex
  have heqC : (((placeDegreeDivSum k F m : ℝ) - ((Nat.card k : ℝ) ^ m + 1) : ℝ) : ℂ) =
      -(R.map (· ^ m)).sum := by push_cast; linear_combination htrace m hm
  have hnorm_eq :
      |(placeDegreeDivSum k F m : ℝ) - ((Nat.card k : ℝ) ^ m + 1)| = ‖(R.map (· ^ m)).sum‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, heqC, norm_neg]
  have hmap_eq : R.map (fun α ↦ ‖α ^ m‖) =
      Multiset.replicate R.card ((Real.sqrt (Nat.card k : ℝ)) ^ m) := by
    rw [← Multiset.map_const']
    exact Multiset.map_congr rfl fun α hα ↦ by
      rw [norm_pow, TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hF hex hRprod hα (hRne α hα)]
  have hsum_bound : ‖(R.map (· ^ m)).sum‖ ≤
      (R.card : ℝ) * (Real.sqrt (Nat.card k : ℝ)) ^ m :=
    (norm_multiset_map_pow_sum_le R m).trans_eq (by
      rw [hmap_eq, Multiset.sum_replicate, nsmul_eq_mul])
  have hsqrt_pow :
      (Real.sqrt (Nat.card k : ℝ)) ^ m = (Nat.card k : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_comm, ← div_eq_mul_one_div]
  rw [hnorm_eq]
  calc ‖(R.map (· ^ m)).sum‖
      ≤ (R.card : ℝ) * (Real.sqrt (Nat.card k : ℝ)) ^ m := hsum_bound
    _ = 2 * (genus k F : ℝ) * (Nat.card k : ℝ) ^ ((m : ℝ) / 2) := by
        rw [hRcard, hsqrt_pow]; push_cast; ring

private lemma placeDegreeDivSum_le
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {m : ℕ} (hm : 1 ≤ m) :
    (placeDegreeDivSum k F m : ℝ) ≤
    (Nat.card k : ℝ) ^ m + 1 + 2 * (genus k F : ℝ) * (Nat.card k : ℝ) ^ ((m : ℝ) / 2) := by
  linarith [(abs_le.mp (abs_placeDegreeDivSum_sub_le hF hex hm)).2]

private lemma mul_degreePlaceCount_le_placeDegreeDivSum
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {d : ℕ} (hd : 1 ≤ d) :
    d * degreePlaceCount k F d ≤ placeDegreeDivSum k F d := by
  rw [placeDegreeDivSum_eq_sum_divisors hF hd]
  exact Finset.single_le_sum (f := fun e ↦ e * degreePlaceCount k F e)
    (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

private lemma sum_range_nat_pow_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), q ^ d ≤ 2 * q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hq_pos : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hmul : 2 * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right (q ^ m) hq
    omega

private lemma sum_Ico_one_pow_le {q : ℕ} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ 2 * q ^ m - 2 := by
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m :=
    Finset.ext fun x ↦ by simp [Finset.mem_Ico, Finset.mem_Icc]
  have h := sum_range_nat_pow_le hq m
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1), pow_zero,
    hIco] at h
  omega

private lemma sum_Icc_one_rpow_half_le {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, q ^ ((d : ℝ) / 2) ≤ 4 * q ^ ((m : ℝ) / 2) := by
  have hsum : ∀ n : ℕ,
      ∑ d ∈ Finset.range (n + 1), (Real.sqrt q) ^ d ≤ 4 * (Real.sqrt q) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hsq : 16 ≤ (3 * Real.sqrt q) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      have hlin : 4 ≤ 3 * Real.sqrt q := by nlinarith [Real.sqrt_nonneg q]
      have hp : 0 ≤ (Real.sqrt q) ^ n := pow_nonneg (Real.sqrt_nonneg q) n
      calc ∑ d ∈ Finset.range (n + 1), (Real.sqrt q) ^ d + (Real.sqrt q) ^ n * Real.sqrt q
          ≤ 4 * (Real.sqrt q) ^ n + (Real.sqrt q) ^ n * Real.sqrt q := add_le_add ih le_rfl
        _ = (4 + Real.sqrt q) * (Real.sqrt q) ^ n := by ring
        _ ≤ (4 * Real.sqrt q) * (Real.sqrt q) ^ n := mul_le_mul_of_nonneg_right (by linarith) hp
        _ = 4 * ((Real.sqrt q) ^ n * Real.sqrt q) := by ring
  have hrew : ∑ d ∈ Finset.Icc 1 m, q ^ ((d : ℝ) / 2) =
      ∑ d ∈ Finset.Icc 1 m, (Real.sqrt q) ^ d := Finset.sum_congr rfl fun d _ ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      mul_comm, ← div_eq_mul_one_div]
  have hle : ∑ d ∈ Finset.Icc 1 m, (Real.sqrt q) ^ d ≤
      ∑ d ∈ Finset.range (m + 1), (Real.sqrt q) ^ d :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2))
      (fun _ _ _ ↦ pow_nonneg (Real.sqrt_nonneg q) _)
  have hrhs : (Real.sqrt q) ^ m = q ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      mul_comm, ← div_eq_mul_one_div]
  exact hrew ▸ hle.trans ((hsum m).trans (by rw [hrhs]))

private lemma sum_subset_Icc_mul_degreePlaceCount_le
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {S : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m) :
    ∑ d ∈ S, (d : ℝ) * (degreePlaceCount k F d : ℝ) ≤
      2 * (Nat.card k : ℝ) ^ m - 2 + (m : ℝ) +
        8 * (genus k F : ℝ) * (Nat.card k : ℝ) ^ ((m : ℝ) / 2) := by
  set q : ℕ := Nat.card k
  set g : ℕ := genus k F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hqR2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hcalc : ∑ d ∈ S, (d : ℝ) * (degreePlaceCount k F d : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * (q : ℝ) ^ ((d : ℝ) / 2)) :=
    calc ∑ d ∈ S, (d : ℝ) * (degreePlaceCount k F d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 m, (d : ℝ) * (degreePlaceCount k F d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity
      _ ≤ ∑ d ∈ Finset.Icc 1 m, (placeDegreeDivSum k F d : ℝ) := Finset.sum_le_sum fun d hd ↦ by
          exact_mod_cast mul_degreePlaceCount_le_placeDegreeDivSum hF (Finset.mem_Icc.mp hd).1
      _ ≤ ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * (q : ℝ) ^ ((d : ℝ) / 2)) :=
          Finset.sum_le_sum fun d hd ↦ placeDegreeDivSum_le hF hex (Finset.mem_Icc.mp hd).1
  have hsplit :
      ∑ d ∈ Finset.Icc 1 m, ((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * (q : ℝ) ^ ((d : ℝ) / 2)) =
        (∑ d ∈ Finset.Icc 1 m, (q : ℝ) ^ d) + (m : ℝ) +
          2 * (g : ℝ) * ∑ d ∈ Finset.Icc 1 m, (q : ℝ) ^ ((d : ℝ) / 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hpow_sum : ∑ d ∈ Finset.Icc 1 m, (q : ℝ) ^ d ≤ 2 * (q : ℝ) ^ m - 2 := by
    have h2le : 2 ≤ 2 * q ^ m := by have := Nat.one_le_pow m q (by omega); omega
    have hR : ((∑ d ∈ Finset.Icc 1 m, q ^ d : ℕ) : ℝ) ≤ ((2 * q ^ m - 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_Ico_one_pow_le hq2 hm)
    rw [Nat.cast_sub h2le] at hR; push_cast at hR; exact hR
  have hrpow_sum : 2 * (g : ℝ) * ∑ d ∈ Finset.Icc 1 m, (q : ℝ) ^ ((d : ℝ) / 2) ≤
      8 * (g : ℝ) * (q : ℝ) ^ ((m : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (sum_Icc_one_rpow_half_le hqR2 m)
      (by positivity : (0 : ℝ) ≤ 2 * (g : ℝ))).trans_eq (by ring)
  linarith

private lemma nat_pow_le_rpow_half {q : ℝ} (hq : 1 ≤ q) {a r : ℕ} (har : 2 * a ≤ r) :
    q ^ a ≤ q ^ ((r : ℝ) / 2) := by
  rw [← Real.rpow_natCast q a]
  exact Real.rpow_le_rpow_of_exponent_le hq (by
    have hhar : ((2 * a : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr har
    push_cast at hhar; linarith)

private lemma rpow_half_le_rpow_half {q : ℝ} (hq : 1 ≤ q) {a b : ℕ} (hab : a ≤ b) :
    q ^ ((a : ℝ) / 2) ≤ q ^ ((b : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_le hq (by
    have hhab : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith)

/-- **Corollary 2.5 (Higher-degree place bound)**: for any algebraic function field `F / k` of one
variable over a finite exact constant field `k` and any `r ≥ 1`,
`|(degreePlaceCount k F r : ℝ) - |k|^r / r| < (2 + 7 * g) * |k|^(r / 2) / r`. -/
theorem abs_degreePlaceCount_sub_div_lt
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {r : ℕ} (hr : 1 ≤ r) :
    |(degreePlaceCount k F r : ℝ) - (Nat.card k : ℝ) ^ r / r| <
      (2 + 7 * (genus k F : ℝ)) * (Nat.card k : ℝ) ^ ((r : ℝ) / 2) / r := by
  set q : ℕ := Nat.card k
  set g : ℕ := genus k F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hqR2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsqrt_gt_one : 1 < Real.sqrt (q : ℝ) := by rw [Real.lt_sqrt (by positivity)]; linarith
  have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have hrpow_pos : 0 < (q : ℝ) ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos hqR_pos _
  suffices hmain :
      |(r : ℝ) * (degreePlaceCount k F r : ℝ) - (q : ℝ) ^ r| <
        (2 + 7 * (g : ℝ)) * (q : ℝ) ^ ((r : ℝ) / 2) by
    have hid : (degreePlaceCount k F r : ℝ) - (q : ℝ) ^ r / (r : ℝ) =
        ((r : ℝ) * (degreePlaceCount k F r : ℝ) - (q : ℝ) ^ r) / (r : ℝ) := by
      field_simp [hr_pos.ne']
    rw [hid, abs_div, abs_of_pos hr_pos]
    exact div_lt_div_of_pos_right hmain hr_pos
  have hNr_split :
      (placeDegreeDivSum k F r : ℝ) =
        (r : ℝ) * (degreePlaceCount k F r : ℝ) +
          ∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) := by
    have h := placeDegreeDivSum_eq_sum_divisors hF hr
    rw [← Nat.insert_self_properDivisors (by omega : r ≠ 0),
      Finset.sum_insert Nat.self_notMem_properDivisors] at h
    exact_mod_cast h
  have hdiff_eq :
      (r : ℝ) * (degreePlaceCount k F r : ℝ) - (q : ℝ) ^ r =
        ((placeDegreeDivSum k F r : ℝ) - ((q : ℝ) ^ r + 1)) +
          (1 - ∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ)) := by linarith
  have hNr_bound := abs_placeDegreeDivSum_sub_le hF hex hr
  change |(placeDegreeDivSum k F r : ℝ) - ((q : ℝ) ^ r + 1)| ≤
    2 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) at hNr_bound
  have htarget_all : (2 + 7 * (g : ℝ)) * (q : ℝ) ^ ((r : ℝ) / 2) =
      2 * (q : ℝ) ^ ((r : ℝ) / 2) + 7 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by ring
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hprop : Nat.properDivisors 1 = ∅ := rfl
    rw [hdiff_eq, hprop, Finset.sum_empty, sub_zero]
    have h1 := (abs_add_le ((placeDegreeDivSum k F 1 : ℝ) - ((q : ℝ) ^ 1 + 1)) 1).trans
      (add_le_add hNr_bound (by norm_num : |(1 : ℝ)| ≤ 1))
    have hrpow1 : (q : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (q : ℝ) := by
      rw [Nat.cast_one, Real.sqrt_eq_rpow]
    rw [hrpow1] at h1 htarget_all ⊢
    have h27 : 2 * (g : ℝ) * Real.sqrt (q : ℝ) ≤ 7 * (g : ℝ) * Real.sqrt (q : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  rcases eq_or_lt_of_le (show 2 ≤ r by omega) with rfl | hr3
  · have hprop : Nat.properDivisors 2 = {1} := by decide
    have hB1 : degreePlaceCount k F 1 = placeDegreeDivSum k F 1 := by
      have h := placeDegreeDivSum_eq_sum_divisors hF le_rfl; simpa using h.symm
    have hrewrite :
        ((2 : ℕ) : ℝ) * (degreePlaceCount k F 2 : ℝ) - (q : ℝ) ^ 2 =
          ((placeDegreeDivSum k F 2 : ℝ) - ((q : ℝ) ^ 2 + 1)) -
            ((placeDegreeDivSum k F 1 : ℝ) - ((q : ℝ) ^ 1 + 1)) - (q : ℝ) := by
      rw [hdiff_eq, hprop, Finset.sum_singleton, Nat.cast_one, one_mul, hB1]; ring
    have hN1 := abs_placeDegreeDivSum_sub_le hF hex (m := 1) le_rfl
    have hN2 := abs_placeDegreeDivSum_sub_le hF hex (m := 2) (by decide)
    change |(placeDegreeDivSum k F 1 : ℝ) - ((q : ℝ) ^ 1 + 1)| ≤
      2 * (g : ℝ) * (q : ℝ) ^ (((1 : ℕ) : ℝ) / 2) at hN1
    change |(placeDegreeDivSum k F 2 : ℝ) - ((q : ℝ) ^ 2 + 1)| ≤
      2 * (g : ℝ) * (q : ℝ) ^ (((2 : ℕ) : ℝ) / 2) at hN2
    rw [Nat.cast_one, ← Real.sqrt_eq_rpow] at hN1
    have hpow2 : (q : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = (q : ℝ) := by norm_num
    rw [hpow2] at hN2 ⊢
    have htri : |((2 : ℕ) : ℝ) * (degreePlaceCount k F 2 : ℝ) - (q : ℝ) ^ 2| ≤
        |(placeDegreeDivSum k F 2 : ℝ) - ((q : ℝ) ^ 2 + 1)| +
          |(placeDegreeDivSum k F 1 : ℝ) - ((q : ℝ) ^ 1 + 1)| + |(q : ℝ)| := by
      rw [hrewrite]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_of_pos hqR_pos] at htri
    have hsqrt_le_q : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      nlinarith only [Real.sq_sqrt hqR_pos.le, hqR2]
    have hg_sq : 2 * (g : ℝ) * Real.sqrt (q : ℝ) ≤ 2 * (g : ℝ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le_q (by linarith)
    have h47 : 2 * (g : ℝ) * (q : ℝ) + 2 * (g : ℝ) * (q : ℝ) ≤ 7 * (g : ℝ) * (q : ℝ) := by
      nlinarith only [hg_nonneg, hqR_pos]
    have hq2q : (q : ℝ) < 2 * (q : ℝ) := by linarith
    calc |((2 : ℕ) : ℝ) * (degreePlaceCount k F 2 : ℝ) - (q : ℝ) ^ 2|
        ≤ |(placeDegreeDivSum k F 2 : ℝ) - ((q : ℝ) ^ 2 + 1)| +
            |(placeDegreeDivSum k F 1 : ℝ) - ((q : ℝ) ^ 1 + 1)| + (q : ℝ) := htri
      _ ≤ 2 * (g : ℝ) * (q : ℝ) + 2 * (g : ℝ) * Real.sqrt (q : ℝ) + (q : ℝ) :=
          add_le_add (add_le_add hN2 hN1) le_rfl
      _ ≤ 2 * (g : ℝ) * (q : ℝ) + 2 * (g : ℝ) * (q : ℝ) + (q : ℝ) :=
          add_le_add (add_le_add le_rfl hg_sq) le_rfl
      _ ≤ 7 * (g : ℝ) * (q : ℝ) + (q : ℝ) := add_le_add h47 le_rfl
      _ < 7 * (g : ℝ) * (q : ℝ) + 2 * (q : ℝ) := by linarith
      _ = (2 + 7 * (g : ℝ)) * (q : ℝ) := by ring
  by_cases hodd : Odd r
  · set m : ℕ := r / 3
    have hm1 : 1 ≤ m := by omega
    have hsub_Icc : r.properDivisors ⊆ Finset.Icc 1 m := fun d hd ↦ by
      obtain ⟨⟨t, ht⟩, hd_lt⟩ := Nat.mem_properDivisors.mp hd
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at ht; omega
      have ht2 : t ≠ 2 := fun h2 ↦ by
        rw [h2] at ht; exact (Nat.not_odd_iff_even.mpr ⟨d, by omega⟩) hodd
      have ht3 : 3 ≤ t := by
        have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ht; omega
        have ht1 : t ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at ht; omega
        omega
      have h3d : 3 * d ≤ r := by nlinarith only [ht, ht3]
      exact Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩
    have hS_nonneg : 0 ≤ ∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS_le := sum_subset_Icc_mul_degreePlaceCount_le hF hex hm1 hsub_Icc
    have hq_const_lt : 2 * (q : ℝ) ^ m + (m : ℝ) - 1 < 2 * (q : ℝ) ^ ((r : ℝ) / 2) := by
      rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
      · rw [← hm_eq1, pow_one, Nat.cast_one]
        have h3le := rpow_half_le_rpow_half hqR1 hr3
        have hqlt : (q : ℝ) < (q : ℝ) ^ ((3 : ℝ) / 2) := by
          have : (q : ℝ) ^ ((3 : ℝ) / 2) = (q : ℝ) * Real.sqrt (q : ℝ) := by
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hqR_pos,
              Real.rpow_one, Real.sqrt_eq_rpow]
          rw [this]; nlinarith only [hqR2, hsqrt_gt_one]
        linarith
      · have hqm1 := nat_pow_le_rpow_half hqR1 (by omega : 2 * (m + 1) ≤ r)
        have h2q : 2 * (q : ℝ) ^ m ≤ (q : ℝ) ^ (m + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right hqR2 (pow_nonneg hqR_pos.le m)
        have hm_lt : (m : ℝ) < (q : ℝ) ^ (m + 1) := by
          exact_mod_cast lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
            ((Nat.pow_le_pow_right (by decide) (Nat.le_succ m)).trans
              (Nat.pow_le_pow_left hq2 (m + 1)))
        linarith
    have hg_term : (q : ℝ) ^ ((m : ℝ) / 2) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by
      have hm2r : (m : ℝ) / 2 + 1 ≤ (r : ℝ) / 2 := by
        have h : ((m + 2 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at h; linarith
      have h1 : (q : ℝ) ^ ((m : ℝ) / 2) * (q : ℝ) ≤ (q : ℝ) ^ ((r : ℝ) / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hqR_pos]
        exact Real.rpow_le_rpow_of_exponent_le hqR1 hm2r
      nlinarith only [hqR2, h1, Real.rpow_pos_of_pos hqR_pos ((m : ℝ) / 2)]
    have h1sub :
        |1 - ∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ)| ≤
          1 + ∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) := by
      have := abs_sub (1 : ℝ) (∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ))
      rwa [abs_one, abs_of_nonneg hS_nonneg] at this
    have hbound1 :
        |(r : ℝ) * (degreePlaceCount k F r : ℝ) - (q : ℝ) ^ r| ≤
          |(placeDegreeDivSum k F r : ℝ) - ((q : ℝ) ^ r + 1)| +
            (1 + ∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ)) := by
      rw [hdiff_eq]; exact (abs_add_le _ _).trans (add_le_add le_rfl h1sub)
    have hg_sum : 8 * (g : ℝ) * (q : ℝ) ^ ((m : ℝ) / 2) ≤
        4 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left hg_term (by positivity : (0 : ℝ) ≤ 8 * (g : ℝ)); linarith
    have hg67 : 2 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) +
        4 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) ≤ 7 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by
      nlinarith only [hg_nonneg, hrpow_pos]
    linarith
  · obtain ⟨t, ht_even⟩ := Nat.not_odd_iff_even.mp hodd
    have hr4_ge : 4 ≤ r := by omega
    set m : ℕ := r / 2
    have hm2 : 2 ≤ m := by omega
    have hr_eq : r = 2 * m := by omega
    have hdiv_sub : m.divisors ⊆ r.properDivisors := fun d hd ↦ by
      rw [Nat.mem_divisors] at hd
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans hd.1 ⟨2, by omega⟩, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd.1) (by omega)⟩
    have hsum_split_div :
        ∑ d ∈ r.properDivisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) =
          (placeDegreeDivSum k F m : ℝ) +
            ∑ d ∈ r.properDivisors \ m.divisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) := by
      rw [← Finset.sum_sdiff hdiv_sub, add_comm]; congr 1
      exact_mod_cast (placeDegreeDivSum_eq_sum_divisors hF (by omega : 1 ≤ m)).symm
    have hdiff_even :
        (r : ℝ) * (degreePlaceCount k F r : ℝ) - (q : ℝ) ^ r =
          ((placeDegreeDivSum k F r : ℝ) - ((q : ℝ) ^ r + 1)) +
            (1 - (placeDegreeDivSum k F m : ℝ)) -
              ∑ d ∈ r.properDivisors \ m.divisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) := by
      rw [hdiff_eq, hsum_split_div]; ring
    have hNm_le := placeDegreeDivSum_le hF hex (by omega : 1 ≤ m)
    have hqm_eq : (q : ℝ) ^ m = (q : ℝ) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast q m, hr_eq]; congr 1; push_cast; ring
    have h1subNm : |1 - (placeDegreeDivSum k F m : ℝ)| ≤
        (q : ℝ) ^ ((r : ℝ) / 2) + 2 * (g : ℝ) * (q : ℝ) ^ ((m : ℝ) / 2) := by
      have hNm_nonneg : (0 : ℝ) ≤ (placeDegreeDivSum k F m : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ (q : ℝ) ^ ((r : ℝ) / 2) := by
        rw [← hqm_eq]; exact_mod_cast Nat.one_le_pow m q (by omega)
      have h2g_nonneg : 0 ≤ 2 * (g : ℝ) * (q : ℝ) ^ ((m : ℝ) / 2) := by positivity
      rw [abs_le]; constructor <;> linarith
    have hm_rpow_le : (q : ℝ) ^ ((m : ℝ) / 2) ≤ (q : ℝ) ^ ((r : ℝ) / 2) :=
      rpow_half_le_rpow_half hqR1 (by omega)
    have hrem_nonneg :
        0 ≤ ∑ d ∈ r.properDivisors \ m.divisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have htri_even :
        |(r : ℝ) * (degreePlaceCount k F r : ℝ) - (q : ℝ) ^ r| ≤
          |(placeDegreeDivSum k F r : ℝ) - ((q : ℝ) ^ r + 1)| +
            |1 - (placeDegreeDivSum k F m : ℝ)| +
              ∑ d ∈ r.properDivisors \ m.divisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) := by
      rw [hdiff_even]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_of_nonneg hrem_nonneg).le)
    have hrem_sub : r.properDivisors \ m.divisors ⊆ Finset.Icc 2 (r / 3) := fun d hd ↦ by
      rw [Finset.mem_sdiff, Nat.mem_properDivisors, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨s, hs⟩, hd_lt⟩, hd_not_dvd⟩ := hd
      have hd_ne1 : d ≠ 1 := fun h1 ↦ hd_not_dvd ⟨by rw [h1]; exact one_dvd m, by omega⟩
      have hd_ne0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hs; omega
      have hs_ne2 : s ≠ 2 := fun h2 ↦ by
        rw [h2] at hs; exact hd_not_dvd ⟨⟨1, by omega⟩, by omega⟩
      have hs3 : 3 ≤ s := by
        have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs; omega
        have hs1 : s ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hs; omega
        omega
      have h3d : 3 * d ≤ r := by nlinarith only [hs, hs3]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hg_m : 2 * (g : ℝ) * (q : ℝ) ^ ((m : ℝ) / 2) ≤ 2 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hm_rpow_le (by linarith)
    by_cases hr48 : r = 4 ∨ r = 8
    · have hempty : r.properDivisors \ m.divisors = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        have hmem := Finset.mem_Icc.mp (hrem_sub hd)
        rcases hr48 with rfl | rfl
        · omega
        · have hd2 : d = 2 := by omega
          exact (Finset.mem_sdiff.mp hd).2 (Nat.mem_divisors.mpr ⟨by rw [hd2]; decide, by omega⟩)
      rw [hempty, Finset.sum_empty, add_zero] at htri_even
      have h12 : (q : ℝ) ^ ((r : ℝ) / 2) < 2 * (q : ℝ) ^ ((r : ℝ) / 2) := by linarith
      have hg47 : 2 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) +
          2 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) ≤ 7 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by
        nlinarith only [hg_nonneg, hrpow_pos]
      linarith
    by_cases hr6 : r = 6
    · have hsub2 : r.properDivisors \ m.divisors ⊆ {2} := fun d hd ↦ by
        have hmem := hrem_sub hd; rw [hr6, Finset.mem_Icc] at hmem; simp [show d = 2 by omega]
      have hrem_le :
          ∑ d ∈ r.properDivisors \ m.divisors, (d : ℝ) * (degreePlaceCount k F d : ℝ) ≤
            (q : ℝ) ^ 2 + 1 + 2 * (g : ℝ) * (q : ℝ) :=
        calc ∑ d ∈ r.properDivisors \ m.divisors, (d : ℝ) * (degreePlaceCount k F d : ℝ)
            ≤ ∑ d ∈ ({2} : Finset ℕ), (d : ℝ) * (degreePlaceCount k F d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by positivity
          _ = (2 : ℝ) * (degreePlaceCount k F 2 : ℝ) := by simp
          _ ≤ (placeDegreeDivSum k F 2 : ℝ) := by
              exact_mod_cast mul_degreePlaceCount_le_placeDegreeDivSum hF (by decide : 1 ≤ 2)
          _ ≤ (q : ℝ) ^ 2 + 1 + 2 * (g : ℝ) * (q : ℝ) := by
              have h := placeDegreeDivSum_le hF hex (m := 2) (by decide)
              have h2eq : (q : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = (q : ℝ) := by norm_num
              change (placeDegreeDivSum k F 2 : ℝ) ≤
                (q : ℝ) ^ 2 + 1 + 2 * (g : ℝ) * (q : ℝ) ^ (((2 : ℕ) : ℝ) / 2) at h
              rwa [h2eq] at h
      have hr6_eq : (q : ℝ) ^ ((r : ℝ) / 2) = (q : ℝ) ^ 3 := by rw [hr6]; norm_num
      have hqq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR2]
      have hq_ineq : (q : ℝ) ^ 2 + 1 < (q : ℝ) ^ 3 := by nlinarith only [hqR2, hqq2]
      have hq_le_q3 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by linarith
      rw [hr6_eq] at h1subNm hm_rpow_le hNr_bound hrpow_pos hg_m htarget_all ⊢
      have hg_q3 : 2 * (g : ℝ) * (q : ℝ) ≤ 2 * (g : ℝ) * (q : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hq_le_q3 (by linarith)
      have hg67 : 2 * (g : ℝ) * (q : ℝ) ^ 3 + 2 * (g : ℝ) * (q : ℝ) ^ 3 +
          2 * (g : ℝ) * (q : ℝ) ^ 3 ≤ 7 * (g : ℝ) * (q : ℝ) ^ 3 := by
        nlinarith only [hg_nonneg, hrpow_pos]
      linarith
    · have hr10 : 10 ≤ r := by omega
      set k3 : ℕ := r / 3
      have hsub1 : r.properDivisors \ m.divisors ⊆ Finset.Icc 1 k3 := fun d hd ↦
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hrem_sub hd)).1; omega,
          (Finset.mem_Icc.mp (hrem_sub hd)).2⟩
      have hrem_le := sum_subset_Icc_mul_degreePlaceCount_le hF hex (by omega : 1 ≤ k3) hsub1
      have hk3_pow_le := nat_pow_le_rpow_half hqR1 (by omega : 2 * (k3 + 2) ≤ r)
      have hq_rem_lt : 2 * (q : ℝ) ^ k3 - 2 + (k3 : ℝ) < (q : ℝ) ^ ((r : ℝ) / 2) := by
        have hk3_lt : (k3 : ℝ) < (q : ℝ) ^ k3 := by
          exact_mod_cast lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
            (Nat.pow_le_pow_left hq2 k3)
        have h4qk : 4 * (q : ℝ) ^ k3 ≤ (q : ℝ) ^ (k3 + 2) := by
          rw [pow_add, mul_comm ((q : ℝ) ^ k3)]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hqR2]) (pow_nonneg hqR_pos.le k3)
        have hqk_pos : 0 < (q : ℝ) ^ k3 := pow_pos hqR_pos k3
        linarith
      have hk3_rpow_le : (q : ℝ) ^ ((k3 : ℝ) / 2) ≤ (1 / 8 : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by
        have hk3_exp : (k3 : ℝ) / 2 + 3 ≤ (r : ℝ) / 2 := by
          have h : ((k3 + 6 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at h; linarith
        have h1 : (q : ℝ) ^ ((k3 : ℝ) / 2) * (q : ℝ) ^ (3 : ℕ) ≤ (q : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_add hqR_pos]
          exact Real.rpow_le_rpow_of_exponent_le hqR1 (by push_cast; exact hk3_exp)
        have hq3 : (8 : ℝ) ≤ (q : ℝ) ^ (3 : ℕ) := calc
          (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hqR2 3
        nlinarith only [h1, hq3, Real.rpow_pos_of_pos hqR_pos ((k3 : ℝ) / 2)]
      have hg_rem : 8 * (g : ℝ) * (q : ℝ) ^ ((k3 : ℝ) / 2) ≤
          (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hk3_rpow_le (by positivity : (0 : ℝ) ≤ 8 * (g : ℝ))
        linarith
      have hg57 : 2 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) +
          2 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) + (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) ≤
            7 * (g : ℝ) * (q : ℝ) ^ ((r : ℝ) / 2) := by
        nlinarith only [hg_nonneg, hrpow_pos]
      linarith

end DegreePlaceBound

/-! ### 4. Function fields of every genus `g : ℕ` -/

section GenusExistence

/-- Transport `IsFunctionField` along a `k`-algebra isomorphism. -/
private theorem isFunctionField_of_algEquiv {k : Type u} {E : Type v} {F : Type w}
    [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    (e : E ≃ₐ[k] F) (hE : IsFunctionField k E) : IsFunctionField k F := by
  obtain ⟨x, hx⟩ := hE.exists_transcendental
  have hfin := hE.finiteDimensional_adjoin hx
  have hxF : Transcendental k (e x) := hx.algHom e.toAlgHom e.injective
  let e_sub : k⟮x⟯ ≃ₐ[k] (k⟮x⟯).map e.toAlgHom :=
    (k⟮x⟯).equivMapOfInjective e.toAlgHom e.injective
  have hmap : (k⟮x⟯).map e.toAlgHom = k⟮e x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, AlgEquiv.coe_toAlgHom]
  let σ : k⟮x⟯ ≃ₐ[k] k⟮e x⟯ := e_sub.trans (IntermediateField.equivOfEq hmap)
  have hcompat : (algebraMap k⟮e x⟯ F).comp σ.toRingHom =
      e.toRingHom.comp (algebraMap k⟮x⟯ E) := by ext y; rfl
  have _ : FiniteDimensional k⟮e x⟯ F :=
    Module.Finite.of_equiv_equiv σ.toRingEquiv e.toRingEquiv hcompat
  exact IsFunctionField.of_finiteDimensional_adjoin hxF

/-- Every algebraic function field `E / k` (in any universe `v`) is `k`-isomorphic to an
intermediate field of `AlgebraicClosure (RatFunc k)`. -/
private theorem exists_intermediateField_algEquiv_of_isFunctionField
    {k : Type u} {E : Type v} [Field k] [Field E] [Algebra k E]
    (hE : IsFunctionField k E) :
    ∃ F : IntermediateField k (AlgebraicClosure (RatFunc k)), Nonempty (E ≃ₐ[k] F) := by
  obtain ⟨x, hx⟩ := hE.exists_transcendental
  have hfin := hE.finiteDimensional_adjoin hx
  let _ : Algebra (RatFunc k) E := ratFuncAlgebraOfTranscendental hx
  have _ : IsScalarTower k (RatFunc k) E := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have _ : FiniteDimensional (RatFunc k) E := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  let φ : E →ₐ[RatFunc k] AlgebraicClosure (RatFunc k) := IsAlgClosed.lift
  let ψ : E →ₐ[k] AlgebraicClosure (RatFunc k) := φ.restrictScalars k
  exact ⟨ψ.fieldRange, ⟨AlgEquiv.ofInjectiveField ψ⟩⟩

/-- Every finite field `k` admits an algebraic function field `F / k` of arbitrary genus `g : ℕ`
inside `AlgebraicClosure (RatFunc k)` with exact constant field `k`. -/
theorem exists_functionField_genus_eq (k : Type u) [Field k] [Finite k] (g : ℕ) :
    ∃ F : IntermediateField k (AlgebraicClosure (RatFunc k)),
      IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g := by
  by_cases hg0 : g = 0
  · subst hg0
    obtain ⟨F, ⟨e⟩⟩ :=
      exists_intermediateField_algEquiv_of_isFunctionField (IsFunctionField.ratFunc k)
    refine ⟨F, isFunctionField_of_algEquiv e (IsFunctionField.ratFunc k),
      e.isIntegrallyClosedIn.mp isIntegrallyClosedIn_ratFunc, ?_⟩
    rw [genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c),
      genus_ratFunc]
  · by_cases hchar2 : ringChar k = 2
    · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have _ : CharP k 2 := hchar2 ▸ inferInstanceAs (CharP k (ringChar k))
      let f : k[X] := Polynomial.X ^ (2 * g + 1)
      have hf_deg : f.natDegree = 2 * g + 1 := Polynomial.natDegree_X_pow (2 * g + 1)
      have _ : Fact (¬ 2 ∣ f.natDegree) := ⟨by rw [hf_deg]; omega⟩
      let E := ArtinSchreierPoly.FunctionField k 2 f
      have hE := ArtinSchreierPoly.isFunctionField k 2 f
      have hexE := ArtinSchreierPoly.isIntegrallyClosedIn k 2 f
      have hgE : genus k E = g := by rw [ArtinSchreierPoly.genus_eq k 2 f, hf_deg]; omega
      obtain ⟨F, ⟨e⟩⟩ := exists_intermediateField_algEquiv_of_isFunctionField hE
      refine ⟨F, isFunctionField_of_algEquiv e hE, e.isIntegrallyClosedIn.mp hexE, ?_⟩
      rw [genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c), hgE]
    · have h2 : (2 : k) ≠ 0 := by
        intro h
        have hdvd : ringChar k ∣ 2 := (CharP.cast_eq_zero_iff k (ringChar k) 2).mp h
        have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
        exact hchar2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
      obtain ⟨f, _, hf_irr, hf_deg⟩ :=
        TauCeti.exists_monic_irreducible_natDegree_eq k (2 * g + 1) (by omega)
      have hf_sq : Squarefree f := hf_irr.squarefree
      have hf_pos : 0 < f.natDegree := by omega
      let K := AlgebraicClosure (RatFunc k)
      let P : (RatFunc k)[X] := X ^ 2 - C (algebraMap k[X] (RatFunc k) f)
      have hP_deg : P.degree ≠ 0 := by
        have hlt :
            (C (algebraMap k[X] (RatFunc k) f)).degree < (X ^ 2 : (RatFunc k)[X]).degree :=
          Polynomial.degree_C_le.trans_lt
            (by rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.zero_lt_two)
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
        norm_num
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP_deg
      have hy_sq : y ^ 2 = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) f) := by
        simpa only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
          using hy
      let F₀ : IntermediateField (RatFunc k) K := (RatFunc k)⟮y⟯
      let F : IntermediateField k K := F₀.restrictScalars k
      let _ : Algebra k F₀ := F.algebra
      have _ : IsScalarTower k (RatFunc k) F₀ :=
        IsScalarTower.of_algebraMap_eq fun c ↦
          Subtype.ext (IsScalarTower.algebraMap_apply k (RatFunc k) K c)
      let y₀ : F₀ := IntermediateField.AdjoinSimple.gen (RatFunc k) y
      have hgen : (RatFunc k)⟮y₀⟯ = ⊤ := IntermediateField.adjoin_adjoinSimple_gen_eq_top y
      have hy₀ : y₀ ^ 2 = algebraMap (RatFunc k) F₀ (algebraMap k[X] (RatFunc k) f) :=
        Subtype.ext hy_sq
      obtain ⟨hfin, _⟩ :=
        TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hf_sq hf_pos hgen hy₀
      have hF₀ : IsFunctionField k F₀ := isFunctionField_iff_functionField.mpr inferInstance
      have hex₀ : IsIntegrallyClosedIn k F₀ :=
        TauCeti.isIntegrallyClosedIn_of_sq_eq h2 hf_sq hf_pos hgen hy₀
      have hg₀ : genus k F₀ = g := by
        rw [TauCeti.genus_eq_of_sq_eq h2 hf_sq hf_pos hgen hy₀, hf_deg]
        omega
      exact ⟨F, hF₀, hex₀, hg₀⟩

end GenusExistence

/-! ### 5. Maximum rational places `N_q(g)` and Ihara's constant `A(q)` -/

section IharaConstant

/-- The maximum number `N_q(g)` of rational places among algebraic function fields of genus `g`
over a finite exact constant field `k`. -/
@[nolint unusedArguments]
noncomputable def maxRationalPlaces (k : Type u) [Field k] [Finite k] (g : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ F : IntermediateField k (AlgebraicClosure (RatFunc k)),
    IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
    n = Nat.card {P : Place k F // P.degree = 1}}

/-- Definitional unfolding of `maxRationalPlaces`. -/
theorem maxRationalPlaces_def (k : Type u) [Field k] [Finite k] (g : ℕ) :
    maxRationalPlaces k g =
      sSup {n : ℕ | ∃ F : IntermediateField k (AlgebraicClosure (RatFunc k)),
        IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
        n = Nat.card {P : Place k F // P.degree = 1}} :=
  (rfl)

/-- The set of rational-place counts of genus-`g` function fields over `k` is bounded above. -/
theorem bddAbove_rationalPlaces (k : Type u) [Field k] [Finite k] (g : ℕ) :
    BddAbove {n : ℕ | ∃ F : IntermediateField k (AlgebraicClosure (RatFunc k)),
      IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
      n = Nat.card {P : Place k F // P.degree = 1}} := by
  refine ⟨Nat.card k + 1 + g * Nat.sqrt (4 * Nat.card k), ?_⟩
  rintro n ⟨F, hF, hex, rfl, rfl⟩
  exact TauCeti.natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex

/-- Every algebraic function field `F / k` (in any universe `v`) of genus `g` over a finite exact
constant field `k` has at most `maxRationalPlaces k g` rational places. -/
theorem natCard_rationalPlaces_le_maxRationalPlaces
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {g : ℕ} (hg : genus k F = g) :
    Nat.card {P : Place k F // P.degree = 1} ≤ maxRationalPlaces k g := by
  obtain ⟨F', ⟨e⟩⟩ := exists_intermediateField_algEquiv_of_isFunctionField hF
  have hF' : IsFunctionField k F' := isFunctionField_of_algEquiv e hF
  have hex' : IsIntegrallyClosedIn k F' := e.isIntegrallyClosedIn.mp hex
  have hg' : genus k F' = g := by
    rw [genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c), hg]
  have hcard :
      Nat.card {P : Place k F // P.degree = 1} = Nat.card {P : Place k F' // P.degree = 1} := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨P, hP⟩ ↦ ⟨Place.map e P, by simpa [Place.degree_map] using hP⟩
        invFun := fun ⟨Q, hQ⟩ ↦ ⟨Place.map e.symm Q, by simpa [Place.degree_map] using hQ⟩
        left_inv := fun ⟨P, _⟩ ↦ Subtype.ext (Place.map_symm_map e P)
        right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (Place.map_map_symm e Q) }
  rw [hcard, maxRationalPlaces_def]
  exact le_csSup (bddAbove_rationalPlaces k g) ⟨F', hF', hex', hg', rfl⟩

/-- There exists a genus-`g` function field over `k` attaining `maxRationalPlaces k g` rational
places. -/
theorem exists_functionField_natCard_rationalPlaces_eq_maxRationalPlaces
    (k : Type u) [Field k] [Finite k] (g : ℕ) :
    ∃ F : IntermediateField k (AlgebraicClosure (RatFunc k)),
      IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
      Nat.card {P : Place k F // P.degree = 1} = maxRationalPlaces k g := by
  obtain ⟨F₀, hF₀, hex₀, hg₀⟩ := exists_functionField_genus_eq k g
  have hne : {n : ℕ | ∃ F : IntermediateField k (AlgebraicClosure (RatFunc k)),
      IsFunctionField k F ∧ IsIntegrallyClosedIn k F ∧ genus k F = g ∧
      n = Nat.card {P : Place k F // P.degree = 1}}.Nonempty :=
    ⟨Nat.card {P : Place k F₀ // P.degree = 1}, F₀, hF₀, hex₀, hg₀, rfl⟩
  obtain ⟨F, hF, hex, hg, hEq⟩ := Nat.sSup_mem hne (bddAbove_rationalPlaces k g)
  exact ⟨F, hF, hex, hg, hEq.symm⟩

/-- Hasse--Weil upper bound for `maxRationalPlaces k g`. -/
theorem maxRationalPlaces_le_hasseWeil (k : Type u) [Field k] [Finite k] (g : ℕ) :
    (maxRationalPlaces k g : ℝ) ≤
      Nat.card k + 1 + 2 * (g : ℝ) * Real.sqrt (Nat.card k : ℝ) := by
  obtain ⟨F, hF, hex, rfl, hEq⟩ :=
    exists_functionField_natCard_rationalPlaces_eq_maxRationalPlaces k g
  have h := (abs_le.mp (abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hF hex)).2
  rw [← hEq]
  linarith

/-- At genus `0`, every function field with exact constants has `|k| + 1` rational places, so
`maxRationalPlaces k 0 = |k| + 1`. -/
theorem maxRationalPlaces_zero (k : Type u) [Field k] [Finite k] :
    maxRationalPlaces k 0 = Nat.card k + 1 := by
  obtain ⟨F, hF, hex, hg, hEq⟩ :=
    exists_functionField_natCard_rationalPlaces_eq_maxRationalPlaces k 0
  have h := abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hF hex
  rw [hg, Nat.cast_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  have hnat : Nat.card {P : Place k F // P.degree = 1} = Nat.card k + 1 := by exact_mod_cast h
  exact hEq.symm.trans hnat

/-- **Ihara's constant** `A(q) = limsup_{g → ∞} N_q(g) / g` for a finite field `k` of cardinality
`q = |k|`. -/
noncomputable def iharaConstant (k : Type u) [Field k] [Finite k] : ℝ :=
  Filter.limsup (fun g : ℕ ↦ (maxRationalPlaces k g : ℝ) / (g : ℝ)) Filter.atTop

/-- Definitional unfolding of `iharaConstant`. -/
theorem iharaConstant_def (k : Type u) [Field k] [Finite k] :
    iharaConstant k =
      Filter.limsup (fun g : ℕ ↦ (maxRationalPlaces k g : ℝ) / (g : ℝ)) Filter.atTop :=
  (rfl)

/-- Ihara's constant is nonnegative. -/
theorem iharaConstant_nonneg (k : Type u) [Field k] [Finite k] :
    0 ≤ iharaConstant k := by
  rw [iharaConstant_def]
  refine Filter.le_limsup_of_le ?_ fun b hb ↦ ?_
  · refine ⟨Nat.card k + 1 + 2 * Real.sqrt (Nat.card k : ℝ),
      Filter.eventually_map.mpr (Filter.Eventually.of_forall fun g : ℕ ↦ ?_)⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [CharP.cast_eq_zero, div_zero]; positivity
    · have hle := maxRationalPlaces_le_hasseWeil k g
      have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
      have h1 : (Nat.card k : ℝ) + 1 ≤ ((Nat.card k : ℝ) + 1) * (g : ℝ) := by
        nlinarith [show (1 : ℝ) ≤ g from by exact_mod_cast hg]
      rw [div_le_iff₀ hg_pos]; nlinarith
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    exact le_trans (by positivity) (hN N le_rfl)

end IharaConstant

/-! ### 6. The Drinfeld--Vlăduț bound -/

section DrinfeldVladutBound

/-- Algebraic Fejér double-sum expansion for `z * star z = 1`. -/
private lemma sum_range_mul_sum_range_star_eq {z : ℂ} (hz : z * star z = 1) (M : ℕ) :
    (∑ a ∈ Finset.range M, z ^ a) * (∑ b ∈ Finset.range M, (star z) ^ b) =
      (M : ℂ) + ∑ m ∈ Finset.Ico 1 M, ((M - m : ℕ) : ℂ) * (z ^ m + (star z) ^ m) := by
  have hterm : ∀ a b : ℕ, z ^ a * (star z) ^ b =
      if b ≤ a then z ^ (a - b) else (star z) ^ (b - a) := fun a b ↦ by
    split_ifs with hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      rw [pow_add, mul_right_comm, ← mul_pow, hz, one_pow, one_mul, Nat.add_sub_cancel_left]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hba)
      rw [pow_add, ← mul_assoc, ← mul_pow, hz, one_pow, one_mul, Nat.add_sub_cancel_left]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, mul_add, mul_add]
    have hdiag : z ^ M * (star z) ^ M = 1 := by rw [← mul_pow, hz, one_pow]
    have hrow : (∑ a ∈ Finset.range M, z ^ a) * (star z) ^ M =
        ∑ k ∈ Finset.range M, (star z) ^ (k + 1) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun a ha ↦ by
        have haM : a < M := Finset.mem_range.mp ha
        rw [hterm a M, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]]
      rw [← Finset.sum_range_reflect (fun k ↦ (star z) ^ (k + 1)) M]
      exact Finset.sum_congr rfl fun a ha ↦ by
        have haM : a < M := Finset.mem_range.mp ha; rw [show M - 1 - a + 1 = M - a by omega]
    have hcol : z ^ M * ∑ b ∈ Finset.range M, (star z) ^ b =
        ∑ k ∈ Finset.range M, z ^ (k + 1) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun b hb ↦ by
        have hbM : b < M := Finset.mem_range.mp hb
        rw [hterm M b, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]]
      rw [← Finset.sum_range_reflect (fun k ↦ z ^ (k + 1)) M]
      exact Finset.sum_congr rfl fun b hb ↦ by
        have hbM : b < M := Finset.mem_range.mp hb; rw [show M - 1 - b + 1 = M - b by omega]
    have hIco_succ :
        ∑ m ∈ Finset.Ico 1 (M + 1), ((M + 1 - m : ℕ) : ℂ) * (z ^ m + (star z) ^ m) =
          ∑ m ∈ Finset.Ico 1 M, ((M - m : ℕ) : ℂ) * (z ^ m + (star z) ^ m) +
            ∑ k ∈ Finset.range M, (z ^ (k + 1) + (star z) ^ (k + 1)) := by
      rcases M with _ | M
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1)]
        have hsplit :
            ∑ m ∈ Finset.Ico 1 (M + 1),
                ((M + 1 + 1 - m : ℕ) : ℂ) * (z ^ m + (star z) ^ m) =
              ∑ m ∈ Finset.Ico 1 (M + 1), ((M + 1 - m : ℕ) : ℂ) * (z ^ m + (star z) ^ m) +
                ∑ m ∈ Finset.Ico 1 (M + 1), (z ^ m + (star z) ^ m) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmle : m ≤ M + 1 := Nat.le_of_lt (Finset.mem_Ico.mp hm).2
          rw [show M + 1 + 1 - m = (M + 1 - m) + 1 by omega, Nat.cast_add, Nat.cast_one]
          ring
        have hIco1 :
            ∑ m ∈ Finset.Ico 1 (M + 1), (z ^ m + (star z) ^ m) +
                (z ^ (M + 1) + (star z) ^ (M + 1)) =
              ∑ k ∈ Finset.range (M + 1), (z ^ (k + 1) + (star z) ^ (k + 1)) := by
          rw [← Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), Finset.sum_Ico_eq_sum_range,
            show M + 1 + 1 - 1 = M + 1 by omega]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
        rw [hsplit, show M + 1 + 1 - (M + 1) = 1 by omega, Nat.cast_one, one_mul, add_assoc,
          hIco1]
    rw [ih, hrow, hcol, hdiag, hIco_succ, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib]
    ring

/-- Fejér-kernel double-sum identity on the unit circle: for `z : ℂ` with `z * star z = 1`,
`‖∑ a ∈ range M, z ^ a‖ ^ 2 = M + ∑ m ∈ Ico 1 M, (M - m) * (z ^ m + (star z) ^ m)`. -/
private lemma norm_sum_range_sq_of_mul_star_eq_one {z : ℂ} (hz : z * star z = 1) (M : ℕ) :
    ((‖∑ a ∈ Finset.range M, z ^ a‖ ^ 2 : ℝ) : ℂ) =
      (M : ℂ) + ∑ m ∈ Finset.Ico 1 M, ((M - m : ℕ) : ℂ) * (z ^ m + (star z) ^ m) := by
  have hnorm_sq : ((‖∑ a ∈ Finset.range M, z ^ a‖ ^ 2 : ℝ) : ℂ) =
      (∑ a ∈ Finset.range M, z ^ a) * star (∑ b ∈ Finset.range M, z ^ b) := by
    rw [Complex.ofReal_pow, Complex.star_def]
    exact (Complex.mul_conj' (∑ a ∈ Finset.range M, z ^ a)).symm
  rw [hnorm_sq, star_sum]
  simp only [star_pow]
  exact sum_range_mul_sum_range_star_eq hz M

private lemma ofReal_multiset_sum (T : Multiset ℝ) :
    ((T.sum : ℝ) : ℂ) = (T.map (fun x : ℝ ↦ (x : ℂ))).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Finite-`M` Fejér-kernel inequality for a function field `F / k` of positive genus `g ≥ 1`. -/
private lemma rationalPlaceCount_div_genus_le_fejer
    {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg_pos : 1 ≤ genus k F) {M : ℕ} (hM : 2 ≤ M) :
    let q : ℕ := Nat.card k
    let s : ℝ := Real.sqrt (q : ℝ)
    let C : ℝ := ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) / s ^ m
    let D : ℝ := ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (((q : ℝ) ^ m + 1) / s ^ m)
    0 < C ∧
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) / (genus k F : ℝ) ≤
        1 / C + D / (C * (genus k F : ℝ)) := by
  set q : ℕ := Nat.card k
  set g : ℕ := genus k F
  set s : ℝ := Real.sqrt (q : ℝ)
  set C : ℝ := ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) / s ^ m
  set D : ℝ := ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (((q : ℝ) ^ m + 1) / s ^ m)
  have hq_pos : 0 < q := Finite.card_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq_pos)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C := Finset.sum_pos' (fun m hm ↦
    div_nonneg (sub_nonneg.mpr ((div_le_one hM_pos).mpr
      (Nat.cast_le.mpr (Finset.mem_Ico.mp hm).2.le))) (pow_nonneg hs_pos.le m))
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hM⟩, by
      have h1M : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
      rw [Nat.cast_one]
      exact div_pos (sub_pos.mpr ((div_lt_one hM_pos).mpr h1M)) (pow_pos hs_pos 1)⟩
  obtain ⟨R, hRcard, hRne, hRprod, htrace⟩ :=
    TauCeti.exists_reciprocalRoots_and_trace_formula hF hex
  have hnonneg : 0 ≤ (R.map fun α ↦ ‖∑ a ∈ Finset.range M, (α / (s : ℂ)) ^ a‖ ^ 2).sum :=
    Multiset.sum_nonneg fun x hx ↦ by obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx; positivity
  have hfejer_C :
      ((R.map fun α ↦ ‖∑ a ∈ Finset.range M, (α / (s : ℂ)) ^ a‖ ^ 2).sum : ℂ) =
        (2 * (g : ℂ)) * (M : ℂ) +
          2 * ∑ m ∈ Finset.Ico 1 M, ((M - m : ℕ) : ℂ) *
            ((((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m : ℝ) : ℂ) := by
    rw [ofReal_multiset_sum, Multiset.map_map]
    have hmap : R.map (fun α ↦ ((‖∑ a ∈ Finset.range M, (α / (s : ℂ)) ^ a‖ ^ 2 : ℝ) : ℂ)) =
        R.map fun α ↦ (M : ℂ) + ∑ m ∈ Finset.Ico 1 M,
          ((M - m : ℕ) : ℂ) * ((α / (s : ℂ)) ^ m + (star (α / (s : ℂ))) ^ m) := by
      refine Multiset.map_congr rfl fun α hα ↦ ?_
      have hnorm_α := TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hF hex hRprod hα (hRne α hα)
      have hz_norm : ‖α / (s : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hnorm_α,
          div_self hs_pos.ne']
      have hz_star : (α / (s : ℂ)) * star (α / (s : ℂ)) = 1 := by
        have h := Complex.mul_conj' (α / (s : ℂ))
        rwa [hz_norm, Complex.ofReal_one, one_pow, ← Complex.star_def] at h
      exact norm_sum_range_sq_of_mul_star_eq_one hz_star M
    change (R.map fun α ↦ ((‖∑ a ∈ Finset.range M, (α / (s : ℂ)) ^ a‖ ^ 2 : ℝ) : ℂ)).sum = _
    rw [hmap, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, hRcard,
      nsmul_eq_mul, Multiset.sum_map_sum]
    congr 1
    · push_cast; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_pos : 0 < m := (Finset.mem_Ico.mp hm).1
      rw [Multiset.sum_map_mul_left, Multiset.sum_map_add]
      have hpow_sum :
          (R.map fun α ↦ (α / (s : ℂ)) ^ m).sum =
            ((((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m : ℝ) : ℂ) := by
        rw [show (R.map fun α ↦ (α / (s : ℂ)) ^ m) = R.map fun α ↦ ((s : ℂ) ^ m)⁻¹ * α ^ m from
            Multiset.map_congr rfl fun α _ ↦ by rw [div_pow, mul_comm, div_eq_mul_inv],
          Multiset.sum_map_mul_left]
        dsimp only [q]; push_cast; rw [htrace m hm_pos]; ring
      have hstar_sum :
          (R.map fun α ↦ (star (α / (s : ℂ))) ^ m).sum =
            ((((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m : ℝ) : ℂ) := by
        have hmap2 : R.map (fun α ↦ (star (α / (s : ℂ))) ^ m) =
            (R.map fun α ↦ (α / (s : ℂ)) ^ m).map (starRingEnd ℂ) := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun α _ ↦ by rw [← star_pow, Complex.star_def]; rfl
        rw [hmap2, ← map_multiset_sum (starRingEnd ℂ), hpow_sum, Complex.conj_ofReal]
      rw [hpow_sum, hstar_sum]; ring
  have hfejer_R :
      0 ≤ 2 * (g : ℝ) * (M : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M,
        ((M - m : ℕ) : ℝ) * (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m) := by
    have hre := congrArg Complex.re hfejer_C
    rw [show ((2 * (g : ℂ)) * (M : ℂ) + 2 * ∑ m ∈ Finset.Ico 1 M, ((M - m : ℕ) : ℂ) *
            ((((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m : ℝ) : ℂ)) =
          (((2 * (g : ℝ) * (M : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M, ((M - m : ℕ) : ℝ) *
            (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m) : ℝ)) : ℂ)
        from by push_cast; rfl] at hre
    simp only [Complex.ofReal_re] at hre; linarith
  have hN1_le : ∀ m ∈ Finset.Ico 1 M,
      Nat.card {P : Place k F // P.degree = 1} ≤ placeDegreeDivSum k F m := fun m hm ↦ by
    rw [placeDegreeDivSum_eq_sum_divisors hF (Finset.mem_Ico.mp hm).1]
    have h1 := Finset.single_le_sum (f := fun d ↦ d * degreePlaceCount k F d)
      (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨one_dvd m, by have := (Finset.mem_Ico.mp hm).1; omega⟩)
    simpa [degreePlaceCount_def] using h1
  have hsum_Ico :
      ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * ((placeDegreeDivSum k F m : ℝ) / s ^ m) ≤
        (g : ℝ) + D := by
    have hdiv2M :
        0 ≤ (g : ℝ) + ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
          (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m) := by
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hterm_eq : ∀ m ∈ Finset.Ico 1 M,
          (1 - (m : ℝ) / M) * (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m) =
            ((M - m : ℕ) : ℝ) *
              (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m) / M := fun m hm ↦ by
        rw [Nat.cast_sub (Finset.mem_Ico.mp hm).2.le]; field_simp [hM_ne]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div]
      have hdiv := div_nonneg hfejer_R (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
      have heq : (2 * (g : ℝ) * (M : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 M,
          ((M - m : ℕ) : ℝ) * (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m)) /
            (2 * (M : ℝ)) =
          (g : ℝ) + (∑ m ∈ Finset.Ico 1 M, ((M - m : ℕ) : ℝ) *
            (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m)) / (M : ℝ) := by
        field_simp [hM_ne]
      linarith
    have hsplit_sum :
        ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
            (((q : ℝ) ^ m + 1 - (placeDegreeDivSum k F m : ℝ)) / s ^ m) =
          D - ∑ m ∈ Finset.Ico 1 M,
            (1 - (m : ℝ) / M) * ((placeDegreeDivSum k F m : ℝ) / s ^ m) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hN1_C :
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) * C ≤
        ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * ((placeDegreeDivSum k F m : ℝ) / s ^ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hwt : 0 ≤ (1 - (m : ℝ) / M) / s ^ m :=
      div_nonneg (sub_nonneg.mpr ((div_le_one hM_pos).mpr
        (Nat.cast_le.mpr (Finset.mem_Ico.mp hm).2.le))) (pow_nonneg hs_pos.le m)
    have hN1R : (Nat.card {P : Place k F // P.degree = 1} : ℝ) ≤ (placeDegreeDivSum k F m : ℝ) :=
      Nat.cast_le.mpr (hN1_le m hm)
    exact (mul_le_mul_of_nonneg_right hN1R hwt).trans_eq (by ring)
  have hg_real_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have hfin : (Nat.card {P : Place k F // P.degree = 1} : ℝ) * C ≤ (g : ℝ) + D :=
    hN1_C.trans hsum_Ico
  refine ⟨hC_pos, ?_⟩
  rw [div_le_iff₀ hg_real_pos]
  have h1 := (le_div_iff₀ hC_pos).mpr hfin
  have h2 : ((g : ℝ) + D) / C = (1 / C + D / (C * (g : ℝ))) * (g : ℝ) := by
    field_simp [hC_pos.ne', hg_real_pos.ne']
  linarith

/-- **The Drinfeld--Vlăduț bound**: for any finite field `k` of cardinality `q = |k|`,
Ihara's constant satisfies `A(q) ≤ √q - 1`. -/
theorem iharaConstant_le_sqrt_sub_one (k : Type u) [Field k] [Finite k] :
    iharaConstant k ≤ Real.sqrt (Nat.card k : ℝ) - 1 := by
  set q : ℕ := Nat.card k
  set s : ℝ := Real.sqrt (q : ℝ)
  set L : ℝ := iharaConstant k
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hs_gt1 : 1 < s := by
    rw [show s = Real.sqrt (q : ℝ) from rfl, Real.lt_sqrt (by norm_num)]; exact_mod_cast hq2
  have hs_pos : 0 < s := by linarith
  by_contra! hgt
  have hL_pos : 0 < L := lt_trans (sub_pos.mpr hs_gt1) hgt
  set r : ℝ := s⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hs_pos
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ hs_gt1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hr_div_eq : r / (1 - r) = 1 / (s - 1) := by dsimp [r]; field_simp [hs_pos.ne']
  have hinvL_lt : 1 / L < r / (1 - r) := by
    rw [hr_div_eq]; exact one_div_lt_one_div_of_lt (sub_pos.mpr hs_gt1) hgt
  set δ : ℝ := r / (1 - r) - 1 / L
  have hδ_pos : 0 < δ := sub_pos.mpr hinvL_lt
  have htend_K : Filter.Tendsto (fun K : ℕ ↦ r ^ (K + 1) / (1 - r)) Filter.atTop (nhds 0) := by
    simpa [zero_div] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).comp
      (Filter.tendsto_add_atTop_nat 1)).div_const (1 - r)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (htend_K.eventually (gt_mem_nhds (by linarith : 0 < δ / 2)))
  let K : ℕ := max K₀ 1
  have hK_lt : r ^ (K + 1) / (1 - r) < δ / 2 := hK₀ K (le_max_left _ _)
  set S_K : ℝ := ∑ m ∈ Finset.Icc 1 K, (m : ℝ) * r ^ m
  have htend_M : Filter.Tendsto (fun M : ℕ ↦ S_K / (M : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M, hM_lt, hM_ge⟩ :=
    ((htend_M.eventually (gt_mem_nhds (by linarith : 0 < δ / 2))).and
      (Filter.eventually_ge_atTop (K + 2))).exists
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set C : ℝ := ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) / s ^ m
  set D : ℝ := ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (((q : ℝ) ^ m + 1) / s ^ m)
  have hC_ge : ∑ m ∈ Finset.Icc 1 K, (1 - (m : ℝ) / M) * r ^ m ≤ C := by
    have hsub : Finset.Icc 1 K ⊆ Finset.Ico 1 M := fun m hm ↦
      Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩
    rw [Finset.sum_congr rfl fun m _ ↦ by
      rw [show r ^ m = (s ^ m)⁻¹ from inv_pow s m, ← div_eq_mul_inv]]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ div_nonneg
      (sub_nonneg.mpr ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (Finset.mem_Ico.mp hm).2.le)))
      (pow_nonneg hs_pos.le m)
  have hgeom : ∑ m ∈ Finset.Icc 1 K, r ^ m = r / (1 - r) - r ^ (K + 1) / (1 - r) := by
    have hIco : Finset.Ico 1 (K + 1) = Finset.Icc 1 K :=
      Finset.ext fun x ↦ by simp [Finset.mem_Ico, Finset.mem_Icc]
    have h1 : ∑ m ∈ Finset.Icc 1 K, r ^ m = (∑ m ∈ Finset.range (K + 1), r ^ m) - 1 := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < K + 1), pow_zero,
        zero_add, hIco]; ring
    rw [h1, geom_sum_eq hr_lt1.ne (K + 1)]
    field_simp [h1r_pos.ne', sub_ne_zero.mpr hr_lt1.ne]; ring
  have hSK_split :
      ∑ m ∈ Finset.Icc 1 K, (1 - (m : ℝ) / M) * r ^ m =
        (∑ m ∈ Finset.Icc 1 K, r ^ m) - S_K / (M : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hC_gt_invL : 1 / L < C := by
    have h1 : r / (1 - r) - δ < ∑ m ∈ Finset.Icc 1 K, (1 - (m : ℝ) / M) * r ^ m := by
      rw [hSK_split, hgeom]; linarith
    have h2 : 1 / L = r / (1 - r) - δ := by simp [δ]
    linarith [hC_ge]
  have hC_pos : 0 < C := lt_trans (one_div_pos.mpr hL_pos) hC_gt_invL
  have hinvC_lt_L : 1 / C < L :=
    (div_lt_iff₀ hC_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hL_pos).mp hC_gt_invL)
  set ε : ℝ := (L - 1 / C) / 2
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hinvC_lt_L) (by norm_num)
  have htend_g : Filter.Tendsto (fun g : ℕ ↦ D / (C * (g : ℝ))) Filter.atTop (nhds 0) := by
    simpa [div_div] using (tendsto_const_nhds (x := D / C)).div_atTop tendsto_natCast_atTop_atTop
  have heventually_le :
      ∀ᶠ g : ℕ in Filter.atTop, (maxRationalPlaces k g : ℝ) / (g : ℝ) ≤ 1 / C + ε := by
    filter_upwards [htend_g.eventually (gt_mem_nhds hε_pos), Filter.eventually_ge_atTop 1]
      with g hg_eps hg1
    obtain ⟨F, hF, hex, hgenus, hcard⟩ :=
      exists_functionField_natCard_rationalPlaces_eq_maxRationalPlaces k g
    have hg_pos : 1 ≤ genus k F := hgenus ▸ hg1
    have hfejer := (rationalPlaceCount_div_genus_le_fejer hF hex hg_pos hM2).2
    rw [hgenus, hcard] at hfejer
    exact hfejer.trans (by linarith)
  have hcobdd :
      Filter.atTop.IsCoboundedUnder (· ≤ ·)
        (fun g : ℕ ↦ (maxRationalPlaces k g : ℝ) / (g : ℝ)) :=
    ⟨0, fun a ha ↦ let ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
      le_trans (by positivity) (hN N le_rfl)⟩
  have hlim_le : L ≤ 1 / C + ε := Filter.limsup_le_of_le hcobdd heventually_le
  dsimp only [ε] at hlim_le
  linarith

end DrinfeldVladutBound

end FunctionField.DrinfeldVladut
