/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character

import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.QuadraticDeuringSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Bombieri's Prime-Sum Sieve Bound Under Exceptional Real Zeros

Unconditional explicit upper bounds on prime sums twisted by a nonprincipal primitive quadratic
Dirichlet character `χ mod q` having a real zero `β ∈ (1 / 2, 1)` of `L(s, χ)`:

1. **Unweighted prime-reciprocal sieve bound**: for `x ≥ y ≥ C₁ q ^ B₁`,
   `∑_{y ≤ p ≤ x} (1 + Re(χ(p))) / p ≤ C₀ min{1, 1 - β} (log(x / y) + 1)`, proved by dyadic
   decomposition combining Chebyshev's prime bound in the non-exceptional regime with the
   Deuring–Selberg quadratic-field prime sieve
   (`PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.deuring_prime_dyadic_bound_rat`)
   applied to the primitive ray class character of `ℚ` attached to `χ`.
2. **Bombieri's log-squared weighted prime sum**: for `η > 0`, `K ≥ 1`, and
   `N₀ = exp(K / (300 η)) ≥ C₁ q ^ B₁`, `N₁ = exp(40 K / η)`,
   `∑_{N₀ ≤ p ≤ N₁} p⁻¹ (log p)² (1 + Re(χ(p)) p^{β - 1})² ≤ C_B (K³ / η²) min{1, (1 - β) / η}`.
3. **Base cases and sharpness**: positivity and linear `(1 - β) log p` upper bound when
   `χ(p) = -1`, non-vanishing constant `½ (log 2)²` at the ramified prime `p = 2` for the
   primitive quadratic character `χ₈ mod 8`, and absence of `(1 - β)` suppression for the
   principal character `χ₀ mod 1`.

## Main declarations

- `DirichletCharacter.exists_bombieri_prime_sum_bounds`: existential form of Bombieri's
  unweighted and weighted prime-sum sieve bounds under a real zero `β ∈ (1 / 2, 1)`.
- `DirichletCharacter.bombieriThresholdConst`, `DirichletCharacter.bombieriThresholdExp`,
  `DirichletCharacter.bombieriPrimeSumConst`, `DirichletCharacter.bombieriWeightedPrimeSumConst`,
  `DirichletCharacter.bombieri_one_add_char_prime_sum_le`,
  `DirichletCharacter.bombieri_weighted_prime_sum_le`: named constants and projections.
- `DirichletCharacter.one_add_char_rpow_pos_and_le_of_eq_neg_one`: local suppression bound
  `0 < 1 + Re(χ(p)) p^{β - 1} ≤ (1 - β) log p` when `χ(p) = -1`.
- `DirichletCharacter.ramified_prime_two_kronecker_eight_const`: ramified prime `p = 2` witness
  for the primitive quadratic character `χ₈ mod 8`.
- `DirichletCharacter.principal_char_one_add_eq_two`: principal character `χ₀ mod 1` witness.
-/

public noncomputable section

open Complex Real Filter Finset IsDedekindDomain
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped Topology DirichletCharacter NumberField

namespace DirichletCharacter

/-! ### 1. Hecke–Tate Continuation Input under Standard Lean Axioms -/

/-- Discharge under standard Lean axioms of the global Hecke–Tate analytic continuation
specification on `Type 0` via
`PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.rayClassLFunctionData_heckeTateSpec`. -/
private theorem heckeTate_strong_for_bombieri :
    ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeTateSpec χ d :=
  fun _ _ _ χ ↦
    ⟨_,
      PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.rayClassLFunctionData_heckeTateSpec χ⟩

/-! ### 2. Dyadic Decomposition and Elementary Chebyshev Prime Bounds -/

/-- Dyadic window decomposition of a nonnegative sum over `[y, x]` (`2 ≤ y ≤ x`): every integer
`n ∈ [⌈y⌉, ⌊x⌋]` either equals `⌈y⌉` or lies in a unique dyadic shell `(2 ^ j * y, 2 ^ (j + 1) * y]`
with `0 ≤ j ≤ ⌊log(x / y) / log 2⌋`. -/
private lemma sum_Icc_le_endpoint_add_dyadic {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    ∑ n ∈ Finset.Icc ⌈y⌉₊ ⌊x⌋₊, f n ≤
      f ⌈y⌉₊ +
        ∑ j ∈ Finset.range (⌊Real.log (x / y) / Real.log 2⌋₊ + 1),
          ∑ n ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter
            (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y)), f n := by
  classical
  have hy_pos : 0 < y := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let J : ℕ := ⌊Real.log (x / y) / Real.log 2⌋₊
  let S : Finset ℕ := Finset.Icc ⌈y⌉₊ ⌊x⌋₊
  have hS_sub : S ⊆ insert ⌈y⌉₊
      ((Finset.range (J + 1)).biUnion fun j ↦
        S.filter (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))) := by
    intro n hn
    rw [Finset.mem_insert, Finset.mem_biUnion]
    rcases eq_or_ne n ⌈y⌉₊ with rfl | hne
    · exact Or.inl rfl
    · right
      have hceil_lt : ⌈y⌉₊ < n := lt_of_le_of_ne (Finset.mem_Icc.mp hn).1 hne.symm
      have hn_gt_y : y < (n : ℝ) := by
        have h1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
        have h2 : (⌈y⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil_lt
        linarith
      have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2
      have ht_gt_one : 1 < (n : ℝ) / y := (one_lt_div hy_pos).mpr hn_gt_y
      have ht_le_xy : (n : ℝ) / y ≤ x / y := div_le_div_of_nonneg_right hn_le_x hy_pos.le
      set r : ℝ := Real.log ((n : ℝ) / y) / Real.log 2
      have hr_pos : 0 < r := div_pos (Real.log_pos ht_gt_one) hlog2_pos
      have hr_le_R : r ≤ Real.log (x / y) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ht_le_xy) hlog2_pos.le
      set m : ℕ := ⌈r⌉₊
      have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hr_pos
      set j : ℕ := m - 1
      have hm_eq : m = j + 1 := (Nat.sub_add_cancel hm_pos).symm
      have hj_lt_r : (j : ℝ) < r := by
        have hlt : j < m := by omega
        by_contra hle
        exact not_lt.mpr (Nat.ceil_le.mpr (not_lt.mp hle)) hlt
      have hr_le_j1 : r ≤ (j : ℝ) + 1 := by
        have hle : r ≤ (m : ℝ) := Nat.le_ceil r
        rw [hm_eq, Nat.cast_add, Nat.cast_one] at hle
        exact hle
      have hj_mem : j ∈ Finset.range (J + 1) := by
        rw [Finset.mem_range]
        have hj_le_J : j ≤ J := (Nat.le_floor_iff (by linarith)).mpr (hj_lt_r.le.trans hr_le_R)
        omega
      refine ⟨j, hj_mem, Finset.mem_filter.mpr ⟨hn, ?_, ?_⟩⟩
      · have hmul : (j : ℝ) * Real.log 2 < Real.log ((n : ℝ) / y) :=
          (lt_div_iff₀ hlog2_pos).mp hj_lt_r
        have hexp : (2 : ℝ) ^ j < (n : ℝ) / y := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
          calc Real.exp ((j : ℝ) * Real.log 2) < Real.exp (Real.log ((n : ℝ) / y)) :=
                Real.exp_lt_exp.mpr hmul
            _ = (n : ℝ) / y := Real.exp_log (by positivity)
        exact (lt_div_iff₀ hy_pos).mp hexp
      · have hmul : Real.log ((n : ℝ) / y) ≤ ((j : ℝ) + 1) * Real.log 2 :=
          (div_le_iff₀ hlog2_pos).mp hr_le_j1
        have hexp : (n : ℝ) / y ≤ 2 * (2 : ℝ) ^ j := by
          have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
          rw [← h2j1, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm, Nat.cast_add,
            Nat.cast_one]
          calc (n : ℝ) / y = Real.exp (Real.log ((n : ℝ) / y)) :=
                (Real.exp_log (by positivity)).symm
            _ ≤ Real.exp (((j : ℝ) + 1) * Real.log 2) := Real.exp_le_exp.mpr hmul
        calc (n : ℝ) = ((n : ℝ) / y) * y := (div_mul_cancel₀ _ hy_pos.ne').symm
          _ ≤ (2 * (2 : ℝ) ^ j) * y := mul_le_mul_of_nonneg_right hexp hy_pos.le
          _ = 2 * ((2 : ℝ) ^ j * y) := by ring
  let B : Finset ℕ := (Finset.range (J + 1)).biUnion fun j ↦
    S.filter (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))
  calc ∑ n ∈ S, f n
      ≤ ∑ n ∈ insert ⌈y⌉₊ B, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ hf _
    _ ≤ f ⌈y⌉₊ + ∑ n ∈ B, f n := by
        by_cases hmem : ⌈y⌉₊ ∈ B
        · rw [Finset.insert_eq_of_mem hmem]
          linarith [hf ⌈y⌉₊]
        · rw [Finset.sum_insert hmem]
    _ = f ⌈y⌉₊ + ∑ j ∈ Finset.range (J + 1),
          ∑ n ∈ S.filter
            (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y)),
            f n := by
        congr 1
        refine Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
        obtain ⟨hlo₁, hhi₁⟩ := (Finset.mem_filter.mp hn₁).2
        obtain ⟨hlo₂, hhi₂⟩ := (Finset.mem_filter.mp hn₂).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ one_le_two hlt
          have h2 : 2 * ((2 : ℝ) ^ j₁ * y) = (2 : ℝ) ^ (j₁ + 1) * y := by ring
          nlinarith
        · have hpow : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ := pow_le_pow_right₀ one_le_two hgt
          have h2 : 2 * ((2 : ℝ) ^ j₂ * y) = (2 : ℝ) ^ (j₂ + 1) * y := by ring
          nlinarith

/-- Chebyshev dyadic prime sum bound for `(log p) / p`: on `(U, 2 U]` with `U ≥ 2`,
`∑_{U < p ≤ 2 U} (log p) / p ≤ 2 * log 4`. -/
private lemma chebyshev_dyadic_sum_log_div_le {U : ℝ} (hU : 2 ≤ U) (W : Finset ℕ)
    (hW : ∀ p ∈ W, Nat.Prime p ∧ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U) :
    ∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log 4 := by
  have hU_pos : 0 < U := by linarith
  have hsub : W ⊆ Nat.primesLE ⌊2 * U⌋₊ := by
    intro p hp
    obtain ⟨hpr, _, hp2U⟩ := hW p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr hp2U, hpr⟩
  calc ∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ W, Real.log (p : ℝ) / U := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hpr, hpU, _⟩ := hW p hp
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        exact div_le_div_of_nonneg_left hlog_nn hU_pos hpU.le
    _ = (∑ p ∈ W, Real.log (p : ℝ)) / U := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ p ∈ Nat.primesLE ⌊2 * U⌋₊, Real.log (p : ℝ)) / U := by
        gcongr
    _ = Chebyshev.theta (2 * U) / U := by rw [Chebyshev.theta_eq_sum_primesLE]
    _ ≤ (Real.log 4 * (2 * U)) / U := by
        gcongr
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = 2 * Real.log 4 := by field_simp [hU_pos.ne']

/-- Chebyshev dyadic prime-reciprocal bound: on `(U, 2 U]` with `U ≥ 2`,
`∑_{U < p ≤ 2 U} 1 / p ≤ 2 * log 4 / log U`. -/
private lemma chebyshev_dyadic_sum_inv_le {U : ℝ} (hU : 2 ≤ U) (W : Finset ℕ)
    (hW : ∀ p ∈ W, Nat.Prime p ∧ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U) :
    ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log 4 / Real.log U := by
  have hlogU_pos : 0 < Real.log U := Real.log_pos (by linarith)
  calc ∑ p ∈ W, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ W, (Real.log (p : ℝ) / (p : ℝ)) / Real.log U := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hpr, hpU, _⟩ := hW p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hlog_le : Real.log U ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hpU.le
        rw [div_div, div_le_div_iff₀ hp_pos (mul_pos hp_pos hlogU_pos)]
        nlinarith
    _ = (∑ p ∈ W, Real.log (p : ℝ) / (p : ℝ)) / Real.log U := (Finset.sum_div _ _ _).symm
    _ ≤ (2 * Real.log 4) / Real.log U :=
        div_le_div_of_nonneg_right (chebyshev_dyadic_sum_log_div_le hU W hW) hlogU_pos.le

/-! ### 3. Bridging `ℚ` Ray Class Sums to Rational Primes -/

/-- For a primitive quadratic Dirichlet character `χ mod q` (`3 ≤ q`) and `U ≥ q`, the dyadic
prime sum `∑_{U < p ≤ 2 U} (1 + Re(χ(p)))` is bounded by the `HeightOneSpectrum (𝓞 ℚ)` dyadic
ray class prime sum of `χ.toPrimitiveRayClassRat.character`. -/
private lemma sum_one_add_char_re_le_rayClass_tsum {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hq3 : 3 ≤ q) (hprim : χ.IsPrimitive)
    (_hquad : MulChar.IsQuadratic χ) {U : ℝ} (hUq : (q : ℝ) ≤ U) (W : Finset ℕ)
    (hW : ∀ p ∈ W, Nat.Prime p ∧ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U) :
    ∑ p ∈ W, (1 + (χ p).re) ≤
      ∑' 𝔭 : HeightOneSpectrum (𝓞 ℚ),
        (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
          1 + (χ.toPrimitiveRayClassRat.character.toMultiplicativeIdealWeight 𝔭.asIdeal).re
        else 0) := by
  classical
  have hq0 : q ≠ 0 := NeZero.ne q
  set ψ : PrimitiveRayClassCharacter ℚ := χ.toPrimitiveRayClassRat
  set η : RayClassCharacter (ratModulus q hq0) := (ratDirichletEquiv q hq0).symm χ
  have hfin_eq : ψ.conductor.finitePart = (ratModulus q hq0).finitePart := by
    rw [show ψ = PrimitiveRayClassCharacter.of η from rfl,
      PrimitiveRayClassCharacter.conductor_of, RayClassCharacter.conductor_finitePart_eq_span,
      MulEquiv.apply_symm_apply, (isPrimitive_def χ).mp hprim, ratModulus_finitePart]
  have hsupp_eq : ψ.conductor.support = (ratModulus q hq0).support := by
    ext v
    simp only [Modulus.mem_support_iff, hfin_eq]
  have hw_eq : ψ.character.toUnitaryIdealWeight = η.toUnitaryIdealWeight := by
    have h1 := RayClassCharacter.toUnitaryIdealWeight_induced
      (PrimitiveRayClassCharacter.conductor_of_dvd η) (PrimitiveRayClassCharacter.of η).character
    rw [PrimitiveRayClassCharacter.induced_character_of η, ← toPrimitiveRayClassRat_def] at h1
    refine (Subtype.ext ?_).symm
    rw [h1, UnitaryIdealWeight.val_restrictAway]
    refine MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_
    rw [MultiplicativeIdealWeight.restrictAway_apply, Ideal.isPrimeTo_asIdeal_iff]
    by_cases hv : v ∈ (ratModulus q hq0).support
    · have hv' : v ∈ ψ.conductor.support := hsupp_eq.symm ▸ hv
      have hnot : ¬ Ideal.IsPrimeTo v.asIdeal ψ.conductor.support := by
        rw [Ideal.isPrimeTo_asIdeal_iff]
        exact not_not.mpr hv'
      simp [hv, RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hnot]
    · have hv' : v ∉ ψ.conductor.support := fun hmem ↦ hv (hsupp_eq ▸ hmem)
      simp [ψ, hv, hv', RayClassCharacter.val_toUnitaryIdealWeight]
  let g : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun 𝔭 ↦
    if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
      1 + (ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal).re
    else 0
  have hg_nonneg : ∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ), 0 ≤ g 𝔭 := by
    intro 𝔭
    dsimp only [g]
    split_ifs with hI
    · have hnorm_le : ‖ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal‖ ≤ 1 := by
        rw [← RayClassCharacter.val_toUnitaryIdealWeight]
        exact (ψ.character.toUnitaryIdealWeight).norm_le_one 𝔭.asIdeal
      have hre_ge : -1 ≤ (ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal).re := by
        have habs : |(ψ.character.toMultiplicativeIdealWeight 𝔭.asIdeal).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans hnorm_le
        exact (abs_le.mp habs).1
      linarith
    · exact le_rfl
  have hg_summable : Summable g := by
    refine summable_of_ne_finset_zero (s := (Finset.Iic ⌊2 * U⌋₊).biUnion fun n ↦
      if hn : n.Prime then {Classical.choose (Rat.HeightOneSpectrum.exists_absNorm_eq hn)}
      else ∅) ?_
    intro 𝔭 h𝔭
    rw [Finset.mem_biUnion, not_exists] at h𝔭
    dsimp only [g]
    split_ifs with hI
    · exfalso
      have hp_pr : (Ideal.absNorm 𝔭.asIdeal).Prime := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
      have hn_mem : Ideal.absNorm 𝔭.asIdeal ∈ Finset.Iic ⌊2 * U⌋₊ :=
        Finset.mem_Iic.mpr ((Nat.le_floor_iff (by linarith)).mpr hI.2)
      specialize h𝔭 (Ideal.absNorm 𝔭.asIdeal)
      simp only [hn_mem, true_and, hp_pr, ↓reduceDIte, Finset.mem_singleton] at h𝔭
      apply h𝔭
      have hv_eq : Ideal.absNorm
          (Classical.choose (Rat.HeightOneSpectrum.exists_absNorm_eq hp_pr)).asIdeal =
          Ideal.absNorm 𝔭.asIdeal :=
        Classical.choose_spec (Rat.HeightOneSpectrum.exists_absNorm_eq hp_pr)
      have hgen_eq : Rat.HeightOneSpectrum.natGenerator 𝔭 =
          Rat.HeightOneSpectrum.natGenerator
            (Classical.choose (Rat.HeightOneSpectrum.exists_absNorm_eq hp_pr)) := by
        rw [← Rat.HeightOneSpectrum.absNorm_asIdeal, ← Rat.HeightOneSpectrum.absNorm_asIdeal, hv_eq]
      exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext hgen_eq)
    · rfl
  let ι : W → HeightOneSpectrum (𝓞 ℚ) := fun p ↦
    Classical.choose (Rat.HeightOneSpectrum.exists_absNorm_eq (hW p.1 p.2).1)
  have hι_norm : ∀ p : W, Ideal.absNorm (ι p).asIdeal = p.1 := fun p ↦
    Classical.choose_spec (Rat.HeightOneSpectrum.exists_absNorm_eq (hW p.1 p.2).1)
  have hι_inj : Function.Injective ι := by
    intro p₁ p₂ h
    have hn : Ideal.absNorm (ι p₁).asIdeal = Ideal.absNorm (ι p₂).asIdeal :=
      congrArg (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal) h
    rw [hι_norm, hι_norm] at hn
    exact Subtype.ext hn
  let T : Finset (HeightOneSpectrum (𝓞 ℚ)) := Finset.univ.image ι
  calc ∑ p ∈ W, (1 + (χ p).re)
      = ∑ p : W, (1 + (χ p.1).re) := (Finset.sum_coe_sort W (fun p ↦ 1 + (χ p).re)).symm
    _ = ∑ p : W, g (ι p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        obtain ⟨hpr, hpU, hp2U⟩ := hW p.1 p.2
        have hnorm : Ideal.absNorm (ι p).asIdeal = p.1 := hι_norm p
        have hcond_I : U < (Ideal.absNorm (ι p).asIdeal : ℝ) ∧
            (Ideal.absNorm (ι p).asIdeal : ℝ) ≤ 2 * U := by
          rw [hnorm]; exact ⟨hpU, hp2U⟩
        have hp_gt_q : q < p.1 := by
          have : (q : ℝ) < (p.1 : ℝ) := lt_of_le_of_lt hUq hpU
          exact_mod_cast this
        have hunit : IsUnit ((p.1 : ℕ) : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          exact (hpr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp_gt_q)
        have hprimTo : Ideal.IsPrimeTo (ι p).asIdeal (ratModulus q hq0).support := by
          simp only [Ideal.isPrimeTo_asIdeal_iff, Finset.mem_coe, mem_ratModulus_support_iff,
            Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hnorm]
          intro hpq
          exact hpr.not_dvd_one ((ZMod.isUnit_iff_coprime p.1 q).mp hunit ▸ Nat.dvd_gcd dvd_rfl hpq)
        have hval_eq : ψ.character.toMultiplicativeIdealWeight (ι p).asIdeal = χ p.1 := by
          have hw1 : ψ.character.toUnitaryIdealWeight.val (ι p).asIdeal =
              η.toUnitaryIdealWeight.val (ι p).asIdeal :=
            congrArg (fun w ↦ w.val (ι p).asIdeal) hw_eq
          rw [RayClassCharacter.val_toUnitaryIdealWeight,
            RayClassCharacter.val_toUnitaryIdealWeight] at hw1
          rw [hw1, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hprimTo]
          simp [η, hnorm]
        dsimp only [g]
        split_ifs
        rw [hval_eq]
    _ = ∑ 𝔭 ∈ T, g 𝔭 := (Finset.sum_image (fun a _ b _ h ↦ hι_inj h)).symm
    _ ≤ ∑' 𝔭 : HeightOneSpectrum (𝓞 ℚ), g 𝔭 :=
        hg_summable.sum_le_tsum T (fun 𝔭 _ ↦ hg_nonneg 𝔭)

/-- Auxiliary unweighted prime-reciprocal sieve bound
(Part 1 of Theorem `\ref{thm:dc-bombieri-prime-sum}`). -/
private theorem bombieri_unweighted_prime_sum_aux {c₀ C_Y : ℝ}
    (hc₀_pos : 0 < c₀) (_hCY0 : 0 ≤ C_Y)
    (hDeuring : ∀ (𝔪 : Modulus ℚ)
      (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ),
      χ₁ ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → 1 - β₁ < 1 / 24 →
      heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
      (1 - β₁) * Real.log ((Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) ≤ c₀ →
      ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
        ((Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) ≤ Y₀ ∧
        Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
        Real.log Y₀ ≤ 544 * Real.log ((Ideal.absNorm 𝔪.finitePart : ℕ) : ℝ) + C_Y ∧
        ∀ U : ℝ, Y₀ ≤ U →
          (∑' 𝔭 : HeightOneSpectrum (𝓞 ℚ),
            if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
              1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re
            else 0) ≤ 160 * (1 - β₁) * U)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) (hquad : MulChar.IsQuadratic χ)
    {β : ℝ} (hβ12 : 1 / 2 < β) (hβ1 : β < 1) (hzero : χ.LFunction (β : ℂ) = 0)
    {x y : ℝ}
    (hy : max 2 (Real.exp C_Y) * (q : ℝ) ^ ⌈(544 : ℝ)⌉₊ ≤ y) (hyx : y ≤ x) :
    ∑ p ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime,
      (1 + (χ p).re) / (p : ℝ) ≤
      (3 * max 160 (4 * Real.log 4 * max 24 (1 / c₀)) + 2 * max 24 (1 / c₀)) *
        min 1 (1 - β) * (Real.log (x / y) + 1) := by
  set C₁ : ℝ := max 2 (Real.exp C_Y)
  set B₁ : ℕ := ⌈(544 : ℝ)⌉₊
  set M_cheb : ℝ := max 24 (1 / c₀)
  set C_dyad : ℝ := max 160 (4 * Real.log 4 * M_cheb)
  set C₀ : ℝ := 3 * C_dyad + 2 * M_cheb
  have hC₁_ge2 : 2 ≤ C₁ := le_max_left _ _
  have hB₁_ge1 : 1 ≤ B₁ := Nat.ceil_pos.mpr (by norm_num)
  have hM_pos : 0 < M_cheb := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq3 : 3 ≤ q := by
    by_contra hlt
    interval_cases q
    · exact hq0 rfl
    · exact hχ (Subsingleton.elim χ 1)
    · have hcard : Fintype.card (ZMod 2)ˣ = 1 := by simp
      have hsub : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      exact hχ (MulChar.ext fun u ↦ by
        rw [@Subsingleton.elim _ hsub u 1]
        simp only [Units.val_one, map_one])
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1β_pos : 0 < 1 - β := by linarith
  have hmin1_eq : min 1 (1 - β) = 1 - β := min_eq_right (by linarith)
  have hthresh_ge6 : 6 ≤ C₁ * (q : ℝ) ^ B₁ := by
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hqB : (3 : ℝ) ≤ (q : ℝ) ^ B₁ := by
      calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (q : ℝ) ^ (1 : ℕ) := pow_le_pow_left₀ (by norm_num) hq3r 1
        _ ≤ (q : ℝ) ^ B₁ := pow_le_pow_right₀ (by linarith) hB₁_ge1
    nlinarith
  have hthresh_ge_q : (q : ℝ) ≤ C₁ * (q : ℝ) ^ B₁ := by
    have hq1 : (q : ℝ) ≤ (q : ℝ) ^ B₁ := by
      calc (q : ℝ) = (q : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (q : ℝ) ^ B₁ := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hB₁_ge1
    nlinarith
  · have hy6 : 6 ≤ y := hthresh_ge6.trans hy
    have hy2 : 2 ≤ y := by linarith
    have hyq : (q : ℝ) ≤ y := hthresh_ge_q.trans hy
    have hlogy_gt1 : 1 < Real.log y := by
      have hexp1 : Real.exp 1 < y := lt_of_lt_of_le Real.exp_one_lt_three (by linarith)
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp1
    -- Establish uniform single-window bound `∑_{U < p ≤ 2U} (1 + Re χ(p)) / p ≤ C_dyad * (1 - β)`
    -- and endpoint bound `(1 + Re χ(⌈y⌉)) / ⌈y⌉ ≤ 2 * M_cheb * (1 - β)` across both regimes.
    have hregimes :
        ((1 + (χ ⌈y⌉₊).re) / (⌈y⌉₊ : ℝ) ≤ 2 * M_cheb * (1 - β)) ∧
        (∀ U : ℝ, y ≤ U →
          ∑ p ∈ Finset.filter (fun p : ℕ ↦ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U)
            ((Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime),
            (1 + (χ p).re) / (p : ℝ) ≤ C_dyad * (1 - β)) := by
      by_cases hexcept : 3 / 4 < β ∧ 1 - β < 1 / 24 ∧ (1 - β) * Real.log (q : ℝ) ≤ c₀
      · -- Exceptional zero regime: apply `deuring_prime_dyadic_bound_rat` to
        -- `χ.toPrimitiveRayClassRat`.
        obtain ⟨hβ34, h1β24, hsmall_q⟩ := hexcept
        set ψ : PrimitiveRayClassCharacter ℚ := χ.toPrimitiveRayClassRat
        set η : RayClassCharacter (ratModulus q hq0) := (ratDirichletEquiv q hq0).symm χ
        have hcond_norm : Ideal.absNorm ψ.conductor.finitePart = q := by
          rw [show ψ = PrimitiveRayClassCharacter.of η from rfl,
            PrimitiveRayClassCharacter.conductor_of, RayClassCharacter.absNorm_conductor_finitePart,
            MulEquiv.apply_symm_apply, (isPrimitive_def χ).mp hprim]
        have hQ_eq : ((NumberField.discr ℚ).natAbs * Ideal.absNorm ψ.conductor.finitePart *
            (Module.finrank ℚ ℚ) ^ (Module.finrank ℚ ℚ) : ℕ) = q := by
          simp [hcond_norm]
        have hψ_sq : ψ.character ^ 2 = 1 := by
          have hη_sq : η ^ 2 = 1 := by
            apply (ratDirichletEquiv q hq0).injective
            rw [map_pow, MulEquiv.apply_symm_apply, map_one]
            exact MulChar.isQuadratic_iff_sq_eq_one.mp hquad
          have h_ind := PrimitiveRayClassCharacter.induced_character_of η
          have hψ_def : ψ = PrimitiveRayClassCharacter.of η := rfl
          rw [hψ_def]
          refine RayClassCharacter.induced_injective
            (PrimitiveRayClassCharacter.conductor_of_dvd η) ?_
          rw [map_pow, map_one, h_ind, hη_sq]
        have hψ_zero : heckeLFunctionC (PrimitiveRayClassCharacter.of ψ.character).character
            (β : ℂ) = 0 := by
          rw [PrimitiveRayClassCharacter.of_character,
            heckeLFunctionC_toPrimitiveRayClassRat hq2 hprim (β : ℂ), hzero]
        obtain ⟨Y₀, hY₀2, _, hY₀m8, hlogY₀, hbdY₀⟩ := hDeuring ψ.conductor ψ.character β
          hψ_sq hβ34 hβ1 h1β24 hψ_zero (by rw [hcond_norm]; exact hsmall_q)
        have hY₀_le_y : Y₀ ≤ y := by
          rw [hcond_norm] at hlogY₀
          have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast le_trans (by decide : 1 ≤ 3) hq3
          have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
          have hlogY₀_le : Real.log Y₀ ≤ Real.log (C₁ * (q : ℝ) ^ B₁) := by
            have hlog_prod : Real.log (C₁ * (q : ℝ) ^ B₁) =
                Real.log C₁ + (B₁ : ℝ) * Real.log (q : ℝ) := by
              rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
            have hCY_le : C_Y ≤ Real.log C₁ := by
              rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
              exact le_max_right _ _
            have hAY_le : (544 : ℝ) ≤ (B₁ : ℝ) := Nat.le_ceil 544
            nlinarith
          have hY₀_le_th : Y₀ ≤ C₁ * (q : ℝ) ^ B₁ :=
            (Real.log_le_log_iff (by linarith) (by linarith)).mp hlogY₀_le
          exact hY₀_le_th.trans hy
        refine ⟨?_, fun U hU ↦ ?_⟩
        · have hceil_ge_y : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
          have hre_le1 : (χ ⌈y⌉₊).re ≤ 1 :=
            (Complex.abs_re_le_norm _).trans (χ.norm_le_one _) |> fun h ↦ (abs_le.mp h).2
          have hy_inv_le : 1 / y ≤ 1 - β := by
            have hy_m8 : y ^ (-(1 / 8 : ℝ)) ≤ 1 - β :=
              (Real.rpow_le_rpow_of_nonpos (by linarith) hY₀_le_y (by norm_num)).trans hY₀m8
            have h1_le : 1 / y ≤ y ^ (-(1 / 8 : ℝ)) := by
              rw [one_div, ← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            exact h1_le.trans hy_m8
          calc (1 + (χ ⌈y⌉₊).re) / (⌈y⌉₊ : ℝ)
              ≤ 2 / y := div_le_div₀ zero_le_two (by linarith) (by linarith) hceil_ge_y
            _ = 2 * (1 / y) := by ring
            _ ≤ 2 * (1 - β) := by linarith
            _ ≤ 2 * M_cheb * (1 - β) := by nlinarith [le_max_left (24 : ℝ) (1 / c₀)]
        · have hU_ge_Y₀ : Y₀ ≤ U := hY₀_le_y.trans hU
          have hU_ge_q : (q : ℝ) ≤ U := hyq.trans hU
          have hU_pos : 0 < U := by linarith
          let W : Finset ℕ := Finset.filter (fun p : ℕ ↦ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U)
            ((Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime)
          have hW : ∀ p ∈ W, Nat.Prime p ∧ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U := fun p hp ↦ by
            simp only [W, Finset.mem_filter] at hp
            exact ⟨hp.1.2, hp.2.1, hp.2.2⟩
          have hsum_num : ∑ p ∈ W, (1 + (χ p).re) ≤ 160 * (1 - β) * U := by
            have h1 := sum_one_add_char_re_le_rayClass_tsum hq3 hprim hquad hU_ge_q W hW
            exact h1.trans (hbdY₀ U hU_ge_Y₀)
          calc ∑ p ∈ W, (1 + (χ p).re) / (p : ℝ)
              ≤ ∑ p ∈ W, (1 + (χ p).re) / U := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                obtain ⟨_, hpU, _⟩ := hW p hp
                have hnum_nn : 0 ≤ 1 + (χ p).re := by
                  have habs : |(χ p).re| ≤ 1 :=
                    (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
                  linarith [(abs_le.mp habs).1]
                exact div_le_div_of_nonneg_left hnum_nn hU_pos hpU.le
            _ = (∑ p ∈ W, (1 + (χ p).re)) / U := (Finset.sum_div _ _ _).symm
            _ ≤ (160 * (1 - β) * U) / U := div_le_div_of_nonneg_right hsum_num hU_pos.le
            _ = 160 * (1 - β) := by field_simp [hU_pos.ne']
            _ ≤ C_dyad * (1 - β) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) h1β_pos.le
      · -- Non-exceptional regime: `1 / log U ≤ M_cheb * (1 - β)` for all `U ≥ y`, apply Chebyshev.
        have hinv_log_le : ∀ U : ℝ, y ≤ U → 1 / Real.log U ≤ M_cheb * (1 - β) := by
          intro U hU
          have hlogU_gt1 : 1 < Real.log U :=
            lt_of_lt_of_le hlogy_gt1 (Real.log_le_log (by linarith) hU)
          have hinv_le1 : 1 / Real.log U ≤ 1 := by
            rw [div_le_one (by linarith)]
            exact hlogU_gt1.le
          by_cases h1 : β ≤ 3 / 4
          · have h24 : 1 ≤ M_cheb * (1 - β) := by
              have : 24 ≤ M_cheb := le_max_left _ _
              nlinarith
            exact hinv_le1.trans h24
          · push Not at h1
            by_cases h2 : 1 / 24 ≤ 1 - β
            · have h24 : 1 ≤ M_cheb * (1 - β) := by
                have : 24 ≤ M_cheb := le_max_left _ _
                nlinarith
              exact hinv_le1.trans h24
            · push Not at h2
              have h3 : c₀ < (1 - β) * Real.log (q : ℝ) := by
                by_contra hle
                exact hexcept ⟨h1, h2, not_lt.mp hle⟩
              have hlogq_le_U : Real.log (q : ℝ) ≤ Real.log U :=
                Real.log_le_log hq_pos (hyq.trans hU)
              have hc₀_lt_U : c₀ < (1 - β) * Real.log U :=
                lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left hlogq_le_U h1β_pos.le)
              have hinv_c₀ : 1 / c₀ ≤ M_cheb := le_max_right _ _
              calc 1 / Real.log U
                  ≤ (1 / c₀) * (1 - β) := by
                    rw [div_le_iff₀ (by linarith), one_div, inv_mul_eq_div, div_mul_eq_mul_div,
                      le_div_iff₀ hc₀_pos]
                    linarith
                _ ≤ M_cheb * (1 - β) := mul_le_mul_of_nonneg_right hinv_c₀ h1β_pos.le
        refine ⟨?_, fun U hU ↦ ?_⟩
        · have hceil_ge_y : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
          have hre_le1 : (χ ⌈y⌉₊).re ≤ 1 :=
            (Complex.abs_re_le_norm _).trans (χ.norm_le_one _) |> fun h ↦ (abs_le.mp h).2
          have hy_le_logy : 1 / y ≤ 1 / Real.log y :=
            one_div_le_one_div_of_le (by linarith) (Real.log_le_self (by linarith))
          calc (1 + (χ ⌈y⌉₊).re) / (⌈y⌉₊ : ℝ)
              ≤ 2 / y := div_le_div₀ zero_le_two (by linarith) (by linarith) hceil_ge_y
            _ = 2 * (1 / y) := by ring
            _ ≤ 2 * (1 / Real.log y) := by linarith
            _ ≤ 2 * (M_cheb * (1 - β)) := by linarith [hinv_log_le y le_rfl]
            _ = 2 * M_cheb * (1 - β) := by ring
        · let W : Finset ℕ := Finset.filter (fun p : ℕ ↦ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U)
            ((Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime)
          have hW : ∀ p ∈ W, Nat.Prime p ∧ U < (p : ℝ) ∧ (p : ℝ) ≤ 2 * U := fun p hp ↦ by
            simp only [W, Finset.mem_filter] at hp
            exact ⟨hp.1.2, hp.2.1, hp.2.2⟩
          have hU2 : 2 ≤ U := hy2.trans hU
          have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
          calc ∑ p ∈ W, (1 + (χ p).re) / (p : ℝ)
              ≤ ∑ p ∈ W, 2 * ((1 : ℝ) / (p : ℝ)) := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                have hre_le1 : (χ p).re ≤ 1 :=
                  (Complex.abs_re_le_norm _).trans (χ.norm_le_one _) |> fun h ↦ (abs_le.mp h).2
                have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hW p hp).1.pos
                calc (1 + (χ p).re) / (p : ℝ) ≤ 2 / (p : ℝ) :=
                      div_le_div_of_nonneg_right (by linarith) hp_pos.le
                  _ = 2 * ((1 : ℝ) / (p : ℝ)) := by ring
            _ = 2 * ∑ p ∈ W, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * (2 * Real.log 4 / Real.log U) :=
                mul_le_mul_of_nonneg_left (chebyshev_dyadic_sum_inv_le hU2 W hW) zero_le_two
            _ = (4 * Real.log 4) * (1 / Real.log U) := by ring
            _ ≤ (4 * Real.log 4) * (M_cheb * (1 - β)) :=
                mul_le_mul_of_nonneg_left (hinv_log_le U hU) (by positivity)
            _ = (4 * Real.log 4 * M_cheb) * (1 - β) := by ring
            _ ≤ C_dyad * (1 - β) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) h1β_pos.le
    -- Combine the endpoint term and the `⌊log(x / y) / log 2⌋ + 1` dyadic shells.
    let f : ℕ → ℝ := fun p ↦ if Nat.Prime p then (1 + (χ p).re) / (p : ℝ) else 0
    have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
      dsimp only [f]
      split_ifs with hpr
      · have habs : |(χ n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpr.pos
        exact div_nonneg (by linarith [(abs_le.mp habs).1]) hn_pos.le
      · exact le_rfl
    have hsum_eq : ∑ p ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime, (1 + (χ p).re) / (p : ℝ) =
        ∑ n ∈ Finset.Icc ⌈y⌉₊ ⌊x⌋₊, f n := by
      simp only [f, Finset.sum_filter]
    have hwin_count : ((⌊Real.log (x / y) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤
        3 * (Real.log (x / y) + 1) := by
      have hxy_ge1 : 1 ≤ x / y := (one_le_div (by linarith)).mpr hyx
      have hlogxy_nn : 0 ≤ Real.log (x / y) := Real.log_nonneg hxy_ge1
      have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 :=
        lt_trans (by norm_num) Real.log_two_gt_d9
      have hfl_le : (⌊Real.log (x / y) / Real.log 2⌋₊ : ℝ) ≤ Real.log (x / y) / Real.log 2 :=
        Nat.floor_le (div_nonneg hlogxy_nn (by linarith))
      have hdiv_le : Real.log (x / y) / Real.log 2 ≤ 2 * Real.log (x / y) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      push_cast
      linarith
    have hdyad_sum :
        ∑ j ∈ Finset.range (⌊Real.log (x / y) / Real.log 2⌋₊ + 1),
          ∑ n ∈ Finset.filter
            (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))
            (Finset.Icc ⌈y⌉₊ ⌊x⌋₊), f n ≤
        (3 * C_dyad * (1 - β)) * (Real.log (x / y) + 1) := by
      have hterm_le : ∀ j ∈ Finset.range (⌊Real.log (x / y) / Real.log 2⌋₊ + 1),
          ∑ n ∈ Finset.filter
            (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))
            (Finset.Icc ⌈y⌉₊ ⌊x⌋₊), f n ≤ C_dyad * (1 - β) := by
        intro j _
        have hU_ge_y : y ≤ (2 : ℝ) ^ j * y := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
          nlinarith
        have heq_f :
            ∑ n ∈ Finset.filter
              (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))
              (Finset.Icc ⌈y⌉₊ ⌊x⌋₊), f n =
            ∑ p ∈ Finset.filter
              (fun p : ℕ ↦ (2 : ℝ) ^ j * y < (p : ℝ) ∧ (p : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))
              ((Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime),
              (1 + (χ p).re) / (p : ℝ) := by
          simp only [f, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hpr : Nat.Prime n <;> by_cases hw :
            (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y) <;> simp [hpr, hw]
        rw [heq_f]
        exact hregimes.2 ((2 : ℝ) ^ j * y) hU_ge_y
      calc ∑ j ∈ Finset.range (⌊Real.log (x / y) / Real.log 2⌋₊ + 1),
            ∑ n ∈ Finset.filter
              (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))
              (Finset.Icc ⌈y⌉₊ ⌊x⌋₊), f n
          ≤ ∑ _j ∈ Finset.range (⌊Real.log (x / y) / Real.log 2⌋₊ + 1), C_dyad * (1 - β) :=
            Finset.sum_le_sum hterm_le
        _ = ((⌊Real.log (x / y) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * (C_dyad * (1 - β)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (Real.log (x / y) + 1)) * (C_dyad * (1 - β)) :=
            mul_le_mul_of_nonneg_right hwin_count (by positivity)
        _ = (3 * C_dyad * (1 - β)) * (Real.log (x / y) + 1) := by ring
    have hend_le : f ⌈y⌉₊ ≤ 2 * M_cheb * (1 - β) := by
      dsimp only [f]
      split_ifs with hpr
      · exact hregimes.1
      · positivity
    have hlogxy_nn : 0 ≤ Real.log (x / y) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr hyx)
    rw [hsum_eq, hmin1_eq]
    calc ∑ n ∈ Finset.Icc ⌈y⌉₊ ⌊x⌋₊, f n
        ≤ f ⌈y⌉₊ + ∑ j ∈ Finset.range (⌊Real.log (x / y) / Real.log 2⌋₊ + 1),
            ∑ n ∈ Finset.filter
              (fun n : ℕ ↦ (2 : ℝ) ^ j * y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * y))
              (Finset.Icc ⌈y⌉₊ ⌊x⌋₊), f n :=
          sum_Icc_le_endpoint_add_dyadic hf_nn hy2 hyx
      _ ≤ 2 * M_cheb * (1 - β) + (3 * C_dyad * (1 - β)) * (Real.log (x / y) + 1) :=
          add_le_add hend_le hdyad_sum
      _ ≤ (2 * M_cheb * (1 - β)) * (Real.log (x / y) + 1) +
            (3 * C_dyad * (1 - β)) * (Real.log (x / y) + 1) := by
          nlinarith [mul_pos hM_pos h1β_pos]
      _ = C₀ * (1 - β) * (Real.log (x / y) + 1) := by
          dsimp only [C₀]; ring

/-- Auxiliary weighted log-squared prime-sum bound
(Part 2 of Theorem `\ref{thm:dc-bombieri-prime-sum}`). -/
private theorem bombieri_weighted_prime_sum_aux {C₁ : ℝ} {B₁ : ℕ} {C₀ : ℝ}
    (hC₁_ge2 : 2 ≤ C₁) (hC₀_pos : 0 < C₀)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hquad : MulChar.IsQuadratic χ)
    {β : ℝ} (hβ12 : 1 / 2 < β) (hβ1 : β < 1)
    (hbound1 : ∀ {x y : ℝ}, C₁ * (q : ℝ) ^ B₁ ≤ y → y ≤ x →
      ∑ p ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime,
        (1 + (χ p).re) / (p : ℝ) ≤
        C₀ * min 1 (1 - β) * (Real.log (x / y) + 1))
    {η K : ℝ} (hη : 0 < η) (hK : 1 ≤ K)
    (hN0 : C₁ * (q : ℝ) ^ B₁ ≤ Real.exp (K / (300 * η))) :
    ∑ p ∈ (Finset.Icc ⌈Real.exp (K / (300 * η))⌉₊ ⌊Real.exp (40 * K / η)⌋₊).filter Nat.Prime,
      (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤
      (131200 * C₀ + 640000) * (K ^ 3 / η ^ 2) * min 1 ((1 - β) / η) := by
  set C_B : ℝ := 131200 * C₀ + 640000
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  have h1β_pos : 0 < 1 - β := by linarith
  have hmin1_eq : min 1 (1 - β) = 1 - β := min_eq_right (by linarith)
  have hthresh_ge2 : 2 ≤ C₁ * (q : ℝ) ^ B₁ := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ B₁ := one_le_pow₀ hq_ge1
    nlinarith
  set N₀ : ℝ := Real.exp (K / (300 * η))
  set N₁ : ℝ := Real.exp (40 * K / η)
  have hN₀2 : 2 ≤ N₀ := hthresh_ge2.trans hN0
  have hKη_gt150 : 150 < K / η := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlogN₀ : 1 / 2 < K / (300 * η) := by
      have := Real.log_le_log zero_lt_two hN₀2
      simp only [N₀, Real.log_exp] at this
      linarith
    rw [lt_div_iff₀ hη]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hlogN₀
    linarith
  have hKη_pos : 0 < K / η := by linarith
  have hN₀N₁ : N₀ ≤ N₁ := by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) hη]
    nlinarith
  have hlog_ratio : Real.log (N₁ / N₀) + 1 ≤ 41 * (K / η) := by
    have hN₁N₀_le : N₁ / N₀ ≤ N₁ := div_le_self (Real.exp_pos _).le (by linarith)
    have hlog_le : Real.log (N₁ / N₀) ≤ 40 * K / η := by
      have := Real.log_le_log (by positivity) hN₁N₀_le
      simpa [N₁] using this
    have h40 : 40 * K / η = 40 * (K / η) := by ring
    linarith
  -- Chebyshev upper bound `∑_{N₀ ≤ p ≤ N₁} (log p) / p ≤ 400 * (K / η)`.
  have hsum_log_div :
      ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        400 * (K / η) := by
    let g : ℕ → ℝ := fun p ↦ if Nat.Prime p then Real.log (p : ℝ) / (p : ℝ) else 0
    have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
      dsimp only [g]
      split_ifs with hpr
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
          (Nat.cast_nonneg n)
      · exact le_rfl
    have hwin_count : ((⌊Real.log (N₁ / N₀) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤ 83 * (K / η) := by
      have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 :=
        lt_trans (by norm_num) Real.log_two_gt_d9
      have hlog_nn : 0 ≤ Real.log (N₁ / N₀) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr hN₀N₁)
      have hfl_le : (⌊Real.log (N₁ / N₀) / Real.log 2⌋₊ : ℝ) ≤
          Real.log (N₁ / N₀) / Real.log 2 :=
        Nat.floor_le (div_nonneg hlog_nn (by linarith))
      have hdiv_le : Real.log (N₁ / N₀) / Real.log 2 ≤ 2 * Real.log (N₁ / N₀) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      push_cast
      linarith
    have hlog4_lt2 : 2 * Real.log 4 ≤ 4 := by
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        have h2lt3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        simpa using Real.log_le_log zero_lt_two h2lt3
      linarith
    have hend_le1 : g ⌈N₀⌉₊ ≤ 1 := by
      dsimp only [g]
      split_ifs with hpr
      · have hpos : (0 : ℝ) < (⌈N₀⌉₊ : ℝ) := Nat.cast_pos.mpr hpr.pos
        exact (div_le_one hpos).mpr (Real.log_le_self hpos.le)
      · exact zero_le_one
    have hsum_g_eq : ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) = ∑ n ∈ Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊, g n := by
      simp only [g, Finset.sum_filter]
    rw [hsum_g_eq]
    calc ∑ n ∈ Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊, g n
        ≤ g ⌈N₀⌉₊ + ∑ j ∈ Finset.range (⌊Real.log (N₁ / N₀) / Real.log 2⌋₊ + 1),
            ∑ n ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter
              (fun n : ℕ ↦ (2 : ℝ) ^ j * N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * N₀)), g n :=
          sum_Icc_le_endpoint_add_dyadic hg_nn hN₀2 hN₀N₁
      _ ≤ 1 + ∑ _j ∈ Finset.range (⌊Real.log (N₁ / N₀) / Real.log 2⌋₊ + 1), 4 := by
          refine add_le_add hend_le1 (Finset.sum_le_sum fun j _ ↦ ?_)
          have hU_ge_N₀ : N₀ ≤ (2 : ℝ) ^ j * N₀ := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
            nlinarith
          have heq_g :
              ∑ n ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter
                (fun n : ℕ ↦ (2 : ℝ) ^ j * N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * N₀)), g n =
              ∑ p ∈ ((Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime).filter
                (fun p : ℕ ↦ (2 : ℝ) ^ j * N₀ < (p : ℝ) ∧ (p : ℝ) ≤ 2 * ((2 : ℝ) ^ j * N₀)),
                Real.log (p : ℝ) / (p : ℝ) := by
            simp only [g, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            by_cases hpr : Nat.Prime n <;> by_cases hw :
              (2 : ℝ) ^ j * N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * ((2 : ℝ) ^ j * N₀) <;> simp [hpr, hw]
          rw [heq_g]
          refine (chebyshev_dyadic_sum_log_div_le (hN₀2.trans hU_ge_N₀) _ fun p hp ↦ ?_).trans
            hlog4_lt2
          simp only [Finset.mem_filter] at hp
          exact ⟨hp.1.2, hp.2.1, hp.2.2⟩
      _ = 1 + ((⌊Real.log (N₁ / N₀) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * 4 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 + (83 * (K / η)) * 4 := by linarith
      _ ≤ 400 * (K / η) := by linarith
  -- Deduce `∑_{N₀ ≤ p ≤ N₁} (log p)² / p ≤ 16000 * (K / η)²`.
  have hsum_log_sq_div :
      ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
        16000 * (K / η) ^ 2 := by
    calc ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
            (40 * (K / η)) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          have hpr : Nat.Prime p := hp.2
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          have hp_le_N₁ : (p : ℝ) ≤ N₁ := (Nat.le_floor_iff (Real.exp_pos _).le).mp hp.1.2
          have hlog_le : Real.log (p : ℝ) ≤ 40 * (K / η) := by
            have := Real.log_le_log hp_pos hp_le_N₁
            simpa [N₁, mul_div_assoc] using this
          rw [sq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hlog_le (div_nonneg hlog_nn hp_pos.le)
      _ = (40 * (K / η)) *
            ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (40 * (K / η)) * (400 * (K / η)) :=
          mul_le_mul_of_nonneg_left hsum_log_div (by positivity)
      _ = 16000 * (K / η) ^ 2 := by ring
  -- Split into `η ≤ 1 - β` (where `min 1 ((1 - β) / η) = 1`) and `1 - β < η`.
  by_cases hη_le : η ≤ 1 - β
  · have hmin_eq1 : min 1 ((1 - β) / η) = 1 := min_eq_left ((one_le_div hη).mpr hη_le)
    rw [hmin_eq1, mul_one]
    have hK2_le_K3 : K ^ 2 ≤ K ^ 3 := by
      have : 1 ≤ K ^ 2 := one_le_pow₀ hK
      nlinarith
    calc ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
          (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2
        ≤ ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
            4 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hpr.one_lt
          have hrpow_pos : 0 < (p : ℝ) ^ (β - 1) := Real.rpow_pos_of_pos (by linarith) _
          have hrpow_le1 : (p : ℝ) ^ (β - 1) ≤ 1 :=
            (Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)).le
          have hre_abs : |(χ p).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
          have hfac_abs : |1 + (χ p).re * (p : ℝ) ^ (β - 1)| ≤ 2 := by
            calc |1 + (χ p).re * (p : ℝ) ^ (β - 1)|
                ≤ |(1 : ℝ)| + |(χ p).re * (p : ℝ) ^ (β - 1)| := abs_add_le _ _
              _ = 1 + |(χ p).re| * (p : ℝ) ^ (β - 1) := by
                  rw [abs_one, abs_mul, abs_of_pos hrpow_pos]
              _ ≤ 1 + 1 * 1 := by nlinarith [abs_nonneg (χ p).re]
              _ = 2 := by norm_num
          have hsq4 : (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤ 4 := by
            obtain ⟨hl, hu⟩ := abs_le.mp hfac_abs
            nlinarith
          have hw_nn : 0 ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by positivity
          calc (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2
              ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * 4 :=
                mul_le_mul_of_nonneg_left hsq4 hw_nn
            _ = 4 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by ring
      _ = 4 * ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
            (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (16000 * (K / η) ^ 2) := mul_le_mul_of_nonneg_left hsum_log_sq_div (by norm_num)
      _ = 64000 * (K ^ 2 / η ^ 2) := by ring
      _ ≤ C_B * (K ^ 3 / η ^ 2) := by
          have hCB_ge : 64000 ≤ C_B := by dsimp only [C_B]; linarith
          have hdiv_le : K ^ 2 / η ^ 2 ≤ K ^ 3 / η ^ 2 :=
            div_le_div_of_nonneg_right hK2_le_K3 (sq_nonneg η)
          exact mul_le_mul hCB_ge hdiv_le (div_nonneg (sq_nonneg K) (sq_nonneg η)) (by positivity)
  · push Not at hη_le
    have hmin_eq_div : min 1 ((1 - β) / η) = (1 - β) / η :=
      min_eq_right ((div_le_one hη).mpr hη_le.le)
    rw [hmin_eq_div]
    have hpt_bound : ∀ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
        (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤
          2 * (40 * (K / η)) ^ 2 * ((1 + (χ p).re) / (p : ℝ)) +
            (40 * (1 - β) * (K / η)) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hpr : Nat.Prime p := hp.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hpr.one_lt
      have hp_le_N₁ : (p : ℝ) ≤ N₁ := (Nat.le_floor_iff (Real.exp_pos _).le).mp hp.1.2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_gt1.le
      have hlog_le : Real.log (p : ℝ) ≤ 40 * (K / η) := by
        have := Real.log_le_log hp_pos hp_le_N₁
        simpa [N₁, mul_div_assoc] using this
      have hrpow_pos : 0 < (p : ℝ) ^ (β - 1) := Real.rpow_pos_of_pos hp_pos _
      have hrpow_lt1 : (p : ℝ) ^ (β - 1) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
      have hlog_sq_le : (Real.log (p : ℝ)) ^ 2 ≤ (40 * (K / η)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hlog_nn, abs_of_nonneg (by positivity)]; exact hlog_le)
      have hterm2_nn : 0 ≤ (40 * (1 - β) * (K / η)) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
        positivity
      rcases hquad p with h0 | h1 | hm1
      · have hre0 : (χ p).re = 0 := by rw [h0]; simp
        have hterm1 : (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤
            2 * (40 * (K / η)) ^ 2 * ((1 + (χ p).re) / (p : ℝ)) := by
          rw [hre0]
          calc (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + 0 * (p : ℝ) ^ (β - 1)) ^ 2
              = (Real.log (p : ℝ)) ^ 2 * (1 / (p : ℝ)) := by ring
            _ ≤ (2 * (40 * (K / η)) ^ 2) * (1 / (p : ℝ)) := by
                have h2sq : (Real.log (p : ℝ)) ^ 2 ≤ 2 * (40 * (K / η)) ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right h2sq (by positivity)
            _ = 2 * (40 * (K / η)) ^ 2 * ((1 + 0) / (p : ℝ)) := by ring
        linarith
      · have hre1 : (χ p).re = 1 := by rw [h1]; simp
        have hsq_le : (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤ 2 * (1 + (χ p).re) := by
          rw [hre1]; nlinarith
        have hterm1 : (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤
            2 * (40 * (K / η)) ^ 2 * ((1 + (χ p).re) / (p : ℝ)) := by
          calc (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2
              ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (2 * (1 + (χ p).re)) :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = 2 * (Real.log (p : ℝ)) ^ 2 * ((1 + (χ p).re) / (p : ℝ)) := by ring
            _ ≤ 2 * (40 * (K / η)) ^ 2 * ((1 + (χ p).re) / (p : ℝ)) := by
                have h1p_nn : 0 ≤ (1 + (χ p).re) / (p : ℝ) := by rw [hre1]; positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_sq_le (by norm_num)) h1p_nn
        linarith
      · have hrem1 : (χ p).re = -1 := by rw [hm1]; simp
        have h1m_pos : 0 < 1 - (p : ℝ) ^ (β - 1) := by linarith
        have h1m_le1 : 1 - (p : ℝ) ^ (β - 1) ≤ 1 := by linarith
        have h1m_le_log : 1 - (p : ℝ) ^ (β - 1) ≤ (1 - β) * Real.log (p : ℝ) := by
          have hexp := Real.add_one_le_exp (Real.log (p : ℝ) * (β - 1))
          have hrp : (p : ℝ) ^ (β - 1) = Real.exp (Real.log (p : ℝ) * (β - 1)) :=
            Real.rpow_def_of_pos hp_pos _
          linarith
        have hsq_le : (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤ 40 * (1 - β) * (K / η) := by
          rw [hrem1]
          have hsq_le_lin : (1 + -1 * (p : ℝ) ^ (β - 1)) ^ 2 ≤ 1 - (p : ℝ) ^ (β - 1) := by
            have h01 : 0 ≤ 1 - (p : ℝ) ^ (β - 1) := h1m_pos.le
            have h11 : 1 - (p : ℝ) ^ (β - 1) ≤ 1 := h1m_le1
            calc (1 + -1 * (p : ℝ) ^ (β - 1)) ^ 2
                = (1 - (p : ℝ) ^ (β - 1)) * (1 - (p : ℝ) ^ (β - 1)) := by ring
              _ ≤ 1 * (1 - (p : ℝ) ^ (β - 1)) := mul_le_mul_of_nonneg_right h11 h01
              _ = 1 - (p : ℝ) ^ (β - 1) := one_mul _
          have hlog_scale : (1 - β) * Real.log (p : ℝ) ≤ 40 * (1 - β) * (K / η) := by
            calc (1 - β) * Real.log (p : ℝ) ≤ (1 - β) * (40 * (K / η)) :=
                  mul_le_mul_of_nonneg_left hlog_le h1β_pos.le
              _ = 40 * (1 - β) * (K / η) := by ring
          exact (hsq_le_lin.trans h1m_le_log).trans hlog_scale
        have hterm1_eq0 : 2 * (40 * (K / η)) ^ 2 * ((1 + (χ p).re) / (p : ℝ)) = 0 := by
          rw [hrem1]
          norm_num
        rw [hterm1_eq0, zero_add]
        calc (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2
            ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (40 * (1 - β) * (K / η)) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = (40 * (1 - β) * (K / η)) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) :=
              mul_comm _ _
    calc ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
          (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2
        ≤ ∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
            (2 * (40 * (K / η)) ^ 2 * ((1 + (χ p).re) / (p : ℝ)) +
              (40 * (1 - β) * (K / η)) * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ))) :=
          Finset.sum_le_sum hpt_bound
      _ = 2 * (40 * (K / η)) ^ 2 *
            (∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime, (1 + (χ p).re) / (p : ℝ)) +
          (40 * (1 - β) * (K / η)) *
            (∑ p ∈ (Finset.Icc ⌈N₀⌉₊ ⌊N₁⌋₊).filter Nat.Prime,
              (Real.log (p : ℝ)) ^ 2 / (p : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (40 * (K / η)) ^ 2 * (C₀ * min 1 (1 - β) * (Real.log (N₁ / N₀) + 1)) +
          (40 * (1 - β) * (K / η)) * (16000 * (K / η) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hbound1 hN0 hN₀N₁) (by positivity))
            (mul_le_mul_of_nonneg_left hsum_log_sq_div (by positivity))
      _ ≤ 2 * (40 * (K / η)) ^ 2 * (C₀ * (1 - β) * (41 * (K / η))) +
          (40 * (1 - β) * (K / η)) * (16000 * (K / η) ^ 2) := by
          rw [hmin1_eq]
          gcongr
      _ = C_B * (K ^ 3 / η ^ 2) * ((1 - β) / η) := by
          dsimp only [C_B]; ring

/-- Auxiliary existential proof of Theorem `\ref{thm:dc-bombieri-prime-sum}`. -/
private theorem exists_bombieri_prime_sum_bounds_aux :
    ∃ (C₁ : ℝ) (B₁ : ℕ) (C₀ C_B : ℝ),
      1 ≤ C₁ ∧ B₁ ≤ 544 ∧ 0 < C₀ ∧ 0 < C_B ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
        χ ≠ 1 → χ.IsPrimitive → MulChar.IsQuadratic χ →
        ∀ {β : ℝ}, 1 / 2 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          (∀ {x y : ℝ}, C₁ * (q : ℝ) ^ B₁ ≤ y → y ≤ x →
            ∑ p ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime,
              (1 + (χ p).re) / (p : ℝ) ≤
              C₀ * min 1 (1 - β) * (Real.log (x / y) + 1)) ∧
          (∀ {η K : ℝ}, 0 < η → 1 ≤ K →
            C₁ * (q : ℝ) ^ B₁ ≤ Real.exp (K / (300 * η)) →
            ∑ p ∈ (Finset.Icc ⌈Real.exp (K / (300 * η))⌉₊ ⌊Real.exp (40 * K / η)⌋₊).filter
                Nat.Prime,
              (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤
              C_B * (K ^ 3 / η ^ 2) * min 1 ((1 - β) / η)) := by
  obtain ⟨c₀, C_Y, hc₀_pos, hCY0, hDeuring⟩ :=
    PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.deuring_prime_dyadic_bound_rat
      heckeTate_strong_for_bombieri
  set C₁ : ℝ := max 2 (Real.exp C_Y)
  set B₁ : ℕ := ⌈(544 : ℝ)⌉₊
  set M_cheb : ℝ := max 24 (1 / c₀)
  set C_dyad : ℝ := max 160 (4 * Real.log 4 * M_cheb)
  set C₀ : ℝ := 3 * C_dyad + 2 * M_cheb
  set C_B : ℝ := 131200 * C₀ + 640000
  have hC₁_ge2 : 2 ≤ C₁ := le_max_left _ _
  have hC₁_ge1 : 1 ≤ C₁ := by linarith
  have hB₁_le : B₁ ≤ 544 := Nat.ceil_le.mpr le_rfl
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀, C_dyad, M_cheb]; positivity
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  refine ⟨C₁, B₁, C₀, C_B, hC₁_ge1, hB₁_le, hC₀_pos, hCB_pos,
    fun {q} _ χ hχ hprim hquad {β} hβ12 hβ1 hzero ↦ ?_⟩
  have hbound1 : ∀ {x y : ℝ}, C₁ * (q : ℝ) ^ B₁ ≤ y → y ≤ x →
      ∑ p ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime,
        (1 + (χ p).re) / (p : ℝ) ≤
        C₀ * min 1 (1 - β) * (Real.log (x / y) + 1) :=
    fun hy hyx ↦ bombieri_unweighted_prime_sum_aux hc₀_pos hCY0 hDeuring
      χ hχ hprim hquad hβ12 hβ1 hzero hy hyx
  exact ⟨fun hy hx ↦ hbound1 hy hx,
    fun hη hK hN0 ↦ bombieri_weighted_prime_sum_aux hC₁_ge2 hC₀_pos
      χ hquad hβ12 hβ1 hbound1 hη hK hN0⟩

/-- **Selberg quadratic-field sieve and Bombieri's prime-sum bound**: there exist absolute
constants `C₁ ≥ 1`, `B₁ ≤ 544`, `C₀ > 0`, and `C_B > 0` such that for every nonprincipal primitive
quadratic Dirichlet character `χ mod q` and every real zero `β ∈ (1 / 2, 1)` of `χ.LFunction`,
both the unweighted prime-reciprocal sum `∑_{y ≤ p ≤ x} (1 + Re(χ(p))) / p` (for
`C₁ q ^ B₁ ≤ y ≤ x`) and Bombieri's log-squared weighted sum
`∑_{N₀ ≤ p ≤ N₁} p⁻¹ (log p)² (1 + Re(χ(p)) p^{β - 1})²` (`N₀ = exp(K / (300 η)) ≥ C₁ q ^ B₁`,
`N₁ = exp(40 K / η)`) exhibit the `(1 - β)` sieve suppression factor. -/
theorem exists_bombieri_prime_sum_bounds :
    ∃ (C₁ : ℝ) (B₁ : ℕ) (C₀ C_B : ℝ),
      1 ≤ C₁ ∧ B₁ ≤ 544 ∧ 0 < C₀ ∧ 0 < C_B ∧
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
        χ ≠ 1 → χ.IsPrimitive → MulChar.IsQuadratic χ →
        ∀ {β : ℝ}, 1 / 2 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          (∀ {x y : ℝ}, C₁ * (q : ℝ) ^ B₁ ≤ y → y ≤ x →
            ∑ p ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime,
              (1 + (χ p).re) / (p : ℝ) ≤
              C₀ * min 1 (1 - β) * (Real.log (x / y) + 1)) ∧
          (∀ {η K : ℝ}, 0 < η → 1 ≤ K →
            C₁ * (q : ℝ) ^ B₁ ≤ Real.exp (K / (300 * η)) →
            ∑ p ∈ (Finset.Icc ⌈Real.exp (K / (300 * η))⌉₊ ⌊Real.exp (40 * K / η)⌋₊).filter
                Nat.Prime,
              (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤
              C_B * (K ^ 3 / η ^ 2) * min 1 ((1 - β) / η)) :=
  exists_bombieri_prime_sum_bounds_aux

/-- The absolute threshold prefactor `C₁ ≥ 1` in Bombieri's prime-sum sieve bound. -/
def bombieriThresholdConst : ℝ :=
  Classical.choose exists_bombieri_prime_sum_bounds

/-- The absolute conductor exponent `B₁ : ℕ` (`B₁ ≤ 544`) in Bombieri's prime-sum sieve bound. -/
def bombieriThresholdExp : ℕ :=
  Classical.choose (Classical.choose_spec exists_bombieri_prime_sum_bounds)

/-- The absolute constant `C₀ > 0` in Bombieri's unweighted prime-reciprocal sieve bound. -/
def bombieriPrimeSumConst : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_bombieri_prime_sum_bounds))

/-- The absolute constant `C_B > 0` in Bombieri's log-squared weighted prime-sum bound. -/
def bombieriWeightedPrimeSumConst : ℝ :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      exists_bombieri_prime_sum_bounds)))

/-- Positivity and lower bound `1 ≤ bombieriThresholdConst`. -/
theorem one_le_bombieriThresholdConst : 1 ≤ bombieriThresholdConst :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      exists_bombieri_prime_sum_bounds)))).1

/-- Upper bound `bombieriThresholdExp ≤ 544` on the conductor exponent in Bombieri's prime-sum
sieve bound. -/
theorem bombieriThresholdExp_le : bombieriThresholdExp ≤ 544 :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      exists_bombieri_prime_sum_bounds)))).2.1

/-- Non-vanishing of `bombieriThresholdConst`. -/
@[simp]
theorem bombieriThresholdConst_ne_zero : bombieriThresholdConst ≠ 0 := by
  linarith [one_le_bombieriThresholdConst]

/-- Positivity `0 < bombieriPrimeSumConst`. -/
theorem bombieriPrimeSumConst_pos : 0 < bombieriPrimeSumConst :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      exists_bombieri_prime_sum_bounds)))).2.2.1

/-- Non-vanishing of `bombieriPrimeSumConst`. -/
@[simp]
theorem bombieriPrimeSumConst_ne_zero : bombieriPrimeSumConst ≠ 0 :=
  bombieriPrimeSumConst_pos.ne'

/-- Positivity `0 < bombieriWeightedPrimeSumConst`. -/
theorem bombieriWeightedPrimeSumConst_pos : 0 < bombieriWeightedPrimeSumConst :=
  (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      exists_bombieri_prime_sum_bounds)))).2.2.2.1

/-- Non-vanishing of `bombieriWeightedPrimeSumConst`. -/
@[simp]
theorem bombieriWeightedPrimeSumConst_ne_zero : bombieriWeightedPrimeSumConst ≠ 0 :=
  bombieriWeightedPrimeSumConst_pos.ne'

/-- **Bombieri's unweighted prime-reciprocal sieve bound**: for a nonprincipal primitive quadratic
Dirichlet character `χ mod q` with real zero `β ∈ (1 / 2, 1)` of `χ.LFunction` and
`bombieriThresholdConst * q ^ bombieriThresholdExp ≤ y ≤ x`,
`∑_{y ≤ p ≤ x} (1 + Re(χ(p))) / p ≤ bombieriPrimeSumConst * min 1 (1 - β) * (log(x / y) + 1)`. -/
theorem bombieri_one_add_char_prime_sum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) (hquad : MulChar.IsQuadratic χ)
    {β : ℝ} (hβ12 : 1 / 2 < β) (hβ1 : β < 1) (hzero : χ.LFunction (β : ℂ) = 0)
    {x y : ℝ} (hy : bombieriThresholdConst * (q : ℝ) ^ bombieriThresholdExp ≤ y)
    (hyx : y ≤ x) :
    ∑ p ∈ (Finset.Icc ⌈y⌉₊ ⌊x⌋₊).filter Nat.Prime, (1 + (χ p).re) / (p : ℝ) ≤
      bombieriPrimeSumConst * min 1 (1 - β) * (Real.log (x / y) + 1) :=
  ((Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      exists_bombieri_prime_sum_bounds)))).2.2.2.2 χ hχ hprim hquad hβ12 hβ1 hzero).1 hy hyx

/-- **Bombieri's weighted prime-sum sieve bound**: for a nonprincipal primitive quadratic
Dirichlet character `χ mod q` with real zero `β ∈ (1 / 2, 1)` of `χ.LFunction`, `η > 0`, `K ≥ 1`,
and `N₀ := exp(K / (300 η)) ≥ bombieriThresholdConst * q ^ bombieriThresholdExp`,
`N₁ := exp(40 K / η)`, `∑_{N₀ ≤ p ≤ N₁} p⁻¹ (log p)² (1 + Re(χ(p)) p^{β - 1})² ≤`
`bombieriWeightedPrimeSumConst * (K³ / η²) * min 1 ((1 - β) / η)`. -/
theorem bombieri_weighted_prime_sum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) (hquad : MulChar.IsQuadratic χ)
    {β : ℝ} (hβ12 : 1 / 2 < β) (hβ1 : β < 1) (hzero : χ.LFunction (β : ℂ) = 0)
    {η K : ℝ} (hη : 0 < η) (hK : 1 ≤ K)
    (hN0 : bombieriThresholdConst * (q : ℝ) ^ bombieriThresholdExp ≤
      Real.exp (K / (300 * η))) :
    ∑ p ∈ (Finset.Icc ⌈Real.exp (K / (300 * η))⌉₊ ⌊Real.exp (40 * K / η)⌋₊).filter Nat.Prime,
      (Real.log (p : ℝ)) ^ 2 / (p : ℝ) * (1 + (χ p).re * (p : ℝ) ^ (β - 1)) ^ 2 ≤
      bombieriWeightedPrimeSumConst * (K ^ 3 / η ^ 2) * min 1 ((1 - β) / η) :=
  ((Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      exists_bombieri_prime_sum_bounds)))).2.2.2.2 χ hχ hprim hquad hβ12 hβ1 hzero).2 hη hK hN0

/-! ### 5. Base Cases and Sharpness of the Window Threshold -/

/-- **Local suppression at inert primes**: for every Dirichlet character `χ mod q`, real `β < 1`,
and prime `p` with `χ(p) = -1`, `0 < 1 + Re(χ(p)) p^{β - 1} ≤ (1 - β) log p`. -/
theorem one_add_char_rpow_pos_and_le_of_eq_neg_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : Nat.Prime p) (hχp : χ p = -1) {β : ℝ} (hβ : β < 1) :
    0 < 1 + (χ p).re * (p : ℝ) ^ (β - 1) ∧
      1 + (χ p).re * (p : ℝ) ^ (β - 1) ≤ (1 - β) * Real.log (p : ℝ) := by
  have hre : (χ p).re = -1 := by rw [hχp]; simp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hrp_lt1 : (p : ℝ) ^ (β - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  rw [hre]
  refine ⟨by linarith, ?_⟩
  have hexp := Real.add_one_le_exp (Real.log (p : ℝ) * (β - 1))
  have hrp : (p : ℝ) ^ (β - 1) = Real.exp (Real.log (p : ℝ) * (β - 1)) :=
    Real.rpow_def_of_pos hp_pos _
  linarith

/-- **Sharpness at ramified primes (`p = 2 ∣ 8`)**: for the nonprincipal primitive quadratic
character `χ₈ mod 8` (`(fundamentalDiscriminantChar 8 _).ringHomComp (Int.castRingHom ℂ)`), the
ramified prime `p = 2` satisfies `χ₈(2) = 0`, so its weighted summand equals `(log 2)² / 2 > 0`
uniformly for all `β ∈ (1 / 2, 1)`. -/
theorem ramified_prime_two_kronecker_eight_const :
    let χ₈ : DirichletCharacter ℂ 8 :=
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar 8
        TauCeti.Multiquadratic.isPrimeDiscriminant_eight.isFundamentalDiscr).ringHomComp
        (Int.castRingHom ℂ)
    χ₈.IsPrimitive ∧ MulChar.IsQuadratic χ₈ ∧ χ₈ ≠ 1 ∧
      ∀ β ∈ Set.Ioo (1 / 2 : ℝ) 1,
        (Real.log 2) ^ 2 / 2 * (1 + (χ₈ 2).re * (2 : ℝ) ^ (β - 1)) ^ 2 =
          (Real.log 2) ^ 2 / 2 := by
  intro χ₈
  have h8 : Int.IsFundamentalDiscr 8 :=
    TauCeti.Multiquadratic.isPrimeDiscriminant_eight.isFundamentalDiscr
  let ψ₈ : DirichletCharacter ℤ 8 :=
    TauCeti.Multiquadratic.fundamentalDiscriminantChar 8 h8
  have hprim8 : χ₈.IsPrimitive :=
    (isPrimitive_ringHomComp_iff ψ₈ (Int.castRingHom ℂ) Int.cast_injective).mpr
      (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantChar h8)
  have hquad8 : MulChar.IsQuadratic χ₈ := by
    intro a
    rcases TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic h8 a with
      h0 | h1 | hm1
    · exact Or.inl (by dsimp only [χ₈, ψ₈]; rw [MulChar.ringHomComp_apply, h0, map_zero])
    · exact Or.inr (Or.inl (by dsimp only [χ₈, ψ₈]; rw [MulChar.ringHomComp_apply, h1, map_one]))
    · exact Or.inr (Or.inr (by dsimp only [χ₈, ψ₈]; rw [MulChar.ringHomComp_apply, hm1, map_neg,
        map_one]))
  have hne1 : χ₈ ≠ 1 := fun h1 ↦ by
    have : (8 : ℕ) = 1 := (IsPrimitive.eq_one_iff hprim8).mp h1
    omega
  refine ⟨hprim8, hquad8, hne1, fun β _ ↦ ?_⟩
  have hχ2 : χ₈ 2 = 0 :=
    MulChar.map_nonunit χ₈ (by decide : ¬ IsUnit (2 : ZMod 8))
  rw [hχ2]
  simp

/-- **Nonprincipality sharpness (`q = 1`)**: for the principal character `χ₀ mod 1` and every
integer `n` (in particular every prime `p`), `1 + Re(χ₀(n)) = 2` (so there is no `(1 - β)`
suppression factor). -/
theorem principal_char_one_add_eq_two (n : ℕ) :
    1 + ((1 : DirichletCharacter ℂ 1) n).re = 2 := by
  have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  rw [h1]
  norm_num

end DirichletCharacter
