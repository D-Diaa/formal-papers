module

public import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Regularized Riemann Zeta and Pointed-Ray Partial-Fraction Decomposition

This module provides two analytic-combinatorial tools used in the meromorphic continuation of
height zeta functions of toric varieties:

1. **Vertical-strip bound for `RiemannZeta.zetaReg`**: pole decomposition and polynomial
   vertical-strip growth bound on `1 - δ ≤ Re(z) ≤ 2` for the canonical regularized Riemann zeta
   function `RiemannZeta.zetaReg` from `PaperLib.NumberTheory.CriticalLineMoments.MellinContour`.
2. **Farkas pointedness dichotomy and partial-fraction decomposition**: every finite set of ray
   vectors in `ℝᵐ` is either strictly pointed (lies in an open half-space) or admits a nontrivial
   convex linear dependence; iterating the positive relation expresses a product of affine linear
   denominators `(s - 1) + 2πi ⟨t, v_ρ⟩` as a nonnegative linear combination of pointed subproducts
   preserving the linear span rank.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open Filter Topology

/-! ### Part A: Vertical-Strip Bound for `RiemannZeta.zetaReg` -/

/-- Pole decomposition of the Riemann zeta function away from `z = 1`. -/
theorem riemannZeta_eq_inv_add_reg {z : ℂ} (hz : z ≠ 1) :
    riemannZeta z = (z - 1)⁻¹ + RiemannZeta.zetaReg z := by
  rw [RiemannZeta.zetaReg_of_ne_one hz]
  ring

private lemma sum_Icc_inv_eq_harmonic (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

private lemma norm_sum_cpow_le_of_strip {δ : ℝ} (hδ0 : 0 < δ) {z : ℂ} (hre : 1 - δ ≤ z.re)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ ≤ (1 + 1 / δ) * (N : ℝ) ^ (2 * δ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-z)‖ ≤ (N : ℝ) ^ δ * (n : ℝ)⁻¹ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n), Complex.neg_re]
    have hpow1 : (n : ℝ) ^ (-z.re) ≤ (n : ℝ) ^ (δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge (by linarith)
    have hpow2 : (n : ℝ) ^ (δ - 1) = (n : ℝ) ^ δ * (n : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one]
    have hpow3 : (n : ℝ) ^ δ ≤ (N : ℝ) ^ δ :=
      Real.rpow_le_rpow hn_pos.le hn_le hδ0.le
    calc
      (n : ℝ) ^ (-z.re) ≤ (n : ℝ) ^ (δ - 1) := hpow1
      _ = (n : ℝ) ^ δ * (n : ℝ)⁻¹ := hpow2
      _ ≤ (N : ℝ) ^ δ * (n : ℝ)⁻¹ := by gcongr
  have hsum1 :
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ ≤ (N : ℝ) ^ δ * (harmonic N : ℝ) := by
    calc
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-z)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) ^ δ * (n : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (N : ℝ) ^ δ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = (N : ℝ) ^ δ * (harmonic N : ℝ) := by rw [sum_Icc_inv_eq_harmonic]
  have hharm : (harmonic N : ℝ) ≤ (1 + 1 / δ) * (N : ℝ) ^ δ := by
    have h1 : (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
    have h2 : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div hN_pos.le hδ0
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN_ge hδ0.le
    calc
      (harmonic N : ℝ) ≤ 1 + (N : ℝ) ^ δ / δ := by linarith
      _ ≤ (N : ℝ) ^ δ + (N : ℝ) ^ δ / δ := by linarith
      _ = (1 + 1 / δ) * (N : ℝ) ^ δ := by ring
  have hpow_mul : (N : ℝ) ^ δ * (N : ℝ) ^ δ = (N : ℝ) ^ (2 * δ) := by
    rw [← Real.rpow_add hN_pos, two_mul]
  calc
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖
        ≤ (N : ℝ) ^ δ * (harmonic N : ℝ) := hsum1
    _ ≤ (N : ℝ) ^ δ * ((1 + 1 / δ) * (N : ℝ) ^ δ) := by gcongr
    _ = (1 + 1 / δ) * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) := by ring
    _ = (1 + 1 / δ) * (N : ℝ) ^ (2 * δ) := by rw [hpow_mul]

private lemma norm_zetaReg_le_of_large_im {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {z : ℂ} (hre1 : 1 - δ ≤ z.re) (hre2 : z.re ≤ 2) (him : 2 ≤ |z.im|) :
    ‖RiemannZeta.zetaReg z‖ ≤ (6 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) := by
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at him
    norm_num at him
  have hzre_pos : 0 < z.re := by linarith
  have hzim_ne : z.im ≠ 0 := by
    intro h
    rw [h, abs_zero] at him
    linarith
  have hzim_pos : 0 < |z.im| := by linarith
  set N : ℕ := Nat.floor |z.im| + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have him_lt_N : |z.im| < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one |z.im|
  have hN_le : (N : ℝ) ≤ 1 + |z.im| := by
    have hfl : (Nat.floor |z.im| : ℝ) ≤ |z.im| := Nat.floor_le (abs_nonneg _)
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  have hbase_ge1 : (1 : ℝ) ≤ 1 + |z.im| := by linarith
  have hN_pow_le : (N : ℝ) ^ δ ≤ (1 + |z.im|) ^ (2 * δ) := by
    calc
      (N : ℝ) ^ δ ≤ (1 + |z.im|) ^ δ := Real.rpow_le_rpow hN_pos.le hN_le hδ0.le
      _ ≤ (1 + |z.im|) ^ (2 * δ) := Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)
  have hN_pow2_le : (N : ℝ) ^ (2 * δ) ≤ (1 + |z.im|) ^ (2 * δ) :=
    Real.rpow_le_rpow hN_pos.le hN_le (by linarith)
  have h1_le_pow : (1 : ℝ) ≤ (1 + |z.im|) ^ (2 * δ) :=
    Real.one_le_rpow hbase_ge1 (by linarith)
  have hsub :
      ‖riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ ≤
        (N : ℝ) ^ (1 - z.re) / |z.im| + ‖z‖ / z.re * (N : ℝ) ^ (-z.re) :=
    RiemannZeta.norm_riemannZeta_sub_sum_le hN1 hzre_pos hzim_ne
  have hterm1 : (N : ℝ) ^ (1 - z.re) / |z.im| ≤ (1 + |z.im|) ^ (2 * δ) := by
    have hnum : (N : ℝ) ^ (1 - z.re) ≤ (N : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc
      (N : ℝ) ^ (1 - z.re) / |z.im| ≤ (N : ℝ) ^ δ / 2 := by
        gcongr
      _ ≤ (N : ℝ) ^ δ := by
        have : 0 ≤ (N : ℝ) ^ δ := by positivity
        linarith
      _ ≤ (1 + |z.im|) ^ (2 * δ) := hN_pow_le
  have hterm2 : ‖z‖ / z.re * (N : ℝ) ^ (-z.re) ≤ (8 / 3 : ℝ) * (1 + |z.im|) ^ (2 * δ) := by
    have hznorm : ‖z‖ ≤ 2 * (N : ℝ) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hzre_pos] at h1
      linarith
    have hre_lb : (3 / 4 : ℝ) ≤ z.re := by linarith
    have hpow_neg : (N : ℝ) ^ (-z.re) ≤ (N : ℝ) ^ (δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hmul_pow : (N : ℝ) * (N : ℝ) ^ (δ - 1) = (N : ℝ) ^ δ := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      ring_nf
    calc
      ‖z‖ / z.re * (N : ℝ) ^ (-z.re)
          ≤ (2 * (N : ℝ)) / (3 / 4 : ℝ) * (N : ℝ) ^ (δ - 1) := by
            gcongr
      _ = (8 / 3 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (δ - 1)) := by ring
      _ = (8 / 3 : ℝ) * (N : ℝ) ^ δ := by rw [hmul_pow]
      _ ≤ (8 / 3 : ℝ) * (1 + |z.im|) ^ (2 * δ) := by gcongr
  have hterm3 :
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ ≤ (1 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) := by
    calc
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖
          ≤ (1 + 1 / δ) * (N : ℝ) ^ (2 * δ) := norm_sum_cpow_le_of_strip hδ0 hre1 hN1
      _ ≤ (1 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) := by gcongr
  have hterm4 : ‖(1 : ℂ) / (z - 1)‖ ≤ (1 / 2 : ℝ) * (1 + |z.im|) ^ (2 * δ) := by
    have him_le : |z.im| ≤ ‖z - 1‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - 1)
    have hinv : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have htri :
      ‖RiemannZeta.zetaReg z‖ ≤
        ‖riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ +
          ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ + ‖(1 : ℂ) / (z - 1)‖ := by
    rw [RiemannZeta.zetaReg_of_ne_one hz1, ← one_div]
    have hsplit :
        riemannZeta z - 1 / (z - 1) =
          (riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) +
            (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) - 1 / (z - 1) := by ring
    rw [hsplit]
    calc
      ‖(riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) +
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) - 1 / (z - 1)‖
          ≤ ‖(riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) +
              (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))‖ + ‖(1 : ℂ) / (z - 1)‖ := norm_sub_le _ _
      _ ≤ ‖riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ +
            ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖ + ‖(1 : ℂ) / (z - 1)‖ := by
          gcongr
          exact norm_add_le _ _
  have hpow_nonneg : 0 ≤ (1 + |z.im|) ^ (2 * δ) := by positivity
  calc
    ‖RiemannZeta.zetaReg z‖
        ≤ ((1 + |z.im|) ^ (2 * δ) + (8 / 3 : ℝ) * (1 + |z.im|) ^ (2 * δ)) +
            (1 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) +
            (1 / 2 : ℝ) * (1 + |z.im|) ^ (2 * δ) := by linarith
    _ = (31 / 6 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) := by ring
    _ ≤ (6 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) := by nlinarith

/-- Polynomial vertical-strip bound for `RiemannZeta.zetaReg` on `1 - δ ≤ Re(z) ≤ 2`
(`0 < δ < 1/4`). -/
theorem exists_norm_zetaReg_le_on_strip {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 - δ ≤ z.re → z.re ≤ 2 →
      ‖RiemannZeta.zetaReg z‖ ≤ C * (1 + |z.im|) ^ (2 * δ) := by
  let K : Set ℂ :=
    Complex.equivRealProdCLM.symm '' (Set.Icc (1 - δ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨M₀, hM₀⟩ :=
    hK_compact.exists_bound_of_continuousOn
      RiemannZeta.differentiable_zetaReg.continuous.continuousOn
  refine ⟨max (max M₀ 0 + 1) (6 + 1 / δ), ?_, ?_⟩
  · have : 0 < max M₀ 0 + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  · intro z hre1 hre2
    by_cases him : |z.im| ≤ 2
    · have hzK : z ∈ K := by
        refine ⟨(z.re, z.im), ⟨⟨hre1, hre2⟩, abs_le.mp him⟩, ?_⟩
        apply Complex.ext <;> simp
      have h1 : (1 : ℝ) ≤ (1 + |z.im|) ^ (2 * δ) :=
        Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by linarith)
      have hM_nonneg : 0 ≤ max M₀ 0 + 1 := by positivity
      calc
        ‖RiemannZeta.zetaReg z‖ ≤ M₀ := hM₀ z hzK
        _ ≤ max M₀ 0 + 1 := by linarith [le_max_left M₀ 0]
        _ ≤ (max M₀ 0 + 1) * (1 + |z.im|) ^ (2 * δ) := le_mul_of_one_le_right hM_nonneg h1
        _ ≤ max (max M₀ 0 + 1) (6 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) := by
            gcongr
            exact le_max_left _ _
    · push Not at him
      calc
        ‖RiemannZeta.zetaReg z‖ ≤ (6 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) :=
          norm_zetaReg_le_of_large_im hδ0 hδ1 hre1 hre2 him.le
        _ ≤ max (max M₀ 0 + 1) (6 + 1 / δ) * (1 + |z.im|) ^ (2 * δ) := by
            gcongr
            exact le_max_right _ _

/-! ### Part B: Pointedness Dichotomy and Positive-Relation Partial-Fraction Decomposition -/

/-- A finite set of ray vectors `S` in `ℝᵐ` is strictly pointed if there exists a linear functional
`η ∈ ℝᵐ` strictly positive on every `v ρ` for `ρ ∈ S`. -/
def IsPointedRaySet {ι : Type*} {m : ℕ} (v : ι → (Fin m → ℝ)) (S : Finset ι) : Prop :=
  ∃ η : Fin m → ℝ, ∀ ρ ∈ S, 0 < ∑ j : Fin m, η j * v ρ j

/-- Definitional unfolding of `IsPointedRaySet`. -/
theorem isPointedRaySet_def {ι : Type*} {m : ℕ} (v : ι → (Fin m → ℝ)) (S : Finset ι) :
    IsPointedRaySet v S ↔ ∃ η : Fin m → ℝ, ∀ ρ ∈ S, 0 < ∑ j : Fin m, η j * v ρ j :=
  Iff.rfl

/-- The empty ray set is strictly pointed. -/
theorem isPointedRaySet_empty {ι : Type*} {m : ℕ} (v : ι → (Fin m → ℝ)) :
    IsPointedRaySet v ∅ :=
  ⟨0, by simp⟩

/-- Farkas-type dichotomy: a finite collection of ray vectors is either strictly pointed or admits
a nonnegative linear relation of total weight `1` summing to `0`. -/
theorem pointed_or_exists_pos_relation {ι : Type*} {m : ℕ}
    (v : ι → (Fin m → ℝ)) (S : Finset ι) :
    IsPointedRaySet v S ∨
      ∃ c : ι → ℝ, (∀ ρ ∈ S, 0 ≤ c ρ) ∧ (∑ ρ ∈ S, c ρ = 1) ∧ (∑ ρ ∈ S, c ρ • v ρ = 0) := by
  classical
  let K : Set (Fin m → ℝ) := convexHull ℝ (v '' (S : Set ι))
  by_cases h0 : (0 : Fin m → ℝ) ∈ K
  · right
    have hK_eq : K = convexHull ℝ ((S.image v : Finset (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
      simp [K, Finset.coe_image]
    rw [hK_eq, Finset.mem_convexHull'] at h0
    obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ := h0
    let c : ι → ℝ := fun ρ ↦ w (v ρ) / ((S.filter (fun ρ' ↦ v ρ' = v ρ)).card : ℝ)
    refine ⟨c, ?_, ?_, ?_⟩
    · intro ρ hρ
      exact div_nonneg (hw_nonneg (v ρ) (Finset.mem_image_of_mem v hρ)) (Nat.cast_nonneg _)
    · rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := S.image v)
        (fun ρ hρ ↦ Finset.mem_image_of_mem v hρ)]
      have hfib : ∀ y ∈ S.image v,
          ∑ ρ ∈ S.filter (fun ρ' ↦ v ρ' = y), c ρ = w y := by
        intro y hy
        obtain ⟨ρ₀, hρ₀S, hρ₀y⟩ := Finset.mem_image.mp hy
        have hcard_pos : 0 < (S.filter (fun ρ' ↦ v ρ' = y)).card :=
          Finset.card_pos.mpr ⟨ρ₀, Finset.mem_filter.mpr ⟨hρ₀S, hρ₀y⟩⟩
        have hcard_ne : ((S.filter (fun ρ' ↦ v ρ' = y)).card : ℝ) ≠ 0 := by positivity
        have hconst : ∀ ρ ∈ S.filter (fun ρ' ↦ v ρ' = y),
            c ρ = w y / ((S.filter (fun ρ' ↦ v ρ' = y)).card : ℝ) := by
          intro ρ hρ
          have hvy : v ρ = y := (Finset.mem_filter.mp hρ).2
          simp [c, hvy]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ hcard_ne]
      rw [Finset.sum_congr rfl hfib, hw_sum]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := S.image v)
        (fun ρ hρ ↦ Finset.mem_image_of_mem v hρ)]
      have hfib : ∀ y ∈ S.image v,
          ∑ ρ ∈ S.filter (fun ρ' ↦ v ρ' = y), c ρ • v ρ = w y • y := by
        intro y hy
        obtain ⟨ρ₀, hρ₀S, hρ₀y⟩ := Finset.mem_image.mp hy
        have hcard_pos : 0 < (S.filter (fun ρ' ↦ v ρ' = y)).card :=
          Finset.card_pos.mpr ⟨ρ₀, Finset.mem_filter.mpr ⟨hρ₀S, hρ₀y⟩⟩
        have hcard_ne : ((S.filter (fun ρ' ↦ v ρ' = y)).card : ℝ) ≠ 0 := by positivity
        have hconst : ∀ ρ ∈ S.filter (fun ρ' ↦ v ρ' = y),
            c ρ • v ρ = (w y / ((S.filter (fun ρ' ↦ v ρ' = y)).card : ℝ)) • y := by
          intro ρ hρ
          have hvy : v ρ = y := (Finset.mem_filter.mp hρ).2
          simp [c, hvy]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, mul_div_cancel₀ _ hcard_ne]
      rw [Finset.sum_congr rfl hfib, hw_comb]
  · left
    have hK_compact : IsCompact K :=
      (S.finite_toSet.image v).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f, u, hfu0, hfuK⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hK_compact.isClosed h0
    have hu_pos : 0 < u := by
      simpa [map_zero] using hfu0
    refine ⟨fun j ↦ f (Pi.single j 1), ?_⟩
    intro ρ hρ
    have hfx : f (v ρ) = ∑ j : Fin m, f (Pi.single j 1) * v ρ j := by
      have hv_decomp : v ρ = ∑ j : Fin m, v ρ j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hfx]
    exact lt_trans hu_pos (hfuK (v ρ) (subset_convexHull ℝ _ ⟨ρ, hρ, rfl⟩))

/-- The real linear span dimension of the ray vectors indexed by `S`. -/
noncomputable def raySpanFinrank {ι : Type*} {m : ℕ}
    (v : ι → (Fin m → ℝ)) (S : Finset ι) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (v '' (S : Set ι)))

/-- Definitional unfolding of `raySpanFinrank`. -/
theorem raySpanFinrank_def {ι : Type*} {m : ℕ}
    (v : ι → (Fin m → ℝ)) (S : Finset ι) :
    raySpanFinrank v S = Module.finrank ℝ (Submodule.span ℝ (v '' (S : Set ι))) := by
  rfl

/-- Erasing a ray with strictly positive coefficient in a linear dependence preserves the span
dimension. -/
theorem raySpanFinrank_erase_eq_of_pos_relation {ι : Type*} [DecidableEq ι] {m : ℕ}
    {v : ι → (Fin m → ℝ)} {S : Finset ι} {c : ι → ℝ} {ρ₀ : ι}
    (hsum : ∑ ρ ∈ S, c ρ • v ρ = 0) (hρ₀ : ρ₀ ∈ S) (hc₀ : 0 < c ρ₀) :
    raySpanFinrank v (S.erase ρ₀) = raySpanFinrank v S := by
  rw [raySpanFinrank_def, raySpanFinrank_def]
  have hspan :
      Submodule.span ℝ (v '' ((S.erase ρ₀ : Finset ι) : Set ι)) =
        Submodule.span ℝ (v '' (S : Set ι)) := by
    apply le_antisymm
    · exact Submodule.span_mono
        (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset ρ₀ S)))
    · rw [Submodule.span_le]
      rintro _ ⟨ρ, hρS, rfl⟩
      by_cases hρ : ρ = ρ₀
      · rw [hρ]
        have hsplit : c ρ₀ • v ρ₀ + ∑ ρ' ∈ S.erase ρ₀, c ρ' • v ρ' = 0 := by
          rwa [Finset.add_sum_erase S (fun ρ' ↦ c ρ' • v ρ') hρ₀]
        have hv0 : v ρ₀ = ∑ ρ' ∈ S.erase ρ₀, (-(c ρ₀)⁻¹ * c ρ') • v ρ' := by
          have h1 : c ρ₀ • v ρ₀ = -(∑ ρ' ∈ S.erase ρ₀, c ρ' • v ρ') :=
            eq_neg_of_add_eq_zero_left hsplit
          have h2 : v ρ₀ = (c ρ₀)⁻¹ • -(∑ ρ' ∈ S.erase ρ₀, c ρ' • v ρ') := by
            rw [← h1, inv_smul_smul₀ hc₀.ne']
          rw [h2, smul_neg, ← neg_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ρ' _ ↦ ?_
          rw [smul_smul]
        rw [hv0]
        refine Submodule.sum_mem _ fun ρ' hρ' ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨ρ', hρ', rfl⟩
      · exact Submodule.subset_span ⟨ρ, Finset.mem_erase.mpr ⟨hρ, hρS⟩, rfl⟩
  rw [hspan]

/-- If the full family of rays spans `ℝᵐ`, then for any subset `A` the excess `|A| - dim span(A)`
is at most `|ι| - m`. -/
theorem card_sub_raySpanFinrank_le {ι : Type*} [Fintype ι] {m : ℕ}
    {v : ι → (Fin m → ℝ)} (hv : Submodule.span ℝ (Set.range v) = ⊤) (A : Finset ι) :
    A.card - raySpanFinrank v A ≤ Fintype.card ι - m := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Fintype.linearCombination ℝ v
  have hL_range : LinearMap.range L = ⊤ := by
    rw [Fintype.range_linearCombination, hv]
  have hL_rn : m + Module.finrank ℝ (LinearMap.ker L) = Fintype.card ι := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hL_range, finrank_top, Module.finrank_fin_fun, Module.finrank_pi] at h
    exact h
  let extA : (A → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x ρ ↦ if h : ρ ∈ A then x ⟨ρ, h⟩ else 0
      map_add' := fun x y ↦ by
        ext ρ
        by_cases h : ρ ∈ A <;> simp [h]
      map_smul' := fun r x ↦ by
        ext ρ
        by_cases h : ρ ∈ A <;> simp [h] }
  have hextA_inj : Function.Injective extA := by
    intro x y hxy
    ext ⟨ρ, hρ⟩
    have := congr_fun hxy ρ
    simpa [extA, hρ] using this
  let LA : (A → ℝ) →ₗ[ℝ] (Fin m → ℝ) := L.comp extA
  have hLA_range : LinearMap.range LA = Submodule.span ℝ (v '' (A : Set ι)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change ∑ ρ : ι, extA x ρ • v ρ ∈ Submodule.span ℝ (v '' (A : Set ι))
      refine Submodule.sum_mem _ fun ρ _ ↦ ?_
      by_cases hρ : ρ ∈ A
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ, hρ, rfl⟩)
      · simp [extA, hρ]
    · rw [Submodule.span_le]
      rintro _ ⟨ρ, hρ, rfl⟩
      have hρA : ρ ∈ A := Finset.mem_coe.mp hρ
      refine ⟨Pi.single ⟨ρ, hρA⟩ (1 : ℝ), ?_⟩
      change ∑ ρ' : ι, extA (Pi.single ⟨ρ, hρA⟩ 1) ρ' • v ρ' = v ρ
      rw [Finset.sum_eq_single ρ]
      · simp [extA, hρA]
      · intro ρ' _ hne
        by_cases hρ' : ρ' ∈ A
        · have hsub : (⟨ρ', hρ'⟩ : A) ≠ ⟨ρ, hρA⟩ := fun h ↦ hne (congr_arg Subtype.val h)
          simp [extA, hρ', Pi.single_eq_of_ne hsub]
        · simp [extA, hρ']
      · intro h; exact absurd (Finset.mem_univ ρ) h
  have hLA_rn : raySpanFinrank v A + Module.finrank ℝ (LinearMap.ker LA) = A.card := by
    have h := LinearMap.finrank_range_add_finrank_ker LA
    rw [hLA_range, ← raySpanFinrank_def, Module.finrank_pi, Fintype.card_coe] at h
    exact h
  let kerMap : LinearMap.ker LA →ₗ[ℝ] LinearMap.ker L :=
    extA.restrict (p := LinearMap.ker LA) (q := LinearMap.ker L) fun x hx ↦ by
      simpa [LinearMap.mem_ker, LA] using hx
  have hker_inj : Function.Injective kerMap := by
    intro x y hxy
    apply Subtype.ext
    exact hextA_inj (congr_arg Subtype.val hxy)
  have hker_le : Module.finrank ℝ (LinearMap.ker LA) ≤ Module.finrank ℝ (LinearMap.ker L) :=
    LinearMap.finrank_le_finrank_of_injective hker_inj
  omega

private lemma sum_weighted_affine_eq {ι : Type*} {m : ℕ}
    {v : ι → (Fin m → ℝ)} {A : Finset ι} {c : ι → ℝ}
    (hc1 : ∑ ρ ∈ A, c ρ = 1) (hcv : ∑ ρ ∈ A, c ρ • v ρ = 0)
    (s : ℂ) (t : Fin m → ℂ) :
    ∑ ρ ∈ A, (c ρ : ℂ) *
        ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I * (∑ j : Fin m, t j * (v ρ j : ℂ))) =
      s - 1 := by
  have h1 :
      ∑ ρ ∈ A, (c ρ : ℂ) *
          ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I * (∑ j : Fin m, t j * (v ρ j : ℂ))) =
        (∑ ρ ∈ A, (c ρ : ℂ)) * (s - 1) +
          2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin m, t j * (∑ ρ ∈ A, (c ρ : ℂ) * (v ρ j : ℂ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    calc
      ∑ ρ ∈ A, (c ρ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, t j * (v ρ j : ℂ))
          = ∑ ρ ∈ A, 2 * (Real.pi : ℂ) * Complex.I *
              ∑ j : Fin m, t j * ((c ρ : ℂ) * (v ρ j : ℂ)) := by
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            ∑ ρ ∈ A, ∑ j : Fin m, t j * ((c ρ : ℂ) * (v ρ j : ℂ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin m, t j * ∑ ρ ∈ A, (c ρ : ℂ) * (v ρ j : ℂ) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
  rw [h1]
  have hsum_c : (∑ ρ ∈ A, (c ρ : ℂ)) = 1 := by
    exact_mod_cast hc1
  have hsum_v : ∀ j : Fin m, ∑ ρ ∈ A, (c ρ : ℂ) * (v ρ j : ℂ) = 0 := by
    intro j
    have hj : ∑ ρ ∈ A, c ρ * v ρ j = 0 := by
      have h := congr_fun hcv j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    exact_mod_cast hj
  simp [hsum_c, hsum_v]

/-- Partial-fraction decomposition into strictly pointed subproducts: every product of affine
linear factors `((s - 1) + 2πi ⟨t, v_ρ⟩)⁻¹` over `A` expands as a nonnegative linear combination
of pointed subproducts `S ⊆ A` having the same linear span dimension as `A`. -/
theorem exists_pointed_partial_fraction {ι : Type*} {m : ℕ}
    (v : ι → (Fin m → ℝ)) (A : Finset ι) :
    ∃ α : Finset ι → ℝ,
      (∀ S, α S ≠ 0 → S ⊆ A ∧ IsPointedRaySet v S ∧ raySpanFinrank v S = raySpanFinrank v A) ∧
      (∀ S, 0 ≤ α S) ∧
      ∀ (s : ℂ), s ≠ 1 → ∀ (t : Fin m → ℂ),
        (∀ ρ ∈ A,
          (s - 1) + 2 * (Real.pi : ℂ) * Complex.I * (∑ j : Fin m, t j * (v ρ j : ℂ)) ≠ 0) →
        (∏ ρ ∈ A, ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
            (∑ j : Fin m, t j * (v ρ j : ℂ)))⁻¹) =
          ∑ S ∈ A.powerset, (α S : ℂ) * (s - 1) ^ (-(A.card - S.card : ℤ)) *
            ∏ ρ ∈ S, ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
              (∑ j : Fin m, t j * (v ρ j : ℂ)))⁻¹ := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : IsPointedRaySet v A
    · refine ⟨fun S ↦ if S = A then 1 else 0, ?_, ?_, ?_⟩
      · intro S hS
        have hSA : S = A := by
          by_contra hne
          simp [hne] at hS
        subst hSA
        exact ⟨Finset.Subset.rfl, hA, rfl⟩
      · intro S
        dsimp only
        split_ifs <;> norm_num
      · intro s _ t _
        rw [Finset.sum_eq_single A]
        · simp [← hcard]
        · intro S _ hSA
          simp [hSA]
        · intro h
          exact absurd (Finset.mem_powerset_self A) h
    · rcases pointed_or_exists_pos_relation v A with hpt | ⟨c, hc_nonneg, hc1, hcv⟩
      · exact absurd hpt hA
      · have hsub_ih : ∀ ρ₀ : ι, ρ₀ ∈ A → 0 < c ρ₀ →
            ∃ β : Finset ι → ℝ,
              (∀ S, β S ≠ 0 →
                S ⊆ A.erase ρ₀ ∧ IsPointedRaySet v S ∧
                  raySpanFinrank v S = raySpanFinrank v (A.erase ρ₀)) ∧
              (∀ S, 0 ≤ β S) ∧
              ∀ (s : ℂ), s ≠ 1 → ∀ (t : Fin m → ℂ),
                (∀ ρ ∈ A.erase ρ₀,
                  (s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
                    (∑ j : Fin m, t j * (v ρ j : ℂ)) ≠ 0) →
                (∏ ρ ∈ A.erase ρ₀, ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
                    (∑ j : Fin m, t j * (v ρ j : ℂ)))⁻¹) =
                  ∑ S ∈ (A.erase ρ₀).powerset,
                    (β S : ℂ) * (s - 1) ^ (-((A.erase ρ₀).card - S.card : ℤ)) *
                      ∏ ρ ∈ S, ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
                        (∑ j : Fin m, t j * (v ρ j : ℂ)))⁻¹ := by
          intro ρ₀ hρ₀ _
          have hlt : (A.erase ρ₀).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hρ₀
          exact ih (A.erase ρ₀).card hlt (A.erase ρ₀) rfl
        let β : ι → Finset ι → ℝ := fun ρ₀ ↦
          if h : ρ₀ ∈ A ∧ 0 < c ρ₀ then Classical.choose (hsub_ih ρ₀ h.1 h.2) else 0
        have hβ_spec : ∀ ρ₀ (h : ρ₀ ∈ A ∧ 0 < c ρ₀),
            (∀ S, β ρ₀ S ≠ 0 →
              S ⊆ A.erase ρ₀ ∧ IsPointedRaySet v S ∧
                raySpanFinrank v S = raySpanFinrank v (A.erase ρ₀)) ∧
            (∀ S, 0 ≤ β ρ₀ S) ∧
            ∀ (s : ℂ), s ≠ 1 → ∀ (t : Fin m → ℂ),
              (∀ ρ ∈ A.erase ρ₀,
                (s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
                  (∑ j : Fin m, t j * (v ρ j : ℂ)) ≠ 0) →
              (∏ ρ ∈ A.erase ρ₀, ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
                  (∑ j : Fin m, t j * (v ρ j : ℂ)))⁻¹) =
                ∑ S ∈ (A.erase ρ₀).powerset,
                  (β ρ₀ S : ℂ) * (s - 1) ^ (-((A.erase ρ₀).card - S.card : ℤ)) *
                    ∏ ρ ∈ S, ((s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
                      (∑ j : Fin m, t j * (v ρ j : ℂ)))⁻¹ := by
          intro ρ₀ h
          have hβ_eq : β ρ₀ = Classical.choose (hsub_ih ρ₀ h.1 h.2) := by
            dsimp only [β]
            split_ifs
            rfl
          rw [hβ_eq]
          exact Classical.choose_spec (hsub_ih ρ₀ h.1 h.2)
        have hβ_nonneg : ∀ ρ₀ S, 0 ≤ β ρ₀ S := by
          intro ρ₀ S
          by_cases h : ρ₀ ∈ A ∧ 0 < c ρ₀
          · exact (hβ_spec ρ₀ h).2.1 S
          · simp [β, h]
        refine ⟨fun S ↦ ∑ ρ₀ ∈ A, c ρ₀ * β ρ₀ S, ?_, ?_, ?_⟩
        · intro S hS
          obtain ⟨ρ₀, hρ₀A, hterm_ne⟩ : ∃ ρ₀ ∈ A, c ρ₀ * β ρ₀ S ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hS (Finset.sum_eq_zero hall)
          have hc_pos : 0 < c ρ₀ :=
            lt_of_le_of_ne (hc_nonneg ρ₀ hρ₀A) (Ne.symm (left_ne_zero_of_mul hterm_ne))
          have hβ_ne : β ρ₀ S ≠ 0 := right_ne_zero_of_mul hterm_ne
          obtain ⟨hsub, hpt, hrank⟩ := (hβ_spec ρ₀ ⟨hρ₀A, hc_pos⟩).1 S hβ_ne
          refine ⟨hsub.trans (Finset.erase_subset ρ₀ A), hpt, ?_⟩
          rw [hrank, raySpanFinrank_erase_eq_of_pos_relation hcv hρ₀A hc_pos]
        · intro S
          exact Finset.sum_nonneg fun ρ₀ hρ₀ ↦ mul_nonneg (hc_nonneg ρ₀ hρ₀) (hβ_nonneg ρ₀ S)
        · intro s hs t hL
          let L : ι → ℂ := fun ρ ↦
            (s - 1) + 2 * (Real.pi : ℂ) * Complex.I * (∑ j : Fin m, t j * (v ρ j : ℂ))
          have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
          have hlin : ∑ ρ₀ ∈ A, (c ρ₀ : ℂ) * L ρ₀ = s - 1 :=
            sum_weighted_affine_eq hc1 hcv s t
          have hstep1 :
              (∏ ρ ∈ A, (L ρ)⁻¹) =
                (s - 1)⁻¹ * ∑ ρ₀ ∈ A, (c ρ₀ : ℂ) * ∏ ρ ∈ A.erase ρ₀, (L ρ)⁻¹ := by
            calc
              (∏ ρ ∈ A, (L ρ)⁻¹)
                  = (s - 1)⁻¹ * (s - 1) * ∏ ρ ∈ A, (L ρ)⁻¹ := by
                    rw [inv_mul_cancel₀ hs1, one_mul]
              _ = (s - 1)⁻¹ * ((∑ ρ₀ ∈ A, (c ρ₀ : ℂ) * L ρ₀) * ∏ ρ ∈ A, (L ρ)⁻¹) := by
                    rw [hlin, mul_assoc]
              _ = (s - 1)⁻¹ * ∑ ρ₀ ∈ A, (c ρ₀ : ℂ) * ∏ ρ ∈ A.erase ρ₀, (L ρ)⁻¹ := by
                    congr 1
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun ρ₀ hρ₀ ↦ ?_
                    rw [← Finset.mul_prod_erase A (fun ρ ↦ (L ρ)⁻¹) hρ₀]
                    have hne : L ρ₀ ≠ 0 := hL ρ₀ hρ₀
                    calc
                      (c ρ₀ : ℂ) * L ρ₀ * ((L ρ₀)⁻¹ * ∏ ρ ∈ A.erase ρ₀, (L ρ)⁻¹)
                          = (c ρ₀ : ℂ) * (L ρ₀ * (L ρ₀)⁻¹) * ∏ ρ ∈ A.erase ρ₀, (L ρ)⁻¹ := by ring
                      _ = (c ρ₀ : ℂ) * ∏ ρ ∈ A.erase ρ₀, (L ρ)⁻¹ := by
                            rw [mul_inv_cancel₀ hne, mul_one]
          have hstep2 :
              ∀ ρ₀ ∈ A,
                (s - 1)⁻¹ * ((c ρ₀ : ℂ) * ∏ ρ ∈ A.erase ρ₀, (L ρ)⁻¹) =
                  ∑ S ∈ A.powerset,
                    ((c ρ₀ : ℂ) * (β ρ₀ S : ℂ)) * (s - 1) ^ (-(A.card - S.card : ℤ)) *
                      ∏ ρ ∈ S, (L ρ)⁻¹ := by
            intro ρ₀ hρ₀A
            by_cases hc0 : c ρ₀ = 0
            · simp [hc0]
            · have hc_pos : 0 < c ρ₀ :=
                lt_of_le_of_ne (hc_nonneg ρ₀ hρ₀A) (Ne.symm hc0)
              have hih_eq := (hβ_spec ρ₀ ⟨hρ₀A, hc_pos⟩).2.2 s hs t
                (fun ρ hρ ↦ hL ρ (Finset.mem_of_mem_erase hρ))
              rw [hih_eq, Finset.mul_sum, Finset.mul_sum]
              have hcard_erase : ((A.erase ρ₀).card : ℤ) + 1 = (A.card : ℤ) := by
                have := Finset.card_erase_add_one hρ₀A
                exact_mod_cast this
              have hsum_eq :
                  ∑ S ∈ (A.erase ρ₀).powerset,
                      (s - 1)⁻¹ * ((c ρ₀ : ℂ) * ((β ρ₀ S : ℂ) *
                        (s - 1) ^ (-((A.erase ρ₀).card - S.card : ℤ)) *
                          ∏ ρ ∈ S, (L ρ)⁻¹)) =
                    ∑ S ∈ (A.erase ρ₀).powerset,
                      ((c ρ₀ : ℂ) * (β ρ₀ S : ℂ)) * (s - 1) ^ (-(A.card - S.card : ℤ)) *
                        ∏ ρ ∈ S, (L ρ)⁻¹ := by
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                have hexp :
                    (s - 1)⁻¹ * (s - 1) ^ (-((A.erase ρ₀).card - S.card : ℤ)) =
                      (s - 1) ^ (-(A.card - S.card : ℤ)) := by
                  rw [← zpow_neg_one (s - 1), ← zpow_add₀ hs1]
                  congr 1
                  omega
                calc
                  (s - 1)⁻¹ * ((c ρ₀ : ℂ) * ((β ρ₀ S : ℂ) *
                      (s - 1) ^ (-((A.erase ρ₀).card - S.card : ℤ)) * ∏ ρ ∈ S, (L ρ)⁻¹))
                      = ((c ρ₀ : ℂ) * (β ρ₀ S : ℂ)) *
                          ((s - 1)⁻¹ * (s - 1) ^ (-((A.erase ρ₀).card - S.card : ℤ))) *
                          ∏ ρ ∈ S, (L ρ)⁻¹ := by ring
                  _ = ((c ρ₀ : ℂ) * (β ρ₀ S : ℂ)) *
                        (s - 1) ^ (-(A.card - S.card : ℤ)) * ∏ ρ ∈ S, (L ρ)⁻¹ := by
                      rw [hexp]
              rw [hsum_eq]
              refine Finset.sum_subset (Finset.powerset_mono.mpr (Finset.erase_subset ρ₀ A)) ?_
              intro S _ hSnot
              have hβ0 : β ρ₀ S = 0 := by
                by_contra hne
                have hsub := ((hβ_spec ρ₀ ⟨hρ₀A, hc_pos⟩).1 S hne).1
                exact hSnot (Finset.mem_powerset.mpr hsub)
              simp [hβ0]
          rw [← hcard]
          calc
            (∏ ρ ∈ A, (L ρ)⁻¹)
                = ∑ ρ₀ ∈ A, (s - 1)⁻¹ * ((c ρ₀ : ℂ) * ∏ ρ ∈ A.erase ρ₀, (L ρ)⁻¹) := by
                  rw [hstep1, Finset.mul_sum]
            _ = ∑ ρ₀ ∈ A, ∑ S ∈ A.powerset,
                  ((c ρ₀ : ℂ) * (β ρ₀ S : ℂ)) * (s - 1) ^ (-(A.card - S.card : ℤ)) *
                    ∏ ρ ∈ S, (L ρ)⁻¹ := Finset.sum_congr rfl hstep2
            _ = ∑ S ∈ A.powerset, ∑ ρ₀ ∈ A,
                  ((c ρ₀ : ℂ) * (β ρ₀ S : ℂ)) * (s - 1) ^ (-(A.card - S.card : ℤ)) *
                    ∏ ρ ∈ S, (L ρ)⁻¹ := Finset.sum_comm
            _ = ∑ S ∈ A.powerset,
                  ((∑ ρ₀ ∈ A, c ρ₀ * β ρ₀ S : ℝ) : ℂ) * (s - 1) ^ (-(A.card - S.card : ℤ)) *
                    ∏ ρ ∈ S, (L ρ)⁻¹ := by
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                simp_rw [← Finset.sum_mul]
                push_cast
                rfl

end PaperLib.AlgebraicGeometry.Toric
