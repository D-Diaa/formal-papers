/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Near-Steinberg Geometry, Ghost Multiplicity Tents, and Finite Convex Hulls

This module establishes unconditional structural lemmas for Bergdall–Pollack–Liu–Truong–Xiao–Zhao
ghost polynomials, classical rank progressions, `ℂ_[p]` rational-valuation roots, and abstract
valuation-profile near-Steinberg intervals under standard Lean axioms:

1. **Ghost coefficient norm bounds and weight-difference valuations**
   (`PaperLib.ModularForm.GhostSeries.norm_eval₂_ghostCoeffPoly_le`,
   `PaperLib.ModularForm.GhostSeries.padicNormAddVal_weight_sub_eq_factorization`).
2. **Rank monotonicity, multiplicity second differences, and tent linearity**
   (`PaperLib.ModularForm.GhostSeries.newClassicalRank_nonneg`,
   `PaperLib.ModularForm.GhostSeries.unramifiedClassicalRank_eq_imp_natAbs_lt`,
   `PaperLib.ModularForm.GhostSeries.iwahori_sub_unramified_strictMono`,
   `PaperLib.ModularForm.GhostSeries.lt_unramifiedClassicalRank_of_supportBound_le`,
   `PaperLib.ModularForm.GhostSeries.ghostExp_secondDiff_eq`,
   `PaperLib.ModularForm.GhostSeries.ghostExp_chord_lt_imp`,
   `PaperLib.ModularForm.GhostSeries.ghostExp_affine_of_disjoint_centers`).
3. **Rational valuation witnesses in `ℂ_[p]` and valuation-profile near-Steinberg intervals**
   (`PaperLib.ModularForm.GhostSeries.exists_padicComplex_addValuation_eq`,
   `PaperLib.ModularForm.GhostSeries.valNearSteinbergRadius`,
   `PaperLib.ModularForm.GhostSeries.valNearSteinbergInterval`,
   `PaperLib.ModularForm.GhostSeries.exists_not_mem_valNearSteinberg_ge`,
   `PaperLib.ModularForm.GhostSeries.isGhostPolygonVertex_of_finite_hull`).

## Main definitions

* `PaperLib.ModularForm.GhostSeries.valNearSteinbergRadius`: near-Steinberg radius attached to an
  abstract real valuation profile `val : ℕ → ℝ`.
* `PaperLib.ModularForm.GhostSeries.valNearSteinbergInterval`: open real near-Steinberg interval
  attached to an abstract real valuation profile `val : ℕ → ℝ`.

## Main results

* `PaperLib.ModularForm.GhostSeries.norm_eval₂_ghostCoeffPoly_le`,
  `PaperLib.ModularForm.GhostSeries.padicNormAddVal_weight_sub_eq_factorization`.
* `PaperLib.ModularForm.GhostSeries.newClassicalRank_nonneg`,
  `PaperLib.ModularForm.GhostSeries.unramifiedClassicalRank_eq_imp_natAbs_lt`,
  `PaperLib.ModularForm.GhostSeries.iwahori_sub_unramified_strictMono`,
  `PaperLib.ModularForm.GhostSeries.ghostExp_secondDiff_eq`,
  `PaperLib.ModularForm.GhostSeries.ghostExp_chord_lt_imp`,
  `PaperLib.ModularForm.GhostSeries.ghostExp_affine_of_disjoint_centers`.
* `PaperLib.ModularForm.GhostSeries.exists_padicComplex_addValuation_eq`,
  `PaperLib.ModularForm.GhostSeries.exists_not_mem_valNearSteinberg_ge`,
  `PaperLib.ModularForm.GhostSeries.isGhostPolygonVertex_of_finite_hull`.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Section 5.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

/-! ### 1. Ghost coefficient norm bounds and weight-difference valuations -/

/-- General ultrametric norm upper bound for `ghostCoeffPoly p a s n` evaluated at any `w : A`. -/
theorem norm_eval₂_ghostCoeffPoly_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s n : ℕ)
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [NormOneClass A]
    [IsUltrametricDist A] (w : A) :
    ‖Polynomial.eval₂ ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])) w
        (ghostCoeffPoly p a s n)‖ ≤
      (max ‖w‖ ((p : ℝ)⁻¹)) ^ (ghostCoeffPoly p a s n).natDegree := by
  set ρ : ℝ := max ‖w‖ ((p : ℝ)⁻¹)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (inv_pos.mpr hp_pos) (le_max_right _ _)
  let ι : ℤ_[p] →+* A := (algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])
  rw [natDegree_ghostCoeffPoly, ghostCoeffPoly_eq]
  let φ := Polynomial.eval₂RingHom ι w
  change ‖φ _‖ ≤ _
  rw [map_prod]
  have hprod_bound : ∀ S : Finset ℕ,
      ‖∏ kb ∈ S, φ ((Polynomial.X -
          Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
            ghostExp p a s n kb)‖ ≤
        ρ ^ (∑ kb ∈ S, ghostExp p a s n kb) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hkS ihS =>
      rw [Finset.prod_insert hkS, Finset.sum_insert hkS, pow_add]
      have hk_le : ‖φ ((Polynomial.X -
          Polynomial.C (weightPoint p (ghostWeight p a s k : ℤ))) ^
            ghostExp p a s n k)‖ ≤ ρ ^ ghostExp p a s n k := by
        dsimp [φ]
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        have hbase : ‖w - ι (weightPoint p (ghostWeight p a s k : ℤ))‖ ≤ ρ := by
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_left _ _) ?_)
          rw [norm_neg]
          dsimp [ι]
          rw [norm_algebraMap']
          exact (norm_weightPoint_le hp2 _).trans (le_max_right _ _)
        exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hbase _)
      exact (norm_mul_le _ _).trans
        (mul_le_mul hk_le ihS (norm_nonneg _) (pow_nonneg hρ_pos.le _))
  exact hprod_bound _

/-- When `‖w‖ ≤ p⁻¹`, `‖g_n(w)‖ ≤ p ^ (-deg g_n)`. -/
theorem norm_eval₂_ghostCoeffPoly_le_inv_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s n : ℕ)
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [NormOneClass A]
    [IsUltrametricDist A] {w : A} (hw : ‖w‖ ≤ (p : ℝ)⁻¹) :
    ‖Polynomial.eval₂ ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])) w
        (ghostCoeffPoly p a s n)‖ ≤
      ((p : ℝ)⁻¹) ^ (ghostCoeffPoly p a s n).natDegree := by
  simpa [max_eq_right hw] using norm_eval₂_ghostCoeffPoly_le hp2 a s n w

/-- Non-emptiness / non-vanishing weight difference for distinct `k₁ ≠ k₂`. -/
theorem ghostWeight_point_sub_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s : ℕ)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
      ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
  intro h0
  have hw_eq := weightPoint_injective hp2 (PadicInt.coe_inj.mp (sub_eq_zero.mp h0))
  rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
  have hmul : ((p - 1 : ℕ) : ℤ) * (k₁ : ℤ) = ((p - 1 : ℕ) : ℤ) * (k₂ : ℤ) := by
    push_cast at hw_eq ⊢; linarith
  have hp1_ne : ((p - 1 : ℕ) : ℤ) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact hne (Int.ofNat.inj (mul_left_cancel₀ hp1_ne hmul))

/-- Exact `p`-adic valuation formula `v_p(w_{k₁} - w_{k₂}) = v_p(k₁ - k₂) + 1`. -/
theorem padicNormAddVal_weight_sub_eq_factorization {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (hp2 : p ≠ 2) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    (padicNormAddVal p ℚ_[p]
      (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
      (((Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))).factorization p + 1 : ℕ) : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp2_lt : 2 < p := lt_of_le_of_ne hp_prime.two_le hp2.symm
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  set diff_nat : ℕ := Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))
  have hdiff_pos : 1 ≤ diff_nat := Int.natAbs_pos.mpr (by omega)
  set v : ℕ := diff_nat.factorization p
  have hw_norm :
      ‖((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])‖ =
        (p : ℝ) ^ (- ((v + 1 : ℕ) : ℤ)) := by
    rw [norm_weightPoint_sub_eq hp2]
    have hgw_sub : (ghostWeight p a s k₁ : ℤ) - (ghostWeight p a s k₂ : ℤ) =
        ((p - 1 : ℕ) : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) := by
      rw [ghostWeight_eq, ghostWeight_eq]; push_cast; ring
    have hp1_unit : ‖(((p - 1 : ℕ) : ℤ) : ℚ_[p])‖ = 1 := by
      have hndvd : ¬ (p ∣ (p - 1)) := fun hdvd ↦ by
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hne_qp : ((p - 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Int.cast_natCast, Padic.norm_eq_zpow_neg_valuation hne_qp, Padic.valuation_natCast,
        ← Nat.factorization_def _ hp_prime, Nat.factorization_eq_zero_of_not_dvd hndvd]
      simp
    have hdiff_norm : ‖(((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℚ_[p])‖ = (p : ℝ) ^ (- (v : ℤ)) := by
      have habs_norm : ‖(((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℚ_[p])‖ = ‖(diff_nat : ℚ_[p])‖ := by
        rcases Int.natAbs_eq ((k₁ : ℤ) - (k₂ : ℤ)) with heq | heq
        · have heq' : (k₁ : ℤ) - (k₂ : ℤ) = (diff_nat : ℤ) := heq
          rw [heq', Int.cast_natCast]
        · have heq' : (k₁ : ℤ) - (k₂ : ℤ) = - (diff_nat : ℤ) := heq
          rw [heq', Int.cast_neg, norm_neg, Int.cast_natCast]
      have hdn_ne : (diff_nat : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [habs_norm, Padic.norm_eq_zpow_neg_valuation hdn_ne, Padic.valuation_natCast,
        ← Nat.factorization_def _ hp_prime]
    rw [hgw_sub, Int.cast_mul, norm_mul, hp1_unit, one_mul, hdiff_norm, ← zpow_neg_one,
      ← zpow_add₀ hp_pos_r.ne']
    congr 1; push_cast; ring
  have hw_sub_ne :
      ((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    ghostWeight_point_sub_ne_zero hp2 a s hne
  rw [padicNormAddVal_apply_of_ne_zero hw_sub_ne, WithTop.untop₀_coe, hw_norm, Real.log_zpow]
  push_cast
  field_simp [hlogp.ne']

/-! ### 2. Rank monotonicity, multiplicity second differences, and tent linearity -/

theorem deltaShift_bounds {p : ℕ} (a s : ℕ) (hp : 2 < p) (hs : s < p - 1) :
    0 ≤ deltaShift p a s ∧ deltaShift p a s ≤ 1 := by
  have hu_lt := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
  rw [deltaShift_eq]
  refine ⟨Int.ediv_nonneg (by positivity) (by omega), ?_⟩
  have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
    Int.ediv_lt_of_lt_mul (by omega) (by omega)
  omega

theorem unramifiedClassicalRank_nonneg_of_lt {p : ℕ} (a : ℕ) {s : ℕ} (hp : 2 < p)
    (hs : s < p - 1) (k : ℕ) : 0 ≤ unramifiedClassicalRank p a s k := by
  have hu_lt := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
  have hd1 := (deltaShift_bounds a s hp hs).2
  have ht1 : urShift1 p a s ≤ (p : ℤ) + 1 := by rw [urShift1_eq]; split_ifs <;> omega
  have ht2 : urShift2 p a s ≤ (p : ℤ) + 1 := by rw [urShift2_eq]; split_ifs <;> omega
  rw [unramifiedClassicalRank_eq]
  have h1 : -1 ≤ ((k : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  have h2 : -1 ≤ ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  omega

/-- For `p ≥ 5`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and all `k : ℕ`, `0 ≤ newClassicalRank p a s k`. -/
theorem newClassicalRank_nonneg {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k : ℕ) : 0 ≤ newClassicalRank p a s k := by
  have hp2 : 2 < p := by omega
  have hu_lt := modSubOne_lt hp2 ((a : ℤ) + (s : ℤ))
  obtain ⟨hd0, hd1⟩ := deltaShift_bounds a s hp2 hs
  rw [newClassicalRank_eq]
  rcases le_or_gt 3 k with hk3 | hk_lt
  · have hub := (unramifiedClassicalRank_bounds_and_diff hp ha1 ha2 hs k 0).2.1
    have hmul : ((p : ℝ) + 1) * (unramifiedClassicalRank p a s k : ℝ) ≤
        2 * (k : ℝ) + 2 * ((p : ℝ) + 1) := by
      have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have hmul_le' := mul_le_mul_of_nonneg_left hub hp1.le
      rw [mul_add, mul_div_cancel₀ _ hp1.ne'] at hmul_le'
      linarith
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hd_r : (deltaShift p a s : ℝ) ≤ 1 := by exact_mod_cast hd1
    have hprod : 0 ≤ ((p : ℝ) - 5) * (k : ℝ) := mul_nonneg (by linarith) (by linarith)
    have hur_r : (unramifiedClassicalRank p a s k : ℝ) ≤ (k : ℝ) + 1 - (deltaShift p a s : ℝ) := by
      nlinarith
    have hur_z : ((unramifiedClassicalRank p a s k : ℤ) : ℝ) ≤
        (((k : ℤ) + 1 - deltaShift p a s : ℤ) : ℝ) := by
      push_cast; exact hur_r
    have : unramifiedClassicalRank p a s k ≤ (k : ℤ) + 1 - deltaShift p a s := by
      exact_mod_cast hur_z
    omega
  · have hed_neg_one : ∀ z : ℤ, -((p : ℤ) + 1) ≤ z → z < 0 → z / ((p : ℤ) + 1) = -1 := by
      intro z hz1 hz2
      have hrew : z = (z + ((p : ℤ) + 1)) + (-1) * ((p : ℤ) + 1) := by ring
      rw [hrew, Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hed_le_zero : ∀ z : ℤ, z < (p : ℤ) + 1 → z / ((p : ℤ) + 1) ≤ 0 := by
      intro z hz
      have hlt_mul : z < 1 * ((p : ℤ) + 1) := by omega
      have hdiv := Int.ediv_lt_of_lt_mul (by omega : (0 : ℤ) < (p : ℤ) + 1) hlt_mul
      omega
    by_cases hlt : a + s < p - 1
    · have hu_nat : modSubOne p ((a : ℤ) + (s : ℤ)) = a + s := by
        simpa [Nat.cast_add] using modSubOne_natCast_of_lt (p := p) hlt
      have hu_eq : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) = (a : ℤ) + (s : ℤ) := by
        exact_mod_cast hu_nat
      rw [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq]
      simp only [hlt, ↓reduceIte]
      have hd_eq : deltaShift p a s = ((a : ℤ) + 2 * (s : ℤ)) / ((p : ℤ) - 1) := by
        rw [deltaShift_eq, hu_eq]; ring_nf
      rcases (by omega : deltaShift p a s = 0 ∨ deltaShift p a s = 1) with hd_val | hd_val
      · have hq2 : ((k : ℤ) - ((a : ℤ) + (s : ℤ) + deltaShift p a s + 2)) / ((p : ℤ) + 1) = -1 :=
          hed_neg_one _ (by omega) (by omega)
        have hq1 : ((k : ℤ) - ((s : ℤ) + deltaShift p a s)) / ((p : ℤ) + 1) ≤ 0 :=
          hed_le_zero _ (by omega)
        omega
      · have hmul_le : 1 * ((p : ℤ) - 1) ≤ (a : ℤ) + 2 * (s : ℤ) := by
          have hm := Int.emod_add_mul_ediv ((a : ℤ) + 2 * (s : ℤ)) ((p : ℤ) - 1)
          have hnn := Int.emod_nonneg ((a : ℤ) + 2 * (s : ℤ)) (by omega : ((p : ℤ) - 1) ≠ 0)
          rw [← hd_eq, hd_val] at hm
          omega
        have hs2 : 2 ≤ s := by omega
        have hq1 : ((k : ℤ) - ((s : ℤ) + deltaShift p a s)) / ((p : ℤ) + 1) = -1 :=
          hed_neg_one _ (by omega) (by omega)
        have hq2 : ((k : ℤ) - ((a : ℤ) + (s : ℤ) + deltaShift p a s + 2)) / ((p : ℤ) + 1) = -1 :=
          hed_neg_one _ (by omega) (by omega)
        omega
    · have hge : p - 1 ≤ a + s := le_of_not_gt hlt
      have hs3 : 3 ≤ s := by omega
      rw [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq]
      simp only [hlt, ↓reduceIte]
      have hq2 : ((k : ℤ) - ((s : ℤ) + deltaShift p a s + 1)) / ((p : ℤ) + 1) = -1 :=
        hed_neg_one _ (by omega) (by omega)
      rcases (by omega : deltaShift p a s = 0 ∨ deltaShift p a s = 1) with hd_val | hd_val
      · have hq1 : ((k : ℤ) -
            ((modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + deltaShift p a s + 1)) /
              ((p : ℤ) + 1) ≤ 0 :=
          hed_le_zero _ (by omega)
        omega
      · rcases (by omega : k ≤ 1 ∨ k = 2) with hk1 | rfl
        · have hq1 : ((k : ℤ) -
              ((modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + deltaShift p a s + 1)) /
                ((p : ℤ) + 1) = -1 :=
            hed_neg_one _ (by omega) (by omega)
          omega
        · have hq1 : (((2 : ℕ) : ℤ) -
              ((modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + deltaShift p a s + 1)) /
                ((p : ℤ) + 1) ≤ 0 :=
            hed_le_zero _ (by omega)
          omega

private lemma urShifts_gap {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    3 ≤ |urShift2 p a s - urShift1 p a s| ∧ |urShift2 p a s - urShift1 p a s| ≤ (p : ℤ) - 2 := by
  have hp2 : 2 < p := by omega
  have hu_lt := modSubOne_lt hp2 ((a : ℤ) + (s : ℤ))
  rw [urShift1_eq, urShift2_eq]
  split_ifs with hlt
  · rw [show ((a : ℤ) + (s : ℤ) + deltaShift p a s + 2) - ((s : ℤ) + deltaShift p a s) =
        (a : ℤ) + 2 by ring, abs_of_nonneg (by omega)]
    omega
  · have hu_eq :
        (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) = (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by
      rw [coe_modSubOne_eq_emod hp2]
      have hrew : (a : ℤ) + (s : ℤ) =
          ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + 1 * ((p : ℤ) - 1) := by ring
      have hlt_mod : (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) < (p : ℤ) - 1 := by omega
      conv_lhs => rw [hrew, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hlt_mod]
    rw [hu_eq, show ((s : ℤ) + deltaShift p a s + 1) -
        (((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + deltaShift p a s + 1) =
        (p : ℤ) - 1 - (a : ℤ) by ring, abs_of_nonneg (by omega)]
    omega


/-- Distinct `k₁, k₂` with `unramifiedClassicalRank p a s k₁ = unramifiedClassicalRank p a s k₂`
satisfy `|k₁ - k₂| < p`. -/
theorem unramifiedClassicalRank_eq_imp_natAbs_lt {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k₁ k₂ : ℕ}
    (heq : unramifiedClassicalRank p a s k₁ = unramifiedClassicalRank p a s k₂) :
    Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ)) < p := by
  obtain ⟨hgap_lo, hgap_hi⟩ := urShifts_gap hp ha1 ha2 hs
  let q : ℤ := (p : ℤ) + 1
  have hq_pos : 0 < q := by dsimp [q]; omega
  have hord : ∀ {x y : ℕ}, x ≤ y →
      unramifiedClassicalRank p a s x = unramifiedClassicalRank p a s y → y - x < p := by
    intro x y hxy heq_xy
    by_contra hge
    have hy_ge : (x : ℤ) + (p : ℤ) ≤ (y : ℤ) := by omega
    have h1_mono : ((x : ℤ) - urShift1 p a s) / q ≤ ((y : ℤ) - urShift1 p a s) / q :=
      Int.ediv_le_ediv hq_pos (by omega)
    have h2_mono : ((x : ℤ) - urShift2 p a s) / q ≤ ((y : ℤ) - urShift2 p a s) / q :=
      Int.ediv_le_ediv hq_pos (by omega)
    rw [unramifiedClassicalRank_eq, unramifiedClassicalRank_eq] at heq_xy
    have h1_eq : ((x : ℤ) - urShift1 p a s) / q = ((y : ℤ) - urShift1 p a s) / q := by
      dsimp [q] at heq_xy h1_mono h2_mono ⊢; omega
    have h2_eq : ((x : ℤ) - urShift2 p a s) / q = ((y : ℤ) - urShift2 p a s) / q := by
      dsimp [q] at heq_xy h1_mono h2_mono ⊢; omega
    have hsub_lt : ∀ t : ℤ, ((x : ℤ) - t) / q = ((y : ℤ) - t) / q →
        (y : ℤ) - t < q * (((x : ℤ) - t) / q) + q := by
      intro t ht
      rw [ht]
      have hm := Int.emod_add_mul_ediv ((y : ℤ) - t) q
      have hlt_mod := Int.emod_lt_of_pos ((y : ℤ) - t) hq_pos
      linarith
    have hlo : ∀ t : ℤ, q * (((x : ℤ) - t) / q) ≤ (x : ℤ) - t := by
      intro t
      have hm := Int.emod_add_mul_ediv ((x : ℤ) - t) q
      have hnn := Int.emod_nonneg ((x : ℤ) - t) hq_pos.ne'
      linarith
    have hrem1 : ((x : ℤ) - urShift1 p a s) % q = 0 := by
      have hm1 := Int.emod_add_mul_ediv ((x : ℤ) - urShift1 p a s) q
      have hm2 := hsub_lt (urShift1 p a s) h1_eq
      have hnn := Int.emod_nonneg ((x : ℤ) - urShift1 p a s) hq_pos.ne'
      dsimp [q] at hm1 hm2 hy_ge hnn ⊢; omega
    have hrem2 : ((x : ℤ) - urShift2 p a s) % q = 0 := by
      have hm1 := Int.emod_add_mul_ediv ((x : ℤ) - urShift2 p a s) q
      have hm2 := hsub_lt (urShift2 p a s) h2_eq
      have hnn := Int.emod_nonneg ((x : ℤ) - urShift2 p a s) hq_pos.ne'
      dsimp [q] at hm1 hm2 hy_ge hnn ⊢; omega
    have hdvd1 := Int.dvd_of_emod_eq_zero hrem1
    have hdvd2 := Int.dvd_of_emod_eq_zero hrem2
    have hsub_dvd := dvd_sub hdvd1 hdvd2
    have heq_sub : ((x : ℤ) - urShift1 p a s) - ((x : ℤ) - urShift2 p a s) =
        urShift2 p a s - urShift1 p a s := by ring
    rw [heq_sub] at hsub_dvd
    obtain ⟨c, hc⟩ := hsub_dvd
    have hlt_q : |urShift2 p a s - urShift1 p a s| < q := by dsimp [q]; omega
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [mul_zero] at hc; rw [hc, abs_zero] at hgap_lo; omega
    · have : q ≤ |q * c| := by
        rw [abs_mul, abs_of_pos hq_pos]
        exact le_mul_of_one_le_right hq_pos.le (Int.one_le_abs hc0)
      rw [← hc] at this; omega
  rcases le_total k₁ k₂ with hle | hle
  · have := hord hle heq; omega
  · have := hord hle heq.symm; omega

/-- Strict monotonicity of `k ↦ d_k^Iw - d_k^ur = 2 k + 2 - 2 δ_ε - d_k^ur`. -/
theorem iwahori_sub_unramified_strictMono {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) :
    StrictMono (fun k : ℕ ↦
      2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  obtain ⟨hgap_lo, hgap_hi⟩ := urShifts_gap hp ha1 ha2 hs
  let q : ℤ := (p : ℤ) + 1
  have hq_pos : 0 < q := by dsimp [q]; omega
  have hstep : ∀ t : ℤ, ((k + 1 : ℕ) : ℤ) - t = ((k : ℤ) - t) + 1 := fun t ↦ by push_cast; ring
  have hed_step : ∀ z : ℤ, z / q ≤ (z + 1) / q ∧ (z + 1) / q ≤ z / q + 1 ∧
      ((z + 1) / q = z / q + 1 ↔ (z + 1) % q = 0) := by
    intro z
    refine ⟨Int.ediv_le_ediv hq_pos (by omega), ?_, ?_⟩
    · have h1 := Int.emod_add_mul_ediv z q
      have h2 := Int.emod_add_mul_ediv (z + 1) q
      have hn1 := Int.emod_nonneg z hq_pos.ne'
      have hn2 := Int.emod_nonneg (z + 1) hq_pos.ne'
      have hl1 := Int.emod_lt_of_pos z hq_pos
      have hl2 := Int.emod_lt_of_pos (z + 1) hq_pos
      nlinarith
    · constructor
      · intro heq
        have h1 := Int.emod_add_mul_ediv z q
        have h2 := Int.emod_add_mul_ediv (z + 1) q
        have hn1 := Int.emod_nonneg z hq_pos.ne'
        have hn2 := Int.emod_nonneg (z + 1) hq_pos.ne'
        have hl1 := Int.emod_lt_of_pos z hq_pos
        nlinarith
      · intro hmod
        have h1 := Int.emod_add_mul_ediv z q
        have h2 := Int.emod_add_mul_ediv (z + 1) q
        have hn1 := Int.emod_nonneg z hq_pos.ne'
        have hl1 := Int.emod_lt_of_pos z hq_pos
        rw [hmod, zero_add] at h2
        nlinarith
  obtain ⟨h1_le, h1_up, h1_iff⟩ := hed_step ((k : ℤ) - urShift1 p a s)
  obtain ⟨h2_le, h2_up, h2_iff⟩ := hed_step ((k : ℤ) - urShift2 p a s)
  have hnot_both : ¬ (((k : ℤ) - urShift1 p a s + 1) % q = 0 ∧
      ((k : ℤ) - urShift2 p a s + 1) % q = 0) := by
    rintro ⟨hm1, hm2⟩
    have hd := dvd_sub (Int.dvd_of_emod_eq_zero hm1) (Int.dvd_of_emod_eq_zero hm2)
    have hrew : ((k : ℤ) - urShift1 p a s + 1) - ((k : ℤ) - urShift2 p a s + 1) =
        urShift2 p a s - urShift1 p a s := by ring
    rw [hrew] at hd
    obtain ⟨c, hc⟩ := hd
    have hlt_q : |urShift2 p a s - urShift1 p a s| < q := by dsimp [q]; omega
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [mul_zero] at hc; rw [hc, abs_zero] at hgap_lo; omega
    · have : q ≤ |q * c| := by
        rw [abs_mul, abs_of_pos hq_pos]
        exact le_mul_of_one_le_right hq_pos.le (Int.one_le_abs hc0)
      rw [← hc] at this; omega
  rw [unramifiedClassicalRank_eq, unramifiedClassicalRank_eq, hstep (urShift1 p a s),
    hstep (urShift2 p a s)]
  push_cast
  dsimp [q] at h1_le h1_up h2_le h2_up h1_iff h2_iff hnot_both
  by_cases he1 : ((k : ℤ) - urShift1 p a s + 1) / ((p : ℤ) + 1) =
      ((k : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) + 1
  · have he2 : ((k : ℤ) - urShift2 p a s + 1) / ((p : ℤ) + 1) ≤
        ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) := by
      by_contra hgt
      have h2e : ((k : ℤ) - urShift2 p a s + 1) / ((p : ℤ) + 1) =
          ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) + 1 := by omega
      exact hnot_both ⟨h1_iff.mp he1, h2_iff.mp h2e⟩
    omega
  · omega

/-- Beyond `ghostSupportBound p M`, `unramifiedClassicalRank p a s k` strictly exceeds `M`. -/
theorem lt_unramifiedClassicalRank_of_supportBound_le {p a s M k : ℕ} (hp : 2 < p)
    (_ha : a < p - 1) (hs : s < p - 1) (hk : ghostSupportBound p M ≤ k) :
    (M : ℤ) < unramifiedClassicalRank p a s k := by
  have hu_lt := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
  have hd1 := (deltaShift_bounds a s hp hs).2
  have ht1_le : urShift1 p a s ≤ (p : ℤ) := by rw [urShift1_eq]; split_ifs <;> omega
  have ht2_le : urShift2 p a s ≤ 2 * (p : ℤ) := by rw [urShift2_eq]; split_ifs <;> omega
  have hk_ge : ((p : ℤ) + 1) * ((M : ℤ) + 2) ≤ (k : ℤ) := by
    rw [ghostSupportBound_eq] at hk; exact_mod_cast hk
  have h1 : (M : ℤ) ≤ ((k : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by nlinarith)
  have h2 : 0 ≤ ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.ediv_nonneg (by nlinarith) (by omega)
  rw [unramifiedClassicalRank_eq]
  omega

/-- Exact discrete second difference of `m ↦ ghostExp p a s m k` for `1 ≤ m`. -/
theorem ghostExp_secondDiff_eq {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((ghostExp p a s (m + 1) k : ℤ) - 2 * (ghostExp p a s m k : ℤ) +
        (ghostExp p a s (m - 1) k : ℤ)) =
      if 0 < newClassicalRank p a s k then
        (if (m : ℤ) = unramifiedClassicalRank p a s k then 1 else 0) +
          (if (m : ℤ) = 2 * (k : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k then 1 else 0) -
          2 * (if (m : ℤ) = (k : ℤ) + 1 - deltaShift p a s then 1 else 0)
      else 0 := by
  have hnn := newClassicalRank_nonneg hp ha1 ha2 hs k
  rw [newClassicalRank_eq] at hnn ⊢
  set d_ur := unramifiedClassicalRank p a s k
  set c : ℤ := (k : ℤ) + 1 - deltaShift p a s
  set d_hi := 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - d_ur
  have hc2 : 2 * c = d_ur + d_hi := by dsimp [c, d_hi]; ring
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega : 2 < p) hs k
  have hexp_val : ∀ n : ℕ, 1 ≤ n →
      (ghostExp p a s n k : ℤ) =
        if d_ur < (n : ℤ) ∧ (n : ℤ) < d_hi then min ((n : ℤ) - d_ur) (d_hi - (n : ℤ)) else 0 := by
    intro n hn
    rw [ghostExp_eq]
    simp only [show n ≠ 0 by omega, ↓reduceIte]
    split_ifs with hcond
    · rw [Int.toNat_of_nonneg (le_min (by omega) (by omega))]
    · rfl
  have hm0 : (ghostExp p a s (m - 1) k : ℤ) =
      if d_ur < ((m - 1 : ℕ) : ℤ) ∧ ((m - 1 : ℕ) : ℤ) < d_hi then
        min (((m - 1 : ℕ) : ℤ) - d_ur) (d_hi - ((m - 1 : ℕ) : ℤ)) else 0 := by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · simp only [Nat.sub_self, ghostExp_zero_left, Nat.cast_zero]
      split_ifs with hc <;> omega
    · exact hexp_val (m - 1) (by omega)
  rw [hexp_val (m + 1) (by omega), hexp_val m hm, hm0]
  push_cast [Nat.cast_sub hm]
  by_cases hpos : 0 < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - 2 * d_ur
  · rw [ite_eq_left hpos]
    rcases lt_trichotomy (m : ℤ) d_ur with hlt | heq | hgt
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rcases lt_trichotomy (m : ℤ) c with hlt_c | heq_c | hgt_c
      · split_ifs <;> omega
      · split_ifs <;> omega
      · rcases lt_trichotomy (m : ℤ) d_hi with hlt_hi | heq_hi | hgt_hi
        · split_ifs <;> omega
        · split_ifs <;> omega
        · split_ifs <;> omega
  · rw [ite_eq_right hpos]
    have heq_ur_hi : d_ur = d_hi := by dsimp [d_hi] at hpos hnn ⊢; omega
    split_ifs <;> omega

/-- If `m_n(k)` exceeds its linear chord across `n_- < n < n_+`, then `0 < m_n(k)` and
`n_- < c_k < n_+`. -/
theorem ghostExp_chord_lt_imp {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) {n_minus n n_plus k : ℕ} (hlt1 : n_minus < n) (hlt2 : n < n_plus)
    (hchord : ((n - n_minus : ℕ) : ℝ) * (ghostExp p a s n_plus k : ℝ) +
        ((n_plus - n : ℕ) : ℝ) * (ghostExp p a s n_minus k : ℝ) <
      ((n_plus - n_minus : ℕ) : ℝ) * (ghostExp p a s n k : ℝ)) :
    0 < ghostExp p a s n k ∧
      (n_minus : ℤ) < (k : ℤ) + 1 - deltaShift p a s ∧
      ((k : ℤ) + 1 - deltaShift p a s : ℤ) < (n_plus : ℤ) := by
  have hnn := newClassicalRank_nonneg hp ha1 ha2 hs k
  rw [newClassicalRank_eq] at hnn
  set d_ur := unramifiedClassicalRank p a s k
  set c : ℤ := (k : ℤ) + 1 - deltaShift p a s
  set d_hi := 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - d_ur
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega : 2 < p) hs k
  have hd_bnd := deltaShift_bounds a s (by omega : 2 < p) hs
  have hc_nn : 0 ≤ c := by dsimp [c]; omega
  have hpos_n : 0 < ghostExp p a s n k := by
    by_contra h0
    have h0' : ghostExp p a s n k = 0 := by omega
    rw [h0', Nat.cast_zero, mul_zero] at hchord
    have hlhs : 0 ≤ ((n - n_minus : ℕ) : ℝ) * (ghostExp p a s n_plus k : ℝ) +
        ((n_plus - n : ℕ) : ℝ) * (ghostExp p a s n_minus k : ℝ) := by positivity
    linarith
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hc_le0 : c ≤ 0 := by omega
    have hle_ur : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k ≤
        unramifiedClassicalRank p a s k := by
      dsimp [c] at hc_le0; omega
    have hn_pos := hpos_n
    rw [ghostExp_eq] at hn_pos
    simp only [show n ≠ 0 by omega, ↓reduceIte] at hn_pos
    split_ifs at hn_pos with hcn <;> omega
  refine ⟨hpos_n, ?_, ?_⟩
  · by_contra hle
    have hc_le : c ≤ (n_minus : ℤ) := by omega
    have hval_ge : ∀ m : ℕ, n_minus ≤ m →
        (ghostExp p a s m k : ℝ) = max (0 : ℝ) ((d_hi : ℝ) - (m : ℝ)) := by
      intro m hm
      have hm_pos : 1 ≤ m := by omega
      rw [ghostExp_eq]
      simp only [show m ≠ 0 by omega, ↓reduceIte]
      split_ifs with hcond
      · have hmin : min ((m : ℤ) - d_ur) (d_hi - (m : ℤ)) = d_hi - (m : ℤ) := by
          apply min_eq_right; dsimp [c, d_hi] at hc_le hnn ⊢; omega
        have htoNat : (((d_hi - (m : ℤ)).toNat : ℕ) : ℝ) = (d_hi : ℝ) - (m : ℝ) := by
          rw [← Int.cast_natCast ((d_hi - (m : ℤ)).toNat), Int.toNat_of_nonneg (by omega)]
          push_cast; rfl
        rw [hmin, htoNat, max_eq_right (by exact_mod_cast (by omega : 0 ≤ d_hi - (m : ℤ)))]
      · rw [Nat.cast_zero, max_eq_left]
        have : d_hi ≤ (m : ℤ) := by dsimp [c, d_hi] at hc_le hnn ⊢; omega
        exact_mod_cast (by omega : d_hi - (m : ℤ) ≤ 0)
    have hd1 : ((n - n_minus : ℕ) : ℝ) = (n : ℝ) - (n_minus : ℝ) := Nat.cast_sub hlt1.le
    have hd2 : ((n_plus - n : ℕ) : ℝ) = (n_plus : ℝ) - (n : ℝ) := Nat.cast_sub hlt2.le
    have hd : ((n_plus - n_minus : ℕ) : ℝ) = (n_plus : ℝ) - (n_minus : ℝ) :=
      Nat.cast_sub (hlt1.trans hlt2).le
    rw [hval_ge n_plus (hlt1.trans hlt2).le, hval_ge n hlt1.le, hval_ge n_minus le_rfl,
      hd1, hd2, hd] at hchord
    have hc1 : (0 : ℝ) ≤ (d_hi : ℝ) - (n : ℝ) := by
      have hn_pos := hpos_n
      rw [ghostExp_eq] at hn_pos
      simp only [show n ≠ 0 by omega, ↓reduceIte] at hn_pos
      split_ifs at hn_pos with hcn
      · exact_mod_cast (by omega : 0 ≤ d_hi - (n : ℤ))
      · omega
    have hm_ge : (d_hi : ℝ) - (n_minus : ℝ) ≤ max (0 : ℝ) ((d_hi : ℝ) - (n_minus : ℝ)) :=
      le_max_right _ _
    have hp_ge : (d_hi : ℝ) - (n_plus : ℝ) ≤ max (0 : ℝ) ((d_hi : ℝ) - (n_plus : ℝ)) :=
      le_max_right _ _
    have hmax_n : max (0 : ℝ) ((d_hi : ℝ) - (n : ℝ)) = (d_hi : ℝ) - (n : ℝ) := max_eq_right hc1
    rw [hmax_n] at hchord
    have hdn : 0 < (n : ℝ) - (n_minus : ℝ) := by
      exact_mod_cast Int.sub_pos_of_lt (by omega : (n_minus : ℤ) < (n : ℤ))
    have hdp : 0 < (n_plus : ℝ) - (n : ℝ) := by
      exact_mod_cast Int.sub_pos_of_lt (by omega : (n : ℤ) < (n_plus : ℤ))
    nlinarith
  · by_contra hle
    have hc_ge : (n_plus : ℤ) ≤ c := by omega
    have hval_le : ∀ m : ℕ, m ≤ n_plus →
        (ghostExp p a s m k : ℝ) = max (0 : ℝ) ((m : ℝ) - (d_ur : ℝ)) := by
      intro m hm
      rw [ghostExp_eq]
      by_cases hm0 : m = 0
      · subst hm0; rw [ite_eq_left rfl, Nat.cast_zero, max_eq_left]
        exact_mod_cast (by omega : (0 : ℤ) - d_ur ≤ 0)
      · rw [ite_eq_right hm0]
        by_cases hcond : d_ur < (m : ℤ) ∧
            (m : ℤ) < 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - d_ur
        · rw [ite_eq_left hcond]
          have hmin : min ((m : ℤ) - d_ur) (d_hi - (m : ℤ)) = (m : ℤ) - d_ur := by
            apply min_eq_left; dsimp [c, d_hi] at hc_ge hnn ⊢; omega
          have htoNat : ((((m : ℤ) - d_ur).toNat : ℕ) : ℝ) = (m : ℝ) - (d_ur : ℝ) := by
            rw [← Int.cast_natCast (((m : ℤ) - d_ur).toNat), Int.toNat_of_nonneg (by omega)]
            push_cast; rfl
          rw [hmin, htoNat, max_eq_right (by exact_mod_cast (by omega : 0 ≤ (m : ℤ) - d_ur))]
        · rw [ite_eq_right hcond, Nat.cast_zero, max_eq_left]
          have : (m : ℤ) ≤ d_ur := by dsimp [c, d_hi] at hc_ge hnn ⊢; omega
          exact_mod_cast (by omega : (m : ℤ) - d_ur ≤ 0)
    have hd1 : ((n - n_minus : ℕ) : ℝ) = (n : ℝ) - (n_minus : ℝ) := Nat.cast_sub hlt1.le
    have hd2 : ((n_plus - n : ℕ) : ℝ) = (n_plus : ℝ) - (n : ℝ) := Nat.cast_sub hlt2.le
    have hd : ((n_plus - n_minus : ℕ) : ℝ) = (n_plus : ℝ) - (n_minus : ℝ) :=
      Nat.cast_sub (hlt1.trans hlt2).le
    rw [hval_le n_plus le_rfl, hval_le n hlt2.le, hval_le n_minus (hlt1.trans hlt2).le,
      hd1, hd2, hd] at hchord
    have hc1 : (0 : ℝ) ≤ (n : ℝ) - (d_ur : ℝ) := by
      have hn_pos := hpos_n
      rw [ghostExp_eq] at hn_pos
      simp only [show n ≠ 0 by omega, ↓reduceIte] at hn_pos
      split_ifs at hn_pos with hcn
      · exact_mod_cast (by omega : 0 ≤ (n : ℤ) - d_ur)
      · omega
    have hm_ge : (n_minus : ℝ) - (d_ur : ℝ) ≤ max (0 : ℝ) ((n_minus : ℝ) - (d_ur : ℝ)) :=
      le_max_right _ _
    have hp_ge : (n_plus : ℝ) - (d_ur : ℝ) ≤ max (0 : ℝ) ((n_plus : ℝ) - (d_ur : ℝ)) :=
      le_max_right _ _
    rw [max_eq_right hc1] at hchord
    have hdn : 0 < (n : ℝ) - (n_minus : ℝ) := by
      exact_mod_cast Int.sub_pos_of_lt (by omega : (n_minus : ℤ) < (n : ℤ))
    have hdp : 0 < (n_plus : ℝ) - (n : ℝ) := by
      exact_mod_cast Int.sub_pos_of_lt (by omega : (n : ℤ) < (n_plus : ℤ))
    nlinarith

/-- Whenever `c_k`, `d_k^ur`, and `d_k^Iw - d_k^ur` lie outside `(n_lo, n_hi)`,
`m ↦ (ghostExp p a s m k : ℤ)` is affine-linear on `[n_lo, n_hi]`. -/
theorem ghostExp_affine_of_disjoint_centers {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {n_lo n_hi k : ℕ} (_hle : n_lo ≤ n_hi)
    (hc : (k : ℤ) + 1 - deltaShift p a s ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ))
    (hur : unramifiedClassicalRank p a s k ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ))
    (hhi : 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k ∉
      Set.Ioo (n_lo : ℤ) (n_hi : ℤ)) :
    ∃ u v : ℤ, ∀ n' : ℕ, n_lo ≤ n' → n' ≤ n_hi →
      (ghostExp p a s n' k : ℤ) = u * (n' : ℤ) + v := by
  have hnn := newClassicalRank_nonneg hp ha1 ha2 hs k
  rw [newClassicalRank_eq] at hnn
  set d_ur := unramifiedClassicalRank p a s k
  set c : ℤ := (k : ℤ) + 1 - deltaShift p a s
  set d_hi := 2 * (k : ℤ) + 2 - 2 * deltaShift p a s - d_ur
  have hc_cases : c ≤ (n_lo : ℤ) ∨ (n_hi : ℤ) ≤ c := by
    by_contra hnot; exact hc ⟨by omega, by omega⟩
  have hur_cases : d_ur ≤ (n_lo : ℤ) ∨ (n_hi : ℤ) ≤ d_ur := by
    by_contra hnot; exact hur ⟨by omega, by omega⟩
  have hhi_cases : d_hi ≤ (n_lo : ℤ) ∨ (n_hi : ℤ) ≤ d_hi := by
    by_contra hnot; exact hhi ⟨by omega, by omega⟩
  rcases hc_cases with hc_le | hc_ge
  · rcases hhi_cases with hhi_le | hhi_ge
    · refine ⟨0, 0, fun n' hn1 hn2 ↦ ?_⟩
      rw [ghostExp_eq]
      by_cases h0 : n' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hcond : ¬ (d_ur < (n' : ℤ) ∧ (n' : ℤ) < d_hi) := by dsimp [d_hi] at hhi_le; omega
        rw [ite_eq_right hcond]; ring
    · refine ⟨-1, d_hi, fun n' hn1 hn2 ↦ ?_⟩
      rw [ghostExp_eq]
      by_cases h0 : n' = 0
      · subst h0
        have hn_lo0 : n_lo = 0 := by omega
        have hd_ur0 := unramifiedClassicalRank_nonneg_of_lt a (by omega : 2 < p) hs k
        have hc0 : c = 0 := by omega
        have hd_hi0 : d_hi = 0 := by dsimp [d_hi, c] at *; omega
        simp [hd_hi0]
      · simp only [h0, ↓reduceIte]
        by_cases hlt : (n' : ℤ) < d_hi
        · have hcond : d_ur < (n' : ℤ) ∧ (n' : ℤ) < d_hi := by
            dsimp [d_hi, c] at hc_le hnn ⊢; omega
          rw [ite_eq_left hcond]
          have hmin : min ((n' : ℤ) - d_ur) (d_hi - (n' : ℤ)) = d_hi - (n' : ℤ) := by
            apply min_eq_right; dsimp [d_hi, c] at hc_le ⊢; omega
          rw [hmin, Int.toNat_of_nonneg (by omega)]; ring
        · have heq : (n' : ℤ) = d_hi := by omega
          have hcond : ¬ (d_ur < (n' : ℤ) ∧ (n' : ℤ) < d_hi) := by omega
          rw [ite_eq_right hcond, heq]; ring
  · rcases hur_cases with hur_le | hur_ge
    · refine ⟨1, -d_ur, fun n' hn1 hn2 ↦ ?_⟩
      rw [ghostExp_eq]
      by_cases h0 : n' = 0
      · subst h0
        have hn_lo0 : n_lo = 0 := by omega
        have hd_ur0 := unramifiedClassicalRank_nonneg_of_lt a (by omega : 2 < p) hs k
        have : d_ur = 0 := by omega
        simp [this]
      · simp only [h0, ↓reduceIte]
        by_cases hgt : d_ur < (n' : ℤ)
        · have hcond : d_ur < (n' : ℤ) ∧ (n' : ℤ) < d_hi := by
            dsimp [d_hi, c] at hc_ge hnn ⊢; omega
          rw [ite_eq_left hcond]
          have hmin : min ((n' : ℤ) - d_ur) (d_hi - (n' : ℤ)) = (n' : ℤ) - d_ur := by
            apply min_eq_left; dsimp [d_hi, c] at hc_ge ⊢; omega
          rw [hmin, Int.toNat_of_nonneg (by omega)]; ring
        · have heq : (n' : ℤ) = d_ur := by omega
          have hcond : ¬ (d_ur < (n' : ℤ) ∧ (n' : ℤ) < d_hi) := by omega
          rw [ite_eq_right hcond, heq]; ring
    · refine ⟨0, 0, fun n' hn1 hn2 ↦ ?_⟩
      rw [ghostExp_eq]
      by_cases h0 : n' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hcond : ¬ (d_ur < (n' : ℤ) ∧ (n' : ℤ) < d_hi) := by omega
        rw [ite_eq_right hcond]; ring

/-! ### 3. Rational valuations in `ℂ_[p]` and valuation-profile near-Steinberg intervals -/

/-- Existence of a nonzero `π : ℂ_[p]` with exact additive valuation `a / m : ℝ` (`1 ≤ m`). -/
theorem exists_padicComplex_addValuation_eq (p : ℕ) [Fact p.Prime] (a : ℤ) (m : ℕ)
    (hm : 1 ≤ m) :
    ∃ π : ℂ_[p], π ≠ 0 ∧ (padicNormAddVal p ℂ_[p] π).untop₀ = (a : ℝ) / (m : ℝ) := by
  let c : ℂ_[p] := ((p : ℂ_[p]) ^ a)
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hc_ne : c ≠ 0 := zpow_ne_zero a hp_ne
  let P : Polynomial ℂ_[p] := Polynomial.X ^ m - Polynomial.C c
  have hdeg : P.natDegree = m := by
    dsimp [P]
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hdeg_pos : 0 < P.natDegree := by rw [hdeg]; omega
  obtain ⟨π, hπ_root⟩ :=
    IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos).ne'
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hπ_root
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : m ≠ 0)] at hπ_root
    exact hc_ne hπ_root.symm
  have hnorm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have hcoe : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p]) := by simp
    rw [hcoe, norm_algebraMap' ℂ_[p] (p : ℚ_[p]), Padic.norm_p]
  have hnorm_pow : ‖π‖ ^ m = (p : ℝ) ^ (-a) := by
    rw [← norm_pow, hπ_root]
    dsimp [c]
    rw [norm_zpow, hnorm_p, inv_zpow, ← zpow_neg]
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1_r
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog_eq : (m : ℝ) * Real.log ‖π‖ = -(a : ℝ) * Real.log (p : ℝ) := by
    have h1 := congrArg Real.log hnorm_pow
    rw [Real.log_pow, Real.log_zpow] at h1
    push_cast at h1
    linarith
  refine ⟨π, hπ_ne, ?_⟩
  rw [padicNormAddVal_apply_of_ne_zero hπ_ne, WithTop.untop₀_coe]
  field_simp [hlogp.ne', hm_r.ne']
  linarith

/-- Near-Steinberg radius `L` attached to a real valuation profile `val : ℕ → ℝ`. -/
noncomputable def valNearSteinbergRadius (p : ℕ) [Fact p.Prime] (a s : ℕ)
    (val : ℕ → ℝ) (k_bullet : ℕ) : ℕ :=
  let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  (@Finset.filter ℕ
    (fun L ↦ ghostDeltaIncrement p a s k_bullet L ≤ val k_bullet)
    (fun _ ↦ Classical.propDecidable _)
    (Finset.Icc 1 L_max)).sup id

theorem valNearSteinbergRadius_eq (p : ℕ) [Fact p.Prime] (a s : ℕ) (val : ℕ → ℝ)
    (k_bullet : ℕ) :
    valNearSteinbergRadius p a s val k_bullet =
      let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
      (@Finset.filter ℕ
        (fun L ↦ ghostDeltaIncrement p a s k_bullet L ≤ val k_bullet)
        (fun _ ↦ Classical.propDecidable _)
        (Finset.Icc 1 L_max)).sup id := by
  rfl

/-- Open real near-Steinberg interval attached to a valuation profile `val : ℕ → ℝ`. -/
noncomputable def valNearSteinbergInterval (p : ℕ) [Fact p.Prime] (a s : ℕ)
    (val : ℕ → ℝ) (k_bullet : ℕ) : Set ℝ :=
  let L := valNearSteinbergRadius p a s val k_bullet
  if L = 0 then ∅
  else
    let c : ℝ := ((k_bullet : ℤ) + 1 - deltaShift p a s : ℤ)
    Set.Ioo (c - (L : ℝ)) (c + (L : ℝ))

theorem valNearSteinbergInterval_eq (p : ℕ) [Fact p.Prime] (a s : ℕ) (val : ℕ → ℝ)
    (k_bullet : ℕ) :
    valNearSteinbergInterval p a s val k_bullet =
      let L := valNearSteinbergRadius p a s val k_bullet
      if L = 0 then ∅
      else
        let c : ℝ := ((k_bullet : ℤ) + 1 - deltaShift p a s : ℤ)
        Set.Ioo (c - (L : ℝ)) (c + (L : ℝ)) := by
  rfl

theorem valNearSteinbergRadius_spec {p : ℕ} [Fact p.Prime] {a s : ℕ} {val : ℕ → ℝ}
    {k_bullet : ℕ} (hL : 1 ≤ valNearSteinbergRadius p a s val k_bullet) :
    let L := valNearSteinbergRadius p a s val k_bullet
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    L ≤ L_max ∧
      2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet ∧
      ghostDeltaIncrement p a s k_bullet L ≤ val k_bullet ∧
      (∀ r : ℕ, L < r → r ≤ L_max → val k_bullet < ghostDeltaIncrement p a s k_bullet r) := by
  classical
  intro L L_max
  let S := (Finset.Icc 1 L_max).filter fun r ↦ ghostDeltaIncrement p a s k_bullet r ≤ val k_bullet
  have hL_sup : valNearSteinbergRadius p a s val k_bullet = S.sup id := by
    rw [valNearSteinbergRadius_eq]
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : valNearSteinbergRadius p a s val k_bullet = 0 := by rw [hL_sup, hemp]; rfl
    omega
  obtain ⟨r_max, hr_mem, hr_eq⟩ := S.exists_mem_eq_sup hS_ne id
  have hL_eq : L = r_max := by dsimp [L, id] at hr_eq ⊢; rw [hL_sup, hr_eq]
  have hL_mem : L ∈ S := hL_eq ▸ hr_mem
  obtain ⟨hL_icc, hL_val⟩ := (Finset.mem_filter.mp hL_mem).imp Finset.mem_Icc.mp id
  have h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet := by
    have := newClassicalRank_eq p a s k_bullet
    have hnn : 0 ≤ newClassicalRank p a s k_bullet := by
      by_contra hneg
      have h0 : L_max = 0 := by dsimp [L_max]; omega
      omega
    dsimp [L_max] at hL_icc; omega
  refine ⟨hL_icc.2, h2L, hL_val, fun r hr_gt hr_le ↦ ?_⟩
  have hr_not_S : r ∉ S := fun hmem ↦ by
    have hle : id r ≤ S.sup id := Finset.le_sup (f := id) hmem
    dsimp [id] at hle
    rw [← hL_sup] at hle
    dsimp [L] at hr_gt; omega
  have hnot_P : ¬ ghostDeltaIncrement p a s k_bullet r ≤ val k_bullet :=
    fun h ↦ hr_not_S (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr_le⟩, h⟩)
  exact lt_of_not_ge hnot_P

theorem valNearSteinbergRadius_mono {p : ℕ} [Fact p.Prime] (a s : ℕ) {v₁ v₂ : ℕ → ℝ}
    (hle : ∀ k, v₁ k ≤ v₂ k) (k : ℕ) :
    valNearSteinbergRadius p a s v₁ k ≤ valNearSteinbergRadius p a s v₂ k := by
  classical
  rw [valNearSteinbergRadius_eq, valNearSteinbergRadius_eq]
  dsimp only
  refine Finset.sup_mono fun L hL ↦ ?_
  rw [@Finset.mem_filter] at hL ⊢
  exact ⟨hL.1, hL.2.trans (hle k)⟩

theorem valNearSteinbergInterval_mono {p : ℕ} [Fact p.Prime] (a s : ℕ) {v₁ v₂ : ℕ → ℝ}
    (hle : ∀ k, v₁ k ≤ v₂ k) (k : ℕ) :
    valNearSteinbergInterval p a s v₁ k ⊆ valNearSteinbergInterval p a s v₂ k := by
  rw [valNearSteinbergInterval_eq, valNearSteinbergInterval_eq]
  dsimp only
  have hr := valNearSteinbergRadius_mono (p := p) a s hle k
  have hr_real : (valNearSteinbergRadius p a s v₁ k : ℝ) ≤
      (valNearSteinbergRadius p a s v₂ k : ℝ) := by exact_mod_cast hr
  split_ifs with h1 h2
  · exact Set.Subset.rfl
  · exact Set.empty_subset _
  · omega
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma sum_odd_div_seven_pow_lt (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, ((2 * r - 1 : ℕ) : ℝ) / ((7 : ℝ) ^ r) < 1 / 4 := by
  have hsum : ∀ n : ℕ,
      (∑ r ∈ Finset.Icc 1 n, ((2 * r - 1 : ℕ) : ℝ) / ((7 : ℝ) ^ r)) =
        (2 / 9 : ℝ) - ((6 * (n : ℝ) + 4) / 18) / ((7 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      have hcast : ((2 * (n + 1) - 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
        have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [this]; push_cast; ring
      rw [hcast, pow_succ]
      have h7n : (7 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      push_cast
      field_simp [h7n]
      ring
  rw [hsum R]
  have hpos : 0 < ((6 * (R : ℝ) + 4) / 18) / ((7 : ℝ) ^ R) := by positivity
  linarith

/-- For any bounded ultrametric valuation profile `val : ℕ → ℝ` (`val ≤ V_top`) and any `M₀ : ℕ`,
there exists an integer `N ≥ M₀` outside every `valNearSteinbergInterval p a s val k`. -/
theorem exists_not_mem_valNearSteinberg_ge {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (hs : s < p - 1) {val : ℕ → ℝ} {V_top : ℝ} (hV : ∀ k, val k ≤ V_top)
    (htri : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      (min (val k₁) (val k₂) : WithTop ℝ) ≤
        padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℚ_[p]) : ℚ_[p])))
    (hL_lb : ∀ k L : ℕ, 1 ≤ L → 2 * (L : ℤ) ≤ newClassicalRank p a s k →
      (L : ℝ) + 1 / 2 ≤ ghostDeltaIncrement p a s k L)
    (M₀ : ℕ) :
    ∃ N : ℕ, M₀ ≤ N ∧ ∀ k : ℕ, (N : ℝ) ∉ valNearSteinbergInterval p a s val k := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hL_bound : ∀ k : ℕ, valNearSteinbergRadius p a s val k ≤ Nat.ceil (max 0 V_top) := by
    intro k
    set L := valNearSteinbergRadius p a s val k
    by_cases hL0 : L = 0
    · rw [hL0]; exact Nat.zero_le _
    · obtain ⟨_, h2L, hinc_le, _⟩ := valNearSteinbergRadius_spec (by omega : 1 ≤ L)
      have h1 := (hL_lb k L (by omega) h2L).trans (hinc_le.trans (hV k))
      have hle_max : (L : ℝ) ≤ max 0 V_top := le_max_of_le_right (by linarith)
      exact Nat.le_of_lt_succ (by
        have hlt : (L : ℝ) < (Nat.ceil (max 0 V_top) : ℝ) + 1 :=
          hle_max.trans_lt (lt_of_le_of_lt (Nat.le_ceil _) (by linarith))
        exact_mod_cast hlt)
  set R : ℕ := Nat.ceil (max 0 V_top)
  set W : ℕ := 16 * (R + 1) ^ 2 * p ^ R + 100
  have hW_pos : 0 < W := by positivity
  set I_win : Finset ℕ := Finset.Ico M₀ (M₀ + W)
  have hI_card : I_win.card = W := by simp [I_win]
  have hcongr_mod : ∀ r : ℕ, 1 ≤ r → ∀ k₁ k₂ : ℕ,
      r ≤ valNearSteinbergRadius p a s val k₁ →
      r ≤ valNearSteinbergRadius p a s val k₂ →
      p ^ r ∣ Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ)) := by
    intro r hr k₁ k₂ hk₁ hk₂
    by_cases heq : k₁ = k₂
    · subst heq; simp
    · obtain ⟨_, h2L₁, hinc₁, _⟩ :=
        valNearSteinbergRadius_spec (by omega : 1 ≤ valNearSteinbergRadius p a s val k₁)
      obtain ⟨_, h2L₂, hinc₂, _⟩ :=
        valNearSteinbergRadius_spec (by omega : 1 ≤ valNearSteinbergRadius p a s val k₂)
      have hlb₁ : (r : ℝ) + 1 / 2 ≤ val k₁ := by
        have hmon : (r : ℝ) ≤ (valNearSteinbergRadius p a s val k₁ : ℝ) := by exact_mod_cast hk₁
        have h1 := hL_lb k₁ (valNearSteinbergRadius p a s val k₁) (by omega) h2L₁
        linarith
      have hlb₂ : (r : ℝ) + 1 / 2 ≤ val k₂ := by
        have hmon : (r : ℝ) ≤ (valNearSteinbergRadius p a s val k₂ : ℝ) := by exact_mod_cast hk₂
        have h1 := hL_lb k₂ (valNearSteinbergRadius p a s val k₂) (by omega) h2L₂
        linarith
      have hsub_ne := ghostWeight_point_sub_ne_zero hp2 a s heq
      have htri_r := htri k₁ k₂ heq
      have htri_r' : min (val k₁) (val k₂) ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
        have hne_top : padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k₁ : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k₂ : ℤ) : ℤ_[p]) : ℚ_[p])) ≠ ⊤ := by
          rw [padicNormAddVal_apply_of_ne_zero hsub_ne]
          exact WithTop.coe_ne_top
        exact WithTop.coe_le_coe.mp
          (htri_r.trans (le_of_eq (WithTop.coe_untop₀_of_ne_top hne_top).symm))
      have hfac := padicNormAddVal_weight_sub_eq_factorization (a := a) (s := s) hp2 heq
      rw [hfac] at htri_r'
      push_cast at htri_r'
      have hle_min : (r : ℝ) + 1 / 2 ≤ min (val k₁) (val k₂) := le_min hlb₁ hlb₂
      have hlt_nat : 2 * r + 1 ≤ 2 * ((Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))).factorization p + 1) := by
        have hr_le : ((2 * r + 1 : ℕ) : ℝ) ≤
            ((2 * ((Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))).factorization p + 1) : ℕ) : ℝ) := by
          push_cast; linarith [hle_min, htri_r']
        exact_mod_cast hr_le
      have hr_le_fac : r ≤ (Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))).factorization p := by omega
      exact (Nat.pow_dvd_pow p hr_le_fac).trans
        (Nat.ordProj_dvd (Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ))) p)
  have hcover_le : ∀ r ∈ Finset.Icc 1 R,
      (I_win.filter fun n : ℕ ↦ ∃ k : ℕ, valNearSteinbergRadius p a s val k = r ∧
        (n : ℝ) ∈ valNearSteinbergInterval p a s val k).card ≤
      (W / p ^ r + 2) * (2 * r - 1) := by
    intro r hr_mem
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
    set S_r := I_win.filter fun n : ℕ ↦ ∃ k : ℕ, valNearSteinbergRadius p a s val k = r ∧
      (n : ℝ) ∈ valNearSteinbergInterval p a s val k
    by_cases hS_empty : S_r = ∅
    · rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _
    · have hS_ne : S_r.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨n₀, hn₀_mem⟩ := hS_ne
      obtain ⟨k₀, hk₀_rad, hn₀_in⟩ := (Finset.mem_filter.mp hn₀_mem).2
      set q : ℕ := p ^ r
      have hq_pos : 0 < q := pow_pos (Fact.out : p.Prime).pos r
      set k_min : ℕ := ((M₀ : ℤ) - (1 - deltaShift p a s) - (r : ℤ)).toNat
      set k_max : ℕ := ((M₀ + W : ℤ) - (1 - deltaShift p a s) + (r : ℤ)).toNat + 1
      let K_cand : Finset ℕ := (Finset.Icc k_min k_max).filter fun k ↦
        (k : ℤ) % (q : ℤ) = (k₀ : ℤ) % (q : ℤ)
      have hK_card : K_cand.card ≤ W / q + 2 := by
        have hsub : K_cand ⊆ Finset.image (fun m : ℕ ↦ k_min + (k₀ % q + q - k_min % q) % q + q * m)
            (Finset.range (W / q + 2)) := by
          intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          set shift := (k₀ % q + q - k_min % q) % q
          have hk_mod : k % q = k₀ % q := by exact_mod_cast hk.2
          have h1 : (k_min + shift) % q = k₀ % q := by
            dsimp [shift]
            have hmod_le : k_min % q < q := Nat.mod_lt _ hq_pos
            have hsum : k_min % q + (k₀ % q + q - k_min % q) = k₀ % q + q := by omega
            calc
              (k_min + (k₀ % q + q - k_min % q) % q) % q
                = (k_min + (k₀ % q + q - k_min % q)) % q := Nat.add_mod_mod _ _ _
              _ = (k_min % q + (k₀ % q + q - k_min % q)) % q := (Nat.mod_add_mod _ _ _).symm
              _ = (k₀ % q + q) % q := by rw [hsum]
              _ = k₀ % q := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hq_pos)]
          have hz_mod : ((k : ℤ) - ((k_min + shift : ℕ) : ℤ)) % (q : ℤ) = 0 :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hk_mod.trans h1.symm)
          obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero hz_mod
          have hsh_lt : shift < q := Nat.mod_lt _ hq_pos
          have hd_nn : 0 ≤ d := by
            by_contra hd_neg
            have hd_le : d ≤ -1 := by omega
            have hqd : (q : ℤ) * d ≤ -(q : ℤ) := by nlinarith
            have hk_ge_min : (k_min : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk.1.1
            omega
          set m : ℕ := d.toNat
          have hm_z : (m : ℤ) = d := Int.toNat_of_nonneg hd_nn
          have hk_eq_z : (k : ℤ) = ((k_min + shift : ℕ) : ℤ) + (q : ℤ) * (m : ℤ) := by
            rw [hm_z]; linarith
          have hk_eq : k = k_min + shift + q * m := by exact_mod_cast hk_eq_z
          refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, hk_eq.symm⟩
          have hlen : k_max - k_min ≤ W + 2 * r + 2 := by
            dsimp [k_min, k_max]; omega
          have h2r2 : 2 * r + 2 ≤ q := by
            have h7 : 7 ^ r ≤ q := Nat.pow_le_pow_left hp r
            have : ∀ t : ℕ, 1 ≤ t → 2 * t + 2 ≤ 7 ^ t := by
              intro t ht
              induction t with
              | zero => omega
              | succ t ih =>
                rcases eq_or_ne t 0 with rfl | ht0
                · simp
                · have := ih (by omega); rw [pow_succ]; omega
            exact (this r hr1).trans h7
          have hmul_le : q * m ≤ W + q := by
            have hk_le_max : k ≤ k_max := hk.1.2
            omega
          have hmod_lt : W % q < q := Nat.mod_lt W hq_pos
          have hdiv_eq : q * (W / q) + W % q = W := Nat.div_add_mod W q
          nlinarith
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      have hS_sub : S_r ⊆ K_cand.biUnion fun k ↦
          Finset.Ico (Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + 1 - r)
            (Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + r) := by
        intro n hn
        obtain ⟨hn_win, k, hk_rad, hn_in⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_Ico] at hn_win
        rw [valNearSteinbergInterval_eq] at hn_in
        simp only [hk_rad, show r ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hn_in
        have hd0 := (deltaShift_bounds a s (by omega : 2 < p) hs).1
        have hd1 := (deltaShift_bounds a s (by omega : 2 < p) hs).2
        have hlo_r : ((k : ℤ) + 1 - deltaShift p a s) - (r : ℤ) < (n : ℤ) := by
          exact_mod_cast hn_in.1
        have hhi_r : (n : ℤ) < ((k : ℤ) + 1 - deltaShift p a s) + (r : ℤ) := by
          exact_mod_cast hn_in.2
        have hk_congr : (k : ℤ) % (q : ℤ) = (k₀ : ℤ) % (q : ℤ) := by
          have hdvd := hcongr_mod r hr1 k k₀ (by omega) (by omega)
          have hdvd_z : (q : ℤ) ∣ (k : ℤ) - (k₀ : ℤ) := Int.natCast_dvd.mpr hdvd
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_z)
        have hk_mem_K : k ∈ K_cand := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by dsimp [k_min]; omega, by dsimp [k_max]; omega⟩, hk_congr⟩
        refine Finset.mem_biUnion.mpr ⟨k, hk_mem_K, Finset.mem_Ico.mpr ?_⟩
        have hc_nn : 0 ≤ (k : ℤ) + 1 - deltaShift p a s := by omega
        have hc_eq : (Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) : ℤ) =
            (k : ℤ) + 1 - deltaShift p a s :=
          (Int.natCast_natAbs _).trans (abs_of_nonneg hc_nn)
        have hlo_nat : Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + 1 - r ≤ n := by omega
        have hhi_nat : n < Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + r := by omega
        exact ⟨hlo_nat, hhi_nat⟩
      refine (Finset.card_le_card hS_sub).trans ((Finset.card_biUnion_le).trans ?_)
      have hcard_each : ∀ k ∈ K_cand,
          (Finset.Ico (Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + 1 - r)
            (Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + r)).card ≤ 2 * r - 1 := by
        intro k _
        rw [Nat.card_Ico]
        omega
      calc
        ∑ k ∈ K_cand, (Finset.Ico (Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + 1 - r)
            (Int.natAbs ((k : ℤ) + 1 - deltaShift p a s) + r)).card
          ≤ ∑ _ ∈ K_cand, (2 * r - 1) := Finset.sum_le_sum hcard_each
        _ = K_cand.card * (2 * r - 1) := by simp
        _ ≤ (W / q + 2) * (2 * r - 1) := Nat.mul_le_mul_right _ hK_card
  have htotal_lt :
      (I_win.filter fun n : ℕ ↦ ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k).card <
        W := by
    have hsub_u : (I_win.filter fun n : ℕ ↦ ∃ k : ℕ,
      (n : ℝ) ∈ valNearSteinbergInterval p a s val k) ⊆
        (Finset.Icc 1 R).biUnion fun r ↦
          I_win.filter fun n : ℕ ↦ ∃ k : ℕ, valNearSteinbergRadius p a s val k = r ∧
            (n : ℝ) ∈ valNearSteinbergInterval p a s val k := by
      intro n hn
      obtain ⟨hn_win, k, hk_in⟩ := Finset.mem_filter.mp hn
      have hk_pos : 1 ≤ valNearSteinbergRadius p a s val k := by
        by_contra h0
        rw [valNearSteinbergInterval_eq] at hk_in
        simp [show valNearSteinbergRadius p a s val k = 0 by omega] at hk_in
      refine Finset.mem_biUnion.mpr ⟨valNearSteinbergRadius p a s val k,
        Finset.mem_Icc.mpr ⟨hk_pos, hL_bound k⟩,
        Finset.mem_filter.mpr ⟨hn_win, k, rfl, hk_in⟩⟩
    have hcard_nat :
        (I_win.filter fun n : ℕ ↦ ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k).card ≤
          ∑ r ∈ Finset.Icc 1 R, (W / p ^ r + 2) * (2 * r - 1) :=
      (Finset.card_le_card hsub_u).trans
        ((Finset.card_biUnion_le).trans (Finset.sum_le_sum hcover_le))
    have hcard_r :
        ((I_win.filter fun n : ℕ ↦ ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k).card :
            ℝ) < (W : ℝ) := by
      have h1 : ((I_win.filter fun n : ℕ ↦
            ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k).card : ℝ) ≤
          ∑ r ∈ Finset.Icc 1 R, ((W / p ^ r : ℕ) + (2 : ℝ)) * ((2 * r - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      have h2 : ∑ r ∈ Finset.Icc 1 R, ((W / p ^ r : ℕ) + (2 : ℝ)) * ((2 * r - 1 : ℕ) : ℝ) ≤
          (W : ℝ) * (∑ r ∈ Finset.Icc 1 R, ((2 * r - 1 : ℕ) : ℝ) / ((7 : ℝ) ^ r)) +
            2 * ((R + 1 : ℕ) : ℝ) ^ 2 := by
        have hsum_part1 : ∀ r ∈ Finset.Icc 1 R,
            ((W / p ^ r : ℕ) : ℝ) * ((2 * r - 1 : ℕ) : ℝ) ≤
              (W : ℝ) * (((2 * r - 1 : ℕ) : ℝ) / ((7 : ℝ) ^ r)) := by
          intro r _
          have hdiv_le : ((W / p ^ r : ℕ) : ℝ) ≤ (W : ℝ) / ((p : ℝ) ^ r) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self W (p ^ r)
          have hp7 : (7 : ℝ) ^ r ≤ (p : ℝ) ^ r :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) r
          have hdiv_7 : (W : ℝ) / ((p : ℝ) ^ r) ≤ (W : ℝ) / ((7 : ℝ) ^ r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp7
          calc
            ((W / p ^ r : ℕ) : ℝ) * ((2 * r - 1 : ℕ) : ℝ)
              ≤ ((W : ℝ) / ((7 : ℝ) ^ r)) * ((2 * r - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right (hdiv_le.trans hdiv_7) (by positivity)
            _ = (W : ℝ) * (((2 * r - 1 : ℕ) : ℝ) / ((7 : ℝ) ^ r)) := by ring
        have hsum_part2 : ∑ r ∈ Finset.Icc 1 R, (2 : ℝ) * ((2 * r - 1 : ℕ) : ℝ) ≤
            2 * ((R + 1 : ℕ) : ℝ) ^ 2 := by
          have hexact : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, (2 * r - 1) = n ^ 2 := by
            intro n
            induction n with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm]
              have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
              rw [hsub]; ring
          have hcast_exact : (∑ r ∈ Finset.Icc 1 R, (2 : ℝ) * ((2 * r - 1 : ℕ) : ℝ)) =
              2 * (R : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
            exact_mod_cast congrArg (2 * ·) (hexact R)
          rw [hcast_exact]
          push_cast
          nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ))]
        have hsplit : ∑ r ∈ Finset.Icc 1 R, ((W / p ^ r : ℕ) + (2 : ℝ)) * ((2 * r - 1 : ℕ) : ℝ) =
            (∑ r ∈ Finset.Icc 1 R, ((W / p ^ r : ℕ) : ℝ) * ((2 * r - 1 : ℕ) : ℝ)) +
            ∑ r ∈ Finset.Icc 1 R, (2 : ℝ) * ((2 * r - 1 : ℕ) : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsplit, Finset.mul_sum]
        exact add_le_add (Finset.sum_le_sum hsum_part1) hsum_part2
      have hsum_lt := sum_odd_div_seven_pow_lt R
      have hW_big : 2 * ((R + 1 : ℕ) : ℝ) ^ 2 < (3 / 4 : ℝ) * (W : ℝ) := by
        have hW_lb : (16 : ℝ) * ((R + 1 : ℕ) : ℝ) ^ 2 + 100 ≤ (W : ℝ) := by
          have hnat : 16 * (R + 1) ^ 2 * 1 + 100 ≤ W :=
            Nat.add_le_add_right
              (Nat.mul_le_mul_left _ (Nat.one_le_pow R p (Fact.out : p.Prime).pos)) 100
          have hreal : ((16 * (R + 1) ^ 2 * 1 + 100 : ℕ) : ℝ) ≤ (W : ℝ) := by
            exact_mod_cast hnat
          push_cast at hreal ⊢
          linarith
        push_cast at hW_lb ⊢
        nlinarith
      have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
      nlinarith
    exact_mod_cast hcard_r
  have hdiff_ne : (I_win \ I_win.filter fun n : ℕ ↦
      ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff_add_card_inter I_win
      (I_win.filter fun n : ℕ ↦ ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k)
    have hinter : I_win ∩ (I_win.filter fun n : ℕ ↦
        ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k) =
        I_win.filter fun n : ℕ ↦ ∃ k : ℕ, (n : ℝ) ∈ valNearSteinbergInterval p a s val k :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter, hI_card] at hsub
    omega
  obtain ⟨N, hN_mem⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_filter] at hN_mem
  have hN_ico := Finset.mem_Ico.mp hN_mem.1
  refine ⟨N, hN_ico.1, fun k hk_in ↦ hN_mem.2 ⟨hN_mem.1, k, hk_in⟩⟩

/-- Transfer a finite convex sequence `NP_fin : ℕ → ℝ` on `[0, N_cut]` to `IsGhostPolygonVertex`
of the infinite series `ghostNewtonPolygon p a s w_star` at `n` (`1 ≤ n < N_cut`). -/
theorem isGhostPolygonVertex_of_finite_hull {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {w_star : K} (hw_le : ‖w_star‖ ≤ (p : ℝ)⁻¹)
    {n N_cut : ℕ} (hn1 : 1 ≤ n) (hn_lt : n < N_cut)
    (NP_fin : ℕ → ℝ) (hNP_conv : ∀ m : ℕ, m + 2 ≤ N_cut →
      2 * NP_fin (m + 1) ≤ NP_fin m + NP_fin (m + 2))
    (hNP_le : ∀ m : ℕ, m ≤ N_cut →
      (NP_fin m : WithTop ℝ) ≤
        padicNormAddVal p K
          (Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
            (ghostCoeffPoly p a s m)))
    (hNP_n : padicNormAddVal p K
        (Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
          (ghostCoeffPoly p a s n)) = (NP_fin n : WithTop ℝ))
    (hNP_break : NP_fin n - NP_fin (n - 1) < NP_fin (n + 1) - NP_fin n)
    (htail : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℕ), ∀ j : ℕ, N_cut < j →
      NP_fin m ≤ (((j : ℝ) - 1) / 2))
    (hdeg_quad : ∀ j : ℕ, j * (j - 1) / 2 ≤ (ghostCoeffPoly p a s j).natDegree) :
    IsGhostPolygonVertex p a s w_star n := by
  have hp2 : p ≠ 2 := by omega
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  let seq : ℕ → WithTop ℝ := fun m ↦
    padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s m))
  have hadm : TauCeti.IsAdmissible seq := by
    refine TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun m ↦ ?_⟩
    set cm := Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s m)
    by_cases hcm : cm = 0
    · rw [show seq m = padicNormAddVal p K cm from rfl, hcm, AddValuation.map_zero]
      exact le_top
    · rw [show seq m = padicNormAddVal p K cm from rfl, padicNormAddVal_apply_of_ne_zero hcm,
        zero_mul, add_zero, WithTop.coe_le_coe]
      have hnorm1 : ‖cm‖ ≤ 1 := by
        have hle1 := norm_eval₂_ghostCoeffPoly_le_inv_p hp2 a s m hw_le
        exact hle1.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1_r.le))
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr hcm).le hnorm1)) hlogp.le
  have hseq0 : seq 0 = 0 := by simp [seq]
  have hseq_eval : (fun m : ℕ ↦
      padicNormAddVal p K
        (PowerSeries.coeff m (evalGhostSeries p a s ι_K w_star))) = seq := by
    funext m; rw [coeff_evalGhostSeries]
  have hfin : ∀ m : ℕ, ghostNewtonPolygon p a s w_star m ≠ ⊤ := by
    intro m
    rcases m with _ | m'
    · rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eval,
        TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (fun i hi ↦ by omega)]
      simp [seq]
    · obtain ⟨N, hN_ge, P, Q, hPQ⟩ :=
        exists_isCoprime_ghostCoeffPoly (a := a) (s := s) hp ha hs (m' + 1)
      have hor_ne : Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s (m' + 1)) ≠ 0 ∨
          Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s N) ≠ 0 := by
        by_contra hboth; push Not at hboth
        have h1 : Polynomial.eval₂ (algebraMap ℚ_[p] K) w_star
            ((ghostCoeffPoly p a s (m' + 1)).map (algebraMap ℤ_[p] ℚ_[p])) = 0 := by
          rw [Polynomial.eval₂_map]; exact hboth.1
        have h2 : Polynomial.eval₂ (algebraMap ℚ_[p] K) w_star
            ((ghostCoeffPoly p a s N).map (algebraMap ℤ_[p] ℚ_[p])) = 0 := by
          rw [Polynomial.eval₂_map]; exact hboth.2
        have hPQ' := congrArg (Polynomial.eval₂ (algebraMap ℚ_[p] K) w_star) hPQ
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
          h1, h2, mul_zero, add_zero] at hPQ'
        exact zero_ne_one hPQ'
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eval,
        TauCeti.lowerConvexEnvelope_ne_top_iff hadm]
      rcases hor_ne with hne1 | hneN
      · refine ⟨0, Nat.zero_le _, m' + 1, le_rfl, by simp [seq], ?_⟩
        change padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s (m' + 1))) ≠ ⊤
        rw [padicNormAddVal_apply_of_ne_zero hne1]; exact WithTop.coe_ne_top
      · refine ⟨0, Nat.zero_le _, N, hN_ge, by simp [seq], ?_⟩
        change padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s N)) ≠ ⊤
        rw [padicNormAddVal_apply_of_ne_zero hneN]; exact WithTop.coe_ne_top
  have hNP_conv_chord : ∀ i m j : ℕ, i < m → m < j → j ≤ N_cut →
      NP_fin m ≤ (((m - i : ℕ) : ℝ) * NP_fin j + ((j - m : ℕ) : ℝ) * NP_fin i) /
        ((j - i : ℕ) : ℝ) := by
    intro i m j him hmj hj
    have hstep_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ + 1 ≤ N_cut →
        NP_fin (r₁ + 1) - NP_fin r₁ ≤ NP_fin (r₂ + 1) - NP_fin r₂ := by
      intro r₁ r₂ hr12 hr2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr12
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (by omega) (by omega)
        have hc := hNP_conv (r₁ + d) (by omega)
        rw [show r₁ + (d + 1) = r₁ + d + 1 by omega]
        linarith
    have hleft_sum : ∀ d : ℕ, i + d ≤ m →
        NP_fin m - NP_fin (m - d) ≤ (d : ℝ) * (NP_fin m - NP_fin (m - 1)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hid
        have ih' := ih (by omega)
        have hst := hstep_mono (m - (d + 1)) (m - 1) (by omega) (by omega)
        rw [show m - (d + 1) + 1 = m - d by omega, show m - 1 + 1 = m by omega] at hst
        push_cast; linarith
    have hright_sum : ∀ d : ℕ, m + d ≤ j →
        (d : ℝ) * (NP_fin (m + 1) - NP_fin m) ≤ NP_fin (m + d) - NP_fin m := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hmd
        have ih' := ih (by omega)
        have hst := hstep_mono m (m + d) (by omega) (by omega)
        rw [show m + (d + 1) = m + d + 1 by omega]
        push_cast; linarith
    have hl := hleft_sum (m - i) (by omega)
    rw [show m - (m - i) = i by omega] at hl
    have hr := hright_sum (j - m) (by omega)
    rw [show m + (j - m) = j by omega] at hr
    have hmid := hstep_mono (m - 1) m (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega] at hmid
    have hd1 : (0 : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - i)
    have hd2 : (0 : ℝ) < ((j - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - m)
    have hd : ((j - i : ℕ) : ℝ) = ((m - i : ℕ) : ℝ) + ((j - m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j - i = (m - i) + (j - m))
    rw [le_div_iff₀ (by linarith), hd]
    have h1 : ((m - i : ℕ) : ℝ) * NP_fin j + ((j - m : ℕ) : ℝ) * NP_fin i -
        NP_fin m * (((m - i : ℕ) : ℝ) + ((j - m : ℕ) : ℝ)) =
        ((m - i : ℕ) : ℝ) * (NP_fin j - NP_fin m) -
          ((j - m : ℕ) : ℝ) * (NP_fin m - NP_fin i) := by ring
    have h2 : ((m - i : ℕ) : ℝ) * (((j - m : ℕ) : ℝ) * (NP_fin (m + 1) - NP_fin m)) ≤
        ((m - i : ℕ) : ℝ) * (NP_fin j - NP_fin m) :=
      mul_le_mul_of_nonneg_left hr hd1.le
    have h3 : ((j - m : ℕ) : ℝ) * (NP_fin m - NP_fin i) ≤
        ((j - m : ℕ) : ℝ) * (((m - i : ℕ) : ℝ) * (NP_fin m - NP_fin (m - 1))) :=
      mul_le_mul_of_nonneg_left hl hd2.le
    have h4 : ((m - i : ℕ) : ℝ) * (((j - m : ℕ) : ℝ) * (NP_fin m - NP_fin (m - 1))) ≤
        ((m - i : ℕ) : ℝ) * (((j - m : ℕ) : ℝ) * (NP_fin (m + 1) - NP_fin m)) := by
      have hmul_pos : 0 ≤ ((m - i : ℕ) : ℝ) * ((j - m : ℕ) : ℝ) := mul_nonneg hd1.le hd2.le
      nlinarith
    linarith
  have hval_ge_deg : ∀ j : ℕ, seq j ≠ ⊤ →
      ((j * (j - 1) / 2 : ℕ) : ℝ) ≤ (seq j).untop₀ := by
    intro j hj
    dsimp [seq] at hj ⊢
    set cj := Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s j)
    have hcj_ne : cj ≠ 0 := by
      intro h0
      rw [h0, AddValuation.map_zero] at hj
      exact hj rfl
    rw [padicNormAddVal_apply_of_ne_zero hcj_ne, WithTop.untop₀_coe, le_div_iff₀ hlogp]
    have hnorm := norm_eval₂_ghostCoeffPoly_le_inv_p hp2 a s j hw_le
    have hpow := Real.log_le_log (norm_pos_iff.mpr hcj_ne) hnorm
    rw [Real.log_pow, Real.log_inv] at hpow
    have hdeg_r : ((j * (j - 1) / 2 : ℕ) : ℝ) ≤ ((ghostCoeffPoly p a s j).natDegree : ℝ) :=
      Nat.cast_le.mpr (hdeg_quad j)
    have hlog_mul : ((j * (j - 1) / 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        ((ghostCoeffPoly p a s j).natDegree : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right hdeg_r hlogp.le
    linarith
  have hval_nn : ∀ j : ℕ, seq j ≠ ⊤ → (0 : ℝ) ≤ (seq j).untop₀ := by
    intro j hj
    have h1 := hval_ge_deg j hj
    have h0 : (0 : ℝ) ≤ ((j * (j - 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact h0.trans h1
  have hNP_le_poly : ∀ m ∈ ({n - 1, n, n + 1} : Finset ℕ),
      (NP_fin m : WithTop ℝ) ≤ ghostNewtonPolygon p a s w_star m := by
    intro m hm_mem
    have hm_le_n1 : m ≤ n + 1 := by
      rcases Finset.mem_insert.mp hm_mem with rfl | hm'
      · omega
      · rcases Finset.mem_insert.mp hm' with rfl | hm''
        · omega
        · rw [Finset.mem_singleton.mp hm'']
    have hm_le_cut : m ≤ N_cut := by omega
    by_cases hm0 : m = 0
    · subst hm0
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eval,
        TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (fun i hi ↦ by omega)]
      exact hNP_le 0 hm_le_cut
    · rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eval,
        PowerSeries.coe_le_lowerConvexEnvelope_iff_chords hadm (Nat.pos_of_ne_zero hm0)
          (by rw [hseq0]; exact WithTop.coe_ne_top)]
      refine ⟨hNP_le m hm_le_cut, fun i j hij hmj hi_ne hj_ne ↦ ?_⟩
      rcases le_or_gt j N_cut with hj_cut | hj_gt
      · have hi_le : NP_fin i ≤ (seq i).untop₀ :=
          WithTop.untop₀_le_untop₀ hi_ne (hNP_le i (by omega))
        have hj_le : NP_fin j ≤ (seq j).untop₀ :=
          WithTop.untop₀_le_untop₀ hj_ne (hNP_le j hj_cut)
        have hch := hNP_conv_chord i m j hij hmj hj_cut
        have hnum_le : ((m - i : ℕ) : ℝ) * NP_fin j + ((j - m : ℕ) : ℝ) * NP_fin i ≤
            ((m - i : ℕ) : ℝ) * (seq j).untop₀ + ((j - m : ℕ) : ℝ) * (seq i).untop₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hj_le (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hi_le (Nat.cast_nonneg _))
        exact hch.trans (div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _))
      · have hj1 : 1 ≤ j := by omega
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
        have hmi_pos : (1 : ℝ) ≤ ((m - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - i)
        have hji_pos : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - i)
        have hji_le : ((j - i : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j i
        have hi_nn : 0 ≤ (seq i).untop₀ := hval_nn i hi_ne
        have hj_deg := hval_ge_deg j hj_ne
        have h2_dvd : 2 ∣ j * (j - 1) := by
          rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · refine ⟨t * (t + t - 1), ?_⟩
            rcases t with _ | t'
            · simp
            · ring
          · refine ⟨(2 * t + 1) * t, ?_⟩
            simp only [Nat.add_sub_cancel]; ring
        have hquad_eq : ((j * (j - 1) / 2 : ℕ) : ℝ) = (j : ℝ) * (((j : ℝ) - 1) / 2) := by
          have hmul : 2 * (j * (j - 1) / 2) = j * (j - 1) := Nat.mul_div_cancel' h2_dvd
          have hmul_r : (2 : ℝ) * ((j * (j - 1) / 2 : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
            have h1 : ((2 * (j * (j - 1) / 2) : ℕ) : ℝ) = ((j * (j - 1) : ℕ) : ℝ) := by
              exact_mod_cast hmul
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj1] at h1
            push_cast at h1; exact h1
          linarith
        have htail_le := htail m hm_mem j hj_gt
        have hj_m1_nn : (0 : ℝ) ≤ ((j : ℝ) - 1) / 2 := by
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          linarith
        have hprod1 : (j : ℝ) * (((j : ℝ) - 1) / 2) ≤ ((m - i : ℕ) : ℝ) * (seq j).untop₀ := by
          calc
            (j : ℝ) * (((j : ℝ) - 1) / 2)
              = 1 * ((j * (j - 1) / 2 : ℕ) : ℝ) := by rw [hquad_eq, one_mul]
            _ ≤ ((m - i : ℕ) : ℝ) * (seq j).untop₀ :=
                mul_le_mul hmi_pos hj_deg (Nat.cast_nonneg _) (by positivity)
        have hprod2 : 0 ≤ ((j - m : ℕ) : ℝ) * (seq i).untop₀ :=
          mul_nonneg (Nat.cast_nonneg _) hi_nn
        have hnum_ge : (((j : ℝ) - 1) / 2) * ((j - i : ℕ) : ℝ) ≤
            ((m - i : ℕ) : ℝ) * (seq j).untop₀ + ((j - m : ℕ) : ℝ) * (seq i).untop₀ := by
          have hmul_le := mul_le_mul_of_nonneg_right hji_le hj_m1_nn
          linarith
        exact htail_le.trans ((le_div_iff₀ hji_pos).mpr hnum_ge)
  have hNP_n_eq : ghostNewtonPolygon p a s w_star n = (NP_fin n : WithTop ℝ) := by
    refine le_antisymm ?_ (hNP_le_poly n (by simp))
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eval]
    calc
      TauCeti.lowerConvexEnvelope seq n ≤ seq n := TauCeti.lowerConvexEnvelope_le hadm n
      _ = (NP_fin n : WithTop ℝ) := hNP_n
  rw [isGhostPolygonVertex_iff]
  refine ⟨hn1, hfin (n - 1), hfin (n + 1), ?_⟩
  have hprev_le : NP_fin (n - 1) ≤ (ghostNewtonPolygon p a s w_star (n - 1)).untop₀ :=
    WithTop.untop₀_le_untop₀ (hfin (n - 1)) (hNP_le_poly (n - 1) (by simp))
  have hnext_le : NP_fin (n + 1) ≤ (ghostNewtonPolygon p a s w_star (n + 1)).untop₀ :=
    WithTop.untop₀_le_untop₀ (hfin (n + 1)) (hNP_le_poly (n + 1) (by simp))
  have hn_untop : (ghostNewtonPolygon p a s w_star n).untop₀ = NP_fin n := by
    rw [hNP_n_eq, WithTop.untop₀_coe]
  rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, show n - 1 + 1 = n by omega, hn_untop]
  linarith

end PaperLib.ModularForm.GhostSeries
