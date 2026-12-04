/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion
public import PaperLib.NumberTheory.ModularForms.NearSteinbergConverse

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostCongruentDuality
import PaperLib.NumberTheory.ModularForms.GhostDegreeGrowth
import PaperLib.NumberTheory.ModularForms.GhostDeltaBounds
import PaperLib.NumberTheory.ModularForms.GhostDualityPairing
import PaperLib.NumberTheory.ModularForms.GhostGouveaBound
import PaperLib.NumberTheory.ModularForms.GhostSlopeParity

/-!
# Ghost Newton Polygon Vertices, Duality Reflection, and Near-Steinberg Geometry

This module develops unconditional theorems under standard Lean axioms for Atkin–Lehner slope
pairing, the sharpened Gouvêa bound, punctured valuation duality, degree-increment correction
bounds, Fredholm entirety, duality reflection `Δ_{k_0, -ℓ} = Δ_{k_0, ℓ}`, the Iwahori classical
vertex break, the `Δ - Δ'` quadratic lower bounds of Liu–Truong–Xiao–Zhao (`[LTXZ24]`), the
five-part near-Steinberg vertex characterization, slope multiplicity parity, and the
weight-valuation criterion `v_p(w_k - w_{k'}) ≤ γ`:

1. **Degree growth, duality, and classical vertices**:
   degree-increment correction bounds (`ModularForm.GhostSeries.ghostDegIncrementCorrLt_mem`,
   `ModularForm.GhostSeries.ghostDegIncrementCorrGe_mem`), Fredholm entirety
   (`ModularForm.GhostSeries.isRestricted_evalGhostSeries`), Atkin–Lehner slope pairing, the
   sharpened Gouvêa bound, and punctured valuation duality
   (`ModularForm.GhostSeries.ltxz_ghost_al_gouvea_and_duality`, assembled from
   `PaperLib.NumberTheory.ModularForms.GhostDualityPairing` and
   `PaperLib.NumberTheory.ModularForms.GhostGouveaBound`), duality reflection
   (`ModularForm.GhostSeries.ghostDeltaPrime_neg_eq`, `ModularForm.GhostSeries.ghostDelta_neg_eq`),
   the classical Iwahori vertex break
   (`ModularForm.GhostSeries.isGhostPolygonVertex_at_iwahoriRank`),
   and the weight-valuation criterion
   (`ModularForm.GhostSeries.padicNormAddVal_weightPoint_sub_le_gamma`).
2. **`Δ - Δ'` quadratic bounds, near-Steinberg geometry, and slope parity**:
   the `[LTXZ24]` `Δ - Δ'` quadratic lower bounds
   (`ModularForm.GhostSeries.ltxz_ghost_delta_sub_delta_prime`, *Peking Math. J.* 7 (2024),
   247–344, proved unconditionally in `PaperLib.NumberTheory.ModularForms.GhostDeltaBounds`),
   together with the near-Steinberg vertex characterization and slope multiplicity parity
   (`ModularForm.GhostSeries.ltxz_ghost_near_steinberg_vertices`,
   `ModularForm.GhostSeries.ltxz_ghost_slope_multiplicity_parity`).

## Main results

* `ModularForm.GhostSeries.ghostDegIncrementCorrLt_mem`,
  `ModularForm.GhostSeries.ghostDegIncrementCorrGe_mem`,
  `ModularForm.GhostSeries.isRestricted_evalGhostSeries`,
  `ModularForm.GhostSeries.ltxz_ghost_al_gouvea_and_duality`,
  `ModularForm.GhostSeries.ghostDeltaPrime_neg_eq`,
  `ModularForm.GhostSeries.ghostDelta_neg_eq`,
  `ModularForm.GhostSeries.isGhostPolygonVertex_at_iwahoriRank`,
  `ModularForm.GhostSeries.ltxz_ghost_near_steinberg_vertices`,
  `ModularForm.GhostSeries.ltxz_ghost_slope_multiplicity_parity`,
  `ModularForm.GhostSeries.ltxz_ghost_delta_sub_delta_prime`,
  `ModularForm.GhostSeries.padicNormAddVal_weightPoint_sub_le_gamma`.

## Implementation notes

For the centered finite polygon `Δ_{k_0}`, subtracting `((k_0 - 2) / 2) ℓ` shifts unit slopes by
`-(k_0 - 2) / 2 ≡ -a / 2 (mod 1)`, so multiplicity-`1` slopes `μ` of `Δ_{k_0}` satisfy
`μ + (k_0 - 2) / 2 ∈ ℤ` and multiplicity-`≥ 2` slopes have even multiplicity and lie in `ℤ`.

## References

* J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture",
  *Int. Math. Res. Not.* (2019), 1125–1144.
* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace ModularForm.GhostSeries

/-! ### 1. `[LTXZ24]` ghost-polygon theorems under standard Lean axioms -/

/-- Under standard Lean axioms, `ghostDegIncrementCorrLt p a s n ∈ {-1, 0, 1}` for all `p, a, s, n`.
-/
theorem ghostDegIncrementCorrLt_mem (p a s n : ℕ) :
    ghostDegIncrementCorrLt p a s n = -1 ∨
      ghostDegIncrementCorrLt p a s n = 0 ∨
      ghostDegIncrementCorrLt p a s n = 1 := by
  rw [ghostDegIncrementCorrLt_eq]
  dsimp only
  split_ifs <;> simp

/-- Under standard Lean axioms, `ghostDegIncrementCorrGe p a s n ∈ {-1, 0, 1}` for all `p, a, s, n`.
-/
theorem ghostDegIncrementCorrGe_mem (p a s n : ℕ) :
    ghostDegIncrementCorrGe p a s n = -1 ∨
      ghostDegIncrementCorrGe p a s n = 0 ∨
      ghostDegIncrementCorrGe p a s n = 1 := by
  rw [ghostDegIncrementCorrGe_eq]
  dsimp only
  split_ifs <;> simp

/-- **Fredholm entirety of `evalGhostSeries`** over any ultrametric normed `ℚ_[p]`-algebra `A` at
any element `w : A` with `‖w‖ < 1` (proved unconditionally under standard Lean axioms for `7 ≤ p`,
`1 ≤ a ≤ p - 4`, and `s < p - 1`). -/
theorem isRestricted_evalGhostSeries {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℚ_[p] A] [NormOneClass A] [IsUltrametricDist A] {w : A} (hw : ‖w‖ < 1)
    {r : ℝ} (hr : 0 < r) :
    (evalGhostSeries p a s ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])) w).IsRestricted
      r := by
  have hp2 : p ≠ 2 := by omega
  have hp1_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set ρ : ℝ := max ‖w‖ ((p : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hρ_lt_one : ρ < 1 := max_lt hw (inv_lt_one_of_one_lt₀ hp1_real)
  let ι : ℤ_[p] →+* A := (algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])
  have hstrict :=
    PaperLib.ModularForm.GhostSeries.ghostCoeffPoly_natDegree_increment_strictMono
      p hp ha1 ha2 hs
  have hinc_ge : ∀ m : ℕ,
      (m : ℤ) ≤ ((ghostCoeffPoly p a s (m + 1)).natDegree : ℤ) -
        (ghostCoeffPoly p a s m).natDegree := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hlt : ((ghostCoeffPoly p a s (k + 1)).natDegree : ℤ) -
          (ghostCoeffPoly p a s k).natDegree + 1 ≤
          ((ghostCoeffPoly p a s (k + 2)).natDegree : ℤ) -
          (ghostCoeffPoly p a s (k + 1)).natDegree := hstrict (Nat.lt_succ_self k)
      push_cast at ih ⊢
      linarith
  have hdeg_quad : ∀ n : ℕ, n * (n - 1) / 2 ≤ (ghostCoeffPoly p a s n).natDegree := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hstep := hinc_ge m
      have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
        rcases m with _ | k
        · simp
        · simp only [Nat.add_sub_cancel]
          have h2 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      simp only [Nat.add_sub_cancel]
      rw [htri]
      omega
  have hnorm_le : ∀ n : ℕ,
      ‖Polynomial.eval₂ ι w (ghostCoeffPoly p a s n)‖ ≤
        ρ ^ (ghostCoeffPoly p a s n).natDegree := by
    intro n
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
          have hpow_le : ∀ e : ℕ,
              ‖(w - ι (weightPoint p (ghostWeight p a s k : ℤ))) ^ e‖ ≤ ρ ^ e := by
            intro e
            induction e with
            | zero => simp
            | succ d ihd =>
              rw [pow_succ, pow_succ]
              have hbase : ‖w - ι (weightPoint p (ghostWeight p a s k : ℤ))‖ ≤ ρ := by
                rw [sub_eq_add_neg]
                refine (IsUltrametricDist.norm_add_le_max _ _).trans
                  (max_le (le_max_left _ _) ?_)
                rw [norm_neg]
                dsimp [ι]
                rw [norm_algebraMap']
                exact (norm_weightPoint_le hp2 _).trans (le_max_right _ _)
              exact (norm_mul_le _ _).trans
                (mul_le_mul ihd hbase (norm_nonneg _) (pow_nonneg hρ_pos.le d))
          exact hpow_le _
        exact (norm_mul_le _ _).trans
          (mul_le_mul hk_le ihS (norm_nonneg _) (pow_nonneg hρ_pos.le _))
    exact hprod_bound _
  rw [PowerSeries.isRestricted_iff']
  obtain ⟨K_exp, hK_lt⟩ := exists_pow_lt_of_lt_one (div_pos hρ_pos hr) hρ_lt_one
  have hKr_le : ρ ^ K_exp * r ≤ ρ := by
    have := (lt_div_iff₀ hr).mp hK_lt; linarith
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt_one)
  filter_upwards [Filter.eventually_ge_atTop (2 * K_exp + 3)] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le n)),
    coeff_evalGhostSeries]
  have hdeg_ge : (K_exp + 1) * n ≤ (ghostCoeffPoly p a s n).natDegree := by
    have hq := hdeg_quad n
    have hkn : (K_exp + 1) * n ≤ n * (n - 1) / 2 := by
      rcases n with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]
        have hm_ge : 2 * (K_exp + 1) ≤ m := by omega
        have hmul := Nat.mul_le_mul_left (m + 1) hm_ge
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
    exact hkn.trans hq
  calc
    ‖Polynomial.eval₂ ι w (ghostCoeffPoly p a s n)‖ * r ^ n
      ≤ ρ ^ (ghostCoeffPoly p a s n).natDegree * r ^ n :=
        mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg hr.le n)
    _ ≤ ρ ^ ((K_exp + 1) * n) * r ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hdeg_ge)
          (pow_nonneg hr.le n)
    _ = (ρ ^ K_exp * ρ * r) ^ n := by rw [pow_mul, pow_succ, ← mul_pow]
    _ ≤ ρ ^ n := by
        have hstep : ρ ^ K_exp * ρ * r ≤ ρ := by
          calc
            ρ ^ K_exp * ρ * r = (ρ ^ K_exp * r) * ρ := by ring
            _ ≤ ρ * 1 := mul_le_mul hKr_le hρ_lt_one.le hρ_pos.le hρ_pos.le
            _ = ρ := mul_one ρ
        exact pow_le_pow_left₀ (by positivity) hstep n

/-- **Atkin–Lehner slope pairing, sharpened Gouvêa bound, and punctured ghost duality** (proved
unconditionally under standard Lean axioms from `ghostAtkinLehnerPairing`, `ghostGouveaSharpBound`,
and `ghostPuncturedDuality`): for `p ≥ 7`, `1 ≤ a ≤ p - 4`, and `s < p - 1`:
1. at every classical weight `k₀ ≥ 2` with `k₀ ≢ k_ε (mod p - 1)` and `0 ≤ i < d_{k₀}^Iw`, setting
   `s'' = {k₀ - 2 - a - s}`, the `i`-th slope at `(s, k₀)` and `(d_{k₀}^Iw - 1 - i)`-th slope at
   `(s'', k₀)` sum to `k₀ - 1`;
2. at `k = k_ε + (p - 1) k_•` and `0 ≤ i < d_k^ur`, the `i`-th ghost slope is bounded by
   `((p - 1) / 2) * (d_k^ur - 1) - δ_ε + β_{[d_k^ur - 1]} ≤
   ⌊(k - 1 - min(a + 1, p - 2 - a)) / (p + 1)⌋`;
3. for `2 * ℓ ≤ d_k^new`, `v_p(g_{d_k^Iw - d_k^ur - ℓ, k̂}(w_k)) - v_p(g_{d_k^ur + ℓ, k̂}(w_k)) =
   (k - 2) * (d_k^new / 2 - ℓ)`. -/
theorem ltxz_ghost_al_gouvea_and_duality
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    (∀ (k₀ : ℤ) (i : ℕ), 2 ≤ k₀ → (k₀ - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) ≠ 0 →
      i < (iwahoriClassicalRank p a s k₀).toNat →
      ghostClassicalSlope p a s k₀ i +
        ghostClassicalSlope p a (modSubOne p (k₀ - 2 - (a : ℤ) - (s : ℤ))) k₀
          ((iwahoriClassicalRank p a s k₀).toNat - 1 - i) =
        (k₀ : ℝ) - 1) ∧
    (∀ k_bullet i : ℕ, (i : ℤ) < unramifiedClassicalRank p a s k_bullet →
      ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i ≤
        ((p : ℝ) - 1) / 2 * ((unramifiedClassicalRank p a s k_bullet : ℝ) - 1) -
          (deltaShift p a s : ℝ) +
          gouveaBetaShift p a s (unramifiedClassicalRank p a s k_bullet - 1).toNat ∧
      ((p : ℝ) - 1) / 2 * ((unramifiedClassicalRank p a s k_bullet : ℝ) - 1) -
          (deltaShift p a s : ℝ) +
          gouveaBetaShift p a s (unramifiedClassicalRank p a s k_bullet - 1).toNat ≤
        ((((ghostWeight p a s k_bullet : ℤ) - 1 -
          min ((a : ℤ) + 1) ((p : ℤ) - 2 - (a : ℤ))) / ((p : ℤ) + 1) : ℤ) : ℝ)) ∧
    (∀ k_bullet ℓ : ℕ, 2 * (ℓ : ℤ) ≤ newClassicalRank p a s k_bullet →
      (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s
            ((2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k_bullet - (ℓ : ℤ)).toNat) {k_bullet}).eval
            (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ -
      (padicNormAddVal p ℚ_[p]
        (((ghostHatFactor p a s
            ((unramifiedClassicalRank p a s k_bullet + (ℓ : ℤ)).toNat) {k_bullet}).eval
            (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
        ((ghostWeight p a s k_bullet : ℝ) - 2) *
          ((newClassicalRank p a s k_bullet : ℝ) / 2 - (ℓ : ℝ))) :=
  ⟨PaperLib.ModularForm.GhostSeries.ghostAtkinLehnerPairing p hp ha1 ha2 hs,
   PaperLib.ModularForm.GhostSeries.ghostGouveaSharpBound p hp ha1 ha2 hs,
   PaperLib.ModularForm.GhostSeries.ghostPuncturedDuality p hp ha1 ha2 hs⟩

example : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ghostClassicalSlope 7 2 0 11 0 + ghostClassicalSlope 7 2 (modSubOne 7 (11 - 2 - 2 - 0)) 11
      ((iwahoriClassicalRank 7 2 0 11).toNat - 1 - 0) = (11 : ℝ) - 1 ∧
    (ghostClassicalSlope 7 2 0 (ghostWeight 7 2 0 5 : ℤ) 1 ≤
        ((7 : ℝ) - 1) / 2 * ((unramifiedClassicalRank 7 2 0 5 : ℝ) - 1) -
          (deltaShift 7 2 0 : ℝ) +
          gouveaBetaShift 7 2 0 (unramifiedClassicalRank 7 2 0 5 - 1).toNat ∧
      ((7 : ℝ) - 1) / 2 * ((unramifiedClassicalRank 7 2 0 5 : ℝ) - 1) -
          (deltaShift 7 2 0 : ℝ) +
          gouveaBetaShift 7 2 0 (unramifiedClassicalRank 7 2 0 5 - 1).toNat ≤
        ((((ghostWeight 7 2 0 5 : ℤ) - 1 -
          min ((2 : ℤ) + 1) ((7 : ℤ) - 2 - (2 : ℤ))) / ((7 : ℤ) + 1) : ℤ) : ℝ)) ∧
    (padicNormAddVal 7 ℚ_[7] (((ghostHatFactor 7 2 0 ((2 * ((1 : ℕ) : ℤ) + 2 -
      2 * deltaShift 7 2 0 - unramifiedClassicalRank 7 2 0 1 - ((0 : ℕ) : ℤ)).toNat) {1}).eval
      (weightPoint 7 (ghostWeight 7 2 0 1 : ℤ)) : ℤ_[7]) : ℚ_[7])).untop₀ -
    (padicNormAddVal 7 ℚ_[7] (((ghostHatFactor 7 2 0 ((unramifiedClassicalRank 7 2 0 1 +
      ((0 : ℕ) : ℤ)).toNat) {1}).eval (weightPoint 7 (ghostWeight 7 2 0 1 : ℤ)) : ℤ_[7]) :
      ℚ_[7])).untop₀ =
      ((ghostWeight 7 2 0 1 : ℝ) - 2) * ((newClassicalRank 7 2 0 1 : ℝ) / 2 - ((0 : ℕ) : ℝ)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := ltxz_ghost_al_gouvea_and_duality 7 (a := 2) (s := 0) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨h.1 11 0 (by decide) (by simp only [ghostBaseWeight_eq, modSubOne_eq]; decide)
      (by simp only [iwahoriClassicalRank_eq, modSubOne_eq]; decide),
    h.2.1 5 1 (by simp only [unramifiedClassicalRank_eq, urShift1_eq, urShift2_eq, deltaShift_eq,
      modSubOne_eq]; decide),
    h.2.2 1 0 (by simp only [newClassicalRank_eq, unramifiedClassicalRank_eq, urShift1_eq,
      urShift2_eq, deltaShift_eq, modSubOne_eq]; decide)⟩

private lemma unramifiedClassicalRank_nonneg {p a s : ℕ} (hp : 2 < p) (_ha : a < p - 1)
    (hs : s < p - 1) (k_bullet : ℕ) : 0 ≤ unramifiedClassicalRank p a s k_bullet := by
  have hu_lt := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
  have hd1 : deltaShift p a s ≤ 1 := by
    rw [deltaShift_eq]
    have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  have ht1_le : urShift1 p a s ≤ (p : ℤ) + 1 := by rw [urShift1_eq]; split_ifs <;> omega
  have ht2_le : urShift2 p a s ≤ (p : ℤ) + 1 := by rw [urShift2_eq]; split_ifs <;> omega
  rw [unramifiedClassicalRank_eq]
  have h1 : -1 ≤ ((k_bullet : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  have h2 : -1 ≤ ((k_bullet : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  omega

/-- **Ghost duality reflection for `Δ'`** (`Δ'_{k_0, -ℓ} = Δ'_{k_0, ℓ}` for
`2 |ℓ| ≤ d_{k_0}^new`), proved under standard Lean axioms. -/
theorem ghostDeltaPrime_neg_eq {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : 2 * |ℓ| ≤ newClassicalRank p a s k_bullet) :
    ghostDeltaPrime p a s k_bullet (-ℓ) = ghostDeltaPrime p a s k_bullet ℓ := by
  have hnonneg : ∀ m : ℕ, 2 * (m : ℤ) ≤ newClassicalRank p a s k_bullet →
      ghostDeltaPrime p a s k_bullet (-(m : ℤ)) = ghostDeltaPrime p a s k_bullet (m : ℤ) := by
    intro m hm
    set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
      have hnew_def := newClassicalRank_eq p a s k_bullet
      dsimp [L_max]
      omega
    set j : ℕ := L_max - m
    have hj_le : 2 * (j : ℤ) ≤ newClassicalRank p a s k_bullet := by omega
    have hdual := (ltxz_ghost_al_gouvea_and_duality p hp ha1 ha2 hs).2.2 k_bullet j hj_le
    have hur_nn := unramifiedClassicalRank_nonneg (by omega) (by omega) hs k_bullet
    have hnew_def := newClassicalRank_eq p a s k_bullet
    have hidx_pos : (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s k_bullet - (j : ℤ)).toNat =
        ((k_bullet : ℤ) + 1 - deltaShift p a s + (m : ℤ)).toNat := by
      dsimp [j]; omega
    have hidx_neg : (unramifiedClassicalRank p a s k_bullet + (j : ℤ)).toNat =
        ((k_bullet : ℤ) + 1 - deltaShift p a s + -(m : ℤ)).toNat := by
      dsimp [j]; omega
    rw [hidx_pos, hidx_neg] at hdual
    have hsdiff_eq : ∀ idx : ℕ,
        ghostHatFactor p a s idx {k_bullet} =
          ∏ k' ∈ (Finset.range (ghostSupportBound p idx)).erase k_bullet,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s idx k' := by
      intro idx
      rw [ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
    rw [hsdiff_eq, hsdiff_eq] at hdual
    have hrhs_eq : (newClassicalRank p a s k_bullet : ℝ) / 2 - (j : ℝ) = (m : ℝ) := by
      have hm_le : m ≤ L_max := by omega
      have hcast_new : (newClassicalRank p a s k_bullet : ℝ) = 2 * (L_max : ℝ) := by
        exact_mod_cast hnew_even
      have hcast_j : (j : ℝ) = (L_max : ℝ) - (m : ℝ) := by
        dsimp [j]; exact Nat.cast_sub hm_le
      rw [hcast_new, hcast_j]; ring
    rw [hrhs_eq] at hdual
    rw [ghostDeltaPrime_eq, ghostDeltaPrime_eq]
    push_cast
    linarith
  rcases le_or_gt 0 ℓ with h0 | hneg
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [abs_of_nonneg (by positivity)] at hℓ
    exact hnonneg m hℓ
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, ℓ = -(m : ℤ) := ⟨(-ℓ).toNat, by omega⟩
    rw [hm, neg_neg]
    rw [hm, abs_neg, abs_of_nonneg (by positivity)] at hℓ
    exact (hnonneg m hℓ).symm

/-- **Ghost duality reflection for `Δ`** (`Δ_{k_0, -ℓ} = Δ_{k_0, ℓ}` for
`2 |ℓ| ≤ d_{k_0}^new`), proved under standard Lean axioms via `TauCeti.lowerConvexEnvelope_reflect`.
-/
theorem ghostDelta_neg_eq {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : 2 * |ℓ| ≤ newClassicalRank p a s k_bullet) :
    ghostDelta p a s k_bullet (-ℓ) = ghostDelta p a s k_bullet ℓ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have hnew_def := newClassicalRank_eq p a s k_bullet
    by_cases hnn : 0 ≤ newClassicalRank p a s k_bullet
    · dsimp [L_max]; omega
    · exfalso; have := abs_nonneg ℓ; omega
  have hrefl_in : (fun m : ℕ ↦
      if m ≤ 2 * L_max then ghostDeltaPrimeSeq p a s k_bullet (2 * L_max - m) else ⊤) =
      ghostDeltaPrimeSeq p a s k_bullet := by
    funext m
    by_cases hm : m ≤ 2 * L_max
    · have hsub_le : 2 * L_max - m ≤ 2 * L_max := Nat.sub_le _ _
      rw [ite_eq_left hm, ghostDeltaPrimeSeq_apply, ghostDeltaPrimeSeq_apply]
      dsimp only
      have hsub_le' : 2 * L_max - m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := hsub_le
      have hm' : m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := hm
      rw [ite_eq_left hsub_le', ite_eq_left hm', WithTop.coe_eq_coe]
      have hneg_idx :
          (((2 * L_max - m : ℕ) : ℤ) - (L_max : ℤ)) = - ((m : ℤ) - (L_max : ℤ)) := by
        omega
      change ghostDeltaPrime p a s k_bullet (((2 * L_max - m : ℕ) : ℤ) - (L_max : ℤ)) =
        ghostDeltaPrime p a s k_bullet ((m : ℤ) - (L_max : ℤ))
      rw [hneg_idx]
      refine ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_bullet ?_
      have habs_m : |(m : ℤ) - (L_max : ℤ)| ≤ (L_max : ℤ) := by
        rw [abs_le]; omega
      omega
    · rw [ite_eq_right hm, ghostDeltaPrimeSeq_apply]
      dsimp only
      have hm' : ¬ m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := hm
      rw [ite_eq_right hm']
  have hgt : ∀ m, 2 * L_max < m → ghostDeltaPrimeSeq p a s k_bullet m = ⊤ := by
    intro m hm
    rw [ghostDeltaPrimeSeq_apply]
    dsimp only
    have hm' : ¬ m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := not_le.mpr hm
    rw [ite_eq_right hm']
  have hrefl_env := TauCeti.lowerConvexEnvelope_reflect hgt
  rw [hrefl_in] at hrefl_env
  rw [ghostDelta_eq, ghostDelta_eq, ghostDeltaSeq_eq]
  have hℓ_abs : |ℓ| ≤ (L_max : ℤ) := by
    by_cases hnn : 0 ≤ newClassicalRank p a s k_bullet
    · dsimp [L_max]; omega
    · exfalso; have := abs_nonneg ℓ; omega
  have habs_pair := abs_le.mp hℓ_abs
  set m_pos : ℕ := ((L_max : ℤ) + ℓ).toNat
  have hm_pos_le : m_pos ≤ 2 * L_max := by dsimp [m_pos]; omega
  have hm_neg_eq : ((L_max : ℤ) + -ℓ).toNat = 2 * L_max - m_pos := by dsimp [m_pos]; omega
  change (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
      ((L_max : ℤ) + -ℓ).toNat).untop₀ =
    (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) m_pos).untop₀
  rw [hm_neg_eq]
  have heval := congrFun hrefl_env m_pos
  simp only [hm_pos_le, ↓reduceIte] at heval
  rw [← heval]

/-- **Classical Iwahori vertex theorem for ghost series** (proved unconditionally under standard
Lean axioms): for `p ≥ 7`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and `k ≥ 2` with
`d = d_k^Iw(ε · (1 × ω^{2 - k})) ≥ 1`, `(d, v_p(g_d(w_k)))` is a vertex of
`NP(G_{a, s}(w_k, -))`. -/
theorem isGhostPolygonVertex_at_iwahoriRank {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k : ℤ} (hk : 2 ≤ k)
    (hd1 : 1 ≤ iwahoriClassicalRank p a s k) :
    IsGhostPolygonVertex p a s ((weightPoint p k : ℤ_[p]) : ℚ_[p])
      (iwahoriClassicalRank p a s k).toNat := by
  have hp2 : 2 < p := by omega
  set d : ℕ := (iwahoriClassicalRank p a s k).toNat
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  set w_k : ℚ_[p] := ((weightPoint p k : ℤ_[p]) : ℚ_[p])
  have hw_lt1 : ‖w_k‖ < 1 :=
    (norm_weightPoint_le (by omega) k).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hadm_wk : TauCeti.IsAdmissible
      (fun j ↦ padicNormAddVal p ℚ_[p]
        ((evalGhostSeries p a s ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
          w_k).coeff j)) := by
    refine TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun j ↦ ?_⟩
    rw [coeff_evalGhostSeries]
    set cj := Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
      (ghostCoeffPoly p a s j)
    by_cases hcj : cj = 0
    · simp [hcj]
    · rw [padicNormAddVal_apply_of_ne_zero hcj, zero_mul, add_zero, WithTop.coe_le_coe]
      have hnorm_cj : ‖cj‖ ≤ 1 := by
        dsimp [cj]
        rw [ghostCoeffPoly_eq]
        let φ := Polynomial.eval₂RingHom
          ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
        change ‖φ _‖ ≤ 1
        rw [map_prod, norm_prod]
        have h1 : ∀ S : Finset ℕ,
            (∏ kb ∈ S, ‖φ ((Polynomial.X -
                Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                  ghostExp p a s j kb)‖) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert kb S hkb ih =>
            rw [Finset.prod_insert hkb]
            have hfk : ‖φ ((Polynomial.X -
                Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                  ghostExp p a s j kb)‖ ≤ 1 := by
              dsimp [φ]
              simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
                Polynomial.eval₂_C, RingHom.comp_apply, RingHom.id_apply, norm_pow]
              refine pow_le_one₀ (norm_nonneg _) ?_
              rw [sub_eq_add_neg]
              refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw_lt1.le ?_)
              rw [norm_neg]
              change ‖((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])‖ ≤ 1
              rw [PadicInt.norm_coe]
              exact PadicInt.norm_le_one _
            exact (mul_le_mul hfk ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              zero_le_one).trans (by norm_num)
        exact h1 _
      exact div_nonneg
        (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg cj) hnorm_cj))
        (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).le
  have hfin : ∀ m : ℕ, ghostNewtonPolygon p a s w_k m ≠ ⊤ := by
    intro m
    rcases m with _ | m'
    · rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
        TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm_wk (fun i hi ↦ by omega),
        coeff_evalGhostSeries, ghostCoeffPoly_zero, Polynomial.eval₂_one, AddValuation.map_one]
      exact WithTop.coe_ne_top
    · obtain ⟨N, hN_ge, P, Q, hPQ⟩ :=
        exists_isCoprime_ghostCoeffPoly (a := a) (s := s) hp2 (by omega) hs (m' + 1)
      have heval_PQ := congrArg (Polynomial.eval w_k) hPQ
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_map] at heval_PQ
      have hor_ne : Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k
            (ghostCoeffPoly p a s (m' + 1)) ≠ 0 ∨
          Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) w_k (ghostCoeffPoly p a s N) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2] at heval_PQ
        norm_num at heval_PQ
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
        TauCeti.lowerConvexEnvelope_ne_top_iff hadm_wk]
      rcases hor_ne with hne1 | hneN
      · refine ⟨0, Nat.zero_le _, m' + 1, le_rfl, by simp, ?_⟩
        rw [coeff_evalGhostSeries]
        have hne1' :
            Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
              (ghostCoeffPoly p a s (m' + 1)) ≠ 0 := by simpa using hne1
        rw [padicNormAddVal_apply_of_ne_zero hne1']
        exact WithTop.coe_ne_top
      · refine ⟨0, Nat.zero_le _, N, hN_ge, by simp, ?_⟩
        rw [coeff_evalGhostSeries]
        have hneN' :
            Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) w_k
              (ghostCoeffPoly p a s N) ≠ 0 := by simpa using hneN
        rw [padicNormAddVal_apply_of_ne_zero hneN']
        exact WithTop.coe_ne_top
  rw [isGhostPolygonVertex_iff]
  refine ⟨hd_pos, hfin (d - 1), hfin (d + 1), ?_⟩
  dsimp [w_k]
  rw [← ghostClassicalSlope_eq, ← ghostClassicalSlope_eq]
  have hslope_zero_iff : ∀ (ss : ℕ), ss < p - 1 → ∀ (kk : ℤ),
      0 ≤ ghostClassicalSlope p a ss kk 0 ∧
        (ss ≠ 0 → 0 < ghostClassicalSlope p a ss kk 0) := by
    intro ss hss kk
    set wk : ℚ_[p] := ((weightPoint p kk : ℤ_[p]) : ℚ_[p])
    have hwk_le : ‖wk‖ ≤ (p : ℝ)⁻¹ := norm_weightPoint_le (by omega) kk
    set seq : ℕ → WithTop ℝ := fun n ↦
      padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk
          (ghostCoeffPoly p a ss n))
    have hval_ge_deg : ∀ n : ℕ,
        (((ghostCoeffPoly p a ss n).natDegree : ℝ) : WithTop ℝ) ≤ seq n := by
      intro n
      dsimp only [seq]
      set cn := Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk
        (ghostCoeffPoly p a ss n)
      by_cases hcn : cn = 0
      · simp [hcn]
      · rw [padicNormAddVal_apply_of_ne_zero hcn, WithTop.coe_le_coe]
        have hcn_norm : ‖cn‖ ≤ ((p : ℝ)⁻¹) ^ (ghostCoeffPoly p a ss n).natDegree := by
          dsimp [cn]
          rw [natDegree_ghostCoeffPoly, ghostCoeffPoly_eq]
          let φ := Polynomial.eval₂RingHom
            ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk
          change ‖φ _‖ ≤ _
          rw [map_prod, norm_prod]
          have h1 : ∀ S : Finset ℕ,
              (∏ kb ∈ S, ‖φ ((Polynomial.X -
                  Polynomial.C (weightPoint p (ghostWeight p a ss kb : ℤ))) ^
                    ghostExp p a ss n kb)‖) ≤
                ((p : ℝ)⁻¹) ^ (∑ kb ∈ S, ghostExp p a ss n kb) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert kb S hkb ih =>
              rw [Finset.prod_insert hkb, Finset.sum_insert hkb, pow_add]
              have hfk : ‖φ ((Polynomial.X -
                  Polynomial.C (weightPoint p (ghostWeight p a ss kb : ℤ))) ^
                    ghostExp p a ss n kb)‖ ≤ ((p : ℝ)⁻¹) ^ ghostExp p a ss n kb := by
                dsimp [φ]
                simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
                  Polynomial.eval₂_C, RingHom.comp_apply, RingHom.id_apply, norm_pow]
                refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
                rw [sub_eq_add_neg]
                refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hwk_le ?_)
                rw [norm_neg]
                exact norm_weightPoint_le (by omega) _
              exact mul_le_mul hfk ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
          exact h1 _
        have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
        have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
        rw [le_div_iff₀ hlogp]
        have hlog_le := Real.log_le_log (norm_pos_iff.mpr hcn) hcn_norm
        rw [Real.log_pow, Real.log_inv] at hlog_le
        linarith
    have hadm : TauCeti.IsAdmissible seq :=
      TauCeti.isAdmissible_iff.mpr
        ⟨0, 0, fun n ↦ (WithTop.coe_le_coe.mpr (by simp)).trans (hval_ge_deg n)⟩
    have h0_eq : TauCeti.lowerConvexEnvelope seq 0 = 0 := by
      rw [TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (fun i hi ↦ by omega)]
      simp [seq]
    have h0_nn : (0 : WithTop ℝ) ≤ TauCeti.lowerConvexEnvelope seq 1 := by
      have hle := TauCeti.le_lowerConvexEnvelope (TauCeti.isConvexSeq_affine 0 0)
        (fun n ↦ (WithTop.coe_le_coe.mpr (by simp)).trans (hval_ge_deg n)) 1
      simpa using hle
    have h1_ne : TauCeti.lowerConvexEnvelope seq 1 ≠ ⊤ := by
      obtain ⟨N, _, P, Q, hPQ⟩ :=
        exists_isCoprime_ghostCoeffPoly (a := a) (s := ss) hp2 (by omega) hss 1
      have hev := congrArg (Polynomial.eval wk) hPQ
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_map] at hev
      rw [TauCeti.lowerConvexEnvelope_ne_top_iff hadm]
      by_cases hc1 : Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) wk (ghostCoeffPoly p a ss 1) = 0
      · have hcN :
            Polynomial.eval₂ (algebraMap ℤ_[p] ℚ_[p]) wk (ghostCoeffPoly p a ss N) ≠ 0 := by
          intro h0; rw [hc1, h0] at hev; norm_num at hev
        refine ⟨0, Nat.zero_le 1, N, by omega, by simp [seq], ?_⟩
        dsimp only [seq]
        have hcN' : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk
            (ghostCoeffPoly p a ss N) ≠ 0 := by simpa using hcN
        rw [padicNormAddVal_apply_of_ne_zero hcN']
        exact WithTop.coe_ne_top
      · refine ⟨0, Nat.zero_le 1, 1, le_rfl, by simp [seq], ?_⟩
        dsimp only [seq]
        have hc1' : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk
            (ghostCoeffPoly p a ss 1) ≠ 0 := by simpa using hc1
        rw [padicNormAddVal_apply_of_ne_zero hc1']
        exact WithTop.coe_ne_top
    have hsl0_eq : ghostClassicalSlope p a ss kk 0 =
        (TauCeti.lowerConvexEnvelope seq 1).untop₀ := by
      rw [ghostClassicalSlope_eq, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def,
        TauCeti.unitSlope_def]
      simp_rw [coeff_evalGhostSeries]
      change (TauCeti.lowerConvexEnvelope seq 1).untop₀ -
        (TauCeti.lowerConvexEnvelope seq 0).untop₀ = _
      rw [h0_eq, WithTop.untop₀_zero, sub_zero]
    rw [hsl0_eq]
    refine ⟨?_, fun hss0 ↦ ?_⟩
    · rw [← WithTop.coe_untop₀_of_ne_top h1_ne, ← WithTop.coe_zero, WithTop.coe_le_coe] at h0_nn
      exact h0_nn
    · have hdeg_ge_n : ∀ n : ℕ, n ≤ (ghostCoeffPoly p a ss n).natDegree := by
        intro n
        rcases n with _ | m
        · simp
        · have hdeg1_ne :=
            ((PaperLib.ModularForm.GhostSeries.ghostCoeffPoly_natDegree_eq_zero_iff
              p hp ha1 ha2 hss 1 le_rfl).not.mpr (fun h ↦ hss0 h.1))
          have hstrict :=
            PaperLib.ModularForm.GhostSeries.ghostCoeffPoly_natDegree_increment_strictMono
              p hp ha1 ha2 hss
          have hinc_pos : ∀ j : ℕ,
              1 ≤ ((ghostCoeffPoly p a ss (j + 1)).natDegree : ℤ) -
                (ghostCoeffPoly p a ss j).natDegree := by
            intro j
            induction j with
            | zero => simp; omega
            | succ r ihr =>
              have hlt : ((ghostCoeffPoly p a ss (r + 1)).natDegree : ℤ) -
                  (ghostCoeffPoly p a ss r).natDegree + 1 ≤
                  ((ghostCoeffPoly p a ss (r + 1 + 1)).natDegree : ℤ) -
                  (ghostCoeffPoly p a ss (r + 1)).natDegree := hstrict (Nat.lt_succ_self r)
              omega
          clear hdeg1_ne hstrict
          induction m with
          | zero => have := hinc_pos 0; simp at this; omega
          | succ r ihr => have := hinc_pos (r + 1); omega
      have h1_ge : ((0 + 1 * ((1 : ℕ) : ℝ) : ℝ) : WithTop ℝ) ≤
          TauCeti.lowerConvexEnvelope seq 1 :=
        TauCeti.le_lowerConvexEnvelope (TauCeti.isConvexSeq_affine 0 1)
          (fun n ↦ (WithTop.coe_le_coe.mpr (by
            have hn_le : (n : ℝ) ≤ ((ghostCoeffPoly p a ss n).natDegree : ℝ) :=
              Nat.cast_le.mpr (hdeg_ge_n n)
            linarith)).trans (hval_ge_deg n)) 1
      rw [← WithTop.coe_untop₀_of_ne_top h1_ne, WithTop.coe_le_coe] at h1_ge
      push_cast at h1_ge
      linarith
  set s' := modSubOne p ((s : ℤ) + 1 - k)
  have hs'_lt : s' < p - 1 := modSubOne_lt hp2 _
  have htheta := PaperLib.ModularForm.GhostSeries.ghostThetaShift p hp ha1 ha2 hs k 0 hk
  rw [add_zero] at htheta
  obtain ⟨hsl'_nn, hsl'_pos⟩ := hslope_zero_iff s' hs'_lt (2 - k)
  by_cases hcong : (k - (ghostBaseWeight p a s : ℤ)) % ((p : ℤ) - 1) = 0
  · have hk_ge_base : (ghostBaseWeight p a s : ℤ) ≤ k := by
      have hgb := ghostBaseWeight_eq p a s
      have := modSubOne_lt hp2 ((a : ℤ) + 2 * (s : ℤ))
      by_contra hlt
      have hk_sub_neg :
          -(p : ℤ) + 2 ≤ k - (2 + (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ)) ∧
            k - (2 + (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ)) < 0 := by omega
      have hdiv := Int.dvd_of_emod_eq_zero hcong
      rcases hdiv with ⟨c, hc⟩
      rw [hgb] at hc
      rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
      · have : ((p : ℤ) - 1) * c ≤ -((p : ℤ) - 1) := by nlinarith
        omega
      · omega
      · have : 0 < ((p : ℤ) - 1) * c := by nlinarith
        omega
    set kb : ℕ := ((k - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1)).toNat
    have hk_eq : k = (ghostWeight p a s kb : ℤ) := by
      have hdiv := Int.emod_def (k - (ghostBaseWeight p a s : ℤ)) ((p : ℤ) - 1)
      rw [hcong] at hdiv
      have hnn : 0 ≤ (k - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1) :=
        Int.ediv_nonneg (by omega) (by omega)
      rw [ghostWeight_eq]
      have hkb_z : (kb : ℤ) = (k - (ghostBaseWeight p a s : ℤ)) / ((p : ℤ) - 1) :=
        Int.toNat_of_nonneg hnn
      have hp1_c : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      push_cast; rw [hp1_c, hkb_z]; linarith
    have hd_eq : (d : ℤ) = 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s := by
      have hiw := iwahoriClassicalRank_at_ghostWeight (a := a) hp2 hs kb
      rw [← hk_eq] at hiw
      dsimp [d]; omega
    rcases lt_or_ge 0 (unramifiedClassicalRank p a s kb) with hur_pos | hur_le0
    · have hpstab :=
        PaperLib.ModularForm.GhostSeries.ghostCongruentAtkinLehnerPairing
          p hp ha1 ha2 hs kb 0 hur_pos
      have hidx_d : (2 * (kb : ℤ) + 2 - 2 * deltaShift p a s).toNat - 1 - 0 = d - 1 := by omega
      have hk_cast_r : (ghostWeight p a s kb : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq.symm
      rw [hidx_d, ← hk_eq, hk_cast_r] at hpstab
      have hsl0_nn := (hslope_zero_iff s hs k).1
      by_cases hs0 : s = 0
      · have hs'_ne0 : s' ≠ 0 := by
          subst hs0
          dsimp [s']
          rw [hk_eq, ghostWeight_eq, ghostBaseWeight_eq]
          have ha_lt : modSubOne p ((a : ℤ) + 2 * ((0 : ℕ) : ℤ)) = a := by
            simpa using modSubOne_natCast_of_lt (p := p) (n := a) (by omega)
          rw [ha_lt]
          intro hs'0
          have hce := coe_modSubOne_eq_emod hp2
            (1 - ((2 + a + (p - 1) * kb : ℕ) : ℤ))
          rw [hs'0] at hce
          have hdvd : ((p : ℤ) - 1) ∣ - ((a : ℤ) + 1) - ((p - 1 : ℕ) : ℤ) * (kb : ℤ) := by
            refine Int.dvd_of_emod_eq_zero ?_
            convert hce.symm using 2; push_cast; ring
          have hdvd_a1 : ((p : ℤ) - 1) ∣ (a : ℤ) + 1 := by
            have hp1_c : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
            rw [hp1_c] at hdvd
            have h1 : ((p : ℤ) - 1) ∣ ((p : ℤ) - 1) * (kb : ℤ) := dvd_mul_right _ _
            have h2 := dvd_add hdvd h1
            have h3 : -((a : ℤ) + 1) - ((p : ℤ) - 1) * (kb : ℤ) + ((p : ℤ) - 1) * (kb : ℤ) =
                - ((a : ℤ) + 1) := by ring
            rw [h3] at h2
            exact dvd_neg.mp h2
          have hnat_dvd : (p - 1) ∣ (a + 1) := by
            have hp1_c : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
            exact Int.natCast_dvd_natCast.mp (by rw [hp1_c]; simpa using hdvd_a1)
          have := Nat.le_of_dvd (by omega) hnat_dvd
          omega
        have hgt := hsl'_pos hs'_ne0
        linarith
      · have hgt0 := (hslope_zero_iff s hs k).2 hs0
        linarith
    · have hur0 : unramifiedClassicalRank p a s kb = 0 :=
        le_antisymm hur_le0 (unramifiedClassicalRank_nonneg hp2 (by omega) hs kb)
      have hnew_sl :=
        PaperLib.ModularForm.GhostSeries.ghostNewformClassicalSlope
          p hp ha1 ha2 hs kb (d - 1) (by omega) (by omega)
      rw [← hk_eq] at hnew_sl
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_cast : ((ghostWeight p a s kb : ℝ) - 2) / 2 = ((k : ℝ) - 2) / 2 := by
        have : (ghostWeight p a s kb : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq.symm
        rw [this]
      linarith
  · set s'' := modSubOne p (k - 2 - (a : ℤ) - (s : ℤ))
    have hs''_lt : s'' < p - 1 := modSubOne_lt hp2 _
    have hal := (ltxz_ghost_al_gouvea_and_duality p hp ha1 ha2 hs).1 k (d - 1) hk hcong
      (by omega)
    have hsub0 : d - 1 - (d - 1) = 0 := Nat.sub_self _
    rw [hsub0] at hal
    obtain ⟨hsl''_nn, hsl''_pos⟩ := hslope_zero_iff s'' hs''_lt k
    have hnot_both : ¬ (s' = 0 ∧ s'' = 0) := by
      rintro ⟨hs'0, hs''0⟩
      have hm1 : ((s : ℤ) + 1 - k) % ((p : ℤ) - 1) = 0 := by
        have := coe_modSubOne_eq_emod hp2 ((s : ℤ) + 1 - k)
        dsimp [s'] at hs'0; omega
      have hm2 : (k - 2 - (a : ℤ) - (s : ℤ)) % ((p : ℤ) - 1) = 0 := by
        have := coe_modSubOne_eq_emod hp2 (k - 2 - (a : ℤ) - (s : ℤ))
        dsimp [s''] at hs''0; omega
      have hdvd1 := Int.dvd_of_emod_eq_zero hm1
      have hdvd2 := Int.dvd_of_emod_eq_zero hm2
      have hsum_dvd := dvd_add hdvd1 hdvd2
      have hsum_eq :
          ((s : ℤ) + 1 - k) + (k - 2 - (a : ℤ) - (s : ℤ)) = - ((a : ℤ) + 1) := by ring
      rw [hsum_eq] at hsum_dvd
      have hdvd_a1 : ((p : ℤ) - 1) ∣ (a : ℤ) + 1 := dvd_neg.mp hsum_dvd
      have hnat_dvd : (p - 1) ∣ (a + 1) := by
        have hp1_c : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        exact Int.natCast_dvd_natCast.mp (by rw [hp1_c]; simpa using hdvd_a1)
      have := Nat.le_of_dvd (by omega) hnat_dvd
      omega
    by_cases hs'0 : s' = 0
    · have hs''_ne : s'' ≠ 0 := fun h ↦ hnot_both ⟨hs'0, h⟩
      have := hsl''_pos hs''_ne
      linarith
    · have := hsl'_pos hs'0
      linarith

/-- **Liu–Truong–Xiao–Zhao `Δ - Δ'` quadratic lower bounds** (proved unconditionally under standard
Lean axioms via `PaperLib.ModularForm.GhostSeries.ghostDelta_sub_deltaPrime_bounds`): for `p ≥ 7`,
`1 ≤ a ≤ p - 4`, `s < p - 1`, and `k_bullet : ℕ`:
1. for `ℓ ≤ ℓ' ≤ ℓ''` with `ℓ < ℓ''`, `2 * ℓ'' ≤ d_k^new`, `(ℓ, ℓ', ℓ'') ≠ (0, 1, 1)`, and any
   `k'_bullet ≠ k_bullet` such that `d_{k'}^ur` or `d_{k'}^Iw - d_{k'}^ur` lies in
   `[1/2 d_k^Iw - ℓ', 1/2 d_k^Iw + ℓ']`,
   `Δ_{k, ℓ''} - Δ'_{k, ℓ} - (ℓ'' - ℓ') v_p(w_k - w_{k'}) ≥
   (ℓ' - ℓ) ⌊log((p + 1) ℓ'') / log p + 1⌋ + (ℓ''^2 - ℓ^2) / 2`;
2. for all `0 ≤ ℓ < ℓ''` with `2 * ℓ'' ≤ d_k^new`,
   `Δ_{k, ℓ''} - Δ'_{k, ℓ} ≥ (ℓ''^2 - ℓ^2) / 2 + 1`.

Published source: R. Liu, N. X. Truong, L. Xiao, and B. Zhao, *Peking Math. J.* **7** (2024),
247–344, Corollary 5.10. -/
theorem ltxz_ghost_delta_sub_delta_prime
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet : ℕ) :
    (∀ (ℓ ℓ' ℓ'' k'_bullet : ℕ), ℓ ≤ ℓ' → ℓ' ≤ ℓ'' → ℓ < ℓ'' →
      2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s k_bullet →
      ¬ (ℓ = 0 ∧ ℓ' = 1 ∧ ℓ'' = 1) →
      k'_bullet ≠ k_bullet →
      (|unramifiedClassicalRank p a s k'_bullet - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤
          (ℓ' : ℤ) ∨
        |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'_bullet) -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (ℓ' : ℤ)) →
      ((ℓ' - ℓ : ℕ) : ℝ) *
          ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) +
        (((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2) ≤
      ghostDelta p a s k_bullet (ℓ'' : ℤ) - ghostDeltaPrime p a s k_bullet (ℓ : ℤ) -
        ((ℓ'' - ℓ' : ℕ) : ℝ) *
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) ∧
    (∀ (ℓ ℓ'' : ℕ), ℓ < ℓ'' → 2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s k_bullet →
      (((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2) + 1 ≤
        ghostDelta p a s k_bullet (ℓ'' : ℤ) - ghostDeltaPrime p a s k_bullet (ℓ : ℤ)) :=
  PaperLib.ModularForm.GhostSeries.ghostDelta_sub_deltaPrime_bounds p hp ha1 ha2 hs k_bullet

/-- **Liu–Truong–Xiao–Zhao near-Steinberg vertex characterization, interval nestedness, and
multiplicity linearity** (`[LTXZ24]`, Proposition 5.16, Theorem 5.19, and Proposition 5.26):
for `p ≥ 7`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and any ultrametric normed `ℚ_[p]`-field `K` and
`w_star : K` with `‖w_star‖ < 1`:
1. (Exclusion) if `L = nearSteinbergRadius p a s w_star k_bullet ≥ 1` and `k'_bullet ≠ k_bullet`
   satisfies `Δ_{k, L} - Δ_{k, L - 1} ≤ v_p(w_{k'} - w_k)`, then `1/2 d_{k'}^Iw` lies outside
   `[1/2 d_k^Iw - L, 1/2 d_k^Iw + L]` and `d_{k'}^ur, d_{k'}^Iw - d_{k'}^ur` lie outside
   `(1/2 d_k^Iw - L, 1/2 d_k^Iw + L)`;
2. (Vertex iff non-near-Steinberg) for `1 ≤ n`, `(n, v_p(g_n(w_⋆)))` is a vertex of
   `NP(G(w_⋆, -))` iff `(n : ℝ) ∉ ⋃ k_bullet, nearSteinbergInterval p a s w_star k_bullet`;
3. (Nestedness) any two near-Steinberg open intervals `nearSteinbergInterval p a s w_star k₁` and
   `nearSteinbergInterval p a s w_star k₂` are either disjoint or nested;
4. (`\underline{Δ}_{k_0}` non-vertex criterion) for `0 ≤ ℓ < (d_{k_0}^new / 2).toNat`,
   `¬ IsGhostDeltaVertex p a s k₀ ℓ` iff `1/2 d_{k_0}^Iw + ℓ ∈ nS_{w_{k_0}, k₁}` for some
   `k₁ > k₀`, iff `1/2 d_{k_0}^Iw - ℓ ∈ nS_{w_{k_0}, k₂}` for some `k₂ < k₀`;
5. (Linearity on `\overline{nS}`) under the hypothesis of (1),
   `n' ↦ (ghostExp p a s n' k'_bullet : ℤ)` is affine-linear on `[1/2 d_k^Iw - L, 1/2 d_k^Iw + L]`.

Proved unconditionally under standard Lean axioms from `ltxz_ghost_delta_sub_delta_prime`,
`PaperLib.ModularForm.GhostSeries.ghostCoeffPoly_natDegree_increment_strictMono`,
`ghostDeltaPrime_neg_eq`, and `ghostDelta_neg_eq`. -/
theorem ltxz_ghost_near_steinberg_vertices
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {w_star : K} (hw : ‖w_star‖ < 1) :
    (∀ k_bullet k'_bullet : ℕ, k'_bullet ≠ k_bullet →
      1 ≤ nearSteinbergRadius p a s w_star k_bullet →
      ghostDeltaIncrement p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet) ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
      |(k'_bullet : ℤ) - (k_bullet : ℤ)| > (nearSteinbergRadius p a s w_star k_bullet : ℤ) ∧
        |unramifiedClassicalRank p a s k'_bullet -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
            (nearSteinbergRadius p a s w_star k_bullet : ℤ) ∧
        |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'_bullet) -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
            (nearSteinbergRadius p a s w_star k_bullet : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (IsGhostPolygonVertex p a s w_star n ↔
        ¬ ∃ k_bullet : ℕ, (n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet)) ∧
    (∀ k₁ k₂ : ℕ,
      Disjoint (nearSteinbergInterval p a s w_star k₁)
        (nearSteinbergInterval p a s w_star k₂) ∨
      nearSteinbergInterval p a s w_star k₁ ⊆ nearSteinbergInterval p a s w_star k₂ ∨
      nearSteinbergInterval p a s w_star k₂ ⊆ nearSteinbergInterval p a s w_star k₁) ∧
    (∀ k₀ ℓ : ℕ, ℓ < (newClassicalRank p a s k₀ / 2).toNat →
      (¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) ↔
        ∃ k₁ > k₀, (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) ∈
          nearSteinbergInterval p a s
            ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₁) ∧
      (¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) ↔
        ∃ k₂ < k₀, (((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) ∈
          nearSteinbergInterval p a s
            ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₂)) ∧
    (∀ k_bullet k'_bullet : ℕ, k'_bullet ≠ k_bullet →
      1 ≤ nearSteinbergRadius p a s w_star k_bullet →
      ghostDeltaIncrement p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet) ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
      ∃ u v : ℤ, ∀ n' : ℕ,
        |(n' : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤
          (nearSteinbergRadius p a s w_star k_bullet : ℤ) →
        (ghostExp p a s n' k'_bullet : ℤ) = u * (n' : ℤ) + v) :=
  PaperLib.ModularForm.GhostSeries.ghostNearSteinbergVertices p hp ha1 ha2 hs hw

example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let w_star : ℚ_[7] := ((weightPoint 7 (ghostWeight 7 2 0 1 : ℤ) : ℤ_[7]) : ℚ_[7])
    w_star ≠ 0 ∧ ‖w_star‖ < 1 ∧ 1 ≤ nearSteinbergRadius 7 2 0 w_star 1 ∧
      ¬ IsGhostPolygonVertex 7 2 0 w_star 2 ∧
      IsGhostPolygonVertex 7 2 0 w_star 4 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  set w_star : ℚ_[7] := ((weightPoint 7 (ghostWeight 7 2 0 1 : ℤ) : ℤ_[7]) : ℚ_[7])
  have hex := ghostExample_seven_two_table_and_polys (p := 7) rfl
  have hw_ne0 : w_star ≠ 0 := by
    intro h0
    have hcoe : weightPoint 7 (ghostWeight 7 2 0 1 : ℤ) = weightPoint 7 2 := by
      rw [weightPoint_two]
      exact Subtype.ext (by simpa [w_star] using h0)
    have hinj := weightPoint_injective (p := 7) (by omega) hcoe
    have _hw1 : ghostWeight 7 2 0 1 = 10 := hex.2.1.1
    omega
  have hw_lt1 : ‖w_star‖ < 1 :=
    (norm_weightPoint_le (p := 7) (by omega) _).trans_lt
      (inv_lt_one_of_one_lt₀ (by norm_num))
  have hd0 : deltaShift 7 2 0 = 0 := by
    rw [deltaShift_eq, modSubOne_eq]
    norm_num
  have hnew1 : newClassicalRank 7 2 0 1 = 2 := hex.2.1.2.2
  have hmem2 : ((2 : ℕ) : ℝ) ∈ nearSteinbergInterval 7 2 0 w_star 1 := by
    rw [mem_nearSteinbergInterval_nat_iff]
    refine ⟨1, le_rfl, by rw [hnew1]; decide, ?_, Or.inl rfl⟩
    rw [hd0]
    norm_num
  have hrad_ge : 1 ≤ nearSteinbergRadius 7 2 0 w_star 1 := by
    by_contra hlt
    have h0 : nearSteinbergRadius 7 2 0 w_star 1 = 0 := by omega
    have hmem2' := hmem2
    rw [nearSteinbergInterval_eq] at hmem2'
    dsimp only at hmem2'
    rw [ite_eq_left h0] at hmem2'
    exact hmem2'
  have hns := ltxz_ghost_near_steinberg_vertices 7 (a := 2) (s := 0) (by decide) (by decide)
    (by decide) (by decide) hw_lt1
  have hnv2 : ¬ IsGhostPolygonVertex 7 2 0 w_star 2 := by
    intro hvtx
    exact ((hns.2.1 2 (by decide)).mp hvtx) ⟨1, by simpa using hmem2⟩
  have hiw10 : iwahoriClassicalRank 7 2 0 (ghostWeight 7 2 0 1 : ℤ) = 4 := by
    rw [iwahoriClassicalRank_at_ghostWeight (by decide) (by decide) 1, hd0]
    norm_num
  have hv4 : IsGhostPolygonVertex 7 2 0 w_star 4 := by
    have hv := isGhostPolygonVertex_at_iwahoriRank (p := 7) (a := 2) (s := 0) (by decide)
      (by decide) (by decide) (by decide) (k := (ghostWeight 7 2 0 1 : ℤ))
      (by rw [hex.2.1.1]; decide) (by rw [hiw10]; decide)
    rwa [hiw10] at hv
  exact ⟨hw_ne0, hw_lt1, hrad_ge, hnv2, hv4⟩

/-- **Liu–Truong–Xiao–Zhao classical ghost slope multiplicity parity** (`[LTXZ24]`, Corollary 5.24):
for `p ≥ 7`, `1 ≤ a ≤ p - 4`, and `s < p - 1`:
1. every unit slope `μ` of `NP(G(w_k, -))` of multiplicity `1` lies in `ℤ`, and every unit slope of
   multiplicity `≥ 2` has even multiplicity and lies in `a / 2 + ℤ`;
2. on `\underline{Δ}_{k_0}`, every unit slope `μ` of multiplicity `1` satisfies
   `μ + (k_0 - 2) / 2 ∈ ℤ`, and every unit slope of multiplicity `≥ 2` has even multiplicity and
   lies in `ℤ`.

Proved unconditionally under standard Lean axioms from `ltxz_ghost_near_steinberg_vertices`,
`ghostDeltaPrime_neg_eq`, and `ghostDelta_neg_eq`. -/
theorem ltxz_ghost_slope_multiplicity_parity
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    (∀ (k : ℤ) (μ : ℝ) (S_mult : Finset ℕ),
      (∀ i : ℕ, i ∈ S_mult ↔ ghostClassicalSlope p a s k i = μ) →
      1 ≤ S_mult.card →
      (S_mult.card = 1 → ∃ m : ℤ, μ = (m : ℝ)) ∧
      (2 ≤ S_mult.card → Even S_mult.card ∧ ∃ m : ℤ, μ = (a : ℝ) / 2 + (m : ℝ))) ∧
    (∀ (k₀ : ℕ) (μ : ℝ),
      let L_max := (newClassicalRank p a s k₀ / 2).toNat
      let S_mult := (Finset.range (2 * L_max)).filter fun m ↦
        TauCeti.unitSlope (ghostDeltaSeq p a s k₀) m = μ
      1 ≤ S_mult.card →
      (S_mult.card = 1 →
        ∃ m : ℤ, μ + ((ghostWeight p a s k₀ : ℝ) - 2) / 2 = (m : ℝ)) ∧
      (2 ≤ S_mult.card → Even S_mult.card ∧ ∃ m : ℤ, μ = (m : ℝ))) :=
  PaperLib.ModularForm.GhostSeries.ghostSlopeMultiplicityParity p hp ha1 ha2 hs
    (fun hw ↦ ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw)
    (fun k_b _ℓ hℓ ↦ ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_b hℓ)
    (fun k_b _ℓ hℓ ↦ ghostDelta_neg_eq hp ha1 ha2 hs k_b hℓ)

example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∀ i : ℕ, i ∈ ({1, 2} : Finset ℕ) ↔ ghostClassicalSlope 7 2 0 10 i = 4) ∧
      Even ({1, 2} : Finset ℕ).card ∧ (∃ m : ℤ, (4 : ℝ) = (2 : ℝ) / 2 + (m : ℝ)) ∧
      (∃ μ : ℝ,
        let L_max := (newClassicalRank 7 2 0 1 / 2).toNat
        let S_mult := (Finset.range (2 * L_max)).filter fun m ↦
          TauCeti.unitSlope (ghostDeltaSeq 7 2 0 1) m = μ
        S_mult.card = 1 ∧ ∃ m : ℤ, μ + ((ghostWeight 7 2 0 1 : ℝ) - 2) / 2 = (m : ℝ)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hex := ghostExample_seven_two_table_and_polys (p := 7) rfl
  have hgw1 : ghostWeight 7 2 0 1 = 10 := hex.2.1.1
  have _hdur1 : unramifiedClassicalRank 7 2 0 1 = 1 := hex.2.1.2.1
  have hnew1 : newClassicalRank 7 2 0 1 = 2 := hex.2.1.2.2
  have hd0 : deltaShift 7 2 0 = 0 := by rw [deltaShift_eq, modSubOne_eq]; norm_num
  have hpar := ltxz_ghost_slope_multiplicity_parity 7 (a := 2) (s := 0) (by decide) (by decide)
    (by decide) (by decide)
  have hsl0 : ghostClassicalSlope 7 2 0 10 0 = 0 := by
    rw [ghostClassicalSlope_eq]
    exact (ghostNewtonPolygon_zero_unitSlope_companion (p := 7) (a := 2) (by decide) (by decide)
      (by decide) ((norm_weightPoint_le (p := 7) (by decide) 10).trans (by norm_num))).1
  have hsl1 : ghostClassicalSlope 7 2 0 10 1 = 4 := by
    have h := PaperLib.ModularForm.GhostSeries.ghostNewformClassicalSlope 7 (a := 2) (s := 0)
      (by decide) (by decide) (by decide) (by decide) 1 1 (by omega) (by omega)
    rw [hgw1] at h; norm_num at h; exact h
  have hsl2 : ghostClassicalSlope 7 2 0 10 2 = 4 := by
    have h := PaperLib.ModularForm.GhostSeries.ghostNewformClassicalSlope 7 (a := 2) (s := 0)
      (by decide) (by decide) (by decide) (by decide) 1 2 (by omega) (by omega)
    rw [hgw1] at h; norm_num at h; exact h
  have hsl3 : ghostClassicalSlope 7 2 0 10 3 = 9 := by
    have h := PaperLib.ModularForm.GhostSeries.ghostCongruentAtkinLehnerPairing 7 (a := 2) (s := 0)
      (by decide) (by decide) (by decide) (by decide) 1 0 (by omega)
    rw [hgw1, hd0] at h
    norm_num at h
    linarith
  have hmono : ∀ i j : ℕ, i ≤ j →
      ghostClassicalSlope 7 2 0 10 i ≤ ghostClassicalSlope 7 2 0 10 j := by
    set w10 : ℚ_[7] := ((weightPoint 7 10 : ℤ_[7]) : ℚ_[7])
    have hw_le : ‖w10‖ ≤ 1 := (norm_weightPoint_le (p := 7) (by decide) 10).trans (by norm_num)
    have hfin : ∀ m : ℕ, ghostNewtonPolygon 7 2 0 w10 m ≠ ⊤ :=
      PaperLib.ModularForm.GhostSeries.ghostNewtonPolygon_ne_top (by decide) (by decide) (by decide)
        hw_le
    have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon 7 2 0 w10) := by
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
      exact TauCeti.isConvexSeq_lowerConvexEnvelope _
    intro i j hij
    induction j with
    | zero => rw [show i = 0 by omega]
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · refine (ih (by omega)).trans ?_
        rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq, TauCeti.unitSlope_def,
          TauCeti.unitSlope_def]
        have htwo := (TauCeti.isConvexSeq_iff_two_mul_le.mp hconv).2 m (hfin m) (hfin (m + 2))
        linarith
  have hS12 : ∀ i : ℕ, i ∈ ({1, 2} : Finset ℕ) ↔ ghostClassicalSlope 7 2 0 10 i = 4 := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact hsl1
      · exact hsl2
    · intro hi
      by_cases h0 : i = 0
      · subst h0; linarith
      · by_cases h1 : i = 1
        · exact Or.inl h1
        · by_cases h2 : i = 2
          · exact Or.inr h2
          · have hge3 : 3 ≤ i := by omega
            linarith [hmono 3 i hge3]
  obtain ⟨heven, hm_part1⟩ := (hpar.1 10 4 {1, 2} hS12 (by decide)).2 (by decide)
  refine ⟨hS12, heven, hm_part1, ?_⟩
  set μ_d : ℝ := TauCeti.unitSlope (ghostDeltaSeq 7 2 0 1) 1
  have hLmax : (newClassicalRank 7 2 0 1 / 2).toNat = 1 := by rw [hnew1]; decide
  have hΔ_le : ghostDelta 7 2 0 1 0 ≤ ghostDeltaPrime 7 2 0 1 0 :=
    ghostDelta_le_ghostDeltaPrime 2 0 1 (by rw [hLmax]; simp)
  have hΔ_lb : (((1 : ℕ) : ℝ) ^ 2 - ((0 : ℕ) : ℝ) ^ 2) / 2 + 1 ≤
      ghostDelta 7 2 0 1 (1 : ℕ) - ghostDeltaPrime 7 2 0 1 (0 : ℕ) :=
    (ltxz_ghost_delta_sub_delta_prime 7 (a := 2) (s := 0) (by decide) (by decide) (by decide)
      (by decide) 1).2 0 1 (by decide) (by rw [hnew1]; decide)
  have hΔ_sym : ghostDelta 7 2 0 1 (-1) = ghostDelta 7 2 0 1 1 :=
    ghostDelta_neg_eq (p := 7) (a := 2) (s := 0) (by decide) (by decide) (by decide) (by decide) 1
      (by rw [hnew1]; decide)
  have hgd_eq : ∀ j : ℕ, j ≤ 2 →
      (ghostDeltaSeq 7 2 0 1 j).untop₀ = ghostDelta 7 2 0 1 ((j : ℤ) - 1) := by
    intro j _
    rw [ghostDelta_eq]; dsimp only
    rw [hLmax, Nat.cast_one]
    have : ((1 : ℤ) + ((j : ℤ) - 1)).toNat = j := by omega
    rw [this]
  have hμ_pos : 0 < μ_d := by
    dsimp [μ_d]
    rw [TauCeti.unitSlope_def, hgd_eq 2 (by decide), hgd_eq 1 (by decide)]
    norm_num at hΔ_lb ⊢
    linarith
  have hμ0_neg : TauCeti.unitSlope (ghostDeltaSeq 7 2 0 1) 0 = -μ_d := by
    dsimp [μ_d]
    rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, hgd_eq 2 (by decide), hgd_eq 1 (by decide),
      hgd_eq 0 (by decide)]
    norm_num
    linarith
  have hS_d : ((Finset.range (2 * (newClassicalRank 7 2 0 1 / 2).toNat)).filter fun m ↦
      TauCeti.unitSlope (ghostDeltaSeq 7 2 0 1) m = μ_d) = {1} := by
    rw [hLmax]
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hμ⟩
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · linarith
      · rfl
    · rintro rfl
      exact ⟨by decide, rfl⟩
  have hcard_d : ((Finset.range (2 * (newClassicalRank 7 2 0 1 / 2).toNat)).filter fun m ↦
      TauCeti.unitSlope (ghostDeltaSeq 7 2 0 1) m = μ_d).card = 1 := by
    rw [hS_d]; decide
  exact ⟨μ_d, hcard_d, (hpar.2 1 μ_d (by omega)).1 hcard_d⟩

/-- **Unconditional weight-distance criterion** (proved under standard Lean axioms for all `p ≥ 7`):
if `1 ≤ a ≤ p - 4`, `s < p - 1`, `0 < newClassicalRank p a s k_bullet`, and
`k'_bullet ≠ k_bullet`, then setting `γ = ⌊log((p + 1) * (d_k^new / 2)) / log p + 1⌋`, we have
`v_p(w_k - w_{k'}) ≤ γ` whenever:
1. `1/2 d_{k'}^Iw ∈ [d_k^ur, d_k^Iw - d_k^ur]`, or
2. `k'_bullet < k_bullet`, or
3. `d_{k'}^ur ∈ [d_k^ur, 1/2 d_k^Iw)`. -/
theorem padicNormAddVal_weightPoint_sub_le_gamma {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet k'_bullet : ℕ}
    (hne : k'_bullet ≠ k_bullet) (hnew_pos : 0 < newClassicalRank p a s k_bullet)
    (hcond :
      (unramifiedClassicalRank p a s k_bullet ≤ (k'_bullet : ℤ) + 1 - deltaShift p a s ∧
        (k'_bullet : ℤ) + 1 - deltaShift p a s ≤
          2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet) ∨
      k'_bullet < k_bullet ∨
      (unramifiedClassicalRank p a s k_bullet ≤ unramifiedClassicalRank p a s k'_bullet ∧
        unramifiedClassicalRank p a s k'_bullet < (k_bullet : ℤ) + 1 - deltaShift p a s)) :
    (padicNormAddVal p ℚ_[p]
      (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ ≤
      ((⌊Real.log (((p : ℝ) + 1) * ((newClassicalRank p a s k_bullet : ℝ) / 2)) /
          Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hp2_ne : p ≠ 2 := by omega
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  set diff_nat : ℕ := Int.natAbs ((k_bullet : ℤ) - (k'_bullet : ℤ))
  have hdiff_pos : 1 ≤ diff_nat := Int.natAbs_pos.mpr (by omega)
  set v : ℕ := diff_nat.factorization p
  have hw_norm :
      ‖((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p])‖ =
        (p : ℝ) ^ (- ((v + 1 : ℕ) : ℤ)) := by
    rw [norm_weightPoint_sub_eq hp2_ne]
    have hgw_sub : (ghostWeight p a s k_bullet : ℤ) - (ghostWeight p a s k'_bullet : ℤ) =
        ((p - 1 : ℕ) : ℤ) * ((k_bullet : ℤ) - (k'_bullet : ℤ)) := by
      rw [ghostWeight_eq, ghostWeight_eq]; push_cast; ring
    have hp1_unit : ‖(((p - 1 : ℕ) : ℤ) : ℚ_[p])‖ = 1 := by
      have hndvd : ¬ (p ∣ (p - 1)) := by
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hne_qp : ((p - 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Int.cast_natCast, Padic.norm_eq_zpow_neg_valuation hne_qp, Padic.valuation_natCast,
        ← Nat.factorization_def _ hp_prime, Nat.factorization_eq_zero_of_not_dvd hndvd]
      simp
    have hdiff_norm : ‖(((k_bullet : ℤ) - (k'_bullet : ℤ) : ℤ) : ℚ_[p])‖ =
        (p : ℝ) ^ (- (v : ℤ)) := by
      have habs_norm : ‖(((k_bullet : ℤ) - (k'_bullet : ℤ) : ℤ) : ℚ_[p])‖ =
          ‖(diff_nat : ℚ_[p])‖ := by
        rcases Int.natAbs_eq ((k_bullet : ℤ) - (k'_bullet : ℤ)) with heq | heq
        · have heq' : (k_bullet : ℤ) - (k'_bullet : ℤ) = (diff_nat : ℤ) := heq
          rw [heq', Int.cast_natCast]
        · have heq' : (k_bullet : ℤ) - (k'_bullet : ℤ) = - (diff_nat : ℤ) := heq
          rw [heq', Int.cast_neg, norm_neg, Int.cast_natCast]
      have hdn_ne : (diff_nat : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [habs_norm, Padic.norm_eq_zpow_neg_valuation hdn_ne, Padic.valuation_natCast,
        ← Nat.factorization_def _ hp_prime]
    rw [hgw_sub, Int.cast_mul, norm_mul, hp1_unit, one_mul, hdiff_norm, ← zpow_neg_one,
      ← zpow_add₀ hp_pos_r.ne']
    congr 1
    push_cast; ring
  have hw_sub_ne :
      ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    linarith [zpow_pos hp_pos_r (- ((v + 1 : ℕ) : ℤ))]
  have hval_eq :
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
        ((v + 1 : ℕ) : ℝ) := by
    rw [padicNormAddVal_apply_of_ne_zero hw_sub_ne, WithTop.untop₀_coe, hw_norm,
      Real.log_zpow]
    push_cast
    field_simp [hlogp.ne']
  rw [hval_eq]
  have hpv_le_diff : p ^ v ≤ diff_nat :=
    Nat.le_of_dvd hdiff_pos (Nat.ordProj_dvd diff_nat p)
  set boundX : ℝ := ((p : ℝ) + 1) * ((newClassicalRank p a s k_bullet : ℝ) / 2)
  have hnew_def := newClassicalRank_eq p a s k_bullet
  have hnew_ge2 : 2 ≤ newClassicalRank p a s k_bullet := by omega
  have hX_ge_p1 : (p : ℝ) + 1 ≤ boundX := by
    dsimp [boundX]
    have hhalf_ge1 : (1 : ℝ) ≤ (newClassicalRank p a s k_bullet : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (newClassicalRank p a s k_bullet : ℝ) := by exact_mod_cast hnew_ge2
      linarith
    nlinarith
  have hlt_kb : diff_nat ≤ k_bullet → ((p ^ v : ℕ) : ℝ) ≤ boundX := by
    intro hdiff_le_kb
    by_cases hkb_lt : k_bullet < p
    · have hv0 : v = 0 := by
        by_contra hv_ne
        have hp1_le : p ^ 1 ≤ p ^ v := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_one] at hp1_le
        omega
      rw [hv0, pow_zero, Nat.cast_one]
      linarith
    · push Not at hkb_lt
      have hp7_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hnew_lb := (newClassicalRank_half_bounds_and_diff (by omega) ha1 ha2 hs k_bullet 0).1
      have hX_lb : ((p : ℝ) - 1) * (k_bullet : ℝ) - ((p : ℝ) + 1) ≤ boundX := by
        dsimp [boundX]
        have hmul := mul_le_mul_of_nonneg_left hnew_lb (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)
        have hsimp :
            ((p : ℝ) + 1) * ((((p : ℝ) - 1) / ((p : ℝ) + 1)) * (k_bullet : ℝ) - 1) =
              ((p : ℝ) - 1) * (k_bullet : ℝ) - ((p : ℝ) + 1) := by field_simp
        linarith
      have hkb_r : (p : ℝ) ≤ (k_bullet : ℝ) := by exact_mod_cast hkb_lt
      have hdiff_r : ((p ^ v : ℕ) : ℝ) ≤ (k_bullet : ℝ) := by
        exact_mod_cast (hpv_le_diff.trans hdiff_le_kb)
      have hprod_nn : 0 ≤ ((p : ℝ) - 2) * ((k_bullet : ℝ) - (p : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have hp_sq : 0 ≤ ((p : ℝ) - 7) * (p : ℝ) := mul_nonneg (by linarith) (by linarith)
      linarith
  suffices hpv_le_X : ((p ^ v : ℕ) : ℝ) ≤ boundX by
    have hlog_ge : (v : ℝ) ≤ Real.log boundX / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlogp]
      have h1 := Real.log_le_log (by positivity) hpv_le_X
      simpa [Real.log_pow] using h1
    have hfl : ((v + 1 : ℕ) : ℤ) ≤ ⌊Real.log boundX / Real.log (p : ℝ) + 1⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith
    exact_mod_cast hfl
  rcases hcond with ⟨hc1_low, hc1_high⟩ | hc2 | ⟨_hc3_low, hc3_high⟩
  · have hdiff_r : (diff_nat : ℝ) ≤ (newClassicalRank p a s k_bullet : ℝ) / 2 := by
      have : 2 * (diff_nat : ℤ) ≤ newClassicalRank p a s k_bullet := by
        dsimp [diff_nat]; omega
      have hr : (2 : ℝ) * (diff_nat : ℝ) ≤ (newClassicalRank p a s k_bullet : ℝ) := by
        exact_mod_cast this
      linarith
    calc
      ((p ^ v : ℕ) : ℝ) ≤ (diff_nat : ℝ) := by exact_mod_cast hpv_le_diff
      _ ≤ (newClassicalRank p a s k_bullet : ℝ) / 2 := hdiff_r
      _ ≤ boundX := by
          dsimp [boundX]
          have _hnn : 0 ≤ (newClassicalRank p a s k_bullet : ℝ) / 2 := by positivity
          nlinarith
  · exact hlt_kb (by dsimp [diff_nat]; omega)
  · rcases lt_trichotomy k'_bullet k_bullet with hlt | heq | hgt
    · exact hlt_kb (by dsimp [diff_nat]; omega)
    · exact False.elim (hne heq)
    · have hdiff_eq : diff_nat = k'_bullet - k_bullet := by dsimp [diff_nat]; omega
      have hd0 : 0 ≤ deltaShift p a s := by
        rw [deltaShift_eq]; exact Int.ediv_nonneg (by positivity) (by omega)
      have hdur'_le : (unramifiedClassicalRank p a s k'_bullet : ℝ) ≤ (k_bullet : ℝ) := by
        have : unramifiedClassicalRank p a s k'_bullet ≤ (k_bullet : ℤ) := by omega
        exact_mod_cast this
      have hdur'_lb :=
        (unramifiedClassicalRank_bounds_and_diff (by omega) ha1 ha2 hs k'_bullet 0).1
      have hgap_r :
          2 * (diff_nat : ℝ) < ((p : ℝ) - 1) * (k_bullet : ℝ) + 2 * ((p : ℝ) + 1) := by
        have hq_r : (0 : ℝ) < (p : ℝ) + 1 := by positivity
        have h1 :
            2 * (k'_bullet : ℝ) - 2 * ((p : ℝ) + 1) < ((p : ℝ) + 1) * (k_bullet : ℝ) := by
          have := hdur'_lb.trans_le hdur'_le
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_r] at this
          linarith
        have hdiff_cast : (diff_nat : ℝ) = (k'_bullet : ℝ) - (k_bullet : ℝ) := by
          rw [hdiff_eq, Nat.cast_sub hgt.le]
        rw [hdiff_cast]
        linarith
      by_cases hkb_small : k_bullet ≤ p
      · have hdiff_lt_sq : diff_nat < p ^ 2 := by
          have hkb_r : (k_bullet : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkb_small
          have hp7_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have hmul_le : ((p : ℝ) - 1) * (k_bullet : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hkb_r (by linarith)
          have hp_quad : 0 ≤ ((p : ℝ) - 2) * ((p : ℝ) + 1) :=
            mul_nonneg (by linarith) (by linarith)
          have hlt_r : (diff_nat : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast hlt_r
        have hv_le1 : v ≤ 1 := by
          by_contra hv_ge2
          have hp2_le : p ^ 2 ≤ p ^ v := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hpv_le_p : ((p ^ v : ℕ) : ℝ) ≤ (p : ℝ) := by
          rcases (by omega : v = 0 ∨ v = 1) with hv0 | hv1
          · simp [hv0, hp1_r.le]
          · simp [hv1]
        linarith
      · push Not at hkb_small
        have hnew_lb := (newClassicalRank_half_bounds_and_diff (by omega) ha1 ha2 hs k_bullet 0).1
        have hX_lb : ((p : ℝ) - 1) * (k_bullet : ℝ) - ((p : ℝ) + 1) ≤ boundX := by
          dsimp [boundX]
          have hmul := mul_le_mul_of_nonneg_left hnew_lb (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)
          have hsimp :
              ((p : ℝ) + 1) * ((((p : ℝ) - 1) / ((p : ℝ) + 1)) * (k_bullet : ℝ) - 1) =
                ((p : ℝ) - 1) * (k_bullet : ℝ) - ((p : ℝ) + 1) := by field_simp
          linarith
        have hkb_r : (p : ℝ) + 1 ≤ (k_bullet : ℝ) := by exact_mod_cast hkb_small
        have hp7_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hpv_r : ((p ^ v : ℕ) : ℝ) ≤ (diff_nat : ℝ) := by exact_mod_cast hpv_le_diff
        have hprod1 : 0 ≤ ((p : ℝ) - 1) * ((k_bullet : ℝ) - ((p : ℝ) + 1)) :=
          mul_nonneg (by linarith) (by linarith)
        have hprod2 : 0 ≤ ((p : ℝ) - 5) * ((p : ℝ) + 1) :=
          mul_nonneg (by linarith) (by linarith)
        linarith

end ModularForm.GhostSeries
