/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDeltaBounds
import PaperLib.NumberTheory.ModularForms.GhostDeltaLaplacian

/-!
# Near-Steinberg Exclusion, Multiplicity Linearity, and Punctured Shifting

This module establishes the core structural consequences of the `[LTXZ24]` `Δ - Δ'` quadratic lower
bounds and `Δ / Δ'` duality reflection unconditionally:

1. **Increment lower bounds, convexity monotonicity, and near-Steinberg boundary vertices**
   (`PaperLib.ModularForm.GhostSeries.ghostDeltaIncrement_ge_half_add_one`,
   `PaperLib.ModularForm.GhostSeries.ghostDeltaIncrement_mono`,
   `PaperLib.ModularForm.GhostSeries.nearSteinbergRadius_spec`,
   `PaperLib.ModularForm.GhostSeries.ghostExp_eq_half_new_sub_abs`,
   `PaperLib.ModularForm.GhostSeries.mem_nearSteinbergInterval_nat_iff_increment`,
   `PaperLib.ModularForm.GhostSeries.mem_valNearSteinbergInterval_nat_iff_increment`,
   `PaperLib.ModularForm.GhostSeries.isGhostDeltaVertex_of_increment_jump`,
   `PaperLib.ModularForm.GhostSeries.isGhostDeltaVertex_nearSteinbergRadius`,
   `PaperLib.ModularForm.GhostSeries.isGhostDeltaVertex_valNearSteinbergRadius`,
   `PaperLib.ModularForm.GhostSeries.isGhostDeltaVertex_neg_iff`,
   `PaperLib.ModularForm.GhostSeries.isGhostDeltaVertex_iff_natAbs`,
   `PaperLib.ModularForm.GhostSeries.isGhostDeltaVertex_zero`,
   `PaperLib.ModularForm.GhostSeries.ghostDelta_add_mul_val_ge_of_spec`,
   `PaperLib.ModularForm.GhostSeries.ghostNewtonPolygon_ne_top`,
   `PaperLib.ModularForm.GhostSeries.unitSlope_lt_false_of_chord_ge`).
2. **Near-Steinberg center/unramified exclusion and affine multiplicity linearity**
   (`PaperLib.ModularForm.GhostSeries.nearSteinberg_exclusion`,
   `PaperLib.ModularForm.GhostSeries.ghostExp_affine_of_le_val`).
3. **Punctured shifting identities**
   (`PaperLib.ModularForm.GhostSeries.eval_ghostHatFactor_erase_eq_mul`,
   `PaperLib.ModularForm.GhostSeries.ghostHatFactor_padicNormAddVal_eq_shift`).

## Main definitions

None (builds on `GhostRankCompanion` and `GhostNearSteinberg`).

## Main results

* `PaperLib.ModularForm.GhostSeries.nearSteinberg_exclusion`
* `PaperLib.ModularForm.GhostSeries.ghostExp_affine_of_le_val`
* `PaperLib.ModularForm.GhostSeries.ghostHatFactor_padicNormAddVal_eq_shift`

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Section 5.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

/-! ### 1. Increment bounds, convexity monotonicity, and boundary vertices -/

/-- Lower bound `ghostDeltaIncrement p a s k L ≥ L + 1/2` deduced from the `Δ - Δ'` quadratic
bound (`LTXZ24` Corollary 5.10(2)). -/
theorem ghostDeltaIncrement_ge_half_add_one {p : ℕ} [Fact p.Prime] {a s k L : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (hL : 1 ≤ L)
    (h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k) :
    (L : ℝ) + 1 / 2 ≤ ghostDeltaIncrement p a s k L := by
  have hquad :=
    (ghostDelta_sub_deltaPrime_bounds p hp ha1 ha2 hs k).2 (L - 1) L (by omega) h2L
  have hle : ghostDelta p a s k ((L - 1 : ℕ) : ℤ) ≤
      ghostDeltaPrime p a s k ((L - 1 : ℕ) : ℤ) := by
    refine ghostDelta_le_ghostDeltaPrime a s k ?_
    have : 0 ≤ newClassicalRank p a s k := by omega
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    omega
  have hsub_z : (L : ℤ) - 1 = ((L - 1 : ℕ) : ℤ) := by omega
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL, Nat.cast_one]
  have hsq : (((L : ℝ) ^ 2 - ((L - 1 : ℕ) : ℝ) ^ 2) / 2) + 1 = (L : ℝ) + 1 / 2 := by
    rw [hcast]; ring
  rw [ghostDeltaIncrement_eq, hsub_z]
  linarith

/-- Convexity of `\underline{Δ}_k` implies monotonicity of `ghostDeltaIncrement p a s k_bullet L`
for `1 ≤ L₁ ≤ L₂` with `2 * L₂ ≤ d_k^new`. -/
theorem ghostDeltaIncrement_mono {p : ℕ} [Fact p.Prime] (a s k_bullet : ℕ) {L₁ L₂ : ℕ}
    (h1 : 1 ≤ L₁) (h12 : L₁ ≤ L₂) (h2 : 2 * (L₂ : ℤ) ≤ newClassicalRank p a s k_bullet) :
    ghostDeltaIncrement p a s k_bullet L₁ ≤ ghostDeltaIncrement p a s k_bullet L₂ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hL2_max : L₂ ≤ L_max := by dsimp [L_max]; omega
  have hconv := TauCeti.isConvexSeq_lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
  obtain ⟨_, htwo⟩ := TauCeti.isConvexSeq_iff_two_mul_le.mp hconv
  have hstep : ∀ r : ℕ, 1 ≤ r → r + 1 ≤ L_max →
      ghostDeltaIncrement p a s k_bullet r ≤ ghostDeltaIncrement p a s k_bullet (r + 1) := by
    intro r hr1 hr_max
    rw [ghostDeltaIncrement_eq, ghostDeltaIncrement_eq, ghostDelta_eq, ghostDelta_eq,
      ghostDelta_eq, ghostDelta_eq, ghostDeltaSeq_eq]
    dsimp only
    set m : ℕ := L_max + r - 1
    have hi0 : ((L_max : ℤ) + ((r : ℤ) - 1)).toNat = m := by dsimp [m]; omega
    have hi1 : ((L_max : ℤ) + (r : ℤ)).toNat = m + 1 := by dsimp [m]; omega
    have hi2' : ((L_max : ℤ) + (((r + 1 : ℕ) : ℤ) - 1)).toNat = m + 1 := by dsimp [m]; omega
    have hi3 : ((L_max : ℤ) + ((r + 1 : ℕ) : ℤ)).toNat = m + 2 := by dsimp [m]; omega
    have hm0_ne : TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) m ≠ ⊤ := by
      rw [← ghostDeltaSeq_eq]
      exact ghostDeltaSeq_ne_top (by dsimp [m, L_max] at hr_max ⊢; omega)
    have hm2_ne :
        TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) (m + 2) ≠ ⊤ := by
      rw [← ghostDeltaSeq_eq]
      exact ghostDeltaSeq_ne_top (by dsimp [m, L_max] at hr_max ⊢; omega)
    have hmid := htwo m hm0_ne hm2_ne
    change (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + (r : ℤ)).toNat)).untop₀ -
        (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + ((r : ℤ) - 1)).toNat)).untop₀ ≤
      (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + ((r + 1 : ℕ) : ℤ)).toNat)).untop₀ -
        (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
          (((L_max : ℤ) + (((r + 1 : ℕ) : ℤ) - 1)).toNat)).untop₀
    rw [hi0, hi1, hi2', hi3]
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h2
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hst := hstep (L₁ + d) (by omega) (by omega)
    simpa [Nat.add_assoc] using ih'.trans hst

/-- Specification of `nearSteinbergRadius` when `1 ≤ L`. -/
theorem nearSteinbergRadius_spec {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} {k_bullet : ℕ}
    (hL : 1 ≤ nearSteinbergRadius p a s w_star k_bullet) :
    let L := nearSteinbergRadius p a s w_star k_bullet
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    L ≤ L_max ∧
      2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet ∧
      (w_star = w_k ∨
        ghostDeltaIncrement p a s k_bullet L ≤ (padicNormAddVal p K (w_star - w_k)).untop₀) ∧
      (∀ r : ℕ, L < r → r ≤ L_max →
        w_star ≠ w_k ∧
          (padicNormAddVal p K (w_star - w_k)).untop₀ <
            ghostDeltaIncrement p a s k_bullet r) := by
  classical
  intro L L_max w_k
  let P_pred : ℕ → Prop := fun r ↦
    w_star = w_k ∨
      ghostDeltaIncrement p a s k_bullet r ≤ (padicNormAddVal p K (w_star - w_k)).untop₀
  let S := (Finset.Icc 1 L_max).filter P_pred
  have hL_sup : nearSteinbergRadius p a s w_star k_bullet = S.sup id := by
    rw [nearSteinbergRadius_eq]; dsimp only [S, P_pred, w_k, L_max]
    congr 1; ext r; simp only [@Finset.mem_filter]
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : nearSteinbergRadius p a s w_star k_bullet = 0 := by rw [hL_sup, hemp]; rfl
    omega
  obtain ⟨r_max, hr_mem, hr_eq⟩ := S.exists_mem_eq_sup hS_ne id
  have hL_eq_rm : L = r_max := by dsimp [L, id] at hr_eq ⊢; rw [hL_sup, hr_eq]
  have hL_mem : L ∈ S := hL_eq_rm ▸ hr_mem
  obtain ⟨hL_icc, hL_pred⟩ := (Finset.mem_filter.mp hL_mem).imp Finset.mem_Icc.mp id
  have h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet := by
    have := newClassicalRank_eq p a s k_bullet
    have : 0 ≤ newClassicalRank p a s k_bullet := by
      by_contra hneg
      have h0 : L_max = 0 := by dsimp [L_max]; omega
      omega
    dsimp [L_max] at hL_icc; omega
  refine ⟨hL_icc.2, h2L, hL_pred, fun r hr_gt hr_le ↦ ?_⟩
  have hr_not_S : r ∉ S := fun hmem ↦ by
    have hle : id r ≤ S.sup id := Finset.le_sup (f := id) hmem
    dsimp [id] at hle
    rw [← hL_sup] at hle
    dsimp [L] at hr_gt; omega
  have hr_icc : r ∈ Finset.Icc 1 L_max := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
  have hnot_P : ¬ P_pred r := fun hp ↦ hr_not_S (Finset.mem_filter.mpr ⟨hr_icc, hp⟩)
  dsimp [P_pred] at hnot_P
  push Not at hnot_P
  exact hnot_P

/-- Ghost multiplicity exact formula when `ghostExp p a s n k_bullet ≠ 0`. -/
theorem ghostExp_eq_half_new_sub_abs {p a s n k_bullet : ℕ}
    (hexp : ghostExp p a s n k_bullet ≠ 0) :
    1 ≤ n ∧
      (ghostExp p a s n k_bullet : ℤ) =
        newClassicalRank p a s k_bullet / 2 -
          |(n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ∧
      2 * |(n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| + 2 ≤
        newClassicalRank p a s k_bullet := by
  rw [ghostExp_eq] at hexp ⊢
  by_cases hn0 : n = 0
  · simp [hn0] at hexp
  simp only [hn0, ↓reduceIte] at hexp ⊢
  set d_ur := unramifiedClassicalRank p a s k_bullet
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  have hnew : newClassicalRank p a s k_bullet = 2 * (c - d_ur) := by
    rw [newClassicalRank_eq]; dsimp [c, d_ur]; ring
  have hhalf : newClassicalRank p a s k_bullet / 2 = c - d_ur := by
    rw [hnew, mul_comm, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  by_cases hcond : d_ur < (n : ℤ) ∧ (n : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur
  · rw [ite_eq_left hcond]
    have hhi : 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s - d_ur = 2 * c - d_ur := by
      dsimp [c]; ring
    rw [hhi] at hcond ⊢
    refine ⟨by omega, ?_, ?_⟩
    · rw [hhalf]
      rcases le_total (n : ℤ) c with hle | hge
      · rw [abs_of_nonpos (by omega), min_eq_left (by omega)]
        omega
      · rw [abs_of_nonneg (by omega), min_eq_right (by omega)]
        omega
    · rw [hnew]
      rcases le_total (n : ℤ) c with hle | hge
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
  · simp [hcond] at hexp

/-- Single-threshold characterization of `(n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet`. -/
theorem mem_nearSteinbergInterval_nat_iff_increment {p : ℕ} [Fact p.Prime] (a s : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) (k_bullet : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet) ↔
      ghostExp p a s n k_bullet ≠ 0 ∧
        (w_star =
            algebraMap ℚ_[p] K
              ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) ∨
          ghostDeltaIncrement p a s k_bullet
              (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) + 1) ≤
            (padicNormAddVal p K
              (w_star -
                algebraMap ℚ_[p] K
                  ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) := by
  rw [mem_nearSteinbergInterval_nat_iff]
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  set L₀ : ℕ := Int.natAbs ((n : ℤ) - c) + 1
  have hL0_z : (L₀ : ℤ) = |(n : ℤ) - c| + 1 := by
    dsimp [L₀]; push_cast; rfl
  constructor
  · rintro ⟨L, _, h2L, habs, hval⟩
    have hL0_le : L₀ ≤ L := by omega
    have : 2 * (L₀ : ℤ) ≤ newClassicalRank p a s k_bullet := by omega
    have hexp_ne : ghostExp p a s n k_bullet ≠ 0 := by
      rw [ghostExp_eq]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      have hnew := newClassicalRank_eq p a s k_bullet
      have hcond : unramifiedClassicalRank p a s k_bullet < (n : ℤ) ∧
          (n : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet := by
        rcases le_total (n : ℤ) c with hle | hge
        · have : |(n : ℤ) - c| = c - (n : ℤ) := by rw [abs_of_nonpos (by omega)]; ring
          dsimp [c] at this habs ⊢; omega
        · have : |(n : ℤ) - c| = (n : ℤ) - c := abs_of_nonneg (by omega)
          dsimp [c] at this habs ⊢; omega
      rw [ite_eq_left hcond]
      omega
    refine ⟨hexp_ne, ?_⟩
    rcases hval with rfl | hinc
    · exact Or.inl rfl
    · exact Or.inr
        ((ghostDeltaIncrement_mono a s k_bullet (by dsimp [L₀]; omega) hL0_le h2L).trans hinc)
  · rintro ⟨hexp_ne, hval⟩
    obtain ⟨_, _, h2abs⟩ := ghostExp_eq_half_new_sub_abs hexp_ne
    have hnew := newClassicalRank_eq p a s k_bullet
    refine ⟨L₀, by dsimp [L₀]; omega, by dsimp [c] at hL0_z; omega, by omega, hval⟩

/-- Single-threshold characterization of `(n : ℝ) ∈ valNearSteinbergInterval p a s val k_bullet`. -/
theorem mem_valNearSteinbergInterval_nat_iff_increment {p : ℕ} [Fact p.Prime] (a s : ℕ)
    (val : ℕ → ℝ) (k_bullet : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ∈ valNearSteinbergInterval p a s val k_bullet) ↔
      ghostExp p a s n k_bullet ≠ 0 ∧
        ghostDeltaIncrement p a s k_bullet
          (Int.natAbs ((n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)) + 1) ≤ val k_bullet := by
  classical
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  set L₀ : ℕ := Int.natAbs ((n : ℤ) - c) + 1
  have hL0_z : (L₀ : ℤ) = |(n : ℤ) - c| + 1 := by
    dsimp [L₀]; push_cast; rfl
  constructor
  · intro hmem
    rw [valNearSteinbergInterval_eq] at hmem
    set L := valNearSteinbergRadius p a s val k_bullet
    by_cases hL0 : L = 0
    · simp [L, hL0] at hmem
    · simp only [L, hL0, ↓reduceIte, Set.mem_Ioo] at hmem
      obtain ⟨_, h2L, hinc, _⟩ := valNearSteinbergRadius_spec (by omega : 1 ≤ L)
      have h1 : c - (L : ℤ) < (n : ℤ) := by exact_mod_cast hmem.1
      have h2 : (n : ℤ) < c + (L : ℤ) := by exact_mod_cast hmem.2
      have habs : |(n : ℤ) - c| < (L : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      have hL0_le : L₀ ≤ L := by omega
      have hexp_ne : ghostExp p a s n k_bullet ≠ 0 := by
        rw [ghostExp_eq]
        simp only [show n ≠ 0 by omega, ↓reduceIte]
        have hnew := newClassicalRank_eq p a s k_bullet
        have hcond : unramifiedClassicalRank p a s k_bullet < (n : ℤ) ∧
            (n : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k_bullet := by
          dsimp [c] at habs ⊢; omega
        rw [ite_eq_left hcond]
        omega
      exact ⟨hexp_ne,
        (ghostDeltaIncrement_mono a s k_bullet (by dsimp [L₀]; omega) hL0_le h2L).trans hinc⟩
  · rintro ⟨hexp_ne, hinc⟩
    obtain ⟨_, _, h2abs⟩ := ghostExp_eq_half_new_sub_abs hexp_ne
    set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    have hL0_le_max : L₀ ≤ L_max := by
      have := newClassicalRank_eq p a s k_bullet
      dsimp [L_max, c] at hL0_z ⊢; omega
    let S := (Finset.Icc 1 L_max).filter fun r ↦ ghostDeltaIncrement p a s k_bullet r ≤ val k_bullet
    have hL_sup : valNearSteinbergRadius p a s val k_bullet = S.sup id := by
      rw [valNearSteinbergRadius_eq]
    have hL0_in : L₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [L₀]; omega, hL0_le_max⟩, hinc⟩
    have hL0_le_rad : L₀ ≤ valNearSteinbergRadius p a s val k_bullet := by
      rw [hL_sup]; exact Finset.le_sup (f := id) hL0_in
    have hrad_pos : valNearSteinbergRadius p a s val k_bullet ≠ 0 := by
      dsimp [L₀] at hL0_le_rad; omega
    rw [valNearSteinbergInterval_eq]
    simp only [hrad_pos, ↓reduceIte, Set.mem_Ioo]
    have habs_rad : |(n : ℤ) - c| < (valNearSteinbergRadius p a s val k_bullet : ℤ) := by omega
    rw [abs_lt] at habs_rad
    exact ⟨by exact_mod_cast (by omega : c - (valNearSteinbergRadius p a s val k_bullet : ℤ) <
        (n : ℤ)),
      by exact_mod_cast (by omega : (n : ℤ) <
        c + (valNearSteinbergRadius p a s val k_bullet : ℤ))⟩

/-- Vertex property at any positive increment jump `L ≥ 1` on `\underline{Δ}_k`. -/
theorem isGhostDeltaVertex_of_increment_jump {p : ℕ} [Fact p.Prime] {a s k_bullet L : ℕ}
    (hL1 : 1 ≤ L)
    (hjump : L = (newClassicalRank p a s k_bullet / 2).toNat ∨
      (L < (newClassicalRank p a s k_bullet / 2).toNat ∧
        ghostDeltaIncrement p a s k_bullet L < ghostDeltaIncrement p a s k_bullet (L + 1))) :
    IsGhostDeltaVertex p a s k_bullet (L : ℤ) := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  rw [isGhostDeltaVertex_iff]
  dsimp only
  rcases hjump with h_eq | ⟨h_lt, hstrict_inc⟩
  · left
    rw [abs_of_nonneg (Nat.cast_nonneg _), h_eq]
  · right
    refine ⟨by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h_lt, ?_⟩
    have hidx0 : ((L_max : ℤ) + (L : ℤ)).toNat - 1 = ((L_max : ℤ) + ((L : ℤ) - 1)).toNat := by
      omega
    have hidx1 : ((L_max : ℤ) + (L : ℤ)).toNat + 1 =
        ((L_max : ℤ) + ((L + 1 : ℕ) : ℤ)).toNat := by
      omega
    have hidx_eq : ((L_max : ℤ) + (L : ℤ)).toNat - 1 + 1 = ((L_max : ℤ) + (L : ℤ)).toNat := by
      omega
    have hsub1 : ((L_max : ℤ) + (((L + 1 : ℕ) : ℤ) - 1)).toNat =
        ((L_max : ℤ) + (L : ℤ)).toNat := by
      omega
    rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, hidx_eq, hidx1, hidx0]
    rw [ghostDeltaIncrement_eq, ghostDeltaIncrement_eq, ghostDelta_eq, ghostDelta_eq,
      ghostDelta_eq, ghostDelta_eq] at hstrict_inc
    change (ghostDeltaSeq p a s k_bullet ((L_max : ℤ) + (L : ℤ)).toNat).untop₀ -
        (ghostDeltaSeq p a s k_bullet ((L_max : ℤ) + ((L : ℤ) - 1)).toNat).untop₀ <
      (ghostDeltaSeq p a s k_bullet ((L_max : ℤ) + ((L + 1 : ℕ) : ℤ)).toNat).untop₀ -
        (ghostDeltaSeq p a s k_bullet
          ((L_max : ℤ) + (((L + 1 : ℕ) : ℤ) - 1)).toNat).untop₀ at hstrict_inc
    rwa [hsub1] at hstrict_inc

/-- At any positive `L = nearSteinbergRadius p a s w_star k_bullet ≥ 1`, `L` is a vertex of
`\underline{Δ}_{k_bullet}`. -/
theorem isGhostDeltaVertex_nearSteinbergRadius {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K}
    {k_bullet : ℕ} (hL : 1 ≤ nearSteinbergRadius p a s w_star k_bullet) :
    IsGhostDeltaVertex p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet : ℤ) := by
  obtain ⟨hL_le, _, hspec, hstrict⟩ := nearSteinbergRadius_spec hL
  set L := nearSteinbergRadius p a s w_star k_bullet
  refine isGhostDeltaVertex_of_increment_jump hL ?_
  rcases eq_or_lt_of_le hL_le with h_eq | h_lt
  · exact Or.inl h_eq
  · right
    refine ⟨h_lt, ?_⟩
    obtain ⟨hw_ne, hlt⟩ := hstrict (L + 1) (Nat.lt_succ_self L) h_lt
    exact (hspec.resolve_left hw_ne).trans_lt hlt

/-- At any positive `L = valNearSteinbergRadius p a s val k_bullet ≥ 1`, `L` is a vertex of
`\underline{Δ}_{k_bullet}`. -/
theorem isGhostDeltaVertex_valNearSteinbergRadius {p : ℕ} [Fact p.Prime] {a s : ℕ}
    {val : ℕ → ℝ} {k_bullet : ℕ} (hL : 1 ≤ valNearSteinbergRadius p a s val k_bullet) :
    IsGhostDeltaVertex p a s k_bullet (valNearSteinbergRadius p a s val k_bullet : ℤ) := by
  obtain ⟨hL_le, _, hinc, hstrict⟩ := valNearSteinbergRadius_spec hL
  set L := valNearSteinbergRadius p a s val k_bullet
  refine isGhostDeltaVertex_of_increment_jump hL ?_
  rcases eq_or_lt_of_le hL_le with h_eq | h_lt
  · exact Or.inl h_eq
  · exact Or.inr ⟨h_lt, hinc.trans_lt (hstrict (L + 1) (Nat.lt_succ_self L) h_lt)⟩

/-- Negation symmetry of vertices on `\underline{Δ}_{k_bullet}`. -/
theorem isGhostDeltaVertex_neg_iff {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ} :
    IsGhostDeltaVertex p a s k_bullet (-ℓ) ↔ IsGhostDeltaVertex p a s k_bullet ℓ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hswap : ∀ x : ℤ, IsGhostDeltaVertex p a s k_bullet x →
      IsGhostDeltaVertex p a s k_bullet (-x) := by
    intro x hx
    rw [isGhostDeltaVertex_iff] at hx ⊢
    dsimp only at hx ⊢
    rcases hx with hend | ⟨hlt, hslope⟩
    · left; rwa [abs_neg]
    · right
      refine ⟨by rwa [abs_neg], ?_⟩
      have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
        have := newClassicalRank_eq p a s k_bullet
        have hnn : 0 ≤ newClassicalRank p a s k_bullet := by
          have := abs_nonneg x
          by_contra hneg
          have h0 : (newClassicalRank p a s k_bullet / 2).toNat = 0 := by omega
          omega
        dsimp [L_max]; omega
      have habs := abs_lt.mp hlt
      have hxm1 : 2 * |x - 1| ≤ newClassicalRank p a s k_bullet := by
        rw [hnew_even]
        have : |x - 1| ≤ (L_max : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        omega
      have hx0 : 2 * |x| ≤ newClassicalRank p a s k_bullet := by
        rw [hnew_even]
        have : |x| ≤ (L_max : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        omega
      have hxp1 : 2 * |x + 1| ≤ newClassicalRank p a s k_bullet := by
        rw [hnew_even]
        have : |x + 1| ≤ (L_max : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        omega
      have hneg1 := ghostDelta_neg_eq hp ha1 ha2 hs k_bullet hxm1
      have hneg0 := ghostDelta_neg_eq hp ha1 ha2 hs k_bullet hx0
      have hnegp1 := ghostDelta_neg_eq hp ha1 ha2 hs k_bullet hxp1
      rw [show -(x - 1) = (-x) + 1 by ring] at hneg1
      rw [show -(x + 1) = (-x) - 1 by ring] at hnegp1
      have hi0 : ((L_max : ℤ) + x).toNat - 1 = ((L_max : ℤ) + (x - 1)).toNat := by omega
      have hi1 : ((L_max : ℤ) + x).toNat + 1 = ((L_max : ℤ) + (x + 1)).toNat := by omega
      have hi_eq : ((L_max : ℤ) + x).toNat - 1 + 1 = ((L_max : ℤ) + x).toNat := by omega
      have hj0 : ((L_max : ℤ) + -x).toNat - 1 = ((L_max : ℤ) + (-x - 1)).toNat := by omega
      have hj1 : ((L_max : ℤ) + -x).toNat + 1 = ((L_max : ℤ) + (-x + 1)).toNat := by omega
      have hj_eq : ((L_max : ℤ) + -x).toNat - 1 + 1 = ((L_max : ℤ) + -x).toNat := by omega
      rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, hi_eq, hi1, hi0] at hslope
      rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, hj_eq, hj1, hj0]
      have hLmax_eq : (newClassicalRank p a s k_bullet / 2).toNat = L_max := rfl
      have hd_x : ∀ y : ℤ,
          (ghostDeltaSeq p a s k_bullet ((L_max : ℤ) + y).toNat).untop₀ =
            ghostDelta p a s k_bullet y := fun y ↦ (ghostDelta_eq p a s k_bullet y).symm
      simp only [hLmax_eq, hd_x] at hslope ⊢
      linarith
  exact ⟨fun h ↦ by simpa using hswap (-ℓ) h, fun h ↦ hswap ℓ h⟩

/-- Equivalence of `IsGhostDeltaVertex` at `ℓ` and `Int.natAbs ℓ`. -/
theorem isGhostDeltaVertex_iff_natAbs {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ} :
    IsGhostDeltaVertex p a s k_bullet ℓ ↔
      IsGhostDeltaVertex p a s k_bullet ((Int.natAbs ℓ : ℕ) : ℤ) := by
  rcases Int.natAbs_eq ℓ with heq | heq
  · rw [← heq]
  · have heq' : (Int.natAbs ℓ : ℤ) = -ℓ := by omega
    rw [heq', isGhostDeltaVertex_neg_iff hp ha1 ha2 hs k_bullet]

/-- Whenever `2 ≤ d_k^new`, the origin `ℓ = 0` is always a vertex of `\underline{Δ}_k`. -/
theorem isGhostDeltaVertex_zero {p : ℕ} [Fact p.Prime] {a s k_bullet : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (hpos : 2 ≤ newClassicalRank p a s k_bullet) :
    IsGhostDeltaVertex p a s k_bullet 0 := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hL_ge : 1 ≤ L_max := by dsimp [L_max]; omega
  have hinc1 := ghostDeltaIncrement_ge_half_add_one (p := p) (a := a) (s := s)
    (k := k_bullet) (L := 1) hp ha1 ha2 hs le_rfl hpos
  rw [ghostDeltaIncrement_eq, show ((1 : ℕ) : ℤ) - 1 = 0 by ring] at hinc1
  have hneg1 := ghostDelta_neg_eq hp ha1 ha2 hs k_bullet (ℓ := 1) (by simpa using hpos)
  rw [isGhostDeltaVertex_iff]
  dsimp only
  right
  refine ⟨by rw [abs_zero]; exact_mod_cast hL_ge, ?_⟩
  have hi0 : ((L_max : ℤ) + 0).toNat - 1 = ((L_max : ℤ) + (-1 : ℤ)).toNat := by omega
  have hi1 : ((L_max : ℤ) + 0).toNat + 1 = ((L_max : ℤ) + (1 : ℤ)).toNat := by omega
  have hi_eq : ((L_max : ℤ) + 0).toNat - 1 + 1 = ((L_max : ℤ) + 0).toNat := by omega
  rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, hi_eq, hi1, hi0]
  have hLmax_eq : (newClassicalRank p a s k_bullet / 2).toNat = L_max := rfl
  have hd_x : ∀ y : ℤ,
      (ghostDeltaSeq p a s k_bullet ((L_max : ℤ) + y).toNat).untop₀ =
        ghostDelta p a s k_bullet y := fun y ↦ (ghostDelta_eq p a s k_bullet y).symm
  simp only [hLmax_eq, hd_x]
  norm_num at hinc1
  linarith

/-- Convexity lower bound for `Δ_{k_bullet, r} - |r| * μ` relative to `Δ_{k_bullet, L} - L * μ`
when `μ` sits in the subdifferential `[Δ_{k, L} - Δ_{k, L - 1}, Δ_{k, L + 1} - Δ_{k, L}]`. -/
theorem ghostDelta_add_mul_val_ge_of_spec {p : ℕ} [Fact p.Prime] {a s k_bullet L : ℕ}
    (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1)
    (hL1 : 1 ≤ L) (hL_le : L ≤ (newClassicalRank p a s k_bullet / 2).toNat)
    {μ : ℝ} (hinc_le : ghostDeltaIncrement p a s k_bullet L ≤ μ)
    (hinc_lt : L = (newClassicalRank p a s k_bullet / 2).toNat ∨
      (L < (newClassicalRank p a s k_bullet / 2).toNat ∧
        μ < ghostDeltaIncrement p a s k_bullet (L + 1)))
    {r : ℤ} (hr : |r| ≤ ((newClassicalRank p a s k_bullet / 2).toNat : ℤ)) :
    ghostDelta p a s k_bullet (L : ℤ) - (L : ℝ) * μ ≤
      ghostDelta p a s k_bullet r - (|r| : ℝ) * μ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet
    have hnn : 0 ≤ newClassicalRank p a s k_bullet := by
      have := abs_nonneg r; dsimp [L_max] at hr; omega
    dsimp [L_max]; omega
  set m : ℕ := Int.natAbs r
  have hm_le : m ≤ L_max := by
    exact_mod_cast (show (m : ℤ) ≤ L_max by rw [Int.natCast_natAbs]; exact hr)
  have hdelta_m : ghostDelta p a s k_bullet r = ghostDelta p a s k_bullet (m : ℤ) := by
    rcases Int.natAbs_eq r with heq | heq
    · rw [heq]
    · have hm_z : (m : ℤ) = -r := by omega
      rw [hm_z]
      refine (ghostDelta_neg_eq hp ha1 ha2 hs k_bullet ?_).symm
      rw [hnew_even]
      exact mul_le_mul_of_nonneg_left hr (by decide)
  have habs_m : (|r| : ℝ) = (m : ℝ) := by
    have : |r| = (m : ℤ) := (Int.natCast_natAbs r).symm
    exact_mod_cast this
  rw [hdelta_m, habs_m]
  have h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet := by
    rw [hnew_even]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL_le) (by decide)
  rcases le_or_gt m L with hmL | hLm
  · have hstep : ∀ d : ℕ, m + d ≤ L →
        ghostDelta p a s k_bullet ((m + d : ℕ) : ℤ) - ghostDelta p a s k_bullet (m : ℤ) ≤
          (d : ℝ) * μ := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (by omega)
        have hmono := ghostDeltaIncrement_mono (p := p) a s k_bullet
          (by omega : 1 ≤ m + d + 1) (by omega : m + d + 1 ≤ L) h2L
        have hinc_step := hmono.trans hinc_le
        rw [ghostDeltaIncrement_eq] at hinc_step
        have hsub_z : ((m + d + 1 : ℕ) : ℤ) - 1 = ((m + d : ℕ) : ℤ) := by omega
        rw [hsub_z] at hinc_step
        have hadd_z : ((m + (d + 1) : ℕ) : ℤ) = ((m + d + 1 : ℕ) : ℤ) := by omega
        rw [hadd_z]
        have hcast_md : ((m + d + 1 : ℕ) : ℤ) = (m : ℤ) + (d : ℤ) + 1 := by push_cast; ring
        have hcast_md0 : ((m + d : ℕ) : ℤ) = (m : ℤ) + (d : ℤ) := by push_cast; ring
        rw [hcast_md, hcast_md0] at hinc_step
        rw [hcast_md0] at ih'
        rw [hcast_md]
        push_cast
        linarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmL
    have hs := hstep d (by omega)
    rw [← hd] at hs
    have hd_r : (d : ℝ) = (L : ℝ) - (m : ℝ) := by
      have : (m : ℤ) + (d : ℤ) = (L : ℤ) := by exact_mod_cast hd.symm
      exact_mod_cast (by omega : (d : ℤ) = (L : ℤ) - (m : ℤ))
    rw [hd_r] at hs
    linarith
  · rcases hinc_lt with h_eq | ⟨_hL_lt, hμ_lt⟩
    · omega
    · have hstep : ∀ d : ℕ, L + d ≤ m →
          (d : ℝ) * μ ≤
            ghostDelta p a s k_bullet ((L + d : ℕ) : ℤ) - ghostDelta p a s k_bullet (L : ℤ) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have ih' := ih (by omega)
          have h2_step : 2 * ((L + d + 1 : ℕ) : ℤ) ≤ newClassicalRank p a s k_bullet := by
            rw [hnew_even]; omega
          have hmono := ghostDeltaIncrement_mono (p := p) a s k_bullet
            (by omega : 1 ≤ L + 1) (by omega : L + 1 ≤ L + d + 1) h2_step
          have hinc_step := hμ_lt.le.trans hmono
          rw [ghostDeltaIncrement_eq] at hinc_step
          have hsub_z : ((L + d + 1 : ℕ) : ℤ) - 1 = ((L + d : ℕ) : ℤ) := by omega
          rw [hsub_z] at hinc_step
          have hadd_z : ((L + (d + 1) : ℕ) : ℤ) = ((L + d + 1 : ℕ) : ℤ) := by omega
          rw [hadd_z]
          have hcast_ld : ((L + d + 1 : ℕ) : ℤ) = (L : ℤ) + (d : ℤ) + 1 := by push_cast; ring
          have hcast_ld0 : ((L + d : ℕ) : ℤ) = (L : ℤ) + (d : ℤ) := by push_cast; ring
          rw [hcast_ld, hcast_ld0] at hinc_step
          rw [hcast_ld0] at ih'
          rw [hcast_ld]
          push_cast
          linarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hLm.le
      have hs := hstep d (by omega)
      rw [← hd] at hs
      have hd_r : (d : ℝ) = (m : ℝ) - (L : ℝ) := by
        have : (L : ℤ) + (d : ℤ) = (m : ℤ) := by exact_mod_cast hd.symm
        exact_mod_cast (by omega : (d : ℤ) = (m : ℤ) - (L : ℤ))
      rw [hd_r] at hs
      linarith

/-- Unconditional finiteness of `ghostNewtonPolygon p a s w_star m` for `‖w_star‖ ≤ 1`. -/
theorem ghostNewtonPolygon_ne_top {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ ≤ 1) (m : ℕ) :
    ghostNewtonPolygon p a s w_star m ≠ ⊤ := by
  have hp2 : p ≠ 2 := by omega
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1_r
  let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  let seq : ℕ → WithTop ℝ := fun j ↦
    padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s j))
  have hadm : TauCeti.IsAdmissible seq := by
    refine TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun j ↦ ?_⟩
    set cj := Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s j)
    by_cases hcj : cj = 0
    · rw [show seq j = padicNormAddVal p K cj from rfl, hcj, AddValuation.map_zero]
      exact le_top
    · rw [show seq j = padicNormAddVal p K cj from rfl, padicNormAddVal_apply_of_ne_zero hcj,
        zero_mul, add_zero, WithTop.coe_le_coe]
      have hmax1 : max ‖w_star‖ ((p : ℝ)⁻¹) ≤ 1 :=
        max_le hw (inv_le_one_of_one_le₀ hp1_r.le)
      have hnorm_cj : ‖cj‖ ≤ 1 :=
        (norm_eval₂_ghostCoeffPoly_le hp2 a s j w_star).trans
          (pow_le_one₀ (by positivity) hmax1)
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr hcj).le hnorm_cj))
        hlogp.le
  have hseq_eval : (fun j : ℕ ↦
      padicNormAddVal p K (PowerSeries.coeff j (evalGhostSeries p a s ι_K w_star))) = seq := by
    funext j; rw [coeff_evalGhostSeries]
  rcases m with _ | m'
  · rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def, hseq_eval,
      TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (fun i hi ↦ by omega)]
    simp [seq]
  · obtain ⟨N, hN_ge, P, Q, hPQ⟩ := exists_isCoprime_ghostCoeffPoly (a := a) (s := s) hp ha hs
      (m' + 1)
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

/-- On any convex sequence `h`, if `(n, (h n).untop₀)` lies on or above a secant chord joining
`n_lo < n < n_hi`, then `n` cannot witness a strict unit-slope break `unitSlope (n - 1) <
unitSlope n`. -/
theorem unitSlope_lt_false_of_chord_ge {h : ℕ → WithTop ℝ} (hh : TauCeti.IsConvexSeq h)
    {n_lo n n_hi : ℕ} (hlt1 : n_lo < n) (hlt2 : n < n_hi)
    (hlo : h n_lo ≠ ⊤) (hn : h n ≠ ⊤) (hhi : h n_hi ≠ ⊤)
    (hchord : ((n - n_lo : ℕ) : ℝ) * (h n_hi).untop₀ +
        ((n_hi - n : ℕ) : ℝ) * (h n_lo).untop₀ ≤
      ((n_hi - n_lo : ℕ) : ℝ) * (h n).untop₀) :
    ¬ (TauCeti.unitSlope h (n - 1) < TauCeti.unitSlope h n) := by
  intro hsl
  have h1 := hh.sub_le_mul_slope (i := n_lo) (j := n) (m := n - 1) hlo
    (by rw [show n - 1 + 1 = n by omega]; exact hn) hlt1.le (by omega)
  have h2 := hh.mul_slope_le_sub (i := n) (j := n_hi) (m := n) hhi hn hlt2.le le_rfl
  have hd1 : (0 : ℝ) < ((n - n_lo : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - n_lo)
  have hd2 : (0 : ℝ) < ((n_hi - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n_hi - n)
  have hd : ((n_hi - n_lo : ℕ) : ℝ) = ((n - n_lo : ℕ) : ℝ) + ((n_hi - n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n_hi - n_lo = (n - n_lo) + (n_hi - n))
  have h1' : ((n_hi - n : ℕ) : ℝ) * ((h n).untop₀ - (h n_lo).untop₀) ≤
      ((n_hi - n : ℕ) : ℝ) * ((n - n_lo : ℕ) : ℝ) * TauCeti.unitSlope h (n - 1) := by
    nlinarith
  rw [mul_comm ((n_hi - n : ℕ) : ℝ) ((n - n_lo : ℕ) : ℝ)] at h1'
  have h2' : ((n - n_lo : ℕ) : ℝ) * ((n_hi - n : ℕ) : ℝ) * TauCeti.unitSlope h n ≤
      ((n - n_lo : ℕ) : ℝ) * ((h n_hi).untop₀ - (h n).untop₀) := by
    nlinarith
  have hsl' : ((n - n_lo : ℕ) : ℝ) * ((n_hi - n : ℕ) : ℝ) * TauCeti.unitSlope h (n - 1) <
      ((n - n_lo : ℕ) : ℝ) * ((n_hi - n : ℕ) : ℝ) * TauCeti.unitSlope h n := by
    nlinarith [mul_pos hd1 hd2]
  rw [hd, add_mul] at hchord
  linarith

/-! ### 2. Near-Steinberg exclusion and affine multiplicity linearity -/

/-- **Near-Steinberg exclusion** (`LTXZ24` Proposition 5.16(1), Conjunct 1): if `L ≥ 1`,
`2 L ≤ d_k^new`, `k' ≠ k`, and `Δ_{k, L} - Δ_{k, L - 1} ≤ v_p(w_{k'} - w_k)`, then
`|k' - k| > L`, `|d_{k'}^ur - c_k| ≥ L`, and `|(d_{k'}^Iw - d_{k'}^ur) - c_k| ≥ L`. -/
theorem nearSteinberg_exclusion {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet k'_bullet L : ℕ}
    (hk_ne : k'_bullet ≠ k_bullet) (hL1 : 1 ≤ L)
    (h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet)
    (hval : ghostDeltaIncrement p a s k_bullet L ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) :
    |(k'_bullet : ℤ) - (k_bullet : ℤ)| > (L : ℤ) ∧
      |unramifiedClassicalRank p a s k'_bullet - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
        (L : ℤ) ∧
      |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s k'_bullet) -
        ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥ (L : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hval_symm :
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
    rw [padicNormAddVal_weight_sub_eq_factorization hp2 hk_ne.symm,
      padicNormAddVal_weight_sub_eq_factorization hp2 hk_ne]
    congr 3
    rw [← Int.natAbs_neg ((k'_bullet : ℤ) - (k_bullet : ℤ)), neg_sub]
  have hinc_lb := ghostDeltaIncrement_ge_half_add_one hp ha1 ha2 hs hL1 h2L
  have hval_fac := padicNormAddVal_weight_sub_eq_factorization (a := a) (s := s) hp2 hk_ne
  rw [hval_fac] at hval
  push_cast at hval
  have hL_le_fac : L ≤ (Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ))).factorization p := by
    have hlt_r : ((2 * L + 1 : ℕ) : ℝ) ≤
        ((2 * ((Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ))).factorization p + 1) : ℕ) : ℝ) := by
      push_cast; linarith
    have hlt_n : 2 * L + 1 ≤
        2 * ((Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ))).factorization p + 1) := by
      exact_mod_cast hlt_r
    omega
  have hk_gt : |(k'_bullet : ℤ) - (k_bullet : ℤ)| > (L : ℤ) := by
    have hdvd : p ^ L ∣ Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ)) :=
      (Nat.pow_dvd_pow p hL_le_fac).trans
        (Nat.ordProj_dvd (Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ))) p)
    have hpos_abs : 0 < Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ)) :=
      Int.natAbs_pos.mpr (by omega)
    have hpL_le : p ^ L ≤ Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ)) :=
      Nat.le_of_dvd hpos_abs hdvd
    have h7L_le : 7 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp L
    have hL_lt_7L : ∀ t : ℕ, 1 ≤ t → t < 7 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · have := ih (by omega); rw [pow_succ]; omega
    have hlt_abs : L < Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ)) :=
      (hL_lt_7L L hL1).trans_le (h7L_le.trans hpL_le)
    have hnatAbs_eq :
        (Int.natAbs ((k'_bullet : ℤ) - (k_bullet : ℤ)) : ℤ) = |(k'_bullet : ℤ) - (k_bullet : ℤ)| :=
      Int.natCast_natAbs _
    omega
  have hrank_ge :
      |unramifiedClassicalRank p a s k'_bullet - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
        (L : ℤ) ∧
      |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s k'_bullet) -
        ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥ (L : ℤ) := by
    by_contra hnot
    have hor : |unramifiedClassicalRank p a s k'_bullet - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤
          ((L - 1 : ℕ) : ℤ) ∨
        |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'_bullet) -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ ((L - 1 : ℕ) : ℤ) := by
      rcases lt_or_ge |unramifiedClassicalRank p a s k'_bullet -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| (L : ℤ) with h1 | h1
      · exact Or.inl (by omega)
      · rcases lt_or_ge |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'_bullet) -
            ((k_bullet : ℤ) + 1 - deltaShift p a s)| (L : ℤ) with h2 | h2
        · exact Or.inr (by omega)
        · exact absurd ⟨h1, h2⟩ hnot
    have hp1_bd := (ghostDelta_sub_deltaPrime_bounds p hp ha1 ha2 hs k_bullet).1
      (L - 1) (L - 1) L k'_bullet le_rfl (by omega) (by omega) h2L (by omega) hk_ne hor
    have hle_dp : ghostDelta p a s k_bullet ((L - 1 : ℕ) : ℤ) ≤
        ghostDeltaPrime p a s k_bullet ((L - 1 : ℕ) : ℤ) := by
      refine ghostDelta_le_ghostDeltaPrime a s k_bullet ?_
      have : 0 ≤ newClassicalRank p a s k_bullet := by omega
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
    have hcast_m1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1, Nat.cast_one]
    have hsub_z : (L : ℤ) - 1 = ((L - 1 : ℕ) : ℤ) := by omega
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hsq : (((L : ℝ) ^ 2 - ((L - 1 : ℕ) : ℝ) ^ 2) / 2) = (L : ℝ) - 1 / 2 := by
      rw [hcast_m1]; ring
    have h1_diff : ((L - (L - 1) : ℕ) : ℝ) = 1 := by
      have : L - (L - 1) = 1 := by omega
      rw [this, Nat.cast_one]
    have h0_diff : ((L - 1 - (L - 1) : ℕ) : ℝ) = 0 := by simp
    rw [h0_diff, zero_mul, zero_add, hsq, h1_diff, one_mul, hval_symm, hval_fac] at hp1_bd
    push_cast at hp1_bd
    rw [ghostDeltaIncrement_eq, hsub_z] at hval
    linarith
  exact ⟨hk_gt, hrank_ge.1, hrank_ge.2⟩

/-- **Multiplicity linearity on `\overline{\mathrm{nS}}`** (`LTXZ24` Proposition 5.26, Conjunct
5): under the hypothesis of `nearSteinberg_exclusion`, `n' ↦ (ghostExp p a s n' k'_bullet : ℤ)`
is affine-linear on `[c_{k_bullet} - L, c_{k_bullet} + L]`. -/
theorem ghostExp_affine_of_le_val {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet k'_bullet L : ℕ}
    (hk_ne : k'_bullet ≠ k_bullet) (hL1 : 1 ≤ L)
    (h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet)
    (hval : ghostDeltaIncrement p a s k_bullet L ≤
      (padicNormAddVal p ℚ_[p]
        (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
          ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) :
    ∃ u v : ℤ, ∀ n' : ℕ,
      |(n' : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) →
      (ghostExp p a s n' k'_bullet : ℤ) = u * (n' : ℤ) + v := by
  obtain ⟨hk_gt, hur_ge, hhi_ge⟩ :=
    nearSteinberg_exclusion hp ha1 ha2 hs hk_ne hL1 h2L hval
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega : 2 < p) hs k_bullet
  have hnew_def := newClassicalRank_eq p a s k_bullet
  set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  have hc_ge_L : (L : ℤ) ≤ c := by dsimp [c] at hnew_def ⊢; omega
  set n_lo : ℕ := (c - (L : ℤ)).toNat
  set n_hi : ℕ := (c + (L : ℤ)).toNat
  have hn_lo_z : (n_lo : ℤ) = c - (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hn_hi_z : (n_hi : ℤ) = c + (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hc'_not : (k'_bullet : ℤ) + 1 - deltaShift p a s ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ) := by
    intro hmem
    rw [hn_lo_z, hn_hi_z, Set.mem_Ioo] at hmem
    have hk_gt' := lt_abs.mp hk_gt
    dsimp [c] at hmem
    omega
  have hur'_not : unramifiedClassicalRank p a s k'_bullet ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ) := by
    intro hmem
    rw [hn_lo_z, hn_hi_z, Set.mem_Ioo] at hmem
    have hur_ge' := le_abs.mp hur_ge
    dsimp [c] at hmem
    omega
  have hhi'_not : 2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
      unramifiedClassicalRank p a s k'_bullet ∉ Set.Ioo (n_lo : ℤ) (n_hi : ℤ) := by
    intro hmem
    rw [hn_lo_z, hn_hi_z, Set.mem_Ioo] at hmem
    have hhi_ge' := le_abs.mp hhi_ge
    dsimp [c] at hmem
    omega
  obtain ⟨u, v, huv⟩ := ghostExp_affine_of_disjoint_centers (by omega) ha1 ha2 hs
    (by omega : n_lo ≤ n_hi) hc'_not hur'_not hhi'_not
  refine ⟨u, v, fun n' hn' ↦ huv n' ?_ ?_⟩
  · have := (abs_le.mp hn').1; omega
  · have := (abs_le.mp hn').2; omega

/-! ### 3. Punctured shifting identities -/

private lemma padicNormAddVal_algebraMap {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (x : ℚ_[p]) :
    padicNormAddVal p K (algebraMap ℚ_[p] K x) = padicNormAddVal p ℚ_[p] x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hax : algebraMap ℚ_[p] K x ≠ 0 := (map_ne_zero (algebraMap ℚ_[p] K)).mpr hx
    rw [padicNormAddVal_apply_of_ne_zero hax, padicNormAddVal_apply_of_ne_zero hx,
      norm_algebraMap']

private lemma padicNormAddVal_sub_eq_left_of_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : (padicNormAddVal p K x).untop₀ < (padicNormAddVal p K y).untop₀) :
    x - y ≠ 0 ∧ (padicNormAddVal p K (x - y)).untop₀ = (padicNormAddVal p K x).untop₀ := by
  have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm_lt : ‖-y‖ < ‖x‖ := by
    rw [norm_neg, norm_eq_rpow_padicNormAddVal (p := p) hx,
      norm_eq_rpow_padicNormAddVal (p := p) hy]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1_r (by linarith)
  have hne_norm : ‖x‖ ≠ ‖-y‖ := hnorm_lt.ne'
  have hsub_ne : x - y ≠ 0 := by
    intro h0
    have hxy : x = y := sub_eq_zero.mp h0
    rw [hxy, norm_neg] at hnorm_lt
    exact lt_irrefl _ hnorm_lt
  have hnorm_eq : ‖x - y‖ = ‖x‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm,
      max_eq_left hnorm_lt.le]
  refine ⟨hsub_ne, ?_⟩
  rw [padicNormAddVal_apply_of_ne_zero hsub_ne, padicNormAddVal_apply_of_ne_zero hx, hnorm_eq]

private lemma padicNormAddVal_prod_untop₀ {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ι : Type*} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i) ≠ 0 ∧
      (padicNormAddVal p K (∏ i ∈ S, f i)).untop₀ =
        ∑ i ∈ S, (padicNormAddVal p K (f i)).untop₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hS_ne : ∀ i ∈ S, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hprod_ne, hprod_val⟩ := ih hS_ne
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul_ne : f a * ∏ i ∈ S, f i ≠ 0 := mul_ne_zero ha_ne hprod_ne
    refine ⟨hmul_ne, ?_⟩
    have hmul_add : (padicNormAddVal p K (f a * ∏ i ∈ S, f i)).untop₀ =
        (padicNormAddVal p K (f a)).untop₀ + (padicNormAddVal p K (∏ i ∈ S, f i)).untop₀ := by
      rw [AddValuation.map_mul, padicNormAddVal_apply_of_ne_zero ha_ne,
        padicNormAddVal_apply_of_ne_zero hprod_ne, ← WithTop.coe_add, WithTop.untop₀_coe,
        WithTop.untop₀_coe, WithTop.untop₀_coe]
    rw [hmul_add, hprod_val]

/-- Exact factoring of an additional root `k_b ∉ {k_a}` out of `ghostHatFactor p a s n {k_a}`. -/
theorem eval_ghostHatFactor_erase_eq_mul {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (n k_a k_b : ℕ) (hne : k_b ≠ k_a) :
    ghostHatFactor p a s n {k_a} =
      (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k_b : ℤ))) ^
        ghostExp p a s n k_b *
      ghostHatFactor p a s n {k_a, k_b} := by
  rw [ghostHatFactor_eq, ghostHatFactor_eq]
  set R := Finset.range (ghostSupportBound p n)
  have hsdiff : R \ {k_a, k_b} = (R \ {k_a}).erase k_b := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  rw [hsdiff]
  by_cases hkb : k_b ∈ R \ {k_a}
  · exact (Finset.mul_prod_erase (R \ {k_a}) _ hkb).symm
  · have hk_ge : ghostSupportBound p n ≤ k_b := by
      by_contra hlt
      exact hkb (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), by simp [hne]⟩)
    rw [ghostExp_eq_zero_of_ge_bound hp ha hs hk_ge, pow_zero, one_mul,
      Finset.erase_eq_of_notMem hkb]

/-- Punctured shifting invariance across `S_ex`: when `k_bullet ∈ S_ex` and `w_star` either equals
`w_{k_bullet}` or satisfies `Δ_{k, L} - Δ_{k, L - 1} ≤ v_p(w_star - w_{k_bullet})` with no roots
outside `S_ex` on `[c_k - L, c_k + L]`, the difference
`v_p(g_{n', \hat S_ex}(w_star)) - v_p(g_{n', \hat S_ex}(w_{k_bullet}))` is affine-linear in `n'`
on `[c_{k_bullet} - L, c_{k_bullet} + L]`. -/
theorem ghostHatFactor_padicNormAddVal_eq_shift {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet L : ℕ} (hL1 : 1 ≤ L)
    (h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet) (S_ex : Finset ℕ)
    (hk_in : k_bullet ∈ S_ex)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K}
    (h_val : w_star = algebraMap ℚ_[p] K
        ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) ∨
      ghostDeltaIncrement p a s k_bullet L ≤
        (padicNormAddVal p K
          (w_star - algebraMap ℚ_[p] K
            ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    (hno_root : ∀ kb : ℕ, kb ∉ S_ex →
      w_star = algebraMap ℚ_[p] K
        ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) →
      ∀ n' : ℕ, |(n' : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) →
      ghostExp p a s n' kb = 0) :
    ∃ α β : ℝ, ∀ n' : ℕ, |(n' : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) →
      Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
          (ghostHatFactor p a s n' S_ex) ≠ 0 ∧
        (padicNormAddVal p K
          (Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
            (ghostHatFactor p a s n' S_ex))).untop₀ -
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n' S_ex).eval
            (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
        α * (n' : ℝ) + β := by
  classical
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  let ι_K : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  let w_pt : ℕ → ℚ_[p] := fun kb ↦ ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p])
  let w_k : K := algebraMap ℚ_[p] K (w_pt k_bullet)
  by_cases hw_eq : w_star = w_k
  · refine ⟨0, 0, fun n' _ ↦ ?_⟩
    have hev_ne : (((ghostHatFactor p a s n' S_ex).eval
        (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      eval_ghostHatFactor_ne_zero hp2 n' hk_in
    have heval_eq : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n' S_ex) =
        algebraMap ℚ_[p] K (((ghostHatFactor p a s n' S_ex).eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) := by
      have hhom := (Polynomial.hom_eval₂ (ghostHatFactor p a s n' S_ex) (RingHom.id ℤ_[p]) ι_K
        (weightPoint p (ghostWeight p a s k_bullet : ℤ))).symm
      rw [RingHom.comp_id] at hhom
      rw [hw_eq]
      exact hhom
    rw [heval_eq, padicNormAddVal_algebraMap]
    refine ⟨(_root_.map_ne_zero (algebraMap ℚ_[p] K)).mpr hev_ne, by ring⟩
  · have h_inc_val : ghostDeltaIncrement p a s k_bullet L ≤
        (padicNormAddVal p K (w_star - w_k)).untop₀ := h_val.resolve_left hw_eq
    have hur_nn := unramifiedClassicalRank_nonneg_of_lt a hp2 hs k_bullet
    have hnew_def := newClassicalRank_eq p a s k_bullet
    set c : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    have hc_ge_L : (L : ℤ) ≤ c := by dsimp [c] at hnew_def ⊢; omega
    set n_hi : ℕ := (c + (L : ℤ)).toNat
    have hn_hi_z : (n_hi : ℤ) = c + (L : ℤ) := Int.toNat_of_nonneg (by omega)
    let S_all : Finset ℕ := Finset.range (ghostSupportBound p n_hi) \ S_ex
    have hhat_prod : ∀ n' : ℕ, |(n' : ℤ) - c| ≤ (L : ℤ) →
        ghostHatFactor p a s n' S_ex = ∏ kb ∈ S_all,
          (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
            ghostExp p a s n' kb := by
      intro n' hn'
      have hn_le_hi : n' ≤ n_hi := by have := (abs_le.mp hn').2; omega
      have hbd_le : ghostSupportBound p n' ≤ ghostSupportBound p n_hi := by
        rw [ghostSupportBound_eq, ghostSupportBound_eq]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hn_le_hi 2)
      rw [ghostHatFactor_eq]
      refine Finset.prod_subset
        (Finset.sdiff_subset_sdiff (Finset.range_mono hbd_le) Finset.Subset.rfl)
        fun kb hkb hnot ↦ ?_
      have hk_ge : ghostSupportBound p n' ≤ kb := by
        by_contra hlt
        exact hnot (Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), (Finset.mem_sdiff.mp hkb).2⟩)
      rw [ghostExp_eq_zero_of_ge_bound hp2 (by omega) hs hk_ge, pow_zero]
    let nearPred : ℕ → Prop := fun kb ↦
      (padicNormAddVal p K (w_star - w_k)).untop₀ ≤
        (padicNormAddVal p ℚ_[p] (w_pt kb - w_pt k_bullet)).untop₀
    have hkb_lin : ∀ kb ∈ S_all, nearPred kb →
        ∃ u v : ℤ, ∀ n' : ℕ, |(n' : ℤ) - c| ≤ (L : ℤ) →
          (ghostExp p a s n' kb : ℤ) = u * (n' : ℤ) + v := by
      intro kb hkb hnear
      have hne_kb : kb ≠ k_bullet := fun heq ↦ (Finset.mem_sdiff.mp hkb).2 (heq ▸ hk_in)
      exact ghostExp_affine_of_le_val hp ha1 ha2 hs hne_kb hL1 h2L (h_inc_val.trans hnear)
    let uFn : ℕ → ℤ := fun kb ↦
      if h : kb ∈ S_all ∧ nearPred kb then (hkb_lin kb h.1 h.2).choose else 0
    let vFn : ℕ → ℤ := fun kb ↦
      if h : kb ∈ S_all ∧ nearPred kb then (hkb_lin kb h.1 h.2).choose_spec.choose else 0
    let dvFn : ℕ → ℝ := fun kb ↦
      if kb ∈ S_all ∧ nearPred kb then
        if w_star = algebraMap ℚ_[p] K (w_pt kb) then 0
        else (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K (w_pt kb))).untop₀ -
          (padicNormAddVal p ℚ_[p] (w_pt k_bullet - w_pt kb)).untop₀
      else 0
    refine ⟨∑ kb ∈ S_all, (uFn kb : ℝ) * dvFn kb, ∑ kb ∈ S_all, (vFn kb : ℝ) * dvFn kb,
      fun n' hn' ↦ ?_⟩
    have hfac_eval : ∀ kb ∈ S_all,
        (w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^ ghostExp p a s n' kb ≠ 0 ∧
        (padicNormAddVal p K
          ((w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^
            ghostExp p a s n' kb)).untop₀ -
        (padicNormAddVal p K
          ((w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^
            ghostExp p a s n' kb)).untop₀ =
        ((uFn kb : ℝ) * (n' : ℝ) + (vFn kb : ℝ)) * dvFn kb := by
      intro kb hkb
      have hne_kb : kb ≠ k_bullet := fun heq ↦ (Finset.mem_sdiff.mp hkb).2 (heq ▸ hk_in)
      have hnot_ex : kb ∉ S_ex := (Finset.mem_sdiff.mp hkb).2
      have hd0_ne : w_pt k_bullet - w_pt kb ≠ 0 :=
        ghostWeight_point_sub_ne_zero hp2_ne a s hne_kb.symm
      have hd0_K_ne : w_k - algebraMap ℚ_[p] K (w_pt kb) ≠ 0 := by
        dsimp [w_k]; rw [← map_sub]; exact (_root_.map_ne_zero _).mpr hd0_ne
      by_cases hnear : nearPred kb
      · have hlin := (hkb_lin kb hkb hnear).choose_spec.choose_spec n' hn'
        have hu_eq : uFn kb = (hkb_lin kb hkb hnear).choose := by
          simp [uFn, hkb, hnear]
        have hv_eq : vFn kb = (hkb_lin kb hkb hnear).choose_spec.choose := by
          simp [vFn, hkb, hnear]
        have hexp_r : (ghostExp p a s n' kb : ℝ) = (uFn kb : ℝ) * (n' : ℝ) + (vFn kb : ℝ) := by
          rw [hu_eq, hv_eq]; exact_mod_cast hlin
        by_cases hw_kb : w_star = algebraMap ℚ_[p] K (w_pt kb)
        · have hexp0 : ghostExp p a s n' kb = 0 := hno_root kb hnot_ex hw_kb n' hn'
          have hdv0 : dvFn kb = 0 := by
            simp [dvFn, hkb, hnear, hw_kb]
          rw [hexp0, pow_zero, pow_zero, hdv0, mul_zero]
          simp
        · have hsub_ne : w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)) ≠ 0 := by
            change w_star - algebraMap ℚ_[p] K (w_pt kb) ≠ 0
            exact sub_ne_zero.mpr hw_kb
          have hdv_eq : dvFn kb =
              (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K (w_pt kb))).untop₀ -
                (padicNormAddVal p ℚ_[p] (w_pt k_bullet - w_pt kb)).untop₀ := by
            simp [dvFn, hkb, hnear, hw_kb]
          refine ⟨pow_ne_zero _ hsub_ne, ?_⟩
          have hpow1 := padicNormAddVal_pow_untop₀ (p := p) hsub_ne (ghostExp p a s n' kb)
          have hnorm_star :
              (padicNormAddVal p K
                  (w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)))).untop₀ =
                (padicNormAddVal p K (w_star - algebraMap ℚ_[p] K (w_pt kb))).untop₀ := rfl
          have hnorm_k :
              (padicNormAddVal p K
                  (w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)))).untop₀ =
                (padicNormAddVal p ℚ_[p] (w_pt k_bullet - w_pt kb)).untop₀ := by
            change (padicNormAddVal p K (w_k - algebraMap ℚ_[p] K (w_pt kb))).untop₀ = _
            dsimp [w_k]; rw [← map_sub, padicNormAddVal_algebraMap]
          have hpow2 := padicNormAddVal_pow_untop₀ (p := p)
            (show w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)) ≠ 0 from hd0_K_ne)
            (ghostExp p a s n' kb)
          rw [hnorm_star] at hpow1
          rw [hnorm_k] at hpow2
          change _ - _ = _
          rw [hpow1, hpow2, hexp_r, hdv_eq]
          ring
      · have hdv0 : dvFn kb = 0 := by
          simp [dvFn, hnear]
        have hlt_q : (padicNormAddVal p ℚ_[p] (w_pt kb - w_pt k_bullet)).untop₀ <
            (padicNormAddVal p K (w_star - w_k)).untop₀ := lt_of_not_ge hnear
        have hsym_q : padicNormAddVal p ℚ_[p] (w_pt k_bullet - w_pt kb) =
            padicNormAddVal p ℚ_[p] (w_pt kb - w_pt k_bullet) := by
          have hneg : w_pt k_bullet - w_pt kb = -(w_pt kb - w_pt k_bullet) := by ring
          by_cases h0 : w_pt kb - w_pt k_bullet = 0
          · rw [hneg, h0, neg_zero]
          · rw [hneg, padicNormAddVal_apply_of_ne_zero (neg_ne_zero.mpr h0),
              padicNormAddVal_apply_of_ne_zero h0, norm_neg]
        have hlt_K :
            (padicNormAddVal p K (w_k - algebraMap ℚ_[p] K (w_pt kb))).untop₀ <
              (padicNormAddVal p K (w_k - w_star)).untop₀ := by
          have h1 : padicNormAddVal p K (w_k - algebraMap ℚ_[p] K (w_pt kb)) =
              padicNormAddVal p ℚ_[p] (w_pt k_bullet - w_pt kb) := by
            dsimp [w_k]; rw [← map_sub, padicNormAddVal_algebraMap]
          have h2 : padicNormAddVal p K (w_k - w_star) = padicNormAddVal p K (w_star - w_k) := by
            have hneg : w_k - w_star = -(w_star - w_k) := by ring
            rw [hneg, padicNormAddVal_apply_of_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw_eq)),
              padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr hw_eq), norm_neg]
          rw [h1, h2, hsym_q]
          exact hlt_q
        obtain ⟨hsub_ne, hsub_val⟩ := padicNormAddVal_sub_eq_left_of_lt hd0_K_ne
          (sub_ne_zero.mpr (Ne.symm hw_eq)) hlt_K
        have hrew_sub :
            (w_k - algebraMap ℚ_[p] K (w_pt kb)) - (w_k - w_star) =
              w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)) := by
          change (w_k - algebraMap ℚ_[p] K (w_pt kb)) - (w_k - w_star) =
            w_star - algebraMap ℚ_[p] K (w_pt kb)
          ring
        rw [hrew_sub] at hsub_ne hsub_val
        refine ⟨pow_ne_zero _ hsub_ne, ?_⟩
        rw [hdv0, mul_zero]
        have hpow1 := padicNormAddVal_pow_untop₀ (p := p) hsub_ne (ghostExp p a s n' kb)
        have hpow2 := padicNormAddVal_pow_untop₀ (p := p)
          (show w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)) ≠ 0 from hd0_K_ne)
          (ghostExp p a s n' kb)
        have hsub_val' :
            (padicNormAddVal p K (w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)))).untop₀ =
              (padicNormAddVal p K
                (w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)))).untop₀ := hsub_val
        rw [hpow1, hpow2, hsub_val', sub_self]
    have hprod1 := padicNormAddVal_prod_untop₀ (p := p) S_all
      (fun kb ↦ (w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^ ghostExp p a s n' kb)
      (fun kb hkb ↦ (hfac_eval kb hkb).1)
    have hprod2 := padicNormAddVal_prod_untop₀ (p := p) S_all
      (fun kb ↦ (w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^ ghostExp p a s n' kb)
      (fun kb hkb ↦ pow_ne_zero _ (by
        have hne_kb : kb ≠ k_bullet := fun heq ↦ (Finset.mem_sdiff.mp hkb).2 (heq ▸ hk_in)
        have hd0 := ghostWeight_point_sub_ne_zero hp2_ne a s hne_kb.symm
        dsimp [w_k]
        change algebraMap ℚ_[p] K (w_pt k_bullet) - algebraMap ℚ_[p] K (w_pt kb) ≠ 0
        rw [← map_sub]; exact (_root_.map_ne_zero _).mpr hd0))
    have heval_star : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n' S_ex) =
        ∏ kb ∈ S_all,
          (w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^ ghostExp p a s n' kb := by
      rw [hhat_prod n' hn']
      change (Polynomial.eval₂RingHom ι_K w_star) _ = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun kb _ ↦ ?_
      change Polynomial.eval₂ ι_K w_star _ = _
      simp [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have heval_k : algebraMap ℚ_[p] K (((ghostHatFactor p a s n' S_ex).eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) =
        ∏ kb ∈ S_all,
          (w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^ ghostExp p a s n' kb := by
      have hhom : algebraMap ℚ_[p] K (((ghostHatFactor p a s n' S_ex).eval
            (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) =
          Polynomial.eval₂ ι_K w_k (ghostHatFactor p a s n' S_ex) := by
        have hhom' := Polynomial.hom_eval₂ (ghostHatFactor p a s n' S_ex) (RingHom.id ℤ_[p]) ι_K
          (weightPoint p (ghostWeight p a s k_bullet : ℤ))
        rw [RingHom.comp_id] at hhom'
        exact hhom'
      rw [hhom, hhat_prod n' hn']
      change (Polynomial.eval₂RingHom ι_K w_k) _ = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun kb _ ↦ ?_
      change Polynomial.eval₂ ι_K w_k _ = _
      simp [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    refine ⟨heval_star ▸ hprod1.1, ?_⟩
    rw [← padicNormAddVal_algebraMap (K := K), heval_star, heval_k, hprod1.2, hprod2.2,
      ← Finset.sum_sub_distrib]
    calc
      ∑ kb ∈ S_all, ((padicNormAddVal p K
          ((w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^
            ghostExp p a s n' kb)).untop₀ -
        (padicNormAddVal p K
          ((w_k - ι_K (weightPoint p (ghostWeight p a s kb : ℤ))) ^
            ghostExp p a s n' kb)).untop₀)
        = ∑ kb ∈ S_all, ((uFn kb : ℝ) * (n' : ℝ) + (vFn kb : ℝ)) * dvFn kb :=
          Finset.sum_congr rfl fun kb hkb ↦ (hfac_eval kb hkb).2
      _ = ∑ kb ∈ S_all, ((uFn kb : ℝ) * dvFn kb * (n' : ℝ) + (vFn kb : ℝ) * dvFn kb) :=
          Finset.sum_congr rfl fun kb _ ↦ by ring
      _ = (∑ kb ∈ S_all, (uFn kb : ℝ) * dvFn kb) * (n' : ℝ) +
          ∑ kb ∈ S_all, (vFn kb : ℝ) * dvFn kb := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]

end PaperLib.ModularForm.GhostSeries
