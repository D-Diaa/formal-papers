/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostGouveaLayers
public import PaperLib.NumberTheory.ModularForms.GhostSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Compact
import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg
import PaperLib.NumberTheory.ModularForms.GhostPuncturedSteps
import PaperLib.NumberTheory.ModularForms.GhostSlopeValuation
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Bergdall–Pollack Unramified Ghost Slope Asymptotics and Gouvêa Distribution

This module proves unconditionally under standard Lean axioms Theorem 3.1 and Corollary 3.2 of
Bergdall–Pollack II (*Trans. Amer. Math. Soc.* **372**, 2019, 357–388) for all primes `p ≥ 5`,
`1 ≤ a ≤ p - 4`, and `s < p - 1`:

1. **Large-weight congruent supporting lines for `5 ≤ p`** (`congruent_five_le_large_slopes`):
   combines the punctured Atkin–Lehner steps of `GhostPuncturedSteps` with the unramified step
   asymptotics of `GhostSlopeValuation` to derive the newform slope `(k - 2) / 2`, Atkin–Lehner
   pairing `s_i + s_{d - 1 - i} = k - 1`, and Newton-polygon contact at `0` and `d_k^ur` for all
   `k_bullet ≥ 12 * p + 50`.
2. **Logarithmic unramified slope asymptotics**
   (`bergdall_pollack_ghost_unramified_slope_asymptotics_proved`): applies a convex-hull
   edge-slope sandwich lemma to prove `|s_i(k) - ((p - 1) / 2) * (i + 1)| ≤ C * log k`.
3. **Weak convergence to Gouvêa's limiting distribution**
   (`bergdall_pollack_ghost_slope_distribution_proved`): splits the normalized empirical slope
   measure into unramified, newform, and anti-unramified blocks and proves weak convergence to
   `gouveaLimitProbMeasure p`.

## References

* J. Bergdall and R. Pollack, "Slopes of modular forms and the ghost conjecture, II",
  *Trans. Amer. Math. Soc.* **372** (2019), 357–388, Theorem 3.1 and Corollary 3.2.

## Companion LaTeX labels

* `\label{thm:mf-ghsa-asymptotics}`: `bergdall_pollack_ghost_unramified_slope_asymptotics_proved`.
* `\label{thm:mf-ghsa-distribution}`: `bergdall_pollack_ghost_slope_distribution_proved`.
-/

public section

open ModularForm.GhostSeries Filter MeasureTheory Topology
open scoped BigOperators ENNReal

namespace PaperLib.ModularForm.GhostSeries

/-! ### 1. Large-weight congruent supporting lines for `5 ≤ p` -/

/-- For `5 ≤ p` and `k_bullet ≥ 12 * p + 50`, the congruent ghost Newton polygon touches
`H = ghostHatVal` at `0` and `d_ur`, has constant slope `(k₀ - 2) / 2` on `[d_ur, d - d_ur)`,
and satisfies Atkin–Lehner pairing `s_i + s_{d - 1 - i} = k₀ - 1` on `[0, d_ur)`. -/
private theorem congruent_five_le_large_slopes {p a s : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k_bullet : ℕ}
    (hk_lg : 12 * p + 50 ≤ k_bullet) :
    let k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    let d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
    let d : ℕ := (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat
    let H : ℕ → ℝ := ghostHatVal p a s {k_bullet} k₀
    let w : ℚ_[p] := ((weightPoint p k₀ : ℤ_[p]) : ℚ_[p])
    (ghostNewtonPolygon p a s w 0 = WithTop.some (H 0)) ∧
    (ghostNewtonPolygon p a s w d_ur = WithTop.some (H d_ur)) ∧
    (∀ n ≤ d_ur, padicNormAddVal p ℚ_[p]
      (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) = WithTop.some (H n)) ∧
    (∀ i, d_ur ≤ i → i < d - d_ur → ghostClassicalSlope p a s k₀ i = ((k₀ : ℝ) - 2) / 2) ∧
    (∀ i < d_ur, ghostClassicalSlope p a s k₀ i +
      ghostClassicalSlope p a s k₀ (d - 1 - i) = (k₀ : ℝ) - 1) := by
  intro k₀ d_ur d H w
  have hp2 : 2 < p := by omega
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs k_bullet
  have hdnew_nn := newClassicalRank_nonneg hp ha1 ha2 hs k_bullet
  have hdur_c : (d_ur : ℤ) = unramifiedClassicalRank p a s k_bullet := Int.toNat_of_nonneg hdur_nn
  have hd_c : (d : ℤ) = 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by dsimp [d]; omega
  have h2dur_le_d : 2 * d_ur ≤ d := by rw [newClassicalRank_eq] at hdnew_nn; omega
  have hk₀_ge : 2 ≤ k₀ := by dsimp [k₀]; rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
  set c : ℝ := ((k₀ : ℝ) - 2) / 2
  set v : ℕ → WithTop ℝ := fun n ↦ padicNormAddVal p ℚ_[p]
    (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p])
  have hv_hat : ∀ n, ghostExp p a s n k_bullet = 0 → v n = WithTop.some (H n) := fun n hexp ↦ by
    have hpoly : ghostCoeffPoly p a s n = ghostHatFactor p a s n {k_bullet} := by
      rw [ghostCoeffPoly_eq_ghostHatFactor_mul hp2 (by omega) hs n {k_bullet},
        Finset.prod_singleton, hexp, pow_zero, mul_one]
    dsimp [v, H]; rw [hpoly]; exact ghostHatVal_eval_congruent hp2.ne' n k_bullet
  have hv_le : ∀ n ≤ d_ur, v n = WithTop.some (H n) := fun n hn ↦
    hv_hat n (by rw [ghostExp_eq]; dsimp only; split_ifs <;> first | rfl | omega)
  have hv_ge : ∀ n, d - d_ur ≤ n → v n = WithTop.some (H n) := fun n hn ↦
    hv_hat n (by rw [ghostExp_eq]; dsimp only; split_ifs <;> first | rfl | omega)
  have hv_top : ∀ n, d_ur < n → n < d - d_ur → v n = ⊤ := fun n hn1 hn2 ↦ by
    have hexp : 0 < ghostExp p a s n k_bullet := by
      rw [ghostExp_eq]; dsimp only
      rw [ite_eq_right (by omega : n ≠ 0),
        ite_eq_left (show unramifiedClassicalRank p a s k_bullet < (n : ℤ) ∧
          (n : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet by omega)]; omega
    have hzero := eval₂_ghostCoeffPoly_eq_zero_of_pos_exp hp2 (by omega) hs hexp
      ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
    have hev : (((ghostCoeffPoly p a s n).eval (weightPoint p k₀) : ℤ_[p]) : ℚ_[p]) = 0 := by
      rw [← hzero]; exact Polynomial.hom_eval₂ (ghostCoeffPoly p a s n) (RingHom.id ℤ_[p])
        PadicInt.Coe.ringHom (weightPoint p k₀)
    dsimp [v]; rw [hev, (padicNormAddVal p ℚ_[p]).map_zero]
  have htheta : ∀ m : ℕ, H (d + m) = H d + (m : ℝ) * ((k₀ : ℝ) - 1) +
      ghostHatVal p a (ghostThetaShiftChar p s k₀) ∅ (2 - k₀) m :=
    ghostHatVal_congruent_theta_eq_of_five_le hp ha1 ha2 hs
  have hH_end : H (d - d_ur) = H d_ur + (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c := by
    have := ghostHatVal_punctured_duality_five hp ha1 ha2 hs k_bullet
    change H (d - d_ur) - H d_ur = (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c at this
    linarith
  have hal_id : ∀ m ≤ d_ur, H (d - m) - H d = H m - (m : ℝ) * ((k₀ : ℝ) - 1) := by
    intro m; induction m with
    | zero => intro _; dsimp [H]; rw [ghostHatVal_zero]; simp
    | succ m ih =>
      intro hm
      have hst := ghostHatVal_congruent_al_step_of_five_le hp ha1 ha2 hs (k_bullet := k_bullet)
        (n := m) (by omega)
      change (H (m + 1) - H m) + (H (d - m) - H (d - 1 - m)) = (k₀ : ℝ) - 1 at hst
      rw [show d - 1 - m = d - (m + 1) by omega] at hst
      have := ih (by omega); push_cast; linarith
  have h2Hd : 2 * H d = (d : ℝ) * ((k₀ : ℝ) - 1) - (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) := by
    have h1 := hal_id d_ur le_rfl
    have hd_sub : ((d - d_ur : ℕ) : ℝ) = (d : ℝ) - (d_ur : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [hd_sub] at hH_end ⊢
    dsimp [c] at hH_end; linarith
  have hsupp_M : ∀ n : ℕ, WithTop.some (H d + ((n : ℝ) - (d : ℝ)) * ((k₀ : ℝ) - 1)) ≤ v n := by
    intro n; rcases le_or_gt n d_ur with h1 | h1
    · rw [hv_le n h1, WithTop.coe_le_coe]
      have hnn := ghostHatVal_nonneg_of_congruent (a := a) (s := s) hp2.ne' (d - n) k_bullet
      have h1' := hal_id n h1
      have hdiff_nn : (0 : ℝ) ≤ ((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ) := by
        have : d_ur ≤ d - d_ur := by omega
        exact sub_nonneg.mpr (by exact_mod_cast this)
      linarith
    · rcases lt_or_ge n (d - d_ur) with h2 | h2
      · rw [hv_top n h1 h2]; exact le_top
      · rcases le_or_gt n d with h3 | h3
        · rw [hv_ge n h2, WithTop.coe_le_coe]
          set m : ℕ := d - n; have hm : m ≤ d_ur := by omega
          have hmn : (n : ℝ) - (d : ℝ) = -(m : ℝ) := by dsimp [m]; rw [Nat.cast_sub h3]; ring
          have hnn := ghostHatVal_nonneg_of_congruent (a := a) (s := s) hp2.ne' m k_bullet
          have hal' := hal_id m hm; rw [show d - m = n by omega] at hal'; rw [hmn]; linarith
        · set m : ℕ := n - d; have hnm : d + m = n := by omega
          have hnn := ghostHatVal_nonneg_of_two_sub (a := a)
            (s := ghostThetaShiftChar p s k₀) hp2.ne' m hk₀_ge
          rw [hv_ge n h2, WithTop.coe_le_coe, ← hnm, htheta m, Nat.cast_add]; linarith
  -- Large-k_bullet step bound: for n < d_ur, H(n + 1) - H(n) ≤ c.
  have hstep_le_c : ∀ n < d_ur, H (n + 1) - H n ≤ c := by
    intro n hn
    have hasym := ghostHatVal_unramified_step_asymptotic hp ha1 ha2 hs (k_bullet := k_bullet)
      (n := n) (by omega)
    have hstep_ub := (abs_le.mp hasym).2
    have ⟨hlo_dur, _⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs k_bullet
    have ⟨hdt1, _, ht13, _, _⟩ := urShift_bounds_five hp ha1 ha2 hs
    have hdur_ub : ((p : ℝ) + 1) * (n : ℝ) ≤ 2 * (k_bullet : ℝ) + 2 * ((p : ℝ) + 1) := by
      have hz : ((p : ℤ) + 1) * (n : ℤ) ≤ 2 * (k_bullet : ℤ) + 2 * ((p : ℤ) + 1) := by nlinarith
      exact_mod_cast hz
    have hlog_le : 4 * (Nat.log p k_bullet : ℝ) ≤ (k_bullet : ℝ) := by
      exact_mod_cast four_mul_log_le hp (n := k_bullet)
    have hk₀_lb : 2 + ((p : ℝ) - 1) * (k_bullet : ℝ) ≤ (k₀ : ℝ) := by
      have hz : 2 + ((p : ℤ) - 1) * (k_bullet : ℤ) ≤ k₀ := by
        dsimp [k₀]; rw [ghostWeight_eq, ghostBaseWeight_eq]
        have : (p - 1 : ℕ) * k_bullet = ((p : ℤ) - 1) * (k_bullet : ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        omega
      exact_mod_cast hz
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hklg_r : 12 * (p : ℝ) + 50 ≤ (k_bullet : ℝ) := by exact_mod_cast hk_lg
    have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have h2p1_pos : (0 : ℝ) < 2 * ((p : ℝ) + 1) := by positivity
    apply le_of_mul_le_mul_left _ h2p1_pos
    have hm1 : 2 * ((p : ℝ) + 1) * (H (n + 1) - H n) ≤
        ((p : ℝ) - 1) * (((p : ℝ) + 1) * (n : ℝ)) +
          ((p : ℝ) + 1) * (4 * (Nat.log p k_bullet : ℝ)) +
          ((p : ℝ) + 1) * (8 * (p : ℝ) + 24) := by
      have h := mul_le_mul_of_nonneg_left hstep_ub h2p1_pos.le
      linarith
    have hm2 : ((p : ℝ) - 1) * (((p : ℝ) + 1) * (n : ℝ)) ≤
        ((p : ℝ) - 1) * (2 * (k_bullet : ℝ) + 2 * ((p : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hdur_ub (by linarith)
    have hm3 : ((p : ℝ) + 1) * (4 * (Nat.log p k_bullet : ℝ)) ≤ ((p : ℝ) + 1) * (k_bullet : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le hp1_pos.le
    have hm4 : ((p : ℝ) + 1) * (((p : ℝ) - 1) * (k_bullet : ℝ)) ≤
        2 * ((p : ℝ) + 1) * c := by
      dsimp [c]
      have h := mul_le_mul_of_nonneg_left (show ((p : ℝ) - 1) * (k_bullet : ℝ) ≤ (k₀ : ℝ) - 2
        by linarith) hp1_pos.le
      linarith
    have hm5 : (10 * (p : ℝ) + 22) * ((p : ℝ) + 1) ≤
        ((p : ℝ) * ((p : ℝ) - 3)) * (k_bullet : ℝ) := by
      have ha : 2 * (p : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 3) := by nlinarith
      have hb : 2 * (p : ℝ) * (12 * (p : ℝ) + 50) ≤ (p : ℝ) * ((p : ℝ) - 3) * (k_bullet : ℝ) :=
        mul_le_mul ha hklg_r (by linarith) (by nlinarith)
      nlinarith
    linarith
  have hsec : ∀ j ≤ d_ur, H d_ur - H j ≤ c * ((d_ur : ℝ) - (j : ℝ)) := by
    intro j hj
    have hind : ∀ t ≤ d_ur, H d_ur - H (d_ur - t) ≤ c * (t : ℝ) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hst := hstep_le_c (d_ur - (t + 1)) (by omega)
        rw [show d_ur - (t + 1) + 1 = d_ur - t by omega] at hst
        have := ih (by omega); push_cast; linarith
    have hres := hind (d_ur - j) (by omega)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at hres
  have hsupp_L : ∀ n : ℕ, WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c) ≤ v n := by
    have hsupp_r : ∀ n, d - d_ur ≤ n → n ≤ d → H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c ≤ H n := by
      intro n hn1 hn2; set m : ℕ := d - n; have hm : m ≤ d_ur := by omega
      have h1 : H n - H d = H m - (m : ℝ) * ((k₀ : ℝ) - 1) := by
        simpa [show d - m = n by omega] using hal_id m hm
      have h2 : H (d - d_ur) - H d = H d_ur - (d_ur : ℝ) * ((k₀ : ℝ) - 1) := hal_id d_ur le_rfl
      have hsub : (d_ur : ℝ) - (m : ℝ) = (n : ℝ) - ((d - d_ur : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : d_ur ≤ d)]; dsimp [m]; rw [Nat.cast_sub hn2]; ring
      have hsecm := hsec m hm
      have hc_le : 2 * c ≤ (k₀ : ℝ) - 1 := by dsimp [c]; linarith
      have hmul : c * ((d_ur : ℝ) - (m : ℝ)) ≤ (((k₀ : ℝ) - 1) - c) * ((d_ur : ℝ) - (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (by exact_mod_cast hm))
      have hL_eq : (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c) - H d_ur =
          (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c + ((d_ur : ℝ) - (m : ℝ)) * c := by
        rw [hsub]; ring
      linarith
    intro n; rcases le_or_gt n d_ur with h1 | h1
    · rw [hv_le n h1, WithTop.coe_le_coe]; linarith [hsec n h1]
    · rcases lt_or_ge n (d - d_ur) with h2 | h2
      · rw [hv_top n h1 h2]; exact le_top
      · rcases le_or_gt n d with h3 | h3
        · rw [hv_ge n h2, WithTop.coe_le_coe]; exact hsupp_r n h2 h3
        · set m : ℕ := n - d; have hnm : d + m = n := by omega
          have hd_supp := hsupp_r d (by omega) le_rfl
          have hnn := ghostHatVal_nonneg_of_two_sub (a := a)
            (s := ghostThetaShiftChar p s k₀) hp2.ne' m hk₀_ge
          have hck : c ≤ (k₀ : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge
            dsimp [c]; linarith
          have hmul : (m : ℝ) * c ≤ (m : ℝ) * ((k₀ : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hck (Nat.cast_nonneg _)
          rw [hv_ge n h2, WithTop.coe_le_coe, ← hnm, htheta m, Nat.cast_add]; linarith
  -- Deduce Newton polygon properties from hsupp_L and hsupp_M.
  have hconv_aff : ∀ (α β : ℝ), TauCeti.IsConvexSeq (fun n : ℕ ↦ WithTop.some (α + β * (n : ℝ))) :=
    fun α β ↦ by
      rw [TauCeti.isConvexSeq_iff_two_mul_le]
      refine ⟨by rw [show {n : ℕ | (WithTop.some (α + β * (n : ℝ))) ≠ ⊤} = Set.univ from
          Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top]; exact Set.ordConnected_univ,
        fun n _ _ ↦ by simp only [WithTop.untop₀_coe]; push_cast; linarith⟩
  set h : ℕ → WithTop ℝ := TauCeti.lowerConvexEnvelope v
  have hNP_eq : ghostNewtonPolygon p a s w = h := ghostNewtonPolygon_at_weightPoint a s k₀
  have hv_adm : TauCeti.IsAdmissible v :=
    TauCeti.isAdmissible_iff.mpr ⟨H d_ur - (d_ur : ℝ) * c, c, fun m ↦ by
      simpa [show (H d_ur - (d_ur : ℝ) * c) + c * (m : ℝ) = H d_ur + ((m : ℝ) - (d_ur : ℝ)) * c
        by ring] using hsupp_L m⟩
  have hh_le_v : h ≤ v := TauCeti.lowerConvexEnvelope_le hv_adm
  have hL_le_h : ∀ n : ℕ, WithTop.some (H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c) ≤ h n := fun n ↦ by
    have := TauCeti.le_lowerConvexEnvelope (hconv_aff (H d_ur - (d_ur : ℝ) * c) c)
      (fun m ↦ by
        have hlin : (H d_ur - (d_ur : ℝ) * c) + c * (m : ℝ) =
            H d_ur + ((m : ℝ) - (d_ur : ℝ)) * c := by ring
        simpa [hlin] using hsupp_L m) n
    have hlin : (H d_ur - (d_ur : ℝ) * c) + c * (n : ℝ) =
        H d_ur + ((n : ℝ) - (d_ur : ℝ)) * c := by ring
    simpa [hlin] using this
  have hh_0 : h 0 = WithTop.some (H 0) := by
    have hnn_v : ∀ n : ℕ, WithTop.some (0 : ℝ) ≤ v n := fun n ↦ by
      rcases le_or_gt n d_ur with h1 | h1
      · rw [hv_le n h1, WithTop.coe_le_coe]
        exact ghostHatVal_nonneg_of_congruent (a := a) (s := s) hp2.ne' n k_bullet
      · rcases lt_or_ge n (d - d_ur) with h2 | h2
        · rw [hv_top n h1 h2]; exact le_top
        · rw [hv_ge n h2, WithTop.coe_le_coe]
          exact ghostHatVal_nonneg_of_congruent (a := a) (s := s) hp2.ne' n k_bullet
    have h0_le : WithTop.some (0 : ℝ) ≤ h 0 := by
      simpa using TauCeti.le_lowerConvexEnvelope (hconv_aff 0 0)
        (fun m ↦ by simpa using hnn_v m) 0
    have hH0 : H 0 = 0 := ghostHatVal_zero p a s {k_bullet} k₀
    exact le_antisymm ((hh_le_v 0).trans_eq (hv_le 0 (Nat.zero_le _))) (by rwa [hH0])
  have hh_dur : h d_ur = WithTop.some (H d_ur) :=
    le_antisymm ((hh_le_v d_ur).trans_eq (hv_le d_ur le_rfl)) (by simpa using hL_le_h d_ur)
  have hh_end : h (d - d_ur) = WithTop.some (H (d - d_ur)) := by
    have h1 := hL_le_h (d - d_ur)
    rw [show H d_ur + (((d - d_ur : ℕ) : ℝ) - (d_ur : ℝ)) * c = H (d - d_ur) from hH_end.symm] at h1
    exact le_antisymm ((hh_le_v (d - d_ur)).trans_eq (hv_ge (d - d_ur) le_rfl)) h1
  -- Newform slopes on [d_ur, d - d_ur).
  have hnewform : ∀ i, d_ur ≤ i → i < d - d_ur → ghostClassicalSlope p a s k₀ i = c := by
    intro i hi1 hi2
    have hh_conv : TauCeti.IsConvexSeq h := TauCeti.isConvexSeq_lowerConvexEnvelope v
    have hh_ne : ∀ n, d_ur ≤ n → n ≤ d - d_ur → h n ≠ ⊤ := fun n hn1 hn2 ↦
      hh_conv.ne_top_of_le_of_le (by rw [hh_dur]; exact WithTop.coe_ne_top)
        (by rw [hh_end]; exact WithTop.coe_ne_top) hn1 hn2
    have hmono : ∀ j k, d_ur ≤ j → j ≤ k → k < d - d_ur →
        TauCeti.unitSlope h j ≤ TauCeti.unitSlope h k := by
      intro j k hj hjk hk_lt; induction k, hjk using Nat.le_induction with
      | base => rfl
      | succ k hjk' ih =>
        have h2 := (TauCeti.isConvexSeq_iff_two_mul_le.mp hh_conv).2 k
          (hh_ne k (by omega) (by omega)) (hh_ne (k + 2) (by omega) (by omega))
        exact (ih (by omega)).trans (by rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]; linarith)
    have hc_le : c ≤ TauCeti.unitSlope h d_ur := by
      have h1 := hL_le_h (d_ur + 1)
      rw [← WithTop.coe_untop₀_of_ne_top (hh_ne (d_ur + 1) (by omega) (by omega)),
        WithTop.coe_le_coe] at h1
      rw [TauCeti.unitSlope_def, hh_dur, WithTop.untop₀_coe]; push_cast at h1; linarith
    have hle_c : TauCeti.unitSlope h (d - d_ur - 1) ≤ c := by
      have h1 := hL_le_h (d - d_ur - 1)
      rw [← WithTop.coe_untop₀_of_ne_top (hh_ne (d - d_ur - 1) (by omega) (by omega)),
        WithTop.coe_le_coe, Nat.cast_sub (by omega : 1 ≤ d - d_ur)] at h1
      rw [TauCeti.unitSlope_def, show d - d_ur - 1 + 1 = d - d_ur by omega, hh_end,
        WithTop.untop₀_coe, hH_end]; push_cast at h1; linarith
    rw [ghostClassicalSlope_eq, hNP_eq]; change TauCeti.unitSlope h i = c
    exact le_antisymm ((hmono i (d - d_ur - 1) hi1 (by omega) (by omega)).trans hle_c)
      (hc_le.trans (hmono d_ur i le_rfl hi1 hi2))
  -- Atkin-Lehner pairing on [0, d_ur) via reflection + truncation.
  have hpairing : ∀ i < d_ur,
      ghostClassicalSlope p a s k₀ i + ghostClassicalSlope p a s k₀ (d - 1 - i) = (k₀ : ℝ) - 1 := by
    intro i hi
    let tr_L : ℕ → WithTop ℝ := fun m ↦ if m ≤ d_ur then v m else ⊤
    let tr_d : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then v m else ⊤
    let v_ref : ℕ → WithTop ℝ := fun m ↦ if m ≤ d then tr_d (d - m) else ⊤
    have hv0_ne : v 0 ≠ ⊤ := by rw [hv_le 0 (Nat.zero_le _)]; exact WithTop.coe_ne_top
    have htrunc_L : ∀ n ≤ d_ur, h n = TauCeti.lowerConvexEnvelope tr_L n :=
      lce_truncate_of_supporting_line hv0_ne (hv_le d_ur le_rfl) hsupp_L
    have htrunc_d : ∀ n ≤ d, h n = TauCeti.lowerConvexEnvelope tr_d n :=
      lce_truncate_of_supporting_line hv0_ne (hv_ge d (by omega)) hsupp_M
    have hvref_0 : v_ref 0 ≠ ⊤ := by dsimp [v_ref, tr_d]; simp [hv_ge d (by omega)]
    have hvref_dur : v_ref d_ur = WithTop.some (H (d - d_ur)) := by
      dsimp [v_ref, tr_d]; simp [show d_ur ≤ d by omega, hv_ge (d - d_ur) le_rfl]
    have hvref_supp : ∀ m : ℕ,
        WithTop.some (H (d - d_ur) + ((m : ℝ) - (d_ur : ℝ)) * (-c)) ≤ v_ref m := fun m ↦ by
      dsimp [v_ref, tr_d]; split_ifs with hm1 hm2
      · have heq : H (d - d_ur) + ((m : ℝ) - (d_ur : ℝ)) * (-c) =
            H d_ur + (((d - m : ℕ) : ℝ) - (d_ur : ℝ)) * c := by
          rw [hH_end, Nat.cast_sub (by omega : d_ur ≤ d), Nat.cast_sub hm1]; ring
        have hle := hsupp_L (d - m); rw [← heq] at hle; exact hle
      · exact absurd (Nat.sub_le d m) hm2
      · exact le_top
    have htrunc_ref : ∀ m ≤ d_ur, TauCeti.lowerConvexEnvelope v_ref m =
        TauCeti.lowerConvexEnvelope (fun r ↦ if r ≤ d_ur then v_ref r else ⊤) m :=
      lce_truncate_of_supporting_line hvref_0 hvref_dur hvref_supp
    have href_left_eq : (fun r ↦ if r ≤ d_ur then v_ref r else ⊤) =
        fun r ↦ tr_L r + WithTop.some (H d + (-((k₀ : ℝ) - 1)) * (r : ℝ)) := by
      ext r; dsimp [v_ref, tr_d, tr_L]; split_ifs with hr1 hr2 hr3
      · rw [hv_ge (d - r) (by omega), hv_le r hr1]
        exact congrArg WithTop.some (by linarith [hal_id r hr1])
      · omega
      · omega
      · simp
    have htrL_adm : TauCeti.IsAdmissible tr_L :=
      TauCeti.isAdmissible_of_forall_gt (p := d_ur) fun m hm ↦ by dsimp [tr_L]; simp [not_le.mpr hm]
    have hNP_pair : ∀ m ≤ d_ur,
        (h (d - m)).untop₀ = (h m).untop₀ + H d - ((k₀ : ℝ) - 1) * (m : ℝ) := fun m hm ↦ by
      have htrd_gt : ∀ n, d < n → tr_d n = ⊤ := fun n hn ↦ by dsimp [tr_d]; simp [not_le.mpr hn]
      have h1 : TauCeti.lowerConvexEnvelope v_ref m =
          if m ≤ d then TauCeti.lowerConvexEnvelope tr_d (d - m) else ⊤ :=
        congrFun (TauCeti.lowerConvexEnvelope_reflect htrd_gt) m
      rw [ite_eq_left (by omega : m ≤ d), ← htrunc_d (d - m) (Nat.sub_le d m)] at h1
      have h2 := htrunc_ref m hm
      rw [href_left_eq, lce_add_affine htrL_adm (H d) (-((k₀ : ℝ) - 1))] at h2
      dsimp only at h2; rw [← htrunc_L m hm] at h2
      have hm_ne : h m ≠ ⊤ := by
        rw [htrunc_L m hm]
        exact (TauCeti.lowerConvexEnvelope_ne_top_iff htrL_adm).mpr
          ⟨0, Nat.zero_le m, d_ur, hm, by dsimp [tr_L]; simp [hv0_ne],
            by dsimp [tr_L]; simp [hv_le d_ur le_rfl]⟩
      rw [← h1, h2, ← WithTop.coe_untop₀_of_ne_top hm_ne]
      change (WithTop.some ((h m).untop₀ + (H d + (-((k₀ : ℝ) - 1)) * (m : ℝ)))).untop₀ = _
      rw [WithTop.untop₀_coe, WithTop.untop₀_coe]; ring
    rw [ghostClassicalSlope_eq, ghostClassicalSlope_eq, hNP_eq,
      TauCeti.unitSlope_def, TauCeti.unitSlope_def]
    change (h (i + 1)).untop₀ - (h i).untop₀ +
      ((h (d - 1 - i + 1)).untop₀ - (h (d - 1 - i)).untop₀) = (k₀ : ℝ) - 1
    rw [show d - 1 - i + 1 = d - i by omega, show d - 1 - i = d - (i + 1) by omega,
      hNP_pair i hi.le, hNP_pair (i + 1) (by omega)]
    push_cast; ring
  exact ⟨hNP_eq.symm ▸ hh_0, hNP_eq.symm ▸ hh_dur, hv_le, hnewform, hpairing⟩

/-! ### 4. Convex-hull edge-slope sandwich and Bergdall–Pollack Theorem 3.1 -/

/-- **Convex-hull edge-slope sandwich**: if `v : ℕ → WithTop ℝ` agrees with `f : ℕ → ℝ` on `0..N`,
its lower convex envelope `L` touches `f` at `0` and `N`, and `|(f (n + 1) - f n) - α * n| ≤ E`
for all `0 ≤ n < N` with `α ≥ 0`, then every unit slope `s_i` (`0 ≤ i < N`) satisfies
`|s_i - α * i| ≤ E`. -/
private lemma lce_unitSlope_sandwich {v : ℕ → WithTop ℝ} {f : ℕ → ℝ} {N : ℕ} {α E : ℝ}
    (hα : 0 ≤ α) (hv_eq : ∀ n ≤ N, v n = WithTop.some (f n))
    (hL0 : TauCeti.lowerConvexEnvelope v 0 = WithTop.some (f 0))
    (hLN : TauCeti.lowerConvexEnvelope v N = WithTop.some (f N))
    (hstep : ∀ n < N, |(f (n + 1) - f n) - α * (n : ℝ)| ≤ E) :
    ∀ i < N, |TauCeti.unitSlope (TauCeti.lowerConvexEnvelope v) i - α * (i : ℝ)| ≤ E := by
  set L := TauCeti.lowerConvexEnvelope v
  have hL_conv : TauCeti.IsConvexSeq L := TauCeti.isConvexSeq_lowerConvexEnvelope v
  have hv_adm : TauCeti.IsAdmissible v :=
    TauCeti.isAdmissible_of_lowerConvexEnvelope_ne_top (n := 0) (by
      change L 0 ≠ ⊤; rw [hL0]; exact WithTop.coe_ne_top)
  have hL_le : L ≤ v := TauCeti.lowerConvexEnvelope_le hv_adm
  have hL_ne : ∀ n ≤ N, L n ≠ ⊤ := fun n hn ↦
    hL_conv.ne_top_of_le_of_le (by rw [hL0]; exact WithTop.coe_ne_top)
      (by rw [hLN]; exact WithTop.coe_ne_top) (Nat.zero_le n) hn
  have hL_le_f : ∀ n ≤ N, (L n).untop₀ ≤ f n := fun n hn ↦ by
    have h1 := (hL_le n).trans_eq (hv_eq n hn)
    rwa [← WithTop.coe_untop₀_of_ne_top (hL_ne n hn), WithTop.coe_le_coe] at h1
  have hslope_mono : ∀ j k, j ≤ k → k < N → TauCeti.unitSlope L j ≤ TauCeti.unitSlope L k := by
    intro j k hjk hkN; induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk' ih =>
      have h2 := (TauCeti.isConvexSeq_iff_two_mul_le.mp hL_conv).2 k
        (hL_ne k (by omega)) (hL_ne (k + 2) (by omega))
      exact (ih (by omega)).trans (by rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]; linarith)
  -- Vertex property: if L k < v k (0 < k < N), then unitSlope L (k - 1) = unitSlope L k.
  have hnonvertex_linear : ∀ k, 0 < k → k < N → (L k).untop₀ < f k →
      TauCeti.unitSlope L (k - 1) = TauCeti.unitSlope L k := by
    intro k hk0 hkN hlt
    have hle := hslope_mono (k - 1) k (by omega) hkN
    by_contra hne
    have hstrict : TauCeti.unitSlope L (k - 1) < TauCeti.unitSlope L k := lt_of_le_of_ne hle hne
    -- Raising L at k by a small ε > 0 preserves convexity and stays ≤ v, contradicting maximality.
    set sL := TauCeti.unitSlope L (k - 1); set sR := TauCeti.unitSlope L k
    set ε : ℝ := min ((f k - (L k).untop₀) / 2) ((sR - sL) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    set val : ℝ := (L k).untop₀ + ε
    let g : ℕ → WithTop ℝ := fun n ↦ if n = k then WithTop.some val else L n
    have hg_ne : ∀ n, g n ≠ ⊤ ↔ L n ≠ ⊤ := fun n ↦ by
      dsimp only [g]; split_ifs with hnk
      · rw [hnk]; exact ⟨fun _ ↦ hL_ne k hkN.le, fun _ ↦ WithTop.coe_ne_top⟩
      · rfl
    have hg_conv : TauCeti.IsConvexSeq g := by
      rw [TauCeti.isConvexSeq_iff_two_mul_le]
      have hconv := TauCeti.isConvexSeq_iff_two_mul_le.mp hL_conv
      refine ⟨by convert hconv.1 using 1; ext n; exact hg_ne n, fun n hn0 hn2 ↦ ?_⟩
      rw [hg_ne] at hn0 hn2
      have h2 := hconv.2 n hn0 hn2
      by_cases h1 : n + 1 = k
      · dsimp only [g]; rw [ite_eq_left h1, ite_eq_right (by omega : n ≠ k),
          ite_eq_right (by omega : n + 2 ≠ k), WithTop.untop₀_coe]
        have hkm1 : n = k - 1 := by omega
        have hkp1 : n + 2 = k + 1 := by omega
        rw [hkp1, hkm1]
        have hε_le : ε ≤ (sR - sL) / 2 := min_le_right _ _
        dsimp [sL, sR] at hε_le
        rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def, show k - 1 + 1 = k by omega] at hε_le
        dsimp only [val]; linarith
      · have hge : ∀ m, (L m).untop₀ ≤ (g m).untop₀ := fun m ↦ by
          dsimp only [g]; split_ifs with hmk
          · rw [hmk, WithTop.untop₀_coe]; dsimp only [val]; linarith
          · rfl
        have hmid : (g (n + 1)).untop₀ = (L (n + 1)).untop₀ := by
          dsimp only [g]; rw [ite_eq_right h1]
        rw [hmid]; linarith [hge n, hge (n + 2)]
    have hg_le : g ≤ v := fun n ↦ by
      dsimp only [g]; split_ifs with hnk
      · rw [hnk, hv_eq k hkN.le, WithTop.coe_le_coe]
        have : ε ≤ (f k - (L k).untop₀) / 2 := min_le_left _ _
        dsimp only [val]; linarith
      · exact hL_le n
    have hcontra : g k ≤ L k := TauCeti.le_lowerConvexEnvelope hg_conv hg_le k
    dsimp only [g] at hcontra; rw [ite_eq_left rfl, ← WithTop.coe_untop₀_of_ne_top (hL_ne k hkN.le),
      WithTop.coe_le_coe] at hcontra; dsimp only [val] at hcontra; linarith
  intro i hi
  -- Find left vertex a ≤ i with L a = f a and unitSlope L a = unitSlope L i.
  have hleft : ∃ a ≤ i, (L a).untop₀ = f a ∧ TauCeti.unitSlope L a = TauCeti.unitSlope L i := by
    have hind : ∀ m ≤ i, ∃ a ≤ m, (L a).untop₀ = f a ∧
        TauCeti.unitSlope L a = TauCeti.unitSlope L m := by
      intro m; induction m with
      | zero =>
        intro _; exact ⟨0, le_rfl, by rw [hL0, WithTop.untop₀_coe], rfl⟩
      | succ m ih =>
        intro hm
        by_cases heq : (L (m + 1)).untop₀ = f (m + 1)
        · exact ⟨m + 1, le_rfl, heq, rfl⟩
        · have hlt : (L (m + 1)).untop₀ < f (m + 1) :=
            lt_of_le_of_ne (hL_le_f (m + 1) (by omega)) heq
          have hlin := hnonvertex_linear (m + 1) (by omega) (by omega) hlt
          rw [show m + 1 - 1 = m by omega] at hlin
          obtain ⟨a, ham, hfa, hsa⟩ := ih (by omega)
          exact ⟨a, by omega, hfa, hsa.trans hlin⟩
    exact hind i le_rfl
  -- Find right vertex b > i (b ≤ N) with L b = f b and unitSlope L (b - 1) = unitSlope L i.
  have hright : ∃ b, i < b ∧ b ≤ N ∧ (L b).untop₀ = f b ∧
      TauCeti.unitSlope L (b - 1) = TauCeti.unitSlope L i := by
    have hind : ∀ t ≤ N - (i + 1), ∃ b, N - t ≤ b ∧ b ≤ N ∧ (L b).untop₀ = f b ∧
        TauCeti.unitSlope L (b - 1) = TauCeti.unitSlope L (N - t - 1) := by
      intro t; induction t with
      | zero =>
        intro _; exact ⟨N, by omega, le_rfl, by rw [hLN, WithTop.untop₀_coe], by simp⟩
      | succ t ih =>
        intro ht
        set k := N - (t + 1)
        by_cases heq : (L k).untop₀ = f k
        · exact ⟨k, le_rfl, by omega, heq, rfl⟩
        · have hlt : (L k).untop₀ < f k := lt_of_le_of_ne (hL_le_f k (by omega)) heq
          have hlin := hnonvertex_linear k (by omega) (by omega) hlt
          obtain ⟨b, hkb, hbN, hfb, hsb⟩ := ih (by omega)
          rw [show N - t - 1 = k by omega] at hsb
          exact ⟨b, by omega, hbN, hfb, hsb.trans hlin.symm⟩
    obtain ⟨b, hb1, hb2, hfb, hsb⟩ := hind (N - (i + 1)) le_rfl
    rw [show N - (N - (i + 1)) = i + 1 by omega] at hb1 hsb
    rw [show i + 1 - 1 = i by omega] at hsb
    exact ⟨b, by omega, hb2, hfb, hsb⟩
  obtain ⟨a, hai, hfa, hsa⟩ := hleft
  obtain ⟨b, hib, hbN, hfb, hsb⟩ := hright
  have hub : TauCeti.unitSlope L i ≤ α * (i : ℝ) + E := by
    rw [← hsa, TauCeti.unitSlope_def, hfa]
    have h1 := hL_le_f (a + 1) (by omega)
    have h2 := (abs_le.mp (hstep a (by omega))).2
    have h3 : α * (a : ℝ) ≤ α * (i : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hai) hα
    linarith
  have hlb : α * (i : ℝ) - E ≤ TauCeti.unitSlope L i := by
    rw [← hsb, TauCeti.unitSlope_def, show b - 1 + 1 = b by omega, hfb]
    have h1 := hL_le_f (b - 1) (by omega)
    have h2 := (abs_le.mp (hstep (b - 1) (by omega))).1
    rw [show b - 1 + 1 = b by omega] at h2
    have h3 : α * (i : ℝ) ≤ α * ((b - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show i ≤ b - 1 by omega)) hα
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Bergdall–Pollack Theorem 3.1 (proved under standard Lean axioms)**: for `5 ≤ p`,
`1 ≤ a ≤ p - 4`, and `s < p - 1`, there exists `C ≥ 0` such that for all `k_bullet ≥ 1` and
`0 ≤ i < d_k^ur`, `|s_i(k) - ((p - 1) / 2) * (i + 1)| ≤ C * log k`. -/
theorem bergdall_pollack_ghost_unramified_slope_asymptotics_proved
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k_bullet : ℕ, 1 ≤ k_bullet → ∀ i : ℕ,
      (i : ℤ) < unramifiedClassicalRank p a s k_bullet →
      |ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i -
        ((p : ℝ) - 1) / 2 * ((i : ℝ) + 1)| ≤
          C * Real.log (ghostWeight p a s k_bullet : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  set K₀ : ℕ := 12 * p + 50
  -- Finite maximum over the finitely many pairs (k_bullet, i) with 1 ≤ k_bullet < K₀ and i < d_ur.
  let err : ℕ → ℕ → ℝ := fun kb i ↦
    |ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i -
      ((p : ℝ) - 1) / 2 * ((i : ℝ) + 1)|
  let C_fin : ℝ := ∑ kb ∈ Finset.range K₀, ∑ i ∈ Finset.range (2 * K₀ + 4), err kb i
  have hC_fin_nn : 0 ≤ C_fin :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set C : ℝ := max C_fin (5 * (p : ℝ) + 15)
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C, hC_nn, fun k_bullet hk1 i hi ↦ ?_⟩
  have hk_ge6 : (6 : ℝ) ≤ (ghostWeight p a s k_bullet : ℝ) := by
    have : 6 ≤ ghostWeight p a s k_bullet := by
      rw [ghostWeight_eq, ghostBaseWeight_eq]
      have : 4 * 1 ≤ (p - 1) * k_bullet := Nat.mul_le_mul (by omega) hk1
      omega
    exact_mod_cast this
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (ghostWeight p a s k_bullet : ℝ) := by
    have he6 : Real.exp 1 ≤ (ghostWeight p a s k_bullet : ℝ) :=
      le_trans (le_trans (by linarith [Real.exp_one_lt_d9]) (by norm_num : (3 : ℝ) ≤ 6)) hk_ge6
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (ghostWeight p a s k_bullet : ℝ) := Real.log_le_log (Real.exp_pos 1) he6
  by_cases hlg : K₀ ≤ k_bullet
  · obtain ⟨hNP0, hNPdur, hv_le, _, _⟩ := congruent_five_le_large_slopes hp ha1 ha2 hs hlg
    set k₀ : ℤ := (ghostWeight p a s k_bullet : ℤ)
    set d_ur : ℕ := (unramifiedClassicalRank p a s k_bullet).toNat
    have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs k_bullet
    have hdur_c : (d_ur : ℤ) = unramifiedClassicalRank p a s k_bullet := Int.toNat_of_nonneg hdur_nn
    have hi_lt : i < d_ur := by omega
    have hsand := lce_unitSlope_sandwich (α := ((p : ℝ) - 1) / 2)
      (E := 2 * (Nat.log p k_bullet : ℝ) + 4 * (p : ℝ) + 12) (by
        have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith)
      hv_le (by rw [← ghostNewtonPolygon_at_weightPoint]; exact hNP0)
      (by rw [← ghostNewtonPolygon_at_weightPoint]; exact hNPdur)
      (fun n hn ↦ ghostHatVal_unramified_step_asymptotic hp ha1 ha2 hs (by omega))
      i hi_lt
    rw [← ghostNewtonPolygon_at_weightPoint, ← ghostClassicalSlope_eq] at hsand
    have hlogp_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
      have he5 : Real.exp 1 ≤ (p : ℝ) :=
        le_trans (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hp : (5 : ℝ) ≤ (p : ℝ))
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) he5
    have hnatlog_le : (Nat.log p k_bullet : ℝ) ≤ Real.log (ghostWeight p a s k_bullet : ℝ) := by
      have hpow : (p : ℝ) ^ Nat.log p k_bullet ≤ (ghostWeight p a s k_bullet : ℝ) := by
        have h1 : p ^ Nat.log p k_bullet ≤ k_bullet := Nat.pow_log_le_self p (by omega)
        have h2 : k_bullet ≤ ghostWeight p a s k_bullet := by
          rw [ghostWeight_eq, ghostBaseWeight_eq]
          have : 1 * k_bullet ≤ (p - 1) * k_bullet := Nat.mul_le_mul_right k_bullet (by omega)
          omega
        exact_mod_cast le_trans h1 h2
      have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ Nat.log p k_bullet) hpow
      rw [Real.log_pow] at hlog_pow
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log p k_bullet)]
    have h1 := abs_le.mp hsand
    have hC_ge : 5 * (p : ℝ) + 15 ≤ C := le_max_right _ _
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have htri : |ghostClassicalSlope p a s k₀ i - ((p : ℝ) - 1) / 2 * ((i : ℝ) + 1)| ≤
        |ghostClassicalSlope p a s k₀ i - ((p : ℝ) - 1) / 2 * (i : ℝ)| + ((p : ℝ) - 1) / 2 := by
      rw [show ghostClassicalSlope p a s k₀ i - ((p : ℝ) - 1) / 2 * ((i : ℝ) + 1) =
          (ghostClassicalSlope p a s k₀ i - ((p : ℝ) - 1) / 2 * (i : ℝ)) -
            ((p : ℝ) - 1) / 2 by ring]
      exact (abs_sub _ _).trans
        (add_le_add le_rfl (le_of_eq (abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((p : ℝ) - 1) / 2))))
    nlinarith
  · push Not at hlg
    have hdur_ub : i < 2 * K₀ + 4 := by
      have ⟨hlo, _⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs k_bullet
      have ⟨hd0, _⟩ := deltaShift_bounds_five (a := a) hp hs
      have ⟨hdt1, _, ht13, _, _⟩ := urShift_bounds_five hp ha1 ha2 hs
      nlinarith
    have herr_le : err k_bullet i ≤ C_fin := by
      dsimp [C_fin]
      refine le_trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hdur_ub)) ?_
      exact Finset.single_le_sum (fun kb _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hlg)
    have hC_ge : C_fin ≤ C := le_max_left _ _
    have : err k_bullet i ≤ C * 1 := by linarith
    exact this.trans (mul_le_mul_of_nonneg_left hlog_ge1 hC_nn)

/-! ### 5. Weak convergence to Gouvêa's limiting distribution (Bergdall–Pollack Corollary 3.2) -/

private lemma integral_normalizedSlopeProbMeasure_eq {k : ℕ} {S : Multiset ℝ} (hS : S ≠ 0)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂(normalizedSlopeProbMeasure k S : Measure ℝ) =
      (S.card : ℝ)⁻¹ * (S.map fun α ↦ f (α / ((k : ℝ) - 1))).sum := by
  rw [coe_normalizedSlopeProbMeasure, normalizedSlopeMeasure_eq, ite_eq_right hS]
  have hsum_int : ∀ M : Multiset ℝ,
      ∫ x, f x ∂(M.map fun α ↦ Measure.dirac (α / ((k : ℝ) - 1))).sum =
        (M.map fun α ↦ f (α / ((k : ℝ) - 1))).sum := by
    intro M; induction M using Multiset.induction_on with
    | empty => simp
    | @cons a M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hfin : IsFiniteMeasure (M.map fun α ↦ Measure.dirac (α / ((k : ℝ) - 1))).sum := by
        constructor
        have hM : ∀ N : Multiset ℝ,
            (N.map fun α ↦ Measure.dirac (α / ((k : ℝ) - 1))).sum Set.univ = (N.card : ℝ≥0∞) := by
          intro N; induction N using Multiset.induction_on with
          | empty => simp
          | @cons b N ihN => simp [ihN, add_comm]
        rw [hM M]; exact ENNReal.natCast_lt_top M.card
      have hint1 : Integrable (fun x ↦ f x) (Measure.dirac (a / ((k : ℝ) - 1))) :=
        f.integrable _
      have hint2 : Integrable (fun x ↦ f x)
          (M.map fun α ↦ Measure.dirac (α / ((k : ℝ) - 1))).sum := f.integrable _
      rw [integral_add_measure hint1 hint2, integral_dirac, ih]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, hsum_int S]

private lemma integral_gouveaLimitProbMeasure_eq {p : ℕ} (hp : 1 ≤ p)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂(gouveaLimitProbMeasure p hp : Measure ℝ) =
      (∫ x in (0 : ℝ)..((p : ℝ) + 1)⁻¹, f x) +
        (∫ x in ((p : ℝ) / ((p : ℝ) + 1))..(1 : ℝ), f x) +
        (((p : ℝ) - 1) / ((p : ℝ) + 1)) * f (1 / 2) := by
  rw [coe_gouveaLimitProbMeasure, gouveaLimitMeasure_eq_restrict_add_dirac]
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1_le : (0 : ℝ) ≤ ((p : ℝ) + 1)⁻¹ := by positivity
  have h2_le : (p : ℝ) / ((p : ℝ) + 1) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
  have hfin1 : IsFiniteMeasure (Measure.restrict volume (Set.Icc (0 : ℝ) ((p : ℝ) + 1)⁻¹)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hfin2 : IsFiniteMeasure (Measure.restrict volume (Set.Icc ((p : ℝ) / ((p : ℝ) + 1)) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hfin3 : IsFiniteMeasure (ENNReal.ofReal (((p : ℝ) - 1) / ((p : ℝ) + 1)) •
      Measure.dirac (1 / 2 : ℝ)) := ⟨by simp⟩
  have hint1 : Integrable (fun x ↦ f x)
      (Measure.restrict volume (Set.Icc (0 : ℝ) ((p : ℝ) + 1)⁻¹)) := f.integrable _
  have hint2 : Integrable (fun x ↦ f x)
      (Measure.restrict volume (Set.Icc ((p : ℝ) / ((p : ℝ) + 1)) 1)) := f.integrable _
  have hint3 : Integrable (fun x ↦ f x)
      (ENNReal.ofReal (((p : ℝ) - 1) / ((p : ℝ) + 1)) • Measure.dirac (1 / 2 : ℝ)) :=
    f.integrable _
  rw [integral_add_measure (hint1.add_measure hint2) hint3, integral_add_measure hint1 hint2,
    integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (by linarith) hp_pos.le),
    smul_eq_mul, integral_dirac, MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h1_le, ← intervalIntegral.integral_of_le h2_le]

private lemma tendsto_riemann_sum_block {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun kb : ℕ ↦ (1 / (2 * (kb : ℝ))) *
        ∑ i ∈ Finset.range (unramifiedClassicalRank p a s kb).toNat,
          g (((i : ℝ) + 1) / (2 * (kb : ℝ))))
      atTop (𝓝 (∫ x in (0 : ℝ)..((p : ℝ) + 1)⁻¹, g x)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hdur_lim : Tendsto (fun kb : ℕ ↦ ((unramifiedClassicalRank p a s kb).toNat : ℝ) /
      (2 * (kb : ℝ))) atTop (𝓝 ((p : ℝ) + 1)⁻¹) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
    refine ⟨max N 1, fun kb hkb ↦ ?_⟩
    have hkb1 : 1 ≤ kb := le_trans (le_max_right _ _) hkb
    have hkbN : N ≤ kb := le_trans (le_max_left _ _) hkb
    have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs kb
    have hdur_c : ((unramifiedClassicalRank p a s kb).toNat : ℤ) =
        unramifiedClassicalRank p a s kb := Int.toNat_of_nonneg hdur_nn
    have ⟨hlo, hhi⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs kb
    have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
    have ⟨hdt1, ht1u, ht13, _, ht2u⟩ := urShift_bounds_five hp ha1 ha2 hs
    have hkb_pos : (0 : ℝ) < (kb : ℝ) := by exact_mod_cast (by omega : 0 < kb)
    have hdiff : |((unramifiedClassicalRank p a s kb).toNat : ℝ) / (2 * (kb : ℝ)) -
        ((p : ℝ) + 1)⁻¹| ≤ 3 / (kb : ℝ) := by
      have hlo_r : 2 * (kb : ℝ) - 4 * ((p : ℝ) + 1) ≤
          ((p : ℝ) + 1) * ((unramifiedClassicalRank p a s kb).toNat : ℝ) := by
        have hz : 2 * (kb : ℤ) - 4 * ((p : ℤ) + 1) ≤
            ((p : ℤ) + 1) * ((unramifiedClassicalRank p a s kb).toNat : ℤ) := by nlinarith
        exact_mod_cast hz
      have hhi_r : ((p : ℝ) + 1) * ((unramifiedClassicalRank p a s kb).toNat : ℝ) ≤
          2 * (kb : ℝ) + 4 * ((p : ℝ) + 1) := by
        have hz : ((p : ℤ) + 1) * ((unramifiedClassicalRank p a s kb).toNat : ℤ) ≤
            2 * (kb : ℤ) + 4 * ((p : ℤ) + 1) := by nlinarith
        exact_mod_cast hz
      have hpos_m : (0 : ℝ) < 2 * (kb : ℝ) * ((p : ℝ) + 1) := by positivity
      rw [abs_le]; constructor <;>
      · apply le_of_mul_le_mul_left _ hpos_m
        have h1 : 2 * (kb : ℝ) * ((p : ℝ) + 1) *
            (((unramifiedClassicalRank p a s kb).toNat : ℝ) / (2 * (kb : ℝ))) =
            ((p : ℝ) + 1) * ((unramifiedClassicalRank p a s kb).toNat : ℝ) := by
          field_simp [hkb_pos.ne']
        have h2 : 2 * (kb : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) + 1)⁻¹ = 2 * (kb : ℝ) :=
          mul_inv_cancel_right₀ hp_pos.ne' (2 * (kb : ℝ))
        have h3 : 2 * (kb : ℝ) * ((p : ℝ) + 1) * (3 / (kb : ℝ)) = 6 * ((p : ℝ) + 1) := by
          field_simp [hkb_pos.ne']; ring
        nlinarith [h1, h2, h3, hlo_r, hhi_r]
    rw [Real.dist_eq]
    have hlt : 3 / (kb : ℝ) < ε := by
      have hkb_r : (N : ℝ) ≤ (kb : ℝ) := by exact_mod_cast hkbN
      rw [div_lt_iff₀ hkb_pos]; nlinarith [div_lt_iff₀ hε |>.mp hN]
    exact lt_of_le_of_lt hdiff hlt
  have hprim : Continuous (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, g x) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
  have hint_lim : Tendsto (fun kb : ℕ ↦
      ∫ x in (0 : ℝ)..(((unramifiedClassicalRank p a s kb).toNat : ℝ) / (2 * (kb : ℝ))), g x)
      atTop (𝓝 (∫ x in (0 : ℝ)..((p : ℝ) + 1)⁻¹, g x)) :=
    (hprim.tendsto _).comp hdur_lim
  -- Show the Riemann sum minus the truncated integral tends to 0.
  have hdiff_zero : Tendsto (fun kb : ℕ ↦
      (1 / (2 * (kb : ℝ))) *
        ∑ i ∈ Finset.range (unramifiedClassicalRank p a s kb).toNat,
          g (((i : ℝ) + 1) / (2 * (kb : ℝ))) -
      ∫ x in (0 : ℝ)..(((unramifiedClassicalRank p a s kb).toNat : ℝ) / (2 * (kb : ℝ))), g x)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.continuousOn : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N 20, fun kb hkb ↦ ?_⟩
    have hkb20 : 20 ≤ kb := le_trans (le_max_right _ _) hkb
    have hkbN : N ≤ kb := le_trans (le_max_left _ _) hkb
    have hkb_pos : (0 : ℝ) < (kb : ℝ) := by exact_mod_cast (by omega : 0 < kb)
    set d_ur := (unramifiedClassicalRank p a s kb).toNat
    have hdur_le : d_ur ≤ 2 * kb := by
      have ⟨hlo, _⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs kb
      have ⟨hd0, _⟩ := deltaShift_bounds_five (a := a) hp hs
      have ⟨hdt1, _, ht13, _, _⟩ := urShift_bounds_five hp ha1 ha2 hs
      have hnn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs kb
      have hc : (d_ur : ℤ) = unramifiedClassicalRank p a s kb := Int.toNat_of_nonneg hnn
      nlinarith
    have hsplit : ∫ x in (0 : ℝ)..((d_ur : ℝ) / (2 * (kb : ℝ))), g x =
        ∑ i ∈ Finset.range d_ur,
          ∫ x in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))), g x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := g) (a := fun i : ℕ ↦ (i : ℝ) / (2 * (kb : ℝ))) (n := d_ur)
        (fun i _ ↦ hg.intervalIntegrable _ _)
      simpa using h.symm
    have hstep_r : ∀ i ∈ Finset.range d_ur,
        (1 / (2 * (kb : ℝ))) * g (((i : ℝ) + 1) / (2 * (kb : ℝ))) =
          ∫ _ in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))),
            g (((i : ℝ) + 1) / (2 * (kb : ℝ))) := fun i _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring_nf
    rw [Real.dist_eq, sub_zero, hsplit, Finset.mul_sum,
      Finset.sum_congr rfl hstep_r, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ i ∈ Finset.range d_ur,
        |(∫ _ in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))),
            g (((i : ℝ) + 1) / (2 * (kb : ℝ)))) -
          (∫ x in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))), g x)| ≤
          (ε / 2) * (1 / (2 * (kb : ℝ))) := fun i hi ↦ by
      have hi_lt : i < d_ur := Finset.mem_range.mp hi
      rw [← intervalIntegral.integral_sub (intervalIntegrable_const) (hg.intervalIntegrable _ _)]
      have hle_ab : (i : ℝ) / (2 * (kb : ℝ)) ≤ ((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
        (f := fun x ↦ g (((i : ℝ) + 1) / (2 * (kb : ℝ))) - g x)
        fun x hx ↦ by
          rw [Set.uIoc_of_le hle_ab] at hx
          have hxr1 : 0 ≤ x := le_trans (by positivity) hx.1.le
          have hxr2 : x ≤ 1 := le_trans hx.2 ((div_le_one (by positivity)).mpr (by
            have : (i + 1 : ℝ) ≤ 2 * (kb : ℝ) := by exact_mod_cast (show i + 1 ≤ 2 * kb by omega)
            push_cast; linarith))
          have hy1 : 0 ≤ ((i : ℝ) + 1) / (2 * (kb : ℝ)) := by positivity
          have hy2 : ((i : ℝ) + 1) / (2 * (kb : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by
            exact_mod_cast (show i + 1 ≤ 2 * kb by omega))
          have hdist : dist (((i : ℝ) + 1) / (2 * (kb : ℝ))) x < δ := by
            rw [Real.dist_eq, abs_lt]
            have hinv : 1 / (2 * (kb : ℝ)) < δ := by
              have hkb_r : (N : ℝ) ≤ (kb : ℝ) := by exact_mod_cast hkbN
              have h1N := (div_lt_iff₀ hδ_pos).mp hN
              rw [div_lt_iff₀ (by positivity)]; nlinarith
            have hx1 := hx.1; have hx2 := hx.2; push_cast at hx2
            have hdiff : ((i : ℝ) + 1) / (2 * (kb : ℝ)) - (i : ℝ) / (2 * (kb : ℝ)) =
                1 / (2 * (kb : ℝ)) := by ring
            constructor <;> linarith
          simpa [Real.norm_eq_abs, Real.dist_eq] using
            (hδ (((i : ℝ) + 1) / (2 * (kb : ℝ))) ⟨hy1, hy2⟩ x ⟨hxr1, hxr2⟩ hdist).le
      have hlen : |((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ)) - (i : ℝ) / (2 * (kb : ℝ))| =
          1 / (2 * (kb : ℝ)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle_ab)]; push_cast; ring
      rw [Real.norm_eq_abs, hlen] at hbd
      exact hbd
    have hsum_le : |∑ i ∈ Finset.range d_ur,
        ((∫ _ in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))),
            g (((i : ℝ) + 1) / (2 * (kb : ℝ)))) -
          (∫ x in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))), g x))| ≤
        (d_ur : ℝ) * ((ε / 2) * (1 / (2 * (kb : ℝ)))) := by
      calc _ ≤ ∑ i ∈ Finset.range d_ur,
              |(∫ _ in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))),
                  g (((i : ℝ) + 1) / (2 * (kb : ℝ)))) -
                (∫ x in ((i : ℝ) / (2 * (kb : ℝ)))..(((i + 1 : ℕ) : ℝ) / (2 * (kb : ℝ))), g x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range d_ur, (ε / 2) * (1 / (2 * (kb : ℝ))) := Finset.sum_le_sum hterm_le
        _ = (d_ur : ℝ) * ((ε / 2) * (1 / (2 * (kb : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdur_r : (d_ur : ℝ) ≤ 2 * (kb : ℝ) := by exact_mod_cast hdur_le
    have hfinal : (d_ur : ℝ) * ((ε / 2) * (1 / (2 * (kb : ℝ)))) ≤ ε / 2 := by
      have : (d_ur : ℝ) * ((ε / 2) * (1 / (2 * (kb : ℝ)))) =
          ((d_ur : ℝ) / (2 * (kb : ℝ))) * (ε / 2) := by ring
      rw [this]
      have hq : (d_ur : ℝ) / (2 * (kb : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hdur_r
      nlinarith
    linarith
  have hadd := hdiff_zero.add hint_lim
  simpa using hadd

/-- **Bergdall–Pollack Corollary 3.2 (proved under standard Lean axioms)**: for `5 ≤ p`,
`1 ≤ a ≤ p - 4`, and `s < p - 1`, as `k_bullet → ∞`, the normalized empirical probability measures
of the `d_k^Iw` classical ghost slopes at `w_{k(k_bullet)}` converge weakly to
`gouveaLimitProbMeasure p`. -/
theorem bergdall_pollack_ghost_slope_distribution_proved
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) :
    Tendsto
      (fun k_bullet : ℕ ↦
        normalizedSlopeProbMeasure (ghostWeight p a s k_bullet)
          (Multiset.ofList (List.ofFn fun i :
              Fin (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s).toNat ↦
            ghostClassicalSlope p a s (ghostWeight p a s k_bullet : ℤ) i.1)))
      atTop (𝓝 (gouveaLimitProbMeasure p (Nat.Prime.one_le Fact.out))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [integral_gouveaLimitProbMeasure_eq (Nat.Prime.one_le Fact.out) f]
  obtain ⟨C, hC_nn, hC⟩ :=
    bergdall_pollack_ghost_unramified_slope_asymptotics_proved p hp ha1 ha2 hs
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  -- Auxiliary: log(ghostWeight kb) / kb → 0 as kb → ∞.
  have hlog_div : Tendsto (fun kb : ℕ ↦ Real.log (ghostWeight p a s kb : ℝ) / (kb : ℝ))
      atTop (𝓝 0) := by
    have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp : Tendsto (fun kb : ℕ ↦ Real.log (ghostWeight p a s kb : ℝ) /
        (ghostWeight p a s kb : ℝ)) atTop (𝓝 0) := by
      have hgw : Tendsto (fun kb : ℕ ↦ (ghostWeight p a s kb : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun kb ↦ by
          have : kb ≤ ghostWeight p a s kb := by
            rw [ghostWeight_eq, ghostBaseWeight_eq]
            have : 1 * kb ≤ (p - 1) * kb := Nat.mul_le_mul_right kb (by omega)
            omega
          exact_mod_cast this) tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using hbase.comp hgw
    refine squeeze_zero_norm' (a := fun kb : ℕ ↦ (2 * (p : ℝ)) *
      (Real.log (ghostWeight p a s kb : ℝ) / (ghostWeight p a s kb : ℝ))) ?_
      (by simpa using hcomp.const_mul (2 * (p : ℝ)))
    filter_upwards [Filter.eventually_ge_atTop (10 * p + 10)] with kb hkb
    have hkb_pos : (0 : ℝ) < (kb : ℝ) := by exact_mod_cast (by omega : 0 < kb)
    have hgw_ge : (2 : ℝ) ≤ (ghostWeight p a s kb : ℝ) := by
      have : 2 ≤ ghostWeight p a s kb := by rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
      exact_mod_cast this
    have hlog_nn : 0 ≤ Real.log (ghostWeight p a s kb : ℝ) :=
      Real.log_nonneg (by linarith)
    have hgw_le : (ghostWeight p a s kb : ℝ) ≤ 2 * (p : ℝ) * (kb : ℝ) := by
      have hbw : ghostBaseWeight p a s ≤ p + 1 := by
        rw [ghostBaseWeight_eq]; have := modSubOne_lt (by omega : 2 < p) ((a : ℤ) + 2 * (s : ℤ))
        omega
      have : ghostWeight p a s kb ≤ 2 * p * kb := by
        rw [ghostWeight_eq]
        have h1 : (p - 1) * kb ≤ p * kb := Nat.mul_le_mul_right kb (by omega)
        have h2 : p + 1 ≤ p * kb := by nlinarith
        linarith
      exact_mod_cast this
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn hkb_pos.le)]
    rw [mul_div_assoc', div_le_div_iff₀ hkb_pos (by linarith)]
    nlinarith
  -- Uniform error bound on |α_i / (k - 1) - (i + 1) / (2 * kb)| for i < d_ur.
  let errSlope : ℕ → ℝ := fun kb ↦
    (C * Real.log (ghostWeight p a s kb : ℝ) + (p : ℝ) + 2) / (((p : ℝ) - 1) * (kb : ℝ))
  have herr_zero : Tendsto errSlope atTop (𝓝 0) := by
    have h1 : Tendsto (fun kb : ℕ ↦ (C / ((p : ℝ) - 1)) *
        (Real.log (ghostWeight p a s kb : ℝ) / (kb : ℝ))) atTop (𝓝 0) := by
      simpa using hlog_div.const_mul (C / ((p : ℝ) - 1))
    have h2 : Tendsto (fun kb : ℕ ↦ ((p : ℝ) + 2) / ((p : ℝ) - 1) * (kb : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (((p : ℝ) + 2) / ((p : ℝ) - 1))
    have hsum := h1.add h2; simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with kb hkb
    have hkb_ne : (kb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [errSlope, Function.comp_def]; field_simp [hp1_pos.ne', hkb_ne]; ring
  have hslope_approx : ∀ᶠ kb in atTop, ∀ i < (unramifiedClassicalRank p a s kb).toNat,
      |ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
          ((ghostWeight p a s kb : ℝ) - 1) - ((i : ℝ) + 1) / (2 * (kb : ℝ))| ≤ errSlope kb := by
    filter_upwards [Filter.eventually_ge_atTop (12 * p + 50)] with kb hkb
    intro i hi
    have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs kb
    have hdur_c : ((unramifiedClassicalRank p a s kb).toNat : ℤ) =
        unramifiedClassicalRank p a s kb := Int.toNat_of_nonneg hdur_nn
    have hasym := hC kb (by omega) i (by omega)
    have hkb_pos : (0 : ℝ) < (kb : ℝ) := by exact_mod_cast (by omega : 0 < kb)
    set k : ℝ := (ghostWeight p a s kb : ℝ)
    have hbw_bounds : (2 : ℝ) ≤ (ghostBaseWeight p a s : ℝ) ∧
        (ghostBaseWeight p a s : ℝ) ≤ (p : ℝ) + 1 := by
      rw [ghostBaseWeight_eq]
      have h1 := modSubOne_lt (by omega : 2 < p) ((a : ℤ) + 2 * (s : ℤ))
      exact ⟨by exact_mod_cast (by omega : 2 ≤ 2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ))),
        by exact_mod_cast (by omega : 2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) ≤ p + 1)⟩
    have hk_eq : k - 1 = ((p : ℝ) - 1) * (kb : ℝ) + ((ghostBaseWeight p a s : ℝ) - 1) := by
      dsimp [k]; rw [ghostWeight_eq]; push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; ring
    have hk1_pos : 0 < k - 1 := by nlinarith
    have hk1_ge : ((p : ℝ) - 1) * (kb : ℝ) ≤ k - 1 := by linarith
    have hi_le : (i : ℝ) + 1 ≤ 2 * (kb : ℝ) := by
      have ⟨hlo, _⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs kb
      have ⟨hd0, _⟩ := deltaShift_bounds_five (a := a) hp hs
      have ⟨hdt1, _, ht13, _, _⟩ := urShift_bounds_five hp ha1 ha2 hs
      exact_mod_cast (show i + 1 ≤ 2 * kb by nlinarith)
    have halg : ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i / (k - 1) -
        ((i : ℝ) + 1) / (2 * (kb : ℝ)) =
        (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i -
          ((p : ℝ) - 1) / 2 * ((i : ℝ) + 1)) / (k - 1) -
        (((ghostBaseWeight p a s : ℝ) - 1) * ((i : ℝ) + 1)) / (2 * (kb : ℝ) * (k - 1)) := by
      have hden : ((p : ℝ) - 1) * (kb : ℝ) + ((ghostBaseWeight p a s : ℝ) - 1) ≠ 0 := by linarith
      rw [hk_eq]; field_simp [hden, hkb_pos.ne']; ring
    rw [halg]
    refine (abs_sub _ _).trans ?_
    have hnum_nn : (0 : ℝ) ≤ ((ghostBaseWeight p a s : ℝ) - 1) * ((i : ℝ) + 1) :=
      mul_nonneg (by linarith [hbw_bounds.1]) (by positivity)
    rw [abs_div, abs_of_pos hk1_pos, abs_div,
      abs_of_pos (by positivity : 0 < 2 * (kb : ℝ) * (k - 1)), abs_of_nonneg hnum_nn]
    have hterm1 : |ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i -
        ((p : ℝ) - 1) / 2 * ((i : ℝ) + 1)| / (k - 1) ≤
        (C * Real.log k) / (((p : ℝ) - 1) * (kb : ℝ)) := by
      have hlog_nn : 0 ≤ C * Real.log k := mul_nonneg hC_nn (Real.log_nonneg (by linarith))
      exact le_trans (div_le_div_of_nonneg_right hasym hk1_pos.le)
        (div_le_div_of_nonneg_left hlog_nn (by positivity) hk1_ge)
    have hterm2 : (((ghostBaseWeight p a s : ℝ) - 1) * ((i : ℝ) + 1)) / (2 * (kb : ℝ) * (k - 1)) ≤
        ((p : ℝ) + 2) / (((p : ℝ) - 1) * (kb : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm1 : ((ghostBaseWeight p a s : ℝ) - 1) * ((i : ℝ) + 1) ≤
          ((p : ℝ) + 2) * (2 * (kb : ℝ)) :=
        mul_le_mul (by linarith [hbw_bounds.2]) hi_le (by positivity) (by positivity)
      calc ((ghostBaseWeight p a s : ℝ) - 1) * ((i : ℝ) + 1) * (((p : ℝ) - 1) * (kb : ℝ))
          ≤ ((p : ℝ) + 2) * (2 * (kb : ℝ)) * (k - 1) :=
            mul_le_mul hm1 hk1_ge (by positivity) (by positivity)
        _ = ((p : ℝ) + 2) * (2 * (kb : ℝ) * (k - 1)) := by ring
    dsimp [errSlope]; rw [add_assoc, add_div]; linarith
  -- Compare block sums with Riemann sums for both f(x) and f(1 - x).
  have hblock : ∀ (g : ℝ → ℝ), Continuous g →
      Tendsto (fun kb : ℕ ↦ (1 / (2 * (kb : ℝ))) *
        ∑ i ∈ Finset.range (unramifiedClassicalRank p a s kb).toNat,
          g (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
            ((ghostWeight p a s kb : ℝ) - 1)))
        atTop (𝓝 (∫ x in (0 : ℝ)..((p : ℝ) + 1)⁻¹, g x)) := by
    intro g hg
    have hriem := tendsto_riemann_sum_block hp ha1 ha2 hs g hg
    suffices hdiff : Tendsto (fun kb : ℕ ↦ (1 / (2 * (kb : ℝ))) *
        ∑ i ∈ Finset.range (unramifiedClassicalRank p a s kb).toNat,
          (g (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
              ((ghostWeight p a s kb : ℝ) - 1)) -
            g (((i : ℝ) + 1) / (2 * (kb : ℝ))))) atTop (𝓝 0) by
      have hadd := hdiff.add hriem
      simp only [zero_add] at hadd
      refine hadd.congr fun kb ↦ ?_
      rw [Finset.sum_sub_distrib, mul_sub]; ring
    rw [Metric.tendsto_atTop]; intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.continuousOn : ContinuousOn g (Set.Icc (-1 : ℝ) 2))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by linarith)
    have hmin_pos : 0 < min δ 1 := lt_min hδ_pos one_pos
    have herr_ev := (Metric.tendsto_atTop.mp herr_zero) (min δ 1) hmin_pos
    obtain ⟨N₁, hN₁⟩ := herr_ev
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hslope_approx
    refine ⟨max (max N₁ N₂) (12 * p + 50), fun kb hkb ↦ ?_⟩
    have hkb1 : N₁ ≤ kb := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkb
    have hkb2 : N₂ ≤ kb := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkb
    have hkb3 : 12 * p + 50 ≤ kb := le_trans (le_max_right _ _) hkb
    have herr_lt : errSlope kb < min δ 1 := by
      have := hN₁ kb hkb1; rw [Real.dist_eq, sub_zero] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    have hkb_pos : (0 : ℝ) < (kb : ℝ) := by exact_mod_cast (by omega : 0 < kb)
    set d_ur := (unramifiedClassicalRank p a s kb).toNat
    have hdur_le : d_ur ≤ 2 * kb := by
      have ⟨hlo, _⟩ := unramifiedClassicalRank_linear_bounds hp ha1 ha2 hs kb
      have ⟨hd0, _⟩ := deltaShift_bounds_five (a := a) hp hs
      have ⟨hdt1, _, ht13, _, _⟩ := urShift_bounds_five hp ha1 ha2 hs
      have hnn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs kb
      have hc : (d_ur : ℤ) = unramifiedClassicalRank p a s kb := Int.toNat_of_nonneg hnn
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (kb : ℝ)))]
    have hterm : ∀ i ∈ Finset.range d_ur,
        |g (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
            ((ghostWeight p a s kb : ℝ) - 1)) -
          g (((i : ℝ) + 1) / (2 * (kb : ℝ)))| ≤ ε / 2 := fun i hi ↦ by
      have hi_lt : i < d_ur := Finset.mem_range.mp hi
      have happrox := hN₂ kb hkb2 i hi_lt
      have hy0 : 0 ≤ ((i : ℝ) + 1) / (2 * (kb : ℝ)) := by positivity
      have hy1 : ((i : ℝ) + 1) / (2 * (kb : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by
        exact_mod_cast (show i + 1 ≤ 2 * kb by omega))
      have hdist_lt : dist (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
          ((ghostWeight p a s kb : ℝ) - 1)) (((i : ℝ) + 1) / (2 * (kb : ℝ))) < δ := by
        rw [Real.dist_eq]; exact lt_of_le_of_lt happrox (lt_of_lt_of_le herr_lt (min_le_left _ _))
      have hx_mem : ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
          ((ghostWeight p a s kb : ℝ) - 1) ∈ Set.Icc (-1 : ℝ) 2 := by
        have h1 := abs_le.mp (le_trans happrox (le_trans herr_lt.le (min_le_right _ _)))
        exact ⟨by linarith, by linarith⟩
      simpa [Real.dist_eq] using
        (hδ _ hx_mem _ ⟨by linarith, by linarith⟩ hdist_lt).le
    have hsum_le : |∑ i ∈ Finset.range d_ur,
        (g (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
            ((ghostWeight p a s kb : ℝ) - 1)) -
          g (((i : ℝ) + 1) / (2 * (kb : ℝ))))| ≤ (d_ur : ℝ) * (ε / 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hdur_r : (d_ur : ℝ) ≤ 2 * (kb : ℝ) := by exact_mod_cast hdur_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 * (kb : ℝ)))
    have heq : 1 / (2 * (kb : ℝ)) * ((d_ur : ℝ) * (ε / 2)) =
        ((d_ur : ℝ) / (2 * (kb : ℝ))) * (ε / 2) := by ring
    have hq : (d_ur : ℝ) / (2 * (kb : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hdur_r
    nlinarith
  -- Assemble the 3 blocks of the empirical measure for large kb.
  have hb1 := hblock (fun x ↦ f x) f.continuous
  have hb3_raw := hblock (fun x ↦ f (1 - x))
    (f.continuous.comp (continuous_const.sub continuous_id))
  have hb3_int : (∫ x in (0 : ℝ)..((p : ℝ) + 1)⁻¹, f (1 - x)) =
      ∫ x in ((p : ℝ) / ((p : ℝ) + 1))..(1 : ℝ), f x := by
    rw [intervalIntegral.integral_comp_sub_left (fun y ↦ f y) 1, sub_zero]
    congr 1; field_simp [hp_pos.ne']; ring
  rw [hb3_int] at hb3_raw
  -- Middle (newform) block limit.
  have hmid_val : Tendsto (fun kb : ℕ ↦ f ((((ghostWeight p a s kb : ℝ) - 2) / 2) /
      ((ghostWeight p a s kb : ℝ) - 1))) atTop (𝓝 (f (1 / 2))) := by
    have hrat : Tendsto (fun kb : ℕ ↦ (((ghostWeight p a s kb : ℝ) - 2) / 2) /
        ((ghostWeight p a s kb : ℝ) - 1)) atTop (𝓝 (1 / 2)) := by
      have hgw : Tendsto (fun kb : ℕ ↦ (ghostWeight p a s kb : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_atTop_mono (fun kb ↦ by
          have : kb ≤ ghostWeight p a s kb := by
            rw [ghostWeight_eq, ghostBaseWeight_eq]
            have : 1 * kb ≤ (p - 1) * kb := Nat.mul_le_mul_right kb (by omega)
            omega
          exact_mod_cast this) tendsto_natCast_atTop_atTop)
      have hinv := (tendsto_inv_atTop_zero.comp hgw).const_mul (-(1 / 2 : ℝ))
      have hadd := tendsto_const_nhds (x := (1 / 2 : ℝ)).add hinv
      simp only [mul_zero, add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with kb hkb
      have hne : (ghostWeight p a s kb : ℝ) - 1 ≠ 0 := by
        have : 2 ≤ ghostWeight p a s kb := by rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
        have : (2 : ℝ) ≤ (ghostWeight p a s kb : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [Function.comp_def]; field_simp [hne]; ring
    exact (f.continuous.tendsto _).comp hrat
  have hd_lim : Tendsto (fun kb : ℕ ↦
      ((2 * (kb : ℤ) + 2 - 2 * deltaShift p a s).toNat : ℝ) / (2 * (kb : ℝ))) atTop (𝓝 1) := by
    have hinv := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (1 - (deltaShift p a s : ℝ))
    have hadd := tendsto_const_nhds (x := (1 : ℝ)).add hinv
    simp only [mul_zero, add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with kb hkb
    have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
    have hc : ((2 * (kb : ℤ) + 2 - 2 * deltaShift p a s).toNat : ℝ) =
        2 * (kb : ℝ) + 2 - 2 * (deltaShift p a s : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ 2 * (kb : ℤ) + 2 - 2 * deltaShift p a s
        by omega)
    have hkb_ne : (kb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def]; rw [hc]; field_simp [hkb_ne]; ring
  have hmid_wt : Tendsto (fun kb : ℕ ↦
      (((2 * (kb : ℤ) + 2 - 2 * deltaShift p a s).toNat -
        2 * (unramifiedClassicalRank p a s kb).toNat : ℕ) : ℝ) / (2 * (kb : ℝ)))
      atTop (𝓝 (((p : ℝ) - 1) / ((p : ℝ) + 1))) := by
    have hdur_lim : Tendsto (fun kb : ℕ ↦ ((unramifiedClassicalRank p a s kb).toNat : ℝ) /
        (2 * (kb : ℝ))) atTop (𝓝 ((p : ℝ) + 1)⁻¹) := by
      have h := tendsto_riemann_sum_block hp ha1 ha2 hs (fun _ ↦ (1 : ℝ)) continuous_const
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      exact h.congr fun kb ↦ by ring
    have hsub := hd_lim.sub (hdur_lim.const_mul 2)
    have hlim_eq : (1 : ℝ) - 2 * ((p : ℝ) + 1)⁻¹ = ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
      field_simp [hp_pos.ne']; ring
    rw [hlim_eq] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with kb hkb
    have hnew := newClassicalRank_nonneg hp ha1 ha2 hs kb
    have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs kb
    have h2le : 2 * (unramifiedClassicalRank p a s kb).toNat ≤
        (2 * (kb : ℤ) + 2 - 2 * deltaShift p a s).toNat := by
      rw [newClassicalRank_eq] at hnew; omega
    rw [Nat.cast_sub h2le, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hratio : Tendsto (fun kb : ℕ ↦ (2 * (kb : ℝ)) /
      ((2 * (kb : ℤ) + 2 - 2 * deltaShift p a s).toNat : ℝ)) atTop (𝓝 1) := by
    simpa using (hd_lim.inv₀ one_ne_zero)
  have htot := hratio.mul ((hb1.add hb3_raw).add (hmid_wt.mul hmid_val))
  rw [one_mul] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (12 * p + 50)] with kb hkb
  set d := (2 * (kb : ℤ) + 2 - 2 * deltaShift p a s).toNat
  set d_ur := (unramifiedClassicalRank p a s kb).toNat
  have ⟨hd0, hd1⟩ := deltaShift_bounds_five (a := a) hp hs
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hdur_nn := unramifiedClassicalRank_nonneg_of_five_le hp ha1 ha2 hs kb
  have hnew := newClassicalRank_nonneg hp ha1 ha2 hs kb
  have h2dur : 2 * d_ur ≤ d := by rw [newClassicalRank_eq] at hnew; dsimp [d, d_ur]; omega
  obtain ⟨_, _, _, hnf, hpair⟩ := congruent_five_le_large_slopes hp ha1 ha2 hs hkb
  set S : Multiset ℝ := Multiset.ofList (List.ofFn fun i : Fin d ↦
    ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i.1)
  have hS_card : S.card = d := by simp [S]
  have hS_ne : S ≠ 0 := by intro h0; rw [h0] at hS_card; simp at hS_card; omega
  rw [integral_normalizedSlopeProbMeasure_eq hS_ne f, hS_card]
  have hS_sum : (S.map fun α ↦ f (α / ((ghostWeight p a s kb : ℝ) - 1))).sum =
      ∑ i ∈ Finset.range d, f (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
        ((ghostWeight p a s kb : ℝ) - 1)) := by
    simp only [S, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn]
    rw [List.sum_ofFn]; dsimp only [Function.comp_def]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ f (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) j /
        ((ghostWeight p a s kb : ℝ) - 1))) d
  rw [hS_sum]
  -- Split ∑_{i=0}^{d-1} into [0, d_ur), [d_ur, d - d_ur), [d - d_ur, d).
  have hsplit1 : Finset.range d = Finset.range (d - d_ur) ∪ Finset.Ico (d - d_ur) d := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hsplit2 : Finset.range (d - d_ur) = Finset.range d_ur ∪ Finset.Ico d_ur (d - d_ur) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range (d - d_ur)) (Finset.Ico (d - d_ur) d) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.range d_ur) (Finset.Ico d_ur (d - d_ur)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  have hmid_sum : ∑ i ∈ Finset.Ico d_ur (d - d_ur),
      f (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
        ((ghostWeight p a s kb : ℝ) - 1)) =
      ((d - 2 * d_ur : ℕ) : ℝ) * f ((((ghostWeight p a s kb : ℝ) - 2) / 2) /
        ((ghostWeight p a s kb : ℝ) - 1)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi; rw [hnf i hi.1 hi.2, Int.cast_natCast],
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show d - d_ur - d_ur = d - 2 * d_ur by omega]
  have hright_sum : ∑ i ∈ Finset.Ico (d - d_ur) d,
      f (ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) i /
        ((ghostWeight p a s kb : ℝ) - 1)) =
      ∑ j ∈ Finset.range d_ur,
        f (1 - ghostClassicalSlope p a s (ghostWeight p a s kb : ℤ) j /
          ((ghostWeight p a s kb : ℝ) - 1)) := by
    refine Finset.sum_nbij (fun i ↦ d - 1 - i)
      (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
      (fun i1 h1 i2 h2 heq ↦ by
        have h1' := Finset.mem_Ico.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_Ico.mp (Finset.mem_coe.mp h2)
        dsimp only at heq; omega)
      (fun j hj ↦ by
        have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        exact ⟨d - 1 - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
      (fun i hi ↦ by
        simp only [Finset.mem_Ico] at hi
        set j := d - 1 - i
        have hp_eq := hpair j (by dsimp [j]; omega)
        rw [show d - 1 - j = i by dsimp [j]; omega, Int.cast_natCast] at hp_eq
        have hk1_ne : (ghostWeight p a s kb : ℝ) - 1 ≠ 0 := by
          have : 2 ≤ ghostWeight p a s kb := by rw [ghostWeight_eq, ghostBaseWeight_eq]; omega
          have : (2 : ℝ) ≤ (ghostWeight p a s kb : ℝ) := by exact_mod_cast this
          linarith
        congr 1; field_simp [hk1_ne]; linarith)
  rw [hmid_sum, hright_sum]
  have hkb_ne : (kb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hkb_ne, hd_ne]; ring

end PaperLib.ModularForm.GhostSeries
