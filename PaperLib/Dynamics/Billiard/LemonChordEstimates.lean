/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Billiard.LemonTransitionDifferential

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymmetric Lemon Billiard Horizontal Projection and Small-Angle Matrix Sign Estimates

Horizontal projection identities and small-reflection-angle chord bounds for zero-bounce and
multi-bounce cross-arc excursions on the asymmetric lemon billiard table (`Dynamics.LemonParams`),
together with entrywise matrix sign theorems for `Dynamics.lemonMatrixDF4` and
`Dynamics.lemonMultiBounceMatrix`.

## Main results

- `Dynamics.LemonParams.horizontal_projection_eq`: horizontal displacement identity across
  an $(n_1 + 2)$-step cross-arc excursion from $\Gamma_r$ back to $\Gamma_r$.
- `Dynamics.LemonParams.smallAngleChordEstimates`: lower bound on $d_1$, closeness of $d_0, d_2$
  to $r \sin \zeta$, and two-step flight-time excess bounds when $n_1 = 0$ and $d_1 < 2r$.
- `Dynamics.isNegMatrix2_lemonMatrixDF4_of_sum_lt`,
  `Dynamics.isNegMatrix2_lemonMatrixDF4_of_bounds`,
  `Dynamics.LemonParams.isNegMatrix2_lemonMatrixDF4_of_smallAngle`: algebraic and geometric
  entrywise negativity of `Dynamics.lemonMatrixDF4`.
- `Dynamics.LemonParams.smallAngleChordEstimates_multiBounce`: chord, total flight-time, and
  ratio bounds for multi-bounce excursions ($n_1 \ge 1$) with $d_1 < 2r$.
- `Dynamics.isPosMatrix2_lemonMultiBounceMatrix_of_bounds`,
  `Dynamics.LemonParams.isPosMatrix2_lemonMultiBounceMatrix_of_smallAngle`: algebraic and geometric
  entrywise positivity of `Dynamics.lemonMultiBounceMatrix`.

## References

- L. Bunimovich, H.-K. Zhang, and P. Zhang, *On Another Edge of Defocusing: Hyperbolicity of
  Asymmetric Lemon Billiards*, Comm. Math. Phys. **341** (2016), no. 3, 781–803,
  `doi:10.1007/s00220-015-2539-x`.
- J. Chen, L. Mohr, H.-K. Zhang, and P. Zhang, *Ergodicity of the generalized lemon billiards*,
  Chaos **23** (2013), no. 4, `doi:10.1063/1.4850815`.
- X. Jin and P. Zhang, *Hyperbolicity of asymmetric lemon billiards*, Nonlinearity **34** (2020),
  no. 1, 92–117, `doi:10.1088/1361-6544/abaff2`.
- N. Chernov and R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs **127**,
  American Mathematical Society, Providence, RI, 2006, `doi:10.1090/surv/127`.
- S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library **30**, American
  Mathematical Society, Providence, RI, 2005, `doi:10.1090/stml/030`.

## Tags

billiard, lemon billiard, small-angle estimate, hyperbolicity, transition matrix
-/

public section

namespace Dynamics

section SmallAngleEstimates

/-! ### Helper lemmas for orbit structure and trigonometric bounds -/

private lemma two_mul_sub_d1_mul_sum_neg {A B d1 : ℝ}
    (hsum_pos : 0 < A + B) (hsum_lt : A + B < 2 * d1) : 2 * A * B - d1 * (A + B) < 0 := by
  have hid :
      2 * (2 * A * B - d1 * (A + B)) = (A + B) * (A + B - 2 * d1) - (A - B) ^ 2 := by
    ring
  nlinarith only [hid, hsum_pos, hsum_lt, sq_nonneg (A - B)]

private lemma LemonParams.exists_small_of_mem (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.smallComponentInt) : ∃ φ θ, x = .small φ θ :=
  match x, hx with
  | .small φ θ, _ => ⟨φ, θ, rfl⟩
  | .large _ _, hx => False.elim ((p.mem_smallComponentInt_large _ _).mp hx)

private lemma LemonParams.exists_large_of_mem (p : LemonParams) {x : LemonPhase}
    (hx : x ∈ p.largeComponentInt) : ∃ Φ θ, x = .large Φ θ :=
  match x, hx with
  | .large Φ θ, _ => ⟨Φ, θ, rfl⟩
  | .small _ _, hx => False.elim ((p.mem_largeComponentInt_small _ _).mp hx)

private lemma LemonParams.small_pre_large (p : LemonParams) {φ θ : ℝ}
    (hx : LemonPhase.small φ θ ∈ p.smallComponentInt)
    (hn : p.billiardMap (.small φ θ) ∈ p.largeComponentInt) :
    φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧ θ ∈ Set.Ioo 0 Real.pi ∧
      φ + 2 * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ) := by
  obtain ⟨_, _, h, h1, h2, h3⟩ := (p.mem_small_inter_billiardMap_preimage_large_iff _).mp ⟨hx, hn⟩
  injection h with a b
  subst a b
  exact ⟨h1, h2, h3⟩

private lemma LemonParams.large_pre_small (p : LemonParams) {Φ θ : ℝ}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt)
    (hn : p.billiardMap (.large Φ θ) ∈ p.smallComponentInt) :
    Φ ∈ Set.Ioo (-p.ς) p.ς ∧ θ ∈ Set.Ioo 0 Real.pi ∧
      Φ + 2 * θ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
  obtain ⟨_, _, h, h1, h2, h3⟩ := (p.mem_large_inter_billiardMap_preimage_small_iff _).mp ⟨hx, hn⟩
  injection h with a b
  subst a b
  exact ⟨h1, h2, h3⟩

private lemma LemonParams.large_im_small (p : LemonParams) {Φ θ : ℝ} {x0 : LemonPhase}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt) (hx0 : x0 ∈ p.smallComponentInt)
    (hmap : p.billiardMap x0 = .large Φ θ) :
    Φ + 2 * (Real.pi - θ) ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
  obtain ⟨_, _, h, _, _, h3⟩ :=
    (p.mem_large_inter_billiardMap_image_small_iff _).mp ⟨hx, ⟨x0, hx0, hmap⟩⟩
  injection h with a b
  subst a b
  exact h3

private lemma LemonParams.large_next_cases (p : LemonParams) {Φ θ : ℝ}
    (hx : LemonPhase.large Φ θ ∈ p.largeComponentInt)
    (hnext : p.billiardMap (.large Φ θ) ∈ p.largeComponentInt) :
    Φ + 2 * θ ∈ Set.Ioo (-p.ς) p.ς ∨
      Φ + 2 * θ - 2 * Real.pi ∈ Set.Ioo (-p.ς) p.ς := by
  rw [p.mem_largeComponentInt_large] at hx
  have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hx.2.1.le, hx.2.2.le⟩
  rcases lt_or_ge (Φ + 2 * θ) p.ς with h1 | h1
  · exact Or.inl ⟨by linarith [hx.1.1, hx.2.1], h1⟩
  · rcases lt_or_ge (2 * Real.pi - p.ς) (Φ + 2 * θ) with h2 | h2
    · exact Or.inr ⟨by linarith, by linarith [hx.1.2, hx.2.2]⟩
    · exfalso
      have hqr : planarNormSq ((p.gammaLarge Φ).1 - 0, (p.gammaLarge Φ).2 - 0) < p.r ^ 2 := by
        simpa using p.planarNormSq_gammaLarge_lt_r_sq hx.1
      have ht0 : 0 ≤ 2 * p.R * Real.sin θ :=
        mul_nonneg (mul_pos two_pos p.R_pos).le (Real.sin_nonneg_of_mem_Icc hθc)
      have hle : p.exitTimeSmall (p.gammaLarge Φ) (billiardVel Φ θ) ≤
          p.exitTimeLarge (p.gammaLarge Φ) (billiardVel Φ θ) := by
        rcases eq_or_lt_of_le h1 with heq1 | hgt1
        · rw [p.exitTimeLarge_gammaLarge Φ hθc, LemonParams.exitTimeSmall_def,
            billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φ θ) hqr ht0
              (by
                simp only [sub_zero]
                rw [p.gammaLarge_add_flight Φ θ, ← heq1]
                exact p.planarNormSq_gammaLarge_eq_r_sq_of_ς)]
        · rcases eq_or_lt_of_le h2 with heq2 | hlt2
          · rw [p.exitTimeLarge_gammaLarge Φ hθc, LemonParams.exitTimeSmall_def,
              billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φ θ) hqr ht0
                (by
                  simp only [sub_zero]
                  rw [p.gammaLarge_add_flight Φ θ, heq2,
                    ← p.gammaLarge_sub_two_pi (2 * Real.pi - p.ς),
                    show (2 * Real.pi - p.ς) - 2 * Real.pi = -p.ς by ring]
                  exact p.planarNormSq_gammaLarge_eq_r_sq_of_neg_ς)]
          · exact ((p.exitTimeSmall_lt_exitTimeLarge_large_iff hx.1 hθc).mpr ⟨hgt1, hlt2⟩).le
      rw [LemonParams.billiardMap_def] at hnext
      dsimp only at hnext
      rw [LemonParams.pos_large, LemonParams.vel_large,
        ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hnext
      exact (p.mem_largeComponentInt_small _ _).mp hnext

private lemma LemonParams.dirCoord_iterate_large (p : LemonParams) (n : ℕ) {x : LemonPhase}
    (hx : ∀ k ≤ n, p.billiardMap^[k] x ∈ p.largeComponentInt) :
    ∀ k ≤ n, lemonDirCoord (p.billiardMap^[k] x) = lemonDirCoord x := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkm := hx k (Nat.le_of_succ_le hk)
    obtain ⟨Φk, θk, hkeq⟩ := p.exists_large_of_mem hkm
    have hθk : θk ∈ Set.Icc 0 Real.pi := by
      have hm := hkeq ▸ hkm
      rw [p.mem_largeComponentInt_large] at hm
      exact ⟨hm.2.1.le, hm.2.2.le⟩
    obtain ⟨Φ', hstep⟩ : ∃ Φ', p.billiardMap (.large Φk θk) = .large Φ' θk := by
      rcases p.large_next_cases (hkeq ▸ hkm)
        (by rw [← hkeq, ← Function.iterate_succ_apply' p.billiardMap]; exact hx (k + 1) hk) with
        h1 | h2
      · exact ⟨_, (p.billiardMap_large_shear hθk h1).1⟩
      · exact ⟨_, (p.billiardMap_large_shear_wrap hθk h2).1⟩
    rw [Function.iterate_succ_apply', hkeq, hstep, lemonDirCoord_large]
    simpa [hkeq] using ih (Nat.le_of_succ_le hk)

private lemma sin_nat_mul_lt {y : ℝ} :
    ∀ {m : ℕ}, 2 ≤ m → 0 < y → (m : ℝ) * y < Real.pi →
      Real.sin ((m : ℝ) * y) < (m : ℝ) * Real.sin y
  | 0, _, _, _ | 1, _, _, _ => by omega
  | 2, _, hy, hmy => by
    push_cast at hmy ⊢
    have hcos : Real.cos y < 1 := by
      simpa only [Real.cos_zero] using
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hy
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy (by linarith [Real.pi_pos])
    rw [Real.sin_two_mul]
    nlinarith
  | m + 3, _, hy, hmy => by
    push_cast at hmy ⊢
    have h0 : 0 ≤ (m : ℝ) * y := by positivity
    have hmy' : ((m + 2 : ℕ) : ℝ) * y < Real.pi := by push_cast; linarith
    have ihm := sin_nat_mul_lt (m := m + 2) (by omega) hy hmy'
    push_cast at ihm
    have hsin_m : 0 ≤ Real.sin (((m : ℝ) + 2) * y) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by push_cast at hmy'; exact hmy')).le
    have hsin_y : 0 ≤ Real.sin y := (Real.sin_pos_of_pos_of_lt_pi hy (by linarith)).le
    have h1 := mul_le_of_le_one_right hsin_m (Real.cos_le_one y)
    have h2 := mul_le_of_le_one_left hsin_y (Real.cos_le_one (((m : ℝ) + 2) * y))
    rw [show ((m : ℝ) + 3) * y = ((m : ℝ) + 2) * y + y by ring, Real.sin_add]
    linarith

private lemma small_angle_of_sin_lt {θ B c : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2)
    (hB0 : 0 < B) (hB1 : B ≤ 0.0012) (hc : c ≤ B - B ^ 3 / 6) (hsin : Real.sin θ < c) :
    θ < B ∧ θ < 1.00001 * Real.sin θ := by
  have hθ_lt : θ < B := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith [Real.sin_gt_sub_cube hB0]
    · have hsin_mono := Real.strictMonoOn_sin (a := B) (b := θ)
        ⟨by linarith [Real.pi_pos, hB0], by linarith [Real.pi_gt_d2, hB1]⟩
        ⟨by linarith [Real.pi_pos, hθ0], hθπ.le⟩ hlt
      linarith [Real.sin_gt_sub_cube hB0]
  have hcube := Real.sin_gt_sub_cube hθ0
  have h3 : θ ^ 3 < 0.0012 ^ 2 * θ := by nlinarith [show θ ^ 2 < 0.0012 ^ 2 by nlinarith]
  exact ⟨hθ_lt, by linarith⟩

private lemma LemonParams.zeta_trig_bounds (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) :
    Real.sin p.ζ < 1 / 3 ∧ p.ς < 0.0002 ∧ p.ς < 1.00001 * Real.sin p.ς := by
  have hsin_atan : Real.sin (Real.arctan (1 / 3 : ℝ)) < 1 / 3 := by
    rw [Real.sin_arctan, show (1 : ℝ) + (1 / 3 : ℝ) ^ 2 = 10 / 3 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num),
      show (1 / 3 : ℝ) / (Real.sqrt 10 / 3) = 1 / Real.sqrt 10 by field_simp]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num), Real.sqrt_nonneg 10])
  have hsinζ : Real.sin p.ζ < 1 / 3 := lt_trans (Real.strictMonoOn_sin
    ⟨by linarith [p.hζ_pos, Real.pi_pos], p.hζ_lt.le⟩
    ⟨by linarith [p.hζ_pos, hζ, Real.pi_pos],
      (lt_trans arctan_one_third_lt_pi_div_eight (by linarith [Real.pi_pos])).le⟩ hζ) hsin_atan
  have hsinς : Real.sin p.ς < 1 / 5100 := by
    have hrς := p.r_sin_ζ_eq_R_sin_ς
    have hmul := mul_lt_mul_of_pos_left hsinζ p.hr
    exact lt_of_mul_lt_mul_left (by linarith : p.R * Real.sin p.ς < p.R * (1 / 5100)) p.R_pos.le
  obtain ⟨hς_lt, hς_r⟩ := small_angle_of_sin_lt (B := 0.0002) p.ς_pos p.ς_lt_pi_div_two
    (by norm_num) (by norm_num) (by norm_num) hsinς
  exact ⟨hsinζ, hς_lt, hς_r⟩

private lemma LemonParams.small_theta1_bounds (p : LemonParams) {θ1 : ℝ}
    (hR : 1700 * p.r < p.R) (hθ1_pos : 0 < θ1) (hθ1_lt : θ1 < Real.pi / 2)
    (hsin : p.R * Real.sin θ1 < 2 * p.r) :
    θ1 < 0.0012 ∧ θ1 < 1.00001 * Real.sin θ1 :=
  small_angle_of_sin_lt hθ1_pos hθ1_lt (by norm_num) (by norm_num) (by norm_num)
    (lt_of_mul_lt_mul_left (by linarith : p.R * Real.sin θ1 < p.R * (2 / 1700)) p.R_pos.le)

private lemma LemonParams.flightTime_symI_symJ (p : LemonParams) (x : LemonPhase) :
    p.flightTime x.symI.symJ = p.flightTime x := by
  have heq : ∀ cy rad qx qy vx vy, billiardExitTimeCircle (0, cy) rad (-qx, qy) (-vx, vy) =
      billiardExitTimeCircle (0, cy) rad (qx, qy) (vx, vy) := fun cy rad qx qy vx vy ↦ by
    simp only [billiardExitTimeCircle_def, planarDot_apply, planarNormSq_apply, sub_zero]
    ring_nf
  cases x with
  | small φ θ =>
    have hv1 : Real.cos (2 * Real.pi - φ + (Real.pi - θ)) = -Real.cos (φ + θ) := by
      rw [show 2 * Real.pi - φ + (Real.pi - θ) = Real.pi - (φ + θ) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi_sub]
    have hv2 : Real.sin (2 * Real.pi - φ + (Real.pi - θ)) = Real.sin (φ + θ) := by
      rw [show 2 * Real.pi - φ + (Real.pi - θ) = Real.pi - (φ + θ) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi_sub]
    simp only [LemonPhase.symI_small, LemonPhase.symJ_small, LemonParams.flightTime_def,
      LemonParams.exitTimeSmall_def, LemonParams.exitTimeLarge_def, LemonParams.pos_small,
      LemonParams.vel_small, LemonParams.gammaSmall_def, billiardVel_apply, Real.sin_two_pi_sub,
      Real.cos_two_pi_sub, mul_neg, hv1, hv2, heq]
  | large Φ θ =>
    have hv1 : Real.cos (-Φ + (Real.pi - θ)) = -Real.cos (Φ + θ) := by
      rw [show -Φ + (Real.pi - θ) = Real.pi - (Φ + θ) by ring, Real.cos_pi_sub]
    have hv2 : Real.sin (-Φ + (Real.pi - θ)) = Real.sin (Φ + θ) := by
      rw [show -Φ + (Real.pi - θ) = Real.pi - (Φ + θ) by ring, Real.sin_pi_sub]
    simp only [LemonPhase.symI_large, LemonPhase.symJ_large, LemonParams.flightTime_def,
      LemonParams.exitTimeSmall_def, LemonParams.exitTimeLarge_def, LemonParams.pos_large,
      LemonParams.vel_large, LemonParams.gammaLarge_def, billiardVel_apply, Real.sin_neg,
      Real.cos_neg, mul_neg, hv1, hv2, heq]

private lemma LemonParams.iterate_billiardMap_symI_symJ (p : LemonParams) {x : LemonPhase} :
    ∀ n : ℕ, (∀ k < n, p.billiardMap^[k] x ∈ p.smallComponentInt ∪ p.largeComponentInt) →
      p.billiardMap^[n] x.symI.symJ = (p.billiardMap^[n] x).symI.symJ
  | 0, _ => rfl
  | n + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      p.iterate_billiardMap_symI_symJ n (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),
      p.billiardMap_symI_symJ_comm (h n (Nat.lt_succ_self n))]

private lemma LemonParams.symI_symJ_orbit_mem (p : LemonParams) (n1 : ℕ) {φ0 θ0 : ℝ}
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hstay : ∀ k ≤ n1, p.billiardMap^[k] (p.billiardMap (.small φ0 θ0)) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap^[n1] (p.billiardMap (.small φ0 θ0))) ∈
      p.smallComponentInt) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0
    let x0' := LemonPhase.small (2 * Real.pi - φ0) (Real.pi - θ0)
    x0' = x0.symI.symJ ∧ x0' ∈ p.smallComponentInt ∧
      p.billiardMap x0' = x1.symI.symJ ∧ p.billiardMap x0' ∈ p.largeComponentInt ∧
      (∀ k ≤ n1, p.billiardMap^[k] (p.billiardMap x0') = (p.billiardMap^[k] x1).symI.symJ ∧
        p.billiardMap^[k] (p.billiardMap x0') ∈ p.largeComponentInt) ∧
      p.billiardMap (p.billiardMap^[n1] (p.billiardMap x0')) =
        (p.billiardMap (p.billiardMap^[n1] x1)).symI.symJ ∧
      p.billiardMap (p.billiardMap^[n1] (p.billiardMap x0')) ∈ p.smallComponentInt := by
  intro x0 x1 x0'
  have hx0_sym : x0' = x0.symI.symJ := rfl
  have hx0' : x0' ∈ p.smallComponentInt := hx0_sym ▸
    (p.symJ_mem_smallComponentInt_iff _).mpr ((p.symI_mem_smallComponentInt_iff _).mpr hx0)
  have h1 : p.billiardMap x0' = x1.symI.symJ := hx0_sym ▸ p.billiardMap_symI_symJ_comm (Or.inl hx0)
  have hx1' : p.billiardMap x0' ∈ p.largeComponentInt :=
    h1 ▸ (p.symJ_mem_largeComponentInt_iff _).mpr ((p.symI_mem_largeComponentInt_iff _).mpr hx1)
  have hstay' : ∀ k ≤ n1, p.billiardMap^[k] (p.billiardMap x0') =
      (p.billiardMap^[k] x1).symI.symJ ∧
      p.billiardMap^[k] (p.billiardMap x0') ∈ p.largeComponentInt := fun k hk ↦ by
    have hk_eq : p.billiardMap^[k] (p.billiardMap x0') = (p.billiardMap^[k] x1).symI.symJ :=
      h1 ▸ p.iterate_billiardMap_symI_symJ k fun j hj ↦ Or.inr (hstay j (le_trans hj.le hk))
    exact ⟨hk_eq, hk_eq ▸ (p.symJ_mem_largeComponentInt_iff _).mpr
      ((p.symI_mem_largeComponentInt_iff _).mpr (hstay k hk))⟩
  have hx2_eq : p.billiardMap (p.billiardMap^[n1] (p.billiardMap x0')) =
      (p.billiardMap (p.billiardMap^[n1] x1)).symI.symJ := by
    rw [(hstay' n1 le_rfl).1, p.billiardMap_symI_symJ_comm (Or.inr (hstay n1 le_rfl))]
  exact ⟨hx0_sym, hx0', h1, hx1', hstay', hx2_eq, hx2_eq ▸
    (p.symJ_mem_smallComponentInt_iff _).mpr ((p.symI_mem_smallComponentInt_iff _).mpr hx2)⟩

private lemma lemonDirCoord_symI_symJ (z : LemonPhase) :
    lemonDirCoord z.symI.symJ = Real.pi - lemonDirCoord z := by
  cases z <;> rfl

/-! ### Horizontal projection identity -/

/-- Horizontal projection identity for $(n_1 + 2)$ transitions from $\Gamma_r$ back to
$\Gamma_r$. -/
theorem LemonParams.horizontal_projection_eq (p : LemonParams) (n1 : ℕ) {φ0 θ0 : ℝ}
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hstay : ∀ k ≤ n1, p.billiardMap^[k] (p.billiardMap (.small φ0 θ0)) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap^[n1] (p.billiardMap (.small φ0 θ0))) ∈
      p.smallComponentInt) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0; let xy := p.billiardMap^[n1] x1
    let x2 := p.billiardMap xy; let Φ1 := lemonAngCoord x1; let θ1 := lemonDirCoord x1
    let Φy := lemonAngCoord xy; let φ2 := lemonAngCoord x2
    let τ0 := p.flightTime x0; let τ1 := p.flightTime xy; let d1 := p.R * Real.sin θ1
    p.r * (Real.sin φ2 - Real.sin φ0) = τ0 * Real.cos (θ1 - Φ1) +
      (∑ k ∈ Finset.range n1, 2 * d1 * Real.cos (Φ1 + (2 * (k : ℝ) + 1) * θ1)) +
      τ1 * Real.cos (Φy + θ1) := by
  intro x0 x1 xy x2 Φ1 θ1 Φy φ2 τ0 τ1 d1
  obtain ⟨hφ0, hθ0, hψ0⟩ := p.small_pre_large hx0 hx1
  obtain ⟨_, hθ1, hmap1, hft0, hγ1, _⟩ := p.billiardMap_small_eq_large hφ0 hθ0 hψ0
  set Φ1' := billiardCircleAngleLarge p.centerDist ((p.gammaSmall φ0).1 +
    p.exitTimeLarge (p.gammaSmall φ0) (billiardVel φ0 θ0) * (billiardVel φ0 θ0).1,
    (p.gammaSmall φ0).2 + p.exitTimeLarge (p.gammaSmall φ0) (billiardVel φ0 θ0) *
      (billiardVel φ0 θ0).2)
  set θ1' := Φ1' - (φ0 + θ0) + 2 * Real.pi
  have hΦ1_eq : Φ1 = Φ1' := by dsimp only [Φ1, x1, x0]; rw [hmap1, lemonAngCoord_large]
  have hθ1_eq : θ1 = θ1' := by dsimp only [θ1, x1, x0]; rw [hmap1, lemonDirCoord_large]
  -- Step 1: track the iterated horizontal displacement across the `n1` large-arc bounces.
  have hind : ∀ k ≤ n1, ∃ Φk, p.billiardMap^[k] x1 = .large Φk θ1' ∧
      Real.sin Φk = Real.sin (Φ1' + 2 * (k : ℝ) * θ1') ∧
      Real.cos Φk = Real.cos (Φ1' + 2 * (k : ℝ) * θ1') ∧
      (p.gammaLarge Φk).1 - (p.gammaLarge Φ1').1 =
        ∑ j ∈ Finset.range k, 2 * d1 * Real.cos (Φ1' + (2 * (j : ℝ) + 1) * θ1') := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Φ1', by simp [x1, x0, hmap1], by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Φk, hkeq, hsin_k, hcos_k, hsum_k⟩ := ih (Nat.le_of_succ_le hk)
      have hθ1_cc : θ1' ∈ Set.Icc 0 Real.pi := ⟨hθ1.1.le, hθ1.2.le⟩
      have hmk1 := hstay (k + 1) hk
      rw [Function.iterate_succ_apply', hkeq] at hmk1
      obtain ⟨Φ', hmap', hs', hc'⟩ : ∃ Φ', p.billiardMap (.large Φk θ1') = .large Φ' θ1' ∧
          Real.sin Φ' = Real.sin (Φk + 2 * θ1') ∧ Real.cos Φ' = Real.cos (Φk + 2 * θ1') := by
        rcases p.large_next_cases (hkeq ▸ hstay k (Nat.le_of_succ_le hk)) hmk1 with h1 | h2
        · exact ⟨_, (p.billiardMap_large_shear hθ1_cc h1).1, rfl, rfl⟩
        · exact ⟨_, (p.billiardMap_large_shear_wrap hθ1_cc h2).1,
            Real.sin_sub_two_pi _, Real.cos_sub_two_pi _⟩
      have hsin_step : Real.sin (Φk + 2 * θ1') = Real.sin (Φ1' + 2 * ((k + 1 : ℕ) : ℝ) * θ1') := by
        rw [Real.sin_add, hsin_k, hcos_k, ← Real.sin_add]; congr 1; push_cast; ring
      have hcos_step : Real.cos (Φk + 2 * θ1') = Real.cos (Φ1' + 2 * ((k + 1 : ℕ) : ℝ) * θ1') := by
        rw [Real.cos_add, hsin_k, hcos_k, ← Real.cos_add]; congr 1; push_cast; ring
      have hdiff_sin : Real.sin (Φk + 2 * θ1') - Real.sin Φk =
          2 * Real.sin θ1' * Real.cos (Φk + θ1') := by
        rw [show Φk + 2 * θ1' = (Φk + θ1') + θ1' by ring,
          show Φk = (Φk + θ1') - θ1' by ring, Real.sin_add, Real.sin_sub]
        ring_nf
      have hcos_mid : Real.cos (Φk + θ1') = Real.cos (Φ1' + (2 * (k : ℝ) + 1) * θ1') := by
        rw [Real.cos_add, hsin_k, hcos_k, ← Real.cos_add]; congr 1; ring
      refine ⟨Φ', by rw [Function.iterate_succ_apply', hkeq, hmap'], hs'.trans hsin_step,
        hc'.trans hcos_step, ?_⟩
      rw [Finset.sum_range_succ, ← hsum_k]
      have hgx : (p.gammaLarge Φ').1 - (p.gammaLarge Φk).1 =
          2 * d1 * Real.cos (Φ1' + (2 * (k : ℝ) + 1) * θ1') := by
        simp only [LemonParams.gammaLarge_def, d1, hθ1_eq]
        rw [hs', show p.R * Real.sin (Φk + 2 * θ1') - p.R * Real.sin Φk =
          p.R * (Real.sin (Φk + 2 * θ1') - Real.sin Φk) by ring, hdiff_sin, hcos_mid]
        ring
      linarith
  -- Step 2: combine the first, intermediate, and final legs into total horizontal displacement.
  obtain ⟨Φy', hxy_eq, _, _, hsum_n1⟩ := hind n1 le_rfl
  obtain ⟨hΦy, hθy, hψy⟩ := p.large_pre_small (hxy_eq ▸ hstay n1 le_rfl) (hxy_eq ▸ hx2)
  obtain ⟨_, _, hmap2, hft2, hγ2, _⟩ := p.billiardMap_large_eq_small hΦy hθy hψy
  have hΦy_eq : Φy = Φy' := by dsimp only [Φy, xy]; rw [hxy_eq, lemonAngCoord_large]
  have hstep0 : (p.gammaLarge Φ1').1 - (p.gammaSmall φ0).1 = τ0 * Real.cos (θ1 - Φ1) := by
    have h1 := congrArg Prod.fst hγ1
    rw [show (billiardVel φ0 θ0).1 = Real.cos (φ0 + θ0) from rfl] at h1
    have hc : Real.cos (φ0 + θ0) = Real.cos (θ1 - Φ1) := by
      rw [hθ1_eq, hΦ1_eq, show φ0 + θ0 = 2 * Real.pi - (θ1' - Φ1') by dsimp only [θ1']; ring,
        Real.cos_two_pi_sub]
    dsimp only [τ0, x0]
    rw [hft0, ← hc]
    linarith
  have hstep2 : (p.gammaSmall φ2).1 - (p.gammaLarge Φy').1 = τ1 * Real.cos (Φy + θ1) := by
    have h2 := congrArg Prod.fst hγ2
    have hφ2_eq : φ2 = billiardCircleAngleSmall ((p.gammaLarge Φy').1 +
        p.exitTimeSmall (p.gammaLarge Φy') (billiardVel Φy' θ1') * (billiardVel Φy' θ1').1,
        (p.gammaLarge Φy').2 + p.exitTimeSmall (p.gammaLarge Φy') (billiardVel Φy' θ1') *
          (billiardVel Φy' θ1').2) := by
      dsimp only [φ2, x2]
      rw [show xy = .large Φy' θ1' from hxy_eq, hmap2, lemonAngCoord_small]
    have hτ1_eq : τ1 = p.exitTimeSmall (p.gammaLarge Φy') (billiardVel Φy' θ1') := by
      dsimp only [τ1, xy]
      rw [hxy_eq, hft2]
    rw [← hφ2_eq, show (billiardVel Φy' θ1').1 = Real.cos (Φy' + θ1') from rfl] at h2
    rw [hΦy_eq, hθ1_eq, hτ1_eq]
    linarith
  have hgs : (p.gammaSmall φ2).1 - (p.gammaSmall φ0).1 = p.r * (Real.sin φ2 - Real.sin φ0) := by
    simp only [LemonParams.gammaSmall_def]
    ring
  rw [← hΦ1_eq] at hstep0
  rw [← hΦ1_eq, ← hθ1_eq] at hsum_n1
  linarith

/-! ### Normal projections and cosine–sine chord conversion helpers -/

private lemma LemonParams.cos_theta0_eq (p : LemonParams) {φ0 θ0 : ℝ}
    (hφ0 : φ0 ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ0 : θ0 ∈ Set.Ioo 0 Real.pi)
    (hψ0 : φ0 + 2 * θ0 ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    let q0 := p.gammaSmall φ0; let v0 := billiardVel φ0 θ0; let τ0 := p.exitTimeLarge q0 v0
    let Φ1 := billiardCircleAngleLarge p.centerDist (q0.1 + τ0 * v0.1, q0.2 + τ0 * v0.2)
    let θ1 := Φ1 - (φ0 + θ0) + 2 * Real.pi
    p.r * Real.cos θ0 = p.R * Real.cos θ1 - p.centerDist * Real.cos (θ1 - Φ1) := by
  intro q0 v0 τ0 Φ1 θ1
  obtain ⟨_, _, _, _, hγ1, _⟩ := p.billiardMap_small_eq_large hφ0 hθ0 hψ0
  have hdot : ((p.gammaLarge Φ1).1 - (p.gammaSmall φ0).1) * (billiardVel φ0 θ0).2 -
      ((p.gammaLarge Φ1).2 - (p.gammaSmall φ0).2) * (billiardVel φ0 θ0).1 = 0 := by
    rw [congrArg Prod.fst hγ1, congrArg Prod.snd hγ1]
    ring
  simp only [LemonParams.gammaSmall_def, LemonParams.gammaLarge_def, billiardVel_apply] at hdot
  have hc0 : Real.cos (φ0 + θ0) * Real.cos φ0 + Real.sin (φ0 + θ0) * Real.sin φ0 = Real.cos θ0 := by
    rw [← Real.cos_sub, show φ0 + θ0 - φ0 = θ0 by ring]
  have hc1 : Real.cos Φ1 * Real.cos (φ0 + θ0) + Real.sin Φ1 * Real.sin (φ0 + θ0) = Real.cos θ1 := by
    rw [← Real.cos_sub, show Φ1 - (φ0 + θ0) = θ1 - 2 * Real.pi by dsimp only [θ1]; ring,
      Real.cos_sub_two_pi]
  have hc2 : Real.cos (φ0 + θ0) = Real.cos (θ1 - Φ1) := by
    rw [show φ0 + θ0 = 2 * Real.pi - (θ1 - Φ1) by dsimp only [θ1]; ring, Real.cos_two_pi_sub]
  linear_combination -hdot + p.R * hc1 - p.r * hc0 - p.centerDist * hc2

private lemma LemonParams.cos_theta2_eq (p : LemonParams) {Φy θ1 : ℝ}
    (hΦy : Φy ∈ Set.Ioo (-p.ς) p.ς) (hθ1 : θ1 ∈ Set.Ioo 0 Real.pi)
    (hψy : Φy + 2 * θ1 ∈ Set.Ioo p.ς (2 * Real.pi - p.ς)) :
    let q1 := p.gammaLarge Φy; let v1 := billiardVel Φy θ1; let τ1 := p.exitTimeSmall q1 v1
    let φ2 := billiardCircleAngleSmall (q1.1 + τ1 * v1.1, q1.2 + τ1 * v1.2)
    let θ2 := φ2 - (Φy + θ1)
    p.r * Real.cos θ2 = p.R * Real.cos θ1 - p.centerDist * Real.cos (Φy + θ1) := by
  intro q1 v1 τ1 φ2 θ2
  obtain ⟨_, _, _, _, hγ2, _⟩ := p.billiardMap_large_eq_small hΦy hθ1 hψy
  have hdot : ((p.gammaSmall φ2).1 - (p.gammaLarge Φy).1) * (billiardVel Φy θ1).2 -
      ((p.gammaSmall φ2).2 - (p.gammaLarge Φy).2) * (billiardVel Φy θ1).1 = 0 := by
    rw [congrArg Prod.fst hγ2, congrArg Prod.snd hγ2]
    ring
  simp only [LemonParams.gammaSmall_def, LemonParams.gammaLarge_def, billiardVel_apply] at hdot
  have hc2 : Real.cos φ2 * Real.cos (Φy + θ1) + Real.sin φ2 * Real.sin (Φy + θ1) = Real.cos θ2 := by
    rw [← Real.cos_sub]
  have hc1 : Real.cos (Φy + θ1) * Real.cos Φy + Real.sin (Φy + θ1) * Real.sin Φy = Real.cos θ1 := by
    rw [← Real.cos_sub, show Φy + θ1 - Φy = θ1 by ring]
  linear_combination hdot - p.r * hc2 + p.R * hc1

private lemma LemonParams.abs_sin_sub_lt_of_cos (p : LemonParams) {θ M d_lo : ℝ}
    (hlo_pos : 0 < d_lo) (hlo_le : d_lo ≤ p.r * Real.sin θ + p.r * Real.sin p.ζ)
    (hcos : |p.r * (Real.cos θ - Real.cos p.ζ)| < M) :
    |p.r * Real.sin θ - p.r * Real.sin p.ζ| < 2 * p.r * M / d_lo := by
  have hprod : (p.r * Real.sin θ - p.r * Real.sin p.ζ) * (p.r * Real.sin θ + p.r * Real.sin p.ζ) =
      -(p.r * (Real.cos θ - Real.cos p.ζ)) * (p.r * (Real.cos θ + Real.cos p.ζ)) := by
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq p.ζ
    ring_nf at *
    nlinarith [h1, h2]
  have habs_sum : |p.r * (Real.cos θ + Real.cos p.ζ)| ≤ 2 * p.r := by
    rw [abs_mul, abs_of_pos p.hr]
    have hle : |Real.cos θ + Real.cos p.ζ| ≤ 2 := by
      linarith [abs_add_le (Real.cos θ) (Real.cos p.ζ),
        Real.abs_cos_le_one θ, Real.abs_cos_le_one p.ζ]
    nlinarith [p.hr]
  have habs_prod : |p.r * Real.sin θ - p.r * Real.sin p.ζ| *
      (p.r * Real.sin θ + p.r * Real.sin p.ζ) < M * (2 * p.r) := by
    rw [← abs_of_pos (lt_of_lt_of_le hlo_pos hlo_le), ← abs_mul, hprod, abs_mul, abs_neg]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left habs_sum (abs_nonneg _))
      (mul_lt_mul_of_pos_right hcos (mul_pos two_pos p.hr))
  have hmul_lo :=
    mul_le_mul_of_nonneg_left hlo_le (abs_nonneg (p.r * Real.sin θ - p.r * Real.sin p.ζ))
  exact (lt_div_iff₀ hlo_pos).mpr (by linarith)

private lemma LemonParams.R_mul_one_sub_cos_lt (p : LemonParams) {x c B : ℝ}
    (hx : |x| < c * p.r / p.R) (hB : c ^ 2 / 2 < B) :
    0 ≤ p.R * (1 - Real.cos x) ∧ p.R * (1 - Real.cos x) < B * p.r ^ 2 / p.R := by
  refine ⟨mul_nonneg p.R_pos.le (sub_nonneg.mpr (Real.cos_le_one x)), ?_⟩
  have h1 : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hsq : x ^ 2 < (c * p.r / p.R) ^ 2 := by
    rw [← sq_abs x]
    exact sq_lt_sq' (by linarith [abs_nonneg x]) hx
  have hmul : p.R * (x ^ 2 / 2) < (c ^ 2 / 2) * p.r ^ 2 / p.R := by
    rw [lt_div_iff₀ p.R_pos]
    have hR2_sq := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos p.R_pos)
    have heq : p.R ^ 2 * (c * p.r / p.R) ^ 2 = c ^ 2 * p.r ^ 2 := by field_simp [p.R_pos.ne']
    rw [show p.R * (x ^ 2 / 2) * p.R = p.R ^ 2 * x ^ 2 / 2 by ring]
    linarith
  have hlt : (c ^ 2 / 2) * p.r ^ 2 / p.R < B * p.r ^ 2 / p.R :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hB (sq_pos_of_pos p.hr)) p.R_pos
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 p.R_pos.le) (lt_trans hmul hlt)

/-! ### Zero-bounce small-angle chord estimates and matrix negativity -/

private lemma LemonParams.fourStep_cos_diff_bound (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    {θ1 α θ : ℝ} (hθ1_pos : 0 < θ1) (hθ1_lt : θ1 < Real.pi / 2)
    (hsin : p.R * Real.sin θ1 < 2 * p.r) (hα : |α| < p.ς + θ1)
    (hcos : p.r * Real.cos θ = p.R * Real.cos θ1 - p.centerDist * Real.cos α) :
    |p.r * (Real.cos θ - Real.cos p.ζ)| < 2.8 * p.r ^ 2 / p.R := by
  obtain ⟨hsinζ, _, hς_ratio⟩ := p.zeta_trig_bounds hζ hR
  obtain ⟨_, hθ1_ratio⟩ := p.small_theta1_bounds hR hθ1_pos hθ1_lt hsin
  have hς_b : p.ς < 0.335 * p.r / p.R := (lt_div_iff₀ p.R_pos).mpr (by
    have hrς := p.r_sin_ζ_eq_R_sin_ς
    have hmul := mul_lt_mul_of_pos_left hsinζ p.hr
    nlinarith [p.R_pos, hς_ratio])
  have hθ_b : θ1 < 2.001 * p.r / p.R :=
    (lt_div_iff₀ p.R_pos).mpr (by nlinarith [p.R_pos, hsin, hθ1_ratio])
  have h1mc1 := p.R_mul_one_sub_cos_lt (by rwa [abs_of_pos hθ1_pos])
    (by norm_num : (2.001 : ℝ) ^ 2 / 2 < 2.01)
  have h1mcς := p.R_mul_one_sub_cos_lt (by rwa [abs_of_pos p.ς_pos])
    (by norm_num : (0.335 : ℝ) ^ 2 / 2 < 0.06)
  have h234 : 0.335 * p.r / p.R + 2.001 * p.r / p.R < 2.34 * p.r / p.R := by
    rw [← add_div]
    exact div_lt_div_of_pos_right (by nlinarith [p.hr]) p.R_pos
  have h1mcα := p.R_mul_one_sub_cos_lt (by linarith [hς_b, hθ_b, hα, h234] : |α| < 2.34 * p.r / p.R)
    (by norm_num : (2.34 : ℝ) ^ 2 / 2 < 2.74)
  have hb_cos : 0 ≤ p.centerDist * (1 - Real.cos α) ∧
      p.centerDist * (1 - Real.cos α) < 2.74 * p.r ^ 2 / p.R :=
    ⟨mul_nonneg p.centerDist_pos.le (sub_nonneg.mpr (Real.cos_le_one α)),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right p.centerDist_lt_R.le
        (sub_nonneg.mpr (Real.cos_le_one α))) h1mcα.2⟩
  have hdecomp : p.r * (Real.cos θ - Real.cos p.ζ) =
      p.R * (1 - Real.cos p.ς) - p.R * (1 - Real.cos θ1) + p.centerDist * (1 - Real.cos α) := by
    rw [mul_sub, hcos, mul_sub, p.centerDist_def]
    ring
  have h201 : 2.01 * p.r ^ 2 / p.R < 2.8 * p.r ^ 2 / p.R :=
    div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos p.hr]) p.R_pos
  have hsum : 0.06 * p.r ^ 2 / p.R + 2.74 * p.r ^ 2 / p.R = 2.8 * p.r ^ 2 / p.R := by ring
  rw [hdecomp, abs_lt]
  constructor <;> linarith

private lemma LemonParams.fourStep_bounds_of_lt (p : LemonParams) {φ0 θ0 : ℝ}
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap (.small φ0 θ0)) ∈ p.smallComponentInt)
    (hsin : p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ0 θ0))) < 2 * p.r)
    (hθ1_lt : lemonDirCoord (p.billiardMap (.small φ0 θ0)) < Real.pi / 2) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0; let x2 := p.billiardMap x1
    let τ0 := p.flightTime x0; let τ1 := p.flightTime x1
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    (1 / 2) * p.r * Real.sin p.ζ < d1 ∧
      |d0 - p.r * Real.sin p.ζ| < 8.3 * p.r ^ 2 / (p.R * Real.sin p.ζ) ∧
      |d2 - p.r * Real.sin p.ζ| < 8.3 * p.r ^ 2 / (p.R * Real.sin p.ζ) ∧
      0 < τ0 + τ1 - d0 - d2 ∧ τ0 + τ1 - d0 - d2 < 4 * p.r ^ 2 / p.R := by
  intro x0 x1 x2 τ0 τ1 d0 d1 d2
  -- Step 1: unpack the two-step cross-arc coordinates and reflection angles.
  obtain ⟨hφ0, hθ0, hψ0⟩ := p.small_pre_large hx0 hx1
  obtain ⟨_, _, hmap1, hft0, _⟩ := p.billiardMap_small_eq_large hφ0 hθ0 hψ0
  obtain ⟨Φ1, θ1, hx1_is⟩ := p.exists_large_of_mem hx1
  obtain ⟨hΦ1, hθ1, hψ1⟩ := p.large_pre_small (hx1_is ▸ hx1) (hx1_is ▸ hx2)
  have h12 : LemonPhase.large _ _ = .large Φ1 θ1 := hmap1.symm.trans hx1_is
  injection h12 with hΦeq hθeq
  have hθ1_eq : lemonDirCoord x1 = θ1 := by dsimp only [x1, x0]; rw [hx1_is, lemonDirCoord_large]
  rw [hθ1_eq] at hθ1_lt hsin
  obtain ⟨_, hθ2, hmap2, hft1, _⟩ := p.billiardMap_large_eq_small hΦ1 hθ1 hψ1
  set φ2 := billiardCircleAngleSmall ((p.gammaLarge Φ1).1 +
    p.exitTimeSmall (p.gammaLarge Φ1) (billiardVel Φ1 θ1) * (billiardVel Φ1 θ1).1,
    (p.gammaLarge Φ1).2 + p.exitTimeSmall (p.gammaLarge Φ1) (billiardVel Φ1 θ1) *
      (billiardVel Φ1 θ1).2)
  set θ2 := φ2 - (Φ1 + θ1)
  have hψ_in := p.large_im_small (hx1_is ▸ hx1) hx0 hx1_is
  -- Step 2: lower-bound `d1` using `θ1 > ς / 2`.
  have hd1_lo : (1 / 2) * p.r * Real.sin p.ζ < d1 := by
    have hcos : Real.cos (p.ς / 2) < 1 := by
      simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
        (by linarith [p.ς_lt_pi_div_two, Real.pi_pos]) (div_pos p.ς_pos two_pos)
    have hsin_ς2 : Real.sin (p.ς / 2) < Real.sin θ1 := Real.strictMonoOn_sin
      ⟨by linarith [p.ς_pos, Real.pi_pos], by linarith [p.ς_lt_pi_div_two, Real.pi_pos]⟩
      ⟨by linarith [hθ1.1, Real.pi_pos], hθ1_lt.le⟩ (by linarith [hψ_in.2, hψ1.1])
    have hsin_ς : Real.sin p.ς = 2 * Real.sin (p.ς / 2) * Real.cos (p.ς / 2) := by
      rw [← Real.sin_two_mul]
      ring_nf
    have hp := Real.sin_pos_of_pos_of_lt_pi (div_pos p.ς_pos two_pos)
      (by linarith [p.ς_lt_pi_div_two, Real.pi_pos])
    have hsin_lt : Real.sin p.ς < 2 * Real.sin θ1 := by nlinarith
    have hrς := p.r_sin_ζ_eq_R_sin_ς
    dsimp only [d1]
    rw [hθ1_eq]
    nlinarith [p.R_pos]
  -- Step 3: convert normal-projection cosine bounds into `|d0 - r sin ζ|` and `|d2 - r sin ζ|`.
  have hM0 := p.fourStep_cos_diff_bound hζ hR hθ1.1 hθ1_lt hsin
    (lt_of_le_of_lt (abs_sub θ1 Φ1) (by rw [abs_of_pos hθ1.1]; linarith [abs_lt.mpr hΦ1]))
    (by have h := p.cos_theta0_eq hφ0 hθ0 hψ0; rwa [← hΦeq, ← hθeq])
  have hM2 := p.fourStep_cos_diff_bound hζ hR hθ1.1 hθ1_lt hsin
    (lt_of_le_of_lt (abs_add_le Φ1 θ1) (by rw [abs_of_pos hθ1.1]; linarith [abs_lt.mpr hΦ1]))
    (p.cos_theta2_eq hΦ1 hθ1 hψ1)
  have hsinζ_pos : 0 < Real.sin p.ζ := p.sin_ζ_pos
  have hsin_ζ_pos : 0 < p.r * Real.sin p.ζ := mul_pos p.hr hsinζ_pos
  have hd0_pos : 0 < p.r * Real.sin θ0 := mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2)
  have hd2_e : p.r * Real.sin θ2 = d2 := by
    dsimp only [d2]
    rw [show x2 = p.billiardMap (.large Φ1 θ1) from by rw [← hx1_is], hmap2, lemonDirCoord_small]
  have hd2_pos : 0 < d2 := hd2_e ▸ mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2)
  have hsimp : 2 * p.r * (2.8 * p.r ^ 2 / p.R) / (p.r * Real.sin p.ζ) =
      5.6 * p.r ^ 2 / (p.R * Real.sin p.ζ) := by
    field_simp [p.hr.ne', p.R_pos.ne', hsinζ_pos.ne']
    ring
  have hlt_83 : 5.6 * p.r ^ 2 / (p.R * Real.sin p.ζ) < 8.3 * p.r ^ 2 / (p.R * Real.sin p.ζ) :=
    div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos p.hr]) (mul_pos p.R_pos hsinζ_pos)
  have hd0_b : |d0 - p.r * Real.sin p.ζ| < 8.3 * p.r ^ 2 / (p.R * Real.sin p.ζ) := by
    have h := p.abs_sin_sub_lt_of_cos (θ := θ0) hsin_ζ_pos (by linarith [hd0_pos]) hM0
    rw [show d0 = p.r * Real.sin θ0 by dsimp only [d0, x0]; rw [lemonDirCoord_small]]
    rw [hsimp] at h
    exact lt_trans h hlt_83
  have hd2_b : |d2 - p.r * Real.sin p.ζ| < 8.3 * p.r ^ 2 / (p.R * Real.sin p.ζ) := by
    have h := p.abs_sin_sub_lt_of_cos (θ := θ2) hsin_ζ_pos (by linarith [hd2_pos]) hM2
    rw [← hd2_e]
    rw [hsimp] at h
    exact lt_trans h hlt_83
  -- Step 4: deduce the two-step flight-time excess bounds.
  have hb2 := p.flightTime_two_step_n1_zero hφ0 hθ0 hψ0 (by
    convert hψ1 using 2
    · simp only [hft0, hΦeq]
    · rw [hft0, hθeq])
  have hτ1_eq : p.flightTime (.large Φ1 θ1) = τ1 := by rw [← hx1_is]
  have hτ0_eq : p.flightTime (.small φ0 θ0) = τ0 := rfl
  have hd0_eq : p.r * Real.sin θ0 = d0 := by dsimp only [d0, x0]; rw [lemonDirCoord_small]
  refine ⟨hd1_lo, hd0_b, hd2_b, ?_, ?_⟩
  · have hpos : d0 + d2 < τ0 + τ1 := by
      rw [← hd0_eq, ← hd2_e, ← hτ0_eq, ← hτ1_eq]
      dsimp only [θ2, φ2]
      rw [← hft1, ← hΦeq, ← hθeq, ← hft0]
      exact hb2.2.1
    linarith only [hpos]
  · rw [← hd0_eq, ← hd2_e, ← hτ0_eq, ← hτ1_eq]
    dsimp only [θ2, φ2]
    rw [← hft1, ← hΦeq, ← hθeq, ← hft0]
    exact hb2.2.2.2.2 (by rwa [hft0, hθeq])

/-- Small-angle chord estimates for a zero-bounce cross-arc excursion ($n_1 = 0$) with small
reflection angle on $\Gamma_R$. -/
theorem LemonParams.smallAngleChordEstimates (p : LemonParams) {φ0 θ0 : ℝ}
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap (.small φ0 θ0)) ∈ p.smallComponentInt)
    (hsin : p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ0 θ0))) < 2 * p.r) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0; let x2 := p.billiardMap x1
    let τ0 := p.flightTime x0; let τ1 := p.flightTime x1
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    (1 / 2) * p.r * Real.sin p.ζ < d1 ∧
      |d0 - p.r * Real.sin p.ζ| < 8.3 * p.r ^ 2 / (p.R * Real.sin p.ζ) ∧
      |d2 - p.r * Real.sin p.ζ| < 8.3 * p.r ^ 2 / (p.R * Real.sin p.ζ) ∧
      0 < τ0 + τ1 - d0 - d2 ∧ τ0 + τ1 - d0 - d2 < 4 * p.r ^ 2 / p.R := by
  intro x0 x1 x2 τ0 τ1 d0 d1 d2
  rcases lt_trichotomy (lemonDirCoord x1) (Real.pi / 2) with hlt | heq | hgt
  · exact p.fourStep_bounds_of_lt hζ hR hx0 hx1 hx2 hsin hlt
  · exfalso
    have hs : p.R * Real.sin (lemonDirCoord x1) = p.R := by rw [heq, Real.sin_pi_div_two, mul_one]
    linarith [p.hr, hR, hsin, hs]
  · obtain ⟨hx0_sym, hx0', h1, hx1', _, h2, hx2'⟩ := p.symI_symJ_orbit_mem 0 hx0 hx1
      (fun k hk ↦ by rw [Nat.le_zero.mp hk]; simpa using hx1) (by simpa using hx2)
    have hb := p.fourStep_bounds_of_lt hζ hR hx0' hx1' (by simpa using hx2')
      (by rwa [h1, lemonDirCoord_symI_symJ, Real.sin_pi_sub])
      (by rw [h1, lemonDirCoord_symI_symJ]; linarith)
    dsimp only at hb
    rw [show p.billiardMap (p.billiardMap (LemonPhase.small (2 * Real.pi - φ0) (Real.pi - θ0))) =
        x2.symI.symJ by simpa using h2, h1,
      show LemonPhase.small (2 * Real.pi - φ0) (Real.pi - θ0) = x0.symI.symJ from hx0_sym,
      p.flightTime_symI_symJ, p.flightTime_symI_symJ] at hb
    simp only [lemonDirCoord_symI_symJ, Real.sin_pi_sub] at hb
    exact hb

/-- Algebraic sign criterion for entrywise negativity of `lemonMatrixDF4`:
positivity of `d0`, `d2`, and `τ0 + τ1 - d0 - d2`, together with
`τ0 + τ1 - (2 / 3) * (d0 + d2) < 2 * d1`. -/
theorem isNegMatrix2_lemonMatrixDF4_of_sum_lt {τ0 τ1 d0 d1 d2 : ℝ}
    (hd0_pos : 0 < d0) (hd2_pos : 0 < d2)
    (hdiff_pos : 0 < τ0 + τ1 - d0 - d2)
    (hsum_lt : τ0 + τ1 - (2 / 3) * (d0 + d2) < 2 * d1) :
    isNegMatrix2 (lemonMatrixDF4 τ0 τ1 d0 d1 d2) := by
  have h00 := two_mul_sub_d1_mul_sum_neg (A := τ0 - d0) (B := τ1 - 2 / 3 * d2) (d1 := d1)
    (by linarith) (by linarith)
  have h01 := two_mul_sub_d1_mul_sum_neg (A := τ0 - 2 / 3 * d0) (B := τ1 - 2 / 3 * d2) (d1 := d1)
    (by linarith) (by linarith)
  have h10 := two_mul_sub_d1_mul_sum_neg (A := τ0 - d0) (B := τ1 - d2) (d1 := d1)
    (by linarith) (by linarith)
  have h11 := two_mul_sub_d1_mul_sum_neg (A := τ0 - 2 / 3 * d0) (B := τ1 - d2) (d1 := d1)
    (by linarith) (by linarith)
  obtain ⟨e00, e01, e10, e11⟩ := lemonMatrixDF4_entries τ0 τ1 d0 d1 d2
  rw [isNegMatrix2_iff, e00, e01, e10, e11]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Entrywise negativity of `lemonMatrixDF4` from zero-bounce small-angle chord bounds. -/
theorem isNegMatrix2_lemonMatrixDF4_of_bounds {τ0 τ1 d0 d1 d2 r R sinζ : ℝ}
    (hr : 0 < r) (hsinζ_pos : 0 < sinζ) (_hsinζ_le : sinζ ≤ 1)
    (hR_bound : 147 * r / sinζ ^ 2 < R) (hd1_lo : (1 / 2) * r * sinζ < d1)
    (hd0_hi : d0 < r * sinζ + 8.3 * r ^ 2 / (R * sinζ))
    (hd2_hi : d2 < r * sinζ + 8.3 * r ^ 2 / (R * sinζ))
    (hdiff_pos : 0 < τ0 + τ1 - d0 - d2) (hdiff_lt : τ0 + τ1 - d0 - d2 < 4 * r ^ 2 / R)
    (hd0_pos : 0 < d0) (hd2_pos : 0 < d2) :
    isNegMatrix2 (lemonMatrixDF4 τ0 τ1 d0 d1 d2) := by
  have hR_pos : 0 < R := lt_trans (by positivity) hR_bound
  have h147 : 147 * r ^ 2 < r * R * sinζ ^ 2 := by
    have h := (div_lt_iff₀ (sq_pos_of_pos hsinζ_pos)).mp hR_bound
    nlinarith [mul_lt_mul_of_pos_left h hr]
  have hgap : 4 * r ^ 2 / R + 2 / 3 * (8.3 * r ^ 2 / (R * sinζ)) < 1 / 3 * r * sinζ := by
    have hmul : (4 * r ^ 2 / R + 2 / 3 * (8.3 * r ^ 2 / (R * sinζ))) * (3 * R * sinζ) <
        (1 / 3 * r * sinζ) * (3 * R * sinζ) := by
      rw [show (4 * r ^ 2 / R + 2 / 3 * (8.3 * r ^ 2 / (R * sinζ))) * (3 * R * sinζ) =
          12 * r ^ 2 * sinζ + 16.6 * r ^ 2 by field_simp [hR_pos.ne', hsinζ_pos.ne']; ring,
        show (1 / 3 * r * sinζ) * (3 * R * sinζ) = r * R * sinζ ^ 2 by ring]
      nlinarith [sq_pos_of_pos hr]
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  exact isNegMatrix2_lemonMatrixDF4_of_sum_lt hd0_pos hd2_pos hdiff_pos (by linarith)

/-- For a zero-bounce cross-arc excursion ($n_1 = 0$), small reflection angle on $\Gamma_R$ implies
entrywise negativity of `lemonMatrixDF4`. -/
theorem LemonParams.isNegMatrix2_lemonMatrixDF4_of_smallAngle (p : LemonParams) {φ0 θ0 : ℝ}
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    (hR_bound : 147 * p.r / Real.sin p.ζ ^ 2 < p.R)
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap (.small φ0 θ0)) ∈ p.smallComponentInt)
    (hsin : p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ0 θ0))) < 2 * p.r) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0; let x2 := p.billiardMap x1
    let τ0 := p.flightTime x0; let τ1 := p.flightTime x1
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    isNegMatrix2 (lemonMatrixDF4 τ0 τ1 d0 d1 d2) := by
  intro x0 x1 x2 τ0 τ1 d0 d1 d2
  obtain ⟨hd1_lo, hd0_b, hd2_b, hdiff_pos, hdiff_lt⟩ :=
    p.smallAngleChordEstimates hζ hR hx0 hx1 hx2 hsin
  have hx0_θ := ((p.mem_smallComponentInt_small φ0 θ0).mp hx0).2
  have hd0_pos : 0 < d0 := mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hx0_θ.1 hx0_θ.2)
  have hd2_pos : 0 < d2 := by
    obtain ⟨φ2, θ2, hx2_eq⟩ := p.exists_small_of_mem hx2
    have hm := (p.mem_smallComponentInt_small φ2 θ2).mp (hx2_eq ▸ hx2)
    dsimp only [d2, x2, x1, x0]
    rw [hx2_eq, lemonDirCoord_small]
    exact mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hm.2.1 hm.2.2)
  exact isNegMatrix2_lemonMatrixDF4_of_bounds p.hr p.sin_ζ_pos (Real.sin_le_one _) hR_bound
    hd1_lo (by linarith [(abs_lt.mp hd0_b).2]) (by linarith [(abs_lt.mp hd2_b).2])
    hdiff_pos hdiff_lt hd0_pos hd2_pos

/-! ### Multi-bounce small-angle chord estimates and matrix positivity -/

private lemma LemonParams.multiBounce_cos_diff_bounds (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    {θ1 α θ : ℝ} (hθ1_pos : 0 < θ1) (hθ1_lt : θ1 < p.ς) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hα : |α| < 2 * p.ς)
    (hcos : p.r * Real.cos θ = p.R * Real.cos θ1 - p.centerDist * Real.cos α) :
    θ < p.ζ ∧ p.r * Real.sin θ < p.r * Real.sin p.ζ ∧
      |p.r * Real.sin θ - p.r * Real.sin p.ζ| < 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) ∧
      0.9975 < p.r * Real.sin p.ζ / (p.r * Real.sin θ) ∧
      p.r * Real.sin p.ζ / (p.r * Real.sin θ) < 1.0026 := by
  obtain ⟨_, _, hς_ratio⟩ := p.zeta_trig_bounds hζ hR
  -- Step 1: deduce `θ < ζ` and `sin θ < sin ζ` from `cos θ > cos ζ`.
  have hdecomp : p.r * (Real.cos θ - Real.cos p.ζ) =
      p.R * (Real.cos θ1 - Real.cos p.ς) + p.centerDist * (1 - Real.cos α) := by
    rw [mul_sub, hcos, mul_sub, p.centerDist_def]
    ring
  have hcos_gt := Real.cos_lt_cos_of_nonneg_of_le_pi hθ1_pos.le
    (by linarith [p.ς_lt_pi_div_two, Real.pi_pos]) hθ1_lt
  have hcos_pos : 0 < p.r * (Real.cos θ - Real.cos p.ζ) := by
    have h1 := mul_pos p.R_pos (sub_pos.mpr hcos_gt)
    have h2 := mul_nonneg p.centerDist_pos.le (sub_nonneg.mpr (Real.cos_le_one α))
    linarith
  have hcos_lt_θ : Real.cos p.ζ < Real.cos θ := by nlinarith [p.hr]
  have hθ_lt_ζ : θ < p.ζ := by
    by_contra hge
    push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨p.hζ_pos.le, by linarith [p.hζ_lt, Real.pi_pos]⟩ ⟨hge.trans' p.hζ_pos.le, hθ.2.le⟩ hge
    linarith
  have hsin_lt_ζ : Real.sin θ < Real.sin p.ζ := Real.strictMonoOn_sin
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ_lt_ζ, p.hζ_lt]⟩
    ⟨by linarith [p.hζ_pos, Real.pi_pos], p.hζ_lt.le⟩ hθ_lt_ζ
  -- Step 2: quadratic Taylor upper bound on `r * (cos θ - cos ζ)`.
  have hsinζ_pos : 0 < Real.sin p.ζ := p.sin_ζ_pos
  have hς_b : p.ς < 1.00001 * (p.r / p.R * Real.sin p.ζ) := by
    have h1 : p.r / p.R * Real.sin p.ζ = Real.sin p.ς := by
      have hrς := p.r_sin_ζ_eq_R_sin_ς
      field_simp [p.R_pos.ne']
      linarith
    rwa [h1]
  have hcos_ub : p.r * (Real.cos θ - Real.cos p.ζ) <
      2.501 * (p.r ^ 2 / p.R) * Real.sin p.ζ ^ 2 := by
    have h1mcς : p.R * (1 - Real.cos p.ς) ≤ p.R * (p.ς ^ 2 / 2) := by
      have hcos_ς := Real.one_sub_sq_div_two_le_cos (x := p.ς)
      nlinarith [p.R_pos]
    have hα_sq : α ^ 2 < 4 * p.ς ^ 2 := by
      rw [← sq_abs α]
      exact (sq_lt_sq' (by linarith [abs_nonneg α]) hα).trans_eq (by ring)
    have h1mcα : p.centerDist * (1 - Real.cos α) ≤ p.R * (2 * p.ς ^ 2) := by
      have h1 : 1 - Real.cos α ≤ α ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
      have hc1 :=
        mul_le_mul_of_nonneg_right p.centerDist_lt_R.le (sub_nonneg.mpr (Real.cos_le_one α))
      have hc2 := mul_le_mul_of_nonneg_left (by linarith : 1 - Real.cos α ≤ 2 * p.ς ^ 2) p.R_pos.le
      linarith
    have hmul := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [p.ς_pos]) hς_b) p.R_pos
    rw [show p.R * (1.00001 * (p.r / p.R * Real.sin p.ζ)) ^ 2 =
        1.00001 ^ 2 * ((p.r ^ 2 / p.R) * Real.sin p.ζ ^ 2) by field_simp [p.R_pos.ne']] at hmul
    have hsq_pos : 0 < (p.r ^ 2 / p.R) * Real.sin p.ζ ^ 2 :=
      mul_pos (div_pos (sq_pos_of_pos p.hr) p.R_pos) (sq_pos_of_pos hsinζ_pos)
    have h2501 := mul_lt_mul_of_pos_right (by norm_num : (5 / 2 : ℝ) * 1.00001 ^ 2 < 2.501) hsq_pos
    have hθ1_le := mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one θ1] :
      Real.cos θ1 - Real.cos p.ς ≤ 1 - Real.cos p.ς) p.R_pos.le
    linarith only [hdecomp, h1mcς, h1mcα, hmul, h2501, hθ1_le]
  -- Step 3: bootstrap the lower bound on `r * sin θ` to sharpen the difference and ratio bounds.
  have habs_cos : |p.r * (Real.cos θ - Real.cos p.ζ)| <
      2.501 * (p.r ^ 2 / p.R) * Real.sin p.ζ ^ 2 := by rwa [abs_of_pos hcos_pos]
  have hs_pos := mul_pos p.hr hsinζ_pos
  have hd_pos := mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hrr : p.r / p.R < 1 / 1700 := (div_lt_iff₀ p.R_pos).mpr (by linarith)
  have hdiff1 := p.abs_sin_sub_lt_of_cos (θ := θ) hs_pos (by linarith) habs_cos
  rw [show 2 * p.r * (2.501 * (p.r ^ 2 / p.R) * Real.sin p.ζ ^ 2) / (p.r * Real.sin p.ζ) =
      5.002 * (p.r / p.R) * (p.r * Real.sin p.ζ) by
    field_simp [p.hr.ne', p.R_pos.ne', hsinζ_pos.ne']; ring] at hdiff1
  have hd_lo1 : 0.997 * (p.r * Real.sin p.ζ) < p.r * Real.sin θ := by
    have h003 := mul_lt_mul_of_pos_right (by linarith : 5.002 * (p.r / p.R) < 0.003) hs_pos
    linarith [(abs_lt.mp hdiff1).1]
  have hdiff2 := p.abs_sin_sub_lt_of_cos (θ := θ) (d_lo := 1.997 * (p.r * Real.sin p.ζ))
    (by positivity) (by linarith) habs_cos
  rw [show 2 * p.r * (2.501 * (p.r ^ 2 / p.R) * Real.sin p.ζ ^ 2) / (1.997 * (p.r * Real.sin p.ζ)) =
      (5.002 / 1.997) * ((p.r ^ 2 / p.R) * Real.sin p.ζ) by
    field_simp [p.hr.ne', p.R_pos.ne', hsinζ_pos.ne']; ring] at hdiff2
  have hsq_pos : 0 < (p.r ^ 2 / p.R) * Real.sin p.ζ :=
    mul_pos (div_pos (sq_pos_of_pos p.hr) p.R_pos) hsinζ_pos
  have hlt_17 : |p.r * Real.sin θ - p.r * Real.sin p.ζ| <
      17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) := by
    have h17_4 := mul_lt_mul_of_pos_right (by norm_num : (5.002 / 1.997 : ℝ) < 17 / 4) hsq_pos
    exact lt_trans hdiff2 (by
      linarith only [h17_4, show 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) =
        (17 / 4) * ((p.r ^ 2 / p.R) * Real.sin p.ζ) by ring])
  have hd_lo2 : 0.9975 * (p.r * Real.sin p.ζ) < p.r * Real.sin θ := by
    have h0025 := mul_lt_mul_of_pos_right (by linarith : (17 / 4) * (p.r / p.R) < 0.0025) hs_pos
    linarith [(abs_lt.mp hlt_17).1, show 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) =
      (17 / 4) * (p.r / p.R) * (p.r * Real.sin p.ζ) by ring]
  have hratio_lo : 0.9975 < p.r * Real.sin p.ζ / (p.r * Real.sin θ) := by
    have hone := (one_lt_div hd_pos).mpr (mul_lt_mul_of_pos_left hsin_lt_ζ p.hr)
    linarith
  exact ⟨hθ_lt_ζ, mul_lt_mul_of_pos_left hsin_lt_ζ p.hr, hlt_17, hratio_lo,
    (div_lt_iff₀ hd_pos).mpr (by nlinarith)⟩

private lemma LemonParams.sin_add_sub_zeta_bounds (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hς_lt : p.ς < 0.0002)
    {φ : ℝ} (hlo : p.ζ < φ) (hhi : φ < p.ζ + 2 * p.ς) :
    Real.sin p.ζ < Real.sin φ ∧ Real.sin φ - Real.sin p.ζ < 2 * p.ς := by
  have hζ_lt := lt_trans hζ arctan_one_third_lt_pi_div_eight
  have h1 := Real.strictMonoOn_sin ⟨by linarith [p.hζ_pos, Real.pi_pos], p.hζ_lt.le⟩
    ⟨by linarith [p.hζ_pos, hlo, Real.pi_pos], by linarith [hζ_lt, hς_lt, Real.pi_gt_d2]⟩ hlo
  have hid : Real.sin φ - Real.sin p.ζ =
      2 * Real.sin ((φ - p.ζ) / 2) * Real.cos ((φ + p.ζ) / 2) := by
    rw [show φ = (φ + p.ζ) / 2 + (φ - p.ζ) / 2 by ring,
      show p.ζ = (φ + p.ζ) / 2 - (φ - p.ζ) / 2 by ring, Real.sin_add, Real.sin_sub]
    ring_nf
  have hsn : 0 ≤ Real.sin ((φ - p.ζ) / 2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hς_lt, Real.pi_gt_d2])).le
  have hsle := Real.sin_le (by linarith : 0 ≤ (φ - p.ζ) / 2)
  have h2 : Real.sin φ - Real.sin p.ζ ≤ φ - p.ζ := by
    rw [hid]
    nlinarith [Real.cos_le_one ((φ + p.ζ) / 2)]
  exact ⟨h1, by linarith⟩

private lemma multiBounce_cos_ge {ς β : ℝ} (hβ : |β| < 2 * ς) :
    1 - 2 * ς ^ 2 ≤ Real.cos β := by
  have hsq : β ^ 2 < 4 * ς ^ 2 := by
    rw [← sq_abs β]
    exact (sq_lt_sq' (by linarith [abs_nonneg β]) hβ).trans_eq (by ring)
  linarith [Real.one_sub_sq_div_two_le_cos (x := β)]

private lemma LemonParams.multiBounce_sum_upper (p : LemonParams)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    {S diff : ℝ} (hdiff : diff < 2 * p.r * Real.sin p.ζ + 4 * p.r * p.ς)
    (hmul : (1 - 2 * p.ς ^ 2) * S ≤ diff) :
    S < 2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R := by
  obtain ⟨hsinζ, hς_lt, hς_ratio⟩ := p.zeta_trig_bounds hζ hR
  have hς_b : p.ς < 1.00001 * (p.r / p.R * Real.sin p.ζ) := by
    have h1 : p.r / p.R * Real.sin p.ζ = Real.sin p.ς := by
      have hrς := p.r_sin_ζ_eq_R_sin_ς
      field_simp [p.R_pos.ne']
      linarith
    linarith [hς_ratio]
  have hs_pos : 0 < p.r * Real.sin p.ζ := mul_pos p.hr p.sin_ζ_pos
  have h1m_pos : 0 < 1 - 2 * p.ς ^ 2 := by nlinarith only [hς_lt, p.ς_pos]
  have hς2_b : 2 * p.ς ^ 2 < 0.001 * (p.r / p.R) := by
    have hsq := mul_le_mul_of_nonneg_left (by linarith : p.ς ≤ 0.0002) p.ς_pos.le
    have hςp : p.ς < 1.00001 * (p.r / p.R) * (1 / 3) := by
      nlinarith only [hς_b, hsinζ, div_pos p.hr p.R_pos]
    nlinarith only [hsq, hςp, p.ς_pos]
  have hrr : p.r / p.R < 1 / 1700 := (div_lt_iff₀ p.R_pos).mpr (by linarith only [hR])
  have hpos_rhs : 0 < (p.r / p.R) * (p.r * Real.sin p.ζ) :=
    mul_pos (div_pos p.hr p.R_pos) hs_pos
  have h4rς : 4 * p.r * p.ς < 4.0001 * ((p.r / p.R) * (p.r * Real.sin p.ζ)) := by
    have hmul := mul_lt_mul_of_pos_left hς_b (mul_pos (by norm_num : (0 : ℝ) < 4) p.hr)
    have heq : 4 * p.r * (1.00001 * (p.r / p.R * Real.sin p.ζ)) =
        4.00004 * ((p.r / p.R) * (p.r * Real.sin p.ζ)) := by ring
    linarith only [hmul, heq, hpos_rhs]
  have hprod : 2 * p.ς ^ 2 * (2 + 8.1 * (p.r / p.R)) < 0.003 * (p.r / p.R) := by
    nlinarith only [hς2_b, hrr, div_pos p.hr p.R_pos]
  have hprod_s := mul_lt_mul_of_pos_right hprod hs_pos
  rw [mul_assoc] at hprod_s
  have hrhs_gt : 2 * p.r * Real.sin p.ζ + 4 * p.r * p.ς <
      (1 - 2 * p.ς ^ 2) * (2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R) := by
    have hid : (1 - 2 * p.ς ^ 2) * (2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R) =
        2 * p.r * Real.sin p.ζ + 8.1 * ((p.r / p.R) * (p.r * Real.sin p.ζ)) -
          2 * p.ς ^ 2 * (2 + 8.1 * (p.r / p.R)) * (p.r * Real.sin p.ζ) := by
      field_simp [p.R_pos.ne']
    rw [hid]
    linarith only [h4rς, hprod_s, hpos_rhs]
  exact lt_of_mul_lt_mul_left (lt_trans (lt_of_le_of_lt hmul hdiff) hrhs_gt) h1m_pos.le

private lemma LemonParams.multiBounce_bounds_of_lt (p : LemonParams) (n1 : ℕ) (hn1 : 1 ≤ n1)
    {φ0 θ0 : ℝ} (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hstay : ∀ k ≤ n1, p.billiardMap^[k] (p.billiardMap (.small φ0 θ0)) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap^[n1] (p.billiardMap (.small φ0 θ0))) ∈
      p.smallComponentInt)
    (hsin : p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ0 θ0))) < 2 * p.r)
    (hθ1_lt : lemonDirCoord (p.billiardMap (.small φ0 θ0)) < Real.pi / 2) :
    let x1 := p.billiardMap (.small φ0 θ0); let xy := p.billiardMap^[n1] x1
    let d0 := p.r * Real.sin (lemonDirCoord (.small φ0 θ0))
    let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord (p.billiardMap xy))
    let τ0 := p.flightTime (.small φ0 θ0); let τ1 := p.flightTime xy
    |d0 - p.r * Real.sin p.ζ| < 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) ∧
      |d2 - p.r * Real.sin p.ζ| < 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) ∧
      2 * p.r * Real.sin p.ζ < τ0 + τ1 + 2 * (n1 : ℝ) * d1 ∧
      τ0 + τ1 + 2 * (n1 : ℝ) * d1 <
        2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R ∧
      p.r * Real.sin p.ζ / ((n1 : ℝ) + 2) < d1 ∧
      d1 < (1 / (n1 : ℝ) + 8.1 * p.r / (2 * (n1 : ℝ) * p.R)) * (p.r * Real.sin p.ζ) ∧
      0.9975 < p.r * Real.sin p.ζ / d0 ∧ p.r * Real.sin p.ζ / d0 < 1.0026 ∧
      0.9975 < p.r * Real.sin p.ζ / d2 ∧ p.r * Real.sin p.ζ / d2 < 1.0026 := by
  intro x1 xy d0 d1 d2 τ0 τ1
  let x2 := p.billiardMap xy
  -- Step 1: establish non-wrapping along the `n1` large-arc bounces and `θ1 < ς`.
  obtain ⟨hφ0, hθ0, hψ0⟩ := p.small_pre_large hx0 hx1
  obtain ⟨hΦ1, hθ1, hmap1, _, _⟩ := p.billiardMap_small_eq_large hφ0 hθ0 hψ0
  set Φ1 := billiardCircleAngleLarge p.centerDist ((p.gammaSmall φ0).1 +
    p.exitTimeLarge (p.gammaSmall φ0) (billiardVel φ0 θ0) * (billiardVel φ0 θ0).1,
    (p.gammaSmall φ0).2 + p.exitTimeLarge (p.gammaSmall φ0) (billiardVel φ0 θ0) *
      (billiardVel φ0 θ0).2)
  set θ1 := Φ1 - (φ0 + θ0) + 2 * Real.pi
  have hx1_eq : x1 = .large Φ1 θ1 := hmap1
  have hθ1_eq : lemonDirCoord x1 = θ1 := by rw [hx1_eq, lemonDirCoord_large]
  rw [hθ1_eq] at hθ1_lt hsin
  obtain ⟨_, hς_lt, _⟩ := p.zeta_trig_bounds hζ hR
  obtain ⟨hθ1_small, _⟩ := p.small_theta1_bounds hR hθ1.1 hθ1_lt hsin
  have hnowrap : ∀ k ≤ n1, p.billiardMap^[k] x1 = .large (Φ1 + 2 * (k : ℝ) * θ1) θ1 ∧
      Φ1 + 2 * (k : ℝ) * θ1 ∈ Set.Ioo (-p.ς) p.ς := by
    intro k
    induction k with
    | zero => intro _; simpa [hx1_eq] using hΦ1
    | succ k ih =>
      intro hk
      obtain ⟨hkeq, hk_mem⟩ := ih (Nat.le_of_succ_le hk)
      have hmk1 := hstay (k + 1) hk
      rw [Function.iterate_succ_apply', hkeq] at hmk1
      rcases p.large_next_cases (hkeq ▸ hstay k (Nat.le_of_succ_le hk)) hmk1 with h1 | h2
      · refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply', hkeq,
            (p.billiardMap_large_shear ⟨hθ1.1.le, hθ1.2.le⟩ h1).1]
          congr 1; push_cast; ring
        · rw [show Φ1 + 2 * ((k + 1 : ℕ) : ℝ) * θ1 = Φ1 + 2 * (k : ℝ) * θ1 + 2 * θ1 by
            push_cast; ring]
          exact h1
      · exfalso
        have hlt_neg : Φ1 + 2 * (k : ℝ) * θ1 + 2 * θ1 - 2 * Real.pi < -p.ς := by
          linarith only [hk_mem.2, hς_lt, hθ1_small, Real.pi_gt_d2]
        linarith only [h2.1, hlt_neg]
  obtain ⟨hxy_eq, hΦy_mem⟩ := hnowrap n1 le_rfl
  set Φy := Φ1 + 2 * (n1 : ℝ) * θ1
  have hψ_in := p.large_im_small (hx1_eq ▸ hx1) hx0 hx1_eq
  obtain ⟨_, _, hψy⟩ := p.large_pre_small (hxy_eq ▸ hstay n1 le_rfl) (hxy_eq ▸ hx2)
  have hθ1_lo : p.ς / ((n1 : ℝ) + 2) < θ1 :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (n1 : ℝ) + 2)).mpr
      (by linarith only [hψ_in.2, hψy.1])
  have hθ1_lt_ς : θ1 < p.ς := by
    have hn_pos : (0 : ℝ) < n1 := by exact_mod_cast hn1
    have hn_ge : (1 : ℝ) ≤ n1 := by exact_mod_cast hn1
    exact lt_of_lt_of_le ((lt_div_iff₀ hn_pos).mpr (by linarith only [hΦ1.1, hΦy_mem.2]))
      (div_le_self p.ς_pos.le hn_ge)
  -- Step 2: bound `d0` and `d2` relative to `r * sin ζ`.
  obtain ⟨hφ2_mem, hθ2_mem, hmap2, _, _⟩ := p.billiardMap_large_eq_small hΦy_mem hθ1 hψy
  set φ2 := billiardCircleAngleSmall ((p.gammaLarge Φy).1 +
    p.exitTimeSmall (p.gammaLarge Φy) (billiardVel Φy θ1) * (billiardVel Φy θ1).1,
    (p.gammaLarge Φy).2 + p.exitTimeSmall (p.gammaLarge Φy) (billiardVel Φy θ1) *
      (billiardVel Φy θ1).2)
  set θ2 := φ2 - (Φy + θ1)
  have hx2_eq : x2 = .small φ2 θ2 := by dsimp only [x2, xy]; rw [hxy_eq]; exact hmap2
  have hb0 := p.multiBounce_cos_diff_bounds hζ hR hθ1.1 hθ1_lt_ς hθ0 (lt_of_le_of_lt (abs_sub θ1 Φ1)
    (by rw [abs_of_pos hθ1.1]; linarith only [abs_lt.mpr hΦ1, hθ1_lt_ς]))
    (p.cos_theta0_eq hφ0 hθ0 hψ0)
  have hb2 := p.multiBounce_cos_diff_bounds hζ hR hθ1.1 hθ1_lt_ς hθ2_mem
    (lt_of_le_of_lt (abs_add_le Φy θ1)
      (by rw [abs_of_pos hθ1.1]; linarith only [abs_lt.mpr hΦy_mem, hθ1_lt_ς]))
    (p.cos_theta2_eq hΦy_mem hθ1 hψy)
  have hd0_eq : p.r * Real.sin θ0 = d0 := by dsimp only [d0]; rw [lemonDirCoord_small]
  have hd2_eq : p.r * Real.sin θ2 = d2 := by
    dsimp only [d2]
    rw [show p.billiardMap xy = .small φ2 θ2 from hx2_eq, lemonDirCoord_small]
  -- Step 3: apply `horizontal_projection_eq` to bound `τ0 + τ1 + 2 * n1 * d1` and `d1`.
  have hproj := p.horizontal_projection_eq n1 hx0 hx1 hstay hx2
  dsimp only at hproj
  have hxy_l : p.billiardMap^[n1] (.large Φ1 θ1) = .large Φy θ1 := by rw [← hmap1]; exact hxy_eq
  rw [hmap1, hxy_l, hmap2, lemonAngCoord_large, lemonDirCoord_large,
    lemonAngCoord_large, lemonAngCoord_small] at hproj
  have hτ0_eq : p.flightTime (.small φ0 θ0) = τ0 := rfl
  have hτ1_eq : p.flightTime (.large Φy θ1) = τ1 := by dsimp only [τ1, xy]; rw [hxy_eq]
  rw [hτ0_eq, hτ1_eq] at hproj
  have hsf2 := p.sin_add_sub_zeta_bounds hζ hς_lt hφ2_mem.1
    (by linarith only [hΦy_mem.2, hθ1_lt_ς, hb2.1, show φ2 = Φy + θ1 + θ2 by dsimp only [θ2]; ring])
  have hsf0 := p.sin_add_sub_zeta_bounds hζ hς_lt (φ := 2 * Real.pi - φ0)
    (by linarith only [hφ0.2])
    (by rw [show 2 * Real.pi - φ0 = θ0 + θ1 - Φ1 by dsimp only [θ1]; ring]
        linarith only [hΦ1.1, hθ1_lt_ς, hb0.1])
  have hs_diff : Real.sin φ2 - Real.sin φ0 = Real.sin φ2 + Real.sin (2 * Real.pi - φ0) := by
    rw [Real.sin_two_pi_sub]
    ring
  have hr_diff_lo : 2 * p.r * Real.sin p.ζ < p.r * (Real.sin φ2 - Real.sin φ0) := by
    rw [hs_diff]
    nlinarith only [p.hr, hsf2.1, hsf0.1]
  have hr_diff_hi : p.r * (Real.sin φ2 - Real.sin φ0) < 2 * p.r * Real.sin p.ζ + 4 * p.r * p.ς := by
    rw [hs_diff]
    nlinarith only [p.hr, hsf2.2, hsf0.2]
  have hd1_eq : p.R * Real.sin θ1 = d1 := by dsimp only [d1]; rw [hθ1_eq]
  have hτ0_pos : 0 < τ0 := (p.flightTime_small_to_large_bounds hφ0 hθ0 hψ0).1
  have hτ1_pos : 0 < τ1 := hτ1_eq ▸ (p.flightTime_large_to_small_bounds hΦy_mem hθ1 hψy).1
  have hd1_pos : 0 < d1 := hd1_eq ▸ mul_pos p.R_pos (Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2)
  have hc0_le := Real.cos_le_one (θ1 - Φ1)
  have hc2_le := Real.cos_le_one (Φy + θ1)
  have hS_lo : 2 * p.r * Real.sin p.ζ < τ0 + τ1 + 2 * (n1 : ℝ) * d1 := by
    have hsum_le : ∑ k ∈ Finset.range n1, 2 * (p.R * Real.sin θ1) *
        Real.cos (Φ1 + (2 * (k : ℝ) + 1) * θ1) ≤ ∑ _k ∈ Finset.range n1, (2 * d1) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [hd1_eq]
        nlinarith only [Real.cos_le_one (Φ1 + (2 * (k : ℝ) + 1) * θ1), hd1_pos]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    nlinarith only [hc0_le, hc2_le, hτ0_pos, hτ1_pos, hproj, hsum_le, hr_diff_lo]
  have hS_hi : τ0 + τ1 + 2 * (n1 : ℝ) * d1 <
      2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R := by
    have hc0 := multiBounce_cos_ge (ς := p.ς) (lt_of_le_of_lt (abs_sub θ1 Φ1)
      (by rw [abs_of_pos hθ1.1]; linarith only [abs_lt.mpr hΦ1, hθ1_lt_ς]))
    have hc2 := multiBounce_cos_ge (ς := p.ς) (lt_of_le_of_lt (abs_add_le Φy θ1)
      (by rw [abs_of_pos hθ1.1]; linarith only [abs_lt.mpr hΦy_mem, hθ1_lt_ς]))
    have hsum_ge : (1 - 2 * p.ς ^ 2) * (2 * (n1 : ℝ) * d1) ≤ ∑ k ∈ Finset.range n1,
        2 * (p.R * Real.sin θ1) * Real.cos (Φ1 + (2 * (k : ℝ) + 1) * θ1) := by
      have h1 : ∑ _k ∈ Finset.range n1, (1 - 2 * p.ς ^ 2) * (2 * d1) =
          (1 - 2 * p.ς ^ 2) * (2 * (n1 : ℝ) * d1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [← h1]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := (hnowrap k (Nat.le_of_lt (Finset.mem_range.mp hk))).2
      have hck := multiBounce_cos_ge (ς := p.ς) (lt_of_le_of_lt
        (abs_add_le (Φ1 + 2 * (k : ℝ) * θ1) θ1)
        (by rw [abs_of_pos hθ1.1]; linarith only [abs_lt.mpr hk_mem, hθ1_lt_ς]))
      rw [show Φ1 + 2 * (k : ℝ) * θ1 + θ1 = Φ1 + (2 * (k : ℝ) + 1) * θ1 by ring] at hck
      rw [hd1_eq]
      nlinarith only [hd1_pos, hck]
    have hmul_lo : (1 - 2 * p.ς ^ 2) * (τ0 + τ1 + 2 * (n1 : ℝ) * d1) ≤
        p.r * (Real.sin φ2 - Real.sin φ0) := by
      rw [hproj]
      nlinarith only [hτ0_pos, hτ1_pos, hc0, hc2, hsum_ge]
    exact p.multiBounce_sum_upper hζ hR hr_diff_hi hmul_lo
  -- Step 4: deduce the two-sided bounds on `d1`.
  have hd1_lo : p.r * Real.sin p.ζ / ((n1 : ℝ) + 2) < d1 := by
    have hy_pos : 0 < p.ς / ((n1 : ℝ) + 2) := div_pos p.ς_pos (by positivity)
    have hmy : ((n1 + 2 : ℕ) : ℝ) * (p.ς / ((n1 : ℝ) + 2)) < Real.pi := by
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)]
      linarith only [p.ς_lt_pi_div_two, Real.pi_pos]
    have hsin_lt := sin_nat_mul_lt (m := n1 + 2) (by omega) hy_pos hmy
    push_cast at hsin_lt
    rw [mul_div_cancel₀ _ (by positivity)] at hsin_lt
    have hn_ge1 : (1 : ℝ) ≤ (n1 : ℝ) + 2 := by exact_mod_cast (by omega : 1 ≤ n1 + 2)
    have hς_div : p.ς / ((n1 : ℝ) + 2) ≤ p.ς := div_le_self p.ς_pos.le hn_ge1
    have hsin_mono := Real.strictMonoOn_sin
      ⟨by linarith only [hy_pos, Real.pi_pos], by linarith only [p.ς_lt_pi_div_two, hς_div]⟩
      ⟨by linarith only [hθ1.1, Real.pi_pos], hθ1_lt.le⟩ hθ1_lo
    have hrς := p.r_sin_ζ_eq_R_sin_ς
    rw [← hd1_eq, div_lt_iff₀ (by positivity)]
    have h1 := lt_trans hsin_lt
      (mul_lt_mul_of_pos_left hsin_mono (by positivity : (0 : ℝ) < (n1 : ℝ) + 2))
    have h2 := mul_lt_mul_of_pos_left h1 p.R_pos
    rw [← hrς, show p.R * (((n1 : ℝ) + 2) * Real.sin θ1) =
      p.R * Real.sin θ1 * ((n1 : ℝ) + 2) by ring] at h2
    exact h2
  have hd1_hi : d1 < (1 / (n1 : ℝ) + 8.1 * p.r / (2 * (n1 : ℝ) * p.R)) * (p.r * Real.sin p.ζ) := by
    have hn_pos : (0 : ℝ) < n1 := by exact_mod_cast hn1
    have hdiv := (lt_div_iff₀ (mul_pos two_pos hn_pos)).mpr
      (by linarith only [hS_hi, hτ0_pos, hτ1_pos] : d1 * (2 * (n1 : ℝ)) <
        2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R)
    rwa [show (2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R) / (2 * (n1 : ℝ)) =
      (1 / (n1 : ℝ) + 8.1 * p.r / (2 * (n1 : ℝ) * p.R)) * (p.r * Real.sin p.ζ) by
      field_simp [hn_pos.ne', p.R_pos.ne']] at hdiv
  refine ⟨hd0_eq ▸ hb0.2.2.1, hd2_eq ▸ hb2.2.2.1, hS_lo, hS_hi, hd1_lo, hd1_hi,
    hd0_eq ▸ hb0.2.2.2.1, hd0_eq ▸ hb0.2.2.2.2, hd2_eq ▸ hb2.2.2.2.1, hd2_eq ▸ hb2.2.2.2.2⟩

/-- Small-angle chord estimates for a multi-bounce excursion ($n_1 \ge 1$) with small reflection
angle on $\Gamma_R$. -/
theorem LemonParams.smallAngleChordEstimates_multiBounce (p : LemonParams) (n1 : ℕ) (hn1 : 1 ≤ n1)
    {φ0 θ0 : ℝ} (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R)
    (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hstay : ∀ k ≤ n1, p.billiardMap^[k] (p.billiardMap (.small φ0 θ0)) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap^[n1] (p.billiardMap (.small φ0 θ0))) ∈
      p.smallComponentInt)
    (hsin : p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ0 θ0))) < 2 * p.r) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0
    let xy := p.billiardMap^[n1] x1; let x2 := p.billiardMap xy
    let τ0 := p.flightTime x0; let τ1 := p.flightTime xy
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    |d0 - p.r * Real.sin p.ζ| < 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) ∧
      |d2 - p.r * Real.sin p.ζ| < 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) ∧
      2 * p.r * Real.sin p.ζ < τ0 + τ1 + 2 * (n1 : ℝ) * d1 ∧
      τ0 + τ1 + 2 * (n1 : ℝ) * d1 <
        2 * p.r * Real.sin p.ζ + 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R ∧
      p.r * Real.sin p.ζ / ((n1 : ℝ) + 2) < d1 ∧
      d1 < (1 / (n1 : ℝ) + 8.1 * p.r / (2 * (n1 : ℝ) * p.R)) * (p.r * Real.sin p.ζ) ∧
      0.9975 < p.r * Real.sin p.ζ / d0 ∧ p.r * Real.sin p.ζ / d0 < 1.0026 ∧
      0.9975 < p.r * Real.sin p.ζ / d2 ∧ p.r * Real.sin p.ζ / d2 < 1.0026 := by
  intro x0 x1 xy x2 τ0 τ1 d0 d1 d2
  rcases lt_trichotomy (lemonDirCoord x1) (Real.pi / 2) with hlt | heq | hgt
  · exact p.multiBounce_bounds_of_lt n1 hn1 hζ hR hx0 hx1 hstay hx2 hsin hlt
  · exfalso
    have hs : p.R * Real.sin (lemonDirCoord x1) = p.R := by rw [heq, Real.sin_pi_div_two, mul_one]
    linarith [p.hr, hR, hsin, hs]
  · obtain ⟨hx0_sym, hx0', h1, hx1', hstay', hx2_eq, hx2'⟩ :=
      p.symI_symJ_orbit_mem n1 hx0 hx1 hstay hx2
    have hb := p.multiBounce_bounds_of_lt n1 hn1 hζ hR hx0' hx1' (fun k hk ↦ (hstay' k hk).2) hx2'
      (by rwa [h1, lemonDirCoord_symI_symJ, Real.sin_pi_sub])
      (by rw [h1, lemonDirCoord_symI_symJ]; linarith)
    dsimp only at hb
    rw [hx2_eq, (hstay' n1 le_rfl).1, h1,
      show LemonPhase.small (2 * Real.pi - φ0) (Real.pi - θ0) = x0.symI.symJ from hx0_sym,
      p.flightTime_symI_symJ, p.flightTime_symI_symJ] at hb
    simp only [lemonDirCoord_symI_symJ, Real.sin_pi_sub] at hb
    exact hb

private lemma multiBounce_entry_pos {n1 : ℕ} (hn1 : 1 ≤ n1) {s d1 α0 α2 τ0 τ1 : ℝ}
    (hs : 0 < s) (hα0 : 0.665 * s ≤ α0) (hα2 : 0.665 * s ≤ α2)
    (hτ0_pos : 0 < τ0) (hτ0_lt : τ0 < 2 * d1) (hτ1_pos : 0 < τ1) (hτ1_lt : τ1 < 2 * d1)
    (hS_hi : τ0 + τ1 + 2 * (n1 : ℝ) * d1 < 2.005 * s) (hd1_lo : s / ((n1 : ℝ) + 2) < d1) :
    0 < (2 * (n1 : ℝ) + 2) * (α0 + d1 - τ0) * (α2 + d1 - τ1) -
      d1 * ((α0 + d1 - τ0) + (α2 + d1 - τ1)) := by
  -- Step 1: rescale by `s` with `t = d1 / s`, `x' = (α0 + d1 - τ0) / s`, `y' = (α2 + d1 - τ1) / s`.
  set t := d1 / s
  set x' := (α0 + d1 - τ0) / s
  set y' := (α2 + d1 - τ1) / s
  set u0 := τ0 / s
  set u1 := τ1 / s
  have hu0_pos : 0 < u0 := div_pos hτ0_pos hs
  have hu1_pos : 0 < u1 := div_pos hτ1_pos hs
  have hu0_lt : u0 < 2 * t := ((div_lt_div_iff_of_pos_right hs).mpr hτ0_lt).trans_eq (by ring)
  have hu1_lt : u1 < 2 * t := ((div_lt_div_iff_of_pos_right hs).mpr hτ1_lt).trans_eq (by ring)
  have hS_u : u0 + u1 + 2 * (n1 : ℝ) * t < 2.005 := by
    have hS_div := (div_lt_iff₀ hs).mpr hS_hi
    linarith [show (τ0 + τ1 + 2 * (n1 : ℝ) * d1) / s = u0 + u1 + 2 * (n1 : ℝ) * t by
      dsimp only [t, u0, u1]; field_simp [hs.ne']]
  have ht_lo : 1 / ((n1 : ℝ) + 2) < t := by
    have hd1_mul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n1 : ℝ) + 2)).mp hd1_lo
    dsimp only [t]
    rw [div_lt_div_iff₀ (by positivity) hs]
    nlinarith only [hd1_mul]
  have hx_eq : x' = α0 / s + t - u0 := by dsimp only [x', t, u0]; field_simp [hs.ne']
  have hy_eq : y' = α2 / s + t - u1 := by dsimp only [y', t, u1]; field_simp [hs.ne']
  have ha0 : 0.665 ≤ α0 / s := (le_div_iff₀ hs).mpr hα0
  have ha2 : 0.665 ≤ α2 / s := (le_div_iff₀ hs).mpr hα2
  have hx_lo1 : 0.665 - t < x' := by linarith
  have hy_lo1 : 0.665 - t < y' := by linarith
  have hx_lo2 : (2 * (n1 : ℝ) + 1) * t - 1.34 < x' := by linarith
  have hy_lo2 : (2 * (n1 : ℝ) + 1) * t - 1.34 < y' := by linarith
  have hxy_lo : (2 * (n1 : ℝ) + 2) * t - 0.675 < x' + y' := by linarith
  have hred : ∀ m : ℝ, x' ≥ m → y' ≥ m → (2 * (n1 : ℝ) + 2) * m - t > 0 →
      ((2 * (n1 : ℝ) + 2) * m - t) * (((2 * (n1 : ℝ) + 2) * t - 0.675) - m) - t * m > 0 →
      0 < (2 * (n1 : ℝ) + 2) * x' * y' - t * (x' + y') := fun m hxm hym hkm hmain ↦ by
    have hid : (2 * (n1 : ℝ) + 2) * x' * y' - t * (x' + y') =
        ((2 * (n1 : ℝ) + 2) * m - t) * (x' + y' - m) - t * m +
          (2 * (n1 : ℝ) + 2) * (x' - m) * (y' - m) := by ring
    have hquad : 0 ≤ (2 * (n1 : ℝ) + 2) * (x' - m) * (y' - m) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    nlinarith only [hid, hquad, hkm, hmain, hxy_lo]
  have hscaled : 0 < (2 * (n1 : ℝ) + 2) * x' * y' - t * (x' + y') →
      0 < (2 * (n1 : ℝ) + 2) * (α0 + d1 - τ0) * (α2 + d1 - τ1) -
        d1 * ((α0 + d1 - τ0) + (α2 + d1 - τ1)) := fun h ↦ by
    rw [show (2 * (n1 : ℝ) + 2) * (α0 + d1 - τ0) * (α2 + d1 - τ1) -
        d1 * ((α0 + d1 - τ0) + (α2 + d1 - τ1)) =
        s ^ 2 * ((2 * (n1 : ℝ) + 2) * x' * y' - t * (x' + y')) by
      dsimp only [x', y', t]; field_simp [hs.ne']]
    exact mul_pos (sq_pos_of_pos hs) h
  apply hscaled
  -- Step 2: check positivity in the cases `n1 = 1`, `n1 = 2`, and `n1 ≥ 3`.
  rcases Nat.lt_trichotomy n1 2 with hlt2 | heq2 | hgt2
  · have hn1_eq : n1 = 1 := by omega
    subst hn1_eq
    have _ht_lt : t < 1.0025 := by push_cast at hS_u; linarith
    have _ht_13 : 1 / 3 < t := by push_cast at ht_lo; linarith
    rcases le_or_gt t 0.50125 with hle | hgt
    · refine hred (0.665 - t) hx_lo1.le hy_lo1.le (by push_cast; linarith) ?_
      have hmul := mul_nonneg (show 0 ≤ t - 1 / 3 by linarith) (show 0 ≤ 0.50125 - t by linarith)
      push_cast
      nlinarith only [hmul, hle]
    · refine hred (3 * t - 1.34) (by push_cast at hx_lo2; linarith)
        (by push_cast at hy_lo2; linarith) (by push_cast; linarith)
          (by push_cast; nlinarith only [hgt])
  · subst heq2
    have _ht_lt : t < 0.50125 := by push_cast at hS_u; linarith
    have ht_14 : 1 / 4 < t := by push_cast at ht_lo; linarith
    refine hred (0.665 - t) hx_lo1.le hy_lo1.le (by push_cast; linarith) ?_
    have hmul := mul_nonneg (show 0 ≤ t - 1 / 4 by linarith) (show 0 ≤ 0.50125 - t by linarith)
    push_cast
    nlinarith only [hmul, ht_14]
  · have hn3 : (3 : ℝ) ≤ n1 := by exact_mod_cast (by omega : 3 ≤ n1)
    have hnt_lt : (n1 : ℝ) * t < 1.0025 := by linarith
    have hd1_pos : 0 < d1 := lt_trans (div_pos hs (by positivity)) hd1_lo
    have ht_pos : 0 < t := div_pos hd1_pos hs
    have ht_lt : t < 0.3342 := by nlinarith only [hn3, hnt_lt, ht_pos]
    have hnt_lo : 1 < ((n1 : ℝ) + 2) * t := by
      linarith [(div_lt_iff₀ (show (0 : ℝ) < (n1 : ℝ) + 2 by positivity)).mp ht_lo]
    have hkm_lo : 2.31 < (2 * (n1 : ℝ) + 2) * (0.665 - t) - t := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ 2 * (n1 : ℝ) + 2)
        (by linarith : 0 ≤ 0.665 - t)
      linarith only [hmul, ht_lt]
    have hSm_lo : 0.325 < ((2 * (n1 : ℝ) + 2) * t - 0.675) - (0.665 - t) := by linarith
    refine hred (0.665 - t) hx_lo1.le hy_lo1.le (by linarith) ?_
    have h1 : 2.31 * 0.325 < ((2 * (n1 : ℝ) + 2) * (0.665 - t) - t) *
        (((2 * (n1 : ℝ) + 2) * t - 0.675) - (0.665 - t)) := by nlinarith only [hkm_lo, hSm_lo]
    have h2 : t * (0.665 - t) < 0.3342 * 0.665 := by
      nlinarith only [ht_pos, ht_lt, show 0 < 0.665 - t by linarith]
    linarith

/-- Entrywise positivity of `lemonMultiBounceMatrix` from multi-bounce geometric chord bounds. -/
theorem isPosMatrix2_lemonMultiBounceMatrix_of_bounds {n1 : ℕ} (hn1 : 1 ≤ n1)
    {s d0 d1 d2 τ0 τ1 : ℝ} (hs : 0 < s) (hd0 : 0.9975 * s < d0) (hd2 : 0.9975 * s < d2)
    (hτ0_pos : 0 < τ0) (hτ0_lt : τ0 < 2 * d1) (hτ1_pos : 0 < τ1) (hτ1_lt : τ1 < 2 * d1)
    (hS_hi : τ0 + τ1 + 2 * (n1 : ℝ) * d1 < 2.005 * s) (hd1_lo : s / ((n1 : ℝ) + 2) < d1) :
    isPosMatrix2 (lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2) := by
  have ha0 : 0.665 * s ≤ d0 := by linarith
  have ha0' : 0.665 * s ≤ 2 / 3 * d0 := by linarith
  have ha2 : 0.665 * s ≤ d2 := by linarith
  have ha2' : 0.665 * s ≤ 2 / 3 * d2 := by linarith
  obtain ⟨e00, e01, e10, e11⟩ := lemonMultiBounceMatrix_entries n1 τ0 τ1 d0 d1 d2
  rw [isPosMatrix2_iff, e00, e01, e10, e11]
  refine ⟨mul_pos (by norm_num) (multiBounce_entry_pos hn1 hs ha0 ha2' hτ0_pos hτ0_lt hτ1_pos
      hτ1_lt hS_hi hd1_lo),
    mul_pos (by norm_num) (multiBounce_entry_pos hn1 hs ha0' ha2' hτ0_pos hτ0_lt hτ1_pos hτ1_lt
      hS_hi hd1_lo),
    multiBounce_entry_pos hn1 hs ha0 ha2 hτ0_pos hτ0_lt hτ1_pos hτ1_lt hS_hi hd1_lo,
    mul_pos (by norm_num) (multiBounce_entry_pos hn1 hs ha0' ha2 hτ0_pos hτ0_lt hτ1_pos hτ1_lt
      hS_hi hd1_lo)⟩

/-- For a multi-bounce excursion ($n_1 \ge 1$), small reflection angle on $\Gamma_R$ implies
entrywise positivity of `lemonMultiBounceMatrix`. -/
theorem LemonParams.isPosMatrix2_lemonMultiBounceMatrix_of_smallAngle (p : LemonParams)
    (n1 : ℕ) (hn1 : 1 ≤ n1) {φ0 θ0 : ℝ} (hζ : p.ζ < Real.arctan (1 / 3))
    (hR : 1700 * p.r < p.R) (hx0 : LemonPhase.small φ0 θ0 ∈ p.smallComponentInt)
    (hx1 : p.billiardMap (.small φ0 θ0) ∈ p.largeComponentInt)
    (hstay : ∀ k ≤ n1, p.billiardMap^[k] (p.billiardMap (.small φ0 θ0)) ∈ p.largeComponentInt)
    (hx2 : p.billiardMap (p.billiardMap^[n1] (p.billiardMap (.small φ0 θ0))) ∈
      p.smallComponentInt)
    (hsin : p.R * Real.sin (lemonDirCoord (p.billiardMap (.small φ0 θ0))) < 2 * p.r) :
    let x0 := LemonPhase.small φ0 θ0; let x1 := p.billiardMap x0
    let xy := p.billiardMap^[n1] x1; let x2 := p.billiardMap xy
    let τ0 := p.flightTime x0; let τ1 := p.flightTime xy
    let d0 := p.r * Real.sin (lemonDirCoord x0); let d1 := p.R * Real.sin (lemonDirCoord x1)
    let d2 := p.r * Real.sin (lemonDirCoord x2)
    isPosMatrix2 (lemonMultiBounceMatrix n1 τ0 τ1 d0 d1 d2) := by
  intro x0 x1 xy x2 τ0 τ1 d0 d1 d2
  obtain ⟨hd0_b, hd2_b, _, hS_hi, hd1_lo, _, _⟩ :=
    p.smallAngleChordEstimates_multiBounce n1 hn1 hζ hR hx0 hx1 hstay hx2 hsin
  obtain ⟨hφ0, hθ0, hψ0⟩ := p.small_pre_large hx0 hx1
  obtain ⟨_, _, hmap1, _, _⟩ := p.billiardMap_small_eq_large hφ0 hθ0 hψ0
  obtain ⟨Φy, θy, hxy_eq⟩ := p.exists_large_of_mem (hstay n1 le_rfl)
  have hθy_eq : θy = lemonDirCoord x1 := by
    have hdir := p.dirCoord_iterate_large n1 hstay n1 le_rfl
    rwa [hxy_eq, lemonDirCoord_large] at hdir
  obtain ⟨hΦy, hθy, hψy⟩ := p.large_pre_small (hxy_eq ▸ hstay n1 le_rfl) (hxy_eq ▸ hx2)
  have hb0 := p.flightTime_small_to_large_bounds hφ0 hθ0 hψ0
  have hb1 := p.flightTime_large_to_small_bounds hΦy hθy hψy
  have hd1_eq0 : p.R * Real.sin (billiardCircleAngleLarge p.centerDist ((p.gammaSmall φ0).1 +
      p.flightTime (.small φ0 θ0) * (billiardVel φ0 θ0).1, (p.gammaSmall φ0).2 +
      p.flightTime (.small φ0 θ0) * (billiardVel φ0 θ0).2) - (φ0 + θ0) + 2 * Real.pi) = d1 := by
    dsimp only [d1, x1, x0]
    rw [hmap1, (p.billiardMap_small_eq_large hφ0 hθ0 hψ0).2.2.2.1, lemonDirCoord_large]
  have hs_pos : 0 < p.r * Real.sin p.ζ := mul_pos p.hr p.sin_ζ_pos
  have hrr : p.r / p.R < 1 / 1700 := (div_lt_iff₀ p.R_pos).mpr (by linarith)
  have h17 : 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) < 0.0025 * (p.r * Real.sin p.ζ) := by
    nlinarith [hs_pos, hrr, show 17 * p.r ^ 2 * Real.sin p.ζ / (4 * p.R) =
      (17 / 4) * (p.r / p.R) * (p.r * Real.sin p.ζ) by ring]
  have h81 : 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R < 0.005 * (p.r * Real.sin p.ζ) := by
    nlinarith [hs_pos, hrr, show 8.1 * p.r ^ 2 * Real.sin p.ζ / p.R =
      8.1 * (p.r / p.R) * (p.r * Real.sin p.ζ) by ring]
  exact isPosMatrix2_lemonMultiBounceMatrix_of_bounds hn1 hs_pos
    (by linarith [(abs_lt.mp hd0_b).1]) (by linarith [(abs_lt.mp hd2_b).1])
    hb0.1 (by rw [← hd1_eq0]; exact hb0.2.2.1)
    (by rw [show τ1 = p.flightTime (.large Φy θy) by rw [← hxy_eq]]; exact hb1.1)
    (by rw [show τ1 = p.flightTime (.large Φy θy) by rw [← hxy_eq], show d1 = p.R * Real.sin θy by
      dsimp only [d1]; rw [hθy_eq]]; exact hb1.2.1)
    (by linarith) hd1_lo

end SmallAngleEstimates

end Dynamics
