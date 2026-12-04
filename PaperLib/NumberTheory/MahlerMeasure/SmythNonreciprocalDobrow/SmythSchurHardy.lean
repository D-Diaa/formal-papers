/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Schur–Hardy Analytic Estimates and Boundary Orthogonality

Complex-analytic unit-disc averaging, the two-step Schur coefficient estimate, boundary Fourier
$L^2$-orthogonality, and the real-variable Case 1 and Case 2 contradiction inequalities supporting
Smyth's lower bound on the Mahler measure of nonreciprocal integer polynomials. All results are
proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.MahlerMeasure.discTaylorAvg_exists_differentiableOn`: averaging a
  holomorphic self-map of the unit disc over $k$-th roots of unity yields a holomorphic map on
  `Metric.ball (0 : ℂ) 1` bounded by `1` whose $m$-th Taylor coefficient at `0` equals the
  $(mk)$-th Taylor coefficient of the original map.
* `PaperLib.NumberTheory.MahlerMeasure.schurTwoStep_bound_of_mapsTo_closedBall`: two-step Schur
  estimate `‖H''(0) / 2‖ ≤ 1 - ‖H'(0)‖ ^ 2` for holomorphic maps on `Metric.ball (0 : ℂ) 1`
  bounded by `1` with `H 0 = 0`.
* `PaperLib.NumberTheory.MahlerMeasure.smythCaseOne_schur_contradiction`: Case-1 algebraic
  obstruction ruling out vanishing intermediate coefficients when `c ^ 3 + c ^ 2 > 1`.
* `PaperLib.NumberTheory.MahlerMeasure.l2_orth_fourierMode_eq`: boundary $L^2(\mathbb{T})$ Fourier
  mode extraction from `Re (Φ * star H) = 0` a.e. in `Lp ℂ 2 haarAddCircle`.
* `PaperLib.NumberTheory.MahlerMeasure.smythCaseTwo_parseval_contradiction`: Case-2 quadratic
  Parseval–Cauchy–Schwarz contradiction for `c ^ 3 + c ^ 2 > 1`.

## References

* C. J. Smyth, *On the product of the conjugates outside the unit circle of an algebraic integer*,
  Bull. London Math. Soc. **3** (1971), 169–175.
* I. Schur, *Über Potenzreihen, die im Innern des Einheitskreises beschränkt sind*, J. Reine
  Angew. Math. **147** (1917), 205–232.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill, Ch. 4, 12,
  17, ISBN 0-07-100276-6.

## Tags

Mahler measure, Smyth's theorem, Schur bound, Hardy space, Fourier orthogonality, unit disc
-/

public section

open Complex MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate Topology ENNReal

namespace PaperLib.NumberTheory.MahlerMeasure

/-! ### Section 1: Analytic Disc Averaging, Two-Step Schur Bound, and Smyth Case 1 -/

private lemma cauchy_taylor_coeff_norm_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ≤ r⁻¹ ^ n := by
  have hdiff : DifferentiableOn ℂ f (closedBall (0 : ℂ) r) :=
    hf.mono (closedBall_subset_ball hr1)
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul n (mem_ball_self hr0)
  have hbound : ∀ z ∈ sphere (0 : ℂ) r,
      ‖(1 / (z - 0) ^ (n + 1)) • f z‖ ≤ r⁻¹ ^ (n + 1) := fun z hz ↦ by
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 (sphere_subset_closedBall hz)
    rw [smul_eq_mul, norm_mul, one_div, sub_zero, norm_inv, norm_pow, hzn, ← inv_pow]
    exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hr0.le) _) (hb z hz1)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const hr0.le hbound
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z := by
    rw [show ∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z =
        ((2 * (Real.pi : ℂ) * I) / (n.factorial : ℂ)) * iteratedDeriv n f 0 by
      simpa [smul_eq_mul] using hci]
    field_simp [h2piI]
  rw [hfac, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (1 / (z - 0) ^ (n + 1)) • f z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (r⁻¹ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = r⁻¹ ^ n := by
        rw [pow_succ]; field_simp [Real.two_pi_pos.ne', hr0.ne']

private lemma cauchy_taylor_coeff_norm_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (n : ℕ) :
    ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ≤ 1 := by
  have hlim : Filter.Tendsto (fun r : ℝ ↦ r⁻¹ ^ n) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using ((by fun_prop (disch := norm_num) :
      ContinuousAt (fun r : ℝ ↦ r⁻¹ ^ n) 1).tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  exact cauchy_taylor_coeff_norm_le hf hb n hr0 hr1

private lemma rootsOfUnity_sum_pow_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∑ j ∈ Finset.range k, (Complex.exp (2 * Real.pi * I / (k : ℂ))) ^ (j * n)) =
      if k ∣ n then (k : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * I / (k : ℂ))
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_pow : ζ ^ k = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk_ne, Complex.exp_two_pi_mul_I]
  split_ifs with hkn
  · obtain ⟨m, rfl⟩ := hkn
    have hterm : ∀ j ∈ Finset.range k, ζ ^ (j * (k * m)) = 1 := fun j _ ↦ by
      rw [show j * (k * m) = k * (j * m) by ring, pow_mul, hζ_pow, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne1 : ζ ^ n ≠ 1 := by
      intro h1
      have hr_pos : 0 < n % k := Nat.pos_of_ne_zero fun h0 ↦ hkn (Nat.dvd_of_mod_eq_zero h0)
      have hr_lt : n % k < k := Nat.mod_lt n hk
      have hpow_r : ζ ^ (n % k) = 1 := by
        have hdiv := Nat.div_add_mod n k
        have h1' : ζ ^ (k * (n / k) + n % k) = 1 := by simpa [hdiv] using h1
        rwa [pow_add, pow_mul, hζ_pow, one_pow, one_mul] at h1'
      have hexp_r : Complex.exp (((n % k : ℕ) : ℂ) * (2 * Real.pi * I / (k : ℂ))) = 1 := by
        simpa [ζ, ← Complex.exp_nat_mul] using hpow_r
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_r
      have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmc : ((n % k : ℕ) : ℂ) = (m : ℂ) * (k : ℂ) := by
        have h' := congrArg (· * (k : ℂ)) hm
        have hl : ((n % k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I / (k : ℂ)) * (k : ℂ) =
            2 * (Real.pi : ℂ) * I * ((n % k : ℕ) : ℂ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hk_ne, mul_comm]
        have hr' : (m : ℂ) * (2 * (Real.pi : ℂ) * I) * (k : ℂ) =
            2 * (Real.pi : ℂ) * I * ((m : ℂ) * (k : ℂ)) := by ring
        rw [hl, hr'] at h'
        exact mul_left_cancel₀ h2pi_ne h'
      have hmz : ((n % k : ℕ) : ℤ) = m * (k : ℤ) := by
        have hmc' : (((n % k : ℕ) : ℤ) : ℂ) = ((m * (k : ℤ) : ℤ) : ℂ) := by
          push_cast; exact hmc
        exact Int.cast_injective hmc'
      have hdvd : (k : ℤ) ∣ ((n % k : ℕ) : ℤ) := ⟨m, by linarith⟩
      exact absurd (Nat.le_of_dvd hr_pos (Int.natCast_dvd_natCast.mp hdvd)) (not_le_of_gt hr_lt)
    have hgeom := geom_sum_mul (ζ ^ n) k
    have hpow : (ζ ^ n) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
    rw [hpow, sub_self] at hgeom
    have hsum0 : ∑ j ∈ Finset.range k, (ζ ^ n) ^ j = 0 :=
      mul_right_cancel₀ (sub_ne_zero.mpr hne1) (by simpa using hgeom)
    simpa [pow_mul, mul_comm] using hsum0

private lemma discTaylorAvg_norm_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖FormalMultilinearSeries.ofScalarsSum
      (fun m ↦ ((m * k).factorial : ℂ)⁻¹ * iteratedDeriv (m * k) f 0) w‖ ≤ 1 := by
  let c : ℕ → ℂ := fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0
  have hc1 : ∀ n : ℕ, ‖c n‖ ≤ 1 := cauchy_taylor_coeff_norm_le_one hf hb
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  by_cases hw0 : w = 0
  · subst hw0
    rw [FormalMultilinearSeries.ofScalarsSum_zero, smul_eq_mul, mul_one, zero_mul]
    exact hc1 0
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let z : ℂ := Complex.exp (Complex.log w / (k : ℂ))
    have hz_pow : z ^ k = w := by
      dsimp [z]
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        Complex.exp_log hw0]
    have hz_norm : ‖z‖ < 1 := by
      dsimp [z]
      rw [Complex.norm_exp]
      have hre : (Complex.log w / (k : ℂ)).re = Real.log ‖w‖ / k := by
        rw [← Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.ofReal_inv,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.log_re, div_eq_mul_inv]
      rw [hre, Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr hw0) hw1) hkpos
    let ζ : ℂ := Complex.exp (2 * Real.pi * I / (k : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp [ζ]
      rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * I / (k : ℂ)).re = 0 := by
        rw [← Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.ofReal_inv]
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      simp [hre]
    have hts_f : ∀ j ∈ Finset.range k,
        HasSum (fun n : ℕ ↦ c n * (ζ ^ j * z) ^ n) (f (ζ ^ j * z)) := fun j _ ↦ by
      have hjz : ζ ^ j * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
        exact hz_norm
      exact (Complex.hasSum_taylorSeries_on_ball hf hjz).congr_fun fun n ↦ by
        simp [c, smul_eq_mul, mul_comm, mul_assoc]
    have hsumm : Summable (fun m : ℕ ↦ c (m * k) * w ^ m) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw1)
        fun m ↦ ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) m) (hc1 (m * k))
    have hsum_all : HasSum (fun n : ℕ ↦ (k : ℂ)⁻¹ * (∑ j ∈ Finset.range k, ζ ^ (j * n)) *
        c n * z ^ n) ((k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, f (ζ ^ j * z)) := by
      have hsum_s := (hasSum_sum fun j hj ↦ hts_f j hj).mul_left (k : ℂ)⁻¹
      refine hsum_s.congr_fun fun n ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm j n]
      ring
    have hG_eq_tsum :
        FormalMultilinearSeries.ofScalarsSum (fun m ↦ c (m * k)) w =
          ∑' m : ℕ, c (m * k) * w ^ m := by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      simp [smul_eq_mul]
    have hsum_G : HasSum (fun n : ℕ ↦ (k : ℂ)⁻¹ * (∑ j ∈ Finset.range k, ζ ^ (j * n)) *
        c n * z ^ n) (FormalMultilinearSeries.ofScalarsSum (fun m ↦ c (m * k)) w) := by
      rw [hG_eq_tsum]
      have hinj : Function.Injective (fun m : ℕ ↦ m * k) := fun _ _ h ↦
        mul_right_cancel₀ (by omega) h
      refine (hinj.hasSum_iff (f := fun n : ℕ ↦ (k : ℂ)⁻¹ *
        (∑ j ∈ Finset.range k, ζ ^ (j * n)) * c n * z ^ n) ?_).mp ?_
      · intro n hn
        have hnd : ¬ k ∣ n := by
          rintro ⟨m, rfl⟩
          exact hn ⟨m, mul_comm m k⟩
        dsimp [ζ]
        rw [rootsOfUnity_sum_pow_eq hk n, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]
        simp
      · refine hsumm.hasSum.congr_fun fun m ↦ ?_
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change ((k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, ζ ^ (j * (m * k))) *
            c (m * k) * z ^ (m * k) = c (m * k) * w ^ m
        dsimp [ζ]
        rw [rootsOfUnity_sum_pow_eq hk (m * k),
          ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_left k m) h),
          inv_mul_cancel₀ hk_ne, one_mul, mul_comm m k, pow_mul, hz_pow, mul_comm]
    have hG_avg : FormalMultilinearSeries.ofScalarsSum (fun m ↦ c (m * k)) w =
        (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, f (ζ ^ j * z) :=
      hsum_G.unique hsum_all
    rw [hG_avg, norm_mul, norm_inv, Complex.norm_natCast]
    calc (k : ℝ)⁻¹ * ‖∑ j ∈ Finset.range k, f (ζ ^ j * z)‖
        ≤ (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ‖f (ζ ^ j * z)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hkpos.le)
      _ ≤ (k : ℝ)⁻¹ * ∑ _j ∈ Finset.range k, (1 : ℝ) := by
          gcongr with j _
          refine hb _ ?_
          rw [mem_ball_zero_iff, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]
          exact hz_norm
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hkpos.ne']

/-- Averaging a holomorphic self-map `f` of the unit disc over `k`-th roots of unity produces a
holomorphic self-map `G` on `ball (0 : ℂ) 1` bounded by `1` whose `m`-th Taylor coefficient at `0`
equals the `(m * k)`-th Taylor coefficient of `f`. -/
theorem discTaylorAvg_exists_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ ≤ 1) ∧
      (∀ m : ℕ, ((m.factorial : ℂ)⁻¹) * iteratedDeriv m G 0 =
        (((m * k).factorial : ℂ)⁻¹) * iteratedDeriv (m * k) f 0) := by
  -- Step 1: Bound all Taylor coefficients of `f` by `1` via Cauchy estimates
  let cSub : ℕ → ℂ := fun m ↦ ((m * k).factorial : ℂ)⁻¹ * iteratedDeriv (m * k) f 0
  have hcSub : ∀ m : ℕ, ‖cSub m‖ ≤ 1 := fun m ↦
    cauchy_taylor_coeff_norm_le_one hf hb (m * k)
  -- Step 2: Form the subsampled power series `G(w) = ∑' m, cSub m * w ^ m` of radius ≥ 1
  let G : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum cSub
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ cSub
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p 1 fun m ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    exact hcSub m
  have hp_has : HasFPowerSeriesOnBall G p 0 1 := by
    refine ⟨hrad, zero_lt_one, fun {w} hw ↦ ?_⟩
    have hw1 : ‖w‖ < 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hw
      exact hw
    have hsumm : Summable (fun m : ℕ ↦ cSub m * w ^ m) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw1)
        fun m ↦ ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) m) (hcSub m)
    rw [zero_add, show G w = ∑' m : ℕ, cSub m * w ^ m by
      dsimp [G]; rw [FormalMultilinearSeries.ofScalars_sum_eq]; simp [smul_eq_mul]]
    refine hsumm.hasSum.congr_fun fun m ↦ ?_
    simp [p, smul_eq_mul, mul_comm]
  -- Step 3: Deduce holomorphicity and the unit-disc bound `‖G w‖ ≤ 1`
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) := by
    have ha : AnalyticOnNhd ℂ G (ball 0 1) := fun w hw ↦
      hp_has.analyticAt_of_mem (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
        exact mem_ball_zero_iff.mp hw)
    exact ha.differentiableOn
  have hG_bound : ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ ≤ 1 := fun _ hw ↦
    discTaylorAvg_norm_le_one hf hb hk hw
  -- Step 4: Extract the `m`-th Taylor coefficient of `G` via `iteratedDeriv_ofScalarsSum_zero`
  refine ⟨G, hG_diff, hG_bound, fun m ↦ ?_⟩
  have hderiv := FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero cSub
    (zero_lt_one.trans_le hrad) m
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  change ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (FormalMultilinearSeries.ofScalarsSum cSub) 0 =
    cSub m
  rw [hderiv]
  field_simp [hm_ne]

/-- **Two-step Schur bound** on the unit disc: if `H` is holomorphic on `ball (0 : ℂ) 1`, bounded
by `1` there, and satisfies `H 0 = 0`, then `u = H'(0)` and `v = H''(0)/2` satisfy
`‖u‖ ≤ 1` and `‖v‖ ≤ 1 - ‖u‖ ^ 2`. -/
theorem schurTwoStep_bound_of_mapsTo_closedBall {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ 1)
    (h0 : H 0 = 0) :
    let u := deriv H 0
    let v := (2 : ℂ)⁻¹ * iteratedDeriv 2 H 0
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 - ‖u‖ ^ 2 := by
  intro u v
  -- Step 1: First-step Schwarz bound `‖H'(0)‖ ≤ 1` and holomorphic `dslope H 0` on `ball 0 1`
  have hmaps_H : MapsTo H (ball 0 1) (closedBall (H 0) 1) := by
    rw [h0]
    exact fun z hz ↦ mem_closedBall_zero_iff.mpr (hb z hz)
  have hmaps_zero : MapsTo H (ball 0 1) (closedBall 0 1) :=
    fun z hz ↦ mem_closedBall_zero_iff.mpr (hb z hz)
  have hu : ‖u‖ ≤ 1 := Complex.norm_deriv_le_one_of_mapsTo_ball hH hmaps_H (by norm_num)
  let F : ℂ → ℂ := dslope H 0
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hH
  have hF_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      simpa [F, dslope_same] using hu
    · dsimp [F]
      rw [dslope_of_ne H hz0, slope_def_module, h0, sub_zero, sub_zero, norm_smul, norm_inv,
        ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hz0)]
      exact Complex.norm_le_norm_of_mapsTo_ball hH hmaps_zero h0 (mem_ball_zero_iff.mp hz)
  have hF0 : F 0 = u := by simp [F, dslope_same, u]
  -- Step 2: Identify `F'(0)` with `v = H''(0) / 2`
  have hv_eq : deriv F 0 = v := by
    have hmul : ∀ z : ℂ, H z = z * F z := fun z ↦ by
      by_cases hz0 : z = 0
      · subst hz0; simp [h0]
      · simp only [F, dslope_of_ne H hz0, slope_def_module, h0, sub_zero, smul_eq_mul]
        field_simp [hz0]
    have hF_at : AnalyticAt ℂ F 0 :=
      (hF_diff.analyticOnNhd isOpen_ball) 0 (mem_ball_self zero_lt_one)
    have hid : iteratedDeriv 2 H 0 = 2 * deriv F 0 := by
      have hfn : H = fun z ↦ z * F z := funext hmul
      have hderiv1 : deriv H =ᶠ[𝓝 0] fun z ↦ F z + z * deriv F z := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
        have hdF : DifferentiableAt ℂ F z := hF_diff.differentiableAt (isOpen_ball.mem_nhds hz)
        rw [hfn]
        have heq : deriv (fun w : ℂ ↦ w * F w) z = 1 * F z + z * deriv F z :=
          ((hasDerivAt_id' z).mul hdF.hasDerivAt).deriv
        simpa using heq
      have hd_id : deriv (fun z ↦ F z + z * deriv F z) 0 = 2 * deriv F 0 := by
        have hdF0 : DifferentiableAt ℂ F 0 := hF_at.differentiableAt
        have hdF' : DifferentiableAt ℂ (deriv F) 0 := hF_at.deriv.differentiableAt
        have h : deriv (fun z ↦ F z + z * deriv F z) 0 =
            deriv F 0 + (1 * deriv F 0 + 0 * deriv (deriv F) 0) :=
          (hdF0.hasDerivAt.add ((hasDerivAt_id' 0).mul hdF'.hasDerivAt)).deriv
        rw [h]; ring
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1.deriv_eq, hd_id]
    rw [show v = (2 : ℂ)⁻¹ * iteratedDeriv 2 H 0 from rfl, hid]
    ring
  -- Step 3: Split on `‖u‖ = 1` (maximum modulus) vs `‖u‖ < 1` (Schwarz–Pick at `0`)
  refine ⟨hu, ?_⟩
  rcases eq_or_lt_of_le hu with hu1 | hu_lt
  · have hmax : IsMaxOn (norm ∘ F) (ball 0 1) 0 := fun z hz ↦ by
      change ‖F z‖ ≤ ‖F 0‖
      rw [hF0, hu1]
      exact hF_bound z hz
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hF_diff (mem_ball_self zero_lt_one) hmax
    have hev : F =ᶠ[𝓝 0] fun _ ↦ F 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hconst
    rw [← hv_eq, hev.deriv_eq, deriv_const, norm_zero, hu1, one_pow, sub_self]
  · have hF_maps_ball : MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      rcases eq_or_lt_of_le (hF_bound z hz) with hFz1 | hFz_lt
      · exfalso
        have hmax : IsMaxOn (norm ∘ F) (ball 0 1) z := fun w hw ↦ by
          change ‖F w‖ ≤ ‖F z‖
          rw [hFz1]
          exact hF_bound w hw
        have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hF_diff hz hmax
        have hF0z : F 0 = F z := hconst (mem_ball_self zero_lt_one)
        have hnorm_eq : ‖u‖ = 1 := by rw [← hF0, hF0z, hFz1]
        exact hu_lt.ne hnorm_eq
      · exact hFz_lt
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hF_diff hF_maps_ball
      (mem_ball_self zero_lt_one)
    rw [hv_eq, hF0, norm_zero] at hsp
    norm_num at hsp
    rwa [div_le_one (by nlinarith [norm_nonneg u])] at hsp

/-- **Smyth Case 1 Schur contradiction**: two-step Schur bounds on the `k`-th-root-averaged
functions forbid `e_{k+1} = ... = e_{2k-1} = 0` when `c^3 + c^2 > 1` (`c > 1/θ₀`). -/
theorem smythCaseOne_schur_contradiction {c u₁ u₂ v₁ v₂ : ℝ} {e : ℤ}
    (hc0 : 0 < c) (hc1 : c < 1) (hc_cube : 1 < c ^ 3 + c ^ 2)
    (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1)
    (hv₁ : |v₁| ≤ 1 - u₁ ^ 2) (hv₂ : |v₂| ≤ 1 - u₂ ^ 2)
    (hdiff_u : u₁ - u₂ = -(c / (1 - c ^ 2)))
    (hdiff_v : v₁ - v₂ = c * (u₁ ^ 2 - u₂ ^ 2) - u₂ + (c / (1 - c ^ 2)) * (e : ℝ)) :
    False := by
  -- Step 1: Establish preliminary bounds `c > 3/4` and `(1 + c) * g > 3`
  set g : ℝ := c / (1 - c ^ 2)
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith only [hc0, hc1]
  have hc_gt : 3 / 4 < c := by
    by_contra hle
    push Not at hle
    have : c ^ 3 + c ^ 2 ≤ (3 / 4) ^ 3 + (3 / 4) ^ 2 := by nlinarith only [hc0, hle]
    linarith only [hc_cube, this]
  have hg_pos : 0 < g := div_pos hc0 h1c2
  have hu1_le : -1 ≤ u₁ ∧ u₁ ≤ 1 := abs_le.mp hu₁
  have hu2_le : -1 ≤ u₂ ∧ u₂ ≤ 1 := abs_le.mp hu₂
  have hv1_le : -(1 - u₁ ^ 2) ≤ v₁ ∧ v₁ ≤ 1 - u₁ ^ 2 := abs_le.mp hv₁
  have hv2_le : -(1 - u₂ ^ 2) ≤ v₂ ∧ v₂ ≤ 1 - u₂ ^ 2 := abs_le.mp hv₂
  have hu1_eq : u₁ = u₂ - g := by linarith only [hdiff_u]
  have hcg3 : 3 < (1 + c) * g := by
    have h1mc : 0 < 1 - c := by linarith only [hc1]
    have hcg : (1 + c) * g = c / (1 - c) := by
      have h12 : (1 + c) * (1 - c) = 1 - c ^ 2 := by ring
      dsimp [g]
      rw [← h12]
      field_simp [h1mc.ne', (by linarith only [hc0] : 1 + c ≠ 0)]
    rw [hcg, lt_div_iff₀ h1mc]
    linarith only [hc_gt]
  have hfac_id : (c + 1) * g ^ 2 - (2 * c + 1) * g - 1 =
      (c ^ 3 + c ^ 2 - 1) / ((1 - c) * (1 - c ^ 2)) := by
    dsimp [g]
    field_simp [(by linarith only [hc1] : 1 - c ≠ 0), h1c2.ne']
    ring
  -- Step 2: Derive the lower bound on `g * e` from `u₂ ≥ g - 1`
  have hge_low : (c ^ 3 + c ^ 2 - 1) / ((1 - c) * (1 - c ^ 2)) ≤ g * (e : ℝ) := by
    have h1 : g * (e : ℝ) = (v₁ - v₂) - c * ((u₂ - g) ^ 2 - u₂ ^ 2) + u₂ := by
      rw [← hu1_eq]; linarith only [hdiff_v]
    have h2 : -(2 - (u₂ - g) ^ 2 - u₂ ^ 2) ≤ v₁ - v₂ := by
      rw [hu1_eq] at hv1_le
      linarith only [hv1_le.1, hv2_le.2]
    have h3 : (2 * u₂ ^ 2 + (2 * (c - 1) * g + 1) * u₂ - 2 + (1 - c) * g ^ 2) -
        ((c + 1) * g ^ 2 - (2 * c + 1) * g - 1) =
        (u₂ - (g - 1)) * (2 * (u₂ + g - 1) + 2 * (c - 1) * g + 1) := by ring
    have h4 : 0 ≤ u₂ - (g - 1) := by linarith only [hu1_eq, hu1_le.1]
    have h5 : 0 < 2 * (u₂ + g - 1) + 2 * (c - 1) * g + 1 := by
      have hcg_eq : 2 * (u₂ + g - 1) + 2 * (c - 1) * g + 1 =
          2 * (u₂ - (g - 1)) + 2 * ((1 + c) * g) - 3 := by ring
      linarith only [h4, hcg3, hcg_eq]
    have hmul : 0 ≤ (u₂ - (g - 1)) * (2 * (u₂ + g - 1) + 2 * (c - 1) * g + 1) :=
      mul_nonneg h4 h5.le
    have hbound : (c + 1) * g ^ 2 - (2 * c + 1) * g - 1 ≤
        2 * u₂ ^ 2 + (2 * (c - 1) * g + 1) * u₂ - 2 + (1 - c) * g ^ 2 := by
      linarith only [h3, hmul]
    have hexp : 2 * u₂ ^ 2 + (2 * (c - 1) * g + 1) * u₂ - 2 + (1 - c) * g ^ 2 =
        -(2 - (u₂ - g) ^ 2 - u₂ ^ 2) - c * ((u₂ - g) ^ 2 - u₂ ^ 2) + u₂ := by ring
    linarith only [h1, h2, hbound, hexp, hfac_id]
  -- Step 3: Derive the upper bound on `g * e` from `u₂ ≤ 1`
  have hge_high : g * (e : ℝ) ≤ g - (c ^ 3 + c ^ 2 - 1) / ((1 - c) * (1 - c ^ 2)) := by
    have h1 : g * (e : ℝ) = (v₁ - v₂) - c * ((u₂ - g) ^ 2 - u₂ ^ 2) + u₂ := by
      rw [← hu1_eq]; linarith only [hdiff_v]
    have h2 : v₁ - v₂ ≤ 2 - (u₂ - g) ^ 2 - u₂ ^ 2 := by
      rw [hu1_eq] at hv1_le
      linarith only [hv1_le.2, hv2_le.1]
    have h3 : (-2 * u₂ ^ 2 + (2 * (c + 1) * g + 1) * u₂ + 2 - (1 + c) * g ^ 2) +
        ((c + 1) * g ^ 2 - (2 * c + 1) * g - 1) - g =
        -((1 - u₂) * (-2 * (1 + u₂) + 2 * (1 + c) * g + 1)) := by ring
    have h4 : 0 ≤ 1 - u₂ := by linarith only [hu2_le.2]
    have h5 : 0 < -2 * (1 + u₂) + 2 * (1 + c) * g + 1 := by
      linarith only [hu2_le.2, hcg3]
    have hmul : 0 ≤ (1 - u₂) * (-2 * (1 + u₂) + 2 * (1 + c) * g + 1) :=
      mul_nonneg h4 h5.le
    have hbound : -2 * u₂ ^ 2 + (2 * (c + 1) * g + 1) * u₂ + 2 - (1 + c) * g ^ 2 ≤
        g - ((c + 1) * g ^ 2 - (2 * c + 1) * g - 1) := by
      linarith only [h3, hmul]
    have hexp : -2 * u₂ ^ 2 + (2 * (c + 1) * g + 1) * u₂ + 2 - (1 + c) * g ^ 2 =
        (2 - (u₂ - g) ^ 2 - u₂ ^ 2) - c * ((u₂ - g) ^ 2 - u₂ ^ 2) + u₂ := by ring
    linarith only [h1, h2, hbound, hexp, hfac_id]
  -- Step 4: Force `0 < e < 1`, contradicting `e : ℤ`
  have hgap : 0 < (c ^ 3 + c ^ 2 - 1) / ((1 - c) * (1 - c ^ 2)) :=
    div_pos (by linarith only [hc_cube]) (mul_pos (by linarith only [hc1]) h1c2)
  have he_pos : (0 : ℝ) < (e : ℝ) := by
    have hge_pos : 0 < g * (e : ℝ) := hgap.trans_le hge_low
    exact pos_of_mul_pos_right hge_pos hg_pos.le
  have he_lt1 : (e : ℝ) < 1 := by
    have hge_lt : g * (e : ℝ) < g * 1 := by linarith only [hge_high, hgap]
    exact lt_of_mul_lt_mul_left hge_lt hg_pos.le
  have he_int_pos : 0 < e := Int.cast_pos.mp he_pos
  have he_int_lt1 : e < 1 := Int.cast_lt.mp (by simpa using he_lt1)
  omega

/-! ### Section 2: Boundary $L^2$-Orthogonality and Smyth Case 2 -/

private lemma l2_inner_fourierShift_add_eq_zero
    (Φ H : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) (m : ℕ)
    (horth : ∀ᵐ θ ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      ((Φ : AddCircle (1 : ℝ) → ℂ) θ * star ((H : AddCircle (1 : ℝ) → ℂ) θ)).re = 0) :
    inner ℂ (fourierLp (T := (1 : ℝ)) ∞ (m : ℤ) • H) Φ +
      inner ℂ (fourierLp (T := (1 : ℝ)) ∞ (m : ℤ) • Φ) H = 0 := by
  let Hm : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    fourierLp (T := (1 : ℝ)) ∞ (m : ℤ) • H
  let Φm : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    fourierLp (T := (1 : ℝ)) ∞ (m : ℤ) • Φ
  have hcoeH : (Hm : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ (fourier (T := 1) (m : ℤ) θ : ℂ) * (H : AddCircle (1 : ℝ) → ℂ) θ :=
    TauCeti.coeFn_fourierLp_smul (T := 1) (m : ℤ) H
  have hcoeΦ : (Φm : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ (fourier (T := 1) (m : ℤ) θ : ℂ) * (Φ : AddCircle (1 : ℝ) → ℂ) θ :=
    TauCeti.coeFn_fourierLp_smul (T := 1) (m : ℤ) Φ
  rw [L2.inner_def, L2.inner_def]
  have hint1 : Integrable (fun θ ↦ inner ℂ ((Hm : AddCircle (1 : ℝ) → ℂ) θ)
      ((Φ : AddCircle (1 : ℝ) → ℂ) θ)) AddCircle.haarAddCircle := L2.integrable_inner Hm Φ
  have hint2 : Integrable (fun θ ↦ inner ℂ ((Φm : AddCircle (1 : ℝ) → ℂ) θ)
      ((H : AddCircle (1 : ℝ) → ℂ) θ)) AddCircle.haarAddCircle := L2.integrable_inner Φm H
  rw [← integral_add hint1 hint2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hcoeH, hcoeΦ, horth] with θ hHθ hΦθ hreθ
  simp only [RCLike.inner_apply]
  rw [hHθ, hΦθ]
  have hre' : ((Φ : AddCircle (1 : ℝ) → ℂ) θ).re * ((H : AddCircle (1 : ℝ) → ℂ) θ).re +
      ((Φ : AddCircle (1 : ℝ) → ℂ) θ).im * ((H : AddCircle (1 : ℝ) → ℂ) θ).im = 0 := by
    simpa [Complex.star_def, Complex.mul_re] using hreθ
  have hsum_re : (Φ : AddCircle (1 : ℝ) → ℂ) θ *
        starRingEnd ℂ ((H : AddCircle (1 : ℝ) → ℂ) θ) +
      (H : AddCircle (1 : ℝ) → ℂ) θ *
        starRingEnd ℂ ((Φ : AddCircle (1 : ℝ) → ℂ) θ) = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.zero_re]
      linarith only [hre']
    · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.zero_im]
      ring
  calc (Φ : AddCircle (1 : ℝ) → ℂ) θ * (starRingEnd ℂ) ((fourier (T := 1) (m : ℤ) θ : ℂ) *
          (H : AddCircle (1 : ℝ) → ℂ) θ) +
        (H : AddCircle (1 : ℝ) → ℂ) θ * (starRingEnd ℂ) ((fourier (T := 1) (m : ℤ) θ : ℂ) *
          (Φ : AddCircle (1 : ℝ) → ℂ) θ)
      = (starRingEnd ℂ) ((fourier (T := 1) (m : ℤ) θ : ℂ)) *
          ((Φ : AddCircle (1 : ℝ) → ℂ) θ * starRingEnd ℂ ((H : AddCircle (1 : ℝ) → ℂ) θ) +
            (H : AddCircle (1 : ℝ) → ℂ) θ * starRingEnd ℂ ((Φ : AddCircle (1 : ℝ) → ℂ) θ)) := by
        simp only [map_mul]; ring
    _ = 0 := by rw [hsum_re, mul_zero]

/-- Boundary $L^2(\mathbb{T})$ orthogonality mode extraction: if `Φ H : Lp ℂ 2 haarAddCircle`
have vanishing negative Fourier modes, real nonnegative Fourier modes, and satisfy
`Re(Φ(θ) * star (H(θ))) = 0` a.e., then for every `1 ≤ m` the real series
`∑' n, (φ_{n+m} + 1_{m ≤ n} φ_{n-m}) η_n` converges to `0`. -/
theorem l2_orth_fourierMode_eq
    (Φ H : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    (hneg_φ : ∀ n : ℤ, n < 0 → fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) n = 0)
    (hneg_η : ∀ n : ℤ, n < 0 → fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n = 0)
    (hreal_φ : ∀ n : ℕ, (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) n).im = 0)
    (hreal_η : ∀ n : ℕ, (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n).im = 0)
    (horth : ∀ᵐ θ ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩),
      ((Φ : AddCircle (1 : ℝ) → ℂ) θ * star ((H : AddCircle (1 : ℝ) → ℂ) θ)).re = 0)
    {m : ℕ} (_hm : 1 ≤ m) :
    HasSum (fun n : ℕ ↦
      ((fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n + m)).re +
        if m ≤ n then (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n - m)).re else 0) *
        (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n).re) 0 := by
  let instFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let b := @fourierBasis 1 ⟨zero_lt_one⟩
  let Hm : Lp ℂ 2 AddCircle.haarAddCircle := fourierLp (T := 1) ∞ (m : ℤ) • H
  let Φm : Lp ℂ 2 AddCircle.haarAddCircle := fourierLp (T := 1) ∞ (m : ℤ) • Φ
  -- Step 1: Orthogonality `Re(Φ * star H) = 0` a.e. gives `⟪Hm, Φ⟫ + ⟪Φm, H⟫ = 0`
  have hinner_sum_zero : inner ℂ Hm Φ + inner ℂ Φm H = 0 :=
    l2_inner_fourierShift_add_eq_zero Φ H m horth
  -- Step 2: Expand both inner products in `fourierBasis` and shift indices
  have hs1 := b.hasSum_inner_mul_inner Hm Φ
  have hs2 := b.hasSum_inner_mul_inner Φm H
  have hs1' : HasSum (fun j : ℤ ↦ star (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) (j - m)) *
      fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) j) (inner ℂ Hm Φ) := by
    refine hs1.congr_fun fun j ↦ ?_
    have h1 : inner ℂ Hm (b j) = star (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) (j - m)) := by
      rw [← inner_conj_symm Hm (b j), ← b.repr_apply_apply Hm j, fourierBasis_repr,
        TauCeti.fourierCoeff_fourierLp_smul, Complex.star_def]
    have h2 : inner ℂ (b j) Φ = fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) j := by
      rw [← b.repr_apply_apply Φ j, fourierBasis_repr]
    rw [h1, h2]
  have hs2' : HasSum (fun j : ℤ ↦ star (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (j - m)) *
      fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) j) (inner ℂ Φm H) := by
    refine hs2.congr_fun fun j ↦ ?_
    have h1 : inner ℂ Φm (b j) = star (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (j - m)) := by
      rw [← inner_conj_symm Φm (b j), ← b.repr_apply_apply Φm j, fourierBasis_repr,
        TauCeti.fourierCoeff_fourierLp_smul, Complex.star_def]
    have h2 : inner ℂ (b j) H = fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) j := by
      rw [← b.repr_apply_apply H j, fourierBasis_repr]
    rw [h1, h2]
  let f₁ : ℤ → ℂ := fun n ↦ star (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n) *
      fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n + m)
  have hs1_shift : HasSum f₁ (inner ℂ Hm Φ) := by
    have heq : f₁ = (fun j : ℤ ↦ star (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) (j - m)) *
        fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) j) ∘ (fun n : ℤ ↦ n + m) := by
      ext n; simp [f₁]
    rw [heq]
    exact (Equiv.addRight (m : ℤ)).hasSum_iff.mpr hs1'
  -- Step 3: Combine the series, restrict to `n : ℕ` using vanishing negative modes, and take `.re`
  let f_sum : ℤ → ℂ := fun n ↦
    (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n + m) +
      (if (m : ℤ) ≤ n then fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n - m) else 0)) *
      star (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n)
  have hs_sum : HasSum f_sum 0 := by
    have hadd := hs1_shift.add hs2'
    rw [hinner_sum_zero] at hadd
    refine hadd.congr_fun fun n ↦ ?_
    dsimp [f₁, f_sum]
    by_cases hn : n < 0
    · have hnm : n - (m : ℤ) < 0 := by omega
      simp [hneg_η n hn, hneg_φ (n - m) hnm]
    · push Not at hn
      lift n to ℕ using hn
      have hη_star' : starRingEnd ℂ (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n) =
          fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n := by
        rw [Complex.conj_eq_iff_im]; exact hreal_η n
      by_cases hmn : (m : ℤ) ≤ (n : ℤ)
      · have hnm_nat : 0 ≤ (n : ℤ) - m := by omega
        lift ((n : ℤ) - m) to ℕ using hnm_nat with k hk
        have hφ_star' : starRingEnd ℂ (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) k) =
            fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) k := by
          rw [Complex.conj_eq_iff_im]; exact hreal_φ k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h), hφ_star', hη_star']
        ring
      · have hnm_lt : (n : ℤ) - m < 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), hneg_φ ((n : ℤ) - m) hnm_lt,
          map_zero, zero_mul, add_zero, hη_star']
        ring
  have hs_nat : HasSum (fun n : ℕ ↦ f_sum n) 0 := by
    have hinj : Function.Injective (Int.ofNat : ℕ → ℤ) := fun _ _ h ↦ Int.ofNat.inj h
    refine (hinj.hasSum_iff ?_).mpr hs_sum
    intro j hj
    have hj_neg : j < 0 := by
      by_contra h
      push Not at h
      lift j to ℕ using h
      exact hj ⟨j, rfl⟩
    dsimp [f_sum]
    simp [hneg_η j hj_neg]
  have hs_re := Complex.reCLM.hasSum hs_nat
  simp only [Complex.reCLM_apply, Complex.zero_re] at hs_re
  refine hs_re.congr_fun fun n ↦ ?_
  dsimp [f_sum]
  have hη_im : (starRingEnd ℂ (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n)).im = 0 := by
    simp [hreal_η n]
  have hη_re : (starRingEnd ℂ (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n)).re =
      (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n).re := by simp
  change ((fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n + m)).re +
      if m ≤ n then (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n - m)).re else 0) *
      (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n).re =
    ((fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n + m) +
      if (m : ℤ) ≤ (n : ℤ) then fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) ((n : ℤ) - m) else 0) *
      starRingEnd ℂ (fourierCoeff (H : AddCircle (1 : ℝ) → ℂ) n)).re
  have h1 : (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n + m)).re =
      (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) ((n : ℤ) + m)).re := rfl
  have h2 : (if m ≤ n then (fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) (n - m)).re else 0) =
      (if (m : ℤ) ≤ (n : ℤ) then fourierCoeff (Φ : AddCircle (1 : ℝ) → ℂ) ((n : ℤ) - m)
        else 0).re := by
    by_cases hmn : m ≤ n
    · have hmn' : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmn' h)]
    · have hmn' : ¬ (m : ℤ) ≤ (n : ℤ) := fun h ↦ hmn (Int.ofNat_le.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmn'), Complex.zero_re]
  rw [Complex.mul_re, hη_im, mul_zero, sub_zero, hη_re, Complex.add_re, h1, h2]

private lemma smythCaseTwo_poly_pos {c : ℝ} (hc_low : (754877 : ℝ) / 1000000 ≤ c)
    (hc_high : c ≤ (781 : ℝ) / 1000) :
    0 < (12 * (37 / 20 : ℝ) * c * (1 - c ^ 2) ^ 2 -
        ((37 / 20 : ℝ) * (1 + c ^ 2) * (1 - c ^ 2) - c / 2) ^ 2 -
        24 / 5 * (37 / 20 : ℝ) ^ 2 * (1 - c ^ 2) ^ 4) -
        (36 * (1 - c ^ 2) ^ 2 - 12 * (23 / 32) * c ^ 2) := by
  set c₀ : ℝ := 754877 / 1000000
  set μ : ℝ := 37 / 20
  have hc0_pos : 0 < c₀ := by norm_num [c₀]
  have hc_pos : 0 < c := hc0_pos.trans_le hc_low
  have h1c2_pos : 0 ≤ 1 - c ^ 2 := by
    have hc2_up : c ^ 2 ≤ (781 / 1000 : ℝ) ^ 2 := by nlinarith only [hc_pos, hc_high]
    norm_num at hc2_up
    linarith only [hc2_up]
  have hc2_ge : c₀ ^ 2 ≤ c ^ 2 := by nlinarith only [hc0_pos, hc_low]
  have h1c2_le : 1 - c ^ 2 ≤ 1 - c₀ ^ 2 := by linarith only [hc2_ge]
  have h1c2_sq_le : (1 - c ^ 2) ^ 2 ≤ (1 - c₀ ^ 2) ^ 2 := by nlinarith only [h1c2_pos, h1c2_le]
  have h1c2_pow4_le : (1 - c ^ 2) ^ 4 ≤ (1 - c₀ ^ 2) ^ 4 := by
    have hsq0 : 0 ≤ (1 - c ^ 2) ^ 2 := sq_nonneg _
    nlinarith only [hsq0, h1c2_sq_le]
  have hc4_ge : c₀ ^ 4 ≤ c ^ 4 := by nlinarith only [hc2_ge]
  have hterm1 : (12 * μ * c₀ - 36) * (1 - c₀ ^ 2) ^ 2 ≤
      (12 * μ * c - 36) * (1 - c ^ 2) ^ 2 := by
    have hlin_le : 36 - 12 * μ * c ≤ 36 - 12 * μ * c₀ :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hc_low (by positivity)) 36
    have h36 : (36 - 12 * μ * c) * (1 - c ^ 2) ^ 2 ≤ (36 - 12 * μ * c₀) * (1 - c₀ ^ 2) ^ 2 :=
      mul_le_mul hlin_le h1c2_sq_le (sq_nonneg _) (by norm_num [μ, c₀])
    linarith only [h36]
  have hmid_eq : μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2 = μ * (1 - c ^ 4) - c / 2 := by ring
  have hmid0_eq : μ * (1 + c₀ ^ 2) * (1 - c₀ ^ 2) - c₀ / 2 = μ * (1 - c₀ ^ 4) - c₀ / 2 := by ring
  have hmid_ge : 0 ≤ μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2 := by
    rw [hmid_eq]
    have hc4_up : c ^ 4 ≤ (781 / 1000 : ℝ) ^ 4 := by
      have hc2_up : c ^ 2 ≤ (781 / 1000 : ℝ) ^ 2 := by nlinarith only [hc_pos, hc_high]
      nlinarith only [hc2_up]
    norm_num [μ] at hc4_up ⊢; linarith only [hc4_up, hc_high]
  have hmid_le : μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2 ≤
      μ * (1 + c₀ ^ 2) * (1 - c₀ ^ 2) - c₀ / 2 := by
    rw [hmid_eq, hmid0_eq]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left hc4_ge 1) (by positivity))
      (div_le_div_of_nonneg_right hc_low (by norm_num))
  have hterm2 : (μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2) ^ 2 ≤
      (μ * (1 + c₀ ^ 2) * (1 - c₀ ^ 2) - c₀ / 2) ^ 2 := by
    nlinarith only [hmid_ge, hmid_le]
  have hterm3 : (12 * (23 / 32 : ℝ)) * c₀ ^ 2 ≤ (12 * (23 / 32 : ℝ)) * c ^ 2 :=
    mul_le_mul_of_nonneg_left hc2_ge (by norm_num)
  have hterm4 : 24 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 4 ≤ 24 / 5 * μ ^ 2 * (1 - c₀ ^ 2) ^ 4 :=
    mul_le_mul_of_nonneg_left h1c2_pow4_le (by positivity)
  have hval0 : 0 < (12 * μ * c₀ * (1 - c₀ ^ 2) ^ 2 -
      (μ * (1 + c₀ ^ 2) * (1 - c₀ ^ 2) - c₀ / 2) ^ 2 -
      24 / 5 * μ ^ 2 * (1 - c₀ ^ 2) ^ 4) -
      (36 * (1 - c₀ ^ 2) ^ 2 - 12 * (23 / 32) * c₀ ^ 2) := by
    norm_num [c₀, μ]
  have hid_c : (12 * μ * c * (1 - c ^ 2) ^ 2 -
      (μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2) ^ 2 -
      24 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 4) -
      (36 * (1 - c ^ 2) ^ 2 - 12 * (23 / 32) * c ^ 2) =
      (12 * μ * c - 36) * (1 - c ^ 2) ^ 2 -
        (μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2) ^ 2 -
        24 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 4 + 12 * (23 / 32) * c ^ 2 := by ring
  have hid_c0 : (12 * μ * c₀ * (1 - c₀ ^ 2) ^ 2 -
      (μ * (1 + c₀ ^ 2) * (1 - c₀ ^ 2) - c₀ / 2) ^ 2 -
      24 / 5 * μ ^ 2 * (1 - c₀ ^ 2) ^ 4) -
      (36 * (1 - c₀ ^ 2) ^ 2 - 12 * (23 / 32) * c₀ ^ 2) =
      (12 * μ * c₀ - 36) * (1 - c₀ ^ 2) ^ 2 -
        (μ * (1 + c₀ ^ 2) * (1 - c₀ ^ 2) - c₀ / 2) ^ 2 -
        24 / 5 * μ ^ 2 * (1 - c₀ ^ 2) ^ 4 + 12 * (23 / 32) * c₀ ^ 2 := by ring
  dsimp [μ] at hid_c hid_c0 hterm1 hterm2 hterm4 hval0 ⊢
  linarith only [hid_c, hid_c0, hterm1, hterm2, hterm3, hterm4, hval0]

private lemma smythCaseTwo_c_bounds {c R : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hc_cube : 1 < c ^ 3 + c ^ 2)
    (hR_nonneg : 0 ≤ R) (hR_def : R = 1 - (c / (1 - c ^ 2)) ^ 2 / 4) :
    (754877 : ℝ) / 1000000 < c ∧ c ≤ (781 : ℝ) / 1000 ∧ R < (2302 : ℝ) / 10000 := by
  set g : ℝ := c / (1 - c ^ 2)
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith only [hc0, hc1]
  have hg_le_two : g ≤ 2 := by
    have hg2 : g ^ 2 ≤ 4 := by
      have : R = 1 - g ^ 2 / 4 := hR_def
      linarith only [hR_nonneg, this]
    nlinarith only [hg2, sq_nonneg (g - 2)]
  have hc_lower : (754877 : ℝ) / 1000000 < c := by
    by_contra hle
    push Not at hle
    have hc2 : c ^ 2 ≤ ((754877 : ℝ) / 1000000) ^ 2 := by nlinarith only [hc0, hle]
    have hc3 : c ^ 3 ≤ ((754877 : ℝ) / 1000000) ^ 3 := by nlinarith only [hc0, hle, hc2]
    norm_num at hc2 hc3
    linarith only [hc_cube, hc2, hc3]
  have hc_upper : c ≤ (781 : ℝ) / 1000 := by
    have h2 : c ≤ 2 * (1 - c ^ 2) := (div_le_iff₀ h1c2).mp hg_le_two
    by_contra hgt
    push Not at hgt
    have hc2 : ((781 : ℝ) / 1000) ^ 2 < c ^ 2 := by nlinarith only [hc0, hgt]
    norm_num at hc2
    linarith only [h2, hgt, hc2]
  have hR_upper : R < 2302 / 10000 := by
    have hg_low : (17548 : ℝ) / 10000 < g := by
      dsimp [g]
      rw [lt_div_iff₀ h1c2]
      have hc2_low : ((754877 : ℝ) / 1000000) ^ 2 < c ^ 2 := by nlinarith only [hc0, hc_lower]
      norm_num at hc2_low
      linarith only [hc_lower, hc2_low]
    have hg2 : ((17548 : ℝ) / 10000) ^ 2 < g ^ 2 := by nlinarith only [hg_low]
    norm_num at hg2
    have hR' : R = 1 - g ^ 2 / 4 := hR_def
    linarith only [hR', hg2]
  exact ⟨hc_lower, hc_upper, hR_upper⟩

private lemma smythCaseTwo_case_le {c x z s R : ℝ}
    (hc0 : 0 < c) (hs : 0 ≤ s)
    (hc_low : (754877 : ℝ) / 1000000 < c) (hc_high : c ≤ (781 : ℝ) / 1000)
    (hR_up : R < 2302 / 10000)
    (h2x : 2 * x ^ 2 + s + z ^ 2 ≤ R)
    (hL : c - (1 + c ^ 2) * x - c * s ≤ 2 * (1 - c ^ 2) * z) : False := by
  have hcs_sum : c * (1 - s) ≤ (1 + c ^ 2) * x + 2 * (1 - c ^ 2) * z := by linarith only [hL]
  have hs1 : s ≤ R := by nlinarith only [sq_nonneg x, sq_nonneg z, h2x]
  have hcs_pos : 0 < c * (1 - s) := mul_pos hc0 (by linarith only [hs1, hR_up])
  have hcs_sq : c ^ 2 * (1 - s) ^ 2 ≤
      ((1 + c ^ 2) ^ 2 / 2 + 4 * (1 - c ^ 2) ^ 2) * (2 * x ^ 2 + z ^ 2) := by
    have hsq1 : c ^ 2 * (1 - s) ^ 2 ≤ ((1 + c ^ 2) * x + 2 * (1 - c ^ 2) * z) ^ 2 := by
      nlinarith only [hcs_pos, hcs_sum]
    have hid : ((1 + c ^ 2) ^ 2 / 2 + 4 * (1 - c ^ 2) ^ 2) * (2 * x ^ 2 + z ^ 2) -
        ((1 + c ^ 2) * x + 2 * (1 - c ^ 2) * z) ^ 2 =
        ((1 + c ^ 2) * z - 4 * (1 - c ^ 2) * x) ^ 2 / 2 := by ring
    nlinarith only [hsq1, hid, sq_nonneg ((1 + c ^ 2) * z - 4 * (1 - c ^ 2) * x)]
  have hcoef_le : (1 + c ^ 2) ^ 2 / 2 + 4 * (1 - c ^ 2) ^ 2 ≤ 204 / 100 := by
    have hc2_up : c ^ 2 ≤ (781 / 1000 : ℝ) ^ 2 := by nlinarith only [hc0, hc_high]
    have hc2_lo : (754877 / 1000000 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith only [hc0, hc_low]
    have hsq1 : (1 + c ^ 2) ^ 2 ≤ (1 + (781 / 1000 : ℝ) ^ 2) ^ 2 := by
      nlinarith only [hc2_up, hc2_lo]
    have hsq2 : (1 - c ^ 2) ^ 2 ≤ (1 - (754877 / 1000000 : ℝ) ^ 2) ^ 2 := by
      nlinarith only [hc2_up, hc2_lo]
    norm_num at hsq1 hsq2
    linarith only [hsq1, hsq2]
  have hc_sq_low : (569 : ℝ) / 1000 ≤ c ^ 2 := by
    have : (754877 / 1000000 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith only [hc0, hc_low]
    norm_num at this
    linarith only [this]
  have h2xz_nonneg : 0 ≤ 2 * x ^ 2 + z ^ 2 := by positivity
  have h2xz_le : 2 * x ^ 2 + z ^ 2 ≤ 2302 / 10000 - s := by linarith only [h2x, hR_up]
  have hprod_le : c ^ 2 * (1 - s) ^ 2 ≤ (204 / 100 : ℝ) * (2302 / 10000 - s) := by
    have h1 := mul_le_mul hcoef_le h2xz_le h2xz_nonneg (by norm_num)
    exact hcs_sq.trans h1
  have hquad_s : (569 : ℝ) / 1000 * (1 - s) ^ 2 ≤ c ^ 2 * (1 - s) ^ 2 := by
    nlinarith only [hc_sq_low, sq_nonneg (1 - s)]
  nlinarith only [hs, sq_nonneg s, hprod_le, hquad_s]

/-- **Smyth Case 2 Parseval–Cauchy–Schwarz contradiction**: for `c^3 + c^2 > 1` (`c < 1`),
`g = c / (1 - c^2)`, and `R = 1 - g^2 / 4`, the joint constraints
`x^2 + s + y^2 + w₁ + z^2 + w₂ ≤ R`, `c - (1 + c^2) * x - c * s ≤ 2 * (1 - c^2) * z`, and
(when `x ≥ y`) `(g / 2)^2 * (x - y)^2 ≤ 2 * (s + y^2 + 2 * w₁) * (z^2 + w₂)` are unsatisfiable for
nonnegative reals. -/
theorem smythCaseTwo_parseval_contradiction {c x y z s w₁ w₂ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hc_cube : 1 < c ^ 3 + c ^ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z) (hs : 0 ≤ s) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hR : x ^ 2 + s + y ^ 2 + w₁ + z ^ 2 + w₂ ≤ 1 - (c / (1 - c ^ 2)) ^ 2 / 4)
    (hL : c - (1 + c ^ 2) * x - c * s ≤ 2 * (1 - c ^ 2) * z)
    (hQ : y ≤ x →
      ((c / (1 - c ^ 2)) / 2) ^ 2 * (x - y) ^ 2 ≤ 2 * (s + y ^ 2 + 2 * w₁) * (z ^ 2 + w₂)) :
    False := by
  -- Step 1: Bound `c` and `R` from `c^3 + c^2 > 1` and `R ≥ 0`; rule out `x ≤ y`
  set g : ℝ := c / (1 - c ^ 2)
  set R : ℝ := 1 - g ^ 2 / 4
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith only [hc0, hc1]
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ x ^ 2 + s + y ^ 2 + w₁ + z ^ 2 + w₂ := by positivity
    linarith only [this, hR]
  obtain ⟨hc_lower, hc_upper, hR_upper⟩ := smythCaseTwo_c_bounds hc0 hc1 hc_cube hR_nonneg rfl
  by_cases hxy : x ≤ y
  · have h2x : 2 * x ^ 2 + s + z ^ 2 ≤ R := by
      have : x ^ 2 ≤ y ^ 2 := by nlinarith only [hx, hy, hxy]
      linarith only [hR, this, hw₁, hw₂]
    exact smythCaseTwo_case_le hc0 hs hc_lower hc_upper hR_upper h2x hL
  · -- Step 2: When `y < x`, bound `2 (s + y^2 + 2 w₁) (z^2 + w₂)` by `(U - 3/2 * z^2)^2`
    push Not at hxy
    have hQ_sq := hQ hxy.le
    set U : ℝ := 2 * R - 2 * x ^ 2 - s - y ^ 2
    set v : ℝ := z ^ 2 + w₂
    have hv_ge : z ^ 2 ≤ v := by linarith only [hw₂]
    have hw1_le : w₁ ≤ R - x ^ 2 - s - y ^ 2 - v := by linarith only [hR]
    have hU_nonneg : 0 ≤ U := by
      dsimp [U]; linarith only [hR, hs, sq_nonneg y, hw₁, sq_nonneg z, hw₂]
    have hA_le : s + y ^ 2 + 2 * w₁ ≤ U - 2 * v := by dsimp [U]; linarith only [hw1_le]
    have hB_nonneg : 0 ≤ v := by positivity
    have hprod_bd : 2 * (s + y ^ 2 + 2 * w₁) * v ≤ (U - 3 / 2 * z ^ 2) ^ 2 := by
      have h1 : 2 * (s + y ^ 2 + 2 * w₁) * v ≤ 2 * (U - 2 * v) * v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by norm_num)) hB_nonneg
      by_cases h4z : 4 * z ^ 2 ≤ U
      · have h2 : 2 * (U - 2 * v) * v ≤ (U / 2) ^ 2 := by
          have hid : (U / 2) ^ 2 - 2 * (U - 2 * v) * v = (U / 2 - 2 * v) ^ 2 := by ring
          linarith only [hid, sq_nonneg (U / 2 - 2 * v)]
        have h3 : U / 2 ≤ U - 3 / 2 * z ^ 2 := by linarith only [h4z, hU_nonneg]
        have h4 : (U / 2) ^ 2 ≤ (U - 3 / 2 * z ^ 2) ^ 2 := by nlinarith only [hU_nonneg, h3]
        linarith only [h1, h2, h4]
      · push Not at h4z
        have h2 : 2 * (U - 2 * v) * v ≤ 2 * (U - 2 * z ^ 2) * z ^ 2 := by
          have hid : 2 * (U - 2 * z ^ 2) * z ^ 2 - 2 * (U - 2 * v) * v =
              2 * (v - z ^ 2) * (2 * v + 2 * z ^ 2 - U) := by ring
          have hfac : 0 ≤ 2 * (v - z ^ 2) * (2 * v + 2 * z ^ 2 - U) :=
            mul_nonneg (by linarith only [hv_ge]) (by linarith only [h4z, hv_ge])
          linarith only [hid, hfac]
        have h3 : 2 * (U - 2 * z ^ 2) * z ^ 2 ≤ (U - 3 / 2 * z ^ 2) ^ 2 := by
          have hid : (U - 3 / 2 * z ^ 2) ^ 2 - 2 * (U - 2 * z ^ 2) * z ^ 2 =
              (U - 5 / 2 * z ^ 2) ^ 2 := by ring
          linarith only [hid, sq_nonneg (U - 5 / 2 * z ^ 2)]
        linarith only [h1, h2, h3]
    -- Step 3: Complete the square in `y` to eliminate `y`
    have hU32_nonneg : 0 ≤ U - 3 / 2 * z ^ 2 := by
      have : 2 * z ^ 2 ≤ U := by dsimp [U]; linarith only [hR, hs, sq_nonneg y, hw₁, hw₂]
      linarith only [this, sq_nonneg z]
    have hgx_nonneg : 0 ≤ (g / 2) * (x - y) := mul_nonneg (by positivity) (by linarith only [hxy])
    have hquad_lin : (g / 2) * (x - y) ≤ U - 3 / 2 * z ^ 2 := by
      rw [← mul_pow] at hQ_sq
      have hsq : ((g / 2) * (x - y)) ^ 2 ≤ (U - 3 / 2 * z ^ 2) ^ 2 := hQ_sq.trans hprod_bd
      nlinarith only [hgx_nonneg, hU32_nonneg, hsq]
    have hcomb : 3 * x ^ 2 + (g / 2) * x + 2 * s + 5 / 2 * z ^ 2 ≤ 3 - 23 / 32 * g ^ 2 := by
      have hy_expand : -g ^ 2 / 32 ≤ 2 * y ^ 2 - (g / 2) * y := by
        have hid : 2 * y ^ 2 - (g / 2) * y + g ^ 2 / 32 = 2 * (y - g / 8) ^ 2 := by ring
        linarith only [hid, sq_nonneg (y - g / 8)]
      have hR_eq : 3 * R = 3 - 3 / 4 * g ^ 2 := by dsimp [R]; ring
      have hquad' : 2 * x ^ 2 + (g / 2) * x + s + y ^ 2 - (g / 2) * y + 3 / 2 * z ^ 2 ≤
          2 * R := by
        dsimp [U] at hquad_lin; linarith only [hquad_lin]
      linarith only [hR, hw₁, hw₂, hquad', hy_expand, hR_eq]
    -- Step 4: Subtract `μ = 37/20` times the linear constraint and apply `smythCaseTwo_poly_pos`
    set μ : ℝ := 37 / 20
    have hμ_s : 0 ≤ (2 - μ * c) * s := mul_nonneg (by dsimp [μ]; linarith only [hc_upper]) hs
    have hμ_x : -((μ * (1 + c ^ 2) - g / 2) ^ 2 / 12) ≤
        3 * x ^ 2 + (g / 2 - μ * (1 + c ^ 2)) * x := by
      have hid : 3 * x ^ 2 + (g / 2 - μ * (1 + c ^ 2)) * x + (μ * (1 + c ^ 2) - g / 2) ^ 2 / 12 =
          3 * (x + (g / 2 - μ * (1 + c ^ 2)) / 6) ^ 2 := by ring
      linarith only [hid, sq_nonneg (x + (g / 2 - μ * (1 + c ^ 2)) / 6)]
    have hμ_z : -(2 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 2) ≤
        5 / 2 * z ^ 2 - 2 * μ * (1 - c ^ 2) * z := by
      have hid : 5 / 2 * z ^ 2 - 2 * μ * (1 - c ^ 2) * z + 2 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 2 =
          5 / 2 * (z - 2 / 5 * μ * (1 - c ^ 2)) ^ 2 := by ring
      linarith only [hid, sq_nonneg (z - 2 / 5 * μ * (1 - c ^ 2))]
    have hlb_le : μ * c - (μ * (1 + c ^ 2) - g / 2) ^ 2 / 12 -
        2 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 2 ≤ 3 - 23 / 32 * g ^ 2 := by
      have hlin : 0 ≤ μ * (2 * (1 - c ^ 2) * z + (1 + c ^ 2) * x + c * s - c) :=
        mul_nonneg (by norm_num [μ]) (by linarith only [hL])
      have hadd := add_le_add (add_le_add (add_le_add hμ_x hμ_z) hμ_s) hlin
      calc μ * c - (μ * (1 + c ^ 2) - g / 2) ^ 2 / 12 - 2 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 2
          = (-((μ * (1 + c ^ 2) - g / 2) ^ 2 / 12) + -(2 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 2) +
              0 + 0) + μ * c := by ring
        _ ≤ ((3 * x ^ 2 + (g / 2 - μ * (1 + c ^ 2)) * x) +
              (5 / 2 * z ^ 2 - 2 * μ * (1 - c ^ 2) * z) + (2 - μ * c) * s +
              μ * (2 * (1 - c ^ 2) * z + (1 + c ^ 2) * x + c * s - c)) + μ * c :=
            add_le_add hadd le_rfl
        _ = 3 * x ^ 2 + (g / 2) * x + 2 * s + 5 / 2 * z ^ 2 := by ring
        _ ≤ 3 - 23 / 32 * g ^ 2 := hcomb
    have hclear : 0 ≤ 12 * (1 - c ^ 2) ^ 2 := by positivity
    have hpoly_le : (12 * μ * c * (1 - c ^ 2) ^ 2 -
        (μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2) ^ 2 -
        24 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 4) -
        (36 * (1 - c ^ 2) ^ 2 - 12 * (23 / 32) * c ^ 2) ≤ 0 := by
      have heq1 : (μ * (1 + c ^ 2) - g / 2) ^ 2 * (1 - c ^ 2) ^ 2 =
          (μ * (1 + c ^ 2) * (1 - c ^ 2) - c / 2) ^ 2 := by
        dsimp [g]; field_simp [h1c2.ne']
      have heq2 : (23 / 32 : ℝ) * g ^ 2 * (1 - c ^ 2) ^ 2 = (23 / 32 : ℝ) * c ^ 2 := by
        dsimp [g]; field_simp [h1c2.ne']
      have hmul := mul_le_mul_of_nonneg_right hlb_le hclear
      have hexp : (μ * c - (μ * (1 + c ^ 2) - g / 2) ^ 2 / 12 - 2 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 2) *
          (12 * (1 - c ^ 2) ^ 2) - (3 - 23 / 32 * g ^ 2) * (12 * (1 - c ^ 2) ^ 2) =
          (12 * μ * c * (1 - c ^ 2) ^ 2 -
            (μ * (1 + c ^ 2) - g / 2) ^ 2 * (1 - c ^ 2) ^ 2 -
            24 / 5 * μ ^ 2 * (1 - c ^ 2) ^ 4) -
          (36 * (1 - c ^ 2) ^ 2 - 12 * ((23 / 32 : ℝ) * g ^ 2 * (1 - c ^ 2) ^ 2)) := by ring
      linarith only [hmul, hexp, heq1, heq2]
    exact absurd hpoly_le (not_le_of_gt (smythCaseTwo_poly_pos hc_lower.le hc_upper))

end PaperLib.NumberTheory.MahlerMeasure
