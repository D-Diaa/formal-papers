/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AlgebraicPuiseux.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.ParameterSeries
import TauCeti.Analysis.Polynomial.Puiseux.Laurent.Factorization
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Convergent complex Puiseux expansions and Cauchy coefficient bounds

This module bridges the analytic nonmonic Puiseux factorization theorem
(`TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_laurent`) with the algebraic Puiseux and
Galois-bound infrastructure in `PaperLib.Analysis.Complex.AlgebraicPuiseux.Basic`, proved under
standard Lean axioms.

## Main declarations

* `PaperLib.Complex.eqOn_zero_of_eqOn_ball_sdiff_zero`,
  `PaperLib.Complex.taylorSeries_eq_zero_of_eqOn_ball_sdiff_zero`,
  `PaperLib.Complex.laurent_taylorSeries_eq_zero_of_eqOn_ball_sdiff_zero`,
  `PaperLib.Complex.powerSeries_eq_zero_of_tsum_eq_zero_on_ball_sdiff`,
  `PaperLib.Complex.laurent_eq_zero_of_tsum_eq_zero_on_ball_sdiff`: punctured-disc vanishing forces
  formal Taylor and Laurent series at `0` to vanish identically.
* `PaperLib.Complex.cauchy_coeff_bound_of_analyticOnNhd`,
  `PaperLib.Complex.exists_cauchy_coeff_bound_of_analyticOnNhd`: Cauchy integral coefficient bounds
  and power-series convergence on interior discs for functions analytic on `Metric.ball 0 R'`.
* `PaperLib.Polynomial.isRoot_bivariateLift_of_analyticOnNhd`: translates analytic Laurent-branch
  vanishing into a formal root of `PaperLib.Polynomial.bivariateLift` in `ℂ⸨X⸩`.
* `PaperLib.Polynomial.exists_convergent_puiseux_at_infty`: complete convergent complex Puiseux
  splitting at `∞` for `f : ℂ[X][Y]` separable over `ℂ(X)`, with Cauchy geometric coefficient
  growth.
* `PaperLib.Polynomial.exists_convergent_algebraic_puiseux_at_infty`,
  `PaperLib.Polynomial.exists_convergent_puiseux_at_infty_of_isAlgebraic`: algebraic-coefficient
  specializations over `[Field K₀] [CharZero K₀] [Algebra K₀ ℂ]`, including Galois finiteness and
  degree bounds (`≤ d` per branch, `∣ d!` jointly) and coefficients in `algebraicClosure ℚ ℂ`.
* `PaperLib.Polynomial.exists_perm_roots_bivariateLift_recipX_factorial`: identifies the analytic
  Laurent branches with a permutation of the algebraic roots from
  `PaperLib.Polynomial.exists_roots_bivariateLift_recipX_factorial`.
* `PaperLib.Polynomial.sq_sub_X_convergent_puiseux`,
  `PaperLib.Polynomial.pole_series_convergent_puiseux`: concrete convergent Puiseux expansions for
  `Y ^ 2 - C X` and `C (X - 1) * Y - 1` over `ℚ`.

## References

* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris,
  *Geometry of Algebraic Curves. Volume I* (1985), doi:10.1007/978-1-4757-5323-3.
* F. Kirwan, *Complex Algebraic Curves* (1992), doi:10.1017/cbo9780511623929.
* W. Rudin, *Real and Complex Analysis* (3rd ed., 1987).
-/

public section

open scoped LaurentSeries PowerSeries Polynomial.Bivariate NNReal ENNReal
open Filter Function Metric Set Topology

namespace PaperLib.Complex

/-! ### Analytic-to-formal vanishing and Cauchy coefficient bounds -/

/-- If `f : ℂ → ℂ` is analytic on `Metric.ball 0 R` (`0 < R`) and vanishes on `ball 0 R \ {0}`,
then `f` vanishes on all of `Metric.ball 0 R`. -/
theorem eqOn_zero_of_eqOn_ball_sdiff_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hzero : Set.EqOn f 0 (Metric.ball 0 R \ {0})) :
    Set.EqOn f 0 (Metric.ball 0 R) := by
  intro t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · have hmem : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) R \ {0}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (R / 2) (ε / 2)
      have hδpos : 0 < δ := lt_min (half_pos hR) (half_pos hε)
      refine ⟨(δ : ℂ), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, _root_.Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
        exact (min_le_left _ _).trans_lt (half_lt_self hR)
      · simpa [_root_.Complex.ofReal_eq_zero] using hδpos.ne'
      · rw [dist_zero_left, _root_.Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
    have hnb : NeBot (𝓝[Metric.ball (0 : ℂ) R \ {0}] 0) :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem
    have hcont : Tendsto f (𝓝[Metric.ball (0 : ℂ) R \ {0}] 0) (𝓝 (f 0)) :=
      (hf 0 (mem_ball_self hR)).continuousAt.continuousWithinAt
    have hconst : Tendsto f (𝓝[Metric.ball (0 : ℂ) R \ {0}] 0) (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr'
        ((eventually_nhdsWithin_of_forall hzero).mono fun _ hy ↦ hy.symm)
    exact tendsto_nhds_unique hcont hconst
  · exact hzero ⟨ht, ht0⟩

/-- If `f : ℂ → ℂ` is analytic on `Metric.ball 0 R` (`0 < R`) and vanishes on `ball 0 R \ {0}`,
then its formal Taylor series `TauCeti.taylorSeries f 0` vanishes identically. -/
theorem taylorSeries_eq_zero_of_eqOn_ball_sdiff_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hzero : Set.EqOn f 0 (Metric.ball 0 R \ {0})) :
    TauCeti.taylorSeries f 0 = 0 := by
  have heq : f =ᶠ[𝓝 0] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR)
      (eqOn_zero_of_eqOn_ball_sdiff_zero hR hf hzero)
  rw [TauCeti.taylorSeries_congr heq]
  exact (TauCeti.taylorSeries_const (𝕜 := ℂ) (0 : ℂ)).trans (map_zero _)

/-- If `f : ℂ → ℂ` is analytic on `Metric.ball 0 R` (`0 < R`), vanishes on `ball 0 R \ {0}`, and
has formal multilinear series `p` at `0`, then `p = 0`. -/
theorem hasFPowerSeriesAt_eq_zero_of_eqOn_ball_sdiff_zero {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hzero : Set.EqOn f 0 (Metric.ball 0 R \ {0}))
    (hp : HasFPowerSeriesAt f p 0) : p = 0 :=
  hp.eq_zero_of_eventually
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hR)
      (eqOn_zero_of_eqOn_ball_sdiff_zero hR hf hzero))

/-- If `g : ℂ → ℂ` is analytic on `Metric.ball 0 R` (`0 < R`) and `t ^ e * g t = 0` on
`ball 0 R \ {0}` for some `e : ℤ`, then `g` vanishes on `ball 0 R`, `TauCeti.taylorSeries g 0 = 0`,
and the formal Laurent series `X ^ e * ofPowerSeries (taylorSeries g 0)` vanishes in `ℂ⸨X⸩`. -/
theorem laurent_taylorSeries_eq_zero_of_eqOn_ball_sdiff_zero {g : ℂ → ℂ} {e : ℤ} {R : ℝ}
    (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    (hzero : ∀ t ∈ Metric.ball (0 : ℂ) R \ {0}, t ^ e * g t = 0) :
    Set.EqOn g 0 (Metric.ball 0 R) ∧
      TauCeti.taylorSeries g 0 = 0 ∧
      HahnSeries.single e (1 : ℂ) *
        HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.taylorSeries g 0) = 0 := by
  have hg0 : Set.EqOn g 0 (Metric.ball 0 R \ {0}) := fun t ht ↦
    (mul_eq_zero.mp (hzero t ht)).resolve_left (zpow_ne_zero e ht.2)
  have htay : TauCeti.taylorSeries g 0 = 0 :=
    taylorSeries_eq_zero_of_eqOn_ball_sdiff_zero hR hg hg0
  refine ⟨eqOn_zero_of_eqOn_ball_sdiff_zero hR hg hg0, htay, ?_⟩
  rw [htay, map_zero, mul_zero]

/-- A formal power series `g : ℂ⟦X⟧` that converges at a positive radius `r` and sums to `0` on a
punctured disc `Metric.ball 0 R \ {0}` (`0 < R`) is identically zero. -/
theorem powerSeries_eq_zero_of_tsum_eq_zero_on_ball_sdiff {g : ℂ⟦X⟧} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r)
    (hg : Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k g‖ * r ^ k))
    (hzero : ∀ t ∈ Metric.ball (0 : ℂ) R \ {0}, ∑' k : ℕ, PowerSeries.coeff k g * t ^ k = 0) :
    g = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun k ↦ PowerSeries.coeff k g)
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  have hrpos : 0 < rnn := hr
  have hpr : (rnn : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_tendsto (r := rnn) (l := 0) ?_
    change Tendsto (fun k : ℕ ↦ ‖p k‖ * r ^ k) atTop (𝓝 0)
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hg.tendsto_atTop_zero
  have hp : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr hrpos) hpr)
  let R₁ : ℝ := min R r
  have hR₁ : 0 < R₁ := lt_min hR hr
  have hmem_eball : ∀ t ∈ Metric.ball (0 : ℂ) R₁, t ∈ Metric.eball (0 : ℂ) p.radius := by
    intro t ht
    rw [mem_ball_zero_iff] at ht
    have htr : ‖t‖ < r := ht.trans_le (min_le_right _ _)
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr ?_) hpr
    change (‖t‖₊ : ℝ) < (rnn : ℝ) at htr
    exact NNReal.coe_lt_coe.mp htr
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball 0 R₁) :=
    fun t ht ↦ hp.analyticAt_of_mem (hmem_eball t ht)
  have hsum_zero : Set.EqOn p.sum 0 (Metric.ball 0 R₁ \ {0}) := fun t ht ↦ by
    have htsum : p.sum t = ∑' k : ℕ, PowerSeries.coeff k g * t ^ k := by
      have hs := (hp.hasSum (hmem_eball t ht.1)).tsum_eq
      rw [zero_add] at hs
      rw [← hs]
      refine tsum_congr fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    rw [htsum]
    exact hzero t ⟨Metric.ball_subset_ball (min_le_left _ _) ht.1, ht.2⟩
  have hp0 : p = 0 := hasFPowerSeriesAt_eq_zero_of_eqOn_ball_sdiff_zero hR₁ han hsum_zero
    hp.hasFPowerSeriesAt
  ext k
  have hk := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k) hp0
  have hp_coeff : p.coeff k = PowerSeries.coeff k g :=
    FormalMultilinearSeries.coeff_ofScalars
  have hz_coeff : (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff k = 0 := by
    simp [FormalMultilinearSeries.coeff]
  rw [← hp_coeff, hk, hz_coeff, map_zero]

/-- A formal Laurent series supported in `k ≥ -(N : ℤ)` that converges on a punctured disc and
sums to `0` on `Metric.ball 0 R \ {0}` (`0 < R`) vanishes at every index `-(N : ℤ) + k`. -/
theorem laurent_eq_zero_of_tsum_eq_zero_on_ball_sdiff {c : ℤ → ℂ} {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r)
    (hc : Summable (fun k : ℕ ↦ ‖c (-(N : ℤ) + k)‖ * r ^ k))
    (hzero : ∀ t ∈ Metric.ball (0 : ℂ) R \ {0},
      ∑' k : ℕ, c (-(N : ℤ) + k) * t ^ (-(N : ℤ) + k : ℤ) = 0) :
    ∀ k : ℕ, c (-(N : ℤ) + k) = 0 := by
  let g : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ c (-(N : ℤ) + k)
  have hg : Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k g‖ * r ^ k) := by
    simpa [g] using hc
  have hg0 : ∀ t ∈ Metric.ball (0 : ℂ) R \ {0}, ∑' k : ℕ, PowerSeries.coeff k g * t ^ k = 0 := by
    intro t ht
    have hsum : ∑' k : ℕ, c (-(N : ℤ) + k) * t ^ (-(N : ℤ) + k : ℤ) =
        t ^ (-(N : ℤ)) * ∑' k : ℕ, PowerSeries.coeff k g * t ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [g, PowerSeries.coeff_mk]
      rw [zpow_add₀ ht.2, zpow_natCast]
      ring
    have hz := hzero t ht
    rw [hsum, mul_eq_zero] at hz
    exact hz.resolve_left (zpow_ne_zero _ ht.2)
  have hgeq := powerSeries_eq_zero_of_tsum_eq_zero_on_ball_sdiff hR hr hg hg0
  intro k
  have hk := congrArg (PowerSeries.coeff k) hgeq
  simpa [g] using hk

/-- **Cauchy coefficient growth on an interior disc.** If `g : ℂ → ℂ` is analytic on
`Metric.ball 0 R'`, then for any radius `r₁` with `0 < r₁ < R'`, its formal Taylor series
`TauCeti.taylorSeries g 0` converges to `g t` on `Metric.ball 0 r₁`, is absolutely summable there,
and has coefficient norms bounded by `M * r₁⁻¹ ^ k` for some constant `M ≥ 1`. -/
theorem cauchy_coeff_bound_of_analyticOnNhd {g : ℂ → ℂ} {R' r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R') (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R')) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ t ∈ Metric.ball 0 r₁,
        HasSum (fun k : ℕ ↦ PowerSeries.coeff k (TauCeti.taylorSeries g 0) * t ^ k) (g t)) ∧
      (∀ t ∈ Metric.ball 0 r₁,
        Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k (TauCeti.taylorSeries g 0) * t ^ k‖)) ∧
      (∀ k : ℕ, ‖PowerSeries.coeff k (TauCeti.taylorSeries g 0)‖ ≤ M * r₁⁻¹ ^ k) := by
  have hdiff : DifferentiableOn ℂ g (Metric.closedBall 0 r₁) :=
    hg.differentiableOn.mono (Metric.closedBall_subset_ball hr₁R)
  let r₁nn : ℝ≥0 := ⟨r₁, hr₁.le⟩
  have hp : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 r₁nn) 0 r₁nn :=
    hdiff.hasFPowerSeriesOnBall hr₁
  have hcont : ContinuousOn g (Metric.sphere 0 r₁) :=
    hdiff.continuousOn.mono Metric.sphere_subset_closedBall
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) r₁).exists_bound_of_continuousOn hcont
  let M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hM : ∀ z ∈ Metric.sphere (0 : ℂ) r₁, ‖g z‖ ≤ M :=
    fun z hz ↦ (hM₀ z hz).trans (le_max_right 1 M₀)
  have hcoeff_eq : ∀ k : ℕ,
      PowerSeries.coeff k (TauCeti.taylorSeries g 0) = (cauchyPowerSeries g 0 r₁nn).coeff k :=
    fun k ↦ hp.hasFPowerSeriesAt.coeff_taylorSeries k
  have hbound : ∀ k : ℕ, ‖PowerSeries.coeff k (TauCeti.taylorSeries g 0)‖ ≤ M * r₁⁻¹ ^ k := by
    intro k
    rw [hcoeff_eq k, FormalMultilinearSeries.coeff]
    have hop : ‖cauchyPowerSeries g 0 r₁nn k (fun _ ↦ (1 : ℂ))‖ ≤
        ‖cauchyPowerSeries g 0 r₁nn k‖ := by
      simpa only [norm_one, Finset.prod_const, Finset.card_fin, one_pow, mul_one] using
        (cauchyPowerSeries g 0 r₁nn k).le_opNorm (fun _ ↦ (1 : ℂ))
    exact hop.trans (TauCeti.norm_cauchyPowerSeries_le_of_bound hr₁ hM k)
  refine ⟨M, hM1, fun t ht ↦ ?_, fun t ht ↦ ?_, hbound⟩
  · have hte : t ∈ Metric.eball (0 : ℂ) r₁nn := by
      rw [mem_ball_zero_iff] at ht
      rw [mem_eball_zero_iff]
      refine ENNReal.coe_lt_coe.mpr ?_
      change (‖t‖₊ : ℝ) < (r₁nn : ℝ) at ht
      exact NNReal.coe_lt_coe.mp ht
    have hsum := hp.hasSum hte
    rw [zero_add] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hcoeff_eq k, smul_eq_mul, mul_comm]
  · rw [mem_ball_zero_iff] at ht
    let q : ℝ := ‖t‖ / r₁
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg t) hr₁.le
    have hq1 : q < 1 := (div_lt_one hr₁).mpr ht
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
    rw [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff k (TauCeti.taylorSeries g 0)‖ * ‖t‖ ^ k
        ≤ (M * r₁⁻¹ ^ k) * ‖t‖ ^ k := by gcongr; exact hbound k
      _ = M * q ^ k := by simp [q, div_eq_mul_inv, mul_pow]; ring

private lemma mul_pow_le_max_one_mul_pow {M lam : ℝ} (hM1 : 1 ≤ M) (hlam0 : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) : M * lam ^ k ≤ (max 1 (M * lam)) ^ k := by
  let lam' := max 1 (M * lam)
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  rcases le_or_gt lam 1 with hlam1 | _
  · calc M * lam ^ k ≤ M * lam ^ 1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlam0.le hlam1 hk) hM0.le
      _ = M * lam := by rw [pow_one]
      _ ≤ lam' := le_max_right 1 (M * lam)
      _ = lam' ^ 1 := (pow_one lam').symm
      _ ≤ lam' ^ k := pow_le_pow_right₀ (le_max_left 1 _) hk
  · have hMp : M ≤ M ^ k := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ k := pow_le_pow_right₀ hM1 hk
    calc M * lam ^ k ≤ M ^ k * lam ^ k := by gcongr
      _ = (M * lam) ^ k := (mul_pow M lam k).symm
      _ ≤ lam' ^ k := pow_le_pow_left₀ (mul_nonneg hM0.le hlam0.le) (le_max_right 1 _) k

/-- Existential Cauchy coefficient bound for a function analytic on `Metric.ball 0 R'`
(`0 < R'`), providing `r₁ ∈ (0, R')`, `M > 0`, `lam > 0`, and coefficients `c : ℕ → ℂ` with
`‖c k‖ ≤ M * lam ^ k` and `‖c k‖ ≤ (max 1 (max 1 M * lam)) ^ k` for `1 ≤ k`. -/
theorem exists_cauchy_coeff_bound_of_analyticOnNhd {g : ℂ → ℂ} {R' : ℝ} (hR' : 0 < R')
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R')) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < R' ∧ ∃ M > 0, ∃ lam > 0, ∃ c : ℕ → ℂ,
      (∀ t ∈ Metric.ball 0 r₁, HasSum (fun k ↦ c k * t ^ k) (g t)) ∧
      (∀ k : ℕ, ‖c k‖ ≤ M * lam ^ k) ∧
      (∀ k : ℕ, 1 ≤ k → ‖c k‖ ≤ (max 1 (max 1 M * lam)) ^ k) := by
  let r₁ := R' / 2
  have hr₁ : 0 < r₁ := half_pos hR'
  have hr₁R : r₁ < R' := half_lt_self hR'
  obtain ⟨M, hM1, hsum, -, hbound⟩ := cauchy_coeff_bound_of_analyticOnNhd hr₁ hr₁R hg
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let lam := r₁⁻¹
  have hlam0 : 0 < lam := inv_pos.mpr hr₁
  refine ⟨r₁, hr₁, hr₁R, M, hM0, lam, hlam0,
    fun k ↦ PowerSeries.coeff k (TauCeti.taylorSeries g 0), hsum, hbound, fun k hk ↦ ?_⟩
  rw [max_eq_right hM1]
  exact (hbound k).trans (mul_pow_le_max_one_mul_pow hM1 hlam0 hk)

end PaperLib.Complex

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Analytic-to-formal root bridge for bivariate polynomials -/

private lemma taylorSeries_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    TauCeti.taylorSeries (fun t ↦ ∑ i ∈ s, f i t) 0 =
      ∑ i ∈ s, TauCeti.taylorSeries (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.taylorSeries_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : AnalyticAt ℂ (fun t ↦ ∑ i ∈ s, f i t) 0 :=
      Finset.analyticAt_fun_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : TauCeti.taylorSeries (f a + fun t ↦ ∑ i ∈ s, f i t) 0 =
        TauCeti.taylorSeries (f a) 0 + TauCeti.taylorSeries (fun t ↦ ∑ i ∈ s, f i t) 0 :=
      TauCeti.taylorSeries_add (hf a (Finset.mem_insert_self a s)) hsum
    exact hadd.trans (congrArg (TauCeti.taylorSeries (f a) 0 + ·)
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma analyticAt_eval_pow (p : ℂ[X]) (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ ↦ p.eval (t ^ k)) z := by
  rw [show (fun t : ℂ ↦ p.eval (t ^ k)) =
      fun t : ℂ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (t ^ k) ^ i by
    ext t; exact Polynomial.eval_eq_sum_range (p := p) (t ^ k)]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦
    analyticAt_const.mul ((analyticAt_id.pow k).pow i)

private lemma taylorSeries_eval_pow (p : ℂ[X]) (k : ℕ) :
    TauCeti.taylorSeries (fun t : ℂ ↦ p.eval (t ^ k)) 0 =
      p.eval₂ PowerSeries.C (PowerSeries.X ^ k) := by
  have hid : TauCeti.taylorSeries (fun t : ℂ ↦ t) 0 = PowerSeries.X := by
    simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))
  have hpow : TauCeti.taylorSeries (fun t : ℂ ↦ t ^ k) 0 = PowerSeries.X ^ k := by
    have hfn : (fun t : ℂ ↦ t ^ k) = (fun t : ℂ ↦ t) ^ k := rfl
    have hid_an : AnalyticAt ℂ (fun t : ℂ ↦ t) 0 := analyticAt_id
    rw [hfn, TauCeti.taylorSeries_pow hid_an k, hid]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun t : ℂ ↦ (p + q).eval (t ^ k)) =
        (fun t : ℂ ↦ p.eval (t ^ k)) + fun t : ℂ ↦ q.eval (t ^ k) := by
      ext t; simp
    rw [hfun, TauCeti.taylorSeries_add (analyticAt_eval_pow p k 0) (analyticAt_eval_pow q k 0),
      hp, hq, Polynomial.eval₂_add]
  | monomial n a =>
    have hfun : (fun t : ℂ ↦ (Polynomial.monomial n a).eval (t ^ k)) =
        (fun _ : ℂ ↦ a) * (fun t : ℂ ↦ t ^ k) ^ n := by
      ext t; simp [Polynomial.eval_monomial]
    rw [hfun, TauCeti.taylorSeries_mul analyticAt_const ((analyticAt_id.pow k).pow n),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow (analyticAt_id.pow k) n, hpow,
      Polynomial.eval₂_monomial]

private lemma ofPowerSeries_eval₂_X_pow (p : ℂ[X]) (s : ℕ+) :
    HahnSeries.ofPowerSeries ℤ ℂ (p.eval₂ PowerSeries.C (PowerSeries.X ^ (s : ℕ))) =
      LaurentSeries.expand ℂ s (algebraMap ℂ[X] ℂ⸨X⸩ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | monomial n a =>
    have hC : (LaurentSeries.expand ℂ s) (algebraMap ℂ[X] ℂ⸨X⸩ (Polynomial.C a)) =
        HahnSeries.C a := by
      rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C,
        ← PowerSeries.algebraMap_eq, ← HahnSeries.algebraMap_apply', AlgHom.commutes,
        LaurentSeries.algebraMap_apply]
    have hX : (LaurentSeries.expand ℂ s) (algebraMap ℂ[X] ℂ⸨X⸩ Polynomial.X) =
        HahnSeries.single (s : ℤ) 1 := by
      rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, HahnSeries.ofPowerSeries_X,
        LaurentSeries.expand_single, mul_one]
    rw [eval₂_monomial, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    symm
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hC, hX,
      HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_comm (n : ℤ) (s : ℤ)]

/-- **Analytic-to-formal Laurent root bridge.** If `g : ℂ → ℂ` is analytic on `Metric.ball 0 R'`
(`0 < R'`) and `t ^ (-(N : ℤ)) * g t` is a root of `P.map (Polynomial.evalRingHom (t ^ s))`
for all `t ∈ Metric.ball 0 R' \ {0}`, then the formal Laurent series
`X ^ (-N) * ofPowerSeries (TauCeti.taylorSeries g 0)` is a root of `bivariateLift s P` in
`ℂ⸨X⸩`. -/
theorem isRoot_bivariateLift_of_analyticOnNhd {P : ℂ[X][Y]} {s : ℕ+} {N : ℕ} {R' : ℝ}
    (hR' : 0 < R') {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R'))
    (hroot : ∀ t ∈ Metric.ball (0 : ℂ) R' \ {0},
      (P.map (Polynomial.evalRingHom (t ^ (s : ℕ)))).eval (t ^ (-(N : ℤ)) * g t) = 0) :
    (bivariateLift s P).IsRoot
      (HahnSeries.single (-(N : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.taylorSeries g 0)) := by
  let d : ℕ := P.natDegree
  let H : ℂ → ℂ := fun t ↦ ∑ j ∈ Finset.range (d + 1),
    (P.coeff j).eval (t ^ (s : ℕ)) * (t ^ N) ^ (d - j) * (g t) ^ j
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 R') := fun t ht ↦
    Finset.analyticAt_fun_sum _ fun j _ ↦
      ((analyticAt_eval_pow (P.coeff j) s t).mul ((analyticAt_id.pow N).pow (d - j))).mul
        ((hg t ht).pow j)
  have hHzero : Set.EqOn H 0 (Metric.ball 0 R' \ {0}) := fun t ht ↦ by
    have hdeg_le : (P.map (Polynomial.evalRingHom (t ^ (s : ℕ)))).natDegree ≤ d :=
      natDegree_map_le
    have hev : (P.map (Polynomial.evalRingHom (t ^ (s : ℕ)))).eval (t ^ (-(N : ℤ)) * g t) =
        ∑ j ∈ Finset.range (d + 1),
          (P.coeff j).eval (t ^ (s : ℕ)) * (t ^ (-(N : ℤ)) * g t) ^ j := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have hmul : H t = (t ^ N) ^ d *
        (P.map (Polynomial.evalRingHom (t ^ (s : ℕ)))).eval (t ^ (-(N : ℤ)) * g t) := by
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (t ^ N) ^ d * (t ^ (-(N : ℤ))) ^ j = (t ^ N) ^ (d - j) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
        conv_lhs => rw [← Nat.sub_add_cancel hjd, pow_add, mul_assoc]
        rw [mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ ht.2)), mul_one]
      calc (P.coeff j).eval (t ^ (s : ℕ)) * (t ^ N) ^ (d - j) * (g t) ^ j
          = (P.coeff j).eval (t ^ (s : ℕ)) * ((t ^ N) ^ d * (t ^ (-(N : ℤ))) ^ j) *
              (g t) ^ j := by rw [hpow]
        _ = (t ^ N) ^ d * ((P.coeff j).eval (t ^ (s : ℕ)) * (t ^ (-(N : ℤ)) * g t) ^ j) := by
            rw [mul_pow]; ring
    rw [hmul, hroot t ht, mul_zero, Pi.zero_apply]
  have hTH : TauCeti.taylorSeries H 0 = 0 :=
    PaperLib.Complex.taylorSeries_eq_zero_of_eqOn_ball_sdiff_zero hR' hH hHzero
  have hg0 : AnalyticAt ℂ g 0 := hg 0 (Metric.mem_ball_self hR')
  have hTH_eq : TauCeti.taylorSeries H 0 = ∑ j ∈ Finset.range (d + 1),
      (P.coeff j).eval₂ PowerSeries.C (PowerSeries.X ^ (s : ℕ)) *
        (PowerSeries.X ^ N) ^ (d - j) * (TauCeti.taylorSeries g 0) ^ j := by
    have hsum_eq := taylorSeries_finset_sum (Finset.range (d + 1))
      (fun j t ↦ (P.coeff j).eval (t ^ (s : ℕ)) * (t ^ N) ^ (d - j) * (g t) ^ j)
      fun j _ ↦ ((analyticAt_eval_pow (P.coeff j) s 0).mul
        ((analyticAt_id.pow N).pow (d - j))).mul (hg0.pow j)
    refine hsum_eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hmul1 : TauCeti.taylorSeries
        (fun t : ℂ ↦ (P.coeff j).eval (t ^ (s : ℕ)) * (t ^ N) ^ (d - j) * (g t) ^ j) 0 =
        TauCeti.taylorSeries
          (fun t : ℂ ↦ (P.coeff j).eval (t ^ (s : ℕ)) * (t ^ N) ^ (d - j)) 0 *
          TauCeti.taylorSeries (g ^ j) 0 :=
      TauCeti.taylorSeries_mul
        ((analyticAt_eval_pow (P.coeff j) s 0).mul ((analyticAt_id.pow N).pow (d - j)))
        (hg0.pow j)
    have hmul2 : TauCeti.taylorSeries
        (fun t : ℂ ↦ (P.coeff j).eval (t ^ (s : ℕ)) * (t ^ N) ^ (d - j)) 0 =
        TauCeti.taylorSeries (fun t : ℂ ↦ (P.coeff j).eval (t ^ (s : ℕ))) 0 *
          TauCeti.taylorSeries (((fun t : ℂ ↦ t ^ N) : ℂ → ℂ) ^ (d - j)) 0 :=
      TauCeti.taylorSeries_mul (analyticAt_eval_pow (P.coeff j) s 0)
        ((analyticAt_id.pow N).pow (d - j))
    have hX : TauCeti.taylorSeries (fun t : ℂ ↦ t) 0 = PowerSeries.X := by
      simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))
    have hXN : TauCeti.taylorSeries (((fun t : ℂ ↦ t ^ N) : ℂ → ℂ) ^ (d - j)) 0 =
        (PowerSeries.X ^ N) ^ (d - j) := by
      have hfn : (fun t : ℂ ↦ t ^ N) = (fun t : ℂ ↦ t) ^ N := rfl
      rw [TauCeti.taylorSeries_pow (analyticAt_id.pow N) (d - j), hfn,
        TauCeti.taylorSeries_pow analyticAt_id N, hX]
    rw [hmul1, hmul2, taylorSeries_eval_pow, hXN, TauCeti.taylorSeries_pow hg0 j]
  have hof : ∑ j ∈ Finset.range (d + 1),
      (bivariateLift s P).coeff j * (HahnSeries.single (N : ℤ) (1 : ℂ)) ^ (d - j) *
        (HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.taylorSeries g 0)) ^ j = 0 := by
    have h0 := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (hTH_eq.symm.trans hTH)
    rw [map_zero, map_sum] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, ofPowerSeries_eval₂_X_pow,
      HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
      coeff_bivariateLift]
  rw [IsRoot, eval_eq_sum_range, natDegree_bivariateLift]
  have hmul_zero := congrArg (fun x : ℂ⸨X⸩ ↦ (HahnSeries.single (-(N : ℤ)) (1 : ℂ)) ^ d * x) hof
  rw [mul_zero, Finset.mul_sum] at hmul_zero
  rw [← hmul_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcancel : (HahnSeries.single (-(N : ℤ)) (1 : ℂ)) ^ d *
      (HahnSeries.single (N : ℤ) (1 : ℂ)) ^ (d - j) =
      (HahnSeries.single (-(N : ℤ)) (1 : ℂ)) ^ j := by
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le hjd, pow_add]
    rw [mul_assoc, ← mul_pow]
    have hinv : HahnSeries.single (-(N : ℤ)) (1 : ℂ) * HahnSeries.single (N : ℤ) (1 : ℂ) = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
    rw [hinv, one_pow, mul_one]
  calc (bivariateLift s P).coeff j *
        (HahnSeries.single (-(N : ℤ)) 1 *
          HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.taylorSeries g 0)) ^ j
      = (bivariateLift s P).coeff j *
          ((HahnSeries.single (-(N : ℤ)) 1) ^ d *
            (HahnSeries.single (N : ℤ) 1) ^ (d - j)) *
          (HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.taylorSeries g 0)) ^ j := by
          rw [hcancel, mul_pow]; ring
    _ = (HahnSeries.single (-(N : ℤ)) 1) ^ d *
          ((bivariateLift s P).coeff j * (HahnSeries.single (N : ℤ) 1) ^ (d - j) *
            (HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.taylorSeries g 0)) ^ j) := by ring

end PaperLib.Polynomial

/-! ### Complete convergent Puiseux splitting at infinity -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section Helpers

private lemma exists_nat_eval_ne_zero {f : ℂ[X][Y]} (hf : f ≠ 0) :
    ∃ c : ℕ, c ≤ f.natDegree ∧ f.eval (Polynomial.C (c : ℂ)) ≠ 0 := by
  classical
  let S : Finset ℂ[X] := (Finset.range (f.natDegree + 1)).image (fun k : ℕ ↦ Polynomial.C (k : ℂ))
  have hinj : Function.Injective (fun k : ℕ ↦ (Polynomial.C (k : ℂ) : ℂ[X])) := by
    intro a b hab
    exact Nat.cast_injective (Polynomial.C_injective hab)
  have hcardS : S.card = f.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcardR : f.roots.toFinset.card ≤ f.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
  have hnot : ¬ S ⊆ f.roots.toFinset := fun hsub ↦ by
    have hle := (Finset.card_le_card hsub).trans hcardR
    omega
  obtain ⟨p, hpS, hpR⟩ := Finset.not_subset.mp hnot
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hpS
  refine ⟨c, Nat.lt_succ_iff.mp (Finset.mem_range.mp hc), fun h0 ↦ hpR ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
  exact h0

private lemma natDegree_coeff_comp_X_add_C_le {R : Type*} [CommRing R] {m : ℕ} {f : R[X][Y]}
    (hm : ∀ j, (f.coeff j).natDegree ≤ m) (r : R) (j : ℕ) :
    ((f.comp (Polynomial.X + Polynomial.C (Polynomial.C r))).coeff j).natDegree ≤ m := by
  have hsum : f.comp (Polynomial.X + Polynomial.C (Polynomial.C r)) =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        Polynomial.C (f.coeff i) * (Polynomial.X + Polynomial.C (Polynomial.C r)) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  rw [hsum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  have hpow : (Polynomial.X + Polynomial.C (Polynomial.C r) : R[X][Y]) ^ i =
      ((Polynomial.X + Polynomial.C r : R[X]) ^ i).map Polynomial.C := by
    simp [Polynomial.map_pow, Polynomial.map_add]
  rw [Polynomial.coeff_C_mul, hpow, Polynomial.coeff_map]
  exact (Polynomial.natDegree_mul_le).trans (by simpa using hm i)

private lemma recipX_zero_map_C {R : Type*} [Semiring R] (p : R[X]) :
    recipX 0 (p.map (Polynomial.C : R →+* R[X])) = p.map Polynomial.C := by
  ext j k
  rw [coeff_recipX, Polynomial.coeff_map, Polynomial.coeff_reflect]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.pos_of_ne_zero hk)]

private lemma recipX_comp_X_add_C {R : Type*} [CommRing R] {m : ℕ} {f : R[X][Y]}
    (hm : ∀ j, (f.coeff j).natDegree ≤ m) (r : R) :
    recipX m (f.comp (Polynomial.X + Polynomial.C (Polynomial.C r))) =
      (recipX m f).comp (Polynomial.X + Polynomial.C (Polynomial.C r)) := by
  have hrecip_sum : ∀ (s : Finset ℕ) (g : ℕ → R[X][Y]),
      recipX m (∑ i ∈ s, g i) = ∑ i ∈ s, recipX m (g i) := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, recipX_add, ih]
  have hcomp_eq : ∀ (g : R[X][Y]),
      g.comp (Polynomial.X + Polynomial.C (Polynomial.C r)) =
        ∑ i ∈ Finset.range (g.natDegree + 1),
          Polynomial.C (g.coeff i) * (Polynomial.X + Polynomial.C (Polynomial.C r)) ^ i := by
    intro g
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow]
    simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  rw [hcomp_eq f, hcomp_eq (recipX m f), natDegree_recipX, hrecip_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (Polynomial.X + Polynomial.C (Polynomial.C r) : R[X][Y]) ^ i =
      ((Polynomial.X + Polynomial.C r : R[X]) ^ i).map Polynomial.C := by
    simp [Polynomial.map_pow, Polynomial.map_add]
  have hmC : ∀ j, ((Polynomial.C (f.coeff i) : R[X][Y]).coeff j).natDegree ≤ m := fun j ↦ by
    rcases j with _ | j <;> simp [hm i]
  have hm0 : ∀ j, ((((Polynomial.X + Polynomial.C r : R[X]) ^ i).map
      (Polynomial.C : R →+* R[X])).coeff j).natDegree ≤ 0 := fun j ↦ by
    rw [Polynomial.coeff_map, Polynomial.natDegree_C]
  rw [hpow, ← Nat.add_zero m, recipX_mul hmC hm0, Nat.add_zero, recipX_C, recipX_zero_map_C,
    coeff_recipX]

private lemma recipX_mapRingHom {R S : Type*} [Semiring R] [Semiring S]
    (σ : R →+* S) (m : ℕ) (f : R[X][Y]) :
    recipX m (f.map (Polynomial.mapRingHom σ)) =
      (recipX m f).map (Polynomial.mapRingHom σ) := by
  ext j k
  simp [coeff_recipX, Polynomial.coeff_reflect]

private lemma exists_factor_X_pow_mul_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ a : ℕ, ∃ q : ℂ[X], ∃ R : ℝ, 0 < R ∧
      p = Polynomial.X ^ a * q ∧ a ≤ p.natDegree ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, q.eval z ≠ 0 := by
  obtain ⟨q, hmul, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (0 : ℂ)
  let a := p.rootMultiplicity (0 : ℂ)
  have hpeq : p = Polynomial.X ^ a * q := by simpa [a] using hmul
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpeq ▸ hp)
  have hadeg : a ≤ p.natDegree := by
    rw [hpeq, ((Polynomial.monic_X (R := ℂ)).pow a).natDegree_mul' hq0,
      Polynomial.natDegree_X_pow]
    exact Nat.le_add_right a q.natDegree
  have hqev0 : q.eval 0 ≠ 0 := by
    intro h
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot.def] using h))
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), q.eval z ≠ 0 := q.continuous.continuousAt.eventually_ne hqev0
  obtain ⟨R, hR, hRball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨a, q, R, hR, hpeq, hadeg, fun z hz ↦ hRball (by simpa [dist_eq_norm] using hz)⟩

private lemma eq_leadingCoeff_mul_prod_of_inj_roots {K : Type*} [Field K]
    {P : K[X]} (hP : P ≠ 0) {y : Fin P.natDegree → K}
    (hinj : Function.Injective y) (hroots : ∀ i, P.IsRoot (y i)) :
    P = Polynomial.C P.leadingCoeff *
      ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (y i)) := by
  classical
  have hsub : (Finset.univ.image y).val ⊆ P.roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    obtain ⟨i, -, rfl⟩ := hz
    exact (Polynomial.mem_roots hP).mpr (hroots i)
  have hle_val : (Finset.univ.image y).val ≤ P.roots :=
    (Multiset.le_iff_subset (Finset.univ.image y).nodup).mpr hsub
  have hcard_img : (Finset.univ.image y).val.card = P.natDegree := by
    change (Finset.univ.image y).card = P.natDegree
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard_roots : P.roots.card = P.natDegree :=
    le_antisymm (Polynomial.card_roots' P) (hcard_img ▸ Multiset.card_le_card hle_val)
  have hroots_eq : P.roots = (Finset.univ.image y).val :=
    (Multiset.eq_of_le_of_card_le hle_val (by omega)).symm
  have hsplits : P.Splits := Polynomial.splits_iff_card_roots.mpr hcard_roots
  calc P = Polynomial.C P.leadingCoeff * (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
        hsplits.eq_prod_roots
    _ = Polynomial.C P.leadingCoeff *
          ∏ z ∈ Finset.univ.image y, (Polynomial.X - Polynomial.C z) := by
        rw [hroots_eq]; rfl
    _ = Polynomial.C P.leadingCoeff *
          ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (y i)) := by
        rw [Finset.prod_image (fun a _ b _ hab ↦ hinj hab)]

private lemma separable_map_ratFunc_complex {K₀ : Type*} [Field K₀] [Algebra K₀ ℂ]
    {f₀ : K₀[X][Y]} (hsep₀ : Separable (f₀.map (algebraMap K₀[X] (RatFunc K₀)))) :
    Separable ((f₀.map (Polynomial.mapRingHom (algebraMap K₀ ℂ))).map
      (algebraMap ℂ[X] (RatFunc ℂ))) := by
  have hrf₀ : f₀.map (algebraMap K₀[X] (RatFunc K₀)) ≠ 0 := hsep₀.ne_zero
  have hf₀ : f₀ ≠ 0 := fun h ↦ hrf₀ (by simp [h])
  have hinj_poly : Function.Injective (Polynomial.mapRingHom (algebraMap K₀ ℂ)) :=
    Polynomial.map_injective _ (algebraMap K₀ ℂ).injective
  let f : ℂ[X][Y] := f₀.map (Polynomial.mapRingHom (algebraMap K₀ ℂ))
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff hinj_poly).mpr hf₀
  have hrf : f.map (algebraMap ℂ[X] (RatFunc ℂ)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hf
  have hdiscr₀ : (f₀.map (algebraMap K₀[X] (RatFunc K₀))).discr ≠ 0 :=
    (Polynomial.discr_ne_zero_iff hrf₀).mpr hsep₀
  have hdiscr_base₀ : f₀.discr ≠ 0 := fun h ↦ by
    have heq := Polynomial.discr_map_of_natDegree_eq (algebraMap K₀[X] (RatFunc K₀))
      (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective K₀[X] (RatFunc K₀)) f₀)
    rw [h, map_zero] at heq
    exact hdiscr₀ heq
  have hdiscr_base : f.discr ≠ 0 := by
    have heq := Polynomial.discr_map_of_natDegree_eq (Polynomial.mapRingHom (algebraMap K₀ ℂ))
      (Polynomial.natDegree_map_eq_of_injective hinj_poly f₀)
    change f.discr = (Polynomial.mapRingHom (algebraMap K₀ ℂ)) f₀.discr at heq
    rw [heq]
    exact (map_ne_zero_iff _ hinj_poly).mpr hdiscr_base₀
  have hdiscr : (f.map (algebraMap ℂ[X] (RatFunc ℂ))).discr ≠ 0 := by
    have heq := Polynomial.discr_map_of_natDegree_eq (algebraMap ℂ[X] (RatFunc ℂ))
      (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) f)
    rw [heq]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hdiscr_base
  exact (Polynomial.discr_ne_zero_iff hrf).mp hdiscr

private lemma exists_puiseux_analytic_branches (f : ℂ[X][Y])
    (hsep : Separable (f.map (algebraMap ℂ[X] (RatFunc ℂ))))
    {m : ℕ} (hm : ∀ j, (f.coeff j).natDegree ≤ m) :
    let d : ℕ := f.natDegree
    let s : ℕ := d.factorial
    let v : ℤ := -(m * s : ℤ)
    ∃ R' : ℝ, 0 < R' ∧ ∃ h yBranch : Fin d → ℂ → ℂ,
      (∀ i : Fin d, AnalyticOnNhd ℂ (h i) (Metric.ball 0 R')) ∧
      (∀ i : Fin d, ∀ t ∈ Metric.ball (0 : ℂ) R' \ {0}, t ^ v * h i t = yBranch i t) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R' \ {0}, Function.Injective (fun i ↦ yBranch i t)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R' \ {0},
        ((recipX m f).map (Polynomial.evalRingHom (t ^ s))).coeff d ≠ 0) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R' \ {0},
        (recipX m f).map (Polynomial.evalRingHom (t ^ s)) =
          Polynomial.C (((recipX m f).map (Polynomial.evalRingHom (t ^ s))).coeff d) *
            ∏ i : Fin d, (Polynomial.X - Polynomial.C (yBranch i t))) := by
  intro d s v
  have hf0 : f ≠ 0 := fun h ↦ Polynomial.Separable.ne_zero (by simpa [h] using hsep) rfl
  obtain ⟨c, -, hc_ne⟩ := exists_nat_eval_ne_zero hf0
  let fS : ℂ[X][Y] := f.comp (Polynomial.X + Polynomial.C (Polynomial.C (c : ℂ)))
  have hfS_deg : fS.natDegree = d := by
    change (f.comp (Polynomial.X + Polynomial.C (Polynomial.C (c : ℂ)))).natDegree = d
    rw [← Polynomial.taylor_apply, Polynomial.natDegree_taylor]
  have hfS0 : fS ≠ 0 := fun h ↦ hc_ne <| by
    have hc0 : fS.coeff 0 = f.eval (Polynomial.C (c : ℂ)) := by
      change (f.comp (Polynomial.X + Polynomial.C (Polynomial.C (c : ℂ)))).coeff 0 = _
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, eval_add, eval_X, eval_C,
        zero_add]
    rw [← hc0, h, Polynomial.coeff_zero]
  have hfS_lead : fS.leadingCoeff = f.leadingCoeff := by
    change (f.comp (Polynomial.X + Polynomial.C (Polynomial.C (c : ℂ)))).leadingCoeff = _
    rw [← Polynomial.taylor_apply, Polynomial.leadingCoeff_taylor]
  have hfS_m : ∀ j, (fS.coeff j).natDegree ≤ m :=
    natDegree_coeff_comp_X_add_C_le hm (c : ℂ)
  have hsepS : Separable (fS.map (algebraMap ℂ[X] (RatFunc ℂ))) := by
    have hmap : fS.map (algebraMap ℂ[X] (RatFunc ℂ)) =
        (f.map (algebraMap ℂ[X] (RatFunc ℂ))).comp
          (Polynomial.X + Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (c : ℂ)))) := by
      simp [fS, Polynomial.map_comp]
    rw [hmap]
    exact Polynomial.separable_comp_X_add_C_iff.mpr hsep
  let P : ℂ[X][Y] := recipX m fS
  have hP_deg : P.natDegree = d := by rw [natDegree_recipX, hfS_deg]
  have hP0 : P ≠ 0 := (recipX_eq_zero_iff m).not.mpr hfS0
  have hPm : ∀ j, (P.coeff j).natDegree ≤ m := natDegree_coeff_recipX_le hfS_m
  have hsepP : Separable (P.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
    (separable_map_recipX_iff hfS_m).mpr hsepS
  have hP_lead0 : P.coeff d ≠ 0 := by
    rw [← hP_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hP_const0 : P.coeff 0 ≠ 0 := by
    rw [coeff_recipX, ne_eq, Polynomial.reflect_eq_zero_iff]
    intro h0
    apply hc_ne
    have hc0 : fS.coeff 0 = f.eval (Polynomial.C (c : ℂ)) := by
      change (f.comp (Polynomial.X + Polynomial.C (Polynomial.C (c : ℂ)))).coeff 0 = _
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, eval_add, eval_X, eval_C,
        zero_add]
    exact hc0 ▸ h0
  have hP_discr0 : P.discr ≠ 0 := by
    have hrfP0 : P.map (algebraMap ℂ[X] (RatFunc ℂ)) ≠ 0 := hsepP.ne_zero
    have hrf_discr : (P.map (algebraMap ℂ[X] (RatFunc ℂ))).discr ≠ 0 :=
      (Polynomial.discr_ne_zero_iff hrfP0).mpr hsepP
    have hdeg_map := Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) P
    rw [Polynomial.discr_map_of_natDegree_eq _ hdeg_map] at hrf_discr
    exact fun h ↦ hrf_discr (by rw [h, map_zero])
  obtain ⟨a, qLead, R₁, hR₁, hLead_eq, ha_le_deg, hqLead_ne⟩ :=
    exists_factor_X_pow_mul_ne_zero hP_lead0
  obtain ⟨c₀, qConst, R₂, hR₂, hConst_eq, -, hqConst_ne⟩ :=
    exists_factor_X_pow_mul_ne_zero hP_const0
  obtain ⟨aD, qDiscr, R₃, hR₃, hDiscr_eq, -, hqDiscr_ne⟩ :=
    exists_factor_X_pow_mul_ne_zero hP_discr0
  have ha_le_m : a ≤ m := ha_le_deg.trans (hPm d)
  let R : ℝ := min R₁ (min R₂ R₃)
  have hR : 0 < R := lt_min hR₁ (lt_min hR₂ hR₃)
  let U : Set ℂ := Metric.ball (0 : ℂ) 1
  let _ : ContractibleSpace U := Metric.contractibleSpace_ball one_pos
  let _ : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
  let F : ℂ × ℂ → ℂ[X] := fun b ↦ P.map (Polynomial.evalRingHom b.2)
  let uFn : ℂ × ℂ → ℂ := fun b ↦ qLead.eval b.2
  let vFn : ℂ × ℂ → ℂ := fun b ↦ qConst.eval b.2
  have hF_an : ∀ i ≤ d, AnalyticOnNhd ℂ (fun b ↦ (F b).coeff i) (U ×ˢ Metric.ball 0 R) := by
    intro i _ b _
    have hfn : (fun b : ℂ × ℂ ↦ (F b).coeff i) = fun b : ℂ × ℂ ↦ (P.coeff i).eval b.2 := by
      ext x; simp [F]
    rw [hfn]
    have hp_an : AnalyticAt ℂ (fun z : ℂ ↦ (P.coeff i).eval z) b.2 := by
      simpa using analyticAt_eval_pow (P.coeff i) 1 b.2
    exact hp_an.comp analyticAt_snd
  have hF_deg : ∀ b ∈ U ×ˢ (Metric.ball 0 R \ {0}), (F b).natDegree = d := by
    intro b hb
    have hbR₁ : b.2 ∈ Metric.ball 0 R₁ := Metric.ball_subset_ball (min_le_left _ _) hb.2.1
    have hl : (Polynomial.evalRingHom b.2) P.leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff, hP_deg, Polynomial.coe_evalRingHom, hLead_eq, eval_mul,
        eval_pow, eval_X]
      exact mul_ne_zero (pow_ne_zero a hb.2.2) (hqLead_ne b.2 hbR₁)
    simpa [F, hP_deg] using Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hl
  have hF_discr : ∀ b ∈ U ×ˢ (Metric.ball 0 R \ {0}), (F b).discr ≠ 0 := by
    intro b hb
    have hbR₃ : b.2 ∈ Metric.ball 0 R₃ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hb.2.1
    have hdeg_b : (F b).natDegree = P.natDegree := (hF_deg b hb).trans hP_deg.symm
    rw [show (F b).discr = (P.discr).eval b.2 from
      Polynomial.discr_map_of_natDegree_eq (Polynomial.evalRingHom b.2) hdeg_b]
    rw [hDiscr_eq, eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero aD hb.2.2) (hqDiscr_ne b.2 hbR₃)
  have hu_an : AnalyticOnNhd ℂ uFn (U ×ˢ Metric.ball 0 R) := fun b _ ↦ by
    have hq_an : AnalyticAt ℂ (fun z : ℂ ↦ qLead.eval z) b.2 := by
      simpa using analyticAt_eval_pow qLead 1 b.2
    exact hq_an.comp analyticAt_snd
  have hv_an : AnalyticOnNhd ℂ vFn (U ×ˢ Metric.ball 0 R) := fun b _ ↦ by
    have hq_an : AnalyticAt ℂ (fun z : ℂ ↦ qConst.eval z) b.2 := by
      simpa using analyticAt_eval_pow qConst 1 b.2
    exact hq_an.comp analyticAt_snd
  have hu0 : ∀ b ∈ U ×ˢ Metric.ball 0 R, uFn b ≠ 0 := fun b hb ↦
    hqLead_ne b.2 (Metric.ball_subset_ball (min_le_left _ _) hb.2)
  have hv0 : ∀ b ∈ U ×ˢ Metric.ball 0 R, vFn b ≠ 0 := fun b hb ↦
    hqConst_ne b.2 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hb.2)
  have hlead_eq : ∀ b ∈ U ×ˢ Metric.ball 0 R, (F b).coeff d = b.2 ^ a * uFn b := fun b _ ↦ by
    simp [F, uFn, hLead_eq]
  have hconst_eq : ∀ b ∈ U ×ˢ Metric.ball 0 R, (F b).coeff 0 = b.2 ^ c₀ * vFn b := fun b _ ↦ by
    simp [F, vFn, hConst_eq]
  obtain ⟨R', hR', hR'R, r, g, -, hg_an, hsplit_F, -⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_laurent
      Metric.isOpen_ball hR hF_an hF_deg hF_discr hu_an hu0 hv_an hv0 hlead_eq hconst_eq
  let h : Fin d → ℂ → ℂ := fun i t ↦
    t ^ (m * s - s * a) * g i (0, t) + (c : ℂ) * t ^ (m * s)
  let yBranch : Fin d → ℂ → ℂ := fun i t ↦ r i (0, t) + (c : ℂ)
  have hfd : fS.coeff d = f.coeff d := by
    have h1 : fS.coeff d = fS.leadingCoeff := by rw [Polynomial.leadingCoeff, hfS_deg]
    rw [h1, hfS_lead, Polynomial.leadingCoeff]
  have hlead_eq_d : ∀ t : ℂ, (F (0, t ^ s)).coeff d =
      ((recipX m f).map (Polynomial.evalRingHom (t ^ s))).coeff d := fun t ↦ by
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    dsimp only [F, P]
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, coeff_recipX, coeff_recipX, hfd]
  refine ⟨R', hR', h, yBranch, fun i t ht ↦ ?_, fun i t ht ↦ ?_, fun t ht i j hij ↦ ?_,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hg_slice : AnalyticAt ℂ (fun z : ℂ ↦ g i (0, z)) t :=
      ((hg_an i).1 (0, t) ⟨Metric.mem_ball_self one_pos, ht⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    exact ((analyticAt_id.pow _).mul hg_slice).add (analyticAt_const.mul (analyticAt_id.pow _))
  · have hgi := (hg_an i).2 (x := ((0 : ℂ), t)) ⟨Metric.mem_ball_self one_pos, ht⟩
    dsimp only [h, yBranch]
    rw [hgi]
    have hsm : s * a ≤ m * s := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right s ha_le_m
    have hpow1 : t ^ v * t ^ (m * s - s * a) * t ^ (s * a) = (1 : ℂ) := by
      have hexp : v + ((m * s - s * a : ℕ) : ℤ) + ((s * a : ℕ) : ℤ) = 0 := by
        dsimp only [v]; omega
      rw [← zpow_natCast t (m * s - s * a), ← zpow_natCast t (s * a),
        ← zpow_add₀ ht.2, ← zpow_add₀ ht.2, hexp, zpow_zero]
    have hpow2 : t ^ v * t ^ (m * s) = (1 : ℂ) := by
      rw [← zpow_natCast t (m * s), ← zpow_add₀ ht.2]
      simp [v]
    calc t ^ v * (t ^ (m * s - s * a) * (t ^ (s * a) * r i (0, t)) + (c : ℂ) * t ^ (m * s))
        = (t ^ v * t ^ (m * s - s * a) * t ^ (s * a)) * r i (0, t) +
            (c : ℂ) * (t ^ v * t ^ (m * s)) := by ring
      _ = r i (0, t) + (c : ℂ) := by rw [hpow1, hpow2, one_mul, mul_one]
  · exact (hsplit_F (0, t) ⟨Metric.mem_ball_self one_pos, ht⟩).1 (add_right_cancel hij)
  · have hts_ball : t ^ s ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_pow]
      have ht_lt : ‖t‖ < R' := by simpa [mem_ball_zero_iff] using ht.1
      exact (pow_lt_pow_left₀ ht_lt (norm_nonneg t) d.factorial_ne_zero).trans_le hR'R
    have hts_mem1 : t ^ s ∈ Metric.ball (0 : ℂ) R₁ :=
      Metric.ball_subset_ball (min_le_left _ _) hts_ball
    rw [← hlead_eq_d t]
    dsimp only [F]
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, hLead_eq, eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero a (pow_ne_zero s ht.2)) (hqLead_ne (t ^ s) hts_mem1)
  · have hfac := (hsplit_F (0, t) ⟨Metric.mem_ball_self one_pos, ht⟩).2
    have hP_comp : P = (recipX m f).comp (Polynomial.X + Polynomial.C (Polynomial.C (c : ℂ))) :=
      recipX_comp_X_add_C hm (c : ℂ)
    have hF_comp : F (0, t ^ s) =
        ((recipX m f).map (Polynomial.evalRingHom (t ^ s))).comp
          (Polynomial.X + Polynomial.C (c : ℂ)) := by
      simp [F, hP_comp, Polynomial.map_comp]
    have hcomp_back := congrArg (·.comp (Polynomial.X - Polynomial.C (c : ℂ))) hfac
    have hlhs : (F (0, t ^ s)).comp (Polynomial.X - Polynomial.C (c : ℂ)) =
        (recipX m f).map (Polynomial.evalRingHom (t ^ s)) := by
      rw [hF_comp, Polynomial.comp_assoc]
      simp [sub_add_cancel]
    rw [hlhs, hlead_eq_d t] at hcomp_back
    refine hcomp_back.trans ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp, Polynomial.sub_comp,
      Polynomial.X_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [yBranch, sub_sub, add_comm]

end Helpers

/-- **Complete convergent complex Puiseux splitting at infinity.** Let `f : ℂ[X][Y]` be
separable over `ℂ(X)`, with `d := f.natDegree`, `s := d!`, `X`-degree bound
`m := sup_{j ≤ d} deg_X(coeff_j f)`, and pole bound `v := -(m * s)`. Then there exist
`R₀ > 0`, `lam > 0`, and `d` pairwise distinct formal Laurent series `y : Fin d → ℂ⸨X⸩` such that:
1. `(y i).coeff k = 0` for all `k < v`, and `‖(y i).coeff k‖ ≤ lam ^ k` for all `k ≥ 1`;
2. `y i` is a root of `bivariateLift s.toPNat' (recipX m f)`, giving a complete splitting in
   `ℂ⸨X⸩[X]`;
3. for `0 < ‖t‖ < R₀`, each Laurent series `∑' k : ℕ, (y i).coeff (v + k) * t ^ (v + k : ℤ)`
   converges absolutely to `d` distinct complex roots of `f((t ^ s)⁻¹, Y)`;
4. conversely, whenever `0 < ‖x‖⁻¹ < R₀ ^ s`, `t ^ s = x⁻¹`, and
   `(f.map (evalRingHom x)).eval z = 0`, `z` equals one of these `d` convergent Puiseux
   branches at `t`. -/
theorem exists_convergent_puiseux_at_infty (f : ℂ[X][Y])
    (hsep : Separable (f.map (algebraMap ℂ[X] (RatFunc ℂ)))) :
    let d : ℕ := f.natDegree
    let s : ℕ := d.factorial
    let m : ℕ := (Finset.range (d + 1)).sup fun j ↦ (f.coeff j).natDegree
    let v : ℤ := -(m * s : ℤ)
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ y : Fin d → ℂ⸨X⸩,
      Function.Injective y ∧
      (∀ i : Fin d, (bivariateLift s.toPNat' (recipX m f)).IsRoot (y i)) ∧
      bivariateLift s.toPNat' (recipX m f) =
        Polynomial.C (bivariateLift s.toPNat' (recipX m f)).leadingCoeff *
          ∏ i : Fin d, (Polynomial.X - Polynomial.C (y i)) ∧
      (∀ i : Fin d, ∀ k : ℤ, k < v → (y i).coeff k = 0) ∧
      (∀ i : Fin d, ∀ k : ℤ, 1 ≤ k → ‖(y i).coeff k‖ ≤ lam ^ k) ∧
      (∀ i : Fin d, ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
        Summable (fun k : ℕ ↦ ‖(y i).coeff (v + k) * t ^ (v + k : ℤ)‖)) ∧
      (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
        Function.Injective (fun i : Fin d ↦ ∑' k : ℕ, (y i).coeff (v + k) * t ^ (v + k : ℤ)) ∧
        ∀ i : Fin d,
          (f.map (Polynomial.evalRingHom (t ^ s)⁻¹)).eval
            (∑' k : ℕ, (y i).coeff (v + k) * t ^ (v + k : ℤ)) = 0) ∧
      (∀ x t z : ℂ, 0 < ‖x‖⁻¹ → ‖x‖⁻¹ < R₀ ^ s → t ^ s = x⁻¹ →
        (f.map (Polynomial.evalRingHom x)).eval z = 0 →
        ∃ i : Fin d, z = ∑' k : ℕ, (y i).coeff (v + k) * t ^ (v + k : ℤ)) := by
  intro d s m v
  have hf0 : f ≠ 0 := fun h ↦ Polynomial.Separable.ne_zero (by simpa [h] using hsep) rfl
  have hm : ∀ j, (f.coeff j).natDegree ≤ m := fun j ↦ by
    by_cases hj : j ≤ d
    · exact Finset.le_sup (f := fun j ↦ (f.coeff j).natDegree)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj), Polynomial.natDegree_zero]
      exact Nat.zero_le m
  obtain ⟨R', hR', h, yBranch, hh_an, hyBranch_eq, hyBranch_inj, hlead_ne, hP_orig_split⟩ :=
    exists_puiseux_analytic_branches f hsep hm
  have hyBranch_root : ∀ i : Fin d, ∀ t ∈ Metric.ball (0 : ℂ) R' \ {0},
      ((recipX m f).map (Polynomial.evalRingHom (t ^ s))).eval (t ^ v * h i t) = 0 := by
    intro i t ht
    rw [hyBranch_eq i t ht, hP_orig_split t ht, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp
  let y : Fin d → ℂ⸨X⸩ := fun i ↦
    HahnSeries.single v (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.taylorSeries (h i) 0)
  have hy_root : ∀ i : Fin d, (bivariateLift s.toPNat' (recipX m f)).IsRoot (y i) := by
    intro i
    have hcoe : (s.toPNat' : ℕ) = s := PNat.toPNat'_coe d.factorial_pos
    have hroot_i : ∀ t ∈ Metric.ball (0 : ℂ) R' \ {0},
        ((recipX m f).map (Polynomial.evalRingHom (t ^ (s.toPNat' : ℕ)))).eval
          (t ^ (-((m * s : ℕ) : ℤ)) * h i t) = 0 := by
      simpa only [hcoe, v, Nat.cast_mul] using hyBranch_root i
    exact isRoot_bivariateLift_of_analyticOnNhd hR' (hh_an i) hroot_i
  let R₀ : ℝ := R' / 2
  have hR₀ : 0 < R₀ := half_pos hR'
  have hR₀R' : R₀ < R' := half_lt_self hR'
  have hcauchy : ∀ i : Fin d, ∃ M : ℝ, 1 ≤ M ∧
      (∀ t ∈ Metric.ball 0 R₀,
        HasSum (fun k : ℕ ↦ PowerSeries.coeff k (TauCeti.taylorSeries (h i) 0) * t ^ k)
          (h i t)) ∧
      (∀ t ∈ Metric.ball 0 R₀,
        Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k (TauCeti.taylorSeries (h i) 0) * t ^ k‖)) ∧
      (∀ k : ℕ, ‖PowerSeries.coeff k (TauCeti.taylorSeries (h i) 0)‖ ≤ M * R₀⁻¹ ^ k) :=
    fun i ↦ PaperLib.Complex.cauchy_coeff_bound_of_analyticOnNhd hR₀ hR₀R' (hh_an i)
  choose M hM1 hMsum hMsummable hMbound using hcauchy
  let Mall : ℝ := 1 + ∑ i : Fin d, M i
  have hM_le_all : ∀ i : Fin d, M i ≤ Mall := fun i ↦ by
    have hi : M i ≤ ∑ j : Fin d, M j :=
      Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (hM1 j)) (Finset.mem_univ i)
    linarith
  let Mshift : ℝ := max 1 (Mall * R₀⁻¹ ^ (m * s))
  have hMshift1 : 1 ≤ Mshift := le_max_left 1 _
  let lam : ℝ := max 1 (Mshift * R₀⁻¹)
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hy_coeff_lt : ∀ i : Fin d, ∀ k : ℤ, k < v → (y i).coeff k = 0 := by
    intro i k hk
    dsimp only [y]
    rw [HahnSeries.coeff_single_mul, one_mul, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    simp only [Nat.castOrderEmbedding_apply] at hn
    omega
  have hy_coeff_add : ∀ i : Fin d, ∀ k : ℕ,
      (y i).coeff (v + k) = PowerSeries.coeff k (TauCeti.taylorSeries (h i) 0) := by
    intro i k
    dsimp only [y]
    rw [HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_left,
      HahnSeries.ofPowerSeries_apply_coeff]
  have hy_tsum_eq : ∀ i : Fin d, ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
      (∑' k : ℕ, (y i).coeff (v + k) * t ^ (v + k : ℤ)) = yBranch i t := by
    intro i t ht0 htR₀
    have ht_ball : t ∈ Metric.ball (0 : ℂ) R₀ := by simpa [mem_ball_zero_iff] using htR₀
    have ht_ne : t ≠ 0 := norm_pos_iff.mp ht0
    have hsum : HasSum (fun k : ℕ ↦ (y i).coeff (v + k) * t ^ (v + k : ℤ)) (t ^ v * h i t) := by
      have h1 := (hMsum i t ht_ball).mul_left (t ^ v)
      refine h1.congr_fun fun k ↦ ?_
      rw [hy_coeff_add i k, zpow_add₀ ht_ne, zpow_natCast]
      ring
    rw [hsum.tsum_eq, hyBranch_eq i t ⟨Metric.ball_subset_ball hR₀R'.le ht_ball, ht_ne⟩]
  have hy_inj_t : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
      Function.Injective (fun i : Fin d ↦ ∑' k : ℕ, (y i).coeff (v + k) * t ^ (v + k : ℤ)) := by
    intro t ht0 htR₀ i j hij
    have ht_ball : t ∈ Metric.ball (0 : ℂ) R' \ {0} :=
      ⟨Metric.ball_subset_ball hR₀R'.le (by simpa [mem_ball_zero_iff] using htR₀),
        norm_pos_iff.mp ht0⟩
    dsimp only at hij
    rw [hy_tsum_eq i t ht0 htR₀, hy_tsum_eq j t ht0 htR₀] at hij
    exact hyBranch_inj t ht_ball hij
  have hy_inj : Function.Injective y := by
    intro i j hij
    let t₀ : ℂ := (R₀ / 2 : ℝ)
    have ht₀_norm : ‖t₀‖ = R₀ / 2 := by
      rw [_root_.Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR₀)]
    apply hy_inj_t t₀ (ht₀_norm ▸ half_pos hR₀) (ht₀_norm ▸ half_lt_self hR₀)
    simp [hij]
  have hlift_ne : bivariateLift s.toPNat' (recipX m f) ≠ 0 :=
    (bivariateLift_eq_zero_iff _).not.mpr ((recipX_eq_zero_iff m).not.mpr hf0)
  have hlift_deg : (bivariateLift s.toPNat' (recipX m f)).natDegree = d := by
    rw [natDegree_bivariateLift, natDegree_recipX]
  let yCast : Fin (bivariateLift s.toPNat' (recipX m f)).natDegree → ℂ⸨X⸩ :=
    fun i ↦ y (i.cast hlift_deg)
  have hyCast_inj : Function.Injective yCast := fun i j hij ↦
    Fin.cast_injective _ (hy_inj hij)
  have hsplit_lift : bivariateLift s.toPNat' (recipX m f) =
      Polynomial.C (bivariateLift s.toPNat' (recipX m f)).leadingCoeff *
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (y i)) := by
    have hfac := eq_leadingCoeff_mul_prod_of_inj_roots hlift_ne hyCast_inj
      fun i ↦ hy_root (i.cast hlift_deg)
    refine hfac.trans ?_
    congr 1
    exact (Fin.castOrderIso hlift_deg).toEquiv.prod_comp
      (fun i ↦ Polynomial.X - Polynomial.C (y i))
  refine ⟨R₀, hR₀, lam, hlam0, y, hy_inj, hy_root, hsplit_lift, hy_coeff_lt, ?_, ?_, ?_, ?_⟩
  · intro i k hk
    have hk_nonneg : 0 ≤ k := by omega
    have hk_pos : 1 ≤ k.toNat := by omega
    have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk_nonneg).symm
    have hadd_eq : k = v + ((k.toNat + m * s : ℕ) : ℤ) := by dsimp only [v]; omega
    conv_lhs => rw [hadd_eq, hy_coeff_add i (k.toNat + m * s)]
    conv_rhs => rw [hk_eq, zpow_natCast]
    calc ‖PowerSeries.coeff (k.toNat + m * s) (TauCeti.taylorSeries (h i) 0)‖
        ≤ M i * R₀⁻¹ ^ (k.toNat + m * s) := hMbound i (k.toNat + m * s)
      _ = (M i * R₀⁻¹ ^ (m * s)) * R₀⁻¹ ^ k.toNat := by rw [pow_add]; ring
      _ ≤ (Mall * R₀⁻¹ ^ (m * s)) * R₀⁻¹ ^ k.toNat := by gcongr; exact hM_le_all i
      _ ≤ Mshift * R₀⁻¹ ^ k.toNat := by gcongr; exact le_max_right 1 _
      _ ≤ lam ^ k.toNat :=
        PaperLib.Complex.mul_pow_le_max_one_mul_pow hMshift1 (inv_pos.mpr hR₀) hk_pos
  · intro i t ht0 htR₀
    have ht_ball : t ∈ Metric.ball (0 : ℂ) R₀ := by simpa [mem_ball_zero_iff] using htR₀
    have ht_ne : t ≠ 0 := norm_pos_iff.mp ht0
    refine ((hMsummable i t ht_ball).mul_left ‖t ^ v‖).congr fun k ↦ ?_
    rw [hy_coeff_add i k, zpow_add₀ ht_ne, zpow_natCast, norm_mul, norm_mul,
      norm_mul (t ^ v) (t ^ k)]
    ring
  · intro t ht0 htR₀
    refine ⟨hy_inj_t t ht0 htR₀, fun i ↦ ?_⟩
    have ht_ne : t ≠ 0 := norm_pos_iff.mp ht0
    have hts_ne : (t ^ s)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero s ht_ne)
    have ht_ball' : t ∈ Metric.ball (0 : ℂ) R' \ {0} :=
      ⟨Metric.ball_subset_ball hR₀R'.le (by simpa [mem_ball_zero_iff] using htR₀), ht_ne⟩
    have hrec_root : ((recipX m f).map (Polynomial.evalRingHom ((t ^ s)⁻¹)⁻¹)).eval
        (yBranch i t) = 0 := by
      rw [inv_inv, ← hyBranch_eq i t ht_ball']
      exact hyBranch_root i t ht_ball'
    rw [hy_tsum_eq i t ht0 htR₀, Polynomial.map_evalRingHom_eval,
      ← congrFun (Polynomial.coe_aevalAeval_eq_evalEval ((t ^ s)⁻¹ : ℂ) (yBranch i t)) f]
    rw [Polynomial.map_evalRingHom_eval,
      ← congrFun (Polynomial.coe_aevalAeval_eq_evalEval (((t ^ s)⁻¹)⁻¹ : ℂ) (yBranch i t))
        (recipX m f)] at hrec_root
    exact (aevalAeval_recipX_inv_eq_zero_iff hm hts_ne (yBranch i t)).mp hrec_root
  · intro x t z hx_pos hx_lt hts hfz
    have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hx_pos
    have ht_ne : t ≠ 0 := fun ht0 ↦ by
      rw [ht0, zero_pow d.factorial_ne_zero] at hts
      exact inv_ne_zero hx_ne hts.symm
    have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
    have htR₀ : ‖t‖ < R₀ := by
      have hpow_lt : ‖t‖ ^ s < R₀ ^ s := by
        rw [← norm_pow, hts, norm_inv]
        exact hx_lt
      exact (pow_lt_pow_iff_left₀ (norm_nonneg t) hR₀.le d.factorial_ne_zero).mp hpow_lt
    have ht_ball' : t ∈ Metric.ball (0 : ℂ) R' \ {0} :=
      ⟨Metric.ball_subset_ball hR₀R'.le (by simpa [mem_ball_zero_iff] using htR₀), ht_ne⟩
    have hrec_z : ((recipX m f).map (Polynomial.evalRingHom (t ^ s))).eval z = 0 := by
      rw [hts, Polynomial.map_evalRingHom_eval,
        ← congrFun (Polynomial.coe_aevalAeval_eq_evalEval x⁻¹ z) (recipX m f),
        aevalAeval_recipX_inv_eq_zero_iff hm hx_ne z,
        congrFun (Polynomial.coe_aevalAeval_eq_evalEval x z) f,
        ← Polynomial.map_evalRingHom_eval]
      exact hfz
    rw [hP_orig_split t ht_ball', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      mul_eq_zero] at hrec_z
    have hprod0 := hrec_z.resolve_left (hlead_ne t ht_ball')
    rw [Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨i, -, hi0⟩ := hprod0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
    exact ⟨i, hi0.trans (hy_tsum_eq i t ht0 htR₀).symm⟩

/-- **Complete convergent algebraic Puiseux splitting at infinity.** Let `K₀` be a field of
characteristic zero embedded in `ℂ` and `f₀ : K₀[X][Y]` be separable over `K₀(X)`. Then the
convergent Puiseux branches of `f₀` at `∞` have all coefficients in `algebraicClosure K₀ ℂ`,
satisfy Cauchy geometric growth `‖(a i k : ℂ)‖ ≤ lam ^ k` for `k ≥ 1`, and obey the Galois
degree bounds `≤ d` per branch and `∣ d!` jointly over `K₀`. -/
theorem exists_convergent_algebraic_puiseux_at_infty {K₀ : Type*} [Field K₀] [CharZero K₀]
    [Algebra K₀ ℂ] (f₀ : K₀[X][Y])
    (hsep₀ : Separable (f₀.map (algebraMap K₀[X] (RatFunc K₀)))) :
    let d : ℕ := f₀.natDegree
    let s : ℕ := d.factorial
    let m : ℕ := (Finset.range (d + 1)).sup fun j ↦ (f₀.coeff j).natDegree
    let v : ℤ := -(m * s : ℤ)
    let f : ℂ[X][Y] := f₀.map (Polynomial.mapRingHom (algebraMap K₀ ℂ))
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ a : Fin d → ℤ → algebraicClosure K₀ ℂ,
      (∀ i : Fin d, ∀ k : ℤ, k < v → a i k = 0) ∧
      (∀ i : Fin d, ∀ k : ℤ, 1 ≤ k → ‖(a i k : ℂ)‖ ≤ lam ^ k) ∧
      (∀ i : Fin d, ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
        Summable (fun k : ℕ ↦ ‖(a i (v + k) : ℂ) * t ^ (v + k : ℤ)‖)) ∧
      (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
        Function.Injective
          (fun i : Fin d ↦ ∑' k : ℕ, (a i (v + k) : ℂ) * t ^ (v + k : ℤ)) ∧
        ∀ i : Fin d,
          (f.map (Polynomial.evalRingHom (t ^ s)⁻¹)).eval
            (∑' k : ℕ, (a i (v + k) : ℂ) * t ^ (v + k : ℤ)) = 0) ∧
      (∀ x t z : ℂ, 0 < ‖x‖⁻¹ → ‖x‖⁻¹ < R₀ ^ s → t ^ s = x⁻¹ →
        (f.map (Polynomial.evalRingHom x)).eval z = 0 →
        ∃ i : Fin d, z = ∑' k : ℕ, (a i (v + k) : ℂ) * t ^ (v + k : ℤ)) ∧
      (∀ i : Fin d,
        FiniteDimensional K₀
          (IntermediateField.adjoin K₀ {z : ℂ | ∃ k : ℤ, z = (a i k : ℂ)}) ∧
        Module.finrank K₀
          (IntermediateField.adjoin K₀ {z : ℂ | ∃ k : ℤ, z = (a i k : ℂ)}) ≤ d) ∧
      (FiniteDimensional K₀
        (IntermediateField.adjoin K₀ {z : ℂ | ∃ (i : Fin d) (k : ℤ), z = (a i k : ℂ)}) ∧
      Module.finrank K₀
        (IntermediateField.adjoin K₀ {z : ℂ | ∃ (i : Fin d) (k : ℤ), z = (a i k : ℂ)}) ∣
          d.factorial) := by
  intro d s m v f
  have hrf₀ : f₀.map (algebraMap K₀[X] (RatFunc K₀)) ≠ 0 := hsep₀.ne_zero
  have hf₀ : f₀ ≠ 0 := fun h ↦ hrf₀ (by simp [h])
  have hinj_poly : Function.Injective (Polynomial.mapRingHom (algebraMap K₀ ℂ)) :=
    Polynomial.map_injective _ (algebraMap K₀ ℂ).injective
  have hf_deg : f.natDegree = d := Polynomial.natDegree_map_eq_of_injective hinj_poly f₀
  have hf_m : ((Finset.range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).natDegree) = m := by
    rw [hf_deg]
    refine Finset.sup_congr rfl fun j _ ↦ ?_
    simp only [f, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_eq_of_injective (algebraMap K₀ ℂ).injective _
  have hsep : Separable (f.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
    separable_map_ratFunc_complex hsep₀
  obtain ⟨R₀, hR₀, lam, hlam, y₀, _, hy_root₀, _, hy_lt₀, hy_bound₀, hy_summable₀,
      hy_eval₀, hy_split₀⟩ := exists_convergent_puiseux_at_infty f hsep
  let y : Fin d → ℂ⸨X⸩ := fun i ↦ y₀ (i.cast hf_deg.symm)
  have hrec0 : recipX m f₀ ≠ 0 := (recipX_eq_zero_iff m).not.mpr hf₀
  have hrec_deg : (recipX m f₀).natDegree = d := natDegree_recipX m f₀
  have hy_root : ∀ i : Fin d,
      (bivariateLift s.toPNat' ((recipX m f₀).map
        (Polynomial.mapRingHom (algebraMap K₀ ℂ)))).IsRoot (y i) := fun i ↦ by
    rw [← recipX_mapRingHom]
    have h := hy_root₀ (i.cast hf_deg.symm)
    have hs_eq : f.natDegree.factorial.toPNat' = s.toPNat' := by rw [hf_deg]
    rw [← hs_eq, ← hf_m]
    exact h
  have hmem : ∀ i : Fin d, ∀ k : ℤ, (y i).coeff k ∈ algebraicClosure K₀ ℂ := fun i k ↦
    coeff_mem_algebraicClosure_of_isRoot_bivariateLift hrec0 (hy_root i) k
  let a : Fin d → ℤ → algebraicClosure K₀ ℂ := fun i k ↦ ⟨(y i).coeff k, hmem i k⟩
  have ha_coe : ∀ i k, (a i k : ℂ) = (y i).coeff k := fun _ _ ↦ rfl
  have hv_eq : -(m * s : ℤ) =
      -(((Finset.range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).natDegree) *
        f.natDegree.factorial : ℤ) := by
    dsimp only [s]
    rw [hf_m, hf_deg]
  refine ⟨R₀, hR₀, lam, hlam, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k hk
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ha_coe]
    exact hy_lt₀ (i.cast hf_deg.symm) k (by simpa only [← hv_eq] using hk)
  · intro i k hk
    rw [ha_coe]
    exact hy_bound₀ (i.cast hf_deg.symm) k hk
  · intro i t ht0 htR₀
    dsimp only [v]
    rw [hv_eq]
    exact hy_summable₀ (i.cast hf_deg.symm) t ht0 htR₀
  · intro t ht0 htR₀
    obtain ⟨hinj_t, heval_t⟩ := hy_eval₀ t ht0 htR₀
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · apply Fin.cast_injective hf_deg.symm
      apply hinj_t
      simpa only [y, ha_coe, ← hv_eq] using hij
    · have hi := heval_t (i.cast hf_deg.symm)
      dsimp only [s, v]
      rw [hv_eq, ← hf_deg]
      exact hi
  · intro x t z hx_pos hx_lt hts hfz
    have hx_lt' : ‖x‖⁻¹ < R₀ ^ f.natDegree.factorial := by rwa [hf_deg]
    have hts' : t ^ f.natDegree.factorial = x⁻¹ := by rwa [hf_deg]
    obtain ⟨i₀, hi₀⟩ := hy_split₀ x t z hx_pos hx_lt' hts' hfz
    refine ⟨i₀.cast hf_deg, ?_⟩
    simpa only [y, ha_coe, ← hv_eq, Fin.cast_cast, Fin.cast_eq_self] using hi₀
  · intro i
    have hfin := finiteDimensional_adjoin_branch_coeffs hrec0 (hy_root i)
    have hrank := finrank_adjoin_single_branch_coeffs_le hrec0 (hy_root i)
    rw [hrec_deg] at hrank
    exact ⟨hfin, hrank⟩
  · have hall :=
      finiteDimensional_and_finrank_adjoin_all_branch_coeffs_dvd_factorial
        hrec0 hy_root
    rw [hrec_deg] at hall
    exact hall

/-- Specialization of `exists_convergent_algebraic_puiseux_at_infty` when
`[Algebra.IsAlgebraic ℚ K₀]` (including `K₀ = ℚ`, any number field, or `K₀ = algebraicClosure ℚ ℂ`),
landing directly in `algebraicClosure ℚ ℂ`. -/
theorem exists_convergent_puiseux_at_infty_of_isAlgebraic {K₀ : Type*} [Field K₀] [CharZero K₀]
    [Algebra K₀ ℂ] [Algebra.IsAlgebraic ℚ K₀] (f₀ : K₀[X][Y])
    (hsep₀ : Separable (f₀.map (algebraMap K₀[X] (RatFunc K₀)))) :
    let d : ℕ := f₀.natDegree
    let s : ℕ := d.factorial
    let m : ℕ := (Finset.range (d + 1)).sup fun j ↦ (f₀.coeff j).natDegree
    let v : ℤ := -(m * s : ℤ)
    let f : ℂ[X][Y] := f₀.map (Polynomial.mapRingHom (algebraMap K₀ ℂ))
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ a : Fin d → ℤ → algebraicClosure ℚ ℂ,
      (∀ i : Fin d, ∀ k : ℤ, k < v → a i k = 0) ∧
      (∀ i : Fin d, ∀ k : ℤ, 1 ≤ k → ‖(a i k : ℂ)‖ ≤ lam ^ k) ∧
      (∀ i : Fin d, ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
        Summable (fun k : ℕ ↦ ‖(a i (v + k) : ℂ) * t ^ (v + k : ℤ)‖)) ∧
      (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
        Function.Injective
          (fun i : Fin d ↦ ∑' k : ℕ, (a i (v + k) : ℂ) * t ^ (v + k : ℤ)) ∧
        ∀ i : Fin d,
          (f.map (Polynomial.evalRingHom (t ^ s)⁻¹)).eval
            (∑' k : ℕ, (a i (v + k) : ℂ) * t ^ (v + k : ℤ)) = 0) ∧
      (∀ x t z : ℂ, 0 < ‖x‖⁻¹ → ‖x‖⁻¹ < R₀ ^ s → t ^ s = x⁻¹ →
        (f.map (Polynomial.evalRingHom x)).eval z = 0 →
        ∃ i : Fin d, z = ∑' k : ℕ, (a i (v + k) : ℂ) * t ^ (v + k : ℤ)) ∧
      (∀ i : Fin d, ∀ k : ℤ, IsAlgebraic ℚ (a i k : ℂ)) := by
  intro d s m v f
  let _ : IsScalarTower ℚ K₀ ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ by
    have hsub : algebraMap ℚ ℂ = (algebraMap K₀ ℂ).comp (algebraMap ℚ K₀) := Subsingleton.elim _ _
    exact RingHom.congr_fun hsub q
  obtain ⟨R₀, hR₀, lam, hlam, a₀, ha_lt, ha_bound, ha_sum, ha_eval, ha_split, -, -⟩ :=
    exists_convergent_algebraic_puiseux_at_infty f₀ hsep₀
  have hmem_rat : ∀ i : Fin d, ∀ k : ℤ, (a₀ i k : ℂ) ∈ algebraicClosure ℚ ℂ := fun i k ↦ by
    have halgK : IsAlgebraic K₀ (a₀ i k : ℂ) :=
      (_root_.mem_algebraicClosure_iff'.mp (a₀ i k).2).isAlgebraic
    exact _root_.mem_algebraicClosure_iff'.mpr
      (isIntegral_trans (a₀ i k : ℂ) halgK.isIntegral)
  let a : Fin d → ℤ → algebraicClosure ℚ ℂ := fun i k ↦ ⟨(a₀ i k : ℂ), hmem_rat i k⟩
  have ha_coe : ∀ i k, (a i k : ℂ) = (a₀ i k : ℂ) := fun _ _ ↦ rfl
  refine ⟨R₀, hR₀, lam, hlam, a, ?_, ?_, ?_, ?_, ?_, fun i k ↦ ?_⟩
  · intro i k hk
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ha_coe, ha_lt i k hk, ZeroMemClass.coe_zero]
  · intro i k hk
    simpa only [ha_coe] using ha_bound i k hk
  · intro i t ht0 htR₀
    simpa only [ha_coe] using ha_sum i t ht0 htR₀
  · simpa only [ha_coe] using ha_eval
  · simpa only [ha_coe] using ha_split
  · exact (_root_.mem_algebraicClosure_iff'.mp (a i k).2).isAlgebraic

/-- **Identification with formal algebraic Puiseux roots.** Given `f : ℂ[X][Y]` separable over
`ℂ(X)`, any injective `Fin f.natDegree`-tuple `yAlg : Fin f.natDegree → ℂ⸨X⸩` of formal Laurent
roots of `bivariateLift d! (recipX m f)` (such as the tuple produced by
`PaperLib.Polynomial.exists_roots_bivariateLift_recipX_factorial`) is a permutation of the
convergent Puiseux branches from `exists_convergent_puiseux_at_infty`; consequently every formal
Laurent root `z : ℂ⸨X⸩` of `bivariateLift d! (recipX m f)` converges on a punctured disc
`0 < ‖t‖ < R₀` and satisfies Cauchy bounds `‖z.coeff k‖ ≤ lam ^ k` for `1 ≤ k`. -/
theorem exists_perm_roots_bivariateLift_recipX_factorial (f : ℂ[X][Y])
    (hsep : Separable (f.map (algebraMap ℂ[X] (RatFunc ℂ)))) :
    let d : ℕ := f.natDegree
    let s : ℕ := d.factorial
    let m : ℕ := (Finset.range (d + 1)).sup fun j ↦ (f.coeff j).natDegree
    let v : ℤ := -(m * s : ℤ)
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ lam : ℝ, 0 < lam ∧ ∃ y : Fin d → ℂ⸨X⸩,
      (∀ z : ℂ⸨X⸩, (bivariateLift s.toPNat' (recipX m f)).IsRoot z → ∃ i : Fin d, z = y i) ∧
      (∀ yAlg : Fin d → ℂ⸨X⸩, Function.Injective yAlg →
        (∀ j : Fin d, (bivariateLift s.toPNat' (recipX m f)).IsRoot (yAlg j)) →
        ∃ σ : Equiv.Perm (Fin d), ∀ j : Fin d, yAlg j = y (σ j)) ∧
      (∀ i : Fin d, ∀ k : ℤ, k < v → (y i).coeff k = 0) ∧
      (∀ i : Fin d, ∀ k : ℤ, 1 ≤ k → ‖(y i).coeff k‖ ≤ lam ^ k) ∧
      (∀ i : Fin d, ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < R₀ →
        Summable (fun k : ℕ ↦ ‖(y i).coeff (v + k) * t ^ (v + k : ℤ)‖)) := by
  intro d s m v
  have hf0 : f ≠ 0 := fun h ↦ Polynomial.Separable.ne_zero (by simpa [h] using hsep) rfl
  obtain ⟨R₀, hR₀, lam, hlam, y, -, -, hy_split, hy_lt, hy_bound, hy_sum, -, -⟩ :=
    exists_convergent_puiseux_at_infty f hsep
  have hlead0 : (bivariateLift s.toPNat' (recipX m f)).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr
      ((bivariateLift_eq_zero_iff _).not.mpr ((recipX_eq_zero_iff m).not.mpr hf0))
  have hall : ∀ z : ℂ⸨X⸩, (bivariateLift s.toPNat' (recipX m f)).IsRoot z →
      ∃ i : Fin d, z = y i := by
    intro z hz
    rw [Polynomial.IsRoot, hy_split, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, mul_eq_zero] at hz
    have hprod0 := hz.resolve_left hlead0
    rw [Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨i, -, hi0⟩ := hprod0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
    exact ⟨i, hi0⟩
  refine ⟨R₀, hR₀, lam, hlam, y, hall, fun yAlg hyAlg_inj hyAlg_root ↦ ?_,
      hy_lt, hy_bound, hy_sum⟩
  choose σ hσ using fun j : Fin d ↦ hall (yAlg j) (hyAlg_root j)
  have hσ_inj : Function.Injective σ := fun j₁ j₂ hj ↦
    hyAlg_inj (by rw [hσ j₁, hσ j₂, hj])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), hσ⟩

end PaperLib.Polynomial

/-! ### Concrete convergent Puiseux expansions -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- **Concrete expansion (`Y ^ 2 - C X` over `ℚ`).** At `∞`, the polynomial `Y ^ 2 - C X` has
`d = 2`, `s = 2! = 2`, `m = 1`, `v = -2`, and splits into the two convergent algebraic Puiseux
branches `± t⁻¹` (where `t ^ 2 = x⁻¹`) with coefficients in `algebraicClosure ℚ ℂ` and trivial
Cauchy bound `‖(a i k : ℂ)‖ ≤ 1 ^ k` for `1 ≤ k`. -/
theorem sq_sub_X_convergent_puiseux :
    let f : ℚ[X][Y] := Y ^ 2 - Polynomial.C Polynomial.X
    let fC : ℂ[X][Y] := f.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    f.natDegree = 2 ∧
      ((Finset.range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).natDegree) = 1 ∧
      Separable (f.map (algebraMap ℚ[X] (RatFunc ℚ))) ∧
      ∃ a : Fin 2 → ℤ → algebraicClosure ℚ ℂ,
        (∀ i : Fin 2, ∀ k : ℤ, k < -2 → a i k = 0) ∧
        (∀ i : Fin 2, ∀ k : ℤ, 1 ≤ k → ‖(a i k : ℂ)‖ ≤ (1 : ℝ) ^ k) ∧
        (∀ t : ℂ, t ≠ 0 →
          (∑' k : ℕ, (a 0 (-2 + k) : ℂ) * t ^ (-2 + k : ℤ)) = t⁻¹ ∧
          (∑' k : ℕ, (a 1 (-2 + k) : ℂ) * t ^ (-2 + k : ℤ)) = -t⁻¹) ∧
        (∀ x t z : ℂ, x ≠ 0 → t ^ 2 = x⁻¹ →
          ((fC.map (Polynomial.evalRingHom x)).eval z = 0 ↔
            ∃ i : Fin 2, z = ∑' k : ℕ, (a i (-2 + k) : ℂ) * t ^ (-2 + k : ℤ))) := by
  intro f fC
  have hdeg : f.natDegree = 2 := by simp [f]
  have hm : ((Finset.range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).natDegree) = 1 := by
    rw [hdeg, show Finset.range 3 = {0, 1, 2} by decide]
    simp [f]
  have hsep : Separable (f.map (algebraMap ℚ[X] (RatFunc ℚ))) := by
    have hg : f.map (algebraMap ℚ[X] (RatFunc ℚ)) =
        Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc ℚ) := by
      simp [f]
    rw [hg, Polynomial.Separable, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero, Nat.cast_ofNat]
    refine ⟨-Polynomial.C (RatFunc.X : RatFunc ℚ)⁻¹,
      Polynomial.C ((2 : RatFunc ℚ) * RatFunc.X)⁻¹ * Polynomial.X, ?_⟩
    have hX0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h2 : (2 : RatFunc ℚ) ≠ 0 := by norm_num
    have hhalf : ((2 : RatFunc ℚ) * RatFunc.X)⁻¹ * 2 = RatFunc.X⁻¹ := by
      field_simp [hX0, h2]
    calc (-Polynomial.C (RatFunc.X : RatFunc ℚ)⁻¹) * (Polynomial.X ^ 2 - Polynomial.C RatFunc.X) +
          Polynomial.C ((2 : RatFunc ℚ) * RatFunc.X)⁻¹ * Polynomial.X *
            (Polynomial.C (2 : RatFunc ℚ) * Polynomial.X ^ (2 - 1))
        = -Polynomial.C (RatFunc.X : RatFunc ℚ)⁻¹ * Polynomial.X ^ 2 +
            Polynomial.C ((RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X) +
            Polynomial.C (((2 : RatFunc ℚ) * RatFunc.X)⁻¹ * 2) * Polynomial.X ^ 2 := by
          simp only [pow_one, Nat.add_one_sub_one, Polynomial.C_mul]
          ring
      _ = 1 := by
          rw [inv_mul_cancel₀ hX0, hhalf, Polynomial.C_1]
          ring
  let a : Fin 2 → ℤ → algebraicClosure ℚ ℂ := fun i k ↦
    if k = -1 then (if i = 0 then 1 else -1) else 0
  have ha_sum : ∀ t : ℂ, t ≠ 0 →
      (∑' k : ℕ, (a 0 (-2 + k) : ℂ) * t ^ (-2 + k : ℤ)) = t⁻¹ ∧
      (∑' k : ℕ, (a 1 (-2 + k) : ℂ) * t ^ (-2 + k : ℤ)) = -t⁻¹ := by
    intro t _
    have h0 : ∀ k : ℕ, k ≠ 1 → (a 0 (-2 + k) : ℂ) * t ^ (-2 + k : ℤ) = 0 := fun k hk ↦ by
      have hne : (-2 + (k : ℤ)) ≠ -1 := by omega
      simp [a, hne]
    have h1 : ∀ k : ℕ, k ≠ 1 → (a 1 (-2 + k) : ℂ) * t ^ (-2 + k : ℤ) = 0 := fun k hk ↦ by
      have hne : (-2 + (k : ℤ)) ≠ -1 := by omega
      simp [a, hne]
    rw [tsum_eq_single 1 h0, tsum_eq_single 1 h1]
    simp [a]
  refine ⟨hdeg, hm, hsep, a, fun i k hk ↦ by simp [a, show k ≠ -1 by omega],
    fun i k hk ↦ by simp [a, show k ≠ -1 by omega], ha_sum, fun x t z hx ht2 ↦ ?_⟩
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    rw [ht0, zero_pow (by decide)] at ht2
    exact inv_ne_zero hx ht2.symm
  have hx_eq : x = (t ^ 2)⁻¹ := by rw [ht2, inv_inv]
  have heval_fC : (fC.map (Polynomial.evalRingHom x)).eval z = z ^ 2 - x := by
    simp [fC, f]
  rw [heval_fC, Fin.exists_fin_two, (ha_sum t ht_ne).1, (ha_sum t ht_ne).2]
  constructor
  · intro hz
    have hsq : z ^ 2 = (t⁻¹) ^ 2 := by
      rw [sub_eq_zero.mp hz, hx_eq, inv_pow]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · rintro (rfl | rfl)
    · rw [inv_pow, hx_eq, sub_self]
    · rw [neg_sq, inv_pow, hx_eq, sub_self]

/-- **Concrete expansion (`C (X - 1) * Y - 1` over `ℚ`).** At `∞`, the polynomial
`C (X - 1) * Y - 1` has `d = 1`, `s = 1`, `m = 1`, `v = -1`, and unique convergent Puiseux
branch `∑_{k ≥ 1} t ^ k` (`t = x⁻¹`, `0 < ‖t‖ < 1`), providing a nontrivial infinite-series
expansion with `‖(a 0 k : ℂ)‖ = 1 ≤ 1 ^ k` for all `k ≥ 1`. -/
theorem pole_series_convergent_puiseux :
    let f : ℚ[X][Y] := Polynomial.C (Polynomial.X - 1) * Y - 1
    let fC : ℂ[X][Y] := f.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    f.natDegree = 1 ∧
      ((Finset.range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).natDegree) = 1 ∧
      Separable (f.map (algebraMap ℚ[X] (RatFunc ℚ))) ∧
      ∃ a : Fin 1 → ℤ → algebraicClosure ℚ ℂ,
        (∀ i : Fin 1, ∀ k : ℤ, k < -1 → a i k = 0) ∧
        (∀ i : Fin 1, ∀ k : ℤ, 1 ≤ k → ‖(a i k : ℂ)‖ ≤ (1 : ℝ) ^ k) ∧
        (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1 →
          Summable (fun k : ℕ ↦ ‖(a 0 (-1 + k) : ℂ) * t ^ (-1 + k : ℤ)‖)) ∧
        (∀ x t z : ℂ, 0 < ‖x‖⁻¹ → ‖x‖⁻¹ < 1 → t = x⁻¹ →
          ((fC.map (Polynomial.evalRingHom x)).eval z = 0 ↔
            ∃ i : Fin 1, z = ∑' k : ℕ, (a i (-1 + k) : ℂ) * t ^ (-1 + k : ℤ))) := by
  intro f fC
  have hcoeff1 : f.coeff 1 = Polynomial.X - 1 := by
    simp [f, Polynomial.coeff_one]
  have hdeg : f.natDegree = 1 := by
    have hcoeff1_ne : f.coeff 1 ≠ 0 := by
      rw [hcoeff1]
      exact Polynomial.X_sub_C_ne_zero 1
    have hle : f.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ 1).trans ?_
      rw [Polynomial.natDegree_one, Nat.max_zero]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff1_ne)
  have hm : ((Finset.range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).natDegree) = 1 := by
    have hcoeff0 : f.coeff 0 = -1 := by
      simp [f]
    rw [hdeg, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.sup_insert, Finset.sup_singleton, hcoeff0, hcoeff1, Polynomial.natDegree_neg,
      Polynomial.natDegree_one, Nat.zero_max]
    rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  have hsep : Separable (f.map (algebraMap ℚ[X] (RatFunc ℚ))) := by
    let g : (RatFunc ℚ)[X] := f.map (algebraMap ℚ[X] (RatFunc ℚ))
    have hg_deg : g.natDegree = 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective
        (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) f, hdeg]
    have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg_deg
    refine (Polynomial.discr_ne_zero_iff hg0).mp ?_
    rw [Polynomial.discr_of_degree_eq_one (Polynomial.degree_eq_iff_natDegree_eq hg0 |>.mpr hg_deg)]
    exact one_ne_zero
  let a : Fin 1 → ℤ → algebraicClosure ℚ ℂ := fun _ k ↦ if 1 ≤ k then 1 else 0
  have hsum_eq : ∀ t : ℂ, ‖t‖ < 1 →
      Summable (fun k : ℕ ↦ ‖(a 0 (-1 + k) : ℂ) * t ^ (-1 + k : ℤ)‖) ∧
      (∑' k : ℕ, (a 0 (-1 + k) : ℂ) * t ^ (-1 + k : ℤ)) = t * (1 - t)⁻¹ := by
    intro t ht
    have hs_geom : Summable (fun n : ℕ ↦ ‖t‖ ^ (n + 1)) := by
      simpa only [Function.comp_def, Nat.succ_eq_add_one] using
        (summable_geometric_of_lt_one (norm_nonneg t) ht).comp_injective Nat.succ_injective
    have hs_shift : Summable (fun k : ℕ ↦ ‖(a 0 (-1 + k) : ℂ) * t ^ (-1 + k : ℤ)‖) := by
      rw [← summable_nat_add_iff 2]
      refine hs_geom.congr fun n ↦ ?_
      have hexp : (-1 + ((n + 2 : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ) := by omega
      rw [norm_mul, norm_zpow, hexp, zpow_natCast]
      simp [a]
    have htsum_geom : (∑' n : ℕ, t ^ (n + 1)) = t * (1 - t)⁻¹ := by
      have hg : HasSum (fun n : ℕ ↦ t ^ n) (1 - t)⁻¹ := hasSum_geometric_of_norm_lt_one ht
      have hmul : HasSum (fun n : ℕ ↦ t * t ^ n) (t * (1 - t)⁻¹) := hg.mul_left t
      have hpow : (fun n : ℕ ↦ t * t ^ n) = fun n : ℕ ↦ t ^ (n + 1) := by
        ext n; rw [pow_succ']
      rw [hpow] at hmul
      exact hmul.tsum_eq
    have htsum_split : (∑' k : ℕ, (a 0 (-1 + k) : ℂ) * t ^ (-1 + k : ℤ)) =
        ∑' n : ℕ, t ^ (n + 1) := by
      rw [hs_shift.of_norm.tsum_eq_zero_add]
      have h0 : (a 0 (-1 + (0 : ℕ)) : ℂ) * t ^ (-1 + (0 : ℕ) : ℤ) = 0 := by simp [a]
      rw [h0, zero_add, Summable.tsum_eq_zero_add
        ((summable_nat_add_iff 1).mpr hs_shift.of_norm)]
      have h1 : (a 0 (-1 + ((0 + 1 : ℕ) : ℤ)) : ℂ) * t ^ (-1 + ((0 + 1 : ℕ) : ℤ)) = 0 := by
        simp [a]
      simp only [h1, zero_add]
      refine tsum_congr fun n ↦ ?_
      have heq1 : -1 + (((n + 1 + 1 : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ) := by omega
      rw [heq1, zpow_natCast]
      simp [a]
    exact ⟨hs_shift, htsum_split.trans htsum_geom⟩
  refine ⟨hdeg, hm, hsep, a, fun i k hk ↦ by simp [a, show ¬ (1 : ℤ) ≤ k by omega],
    fun i k hk ↦ by simp [a, hk], fun t _ ht1 ↦ (hsum_eq t ht1).1, fun x t z hx_pos hx1 ht ↦ ?_⟩
  have hx_ne : x ≠ 0 := by
    intro h0; simp [h0] at hx_pos
  have ht_lt : ‖t‖ < 1 := by simpa [ht, norm_inv] using hx1
  have hx1_ne : x - 1 ≠ 0 := by
    intro h
    have hx1' : x = 1 := sub_eq_zero.mp h
    rw [hx1', norm_one, inv_one] at hx1
    exact lt_irrefl 1 hx1
  have heval_fC : (fC.map (Polynomial.evalRingHom x)).eval z = (x - 1) * z - 1 := by
    simp only [fC, f, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_one, Polynomial.map_X, Polynomial.coe_mapRingHom,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.coe_evalRingHom]
  have hval_t : t * (1 - t)⁻¹ = (x - 1)⁻¹ := by
    rw [ht]
    field_simp [hx_ne, hx1_ne]
  rw [heval_fC, Fin.exists_fin_one, (hsum_eq t ht_lt).2, hval_t]
  constructor
  · intro hz
    rw [sub_eq_zero] at hz
    exact eq_inv_of_mul_eq_one_right hz
  · intro hz
    rw [hz, mul_inv_cancel₀ hx1_ne, sub_self]

end PaperLib.Polynomial
