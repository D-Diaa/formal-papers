/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.RiemannVonMangoldt

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Meta.Megatheorem

/-!
# The Fujii–Tsang Second Moment of Zeta Argument Increments

This module states the unconditional Fujii–Tsang asymptotic second-moment theorem for short-interval
increments `S(t + h) - S(t)` of the Riemann zeta argument function `riemannZetaArg` as a canonical
missing-pillar `megatheorem`, derives its logarithmic-scale (`h = λ / L(T)`) explicit, eventual, and
`O(T)` corollaries, and proves under standard Lean axioms the zero-shift vanishing identity, the
unconditional
`O(T (log T)^2)` Backlund second-moment bound, and the strict positivity witness at `T₀ = e^{-4π}`
establishing sharpness of the lower height threshold `3 ≤ T`.

## Main declarations

* `RiemannZeta.PairCorrelation.fujii_riemannZetaArg_second_moment`: canonical Fujii–Tsang
  missing-pillar `megatheorem` bounding
  `|(∫ t in 0..T, (S(t + h) - S(t)) ^ 2) - (T / π ^ 2) * log (2 + h * L(T))|` by
  `C * T * √(log (2 + h * L(T)))` uniformly for `3 ≤ T` and `0 < h ≤ 1`.
* `RiemannZeta.PairCorrelation.fujii_riemannZetaArg_second_moment_logScale_explicit`: explicit
  logarithmic-scale (`h = λ / L(T)`) corollary valid for all `λ > 0` and `T ≥ max 3 (e ^ (2πλ))`.
* `RiemannZeta.PairCorrelation.fujii_riemannZetaArg_second_moment_logScale`: eventual
  `Filter.atTop` logarithmic-scale corollary with constant `C > 0` independent of `λ > 0`.
* `RiemannZeta.PairCorrelation.fujii_riemannZetaArg_second_moment_isBigO`: asymptotic `=O[atTop] T`
  form of the logarithmic-scale second moment for fixed `λ > 0`.
* `RiemannZeta.PairCorrelation.integral_riemannZetaArg_sub_sq_zero`: standard Lean axioms vanishing
  of the
  second moment at zero shift `h = 0`.
* `RiemannZeta.PairCorrelation.exists_integral_riemannZetaArg_sub_sq_le_mul_log_sq`: standard Lean
  axioms
  unconditional `B * T * (log T) ^ 2` upper bound for `3 ≤ T` and `0 ≤ h ≤ 1` via Backlund's bound.
* `RiemannZeta.PairCorrelation.two_add_logScale_exp_neg_four_pi`,
  `RiemannZeta.PairCorrelation.integral_riemannZetaArg_sub_sq_exp_neg_four_pi_pos`: standard Lean
  axioms
  critical-threshold identity `2 + 1 * L(e^{-4π}) = 0` and strict positivity
  `0 < ∫ t in 0..e^{-4π}, (S(t + 1) - S(t)) ^ 2` at `T₀ = e^{-4π}`.
* `RiemannZeta.PairCorrelation.not_fujii_riemannZetaArg_second_moment_without_three_le`: standard
  Lean axioms
  refutation of the Fujii–Tsang inequality when `3 ≤ T` is weakened to `0 < T`.
-/

public section

open Filter Topology Asymptotics MeasureTheory

namespace RiemannZeta.PairCorrelation

/-! ## Canonical Fujii–Tsang Second-Moment Megatheorem and Logarithmic-Scale Corollaries -/

/-- **Fujii–Tsang Second Moment of `S(t)`** (A. Fujii, *Trans. Amer. Math. Soc.* **267** (1981),
no. 1, 33–40; K.-M. Tsang, *The Distribution of the Values of the Riemann Zeta-Function*, Ph.D.
Thesis, Princeton University (1984), Chapter 13): there exists an absolute constant `C > 0`
such that for all `T ≥ 3` and all `0 < h ≤ 1`, the short-interval second moment
`∫ t in 0..T, (S(t + h) - S(t)) ^ 2` differs from `(T / π ^ 2) * log (2 + h * L(T))` by at most
`C * T * √(log (2 + h * L(T)))`. -/
megatheorem fujii_riemannZetaArg_second_moment :
    ∃ C > 0, ∀ T : ℝ, 3 ≤ T → ∀ h : ℝ, 0 < h → h ≤ 1 →
      |(∫ t in (0 : ℝ)..T, (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2) -
        (T / Real.pi ^ 2) * Real.log (2 + h * logScale T)| ≤
        C * T * Real.sqrt (Real.log (2 + h * logScale T))

/-- Explicit logarithmic-scale second moment of `riemannZetaArg`: there exists an absolute constant
`C > 0` such that for every `lam > 0` and every `T ≥ max 3 (exp (2 * π * lam))`,
`|(∫ t in 0..T, (S(t + lam / L(T)) - S(t)) ^ 2) - (T / π ^ 2) * log (2 + lam)|` is bounded by
`C * T * √(log (2 + lam))`. -/
@[megatheorem_corollary]
theorem fujii_riemannZetaArg_second_moment_logScale_explicit :
    ∃ C > 0, ∀ lam : ℝ, 0 < lam → ∀ T : ℝ, max 3 (Real.exp (2 * Real.pi * lam)) ≤ T →
      |(∫ t in (0 : ℝ)..T, (riemannZetaArg (t + lam / logScale T) - riemannZetaArg t) ^ 2) -
        (T / Real.pi ^ 2) * Real.log (2 + lam)| ≤
        C * T * Real.sqrt (Real.log (2 + lam)) := by
  obtain ⟨C, hC_pos, hC⟩ := fujii_riemannZetaArg_second_moment
  refine ⟨C, hC_pos, fun lam hlam T hT ↦ ?_⟩
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
  have hL_pos : 0 < logScale T := logScale_pos (by linarith)
  have hlog : 2 * Real.pi * lam ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT))
  have hlam_le : lam ≤ logScale T := by rw [logScale_def, le_div_iff₀ (by positivity)]; linarith
  have hbound := hC T hT3 (lam / logScale T) (div_pos hlam hL_pos) ((div_le_one hL_pos).mpr hlam_le)
  rwa [div_mul_cancel₀ lam hL_pos.ne'] at hbound

/-- Eventual logarithmic-scale second moment of `riemannZetaArg`: there exists an absolute constant
`C > 0` (independent of `lam`) such that for every `lam > 0`, eventually as `T → +∞`,
`|(∫ t in 0..T, (S(t + lam / L(T)) - S(t)) ^ 2) - (T / π ^ 2) * log (2 + lam)|` is at most
`C * T * √(log (2 + lam))`. -/
@[megatheorem_corollary]
theorem fujii_riemannZetaArg_second_moment_logScale :
    ∃ C > 0, ∀ lam : ℝ, 0 < lam → ∀ᶠ T in Filter.atTop,
      |(∫ t in (0 : ℝ)..T, (riemannZetaArg (t + lam / logScale T) - riemannZetaArg t) ^ 2) -
        (T / Real.pi ^ 2) * Real.log (2 + lam)| ≤
        C * T * Real.sqrt (Real.log (2 + lam)) := by
  obtain ⟨C, hC_pos, hC⟩ := fujii_riemannZetaArg_second_moment_logScale_explicit
  refine ⟨C, hC_pos, fun lam hlam ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max 3 (Real.exp (2 * Real.pi * lam)))] with T hT
  exact hC lam hlam T hT

/-- For every fixed `lam > 0`, the logarithmic-scale second-moment remainder
`(∫ t in 0..T, (S(t + lam / L(T)) - S(t)) ^ 2) - (T / π ^ 2) * log (2 + lam)` is `O(T)` as
`T → +∞`. -/
@[megatheorem_corollary]
theorem fujii_riemannZetaArg_second_moment_isBigO {lam : ℝ} (hlam : 0 < lam) :
    (fun T : ℝ ↦
      (∫ t in (0 : ℝ)..T, (riemannZetaArg (t + lam / logScale T) - riemannZetaArg t) ^ 2) -
        (T / Real.pi ^ 2) * Real.log (2 + lam))
      =O[Filter.atTop] (fun T : ℝ ↦ T) := by
  obtain ⟨C, _, hC⟩ := fujii_riemannZetaArg_second_moment_logScale
  refine Asymptotics.IsBigO.of_bound (C * Real.sqrt (Real.log (2 + lam))) ?_
  filter_upwards [hC lam hlam, eventually_ge_atTop (0 : ℝ)] with T hT hT0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT0]
  calc |(∫ t in (0 : ℝ)..T, (riemannZetaArg (t + lam / logScale T) - riemannZetaArg t) ^ 2) -
          (T / Real.pi ^ 2) * Real.log (2 + lam)|
      ≤ C * T * Real.sqrt (Real.log (2 + lam)) := hT
    _ = C * Real.sqrt (Real.log (2 + lam)) * T := by ring

/-! ## Base Cases (under standard Lean axioms): Zero-Shift Vanishing and Backlund Second-Moment
  Bound -/

/-- At zero shift `h = 0`, the short-interval second moment
`∫ t in 0..T, (S(t + 0) - S(t)) ^ 2` vanishes identically for every `T : ℝ`. -/
theorem integral_riemannZetaArg_sub_sq_zero (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (riemannZetaArg (t + 0) - riemannZetaArg t) ^ 2 = 0 := by
  simp

/-- Unconditional standard Lean axioms Backlund upper bound on the short-interval second moment:
  there exists
`B > 0` such that for all `T ≥ 3` and all `0 ≤ h ≤ 1`,
`∫ t in 0..T, (S(t + h) - S(t)) ^ 2 ≤ B * T * (log T) ^ 2`. -/
theorem exists_integral_riemannZetaArg_sub_sq_le_mul_log_sq :
    ∃ B > 0, ∀ T : ℝ, 3 ≤ T → ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      (∫ t in (0 : ℝ)..T, (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2) ≤
        B * T * (Real.log T) ^ 2 := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_abs_riemannZetaArg_le_on_Icc 10
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set K : ℝ := max (M₀ / Real.log 3) (8 + 20 / Real.log 3)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨4 * K ^ 2, by positivity, fun T hT h hh0 hh1 ↦ ?_⟩
  have hT0 : 0 ≤ T := by linarith
  have hlogT_ge : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlogT_pos : 0 < Real.log T := hlog3_pos.trans_le hlogT_ge
  have hub_pt : ∀ u ∈ Set.Icc (0 : ℝ) (T + 1), |riemannZetaArg u| ≤ K * Real.log T := by
    intro u hu
    rcases le_or_gt u 10 with hu10 | hu10
    · calc |riemannZetaArg u| ≤ M₀ := hM₀ u ⟨hu.1, hu10⟩
        _ = (M₀ / Real.log 3) * Real.log 3 := by field_simp [hlog3_pos.ne']
        _ ≤ K * Real.log T :=
          mul_le_mul (le_max_left _ _) hlogT_ge hlog3_pos.le hK_pos.le
    · have hu_le_sq : u ≤ T ^ 2 := by nlinarith [hu.2, hT]
      have hlog_u : Real.log u ≤ 2 * Real.log T := by
        calc Real.log u ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hu_le_sq
          _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
      have h20 : (20 : ℝ) ≤ (20 / Real.log 3) * Real.log T := by
        calc (20 : ℝ) = (20 / Real.log 3) * Real.log 3 := by field_simp [hlog3_pos.ne']
          _ ≤ (20 / Real.log 3) * Real.log T :=
            mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
      calc |riemannZetaArg u| ≤ 4 * Real.log u + 20 := abs_riemannZetaArg_le hu10.le
        _ ≤ (8 + 20 / Real.log 3) * Real.log T := by linarith
        _ ≤ K * Real.log T := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogT_pos.le
  have hint_f := intervalIntegrable_riemannZetaArg_sub_sq (h := h) le_rfl hT0
    (by linarith) (by linarith)
  have hpt_sq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2 ≤ (4 * K ^ 2) * (Real.log T) ^ 2 := by
    intro t ht
    have h1 := hub_pt (t + h) ⟨add_nonneg ht.1 hh0, by linarith [ht.2, hh1]⟩
    have h2 := hub_pt t ⟨ht.1, by linarith [ht.2]⟩
    have hdiff : |riemannZetaArg (t + h) - riemannZetaArg t| ≤ 2 * K * Real.log T :=
      (abs_sub _ _).trans (by linarith)
    calc (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2
        = |riemannZetaArg (t + h) - riemannZetaArg t| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * K * Real.log T) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = (4 * K ^ 2) * (Real.log T) ^ 2 := by ring
  calc ∫ t in (0 : ℝ)..T, (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2
      ≤ ∫ _t in (0 : ℝ)..T, (4 * K ^ 2) * (Real.log T) ^ 2 :=
        intervalIntegral.integral_mono_on hT0 hint_f intervalIntegrable_const hpt_sq
    _ = 4 * K ^ 2 * T * (Real.log T) ^ 2 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-! ## Sharpness (under standard Lean axioms) of the Lower Height Threshold `3 ≤ T` -/

private lemma logGamma_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    TauCeti.logGamma (starRingEnd ℂ z) = starRingEnd ℂ (TauCeti.logGamma z) := by
  set L : ℂ → ℂ := fun w ↦ starRingEnd ℂ (TauCeti.logGamma (starRingEnd ℂ w))
  have hconj_slit : ∀ {w : ℂ}, w ∈ Complex.slitPlane → starRingEnd ℂ w ∈ Complex.slitPlane := by
    intro w hw; rw [Complex.mem_slitPlane_iff] at hw ⊢; simpa using hw
  have hL_diff : DifferentiableOn ℂ L Complex.slitPlane := fun w hw ↦
    (differentiableAt_conj_conj_iff.mpr
      (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds (hconj_slit hw)))).differentiableWithinAt
  have hL_exp : ∀ w ∈ Complex.slitPlane, Complex.exp (L w) = Complex.Gamma w := fun w hw ↦ by
    simp only [L]
    rw [Complex.exp_conj, TauCeti.exp_logGamma (hconj_slit hw), ← Complex.Gamma_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hL2 : L 2 = 0 := by simp [L, map_ofNat]
  simpa [L] using congrArg (starRingEnd ℂ) (TauCeti.eqOn_logGamma hL_diff hL_exp hL2 hz)

private noncomputable def complexTheta (w : ℂ) : ℂ :=
  (TauCeti.logGamma ((1 / 4 : ℂ) + w / 2 * Complex.I) -
      TauCeti.logGamma ((1 / 4 : ℂ) - w / 2 * Complex.I)) /
    (2 * Complex.I) - (w / 2) * (Real.log Real.pi : ℂ)

private lemma differentiableOn_complexTheta :
    DifferentiableOn ℂ complexTheta {w : ℂ | |w.im| < 1 / 2} := by
  intro w hw
  have hw_abs : |w.im| < 1 / 2 := hw
  obtain ⟨hw_gt, hw_lt⟩ := abs_lt.mp hw_abs
  have hplus : (1 / 4 : ℂ) + w / 2 * Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hminus : (1 / 4 : ℂ) - w / 2 * Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hd_aff := (differentiableAt_id.div_const (2 : ℂ)).mul_const Complex.I (x := w)
  have hd_plus := (TauCeti.differentiableOn_logGamma.differentiableAt
    (Complex.isOpen_slitPlane.mem_nhds hplus)).comp w (hd_aff.const_add (1 / 4 : ℂ))
  have hd_minus := (TauCeti.differentiableOn_logGamma.differentiableAt
    (Complex.isOpen_slitPlane.mem_nhds hminus)).comp w ((differentiableAt_const _).sub hd_aff)
  have hd_lin := (differentiableAt_id.div_const (2 : ℂ)).mul_const (Real.log Real.pi : ℂ) (x := w)
  exact (((hd_plus.sub hd_minus).div_const (2 * Complex.I)).sub hd_lin).differentiableWithinAt

private lemma complexTheta_ofReal (t : ℝ) :
    complexTheta (t : ℂ) = (ExplicitPrimeAbundancy.riemannSiegelTheta t : ℂ) := by
  set z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
  have hz_plus : (1 / 4 : ℂ) + (t : ℂ) / 2 * Complex.I = z := by simp [z]
  have hz_minus : (1 / 4 : ℂ) - (t : ℂ) / 2 * Complex.I = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z, map_ofNat]
  have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z]))
  have him_div : ∀ u : ℂ, (u - starRingEnd ℂ u) / (2 * Complex.I) = (u.im : ℂ) := fun u ↦ by
    rw [Complex.sub_conj]; push_cast; field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]
  rw [complexTheta, hz_plus, hz_minus, logGamma_conj hz_slit, him_div,
    ExplicitPrimeAbundancy.riemannSiegelTheta_eq]
  dsimp only [z]; push_cast; ring

private lemma exists_riemannSiegelTheta_unit_diff_ne {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∃ t ∈ Set.Ioo a b,
      ExplicitPrimeAbundancy.riemannSiegelTheta (t + 1) -
        ExplicitPrimeAbundancy.riemannSiegelTheta t ≠ c := by
  by_contra! hconst
  set U : Set ℂ := {w : ℂ | |w.im| < 1 / 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_preconn : IsPreconnected U := by
    have hU_eq : U = Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      ext w; change |w.im| < 1 / 2 ↔ -1 / 2 < w.im ∧ w.im < 1 / 2; rw [abs_lt]; norm_num
    rw [hU_eq]
    exact ((convex_Ioo (-1 / 2 : ℝ) (1 / 2)).linear_preimage
      Complex.imCLM.toLinearMap).isPreconnected
  set G : ℂ → ℂ := fun w ↦ complexTheta (w + 1) - complexTheta w - (c : ℂ)
  have hG_anal : AnalyticOnNhd ℂ G U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU_open
    have hw1 : w + 1 ∈ U := by simpa [U] using hw
    have hd1 := (differentiableOn_complexTheta.differentiableAt (hU_open.mem_nhds hw1)).comp w
      (differentiableAt_id.add_const 1)
    have hd0 := differentiableOn_complexTheta.differentiableAt (hU_open.mem_nhds hw)
    exact ((hd1.sub hd0).sub (differentiableAt_const _)).differentiableWithinAt
  set t₀ : ℝ := (a + b) / 2
  set x : ℕ → ℝ := fun k ↦ t₀ + (b - a) / (4 * ((k : ℝ) + 1))
  have hx_tendsto : Tendsto (fun k : ℕ ↦ (x k : ℂ)) atTop (𝓝[≠] (t₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · have hdenom : Tendsto (fun k : ℕ ↦ 4 * ((k : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
      exact (Complex.continuous_ofReal.tendsto t₀).comp
        (by simpa [x] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hdenom))
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
      have hpos : 0 < (b - a) / (4 * ((k : ℝ) + 1)) := div_pos (sub_pos.mpr hab) (by positivity)
      linarith [show x k = t₀ + (b - a) / (4 * ((k : ℝ) + 1)) from rfl]
  have hx_zero : ∀ k : ℕ, G (x k : ℂ) = 0 := fun k ↦ by
    have hk1 : 4 ≤ 4 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep_pos : 0 < (b - a) / (4 * ((k : ℝ) + 1)) := div_pos (sub_pos.mpr hab) (by positivity)
    have hstep_le : (b - a) / (4 * ((k : ℝ) + 1)) ≤ (b - a) / 4 :=
      div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity) hk1
    have htx : x k = (a + b) / 2 + (b - a) / (4 * ((k : ℝ) + 1)) := rfl
    have h1c : (x k : ℂ) + 1 = ((x k + 1 : ℝ) : ℂ) := by push_cast; ring
    simp only [G, h1c, complexTheta_ofReal]
    exact_mod_cast sub_eq_zero.mpr (hconst (x k) ⟨by linarith, by linarith⟩)
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), G z = 0 := fun h ↦
    ((hx_tendsto.eventually h).and (Eventually.of_forall hx_zero)).exists.elim
      fun _ ⟨hne, heq⟩ ↦ hne heq
  have hG_eq0 : Set.EqOn G 0 U :=
    hG_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_preconn (by simp [U]) hfreq
  have had : ∀ t : ℝ,
      ExplicitPrimeAbundancy.riemannSiegelTheta (t + 1) -
        ExplicitPrimeAbundancy.riemannSiegelTheta t = c := fun t ↦ by
    have hz := hG_eq0 (show (t : ℂ) ∈ U by simp [U])
    have h1c : (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) := by push_cast; ring
    simp only [G, h1c, complexTheta_ofReal, Pi.zero_apply] at hz
    linarith [show ExplicitPrimeAbundancy.riemannSiegelTheta (t + 1) -
      ExplicitPrimeAbundancy.riemannSiegelTheta t - c = 0 by exact_mod_cast hz]
  have hn_eq : ∀ n : ℕ, ExplicitPrimeAbundancy.riemannSiegelTheta n = n * c := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [had n, ih]
  have hc_lt : c < 5 := by
    have h1 := hn_eq 1; simp only [Nat.cast_one, one_mul] at h1
    have hst1 := ExplicitPrimeAbundancy.abs_riemannSiegelTheta_sub_le (le_rfl : (1 : ℝ) ≤ 1)
    have hlog_neg : Real.log (1 / (2 * Real.pi)) < 0 :=
      Real.log_neg (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith [Real.pi_gt_three]))
    linarith [(abs_le.mp hst1).2, Real.pi_pos]
  set N : ℕ := Nat.ceil (2 * Real.pi * Real.exp 14)
  set T : ℝ := (N : ℝ)
  have hT_ge_exp : 2 * Real.pi * Real.exp 14 ≤ T := Nat.le_ceil _
  have hexp14 : 1 ≤ Real.exp 14 := Real.one_le_exp (by norm_num)
  have hT_ge6 : 6 ≤ T := by nlinarith [Real.pi_gt_three, hexp14, hT_ge_exp]
  have hlog_ge : 14 ≤ Real.log (T / (2 * Real.pi)) :=
    (Real.log_exp 14).symm.trans_le
      (Real.log_le_log (Real.exp_pos 14) ((le_div_iff₀ (by positivity)).mpr (by linarith)))
  have hstT := ExplicitPrimeAbundancy.abs_riemannSiegelTheta_sub_le (by linarith : 1 ≤ T)
  have h5T : 5 / T ≤ 5 := div_le_self (by norm_num) (by linarith)
  nlinarith [(abs_le.mp hstT).1, hlog_ge, h5T, Real.pi_lt_four, hT_ge6, hn_eq N, hc_lt]

private lemma exists_Icc_subset_Ioo_disjoint_finset {T₀ : ℝ} (hT₀ : 0 < T₀) (B : Finset ℝ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < T₀ ∧ ∀ x ∈ B, ¬(a ≤ x ∧ x ≤ b) := by
  classical
  set B' : Finset ℝ := B.filter (fun x ↦ 0 < x ∧ x < T₀)
  rcases B'.eq_empty_or_nonempty with hemp | hne
  · refine ⟨T₀ / 3, 2 * T₀ / 3, by linarith, by linarith, by linarith, fun x hx ⟨hax, hxb⟩ ↦ ?_⟩
    have hmem : x ∈ B' := Finset.mem_filter.mpr ⟨hx, by linarith, by linarith⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  · set m : ℝ := B'.min' hne
    obtain ⟨hm_pos, hm_lt⟩ := (Finset.mem_filter.mp (Finset.min'_mem B' hne)).2
    refine ⟨m / 3, 2 * m / 3, by linarith, by linarith, by linarith, fun x hx ⟨hax, hxb⟩ ↦ ?_⟩
    linarith [Finset.min'_le B' x (Finset.mem_filter.mpr ⟨hx, by linarith, by linarith⟩)]

/-- At the critical lower height `T₀ = exp (-4 * π)` where `2 + 1 * L(T₀) = 0`, the unit-shift
second moment `∫ t in 0..T₀, (S(t + 1) - S(t)) ^ 2` is strictly positive. -/
theorem integral_riemannZetaArg_sub_sq_exp_neg_four_pi_pos :
    0 < ∫ t in (0 : ℝ)..Real.exp (-4 * Real.pi),
      (riemannZetaArg (t + 1) - riemannZetaArg t) ^ 2 := by
  classical
  set T₀ : ℝ := Real.exp (-4 * Real.pi)
  have hT₀_pos : 0 < T₀ := Real.exp_pos _
  set Z : Finset ℂ := zetaZerosIoc (T₀ + 1)
  set B : Finset ℝ := Z.image Complex.im ∪ Z.image (fun ρ ↦ ρ.im - 1)
  obtain ⟨a, b, ha_pos, hab, hb_lt, hB⟩ := exists_Icc_subset_Ioo_disjoint_finset hT₀_pos B
  have hN0 : ∀ t ∈ Set.Icc a b, zeroCount t = zeroCount a := fun t ht ↦ by
    have hdiff := zeroCount_sub_eq_sum_Ioc ht.1
    have hemp : (zetaZerosIoc t).filter (fun ρ ↦ a < ρ.im) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro ρ hρ
      obtain ⟨hρ_mem, hgt⟩ := Finset.mem_filter.mp hρ
      exact hB ρ.im (Finset.mem_union_left _
        (Finset.mem_image_of_mem Complex.im (zetaZerosIoc_mono (by linarith [ht.2]) hρ_mem)))
        ⟨hgt.le, (mem_zetaZerosIoc.mp hρ_mem).2.2.trans ht.2⟩
    rw [hemp, Finset.sum_empty] at hdiff; linarith
  have hN1 : ∀ t ∈ Set.Icc a b, zeroCount (t + 1) = zeroCount (a + 1) := fun t ht ↦ by
    have hdiff := zeroCount_sub_eq_sum_Ioc (by linarith [ht.1] : a + 1 ≤ t + 1)
    have hemp : (zetaZerosIoc (t + 1)).filter (fun ρ ↦ a + 1 < ρ.im) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro ρ hρ
      obtain ⟨hρ_mem, hgt⟩ := Finset.mem_filter.mp hρ
      have hle1 : ρ.im ≤ t + 1 := (mem_zetaZerosIoc.mp hρ_mem).2.2
      exact hB (ρ.im - 1) (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun z : ℂ ↦ z.im - 1)
          (zetaZerosIoc_mono (by linarith [ht.2]) hρ_mem)))
        ⟨by linarith, by linarith [ht.2]⟩
    rw [hemp, Finset.sum_empty] at hdiff; linarith
  set g : ℝ → ℝ := fun t ↦
    ((zeroCount (a + 1) - zeroCount a) -
      (ExplicitPrimeAbundancy.riemannSiegelTheta (t + 1) -
        ExplicitPrimeAbundancy.riemannSiegelTheta t) / Real.pi) ^ 2
  have hg_cont : Continuous g := by
    have hθ1 : Continuous (fun t : ℝ ↦ ExplicitPrimeAbundancy.riemannSiegelTheta (t + 1)) :=
      ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.comp (continuous_id.add continuous_const)
    exact (continuous_const.sub
      ((hθ1.sub ExplicitPrimeAbundancy.continuous_riemannSiegelTheta).div_const Real.pi)).pow 2
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ :=
    exists_riemannSiegelTheta_unit_diff_ne hab ((zeroCount (a + 1) - zeroCount a) * Real.pi)
  have hgt₀_pos : 0 < g t₀ := by
    refine sq_pos_of_ne_zero fun h0 ↦ ht₀_ne ?_
    rw [sub_eq_zero.mp h0, div_mul_cancel₀ _ Real.pi_pos.ne']
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t₀)) (g t₀ / 2) (half_pos hgt₀_pos)
  set r : ℝ := min (δ / 2) (min (t₀ - a) (b - t₀))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos)
    (lt_min (sub_pos.mpr ht₀_mem.1) (sub_pos.mpr ht₀_mem.2))
  have hr_ta : r ≤ t₀ - a := (min_le_right _ _).trans (min_le_left _ _)
  have hr_bt : r ≤ b - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  set u : ℝ := t₀ - r / 2 with hu_def
  set v : ℝ := t₀ + r / 2 with hv_def
  have hau : a ≤ u := by linarith
  have huv : u ≤ v := by linarith
  have hvb : v ≤ b := by linarith
  set f : ℝ → ℝ := fun t ↦ (riemannZetaArg (t + 1) - riemannZetaArg t) ^ 2
  have hlb_uv : ∀ t ∈ Set.Icc u v, g t₀ / 2 ≤ f t := fun t ht ↦ by
    have htab : t ∈ Set.Icc a b := ⟨hau.trans ht.1, ht.2.trans hvb⟩
    have hfg : f t = g t := by
      simp only [f, g, riemannZetaArg_eq_sub_theta (ha_pos.le.trans htab.1),
        riemannZetaArg_eq_sub_theta (by linarith [ha_pos, htab.1] : 0 ≤ t + 1),
        hN0 t htab, hN1 t htab]
      congr 1; ring
    have hrδ : r ≤ δ / 2 := min_le_left _ _
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hgt := hδ hdist
    rw [Real.dist_eq, abs_lt] at hgt
    linarith
  have hint0u : IntervalIntegrable f volume 0 u :=
    intervalIntegrable_riemannZetaArg_sub_sq (h := 1) le_rfl (ha_pos.le.trans hau)
      (by norm_num) (by linarith [ha_pos, hau])
  have hintuv : IntervalIntegrable f volume u v :=
    intervalIntegrable_riemannZetaArg_sub_sq (h := 1) (ha_pos.le.trans hau)
      ((ha_pos.le.trans hau).trans huv) (by linarith [ha_pos, hau])
      (by linarith [ha_pos, hau, huv])
  have hintvT : IntervalIntegrable f volume v T₀ :=
    intervalIntegrable_riemannZetaArg_sub_sq (h := 1) ((ha_pos.le.trans hau).trans huv) hT₀_pos.le
      (by linarith [ha_pos, hau, huv]) (by linarith [hT₀_pos])
  have hint_uv_pos : 0 < ∫ t in u..v, f t := by
    have hmono := intervalIntegral.integral_mono_on huv intervalIntegrable_const hintuv hlb_uv
    rw [intervalIntegral.integral_const, smul_eq_mul, show v - u = r by ring] at hmono
    exact lt_of_lt_of_le (mul_pos hr_pos (half_pos hgt₀_pos)) hmono
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..u, f t :=
    intervalIntegral.integral_nonneg (ha_pos.le.trans hau) fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ t in v..T₀, f t :=
    intervalIntegral.integral_nonneg (hvb.trans hb_lt.le) fun _ _ ↦ sq_nonneg _
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hint0u hintuv
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint0u.trans hintuv) hintvT
  change 0 < ∫ t in (0 : ℝ)..T₀, f t
  linarith

/-- At the critical threshold height `T₀ = exp (-4 * π)` and unit shift `h = 1`, the argument
`2 + 1 * L(T₀)` of the logarithm in the Fujii–Tsang formula vanishes identically. -/
theorem two_add_logScale_exp_neg_four_pi :
    2 + 1 * logScale (Real.exp (-4 * Real.pi)) = 0 := by
  have hL : logScale (Real.exp (-4 * Real.pi)) = -2 := by
    rw [logScale_def, Real.log_exp]; field_simp [Real.pi_pos.ne']; ring
  rw [hL]; norm_num

/-- Sharpness of the lower height hypothesis `3 ≤ T` in `fujii_riemannZetaArg_second_moment`:
weakening `3 ≤ T` to `0 < T` refutes the bound at `T = exp (-4 * π)` and `h = 1`. -/
theorem not_fujii_riemannZetaArg_second_moment_without_three_le :
    ¬ ∃ C > 0, ∀ T : ℝ, 0 < T → ∀ h : ℝ, 0 < h → h ≤ 1 →
      |(∫ t in (0 : ℝ)..T, (riemannZetaArg (t + h) - riemannZetaArg t) ^ 2) -
        (T / Real.pi ^ 2) * Real.log (2 + h * logScale T)| ≤
        C * T * Real.sqrt (Real.log (2 + h * logScale T)) := by
  rintro ⟨C, _, hC⟩
  set T₀ : ℝ := Real.exp (-4 * Real.pi)
  have hspec := hC T₀ (Real.exp_pos _) 1 zero_lt_one le_rfl
  rw [two_add_logScale_exp_neg_four_pi, Real.log_zero, mul_zero, sub_zero, Real.sqrt_zero,
    mul_zero] at hspec
  linarith [le_abs_self (∫ t in (0 : ℝ)..T₀, (riemannZetaArg (t + 1) - riemannZetaArg t) ^ 2),
    hspec, integral_riemannZetaArg_sub_sq_exp_neg_four_pi_pos]

end RiemannZeta.PairCorrelation
