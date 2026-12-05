module

public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.PowerSeriesRadius
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.AbscissaAlgebra
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.DirichletExponential
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.PoleCancellation
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.PrimePowerDivergence

import Mathlib.Analysis.Complex.Convex
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Landau's Real-Singularity Theorem, Exponential Positive Dirichlet Series, and Pole Cancellation

This headline module unifies the five pillars of Landau's real-axis singularity theory and
Rankin--Landau boundary non-vanishing for positive and exponential Dirichlet series:
1. **Master Landau Real-Singularity & Taylor-Radius Synthesis** (`PowerSeriesRadius` +
   `AbscissaAlgebra` + `TauCeti.NumberTheory.LSeries.Landau`).
2. **Exponential Log-Dirichlet Landau Singularity & Cubic-Newton Abscissa Bounds**
   (`DirichletExponential` + `AbscissaAlgebra` + `PrimePowerDivergence`).
3. **Master Exponential Newton--Landau Double-Pole & `2-4-1-2` / `1-2-4-1` Edge Engines**
   (`DirichletExponential` + `PrimePowerDivergence` + `PoleCancellation`).
4. **Concrete Classical Instantiations (`L(1 + it, χ) ≠ 0`, `ζ(1 + it) ≠ 0`, `s = 1 / m`,
   `s = 1 / 3`) & Sharpness Contrasts (`dirichletExp logZetaCoeff` vs `altZetaCoeffs`)**.

## Main declarations

* `ModularSymbols.LandauDirichlet.dirichletTaylorCoeff` and
  `ModularSymbols.LandauDirichlet.reflectedDirichletTaylor`: real Dirichlet--Taylor coefficients and
  reflected power series around real centers.
* `ModularSymbols.LandauDirichlet.master_landau_of_abscissaOfConv`,
  `ModularSymbols.LandauDirichlet.abscissaOfConv_dirichletExp_eq`,
  `ModularSymbols.LandauDirichlet.exp_newton_energy_abscissa`, and
  `ModularSymbols.LandauDirichlet.dirichlet_LFunction_one_add_I_mul_ne_zero`: master Landau
  singularity, exponential abscissa preservation, Newton coercivity, and classical edge witnesses.

## Source correspondence

* E. Landau (1905), *Math. Ann.* **61**, 527–550, and (1909), *Handbuch*, B. G. Teubner, Leipzig.
* G. H. Hardy and M. Riesz (1915), *The General Theory of Dirichlet's Series*, Cambridge.
* R. A. Rankin (1939), *Proc. Cambridge Philos. Soc.* **35**, 357–372.
* G. Tenenbaum (1995), *Introduction to Analytic and Probabilistic Number Theory*, Ch. II.1.
* H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, GSM **17**, AMS, Ch. 5 & Ch. 13.
-/

@[expose] public section

namespace ModularSymbols.LandauDirichlet

open Asymptotics Complex Filter Finset Metric Set
open scoped ComplexOrder Topology

/-! ### Part 1: Master Landau Real-Singularity, Taylor Radius & Abscissa Equivariance -/
/-- The `k`-th real Dirichlet--Taylor coefficient `(k!)⁻¹ * Re(L((log)^k a, c))` of `a` at `c`. -/
noncomputable def dirichletTaylorCoeff (a : ℕ → ℂ) (c : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re

/-- Defining formula for `dirichletTaylorCoeff`. -/
theorem dirichletTaylorCoeff_def (a : ℕ → ℂ) (c : ℝ) (k : ℕ) : dirichletTaylorCoeff a c k =
      (k.factorial : ℝ)⁻¹ * (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re := rfl

/-- The reflected Dirichlet--Taylor series `w ↦ ∑' k, dirichletTaylorCoeff a c k * w ^ k`. -/
noncomputable def reflectedDirichletTaylor (a : ℕ → ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, (dirichletTaylorCoeff a c k : ℂ) * w ^ k

/-- Defining formula for `reflectedDirichletTaylor`. -/
theorem reflectedDirichletTaylor_def (a : ℕ → ℂ) (c : ℝ) (w : ℂ) :
    reflectedDirichletTaylor a c w = ∑' k : ℕ, (dirichletTaylorCoeff a c k : ℂ) * w ^ k := rfl

private lemma logPowMul_zero_seq : ∀ k : ℕ, LSeries.logMul^[k] (0 : ℕ → ℂ) = 0
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', logPowMul_zero_seq k]
    ext n
    simp [LSeries.logMul]

/-- All Dirichlet--Taylor coefficients of the zero sequence vanish. -/
@[simp]
theorem dirichletTaylorCoeff_zero_seq (c : ℝ) (k : ℕ) : dirichletTaylorCoeff 0 c k = 0 := by
  rw [dirichletTaylorCoeff_def, logPowMul_zero_seq k, LSeries_zero, Pi.zero_apply, zero_re,
    mul_zero]

/-- The reflected Dirichlet--Taylor series of the zero sequence vanishes identically. -/
@[simp]
theorem reflectedDirichletTaylor_zero_seq (c : ℝ) (w : ℂ) : reflectedDirichletTaylor 0 c w = 0 := by
  simp [reflectedDirichletTaylor_def]

/-- At `w = 0`, `reflectedDirichletTaylor a c 0` evaluates to `(LSeries a c).re`. -/
@[simp] theorem reflectedDirichletTaylor_apply_zero (a : ℕ → ℂ) (c : ℝ) :
    reflectedDirichletTaylor a c 0 = ((LSeries a (c : ℂ)).re : ℂ) := by
  rw [reflectedDirichletTaylor_def, tsum_eq_single 0]
  · simp [dirichletTaylorCoeff_def]
  · exact fun k hk ↦ by rw [zero_pow hk, mul_zero]

private lemma logMul_delta_eq_zero : LSeries.logMul LSeries.delta = 0 := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp [LSeries.logMul]
  · simp [LSeries.logMul, LSeries.delta, hn]

/-- Concrete producer (`k = 0`): `dirichletTaylorCoeff LSeries.delta c 0 = 1`. -/
@[simp]
theorem dirichletTaylorCoeff_delta_zero (c : ℝ) : dirichletTaylorCoeff LSeries.delta c 0 = 1 := by
  rw [dirichletTaylorCoeff_def, Function.iterate_zero_apply, congrFun LSeries_delta (c : ℂ)]
  simp

/-- Concrete producer: `reflectedDirichletTaylor LSeries.delta c` equals `1` everywhere on `ℂ`. -/
@[simp] theorem reflectedDirichletTaylor_delta (c : ℝ) (w : ℂ) :
    reflectedDirichletTaylor LSeries.delta c w = 1 := by
  rw [reflectedDirichletTaylor_def, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hiter : LSeries.logMul^[m + 1] LSeries.delta = 0 := by
      rw [Function.iterate_succ_apply, logMul_delta_eq_zero, logPowMul_zero_seq m]
    rw [dirichletTaylorCoeff_def, hiter, LSeries_zero, Pi.zero_apply, zero_re, mul_zero,
      Complex.ofReal_zero, zero_mul]

private lemma lSeries_logPowMul_nonneg_of_lt {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (k : ℕ) :
    0 ≤ LSeries (LSeries.logMul^[k] a) (c : ℂ) := by
  rw [show LSeries (LSeries.logMul^[k] a) (c : ℂ) =
      (-1 : ℂ) ^ k * iteratedDeriv k (LSeries a) (c : ℂ) by
    rw [LSeries_iteratedDeriv k (by simpa using hc), ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨k, rfl⟩, one_mul]]
  exact LSeries.iteratedDeriv_alternating ha hc k

/-- Nonnegativity of `dirichletTaylorCoeff a c k` when `0 ≤ a` and `abscissaOfAbsConv a < c`. -/
theorem dirichletTaylorCoeff_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (k : ℕ) : 0 ≤ dirichletTaylorCoeff a c k := by
  rw [dirichletTaylorCoeff_def]
  exact mul_nonneg (by positivity) (Complex.le_def.mp (lSeries_logPowMul_nonneg_of_lt ha hc k)).1

private lemma dirichletTaylorCoeff_term_eq {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ}
    (hc : LSeries.abscissaOfAbsConv a < c) (w : ℂ) (k : ℕ) :
    (dirichletTaylorCoeff a c k : ℂ) * w ^ k = (k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (LSeries a) (c : ℂ) * (((c : ℂ) - w) - (c : ℂ)) ^ k := by
  have hL := lSeries_logPowMul_nonneg_of_lt ha hc k
  set lk : ℝ := (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re
  have hLreal : LSeries (LSeries.logMul^[k] a) (c : ℂ) = (lk : ℂ) :=
    Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.symm ▸ hL)
  have hiter : iteratedDeriv k (LSeries a) (c : ℂ) = (-1 : ℂ) ^ k * (lk : ℂ) := by
    rw [LSeries_iteratedDeriv k (by simpa using hc), hLreal]
  have hpow : (-1 : ℂ) ^ k * (-w) ^ k = w ^ k := by
    rw [← mul_pow]
    ring
  rw [dirichletTaylorCoeff_def, hiter, show ((c : ℂ) - w) - (c : ℂ) = -w by ring]
  calc
    ((((k.factorial : ℝ)⁻¹ * lk : ℝ) : ℂ)) * w ^ k
        = (k.factorial : ℂ)⁻¹ * (lk : ℂ) * ((-1 : ℂ) ^ k * (-w) ^ k) := by
          rw [hpow]
          push_cast
          ring
    _ = (k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (lk : ℂ)) * (-w) ^ k := by ring

/-- On `Metric.ball 0 (c - σ)` (`abscissaOfAbsConv a ≤ σ`, `0 ≤ a`), the reflected Taylor series
sums to `LSeries a (c - w)`. -/
theorem hasSum_reflectedDirichletTaylor_on_ball {a : ℕ → ℂ} (ha : 0 ≤ a) {σ c : ℝ}
    (habs : LSeries.abscissaOfAbsConv a ≤ (σ : EReal)) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (c - σ)) :
    HasSum (fun k : ℕ ↦ (dirichletTaylorCoeff a c k : ℂ) * w ^ k) (LSeries a ((c : ℂ) - w)) := by
  have hnorm : ‖w‖ < c - σ := by simpa [Metric.mem_ball] using hw
  have habsc : LSeries.abscissaOfAbsConv a < c :=
    habs.trans_lt (by exact_mod_cast (by linarith [norm_nonneg w] : σ < c))
  have hz : (c : ℂ) - w ∈ Metric.ball (c : ℂ) (c - σ) := by
    rw [Metric.mem_ball, dist_eq_norm, show (c : ℂ) - w - (c : ℂ) = -w by ring, norm_neg]
    exact hnorm
  exact (PowerSeries.hasSum_taylorSeries_lSeries_on_ball habs hz).congr_fun fun k ↦
    dirichletTaylorCoeff_term_eq ha habsc w k

/-- On `Metric.ball 0 (c - σ)`, `reflectedDirichletTaylor a c w = LSeries a (c - w)`. -/
theorem reflectedDirichletTaylor_eq_lSeries_sub {a : ℕ → ℂ} (ha : 0 ≤ a) {σ c : ℝ}
    (habs : LSeries.abscissaOfAbsConv a ≤ (σ : EReal)) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (c - σ)) :
    reflectedDirichletTaylor a c w = LSeries a ((c : ℂ) - w) :=
  (reflectedDirichletTaylor_def a c w).trans
    (hasSum_reflectedDirichletTaylor_on_ball ha habs hw).tsum_eq

private lemma norm_sub_ofReal_sub_eq (c σ : ℝ) (w : ℂ) :
    ‖(c : ℂ) - w - (σ : ℂ)‖ = ‖w - ((c - σ : ℝ) : ℂ)‖ := by
  rw [show (c : ℂ) - w - (σ : ℂ) = -(w - ((c - σ : ℝ) : ℂ)) by
    push_cast
    ring, norm_neg]

/-- **Equivalence of Open-Disk Analytic Extension and Reflected Power-Series Continuation**: for `0
≤ a` and `abscissaOfAbsConv a ≤ σ < c`, `LSeries a` admits a holomorphic extension to an open disk
around `σ` iff `reflectedDirichletTaylor a c` continues analytically across `c - σ`. -/
theorem exists_ball_analyticExtension_iff_reflected_continuation {a : ℕ → ℂ} (ha : 0 ≤ a) {σ c : ℝ}
    (habs : LSeries.abscissaOfAbsConv a ≤ (σ : EReal)) (hc : σ < c) :
    (∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (σ : ℂ) r) ∧
        ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re → F s = LSeries a s) ↔
      PowerSeries.HasAnalyticContinuationAcross
        (reflectedDirichletTaylor a c) 0 (c - σ) ((c - σ : ℝ) : ℂ) := by
  rw [PowerSeries.hasAnalyticContinuationAcross_def]
  constructor
  · rintro ⟨r, hr, F, hF, hFeq⟩
    refine ⟨r, hr, fun w ↦ F ((c : ℂ) - w), ?_, fun w hw ↦ ?_⟩
    · refine hF.comp ((differentiableOn_const (c : ℂ)).sub differentiableOn_id) fun w hw ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      rwa [norm_sub_ofReal_sub_eq]
    · have hw_norm : ‖w‖ < c - σ := by simpa [Metric.mem_ball] using hw.1
      have hw_ball : (c : ℂ) - w ∈ Metric.ball (σ : ℂ) r := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_ofReal_sub_eq]
        simpa [Metric.mem_ball, dist_eq_norm] using hw.2
      have hw_re : σ < ((c : ℂ) - w).re := by
        simp only [sub_re, ofReal_re]
        linarith [Complex.re_le_norm w]
      dsimp only
      rw [hFeq ((c : ℂ) - w) hw_ball hw_re, ← reflectedDirichletTaylor_eq_lSeries_sub ha habs hw.1]
  · rintro ⟨r, hr, G, hG, hGeq⟩
    have hFdiff : DifferentiableOn ℂ (fun s ↦ G ((c : ℂ) - s)) (Metric.ball (σ : ℂ) r) := by
      refine hG.comp ((differentiableOn_const (c : ℂ)).sub differentiableOn_id) fun s hs ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hs ⊢
      rwa [show (c : ℂ) - s - ((c - σ : ℝ) : ℂ) = -(s - (σ : ℂ)) by
        push_cast
        ring, norm_neg]
    refine ⟨r, hr, fun s ↦ G ((c : ℂ) - s), hFdiff, ?_⟩
    set U : Set ℂ := Metric.ball (σ : ℂ) r ∩ {s : ℂ | σ < s.re}
    have hUopen : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hUconn : IsPreconnected U :=
      ((convex_ball (σ : ℂ) r).inter (convex_halfSpace_re_gt σ)).isPreconnected
    have hF_an : AnalyticOnNhd ℂ (fun s ↦ G ((c : ℂ) - s)) U :=
      (hFdiff.mono Set.inter_subset_left).analyticOnNhd hUopen
    have hL_an : AnalyticOnNhd ℂ (LSeries a) U :=
      (LSeries_analyticOnNhd a).mono fun s hs ↦
        Set.mem_ofPred.mpr (habs.trans_lt (by exact_mod_cast hs.2))
    set η : ℝ := min r (c - σ) / 2
    have hcs : 0 < c - σ := sub_pos.mpr hc
    have hη_pos : 0 < η := by positivity
    have hη_r : η < r := by
      dsimp [η]
      linarith [min_le_left r (c - σ)]
    have hη_cs : η < c - σ := by
      dsimp [η]
      linarith [min_le_right r (c - σ)]
    set s₀ : ℂ := ((σ + η : ℝ) : ℂ)
    have hs₀U : s₀ ∈ U := by
      refine ⟨?_, by simp [s₀, hη_pos]⟩
      rw [Metric.mem_ball, dist_eq_norm, show s₀ - (σ : ℂ) = (η : ℂ) by
        dsimp [s₀]
        push_cast
        ring, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      exact hη_r
    set V : Set ℂ := (fun s : ℂ ↦ (c : ℂ) - s) ⁻¹'
      (Metric.ball (0 : ℂ) (c - σ) ∩ Metric.ball ((c - σ : ℝ) : ℂ) r)
    have hVopen : IsOpen V :=
      (isOpen_ball.inter isOpen_ball).preimage (continuous_const.sub continuous_id)
    have hs₀V : s₀ ∈ V := by
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [Metric.mem_ball, dist_eq_norm, sub_zero,
          show (c : ℂ) - s₀ = ((c - σ - η : ℝ) : ℂ) by
            dsimp [s₀]
            push_cast
            ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · dsimp only
        rw [Metric.mem_ball, dist_eq_norm,
          show (c : ℂ) - s₀ - ((c - σ : ℝ) : ℂ) = ((-η : ℝ) : ℂ) by
            dsimp [s₀]
            push_cast
            ring, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
        exact hη_r
    have hev : (fun s ↦ G ((c : ℂ) - s)) =ᶠ[𝓝 s₀] LSeries a := by
      refine eventuallyEq_iff_exists_mem.mpr ⟨V, hVopen.mem_nhds hs₀V, fun s hsV ↦ ?_⟩
      dsimp only
      rw [hGeq hsV, reflectedDirichletTaylor_eq_lSeries_sub ha habs hsV.1, sub_sub_cancel]
    exact fun s hs_b hs_re ↦
      hF_an.eqOn_of_preconnected_of_eventuallyEq hL_an hUconn hs₀U hev ⟨hs_b, hs_re⟩

/-- **Master Landau Real-Singularity & Exact Taylor-Radius Theorem**: for `0 ≤ a` with finite
abscissa `abscissaOfAbsConv a = σ`, `abscissaOfConv a = σ`, `LSeries a` has no analytic extension
across `σ`, and at every real center `c > σ` its Taylor series converges on `Metric.ball c (c -
σ)`, diverges at every real `x < σ`, and has no reflected continuation across `c - σ`. -/
theorem master_landau_real_singularity_and_taylor_radius {a : ℕ → ℂ} (ha : 0 ≤ a) {σ : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) :
    TauCeti.LSeries.abscissaOfConv a = (σ : EReal) ∧ ¬ TauCeti.LSeries.HasAnalyticExtensionAt a σ ∧
    (∀ {c : ℝ} {z : ℂ}, z ∈ Metric.ball (c : ℂ) (c - σ) → HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * (z - (c : ℂ)) ^ k)
      (LSeries a z)) ∧ (∀ {c x : ℝ}, σ < c → x < σ → ¬ Summable (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * ((x : ℂ) - (c : ℂ)) ^ k)) ∧
    (∀ {c : ℝ}, σ < c → ¬ PowerSeries.HasAnalyticContinuationAcross
      (reflectedDirichletTaylor a c) 0 (c - σ) ((c - σ : ℝ) : ℂ)) :=
  ⟨(Abscissa.abscissaOfConv_eq_abscissaOfAbsConv ha).trans habs, TauCeti.LSeries.landau ha habs,
    fun hz ↦ PowerSeries.hasSum_taylorSeries_lSeries_on_ball habs.le hz,
    fun hc hx ↦ PowerSeries.not_summable_taylorSeries_lSeries_of_lt_abscissa ha habs hc hx,
    fun {c} hc ↦ by
      have href : reflectedDirichletTaylor a c = fun w : ℂ ↦ ∑' k : ℕ,
          (((k.factorial : ℝ)⁻¹ *
            (LSeries (LSeries.logMul^[k] a) (c : ℂ)).re : ℝ) : ℂ) * w ^ k := by
        ext w
        rw [reflectedDirichletTaylor_def]
        exact tsum_congr fun k ↦ by rw [dirichletTaylorCoeff_def]
      rw [href]
      exact PowerSeries.not_hasAnalyticContinuationAcross_reflected_lSeries ha habs hc⟩

/-- Ordinary-abscissa form of the Master Landau Real-Singularity & Exact Taylor-Radius Theorem. -/
theorem master_landau_of_abscissaOfConv {a : ℕ → ℂ} (ha : 0 ≤ a) {σ : ℝ}
    (hconv : TauCeti.LSeries.abscissaOfConv a = (σ : EReal)) :
    LSeries.abscissaOfAbsConv a = (σ : EReal) ∧ ¬ TauCeti.LSeries.HasAnalyticExtensionAt a σ ∧
    (∀ {c : ℝ} {z : ℂ}, z ∈ Metric.ball (c : ℂ) (c - σ) → HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * (z - (c : ℂ)) ^ k)
      (LSeries a z)) ∧ (∀ {c x : ℝ}, σ < c → x < σ → ¬ Summable (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries a) (c : ℂ) * ((x : ℂ) - (c : ℂ)) ^ k)) ∧
    (∀ {c : ℝ}, σ < c → ¬ PowerSeries.HasAnalyticContinuationAcross
      (reflectedDirichletTaylor a c) 0 (c - σ) ((c - σ : ℝ) : ℂ)) := by
  have habs := (Abscissa.abscissaOfConv_eq_abscissaOfAbsConv ha).symm.trans hconv
  have hmain := master_landau_real_singularity_and_taylor_radius ha habs
  exact ⟨habs, TauCeti.LSeries.landau_of_abscissaOfConv (fun n _ ↦ ha n) hconv,
    hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- Meromorphic pole-order theorem at `abscissaOfConv a = σ` (`0 ≤ a`). -/
theorem meromorphicOrderAt_lt_zero_of_abscissaOfConv {a : ℕ → ℂ} (ha : 0 ≤ a) {σ r : ℝ}
    (hconv : TauCeti.LSeries.abscissaOfConv a = (σ : EReal)) (hr : 0 < r) {F : ℂ → ℂ}
    (hF : MeromorphicAt F (σ : ℂ))
    (hFeq : ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re → F s = LSeries a s) :
    meromorphicOrderAt F (σ : ℂ) < 0 :=
  TauCeti.LSeries.meromorphicOrderAt_lt_zero_of_eq_LSeries ha
    ((Abscissa.abscissaOfConv_eq_abscissaOfAbsConv ha).symm.trans hconv) hr hF hFeq

/-- **Real-Twist Equivariance of Landau Singularities & Taylor Radii**. -/
theorem landau_taylor_realTwist {a : ℕ → ℂ} (ha : 0 ≤ a) {σ : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) (δ : ℝ) :
    TauCeti.LSeries.abscissaOfConv (Abscissa.realTwist a δ) = ((σ - δ : ℝ) : EReal) ∧
    LSeries.abscissaOfAbsConv (Abscissa.realTwist a δ) = ((σ - δ : ℝ) : EReal) ∧
    ¬ TauCeti.LSeries.HasAnalyticExtensionAt (Abscissa.realTwist a δ) (σ - δ) ∧
    (∀ {c : ℝ} {z : ℂ}, z ∈ Metric.ball (c : ℂ) (c - (σ - δ)) → HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries (Abscissa.realTwist a δ)) (c : ℂ) *
        (z - (c : ℂ)) ^ k) (LSeries a (z + (δ : ℂ)))) ∧
    (∀ {c x : ℝ}, σ - δ < c → x < σ - δ → ¬ Summable (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries (Abscissa.realTwist a δ)) (c : ℂ) *
        ((x : ℂ) - (c : ℂ)) ^ k)) ∧
    (∀ {c : ℝ}, σ - δ < c → ¬ PowerSeries.HasAnalyticContinuationAcross
      (reflectedDirichletTaylor (Abscissa.realTwist a δ) c) 0 (c - (σ - δ))
      ((c - (σ - δ) : ℝ) : ℂ)) := by
  have htw_abs : LSeries.abscissaOfAbsConv (Abscissa.realTwist a δ) = ((σ - δ : ℝ) : EReal) := by
    rw [Abscissa.abscissaOfAbsConv_realTwist, habs, EReal.coe_sub]
  have hm := master_landau_real_singularity_and_taylor_radius
    (Abscissa.realTwist_nonneg ha δ) htw_abs
  refine ⟨hm.1, htw_abs, hm.2.1, fun hz ↦ ?_, hm.2.2.2.1, hm.2.2.2.2⟩
  rw [← Abscissa.LSeries_realTwist]
  exact hm.2.2.1 hz

/-- **Power-Dilation Equivariance of Landau Singularities & Taylor Radii**. -/
theorem landau_taylor_powerStretch {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℂ} (ha : 0 ≤ a) {σ : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) :
    TauCeti.LSeries.abscissaOfConv (Abscissa.powerStretch m a) = ((σ / (m : ℝ) : ℝ) : EReal) ∧
    LSeries.abscissaOfAbsConv (Abscissa.powerStretch m a) = ((σ / (m : ℝ) : ℝ) : EReal) ∧
    ¬ TauCeti.LSeries.HasAnalyticExtensionAt (Abscissa.powerStretch m a) (σ / (m : ℝ)) ∧
    (∀ {c : ℝ} {z : ℂ}, z ∈ Metric.ball (c : ℂ) (c - σ / (m : ℝ)) → HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries (Abscissa.powerStretch m a)) (c : ℂ) *
        (z - (c : ℂ)) ^ k) (LSeries a ((m : ℂ) * z))) ∧
    (∀ {c x : ℝ}, σ / (m : ℝ) < c → x < σ / (m : ℝ) → ¬ Summable (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries (Abscissa.powerStretch m a)) (c : ℂ) *
        ((x : ℂ) - (c : ℂ)) ^ k)) ∧
    (∀ {c : ℝ}, σ / (m : ℝ) < c → ¬ PowerSeries.HasAnalyticContinuationAcross
      (reflectedDirichletTaylor (Abscissa.powerStretch m a) c) 0 (c - σ / (m : ℝ))
      ((c - σ / (m : ℝ) : ℝ) : ℂ)) := by
  have hst_abs := Abscissa.abscissaOfAbsConv_powerStretch_eq_div hm habs
  have hm' := master_landau_real_singularity_and_taylor_radius
    (Abscissa.powerStretch_nonneg ha) hst_abs
  refine ⟨hm'.1, hst_abs, hm'.2.1, fun hz ↦ ?_, hm'.2.2.2.1, hm'.2.2.2.2⟩
  rw [← Abscissa.LSeries_powerStretch hm]
  exact hm'.2.2.1 hz

/-- **Nonnegative Convolution Landau Singularity & Product Taylor-Radius Synthesis**. -/
theorem landau_taylor_convolution {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_pos : ∃ n ≥ 1, 0 < (a n).re) (hb_pos : ∃ m ≥ 1, 0 < (b m).re)
    {σ_a σ_b : ℝ} (habs_a : LSeries.abscissaOfAbsConv a = (σ_a : EReal))
    (habs_b : LSeries.abscissaOfAbsConv b = (σ_b : EReal)) :
    TauCeti.LSeries.abscissaOfConv (LSeries.convolution a b) = ((max σ_a σ_b : ℝ) : EReal) ∧
    LSeries.abscissaOfAbsConv (LSeries.convolution a b) = ((max σ_a σ_b : ℝ) : EReal) ∧
    ¬ TauCeti.LSeries.HasAnalyticExtensionAt (LSeries.convolution a b) (max σ_a σ_b) ∧
    (∀ {c : ℝ} {z : ℂ}, z ∈ Metric.ball (c : ℂ) (c - max σ_a σ_b) → HasSum (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries (LSeries.convolution a b)) (c : ℂ) *
        (z - (c : ℂ)) ^ k) (LSeries a z * LSeries b z)) ∧
    (∀ {c x : ℝ}, max σ_a σ_b < c → x < max σ_a σ_b → ¬ Summable (fun k : ℕ ↦
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (LSeries (LSeries.convolution a b)) (c : ℂ) *
        ((x : ℂ) - (c : ℂ)) ^ k)) ∧
    (∀ {c : ℝ}, max σ_a σ_b < c → ¬ PowerSeries.HasAnalyticContinuationAcross
      (reflectedDirichletTaylor (LSeries.convolution a b) c) 0 (c - max σ_a σ_b)
      ((c - max σ_a σ_b : ℝ) : ℂ)) := by
  have hmax_coe : max (σ_a : EReal) (σ_b : EReal) = ((max σ_a σ_b : ℝ) : EReal) := by
    rcases le_total σ_a σ_b with hle | hle
    · rw [max_eq_right hle, max_eq_right (EReal.coe_le_coe_iff.mpr hle)]
    · rw [max_eq_left hle, max_eq_left (EReal.coe_le_coe_iff.mpr hle)]
  have hconv_abs : LSeries.abscissaOfAbsConv (LSeries.convolution a b) =
      ((max σ_a σ_b : ℝ) : EReal) := by
    rw [Abscissa.abscissaOfAbsConv_convolution_of_nonneg ha hb ha_pos hb_pos, habs_a, habs_b,
      hmax_coe]
  have hmain := master_landau_real_singularity_and_taylor_radius
    (Abscissa.convolution_nonneg ha hb) hconv_abs
  refine ⟨hmain.1, hconv_abs, hmain.2.1, fun {c z} hz ↦ ?_, hmain.2.2.2.1, hmain.2.2.2.2⟩
  have hre_le : |z.re - c| ≤ ‖z - (c : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (c : ℂ))
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hgt_max : max σ_a σ_b < z.re := by linarith [(abs_lt.mp (hre_le.trans_lt hz)).1]
  have hsa := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habs_a.trans_lt (by exact_mod_cast (le_max_left σ_a σ_b).trans_lt hgt_max))
  have hsb := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habs_b.trans_lt (by exact_mod_cast (le_max_right σ_a σ_b).trans_lt hgt_max))
  rw [← LSeries_convolution' hsa hsb]
  exact hmain.2.2.1 (by rwa [Metric.mem_ball, dist_eq_norm])

/-! ### Part 2: Exponential Log-Dirichlet Landau Singularity & Newton Abscissa Bounds -/
private lemma convolution_apply (f g : ℕ → ℂ) (n : ℕ) :
    LSeries.convolution f g n = ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 :=
  congrFun (LSeries.convolution_def f g) n

private lemma convPow_zero_of_ne_one (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 1) :
    DirichletExp.convPow b 0 n = 0 := by
  rw [DirichletExp.convPow_zero]
  exact ite_eq_right hn

private lemma convPow_pos_congr_of_le {b₁ b₂ : ℕ → ℂ}
    (hb₁₀ : b₁ 0 = 0) (hb₁₁ : b₁ 1 = 0) (hb₂₀ : b₂ 0 = 0) (hb₂₁ : b₂ 1 = 0) (k : ℕ) :
    ∀ {n : ℕ}, (∀ m < n, b₁ m = b₂ m) →
      ∀ d ≤ n, DirichletExp.convPow b₁ (k + 2) d = DirichletExp.convPow b₂ (k + 2) d := by
  induction k with
  | zero =>
    intro n hlt d hd
    rw [DirichletExp.convPow_succ b₁ 1, DirichletExp.convPow_succ b₂ 1, convolution_apply,
      convolution_apply, DirichletExp.convPow_one hb₁₀, DirichletExp.convPow_one hb₂₀]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prod : p.1 * p.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rcases eq_or_ne p.1 1 with hp1 | hp1
    · rw [hp1, hb₁₁, hb₂₁, zero_mul, zero_mul]
    · rcases eq_or_ne p.2 1 with hp2 | hp2
      · rw [hp2, hb₁₁, hb₂₁, mul_zero, mul_zero]
      · obtain ⟨hp1_ne, hp2_ne⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
        have hp1_ge : 2 ≤ p.1 := by omega
        have hp2_ge : 2 ≤ p.2 := by omega
        rw [hlt p.1 (by nlinarith), hlt p.2 (by nlinarith)]
  | succ m ih =>
    intro n hlt d hd
    rw [DirichletExp.convPow_succ b₁ (m + 2), DirichletExp.convPow_succ b₂ (m + 2),
      convolution_apply, convolution_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prod : p.1 * p.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rcases eq_or_ne p.1 1 with hp1 | hp1
    · rw [hp1, DirichletExp.convPow_succ_apply_one hb₁₁,
        DirichletExp.convPow_succ_apply_one hb₂₁, zero_mul, zero_mul]
    · rcases eq_or_ne p.2 1 with hp2 | hp2
      · rw [hp2, hb₁₁, hb₂₁, mul_zero, mul_zero]
      · obtain ⟨hp1_ne, hp2_ne⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
        have hp1_ge : 2 ≤ p.1 := by omega
        have hp2_ge : 2 ≤ p.2 := by omega
        rw [ih hlt p.1 (by nlinarith), hlt p.2 (by nlinarith)]

/-- **Injectivity of `DirichletExp.dirichletExp` (Uniqueness of the Dirichlet Logarithm)**: two
sequences vanishing at `0` and `1` with identical formal Dirichlet exponentials are equal. -/
theorem dirichletExp_injective {b₁ b₂ : ℕ → ℂ}
    (hb₁₀ : b₁ 0 = 0) (hb₁₁ : b₁ 1 = 0) (hb₂₀ : b₂ 0 = 0) (hb₂₁ : b₂ 1 = 0)
    (heq : DirichletExp.dirichletExp b₁ = DirichletExp.dirichletExp b₂) : b₁ = b₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact hb₁₀.trans hb₂₀.symm
    · exact hb₁₁.trans hb₂₁.symm
    · have hn0 : m + 2 ≠ 0 := by omega
      have hn1 : m + 2 ≠ 1 := by omega
      have hexp := congrFun heq (m + 2)
      rw [DirichletExp.dirichletExp_of_ne_zero b₁ hn0, DirichletExp.dirichletExp_of_ne_zero b₂ hn0,
        Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1),
        Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1)] at hexp
      have htail : (∑ k ∈ Finset.range (m + 1),
            ((k + 1 + 1).factorial : ℂ)⁻¹ * DirichletExp.convPow b₁ (k + 1 + 1) (m + 2)) =
          ∑ k ∈ Finset.range (m + 1),
            ((k + 1 + 1).factorial : ℂ)⁻¹ * DirichletExp.convPow b₂ (k + 1 + 1) (m + 2) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [convPow_pos_congr_of_le hb₁₀ hb₁₁ hb₂₀ hb₂₁ k ih (m + 2) le_rfl]
      rw [htail, DirichletExp.convPow_one hb₁₀, DirichletExp.convPow_one hb₂₀,
        convPow_zero_of_ne_one b₁ hn1, convPow_zero_of_ne_one b₂ hn1] at hexp
      simpa using hexp

/-- **Power-Dilation Convolution Homomorphism**: for `1 ≤ m`, `Abscissa.powerStretch m` commutes
with Dirichlet convolution. -/
theorem powerStretch_convolution {m : ℕ} (hm : 1 ≤ m) (a b : ℕ → ℂ) :
    Abscissa.powerStretch m (LSeries.convolution a b) =
      LSeries.convolution (Abscissa.powerStretch m a) (Abscissa.powerStretch m b) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  ext n
  by_cases hex : ∃ r : ℕ, r ^ m = n
  · obtain ⟨r, rfl⟩ := hex
    rw [Abscissa.powerStretch_pow hm, convolution_apply, convolution_apply]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_pow hm0]
      simp
    · let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 ^ m, p.2 ^ m)
      have hφ_inj : Function.Injective φ := fun p₁ p₂ heq ↦
        Prod.ext (Nat.pow_left_injective hm0 (congrArg Prod.fst heq))
          (Nat.pow_left_injective hm0 (congrArg Prod.snd heq))
      have hsub : r.divisorsAntidiagonal.image φ ⊆ (r ^ m).divisorsAntidiagonal := fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hp_prod, hp_ne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [← mul_pow, hp_prod], pow_ne_zero m hp_ne⟩
      have hzero : ∀ q ∈ (r ^ m).divisorsAntidiagonal, q ∉ r.divisorsAntidiagonal.image φ →
          Abscissa.powerStretch m a q.1 * Abscissa.powerStretch m b q.2 = 0 := by
        rintro ⟨q₁, q₂⟩ hq hnot
        have hq_prod : q₁ * q₂ = r ^ m := (Nat.mem_divisorsAntidiagonal.mp hq).1
        by_cases h1 : ∃ u : ℕ, u ^ m = q₁
        · by_cases h2 : ∃ v : ℕ, v ^ m = q₂
          · obtain ⟨u, rfl⟩ := h1
            obtain ⟨v, rfl⟩ := h2
            have huv : u * v = r := Nat.pow_left_injective hm0 <| by
              dsimp only
              rwa [mul_pow]
            exact absurd (Finset.mem_image.mpr
              ⟨(u, v), Nat.mem_divisorsAntidiagonal.mpr ⟨huv, hr0⟩, rfl⟩) hnot
          · push Not at h2
            rw [Abscissa.powerStretch_of_not_exists_pow h2, mul_zero]
        · push Not at h1
          rw [Abscissa.powerStretch_of_not_exists_pow h1, zero_mul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun p₁ _ p₂ _ h ↦ hφ_inj h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [φ]
      rw [Abscissa.powerStretch_pow hm, Abscissa.powerStretch_pow hm]
  · push Not at hex
    rw [Abscissa.powerStretch_of_not_exists_pow hex, convolution_apply]
    refine (Finset.sum_eq_zero ?_).symm
    rintro ⟨q₁, q₂⟩ hq
    have hq_prod : q₁ * q₂ = n := (Nat.mem_divisorsAntidiagonal.mp hq).1
    by_cases h1 : ∃ u : ℕ, u ^ m = q₁
    · by_cases h2 : ∃ v : ℕ, v ^ m = q₂
      · obtain ⟨u, rfl⟩ := h1
        obtain ⟨v, rfl⟩ := h2
        exact absurd ((mul_pow u v m).trans hq_prod) (hex (u * v))
      · push Not at h2
        rw [Abscissa.powerStretch_of_not_exists_pow h2, mul_zero]
    · push Not at h1
      rw [Abscissa.powerStretch_of_not_exists_pow h1, zero_mul]

private lemma powerStretch_delta_eq {m : ℕ} (hm : 1 ≤ m) :
    Abscissa.powerStretch m LSeries.delta = LSeries.delta := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  ext n
  by_cases hex : ∃ k : ℕ, k ^ m = n
  · obtain ⟨k, rfl⟩ := hex
    rw [Abscissa.powerStretch_pow hm]
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [one_pow]
    · simp [LSeries.delta, hk1, hm0]
  · push Not at hex
    have hn1 : n ≠ 1 := fun h1 ↦ hex 1 ((one_pow m).trans h1.symm)
    rw [Abscissa.powerStretch_of_not_exists_pow hex]
    simp [LSeries.delta, hn1]

private lemma powerStretch_convPow {m : ℕ} (hm : 1 ≤ m) (b : ℕ → ℂ) :
    ∀ k : ℕ, Abscissa.powerStretch m (DirichletExp.convPow b k) =
      DirichletExp.convPow (Abscissa.powerStretch m b) k
  | 0 => by simp [powerStretch_delta_eq hm]
  | k + 1 => by
    rw [DirichletExp.convPow_succ, DirichletExp.convPow_succ, powerStretch_convolution hm,
      powerStretch_convPow hm b k]

/-- **Power-Dilation Intertwining of `dirichletExp`**: for `1 ≤ m` and `b 1 = 0`, stretching
`dirichletExp b` by `m` equals `dirichletExp (powerStretch m b)`. -/
theorem powerStretch_dirichletExp {m : ℕ} (hm : 1 ≤ m) {b : ℕ → ℂ} (hb₁ : b 1 = 0) :
    Abscissa.powerStretch m (DirichletExp.dirichletExp b) =
      DirichletExp.dirichletExp (Abscissa.powerStretch m b) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hst₁ : Abscissa.powerStretch m b 1 = 0 := by rw [Abscissa.powerStretch_apply_one hm, hb₁]
  ext n
  by_cases hex : ∃ r : ℕ, r ^ m = n
  · obtain ⟨r, rfl⟩ := hex
    rw [Abscissa.powerStretch_pow hm, DirichletExp.dirichletExp_eq_tsum hb₁ r,
      DirichletExp.dirichletExp_eq_tsum hst₁ (r ^ m)]
    exact tsum_congr fun k ↦ by rw [← powerStretch_convPow hm b k, Abscissa.powerStretch_pow hm]
  · push Not at hex
    have hn0 : n ≠ 0 := fun h0 ↦ hex 0 ((zero_pow hm0).trans h0.symm)
    rw [Abscissa.powerStretch_of_not_exists_pow hex, DirichletExp.dirichletExp_of_ne_zero _ hn0]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    rw [← powerStretch_convPow hm b k, Abscissa.powerStretch_of_not_exists_pow hex, mul_zero]

/-- **Abscissa Coincidence & Half-Plane Exponential Identity for `dirichletExp`**: for `0 ≤ b` with
`b 0 = 0` and `b 1 = 0`, `abscissaOfConv (dirichletExp b) = abscissaOfAbsConv b = abscissaOfConv b`
and `LSeries (dirichletExp b) s = Complex.exp (LSeries b s)` on `abscissaOfAbsConv b < s.re`. -/
theorem abscissaOfConv_dirichletExp_eq {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) :
    TauCeti.LSeries.abscissaOfConv (DirichletExp.dirichletExp b) = LSeries.abscissaOfAbsConv b ∧
    TauCeti.LSeries.abscissaOfConv (DirichletExp.dirichletExp b) =
      TauCeti.LSeries.abscissaOfConv b ∧ (∀ {s : ℂ}, LSeries.abscissaOfAbsConv b < s.re →
      LSeries (DirichletExp.dirichletExp b) s = Complex.exp (LSeries b s)) := by
  have hconv : TauCeti.LSeries.abscissaOfConv (DirichletExp.dirichletExp b) =
      LSeries.abscissaOfAbsConv b := by
    rw [Abscissa.abscissaOfConv_eq_abscissaOfAbsConv (DirichletExp.dirichletExp_nonneg hb),
      DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb hb₀ hb₁]
  exact ⟨hconv, hconv.trans (Abscissa.abscissaOfConv_eq_abscissaOfAbsConv hb).symm, fun hs ↦
    DirichletExp.LSeries_dirichletExp hb₀ hb₁ (LSeriesSummable_of_abscissaOfAbsConv_lt_re hs)⟩

/-- **Meromorphic Pole Theorem for `exp (LSeries b s)`**: if `0 ≤ b`, `b 0 = 0`, `b 1 = 0`,
`abscissaOfAbsConv b = σ`, and `F` is meromorphic at `σ` agreeing with `Complex.exp (LSeries b s)`
for `s ∈ Metric.ball σ r` with `σ < s.re`, then `meromorphicOrderAt F σ < 0`. -/
theorem meromorphicOrderAt_lt_zero_of_eq_exp_lSeries {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0)
    (hb₁ : b 1 = 0) {σ r : ℝ} (habs : LSeries.abscissaOfAbsConv b = (σ : EReal)) (hr : 0 < r)
    {F : ℂ → ℂ} (hF : MeromorphicAt F (σ : ℂ))
    (hFeq : ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re → F s = Complex.exp (LSeries b s)) :
    meromorphicOrderAt F (σ : ℂ) < 0 := by
  have hexp_abs := (DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb hb₀ hb₁).trans habs
  refine TauCeti.LSeries.meromorphicOrderAt_lt_zero_of_eq_LSeries
    (DirichletExp.dirichletExp_nonneg hb) hexp_abs hr hF fun s hs hs_re ↦ ?_
  have habs_lt : LSeries.abscissaOfAbsConv b < s.re := habs.trans_lt (by exact_mod_cast hs_re)
  rw [hFeq s hs hs_re, ← (abscissaOfConv_dirichletExp_eq hb hb₀ hb₁).2.2 habs_lt]

/-- **Landau Real-Singularity Obstruction for `exp (LSeries b s)`**: if `0 ≤ b`, `b 0 = 0`, `b 1 =
0`, and `abscissaOfAbsConv b = σ`, then neither `dirichletExp b` nor `s ↦ exp (LSeries b s)` admits
an analytic extension across `s = σ`. -/
theorem not_exists_analyticExtension_exp_lSeries {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0)
    (hb₁ : b 1 = 0) {σ : ℝ} (habs : LSeries.abscissaOfAbsConv b = (σ : EReal)) :
    ¬ TauCeti.LSeries.HasAnalyticExtensionAt (DirichletExp.dirichletExp b) σ ∧
    ¬ ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (σ : ℂ) r) ∧
        ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re → F s = Complex.exp (LSeries b s) := by
  have hexp_abs := (DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb hb₀ hb₁).trans habs
  refine ⟨TauCeti.LSeries.landau (DirichletExp.dirichletExp_nonneg hb) hexp_abs, ?_⟩
  rintro ⟨r, hr, F, hF, hFeq⟩
  have hAn : AnalyticAt ℂ F (σ : ℂ) := (hF.analyticOnNhd isOpen_ball) (σ : ℂ) (mem_ball_self hr)
  exact not_le_of_gt
    (meromorphicOrderAt_lt_zero_of_eq_exp_lSeries hb hb₀ hb₁ habs hr hAn.meromorphicAt hFeq)
    hAn.meromorphicOrderAt_nonneg

/-- Half-plane Landau abscissa bound for `Complex.exp (LSeries b s)` (`0 ≤ b`, `b 0 = b 1 = 0`). -/
theorem abscissaOfAbsConv_le_of_differentiableOn_eq_exp_lSeries {b : ℕ → ℂ} (hb : 0 ≤ b)
    (hb₀ : b 0 = 0) (hb₁ : b 1 = 0) (hfin : LSeries.abscissaOfAbsConv b ≠ ⊤)
    {σ₁ σ₀ : ℝ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re})
    (hFeq : ∀ s : ℂ, max σ₁ σ₀ < s.re → LSeries.abscissaOfAbsConv b < s.re →
      F s = Complex.exp (LSeries b s)) : LSeries.abscissaOfAbsConv b ≤ (σ₁ : EReal) := by
  have hexp_eq := DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb hb₀ hb₁
  rw [← hexp_eq]
  refine PoleCancel.abscissaOfAbsConv_le_of_differentiableOn_of_eq_right
    (DirichletExp.dirichletExp_nonneg hb) (hexp_eq.symm ▸ hfin) hF (σ₀ := σ₀) fun s hs hs_abs ↦ ?_
  have hs_b : LSeries.abscissaOfAbsConv b < s.re := hexp_eq ▸ hs_abs
  rw [hFeq s hs hs_b, ← (abscissaOfConv_dirichletExp_eq hb hb₀ hb₁).2.2 hs_b]

/-- **Prime-First-Power Exponential Abscissa Theorem (`s = 1`)**: if `0 ≤ b`, `b 0 = b 1 = 0`, and
`κ ≤ (b p).re` (`κ > 0`) for primes `p ∉ S`, then `dirichletExp b` diverges at `1`. -/
theorem exp_prime_first_power_abscissa {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    {κ : ℝ} (hκ : 0 < κ) (S : Finset ℕ) (hprime : ∀ p ∉ S, p.Prime → κ ≤ (b p).re) :
    ¬ LSeriesSummable (DirichletExp.dirichletExp b) 1 ∧
    (1 : EReal) ≤ LSeries.abscissaOfAbsConv (DirichletExp.dirichletExp b) ∧
    (1 : EReal) ≤ TauCeti.LSeries.abscissaOfConv (DirichletExp.dirichletExp b) := by
  have hnot_b := PrimeDivergence.not_LSeriesSummable_one_of_prime_re_le hb hκ S hprime
  have habs : (1 : EReal) ≤ LSeries.abscissaOfAbsConv (DirichletExp.dirichletExp b) := by
    rw [DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb hb₀ hb₁]
    exact PrimeDivergence.one_le_abscissaOfAbsConv_of_prime_re_le hb hκ S hprime
  exact ⟨fun hs ↦ hnot_b ((DirichletExp.LSeriesSummable_dirichletExp_iff hb hb₀ hb₁ 1).mp hs), habs,
    by rwa [Abscissa.abscissaOfConv_eq_abscissaOfAbsConv (DirichletExp.dirichletExp_nonneg hb)]⟩

/-- **Universal Cubic-Newton Exponential Abscissa Theorem (`s = 1 / 3`)**: local dominance over `w₀
* cubicNewtonEnergy (α p) (β p)` (`w₀ > 0`, `p ∉ S`) forces divergence of `dirichletExp b` at `s =
1 / 3` and `1 / 3 ≤ abscissaOfAbsConv (dirichletExp b) = abscissaOfConv (dirichletExp b)`. -/
theorem exp_newton_energy_abscissa {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    {w₀ : ℝ} (hw₀ : 0 < w₀) (S : Finset ℕ) (α β : ℕ → ℂ)
    (hloc : ∀ p ∉ S, p.Prime → w₀ * PrimeDivergence.cubicNewtonEnergy (α p) (β p) ≤
      (b p).re + (b (p ^ 2)).re + (b (p ^ 3)).re) :
    ¬ LSeriesSummable (DirichletExp.dirichletExp b) (1 / 3 : ℂ) ∧
    (1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv (DirichletExp.dirichletExp b) ∧
    (1 / 3 : EReal) ≤ TauCeti.LSeries.abscissaOfConv (DirichletExp.dirichletExp b) := by
  have hnot_b := PrimeDivergence.not_LSeriesSummable_one_third_of_newton_energy hb hw₀ S α β hloc
  have habs : (1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv (DirichletExp.dirichletExp b) := by
    rw [DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb hb₀ hb₁]
    exact PrimeDivergence.one_third_le_abscissaOfAbsConv_of_newton_energy hb hw₀ S α β hloc
  exact ⟨fun hs ↦ hnot_b
    ((DirichletExp.LSeriesSummable_dirichletExp_iff hb hb₀ hb₁ (1 / 3 : ℂ)).mp hs), habs,
    by rwa [Abscissa.abscissaOfConv_eq_abscissaOfAbsConv (DirichletExp.dirichletExp_nonneg hb)]⟩

/-! ### Part 3: Master Exponential Newton--Landau Pole-Cancellation & Edge Non-Vanishing -/
/-- **Master Exponential Double-Pole Newton--Landau Non-Vanishing Theorem (Convergence-Domain
Form)**: requires `exp (LSeries b s) = P₁ s * P₂ s * H₁ s * H₂ s` only where `σ₀ < s.re` and
`abscissaOfAbsConv b < s.re`. -/
theorem ne_zero_of_exp_newton_doublePole_cancel_on_conv {b : ℕ → ℂ} {P₁ P₂ G₁ G₂ H₁ H₂ : ℂ → ℂ}
    {w₀ σ₁ σ₀ : ℝ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (hfin : LSeries.abscissaOfAbsConv b < ⊤) (hw₀ : 0 < w₀) (S : Finset ℕ) (α β : ℕ → ℂ)
    (hloc : ∀ p ∉ S, p.Prime → w₀ * PrimeDivergence.cubicNewtonEnergy (α p) (β p) ≤
      (b p).re + (b (p ^ 2)).re + (b (p ^ 3)).re) (hσ₁ : σ₁ < 1 / 3) (hσ₀ : 1 / 3 ≤ σ₀)
    (hexp : ∀ s : ℂ, σ₀ < s.re → LSeries.abscissaOfAbsConv b < s.re →
      Complex.exp (LSeries b s) = P₁ s * P₂ s * H₁ s * H₂ s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hH₁ : DifferentiableOn ℂ H₁ {s : ℂ | σ₁ < s.re})
    (hH₂ : DifferentiableOn ℂ H₂ {s : ℂ | σ₁ < s.re})
    (himp : H₁ (σ₀ : ℂ) = 0 → H₂ (σ₀ : ℂ) = 0) : H₁ (σ₀ : ℂ) ≠ 0 := by
  have habs_eq := DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb hb₀ hb₁
  have hmin_raw := (exp_newton_energy_abscissa hb hb₀ hb₁ hw₀ S α β hloc).2.1
  have hereal : (((1 / 3 : ℝ) : EReal)) = (1 / 3 : EReal) := by
    rw [EReal.coe_div, EReal.coe_one]
    rfl
  refine PoleCancel.ne_zero_of_doublePole_cancel_on_conv
    (DirichletExp.dirichletExp_nonneg hb) (habs_eq.symm ▸ hfin.ne) (hereal.symm ▸ hmin_raw)
    hσ₁ hσ₀ (fun s hs₀ hs_abs ↦ ?_) hG₁ hG₂ hP₁ hP₂ hH₁ hH₂ himp
  have hs_b : LSeries.abscissaOfAbsConv b < s.re := habs_eq ▸ hs_abs
  rw [(abscissaOfConv_dirichletExp_eq hb hb₀ hb₁).2.2 hs_b, hexp s hs₀ hs_b]

/-- **Master Exponential Double-Pole Newton--Landau Non-Vanishing Theorem**: turnkey synthesis of
`DirichletExp`, `PrimeDivergence`, and `PoleCancel` on `{s : ℂ | σ₀ < s.re}`. -/
theorem ne_zero_of_exp_newton_doublePole_cancel {b : ℕ → ℂ} {P₁ P₂ G₁ G₂ H₁ H₂ : ℂ → ℂ}
    {w₀ σ₁ σ₀ : ℝ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (hfin : LSeries.abscissaOfAbsConv b < ⊤) (hw₀ : 0 < w₀) (S : Finset ℕ) (α β : ℕ → ℂ)
    (hloc : ∀ p ∉ S, p.Prime → w₀ * PrimeDivergence.cubicNewtonEnergy (α p) (β p) ≤
      (b p).re + (b (p ^ 2)).re + (b (p ^ 3)).re) (hσ₁ : σ₁ < 1 / 3) (hσ₀ : 1 / 3 ≤ σ₀)
    (hexp : ∀ s : ℂ, σ₀ < s.re → Complex.exp (LSeries b s) = P₁ s * P₂ s * H₁ s * H₂ s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hH₁ : DifferentiableOn ℂ H₁ {s : ℂ | σ₁ < s.re})
    (hH₂ : DifferentiableOn ℂ H₂ {s : ℂ | σ₁ < s.re})
    (himp : H₁ (σ₀ : ℂ) = 0 → H₂ (σ₀ : ℂ) = 0) : H₁ (σ₀ : ℂ) ≠ 0 :=
  ne_zero_of_exp_newton_doublePole_cancel_on_conv hb hb₀ hb₁ hfin hw₀ S α β hloc hσ₁ hσ₀
    (fun s hs _ ↦ hexp s hs) hG₁ hG₂ hP₁ hP₂ hH₁ hH₂ himp

/-- Convergence-domain Shifted-Schwarz Double-Pole Newton--Landau Non-Vanishing Theorem. -/
theorem ne_zero_of_exp_newton_doublePole_cancel_shiftedConj_on_conv {b : ℕ → ℂ}
    {P₁ P₂ G₁ G₂ L : ℂ → ℂ} {w₀ σ₁ σ₀ t : ℝ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (hfin : LSeries.abscissaOfAbsConv b < ⊤) (hw₀ : 0 < w₀) (S : Finset ℕ) (α β : ℕ → ℂ)
    (hloc : ∀ p ∉ S, p.Prime → w₀ * PrimeDivergence.cubicNewtonEnergy (α p) (β p) ≤
      (b p).re + (b (p ^ 2)).re + (b (p ^ 3)).re) (hσ₁ : σ₁ < 1 / 3) (hσ₀ : 1 / 3 ≤ σ₀)
    (hexp : ∀ s : ℂ, σ₀ < s.re → LSeries.abscissaOfAbsConv b < s.re →
      Complex.exp (LSeries b s) = P₁ s * P₂ s * L (s + I * (t : ℂ)) * PoleCancel.shiftedConj L t s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hL : DifferentiableOn ℂ L {w : ℂ | σ₁ < w.re}) : L ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  have hshift : DifferentiableOn ℂ (fun s : ℂ ↦ L (s + I * (t : ℂ))) {s : ℂ | σ₁ < s.re} :=
    hL.comp (differentiableOn_id.add (differentiableOn_const (I * (t : ℂ)))) fun s hs ↦ by
      simpa using Set.mem_ofPred.mp hs
  exact ne_zero_of_exp_newton_doublePole_cancel_on_conv hb hb₀ hb₁ hfin hw₀ S α β hloc hσ₁ hσ₀
    hexp hG₁ hG₂ hP₁ hP₂ hshift (PoleCancel.differentiableOn_shiftedConj_halfPlane t hL)
    fun h0 ↦ by rw [PoleCancel.shiftedConj_ofReal, h0, map_zero]

/-- **Master Exponential Shifted-Schwarz Double-Pole Newton--Landau Non-Vanishing Theorem**: if
`exp (LSeries b s) = P₁ s * P₂ s * L (s + I * t) * PoleCancel.shiftedConj L t s` on `σ₀ < s.re`
(`σ₁ < 1 / 3 ≤ σ₀`), then `L (σ₀ + I * t) ≠ 0`. -/
theorem ne_zero_of_exp_newton_doublePole_cancel_shiftedConj {b : ℕ → ℂ}
    {P₁ P₂ G₁ G₂ L : ℂ → ℂ} {w₀ σ₁ σ₀ t : ℝ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (hfin : LSeries.abscissaOfAbsConv b < ⊤) (hw₀ : 0 < w₀) (S : Finset ℕ) (α β : ℕ → ℂ)
    (hloc : ∀ p ∉ S, p.Prime → w₀ * PrimeDivergence.cubicNewtonEnergy (α p) (β p) ≤
      (b p).re + (b (p ^ 2)).re + (b (p ^ 3)).re) (hσ₁ : σ₁ < 1 / 3) (hσ₀ : 1 / 3 ≤ σ₀)
    (hexp : ∀ s : ℂ, σ₀ < s.re →
      Complex.exp (LSeries b s) = P₁ s * P₂ s * L (s + I * (t : ℂ)) * PoleCancel.shiftedConj L t s)
    (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₁ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₁ < s.re})
    (hP₁ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₁ s = (s - (σ₀ : ℂ)) * P₁ s)
    (hP₂ : ∀ s : ℂ, σ₁ < s.re → s ≠ (σ₀ : ℂ) → G₂ s = (s - (σ₀ : ℂ)) * P₂ s)
    (hL : DifferentiableOn ℂ L {w : ℂ | σ₁ < w.re}) : L ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 :=
  ne_zero_of_exp_newton_doublePole_cancel_shiftedConj_on_conv hb hb₀ hb₁ hfin hw₀ S α β hloc
    hσ₁ hσ₀ (fun s hs _ ↦ hexp s hs) hG₁ hG₂ hP₁ hP₂ hL

/-- Real-axis lower bound for exponential Dirichlet series (`0 ≤ b`, `b 0 = b 1 = 0`,
`abscissaOfAbsConv b ≤ σ₀ < σ`). -/
theorem one_le_exp_re_lSeries_of_abscissa_le {b : ℕ → ℂ} (hb : 0 ≤ b) (hb₀ : b 0 = 0)
    (hb₁ : b 1 = 0) {σ₀ σ : ℝ} (habs : LSeries.abscissaOfAbsConv b ≤ (σ₀ : EReal)) (hσ : σ₀ < σ) :
    (LSeries (DirichletExp.dirichletExp b) σ).re = Real.exp (LSeries b σ).re ∧
    1 ≤ Real.exp (LSeries b σ).re := by
  have hlt : LSeries.abscissaOfAbsConv b < (σ : EReal) := habs.trans_lt (by exact_mod_cast hσ)
  have heq := DirichletExp.re_LSeries_dirichletExp_eq_exp hb hb₀ hb₁ hlt
  exact ⟨heq, heq ▸ DirichletExp.one_le_re_LSeries_dirichletExp hb hb₀ hb₁ hlt⟩

/-- **Master Exponential Pole-Zero Dominance Edge Non-Vanishing Theorem (`p₁ + p₂ < q`)**. -/
theorem ne_zero_of_exp_pole_zero_dominance {b : ℕ → ℂ} {Z R F S : ℂ → ℂ} {σ₀ t : ℝ}
    {p₁ p₂ q r : ℕ} (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (habs : LSeries.abscissaOfAbsConv b ≤ (σ₀ : EReal)) (hdom : p₁ + p₂ < q)
    (hbound : ∀ σ : ℝ, σ₀ < σ → Real.exp (LSeries b σ).re ≤
      ‖Z σ ^ p₁ * R σ ^ p₂ * F ((σ : ℂ) + I * (t : ℂ)) ^ q * S ((σ : ℂ) + 2 * I * (t : ℂ)) ^ r‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hR : (fun σ : ℝ ↦ R σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hS : ContinuousAt S ((σ₀ : ℂ) + 2 * I * (t : ℂ))) : F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  refine PoleCancel.ne_zero_of_pole_zero_dominance (r := r) hdom ?_ hZ hR hF hS
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : σ₀ < σ)
  exact (one_le_exp_re_lSeries_of_abscissa_le hb hb₀ hb₁ habs hσ).2.trans (hbound σ hσ)

/-- **Master Exponential `2-4-1-2` Rankin Edge Non-Vanishing Criterion**. -/
theorem ne_zero_of_exp_twoFourOneTwo {b : ℕ → ℂ} {Z F R X : ℂ → ℂ} {σ₀ t : ℝ}
    (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (habs : LSeries.abscissaOfAbsConv b ≤ (σ₀ : EReal))
    (hbound : ∀ σ : ℝ, σ₀ < σ → Real.exp (LSeries b σ).re ≤
      ‖Z σ ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * R σ * X ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hR : (fun σ : ℝ ↦ R σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hX : ContinuousAt X ((σ₀ : ℂ) + 2 * I * (t : ℂ))) : F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 := by
  refine ne_zero_of_exp_pole_zero_dominance hb hb₀ hb₁ habs
    (Z := Z) (R := R) (F := F) (S := X) (p₁ := 2) (p₂ := 1) (q := 4) (r := 2) (by omega)
    (fun σ hσ ↦ ?_) hZ hR hF hX
  rw [show Z σ ^ 2 * R σ ^ 1 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * X ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2 =
    Z σ ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * R σ * X ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2 by ring]
  exact hbound σ hσ

/-- **Master Exponential `1-2-4-1` Rankin--Iwaniec Edge Non-Vanishing Criterion**. -/
theorem ne_zero_of_exp_oneTwoFourOne {b : ℕ → ℂ} {Z R F S : ℂ → ℂ} {σ₀ t : ℝ}
    (hb : 0 ≤ b) (hb₀ : b 0 = 0) (hb₁ : b 1 = 0)
    (habs : LSeries.abscissaOfAbsConv b ≤ (σ₀ : EReal))
    (hbound : ∀ σ : ℝ, σ₀ < σ → Real.exp (LSeries b σ).re ≤
      ‖Z σ * R σ ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * S ((σ : ℂ) + 2 * I * (t : ℂ))‖)
    (hZ : (fun σ : ℝ ↦ Z σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hR : (fun σ : ℝ ↦ R σ) =O[𝓝[>] σ₀] fun σ : ℝ ↦ (σ - σ₀)⁻¹)
    (hF : DifferentiableAt ℝ F ((σ₀ : ℂ) + I * (t : ℂ)))
    (hS : ContinuousAt S ((σ₀ : ℂ) + 2 * I * (t : ℂ))) : F ((σ₀ : ℂ) + I * (t : ℂ)) ≠ 0 :=
  ne_zero_of_exp_pole_zero_dominance hb hb₀ hb₁ habs
    (Z := Z) (R := R) (F := F) (S := S) (p₁ := 1) (p₂ := 2) (q := 4) (r := 1) (by omega)
    (fun σ hσ ↦ by simpa using hbound σ hσ) hZ hR hF hS

/-! ### Part 4: Concrete Classical Instantiations & Unified Sharpness Witnesses -/
private lemma convPow_mul_char {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) :
    ∀ (k n : ℕ), n ≠ 0 →
      DirichletExp.convPow (fun (m : ℕ) ↦ χ m * b m) k n = χ n * DirichletExp.convPow b k n
  | 0, n, _ => by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · rw [convPow_zero_of_ne_one _ hn1, convPow_zero_of_ne_one _ hn1, mul_zero]
  | k + 1, n, _ => by
    rw [DirichletExp.convPow_succ, DirichletExp.convPow_succ, convolution_apply, convolution_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp1, _⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    rw [convPow_mul_char χ b k p.1 hp1, ← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul,
      map_mul]
    ring

/-- Pointwise factorization `logDirichletCoeff χ n = χ n * logZetaCoeff n`. -/
theorem logDirichletCoeff_eq_mul_logZetaCoeff {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    DirichletExp.logDirichletCoeff χ n = χ n * DirichletExp.logZetaCoeff n := by
  have heq : DirichletExp.logDirichletCoeff χ = fun m : ℕ ↦ χ m * DirichletExp.logZetaCoeff m := by
    refine dirichletExp_injective (DirichletExp.logDirichletCoeff_zero χ)
      (DirichletExp.logDirichletCoeff_one χ)
      (by rw [DirichletExp.logZetaCoeff_zero, mul_zero])
      (by rw [DirichletExp.logZetaCoeff_one, mul_zero]) ?_
    ext m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [DirichletExp.dirichletExp_logDirichletCoeff_of_ne_zero χ hm0,
        DirichletExp.dirichletExp_of_ne_zero _ hm0,
        show (∑ k ∈ Finset.range (m + 1), (k.factorial : ℂ)⁻¹ *
          DirichletExp.convPow (fun (j : ℕ) ↦ χ j * DirichletExp.logZetaCoeff j) k m) =
          χ m * DirichletExp.dirichletExp DirichletExp.logZetaCoeff m by
          rw [DirichletExp.dirichletExp_of_ne_zero _ hm0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [convPow_mul_char χ DirichletExp.logZetaCoeff k m hm0]
          ring,
        DirichletExp.dirichletExp_logZetaCoeff_of_ne_zero hm0, mul_one]
  exact congrFun heq n

private lemma convPow_eq_zero_of_prime_pow_lt {b : ℕ → ℂ} (hb₁ : b 1 = 0) {p : ℕ} (hp : p.Prime) :
    ∀ {k r : ℕ}, r < k → DirichletExp.convPow b k (p ^ r) = 0
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, r, hr => by
    rw [DirichletExp.convPow_succ, convolution_apply]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq_prod : q.1 * q.2 = p ^ r := (Nat.mem_divisorsAntidiagonal.mp hq).1
    obtain ⟨i, _, hq1_eq⟩ := (Nat.dvd_prime_pow hp).mp ⟨q.2, hq_prod.symm⟩
    obtain ⟨j, _, hq2_eq⟩ :=
      (Nat.dvd_prime_pow hp).mp ⟨q.1, ((mul_comm q.2 q.1).trans hq_prod).symm⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [pow_zero] at hq2_eq
      rw [hq2_eq, hb₁, mul_zero]
    · have hij : i + j = r := Nat.pow_right_injective hp.two_le (by
        dsimp only
        rw [pow_add, ← hq1_eq, ← hq2_eq, hq_prod])
      rw [hq1_eq, convPow_eq_zero_of_prime_pow_lt hb₁ hp (by omega : i < k), zero_mul]

/-- At every prime `p`, `DirichletExp.logZetaCoeff p = 1`. -/
@[simp] theorem logZetaCoeff_prime {p : ℕ} (hp : p.Prime) : DirichletExp.logZetaCoeff p = 1 := by
  have hexp := DirichletExp.dirichletExp_logZetaCoeff_of_ne_zero hp.ne_zero
  rw [DirichletExp.dirichletExp_eq_tsum DirichletExp.logZetaCoeff_one p, tsum_eq_single 1] at hexp
  · rw [congrFun (DirichletExp.convPow_one DirichletExp.logZetaCoeff_zero) p] at hexp
    simpa using hexp
  · intro k hk1
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [convPow_zero_of_ne_one _ hp.ne_one, mul_zero]
    · have hvan := convPow_eq_zero_of_prime_pow_lt DirichletExp.logZetaCoeff_one hp
        (r := 1) (by omega : 1 < k)
      rw [pow_one] at hvan
      rw [hvan, mul_zero]

private lemma sum_divisorsAntidiagonal_prime_pow {p r : ℕ} (hp : p.Prime) (f : ℕ × ℕ → ℂ) :
    ∑ q ∈ (p ^ r).divisorsAntidiagonal, f q =
      ∑ i ∈ Finset.range (r + 1), f (p ^ i, p ^ (r - i)) := by
  refine (Finset.sum_bij (fun i _ ↦ (p ^ i, p ^ (r - i))) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro i hi
    have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨by rw [← pow_add, Nat.add_sub_of_le hi_le], pow_ne_zero r hp.ne_zero⟩
  · exact fun i₁ _ i₂ _ heq ↦ Nat.pow_right_injective hp.two_le (congrArg Prod.fst heq)
  · intro q hq
    have hq_prod : q.1 * q.2 = p ^ r := (Nat.mem_divisorsAntidiagonal.mp hq).1
    obtain ⟨i, hi_le, hq1⟩ := (Nat.dvd_prime_pow hp).mp ⟨q.2, hq_prod.symm⟩
    obtain ⟨j, _, hq2⟩ := (Nat.dvd_prime_pow hp).mp ⟨q.1, ((mul_comm q.2 q.1).trans hq_prod).symm⟩
    have hij : i + j = r := Nat.pow_right_injective hp.two_le (by
      dsimp only
      rw [pow_add, ← hq1, ← hq2, hq_prod])
    exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le),
      Prod.ext hq1.symm ((by omega : j = r - i) ▸ hq2.symm)⟩

private lemma convPow_two_logZeta_prime_sq {p : ℕ} (hp : p.Prime) :
    DirichletExp.convPow DirichletExp.logZetaCoeff 2 (p ^ 2) = 1 := by
  rw [DirichletExp.convPow_succ, DirichletExp.convPow_one DirichletExp.logZetaCoeff_zero,
    convolution_apply, sum_divisorsAntidiagonal_prime_pow hp, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [logZetaCoeff_prime hp]

/-- At every prime square `p ^ 2`, `DirichletExp.logZetaCoeff (p ^ 2) = 1 / 2`. -/
@[simp] theorem logZetaCoeff_prime_sq {p : ℕ} (hp : p.Prime) :
    DirichletExp.logZetaCoeff (p ^ 2) = 1 / 2 := by
  have hp2_gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hexp := DirichletExp.dirichletExp_logZetaCoeff_of_ne_zero (pow_ne_zero 2 hp.ne_zero)
  rw [DirichletExp.dirichletExp_eq_tsum DirichletExp.logZetaCoeff_one (p ^ 2),
    tsum_eq_sum (s := Finset.range 3)] at hexp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      convPow_zero_of_ne_one _ hp2_gt.ne',
      congrFun (DirichletExp.convPow_one DirichletExp.logZetaCoeff_zero) (p ^ 2),
      convPow_two_logZeta_prime_sq hp] at hexp
    simp only [Nat.factorial] at hexp
    norm_num at hexp
    linear_combination hexp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [convPow_eq_zero_of_prime_pow_lt DirichletExp.logZetaCoeff_one hp (r := 2) hk, mul_zero]

/-- At every prime cube `p ^ 3`, `DirichletExp.logZetaCoeff (p ^ 3) = 1 / 3`. -/
@[simp] theorem logZetaCoeff_prime_cube {p : ℕ} (hp : p.Prime) :
    DirichletExp.logZetaCoeff (p ^ 3) = 1 / 3 := by
  have hp3_gt : 1 < p ^ 3 := one_lt_pow₀ hp.one_lt (by decide)
  have hexp := DirichletExp.dirichletExp_logZetaCoeff_of_ne_zero (pow_ne_zero 3 hp.ne_zero)
  rw [DirichletExp.dirichletExp_eq_tsum DirichletExp.logZetaCoeff_one (p ^ 3),
    tsum_eq_sum (s := Finset.range 4)] at hexp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      convPow_zero_of_ne_one _ hp3_gt.ne',
      congrFun (DirichletExp.convPow_one DirichletExp.logZetaCoeff_zero) (p ^ 3)] at hexp
    have hk2 : DirichletExp.convPow DirichletExp.logZetaCoeff 2 (p ^ 3) = 1 := by
      rw [DirichletExp.convPow_succ, DirichletExp.convPow_one DirichletExp.logZetaCoeff_zero,
        convolution_apply, sum_divisorsAntidiagonal_prime_pow hp, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [DirichletExp.logZetaCoeff_one, logZetaCoeff_prime hp, logZetaCoeff_prime_sq hp]
    have hk3 : DirichletExp.convPow DirichletExp.logZetaCoeff 3 (p ^ 3) = 1 := by
      rw [DirichletExp.convPow_succ, convolution_apply, sum_divisorsAntidiagonal_prime_pow hp,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hc0 := DirichletExp.convPow_succ_apply_one DirichletExp.logZetaCoeff_one 1
      have hc1 : DirichletExp.convPow DirichletExp.logZetaCoeff 2 p = 0 := by
        simpa using convPow_eq_zero_of_prime_pow_lt DirichletExp.logZetaCoeff_one hp
          (r := 1) (k := 2) (by decide)
      rw [pow_zero, pow_one, Nat.sub_zero, hc0, hc1, convPow_two_logZeta_prime_sq hp]
      norm_num [DirichletExp.logZetaCoeff_one, logZetaCoeff_prime hp]
    rw [hk2, hk3] at hexp
    simp only [Nat.factorial] at hexp
    norm_num at hexp
    linear_combination hexp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [convPow_eq_zero_of_prime_pow_lt DirichletExp.logZetaCoeff_one hp (r := 3) hk, mul_zero]

/-- At every prime `p`, `(logZetaCoeff p).re + (logZetaCoeff (p^2)).re + (logZetaCoeff (p^3)).re`
equals `PrimeDivergence.cubicNewtonEnergy 0 0` (`= 11 / 6`). -/
theorem logZetaCoeff_prime_cubic_sum_eq_newton {p : ℕ} (hp : p.Prime) :
    (DirichletExp.logZetaCoeff p).re + (DirichletExp.logZetaCoeff (p ^ 2)).re +
      (DirichletExp.logZetaCoeff (p ^ 3)).re = PrimeDivergence.cubicNewtonEnergy 0 0 := by
  rw [logZetaCoeff_prime hp, logZetaCoeff_prime_sq hp, logZetaCoeff_prime_cube hp,
    PrimeDivergence.cubicNewtonEnergy_zero_zero]
  norm_num

private noncomputable def imagTwist (a : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else a n * (n : ℂ) ^ (-(I * (t : ℂ)))

private lemma term_imagTwist (a : ℕ → ℂ) (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (imagTwist a t) s n = LSeries.term a (s + I * (t : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, imagTwist, ite_eq_right hn,
      Complex.cpow_add s (I * (t : ℂ)) hn_c, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv,
      mul_inv, mul_assoc, mul_comm ((n : ℂ) ^ (I * (t : ℂ)))⁻¹]

private lemma LSeries_imagTwist (a : ℕ → ℂ) (t : ℝ) (s : ℂ) :
    LSeries (imagTwist a t) s = LSeries a (s + I * (t : ℂ)) := by
  simp only [LSeries, term_imagTwist]

private lemma norm_natCast_cpow_neg_I_mul {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  simp

private lemma star_natCast_cpow_neg_I_mul (n : ℕ) (t : ℝ) :
    starRingEnd ℂ ((n : ℂ) ^ (-(I * (t : ℂ)))) = (n : ℂ) ^ (I * (t : ℂ)) := by
  have harg : (starRingEnd ℂ (n : ℂ)).arg ≠ Real.pi := by
    rw [Complex.conj_natCast, ← Complex.ofReal_natCast,
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  simpa using (Complex.cpow_conj (starRingEnd ℂ (n : ℂ)) (-(I * (t : ℂ))) harg).symm

private lemma prime_pow_cpow {p : ℕ} (hp : p.Prime) (k : ℕ) (z : ℂ) :
    ((p ^ k : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ k := by
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [← Complex.cpow_nat_mul, Nat.cast_pow, Complex.cpow_def_of_ne_zero (pow_ne_zero k hp_c),
    Complex.cpow_def_of_ne_zero hp_c, ← Nat.cast_pow, ← Complex.natCast_log, ← Complex.natCast_log,
    Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

/-- **Unconditional Non-Vanishing `L(1 + it, χ) ≠ 0` for Every Non-Principal Dirichlet Character**:
proved directly via `ne_zero_of_exp_newton_doublePole_cancel_shiftedConj` for all `N ≥ 1`, `χ ≠ 1`,
and `t : ℝ`. -/
theorem dirichlet_LFunction_one_add_I_mul_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ₁ : χ ≠ 1) (t : ℝ) :
    χ.LFunction ((1 : ℂ) + I * (t : ℂ)) ≠ 0 := by
  set g₀ := DirichletExp.logDirichletCoeff (1 : DirichletCharacter ℂ N)
  set g₁ := imagTwist (DirichletExp.logDirichletCoeff χ) t
  set g₂ := imagTwist (star (DirichletExp.logDirichletCoeff χ)) (-t)
  set b : ℕ → ℂ := DirichletExp.logZetaCoeff + g₀ + g₁ + g₂
  have hb₀ : b 0 = 0 := by simp [b, g₀, g₁, g₂, imagTwist]
  have hb₁ : b 1 = 0 := by simp [b, g₀, g₁, g₂, imagTwist]
  have hg_pair : ∀ {n : ℕ}, n ≠ 0 → g₁ n + g₂ n =
      ((2 * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))).re : ℝ) : ℂ) * DirichletExp.logZetaCoeff n := by
    intro n hn
    set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
    have hlog_real : starRingEnd ℂ (DirichletExp.logZetaCoeff n) = DirichletExp.logZetaCoeff n :=
      Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (DirichletExp.logZetaCoeff_nonneg n)).2.symm
    have hg₁_n : g₁ n = z * DirichletExp.logZetaCoeff n := by
      dsimp only [g₁, z]
      rw [imagTwist, ite_eq_right hn, logDirichletCoeff_eq_mul_logZetaCoeff]
      ring
    have hg₂_n : g₂ n = starRingEnd ℂ z * DirichletExp.logZetaCoeff n := by
      dsimp only [g₂, z]
      rw [imagTwist, ite_eq_right hn, Pi.star_apply, Complex.star_def,
        logDirichletCoeff_eq_mul_logZetaCoeff, map_mul, map_mul, hlog_real,
        show -(I * ((-t : ℝ) : ℂ)) = I * (t : ℂ) by
          push_cast
          ring, star_natCast_cpow_neg_I_mul n t]
      ring
    rw [hg₁_n, hg₂_n, ← add_mul, show z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) by
      simpa [two_mul] using Complex.add_conj z]
  have h_unit_formula : ∀ {n : ℕ}, n ≠ 0 → IsUnit (n : ZMod N) →
      b n = ((2 + 2 * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))).re : ℝ) : ℂ) *
        DirichletExp.logZetaCoeff n := by
    intro n hn hu
    have hg₀_n : g₀ n = DirichletExp.logZetaCoeff n := by
      dsimp only [g₀]
      rw [logDirichletCoeff_eq_mul_logZetaCoeff, MulChar.one_apply hu, one_mul]
    change DirichletExp.logZetaCoeff n + g₀ n + g₁ n + g₂ n = _
    rw [add_assoc (DirichletExp.logZetaCoeff n + g₀ n), hg₀_n, hg_pair hn]
    push_cast
    ring
  have hb_nn : 0 ≤ b := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hb₀]
    · by_cases hu : IsUnit (n : ZMod N)
      · rw [h_unit_formula hn hu]
        set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
        have hz_le1 : ‖z‖ ≤ 1 := by
          rw [norm_mul, norm_natCast_cpow_neg_I_mul hn t, mul_one]
          exact χ.norm_le_one n
        have hre_ge : -1 ≤ z.re := by
          linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz_le1)).1]
        exact mul_nonneg (Complex.zero_le_real.mpr (by linarith))
          (DirichletExp.logZetaCoeff_nonneg n)
      · have h0_nu : g₀ n = 0 := by
          dsimp only [g₀]
          rw [logDirichletCoeff_eq_mul_logZetaCoeff, MulChar.map_nonunit _ hu, zero_mul]
        change 0 ≤ DirichletExp.logZetaCoeff n + g₀ n + g₁ n + g₂ n
        rw [add_assoc (DirichletExp.logZetaCoeff n + g₀ n), h0_nu, hg_pair hn,
          MulChar.map_nonunit _ hu, zero_mul, zero_re, mul_zero, Complex.ofReal_zero, zero_mul,
          add_zero, add_zero]
        exact DirichletExp.logZetaCoeff_nonneg n
  have hfin : LSeries.abscissaOfAbsConv b < ⊤ := by
    refine (LSeries.abscissaOfAbsConv_le_of_le_const ⟨4, fun n hn ↦ ?_⟩).trans_lt
      (EReal.coe_lt_top 1)
    have hn0 := DirichletExp.norm_logZetaCoeff_le_one n
    have hn1 := DirichletExp.norm_logDirichletCoeff_le_one (1 : DirichletCharacter ℂ N) n
    have hn2 : ‖g₁ n‖ ≤ 1 := by
      dsimp only [g₁]
      rw [imagTwist, ite_eq_right hn, norm_mul, norm_natCast_cpow_neg_I_mul hn t, mul_one]
      exact DirichletExp.norm_logDirichletCoeff_le_one χ n
    have hn3 : ‖g₂ n‖ ≤ 1 := by
      dsimp only [g₂]
      rw [imagTwist, ite_eq_right hn, norm_mul, norm_natCast_cpow_neg_I_mul hn (-t), mul_one,
        Pi.star_apply, Complex.star_def, Complex.norm_conj]
      exact DirichletExp.norm_logDirichletCoeff_le_one χ n
    calc
      ‖b n‖ ≤ ‖DirichletExp.logZetaCoeff n + g₀ n + g₁ n‖ + ‖g₂ n‖ := norm_add_le _ _
      _ ≤ ‖DirichletExp.logZetaCoeff n + g₀ n‖ + ‖g₁ n‖ + ‖g₂ n‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ ‖DirichletExp.logZetaCoeff n‖ + ‖g₀ n‖ + ‖g₁ n‖ + ‖g₂ n‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ 4 := by linarith
  let α : ℕ → ℂ := fun p ↦ χ p * (p : ℂ) ^ (-(I * (t : ℂ)))
  have hloc : ∀ p ∉ N.primeFactors, p.Prime →
      (1 : ℝ) * PrimeDivergence.cubicNewtonEnergy (α p) 0 ≤
        (b p).re + (b (p ^ 2)).re + (b (p ^ 3)).re := by
    intro p hp_not hp
    have hu_p : IsUnit (p : ZMod N) := (ZMod.isUnit_prime_iff_not_dvd hp).mpr fun hdvd ↦
      hp_not (Nat.mem_primeFactors.mpr ⟨hp, hdvd, NeZero.ne N⟩)
    have hα_norm : ‖α p‖ = 1 := by
      dsimp only [α]
      rw [norm_mul, show ‖χ p‖ = 1 by
        rw [← hu_p.unit_spec]
        exact DirichletCharacter.unit_norm_eq_one χ hu_p.unit,
        norm_natCast_cpow_neg_I_mul hp.ne_zero t, mul_one]
    have hnorm_sq : ∀ k : ℕ, 2 + 2 * ((α p) ^ k).re = ‖1 + (α p) ^ k‖ ^ 2 := fun k ↦ by
      have h1 := Complex.normSq_add (1 : ℂ) ((α p) ^ k)
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_one, Complex.normSq_eq_norm_sq, norm_pow,
        hα_norm, one_pow, one_mul, Complex.conj_re] at h1
      linarith
    have hcpow_pow : ∀ k : ℕ,
        χ ((p ^ k : ℕ) : ZMod N) * ((p ^ k : ℕ) : ℂ) ^ (-(I * (t : ℂ))) = (α p) ^ k := fun k ↦ by
      dsimp only [α]
      rw [Nat.cast_pow, map_pow, prime_pow_cpow hp k, mul_pow]
    have hu_pow : ∀ k : ℕ, IsUnit ((p ^ k : ℕ) : ZMod N) := fun k ↦ by
      rw [Nat.cast_pow]
      exact hu_p.pow k
    have hbp1 : (b p).re = ‖PrimeDivergence.shiftedPowerSum (α p) 0 1‖ ^ 2 := by
      rw [h_unit_formula hp.ne_zero hu_p, logZetaCoeff_prime hp, mul_one, Complex.ofReal_re,
        PrimeDivergence.shiftedPowerSum_one, add_zero]
      change 2 + 2 * (α p).re = ‖1 + α p‖ ^ 2
      simpa only [pow_one] using hnorm_sq 1
    have hbp2 : (b (p ^ 2)).re = ‖PrimeDivergence.shiftedPowerSum (α p) 0 2‖ ^ 2 / 2 := by
      rw [h_unit_formula (pow_ne_zero 2 hp.ne_zero) (hu_pow 2), logZetaCoeff_prime_sq hp,
        hcpow_pow 2, hnorm_sq 2, PrimeDivergence.shiftedPowerSum_two, zero_pow (by decide),
        add_zero, show ((‖1 + α p ^ 2‖ ^ 2 : ℝ) : ℂ) * (1 / 2 : ℂ) =
          ((‖1 + α p ^ 2‖ ^ 2 / 2 : ℝ) : ℂ) by
          push_cast
          ring, Complex.ofReal_re]
    have hbp3 : (b (p ^ 3)).re = ‖PrimeDivergence.shiftedPowerSum (α p) 0 3‖ ^ 2 / 3 := by
      rw [h_unit_formula (pow_ne_zero 3 hp.ne_zero) (hu_pow 3), logZetaCoeff_prime_cube hp,
        hcpow_pow 3, hnorm_sq 3, PrimeDivergence.shiftedPowerSum_three, zero_pow (by decide),
        add_zero, show ((‖1 + α p ^ 3‖ ^ 2 : ℝ) : ℂ) * (1 / 3 : ℂ) =
          ((‖1 + α p ^ 3‖ ^ 2 / 3 : ℝ) : ℂ) by
          push_cast
          ring, Complex.ofReal_re]
    rw [one_mul, PrimeDivergence.cubicNewtonEnergy_def, hbp1, hbp2, hbp3]
  have hexp_prod : ∀ s : ℂ, (1 : ℝ) < s.re →
      Complex.exp (LSeries b s) = riemannZeta s * DirichletCharacter.LFunctionTrivChar N s *
        χ.LFunction (s + I * (t : ℂ)) * PoleCancel.shiftedConj χ.LFunction t s := by
    intro s hs
    have hs1 : 1 < (s + I * (t : ℂ)).re := by simpa using hs
    have hs_conj : 1 < (starRingEnd ℂ s + I * (t : ℂ)).re := by simpa using hs
    have hw : s + I * ((-t : ℝ) : ℂ) = starRingEnd ℂ (starRingEnd ℂ s + I * (t : ℂ)) := by simp
    have hsum_z := DirichletExp.LSeriesSummable_logZetaCoeff hs
    have hsum_0 := DirichletExp.LSeriesSummable_logDirichletCoeff (1 : DirichletCharacter ℂ N) hs
    have hsum_1 : LSeriesSummable g₁ s := by
      rw [LSeriesSummable, funext (term_imagTwist _ t s)]
      exact DirichletExp.LSeriesSummable_logDirichletCoeff χ hs1
    have hsum_2 : LSeriesSummable g₂ s := by
      have htmp : LSeriesSummable (star (DirichletExp.logDirichletCoeff χ))
          (s + I * ((-t : ℝ) : ℂ)) := by
        rw [hw, TauCeti.LSeries.LSeriesSummable_star_iff]
        exact DirichletExp.LSeriesSummable_logDirichletCoeff χ hs_conj
      rwa [LSeriesSummable, funext (term_imagTwist _ (-t) s)]
    rw [LSeries_add ((hsum_z.add hsum_0).add hsum_1) hsum_2, LSeries_add (hsum_z.add hsum_0) hsum_1,
      LSeries_add hsum_z hsum_0, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      ← DirichletExp.LSeries_dirichletExp DirichletExp.logZetaCoeff_zero
        DirichletExp.logZetaCoeff_one hsum_z,
      DirichletExp.LSeries_dirichletExp_logZetaCoeff hs,
      ← DirichletExp.LSeries_dirichletExp (DirichletExp.logDirichletCoeff_zero 1)
        (DirichletExp.logDirichletCoeff_one 1) hsum_0,
      DirichletExp.LSeries_dirichletExp_logDirichletCoeff 1 hs,
      DirichletCharacter.LFunctionTrivChar,
      DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ N) hs, LSeries_imagTwist,
      LSeries_imagTwist, hw, TauCeti.LSeries.LSeries_star, Complex.star_def, Complex.exp_conj,
      ← DirichletExp.LSeries_dirichletExp (DirichletExp.logDirichletCoeff_zero χ)
        (DirichletExp.logDirichletCoeff_one χ) (DirichletExp.LSeriesSummable_logDirichletCoeff χ
        hs1),
      DirichletExp.LSeries_dirichletExp_logDirichletCoeff χ hs1, ← χ.LFunction_eq_LSeries hs1,
      ← DirichletExp.LSeries_dirichletExp (DirichletExp.logDirichletCoeff_zero χ)
        (DirichletExp.logDirichletCoeff_one χ) (DirichletExp.LSeriesSummable_logDirichletCoeff χ
        hs_conj),
      DirichletExp.LSeries_dirichletExp_logDirichletCoeff χ hs_conj,
      ← χ.LFunction_eq_LSeries hs_conj, ← PoleCancel.shiftedConj_def]
  simpa using ne_zero_of_exp_newton_doublePole_cancel_shiftedConj
    hb_nn hb₀ hb₁ hfin zero_lt_one N.primeFactors α 0 hloc
    (σ₁ := 0) (σ₀ := 1) (t := t) (by norm_num) (by norm_num) hexp_prod
    PoleCancel.differentiable_residueExtension_riemannZeta.differentiableOn
    (PoleCancel.differentiable_residueExtension_LFunctionTrivChar N).differentiableOn
    (fun s _ hne ↦ PoleCancel.residueExtension_of_ne riemannZeta (by simpa using hne))
    (fun s _ hne ↦ PoleCancel.residueExtension_of_ne _ (by simpa using hne))
    (DirichletCharacter.differentiable_LFunction hχ₁).differentiableOn

/-- Odd-prime Legendre instantiation via `dirichlet_LFunction_one_add_I_mul_ne_zero`. -/
theorem quadratic_LFunction_one_ne_zero_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧ χ ^ 2 = 1 ∧ χ.LFunction 1 ≠ 0 := by
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 := DirichletCharacter.quadraticChar_ringHomComp_ne_one (by simp) hp2
  have hχ_sq : χ ^ 2 = 1 := MulChar.isQuadratic_iff_sq_eq_one.mp
    ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ))
  exact ⟨χ, hχ_ne, hχ_sq, by simpa using dirichlet_LFunction_one_add_I_mul_ne_zero hχ_ne 0⟩

/-- **Unconditional Non-Vanishing `ζ(1 + it) ≠ 0` (`t ≠ 0`) via the Master Exponential `2-4-1-2`
Engine**: constructs the nonnegative `3-4-2` log-zeta sequence and invokes
`ne_zero_of_exp_twoFourOneTwo`. -/
theorem riemannZeta_one_add_I_mul_ne_zero_via_exp_twoFourOneTwo {t : ℝ} (ht : t ≠ 0) :
    riemannZeta ((1 : ℂ) + I * (t : ℂ)) ≠ 0 := by
  set b : ℕ → ℂ := fun n ↦ if n = 0 then 0 else
    ((PoleCancel.twoFourOneTwoCombination ((n : ℂ) ^ (-(I * (t : ℂ)))) : ℝ) : ℂ) *
      DirichletExp.logZetaCoeff n
  have hb₀ : b 0 = 0 := by simp [b]
  have hb₁ : b 1 = 0 := by simp [b]
  have hb_nn : 0 ≤ b := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hb₀]
    · dsimp only [b]
      rw [ite_eq_right hn]
      exact mul_nonneg (Complex.zero_le_real.mpr
        (PoleCancel.twoFourOneTwoCombination_nonneg (norm_natCast_cpow_neg_I_mul hn t).le))
        (DirichletExp.logZetaCoeff_nonneg n)
  have habs : LSeries.abscissaOfAbsConv b ≤ ((1 : ℝ) : EReal) := by
    rw [EReal.coe_one]
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨9, fun n hn ↦ ?_⟩
    dsimp only [b]
    rw [ite_eq_right hn, norm_mul]
    set u : ℂ := (n : ℂ) ^ (-(I * (t : ℂ)))
    have hu : ‖u‖ = 1 := norm_natCast_cpow_neg_I_mul hn t
    rw [Complex.norm_of_nonneg (PoleCancel.twoFourOneTwoCombination_nonneg (z := u) hu.le),
      PoleCancel.twoFourOneTwoCombination_def]
    have hu1 : u.re ≤ 1 := (Complex.re_le_norm u).trans_eq hu
    have hu2 : (u ^ 2).re ≤ 1 :=
      (Complex.re_le_norm (u ^ 2)).trans_eq (by rw [norm_pow, hu, one_pow])
    exact (mul_le_mul (by linarith) (DirichletExp.norm_logZetaCoeff_le_one n)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one 9)
  have hbound : ∀ σ : ℝ, (1 : ℝ) < σ → Real.exp (LSeries b σ).re ≤
      ‖riemannZeta σ ^ 2 * riemannZeta ((σ : ℂ) + I * (t : ℂ)) ^ 4 *
        riemannZeta σ * riemannZeta ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖ := by
    intro σ hσ
    have hre₀ : 1 < (σ : ℂ).re := by simpa using hσ
    have hre₁ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simpa using hσ
    have hre₂ : 1 < ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ)).re := by simpa using hσ
    have hsum₀ := (Complex.hasSum_re
      (DirichletExp.LSeriesSummable_logZetaCoeff hre₀).LSeriesHasSum).summable
    have hsum₁ := (Complex.hasSum_re
      (DirichletExp.LSeriesSummable_logZetaCoeff hre₁).LSeriesHasSum).summable
    have hsum₂ := (Complex.hasSum_re
      (DirichletExp.LSeriesSummable_logZetaCoeff hre₂).LSeriesHasSum).summable
    have hsum_b : LSeriesSummable b σ :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt (by exact_mod_cast hσ))
    have hterm_re : ∀ n : ℕ, (LSeries.term b σ n).re =
        3 * (LSeries.term DirichletExp.logZetaCoeff σ n).re +
        4 * (LSeries.term DirichletExp.logZetaCoeff ((σ : ℂ) + I * (t : ℂ)) n).re +
        2 * (LSeries.term DirichletExp.logZetaCoeff ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ)) n).re := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · set ln : ℝ := (DirichletExp.logZetaCoeff n).re
        set den : ℝ := (n : ℝ) ^ σ
        set u1 : ℂ := (n : ℂ) ^ (-(I * (t : ℂ)))
        set u2 : ℂ := (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ)))
        have hlog_nn : (0 : ℂ) ≤ DirichletExp.logZetaCoeff n := DirichletExp.logZetaCoeff_nonneg n
        have hlog_eq : DirichletExp.logZetaCoeff n = (ln : ℂ) :=
          Complex.eq_re_of_ofReal_le (Complex.ofReal_zero.symm ▸ hlog_nn)
        have hden : (n : ℂ) ^ (σ : ℂ) = (den : ℂ) := by
          dsimp [den]
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        have hu_sq : u1 ^ 2 = u2 := by
          dsimp [u1, u2]
          rw [← Complex.cpow_nat_mul]
          congr 1
          push_cast
          ring
        rw [← term_imagTwist DirichletExp.logZetaCoeff t σ n,
          ← term_imagTwist DirichletExp.logZetaCoeff (2 * t) σ n, LSeries.term_of_ne_zero hn,
          LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
        dsimp only [b, imagTwist]
        rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, hden]
        change (((PoleCancel.twoFourOneTwoCombination u1 : ℝ) : ℂ) *
            DirichletExp.logZetaCoeff n / (den : ℂ)).re =
          3 * (DirichletExp.logZetaCoeff n / (den : ℂ)).re +
          4 * (DirichletExp.logZetaCoeff n * u1 / (den : ℂ)).re +
          2 * (DirichletExp.logZetaCoeff n * u2 / (den : ℂ)).re
        rw [PoleCancel.twoFourOneTwoCombination_def, hu_sq, hlog_eq]
        have hre_div : ∀ z : ℂ, ((ln : ℂ) * z / (den : ℂ)).re = (ln / den) * z.re := fun z ↦ by
          rw [show (ln : ℂ) * z / (den : ℂ) = ((ln / den : ℝ) : ℂ) * z by
            push_cast
            ring, Complex.re_ofReal_mul]
        rw [show ((3 + 4 * u1.re + 2 * u2.re : ℝ) : ℂ) * (ln : ℂ) / (den : ℂ) =
            (((3 + 4 * u1.re + 2 * u2.re) * (ln / den) : ℝ) : ℂ) by
          push_cast
          ring, Complex.ofReal_re, ← Complex.ofReal_div, Complex.ofReal_re, hre_div u1, hre_div u2]
        ring
    have hnorm_zeta : ∀ {w : ℂ}, 1 < w.re →
        Real.exp (LSeries DirichletExp.logZetaCoeff w).re = ‖riemannZeta w‖ := fun hw ↦ by
      rw [← Complex.norm_exp,
        ← DirichletExp.LSeries_dirichletExp DirichletExp.logZetaCoeff_zero
          DirichletExp.logZetaCoeff_one (DirichletExp.LSeriesSummable_logZetaCoeff hw),
        DirichletExp.LSeries_dirichletExp_logZetaCoeff hw]
    rw [← (Complex.hasSum_re hsum_b.LSeriesHasSum).tsum_eq, tsum_congr hterm_re,
      ((hsum₀.mul_left 3).add (hsum₁.mul_left 4)).tsum_add (hsum₂.mul_left 2),
      (hsum₀.mul_left 3).tsum_add (hsum₁.mul_left 4),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      (Complex.hasSum_re (DirichletExp.LSeriesSummable_logZetaCoeff hre₀).LSeriesHasSum).tsum_eq,
      (Complex.hasSum_re (DirichletExp.LSeriesSummable_logZetaCoeff hre₁).LSeriesHasSum).tsum_eq,
      (Complex.hasSum_re (DirichletExp.LSeriesSummable_logZetaCoeff hre₂).LSeriesHasSum).tsum_eq,
      Real.exp_add, Real.exp_add,
      show (3 : ℝ) * (LSeries DirichletExp.logZetaCoeff σ).re =
        (3 : ℕ) * (LSeries DirichletExp.logZetaCoeff σ).re by norm_num,
      show (4 : ℝ) * (LSeries DirichletExp.logZetaCoeff ((σ : ℂ) + I * (t : ℂ))).re =
        (4 : ℕ) * (LSeries DirichletExp.logZetaCoeff ((σ : ℂ) + I * (t : ℂ))).re by norm_num,
      show (2 : ℝ) * (LSeries DirichletExp.logZetaCoeff ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ))).re =
        (2 : ℕ) * (LSeries DirichletExp.logZetaCoeff ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ))).re
        by norm_num,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      hnorm_zeta hre₀, hnorm_zeta hre₁, hnorm_zeta hre₂,
      show (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) = (σ : ℂ) + 2 * I * (t : ℂ) by
        push_cast
        ring]
    refine le_of_eq ?_
    simp only [norm_mul, norm_pow]
    ring
  have h1_ne : ((1 : ℝ) : ℂ) + I * (t : ℂ) ≠ 1 := fun h ↦ ht (by simpa using congrArg Complex.im h)
  have h2_ne : ((1 : ℝ) : ℂ) + 2 * I * (t : ℂ) ≠ 1 := fun h ↦ (mul_ne_zero two_ne_zero ht) (by
    have him := congrArg Complex.im h
    simp at him
    linarith)
  have hZ : (fun σ : ℝ ↦ riemannZeta σ) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ :=
    PoleCancel.isBigO_inv_sub_of_tendsto_sub_mul (σ₀ := 1) (by simpa using riemannZeta_residue_one)
  simpa using ne_zero_of_exp_twoFourOneTwo hb_nn hb₀ hb₁ habs hbound hZ hZ
    ((differentiableAt_riemannZeta h1_ne).restrictScalars ℝ)
    (differentiableAt_riemannZeta h2_ne).continuousAt

private lemma meromorphicAt_stretched_riemannZeta {m : ℕ} (hm : 1 ≤ m) :
    MeromorphicAt (fun s : ℂ ↦ riemannZeta ((m : ℂ) * s)) (((1 / (m : ℝ) : ℝ) : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  set s₀ : ℂ := (((1 / (m : ℝ) : ℝ) : ℂ))
  have hs₀ : (m : ℂ) * s₀ = 1 := by
    dsimp [s₀]
    push_cast
    field_simp [hm_ne]
  let H : ℂ → ℂ := fun z ↦ ((m : ℂ)⁻¹) ^ 2 *
    (((m : ℂ) * z - 1) * PoleCancel.residueExtension riemannZeta 1 1 ((m : ℂ) * z))
  have hlin : Differentiable ℂ (fun z : ℂ ↦ (m : ℂ) * z) :=
    (differentiable_const (m : ℂ)).mul differentiable_id
  have hH_diff : Differentiable ℂ H := (differentiable_const _).mul
    ((hlin.sub (differentiable_const 1)).mul
      (PoleCancel.differentiable_residueExtension_riemannZeta.comp hlin))
  have heq : (fun z : ℂ ↦ (z - s₀) ^ 2 • riemannZeta ((m : ℂ) * z)) = H := by
    ext z
    rw [smul_eq_mul]
    dsimp [H]
    rcases eq_or_ne z s₀ with rfl | hz
    · rw [sub_self, hs₀, sub_self, zero_pow (by decide), zero_mul, zero_mul, mul_zero]
    · have hmz_ne : (m : ℂ) * z ≠ 1 := fun h1 ↦ hz (mul_left_cancel₀ hm_ne (h1.trans hs₀.symm))
      rw [PoleCancel.residueExtension_of_ne riemannZeta hmz_ne,
        show (m : ℂ) * z - 1 = (m : ℂ) * (z - s₀) by rw [mul_sub, hs₀]]
      field_simp [hm_ne]
  exact ⟨2, heq ▸ hH_diff.analyticAt s₀⟩

/-- **Exact Rational Singularity `s = 1 / m` of Stretched Exponential Zeta**: for `1 ≤ m`,
`powerStretch m (dirichletExp logZetaCoeff)` equals `dirichletExp (powerStretch m logZetaCoeff)`,
has abscissae `1 / m`, agrees with `riemannZeta (m * s)` on `1 / m < s.re`, admits no analytic
extension at `1 / m`, and `s ↦ riemannZeta (m * s)` has a genuine pole at `1 / m`. -/
theorem stretched_exp_logZeta_singularity {m : ℕ} (hm : 1 ≤ m) :
    Abscissa.powerStretch m (DirichletExp.dirichletExp DirichletExp.logZetaCoeff) =
      DirichletExp.dirichletExp (Abscissa.powerStretch m DirichletExp.logZetaCoeff) ∧
    TauCeti.LSeries.abscissaOfConv
      (Abscissa.powerStretch m (DirichletExp.dirichletExp DirichletExp.logZetaCoeff)) =
      ((1 / (m : ℝ) : ℝ) : EReal) ∧ LSeries.abscissaOfAbsConv
      (Abscissa.powerStretch m (DirichletExp.dirichletExp DirichletExp.logZetaCoeff)) =
      ((1 / (m : ℝ) : ℝ) : EReal) ∧ (∀ {s : ℂ}, 1 / (m : ℝ) < s.re →
      LSeries (Abscissa.powerStretch m (DirichletExp.dirichletExp DirichletExp.logZetaCoeff)) s =
        riemannZeta ((m : ℂ) * s)) ∧ ¬ TauCeti.LSeries.HasAnalyticExtensionAt
        (Abscissa.powerStretch m (DirichletExp.dirichletExp DirichletExp.logZetaCoeff))
        (1 / (m : ℝ)) ∧
    meromorphicOrderAt (fun s : ℂ ↦ riemannZeta ((m : ℂ) * s)) (((1 / (m : ℝ) : ℝ) : ℂ)) < 0 := by
  set a := DirichletExp.dirichletExp DirichletExp.logZetaCoeff
  have ha_nn : 0 ≤ a := DirichletExp.dirichletExp_nonneg DirichletExp.logZetaCoeff_nonneg
  have ha_abs : LSeries.abscissaOfAbsConv a = ((1 : ℝ) : EReal) := by
    rw [DirichletExp.abscissaOfAbsConv_dirichletExp_eq DirichletExp.logZetaCoeff_nonneg
      DirichletExp.logZetaCoeff_zero DirichletExp.logZetaCoeff_one,
      DirichletExp.abscissaOfAbsConv_logZetaCoeff, EReal.coe_one]
  have hst := landau_taylor_powerStretch hm ha_nn ha_abs
  have hL_eq : ∀ {s : ℂ}, 1 / (m : ℝ) < s.re →
      LSeries (Abscissa.powerStretch m a) s = riemannZeta ((m : ℂ) * s) := fun {s} hs ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hms : 1 < ((m : ℂ) * s).re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      linarith [(div_lt_iff₀ hm_pos).mp hs]
    rw [Abscissa.LSeries_powerStretch hm, DirichletExp.LSeries_dirichletExp_logZetaCoeff hms]
  exact ⟨powerStretch_dirichletExp hm DirichletExp.logZetaCoeff_one, hst.1, hst.2.1, hL_eq,
    hst.2.2.1, meromorphicOrderAt_lt_zero_of_abscissaOfConv (Abscissa.powerStretch_nonneg ha_nn)
      hst.1 zero_lt_one (meromorphicAt_stretched_riemannZeta hm) fun s _ hs ↦ (hL_eq hs).symm⟩

/-- **Exact `s = 1 / 3` Landau Singularity of `dirichletExp primeCubeIndicator`**. -/
theorem exp_primeCubeIndicator_singularity :
    0 ≤ DirichletExp.dirichletExp PrimeDivergence.primeCubeIndicator ∧
    TauCeti.LSeries.abscissaOfConv
      (DirichletExp.dirichletExp PrimeDivergence.primeCubeIndicator) = (1 / 3 : EReal) ∧
    LSeries.abscissaOfAbsConv
      (DirichletExp.dirichletExp PrimeDivergence.primeCubeIndicator) = (1 / 3 : EReal) ∧
    ¬ LSeriesSummable (DirichletExp.dirichletExp PrimeDivergence.primeCubeIndicator) (1 / 3 : ℂ) ∧
    ¬ TauCeti.LSeries.HasAnalyticExtensionAt
        (DirichletExp.dirichletExp PrimeDivergence.primeCubeIndicator) (1 / 3) ∧
    (∀ {c : ℝ}, 1 / 3 < c → ¬ PowerSeries.HasAnalyticContinuationAcross
      (reflectedDirichletTaylor (DirichletExp.dirichletExp PrimeDivergence.primeCubeIndicator) c)
      0 (c - 1 / 3) ((c - 1 / 3 : ℝ) : ℂ)) := by
  set b := PrimeDivergence.primeCubeIndicator
  have hb_nn : 0 ≤ b := PrimeDivergence.primeCubeIndicator_nonneg
  have hb₀ : b 0 = 0 := PrimeDivergence.primeCubeIndicator_zero
  have hb₁ : b 1 = 0 := PrimeDivergence.primeCubeIndicator_one
  have hexp_nn : 0 ≤ DirichletExp.dirichletExp b := DirichletExp.dirichletExp_nonneg hb_nn
  have habs : LSeries.abscissaOfAbsConv (DirichletExp.dirichletExp b) = (1 / 3 : EReal) := by
    rw [DirichletExp.abscissaOfAbsConv_dirichletExp_eq hb_nn hb₀ hb₁]
    exact PrimeDivergence.abscissaOfAbsConv_primeCubeIndicator
  have hereal : (((1 / 3 : ℝ) : EReal)) = (1 / 3 : EReal) := by
    rw [EReal.coe_div, EReal.coe_one]
    rfl
  have hmain := master_landau_real_singularity_and_taylor_radius hexp_nn (habs.trans hereal.symm)
  exact ⟨hexp_nn, hmain.1.trans hereal, habs, fun hs ↦
    PrimeDivergence.not_LSeriesSummable_primeCubeIndicator_one_third
      ((DirichletExp.LSeriesSummable_dirichletExp_iff hb_nn hb₀ hb₁ (1 / 3 : ℂ)).mp hs),
    hmain.2.1, hmain.2.2.2.2⟩

/-- Exact ordinary abscissa of the alternating eta sequence `PoleCancel.altZetaCoeffs`:
`TauCeti.LSeries.abscissaOfConv PoleCancel.altZetaCoeffs = 0`. -/
theorem abscissaOfConv_altZetaCoeffs :
    TauCeti.LSeries.abscissaOfConv PoleCancel.altZetaCoeffs = 0 := by
  have hsum_bd : ∀ n : ℕ, ‖∑ k ∈ Icc 1 n, PoleCancel.altZetaCoeffs k‖ ≤ 1 := fun n ↦ by
    rw [Finset.sum_congr rfl fun k _ ↦ PoleCancel.altZetaCoeffs_def k]
    exact TauCeti.LSeries.norm_sum_Icc_neg_one_pow_add_one_le n
  have hle0 : TauCeti.LSeries.abscissaOfConv PoleCancel.altZetaCoeffs ≤ 0 := by
    have hO := TauCeti.LSeries.abscissaOfConv_le_of_sum_isBigO
      (f := PoleCancel.altZetaCoeffs) (r := 0)
      (Asymptotics.IsBigO.of_bound 1 (.of_forall fun n ↦ by simpa using hsum_bd n))
    exact_mod_cast hO
  refine le_antisymm hle0 ?_
  have hgap := TauCeti.LSeries.abscissaOfAbsConv_le_abscissaOfConv_add_one PoleCancel.altZetaCoeffs
  rw [PoleCancel.abscissaOfAbsConv_altZetaCoeffs] at hgap
  generalize TauCeti.LSeries.abscissaOfConv PoleCancel.altZetaCoeffs = z at hgap
  cases z with
  | bot =>
    rw [EReal.bot_add] at hgap
    exact absurd hgap (by decide)
  | top => exact le_top
  | coe r =>
    have hone : ((1 : ℝ) : EReal) ≤ ((r + 1 : ℝ) : EReal) := by simpa [EReal.coe_add] using hgap
    rw [EReal.coe_le_coe_iff] at hone
    exact EReal.coe_nonneg.mpr (by linarith)

/-- **Unified Sharpness Contrast (`dirichletExp logZetaCoeff` vs `PoleCancel.altZetaCoeffs`)**:
nonnegative `dirichletExp logZetaCoeff` has `σ_c = σ_a = 1`, a genuine pole of `ζ(s)` at `s = 1`,
no analytic extension across `s = 1`, and Taylor divergence at `x ≤ 1` from `c = 2`, whereas signed
`PoleCancel.altZetaCoeffs` has `σ_c = 0 < 1 = σ_a`, continues holomorphically across `s = 1`, and
extends to an entire function via `(1 - 2 ^ (1 - s)) * ζ(s)` with value `log 2` at `s = 1`. -/
theorem sharpness_nonneg_expZeta_vs_signed_altZeta :
    (0 ≤ DirichletExp.dirichletExp DirichletExp.logZetaCoeff ∧
      TauCeti.LSeries.abscissaOfConv (DirichletExp.dirichletExp DirichletExp.logZetaCoeff) = 1 ∧
      LSeries.abscissaOfAbsConv (DirichletExp.dirichletExp DirichletExp.logZetaCoeff) = 1 ∧
      ¬ TauCeti.LSeries.HasAnalyticExtensionAt
          (DirichletExp.dirichletExp DirichletExp.logZetaCoeff) 1 ∧
      meromorphicOrderAt riemannZeta (1 : ℂ) < 0 ∧ ∀ x : ℝ, x ≤ 1 → ¬ Summable (fun k : ℕ ↦
        (k.factorial : ℂ)⁻¹ *
          iteratedDeriv k (LSeries (DirichletExp.dirichletExp DirichletExp.logZetaCoeff)) (2 : ℂ) *
            ((x : ℂ) - (2 : ℂ)) ^ k)) ∧ (¬ (0 ≤ PoleCancel.altZetaCoeffs) ∧
      TauCeti.LSeries.abscissaOfConv PoleCancel.altZetaCoeffs = 0 ∧
      LSeries.abscissaOfAbsConv PoleCancel.altZetaCoeffs = 1 ∧
      (∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (1 : ℂ) r) ∧
        ∀ s ∈ Metric.ball (1 : ℂ) r, (1 : ℝ) < s.re → F s = LSeries PoleCancel.altZetaCoeffs s) ∧
      LSeries.HasEntireExtension PoleCancel.altZetaCoeffs ∧
      PoleCancel.clearedSimplePole (PoleCancel.residueExtension riemannZeta 1 1)
        (fun s ↦ 1 - (2 : ℂ) ^ (1 - s)) 1 1 = (Real.log 2 : ℂ)) := by
  have hst1 := stretched_exp_logZeta_singularity (m := 1) le_rfl
  rw [Abscissa.powerStretch_one_left] at hst1
  have h1_div : ((1 / ((1 : ℕ) : ℝ) : ℝ) : EReal) = 1 := by norm_num
  have h1_real : (1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have hpole1 : meromorphicOrderAt riemannZeta (1 : ℂ) < 0 := by simpa using hst1.2.2.2.2.2
  have hL_eq : LSeries (DirichletExp.dirichletExp DirichletExp.logZetaCoeff) = LSeries 1 := by
    ext s
    refine LSeries_congr (fun {n} hn ↦ ?_) s
    rw [DirichletExp.dirichletExp_logZetaCoeff_of_ne_zero hn, Pi.one_apply]
  obtain ⟨habs_alt, _, _, _, _, hval_alt, hent_alt⟩ :=
    PoleCancel.sharpness_sign_changing_pole_cancel
  obtain ⟨F, hF, hFeq⟩ := hent_alt.exists_extension
  refine ⟨⟨DirichletExp.dirichletExp_nonneg DirichletExp.logZetaCoeff_nonneg,
    hst1.2.1.trans h1_div, hst1.2.2.1.trans h1_div, h1_real ▸ hst1.2.2.2.2.1, hpole1,
    fun x hx ↦ ?_⟩, ⟨PoleCancel.not_nonneg_altZetaCoeffs, abscissaOfConv_altZetaCoeffs, habs_alt,
      ⟨1, zero_lt_one, F, hF.differentiableOn, fun s _ hs ↦
        hFeq (habs_alt.trans_lt (by exact_mod_cast hs))⟩, hent_alt, hval_alt⟩⟩
  rw [hL_eq]
  exact PowerSeries.not_summable_taylorSeries_zeta_at_two_of_le_one hx

end ModularSymbols.LandauDirichlet
