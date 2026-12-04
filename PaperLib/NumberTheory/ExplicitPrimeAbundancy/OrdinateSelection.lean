module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Ordinate Selection and Polynomial Lower Bounds for the Riemann Zeta Function

This module proves Titchmarsh's ordinate selection theorem for `riemannZeta`: for some `A₀ > 0`,
every unit interval `[t₀, t₀ + 1]` (`t₀ ≥ 2`) contains an ordinate `T` avoiding all zero
ordinates `|ρ.im|` of `riemannZeta` with `‖riemannZeta (σ ± T * I)‖⁻¹ ≤ T ^ A₀` on `[-1, 2]`.
Integrating `Re (logDeriv riemannZeta (u + T * I))` horizontally over `u ∈ [σ, 2]` converts each
local zero pole into an integrable kernel bounded by `max 0 (log (4 / |T - ρ.im|))`.

## Main declarations

- `RiemannZeta.riemannZeta_horiz_ne_zero_of_forall_abs_im_ne`,
  `RiemannZeta.log_norm_riemannZeta_two_sub_eq_integral_re_logDeriv`: horizontal nonvanishing and
  Fundamental Theorem of Calculus identity for `log ‖riemannZeta (σ + T * I)‖`.
- `RiemannZeta.exists_ordinate_log_norm_riemannZeta_ge_neg_mul_log`,
  `RiemannZeta.exists_ordinate_inv_norm_riemannZeta_le_rpow`: unit-interval ordinate selection.
- `RiemannZeta.exists_ordinateSeq_inv_norm_riemannZeta_le_rpow`,
  `RiemannZeta.exists_ordinateSeq_tendsto_inv_norm_riemannZeta_le_rpow`: discrete ordinate
  sequences `T ν ∈ [ν, ν + 1]` (`ν ≥ 2`) tending to `+∞` with polynomial reciprocal bounds.

## Source correspondence

- Classical references: E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function* (2nd ed., rev.
  D. R. Heath-Brown, Oxford Univ. Press, 1986), §9.7; H. Davenport, *Multiplicative Number Theory*
  (3rd ed., Springer, 2000), Chapter 17.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace RiemannZeta

/-! ### Section 1: Horizontal-line nonvanishing and logarithmic-derivative integral -/

private lemma re_sq_add_im_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- If `T ≥ 0` avoids `|ρ.im|` for every zero `ρ` of `riemannZeta`, then `riemannZeta (σ ± T * I)`
is nonzero for every real abscissa `σ`. -/
theorem riemannZeta_horiz_ne_zero_of_forall_abs_im_ne {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T) (σ : ℝ) :
    riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 ∧
      riemannZeta ((σ : ℂ) - (T : ℂ) * Complex.I) ≠ 0 :=
  ⟨fun h0 ↦ hzero _ h0 (by simp [abs_of_nonneg hT]),
    fun h0 ↦ hzero _ h0 (by simp [abs_of_nonneg hT])⟩

private lemma hasDerivAt_log_norm_comp {w : ℝ → ℂ} {w' : ℂ} {u : ℝ}
    (hw : HasDerivAt w w' u) (hne : ∀ x : ℝ, w x ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖w x‖) (w' / w u).re u := by
  have hfn : (fun x : ℝ ↦ Real.log ‖w x‖) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((w x).re ^ 2 + (w x).im ^ 2) := by
    ext x; rw [re_sq_add_im_sq, Real.log_pow]; ring
  rw [hfn]
  have hre : HasDerivAt (fun x : ℝ ↦ (w x).re) w'.re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hw
  have him : HasDerivAt (fun x : ℝ ↦ (w x).im) w'.im u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hw
  have hsum : HasDerivAt (fun x : ℝ ↦ (w x).re ^ 2 + (w x).im ^ 2)
      (2 * (w u).re * w'.re + 2 * (w u).im * w'.im) u :=
    ((hre.pow 2).add (him.pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hsq_pos : 0 < (w u).re ^ 2 + (w u).im ^ 2 := by
    rw [re_sq_add_im_sq]; exact pow_pos (norm_pos_iff.mpr (hne u)) 2
  refine (((Real.hasDerivAt_log hsq_pos.ne').comp u hsum).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Complex.div_re, Complex.normSq_apply]; ring

private lemma continuous_re_logDeriv_riemannZeta_horiz {T : ℝ} (hT : T ≠ 0)
    (hzero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ |T|) :
    Continuous (fun u : ℝ ↦ (logDeriv riemannZeta ((u : ℂ) + (T : ℂ) * Complex.I)).re) := by
  let s : ℝ → ℂ := fun u ↦ (u : ℂ) + (T : ℂ) * Complex.I
  have hs_cont : Continuous s := Complex.continuous_ofReal.add continuous_const
  have hs_mem : ∀ u : ℝ, s u ∈ ({1}ᶜ : Set ℂ) :=
    fun u h1 ↦ hT (by simpa [s] using congrArg Complex.im h1)
  have hd_on : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hd'_cont : Continuous (fun u : ℝ ↦ deriv riemannZeta (s u)) :=
    (hd_on.deriv isOpen_compl_singleton).continuousOn.comp_continuous hs_cont hs_mem
  have hζ_cont : Continuous (fun u : ℝ ↦ riemannZeta (s u)) :=
    hd_on.continuousOn.comp_continuous hs_cont hs_mem
  have hld_cont : Continuous (fun u : ℝ ↦ logDeriv riemannZeta (s u)) := by
    simp_rw [logDeriv_apply]
    exact hd'_cont.div hζ_cont fun u h0 ↦ hzero (s u) h0 (by simp [s])
  exact Complex.continuous_re.comp hld_cont

/-- Horizontal Fundamental Theorem of Calculus for `log ‖riemannZeta‖`: along any nonzero ordinate
`T ≠ 0` avoiding all zero ordinates `|ρ.im|` of `riemannZeta`, the difference
`log ‖ζ(2 + iT)‖ - log ‖ζ(σ + iT)‖` equals the integral of `Re (logDeriv ζ (u + iT))` over
`u ∈ σ..2`. -/
theorem log_norm_riemannZeta_two_sub_eq_integral_re_logDeriv {T : ℝ} (hT : T ≠ 0)
    (hzero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ |T|) (σ : ℝ) :
    Real.log ‖riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖ -
      Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ =
      ∫ u in σ..2, (logDeriv riemannZeta ((u : ℂ) + (T : ℂ) * Complex.I)).re := by
  let s : ℝ → ℂ := fun u ↦ (u : ℂ) + (T : ℂ) * Complex.I
  have hζ_ne : ∀ x : ℝ, (riemannZeta ∘ s) x ≠ 0 := fun x h0 ↦ hzero (s x) h0 (by simp [s])
  have hderiv : ∀ u ∈ Set.uIcc σ 2, HasDerivAt (fun x : ℝ ↦ Real.log ‖riemannZeta (s x)‖)
      (logDeriv riemannZeta (s u)).re u := fun u _ ↦ by
    have hs1 : s u ≠ 1 := fun h1 ↦ hT (by simpa [s] using congrArg Complex.im h1)
    have hs_d : HasDerivAt s 1 u :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_id u)).add_const
        ((T : ℂ) * Complex.I)).congr_deriv (by simp)
    have hln := hasDerivAt_log_norm_comp
      ((differentiableAt_riemannZeta hs1).hasDerivAt.scomp u hs_d) hζ_ne
    rw [one_smul] at hln; rwa [logDeriv_apply]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_re_logDeriv_riemannZeta_horiz hT hzero).intervalIntegrable σ 2)).symm

/-! ### Section 2: Zero-term horizontal integral and logarithmic kernel averaging -/

private noncomputable def zeroLogKernel (γ T : ℝ) : ℝ :=
  if T = γ then 0 else max 0 (Real.log (4 / |T - γ|))

private lemma zeroLogKernel_nonneg (γ T : ℝ) : 0 ≤ zeroLogKernel γ T := by
  dsimp only [zeroLogKernel]; split_ifs; · exact le_rfl
  exact le_max_left 0 _

private lemma integral_re_inv_sub_le_zeroLogKernel {T σ : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ closedBall ((2 : ℂ) + (T : ℂ) * Complex.I) 4) (hTne : T ≠ ρ.im) :
    ∫ u in σ..2, (((u : ℂ) + (T : ℂ) * Complex.I - ρ)⁻¹).re ≤ zeroLogKernel ρ.im T := by
  have hgap : 0 < |T - ρ.im| := abs_pos.mpr (sub_ne_zero.mpr hTne)
  have hden_pos : ∀ u : ℝ, 0 < (u - ρ.re) ^ 2 + (T - ρ.im) ^ 2 := fun u ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hTne))
  have hre_eq : ∀ u : ℝ, (((u : ℂ) + (T : ℂ) * Complex.I - ρ)⁻¹).re =
      (u - ρ.re) / ((u - ρ.re) ^ 2 + (T - ρ.im) ^ 2) := fun u ↦ by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, sub_im, add_im, mul_im, zero_add]; ring
  simp_rw [hre_eq]
  have hF : ∀ u ∈ Set.uIcc σ 2,
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x - ρ.re) ^ 2 + (T - ρ.im) ^ 2))
        ((u - ρ.re) / ((u - ρ.re) ^ 2 + (T - ρ.im) ^ 2)) u := fun u _ ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ (x - ρ.re) ^ 2 + (T - ρ.im) ^ 2) (2 * (u - ρ.re)) u :=
      ((((hasDerivAt_id u).sub_const ρ.re).pow 2).add_const ((T - ρ.im) ^ 2)).congr_deriv
        (by simp only [Nat.cast_ofNat, mul_one, id_eq]; ring)
    refine (((Real.hasDerivAt_log (hden_pos u).ne').comp u hq).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    have hd_ne : (u - ρ.re) ^ 2 + (T - ρ.im) ^ 2 ≠ 0 := (hden_pos u).ne'
    field_simp [hd_ne]
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (u - ρ.re) / ((u - ρ.re) ^ 2 + (T - ρ.im) ^ 2)) volume σ 2 :=
    ((continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun u ↦ (hden_pos u).ne').intervalIntegrable σ 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hdist : (2 - ρ.re) ^ 2 + (T - ρ.im) ^ 2 ≤ (4 : ℝ) ^ 2 := by
    have hn : ‖(2 : ℂ) + (T : ℂ) * Complex.I - ρ‖ ≤ 4 := by
      rw [norm_sub_rev]; simpa only [mem_closedBall, dist_eq_norm] using hρ
    rw [show (2 - ρ.re) ^ 2 + (T - ρ.im) ^ 2 = ‖(2 : ℂ) + (T : ℂ) * Complex.I - ρ‖ ^ 2 by
      rw [← re_sq_add_im_sq]; simp]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hquot : ((2 - ρ.re) ^ 2 + (T - ρ.im) ^ 2) / ((σ - ρ.re) ^ 2 + (T - ρ.im) ^ 2) ≤
      (4 / |T - ρ.im|) ^ 2 := by
    rw [div_pow]; exact div_le_div₀ (by positivity) hdist (pow_pos hgap 2)
      (by rw [sq_abs]; linarith [sq_nonneg (σ - ρ.re)])
  dsimp only [zeroLogKernel]; simp only [hTne, ↓reduceIte]
  refine (le_trans ?_ (le_max_right 0 _))
  rw [← mul_sub, ← Real.log_div (hden_pos 2).ne' (hden_pos σ).ne']
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hden_pos 2) (hden_pos σ)) hquot)
    (by norm_num)).trans_eq (by rw [Real.log_pow]; ring)

private lemma intervalIntegrable_zeroLogKernel (γ a b : ℝ) :
    IntervalIntegrable (zeroLogKernel γ) volume a b := by
  have hlog_shift : IntervalIntegrable (fun T : ℝ ↦ Real.log (T - γ)) volume a b := by
    simpa only [sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := a - γ) (b := b - γ)).comp_sub_right γ
  have hφ : IntervalIntegrable (fun T : ℝ ↦ Real.log 4 - Real.log (T - γ)) volume a b :=
    intervalIntegrable_const.sub hlog_shift
  have hmax : IntervalIntegrable
      (fun T : ℝ ↦ max (0 : ℝ) (Real.log 4 - Real.log (T - γ))) volume a b := by
    refine ((hφ.add hφ.norm).const_mul (1 / 2 : ℝ)).congr fun T _ ↦ ?_
    rw [Real.norm_eq_abs]
    rcases le_total 0 (Real.log 4 - Real.log (T - γ)) with hx | hx
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left hx, abs_of_nonpos hx]; ring
  have hae : (fun T : ℝ ↦ max (0 : ℝ) (Real.log 4 - Real.log (T - γ))) =ᵐ[volume]
      zeroLogKernel γ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton γ)] with T hT
    have hT' : T ≠ γ := hT
    dsimp only [zeroLogKernel]; simp only [hT', ↓reduceIte]
    rw [Real.log_div (by norm_num) (abs_ne_zero.mpr (sub_ne_zero.mpr hT')), Real.log_abs]
  exact hmax.congr_ae (ae_restrict_of_ae hae)

private lemma integral_log_five_sub_log :
    ∫ y in (-5 : ℝ)..5, (Real.log 5 - Real.log y) = 10 := by
  have hint_l : ∀ a b : ℝ, IntervalIntegrable Real.log volume a b :=
    fun _ _ ↦ intervalIntegral.intervalIntegrable_log'
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_l (-5) 5),
    intervalIntegral.integral_const, smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_l (-5) 0) (hint_l 0 5)]
  have hneg : ∫ y in (-5 : ℝ)..0, Real.log y = ∫ y in (0 : ℝ)..5, Real.log y := by
    rw [intervalIntegral.integral_congr fun y _ ↦ (Real.log_neg_eq_log y).symm,
      intervalIntegral.integral_comp_neg]; simp
  rw [hneg, integral_log_from_zero]; ring

private lemma integral_zeroLogKernel_unit_le (γ t₀ : ℝ) :
    ∫ T in t₀..(t₀ + 1), zeroLogKernel γ T ≤ 10 := by
  have hshift : ∫ T in t₀..(t₀ + 1), zeroLogKernel γ T =
      ∫ y in (t₀ - γ)..(t₀ - γ + 1), zeroLogKernel 0 y := by
    simp_rw [show ∀ T : ℝ, zeroLogKernel γ T = zeroLogKernel 0 (T - γ) from
      fun T ↦ by simp only [zeroLogKernel, sub_zero, sub_eq_zero]]
    rw [intervalIntegral.integral_comp_sub_right (zeroLogKernel 0) γ]; congr 1; ring
  rw [hshift]; set a : ℝ := t₀ - γ
  by_cases hall : ∀ y ∈ Set.Icc a (a + 1), 4 ≤ |y|
  · have hle0 := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_zeroLogKernel 0 a (a + 1)) intervalIntegrable_const fun y hy ↦ by
        have hy4 : 4 ≤ |y| := hall y hy
        dsimp only [zeroLogKernel]; split_ifs with hy0
        · exact le_rfl
        · rw [sub_zero]
          exact max_le le_rfl
            (Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hy4))
    rw [intervalIntegral.integral_zero] at hle0; linarith
  · push Not at hall; obtain ⟨y₀, hy₀_mem, hy₀_lt⟩ := hall
    have hy5_on : ∀ y ∈ Set.Icc a (a + 1), |y| < 5 := fun y hy ↦ by
      have hdiff : |y - y₀| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hy.1, hy₀_mem.2], by linarith [hy.2, hy₀_mem.1]⟩
      have htri : |y| ≤ |y₀| + |y - y₀| := by
        simpa only [add_sub_cancel] using abs_add_le y₀ (y - y₀)
      linarith
    let g : ℝ → ℝ := fun y ↦ Real.log 5 - Real.log y
    have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v :=
      fun _ _ ↦ intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
    have h05 : ∀ y : ℝ, y ≠ 0 → |y| ≤ 5 → 0 ≤ g y := fun y hy0 hy5 ↦ by
      dsimp only [g]; rw [← Real.log_abs y]; linarith [Real.log_le_log (abs_pos.mpr hy0) hy5]
    have hne0 : ({0} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
    have hpt_ae : zeroLogKernel 0 ≤ᵐ[volume.restrict (Set.Icc a (a + 1))] g := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0] with y hy hy0
      have hy_ne : y ≠ 0 := hy0
      have hy_pos : 0 < |y| := abs_pos.mpr hy_ne
      dsimp only [zeroLogKernel]; simp only [hy_ne, ↓reduceIte, sub_zero]
      have hdiv_le : 4 / |y| ≤ 5 / |y| := div_le_div_of_nonneg_right (by norm_num) hy_pos.le
      exact max_le (h05 y hy_ne (hy5_on y hy).le) ((Real.log_le_log (by positivity)
        hdiv_le).trans_eq (by dsimp only [g]; rw [Real.log_div (by norm_num) hy_pos.ne',
          Real.log_abs]))
    have h1 := intervalIntegral.integral_mono_ae_restrict (by linarith)
      (intervalIntegrable_zeroLogKernel 0 a (a + 1)) (hg_int a (a + 1)) hpt_ae
    have h2 : ∫ y in a..(a + 1), g y ≤ ∫ y in (-5 : ℝ)..5, g y := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hg_int (-5) 5)) ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne0] with y hy hy0
        exact h05 y hy0 (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      · exact Filter.Eventually.of_forall fun y hy ↦
          ⟨(abs_lt.mp (hy5_on y ⟨hy.1.le, hy.2⟩)).1, (abs_lt.mp (hy5_on y ⟨hy.1.le, hy.2⟩)).2.le⟩
    exact (h1.trans h2).trans_eq integral_log_five_sub_log

/-! ### Section 3: Uniform 3-ball zero cover and finite-avoidance ordinate averaging -/

private lemma re_mem_Ioo_of_riemannZeta_eq_zero_of_im_ne_zero {ρ : ℂ}
    (hζ : riemannZeta ρ = 0) (him : ρ.im ≠ 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨by_contra fun h0 ↦ ?_, by_contra fun h1 ↦ riemannZeta_ne_zero_of_one_le_re
    (not_lt.mp h1) hζ⟩
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp h0)).mp hζ
  exact him (by simp [hn])

private noncomputable def stripZeroCover (t₀ : ℝ) : Finset ℂ :=
  zetaZerosInClosedBall ((2 : ℂ) + ((t₀ - 2 : ℝ) : ℂ) * Complex.I) 4 ∪
    zetaZerosInClosedBall ((2 : ℂ) + ((t₀ + 1 : ℝ) : ℂ) * Complex.I) 4 ∪
    zetaZerosInClosedBall ((2 : ℂ) + ((t₀ + 4 : ℝ) : ℂ) * Complex.I) 4

private lemma riemannZeta_eq_zero_of_mem_zetaZerosInClosedBall {c : ℂ} {r : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ zetaZerosInClosedBall c r) : riemannZeta ρ = 0 := by
  have hζ₁ : riemannZeta₁ ρ = 0 := (mem_zetaZerosInClosedBall.mp hρ).2
  exact (riemannZeta₁_eq_zero_iff fun h1 ↦ one_ne_zero (by rwa [h1, riemannZeta₁_one] at hζ₁)).mp
    hζ₁

private lemma subset_stripZeroCover {t₀ T : ℝ} (ht₀ : 2 ≤ t₀) (hT : T ∈ Set.Icc t₀ (t₀ + 1)) :
    zetaZerosInClosedBall ((2 : ℂ) + (T : ℂ) * Complex.I) 4 ⊆ stripZeroCover t₀ := by
  intro ρ hρ
  have hζ : riemannZeta ρ = 0 := riemannZeta_eq_zero_of_mem_zetaZerosInClosedBall hρ
  obtain ⟨hball, hζ₁⟩ := mem_zetaZerosInClosedBall.mp hρ
  have hdist : ‖ρ - ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ 4 := by
    simpa only [mem_closedBall, dist_eq_norm] using hball
  rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | ⟨hre0, hre1⟩
  · exfalso
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (by linarith)).mp hζ
    have hsq_le : (ρ.re - 2) ^ 2 + (0 - T) ^ 2 ≤ 4 ^ 2 := by
      rw [show (0 : ℝ) = ρ.im by simp [hn],
        show (ρ.re - 2) ^ 2 + (ρ.im - T) ^ 2 = ‖ρ - ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ^ 2 by
          rw [← re_sq_add_im_sq]; simp]
      exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    nlinarith [hT.1]
  · have him_T : |ρ.im - T| ≤ 4 := by
      simpa using (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (T : ℂ) * Complex.I))).trans hdist
    have him_lo : t₀ - 4 ≤ ρ.im := by linarith [(abs_le.mp him_T).1, hT.1]
    have him_hi : ρ.im ≤ t₀ + 5 := by linarith [(abs_le.mp him_T).2, hT.2]
    have hmem_ball : ∀ y : ℝ, |ρ.im - y| ≤ 2 →
        ρ ∈ zetaZerosInClosedBall ((2 : ℂ) + (y : ℂ) * Complex.I) 4 := fun y hy ↦ by
      refine mem_zetaZerosInClosedBall.mpr ⟨mem_closedBall.mpr ?_, hζ₁⟩
      rw [dist_eq_norm]
      have hre_abs : |(ρ - ((2 : ℂ) + (y : ℂ) * Complex.I)).re| ≤ 2 := by
        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero, abs_le]
        exact ⟨by linarith, by linarith⟩
      have him_abs : |(ρ - ((2 : ℂ) + (y : ℂ) * Complex.I)).im| ≤ 2 := by simpa using hy
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    dsimp only [stripZeroCover]; rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : ρ.im ≤ t₀
    · exact Or.inl (Or.inl (hmem_ball (t₀ - 2) (abs_le.mpr ⟨by linarith, by linarith⟩)))
    · by_cases h2 : ρ.im ≤ t₀ + 3
      · exact Or.inl (Or.inr (hmem_ball (t₀ + 1) (abs_le.mpr ⟨by linarith, by linarith⟩)))
      · exact Or.inr (hmem_ball (t₀ + 4) (abs_le.mpr ⟨by linarith, by linarith⟩))

private lemma exists_sum_stripZeroCover_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t₀ : ℝ, 2 ≤ t₀ →
      ((∑ ρ ∈ stripZeroCover t₀, zetaZeroOrder ρ : ℕ) : ℝ) ≤ 3 * C₁ * Real.log (t₀ + 6) := by
  obtain ⟨C₁, hC₁, hcnt⟩ := exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨C₁, hC₁, fun t₀ ht₀ ↦ ?_⟩
  let B₁ := zetaZerosInClosedBall ((2 : ℂ) + ((t₀ - 2 : ℝ) : ℂ) * Complex.I) 4
  let B₂ := zetaZerosInClosedBall ((2 : ℂ) + ((t₀ + 1 : ℝ) : ℂ) * Complex.I) 4
  let B₃ := zetaZerosInClosedBall ((2 : ℂ) + ((t₀ + 4 : ℝ) : ℂ) * Complex.I) 4
  have hunion : (∑ ρ ∈ stripZeroCover t₀, zetaZeroOrder ρ) ≤
      (∑ ρ ∈ B₁, zetaZeroOrder ρ) + (∑ ρ ∈ B₂, zetaZeroOrder ρ) +
        (∑ ρ ∈ B₃, zetaZeroOrder ρ) := by
    change (∑ ρ ∈ B₁ ∪ B₂ ∪ B₃, zetaZeroOrder ρ) ≤ _
    have h12 := Finset.sum_union_inter (s₁ := B₁) (s₂ := B₂) (f := zetaZeroOrder)
    have h123 := Finset.sum_union_inter (s₁ := B₁ ∪ B₂) (s₂ := B₃) (f := zetaZeroOrder)
    omega
  have hcast : ((∑ ρ ∈ stripZeroCover t₀, zetaZeroOrder ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ B₁, zetaZeroOrder ρ : ℕ) : ℝ) + ((∑ ρ ∈ B₂, zetaZeroOrder ρ : ℕ) : ℝ) +
        ((∑ ρ ∈ B₃, zetaZeroOrder ρ : ℕ) : ℝ) := by exact_mod_cast hunion
  have hbd : ∀ c : ℝ, 0 ≤ c → c + 2 ≤ t₀ + 6 →
      ((∑ ρ ∈ zetaZerosInClosedBall ((2 : ℂ) + (c : ℂ) * Complex.I) 4,
        zetaZeroOrder ρ : ℕ) : ℝ) ≤ C₁ * Real.log (t₀ + 6) := fun c hc hle ↦
    (hcnt c).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg hc]; exact Real.log_le_log (by positivity) hle) hC₁.le)
  linarith [hbd (t₀ - 2) (by linarith) (by linarith), hbd (t₀ + 1) (by linarith) (by linarith),
    hbd (t₀ + 4) (by linarith) (by linarith)]

private lemma intervalIntegrable_and_integral_finset_sum {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ S, f i x) volume a b ∧
      ∫ x in a..b, (∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in a..b, f i x := by
  induction S using Finset.cons_induction with
  | empty => simp [intervalIntegrable_const]
  | cons i s his ih =>
    have hi := hf i (Finset.mem_cons_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    simp_rw [Finset.sum_cons]
    exact ⟨hi.add hs_int, by rw [intervalIntegral.integral_add hi hs_int, hs_eq]⟩

private lemma exists_mem_Icc_notMem_and_le_of_integral_le {t₀ B : ℝ} {Bad : Finset ℝ}
    {Φ : ℝ → ℝ} (hΦ_int : IntervalIntegrable Φ volume t₀ (t₀ + 1))
    (hΦ_le : ∫ T in t₀..(t₀ + 1), Φ T ≤ B) :
    ∃ T ∈ Set.Icc t₀ (t₀ + 1), T ∉ Bad ∧ Φ T ≤ B + 1 := by
  by_contra hnone; push Not at hnone
  have hae : (fun _ : ℝ ↦ B + 1) ≤ᵐ[volume.restrict (Set.Icc t₀ (t₀ + 1))] Φ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (Bad.finite_toSet.measure_zero volume))]
      with T hT hnot using (hnone T hT fun hm ↦ hnot hm).le
  have hint_le := intervalIntegral.integral_mono_ae_restrict (by linarith)
    intervalIntegrable_const hΦ_int hae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le; linarith

/-! ### Section 4: Horizontal partial-fraction integration and ordinate selection theorems -/

private lemma exists_integral_re_logDeriv_le_of_good_height :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {t₀ T σ : ℝ}, 2 ≤ t₀ → T ∈ Set.Icc t₀ (t₀ + 1) →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T) → σ ∈ Set.Icc (-1 : ℝ) 2 →
      ∫ u in σ..2, (logDeriv riemannZeta ((u : ℂ) + (T : ℂ) * Complex.I)).re ≤
        3 * C₂ * Real.log (T + 6) + 3 / 2 +
          ∑ ρ ∈ stripZeroCover t₀, (zetaZeroOrder ρ : ℝ) * zeroLogKernel ρ.im T := by
  obtain ⟨C₂, hC₂, hpf⟩ := exists_norm_logDeriv_riemannZeta_sub_sum_le
  refine ⟨C₂, hC₂, fun {t₀ T σ} ht₀ hT hzero hσ ↦ ?_⟩
  have hT_ge2 : 2 ≤ T := ht₀.trans hT.1
  have hT_pos : 0 < T := by linarith
  let s : ℝ → ℂ := fun u ↦ (u : ℂ) + (T : ℂ) * Complex.I
  set c : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  set Z : Finset ℂ := zetaZerosInClosedBall c 4
  have hTne_im : ∀ ρ ∈ Z, T ≠ ρ.im := fun ρ hρ hEq ↦
    hzero ρ (riemannZeta_eq_zero_of_mem_zetaZerosInClosedBall hρ)
      (by rw [← hEq, abs_of_pos hT_pos])
  have hpt : ∀ u ∈ Set.Icc σ 2, (logDeriv riemannZeta (s u)).re ≤
      (C₂ * Real.log (T + 6) + 1 / 2) + ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) * ((s u - ρ)⁻¹).re := by
    intro u hu
    have hs_ball : s u ∈ closedBall c 3 := by
      rw [mem_closedBall, dist_eq_norm,
        show s u - c = ((u - 2 : ℝ) : ℂ) by simp only [s, c]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hσ.1, hu.1], by linarith [hu.2]⟩
    have hs1 : s u ≠ 1 := fun h1 ↦ hT_pos.ne' (by simpa [s] using congrArg Complex.im h1)
    have hζ_ne : riemannZeta (s u) ≠ 0 :=
      (riemannZeta_horiz_ne_zero_of_forall_abs_im_ne hT_pos.le hzero u).1
    have hrem_re : (logDeriv riemannZeta (s u) + (s u - 1)⁻¹ -
        ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) / (s u - ρ)).re ≤ C₂ * Real.log (T + 6) :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
        ((hpf T (s u) hs_ball hs1 hζ_ne).trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by rw [abs_of_pos hT_pos]; linarith)) hC₂.le))
    have hpole_re : -((s u - 1)⁻¹).re ≤ 1 / 2 := by
      refine ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans ?_
      rw [norm_inv]
      have him : T ≤ ‖s u - 1‖ :=
        (by simp [s, abs_of_pos hT_pos] : T = |(s u - 1).im|).trans_le (Complex.abs_im_le_norm _)
      exact (inv_anti₀ (by norm_num) (hT_ge2.trans him)).trans_eq (by norm_num)
    have hdecomp : (logDeriv riemannZeta (s u)).re =
        (logDeriv riemannZeta (s u) + (s u - 1)⁻¹ -
          ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) / (s u - ρ)).re -
        ((s u - 1)⁻¹).re + ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) * ((s u - ρ)⁻¹).re := by
      have hsum_re : (∑ ρ ∈ Z, (zetaZeroOrder ρ : ℂ) / (s u - ρ)).re =
          ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) * ((s u - ρ)⁻¹).re := by
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
          sub_zero]
      rw [← hsum_re]; simp only [sub_re, add_re]; ring
    linarith
  have hint_term : ∀ ρ ∈ Z, IntervalIntegrable
      (fun u : ℝ ↦ (zetaZeroOrder ρ : ℝ) * ((s u - ρ)⁻¹).re) volume σ 2 := fun ρ hρ ↦ by
    have hne : ∀ u : ℝ, s u - ρ ≠ 0 := fun u h0 ↦
      hTne_im ρ hρ (sub_eq_zero.mp (by simpa [s] using congrArg Complex.im h0))
    exact (continuous_const.mul (Complex.continuous_re.comp
      (((Complex.continuous_ofReal.add continuous_const).sub
        continuous_const).inv₀ hne))).intervalIntegrable σ 2
  obtain ⟨hint_sum, hsum_int_eq⟩ := intervalIntegrable_and_integral_finset_sum Z hint_term
  have hint_mono := intervalIntegral.integral_mono_on hσ.2
    ((continuous_re_logDeriv_riemannZeta_horiz hT_pos.ne'
      (by simpa [abs_of_pos hT_pos] using hzero)).intervalIntegrable σ 2)
    (intervalIntegrable_const.add hint_sum) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sum,
    intervalIntegral.integral_const, smul_eq_mul, hsum_int_eq] at hint_mono
  have hconst_le :
      (2 - σ) * (C₂ * Real.log (T + 6) + 1 / 2) ≤ 3 * C₂ * Real.log (T + 6) + 3 / 2 := by
    have hlog_nn : 0 ≤ Real.log (T + 6) := Real.log_nonneg (by linarith)
    exact (mul_le_mul_of_nonneg_right (by linarith [hσ.1] : 2 - σ ≤ 3)
      (by positivity)).trans_eq (by ring)
  have hsum_le : (∑ ρ ∈ Z, ∫ u in σ..2, (zetaZeroOrder ρ : ℝ) * ((s u - ρ)⁻¹).re) ≤
      ∑ ρ ∈ stripZeroCover t₀, (zetaZeroOrder ρ : ℝ) * zeroLogKernel ρ.im T := by
    calc (∑ ρ ∈ Z, ∫ u in σ..2, (zetaZeroOrder ρ : ℝ) * ((s u - ρ)⁻¹).re)
        = ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) * ∫ u in σ..2, ((s u - ρ)⁻¹).re :=
          Finset.sum_congr rfl fun ρ _ ↦ intervalIntegral.integral_const_mul _ _
      _ ≤ ∑ ρ ∈ Z, (zetaZeroOrder ρ : ℝ) * zeroLogKernel ρ.im T :=
          Finset.sum_le_sum fun ρ hρ ↦ mul_le_mul_of_nonneg_left
            (integral_re_inv_sub_le_zeroLogKernel (mem_zetaZerosInClosedBall.mp hρ).1
              (hTne_im ρ hρ)) (Nat.cast_nonneg _)
      _ ≤ ∑ ρ ∈ stripZeroCover t₀, (zetaZeroOrder ρ : ℝ) * zeroLogKernel ρ.im T :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_stripZeroCover ht₀ hT)
            fun ρ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (zeroLogKernel_nonneg _ _)
  exact hint_mono.trans (add_le_add hconst_le hsum_le)

/-- Logarithmic ordinate selection for `riemannZeta`: there exists an absolute constant `A₀ > 0`
such that every unit interval `[t₀, t₀ + 1]` (`t₀ ≥ 2`) contains an ordinate `T` avoiding all zero
ordinates `|ρ.im|` of `riemannZeta` with `-A₀ * log T ≤ log ‖riemannZeta (σ ± T * I)‖` uniformly
for `σ ∈ [-1, 2]`. -/
theorem exists_ordinate_log_norm_riemannZeta_ge_neg_mul_log :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ t₀ : ℝ, 2 ≤ t₀ →
      ∃ T ∈ Set.Icc t₀ (t₀ + 1),
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T) ∧
        ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          -A₀ * Real.log T ≤ Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ∧
          -A₀ * Real.log T ≤ Real.log ‖riemannZeta ((σ : ℂ) - (T : ℂ) * Complex.I)‖ := by
  obtain ⟨C₁, hC₁, hcov_cnt⟩ := exists_sum_stripZeroCover_le
  obtain ⟨C₂, hC₂, hint_pf⟩ := exists_integral_re_logDeriv_le_of_good_height
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set A₀ : ℝ := 3 * (3 * C₂ + 30 * C₁) + (Real.log 4 + 5 / 2) / Real.log 2
  refine ⟨A₀, by positivity, fun t₀ ht₀ ↦ ?_⟩
  set S : Finset ℂ := stripZeroCover t₀
  set Bad : Finset ℝ := (zetaZerosInBox 0 (t₀ + 1)).image fun ρ ↦ |ρ.im|
  let Φ : ℝ → ℝ := fun T ↦ ∑ ρ ∈ S, (zetaZeroOrder ρ : ℝ) * zeroLogKernel ρ.im T
  obtain ⟨hΦ_int, hΦ_sum_eq⟩ := intervalIntegrable_and_integral_finset_sum S
    fun ρ _ ↦ (intervalIntegrable_zeroLogKernel ρ.im t₀ (t₀ + 1)).const_mul _
  have hΦ_avg : ∫ T in t₀..(t₀ + 1), Φ T ≤ 30 * C₁ * Real.log (t₀ + 6) := by
    calc ∫ T in t₀..(t₀ + 1), Φ T
        = ∑ ρ ∈ S, (zetaZeroOrder ρ : ℝ) * ∫ T in t₀..(t₀ + 1), zeroLogKernel ρ.im T := by
          rw [hΦ_sum_eq]
          exact Finset.sum_congr rfl fun ρ _ ↦ intervalIntegral.integral_const_mul _ _
      _ ≤ ∑ ρ ∈ S, (zetaZeroOrder ρ : ℝ) * 10 :=
          Finset.sum_le_sum fun ρ _ ↦ mul_le_mul_of_nonneg_left
            (integral_zeroLogKernel_unit_le ρ.im t₀) (Nat.cast_nonneg _)
      _ = 10 * ((∑ ρ ∈ S, zetaZeroOrder ρ : ℕ) : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]; push_cast; rfl
      _ ≤ 10 * (3 * C₁ * Real.log (t₀ + 6)) := by gcongr; exact hcov_cnt t₀ ht₀
      _ = 30 * C₁ * Real.log (t₀ + 6) := by ring
  obtain ⟨T, hT_mem, hT_not_bad, hΦT⟩ :=
    exists_mem_Icc_notMem_and_le_of_integral_le (Bad := Bad) hΦ_int hΦ_avg
  have hT_ge2 : 2 ≤ T := ht₀.trans hT_mem.1
  have hT_pos : 0 < T := by linarith
  have hzero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T := fun ρ hζ hEq ↦ by
    have him_ne : ρ.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hEq; linarith
    obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_riemannZeta_eq_zero_of_im_ne_zero hζ him_ne
    exact hT_not_bad (Finset.mem_image.mpr
      ⟨ρ, mem_zetaZerosInBox.mpr ⟨hζ, hre0.le, hre1.le, hEq ▸ hT_mem.2⟩, hEq⟩)
  refine ⟨T, hT_mem, hzero, fun σ hσ ↦ ?_⟩
  have hftc := log_norm_riemannZeta_two_sub_eq_integral_re_logDeriv hT_pos.ne'
    (by simpa [abs_of_pos hT_pos] using hzero) σ
  have hint_bd := hint_pf ht₀ hT_mem hzero hσ
  have hlog_two : -Real.log ‖riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Real.log 4 := by
    have h1 := Real.log_le_log (by norm_num)
      (one_fourth_le_norm_riemannZeta_of_two_le_re (s := (2 : ℂ) + (T : ℂ) * Complex.I) (by simp))
    rw [one_div, Real.log_inv] at h1; linarith
  have hΦT' : Φ T ≤ 30 * C₁ * Real.log (T + 6) + 1 := by
    have hlog_mono := Real.log_le_log (by positivity) (by linarith [hT_mem.1] : t₀ + 6 ≤ T + 6)
    dsimp only [Φ] at hΦT ⊢; nlinarith
  have hlogT6 : Real.log (T + 6) ≤ 3 * Real.log T := by
    have hcube : T + 6 ≤ T ^ 3 := by
      have hfactor : T ^ 3 - (T + 6) = (T - 2) * (T ^ 2 + 2 * T + 3) := by ring
      nlinarith [show 0 ≤ T ^ 2 + 2 * T + 3 by positivity]
    exact (Real.log_le_log (by positivity) hcube).trans_eq (by rw [Real.log_pow]; ring)
  have hconst_log : Real.log 4 + 5 / 2 ≤ ((Real.log 4 + 5 / 2) / Real.log 2) * Real.log T := by
    have hrat : (1 : ℝ) ≤ Real.log T / Real.log 2 :=
      (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hT_ge2)
    have hmul := mul_le_mul_of_nonneg_left hrat (by positivity : (0 : ℝ) ≤ Real.log 4 + 5 / 2)
    linarith [show (Real.log 4 + 5 / 2) * (Real.log T / Real.log 2) =
      ((Real.log 4 + 5 / 2) / Real.log 2) * Real.log T by ring]
  have hplus : -A₀ * Real.log T ≤ Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ := by
    dsimp only [Φ, S] at hΦT'; dsimp only [A₀]; nlinarith
  refine ⟨hplus, ?_⟩
  have hconj : (σ : ℂ) - (T : ℂ) * Complex.I =
      starRingEnd ℂ ((σ : ℂ) + (T : ℂ) * Complex.I) := by
    simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]; ring
  rw [hconj, riemannZeta_conj, Complex.norm_conj]; exact hplus

/-- Polynomial ordinate selection for `riemannZeta`: there exists an absolute exponent `A₀ > 0`
such that every unit interval `[t₀, t₀ + 1]` (`t₀ ≥ 2`) contains an ordinate `T` avoiding all zero
ordinates `|ρ.im|` of `riemannZeta` along which `‖riemannZeta (σ ± T * I)‖⁻¹ ≤ T ^ A₀` uniformly
for `σ ∈ [-1, 2]`. -/
theorem exists_ordinate_inv_norm_riemannZeta_le_rpow :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ t₀ : ℝ, 2 ≤ t₀ →
      ∃ T ∈ Set.Icc t₀ (t₀ + 1),
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T) ∧
        ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖⁻¹ ≤ T ^ A₀ ∧
          ‖riemannZeta ((σ : ℂ) - (T : ℂ) * Complex.I)‖⁻¹ ≤ T ^ A₀ := by
  obtain ⟨A₀, hA₀, hlog_ord⟩ := exists_ordinate_log_norm_riemannZeta_ge_neg_mul_log
  refine ⟨A₀, hA₀, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨T, hT_mem, hzero, hbd⟩ := hlog_ord t₀ ht₀
  have hT_pos : 0 < T := by linarith [hT_mem.1]
  refine ⟨T, hT_mem, hzero, fun σ hσ ↦ ?_⟩
  obtain ⟨hplus, hminus⟩ := hbd σ hσ
  obtain ⟨hne_p, hne_m⟩ := riemannZeta_horiz_ne_zero_of_forall_abs_im_ne hT_pos.le hzero σ
  have hexp {z : ℂ} (hz : z ≠ 0) (hl : -A₀ * Real.log T ≤ Real.log ‖z‖) : ‖z‖⁻¹ ≤ T ^ A₀ := by
    rw [← Real.exp_log (norm_pos_iff.mpr hz), ← Real.exp_neg, Real.rpow_def_of_pos hT_pos,
      mul_comm (Real.log T)]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hexp hne_p hplus, hexp hne_m hminus⟩

/-- Discrete ordinate sequence for `riemannZeta`: there exist `A₀ > 0` and `T : ℕ → ℝ` such that
for every integer `ν ≥ 2`, `T ν ∈ [ν, ν + 1]` avoids all zero ordinates `|ρ.im|` of `riemannZeta`
and satisfies `‖riemannZeta (σ ± T ν * I)‖⁻¹ ≤ (T ν) ^ A₀` uniformly for `σ ∈ [-1, 2]`. -/
theorem exists_ordinateSeq_inv_norm_riemannZeta_le_rpow :
    ∃ (A₀ : ℝ) (T : ℕ → ℝ), 0 < A₀ ∧ ∀ ν : ℕ, 2 ≤ ν →
      T ν ∈ Set.Icc (ν : ℝ) ((ν : ℝ) + 1) ∧ (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T ν) ∧
      ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        ‖riemannZeta ((σ : ℂ) + (T ν : ℂ) * Complex.I)‖⁻¹ ≤ (T ν) ^ A₀ ∧
        ‖riemannZeta ((σ : ℂ) - (T ν : ℂ) * Complex.I)‖⁻¹ ≤ (T ν) ^ A₀ := by
  classical
  obtain ⟨A₀, hA₀, hord⟩ := exists_ordinate_inv_norm_riemannZeta_le_rpow
  let T : ℕ → ℝ := fun ν ↦ if h : 2 ≤ ν then (hord (ν : ℝ) (by exact_mod_cast h)).choose else 0
  refine ⟨A₀, T, hA₀, fun ν hν ↦ ?_⟩
  rw [show T ν = (hord (ν : ℝ) (by exact_mod_cast hν)).choose by dsimp [T]; simp [hν]]
  exact (hord (ν : ℝ) (by exact_mod_cast hν)).choose_spec

/-- Discrete ordinate sequence for `riemannZeta` with divergence and horizontal nonvanishing:
there exist `A₀ > 0` and `T : ℕ → ℝ` tending to `+∞` such that for every `ν ≥ 2`,
`T ν ∈ [ν, ν + 1]`, `riemannZeta (σ ± T ν * I) ≠ 0` on `ℝ`, and
`‖riemannZeta (σ ± T ν * I)‖⁻¹ ≤ (T ν) ^ A₀` on `[-1, 2]`. -/
theorem exists_ordinateSeq_tendsto_inv_norm_riemannZeta_le_rpow :
    ∃ (A₀ : ℝ) (T : ℕ → ℝ), 0 < A₀ ∧ Filter.Tendsto T Filter.atTop Filter.atTop ∧
      ∀ ν : ℕ, 2 ≤ ν → T ν ∈ Set.Icc (ν : ℝ) ((ν : ℝ) + 1) ∧
        (∀ σ : ℝ, riemannZeta ((σ : ℂ) + (T ν : ℂ) * Complex.I) ≠ 0 ∧
          riemannZeta ((σ : ℂ) - (T ν : ℂ) * Complex.I) ≠ 0) ∧
        ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          ‖riemannZeta ((σ : ℂ) + (T ν : ℂ) * Complex.I)‖⁻¹ ≤ (T ν) ^ A₀ ∧
          ‖riemannZeta ((σ : ℂ) - (T ν : ℂ) * Complex.I)‖⁻¹ ≤ (T ν) ^ A₀ := by
  classical
  obtain ⟨A₀, T₀, hA₀, hspec⟩ := exists_ordinateSeq_inv_norm_riemannZeta_le_rpow
  let T : ℕ → ℝ := fun ν ↦ if 2 ≤ ν then T₀ ν else (ν : ℝ)
  have hT_ge : ∀ ν : ℕ, (ν : ℝ) ≤ T ν := fun ν ↦ by
    dsimp only [T]; split_ifs with h; · exact (hspec ν h).1.1
    exact le_rfl
  refine ⟨A₀, T, hA₀, tendsto_atTop_mono hT_ge tendsto_natCast_atTop_atTop, fun ν hν ↦ ?_⟩
  obtain ⟨hmem, hzero, hbd⟩ := hspec ν hν
  rw [show T ν = T₀ ν by dsimp [T]; simp [hν]]
  exact ⟨hmem, riemannZeta_horiz_ne_zero_of_forall_abs_im_ne
    ((Nat.cast_nonneg ν).trans hmem.1) hzero, hbd⟩

end RiemannZeta
