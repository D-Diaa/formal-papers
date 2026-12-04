module

public import PaperLib.Dynamics.NonautonomousDichotomy.ScalarBohlSpectrum

import PaperLib.Dynamics.NonautonomousDichotomy.ScalarCoppelAdmissibility
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Benchmark Spectra, Bohl–Lyapunov Separation, and Admissibility Sharpness

This module collects concrete spectral computations, the Bohl–Lyapunov separation example
`cos (sqrt (1 + t))`, nonexistence of bounded forced solutions without exponential dichotomy,
and the sharpness result for Coppel admissibility on `[0, ∞)`, formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Constant and `2π`-periodic trigonometric scalar spectra
   (`PaperLib.Dynamics.Nonautonomous.scalarDichotomySpectrum_const`,
   `PaperLib.Dynamics.Nonautonomous.scalarDichotomySpectrum_add_sin`).
2. `PaperLib.Dynamics.Nonautonomous.bohl_lyapunov_separation_cos_sqrt`: for
   `f(t) = cos (sqrt (1 + t))`, the upper and lower Lyapunov exponents both vanish
   (`χ⁻(f) = χ⁺(f) = 0`), while the Bohl exponents satisfy `β⁻(f) = -1 < 0 < 1 = β⁺(f)`,
   yielding `scalarDichotomySpectrum f = [-1, 1]` and failure of half-line exponential dichotomy
   at `0`.
3. `PaperLib.Dynamics.Nonautonomous.not_exists_bounded_sol_cos_sqrt_one`:
   `z'(t) = cos (sqrt (1 + t)) z(t) + 1` admits no bounded solution on `[0, ∞)`.
4. `PaperLib.Dynamics.Nonautonomous.sharpness_coppel_liminf_zero`: `f ≡ 0` with
   `v(t) = (1 + t)⁻¹ ^ 2` satisfies `liminf_{t → ∞} |v(t)| = 0` and has every solution bounded
   while `scalarDichotomySpectrum 0 = {0}`.

## Main results

- `PaperLib.Dynamics.Nonautonomous.scalarDichotomySpectrum_const`
- `PaperLib.Dynamics.Nonautonomous.scalarDichotomySpectrum_add_sin`
- `PaperLib.Dynamics.Nonautonomous.bohl_lyapunov_separation_cos_sqrt`
- `PaperLib.Dynamics.Nonautonomous.not_exists_bounded_sol_cos_sqrt_one`
- `PaperLib.Dynamics.Nonautonomous.sharpness_coppel_liminf_zero`

## References

- P. Bohl, *Über Differentialungleichungen*, J. Reine Angew. Math. **144** (1914), 284–313,
  doi:10.1515/crll.1914.144.284.
- W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Mathematics **629**,
  Springer, Berlin, 1978, doi:10.1007/BFb0067780.
- Ju. L. Daleckiĭ and M. G. Kreĭn, *Stability of Solutions of Differential Equations in Banach
  Space*, Translations of Mathematical Monographs **43**, AMS, 2002, doi:10.1090/mmono/043.
- S. Siegmund, *Dichotomy Spectrum for Nonautonomous Differential Equations*, J. Dynam.
  Differential Equations **14** (2002), 243–258, doi:10.1023/A:1012919512399.
- L. Barreira and C. Valls, *Stability of Nonautonomous Differential Equations*, Lecture Notes
  in Mathematics **1926**, Springer, Berlin, 2007, doi:10.1007/978-3-540-74775-8.
- P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*, Mathematical Surveys and
  Monographs **176**, AMS, 2011, doi:10.1090/surv/176.
-/

public section

open Dynamics Filter Function MeasureTheory Set
open scoped Topology intervalIntegral

namespace PaperLib.Dynamics.Nonautonomous

/-- The scalar dichotomy spectrum of a constant coefficient `f(t) = c` is the singleton `{c}`. -/
theorem scalarDichotomySpectrum_const (c : ℝ) :
    scalarDichotomySpectrum (fun _ ↦ c) = {c} := by
  rw [scalarDichotomySpectrum_eq_Icc ⟨|c|, fun _ _ ↦ le_rfl⟩, bohlLower_const, bohlUpper_const,
    Icc_self]

/-- For the `2π`-periodic rate `f(t) = c + sin t`, both Bohl and Lyapunov exponents equal `c` and
its scalar dichotomy spectrum is `{c}`. -/
theorem scalarDichotomySpectrum_add_sin (c : ℝ) :
    let f : ℝ → ℝ := fun t ↦ c + Real.sin t
    bohlUpper f = c ∧ bohlLower f = c ∧ lyapunovUpper f = c ∧ lyapunovLower f = c ∧
      scalarDichotomySpectrum f = {c} := by
  intro f
  have hω : (0 : ℝ) < 2 * Real.pi := by positivity
  have hf_cont : Continuous f := continuous_const.add Real.continuous_sin
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by simp [f, Real.sin_add_two_pi]
  have havg : ODE.periodicAverage (2 * Real.pi) f = c := by
    have hF : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ c * t - Real.cos t) (f x) x := fun x _ ↦ by
      refine (((hasDerivAt_id x).const_mul c).sub (Real.hasDerivAt_cos x)).congr_deriv ?_
      simp [f]
    rw [ODE.periodicAverage_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf_cont.intervalIntegrable 0 _)]
    simp only [Real.cos_two_pi, Real.cos_zero, mul_zero]
    field_simp [Real.pi_ne_zero]; ring
  have hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M := ⟨|c| + 1, fun t _ ↦
    (abs_add_le c (Real.sin t)).trans (add_le_add_right (Real.abs_sin_le_one t) |c|)⟩
  refine ⟨(bohlUpper_periodic hω hf_cont hf_per).trans havg,
    (bohlLower_periodic hω hf_cont hf_per).trans havg,
    (lyapunovUpper_periodic hω hf_cont hf_per).trans havg,
    (lyapunovLower_periodic hω hf_cont hf_per).trans havg, ?_⟩
  rw [scalarDichotomySpectrum_eq_Icc hf_bdd, bohlLower_periodic hω hf_cont hf_per,
    bohlUpper_periodic hω hf_cont hf_per, havg, Icc_self]

private lemma cos_sqrt_timeAverage_abs_sub_le {θ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hθ : 2 * Real.pi * (k : ℝ) ^ 2 ≤ θ) :
    let f : ℝ → ℝ := fun t ↦ Real.cos (Real.sqrt (1 + t))
    let s : ℝ := θ ^ 2 - 1
    let t : ℝ := s + (k : ℝ)
    0 ≤ s ∧ t - s = (k : ℝ) ∧ |timeAverage f s t - Real.cos θ| ≤ 1 / (4 * Real.pi * (k : ℝ)) := by
  intro f s t
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hθ1 : 1 ≤ θ := by nlinarith
  have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
  have hts : t - s = (k : ℝ) := by dsimp [t]; ring
  have hf_cont : ContinuousOn f (Ici 0) :=
    (Real.continuous_cos.comp
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousOn
  have hsub_bd : ∀ r ∈ Icc s t, |f r - Real.cos θ| ≤ 1 / (4 * Real.pi * (k : ℝ)) := fun r hr ↦ by
    have hr1 : 0 ≤ 1 + r := by linarith [hr.1, hs0]
    have hsqrt_s : Real.sqrt (1 + s) = θ := by
      rw [show 1 + s = θ ^ 2 by dsimp [s]; ring, Real.sqrt_sq (by positivity)]
    have hsum_pos : 0 < Real.sqrt (1 + r) + θ := by positivity
    have hsq : (Real.sqrt (1 + r) - θ) * (Real.sqrt (1 + r) + θ) = r - s := by
      have hs_id : 1 + s = θ ^ 2 := by dsimp [s]; ring
      nlinarith [Real.sq_sqrt hr1, hs_id]
    have hnn : 0 ≤ Real.sqrt (1 + r) - θ := by
      rw [← hsqrt_s]; exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [hr.1]))
    have hsqrt_le : |Real.sqrt (1 + r) - θ| ≤ 1 / (4 * Real.pi * (k : ℝ)) := by
      rw [abs_of_nonneg hnn]
      calc Real.sqrt (1 + r) - θ
          = (r - s) / (Real.sqrt (1 + r) + θ) := (eq_div_iff hsum_pos.ne').mpr hsq
        _ ≤ (k : ℝ) / (2 * θ) := by
            have hden : 2 * θ ≤ Real.sqrt (1 + r) + θ := by
              linarith [Real.sqrt_le_sqrt (by linarith [hr.1] : 1 + s ≤ 1 + r), hsqrt_s]
            exact div_le_div₀ (by positivity) (by linarith [hr.2, hts]) (by positivity) hden
        _ ≤ (k : ℝ) / (4 * Real.pi * (k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)
        _ = 1 / (4 * Real.pi * (k : ℝ)) := by field_simp [Real.pi_ne_zero, hk_pos.ne']
    exact (Real.abs_cos_sub_cos_le (Real.sqrt (1 + r)) θ).trans hsqrt_le
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hst_ne : s ≠ t := by dsimp [t]; linarith
  have havg_eq : timeAverage f s t - Real.cos θ = timeAverage (fun r ↦ f r - Real.cos θ) s t :=
    (timeAverage_sub_const hf_cont (Real.cos θ) hs0 ht0 hst_ne).symm
  refine ⟨hs0, hts, ?_⟩
  rw [havg_eq]
  have hnorm : |∫ r in s..t, (f r - Real.cos θ)| ≤ (1 / (4 * Real.pi * (k : ℝ))) * |t - s| := by
    calc |∫ r in s..t, (f r - Real.cos θ)|
        = ‖∫ r in s..t, (f r - Real.cos θ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ (1 / (4 * Real.pi * (k : ℝ))) * |t - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
            rw [uIoc_of_le (by linarith [hts])] at hr
            simpa only [Real.norm_eq_abs] using hsub_bd r (Ioc_subset_Icc_self hr)
  rw [timeAverage_apply, abs_mul, abs_inv, abs_of_pos (by linarith [hts] : 0 < t - s), hts]
  calc (k : ℝ)⁻¹ * |∫ r in s..t, (f r - Real.cos θ)|
      ≤ (k : ℝ)⁻¹ * ((1 / (4 * Real.pi * (k : ℝ))) * (k : ℝ)) := by
        rw [hts, abs_of_pos hk_pos] at hnorm
        exact mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 1 / (4 * Real.pi * (k : ℝ)) := by field_simp [hk_pos.ne']

/-- **Bohl–Lyapunov separation witness**: for `f(t) = cos (sqrt (1 + t))`, the upper and lower
Lyapunov exponents vanish (`χ⁻(f) = χ⁺(f) = 0`), whereas the Bohl exponents satisfy
`β⁻(f) = -1 < 0 < 1 = β⁺(f)`, so `scalarDichotomySpectrum f = [-1, 1]` and `x' = f(t) x` has no
half-line exponential dichotomy at `0`. -/
theorem bohl_lyapunov_separation_cos_sqrt :
    let f : ℝ → ℝ := fun t ↦ Real.cos (Real.sqrt (1 + t))
    lyapunovLower f = 0 ∧ lyapunovUpper f = 0 ∧
      bohlLower f = -1 ∧ bohlUpper f = 1 ∧
      scalarDichotomySpectrum f = Icc (-1) 1 ∧ ¬ HasScalarExpDichotomy f 0 := by
  intro f
  have hf_cont : ContinuousOn f (Ici 0) :=
    (Real.continuous_cos.comp
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousOn
  have hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M := ⟨1, fun t _ ↦ Real.abs_cos_le_one _⟩
  let G : ℝ → ℝ := fun t ↦
    2 * Real.sqrt (1 + t) * Real.sin (Real.sqrt (1 + t)) + 2 * Real.cos (Real.sqrt (1 + t))
  have hG_deriv : ∀ r ≥ (0 : ℝ), HasDerivAt G (f r) r := fun r hr ↦ by
    have hr_pos : 0 < 1 + r := by linarith
    have hs_pos : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.mpr hr_pos
    have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 + t)) (1 / (2 * Real.sqrt (1 + r))) r := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sqrt hr_pos.ne').comp r ((hasDerivAt_id r).const_add 1)
    have hsin : HasDerivAt (fun t ↦ Real.sin (Real.sqrt (1 + t)))
        (Real.cos (Real.sqrt (1 + r)) * (1 / (2 * Real.sqrt (1 + r)))) r :=
      (Real.hasDerivAt_sin _).comp r hsqrt
    have hcos : HasDerivAt (fun t ↦ Real.cos (Real.sqrt (1 + t)))
        (-Real.sin (Real.sqrt (1 + r)) * (1 / (2 * Real.sqrt (1 + r)))) r :=
      (Real.hasDerivAt_cos _).comp r hsqrt
    have h1 : HasDerivAt (fun t ↦ 2 * Real.sqrt (1 + t) * Real.sin (Real.sqrt (1 + t)))
        ((2 * (1 / (2 * Real.sqrt (1 + r)))) * Real.sin (Real.sqrt (1 + r)) +
          2 * Real.sqrt (1 + r) *
            (Real.cos (Real.sqrt (1 + r)) * (1 / (2 * Real.sqrt (1 + r))))) r :=
      (hsqrt.const_mul 2).mul hsin
    refine (h1.add (hcos.const_mul 2)).congr_deriv ?_
    field_simp [hs_pos.ne']; ring
  have hlim_zero : Tendsto (fun t : ℝ ↦ timeAverage f 0 t) atTop (𝓝 0) := by
    have hbd : ∀ᶠ t : ℝ in atTop, |timeAverage f 0 t| ≤ 2 * Real.sqrt (2 / t) + 6 / t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hint : ∫ r in (0 : ℝ)..t, f r = G t - G 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r hr ↦ hG_deriv r (by rw [uIcc_of_le ht_pos.le] at hr; exact hr.1))
          (hf_cont.mono
            (by rw [uIcc_of_le ht_pos.le]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hG0 : |G 0| ≤ 4 := by
        simp only [G, add_zero, Real.sqrt_one, mul_one]
        calc |2 * Real.sin 1 + 2 * Real.cos 1|
            ≤ |2 * Real.sin 1| + |2 * Real.cos 1| := abs_add_le _ _
          _ ≤ 2 * 1 + 2 * 1 := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
              gcongr <;> [exact Real.abs_sin_le_one 1; exact Real.abs_cos_le_one 1]
          _ = 4 := by norm_num
      have hGt : |G t| ≤ 2 * Real.sqrt (1 + t) + 2 := by
        calc |G t| ≤ |2 * Real.sqrt (1 + t) * Real.sin (Real.sqrt (1 + t))| +
              |2 * Real.cos (Real.sqrt (1 + t))| := abs_add_le _ _
          _ ≤ 2 * Real.sqrt (1 + t) * 1 + 2 * 1 := by
              have hcos : |2 * Real.cos (Real.sqrt (1 + t))| =
                  2 * |Real.cos (Real.sqrt (1 + t))| := by
                rw [abs_mul, abs_of_pos zero_lt_two]
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two,
                abs_of_nonneg (Real.sqrt_nonneg _), hcos]
              gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
          _ = 2 * Real.sqrt (1 + t) + 2 := by ring
      have hsqrt_le : Real.sqrt (1 + t) / t ≤ Real.sqrt (2 / t) := by
        calc Real.sqrt (1 + t) / t
            = Real.sqrt ((1 + t) / t ^ 2) := by
              rw [Real.sqrt_div (by linarith), Real.sqrt_sq ht_pos.le]
          _ ≤ Real.sqrt (2 / t) := by
              refine Real.sqrt_le_sqrt ?_
              rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) ht_pos]
              nlinarith
      rw [timeAverage_apply, sub_zero, hint, abs_mul, abs_inv, abs_of_pos ht_pos]
      calc t⁻¹ * |G t - G 0| ≤ t⁻¹ * (2 * Real.sqrt (1 + t) + 6) :=
            mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (by positivity)
        _ = 2 * (Real.sqrt (1 + t) / t) + 6 / t := by ring
        _ ≤ 2 * Real.sqrt (2 / t) + 6 / t := by linarith
    have hdiv2 : Tendsto (fun t : ℝ ↦ 2 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsqrt_lim : Tendsto (fun t : ℝ ↦ Real.sqrt (2 / t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hdiv2
    have htop_lim : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt (2 / t) + 6 / t) atTop (𝓝 0) := by
      simpa using (hsqrt_lim.const_mul 2).add (tendsto_const_nhds.div_atTop tendsto_id)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hbd.mono fun t ht ↦ by simpa only [Real.norm_eq_abs] using ht) htop_lim)
  have hbohl_ub : bohlUpper f = 1 := by
    refine le_antisymm
      (limsup_le_of_le (isCoboundedUnder_le_timeAverage_bohlFilter hf_bdd)
        (eventually_bohlFilter_iff.mpr ⟨0, fun s t hs hst ↦
          (abs_le.mp (timeAverage_abs_le (fun r _ ↦ Real.abs_cos_le_one _) hs
            (by linarith))).2⟩))
      ((le_limsup_iff' (isCoboundedUnder_le_timeAverage_bohlFilter hf_bdd)
        (isBoundedUnder_le_timeAverage_bohlFilter hf_bdd)).mpr fun y hy ↦ ?_)
    rw [frequently_bohlFilter_iff]
    intro T
    have : 0 < 1 - y := sub_pos.mpr hy
    obtain ⟨k, hk⟩ := exists_nat_gt (max (max T 1) (1 / (4 * Real.pi * (1 - y))))
    have hk_ge : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := (le_max_right T 1).trans_lt ((le_max_left _ _).trans_lt hk)
      exact_mod_cast this.le
    have hkT : T ≤ (k : ℝ) := ((le_max_left T 1).trans (le_max_left _ _)).trans hk.le
    have hk_eps : 1 / (4 * Real.pi * (k : ℝ)) ≤ 1 - y := by
      have hk_gt : 1 / (4 * Real.pi * (1 - y)) < (k : ℝ) := (le_max_right _ _).trans_lt hk
      rw [div_lt_iff₀ (by positivity)] at hk_gt
      rw [div_le_iff₀ (by positivity)]
      linarith
    let θ : ℝ := 2 * Real.pi * (k : ℝ) ^ 2
    let s : ℝ := θ ^ 2 - 1
    let t : ℝ := s + (k : ℝ)
    obtain ⟨hs0, hts, hclose⟩ := cos_sqrt_timeAverage_abs_sub_le hk_ge (le_refl θ)
    have hcos : Real.cos θ = 1 := by
      have hθ_eq : θ = ↑(k ^ 2) * (2 * Real.pi) := by dsimp [θ]; push_cast; ring
      rw [hθ_eq, Real.cos_nat_mul_two_pi]
    rw [hcos] at hclose
    exact ⟨s, t, hs0, by linarith [hts, hkT], by linarith [(abs_le.mp hclose).1]⟩
  have hbohl_lb : bohlLower f = -1 := by
    refine le_antisymm
      ((liminf_le_iff' (isCoboundedUnder_ge_timeAverage_bohlFilter hf_bdd)
        (isBoundedUnder_ge_timeAverage_bohlFilter hf_bdd)).mpr fun y hy ↦ ?_)
      (le_liminf_of_le (isCoboundedUnder_ge_timeAverage_bohlFilter hf_bdd)
        (eventually_bohlFilter_iff.mpr ⟨0, fun s t hs hst ↦
          (abs_le.mp (timeAverage_abs_le (fun r _ ↦ Real.abs_cos_le_one _) hs
            (by linarith))).1⟩))
    rw [frequently_bohlFilter_iff]
    intro T
    have : 0 < y + 1 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (max (max T 1) (1 / (4 * Real.pi * (y + 1))))
    have hk_ge : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := (le_max_right T 1).trans_lt ((le_max_left _ _).trans_lt hk)
      exact_mod_cast this.le
    have hkT : T ≤ (k : ℝ) := ((le_max_left T 1).trans (le_max_left _ _)).trans hk.le
    have hk_eps : 1 / (4 * Real.pi * (k : ℝ)) ≤ y + 1 := by
      have hk_gt : 1 / (4 * Real.pi * (y + 1)) < (k : ℝ) := (le_max_right _ _).trans_lt hk
      rw [div_lt_iff₀ (by positivity)] at hk_gt
      rw [div_le_iff₀ (by positivity)]
      linarith
    let θ : ℝ := (2 * (k : ℝ) ^ 2 + 1) * Real.pi
    let s : ℝ := θ ^ 2 - 1
    let t : ℝ := s + (k : ℝ)
    have hθ_ge : 2 * Real.pi * (k : ℝ) ^ 2 ≤ θ := by
      dsimp [θ]; have := Real.pi_pos; nlinarith
    obtain ⟨hs0, hts, hclose⟩ := cos_sqrt_timeAverage_abs_sub_le hk_ge hθ_ge
    have hcos : Real.cos θ = -1 := by
      have hθ_eq : θ = Real.pi + ↑(k ^ 2) * (2 * Real.pi) := by
        dsimp [θ]; push_cast; ring
      rw [hθ_eq, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    rw [hcos] at hclose
    exact ⟨s, t, hs0, by linarith [hts, hkT], by linarith [(abs_le.mp hclose).2]⟩
  have hspec : scalarDichotomySpectrum f = Icc (-1) 1 := by
    rw [scalarDichotomySpectrum_eq_Icc hf_bdd, hbohl_lb, hbohl_ub]
  refine ⟨hlim_zero.liminf_eq, hlim_zero.limsup_eq, hbohl_lb, hbohl_ub, hspec, ?_⟩
  rw [hasScalarExpDichotomy_zero_iff hf_bdd, hbohl_lb, hbohl_ub]
  norm_num

/-- **Nonexistence of bounded solutions for `x' = cos(√(1+t)) x + 1`**: by
`PaperLib.Dynamics.Nonautonomous.bohl_lyapunov_separation_cos_sqrt` and Coppel admissibility, the
forced equation `z'(t) = cos(√(1 + t)) z(t) + 1` admits no bounded solution on `[0, ∞)`. -/
theorem not_exists_bounded_sol_cos_sqrt_one :
    ¬ ∃ z : ℝ → ℝ,
      (∀ t ∈ Ici 0, HasDerivWithinAt z (Real.cos (Real.sqrt (1 + t)) * z t + 1) (Ici 0) t) ∧
      (∃ Bz : ℝ, ∀ t ≥ 0, |z t| ≤ Bz) := by
  let f : ℝ → ℝ := fun t ↦ Real.cos (Real.sqrt (1 + t))
  have hf_cont : ContinuousOn f (Ici 0) :=
    (Real.continuous_cos.comp
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousOn
  have hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M := ⟨1, fun t _ ↦ Real.abs_cos_le_one _⟩
  have hnodic : ¬ HasScalarExpDichotomy f 0 :=
    bohl_lyapunov_separation_cos_sqrt.2.2.2.2.2
  rwa [hasScalarExpDichotomy_zero_iff_bounded_one hf_cont hf_bdd] at hnodic

/-- **Sharpness of `0 < liminf_{t → ∞} |v(t)|`**: for `f ≡ 0` and `v(t) = (1 + t)⁻¹ ^ 2`,
`v` is continuous, bounded, and strictly positive on `[0, ∞)` with `liminf_{t → ∞} |v(t)| = 0`,
every solution of `x' = 0 * x + v(t)` on `[0, ∞)` is bounded, yet `x' = 0` has dichotomy
spectrum `{0}` and no half-line exponential dichotomy at `0`. -/
theorem sharpness_coppel_liminf_zero :
    let f : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun t ↦ (1 + t)⁻¹ ^ 2
    ContinuousOn f (Ici 0) ∧ (∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) ∧
      ContinuousOn v (Ici 0) ∧ (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) ∧
      (∀ t ≥ 0, 0 < v t) ∧ Filter.liminf (fun t ↦ |v t|) Filter.atTop = 0 ∧
      (∀ x : ℝ → ℝ, (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) →
        ∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx) ∧
      scalarDichotomySpectrum f = {0} ∧ ¬ HasScalarExpDichotomy f 0 := by
  intro f v
  have hf_cont : ContinuousOn f (Ici 0) := continuousOn_const
  have hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M := ⟨0, fun _ _ ↦ by simp [f]⟩
  have hv_cont : ContinuousOn v (Ici 0) := by
    have hadd : ContinuousOn (fun t : ℝ ↦ 1 + t) (Ici 0) :=
      (continuous_const.add continuous_id).continuousOn
    have h1 : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ici 0) :=
      hadd.inv₀ fun t ht ↦ by
        have ht0 : 0 ≤ t := ht
        linarith
    exact h1.pow 2
  have hv_pos : ∀ t ≥ 0, 0 < v t := fun t ht ↦
    pow_pos (inv_pos.mpr (by linarith)) 2
  have hv_bdd : ∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv := by
    refine ⟨1, fun t ht ↦ ?_⟩
    rw [abs_of_pos (hv_pos t ht)]
    dsimp [v]
    have h1 : 1 ≤ 1 + t := by linarith
    have hinv : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 + t)]
  have hv_lim : Tendsto (fun t : ℝ ↦ |v t|) Filter.atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ 1 + t) Filter.atTop Filter.atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have hinv : Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlin
    have hpow : Tendsto v Filter.atTop (𝓝 0) := by
      simpa only [v, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hinv.pow 2
    exact (tendsto_congr' (Eventually.of_forall fun t ↦ by
      dsimp [v]; exact (abs_of_nonneg (sq_nonneg ((1 + t)⁻¹))).symm)).mp hpow
  have hsol_bdd : ∀ x : ℝ → ℝ,
      (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) →
      ∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx := by
    intro x hx
    refine ⟨|x 0| + 1, fun t ht ↦ ?_⟩
    have heq := eq_inhomogSol_of_hasDerivWithinAt hf_cont hv_cont hx t 0 ht le_rfl
    rw [inhomogSol_apply] at heq
    have hprop : scalarPropagator f t 0 = 1 := by simp [f]
    have hint_eq : ∫ r in (0 : ℝ)..t, scalarPropagator f t r * v r = ∫ r in (0 : ℝ)..t, v r :=
      intervalIntegral.integral_congr fun r _ ↦ by simp [f]
    rw [hprop, one_mul, hint_eq] at heq
    have hF : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt (fun u ↦ -(1 + u)⁻¹) (v r) r := fun r hr ↦ by
      have hr0 : 0 ≤ r := (uIcc_of_le ht ▸ hr).1
      have hne : 1 + r ≠ 0 := by linarith
      have hd := (((hasDerivAt_id r).const_add 1).inv hne).neg
      refine hd.congr_deriv ?_
      dsimp [v]
      field_simp [hne]
    have hint_val : ∫ r in (0 : ℝ)..t, v r = 1 - (1 + t)⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((hv_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)]
      ring_nf
    rw [heq, hint_val]
    have hinv_le : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hinv_nn : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
    calc |x 0 + (1 - (1 + t)⁻¹)|
        ≤ |x 0| + |1 - (1 + t)⁻¹| := abs_add_le _ _
      _ = |x 0| + (1 - (1 + t)⁻¹) := by
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (1 + t)⁻¹)]
      _ ≤ |x 0| + 1 := by linarith
  have hspec : scalarDichotomySpectrum f = {0} := scalarDichotomySpectrum_const 0
  have hnodic : ¬ HasScalarExpDichotomy f 0 := by
    rw [← mem_scalarDichotomySpectrum_iff, hspec, mem_singleton_iff]
  exact ⟨hf_cont, hf_bdd, hv_cont, hv_bdd, hv_pos, hv_lim.liminf_eq, hsol_bdd, hspec, hnodic⟩

end PaperLib.Dynamics.Nonautonomous
