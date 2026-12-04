module

public import PaperLib.Analysis.DyadicTurbulence.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.DyadicTurbulence.InvariantDampingRegion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Barbato–Morandin–Romito Instantaneous Smoothness Theorem

This module proves the Barbato–Morandin–Romito instantaneous smoothness theorem
(Barbato–Morandin–Romito 2011, *Nonlinearity* 24, 3083–3097, Theorem 1.1) from standard Lean axioms:
for the unforced octave dyadic shell system ($\lambda = 2$, $2 < \beta \le \frac{5}{2}$) with
nonnegative initial data $\{a_{n+1}\} \in \ell^2$, there exists a global nonnegative Leray–Hopf
trajectory $u$ satisfying super-polynomial rapid decay $u_{n+1}(t) = O(2^{-\gamma(n + 1)})$ as
$n \to \infty$ for every $\gamma \in \mathbb{R}$ and every positive time $t > 0$, together with
uniform fixed-horizon envelopes and instantaneous $H^s$ Sobolev summability for all $s \in
\mathbb{R}$.

The proof combines the supercritical invariant-region trajectory
`DyadicModel.exists_bmr_supercritical_lerayHopfSolution` from
`PaperLib.Analysis.DyadicTurbulence.InvariantDampingRegion` with an iterated Duhamel
integrating-factor bootstrap (`DyadicModel.dyadic_positivity_formula`) advancing the exponential
decay rate by $+\frac{1}{240}$ across arbitrarily fine time partitions of $[t / 2, t]$.

## Main declarations

* `DyadicModel.barbatoMorandinRomito_exists_smooth_lerayHopfSolution`
* `DyadicModel.barbatoMorandinRomito_exists_smooth_on`
* `DyadicModel.barbatoMorandinRomito_summable_sobolev`
-/

public section

namespace DyadicModel

open Filter MeasureTheory Set

private lemma exp_integral_upper_bound {c t_a r : ℝ} (hc_pos : 0 < c) (htar : t_a ≤ r) :
    (∫ s in t_a..r, Real.exp (c * (s - r))) ≤ c⁻¹ := by
  let G : ℝ → ℝ := fun s ↦ c⁻¹ * Real.exp (c * (s - r))
  have hG_cont : ContinuousOn G (Icc t_a r) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hG_deriv : ∀ s ∈ Ioo t_a r, HasDerivAt G (Real.exp (c * (s - r))) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x ↦ c * (x - r)) (c * 1) s :=
      ((hasDerivAt_id s).sub_const r).const_mul c
    have hd2 : HasDerivAt G (c⁻¹ * (Real.exp (c * (s - r)) * (c * 1))) s :=
      hd1.exp.const_mul c⁻¹
    have hsimp : c⁻¹ * (Real.exp (c * (s - r)) * (c * 1)) = Real.exp (c * (s - r)) := by
      field_simp [ne_of_gt hc_pos]
    rwa [hsimp] at hd2
  have h_int_exp : IntervalIntegrable (fun s ↦ Real.exp (c * (s - r))) volume t_a r :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.intervalIntegrable t_a r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htar hG_cont hG_deriv h_int_exp]
  have hGr : G r = c⁻¹ := by simp [G]
  have hGa : 0 ≤ G t_a := mul_nonneg (inv_nonneg.2 (le_of_lt hc_pos)) (le_of_lt (Real.exp_pos _))
  linarith

private lemma duhamel_bootstrap_step {beta T t_a t_b μ C : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : IsDyadicSolution 2 beta T a (fun _ _ ↦ 0) u)
    (hunn : ∀ k : ℕ, ∀ s ∈ Icc 0 T, 0 ≤ u k s)
    (hta0 : 0 ≤ t_a) (htab : t_a < t_b) (htbT : t_b ≤ T)
    (hμ : beta - 2 + 1 / 240 ≤ μ) (hC : 0 < C)
    (hbd : ∀ s ∈ Icc t_a T, ∀ n : ℕ,
      u (n + 1) s ≤ C * (2 : ℝ) ^ (-μ * ((n + 1 : ℕ) : ℝ))) :
    ∀ r ∈ Icc t_b T, ∀ n : ℕ,
      u (n + 1) r ≤
        (C / (t_b - t_a) + C ^ 2 * (2 : ℝ) ^ (2 * μ)) *
          (2 : ℝ) ^ (-(μ + 1 / 240) * ((n + 1 : ℕ) : ℝ)) := by
  intro r hr n
  have htar : t_a ≤ r := le_trans (le_of_lt htab) hr.1
  have hta_mem : t_a ∈ Icc 0 T := ⟨hta0, le_trans (le_of_lt htab) htbT⟩
  have hr_mem : r ∈ Icc t_a T := ⟨htar, hr.2⟩
  rw [dyadic_positivity_formula hu n (fun _ _ ↦ rfl) hta_mem hr_mem]
  set c : ℝ := (2 : ℝ) ^ (2 * ((n + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  set p : ℝ → ℝ := fun σ ↦ c + (2 : ℝ) ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 2) σ
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (hu.continuousOn (n + 2)))
  have hp_ge : ∀ σ ∈ Icc 0 T, c ≤ p σ := fun σ hσ ↦ by
    dsimp only [p]
    linarith [mul_nonneg (Real.rpow_nonneg zero_le_two (beta * ((n + 2 : ℕ) : ℝ)))
      (hunn (n + 2) σ hσ)]
  have hp_int_tar : IntervalIntegrable p volume t_a r :=
    (hp_cont.mono (Icc_subset_Icc hta0 hr.2)).intervalIntegrable_of_Icc htar
  have h_first : u (n + 1) t_a * Real.exp (-∫ σ in t_a..r, p σ) ≤
      (C / (t_b - t_a)) * (2 : ℝ) ^ (-(μ + 1 / 240) * ((n + 1 : ℕ) : ℝ)) := by
    have hp_low : (t_b - t_a) * c ≤ ∫ σ in t_a..r, p σ := by
      have h1 : (t_b - t_a) * c ≤ (r - t_a) * c :=
        mul_le_mul_of_nonneg_right (by linarith [hr.1]) (le_of_lt hc_pos)
      have hconst : (∫ _ in t_a..r, c ∂volume) = (r - t_a) * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have h2 : (r - t_a) * c ≤ ∫ σ in t_a..r, p σ := by
        rw [← hconst]
        exact intervalIntegral.integral_mono_on htar intervalIntegrable_const hp_int_tar
          fun σ hσ ↦ hp_ge σ ⟨le_trans hta0 hσ.1, le_trans hσ.2 hr.2⟩
      exact le_trans h1 h2
    have hΔ_pos : 0 < t_b - t_a := sub_pos.2 htab
    have hx_pos : 0 < (t_b - t_a) * c := mul_pos hΔ_pos hc_pos
    have hexp_ge_x : (t_b - t_a) * c ≤ Real.exp ((t_b - t_a) * c) :=
      le_trans (by linarith) (Real.add_one_le_exp ((t_b - t_a) * c))
    have hexp_le_inv : Real.exp (-∫ σ in t_a..r, p σ) ≤ (t_b - t_a)⁻¹ * c⁻¹ := by
      have h1 : Real.exp (-∫ σ in t_a..r, p σ) ≤ Real.exp (-((t_b - t_a) * c)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_neg ((t_b - t_a) * c)] at h1
      have h2 : (Real.exp ((t_b - t_a) * c))⁻¹ ≤ ((t_b - t_a) * c)⁻¹ :=
        inv_anti₀ hx_pos hexp_ge_x
      rw [mul_inv] at h2
      exact le_trans h1 h2
    have hua_le := hbd t_a ⟨le_rfl, hta_mem.2⟩ n
    have hprod_le : u (n + 1) t_a * Real.exp (-∫ σ in t_a..r, p σ) ≤
        (C * (2 : ℝ) ^ (-μ * ((n + 1 : ℕ) : ℝ))) * ((t_b - t_a)⁻¹ * c⁻¹) :=
      mul_le_mul hua_le hexp_le_inv (le_of_lt (Real.exp_pos _)) (by positivity)
    have hc_inv : c⁻¹ = (2 : ℝ) ^ (-(2 * ((n + 1 : ℕ) : ℝ))) := by
      dsimp only [c]; rw [← Real.rpow_neg zero_le_two]
    have hrew : (C * (2 : ℝ) ^ (-μ * ((n + 1 : ℕ) : ℝ))) * ((t_b - t_a)⁻¹ * c⁻¹) =
        (C / (t_b - t_a)) * (2 : ℝ) ^ (-(μ + 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [hc_inv, div_eq_mul_inv]
      calc (C * (2 : ℝ) ^ (-μ * ((n + 1 : ℕ) : ℝ))) *
              ((t_b - t_a)⁻¹ * (2 : ℝ) ^ (-(2 * ((n + 1 : ℕ) : ℝ))))
          = (C * (t_b - t_a)⁻¹) *
              ((2 : ℝ) ^ (-μ * ((n + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(2 * ((n + 1 : ℕ) : ℝ)))) := by ring
        _ = (C * (t_b - t_a)⁻¹) * (2 : ℝ) ^ (-(μ + 2) * ((n + 1 : ℕ) : ℝ)) := by
            congr 1; rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have hrpow_le : (2 : ℝ) ^ (-(μ + 2) * ((n + 1 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-(μ + 1 / 240) * ((n + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity])
    exact le_trans hprod_le
      (hrew ▸ mul_le_mul_of_nonneg_left hrpow_le (div_nonneg (le_of_lt hC) (le_of_lt hΔ_pos)))
  have h_second :
      (∫ s in t_a..r, Real.exp (-∫ σ in s..r, p σ) *
        ((2 : ℝ) ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n s ^ 2)) ≤
      C ^ 2 * (2 : ℝ) ^ (2 * μ) * (2 : ℝ) ^ (-(μ + 1 / 240) * ((n + 1 : ℕ) : ℝ)) := by
    cases n with
    | zero =>
      have hzero : (∫ s in t_a..r, Real.exp (-∫ σ in s..r, p σ) *
          ((2 : ℝ) ^ (beta * ((0 + 1 : ℕ) : ℝ)) * u 0 s ^ 2)) = 0 := by
        have hcongr : ∀ s ∈ uIcc t_a r,
            Real.exp (-∫ σ in s..r, p σ) *
              ((2 : ℝ) ^ (beta * ((0 + 1 : ℕ) : ℝ)) * u 0 s ^ 2) = 0 := fun s hs ↦ by
          rw [uIcc_of_le htar] at hs
          rw [hu.1 s ⟨le_trans hta0 hs.1, le_trans hs.2 hr.2⟩]
          ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hzero]; positivity
    | succ m =>
      set Bm : ℝ := C * (2 : ℝ) ^ (-μ * ((m + 1 : ℕ) : ℝ))
      have hBm_nn : 0 ≤ Bm := by positivity
      have hP_cont : ContinuousOn (fun s ↦ ∫ σ in t_a..s, p σ) (Icc t_a r) := by
        have hp_u : IntegrableOn p (uIcc t_a r) volume := by
          rw [uIcc_of_le htar, integrableOn_Icc_iff_integrableOn_Ioc]
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le htar).1 hp_int_tar
        simpa [uIcc_of_le htar] using intervalIntegral.continuousOn_primitive_interval hp_u
      have h_lhs_cont : ContinuousOn
          (fun s ↦ Real.exp (-∫ σ in s..r, p σ) *
            ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * u (m + 1) s ^ 2)) (Icc t_a r) := by
        have hexp_eq : ContinuousOn
            (fun s ↦ Real.exp ((∫ σ in t_a..s, p σ) - ∫ σ in t_a..r, p σ)) (Icc t_a r) :=
          Real.continuous_exp.comp_continuousOn (hP_cont.sub continuousOn_const)
        refine (hexp_eq.congr fun s hs ↦ ?_).mul
          (continuousOn_const.mul
            (((hu.continuousOn (m + 1)).mono (Icc_subset_Icc hta0 hr.2)).pow 2))
        have h1 : IntervalIntegrable p volume t_a s :=
          hp_int_tar.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le htar]))
        have h2 : IntervalIntegrable p volume s r :=
          hp_int_tar.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le htar]) right_mem_uIcc)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
        congr 1; linarith
      have h_rhs_int : IntervalIntegrable
          (fun s ↦ Real.exp (c * (s - r)) * ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * Bm ^ 2))
          volume t_a r :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
          continuous_const).intervalIntegrable t_a r
      have h_mono : (∫ s in t_a..r, Real.exp (-∫ σ in s..r, p σ) *
            ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * u (m + 1) s ^ 2)) ≤
          ∫ s in t_a..r,
            Real.exp (c * (s - r)) * ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * Bm ^ 2) := by
        refine intervalIntegral.integral_mono_on htar
          (h_lhs_cont.intervalIntegrable_of_Icc htar) h_rhs_int fun s hs ↦ ?_
        have hs0T : s ∈ Icc 0 T := ⟨le_trans hta0 hs.1, le_trans hs.2 hr.2⟩
        have hp_sr : IntervalIntegrable p volume s r :=
          hp_int_tar.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le htar]) right_mem_uIcc)
        have hp_low : (r - s) * c ≤ ∫ σ in s..r, p σ := by
          have hconst : (∫ _ in s..r, c ∂volume) = (r - s) * c := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hconst]
          exact intervalIntegral.integral_mono_on hs.2 intervalIntegrable_const hp_sr
            fun σ hσ ↦ hp_ge σ ⟨le_trans hs0T.1 hσ.1, le_trans hσ.2 hr.2⟩
        have hexp_le : Real.exp (-∫ σ in s..r, p σ) ≤ Real.exp (c * (s - r)) :=
          Real.exp_le_exp.2 (by linarith)
        have hsq_le : u (m + 1) s ^ 2 ≤ Bm ^ 2 :=
          pow_le_pow_left₀ (hunn (m + 1) s hs0T) (hbd s ⟨hs.1, le_trans hs.2 hr.2⟩ m) 2
        have hfac_le : (2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * u (m + 1) s ^ 2 ≤
            (2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * Bm ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg zero_le_two _)
        exact mul_le_mul hexp_le hfac_le
          (mul_nonneg (Real.rpow_nonneg zero_le_two _) (sq_nonneg _))
          (le_of_lt (Real.exp_pos _))
      have hint_const : (∫ s in t_a..r,
            Real.exp (c * (s - r)) * ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * Bm ^ 2)) ≤
          c⁻¹ * ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * Bm ^ 2) := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right (exp_integral_upper_bound hc_pos htar) (by positivity)
      have hpow_le : c⁻¹ * ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * Bm ^ 2) ≤
          C ^ 2 * (2 : ℝ) ^ (2 * μ) *
            (2 : ℝ) ^ (-(μ + 1 / 240) * ((m + 1 + 1 : ℕ) : ℝ)) := by
        have hc_inv : c⁻¹ = (2 : ℝ) ^ (-(2 * ((m + 1 + 1 : ℕ) : ℝ))) := by
          dsimp only [c]; rw [← Real.rpow_neg zero_le_two]
        have hBm_sq : Bm ^ 2 = C ^ 2 * (2 : ℝ) ^ (-μ * ((m + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) := by
          dsimp only [Bm]
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
        have heq : c⁻¹ * ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) * Bm ^ 2) =
            C ^ 2 * (2 : ℝ) ^ (2 * μ) *
              (2 : ℝ) ^ (-(2 * μ - (beta - 2)) * ((m + 1 + 1 : ℕ) : ℝ)) := by
          rw [hc_inv, hBm_sq]
          calc (2 : ℝ) ^ (-(2 * ((m + 1 + 1 : ℕ) : ℝ))) *
                  ((2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) *
                    (C ^ 2 * (2 : ℝ) ^ (-μ * ((m + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))))
              = C ^ 2 * ((2 : ℝ) ^ (-(2 * ((m + 1 + 1 : ℕ) : ℝ))) *
                  (2 : ℝ) ^ (beta * ((m + 1 + 1 : ℕ) : ℝ)) *
                  (2 : ℝ) ^ (-μ * ((m + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) := by ring
            _ = C ^ 2 * ((2 : ℝ) ^ (2 * μ) *
                  (2 : ℝ) ^ (-(2 * μ - (beta - 2)) * ((m + 1 + 1 : ℕ) : ℝ))) := by
                congr 1
                rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
                  ← Real.rpow_add zero_lt_two]
                congr 1; push_cast; ring
            _ = C ^ 2 * (2 : ℝ) ^ (2 * μ) *
                  (2 : ℝ) ^ (-(2 * μ - (beta - 2)) * ((m + 1 + 1 : ℕ) : ℝ)) := by ring
        rw [heq]
        have hrpow_le : (2 : ℝ) ^ (-(2 * μ - (beta - 2)) * ((m + 1 + 1 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(μ + 1 / 240) * ((m + 1 + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith [show (0 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) by positivity])
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      exact le_trans h_mono (le_trans hint_const hpow_le)
  linarith

private lemma duhamel_bootstrap_iter {beta t μ₀ C₀ : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (ht : 0 < t) (hu : IsDyadicSolution 2 beta t a (fun _ _ ↦ 0) u)
    (hunn : ∀ k : ℕ, ∀ s ∈ Icc 0 t, 0 ≤ u k s)
    (hμ₀ : beta - 2 + 1 / 240 ≤ μ₀) (hC₀ : 0 < C₀)
    (hbd₀ : ∀ s ∈ Icc (t / 2) t, ∀ n : ℕ,
      u (n + 1) s ≤ C₀ * (2 : ℝ) ^ (-μ₀ * ((n + 1 : ℕ) : ℝ)))
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ j : ℕ, j ≤ K → ∃ Cj : ℝ, 0 < Cj ∧
      ∀ s ∈ Icc (t / 2 + (j : ℝ) * (t / (2 * (K : ℝ)))) t, ∀ n : ℕ,
        u (n + 1) s ≤ Cj * (2 : ℝ) ^ (-(μ₀ + (j : ℝ) * (1 / 240)) * ((n + 1 : ℕ) : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨C₀, hC₀, by simpa using hbd₀⟩
  | succ j ih =>
    intro hjK
    obtain ⟨Cj, hCj_pos, hCj⟩ := ih (by omega)
    set step : ℝ := t / (2 * (K : ℝ))
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
    have hstep_pos : 0 < step := by dsimp only [step]; positivity
    set t_a : ℝ := t / 2 + (j : ℝ) * step
    set t_b : ℝ := t / 2 + ((j + 1 : ℕ) : ℝ) * step
    have hta0 : 0 ≤ t_a := by dsimp only [t_a]; positivity
    have htab : t_a < t_b := by dsimp only [t_a, t_b]; push_cast; linarith
    have htbT : t_b ≤ t := by
      have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hjK
      have hmul_le : ((j + 1 : ℕ) : ℝ) * step ≤ (K : ℝ) * step :=
        mul_le_mul_of_nonneg_right hj_le (le_of_lt hstep_pos)
      have hK_step : (K : ℝ) * step = t / 2 := by
        dsimp only [step]; field_simp [ne_of_gt hK_pos]
      dsimp only [t_b]; linarith
    set μj : ℝ := μ₀ + (j : ℝ) * (1 / 240)
    have hμj : beta - 2 + 1 / 240 ≤ μj := by
      dsimp only [μj]; linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
    have hnext := duhamel_bootstrap_step hu hunn hta0 htab htbT hμj hCj_pos hCj
    refine ⟨Cj / (t_b - t_a) + Cj ^ 2 * (2 : ℝ) ^ (2 * μj), by positivity, fun s hs n ↦ ?_⟩
    have hexp_eq : -(μ₀ + ((j + 1 : ℕ) : ℝ) * (1 / 240)) * ((n + 1 : ℕ) : ℝ) =
        -(μj + 1 / 240) * ((n + 1 : ℕ) : ℝ) := by
      dsimp only [μj]; push_cast; ring
    rw [hexp_eq]
    exact hnext s hs n

/-- Barbato–Morandin–Romito instantaneous smoothness theorem: for $\lambda = 2$,
$2 < \beta \le \frac{5}{2}$, zero forcing $f \equiv 0$, and nonnegative initial data
$\{a_{n+1}\} \in \ell^2$, there exists a global nonnegative trajectory $u$ which is a Leray–Hopf
solution on $[0, T]$ for every $T \ge 0$ and satisfies $u_{n+1}(t) = O(2^{-\gamma(n + 1)})$ as
$n \to \infty$ for all $t > 0$ and all $\gamma \in \mathbb{R}$. -/
theorem barbatoMorandinRomito_exists_smooth_lerayHopfSolution {beta : ℝ} {a : ℕ → ℝ}
    (hbeta1 : 2 < beta) (hbeta2 : beta ≤ 5 / 2)
    (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1)) :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ T → IsLerayHopfSolution 2 beta T a (fun _ _ ↦ 0) u) ∧
      (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ u (n + 1) t) ∧
      (∀ t : ℝ, 0 < t → ∀ γ : ℝ,
        Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ u (n + 1) t)
          (fun n : ℕ ↦ (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)))) := by
  obtain ⟨u, hu_LH, hu_nn, hu_super⟩ :=
    exists_bmr_supercritical_lerayHopfSolution hbeta1 hbeta2 ha_l2 ha_nonneg
  refine ⟨u, hu_LH, hu_nn, fun t ht γ ↦ ?_⟩
  set μ₀ : ℝ := bmrExponent beta
  obtain ⟨_, _, hμ₀_gap, _, _, _⟩ := bmrExponent_properties hbeta1 hbeta2
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ := hu_super t ht
  have hu_sol : IsDyadicSolution 2 beta t a (fun _ _ ↦ 0) u := (hu_LH t (le_of_lt ht)).1
  have hunn_all : ∀ k : ℕ, ∀ s ∈ Icc 0 t, 0 ≤ u k s :=
    dyadic_nonneg_all hu_sol zero_le_two ha_nonneg
  set K : ℕ := ⌊max (0 : ℝ) (240 * (γ - μ₀))⌋₊ + 1
  have hK_ge : 1 ≤ K := Nat.le_add_left 1 _
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨CK, hCK_pos, hCK⟩ := duhamel_bootstrap_iter ht hu_sol hunn_all
    (by linarith : beta - 2 + 1 / 240 ≤ μ₀) hC₀_pos
    (fun s hs n ↦ hbd₀ s hs.1 n) hK_ge K le_rfl
  have ht_end : t / 2 + (K : ℝ) * (t / (2 * (K : ℝ))) = t := by
    field_simp [ne_of_gt hK_pos]; ring
  rw [ht_end] at hCK
  have hγ_le : γ ≤ μ₀ + (K : ℝ) * (1 / 240) := by
    have hgt : max (0 : ℝ) (240 * (γ - μ₀)) < (K : ℝ) := by
      dsimp only [K]; exact_mod_cast Nat.lt_floor_add_one (max (0 : ℝ) (240 * (γ - μ₀)))
    have h240 : 240 * (γ - μ₀) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hgt
    linarith
  refine Asymptotics.IsBigO.of_bound CK (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hu_nn n t (le_of_lt ht)),
    abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]
  have h1 := hCK t ⟨le_rfl, le_rfl⟩ n
  have h2 : (2 : ℝ) ^ (-(μ₀ + (K : ℝ) * (1 / 240)) * ((n + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity])
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hCK_pos))

private lemma exists_uniform_bound_of_isBigO {v : ℕ → ℝ} {γ : ℝ} (hnonneg : ∀ n : ℕ, 0 ≤ v n)
    (hO : Asymptotics.IsBigO Filter.atTop v
      (fun n : ℕ ↦ (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, v n ≤ C * (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)) := by
  rcases hO.bound with ⟨C₀, hC₀⟩
  rw [eventually_atTop] at hC₀
  rcases hC₀ with ⟨N₀, hN₀⟩
  set S : Finset ℕ := Finset.range N₀
  set M : ℝ := ∑ k ∈ S, v k * (2 : ℝ) ^ (γ * ((k + 1 : ℕ) : ℝ))
  set C : ℝ := max (max C₀ 0) M
  have hC_nonneg : 0 ≤ C := le_trans (le_max_right C₀ 0) (le_max_left _ _)
  refine ⟨C, hC_nonneg, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have hb := hN₀ n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnonneg n),
      abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)] at hb
    exact le_trans hb (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left C₀ 0) (le_max_left _ _))
      (Real.rpow_nonneg zero_le_two _))
  · have hn_mem : n ∈ S := Finset.mem_range.2 (lt_of_not_ge hn)
    have hterm_nonneg : ∀ k ∈ S, 0 ≤ v k * (2 : ℝ) ^ (γ * ((k + 1 : ℕ) : ℝ)) :=
      fun k _ ↦ mul_nonneg (hnonneg k) (Real.rpow_nonneg zero_le_two _)
    have hle_sum : v n * (2 : ℝ) ^ (γ * ((n + 1 : ℕ) : ℝ)) ≤ M :=
      Finset.single_le_sum hterm_nonneg hn_mem
    have hle_C : v n * (2 : ℝ) ^ (γ * ((n + 1 : ℕ) : ℝ)) ≤ C :=
      le_trans hle_sum (le_max_right _ _)
    have hprod : (2 : ℝ) ^ (γ * ((n + 1 : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two]
      have hz : γ * ((n + 1 : ℕ) : ℝ) + -γ * ((n + 1 : ℕ) : ℝ) = 0 := by ring
      rw [hz, Real.rpow_zero]
    calc v n
        = (v n * (2 : ℝ) ^ (γ * ((n + 1 : ℕ) : ℝ))) *
            (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)) := by rw [mul_assoc, hprod, mul_one]
      _ ≤ C * (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_C (Real.rpow_nonneg zero_le_two _)

/-- Fixed-horizon smooth Leray–Hopf existence: on any horizon $[0, T]$ ($T \ge 0$), there exists a
nonnegative Leray–Hopf solution $u$ such that for every $t \in (0, T]$ and every
$\gamma \in \mathbb{R}$, $0 \le u_{n+1}(t) \le C\,2^{-\gamma(n + 1)}$ holds uniformly over all
$n \in \mathbb{N}$ for some $C \ge 0$. -/
theorem barbatoMorandinRomito_exists_smooth_on {beta T : ℝ} {a : ℕ → ℝ}
    (hbeta1 : 2 < beta) (hbeta2 : beta ≤ 5 / 2) (hT : 0 ≤ T)
    (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1)) :
    ∃ u : ℕ → ℝ → ℝ,
      IsLerayHopfSolution 2 beta T a (fun _ _ ↦ 0) u ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ γ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 0 ≤ u (n + 1) t ∧ u (n + 1) t ≤ C * (2 : ℝ) ^ (-γ * ((n + 1 : ℕ) : ℝ))) := by
  rcases barbatoMorandinRomito_exists_smooth_lerayHopfSolution hbeta1 hbeta2 ha_l2 ha_nonneg
    with ⟨u, hLH, hnonneg, hO⟩
  refine ⟨u, hLH T hT, fun t ht γ ↦ ?_⟩
  rcases exists_uniform_bound_of_isBigO (fun n ↦ hnonneg n t (le_of_lt ht.1)) (hO t ht.1 γ)
    with ⟨C, hC0, hC⟩
  exact ⟨C, hC0, fun n ↦ ⟨hnonneg n t (le_of_lt ht.1), hC n⟩⟩

/-- Instantaneous $H^s$ Sobolev summability for all $s \in \mathbb{R}$: the Leray–Hopf solution
furnished by `barbatoMorandinRomito_exists_smooth_lerayHopfSolution` has summable Sobolev norm
$\sum_{n=0}^\infty 2^{2 s (n + 1)} u_{n+1}(t)^2 < \infty$ at every $t > 0$ and every
$s \in \mathbb{R}$. -/
theorem barbatoMorandinRomito_summable_sobolev {beta : ℝ} {a : ℕ → ℝ}
    (hbeta1 : 2 < beta) (hbeta2 : beta ≤ 5 / 2)
    (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1)) :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ T → IsLerayHopfSolution 2 beta T a (fun _ _ ↦ 0) u) ∧
      (∀ t : ℝ, 0 < t → ∀ s : ℝ,
        Summable (fun n : ℕ ↦ (2 : ℝ) ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)) := by
  rcases barbatoMorandinRomito_exists_smooth_lerayHopfSolution hbeta1 hbeta2 ha_l2 ha_nonneg
    with ⟨u, hLH, hnonneg, hO⟩
  refine ⟨u, hLH, fun t ht s ↦ ?_⟩
  rcases exists_uniform_bound_of_isBigO (fun n ↦ hnonneg n t (le_of_lt ht)) (hO t ht (s + 1))
    with ⟨C, hC0, hC⟩
  have hgeom : Summable (fun n : ℕ ↦ C ^ 2 * ((1 / 4 : ℝ) ^ (n + 1))) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg zero_le_two _) (sq_nonneg _)) (fun n ↦ ?_) hgeom
  have hsq : u (n + 1) t ^ 2 ≤ (C * (2 : ℝ) ^ (-(s + 1) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (hnonneg n t (le_of_lt ht)) (hC n) 2
  have hpow_eq : (2 : ℝ) ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
      (C * (2 : ℝ) ^ (-(s + 1) * ((n + 1 : ℕ) : ℝ))) ^ 2 =
      C ^ 2 * ((1 / 4 : ℝ) ^ (n + 1)) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
    have h4 : ((1 / 4 : ℝ) ^ (n + 1)) = (2 : ℝ) ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
      have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [h14, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
    rw [h4]
    calc (2 : ℝ) ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
            (C ^ 2 * (2 : ℝ) ^ (-(s + 1) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)))
        = C ^ 2 * ((2 : ℝ) ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-(s + 1) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) := by ring
      _ = C ^ 2 * (2 : ℝ) ^ (-2 * ((n + 1 : ℕ) : ℝ)) := by
          congr 1; rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
  calc (2 : ℝ) ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2
      ≤ (2 : ℝ) ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
          (C * (2 : ℝ) ^ (-(s + 1) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg zero_le_two _)
    _ = C ^ 2 * ((1 / 4 : ℝ) ^ (n + 1)) := hpow_eq

end DyadicModel

end
