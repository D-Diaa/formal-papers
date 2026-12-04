module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import PaperLib.Analysis.Complex.RationalApproximation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Hartogs's Lemma and Holomorphic Disc Extension

Proves Hartogs's lemma for sequences of holomorphic functions on an open subset of `ℂ` via
plurisubharmonic circle-deficit estimates, polar Lebesgue integration, and Fatou's lemma, deduces
Hartogs's disc extension lemma for functions jointly holomorphic on a product over a small disc and
holomorphic in the second variable on a larger preconnected open set, and supplies positive and
hypothesis-sharpness witnesses.

## Main declarations

* `Complex.logModulusDeficit`, `Complex.logModulusDeficit_def`,
  `Complex.logModulusDeficit_apply`, `Complex.lintegral_ball_logModulusDeficit_le`:
  the nonnegative `ℝ≥0∞` logarithmic modulus deficit of a bounded function and its area-average
  submean inequality on discs for holomorphic functions.
* `Complex.eventually_forall_norm_le_of_limsup_norm_le`: **Hartogs's lemma** for sequences of
  holomorphic functions on an open subset of `ℂ`.
* `Complex.differentiableOn_prod_of_differentiableOn_ball_and_slice`: **Hartogs's disc extension
  lemma** from `G ×ˢ ball w₀ r₀` to `G ×ˢ V` for open `G, V ⊆ ℂ` with `V` preconnected.
* `Complex.exists_hartogs_lemma_witness`,
  `Complex.exists_not_eventually_forall_norm_le_without_uniform_bound`: positive and sharpness
  witnesses for Hartogs's lemma.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Logarithmic modulus deficit and area-average inequality -/

section AreaDeficit

/-- The nonnegative extended-real logarithmic modulus deficit
`((Real.log B : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal` of `g : ℂ → ℂ` relative to
a scale `B : ℝ`. -/
noncomputable def logModulusDeficit (g : ℂ → ℂ) (B : ℝ) (z : ℂ) : ℝ≥0∞ :=
  (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal

/-- Explicit formula for `Complex.logModulusDeficit`. -/
theorem logModulusDeficit_def (g : ℂ → ℂ) (B : ℝ) (z : ℂ) :
    logModulusDeficit g B z =
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal :=
  rfl

@[simp, grind =]
theorem logModulusDeficit_apply (g : ℂ → ℂ) (B : ℝ) (z : ℂ) :
    logModulusDeficit g B z =
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal :=
  rfl

private lemma continuous_const_sub_ereal (c : ℝ) :
    Continuous (fun x : EReal ↦ (c : EReal) - x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) ((c : EReal), -x) :=
    EReal.continuousAt_add (.inl (EReal.coe_ne_top c)) (.inl (EReal.coe_ne_bot c))
  have hcomp : ContinuousAt (fun y : EReal ↦ ((c : EReal), -y)) x :=
    continuousAt_const.prodMk continuous_neg.continuousAt
  simpa only [sub_eq_add_neg, Function.comp_def] using ContinuousAt.comp (f := fun y : EReal ↦
    ((c : EReal), -y)) hadd hcomp

/-- If `g` is continuous on `s`, then `logModulusDeficit g B` is continuous on `s`. -/
theorem continuousOn_logModulusDeficit {g : ℂ → ℂ} {s : Set ℂ} (hg : ContinuousOn g s) (B : ℝ) :
    ContinuousOn (logModulusDeficit g B) s := by
  have hlog : ContinuousOn (fun z ↦ ENNReal.log (ENNReal.ofReal ‖g z‖)) s :=
    ENNReal.continuous_log.comp_continuousOn
      (ENNReal.continuous_ofReal.comp_continuousOn hg.norm)
  exact EReal.continuous_toENNReal.comp_continuousOn
    ((continuous_const_sub_ereal (Real.log B)).comp_continuousOn hlog)

/-- For `g z ≠ 0`, `logModulusDeficit g B z` equals
`ENNReal.ofReal (Real.log B - Real.log ‖g z‖)`. -/
theorem logModulusDeficit_of_ne_zero {g : ℂ → ℂ} {B : ℝ} {z : ℂ} (hgz : g z ≠ 0) :
    logModulusDeficit g B z = ENNReal.ofReal (Real.log B - Real.log ‖g z‖) := by
  rw [logModulusDeficit_def, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hgz),
    ← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- At a zero `g z = 0`, `logModulusDeficit g B z` takes the value `⊤`. -/
theorem logModulusDeficit_of_eq_zero {g : ℂ → ℂ} (B : ℝ) {z : ℂ} (hgz : g z = 0) :
    logModulusDeficit g B z = ⊤ := by
  simp [hgz]

/-- An upper bound `‖g z‖ ≤ C` implies the deficit lower bound
`ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficit g B z`. -/
theorem ofReal_sub_le_logModulusDeficit {g : ℂ → ℂ} {B C : ℝ} {z : ℂ} (hgz : ‖g z‖ ≤ C) :
    ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficit g B z := by
  by_cases h0 : g z = 0
  · simp [h0]
  · rw [logModulusDeficit_of_ne_zero h0]
    exact ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (Real.log_le_log (norm_pos_iff.2 h0) hgz) _)

/-- Conversely, when `0 < C` and `‖g z‖ ≤ B`, the deficit lower bound
`ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficit g B z` implies `‖g z‖ ≤ C`. -/
theorem norm_le_of_ofReal_sub_le_logModulusDeficit {g : ℂ → ℂ} {B C : ℝ} {z : ℂ}
    (hC : 0 < C) (hgzB : ‖g z‖ ≤ B)
    (hle : ENNReal.ofReal (Real.log B - Real.log C) ≤ logModulusDeficit g B z) :
    ‖g z‖ ≤ C := by
  by_cases h0 : g z = 0
  · simp [h0, hC.le]
  · rw [logModulusDeficit_of_ne_zero h0] at hle
    have hlog_gz : Real.log ‖g z‖ ≤ Real.log B := Real.log_le_log (norm_pos_iff.2 h0) hgzB
    have hsub : Real.log B - Real.log C ≤ Real.log B - Real.log ‖g z‖ :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hlog_gz)).1 hle
    have hlog_le : Real.log ‖g z‖ ≤ Real.log C := by linarith
    exact (Real.log_le_log_iff (norm_pos_iff.2 h0) hC).1 hlog_le

private lemma measurable_indicator_logModulusDeficit {U s : Set ℂ} {g : ℂ → ℂ} (B : ℝ)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (hg : ContinuousOn g U) :
    Measurable (s.indicator (logModulusDeficit g B)) := by
  classical
  let g_ext : ℂ → ℂ := s.indicator g
  have hg_ext_meas : Measurable g_ext :=
    (hg.mono hsU).measurable_piecewise continuous_zero.continuousOn hs
  have hF_eq : s.indicator (logModulusDeficit g B) =
      s.indicator (logModulusDeficit g_ext B) := by
    ext w
    by_cases hw : w ∈ s <;> simp [g_ext, hw]
  rw [hF_eq]
  refine Measurable.indicator ?_ hs
  exact EReal.continuous_toENNReal.measurable.comp
    ((continuous_const_sub_ereal (Real.log B)).measurable.comp
      (ENNReal.continuous_log.measurable.comp
        (ENNReal.continuous_ofReal.measurable.comp hg_ext_meas.norm)))

private lemma lintegral_Ioo_ofReal_eq (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ ρ in Ioo (0 : ℝ) R, ENNReal.ofReal ρ) = ENNReal.ofReal (R ^ 2 / 2) := by
  have hint : Integrable (fun ρ : ℝ ↦ ρ) (volume.restrict (Ioc 0 R)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1
      (continuous_id.intervalIntegrable 0 R)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun ρ : ℝ ↦ ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ using hρ.1.le
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hR, integral_id, zero_pow two_ne_zero, sub_zero]

/-- **Area-average submean inequality for the logarithmic modulus deficit.** If `g : ℂ → ℂ` is
holomorphic on an open set `U` containing `closedBall z R` (`0 < R`) and satisfies `‖g w‖ ≤ B` on
`ball z R`, then the plane integral of `logModulusDeficit g B` on `ball z R` is at most `π R²` times
its value at the center `z`. -/
theorem lintegral_ball_logModulusDeficit_le {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {z : ℂ} {R B : ℝ} (hR : 0 < R)
    (hsub : closedBall z R ⊆ U) (hbdd : ∀ w ∈ ball z R, ‖g w‖ ≤ B) :
    (∫⁻ w in ball z R, logModulusDeficit g B w) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) * logModulusDeficit g B z := by
  have hpsh : IsPlurisubharmonicOn (fun w ↦ ENNReal.log (ENNReal.ofReal ‖g w‖)) U :=
    isPlurisubharmonicOn_log_ofReal_norm hU hg
  have hzU : z ∈ U := hsub (mem_closedBall_self hR.le)
  let F : ℂ → ℝ≥0∞ := (ball z R).indicator (logModulusDeficit g B)
  have hF_meas : Measurable F :=
    measurable_indicator_logModulusDeficit B measurableSet_ball
      (ball_subset_closedBall.trans hsub) hg.continuousOn
  have hpolar := TauCeti.lintegral_circleLIntegral_eq_lintegral hF_meas z
  rw [lintegral_indicator measurableSet_ball] at hpolar
  rw [← hpolar]
  have hsupp : (∫⁻ ρ in Ioi (0 : ℝ), TauCeti.circleLIntegral F z ρ) =
      ∫⁻ ρ in Ioo (0 : ℝ) R, TauCeti.circleLIntegral F z ρ := by
    have hzero : ∀ ρ ∈ Ioi (0 : ℝ) \ Ioo (0 : ℝ) R, TauCeti.circleLIntegral F z ρ = 0 := by
      intro ρ hρ
      have hρR : R ≤ ρ := not_lt.1 fun hlt ↦ hρ.2 ⟨hρ.1, hlt⟩
      rw [TauCeti.circleLIntegral_eq_lintegral_Ioc F z ρ 0]
      have hθ0 : ∀ θ ∈ Ioc (0 : ℝ) (0 + 2 * Real.pi), F (circleMap z ρ θ) = 0 := by
        intro θ _
        have hnot : circleMap z ρ θ ∉ ball z R := by
          rw [mem_ball]
          have hsp : dist (circleMap z ρ θ) z = ρ := circleMap_mem_sphere z hρ.1.le θ
          rw [hsp]
          exact not_lt.2 hρR
        simp [F, hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioc hθ0]
      simp
    have hcompl : (∫⁻ ρ in (Ioo (0 : ℝ) R)ᶜ,
        TauCeti.circleLIntegral F z ρ ∂volume.restrict (Ioi 0)) = 0 := by
      rw [Measure.restrict_restrict measurableSet_Ioo.compl]
      refine (setLIntegral_congr_fun (measurableSet_Ioo.compl.inter measurableSet_Ioi)
        fun ρ hρ ↦ hzero ρ ⟨hρ.2, hρ.1⟩).trans ?_
      simp
    have hinter : Ioo (0 : ℝ) R ∩ Ioi 0 = Ioo (0 : ℝ) R :=
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self
    rw [← lintegral_add_compl (f := fun ρ ↦ TauCeti.circleLIntegral F z ρ) measurableSet_Ioo,
      hcompl, add_zero, Measure.restrict_restrict measurableSet_Ioo, hinter]
  rw [hsupp]
  have hcircle : ∀ ρ ∈ Ioo (0 : ℝ) R,
      TauCeti.circleLIntegral F z ρ ≤
        ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z * ENNReal.ofReal ρ := by
    intro ρ hρ
    rw [TauCeti.circleLIntegral_eq_lintegral_Ioc F z ρ 0, zero_add]
    have hD : (fun ζ : ℂ ↦ z + ζ • (ρ : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ U := by
      rintro w ⟨ζ, hζ, rfl⟩
      refine hsub ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      have hζ1 : ‖ζ‖ ≤ 1 := by simpa using hζ
      exact (mul_le_of_le_one_left hρ.1.le hζ1).trans hρ.2.le
    have hθ_eq : ∀ θ : ℝ, circleMap z ρ θ = z + circleMap 0 1 θ • (ρ : ℂ) := fun θ ↦ by
      simp [circleMap, smul_eq_mul, mul_comm]
    have hM : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.log (ENNReal.ofReal ‖g (z + circleMap 0 1 θ • (ρ : ℂ))‖) ≤ Real.log B := by
      intro θ _
      rw [← hθ_eq θ]
      have hmem : circleMap z ρ θ ∈ ball z R :=
        sphere_subset_ball hρ.2 (circleMap_mem_sphere z hρ.1.le θ)
      have hnorm : ‖g (circleMap z ρ θ)‖ ≤ B := hbdd _ hmem
      by_cases hg0 : g (circleMap z ρ θ) = 0
      · simp [hg0]
      · rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hg0), EReal.coe_le_coe_iff]
        exact Real.log_le_log (norm_pos_iff.2 hg0) hnorm
    have hdef := hpsh.deficit_lintegral_le hzU hD hM
    have hcongr : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        F (circleMap z ρ θ) =
          (((Real.log B : ℝ) : EReal) -
            ENNReal.log (ENNReal.ofReal ‖g (z + circleMap 0 1 θ • (ρ : ℂ))‖)).toENNReal := by
      intro θ _
      have hmem : circleMap z ρ θ ∈ ball z R :=
        sphere_subset_ball hρ.2 (circleMap_mem_sphere z hρ.1.le θ)
      dsimp only [F]
      rw [indicator_of_mem hmem, logModulusDeficit_def, hθ_eq θ]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
    have h2pi_pos : 0 < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.2 Real.two_pi_pos
    have h2pi_top : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hint_le : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (((Real.log B : ℝ) : EReal) -
          ENNReal.log (ENNReal.ofReal ‖g (z + circleMap 0 1 θ • (ρ : ℂ))‖)).toENNReal) ≤
        ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z := by
      calc (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (((Real.log B : ℝ) : EReal) -
              ENNReal.log (ENNReal.ofReal ‖g (z + circleMap 0 1 θ • (ρ : ℂ))‖)).toENNReal)
          = ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                (((Real.log B : ℝ) : EReal) -
                  ENNReal.log (ENNReal.ofReal ‖g (z + circleMap 0 1 θ • (ρ : ℂ))‖)).toENNReal) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel h2pi_pos.ne' h2pi_top, one_mul]
        _ ≤ ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z :=
            mul_le_mul_right hdef _
    calc ENNReal.ofReal ρ * (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (((Real.log B : ℝ) : EReal) -
              ENNReal.log (ENNReal.ofReal ‖g (z + circleMap 0 1 θ • (ρ : ℂ))‖)).toENNReal)
        ≤ ENNReal.ofReal ρ * (ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z) := by gcongr
      _ = ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z * ENNReal.ofReal ρ := by ring
  calc (∫⁻ ρ in Ioo (0 : ℝ) R, TauCeti.circleLIntegral F z ρ)
      ≤ ∫⁻ ρ in Ioo (0 : ℝ) R,
          ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z * ENNReal.ofReal ρ :=
        setLIntegral_mono' measurableSet_Ioo hcircle
    _ = ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z *
          ∫⁻ ρ in Ioo (0 : ℝ) R, ENNReal.ofReal ρ :=
        lintegral_const_mul _ ENNReal.measurable_ofReal
    _ = ENNReal.ofReal (2 * Real.pi) * logModulusDeficit g B z *
          ENNReal.ofReal (R ^ 2 / 2) := by rw [lintegral_Ioo_ofReal_eq R hR.le]
    _ = (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (R ^ 2 / 2)) * logModulusDeficit g B z := by
        ring
    _ = ENNReal.ofReal (Real.pi * R ^ 2) * logModulusDeficit g B z := by
        rw [← ENNReal.ofReal_mul Real.two_pi_pos.le]
        congr 2
        ring

end AreaDeficit

/-! ### Hartogs's lemma for sequences of holomorphic functions -/

section HartogsLemma

private lemma exists_delta_for_hartogs {R A B : ℝ} (hR : 0 < R) (hAB : A < B) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ 2 * B := by
  by_cases hB : B ≤ 0
  · refine ⟨R / 4, by positivity, by linarith, ?_⟩
    have hq : ((R - 2 * (R / 4)) / (R - R / 4)) ^ 2 = (4 : ℝ) / 9 := by
      field_simp [hR.ne']
      ring
    rw [hq]
    nlinarith
  · push Not at hB
    have htend : Tendsto (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ 2 * B) (𝓝[>] 0) (𝓝 B) := by
      have hcont : ContinuousAt (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ 2 * B) 0 := by
        have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
        fun_prop (disch := assumption)
      have hval : ((R - 2 * (0 : ℝ)) / (R - 0)) ^ 2 * B = B := by
        field_simp [hR.ne']
        ring
      have ht := (hcont.continuousWithinAt (s := Ioi 0)).tendsto
      rwa [hval] at ht
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ 2 * B := by
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 : ℝ) < δ := self_mem_nhdsWithin
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < R := by
        have hc : ContinuousAt (fun δ : ℝ ↦ 2 * δ) 0 := by fun_prop
        exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using hR))
      exact h1.and (h2.and (htend.eventually (lt_mem_nhds hAB)))
    exact hev.exists

private lemma norm_le_of_threshold_lt_scaled_deficit {g : ℂ → ℂ} {M c A : ℝ} {n : ℕ} {z : ℂ}
    (hn_pos : 0 < n) (hc : 0 < c) (hA : 0 < A) (hgz : ‖g z‖ ≤ M ^ n)
    (hlt : ENNReal.ofReal (A * (Real.log M - Real.log c)) <
      ENNReal.ofReal A * (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficit g (M ^ n) z)) :
    ‖g z‖ ≤ c ^ n := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  rw [ENNReal.ofReal_mul hA.le] at hlt
  have hlt_def : ENNReal.ofReal (Real.log M - Real.log c) <
      ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficit g (M ^ n) z :=
    (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top).1 hlt
  have hdef_n : ENNReal.ofReal (Real.log (M ^ n) - Real.log (c ^ n)) ≤
      logModulusDeficit g (M ^ n) z := by
    have hmul := mul_le_mul_right hlt_def.le (ENNReal.ofReal (n : ℝ))
    have hrhs : ENNReal.ofReal (n : ℝ) *
        (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficit g (M ^ n) z) =
        logModulusDeficit g (M ^ n) z := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hn_real_pos.le,
        mul_inv_cancel₀ hn_real_pos.ne', ENNReal.ofReal_one, one_mul]
    have hlhs : ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (Real.log M - Real.log c) =
        ENNReal.ofReal (Real.log (M ^ n) - Real.log (c ^ n)) := by
      rw [← ENNReal.ofReal_mul hn_real_pos.le, Real.log_pow, Real.log_pow]; ring_nf
    exact hlhs ▸ hrhs ▸ hmul
  exact norm_le_of_ofReal_sub_le_logModulusDeficit (pow_pos hc n) hgz hdef_n

private lemma local_eventually_forall_norm_le_ball {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ M ^ n)
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ n in atTop, ‖f n z‖ ≤ (r + η) ^ n)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball z₀ δ ⊆ U ∧ ∀ᶠ n in atTop, ∀ z ∈ ball z₀ δ, ‖f n z‖ ≤ (r + ε) ^ n := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  by_cases hMr : M ≤ r + ε
  · refine ⟨R, hR, ball_subset_closedBall.trans hRU, ?_⟩
    filter_upwards [hbdd] with n hn z hz
    exact (hn z (ball_subset_closedBall.trans hRU hz)).trans
      (pow_le_pow_left₀ hM.le hMr n)
  push Not at hMr
  have hrε4_pos : 0 < r + ε / 4 := by linarith
  have hlog_strict : Real.log M - Real.log (r + ε / 2) < Real.log M - Real.log (r + ε / 4) := by
    linarith [Real.log_lt_log hrε4_pos (by linarith : r + ε / 4 < r + ε / 2)]
  obtain ⟨δ, hδ_pos, h2δR, hδ_ineq⟩ := exists_delta_for_hartogs hR hlog_strict
  have hδU : ball z₀ δ ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  refine ⟨δ, hδ_pos, hδU, ?_⟩
  let B_in : Set ℂ := ball z₀ (R - 2 * δ)
  have hR2δ_pos : 0 < R - 2 * δ := by linarith
  have hRδ_pos : 0 < R - δ := by linarith
  have hB_in_U : B_in ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  let u : ℕ → ℂ → ℝ≥0∞ := fun n w ↦
    B_in.indicator (fun w ↦
      if n = 0 then 0 else ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficit (f n) (M ^ n) w) w
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦ by
    by_cases hn0 : n = 0
    · simp [u, hn0]
    · have heq : u n = fun w ↦
          ENNReal.ofReal (n : ℝ)⁻¹ * B_in.indicator (logModulusDeficit (f n) (M ^ n)) w := by
        ext w; by_cases hw : w ∈ B_in <;> simp [u, hn0, hw]
      rw [heq]
      exact measurable_const.mul
        (measurable_indicator_logModulusDeficit (M ^ n) measurableSet_ball hB_in_U
          (hf n).continuousOn)
  have hliminf_pt : ∀ w, B_in.indicator
      (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w ≤
      liminf (fun n ↦ u n w) atTop := by
    intro w
    by_cases hw : w ∈ B_in
    · rw [indicator_of_mem hw]
      refine le_liminf_of_le (f := atTop) (u := fun n ↦ u n w) (h := ?_)
      filter_upwards [eventually_gt_atTop 0, hpt w (hB_in_U hw) (ε / 4) (by positivity)]
        with n hn_pos hfn
      simp only [u, indicator_of_mem hw, hn_pos.ne', ↓reduceIte]
      have hmul := mul_le_mul_right (ofReal_sub_le_logModulusDeficit (B := M ^ n) hfn)
        (ENNReal.ofReal (n : ℝ)⁻¹)
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      have hlhs : ENNReal.ofReal (n : ℝ)⁻¹ *
          ENNReal.ofReal (Real.log (M ^ n) - Real.log ((r + ε / 4) ^ n)) =
          ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
        rw [Real.log_pow, Real.log_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hn_real_pos.le)]
        congr 1; field_simp [hn_real_pos.ne']
      exact hlhs ▸ hmul
    · simp [hw]
  have hfatou : ENNReal.ofReal (Real.pi * (R - 2 * δ) ^ 2) *
      ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) ≤
      liminf (fun n ↦ ∫⁻ w, u n w) atTop := by
    calc ENNReal.ofReal (Real.pi * (R - 2 * δ) ^ 2) *
            ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))
        = ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) * volume B_in := by
          rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le,
            ENNReal.ofReal_pow hR2δ_pos.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
          ring
      _ = ∫⁻ w, B_in.indicator
            (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w :=
          (lintegral_indicator_const measurableSet_ball _).symm
      _ ≤ ∫⁻ w, liminf (fun n ↦ u n w) atTop := lintegral_mono hliminf_pt
      _ ≤ liminf (fun n ↦ ∫⁻ w, u n w) atTop := lintegral_liminf_le hu_meas
  let threshold : ℝ := Real.pi * (R - δ) ^ 2 * (Real.log M - Real.log (r + ε / 2))
  have hthresh_lt : ENNReal.ofReal threshold <
      ENNReal.ofReal (Real.pi * (R - 2 * δ) ^ 2) *
        ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 ?_
    · refine mul_nonneg (by positivity) ?_
      linarith [Real.log_lt_log (by linarith : 0 < r + ε / 2) (by linarith : r + ε / 2 < M)]
    · dsimp only [threshold]
      have hrel : Real.pi * (R - 2 * δ) ^ 2 * (Real.log M - Real.log (r + ε / 4)) =
          Real.pi * (R - δ) ^ 2 *
            (((R - 2 * δ) / (R - δ)) ^ 2 * (Real.log M - Real.log (r + ε / 4))) := by
        field_simp [hRδ_pos.ne']
      rw [hrel]
      exact mul_lt_mul_of_pos_left hδ_ineq (by positivity)
  have hev_int : ∀ᶠ n in atTop, ENNReal.ofReal threshold < ∫⁻ w, u n w :=
    eventually_lt_of_lt_liminf (hthresh_lt.trans_le hfatou)
  filter_upwards [eventually_gt_atTop 0, hbdd, hev_int] with n hn_pos hn_bdd hn_int z hz
  have hz_in : B_in ⊆ ball z (R - δ) := by
    intro w hw
    rw [mem_ball] at hw hz ⊢
    calc dist w z ≤ dist w z₀ + dist z₀ z := dist_triangle w z₀ z
      _ = dist w z₀ + dist z z₀ := by rw [dist_comm z₀ z]
      _ < (R - 2 * δ) + δ := add_lt_add hw hz
      _ = R - δ := by ring
  have hz_cl : closedBall z (R - δ) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])).trans hRU
  have harea := lintegral_ball_logModulusDeficit_le hU (hf n) hRδ_pos hz_cl
    fun w hw ↦ hn_bdd w (hz_cl (ball_subset_closedBall hw))
  have hu_le : ∫⁻ w, u n w ≤
      ENNReal.ofReal (Real.pi * (R - δ) ^ 2) *
        (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficit (f n) (M ^ n) z) := by
    calc ∫⁻ w, u n w
        = ∫⁻ w in B_in,
            ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficit (f n) (M ^ n) w := by
          dsimp only [u]; simp only [hn_pos.ne', ↓reduceIte]
          exact lintegral_indicator measurableSet_ball _
      _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ w in B_in, logModulusDeficit (f n) (M ^ n) w :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ w in ball z (R - δ), logModulusDeficit (f n) (M ^ n) w :=
          mul_le_mul_right (lintegral_mono_set hz_in) _
      _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ *
            (ENNReal.ofReal (Real.pi * (R - δ) ^ 2) * logModulusDeficit (f n) (M ^ n) z) :=
          mul_le_mul_right harea _
      _ = ENNReal.ofReal (Real.pi * (R - δ) ^ 2) *
            (ENNReal.ofReal (n : ℝ)⁻¹ * logModulusDeficit (f n) (M ^ n) z) := by ring
  have hnorm_half : ‖f n z‖ ≤ (r + ε / 2) ^ n :=
    norm_le_of_threshold_lt_scaled_deficit hn_pos (by linarith) (by positivity)
      (hn_bdd z (hδU hz)) (hn_int.trans_le hu_le)
  exact hnorm_half.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)

/-- **Hartogs's lemma for holomorphic sequences.** Let `U ⊆ ℂ` be open, `K ⊆ U` be compact, and
`f : ℕ → ℂ → ℂ` be a sequence of functions holomorphic on `U`. Suppose there exist `M > 0` and
`r ≥ 0` such that eventually `‖f n z‖ ≤ M ^ n` for all `z ∈ U`, while for each individual `z ∈ U`
and every `η > 0`, eventually `‖f n z‖ ≤ (r + η) ^ n`. Then for every `ε > 0`, eventually
`‖f n z‖ ≤ (r + ε) ^ n` uniformly for all `z ∈ K`. -/
theorem eventually_forall_norm_le_of_limsup_norm_le {U K : Set ℂ} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ M ^ n)
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ n in atTop, ‖f n z‖ ≤ (r + η) ^ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ (r + ε) ^ n := by
  have hloc : ∀ z ∈ K, ∃ δ > 0, ball z δ ⊆ U ∧
      ∀ᶠ n in atTop, ∀ w ∈ ball z δ, ‖f n w‖ ≤ (r + ε) ^ n :=
    fun z hz ↦ local_eventually_forall_norm_le_ball hU hf hM hr hbdd hpt (hKU hz) hε
  choose! δ hδ_pos _ hδ_ev using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun z ↦ ball z (δ z))
    fun z hz ↦ ball_mem_nhds z (hδ_pos z hz)
  have hall : ∀ᶠ n in atTop, ∀ z ∈ t, ∀ w ∈ ball z (δ z), ‖f n w‖ ≤ (r + ε) ^ n :=
    (eventually_all_finset t).2 fun z hz ↦ hδ_ev z (htK z hz)
  filter_upwards [hall] with n hn w hw
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hcover hw)
  exact hn z hzt w hwz

end HartogsLemma

/-! ### Hartogs's holomorphic disc extension lemma -/

section HartogsDiscExtension

private lemma eventually_norm_circleLaurentCoeff_le_of_slice {V : Set ℂ} (hV : IsOpen V)
    {w₀ : ℂ} {r₁ R : ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hballV : ball w₀ R ⊆ V)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ‖TauCeti.circleLaurentCoeff g w₀ r₁ n‖ ≤ (R⁻¹ + η) ^ n := by
  have hR_pos : 0 < R := hr₁.trans hr₁R
  have htend_inv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[<] R) (𝓝 R⁻¹) :=
    (continuousAt_inv₀ hR_pos.ne').continuousWithinAt.tendsto
  have hev_t : ∀ᶠ t in 𝓝[<] R, r₁ < t ∧ t < R ∧ t⁻¹ < R⁻¹ + η := by
    have h1 : ∀ᶠ t in 𝓝[<] R, r₁ < t :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (lt_mem_nhds hr₁R)
    have h2 : ∀ᶠ t in 𝓝[<] R, t < R := self_mem_nhdsWithin
    exact h1.and (h2.and (htend_inv.eventually (gt_mem_nhds (by linarith))))
  obtain ⟨t, hr₁t, htR, ht_inv⟩ := hev_t.exists
  have ht_pos : 0 < t := hr₁.trans hr₁t
  have hcl_t : closedBall w₀ t ⊆ V := (closedBall_subset_ball htR).trans hballV
  have hg_cont : ContinuousOn g (sphere w₀ t) :=
    hg.continuousOn.mono (sphere_subset_closedBall.trans hcl_t)
  obtain ⟨B, hB⟩ := (isCompact_sphere w₀ t).exists_bound_of_continuousOn hg_cont
  let B' : ℝ := max B 1
  have hratio_lt1 : t⁻¹ / (R⁻¹ + η) < 1 := (div_lt_one (by positivity)).2 ht_inv
  have hpow_ev : ∀ᶠ n in atTop, B' * (t⁻¹ / (R⁻¹ + η)) ^ n ≤ 1 := by
    have ht0 : Tendsto (fun n : ℕ ↦ B' * (t⁻¹ / (R⁻¹ + η)) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1).const_mul B'
    exact (tendsto_order.1 ht0).2 1 zero_lt_one |>.mono fun _ h ↦ h.le
  filter_upwards [hpow_ev] with n hn_pow
  have heq_coeff :
      TauCeti.circleLaurentCoeff g w₀ r₁ n = TauCeti.circleLaurentCoeff g w₀ t n :=
    (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      hr₁ hr₁t.le countable_empty (hg.continuousOn.mono fun w hw ↦ hcl_t hw.1)
      (fun w hw ↦ hg.differentiableAt (hV.mem_nhds (hcl_t (ball_subset_closedBall hw.1.1))))
      (n : ℤ)).symm
  rw [heq_coeff]
  have hle_t := TauCeti.norm_circleLaurentCoeff_le ht_pos.le
    (fun ζ hζ ↦ (hB ζ hζ).trans (le_max_left B 1)) (n : ℤ)
  rw [zpow_neg, zpow_natCast, ← inv_pow] at hle_t
  have hpos_rη : 0 < R⁻¹ + η := by positivity
  calc ‖TauCeti.circleLaurentCoeff g w₀ t n‖
      ≤ B' * t⁻¹ ^ n := hle_t
    _ = (B' * (t⁻¹ / (R⁻¹ + η)) ^ n) * (R⁻¹ + η) ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hpos_rη.ne')]
    _ ≤ 1 * (R⁻¹ + η) ^ n := mul_le_mul_of_nonneg_right hn_pow (by positivity)
    _ = (R⁻¹ + η) ^ n := one_mul _

private lemma tendstoUniformlyOn_circleLaurentCoeff_series {G V : Set ℂ} (hV : IsOpen V)
    {z₀ w₀ : ℂ} {r₁ ρ R_mid R ρ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hρ : 0 < ρ) (hρ_mid : ρ < R_mid) (hmid_R : R_mid < R)
    (hballV : ball w₀ R ⊆ V) (hsubG : ball z₀ ρ₂ ⊆ G) {f : ℂ × ℂ → ℂ}
    (hf_slice : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V)
    (hhartogs : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall z₀ ρ₂,
      ‖TauCeti.circleLaurentCoeff (fun ζ ↦ f (z, ζ)) w₀ r₁ n‖ ≤ R_mid⁻¹ ^ n) :
    TendstoUniformlyOn
      (fun N (p : ℂ × ℂ) ↦
        ∑ n ∈ Finset.range N,
          TauCeti.circleLaurentCoeff (fun ζ ↦ f (p.1, ζ)) w₀ r₁ n * (p.2 - w₀) ^ n)
      f atTop (ball z₀ ρ₂ ×ˢ ball w₀ ρ) := by
  let c : ℕ → ℂ → ℂ := fun n z ↦ TauCeti.circleLaurentCoeff (fun ζ ↦ f (z, ζ)) w₀ r₁ n
  let Ω : Set (ℂ × ℂ) := ball z₀ ρ₂ ×ˢ ball w₀ ρ
  let S_N : ℕ → ℂ × ℂ → ℂ := fun N p ↦ ∑ n ∈ Finset.range N, c n p.1 * (p.2 - w₀) ^ n
  have hR_mid_pos : 0 < R_mid := hρ.trans hρ_mid
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hhartogs
  let q : ℝ := ρ / R_mid
  have hq_nonneg : 0 ≤ q := div_nonneg hρ.le hR_mid_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hR_mid_pos).2 hρ_mid
  have hhasSum_f : ∀ p ∈ Ω, HasSum (fun n : ℕ ↦ c n p.1 * (p.2 - w₀) ^ n) (f p) := by
    intro p hp
    have hzpG : p.1 ∈ G := hsubG hp.1
    have hcl_mid : closedBall w₀ R_mid ⊆ V := (closedBall_subset_ball hmid_R).trans hballV
    have hf_p1 : DifferentiableOn ℂ (fun ζ ↦ f (p.1, ζ)) (closedBall w₀ R_mid) :=
      (hf_slice p.1 hzpG).mono hcl_mid
    have hc_int : CircleIntegrable (fun ζ ↦ f (p.1, ζ)) w₀ R_mid :=
      (hf_p1.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR_mid_pos.le
    have hp2_mid : p.2 ∈ ball w₀ R_mid := ball_subset_ball hρ_mid.le hp.2
    have hsum := TauCeti.hasSum_circleLaurentCoeff_natCast hc_int hp2_mid
    have hcauchy : (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(w₀, R_mid), (ζ - p.2)⁻¹ • f (p.1, ζ) = f p :=
      (hf_p1.mono closure_ball_subset_closedBall).diffContOnCl
        |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hp2_mid
    rw [hcauchy] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    have heq_c : TauCeti.circleLaurentCoeff (fun ζ ↦ f (p.1, ζ)) w₀ R_mid n = c n p.1 := by
      rcases le_or_gt r₁ R_mid with hle_r | hgt_r
      · exact TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
          hr₁ hle_r countable_empty
          ((hf_slice p.1 hzpG).continuousOn.mono fun w hw ↦ hcl_mid hw.1)
          (fun w hw ↦ (hf_slice p.1 hzpG).differentiableAt
            (hV.mem_nhds (hcl_mid (ball_subset_closedBall hw.1.1)))) (n : ℤ)
      · have hcl_r1 : closedBall w₀ r₁ ⊆ V := (closedBall_subset_ball hr₁R).trans hballV
        exact (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
          hR_mid_pos hgt_r.le countable_empty
          ((hf_slice p.1 hzpG).continuousOn.mono fun w hw ↦ hcl_r1 hw.1)
          (fun w hw ↦ (hf_slice p.1 hzpG).differentiableAt
            (hV.mem_nhds (hcl_r1 (ball_subset_closedBall hw.1.1)))) (n : ℤ)).symm
    rw [heq_c, smul_eq_mul, mul_comm]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have ht0 : Tendsto (fun N : ℕ ↦ q ^ N / (1 - q)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).div_const (1 - q)
  filter_upwards [eventually_ge_atTop N₀, (tendsto_order.1 ht0).2 ε hε] with N hNN₀ hNε p hp
  rw [dist_eq_norm]
  have hshift : HasSum (fun k : ℕ ↦ c (k + N) p.1 * (p.2 - w₀) ^ (k + N)) (f p - S_N N p) := by
    simpa [S_N] using (hasSum_nat_add_iff' N).2 (hhasSum_f p hp)
  have hterm_le : ∀ k : ℕ, ‖c (k + N) p.1 * (p.2 - w₀) ^ (k + N)‖ ≤ q ^ N * q ^ k := by
    intro k
    have hc_le : ‖c (k + N) p.1‖ ≤ R_mid⁻¹ ^ (k + N) :=
      hN₀ (k + N) (Nat.le_add_left_of_le hNN₀) p.1 (ball_subset_closedBall hp.1)
    have hw_le : ‖p.2 - w₀‖ ≤ ρ := (mem_ball_iff_norm.1 hp.2).le
    rw [norm_mul, norm_pow]
    calc ‖c (k + N) p.1‖ * ‖p.2 - w₀‖ ^ (k + N)
        ≤ R_mid⁻¹ ^ (k + N) * ρ ^ (k + N) :=
          mul_le_mul hc_le (pow_le_pow_left₀ (norm_nonneg _) hw_le _) (by positivity)
            (by positivity)
      _ = q ^ (k + N) := by dsimp only [q]; rw [div_eq_mul_inv, mul_comm ρ, mul_pow]
      _ = q ^ N * q ^ k := by rw [add_comm k N, pow_add]
  have hgeom : HasSum (fun k : ℕ ↦ q ^ N * q ^ k) (q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq_nonneg hq_lt1).mul_left (q ^ N)
  have hnorm_tail : ‖f p - S_N N p‖ ≤ q ^ N / (1 - q) := by
    rw [← hshift.tsum_eq, div_eq_mul_inv, ← hgeom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hshift.summable.norm).trans
      (Summable.tsum_le_tsum hterm_le hshift.summable.norm hgeom.summable)
  exact hnorm_tail.trans_lt hNε

private lemma differentiableOn_prod_ball_of_differentiableOn_smaller_ball
    {G V : Set ℂ} (hG : IsOpen G) (hV : IsOpen V) {w₀ : ℂ} {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ ≤ R) (hballV : ball w₀ R ⊆ V)
    {f : ℂ × ℂ → ℂ}
    (hf_joint : DifferentiableOn ℂ f (G ×ˢ ball w₀ r₀))
    (hf_slice : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) :
    DifferentiableOn ℂ f (G ×ˢ ball w₀ R) := by
  intro p₀ hp₀
  rcases p₀ with ⟨z₀, w₁⟩
  rcases hp₀ with ⟨hz₀G, hw₁R⟩
  have hR_pos : 0 < R := hr₀.trans_le hrR
  obtain ⟨ρ₁, hρ₁_pos, hρ₁G⟩ := nhds_basis_closedBall.mem_iff.1 (hG.mem_nhds hz₀G)
  let ρ : ℝ := (max (dist w₁ w₀) (r₀ / 2) + R) / 2
  have hw₁_lt_R : dist w₁ w₀ < R := hw₁R
  have hρ_gt_w₁ : dist w₁ w₀ < ρ := by
    dsimp only [ρ]
    linarith [le_max_left (dist w₁ w₀) (r₀ / 2)]
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    linarith [le_max_right (dist w₁ w₀) (r₀ / 2)]
  have hρ_lt_R : ρ < R := by
    dsimp only [ρ]
    linarith [max_lt hw₁_lt_R (by linarith : r₀ / 2 < R)]
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀
  have hr₁_lt_r₀ : r₁ < r₀ := half_lt_self hr₀
  let c : ℕ → ℂ → ℂ := fun n z ↦ TauCeti.circleLaurentCoeff (fun ζ ↦ f (z, ζ)) w₀ r₁ n
  have hc_anal : ∀ n, AnalyticOnNhd ℂ (c n) G := by
    intro n
    simp_rw [c, TauCeti.circleLaurentCoeff_def]
    refine analyticOnNhd_const.smul
      (TauCeti.analyticOnNhd_circleIntegral (V := ℂ) (E := ℂ) (c := w₀) (R := r₁)
        (f := fun b : ℂ × ℂ ↦ (b.2 - w₀) ^ (-(n : ℤ) - 1) • f b) fun b hb ↦ ?_)
    have hsp : b.2 ∈ sphere w₀ r₁ := by simpa [abs_of_pos hr₁_pos] using hb.2
    have hne : b.2 - w₀ ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hsp hr₁_pos.ne')
    have hb_in : b ∈ G ×ˢ ball w₀ r₀ := ⟨hb.1, sphere_subset_ball hr₁_lt_r₀ hsp⟩
    have hf_anal : AnalyticAt ℂ f b :=
      (hf_joint.analyticOnNhd_of_finiteDimensional (hG.prod isOpen_ball)) b hb_in
    exact ((analyticAt_snd.sub analyticAt_const).zpow hne).smul hf_anal
  have hc_diff : ∀ n, DifferentiableOn ℂ (c n) G := fun n ↦ (hc_anal n).differentiableOn
  have hK_prod : IsCompact (closedBall z₀ ρ₁ ×ˢ sphere w₀ r₁) :=
    (isCompact_closedBall z₀ ρ₁).prod (isCompact_sphere w₀ r₁)
  have hf_cont_K : ContinuousOn f (closedBall z₀ ρ₁ ×ˢ sphere w₀ r₁) :=
    hf_joint.continuousOn.mono (prod_mono hρ₁G (sphere_subset_ball hr₁_lt_r₀))
  obtain ⟨C₀, hC₀⟩ := hK_prod.exists_bound_of_continuousOn hf_cont_K
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC_ge1 : 1 ≤ C := le_max_right C₀ 1
  let M : ℝ := C * r₁⁻¹
  have hM_pos : 0 < M := mul_pos hC_pos (inv_pos.2 hr₁_pos)
  have hc_bdd : ∀ᶠ n in atTop, ∀ z ∈ ball z₀ ρ₁, ‖c n z‖ ≤ M ^ n := by
    filter_upwards [eventually_gt_atTop 0] with n hn_pos z hz
    have hz_cl : z ∈ closedBall z₀ ρ₁ := ball_subset_closedBall hz
    have hle := TauCeti.norm_circleLaurentCoeff_le hr₁_pos.le
      (fun ζ hζ ↦ (hC₀ (z, ζ) ⟨hz_cl, hζ⟩).trans (le_max_left C₀ 1)) (n : ℤ)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
    calc ‖c n z‖ ≤ C * r₁⁻¹ ^ n := hle
      _ ≤ C ^ n * r₁⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hC_ge1 hn_pos.ne') (by positivity)
      _ = M ^ n := (mul_pow C r₁⁻¹ n).symm
  have hc_pt : ∀ z ∈ ball z₀ ρ₁, ∀ η > 0, ∀ᶠ n in atTop, ‖c n z‖ ≤ (R⁻¹ + η) ^ n :=
    fun z hz _ hη ↦ eventually_norm_circleLaurentCoeff_le_of_slice hV hr₁_pos
      (hr₁_lt_r₀.trans_le hrR) hballV (hf_slice z (hρ₁G (ball_subset_closedBall hz))) hη
  let K₁ : Set ℂ := closedBall z₀ (ρ₁ / 2)
  have hK₁_compact : IsCompact K₁ := isCompact_closedBall z₀ (ρ₁ / 2)
  have hK₁_sub : K₁ ⊆ ball z₀ ρ₁ := closedBall_subset_ball (half_lt_self hρ₁_pos)
  let R_mid : ℝ := (ρ + R) / 2
  have hR_mid_gt_ρ : ρ < R_mid := by dsimp only [R_mid]; linarith
  have hR_mid_lt_R : R_mid < R := by dsimp only [R_mid]; linarith
  have hR_mid_pos : 0 < R_mid := hρ_pos.trans hR_mid_gt_ρ
  have hε_hartogs : 0 < R_mid⁻¹ - R⁻¹ := sub_pos.2 (inv_strictAnti₀ hR_mid_pos hR_mid_lt_R)
  have hhartogs := eventually_forall_norm_le_of_limsup_norm_le isOpen_ball hK₁_compact hK₁_sub
    (fun n ↦ (hc_diff n).mono (ball_subset_closedBall.trans hρ₁G))
    hM_pos (inv_nonneg.2 hR_pos.le) hc_bdd hc_pt hε_hartogs
  rw [add_sub_cancel] at hhartogs
  let Ω : Set (ℂ × ℂ) := ball z₀ (ρ₁ / 2) ×ˢ ball w₀ ρ
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hp₀_Ω : (z₀, w₁) ∈ Ω := ⟨mem_ball_self (half_pos hρ₁_pos), hρ_gt_w₁⟩
  let S_N : ℕ → ℂ × ℂ → ℂ := fun N p ↦ ∑ n ∈ Finset.range N, c n p.1 * (p.2 - w₀) ^ n
  have hsubG : ball z₀ (ρ₁ / 2) ⊆ G :=
    (ball_subset_closedBall.trans hK₁_sub).trans (ball_subset_closedBall.trans hρ₁G)
  have hS_diff : ∀ N, DifferentiableOn ℂ (S_N N) Ω := by
    intro N
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    have hc_comp : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ c n q.1) Ω :=
      (hc_diff n).comp differentiable_fst.differentiableOn fun q hq ↦ hsubG hq.1
    have hw_pow : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ (q.2 - w₀) ^ n) Ω :=
      ((differentiable_snd.sub_const w₀).pow n).differentiableOn
    exact hc_comp.mul hw_pow
  have htend_unif : TendstoUniformlyOn S_N f atTop Ω :=
    tendstoUniformlyOn_circleLaurentCoeff_series hV hr₁_pos (hr₁_lt_r₀.trans_le hrR) hρ_pos
      hR_mid_gt_ρ hR_mid_lt_R hballV hsubG hf_slice hhartogs
  have hf_diff_Ω : DifferentiableOn ℂ f Ω :=
    htend_unif.differentiableOn (Eventually.of_forall hS_diff) hΩ_open
  exact (hf_diff_Ω.differentiableAt (hΩ_open.mem_nhds hp₀_Ω)).differentiableWithinAt

/-- **Hartogs's holomorphic disc extension lemma.** Let `G V : Set ℂ` be open with `V`
preconnected, and let `w₀ ∈ V` and `0 < r₀` satisfy `ball w₀ r₀ ⊆ V`. If `f : ℂ × ℂ → ℂ` is
jointly complex differentiable on `G ×ˢ ball w₀ r₀` and `w ↦ f (z, w)` is complex differentiable on
`V` for every `z ∈ G`, then `f` is jointly complex differentiable on `G ×ˢ V`. -/
theorem differentiableOn_prod_of_differentiableOn_ball_and_slice
    {G V : Set ℂ} (hG : IsOpen G) (hV : IsOpen V) (hV_conn : IsPreconnected V)
    {w₀ : ℂ} (hw₀ : w₀ ∈ V) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀V : ball w₀ r₀ ⊆ V)
    {f : ℂ × ℂ → ℂ}
    (hf_ball : DifferentiableOn ℂ f (G ×ˢ ball w₀ r₀))
    (hf_slice : ∀ z ∈ G, DifferentiableOn ℂ (fun w ↦ f (z, w)) V) :
    DifferentiableOn ℂ f (G ×ˢ V) := by
  let W : Set ℂ := {w ∈ V | ∃ ρ > 0, ball w ρ ⊆ V ∧ DifferentiableOn ℂ f (G ×ˢ ball w ρ)}
  have hw₀W : w₀ ∈ W := ⟨hw₀, r₀, hr₀, hr₀V, hf_ball⟩
  have hW_open : IsOpen W := by
    refine isOpen_iff_forall_mem_open.2 fun w ⟨_, ρ, hρ, hρV, hfρ⟩ ↦
      ⟨ball w ρ, fun w' hw' ↦ ?_, isOpen_ball, mem_ball_self hρ⟩
    have hsub : ball w' (ρ - dist w' w) ⊆ ball w ρ := ball_subset_ball' (by linarith)
    exact ⟨hρV hw', ρ - dist w' w, sub_pos.2 hw', hsub.trans hρV,
      hfρ.mono (prod_mono Subset.rfl hsub)⟩
  have hVW_open : IsOpen (V \ W) := by
    refine isOpen_iff_forall_mem_open.2 fun w hw ↦ ?_
    rcases Metric.isOpen_iff.1 hV w hw.1 with ⟨R, hR, hRV⟩
    refine ⟨ball w (R / 2), fun w' hw' ↦ ?_, isOpen_ball, mem_ball_self (half_pos hR)⟩
    refine ⟨hRV (ball_subset_ball (half_le_self hR.le) hw'), fun ⟨_, ρ, hρ, _, hfρ⟩ ↦ hw.2 ?_⟩
    have hball_w' : ball w' (R / 2) ⊆ V :=
      (ball_subset_ball' (by linarith [mem_ball.1 hw'])).trans hRV
    have hf_big : DifferentiableOn ℂ f (G ×ˢ ball w' (R / 2)) :=
      differentiableOn_prod_ball_of_differentiableOn_smaller_ball hG hV (lt_min hρ (half_pos hR))
        (min_le_right ρ (R / 2)) hball_w'
        (hfρ.mono (prod_mono Subset.rfl (ball_subset_ball (min_le_left ρ (R / 2))))) hf_slice
    have hw_in : w ∈ ball w' (R / 2) := by rwa [mem_ball, dist_comm]
    have hsub : ball w (R / 2 - dist w w') ⊆ ball w' (R / 2) := ball_subset_ball' (by linarith)
    exact ⟨hw.1, R / 2 - dist w w', sub_pos.2 hw_in, hsub.trans hball_w',
      hf_big.mono (prod_mono Subset.rfl hsub)⟩
  have hV_sub_W : V ⊆ W := by
    have hcov : V ⊆ W ∪ (V \ W) := fun x hx ↦ by
      by_cases hxW : x ∈ W
      · exact Or.inl hxW
      · exact Or.inr ⟨hx, hxW⟩
    rcases hV_conn.subset_or_subset hW_open hVW_open disjoint_sdiff_self_right hcov with h | h
    · exact h
    · exact False.elim ((h hw₀).2 hw₀W)
  intro p hp
  rcases hV_sub_W hp.2 with ⟨_, ρ, hρ, _, hfρ⟩
  exact (hfρ.differentiableAt ((hG.prod isOpen_ball).mem_nhds ⟨hp.1, mem_ball_self hρ⟩))
    |>.differentiableWithinAt

end HartogsDiscExtension

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- **Positive witness for Hartogs's lemma.** On the unit disc `ball (0 : ℂ) 1` and compact subdisc
`closedBall (0 : ℂ) (1 / 2)`, the holomorphic monomial sequence `f n z = (z / 2) ^ n` satisfies
`‖f n z‖ ≤ 1 ^ n` on `ball 0 1` and `‖f n z‖ ≤ (1 / 2 + ε) ^ n` eventually uniformly on
`closedBall 0 (1 / 2)` for every `ε > 0`. -/
theorem exists_hartogs_lemma_witness :
    ∃ (U K : Set ℂ) (f : ℕ → ℂ → ℂ),
      IsOpen U ∧ K.Nonempty ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ n, DifferentiableOn ℂ (f n) U) ∧
      (∀ n, ∀ z ∈ U, ‖f n z‖ ≤ (1 : ℝ) ^ n) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ (1 / 2 + ε) ^ n := by
  refine ⟨ball 0 1, closedBall 0 (1 / 2), fun n z ↦ (z / 2) ^ n,
    isOpen_ball, nonempty_closedBall.2 (by positivity), isCompact_closedBall 0 (1 / 2),
    closedBall_subset_ball (by norm_num),
    fun n ↦ ((differentiable_id.div_const 2).pow n).differentiableOn, ?_, ?_⟩
  · intro n z hz
    rw [norm_pow, norm_div, Complex.norm_ofNat, one_pow]
    have hz1 : ‖z‖ < 1 := by simpa using hz
    exact pow_le_one₀ (by positivity) (by linarith)
  · intro ε hε
    refine Eventually.of_forall fun n z hz ↦ ?_
    rw [norm_pow, norm_div, Complex.norm_ofNat]
    have hz_half : ‖z‖ ≤ 1 / 2 := by simpa using hz
    exact pow_le_pow_left₀ (by positivity) (by linarith) n

private noncomputable def slitCompact (n : ℕ) : Set ℂ :=
  closedBall (0 : ℂ) (n + 1) \ {z : ℂ | |z.im - (n + 2 : ℝ)⁻¹| < (2 * (n + 2 : ℝ) ^ 2)⁻¹}

private noncomputable def slitPeak (n : ℕ) : ℂ :=
  let y : ℝ := (n + 2 : ℝ)⁻¹
  (y : ℂ) * I

private lemma isCompact_slitCompact (n : ℕ) : IsCompact (slitCompact n) := by
  refine (isCompact_closedBall (0 : ℂ) (n + 1)).diff ?_
  have hcont : Continuous (fun z : ℂ ↦ |z.im - (n + 2 : ℝ)⁻¹|) := by fun_prop
  exact isOpen_lt hcont continuous_const

private lemma filledHull_slitCompact_union_slitPeak (n : ℕ) :
    TauCeti.filledHull (slitCompact n ∪ {slitPeak n}) = slitCompact n ∪ {slitPeak n} := by
  let M : Set ℂ := slitCompact n ∪ {slitPeak n}
  refine Subset.antisymm (fun z hz ↦ ?_) TauCeti.subset_filledHull
  by_contra hzM
  have hz_bdd : Bornology.IsBounded (connectedComponentIn Mᶜ z) :=
    TauCeti.mem_filledHull_iff.1 hz
  let sgn : ℂ := if 0 ≤ z.re then 1 else -1
  let ray : Set ℂ := (fun t : ℝ ↦ z + (t : ℂ) * sgn) '' Ici 0
  have hray_pre : IsPreconnected ray :=
    (convex_Ici 0).isPreconnected.image _ (by fun_prop : Continuous _).continuousOn
  have hz_ray : z ∈ ray := ⟨0, le_rfl, by simp⟩
  have hray_compl : ray ⊆ Mᶜ := by
    rintro w ⟨t, ht, rfl⟩ hwM
    rcases eq_or_lt_of_le (ht : 0 ≤ t) with rfl | ht_pos
    · simp only [ofReal_zero, zero_mul, add_zero] at hwM
      exact hzM hwM
    · rcases hwM with ⟨hw_ball, hw_strip⟩ | hwp
      · have him_eq : (z + (t : ℂ) * sgn).im = z.im := by
          by_cases hre : 0 ≤ z.re <;> simp [sgn, hre]
        have hz_not_strip : ¬ |z.im - (n + 2 : ℝ)⁻¹| < (2 * (n + 2 : ℝ) ^ 2)⁻¹ := by
          simpa [him_eq] using hw_strip
        have hz_not_ball : z ∉ closedBall (0 : ℂ) (n + 1) := fun hzb ↦
          hzM (Or.inl ⟨hzb, hz_not_strip⟩)
        have hnorm_gt : (n + 1 : ℝ) < ‖z‖ := by simpa using hz_not_ball
        have hsq_le : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ) * sgn‖ ^ 2 := by
          rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
          by_cases hre : 0 ≤ z.re
          · simp only [sgn, hre, ↓reduceIte, mul_one, add_re, ofReal_re, add_im, ofReal_im,
              add_zero]; nlinarith
          · push Not at hre
            simp only [sgn, not_le.2 hre, ↓reduceIte, mul_neg, mul_one, add_re, neg_re, ofReal_re,
              add_im, neg_im, ofReal_im, neg_zero, add_zero]; nlinarith
        have hnorm_le : ‖z‖ ≤ ‖z + (t : ℂ) * sgn‖ := by
          nlinarith [norm_nonneg z, norm_nonneg (z + (t : ℂ) * sgn)]
        have hw_le : ‖z + (t : ℂ) * sgn‖ ≤ n + 1 := by simpa using hw_ball
        linarith
      · have hw_re := congrArg re (hwp : z + (t : ℂ) * sgn = slitPeak n)
        have hp_re : (slitPeak n).re = 0 := by simp [slitPeak]
        rw [hp_re] at hw_re
        by_cases hre : 0 ≤ z.re
        · simp only [sgn, hre, ↓reduceIte, mul_one, add_re, ofReal_re] at hw_re; linarith
        · push Not at hre
          simp only [sgn, not_le.2 hre, ↓reduceIte, mul_neg, mul_one, add_re, neg_re,
            ofReal_re] at hw_re; linarith
  have hray_bdd : Bornology.IsBounded ray :=
    hz_bdd.subset (hray_pre.subset_connectedComponentIn hz_ray hray_compl)
  obtain ⟨C, hC⟩ := hray_bdd.subset_closedBall z
  let T : ℝ := max C 0 + 1
  have hT_pos : 0 < T := by positivity
  have hmem : z + (T : ℂ) * sgn ∈ closedBall z C := hC ⟨T, hT_pos.le, rfl⟩
  have hsgn_norm : ‖sgn‖ = 1 := by by_cases hre : 0 ≤ z.re <;> simp [sgn, hre]
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hT_pos.le, hsgn_norm, mul_one] at hmem
  linarith [le_max_left C 0]

/-- **Sharpness of the uniform exponential upper bound in Hartogs's lemma.** Without a uniform
exponential bound `‖f n z‖ ≤ M ^ n` on `U`, pointwise exponential bounds `‖f n z‖ ≤ η ^ n`
eventually for each `z ∈ U` do not imply uniform exponential bounds on compact subsets: on `U = ℂ`
and `K = closedBall (0 : ℂ) 1`, Runge's polynomial approximation theorem produces entire polynomials
`f n` satisfying `‖f n z‖ ≤ η ^ n` eventually at every `z ∈ ℂ` yet `‖f n z_n‖ > 2 ^ n` along a
sequence `z_n ∈ K`. -/
theorem exists_not_eventually_forall_norm_le_without_uniform_bound :
    ∃ (U K : Set ℂ) (f : ℕ → ℂ → ℂ),
      IsOpen U ∧ K.Nonempty ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ n, DifferentiableOn ℂ (f n) U) ∧
      (∀ z ∈ U, ∀ η > 0, ∀ᶠ n in atTop, ‖f n z‖ ≤ η ^ n) ∧
      ¬ ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ (2 : ℝ) ^ n := by
  have hex_poly : ∀ n : ℕ, ∃ Q : Polynomial ℂ,
      (∀ z ∈ slitCompact n, ‖Q.eval z‖ < ((n + 1 : ℝ)⁻¹) ^ n) ∧
      (3 : ℝ) ^ n < ‖Q.eval (slitPeak n)‖ := by
    intro n
    let y : ℝ := (n + 2 : ℝ)⁻¹
    let δ : ℝ := (2 * (n + 2 : ℝ) ^ 2)⁻¹
    have hδ_pos : 0 < δ := by positivity
    let V₁ : Set ℂ := {z : ℂ | |z.im - y| < δ / 2}
    let V₂ : Set ℂ := {z : ℂ | δ / 2 < |z.im - y|}
    have hcont_im : Continuous (fun z : ℂ ↦ |z.im - y|) := by fun_prop
    have hV₁_open : IsOpen V₁ := isOpen_lt hcont_im continuous_const
    have hV₂_open : IsOpen V₂ := isOpen_lt continuous_const hcont_im
    have hdisj : Disjoint V₁ V₂ := by
      rw [disjoint_left]
      intro z hz1 hz2
      change |z.im - y| < δ / 2 at hz1; change δ / 2 < |z.im - y| at hz2; linarith
    have hp_im : (slitPeak n).im = y := by
      simp only [slitPeak, y, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    have hM_sub : slitCompact n ∪ {slitPeak n} ⊆ V₁ ∪ V₂ := by
      rintro z (hz | rfl)
      · right
        have hnot : ¬ |z.im - y| < δ := hz.2
        change δ / 2 < |z.im - y|
        linarith [not_lt.1 hnot]
      · left; change |(slitPeak n).im - y| < δ / 2; rw [hp_im, sub_self, abs_zero]; positivity
    classical
    let g : ℂ → ℂ := fun z ↦ if z ∈ V₁ then ((3 : ℝ) ^ n + 1 : ℝ) else 0
    have hg_diff : DifferentiableOn ℂ g (V₁ ∪ V₂) := by
      rintro z (hz1 | hz2)
      · have heq : g =ᶠ[𝓝 z] fun _ ↦ (((3 : ℝ) ^ n + 1 : ℝ) : ℂ) := by
          filter_upwards [hV₁_open.mem_nhds hz1] with w hw using by simp [g, hw]
        exact (heq.differentiableAt_iff.2 (differentiableAt_const _)).differentiableWithinAt
      · have heq : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hV₂_open.mem_nhds hz2] with w hw
          simp [g, disjoint_right.1 hdisj hw]
        exact (heq.differentiableAt_iff.2 (differentiableAt_const _)).differentiableWithinAt
    let ε_n : ℝ := min (((n + 1 : ℝ)⁻¹) ^ n) 1
    obtain ⟨Q, hQ⟩ := runge_polynomial_approx ((isCompact_slitCompact n).union isCompact_singleton)
      (filledHull_slitCompact_union_slitPeak n) (hV₁_open.union hV₂_open) hM_sub hg_diff
      (by positivity : 0 < ε_n)
    refine ⟨Q, fun z hz ↦ ?_, ?_⟩
    · have hzV₂ : z ∈ V₂ := by
        have hnot : ¬ |z.im - y| < δ := hz.2
        change δ / 2 < |z.im - y|
        linarith [not_lt.1 hnot]
      have hgz : g z = 0 := by simp [g, disjoint_right.1 hdisj hzV₂]
      have hlt := hQ z (Or.inl hz)
      rw [hgz, zero_sub, norm_neg] at hlt
      exact hlt.trans_le (min_le_left _ _)
    · have hp_V₁ : slitPeak n ∈ V₁ := by
        change |(slitPeak n).im - y| < δ / 2; rw [hp_im, sub_self, abs_zero]; positivity
      have hgp : g (slitPeak n) = ((3 : ℝ) ^ n + 1 : ℝ) := by simp [g, hp_V₁]
      have hle1 : ‖g (slitPeak n) - Q.eval (slitPeak n)‖ < 1 :=
        (hQ (slitPeak n) (Or.inr rfl)).trans_le (min_le_right _ _)
      have hgnorm : ‖g (slitPeak n)‖ = (3 : ℝ) ^ n + 1 := by
        rw [hgp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [norm_sub_norm_le (g (slitPeak n)) (Q.eval (slitPeak n))]
  choose Q hQ_small hQ_big using hex_poly
  refine ⟨univ, closedBall 0 1, fun n z ↦ (Q n).eval z, isOpen_univ,
    nonempty_closedBall.2 zero_le_one, isCompact_closedBall 0 1, subset_univ _,
    fun n ↦ (Q n).differentiableOn, ?_, ?_⟩
  · intro z _ η hη
    have hev_ball : ∀ᶠ n : ℕ in atTop, z ∈ closedBall (0 : ℂ) (n + 1) := by
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge ‖z‖
      filter_upwards [eventually_ge_atTop N₁] with n hn
      rw [mem_closedBall, dist_zero_right]
      exact hN₁.trans (by exact_mod_cast Nat.le_succ_of_le hn)
    have hev_strip : ∀ᶠ n : ℕ in atTop,
        ¬ |z.im - (n + 2 : ℝ)⁻¹| < (2 * (n + 2 : ℝ) ^ 2)⁻¹ := by
      rcases le_or_gt z.im 0 with him_le | him_gt
      · refine Eventually.of_forall fun n hlt ↦ ?_
        have hpos : 0 < (n + 2 : ℝ) := by positivity
        have hhalf : (2 * (n + 2 : ℝ) ^ 2)⁻¹ < (n + 2 : ℝ)⁻¹ := by
          rw [inv_lt_inv₀ (by positivity) hpos]
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have habs : (n + 2 : ℝ)⁻¹ - z.im ≤ |z.im - (n + 2 : ℝ)⁻¹| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · have htend : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹ + (2 * (n + 2 : ℝ) ^ 2)⁻¹)
            atTop (𝓝 0) := by
          have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have ht2 : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 2) ^ 2)⁻¹) atTop (𝓝 0) := by
            have h2 := (ht1.pow 2).const_mul (2 : ℝ)⁻¹
            simpa [mul_inv, inv_pow, mul_comm] using h2
          simpa using ht1.add ht2
        filter_upwards [(tendsto_order.1 htend).2 z.im him_gt] with n hn_lt hlt
        linarith [(abs_lt.1 hlt).2]
    have hev_η : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ)⁻¹ ≤ η := by
      have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (tendsto_order.1 ht1).2 η hη |>.mono fun _ h ↦ h.le
    filter_upwards [hev_ball, hev_strip, hev_η] with n hnb hns hnη
    exact (hQ_small n z ⟨hnb, hns⟩).le.trans (pow_le_pow_left₀ (by positivity) hnη n)
  · intro hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    let m : ℕ := max N 1
    have hp_K : slitPeak m ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right, slitPeak, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hle2 : ‖(Q m).eval (slitPeak m)‖ ≤ (2 : ℝ) ^ m := hN m (le_max_left N 1) _ hp_K
    have h2lt3 : (2 : ℝ) ^ m < (3 : ℝ) ^ m := by
      have hm1 : 1 ≤ m := le_max_right N 1
      exact pow_lt_pow_left₀ (by norm_num) (by positivity) (Nat.pos_of_ne_zero (by omega)).ne'
    linarith [hQ_big m]

end Witnesses

end Complex
