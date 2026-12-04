module

public import PaperLib.Analysis.Distribution.HelfferSjostrandFinite
public import PaperLib.Analysis.Distribution.OneDimDistribution

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Distribution.TestFunction.Convergence

/-!
# Boundary Helffer–Sjöstrand Pairings and Stieltjes Density Limits

This module proves the boundary Green/Fundamental Theorem of Calculus pairing identity for
`C_c^2(a, b)` functions and `(C_c^1(a, b))'` distributions against a holomorphic kernel
`h : ℂ → ℂ` on `ℂ \ ℝ` whose imaginary part converges uniformly on `[a, b]` to a continuous
function `g` as `y → 0⁺`, identifies the Stieltjes transform of an `L^1` nonnegative density
`volume.withDensity (fun t ↦ ENNReal.ofReal (f t))`, establishes uniform convergence of the
imaginary part of the Stieltjes transform for compactly supported `C^1` nonnegative densities, and
provides a nontrivial normalized bump witness instantiating the density, uniform boundary, and
distributional pairing results.

## Main declarations

* `Distribution.helfferSjostrand_pairing_eq_integral_of_tendsto_im`,
  `Distribution.pairing_eq_integral_of_tendsto_im_stieltjes`: boundary Green/FTC pairing identity
  when `y ↦ Im (h (x + i y))` converges uniformly on `[a, b]` to a continuous function `g`.
* `Distribution.resolventTransform_withDensity_ofReal`: identification of the Stieltjes transform
  of `volume.withDensity (fun t ↦ ENNReal.ofReal (f t))` for nonnegative `L^1` densities `f`.
* `Distribution.tendstoUniformly_im_resolventTransform_withDensity`: uniform boundary convergence of
  `y ↦ Im (resolventTransform μ_f (x + i y))` to `π * f` for nonnegative compactly supported `C^1`
  densities `f`.
* `Distribution.helfferSjostrand_testFunction_witness`: nontrivial smooth bump witness instantiating
  the density representation, uniform boundary limit, and boundary distributional pairing.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open ProbabilityTheory (almostAnalyticExt dbarAlmostAnalyticExt almostAnalyticExt_def)
open scoped ComplexConjugate ContDiff Distributions NNReal

namespace Distribution

/-! ### Stieltjes boundary Green/FTC pairing lemma -/

section BoundaryGreenPairing

private lemma continuous_ofReal_add_mul_I :
    Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop

private lemma hasCompactSupport_of_tsupport_subset_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf_supp : tsupport f ⊆ Ioo a b) : HasCompactSupport f := by
  by_cases hab : a ≤ b
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hf_supp.trans Ioo_subset_Icc_self)
  · have hts : tsupport f = ∅ :=
      eq_empty_of_subset_empty (hf_supp.trans (Ioo_eq_empty (by linarith)).subset)
    simp [HasCompactSupport, hts]

private lemma mollify_compact_contDiff {f : ℝ → ℝ} {a b : ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ∞) f) (hf_supp : tsupport f ⊆ Ioo a b) :
    ∃ (g : ℕ → ℝ → ℝ) (K : Set ℝ), IsCompact K ∧ K ⊆ Ioo a b ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ K) ∧
      ∀ k : ℕ, k ≤ q + 1 →
        TendstoUniformly (fun n ↦ iteratedFDeriv ℝ k (g n)) (iteratedFDeriv ℝ k f) atTop := by
  obtain ⟨g, K, hK, hKIoo, hg, hlim⟩ :=
    hf.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
      (hasCompactSupport_of_tsupport_subset_Ioo hf_supp) isOpen_Ioo hf_supp
  exact ⟨g, K, hK, hKIoo, hg, fun k hk ↦ hlim k (by exact_mod_cast hk)⟩

private lemma intervalIntegrable_outer_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → ℝ → E} {a b y₁ y₂ : ℝ} (hab : a ≤ b) (hy : y₁ ≤ y₂)
    (hφ : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc a b ×ˢ Icc y₁ y₂)) :
    IntervalIntegrable (fun y ↦ ∫ x in a..b, φ x y) volume y₁ y₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
  have hint := (hφ.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint
  simpa only [IntegrableOn, ← intervalIntegral.integral_of_le hab] using hint.integral_prod_right

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ᶠ i in l, ContinuousOn (F i) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hlim : TendstoUniformlyOn F g l (Icc a b)) :
    Tendsto (fun i ↦ ∫ x in a..b, F i x) l (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε; have hb : 0 < b - a + 1 := by linarith
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hlim (ε / (b - a + 1)) (by positivity)]
    with i hiF hi
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub
    (hiF.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab)]
  calc ‖∫ x in a..b, F i x - g x‖ ≤ ε / (b - a + 1) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [uIoc_of_le hab] at hx; rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
          exact (hi x (Ioc_subset_Icc_self hx)).le
    _ < ε / (b - a + 1) * (b - a + 1) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]; gcongr; linarith
    _ = ε := div_mul_cancel₀ _ hb.ne'

private lemma cauchy_deriv_bound_of_im_bound {h : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M) (hd : DifferentiableOn ℂ h (Metric.closedBall c R))
    (him : ∀ z ∈ Metric.closedBall c R, |(h z).im| ≤ M) : ‖deriv h c‖ ≤ 2 * M / R := by
  have h1 := hd.deriv_eq_smul_circleIntegral hR
  have h2 : (∮ z in C(c, R), h z) = 0 :=
    (hd.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hR.le
  simp only [circleIntegral, smul_eq_mul, circleMap_sub_center, deriv_circleMap] at h1 h2
  have hmem : ∀ θ, circleMap c R θ ∈ Metric.closedBall c R := fun θ ↦ by
    simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hR]
  let w : ℝ → ℂ := circleMap 0 R
  have hw_c : Continuous w := by continuity
  have hh_c : Continuous fun θ ↦ h (circleMap c R θ) :=
    hd.continuousOn.comp_continuous (by continuity) hmem
  have hw_ne : ∀ θ, w θ ≠ 0 := fun θ ↦ by
    rw [← norm_pos_iff, norm_circleMap_zero, abs_of_pos hR]; exact hR
  have hwi : Continuous fun θ ↦ w θ * I * h (circleMap c R θ) :=
    (hw_c.mul continuous_const).mul hh_c
  have hφ1 : IntervalIntegrable (fun θ ↦ w θ * I * (1 / w θ ^ 2 * h (circleMap c R θ)))
      volume 0 (2 * Real.pi) := ((hw_c.mul (continuous_const (y := I))).mul
    ((continuous_const.div (hw_c.pow 2) fun θ ↦ pow_ne_zero 2 (hw_ne θ)).mul
      hh_c)).intervalIntegrable _ _
  have hφ2s : IntervalIntegrable (fun θ ↦ (R⁻¹ : ℂ) ^ 2 * star (w θ * I * h (circleMap c R θ)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_star.comp hwi)).intervalIntegrable _ _
  have hconj2 : ∫ θ in (0 : ℝ)..2 * Real.pi,
      (R⁻¹ : ℂ) ^ 2 * star (w θ * I * h (circleMap c R θ)) = 0 := by
    have hs := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (hwi.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    change ∫ θ in (0 : ℝ)..2 * Real.pi, star (w θ * I * h (circleMap c R θ)) = star _ at hs
    rw [intervalIntegral.integral_const_mul, hs, h2, star_zero, mul_zero]
  have hcomb : (2 * Real.pi : ℂ) * I * deriv h c = ∫ θ in (0 : ℝ)..2 * Real.pi,
      (I * (R⁻¹ : ℂ) ^ 2) * star (w θ) * (h (circleMap c R θ) - star (h (circleMap c R θ))) := by
    rw [show (2 * Real.pi : ℂ) * I * deriv h c = (∫ θ in (0 : ℝ)..2 * Real.pi,
      w θ * I * (1 / w θ ^ 2 * h (circleMap c R θ))) + ∫ θ in (0 : ℝ)..2 * Real.pi,
      (R⁻¹ : ℂ) ^ 2 * star (w θ * I * h (circleMap c R θ)) by rw [h1, hconj2, add_zero],
      ← intervalIntegral.integral_add hφ1 hφ2s]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hinv : (w θ)⁻¹ = star (w θ) * (R⁻¹ : ℂ) ^ 2 := by
      apply mul_left_cancel₀ (hw_ne θ)
      rw [mul_inv_cancel₀ (hw_ne θ), ← mul_assoc, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_circleMap_zero, abs_of_pos hR]
      push_cast; field_simp [hR.ne']
    rw [show w θ * I * (1 / w θ ^ 2 * h (circleMap c R θ)) =
      (w θ * (1 / w θ ^ 2)) * I * h (circleMap c R θ) by ring,
      show w θ * (1 / w θ ^ 2) = (w θ)⁻¹ by field_simp [hw_ne θ], hinv]
    simp only [RCLike.star_def, map_mul, Complex.conj_I]; ring
  have hbd : ‖(2 * Real.pi : ℂ) * I * deriv h c‖ ≤ (2 * M / R) * (2 * Real.pi) := by
    rw [hcomb]; refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_pos (mul_pos two_pos Real.pi_pos)])
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_star, norm_circleMap_zero,
      abs_of_pos hR, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      RCLike.star_def, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two]
    calc (R⁻¹) ^ 2 * R * (2 * |(h (circleMap c R θ)).im|) ≤ (R⁻¹) ^ 2 * R * (2 * M) := by
          gcongr; exact him _ (hmem θ)
      _ = 2 * M / R := by field_simp [hR.ne']
  exact le_of_mul_le_mul_right (by rwa [show ‖(2 * Real.pi : ℂ) * I * deriv h c‖ =
    ‖deriv h c‖ * (2 * Real.pi) by simp [abs_of_pos Real.pi_pos, mul_comm]] at hbd)
    (mul_pos two_pos Real.pi_pos)

private lemma log_vertical_bound_of_im_bound {h : ℂ → ℂ} {a b a' b' η₁ M C₁ : ℝ}
    (hU : IsOpen {z : ℂ | z.im ≠ 0}) (hh : DifferentiableOn ℂ h {z : ℂ | z.im ≠ 0})
    (hη₁ : 0 < η₁) (hη₁_14 : η₁ ≤ 1 / 4) (hη₁_a : 2 * η₁ ≤ a' - a) (hη₁_b : 2 * η₁ ≤ b - b')
    (hM : 0 ≤ M) (him : ∀ x ∈ Icc a b, ∀ y ∈ Ioc (0 : ℝ) 1, |(h ((x : ℂ) + (y : ℂ) * I)).im| ≤ M)
    (hC₁ : ∀ x ∈ Icc a' b', ‖h ((x : ℂ) + (η₁ : ℂ) * I)‖ ≤ C₁)
    {x y : ℝ} (hx : x ∈ Icc a' b') (hy : y ∈ Ioc 0 η₁) :
    y * ‖h ((x : ℂ) + (y : ℂ) * I)‖ ≤ C₁ * y + 8 * M * Real.sqrt η₁ * Real.sqrt y := by
  have hball : ∀ t ∈ Icc y η₁, ∀ z ∈ Metric.closedBall ((x : ℂ) + (t : ℂ) * I) (t / 2),
      |z.re - x| ≤ t / 2 ∧ |z.im - t| ≤ t / 2 := fun t _ z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact ⟨by simpa using (Complex.abs_re_le_norm _).trans hz,
      by simpa using (Complex.abs_im_le_norm _).trans hz⟩
  have hd_bd : ∀ t ∈ Icc y η₁, ‖deriv h ((x : ℂ) + (t : ℂ) * I)‖ ≤ 4 * M / t := fun t ht ↦ by
    refine (cauchy_deriv_bound_of_im_bound (half_pos (lt_of_lt_of_le hy.1 ht.1)) hM
      (hh.mono fun z hz ↦ ne_of_gt <| by linarith [(abs_le.mp (hball t ht z hz).2).1, ht.1, hy.1])
      fun z hz ↦ ?_).trans_eq (by ring)
    have ⟨hr, hi⟩ := hball t ht z hz; rw [← Complex.re_add_im z]
    exact him z.re ⟨by linarith [(abs_le.mp hr).1, hx.1, ht.2],
      by linarith [(abs_le.mp hr).2, hx.2, ht.2]⟩ z.im
      ⟨by linarith [(abs_le.mp hi).1, ht.1, hy.1], by linarith [(abs_le.mp hi).2, ht.2, hη₁_14]⟩
  have hnorm_int : ‖h ((x : ℂ) + (η₁ : ℂ) * I) - h ((x : ℂ) + (y : ℂ) * I)‖ ≤
      4 * M * Real.log (η₁ / y) := by
    have hderiv_φ : ∀ t ∈ uIcc y η₁, HasDerivAt (fun s : ℝ ↦ h ((x : ℂ) + (s : ℂ) * I))
        (I * deriv h ((x : ℂ) + (t : ℂ) * I)) t := fun t ht ↦ by
      rw [uIcc_of_le hy.2] at ht
      have ht_ne : ((x : ℂ) + (t : ℂ) * I) ∈ {z : ℂ | z.im ≠ 0} := by
        simp [(lt_of_lt_of_le hy.1 ht.1).ne']
      simpa [Function.comp_def, smul_eq_mul, mul_comm I] using
        (((hh _ ht_ne).differentiableAt (hU.mem_nhds ht_ne)).hasDerivAt).scomp t
          (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (x : ℂ))
    have hderiv_cont : ContinuousOn (fun t : ℝ ↦ I * deriv h ((x : ℂ) + (t : ℂ) * I)) (Icc y η₁) :=
      continuousOn_const.mul ((hh.analyticOnNhd hU).deriv.continuousOn.comp
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        fun t ht ↦ by simp [(lt_of_lt_of_le hy.1 ht.1).ne'])
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_φ
      (hderiv_cont.intervalIntegrable_of_Icc hy.2)]
    calc ‖∫ t in y..η₁, I * deriv h ((x : ℂ) + (t : ℂ) * I)‖ ≤ ∫ t in y..η₁, 4 * M * t⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hy.2 (.of_forall fun t ht ↦ by
            rw [norm_mul, Complex.norm_I, one_mul]
            exact (hd_bd t ⟨ht.1.le, ht.2⟩).trans_eq (div_eq_mul_inv _ _))
            ((continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id (s := Icc y η₁))
              fun t ht ↦ (lt_of_lt_of_le hy.1 ht.1).ne')).intervalIntegrable_of_Icc hy.2)
      _ = 4 * M * Real.log (η₁ / y) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy.1 hη₁]
  have hsub_le : ‖h ((x : ℂ) + (y : ℂ) * I)‖ ≤ C₁ + 4 * M * Real.log (η₁ / y) := by
    have := norm_sub_le (h ((x : ℂ) + (η₁ : ℂ) * I))
      (h ((x : ℂ) + (η₁ : ℂ) * I) - h ((x : ℂ) + (y : ℂ) * I))
    rw [sub_sub_cancel] at this; linarith [hC₁ x hx]
  have hlog : y * Real.log (η₁ / y) ≤ 2 * Real.sqrt η₁ * Real.sqrt y := by
    have hdiv : 0 < η₁ / y := div_pos hη₁ hy.1
    have hle : Real.log (η₁ / y) ≤ 2 * Real.sqrt (η₁ / y) := by
      conv_lhs => rw [← Real.sq_sqrt hdiv.le]
      rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hdiv)]
    calc y * Real.log (η₁ / y) ≤ y * (2 * Real.sqrt (η₁ / y)) :=
          mul_le_mul_of_nonneg_left hle hy.1.le
      _ = 2 * Real.sqrt η₁ * (y / Real.sqrt y) := by rw [Real.sqrt_div hη₁.le]; ring
      _ = 2 * Real.sqrt η₁ * Real.sqrt y := by
          congr 1; rw [div_eq_iff (Real.sqrt_pos.mpr hy.1).ne', Real.mul_self_sqrt hy.1.le]
  calc y * ‖h ((x : ℂ) + (y : ℂ) * I)‖ ≤ y * (C₁ + 4 * M * Real.log (η₁ / y)) :=
        mul_le_mul_of_nonneg_left hsub_le hy.1.le
    _ ≤ C₁ * y + 8 * M * Real.sqrt η₁ * Real.sqrt y := by nlinarith

/-- Stieltjes boundary Green/FTC pairing identity for `C_c^2(a, b)` functions when
`y ↦ Im (h (x + i y))` converges uniformly on `[a, b]` to a continuous function `g`. -/
theorem helfferSjostrand_pairing_eq_integral_of_tendsto_im {f ψ : ℝ → ℝ} {h : ℂ → ℂ}
    {g : ℝ → ℝ} {a b : ℝ} (hf : ContDiff ℝ 2 f) (hf_supp : tsupport f ⊆ Ioo a b)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1)
    (hh_holo : DifferentiableOn ℂ h {z : ℂ | z.im ≠ 0})
    (hh_conj : ∀ z, h (star z) = star (h z)) (hg_cont : ContinuousOn g (Icc a b))
    (hh_lim : TendstoUniformlyOn (fun (y : ℝ) (x : ℝ) ↦ (h ((x : ℂ) + (y : ℂ) * I)).im)
      g (𝓝[>] (0 : ℝ)) (Icc a b)) :
    Integrable (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f ψ 1 p.1 p.2 *
        h ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∧
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt f ψ 1 p.1 p.2 * h ((p.1 : ℂ) + (p.2 : ℂ) * I) =
        ((Real.pi⁻¹ * ∫ x in Ioo a b, g x * f x : ℝ) : ℂ) := by
  by_cases hne : (tsupport f).Nonempty
  · have hK : IsCompact (tsupport f) := hasCompactSupport_of_tsupport_subset_Ioo hf_supp
    have hf2 : ContDiff ℝ (1 + 1 : ℕ∞) f := by rwa [show (1 + 1 : ℕ∞) = 2 from by norm_num]
    let a' := (a + sInf (tsupport f)) / 2; let b' := (sSup (tsupport f) + b) / 2
    have hu := hf_supp (hK.sInf_mem hne); have hv := hf_supp (hK.sSup_mem hne)
    have ha'b' : a' ≤ b' := by
      dsimp [a', b']; linarith [hu.1, hv.2, csInf_le_csSup hne hK.bddBelow hK.bddAbove]
    have hf_supp' : tsupport f ⊆ Ioo a' b' := fun x hx ↦
      ⟨by dsimp [a']; linarith [csInf_le hK.bddBelow hx, hu.1],
       by dsimp [b']; linarith [le_csSup hK.bddAbove hx, hv.2]⟩
    have hsub_ab : Icc a' b' ⊆ Icc a b := fun x hx ↦
      ⟨by dsimp [a'] at hx; linarith [hx.1, hu.1], by dsimp [b'] at hx; linarith [hx.2, hv.2]⟩
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    obtain ⟨δ', hδ', hδ'_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (Metric.tendstoUniformlyOn_iff.mp hh_lim 1 one_pos)
    let δ := min δ' (1 / 2); have hδ : 0 < δ := lt_min hδ' (by norm_num)
    have hU_open : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (Complex.continuous_im.continuousOn.comp (hh_holo.continuousOn.comp
        continuous_ofReal_add_mul_I.continuousOn fun p hp ↦ by
          simp [ne_of_gt (lt_of_lt_of_le hδ hp.2.1)]) (mapsTo_univ _ _) :
        ContinuousOn (fun p : ℝ × ℝ ↦ (h ((p.1 : ℂ) + (p.2 : ℂ) * I)).im) (Icc a b ×ˢ Icc δ 1))
    let M := max (max M₀ 0 + 1) (max M₁ 0); have hM_nn : 0 ≤ M := by positivity
    have him_bd : ∀ x ∈ Icc a b, ∀ y ∈ Ioc (0 : ℝ) 1,
        |(h ((x : ℂ) + (y : ℂ) * I)).im| ≤ M := fun x hx y hy ↦ by
      by_cases hyδ : y ≤ δ
      · have hd := hδ'_sub ⟨hy.1, hyδ.trans (min_le_left _ _)⟩ x hx
        rw [Real.dist_eq, abs_sub_comm] at hd
        have hM₀x := hM₀ x hx; rw [Real.norm_eq_abs] at hM₀x
        exact (by linarith [(abs_sub_abs_le_abs_sub _ (g x)).trans hd.le,
          hM₀x.trans (le_max_left M₀ 0)] :
          |(h ((x : ℂ) + (y : ℂ) * I)).im| ≤ max M₀ 0 + 1).trans (le_max_left _ _)
      · exact ((hM₁ (x, y) ⟨hx, ⟨le_of_not_ge hyδ, hy.2⟩⟩).trans (le_max_left _ _)).trans
          (le_max_right _ _)
    let η₁ := min (1 / 4 : ℝ) (min (a' - a) (b - b') / 2)
    have hη₁ : 0 < η₁ := lt_min (by norm_num)
      (half_pos (lt_min (by dsimp [a']; linarith [hu.1]) (by dsimp [b']; linarith [hv.2])))
    have hη₁_14 : η₁ ≤ 1 / 4 := min_le_left _ _
    have hη₁_a : 2 * η₁ ≤ a' - a := by
      linarith [min_le_right (1 / 4 : ℝ) (min (a' - a) (b - b') / 2), min_le_left (a' - a) (b - b')]
    have hη₁_b : 2 * η₁ ≤ b - b' := by
      linarith [min_le_right (1 / 4 : ℝ) (min (a' - a) (b - b') / 2),
        min_le_right (a' - a) (b - b')]
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh_holo.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun x _ ↦ by simp [hη₁.ne'] :
        ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + (η₁ : ℂ) * I)) (Icc a' b'))
    let C₁ := max C₀ 0; have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
    have hvert : ∀ x ∈ Icc a' b', ∀ y ∈ Ioc 0 η₁,
        y * ‖h ((x : ℂ) + (y : ℂ) * I)‖ ≤ C₁ * y + 8 * M * Real.sqrt η₁ * Real.sqrt y :=
      fun x hx y hy ↦ log_vertical_bound_of_im_bound hU_open hh_holo hη₁ hη₁_14 hη₁_a hη₁_b
        hM_nn him_bd (fun t ht ↦ (hC₀ t ht).trans (le_max_left _ _)) hx hy
    have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ h ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (Icc a' b' ×ˢ Ioc 0 1) := hh_holo.continuousOn.comp continuous_ofReal_add_mul_I.continuousOn
      fun p hp ↦ by simp [hp.2.1.ne']
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hH_cont.mono (Set.prod_mono Subset.rfl fun y hy ↦ ⟨lt_of_lt_of_le hη₁ hy.1, hy.2⟩) :
        ContinuousOn (fun p : ℝ × ℝ ↦ h ((p.1 : ℂ) + (p.2 : ℂ) * I)) (Icc a' b' ×ˢ Icc η₁ 1))
    let B := max (C₁ * η₁ + 8 * M * η₁) (max C₂ 0)
    have hH_bd : ∀ x ∈ Icc a' b', ∀ y ∈ Ioc (0 : ℝ) 1, y * ‖h ((x : ℂ) + (y : ℂ) * I)‖ ≤ B := by
      intro x hx y hy; by_cases hyη : y ≤ η₁
      · have : Real.sqrt η₁ * Real.sqrt y ≤ η₁ := (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hyη) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hη₁.le)
        exact ((hvert x hx y ⟨hy.1, hyη⟩).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hyη hC₁_nn])).trans (le_max_left _ _)
      · exact ((mul_le_of_le_one_left (norm_nonneg _) hy.2).trans ((hC₂ (x, y)
          ⟨hx, ⟨le_of_not_ge hyη, hy.2⟩⟩).trans (le_max_left _ _))).trans (le_max_right _ _)
    obtain ⟨hInt, hEq, hlim_y⟩ := helfferSjostrand_conj_integral
      (H := fun x y ↦ h ((x : ℂ) + (y : ℂ) * I))
      (B_H := B) ha'b' le_rfl hf2 hf_supp' hψ hψ_even hψ_one hψ_supp hH_cont hH_bd fun x _ y _ ↦ by
        rw [show ((x : ℂ) + (-y : ℝ) * I) = star ((x : ℂ) + (y : ℂ) * I) by simp, hh_conj]
    have hψ1 : ψ 1 = 0 := image_eq_zero_of_notMem_tsupport fun k ↦ (hψ_supp k).2.ne rfl
    have hev : (fun ε ↦ ∫ y in ε..1, ∫ x in a'..b',
        (dbarAlmostAnalyticExt f ψ 1 x y * h ((x : ℂ) + (y : ℂ) * I)).re) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∫ x in a'..b', (f x * (h ((x : ℂ) + (ε : ℂ) * I)).im +
          ε * deriv f x * (h ((x : ℂ) + (ε : ℂ) * I)).re) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun ε hε ↦ ?_
      have hε1 : ε ≤ 1 := by linarith [hε.2]
      have hrec := helfferSjostrand_holomorphic_rectangle_finReg ha'b' hε1 (q := 1) hf2 hf_supp'
        hψ hU_open hh_holo fun x _ y hy ↦ by simp [(lt_of_lt_of_le hε.1 hy.1).ne']
      have hF_box : ContinuousOn (fun p : ℝ × ℝ ↦
          dbarAlmostAnalyticExt f ψ 1 p.1 p.2 * h ((p.1 : ℂ) + (p.2 : ℂ) * I))
          (Icc a' b' ×ˢ Icc ε 1) :=
        (continuous_dbarAlmostAnalyticExt_finReg hf2 (hψ.of_le (by simp))).continuousOn.mul
          (hH_cont.mono (Set.prod_mono Subset.rfl fun y hy ↦ ⟨lt_of_lt_of_le hε.1 hy.1, hy.2⟩))
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        (intervalIntegrable_outer_of_continuousOn
          (φ := fun x y ↦ dbarAlmostAnalyticExt f ψ 1 x y * h ((x : ℂ) + (y : ℂ) * I))
          ha'b' hε1 hF_box)
      simp only [Complex.reCLM_apply] at hcomm
      have hinner : ∫ y in ε..1, (∫ x in a'..b',
          dbarAlmostAnalyticExt f ψ 1 x y * h ((x : ℂ) + (y : ℂ) * I)).re =
          ∫ y in ε..1, ∫ x in a'..b',
            (dbarAlmostAnalyticExt f ψ 1 x y * h ((x : ℂ) + (y : ℂ) * I)).re :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hε1] at hy
          simpa using (Complex.reCLM.intervalIntegral_comp_comm ((hF_box.comp
            (continuous_id.prodMk continuous_const).continuousOn
              fun x hx ↦ ⟨hx, hy⟩).intervalIntegrable_of_Icc ha'b')).symm
      have h1c : ∀ y₀ ∈ Ioc (0 : ℝ) 1, ContinuousOn (fun x : ℝ ↦
          almostAnalyticExt f ψ 1 x y₀ * h ((x : ℂ) + (y₀ : ℂ) * I)) (Icc a' b') :=
        fun y₀ hy₀ ↦ (continuous_almostAnalyticExt_finReg hf2 y₀).continuousOn.mul
          (hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hy₀⟩)
      have hcim := Complex.imCLM.intervalIntegral_comp_comm
        (((h1c 1 ⟨zero_lt_one, le_rfl⟩).intervalIntegrable_of_Icc (μ := volume) ha'b').sub
          ((h1c ε ⟨hε.1, hε1⟩).intervalIntegrable_of_Icc (μ := volume) ha'b'))
      simp only [Complex.imCLM_apply] at hcim; dsimp only
      rw [← hinner, hcomm, congrArg Complex.re hrec]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      rw [← hcim, ← intervalIntegral.integral_neg]
      have hψe : ψ ε = 1 := hψ_one ε ⟨by linarith [hε.1], hε.2.le⟩
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have h1 : almostAnalyticExt f ψ 1 x 1 = 0 := by simp [almostAnalyticExt_def, hψ1]
      have h2 : almostAnalyticExt f ψ 1 x ε =
          (f x : ℂ) + ((deriv f x : ℝ) : ℂ) * ((ε : ℂ) * I) := by
        simp [almostAnalyticExt_def, hψe, Finset.sum_range_succ]
      rw [h1, h2, zero_mul, zero_sub, Complex.neg_im, neg_neg]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hf_cont : ContinuousOn f (Icc a' b') := hf.continuous.continuousOn
    have hdf_cont : ContinuousOn (deriv f) (Icc a' b') :=
      (hf.continuous_deriv (by norm_num)).continuousOn
    obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    obtain ⟨Mdf0, hMdf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf_cont
    let Mf := max Mf0 0; let Mdf := max Mdf0 0
    have hrect_lim : Tendsto (fun ε ↦ ∫ y in ε..1, ∫ x in a'..b',
        (dbarAlmostAnalyticExt f ψ 1 x y * h ((x : ℂ) + (y : ℂ) * I)).re)
        (𝓝[>] 0) (𝓝 (∫ x in a'..b', g x * f x)) := by
      refine Tendsto.congr' hev.symm (tendsto_intervalIntegral_of_tendstoUniformlyOn ha'b' ?_
        ((hg_cont.mono hsub_ab).mul hf_cont) ?_)
      · filter_upwards [Ioo_mem_nhdsGT hη₁] with ε hεη
        have hhx : ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + (ε : ℂ) * I)) (Icc a' b') :=
          hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun x hx ↦ ⟨hx, ⟨hεη.1, hεη.2.le.trans (hη₁_14.trans (by norm_num))⟩⟩
        exact (hf_cont.mul (Complex.continuous_im.continuousOn.comp hhx (mapsTo_univ _ _))).add
          ((continuousOn_const.mul hdf_cont).mul
            (Complex.continuous_re.continuousOn.comp hhx (mapsTo_univ _ _)))
      · rw [Metric.tendstoUniformlyOn_iff]; intro τ hτ
        let D := Mf + Mdf + 1; have hD : 0 < D := by positivity
        have h2lim : Tendsto (fun ε : ℝ ↦ C₁ * ε + 8 * M * Real.sqrt η₁ * Real.sqrt ε)
            (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
            C₁ * ε + 8 * M * Real.sqrt η₁ * Real.sqrt ε).continuousAt (x := 0)).tendsto.mono_left
            nhdsWithin_le_nhds
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hh_lim.mono hsub_ab) (τ / (2 * D))
          (by positivity), h2lim.eventually (gt_mem_nhds (by positivity : 0 < τ / (2 * D))),
          Ioo_mem_nhdsGT hη₁] with ε hε1 hε2 hεη x hx
        rw [Real.dist_eq, abs_sub_comm, show f x * (h ((x : ℂ) + (ε : ℂ) * I)).im +
            ε * deriv f x * (h ((x : ℂ) + (ε : ℂ) * I)).re - g x * f x =
            f x * ((h ((x : ℂ) + (ε : ℂ) * I)).im - g x) +
              deriv f x * (ε * (h ((x : ℂ) + (ε : ℂ) * I)).re) by ring]
        have hA : |f x * ((h ((x : ℂ) + (ε : ℂ) * I)).im - g x)| ≤ Mf * (τ / (2 * D)) := by
          rw [abs_mul]; refine mul_le_mul ((hMf0 x hx).trans (le_max_left _ _)) ?_
            (abs_nonneg _) (le_max_right _ _)
          rw [← Real.dist_eq, dist_comm]; exact (hε1 x hx).le
        have hB : |deriv f x * (ε * (h ((x : ℂ) + (ε : ℂ) * I)).re)| ≤ Mdf * (τ / (2 * D)) := by
          rw [abs_mul]; refine mul_le_mul ((hMdf0 x hx).trans (le_max_left _ _)) ?_
            (abs_nonneg _) (le_max_right _ _)
          calc |ε * (h ((x : ℂ) + (ε : ℂ) * I)).re| = ε * |(h ((x : ℂ) + (ε : ℂ) * I)).re| := by
                rw [abs_mul, abs_of_pos hεη.1]
            _ ≤ ε * ‖h ((x : ℂ) + (ε : ℂ) * I)‖ :=
                mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hεη.1.le
            _ ≤ τ / (2 * D) := (hvert x hx ε ⟨hεη.1, hεη.2.le⟩).trans hε2.le
        have hsum : (Mf + Mdf) * (τ / (2 * D)) < τ := by
          rw [show (Mf + Mdf) * (τ / (2 * D)) = τ * ((Mf + Mdf) / (2 * D)) by ring]
          refine mul_lt_of_lt_one_right hτ ?_; rw [div_lt_one (by positivity)]; dsimp [D]
          linarith [le_max_right Mf0 0, le_max_right Mdf0 0]
        exact ((abs_add_le _ _).trans (by linarith)).trans_lt hsum
    have h_int_eq : ∫ x in a'..b', g x * f x = ∫ x in Ioo a b, g x * f x := by
      rw [intervalIntegral.integral_of_le ha'b', ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioo]
      congr 1; ext x; by_cases hx : x ∈ Ioc a' b'
      · simp [hx, show x ∈ Ioo a b from ⟨by dsimp [a'] at hx; linarith [hx.1, hu.1],
          by dsimp [b'] at hx; linarith [hx.2, hv.2]⟩]
      · by_cases hx2 : x ∈ Ioo a b
        · simp [hx, hx2, image_eq_zero_of_notMem_tsupport fun k ↦
            hx (Ioo_subset_Ioc_self (hf_supp' k))]
        · simp [hx, hx2]
    refine ⟨hInt, ?_⟩; rw [hEq, (tendsto_nhds_unique hlim_y hrect_lim).trans h_int_eq]
  · rw [not_nonempty_iff_eq_empty] at hne
    have hf0 : ∀ x, f x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])
    simp_rw [fun p : ℝ × ℝ ↦ show dbarAlmostAnalyticExt f ψ 1 p.1 p.2 *
      h ((p.1 : ℂ) + (p.2 : ℂ) * I) = 0 by
      rw [dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport (by simp [hne]), zero_mul], hf0]; simp

/-- Boundary Green/FTC representation for a `(C_c^1(a, b))'` distribution whose pairing with
`C_c^2(a, b)` test functions is given by Helffer–Sjöstrand against a holomorphic kernel `h` whose
imaginary part converges uniformly on `[a, b]` to a continuous function `g`. -/
theorem pairing_eq_integral_of_tendsto_im_stieltjes {a b : ℝ} {ψ : ℝ → ℝ} {h : ℂ → ℂ}
    {g : ℝ → ℝ} (φ : 𝓓^{1}(⟨Ioo a b, isOpen_Ioo⟩, ℝ) →L[ℝ] ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hψ_one : ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1)
    (hψ_supp : tsupport ψ ⊆ Ioo (-1) 1)
    (hh_holo : DifferentiableOn ℂ h {z : ℂ | z.im ≠ 0}) (hh_conj : ∀ z, h (star z) = star (h z))
    (hg_cont : ContinuousOn g (Icc a b))
    (hh_lim : TendstoUniformlyOn (fun (y : ℝ) (x : ℝ) ↦ (h ((x : ℂ) + (y : ℂ) * I)).im)
      g (𝓝[>] (0 : ℝ)) (Icc a b))
    (hφ : ∀ u : 𝓓^{2}(⟨Ioo a b, isOpen_Ioo⟩, ℝ),
      (φ (TestFunction.monoCLM ℝ u) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt u ψ 1 p.1 p.2 * h ((p.1 : ℂ) + (p.2 : ℂ) * I))
    (f : 𝓓^{1}(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    φ f = Real.pi⁻¹ * ∫ x in Ioo a b, g x * f x := by
  by_cases hab : a ≤ b
  · obtain ⟨u_raw, K, hK, hKIoo, hu_sm, hu_lim⟩ :=
      mollify_compact_contDiff (q := 0) (by simpa using f.contDiff) f.tsupport_subset
    let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
    let u : ℕ → 𝓓^{2}(Ω, ℝ) := fun n ↦
      ⟨u_raw n, (hu_sm n).1.of_le (by simp),
       hK.of_isClosed_subset (isClosed_tsupport _) (hu_sm n).2, (hu_sm n).2.trans hKIoo⟩
    let v : ℕ → 𝓓^{1}(Ω, ℝ) := fun n ↦ TestFunction.monoCLM ℝ (u n)
    have hv_coe : ∀ n, (v n : ℝ → ℝ) = u_raw n := fun n ↦ by
      rw [show (v n : ℝ → ℝ) = ⇑(TestFunction.monoCLM ℝ (u n)) from rfl, TestFunction.monoCLM_apply]
      split_ifs with hcond <;> [rfl; exact (hcond ⟨by norm_num, le_rfl⟩).elim]
    have hφ_lim : Tendsto (fun n ↦ φ (v n)) atTop (𝓝 (φ f)) :=
      (φ.continuous.tendsto f).comp (TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK
        hKIoo (fun n ↦ by rw [hv_coe]; exact (hu_sm n).2) fun k hk ↦ by
          simpa [hv_coe] using hu_lim k (by exact_mod_cast hk))
    have hφ_eq : ∀ n, φ (v n) = Real.pi⁻¹ * ∫ x in Ioo a b, g x * u_raw n x := fun n ↦ by
      obtain ⟨_, h2⟩ := helfferSjostrand_pairing_eq_integral_of_tendsto_im
        (by simpa using (u n).contDiff) (u n).tsupport_subset hψ hψ_even hψ_one hψ_supp
        hh_holo hh_conj hg_cont hh_lim
      exact Complex.ofReal_injective ((hφ (u n)).trans h2)
    obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    let Mg := max Mg0 0
    have hint_lim : Tendsto (fun n ↦ Real.pi⁻¹ * ∫ x in Ioo a b, g x * u_raw n x) atTop
        (𝓝 (Real.pi⁻¹ * ∫ x in Ioo a b, g x * f x)) := by
      refine Tendsto.const_mul Real.pi⁻¹ ?_
      have heq_Ioo : ∀ φ' : ℝ → ℝ, (∀ x ∉ Ioo a b, φ' x = 0) →
          ∫ x in Ioo a b, g x * φ' x = ∫ x in a..b, g x * φ' x := fun _ _ ↦ by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      rw [heq_Ioo f fun x hx ↦ image_eq_zero_of_notMem_tsupport fun k ↦ hx (f.tsupport_subset k)]
      simp_rw [fun n ↦ heq_Ioo (u_raw n) fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun k ↦ hx (hKIoo ((hu_sm n).2 k))]
      refine tendsto_intervalIntegral_of_tendstoUniformlyOn hab
        (.of_forall fun n ↦ hg_cont.mul (hu_sm n).1.continuous.continuousOn)
        (hg_cont.mul f.contDiff.continuous.continuousOn) ?_
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp (hu_lim 0 (Nat.zero_le _))
        (ε / (Mg + 1)) (div_pos hε (by positivity))] with n hn x hx
      have h0 : |u_raw n x - f x| ≤ ε / (Mg + 1) := by
        have hn' := (hn x).le; rw [dist_comm, dist_eq_norm] at hn'
        exact (by simpa [iteratedFDeriv_zero_apply, Real.norm_eq_abs] using
          ((iteratedFDeriv ℝ 0 (u_raw n) x - iteratedFDeriv ℝ 0 f x).le_opNorm 0) :
          |u_raw n x - f x| ≤ ‖iteratedFDeriv ℝ 0 (u_raw n) x - iteratedFDeriv ℝ 0 f x‖).trans hn'
      rw [Real.dist_eq, abs_sub_comm, show g x * u_raw n x - g x * f x =
          g x * (u_raw n x - f x) by ring, abs_mul]
      calc |g x| * |u_raw n x - f x| ≤ Mg * (ε / (Mg + 1)) :=
            mul_le_mul ((hMg0 x hx).trans (le_max_left _ _)) h0 (abs_nonneg _) (le_max_right _ _)
        _ < (Mg + 1) * (ε / (Mg + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact tendsto_nhds_unique hφ_lim (hint_lim.congr fun n ↦ (hφ_eq n).symm)
  · have hIoo : Ioo a b = ∅ := Ioo_eq_empty (by linarith)
    have hf0 : f = 0 := by ext x; exact image_eq_zero_of_notMem_tsupport (by
      have := f.tsupport_subset; simp [hIoo] at this; simp [this])
    simp [hf0, hIoo]

end BoundaryGreenPairing

/-! ### Stieltjes boundary limits of compactly supported `C^1` densities and witness -/

section StieltjesDensityBoundary

private lemma integrable_poissonKernel {x y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦ y / ((t - x) ^ 2 + y ^ 2)) := by
  have h1 : Integrable (fun t : ℝ ↦ y⁻¹ * (1 + (y⁻¹ * (t - x)) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy.ne')).comp_sub_right x).const_mul
      y⁻¹
  refine h1.congr (.of_forall fun t ↦ ?_)
  field_simp [hy.ne']; ring

private lemma integral_poissonKernel {x y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, y / ((t - x) ^ 2 + y ^ 2) = Real.pi := by
  have heq : (fun t : ℝ ↦ y / ((t - x) ^ 2 + y ^ 2)) =
      fun t : ℝ ↦ y⁻¹ * (1 + (y⁻¹ * (t - x)) ^ 2)⁻¹ := funext fun t ↦ by
    field_simp [hy.ne']; ring
  rw [heq, integral_const_mul]
  have hshift : ∫ t : ℝ, (1 + (y⁻¹ * (t - x)) ^ 2)⁻¹ = ∫ u : ℝ, (1 + (y⁻¹ * u) ^ 2)⁻¹ :=
    integral_sub_right_eq_self (fun u : ℝ ↦ (1 + (y⁻¹ * u) ^ 2)⁻¹) x
  rw [hshift, Measure.integral_comp_mul_left (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) y⁻¹,
    integral_univ_inv_one_add_sq, smul_eq_mul, inv_inv, abs_of_pos hy,
    inv_mul_cancel_left₀ hy.ne']

private lemma integral_compl_Icc_poissonKernel {x y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, (Icc (x - Real.sqrt y) (x + Real.sqrt y))ᶜ.indicator
        (fun t : ℝ ↦ y / ((t - x) ^ 2 + y ^ 2)) t ≤ 2 * Real.sqrt y := by
  let P : ℝ → ℝ := fun t ↦ y / ((t - x) ^ 2 + y ^ 2)
  let S : Set ℝ := Icc (x - Real.sqrt y) (x + Real.sqrt y)
  have hP_int := integrable_poissonKernel (x := x) hy
  have hsplit := integral_add_compl (s := S) measurableSet_Icc hP_int
  have hS_int : ∫ t in S, P t = 2 * Real.arctan (1 / Real.sqrt y) := by
    have hle : x - Real.sqrt y ≤ x + Real.sqrt y := by linarith [Real.sqrt_nonneg y]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hderiv : ∀ t ∈ uIcc (x - Real.sqrt y) (x + Real.sqrt y),
        HasDerivAt (fun s : ℝ ↦ Real.arctan ((s - x) / y)) (P t) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ (s - x) / y) y⁻¹ t := by
        simpa using ((hasDerivAt_id t).sub_const x).div_const y
      convert hd.arctan using 1
      dsimp only [P]; field_simp [hy.ne']; ring
    have hcont : Continuous P := continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun _ ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hdiv : Real.sqrt y / y = 1 / Real.sqrt y := by
      rw [div_eq_div_iff hy.ne' (Real.sqrt_ne_zero'.mpr hy), one_mul, ← sq, Real.sq_sqrt hy.le]
    rw [add_sub_cancel_left, sub_sub_cancel_left, neg_div, Real.arctan_neg, hdiv]; ring
  rw [integral_indicator measurableSet_Icc.compl]
  have hcompl_eq : ∫ t in Sᶜ, P t = 2 * Real.arctan (Real.sqrt y) := by
    have hp : ∫ t : ℝ, P t = Real.pi := integral_poissonKernel hy
    have harctan : Real.arctan (1 / Real.sqrt y) = Real.pi / 2 - Real.arctan (Real.sqrt y) := by
      rw [one_div]; exact Real.arctan_inv_of_pos (Real.sqrt_pos.mpr hy)
    linarith [hsplit, hS_int, hp, harctan]
  rw [hcompl_eq]
  exact mul_le_mul_of_nonneg_left (Real.arctan_le_self (Real.sqrt_nonneg y)) (by norm_num)

/-- For a nonnegative integrable density `f : ℝ → ℝ`, the Stieltjes (resolvent) transform of
`volume.withDensity (fun t ↦ ENNReal.ofReal (f t))` agrees off `ℝ` with
`∫ t : ℝ, (f t : ℂ) / ((t : ℂ) - z)`. -/
theorem resolventTransform_withDensity_ofReal {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : Integrable f) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (f t : ℂ) / ((t : ℂ) - z)) ∧
      resolventTransform (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) z =
        ∫ t : ℝ, (f t : ℂ) / ((t : ℂ) - z) := by
  have hint : Integrable (fun t : ℝ ↦ (f t : ℂ) / ((t : ℂ) - z)) := by
    refine (hf_int.norm.const_mul |z.im|⁻¹).mono' ?_ (.of_forall fun t ↦ ?_)
    · exact ((Complex.ofRealCLM.integrable_comp hf_int).aestronglyMeasurable.mul
        (Complex.continuous_resolvent_real hz).aestronglyMeasurable).congr
        (.of_forall fun t ↦ by simp [resolvent, div_eq_mul_inv])
    · rw [div_eq_mul_inv, norm_mul, Complex.norm_real, mul_comm |z.im|⁻¹]
      exact mul_le_mul_of_nonneg_left
        (by simpa [resolvent] using Complex.norm_resolvent_real_le z t hz) (norm_nonneg _)
  refine ⟨hint, ?_⟩
  rw [resolventTransform_apply]
  change (∫ x : ℝ, resolvent z x ∂volume.withDensity (ENNReal.ofReal ∘ f)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hf_int.aestronglyMeasurable.aemeasurable) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Function.comp_apply, ENNReal.toReal_ofReal (hf_nn t), Complex.real_smul, resolvent,
    Ring.inverse_eq_inv', Complex.coe_algebraMap, div_eq_mul_inv]

/-- Uniform boundary convergence on `ℝ` of `y ↦ Im (resolventTransform μ_f (x + i y))` to
`π * f x` as `y → 0⁺` for any nonnegative compactly supported `C^1` density `f : ℝ → ℝ`. -/
theorem tendstoUniformly_im_resolventTransform_withDensity {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_cd : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f) :
    TendstoUniformly
      (fun (y : ℝ) (x : ℝ) ↦
        (resolventTransform (volume.withDensity fun t ↦ ENNReal.ofReal (f t))
          ((x : ℂ) + (y : ℂ) * I)).im)
      (fun x ↦ Real.pi * f x) (𝓝[>] (0 : ℝ)) := by
  let μ := volume.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hf_int : Integrable f := hf_cd.continuous.integrable_of_hasCompactSupport hf_supp
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M₀, hM₀⟩ := hf_cd.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hf_supp.comp_left norm_zero)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hf_bd : ∀ t : ℝ, |f t| ≤ M := fun t ↦
    (by simpa [Real.norm_eq_abs] using hM₀ (mem_range_self t) : |f t| ≤ M₀).trans (le_max_left _ _)
  obtain ⟨L₀, hL₀⟩ := (hf_cd.continuous_deriv le_rfl).norm.bddAbove_range_of_hasCompactSupport
    (hf_supp.deriv.comp_left norm_zero)
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hf_lip : ∀ t x : ℝ, |f t - f x| ≤ L * |t - x| := fun t x ↦ by
    have hdrv : ∀ s : ℝ, ‖deriv f s‖ ≤ L := fun s ↦
      (hL₀ (mem_range_self s)).trans (le_max_left _ _)
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ hf_cd.differentiable (by norm_num) s) (fun s _ ↦ hdrv s)
      convex_univ (mem_univ x) (mem_univ t)
  have hC_lim : Tendsto (fun y : ℝ ↦ (L * Real.pi + 4 * M) * Real.sqrt y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).const_mul
      (L * Real.pi + 4 * M)).tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [self_mem_nhdsWithin, hC_lim.eventually (gt_mem_nhds hε)] with y hy hy_bd x
  have hy_pos : 0 < y := hy
  let P : ℝ → ℝ := fun t ↦ y / ((t - x) ^ 2 + y ^ 2)
  have hP_nn : ∀ t, 0 ≤ P t := fun _ ↦ div_nonneg hy_pos.le (by positivity)
  have hP_int : Integrable P := integrable_poissonKernel hy_pos
  have hP_pi : ∫ t : ℝ, P t = Real.pi := integral_poissonKernel hy_pos
  have him_eq : (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).im = ∫ t : ℝ, f t * P t := by
    rw [im_resolventTransform]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]
    change ∫ t : ℝ, y / ((t - x) ^ 2 + y ^ 2) ∂volume.withDensity (ENNReal.ofReal ∘ f) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        hf_int.aestronglyMeasurable.aemeasurable) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [ENNReal.toReal_ofReal (hf_nn t), P, smul_eq_mul]
  have hfP_int : Integrable (fun t : ℝ ↦ f t * P t) :=
    hP_int.bdd_mul hf_cd.continuous.aestronglyMeasurable (.of_forall fun t ↦ by
      simpa [Real.norm_eq_abs] using hf_bd t)
  have hfxP_int : Integrable (fun t : ℝ ↦ f x * P t) := hP_int.const_mul (f x)
  have hdiff : (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).im - Real.pi * f x =
      ∫ t : ℝ, (f t - f x) * P t := by
    rw [him_eq, show Real.pi * f x = ∫ t : ℝ, f x * P t by
      rw [integral_const_mul, hP_pi, mul_comm], ← integral_sub hfP_int hfxP_int]
    refine integral_congr_ae (.of_forall fun t ↦ by ring)
  let S : Set ℝ := Icc (x - Real.sqrt y) (x + Real.sqrt y)
  have hdom : ∀ t : ℝ, ‖(f t - f x) * P t‖ ≤
      (L * Real.sqrt y) * P t + (2 * M) * Sᶜ.indicator P t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nn t)]
    by_cases ht : t ∈ S
    · have hdist : |t - x| ≤ Real.sqrt y := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : |f t - f x| ≤ L * Real.sqrt y :=
        (hf_lip t x).trans (mul_le_mul_of_nonneg_left hdist hL_nn)
      have h2 : 0 ≤ (2 * M) * Sᶜ.indicator P t :=
        mul_nonneg (by linarith) (Set.indicator_nonneg (fun s _ ↦ hP_nn s) t)
      linarith [mul_le_mul_of_nonneg_right h1 (hP_nn t)]
    · rw [Set.indicator_of_mem ht]
      have h1 : |f t - f x| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hf_bd t, hf_bd x])
      have h2 : 0 ≤ (L * Real.sqrt y) * P t :=
        mul_nonneg (mul_nonneg hL_nn (Real.sqrt_nonneg y)) (hP_nn t)
      linarith [mul_le_mul_of_nonneg_right h1 (hP_nn t)]
  have hint_dom : Integrable (fun t : ℝ ↦ (L * Real.sqrt y) * P t +
      (2 * M) * Sᶜ.indicator P t) :=
    (hP_int.const_mul (L * Real.sqrt y)).add
      ((hP_int.indicator measurableSet_Icc.compl).const_mul (2 * M))
  have hnorm_le : ‖∫ t : ℝ, (f t - f x) * P t‖ ≤ (L * Real.pi + 4 * M) * Real.sqrt y := by
    calc ‖∫ t : ℝ, (f t - f x) * P t‖
        ≤ ∫ t : ℝ, (L * Real.sqrt y) * P t + (2 * M) * Sᶜ.indicator P t :=
          norm_integral_le_of_norm_le hint_dom (.of_forall hdom)
      _ = (L * Real.sqrt y) * (∫ t : ℝ, P t) + (2 * M) * ∫ t : ℝ, Sᶜ.indicator P t := by
          rw [integral_add (hP_int.const_mul _)
            ((hP_int.indicator measurableSet_Icc.compl).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (L * Real.sqrt y) * Real.pi + (2 * M) * (2 * Real.sqrt y) := by
          rw [hP_pi]
          gcongr
          exact integral_compl_Icc_poissonKernel hy_pos
      _ = (L * Real.pi + 4 * M) * Real.sqrt y := by ring
  rw [dist_comm, Real.dist_eq, hdiff]
  calc |∫ t : ℝ, (f t - f x) * P t|
      = ‖∫ t : ℝ, (f t - f x) * P t‖ := (Real.norm_eq_abs _).symm
    _ ≤ (L * Real.pi + 4 * M) * Real.sqrt y := hnorm_le
    _ < ε := hy_bd

/-- Nontrivial witness instantiating the Stieltjes density representation, uniform boundary limit
on `[-1, 1]`, finite-regularity boundary Green/FTC pairing, and `(C_c^1(-1, 1))'` distributional
representation on a smooth compactly supported plateau bump function. -/
theorem helfferSjostrand_testFunction_witness :
    ∃ (f ψ : ℝ → ℝ) (φ : 𝓓^{1}(⟨Ioo (-1) 1, isOpen_Ioo⟩, ℝ) →L[ℝ] ℝ)
      (μ : Measure ℝ),
      ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo (-1) 1 ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
        (∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), f t = 1) ∧
        ContDiff ℝ ∞ ψ ∧ (∀ y, ψ (-y) = ψ y) ∧
        (∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ψ y = 1) ∧ tsupport ψ ⊆ Ioo (-1) 1 ∧
        IsFiniteMeasure μ ∧ μ ≠ 0 ∧
        (∀ z : ℂ, z.im ≠ 0 →
          resolventTransform μ z = ∫ t : ℝ, (f t : ℂ) / ((t : ℂ) - z)) ∧
        TendstoUniformlyOn
          (fun (y : ℝ) (x : ℝ) ↦ (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).im)
          (fun x ↦ Real.pi * f x) (𝓝[>] (0 : ℝ)) (Icc (-1) 1) ∧
        (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
            dbarAlmostAnalyticExt f ψ 1 p.1 p.2 *
              resolventTransform μ ((p.1 : ℂ) + (p.2 : ℂ) * I) =
          ((∫ x in Ioo (-1) 1, f x * f x : ℝ) : ℂ) ∧
        (∀ u : 𝓓^{1}(⟨Ioo (-1) 1, isOpen_Ioo⟩, ℝ),
          φ u = Real.pi⁻¹ * ∫ x in Ioo (-1) 1, (Real.pi * f x) * u x) ∧
        0 < ∫ x in Ioo (-1) 1, f x * f x := by
  obtain ⟨f, _, hf_sm, hf_even, hf_rng, hf_one, hf_supp, _, _⟩ :=
    exists_smooth_plateau_cutoff_finReg
  let μ : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hf_cs : HasCompactSupport f := hasCompactSupport_of_tsupport_subset_Ioo hf_supp
  have hf_int : Integrable f := hf_sm.continuous.integrable_of_hasCompactSupport hf_cs
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun t ↦ (hf_rng t).1)]
    exact ENNReal.ofReal_lt_top⟩
  have hIcc_sub : Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Ioo (-1) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsq_pos : 0 < ∫ x in Ioo (-1) 1, f x * f x := by
    have hint_Ioo : IntegrableOn (fun x : ℝ ↦ f x * f x) (Ioo (-1) 1) :=
      (hf_int.bdd_mul hf_sm.continuous.aestronglyMeasurable
        (.of_forall fun t ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hf_rng t).1] using
          (hf_rng t).2)).integrableOn
    have hmono : ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2), f x * f x ≤
        ∫ x in Ioo (-1) 1, f x * f x :=
      setIntegral_mono_set hint_Ioo (.of_forall fun x ↦ mul_nonneg (hf_rng x).1 (hf_rng x).1)
        hIcc_sub.eventuallySubset
    have heq1 : ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2), f x * f x = 1 := by
      have hcon : ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2), f x * f x =
          ∫ _ in Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by simp [hf_one x hx]
      rw [hcon, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hz : μ (Icc (-(1 / 2 : ℝ)) (1 / 2)) = 0 := by simp [h0]
    have hl : μ (Icc (-(1 / 2 : ℝ)) (1 / 2)) = 1 := by
      rw [withDensity_apply _ measurableSet_Icc]
      trans ∫⁻ _ in Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ENNReal)
      · exact setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by simp [hf_one x hx]
      · rw [setLIntegral_const, Real.volume_Icc]
        norm_num
    rw [hl] at hz
    exact one_ne_zero hz
  have hh_lim : TendstoUniformlyOn
      (fun (y : ℝ) (x : ℝ) ↦ (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).im)
      (fun x ↦ Real.pi * f x) (𝓝[>] (0 : ℝ)) (Icc (-1) 1) :=
    (tendstoUniformly_im_resolventTransform_withDensity (fun t ↦ (hf_rng t).1)
      (hf_sm.of_le (by simp)) hf_cs).tendstoUniformlyOn
  have hh_holo : DifferentiableOn ℂ (resolventTransform μ) {z : ℂ | z.im ≠ 0} :=
    analyticOn_resolventTransform.differentiableOn.mono fun z hz ⟨t, _, htz⟩ ↦
      hz (by simpa using (congrArg Complex.im htz).symm)
  have hh_conj : ∀ z : ℂ, resolventTransform μ (star z) = star (resolventTransform μ z) :=
    fun z ↦ by simp [RCLike.star_def]
  have hg_cont : ContinuousOn (fun x : ℝ ↦ Real.pi * f x) (Icc (-1) 1) :=
    (continuous_const.mul hf_sm.continuous).continuousOn
  obtain ⟨_, hpair⟩ := helfferSjostrand_pairing_eq_integral_of_tendsto_im
    (hf_sm.of_le (by simp)) hf_supp hf_sm hf_even hf_one hf_supp hh_holo hh_conj hg_cont hh_lim
  have hpair_eq : Real.pi⁻¹ * ∫ x in Ioo (-1) 1, (Real.pi * f x) * f x =
      ∫ x in Ioo (-1) 1, f x * f x := by
    simp_rw [mul_assoc, integral_const_mul, inv_mul_cancel_left₀ Real.pi_ne_zero]
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩
  let φ : 𝓓^{1}(Ω, ℝ) →L[ℝ] ℝ := ofFun Ω f volume 1
  have hφ : ∀ u : 𝓓^{2}(Ω, ℝ),
      (φ (TestFunction.monoCLM ℝ u) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt u f 1 p.1 p.2 *
            resolventTransform μ ((p.1 : ℂ) + (p.2 : ℂ) * I) := fun u ↦ by
    let v : 𝓓^{1}(Ω, ℝ) := TestFunction.monoCLM ℝ u
    have hcoe : (v : ℝ → ℝ) = u := by
      ext x
      rw [show (v : ℝ → ℝ) x = ⇑(TestFunction.monoCLM ℝ u) x from rfl, TestFunction.monoCLM_apply]
      split_ifs with hcond <;> [rfl; exact (hcond ⟨by norm_num, le_rfl⟩).elim]
    have hof : φ v = ∫ t : ℝ, u t ∂μ := by
      change (ofFun Ω f volume 1 : 𝓓'^{1}(Ω, ℝ)) v = ∫ t : ℝ, u t ∂μ
      rw [ofFun_apply (hf_sm.continuous.locallyIntegrable.locallyIntegrableOn (Ω : Set ℝ))]
      have hμ_int : ∫ t : ℝ, u t ∂μ = ∫ t : ℝ, f t * u t := by
        change (∫ t : ℝ, u t ∂volume.withDensity (ENNReal.ofReal ∘ f)) = _
        rw [integral_withDensity_eq_integral_toReal_smul₀
          (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            hf_int.aestronglyMeasurable.aemeasurable) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp [ENNReal.toReal_ofReal (hf_rng t).1, smul_eq_mul]
      rw [hμ_int]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [hcoe, smul_eq_mul, mul_comm]
    change (φ v : ℂ) = _
    rw [hof]
    have hu_cd : ContDiff ℝ ((1 : ℕ) + 1 : ℕ∞) u := by
      rw [show ((1 : ℕ) + 1 : ℕ∞) = 2 from by norm_num]
      exact u.contDiff
    exact (stieltjes_pairing_eq_helfferSjostrand (μ := μ) le_rfl hu_cd
      u.tsupport_subset hf_sm hf_even hf_one hf_supp).2.symm
  refine ⟨f, f, φ, μ, hf_sm, hf_supp, hf_rng, hf_one, hf_sm, hf_even, hf_one, hf_supp,
    hμ_fin, hμ_ne, fun z hz ↦ (resolventTransform_withDensity_ofReal (fun t ↦ (hf_rng t).1)
      hf_int hz).2, hh_lim, hpair.trans (congrArg ((↑) : ℝ → ℂ) hpair_eq),
    fun u ↦ pairing_eq_integral_of_tendsto_im_stieltjes φ hf_sm hf_even hf_one hf_supp
      hh_holo hh_conj hg_cont hh_lim hφ u, hsq_pos⟩

end StieltjesDensityBoundary

end Distribution
