module

public import PaperLib.Analysis.FractionalCalculus.HankelContour

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Differentiation Shift, Power Formulas, and Osler's Fractional Leibniz Product Rule

Develops the differentiation shift, explicit singular-power evaluation, and Osler's infinite-series
fractional Leibniz product rule for the finite Hankel-contour Cauchy fractional differintegral
$D_{c+}^\nu f(x)$ on $\mathbb{C}$ built in `PaperLib.Analysis.FractionalCalculus.HankelContour`.

## Main declarations

- `Complex.hasDerivAt_hankelCauchyDifferintegral_sub_one`,
  `Complex.iteratedDeriv_hankelCauchyDifferintegral_sub_nat`: first-order and iterated
  differentiation shift $\frac{\mathrm{d}^n}{\mathrm{d}x^n} D_{c+}^{\nu - n} f(x) = D_{c+}^\nu
  f(x)$ for holomorphic functions on an open neighborhood of $[c, x] \cup \overline{B}(x, r)$.
- `Complex.hankelCauchyDifferintegral_rayAlignedCpow`,
  `Complex.hankelCauchyDifferintegral_zero_cpow`,
  `Complex.hankelCauchyDifferintegral_one`: explicit evaluation of $D_{c+}^\nu ((z - c)^b)(x)$,
  its zero-anchored specialization $D_{0+}^\nu (z^b)(x)$, and the constant-function formula.
- `Complex.hasSum_hankelCauchyDifferintegral_mul_osler`,
  `Complex.summable_hankelCauchyDifferintegral_mul_osler`,
  `Complex.hankelCauchyDifferintegral_mul_eq_tsum`: Osler's infinite-series fractional Leibniz
  product rule for contour-integrable $u$ and analytic $v$ on $\overline{B}(x, R)$ with
  $0 < r < \|x - c\| < R$.
- `Complex.hasSum_hankelCauchyDifferintegral_rayAlignedCpow_mul_osler`,
  `Complex.hankelCauchyDifferintegral_rayAlignedCpow_mul_eq_tsum`,
  `Complex.hasSum_hankelCauchyDifferintegral_zero_cpow_mul_osler`,
  `Complex.hankelCauchyDifferintegral_zero_cpow_mul_eq_tsum`: Osler's fractional Leibniz product
  rule for singular-power analytic factors $u(z) = (z - c)^b \eta(z)$ and $u(z) = z^b \eta(z)$
  with $\mathrm{Re}(b) > -1$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Real Topology

namespace Complex

/-! ### Internal analytic helpers -/

section InternalHelpers

private lemma norm_ofReal_nonneg {t : ℝ} (ht : 0 ≤ t) : ‖(t : ℂ)‖ = t := by
  rw [norm_real, Real.norm_of_nonneg ht]

private lemma cpow_mul_self {z : ℂ} (hz : z ≠ 0) (a : ℂ) : z ^ a * z = z ^ (a + 1) := by
  rw [cpow_add _ _ hz, cpow_one]

private lemma exp_sub_exp_neg_eq_two_mul_I_mul_sin (z : ℂ) :
    exp (I * z) - exp (-I * z) = 2 * I * sin z := by
  rw [sin, show -z * I = -(I * z) by ring, show z * I = I * z by ring,
    show -I * z = -(I * z) by ring]
  have h : (exp (-(I * z)) - exp (I * z)) * I / 2 * (2 * I) =
      (exp (-(I * z)) - exp (I * z)) * I ^ 2 := by ring
  rw [mul_comm (2 * I), h, I_sq]; ring

private lemma norm_unitDir {c x : ℂ} (hxc : x ≠ c) :
    ‖((‖x - c‖ : ℂ)⁻¹ * (x - c))‖ = 1 := by
  have hL : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  rw [norm_mul, norm_inv, norm_ofReal_nonneg hL.le, inv_mul_cancel₀ hL.ne']

private lemma continuousOn_ofReal_cpow {a b : ℝ} (ha : 0 < a) (μ : ℂ) :
    ContinuousOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ μ) (Icc a b) :=
  continuousOn_of_forall_continuousAt fun _ hρ ↦
    ContinuousAt.comp (g := fun z : ℂ ↦ z ^ μ)
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (ha.trans_le hρ.1)))
      continuous_ofReal.continuousAt

private lemma intervalIntegrable_cpow_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (μ : ℂ)
    {g : ℝ → ℂ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun ρ : ℝ ↦ (ρ : ℂ) ^ μ * g ρ) volume a b :=
  hg.continuousOn_mul (by rw [uIcc_of_le hab]; exact continuousOn_ofReal_cpow ha μ)

private lemma mem_segment_sub_mul_unitDir {c x : ℂ} {ρ : ℝ} (hxc : x ≠ c)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ ‖x - c‖) :
    x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) ∈ segment ℝ c x := by
  have hL : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  rw [segment_eq_image']
  refine ⟨1 - ρ / ‖x - c‖, ⟨sub_nonneg.mpr ((div_le_one hL).mpr h1),
    sub_le_self _ (div_nonneg h0 hL.le)⟩, ?_⟩
  simp only [real_smul, ofReal_sub, ofReal_one, ofReal_div]; rw [div_eq_mul_inv]; ring

private lemma mem_closedBall_arc {c x : ℂ} {r : ℝ} (hxc : x ≠ c) (hr : 0 ≤ r) (θ : ℝ) :
    x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) ∈
      closedBall x r := by
  rw [mem_closedBall, dist_eq_norm,
    show x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) - x =
      (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) by ring,
    norm_mul, norm_mul, norm_ofReal_nonneg hr, mul_comm I (θ : ℂ), norm_exp_ofReal_mul_I,
    norm_unitDir hxc, mul_one, mul_one]

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℂ → ℝ → ℂ} {z₀ : ℂ} {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (closedBall z₀ δ ×ˢ Icc a b))
    (hF' : ContinuousOn (Function.uncurry F') (closedBall z₀ δ ×ˢ Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∀ z ∈ closedBall z₀ δ,
      HasDerivAt (fun w ↦ F w t) (F' z t) z) :
    HasDerivAt (fun z ↦ ∫ t : ℝ in a..b, F z t) (∫ t : ℝ in a..b, F' z₀ t) z₀ := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall z₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hmeas_F : ∀ z ∈ closedBall z₀ δ, IntervalIntegrable (F z) volume a b := fun z hz ↦
    ContinuousOn.intervalIntegrable_of_Icc hab <|
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hz, ht⟩
  have hint_F' : IntervalIntegrable (F' z₀) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab <|
      hF'.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨mem_closedBall_self hδ.le, ht⟩
  have haeb : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff]; simp
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
    (bound := fun _ ↦ M) (closedBall_mem_nhds z₀ hδ) ?_
    (hmeas_F z₀ (mem_closedBall_self hδ.le))
    (intervalIntegrable_iff.mp hint_F').aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [closedBall_mem_nhds z₀ hδ] with z hz
    exact (intervalIntegrable_iff.mp (hmeas_F z hz)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [uIoc_of_le hab] at ht; exact hM (z, t) ⟨hz, ht.1.le, ht.2⟩
  · filter_upwards [haeb] with t htb ht z hz
    rw [uIoc_of_le hab] at ht; exact hd t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩ z hz

end InternalHelpers

/-! ### Iterated differentiation shift -/

section DifferentiationShift

private lemma eventually_contour_in_open {c x : ℂ} {r : ℝ} {U : Set ℂ}
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hU : IsOpen U)
    (hseg : segment ℝ c x ⊆ U) (hball : closedBall x r ⊆ U) :
    ∃ δ > 0, ∀ z ∈ closedBall x δ,
      r < ‖z - c‖ ∧ segment ℝ c z ⊆ U ∧ closedBall z r ⊆ U ∧
        closedBall z (max r ((r / ‖x - c‖) * ‖z - c‖)) ⊆ U := by
  have hL : 0 < ‖x - c‖ := hr.trans hrL
  have hseg_compact : IsCompact (segment ℝ c x) := by
    rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨ε, hε_pos, hε_sub⟩ := (hseg_compact.union (isCompact_closedBall x r))
    |>.exists_thickening_subset_open hU (union_subset hseg hball)
  set δ : ℝ := min ((‖x - c‖ - r) / 2) (min (ε / 4) (ε * ‖x - c‖ / (4 * r)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hzx : ‖z - x‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hδ1 : δ ≤ (‖x - c‖ - r) / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε * ‖x - c‖ / (4 * r) := (min_le_right _ _).trans (min_le_right _ _)
  have hnd : |‖z - c‖ - ‖x - c‖| ≤ ‖z - x‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z - c) (x - c)
  have hzr : r < ‖z - c‖ := by linarith [(abs_le.mp hnd).1]
  have hseg_z : segment ℝ c z ⊆ U := fun w hw ↦ by
    rw [segment_eq_image'] at hw; rcases hw with ⟨t, ht, rfl⟩
    refine hε_sub (mem_thickening_iff.mpr ⟨c + t • (x - c), Or.inl ?_, ?_⟩)
    · rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    · rw [dist_eq_norm, show c + t • (z - c) - (c + t • (x - c)) = t • (z - x) by
        simp [real_smul]; ring, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hzx.trans_lt (by linarith))
  have hmax_le : max r ((r / ‖x - c‖) * ‖z - c‖) ≤ r + ε / 4 := by
    refine max_le (by linarith) ?_
    have h1 : (r / ‖x - c‖) * ‖z - c‖ ≤ r + (r / ‖x - c‖) * δ := by
      have hzc_le : ‖z - c‖ ≤ ‖x - c‖ + δ := by linarith [(abs_le.mp hnd).2]
      exact (mul_le_mul_of_nonneg_left hzc_le (div_nonneg hr.le hL.le)).trans_eq
        (by field_simp [hL.ne'])
    have h2 : (r / ‖x - c‖) * δ ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hδ3 (div_nonneg hr.le hL.le)).trans_eq
        (by field_simp [hL.ne', hr.ne'])
    linarith
  have hball_max : closedBall z (max r ((r / ‖x - c‖) * ‖z - c‖)) ⊆ U := fun w hw ↦ by
    refine hε_sub (mem_thickening_iff.mpr ?_)
    have hwz : ‖w - z‖ ≤ r + ε / 4 :=
      (by simpa [mem_closedBall, dist_eq_norm] using hw : ‖w - z‖ ≤ _).trans hmax_le
    have hwx_tri : ‖w - x‖ ≤ ‖w - z‖ + ‖z - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - z) (z - x)
    have hwx : ‖w - x‖ ≤ r + ε / 2 := hwx_tri.trans (by linarith)
    by_cases hwr : ‖w - x‖ ≤ r
    · exact ⟨w, Or.inr (by simpa [mem_closedBall, dist_eq_norm] using hwr),
        by simpa using hε_pos⟩
    · push Not at hwr
      set w₀ : ℂ := x + ((r / ‖w - x‖ : ℝ) : ℂ) * (w - x)
      refine ⟨w₀, Or.inr ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm,
          show w₀ - x = ((r / ‖w - x‖ : ℝ) : ℂ) * (w - x) by dsimp [w₀]; ring,
          norm_mul, norm_ofReal_nonneg (div_nonneg hr.le (norm_nonneg _)),
          div_mul_cancel₀ r (hr.trans hwr).ne']
      · rw [dist_eq_norm, show w - w₀ = ((1 - r / ‖w - x‖ : ℝ) : ℂ) * (w - x) by
          dsimp [w₀]; push_cast; ring, norm_mul,
          norm_ofReal_nonneg (sub_nonneg.mpr ((div_le_one (hr.trans hwr)).mpr hwr.le)),
          sub_mul, one_mul, div_mul_cancel₀ r (hr.trans hwr).ne']; linarith
  exact ⟨hzr, hseg_z,
    (closedBall_subset_closedBall (le_max_left _ _)).trans hball_max, hball_max⟩

private lemma ftc_hankel_radial_shift {ν c x : ℂ} {lam : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hseg : ∀ t ∈ Icc lam 1, c + ((1 - t : ℝ) : ℂ) * (x - c) ∈ U) :
    (1 - ν) * (∫ t : ℝ in lam..1,
        (t : ℂ) ^ (-ν) * f (c + ((1 - t : ℝ) : ℂ) * (x - c))) +
      (x - c) * (∫ t : ℝ in lam..1, (t : ℂ) ^ (-ν) *
        (deriv f (c + ((1 - t : ℝ) : ℂ) * (x - c)) * ((1 - t : ℝ) : ℂ))) =
    (-ν) * (∫ t : ℝ in lam..1,
        (t : ℂ) ^ (-ν - 1) * f (c + ((1 - t : ℝ) : ℂ) * (x - c))) +
      (lam : ℂ) ^ (-ν) * ((1 - lam : ℝ) : ℂ) *
        f (c + ((1 - lam : ℝ) : ℂ) * (x - c)) := by
  let p : ℝ → ℂ := fun t ↦ c + ((1 - t : ℝ) : ℂ) * (x - c)
  have hcp : Continuous p := by dsimp [p]; fun_prop
  have hcf : ContinuousOn (fun t : ℝ ↦ f (p t)) (Icc lam 1) :=
    hf.continuousOn.comp hcp.continuousOn hseg
  have hcdf : ContinuousOn (fun t : ℝ ↦ deriv f (p t)) (Icc lam 1) :=
    (hf.deriv hU).continuousOn.comp hcp.continuousOn hseg
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (p t)) volume lam 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hlam1.le ((continuousOn_ofReal_cpow hlam _).mul hcf)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-ν) * f (p t)) volume lam 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hlam1.le ((continuousOn_ofReal_cpow hlam _).mul hcf)
  have hi3 : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν) * (deriv f (p t) * ((1 - t : ℝ) : ℂ))) volume lam 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hlam1.le <|
      (continuousOn_ofReal_cpow hlam _).mul
        (hcdf.mul (by fun_prop : Continuous fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)).continuousOn)
  let φ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-ν) * ((1 - t : ℝ) : ℂ) * f (p t)
  have hφ : ∀ t ∈ uIcc lam 1, HasDerivAt φ
      ((-ν) * ((t : ℂ) ^ (-ν - 1) * f (p t)) + (ν - 1) * ((t : ℂ) ^ (-ν) * f (p t)) -
        (x - c) * ((t : ℂ) ^ (-ν) * (deriv f (p t) * ((1 - t : ℝ) : ℂ)))) t :=
    fun t ht ↦ by
      rw [uIcc_of_le hlam1.le] at ht; have ht_pos : 0 < t := hlam.trans_le ht.1
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-ν))
          ((-ν) * (t : ℂ) ^ (-ν - 1)) t := by
        simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := -ν)
          (ofReal_mem_slitPlane.mpr ht_pos)).comp_ofReal
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (-1) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).ofReal_comp
      have hd3 : HasDerivAt (fun s : ℝ ↦ f (p s)) (deriv f (p t) * (-(x - c))) t :=
        (hf.differentiableAt (hU.mem_nhds (hseg t ht))).hasDerivAt.comp t
          (by simpa [p] using (hd2.mul_const (x - c)).const_add c)
      refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
      have hpow : (t : ℂ) ^ (-ν - 1) * (t : ℂ) = (t : ℂ) ^ (-ν) := by
        rw [cpow_mul_self (ofReal_ne_zero.mpr ht_pos.ne')]; congr 1; ring
      dsimp only [Pi.mul_apply]; push_cast; linear_combination ν * f (p t) * hpow
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ
    (((hi1.const_mul (-ν)).add (hi2.const_mul (ν - 1))).sub (hi3.const_mul (x - c)))
  rw [intervalIntegral.integral_sub ((hi1.const_mul (-ν)).add (hi2.const_mul (ν - 1)))
      (hi3.const_mul (x - c)),
    intervalIntegral.integral_add (hi1.const_mul (-ν)) (hi2.const_mul (ν - 1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  simp only [φ, sub_self, ofReal_zero, mul_zero, zero_mul, zero_sub] at hftc
  linear_combination -hftc

private lemma ftc_hankel_arc_shift {ν c x : ℂ} {lam : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hlam : 0 < lam) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (harc : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (x - c) ∈ U) :
    I * (1 - ν) * (lam : ℂ) ^ (1 - ν) *
        (∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (I * (θ : ℂ) * (1 - ν)) *
            f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (x - c))) +
      I * (lam : ℂ) ^ (1 - ν) * (x - c) *
        (∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (I * (θ : ℂ) * (1 - ν)) *
            (deriv f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (x - c)) *
              (1 + (lam : ℂ) * exp (I * (θ : ℂ))))) =
    ν * (I * (lam : ℂ) ^ (-ν) *
        ∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (-I * (θ : ℂ) * ν) *
            f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (x - c))) +
      (-2 * I * sin ((π : ℂ) * ν)) * (lam : ℂ) ^ (-ν) * ((1 - lam : ℝ) : ℂ) *
        f (c + ((1 - lam : ℝ) : ℂ) * (x - c)) := by
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let w : ℝ → ℂ := fun θ ↦ 1 + (lam : ℂ) * exp (I * (θ : ℂ))
  let p : ℝ → ℂ := fun θ ↦ c + w θ * (x - c)
  have hcw : Continuous w := by dsimp [w]; fun_prop
  have hcp : Continuous p := by dsimp [p]; exact continuous_const.add (hcw.mul continuous_const)
  have hcf : ContinuousOn (fun θ ↦ f (p θ)) (Icc (-Real.pi) Real.pi) :=
    hf.continuousOn.comp hcp.continuousOn harc
  have hcdf : ContinuousOn (fun θ ↦ deriv f (p θ)) (Icc (-Real.pi) Real.pi) :=
    (hf.deriv hU).continuousOn.comp hcp.continuousOn harc
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ exp (-I * (θ : ℂ) * ν) * f (p θ))
      volume (-Real.pi) Real.pi :=
    ContinuousOn.intervalIntegrable_of_Icc hle_pi <|
      (Continuous.continuousOn (by fun_prop)).mul hcf
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ exp (I * (θ : ℂ) * (1 - ν)) * f (p θ))
      volume (-Real.pi) Real.pi :=
    ContinuousOn.intervalIntegrable_of_Icc hle_pi <|
      (Continuous.continuousOn (by fun_prop)).mul hcf
  have hi3 : IntervalIntegrable
      (fun θ : ℝ ↦ exp (I * (θ : ℂ) * (1 - ν)) * (deriv f (p θ) * w θ))
      volume (-Real.pi) Real.pi :=
    ContinuousOn.intervalIntegrable_of_Icc hle_pi <|
      (Continuous.continuousOn (by fun_prop)).mul (hcdf.mul hcw.continuousOn)
  let ψ : ℝ → ℂ :=
    fun θ ↦ (lam : ℂ) ^ (-ν) * exp (-I * (θ : ℂ) * ν) * w θ * f (p θ)
  have hlam_pow : (lam : ℂ) ^ (-ν) * (lam : ℂ) = (lam : ℂ) ^ (1 - ν) := by
    rw [cpow_mul_self (ofReal_ne_zero.mpr hlam.ne')]; congr 1; ring
  have hψ : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt ψ
      ((-I * ν * (lam : ℂ) ^ (-ν)) * (exp (-I * (θ : ℂ) * ν) * f (p θ)) +
        (I * (1 - ν) * (lam : ℂ) ^ (1 - ν)) * (exp (I * (θ : ℂ) * (1 - ν)) * f (p θ)) +
        (I * (lam : ℂ) ^ (1 - ν) * (x - c)) *
          (exp (I * (θ : ℂ) * (1 - ν)) * (deriv f (p θ) * w θ))) θ := fun θ hθ ↦ by
    rw [uIcc_of_le hle_pi] at hθ
    have hd1 : HasDerivAt (fun s : ℝ ↦ exp (-I * (s : ℂ) * ν))
        (exp (-I * (θ : ℂ) * ν) * (-I * ν)) θ := by
      simpa [mul_assoc] using
        (((hasDerivAt_id (θ : ℂ)).const_mul (-I)).mul_const ν).cexp.comp_ofReal
    have hd2 : HasDerivAt w ((lam : ℂ) * (exp (I * (θ : ℂ)) * I)) θ := by
      simpa [w, mul_assoc] using
        ((((hasDerivAt_id (θ : ℂ)).const_mul I).cexp.const_mul (lam : ℂ)).const_add 1)
          |>.comp_ofReal
    have hd3 : HasDerivAt (fun s : ℝ ↦ f (p s))
        (deriv f (p θ) * ((lam : ℂ) * (exp (I * (θ : ℂ)) * I) * (x - c))) θ :=
      (hf.differentiableAt (hU.mem_nhds (harc θ hθ))).hasDerivAt.comp θ
        ((hd2.mul_const (x - c)).const_add c)
    refine (((hd1.const_mul ((lam : ℂ) ^ (-ν))).mul hd2).mul hd3).congr_deriv ?_
    have hexp : exp (-I * (θ : ℂ) * ν) * exp (I * (θ : ℂ)) =
        exp (I * (θ : ℂ) * (1 - ν)) := by
      rw [← exp_add]; congr 1; ring
    have hcomb : (lam : ℂ) ^ (-ν) * (lam : ℂ) *
        (exp (-I * (θ : ℂ) * ν) * exp (I * (θ : ℂ))) =
        (lam : ℂ) ^ (1 - ν) * exp (I * (θ : ℂ) * (1 - ν)) := by rw [hlam_pow, hexp]
    have hterm : ((lam : ℂ) ^ (-ν) * (exp (-I * (θ : ℂ) * ν) * (-I * ν)) * w θ +
          (lam : ℂ) ^ (-ν) * exp (-I * (θ : ℂ) * ν) *
            ((lam : ℂ) * (exp (I * (θ : ℂ)) * I))) * f (p θ) +
        (lam : ℂ) ^ (-ν) * exp (-I * (θ : ℂ) * ν) * w θ *
          (deriv f (p θ) * ((lam : ℂ) * (exp (I * (θ : ℂ)) * I) * (x - c))) =
      (-I * ν * (lam : ℂ) ^ (-ν)) * (exp (-I * (θ : ℂ) * ν) * f (p θ)) +
        I * (1 - ν) * ((lam : ℂ) ^ (-ν) * (lam : ℂ) *
          (exp (-I * (θ : ℂ) * ν) * exp (I * (θ : ℂ)))) * f (p θ) +
        I * (x - c) * ((lam : ℂ) ^ (-ν) * (lam : ℂ) *
          (exp (-I * (θ : ℂ) * ν) * exp (I * (θ : ℂ)))) * (deriv f (p θ) * w θ) := by
      dsimp only [w]; ring
    dsimp only [Pi.mul_apply]; rw [hterm, hcomb]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ
    (((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _))
  rw [intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) (hi3.const_mul _),
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have hbd : ψ Real.pi - ψ (-Real.pi) =
      (-2 * I * sin ((π : ℂ) * ν)) * (lam : ℂ) ^ (-ν) * ((1 - lam : ℝ) : ℂ) *
        f (c + ((1 - lam : ℝ) : ℂ) * (x - c)) := by
    dsimp only [ψ, p, w]
    have hepi : exp (I * (π : ℂ)) = -1 := by rw [mul_comm]; exact exp_pi_mul_I
    have hempi : exp (I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
      rw [ofReal_neg, show I * -(π : ℂ) = -((π : ℂ) * I) by ring, exp_neg, exp_pi_mul_I,
        inv_neg, inv_one]
    have hsin : exp (-I * (π : ℂ) * ν) - exp (-I * ((-Real.pi : ℝ) : ℂ) * ν) =
        -2 * I * sin ((π : ℂ) * ν) := by
      have h := exp_sub_exp_neg_eq_two_mul_I_mul_sin ((π : ℂ) * ν)
      rw [ofReal_neg, show -I * -(π : ℂ) * ν = I * ((π : ℂ) * ν) by ring,
        show -I * (π : ℂ) * ν = -I * ((π : ℂ) * ν) by ring]
      linear_combination -h
    rw [hepi, hempi, ofReal_sub, ofReal_one, show 1 + (lam : ℂ) * (-1) = 1 - (lam : ℂ) by ring]
    linear_combination
      hsin * ((lam : ℂ) ^ (-ν) * (1 - (lam : ℂ)) * f (c + (1 - (lam : ℂ)) * (x - c)))
  rw [hbd] at hftc
  linear_combination hftc

/-- First-order differentiation shift for `hankelCauchyDifferintegral`: whenever $\nu \ne 0$,
$x - c \in \mathrm{slitPlane}$, $0 < r < \|x - c\|$, and $f$ is holomorphic on an open set
$U \supseteq [c, x] \cup \overline{B}(x, r)$,
$\frac{\mathrm{d}}{\mathrm{d}x} D_{c+}^{\nu - 1} f(x) = D_{c+}^\nu f(x)$. -/
theorem hasDerivAt_hankelCauchyDifferintegral_sub_one
    {ν c x : ℂ} {r : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hν : ν ≠ 0) (hslit : x - c ∈ slitPlane) (hr : 0 < r) (hrL : r < ‖x - c‖)
    (hU : IsOpen U) (hseg : segment ℝ c x ⊆ U) (hball : closedBall x r ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    HasDerivAt (fun z : ℂ ↦ hankelCauchyDifferintegral (ν - 1) c z r f)
      (hankelCauchyDifferintegral ν c x r f) x := by
  have hL : 0 < ‖x - c‖ := hr.trans hrL
  set lam : ℝ := r / ‖x - c‖
  have hlam : 0 < lam := div_pos hr hL
  have hlam1 : lam < 1 := (div_lt_one hL).mpr hrL
  obtain ⟨δ, hδ_pos, hδ⟩ := eventually_contour_in_open hr hrL hU hseg hball
  let Irad : ℂ → ℂ := fun z ↦
    ∫ t : ℝ in lam..1, (t : ℂ) ^ (-ν) * f (c + ((1 - t : ℝ) : ℂ) * (z - c))
  let Iarc : ℂ → ℂ := fun z ↦
    ∫ θ : ℝ in (-Real.pi)..Real.pi,
      exp (I * (θ : ℂ) * (1 - ν)) * f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (z - c))
  let Hscaled : ℂ → ℂ := fun z ↦
    (z - c) ^ (1 - ν) *
      ((-2 * I * sin ((π : ℂ) * (ν - 1))) * Irad z + I * (lam : ℂ) ^ (1 - ν) * Iarc z)
  have hev_eq : (fun z : ℂ ↦ hankelCauchyDifferintegral (ν - 1) c z r f) =ᶠ[𝓝 x]
      fun z : ℂ ↦ (Gamma ν / (2 * (π : ℂ) * I)) * Hscaled z := by
    filter_upwards [closedBall_mem_nhds x hδ_pos] with z hz
    obtain ⟨hzr, hseg_z, _, hball_max⟩ := hδ z hz
    have hzc : 0 < ‖z - c‖ := hr.trans hzr
    have hzc_ne : z ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hzc)
    set rz : ℝ := lam * ‖z - c‖
    have hrz_pos : 0 < rz := mul_pos hlam hzc
    have hrz_lt : rz < ‖z - c‖ := mul_lt_of_lt_one_left hzc hlam1
    have hrad_int : ∀ r' : ℝ, 0 < r' → r' < ‖z - c‖ →
        IntervalIntegrable
          (fun ρ : ℝ ↦ f (z - (ρ : ℂ) * ((‖z - c‖ : ℂ)⁻¹ * (z - c))))
          volume r' ‖z - c‖ :=
      fun r' hr' hr'L ↦ ContinuousOn.intervalIntegrable_of_Icc hr'L.le <|
        hf.continuousOn.comp (Continuous.continuousOn (by fun_prop))
          fun ρ hρ ↦ hseg_z (mem_segment_sub_mul_unitDir hzc_ne (hr'.le.trans hρ.1) hρ.2)
    have hinv : hankelCauchyDifferintegral (ν - 1) c z r f =
        hankelCauchyDifferintegral (ν - 1) c z rz f := by
      rcases le_total r rz with hle | hle
      · exact hankelCauchyDifferintegral_radius_invariance hr hle hrz_lt
          (hf.mono ((closedBall_subset_closedBall (le_max_right _ _)).trans hball_max))
          (hrad_int rz hrz_pos hrz_lt)
      · exact (hankelCauchyDifferintegral_radius_invariance hrz_pos hle hzr
          (hf.mono ((closedBall_subset_closedBall (le_max_left _ _)).trans hball_max))
          (hrad_int r hr hzr)).symm
    rw [hinv, hankelCauchyDifferintegral_def, sub_add_cancel,
      hankelCauchyContourIntegral_eq_scaled (ν - 1) hrz_pos hrz_lt f,
      mul_div_cancel_right₀ lam hzc.ne', show -(ν - 1) = 1 - ν by ring,
      show 1 - ν - 1 = -ν by ring]
    simp_rw [show ∀ θ : ℝ, -I * (θ : ℂ) * (ν - 1) = I * (θ : ℂ) * (1 - ν) by
      intro θ; ring]
    rfl
  have hseg_map : ∀ z ∈ closedBall x δ, ∀ t ∈ Icc lam 1,
      c + ((1 - t : ℝ) : ℂ) * (z - c) ∈ U :=
    fun z hz t ht ↦ (hδ z hz).2.1 <| by
      rw [segment_eq_image']
      exact ⟨1 - t, ⟨sub_nonneg.mpr ht.2, sub_le_self _ (hlam.le.trans ht.1)⟩,
        by simp [real_smul]⟩
  have harc_map : ∀ z ∈ closedBall x δ, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (z - c) ∈ U := fun z hz θ _ ↦
    (hδ z hz).2.2.2 <| by
      rw [mem_closedBall, dist_eq_norm,
        show c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (z - c) - z =
          (lam : ℂ) * exp (I * (θ : ℂ)) * (z - c) by ring,
        norm_mul, norm_mul, norm_ofReal_nonneg hlam.le, mul_comm I (θ : ℂ),
        norm_exp_ofReal_mul_I, mul_one]
      exact le_max_right _ _
  have hdf_cont : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  have hrad_c1 : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) ^ (-ν))
      (closedBall x δ ×ˢ Icc lam 1) :=
    (continuousOn_ofReal_cpow hlam (-ν)).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hrad_c2 : ContinuousOn (fun p : ℂ × ℝ ↦ f (c + ((1 - p.2 : ℝ) : ℂ) * (p.1 - c)))
      (closedBall x δ ×ˢ Icc lam 1) :=
    hf.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun p hp ↦ hseg_map p.1 hp.1 p.2 hp.2
  have hrad_c3 : ContinuousOn
      (fun p : ℂ × ℝ ↦ deriv f (c + ((1 - p.2 : ℝ) : ℂ) * (p.1 - c)))
      (closedBall x δ ×ˢ Icc lam 1) :=
    hdf_cont.comp (Continuous.continuousOn (by fun_prop))
      fun p hp ↦ hseg_map p.1 hp.1 p.2 hp.2
  have hIrad_deriv : HasDerivAt Irad
      (∫ t : ℝ in lam..1, (t : ℂ) ^ (-ν) *
        (deriv f (c + ((1 - t : ℝ) : ℂ) * (x - c)) * ((1 - t : ℝ) : ℂ))) x :=
    hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun z t ↦ (t : ℂ) ^ (-ν) * f (c + ((1 - t : ℝ) : ℂ) * (z - c)))
      (F' := fun z t ↦ (t : ℂ) ^ (-ν) *
        (deriv f (c + ((1 - t : ℝ) : ℂ) * (z - c)) * ((1 - t : ℝ) : ℂ)))
      hδ_pos hlam1.le (hrad_c1.mul hrad_c2)
      (hrad_c1.mul (hrad_c3.mul (Continuous.continuousOn (by fun_prop))))
      fun t ht z hz ↦
        ((hf.differentiableAt
            (hU.mem_nhds (hseg_map z hz t ⟨ht.1.le, ht.2.le⟩))).hasDerivAt.comp z
          (by simpa using
            (((hasDerivAt_id z).sub_const c).const_mul ((1 - t : ℝ) : ℂ)).const_add c))
          |>.const_mul ((t : ℂ) ^ (-ν))
  have harc_c1 : ContinuousOn
      (fun p : ℂ × ℝ ↦ f (c + (1 + (lam : ℂ) * exp (I * (p.2 : ℂ))) * (p.1 - c)))
      (closedBall x δ ×ˢ Icc (-Real.pi) Real.pi) :=
    hf.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun p hp ↦ harc_map p.1 hp.1 p.2 hp.2
  have harc_c2 : ContinuousOn
      (fun p : ℂ × ℝ ↦ deriv f (c + (1 + (lam : ℂ) * exp (I * (p.2 : ℂ))) * (p.1 - c)))
      (closedBall x δ ×ˢ Icc (-Real.pi) Real.pi) :=
    hdf_cont.comp (Continuous.continuousOn (by fun_prop))
      fun p hp ↦ harc_map p.1 hp.1 p.2 hp.2
  have hIarc_deriv : HasDerivAt Iarc
      (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (I * (θ : ℂ) * (1 - ν)) *
          (deriv f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (x - c)) *
            (1 + (lam : ℂ) * exp (I * (θ : ℂ))))) x :=
    hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun z θ ↦ exp (I * (θ : ℂ) * (1 - ν)) *
        f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (z - c)))
      (F' := fun z θ ↦ exp (I * (θ : ℂ) * (1 - ν)) *
        (deriv f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (z - c)) *
          (1 + (lam : ℂ) * exp (I * (θ : ℂ)))))
      hδ_pos (by linarith [Real.pi_pos])
      ((Continuous.continuousOn (by fun_prop)).mul harc_c1)
      ((Continuous.continuousOn (by fun_prop)).mul
        (harc_c2.mul (Continuous.continuousOn (by fun_prop))))
      fun θ hθ z hz ↦
        ((hf.differentiableAt
            (hU.mem_nhds (harc_map z hz θ ⟨hθ.1.le, hθ.2.le⟩))).hasDerivAt.comp z
          (by simpa using (((hasDerivAt_id z).sub_const c).const_mul
            (1 + (lam : ℂ) * exp (I * (θ : ℂ)))).const_add c)).const_mul _
  have hpow_deriv : HasDerivAt (fun z : ℂ ↦ (z - c) ^ (1 - ν))
      ((1 - ν) * (x - c) ^ (-ν)) x := by
    simpa [show (1 - ν) - 1 = -ν by ring] using
      ((hasDerivAt_id x).sub_const c).cpow_const (c := 1 - ν) hslit
  have hH_deriv := (hpow_deriv.mul
    ((hIrad_deriv.const_mul (-2 * I * sin ((π : ℂ) * (ν - 1)))).add
      (hIarc_deriv.const_mul (I * (lam : ℂ) ^ (1 - ν))))).const_mul
    (Gamma ν / (2 * (π : ℂ) * I))
  refine (hH_deriv.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have hrad_id := ftc_hankel_radial_shift (ν := ν) hlam hlam1 hU hf
    (hseg_map x (mem_closedBall_self hδ_pos.le))
  have harc_id := ftc_hankel_arc_shift (ν := ν) hlam hU hf
    (harc_map x (mem_closedBall_self hδ_pos.le))
  have hpow_split : (x - c) ^ (-ν) * (x - c) = (x - c) ^ (1 - ν) := by
    rw [cpow_mul_self (slitPlane_ne_zero hslit)]; congr 1; ring
  rw [hankelCauchyDifferintegral_def, hankelCauchyContourIntegral_eq_scaled ν hr hrL f,
    Gamma_add_one ν hν, show sin ((π : ℂ) * (ν - 1)) = -sin ((π : ℂ) * ν) by
      rw [mul_sub, mul_one, sin_sub_pi], ← hpow_split]
  dsimp only [Irad, Iarc, Pi.add_apply]
  linear_combination (Gamma ν / (2 * (π : ℂ) * I)) * (x - c) ^ (-ν) *
    ((2 * I * sin ((π : ℂ) * ν)) * hrad_id + harc_id)

/-- Iterated differentiation shift for `hankelCauchyDifferintegral`: whenever
$\nu - n \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$, $x - c \in \mathrm{slitPlane}$,
$0 < r < \|x - c\|$, and $f$ is holomorphic on an open set
$U \supseteq [c, x] \cup \overline{B}(x, r)$,
$\frac{\mathrm{d}^n}{\mathrm{d}x^n} D_{c+}^{\nu - n} f(x) = D_{c+}^\nu f(x)$. -/
theorem iteratedDeriv_hankelCauchyDifferintegral_sub_nat
    (n : ℕ) {ν c x : ℂ} {r : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hνn : IsNonNegIntOrder (ν - (n : ℂ))) (hslit : x - c ∈ slitPlane)
    (hr : 0 < r) (hrL : r < ‖x - c‖)
    (hU : IsOpen U) (hseg : segment ℝ c x ⊆ U) (hball : closedBall x r ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    iteratedDeriv n (fun z : ℂ ↦ hankelCauchyDifferintegral (ν - (n : ℂ)) c z r f) x =
      hankelCauchyDifferintegral ν c x r f := by
  induction n generalizing ν x with
  | zero => simp
  | succ k ih =>
    have hν_ne : ν ≠ 0 := fun h0 ↦ hνn k (by rw [h0]; push_cast; ring)
    have hsub : ν - ((k + 1 : ℕ) : ℂ) = (ν - 1) - (k : ℂ) := by push_cast; ring
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_contour_in_open hr hrL hU hseg hball
    have hslit_open : IsOpen {z : ℂ | z - c ∈ slitPlane} :=
      isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
    have hev : iteratedDeriv k
        (fun z : ℂ ↦
          hankelCauchyDifferintegral (ν - ((k + 1 : ℕ) : ℂ)) c z r f) =ᶠ[𝓝 x]
        fun z : ℂ ↦ hankelCauchyDifferintegral (ν - 1) c z r f := by
      filter_upwards [closedBall_mem_nhds x hδ_pos, hslit_open.mem_nhds hslit] with z hz hz_slit
      obtain ⟨hzr, hseg_z, hball_z, _⟩ := hδ z hz
      simp_rw [hsub]
      exact ih (hsub ▸ hνn) hz_slit hzr hseg_z hball_z
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_hankelCauchyDifferintegral_sub_one hν_ne hslit hr hrL hU hseg hball hf).deriv

end DifferentiationShift

/-! ### Explicit singular-power evaluation -/

section SingularPowerEvaluation

private lemma differentiable_scaled_power_radial {lam : ℝ} {b : ℂ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hb : -1 < b.re) :
    Differentiable ℂ
      (fun μ : ℂ ↦ ∫ t : ℝ in lam..1,
        (t : ℂ) ^ (-μ - 1) * ((1 - t : ℝ) : ℂ) ^ b) := fun μ₀ ↦ by
  have h1t_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ b.re) volume lam 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' hb (a := 0) (b := 1 - lam))
      |>.comp_sub_left 1).symm
  let F' : ℂ → ℝ → ℂ :=
    fun μ t ↦ (-(log (t : ℂ))) * (t : ℂ) ^ (-μ - 1) * ((1 - t : ℝ) : ℂ) ^ b
  have hker1 : ContinuousOn (fun p : ℂ × ℝ ↦ -(log (p.2 : ℂ)))
      (closedBall μ₀ 1 ×ˢ Icc lam 1) :=
    continuousOn_of_forall_continuousAt fun p hp ↦
      (ContinuousAt.comp (f := fun q : ℂ × ℝ ↦ (q.2 : ℂ)) (g := log)
        (continuousAt_clog (ofReal_mem_slitPlane.mpr (hlam.trans_le hp.2.1)))
        (continuous_ofReal.comp continuous_snd).continuousAt).neg
  have hker2 : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) ^ (-p.1 - 1))
      (closedBall μ₀ 1 ×ˢ Icc lam 1) :=
    continuousOn_of_forall_continuousAt fun p hp ↦
      ContinuousAt.comp (g := fun q : ℂ × ℂ ↦ q.1 ^ q.2)
        (continuousAt_cpow (ofReal_mem_slitPlane.mpr (hlam.trans_le hp.2.1)))
        ((continuous_ofReal.comp continuous_snd).prodMk
          (continuous_fst.neg.sub continuous_const)).continuousAt
  have hker := hker1.mul hker2
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall μ₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn hker
  have hae1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have hint_b : IntervalIntegrable (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ b) volume lam 1 := by
    refine h1t_int.mono_fun ?_ ?_
    · have hc : ContinuousOn (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ b) (Ioo lam 1) :=
        continuousOn_of_forall_continuousAt fun t ht ↦
          ContinuousAt.comp (g := fun z : ℂ ↦ z ^ b)
            (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)))
            (continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt
      rw [uIoc_of_le hlam1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae1] with t ht ht1
      rw [uIoc_of_le hlam1.le] at ht
      have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      rw [norm_cpow_eq_rpow_re_of_pos hpos, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hint_F : ∀ μ : ℂ, IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (-μ - 1) * ((1 - t : ℝ) : ℂ) ^ b) volume lam 1 := fun μ ↦
    intervalIntegrable_cpow_mul hlam hlam1.le (-μ - 1) hint_b
  have hint_F' : IntervalIntegrable (F' μ₀) volume lam 1 := by
    have hc : ContinuousOn (fun t : ℝ ↦ (-(log (t : ℂ))) * (t : ℂ) ^ (-μ₀ - 1))
        (uIcc lam 1) := by
      rw [uIcc_of_le hlam1.le]
      exact hker.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨mem_closedBall_self zero_le_one, ht⟩
    exact hint_b.continuousOn_mul hc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
    (bound := fun t ↦ M * (1 - t) ^ b.re) (closedBall_mem_nhds μ₀ zero_lt_one)
    (Eventually.of_forall fun μ ↦ (intervalIntegrable_iff.mp (hint_F μ)).aestronglyMeasurable)
    (hint_F μ₀) (intervalIntegrable_iff.mp hint_F').aestronglyMeasurable ?_
    (h1t_int.const_mul M) ?_).2.differentiableAt
  · filter_upwards [hae1] with t ht1 ht μ hμ
    rw [uIoc_of_le hlam1.le] at ht
    have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    dsimp [F']; rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hpos]
    exact mul_le_mul_of_nonneg_right
      (hM (μ, t) ⟨hμ, ht.1.le, ht.2⟩) (Real.rpow_nonneg hpos.le _)
  · refine Eventually.of_forall fun t ht μ _ ↦ ?_
    rw [uIoc_of_le hlam1.le] at ht
    have hd := (((hasDerivAt_id μ).neg.sub_const 1).const_cpow
      (Or.inl (ofReal_ne_zero.mpr (hlam.trans ht.1).ne'))).mul_const (((1 - t : ℝ) : ℂ) ^ b)
    exact hd.congr_deriv (by dsimp [F']; ring)

private lemma differentiable_scaled_power_arc {lam : ℝ} {b : ℂ}
    (hlam : 0 < lam) (hlam1 : lam < 1) :
    Differentiable ℂ
      (fun μ : ℂ ↦ ∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * μ) * (1 + (lam : ℂ) * exp (I * (θ : ℂ))) ^ b) :=
  fun μ₀ ↦ by
    have hbase_cont : Continuous (fun θ : ℝ ↦ (1 + (lam : ℂ) * exp (I * (θ : ℂ))) ^ b) :=
      continuous_iff_continuousAt.mpr fun θ ↦ by
        have hslit : 1 + (lam : ℂ) * exp (I * (θ : ℂ)) ∈ slitPlane := by
          refine mem_slitPlane_of_norm_lt_one ?_
          rw [norm_mul, norm_ofReal_nonneg hlam.le, mul_comm I (θ : ℂ),
            norm_exp_ofReal_mul_I, mul_one]; exact hlam1
        exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ b) (continuousAt_cpow_const hslit)
          (Continuous.continuousAt (by fun_prop))
    refine (hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun μ θ ↦ exp (-I * (θ : ℂ) * μ) * (1 + (lam : ℂ) * exp (I * (θ : ℂ))) ^ b)
      (F' := fun μ θ ↦ (-I * (θ : ℂ)) * exp (-I * (θ : ℂ) * μ) *
        (1 + (lam : ℂ) * exp (I * (θ : ℂ))) ^ b)
      zero_lt_one (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦ exp (-I * (p.2 : ℂ) * p.1)).mul
        (hbase_cont.comp continuous_snd)).continuousOn
      ((by fun_prop : Continuous fun p : ℂ × ℝ ↦
        (-I * (p.2 : ℂ)) * exp (-I * (p.2 : ℂ) * p.1)).mul
        (hbase_cont.comp continuous_snd)).continuousOn
      fun θ _ μ _ ↦
        (((hasDerivAt_id μ).const_mul (-I * (θ : ℂ))).cexp.mul_const _).congr_deriv
          (by simp only [id_eq]; ring)).differentiableAt

/-- Explicit Hankel-contour differintegral of $c$-anchored powers: for
$\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$, $\mathrm{Re}(b) > -1$, and
$0 < r < \|x - c\|$,
$D_{c+}^\nu ((z - c)^b)(x) = \frac{\Gamma(b + 1)}{\Gamma(b + 1 - \nu)} (x - c)^{b - \nu}$. -/
theorem hankelCauchyDifferintegral_rayAlignedCpow
    {ν b c x : ℂ} {r : ℝ}
    (hν : IsNonNegIntOrder ν) (hb : -1 < b.re) (hr : 0 < r) (hrL : r < ‖x - c‖) :
    hankelCauchyDifferintegral ν c x r (rayAlignedCpow c x b) =
      (Gamma (b + 1) / Gamma (b + 1 - ν)) * (x - c) ^ (b - ν) := by
  have hL : 0 < ‖x - c‖ := hr.trans hrL
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hL)
  have hsub_ne : x - c ≠ 0 := sub_ne_zero.mpr hxc
  set lam : ℝ := r / ‖x - c‖
  have hlam : 0 < lam := div_pos hr hL
  have hlam1 : lam < 1 := (div_lt_one hL).mpr hrL
  let J : ℂ → ℂ := fun μ ↦
    (2 * (π : ℂ) * I)⁻¹ *
      ((-2 * I * sin ((π : ℂ) * μ)) *
          (∫ t : ℝ in lam..1, (t : ℂ) ^ (-μ - 1) * ((1 - t : ℝ) : ℂ) ^ b) +
        I * (lam : ℂ) ^ (-μ) *
          (∫ θ : ℝ in (-Real.pi)..Real.pi,
            exp (-I * (θ : ℂ) * μ) * (1 + (lam : ℂ) * exp (I * (θ : ℂ))) ^ b))
  have hfactor : ∀ μ : ℂ,
      hankelCauchyContourIntegral μ c x r (rayAlignedCpow c x b) =
        (2 * (π : ℂ) * I) * (x - c) ^ (b - μ) * J μ := fun μ ↦ by
    rw [hankelCauchyContourIntegral_eq_scaled μ hr hrL]
    have h1 : (∫ t : ℝ in lam..1,
          (t : ℂ) ^ (-μ - 1) * rayAlignedCpow c x b (c + ((1 - t : ℝ) : ℂ) * (x - c))) =
        (x - c) ^ b * ∫ t : ℝ in lam..1, (t : ℂ) ^ (-μ - 1) * ((1 - t : ℝ) : ℂ) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [rayAlignedCpow_of_segment hxc b (1 - t)]; ring
    have h2 : (∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (-I * (θ : ℂ) * μ) *
            rayAlignedCpow c x b (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (x - c))) =
        (x - c) ^ b * ∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (-I * (θ : ℂ) * μ) * (1 + (lam : ℂ) * exp (I * (θ : ℂ))) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [rayAlignedCpow_def, add_sub_cancel_left, mul_div_cancel_right₀ _ hsub_ne]; ring
    have hpow : (x - c) ^ (-μ) * (x - c) ^ b = (x - c) ^ (b - μ) := by
      rw [← cpow_add _ _ hsub_ne]; congr 1; ring
    have hcancel : ∀ w : ℂ,
        (2 * (π : ℂ) * I) * (x - c) ^ (b - μ) * ((2 * (π : ℂ) * I)⁻¹ * w) =
          (x - c) ^ (b - μ) * w := fun w ↦ by
      rw [mul_comm (2 * (π : ℂ) * I), mul_assoc, mul_inv_cancel_left₀ two_pi_I_ne_zero]
    dsimp only [J]; rw [h1, h2, hcancel, ← hpow]; ring
  have hJ_diff : Differentiable ℂ J := by
    refine (differentiable_const _).mul ?_
    refine (((differentiable_const (-2 * I)).mul
      (differentiable_sin.comp (differentiable_id.const_mul (π : ℂ)))).mul
      (differentiable_scaled_power_radial hlam hlam1 hb)).add ?_
    have hlam_diff : Differentiable ℂ (fun μ : ℂ ↦ (lam : ℂ) ^ (-μ)) := fun μ ↦
      differentiableAt_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hlam.ne'))
    exact ((differentiable_const I).mul hlam_diff).mul (differentiable_scaled_power_arc hlam hlam1)
  let G : ℂ → ℂ :=
    fun μ ↦ Gamma (b + 1) * (Gamma (μ + 1))⁻¹ * (Gamma (b + 1 - μ))⁻¹
  have hG_diff : Differentiable ℂ G :=
    ((differentiable_const _).mul
      (differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const 1)))).mul
      (differentiable_one_div_Gamma.comp ((differentiable_const (b + 1)).sub differentiable_id))
  have hev : J =ᶠ[𝓝 (-1 / 2 : ℂ)] G := by
    filter_upwards [ball_mem_nhds (-1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with μ hμ
    have hre_bnd : |μ.re - (-1 / 2 : ℝ)| < 1 / 4 := by
      have h1 := abs_re_le_norm (μ - (-1 / 2 : ℂ))
      simp only [sub_re, neg_re, div_ofNat_re, one_re] at h1
      linarith [show ‖μ - (-1 / 2 : ℂ)‖ < 1 / 4 by simpa [mem_ball, dist_eq_norm] using hμ]
    have hμ_re : μ.re < 0 := by linarith [(abs_lt.mp hre_bnd).2]
    have hμ_ord : IsNonNegIntOrder μ :=
      isNonNegIntOrder_of_re_gt_neg_one (by linarith [(abs_lt.mp hre_bnd).1])
    have hf_ball : DifferentiableOn ℂ (rayAlignedCpow c x b) (closedBall x r) :=
      (differentiableOn_rayAlignedCpow c x b).mono
        ((closedBall_subset_ball hrL).trans (ball_subset_rayAlignedSlitDomain hxc))
    have hrl := hankelCauchyDifferintegral_eq_rl_segment_integral_of_re_lt_zero
      hμ_ord hμ_re hr hrL hf_ball (intervalIntegrable_rayAlignedCpow_radial hb hr hrL)
    rw [hankelCauchyDifferintegral_def, hfactor μ] at hrl
    have hbeta : (∫ t : ℝ in (0 : ℝ)..1,
          ((1 - t : ℝ) : ℂ) ^ (-μ - 1) * rayAlignedCpow c x b (c + (t : ℂ) * (x - c))) =
        (x - c) ^ b * betaIntegral (b + 1) (-μ) := by
      rw [betaIntegral, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [rayAlignedCpow_of_segment hxc b t, add_sub_cancel_right, ofReal_sub, ofReal_one]; ring
    have hΓb1 : Gamma (b + 1 + -μ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hΓnμ : Gamma (-μ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hΓμ1 : Gamma (μ + 1) ≠ 0 := hμ_ord.Gamma_add_one_ne_zero
    have hbeta_val :
        betaIntegral (b + 1) (-μ) = Gamma (b + 1) * Gamma (-μ) / Gamma (b + 1 - μ) := by
      rw [show b + 1 - μ = b + 1 + -μ by ring, eq_div_iff hΓb1, mul_comm,
        Gamma_mul_Gamma_eq_betaIntegral (by simp; linarith) (by simp; linarith)]
    rw [hbeta, hbeta_val] at hrl
    have hpow_ne : (x - c) ^ (b - μ) ≠ 0 := by
      rw [cpow_def_of_ne_zero hsub_ne]; exact exp_ne_zero _
    have hpow_comb : (x - c) ^ (-μ) * (x - c) ^ b = (x - c) ^ (b - μ) := by
      rw [← cpow_add _ _ hsub_ne]; congr 1; ring
    apply mul_left_cancel₀ hΓμ1; apply mul_left_cancel₀ hpow_ne
    rw [show (x - c) ^ (b - μ) * (Gamma (μ + 1) * J μ) =
        (Gamma (μ + 1) / (2 * (π : ℂ) * I)) *
          (2 * (π : ℂ) * I * (x - c) ^ (b - μ) * J μ) by field_simp [two_pi_I_ne_zero], hrl]
    dsimp [G]
    rw [show (Gamma (-μ))⁻¹ * (x - c) ^ (-μ) *
        ((x - c) ^ b * (Gamma (b + 1) * Gamma (-μ) / Gamma (b + 1 - μ))) =
      ((x - c) ^ (-μ) * (x - c) ^ b) *
        ((Gamma (-μ))⁻¹ * (Gamma (b + 1) * Gamma (-μ) / Gamma (b + 1 - μ))) by ring,
      hpow_comb]
    field_simp [hΓnμ, hΓμ1]
  have hJG : J ν = G ν :=
    (hJ_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hG_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) hev
      (mem_univ ν)
  rw [hankelCauchyDifferintegral_def, hfactor ν, hJG]; dsimp [G]
  field_simp [two_pi_I_ne_zero, hν.Gamma_add_one_ne_zero]

/-- Zero-anchored power evaluation for `hankelCauchyDifferintegral`: for
$\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$, $\mathrm{Re}(b) > -1$, $0 < r < \|x\|$, and
$\overline{B}(x, r) \subseteq \mathrm{slitPlane}$,
$D_{0+}^\nu (z^b)(x) = \frac{\Gamma(b + 1)}{\Gamma(b + 1 - \nu)} x^{b - \nu}$. -/
theorem hankelCauchyDifferintegral_zero_cpow
    {ν b x : ℂ} {r : ℝ}
    (hν : IsNonNegIntOrder ν) (hb : -1 < b.re) (hr : 0 < r) (hrx : r < ‖x‖)
    (hball_slit : closedBall x r ⊆ slitPlane) :
    hankelCauchyDifferintegral ν 0 x r (fun z : ℂ ↦ z ^ b) =
      (Gamma (b + 1) / Gamma (b + 1 - ν)) * x ^ (b - ν) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (hr.trans hrx)
  have hcongr : hankelCauchyDifferintegral ν 0 x r (fun z : ℂ ↦ z ^ b) =
      hankelCauchyDifferintegral ν 0 x r (rayAlignedCpow 0 x b) :=
    hankelCauchyDifferintegral_congr_on_contour ν hr (by simpa using hrx)
      (fun z hz ↦ (rayAlignedCpow_zero_eq_cpow_of_segment hx b hz).symm)
      (fun z hz ↦ (rayAlignedCpow_zero_eq_cpow_of_closedBall_slitPlane b hrx hball_slit hz).symm)
  rw [hcongr, hankelCauchyDifferintegral_rayAlignedCpow hν hb hr (by simpa using hrx), sub_zero]

/-- Explicit Hankel-contour differintegral of the constant function $1$: for
$\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$ and $0 < r < \|x - c\|$,
$D_{c+}^\nu (1)(x) = (\Gamma(1 - \nu))^{-1} (x - c)^{-\nu}$. -/
theorem hankelCauchyDifferintegral_one
    {ν c x : ℂ} {r : ℝ} (hν : IsNonNegIntOrder ν) (hr : 0 < r) (hrL : r < ‖x - c‖) :
    hankelCauchyDifferintegral ν c x r (fun _ ↦ (1 : ℂ)) =
      (Gamma (1 - ν))⁻¹ * (x - c) ^ (-ν) := by
  have h := hankelCauchyDifferintegral_rayAlignedCpow (b := 0) hν (by norm_num) hr hrL
  have h1 : rayAlignedCpow c x 0 = fun _ ↦ (1 : ℂ) :=
    funext fun z ↦ rayAlignedCpow_zero_exp c x z
  rw [h1] at h
  simpa [Gamma_one, one_div] using h

end SingularPowerEvaluation

/-! ### Osler's fractional Leibniz product rule -/

section OslerProductRule

private lemma cauchy_taylor_coeff_bound
    {x : ℂ} {R : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall x R)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ‖iteratedDeriv n f x / (n.factorial : ℂ)‖ ≤ C * R⁻¹ ^ n := by
  let Rnn : ℝ≥0 := ⟨R, hR.le⟩
  have hR_eq : (Rnn : ℝ) = R := rfl
  have hfp := (hR_eq.symm ▸ hf : DifferentiableOn ℂ f (closedBall x Rnn))
    |>.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < Rnn from hR)
  have hcoeff : ∀ n : ℕ, cauchyPowerSeries f x R n (fun _ ↦ (1 : ℂ)) =
      iteratedDeriv n f x / (n.factorial : ℂ) := fun n ↦ by
    have hfac := hfp.factorial_smul (1 : ℂ) n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
      one_pow, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, smul_eq_mul, one_mul, hR_eq] at hfac
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    apply mul_left_cancel₀ hne; rw [hfac]; field_simp [hne]
  refine ⟨(2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap x R θ)‖,
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _),
    fun n ↦ ?_⟩
  rw [← hcoeff n]
  have hop := ContinuousMultilinearMap.le_opNorm (cauchyPowerSeries f x R n) (fun _ ↦ (1 : ℂ))
  simp only [Finset.prod_const_one, mul_one, norm_one] at hop
  exact hop.trans (by simpa [abs_of_pos hR] using norm_cauchyPowerSeries_le f x R n)

private lemma hasSum_taylor_on_closedBall
    {x : ℂ} {R : ℝ} {v : ℂ → ℂ} (hR : 0 < R)
    (hv : DifferentiableOn ℂ v (closedBall x R)) {z : ℂ} (hz : z ∈ ball x R) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n v x / (n.factorial : ℂ)) * (z - x) ^ n) (v z) := by
  let Rnn : ℝ≥0 := ⟨R, hR.le⟩
  have hR_eq : (Rnn : ℝ) = R := rfl
  have hfp := (hR_eq.symm ▸ hv : DifferentiableOn ℂ v (closedBall x Rnn))
    |>.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < Rnn from hR)
  have hmem : z - x ∈ Metric.eball (0 : ℂ) (Rnn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, hR_eq]
    simpa [mem_ball, dist_eq_norm] using hz
  have hs := hfp.hasSum hmem
  rw [add_sub_cancel] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hfac := hfp.factorial_smul (z - x) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, smul_eq_mul] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hne; rw [hfac]; field_simp [hne]

private lemma hasSum_hankel_radial_osler
    {ν c x : ℂ} {r R : ℝ} {u v : ℂ → ℂ}
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hLR : ‖x - c‖ < R)
    (hu_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ u (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))
      volume r ‖x - c‖)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    HasSum
      (fun n : ℕ ↦ (iteratedDeriv n v x / (n.factorial : ℂ)) *
        ∫ ρ : ℝ in r..‖x - c‖,
          (ρ : ℂ) ^ (-ν - 1) *
            (u (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) *
              ((x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) - x) ^ n))
      (∫ ρ : ℝ in r..‖x - c‖,
        (ρ : ℂ) ^ (-ν - 1) *
          (u (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) *
            v (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))) := by
  set L : ℝ := ‖x - c‖
  have hL : 0 < L := hr.trans hrL
  have hR : 0 < R := hL.trans hLR
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hL)
  set dir : ℂ := (L : ℂ)⁻¹ * (x - c)
  have hdir_norm : ‖dir‖ = 1 := norm_unitDir hxc
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n v x / (n.factorial : ℂ)
  obtain ⟨C, hC_nn, hC_bound⟩ := cauchy_taylor_coeff_bound hR hv
  have hu_ker_int := intervalIntegrable_cpow_mul hr hrL.le (-ν - 1) hu_rad
  let Fr : ℕ → ℝ → ℂ := fun n ρ ↦
    a n * ((ρ : ℂ) ^ (-ν - 1) * (u (x - (ρ : ℂ) * dir) * ((x - (ρ : ℂ) * dir) - x) ^ n))
  let Br : ℕ → ℝ → ℝ := fun n ρ ↦
    (C * (L / R) ^ n) * ‖(ρ : ℂ) ^ (-ν - 1) * u (x - (ρ : ℂ) * dir)‖
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (F := Fr) Br
    (fun n ↦ (intervalIntegrable_iff.mp <|
      ((hu_ker_int.continuousOn_mul ((by fun_prop : Continuous fun ρ : ℝ ↦
        ((x - (ρ : ℂ) * dir) - x) ^ n).continuousOn)).const_mul (a n)).congr fun ρ _ ↦ by
        dsimp [Fr]; ring).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun ρ hρ ↦ by
      rw [uIoc_of_le hrL.le] at hρ; have hρ_nn : 0 ≤ ρ := (hr.trans hρ.1).le
      change ‖Fr n ρ‖ ≤ Br n ρ
      rw [show Fr n ρ = (a n * ((x - (ρ : ℂ) * dir) - x) ^ n) *
          ((ρ : ℂ) ^ (-ν - 1) * u (x - (ρ : ℂ) * dir)) by dsimp [Fr]; ring,
        norm_mul, norm_mul, norm_pow, show (x - (ρ : ℂ) * dir) - x = -((ρ : ℂ) * dir) by ring,
        norm_neg, norm_mul, norm_ofReal_nonneg hρ_nn, hdir_norm, mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖a n‖ * ρ ^ n ≤ (C * R⁻¹ ^ n) * L ^ n :=
            mul_le_mul (hC_bound n) (pow_le_pow_left₀ hρ_nn hρ.2 n) (pow_nonneg hρ_nn n)
              (mul_nonneg hC_nn (pow_nonneg (inv_nonneg.mpr hR.le) n))
        _ = C * (L / R) ^ n := by rw [div_eq_mul_inv, mul_pow]; ring)
    (Eventually.of_forall fun _ _ ↦
      ((summable_geometric_of_lt_one (div_nonneg hL.le hR.le) ((div_lt_one hR).mpr hLR))
        |>.mul_left C).mul_right _)
    (by
      have hBr_eq : (fun ρ : ℝ ↦ ∑' n : ℕ, Br n ρ) =
          fun ρ : ℝ ↦ (∑' n : ℕ, C * (L / R) ^ n) *
            ‖(ρ : ℂ) ^ (-ν - 1) * u (x - (ρ : ℂ) * dir)‖ :=
        funext fun _ ↦ tsum_mul_right
      rw [hBr_eq]
      exact hu_ker_int.norm.const_mul _)
    (Eventually.of_forall fun ρ hρ ↦ by
      rw [uIoc_of_le hrL.le] at hρ
      have hpt : x - (ρ : ℂ) * dir ∈ ball x R := by
        rw [mem_ball, dist_eq_norm, show x - (ρ : ℂ) * dir - x = -((ρ : ℂ) * dir) by ring,
          norm_neg, norm_mul, norm_ofReal_nonneg (hr.trans hρ.1).le, hdir_norm, mul_one]
        exact hρ.2.trans_lt hLR
      have hst := (hasSum_taylor_on_closedBall hR hv hpt).mul_left
        ((ρ : ℂ) ^ (-ν - 1) * u (x - (ρ : ℂ) * dir))
      rw [show ((ρ : ℂ) ^ (-ν - 1) * u (x - (ρ : ℂ) * dir)) * v (x - (ρ : ℂ) * dir) =
          (ρ : ℂ) ^ (-ν - 1) * (u (x - (ρ : ℂ) * dir) * v (x - (ρ : ℂ) * dir)) by
        ring] at hst
      exact hst.congr_fun fun n ↦ by dsimp [Fr, a]; ring)).congr_fun fun n ↦
    (intervalIntegral.integral_const_mul (a n) _).symm

private lemma hasSum_hankel_arc_osler
    {ν c x : ℂ} {r R : ℝ} {u v : ℂ → ℂ}
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hLR : ‖x - c‖ < R)
    (hu_ball : DifferentiableOn ℂ u (closedBall x r))
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    HasSum
      (fun n : ℕ ↦ (iteratedDeriv n v x / (n.factorial : ℂ)) *
        ∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (-I * (θ : ℂ) * ν) *
            (u (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) *
              ((x + (r : ℂ) * exp (I * (θ : ℂ)) *
                ((‖x - c‖ : ℂ)⁻¹ * (x - c))) - x) ^ n))
      (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) *
          (u (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) *
            v (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))) := by
  have hL : 0 < ‖x - c‖ := hr.trans hrL
  have hR : 0 < R := hL.trans hLR
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hL)
  set dir : ℂ := (‖x - c‖ : ℂ)⁻¹ * (x - c)
  have hdir_norm : ‖dir‖ = 1 := norm_unitDir hxc
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n v x / (n.factorial : ℂ)
  obtain ⟨C, hC_nn, hC_bound⟩ := cauchy_taylor_coeff_bound hR hv
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hu_arc : ContinuousOn
      (fun θ : ℝ ↦ exp (-I * (θ : ℂ) * ν) * u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir))
      (Icc (-Real.pi) Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).mul <|
      hu_ball.continuousOn.comp
        (Continuous.continuousOn (by fun_prop)) fun θ _ ↦ mem_closedBall_arc hxc hr.le θ
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_arc
  let Fa : ℕ → ℝ → ℂ := fun n θ ↦
    a n * (exp (-I * (θ : ℂ) * ν) *
      (u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) *
        ((x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) - x) ^ n))
  let Ba : ℕ → ℝ → ℝ := fun n _ ↦ C * Mu * (r / R) ^ n
  have hFa_cont : ∀ n : ℕ, ContinuousOn (Fa n) (Icc (-Real.pi) Real.pi) := fun n ↦
    (((continuousOn_const (c := a n)).mul hu_arc).mul
      (Continuous.continuousOn (f := fun θ : ℝ ↦
        ((x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) - x) ^ n) (by fun_prop))).congr
      fun θ _ ↦ by dsimp [Fa]; ring
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (F := Fa) Ba
    (fun n ↦ (intervalIntegrable_iff.mp <|
      ContinuousOn.intervalIntegrable_of_Icc hle_pi (hFa_cont n)).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun θ hθ ↦ by
      rw [uIoc_of_le hle_pi] at hθ; change ‖Fa n θ‖ ≤ Ba n θ
      have hpt_norm : ‖(x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) - x‖ = r := by
        rw [show (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) - x =
          (r : ℂ) * exp (I * (θ : ℂ)) * dir by ring, norm_mul, norm_mul,
          norm_ofReal_nonneg hr.le, mul_comm I (θ : ℂ), norm_exp_ofReal_mul_I,
          hdir_norm, mul_one, mul_one]
      have hFa_split : Fa n θ = a n *
          ((exp (-I * (θ : ℂ) * ν) * u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir)) *
            ((x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) - x) ^ n) := by dsimp [Fa]; ring
      rw [hFa_split, norm_mul, norm_mul, norm_pow, hpt_norm]
      exact (mul_le_mul (hC_bound n)
        (mul_le_mul_of_nonneg_right (hMu θ ⟨hθ.1.le, hθ.2⟩) (pow_nonneg hr.le n))
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le n))
        (mul_nonneg hC_nn (pow_nonneg (inv_nonneg.mpr hR.le) n))).trans_eq
        (by dsimp [Ba]; rw [div_eq_mul_inv, mul_pow]; ring))
    (Eventually.of_forall fun _ _ ↦
      (summable_geometric_of_lt_one (div_nonneg hr.le hR.le)
        ((div_lt_one hR).mpr (hrL.trans hLR))).mul_left (C * Mu))
    (intervalIntegrable_const (c := ∑' n : ℕ, C * Mu * (r / R) ^ n))
    (Eventually.of_forall fun θ _ ↦ by
      have hst := (hasSum_taylor_on_closedBall hR hv
        ((closedBall_subset_ball (hrL.trans hLR)) (mem_closedBall_arc hxc hr.le θ))).mul_left
        (exp (-I * (θ : ℂ) * ν) * u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir))
      rw [show (exp (-I * (θ : ℂ) * ν) * u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir)) *
          v (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) =
        exp (-I * (θ : ℂ) * ν) * (u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) *
          v (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir)) by ring] at hst
      exact hst.congr_fun fun n ↦ by dsimp [Fa, a]; ring)).congr_fun fun n ↦
    (intervalIntegral.integral_const_mul (a n) _).symm

/-- Osler's fractional Leibniz product rule (`HasSum` form): for
$\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$, $0 < r < \|x - c\| < R$, $u$ holomorphic on
$\overline{B}(x, r)$ and radially integrable on $[r, \|x - c\|]$, and $v$ holomorphic on
$\overline{B}(x, R)$,
$D_{c+}^\nu (u v)(x) = \sum_{n=0}^\infty \binom{\nu}{n} D_{c+}^{\nu - n} u(x)\, D_{c+}^n v(x)$. -/
theorem hasSum_hankelCauchyDifferintegral_mul_osler
    {ν c x : ℂ} {r R : ℝ} {u v : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν)
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hLR : ‖x - c‖ < R)
    (hu_ball : DifferentiableOn ℂ u (closedBall x r))
    (hu_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ u (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))
      volume r ‖x - c‖)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    HasSum
      (fun n : ℕ ↦ Ring.choose ν n *
        hankelCauchyDifferintegral (ν - (n : ℂ)) c x r u *
        hankelCauchyDifferintegral (n : ℂ) c x r v)
      (hankelCauchyDifferintegral ν c x r (fun z ↦ u z * v z)) := by
  have hL : 0 < ‖x - c‖ := hr.trans hrL
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hL)
  have hv_r : DifferentiableOn ℂ v (closedBall x r) :=
    hv.mono (closedBall_subset_closedBall (hrL.trans hLR).le)
  by_cases hnat : ∃ m : ℕ, ν = (m : ℂ)
  · rcases hnat with ⟨m, rfl⟩
    change HasSum _ (hankelCauchyDifferintegral (m : ℂ) c x r (u * v))
    rw [hankelCauchyDifferintegral_natCast_eq_iteratedDeriv m hxc hr (hu_ball.mul hv_r),
      iteratedDeriv_mul (hu_ball.analyticAt (closedBall_mem_nhds x hr)).contDiffAt
        (hv_r.analyticAt (closedBall_mem_nhds x hr)).contDiffAt]
    have hsum_eq :
        (∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℂ) * iteratedDeriv i u x * iteratedDeriv (m - i) v x) =
          ∑ n ∈ Finset.range (m + 1),
            Ring.choose (m : ℂ) n *
              hankelCauchyDifferintegral ((m : ℂ) - (n : ℂ)) c x r u *
              hankelCauchyDifferintegral (n : ℂ) c x r v := by
      refine Finset.sum_bij (fun i _ ↦ m - i)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
        (fun n hn ↦ ⟨m - n, Finset.mem_range.mpr (by rw [Finset.mem_range] at hn; omega),
          by rw [Finset.mem_range] at hn; omega⟩) fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; have him : i ≤ m := by omega
      rw [Ring.choose_natCast, Nat.choose_symm him,
        show (m : ℂ) - ((m - i : ℕ) : ℂ) = (i : ℂ) by rw [Nat.cast_sub him]; ring,
        hankelCauchyDifferintegral_natCast_eq_iteratedDeriv i hxc hr hu_ball,
        hankelCauchyDifferintegral_natCast_eq_iteratedDeriv (m - i) hxc hr hv_r]
    rw [hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
  · push Not at hnat
    have hpole : ∀ n : ℕ, IsNonNegIntOrder (ν - (n : ℂ)) := hν.sub_nat hnat
    set dir : ℂ := (‖x - c‖ : ℂ)⁻¹ * (x - c)
    let a : ℕ → ℂ := fun n ↦ iteratedDeriv n v x / (n.factorial : ℂ)
    have hrad_hasSum := hasSum_hankel_radial_osler (ν := ν) hr hrL hLR hu_rad hv
    have harc_hasSum := hasSum_hankel_arc_osler (ν := ν) hr hrL hLR hu_ball hv
    have hcomb := (((hrad_hasSum.mul_left (-2 * I * sin ((π : ℂ) * ν))).add
        (harc_hasSum.mul_left (I * (r : ℂ) ^ (-ν)))).mul_left (dir ^ (-ν))).mul_left
      (Gamma (ν + 1) / (2 * (π : ℂ) * I))
    have hsum_eq : (Gamma (ν + 1) / (2 * (π : ℂ) * I)) * (dir ^ (-ν) *
        ((-2 * I * sin ((π : ℂ) * ν)) *
            (∫ ρ : ℝ in r..‖x - c‖,
              (ρ : ℂ) ^ (-ν - 1) * (u (x - (ρ : ℂ) * dir) * v (x - (ρ : ℂ) * dir))) +
          I * (r : ℂ) ^ (-ν) *
            (∫ θ : ℝ in (-Real.pi)..Real.pi,
              exp (-I * (θ : ℂ) * ν) *
                (u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) *
                  v (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir))))) =
        hankelCauchyDifferintegral ν c x r (fun z ↦ u z * v z) := by
      rw [hankelCauchyDifferintegral_eq]; dsimp only [dir]; ring
    rw [hsum_eq] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    have hterm : (Gamma (ν + 1) / (2 * (π : ℂ) * I)) * (dir ^ (-ν) *
        ((-2 * I * sin ((π : ℂ) * ν)) * (a n * ∫ ρ : ℝ in r..‖x - c‖,
            (ρ : ℂ) ^ (-ν - 1) *
              (u (x - (ρ : ℂ) * dir) * ((x - (ρ : ℂ) * dir) - x) ^ n)) +
          I * (r : ℂ) ^ (-ν) * (a n * ∫ θ : ℝ in (-Real.pi)..Real.pi,
            exp (-I * (θ : ℂ) * ν) *
              (u (x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) *
                ((x + (r : ℂ) * exp (I * (θ : ℂ)) * dir) - x) ^ n)))) =
        a n * hankelCauchyDifferintegral ν c x r (fun z ↦ u z * (z - x) ^ n) := by
      rw [hankelCauchyDifferintegral_eq]; dsimp only [dir]; ring
    rw [hterm, hankelCauchyDifferintegral_def ν,
      hankelCauchyContourIntegral_mul_sub_pow ν n hxc hr hrL.le u,
      hankelCauchyDifferintegral_natCast_eq_iteratedDeriv n hxc hr hv_r,
      hankelCauchyDifferintegral_def (ν - (n : ℂ)),
      (hpole n).gamma_add_one_div_factorial_mul_gamma_sub]
    dsimp [a]
    field_simp [(hpole n).Gamma_add_one_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      two_pi_I_ne_zero]

/-- Summability (`Summable`) of Osler's fractional Leibniz series. -/
theorem summable_hankelCauchyDifferintegral_mul_osler
    {ν c x : ℂ} {r R : ℝ} {u v : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν)
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hLR : ‖x - c‖ < R)
    (hu_ball : DifferentiableOn ℂ u (closedBall x r))
    (hu_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ u (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))
      volume r ‖x - c‖)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    Summable
      (fun n : ℕ ↦ Ring.choose ν n *
        hankelCauchyDifferintegral (ν - (n : ℂ)) c x r u *
        hankelCauchyDifferintegral (n : ℂ) c x r v) :=
  (hasSum_hankelCauchyDifferintegral_mul_osler hν hr hrL hLR hu_ball hu_rad hv).summable

/-- Osler's fractional Leibniz product rule (`tsum` form). -/
theorem hankelCauchyDifferintegral_mul_eq_tsum
    {ν c x : ℂ} {r R : ℝ} {u v : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν)
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hLR : ‖x - c‖ < R)
    (hu_ball : DifferentiableOn ℂ u (closedBall x r))
    (hu_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ u (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))
      volume r ‖x - c‖)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    hankelCauchyDifferintegral ν c x r (fun z ↦ u z * v z) =
      ∑' n : ℕ, Ring.choose ν n *
        hankelCauchyDifferintegral (ν - (n : ℂ)) c x r u *
        hankelCauchyDifferintegral (n : ℂ) c x r v :=
  (hasSum_hankelCauchyDifferintegral_mul_osler hν hr hrL hLR hu_ball hu_rad hv).tsum_eq.symm

/-- Osler's fractional Leibniz product rule (`HasSum` form) for singular-power analytic factors
$u(z) = (z - c)^b \eta(z)$ (`rayAlignedCpow`) with $\mathrm{Re}(b) > -1$ and $v$ analytic on
$\overline{B}(x, R)$ ($0 < r < \|x - c\| < R$). -/
theorem hasSum_hankelCauchyDifferintegral_rayAlignedCpow_mul_osler
    {ν b c x : ℂ} {r R : ℝ} {U : Set ℂ} {η v : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν) (hb : -1 < b.re)
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hLR : ‖x - c‖ < R)
    (hseg : segment ℝ c x ⊆ U) (hball_r : closedBall x r ⊆ U)
    (hη : DifferentiableOn ℂ η U)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    HasSum
      (fun n : ℕ ↦ Ring.choose ν n *
        hankelCauchyDifferintegral (ν - (n : ℂ)) c x r
          (fun z ↦ rayAlignedCpow c x b z * η z) *
        hankelCauchyDifferintegral (n : ℂ) c x r v)
      (hankelCauchyDifferintegral ν c x r
        (fun z ↦ (rayAlignedCpow c x b z * η z) * v z)) := by
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans hrL))
  have hu_ball : DifferentiableOn ℂ (fun z ↦ rayAlignedCpow c x b z * η z) (closedBall x r) :=
    ((differentiableOn_rayAlignedCpow c x b).mono
      ((closedBall_subset_ball hrL).trans (ball_subset_rayAlignedSlitDomain hxc))).mul
      (hη.mono hball_r)
  have hη_cont : ContinuousOn
      (fun ρ : ℝ ↦ η (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))
      (uIcc r ‖x - c‖) := by
    rw [uIcc_of_le hrL.le]
    exact hη.continuousOn.comp
      (Continuous.continuousOn (by fun_prop))
      fun ρ hρ ↦ hseg (mem_segment_sub_mul_unitDir hxc (hr.le.trans hρ.1) hρ.2)
  have hu_rad : IntervalIntegrable
      (fun ρ : ℝ ↦
        rayAlignedCpow c x b (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) *
        η (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) volume r ‖x - c‖ :=
    ((intervalIntegrable_rayAlignedCpow_radial hb hr hrL).continuousOn_mul hη_cont).congr
      fun ρ _ ↦ mul_comm _ _
  exact hasSum_hankelCauchyDifferintegral_mul_osler hν hr hrL hLR hu_ball hu_rad hv

/-- Osler's fractional Leibniz product rule (`tsum` form) for singular-power analytic factors
$u(z) = (z - c)^b \eta(z)$ with $\mathrm{Re}(b) > -1$. -/
theorem hankelCauchyDifferintegral_rayAlignedCpow_mul_eq_tsum
    {ν b c x : ℂ} {r R : ℝ} {U : Set ℂ} {η v : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν) (hb : -1 < b.re)
    (hr : 0 < r) (hrL : r < ‖x - c‖) (hLR : ‖x - c‖ < R)
    (hseg : segment ℝ c x ⊆ U) (hball_r : closedBall x r ⊆ U)
    (hη : DifferentiableOn ℂ η U)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    hankelCauchyDifferintegral ν c x r
        (fun z ↦ (rayAlignedCpow c x b z * η z) * v z) =
      ∑' n : ℕ, Ring.choose ν n *
        hankelCauchyDifferintegral (ν - (n : ℂ)) c x r
          (fun z ↦ rayAlignedCpow c x b z * η z) *
        hankelCauchyDifferintegral (n : ℂ) c x r v :=
  (hasSum_hankelCauchyDifferintegral_rayAlignedCpow_mul_osler
    hν hb hr hrL hLR hseg hball_r hη hv).tsum_eq.symm

/-- Osler's fractional Leibniz product rule (`HasSum` form) at $c = 0$ for literal principal-branch
factors $z^b \eta(z)$ with $\mathrm{Re}(b) > -1$, $0 < r < \|x\| < R$, and
$\overline{B}(x, r) \subseteq \mathrm{slitPlane}$. -/
theorem hasSum_hankelCauchyDifferintegral_zero_cpow_mul_osler
    {ν b x : ℂ} {r R : ℝ} {U : Set ℂ} {η v : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν) (hb : -1 < b.re)
    (hr : 0 < r) (hrx : r < ‖x‖) (hxR : ‖x‖ < R)
    (hball_slit : closedBall x r ⊆ slitPlane)
    (hseg : segment ℝ 0 x ⊆ U) (hball_r : closedBall x r ⊆ U)
    (hη : DifferentiableOn ℂ η U)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    HasSum
      (fun n : ℕ ↦ Ring.choose ν n *
        hankelCauchyDifferintegral (ν - (n : ℂ)) 0 x r (fun z ↦ z ^ b * η z) *
        hankelCauchyDifferintegral (n : ℂ) 0 x r v)
      (hankelCauchyDifferintegral ν 0 x r (fun z ↦ (z ^ b * η z) * v z)) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (hr.trans hrx)
  have hbase := hasSum_hankelCauchyDifferintegral_rayAlignedCpow_mul_osler
    hν hb hr (by simpa using hrx) (by simpa using hxR) hseg hball_r hη hv
  have hcongr_u : ∀ μ : ℂ,
      hankelCauchyDifferintegral μ 0 x r (fun z ↦ rayAlignedCpow 0 x b z * η z) =
        hankelCauchyDifferintegral μ 0 x r (fun z ↦ z ^ b * η z) := fun μ ↦
    hankelCauchyDifferintegral_congr_on_contour μ hr (by simpa using hrx)
      (fun z hz ↦ by rw [rayAlignedCpow_zero_eq_cpow_of_segment hx b hz])
      (fun z hz ↦ by rw [rayAlignedCpow_zero_eq_cpow_of_closedBall_slitPlane b hrx hball_slit hz])
  have hcongr_uv :
      hankelCauchyDifferintegral ν 0 x r (fun z ↦ (rayAlignedCpow 0 x b z * η z) * v z) =
        hankelCauchyDifferintegral ν 0 x r (fun z ↦ (z ^ b * η z) * v z) :=
    hankelCauchyDifferintegral_congr_on_contour ν hr (by simpa using hrx)
      (fun z hz ↦ by rw [rayAlignedCpow_zero_eq_cpow_of_segment hx b hz])
      (fun z hz ↦ by rw [rayAlignedCpow_zero_eq_cpow_of_closedBall_slitPlane b hrx hball_slit hz])
  rw [hcongr_uv] at hbase
  exact hbase.congr_fun fun n ↦ by rw [hcongr_u (ν - (n : ℂ))]

/-- Osler's fractional Leibniz product rule (`tsum` form) at $c = 0$ for literal principal-branch
factors $z^b \eta(z)$ with $\mathrm{Re}(b) > -1$. -/
theorem hankelCauchyDifferintegral_zero_cpow_mul_eq_tsum
    {ν b x : ℂ} {r R : ℝ} {U : Set ℂ} {η v : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν) (hb : -1 < b.re)
    (hr : 0 < r) (hrx : r < ‖x‖) (hxR : ‖x‖ < R)
    (hball_slit : closedBall x r ⊆ slitPlane)
    (hseg : segment ℝ 0 x ⊆ U) (hball_r : closedBall x r ⊆ U)
    (hη : DifferentiableOn ℂ η U)
    (hv : DifferentiableOn ℂ v (closedBall x R)) :
    hankelCauchyDifferintegral ν 0 x r (fun z ↦ (z ^ b * η z) * v z) =
      ∑' n : ℕ, Ring.choose ν n *
        hankelCauchyDifferintegral (ν - (n : ℂ)) 0 x r (fun z ↦ z ^ b * η z) *
        hankelCauchyDifferintegral (n : ℂ) 0 x r v :=
  (hasSum_hankelCauchyDifferintegral_zero_cpow_mul_osler
    hν hb hr hrx hxR hball_slit hseg hball_r hη hv).tsum_eq.symm

end OslerProductRule

end Complex
