module

public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Zalcman
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lehto–Virtanen Spherical Derivative Bound on the Upper Half-Plane

This module establishes the Lehto–Virtanen–Marty normal-family spherical derivative estimate for
holomorphic functions on the open upper half-plane `ℍₒ = UpperHalfPlane.upperHalfPlaneSet`
omitting two finite complex values: there exists a universal positive constant `C > 0` (depending
on the two omitted values) such that `f^♯(z) * z.im ≤ C` for every holomorphic function `f` on `ℍₒ`
omitting those values and every `z ∈ ℍₒ`, together with the chain rule for `Complex.sphericalDeriv`
on `ℂ` and the sharpness witness `Complex.exp` showing that omitting a single value is
insufficient.

## Main declarations

* `Complex.sphericalDeriv_comp_of_differentiableAt`: chain rule
  `sphericalDeriv (f ∘ g) z = sphericalDeriv f (g z) * ‖deriv g z‖` on `ℂ`.
* `ValueDistribution.exists_sphericalDeriv_mul_im_le_of_omits_zero_one`: uniform bound
  `sphericalDeriv f z * z.im ≤ C` for holomorphic functions on `ℍₒ` omitting `0` and `1`, proved
  via Zalcman's rescaling lemma, Hurwitz's theorem, and Picard's little theorem.
* `ValueDistribution.exists_sphericalDeriv_mul_im_le_of_omits_two_values`: extension to arbitrary
  distinct omitted values `a ≠ b` via affine rescaling.
* `ValueDistribution.not_bddAbove_sphericalDeriv_mul_im_exp`: sharpness witness showing
  `Complex.exp` is differentiable and omits `0` on `ℍₒ`, yet `sphericalDeriv Complex.exp z * z.im`
  is unbounded above on `ℍₒ`.
-/

public section

open Complex Filter Metric Set
open scoped Topology

namespace Complex

/-- Chain rule for the spherical derivative on `ℂ`: if `f` is complex-differentiable at `g z`
and `g` is complex-differentiable at `z`, then `(f ∘ g)^♯(z) = f^♯(g z) * ‖deriv g z‖`. -/
theorem sphericalDeriv_comp_of_differentiableAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (g z)) (hg : DifferentiableAt ℂ g z) :
    sphericalDeriv (f ∘ g) z = sphericalDeriv f (g z) * ‖deriv g z‖ := by
  rw [sphericalDeriv_complex_eq, sphericalDeriv_complex_eq,
    (hf.hasDerivAt.comp z hg.hasDerivAt).deriv, Function.comp_apply, norm_mul, mul_div_right_comm]

end Complex

namespace ValueDistribution

private lemma convex_upperHalfPlaneSet : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).im
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp [Complex.real_smul]
  rw [him]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_one : b = 1 := by linarith
    subst hb_one
    simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))

private lemma isPreconnected_upperHalfPlaneSet :
    IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
  convex_upperHalfPlaneSet.isPreconnected

private lemma affine_upperHalfPlaneSet_mapsTo {z₀ : ℂ}
    (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    MapsTo (fun w : ℂ ↦ (z₀.im : ℂ) * w + (z₀.re : ℂ))
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  have hz₀_pos : 0 < z₀.im := hz₀
  have hw_pos : 0 < w.im := hw
  change 0 < ((z₀.im : ℂ) * w + (z₀.re : ℂ)).im
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  exact mul_pos hz₀_pos hw_pos

private lemma omits_value_of_zalcman_limit {g : ℕ → ℂ → ℂ} {h : ℂ → ℂ}
    {φ : ℕ → ℕ} {ζ : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hg_diff : ∀ n, DifferentiableOn ℂ (g n) UpperHalfPlane.upperHalfPlaneSet)
    (hmaps : ∀ R > 0, ∀ᶠ k in atTop,
      ∀ z ∈ ball (0 : ℂ) R, ζ k + (ρ k : ℂ) • z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hh_diff : Differentiable ℂ h) (hh_nc : ¬ (∃ c : ℂ, ∀ z, h z = c))
    (hh_conv : TendstoLocallyUniformlyOn
      (fun k z ↦ g (φ k) (ζ k + (ρ k : ℂ) • z)) h atTop Set.univ)
    {v : ℂ} (hg_omit : ∀ n, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, g n z ≠ v) :
    ∀ w : ℂ, h w ≠ v := by
  intro w
  let R : ℝ := ‖w‖ + 1
  have hR : 0 < R := by positivity
  have hw_ball : w ∈ ball (0 : ℂ) R := by
    simp [R]
  let F : ℕ → ℂ → ℂ := fun k z ↦ g (φ k) (ζ k + (ρ k : ℂ) • z)
  have hF_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) R) := by
    filter_upwards [hmaps R hR] with k hk
    have haff : DifferentiableOn ℂ (fun z : ℂ ↦ ζ k + (ρ k : ℂ) • z) (ball (0 : ℂ) R) :=
      ((differentiable_id.const_smul (ρ k : ℂ)).const_add (ζ k)).differentiableOn
    exact (hg_diff (φ k)).comp haff hk
  have hF_omit : ∃ᶠ k in atTop, ∀ z ∈ ball (0 : ℂ) R, F k z ≠ v := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [hmaps R hR] with k hk z hz
    exact hg_omit (φ k) _ (hk z hz)
  have hh_nc_ball : ¬ ∀ z ∈ ball (0 : ℂ) R, h z = v := by
    intro hc
    have h_ev : h =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ v :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) hc
    have h_univ : ∀ z ∈ Set.univ, h z = v :=
      Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_univ
        isPreconnected_univ hh_diff.differentiableOn (mem_univ (0 : ℂ)) h_ev
    exact hh_nc ⟨v, fun z ↦ h_univ z (mem_univ z)⟩
  exact Complex.hurwitz_forall_ne isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    hF_diff (hh_conv.mono (subset_univ _)) hF_omit hh_nc_ball w hw_ball

/-- **Lehto–Virtanen bound for functions omitting `0` and `1`**: there exists a universal
constant `C > 0` such that every holomorphic function `f` on `ℍₒ` omitting `0` and `1` satisfies
`Complex.sphericalDeriv f z * z.im ≤ C` for all `z ∈ ℍₒ`. -/
theorem exists_sphericalDeriv_mul_im_le_of_omits_zero_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet →
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z ≠ 0 ∧ f z ≠ 1) →
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, Complex.sphericalDeriv f z * z.im ≤ C := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ (fn : ℂ → ℂ) (zn : ℂ),
      DifferentiableOn ℂ fn UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, fn w ≠ 0 ∧ fn w ≠ 1) ∧
      zn ∈ UpperHalfPlane.upperHalfPlaneSet ∧
      (n : ℝ) + 1 < Complex.sphericalDeriv fn zn * zn.im := by
    intro n
    obtain ⟨fn, hfn, homit, zn, hzn, hbig⟩ := hnot ((n : ℝ) + 1) (by positivity)
    exact ⟨fn, zn, hfn, homit, hzn, hbig⟩
  choose f z hf_diff hf_omit hz_mem hz_big using hseq
  let T : ℕ → ℂ → ℂ := fun n w ↦ ((z n).im : ℂ) * w + ((z n).re : ℂ)
  let g : ℕ → ℂ → ℂ := fun n ↦ f n ∘ T n
  have hT_diff : ∀ n, Differentiable ℂ (T n) := fun n ↦
    ((differentiable_id.const_mul ((z n).im : ℂ)).add_const ((z n).re : ℂ))
  have hT_maps : ∀ n, MapsTo (T n) UpperHalfPlane.upperHalfPlaneSet
      UpperHalfPlane.upperHalfPlaneSet :=
    fun n ↦ affine_upperHalfPlaneSet_mapsTo (hz_mem n)
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) UpperHalfPlane.upperHalfPlaneSet := fun n ↦
    (hf_diff n).comp (hT_diff n).differentiableOn (hT_maps n)
  have hg_omit : ∀ n, ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, g n w ≠ 0 ∧ g n w ≠ 1 :=
    fun n w hw ↦ hf_omit n (T n w) (hT_maps n hw)
  have hg_sph : ∀ n : ℕ, (n : ℝ) + 1 < Complex.sphericalDeriv (g n) Complex.I := by
    intro n
    have hTI : T n Complex.I = z n := by
      apply Complex.ext <;> simp [T]
    have hfat : DifferentiableAt ℂ (f n) (T n Complex.I) := by
      rw [hTI]
      exact (hf_diff n (z n) (hz_mem n)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hz_mem n))
    have hT_has : HasDerivAt (T n) ((z n).im : ℂ) Complex.I := by
      simpa [T] using ((hasDerivAt_id Complex.I).const_mul ((z n).im : ℂ)).add_const
        ((z n).re : ℂ)
    have hchain := Complex.sphericalDeriv_comp_of_differentiableAt hfat hT_has.differentiableAt
    have hnorm : ‖deriv (T n) Complex.I‖ = (z n).im := by
      rw [hT_has.deriv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hz_mem n))]
    rw [show g n = f n ∘ T n from rfl, hchain, hTI, hnorm]
    exact hz_big n
  have hnot_norm : ¬ Complex.IsNormalFamilyOn g UpperHalfPlane.upperHalfPlaneSet := by
    intro hnorm
    have hI_mem : ({Complex.I} : Set ℂ) ⊆ UpperHalfPlane.upperHalfPlaneSet :=
      singleton_subset_iff.mpr (by change 0 < Complex.I.im; simp)
    obtain ⟨M, hM⟩ := (Complex.isNormalFamilyOn_iff_bounded_sphericalDeriv
      UpperHalfPlane.isOpen_upperHalfPlaneSet isPreconnected_upperHalfPlaneSet hg_diff).mp
      hnorm {Complex.I} hI_mem isCompact_singleton
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle := hM n Complex.I (mem_singleton Complex.I)
    linarith [hg_sph n]
  obtain ⟨_, φ, ζ, ρ, h, _, _, _, _, _, hmaps, hh_diff, hh_nc, hh_conv, _, _⟩ :=
    Complex.zalcman_lemma UpperHalfPlane.isOpen_upperHalfPlaneSet
      isPreconnected_upperHalfPlaneSet hg_diff hnot_norm
  have hh_ne0 : ∀ w : ℂ, h w ≠ 0 := omits_value_of_zalcman_limit hg_diff hmaps hh_diff hh_nc
    hh_conv (fun n w hw ↦ (hg_omit n w hw).1)
  have hh_ne1 : ∀ w : ℂ, h w ≠ 1 := omits_value_of_zalcman_limit hg_diff hmaps hh_diff hh_nc
    hh_conv (fun n w hw ↦ (hg_omit n w hw).2)
  have hh_pair : ∃ u v : ℂ, h u ≠ h v := by
    by_contra hcon
    push Not at hcon
    exact hh_nc ⟨h 0, fun u ↦ hcon u 0⟩
  have hsub := Complex.subsingleton_compl_range_of_differentiable hh_diff hh_pair
  have h0_mem : (0 : ℂ) ∈ (Set.range h)ᶜ := by
    rintro ⟨w, hw⟩
    exact hh_ne0 w hw
  have h1_mem : (1 : ℂ) ∈ (Set.range h)ᶜ := by
    rintro ⟨w, hw⟩
    exact hh_ne1 w hw
  exact zero_ne_one (hsub h0_mem h1_mem)

/-- **Lehto–Virtanen bound for functions omitting two arbitrary values**: for any distinct
`a b : ℂ`, there exists `C > 0` such that every holomorphic function `f` on `ℍₒ` omitting `a` and
`b` satisfies `Complex.sphericalDeriv f z * z.im ≤ C` for all `z ∈ ℍₒ`. -/
theorem exists_sphericalDeriv_mul_im_le_of_omits_two_values {a b : ℂ} (hab : a ≠ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ),
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet →
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z ≠ a ∧ f z ≠ b) →
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, Complex.sphericalDeriv f z * z.im ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sphericalDeriv_mul_im_le_of_omits_zero_one
  let d : ℂ := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let M : ℝ := 1 + 2 * ‖a‖ ^ 2 / ‖d‖ ^ 2 + 2 / ‖d‖ ^ 2
  have hM_pos : 0 < M := by positivity
  let K : ℝ := ‖d‖ * M
  have hK_pos : 0 < K := mul_pos hd_norm hM_pos
  refine ⟨K * C₀, mul_pos hK_pos hC₀_pos, fun f hf_diff hf_omit z hz ↦ ?_⟩
  let F : ℂ → ℂ := fun w ↦ (f w - a) / d
  have hF_diff : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet :=
    (hf_diff.sub_const a).div_const d
  have hF_omit : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, F w ≠ 0 ∧ F w ≠ 1 := by
    intro w hw
    obtain ⟨hwa, hwb⟩ := hf_omit w hw
    refine ⟨div_ne_zero (sub_ne_zero.mpr hwa) hd, ?_⟩
    intro h1
    rw [div_eq_one_iff_eq hd] at h1
    exact hwb (by linear_combination h1)
  have hf_at : DifferentiableAt ℂ f z :=
    (hf_diff z hz).differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hF_has : HasDerivAt F (deriv f z / d) z :=
    (hf_at.hasDerivAt.sub_const a).div_const d
  have hderiv_norm : ‖deriv f z‖ = ‖d‖ * ‖deriv F z‖ := by
    rw [hF_has.deriv, norm_div, mul_div_cancel₀ _ hd_norm.ne']
  have hden_le : 1 + ‖F z‖ ^ 2 ≤ M * (1 + ‖f z‖ ^ 2) := by
    have htri : ‖f z - a‖ ^ 2 ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      have h1 : ‖f z - a‖ ≤ ‖f z‖ + ‖a‖ := norm_sub_le (f z) a
      have h2 : ‖f z - a‖ ^ 2 ≤ (‖f z‖ + ‖a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖f z‖ - ‖a‖)]
    have hFz_norm : ‖F z‖ ^ 2 = ‖f z - a‖ ^ 2 / ‖d‖ ^ 2 := by
      simp [F, div_pow]
    have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_norm
    rw [hFz_norm]
    have hdiv_le : ‖f z - a‖ ^ 2 / ‖d‖ ^ 2 ≤ (2 * ‖f z‖ ^ 2 + 2 * ‖a‖ ^ 2) / ‖d‖ ^ 2 :=
      div_le_div_of_nonneg_right htri hd2.le
    have hdiff_nn : 0 ≤ M * (1 + ‖f z‖ ^ 2) - (1 + (2 * ‖f z‖ ^ 2 + 2 * ‖a‖ ^ 2) / ‖d‖ ^ 2) := by
      dsimp [M]
      have hterm1 : 0 ≤ ‖f z‖ ^ 2 * (2 * ‖a‖ ^ 2 / ‖d‖ ^ 2) := by positivity
      have hterm2 : 0 ≤ 2 / ‖d‖ ^ 2 := by positivity
      have hterm3 : 0 ≤ ‖f z‖ ^ 2 := sq_nonneg _
      linarith [show M * (1 + ‖f z‖ ^ 2) - (1 + (2 * ‖f z‖ ^ 2 + 2 * ‖a‖ ^ 2) / ‖d‖ ^ 2) =
        ‖f z‖ ^ 2 + 2 / ‖d‖ ^ 2 + ‖f z‖ ^ 2 * (2 * ‖a‖ ^ 2 / ‖d‖ ^ 2) by ring]
    linarith
  have hsph_le : Complex.sphericalDeriv f z ≤ K * Complex.sphericalDeriv F z := by
    rw [Complex.sphericalDeriv_complex_eq, Complex.sphericalDeriv_complex_eq, hderiv_norm]
    have hden_f : 0 < 1 + ‖f z‖ ^ 2 := by positivity
    have hden_F : 0 < 1 + ‖F z‖ ^ 2 := by positivity
    rw [div_le_iff₀ hden_f]
    calc
      ‖d‖ * ‖deriv F z‖ = ‖d‖ * ((‖deriv F z‖ / (1 + ‖F z‖ ^ 2)) * (1 + ‖F z‖ ^ 2)) := by
        rw [div_mul_cancel₀ _ hden_F.ne']
      _ = (‖deriv F z‖ / (1 + ‖F z‖ ^ 2)) * (‖d‖ * (1 + ‖F z‖ ^ 2)) := by ring
      _ ≤ (‖deriv F z‖ / (1 + ‖F z‖ ^ 2)) * (‖d‖ * (M * (1 + ‖f z‖ ^ 2))) := by
        gcongr
      _ = K * (‖deriv F z‖ / (1 + ‖F z‖ ^ 2)) * (1 + ‖f z‖ ^ 2) := by
        dsimp [K]
        ring
  have him_pos : 0 < z.im := hz
  have hbound := hC₀ F hF_diff hF_omit z hz
  calc
    Complex.sphericalDeriv f z * z.im
      ≤ (K * Complex.sphericalDeriv F z) * z.im := by gcongr
    _ = K * (Complex.sphericalDeriv F z * z.im) := by ring
    _ ≤ K * C₀ := by gcongr

/-- Sharpness witness for the Lehto–Virtanen theorem: `Complex.exp` is differentiable and omits
`0` on `ℍₒ`, yet `Complex.sphericalDeriv Complex.exp z * z.im` is unbounded above on `ℍₒ`. -/
theorem not_bddAbove_sphericalDeriv_mul_im_exp :
    DifferentiableOn ℂ Complex.exp UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, Complex.exp z ≠ 0) ∧
      ∀ C : ℝ, ∃ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        C < Complex.sphericalDeriv Complex.exp z * z.im := by
  refine ⟨Complex.differentiable_exp.differentiableOn, fun z _ ↦ Complex.exp_ne_zero z, ?_⟩
  intro C
  let r : ℝ := max 1 (2 * C) + 1
  have hr1 : 1 ≤ r := le_trans (le_max_left 1 (2 * C)) (by linarith)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have h2C_lt : 2 * C < r := lt_of_le_of_lt (le_max_right 1 (2 * C)) (lt_add_one _)
  refine ⟨(r : ℂ) * Complex.I, ?_, ?_⟩
  · change 0 < ((r : ℂ) * Complex.I).im
    simpa using hr_pos
  · have hsph : Complex.sphericalDeriv Complex.exp ((r : ℂ) * Complex.I) = 1 / 2 := by
      rw [Complex.sphericalDeriv_complex_eq, Complex.deriv_exp, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have him : ((r : ℂ) * Complex.I).im = r := by simp
    rw [hsph, him]
    linarith

end ValueDistribution
