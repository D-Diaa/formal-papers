module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Contour.Argument.Divisor

/-!
# Rouché's Theorem on Closed Disks and Polynomial Root Counting

This module establishes the argument principle for holomorphic functions on closed Euclidean disks,
both the symmetric (Estermann) and classical forms of Rouché's theorem on closed disks, and their
application to counting roots of complex polynomials inside open disks.

## Main declarations

* `Complex.circleIntegral_logDeriv_eq_zero_of_mem_slitPlane`:
  vanishing of $\oint_{|z-c|=R} (\varphi'(z)/\varphi(z))\,dz$ when $\varphi$ is analytic along
  $\partial D(c, R)$ and takes values in the slit plane $\mathbb{C} \setminus (-\infty, 0]$.
* `Complex.circleIntegral_logDeriv_eq_two_pi_I_mul_finsum_analyticOrderNatAt`:
  the holomorphic argument principle on a closed disk, expressing
  $\oint_{|z-c|=R} (f'(z)/f(z))\,dz$ as $2\pi\mathrm{i}$ times the sum of vanishing orders of $f$
  in $D(c, R)$.
* `Complex.analyticOrderNatAt_eq_of_norm_sub_lt_add_norm`:
  Estermann's symmetric Rouché theorem on a closed disk under
  $\|f(z) - g(z)\| < \|f(z)\| + \|g(z)\|$ on $\partial D(c, R)$.
* `Complex.analyticOrderNatAt_sum_eq_of_norm_lt`:
  Rouché's theorem on a closed disk under $\|g(z)\| < \|f(z)\|$ on $\partial D(c, R)$.
* `Polynomial.roots_countP_norm_lt_add_eq`:
  invariance of the number of roots (counted with multiplicity) of a complex polynomial in an
  open disk $D(c, R)$ under perturbations bounded in modulus on $\partial D(c, R)$.
* `Polynomial.roots_countP_norm_lt_monomial_add_eq`:
  root-counting specialization to $a z^m + q(z)$ on $D(0, R)$ when $|q(z)| < |a| R^m$ on $|z| = R$.
-/

public section

open Filter Metric Set Topology MeasureTheory
open scoped Real

namespace Complex

private lemma circleMap_mem_sphere {c : ℂ} {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    circleMap c R θ ∈ sphere c R := by
  have hmem : circleMap c R θ ∈ range (circleMap c R) := mem_range_self θ
  rwa [range_circleMap, abs_of_pos hR] at hmem

private lemma sphere_nonempty_of_pos {c : ℂ} {R : ℝ} (hR : 0 < R) :
    (sphere c R).Nonempty :=
  ⟨circleMap c R 0, circleMap_mem_sphere hR 0⟩

private lemma slitPlane_of_norm_sub_lt_add_norm {u v : ℂ}
    (hlt : ‖u - v‖ < ‖u‖ + ‖v‖) : v / u ∈ slitPlane := by
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu, zero_sub, norm_neg, norm_zero, zero_add] at hlt
    exact lt_irrefl _ hlt
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv, sub_zero, norm_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  rw [mem_slitPlane_iff]
  by_contra! hnot
  rcases hnot with ⟨hre, him⟩
  have hdiv_ne : v / u ≠ 0 := div_ne_zero hv0 hu0
  have hdiv_eq : v / u = ((v / u).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [him]
  have hre_neg : (v / u).re < 0 := by
    refine lt_of_le_of_ne hre ?_
    intro hzero
    apply hdiv_ne
    rw [hdiv_eq, hzero, Complex.ofReal_zero]
  set t : ℝ := -(v / u).re
  have ht_pos : 0 < t := neg_pos.mpr hre_neg
  have hv_eq : v = -(t : ℂ) * u := by
    have h1 : v / u = -(t : ℂ) := by
      rw [hdiv_eq]
      simp [t]
    calc
      v = (v / u) * u := (div_mul_cancel₀ v hu0).symm
      _ = -(t : ℂ) * u := by rw [h1]
  have hnorm_v : ‖v‖ = t * ‖u‖ := by
    rw [hv_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hnorm_sub : ‖u - v‖ = ‖u‖ + ‖v‖ := by
    have hsub_eq : u - v = ((1 + t : ℝ) : ℂ) * u := by
      rw [hv_eq, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hsub_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t), add_mul, one_mul, hnorm_v]
  linarith

/-- If `φ : ℂ → ℂ` is analytic at every point of `Metric.sphere c R` (`0 < R`) and maps
`Metric.sphere c R` into `Complex.slitPlane`, then `Complex.log ∘ φ` provides a single-valued
primitive of `logDeriv φ` along the circle, so `circleIntegral (logDeriv φ) c R = 0`. -/
theorem circleIntegral_logDeriv_eq_zero_of_mem_slitPlane {φ : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hφ : ∀ z ∈ sphere c R, AnalyticAt ℂ φ z)
    (hslit : ∀ z ∈ sphere c R, φ z ∈ slitPlane) :
    circleIntegral (logDeriv φ) c R = 0 := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t : ℝ ↦ Complex.log (φ (circleMap c R t)))
        (deriv (circleMap c R) θ • logDeriv φ (circleMap c R θ)) θ := by
    intro θ _
    have hmem : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere hR θ
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (circleMap c R t))
        (deriv (circleMap c R) θ * deriv φ (circleMap c R θ)) θ := by
      simpa only [Function.comp_def, smul_eq_mul] using
        ((hφ _ hmem).differentiableAt.hasDerivAt).scomp θ
          ((differentiable_circleMap c R θ).hasDerivAt)
    have hlog := HasDerivAt.clog_real hcomp (hslit _ hmem)
    convert hlog using 1
    rw [smul_eq_mul, logDeriv_apply, mul_div_assoc]
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap c R) θ • logDeriv φ (circleMap c R θ))
      volume 0 (2 * π) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * π)
    have hd_cont : Continuous (deriv (circleMap c R)) := by
      have hd_eq : deriv (circleMap c R) = fun θ : ℝ ↦ circleMap 0 R θ * I := by
        ext θ
        exact (hasDerivAt_circleMap c R θ).deriv
      rw [hd_eq]
      exact (continuous_circleMap 0 R).mul continuous_const
    have hld_cont : Continuous (fun θ : ℝ ↦ logDeriv φ (circleMap c R θ)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hmem : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere hR θ
      have hne : φ (circleMap c R θ) ≠ 0 := slitPlane_ne_zero (hslit _ hmem)
      have hld_an : AnalyticAt ℂ (logDeriv φ) (circleMap c R θ) := by
        rw [logDeriv]
        exact (hφ _ hmem).deriv.div (hφ _ hmem) hne
      exact hld_an.continuousAt.comp (continuous_circleMap c R).continuousAt
    exact hd_cont.smul hld_cont
  rw [circleIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  exact sub_eq_zero.mpr
    (by simpa using congr_arg (fun z ↦ Complex.log (φ z)) (periodic_circleMap c R 0))

private lemma divisor_ball_eq_analyticOrderNatAt {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hsphere : ∀ z ∈ sphere c R, f z ≠ 0) (z : ℂ) [Decidable (z ∈ ball c R)] :
    (MeromorphicOn.divisor f (ball c R) z : ℂ) =
      ((if z ∈ ball c R then analyticOrderNatAt f z else 0 : ℕ) : ℂ) := by
  by_cases hz : z ∈ ball c R
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)]
    obtain ⟨w, hw⟩ := sphere_nonempty_of_pos hR
    have hw_cl : w ∈ closedBall c R := sphere_subset_closedBall hw
    have hw_ord : meromorphicOrderAt f w ≠ ⊤ := by
      rw [(hf w hw_cl).meromorphicOrderAt_eq,
        (hf w hw_cl).analyticOrderAt_eq_zero.mpr (hsphere w hw)]
      simp
    have hz_ord_ne : meromorphicOrderAt f z ≠ ⊤ :=
      hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
        (convex_closedBall c R).isPreconnected hw_cl (ball_subset_closedBall hz) hw_ord
    have hz_an_ne : analyticOrderAt f z ≠ ⊤ := by
      rw [(hf z (ball_subset_closedBall hz)).meromorphicOrderAt_eq] at hz_ord_ne
      simpa using hz_ord_ne
    rw [MeromorphicOn.divisor_apply (hf.mono ball_subset_closedBall).meromorphicOn hz,
      (hf z (ball_subset_closedBall hz)).meromorphicOrderAt_eq]
    have hcast : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z :=
      ENat.natCast_toNat hz_an_ne
    rw [← hcast, ENat.map_natCast]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)]
    have hzero : MeromorphicOn.divisor f (ball c R) z = 0 := by
      by_contra hne
      exact hz ((MeromorphicOn.divisor f (ball c R)).supportWithinDomain hne)
    simp [hzero]

/-- **Argument principle for holomorphic functions on a closed disk.** If `f : ℂ → ℂ` is
analytic on `Metric.closedBall c R` (`0 < R`) and has no zeros on `Metric.sphere c R`, then
`circleIntegral (logDeriv f) c R` equals `2 * π * I` times the sum of the analytic vanishing orders
of `f` over `Metric.ball c R`. -/
theorem circleIntegral_logDeriv_eq_two_pi_I_mul_finsum_analyticOrderNatAt
    {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hsphere : ∀ z ∈ sphere c R, f z ≠ 0) :
    circleIntegral (logDeriv f) c R =
      2 * (π : ℂ) * I * ((∑ᶠ z ∈ ball c R, analyticOrderNatAt f z : ℕ) : ℂ) := by
  classical
  have hsphere_ord : ∀ z ∈ sphere c R, meromorphicOrderAt f z = 0 := by
    intro z hz
    have hza : AnalyticAt ℂ f z := hf z (sphere_subset_closedBall hz)
    rw [hza.meromorphicOrderAt_eq, hza.analyticOrderAt_eq_zero.mpr (hsphere z hz)]
    rfl
  rw [TauCeti.Contour.argumentPrinciple_divisor hR.le hf.meromorphicOn hsphere_ord]
  congr 1
  have hsupp : Function.HasFiniteSupport ((ball c R).indicator (analyticOrderNatAt f)) := by
    refine (MeromorphicOn.divisor_ball_support_finite hf.meromorphicOn).subset fun z hz ↦ ?_
    rw [Function.mem_support] at hz ⊢
    intro hdiv
    apply hz
    have hcast : (MeromorphicOn.divisor f (ball c R) z : ℂ) = 0 := by simp [hdiv]
    rw [divisor_ball_eq_analyticOrderNatAt hR hf hsphere] at hcast
    by_cases hzb : z ∈ ball c R <;> simp_all
  rw [finsum_mem_def]
  refine (finsum_congr fun z ↦ ?_).trans (map_finsum (Nat.castAddMonoidHom ℂ) hsupp).symm
  rw [divisor_ball_eq_analyticOrderNatAt hR hf hsphere]
  by_cases hz : z ∈ ball c R <;> simp [hz]

/-- **Estermann's symmetric Rouché theorem on a closed disk.** If `f, g : ℂ → ℂ` are analytic on
`Metric.closedBall c R` (`0 < R`) and satisfy `‖f z - g z‖ < ‖f z‖ + ‖g z‖` for every
`z ∈ Metric.sphere c R`, then `f` and `g` have the same total number of zeros (counted with
multiplicity) in `Metric.ball c R`. -/
theorem analyticOrderNatAt_eq_of_norm_sub_lt_add_norm {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hlt : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt g z) =
      ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z := by
  have hslit : ∀ z ∈ sphere c R, g z / f z ∈ slitPlane := fun z hz ↦
    slitPlane_of_norm_sub_lt_add_norm (hlt z hz)
  have hf_ne : ∀ z ∈ sphere c R, f z ≠ 0 := by
    intro z hz hf0
    have h := hlt z hz
    rw [hf0, zero_sub, norm_neg, norm_zero, zero_add] at h
    exact lt_irrefl _ h
  have hg_ne : ∀ z ∈ sphere c R, g z ≠ 0 := by
    intro z hz hg0
    have h := hlt z hz
    rw [hg0, sub_zero, norm_zero, add_zero] at h
    exact lt_irrefl _ h
  set φ : ℂ → ℂ := fun z ↦ g z / f z
  have hφ_an : ∀ z ∈ sphere c R, AnalyticAt ℂ φ z := fun z hz ↦
    (hg z (sphere_subset_closedBall hz)).div (hf z (sphere_subset_closedBall hz)) (hf_ne z hz)
  have hφ_int : circleIntegral (logDeriv φ) c R = 0 :=
    circleIntegral_logDeriv_eq_zero_of_mem_slitPlane hR hφ_an hslit
  have hint_eq : circleIntegral (logDeriv g) c R = circleIntegral (logDeriv f) c R := by
    have hcongr : circleIntegral (logDeriv g) c R =
        circleIntegral (fun z ↦ logDeriv f z + logDeriv φ z) c R := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      set z := circleMap c R θ
      have hz : z ∈ sphere c R := circleMap_mem_sphere hR θ
      have hfz_an : AnalyticAt ℂ f z := hf z (sphere_subset_closedBall hz)
      have hφz_an : AnalyticAt ℂ φ z := hφ_an z hz
      have hev_ne : ∀ᶠ w in 𝓝 z, f w ≠ 0 :=
        hfz_an.continuousAt.eventually_ne (hf_ne z hz)
      have hev_eq : g =ᶠ[𝓝 z] f * φ := by
        filter_upwards [hev_ne] with w hw
        simp [φ, mul_div_cancel₀ _ hw]
      have hld_eq : logDeriv g z = logDeriv (f * φ) z :=
        (logDeriv_congr_nhds hev_eq).self_of_nhds
      rw [smul_eq_mul, smul_eq_mul, hld_eq,
        logDeriv_mul z (hf_ne z hz) (slitPlane_ne_zero (hslit z hz))
          hfz_an.differentiableAt hφz_an.differentiableAt]
    have hf_ci : CircleIntegrable (logDeriv f) c R := by
      rw [CircleIntegrable]
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      rw [continuous_iff_continuousAt]
      intro θ
      have hz : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere hR θ
      have hld_an : AnalyticAt ℂ (logDeriv f) (circleMap c R θ) := by
        rw [logDeriv]
        exact (hf _ (sphere_subset_closedBall hz)).deriv.div
          (hf _ (sphere_subset_closedBall hz)) (hf_ne _ hz)
      exact hld_an.continuousAt.comp (continuous_circleMap c R).continuousAt
    have hφ_ci : CircleIntegrable (logDeriv φ) c R := by
      rw [CircleIntegrable]
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      rw [continuous_iff_continuousAt]
      intro θ
      have hz : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere hR θ
      have hld_an : AnalyticAt ℂ (logDeriv φ) (circleMap c R θ) := by
        rw [logDeriv]
        exact (hφ_an _ hz).deriv.div (hφ_an _ hz) (slitPlane_ne_zero (hslit _ hz))
      exact hld_an.continuousAt.comp (continuous_circleMap c R).continuousAt
    rw [hcongr, circleIntegral.integral_add hf_ci hφ_ci, hφ_int, add_zero]
  rw [circleIntegral_logDeriv_eq_two_pi_I_mul_finsum_analyticOrderNatAt hR hg hg_ne,
    circleIntegral_logDeriv_eq_two_pi_I_mul_finsum_analyticOrderNatAt hR hf hf_ne] at hint_eq
  have h2piI : (2 : ℂ) * (π : ℂ) * I ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact Nat.cast_injective (mul_left_cancel₀ h2piI hint_eq)

/-- **Rouché's theorem on a closed disk.** If `f, g : ℂ → ℂ` are analytic on
`Metric.closedBall c R` (`0 < R`) and satisfy `‖g z‖ < ‖f z‖` for all `z ∈ Metric.sphere c R`,
then `f + g` and `f` have the same total number of zeros (counted with multiplicity) in
`Metric.ball c R`. -/
theorem analyticOrderNatAt_sum_eq_of_norm_lt {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hlt : ∀ z ∈ sphere c R, ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun u ↦ f u + g u) z) =
      ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z := by
  refine analyticOrderNatAt_eq_of_norm_sub_lt_add_norm hR hf (hf.add hg) ?_
  intro z hz
  have h1 : ‖f z - (f z + g z)‖ = ‖g z‖ := by
    rw [sub_add_cancel_left, norm_neg]
  have h2 : 0 ≤ ‖f z + g z‖ := norm_nonneg _
  linarith [hlt z hz]

end Complex

namespace Polynomial


private lemma multiset_countP_eq_sum_toFinset_count (s : Multiset ℂ) (P : ℂ → Prop)
    [DecidablePred P] :
    s.countP P = ∑ z ∈ s.toFinset, if P z then s.count z else 0 := by
  classical
  have hsum : ∀ (m : Multiset ℂ) (S : Finset ℂ), m.toFinset ⊆ S →
      m.countP P = ∑ z ∈ S, if P z then m.count z else 0 := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      intro S _
      simp
    | cons a m ih =>
      intro S hsub
      have ha : a ∈ S := hsub (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a m))
      have hm_sub : m.toFinset ⊆ S := by
        intro x hx
        exact hsub (Multiset.mem_toFinset.mpr
          (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp hx)))
      by_cases hPa : P a
      · rw [Multiset.countP_cons_of_pos _ hPa, ih S hm_sub]
        have hstep : ∀ z ∈ S,
            (if P z then (a ::ₘ m).count z else 0) =
              (if P z then m.count z else 0) + (if z = a then 1 else 0) := by
          intro z _
          by_cases hza : z = a
          · subst hza
            simp [hPa, Multiset.count_cons_self]
          · simp [hza, Multiset.count_cons_of_ne]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' S a,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)]
      · rw [Multiset.countP_cons_of_neg _ hPa, ih S hm_sub]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hza : z = a
        · subst hza
          simp [hPa]
        · simp [hza, Multiset.count_cons_of_ne]
  exact hsum s s.toFinset (Finset.Subset.refl _)

private lemma roots_countP_norm_lt_eq_finsum_analyticOrderNatAt
    {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) (R : ℝ) :
    p.roots.countP (fun z ↦ ‖z - c‖ < R) =
      ∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun u ↦ p.eval u) z := by
  classical
  have hball : ∀ z : ℂ, (‖z - c‖ < R) ↔ z ∈ ball c R := fun z ↦ by
    simp [Metric.mem_ball, dist_eq_norm]
  have hsupp : (Function.support fun z : ℂ ↦
      if z ∈ ball c R then analyticOrderNatAt (fun u ↦ p.eval u) z else 0) ⊆
      p.roots.toFinset := by
    intro z hz
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨_, hord_ne⟩ := hz
    rw [analyticOrderNatAt_eval hp z, ← count_roots] at hord_ne
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact Multiset.count_ne_zero.mp hord_ne
  rw [finsum_mem_def]
  simp_rw [Set.indicator_apply]
  rw [finsum_eq_sum_of_support_subset _ hsupp, multiset_countP_eq_sum_toFinset_count]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ ball c R
  · have hz' : ‖z - c‖ < R := (hball z).mpr hz
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hz'),
      analyticOrderNatAt_eval hp z, ← count_roots]
  · have hz' : ¬ ‖z - c‖ < R := fun h ↦ hz ((hball z).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hz' h)]

/-- **Rouché's theorem for complex polynomials on a closed disk.** If `p, q : ℂ[X]` satisfy
`‖q.eval z‖ < ‖p.eval z‖` on `Metric.sphere c R` (`0 < R`), then `p + q` and `p` have the same
number of roots (counted with multiplicity) in the open disk `‖z - c‖ < R`. -/
theorem roots_countP_norm_lt_add_eq {p q : ℂ[X]} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hlt : ∀ z ∈ sphere c R, ‖q.eval z‖ < ‖p.eval z‖) :
    (p + q).roots.countP (fun z ↦ ‖z - c‖ < R) =
      p.roots.countP (fun z ↦ ‖z - c‖ < R) := by
  obtain ⟨w, hw⟩ := Complex.sphere_nonempty_of_pos hR
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h := hlt w hw
    rw [hp0, eval_zero, norm_zero] at h
    exact not_lt_of_ge (norm_nonneg _) h
  have hpq_ne : p + q ≠ 0 := by
    intro hpq0
    have hq_eq : q.eval w = -p.eval w := by
      have h0 : (p + q).eval w = 0 := by rw [hpq0, eval_zero]
      rw [eval_add] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have h := hlt w hw
    rw [hq_eq, norm_neg] at h
    exact lt_irrefl _ h
  rw [roots_countP_norm_lt_eq_finsum_analyticOrderNatAt hpq_ne c R,
    roots_countP_norm_lt_eq_finsum_analyticOrderNatAt hp_ne c R]
  have h1 : (fun u ↦ (p + q).eval u) = (fun u ↦ p.eval u + q.eval u) := by
    ext u
    exact eval_add
  rw [h1]
  exact Complex.analyticOrderNatAt_sum_eq_of_norm_lt hR
    (fun z _ ↦ p.differentiable.analyticAt z)
    (fun z _ ↦ q.differentiable.analyticAt z) hlt

/-- **Leading-monomial root-counting corollary of Rouché's theorem.** If `a ≠ 0`, `0 < R`, and
`‖q.eval z‖ < ‖a‖ * R ^ m` for all `z : ℂ` with `‖z‖ = R`, then `a X ^ m + q` has exactly `m`
roots (counted with multiplicity) in the open disk `‖z‖ < R`. -/
theorem roots_countP_norm_lt_monomial_add_eq {m : ℕ} {a : ℂ} (ha : a ≠ 0)
    {q : ℂ[X]} {R : ℝ} (hR : 0 < R)
    (hlt : ∀ z : ℂ, ‖z‖ = R → ‖q.eval z‖ < ‖a‖ * R ^ m) :
    ((monomial m a + q).roots.countP (fun z ↦ ‖z‖ < R)) = m := by
  have hlt_sphere : ∀ z ∈ sphere (0 : ℂ) R, ‖q.eval z‖ < ‖(monomial m a).eval z‖ := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hmon : ‖(monomial m a).eval z‖ = ‖a‖ * R ^ m := by
      rw [eval_monomial, norm_mul, norm_pow, hzn]
    rw [hmon]
    exact hlt z hzn
  have hcount := roots_countP_norm_lt_add_eq (c := (0 : ℂ)) hR hlt_sphere
  simp only [sub_zero] at hcount
  have hsingleton : ({0} : Multiset ℂ).countP (fun z ↦ ‖z‖ < R) = 1 := by
    change (0 ::ₘ (0 : Multiset ℂ)).countP (fun z ↦ ‖z‖ < R) = 1
    rw [Multiset.countP_cons_of_pos _ (by simp [hR]), Multiset.countP_zero]
  rw [hcount, roots_monomial ha m, Multiset.countP_nsmul, hsingleton, mul_one]

end Polynomial
