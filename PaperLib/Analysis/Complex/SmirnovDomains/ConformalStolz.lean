/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Stolz
public import PaperLib.Analysis.Complex.SmirnovDomains.Class
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import PaperLib.Analysis.Complex.ConformalDistortion
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Hyperbolic Proximity and Forward Conformal Stolz-Cone Transfer

This module develops hyperbolic-distance control of Stolz angles and forward conformal Stolz-cone
transfer for Carathéodory–Riemann conformal Jordan parametrizations under standard Lean axioms:

1. **Hyperbolic proximity (`PaperLib.SmirnovDomains.diskStolzAngle_of_hyperbolicDist_le`)**: any
   point $w \in
   \mathbb{D}$ at bounded hyperbolic distance from a radial segment near $\xi \in \partial
   \mathbb{D}$ lies in a Stolz angle `Complex.diskStolzAngle α ρ ξ`.
2. **Koebe–Schwarz boundary distance**:
   (`PaperLib.SmirnovDomains.infDist_bounds_of_isConformalJordanParametrization`) equivalence of
   $\mathrm{dist}(\varphi(v), \Omega^c)$ and $(1 - |v|^2)|\varphi'(v)|$ up to $1/4$.
3. **Forward conformal Stolz-cone transfer
   (`PaperLib.SmirnovDomains.exists_domainStolzCone_of_diskStolzAngle`,
   `PaperLib.SmirnovDomains.tendsto_diskStolzAngle_comp_of_hasNontangentialLimitAt`)**: whenever
   $\varphi'$ has a
   nonzero angular limit at $\xi = e^{i\theta_0}$, $\varphi$ maps disc Stolz angles near $\xi$ into
   domain Stolz cones at $\varphi(\xi)$, preserving nontangential limits.

## Main results

* `PaperLib.SmirnovDomains.diskStolzAngle_of_hyperbolicDist_le`
* `PaperLib.SmirnovDomains.infDist_bounds_of_isConformalJordanParametrization`
* `PaperLib.SmirnovDomains.exists_domainStolzCone_of_diskStolzAngle`
* `PaperLib.SmirnovDomains.tendsto_diskStolzAngle_comp_of_hasNontangentialLimitAt`

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 1 & 4.
* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 10.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Hyperbolic Proximity Implies Stolz Angle Membership -/

section HyperbolicStolz

/-- Any point $w \in \mathbb{D}$ within bounded hyperbolic distance $C > 0$ of a radial point
$r\xi$ ($0 < r < 1$, $\|\xi\| = 1$) and sufficiently close to $\xi$ lies in a Stolz angle
`Complex.diskStolzAngle α ρ ξ` whose aperture $\alpha \in (0, \pi/2)$ depends only on $C$. -/
theorem diskStolzAngle_of_hyperbolicDist_le {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ δ > 0,
      ∀ {ξ w : ℂ} {r : ℝ}, ξ ∈ sphere (0 : ℂ) 1 → r ∈ Ioo (0 : ℝ) 1 →
        w ∈ ball (0 : ℂ) 1 → TauCeti.hyperbolicDist w ((r : ℂ) * ξ) ≤ C →
        ‖w - ξ‖ < δ → w ∈ diskStolzAngle α ρ ξ := by
  let t : ℝ := Real.tanh C
  have ht_pos : 0 < t := by
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hC) (Real.cosh_pos C)
  have ht_lt : t < 1 := Real.tanh_lt_one C
  let E : ℝ := (1 + t) / (1 - t)
  have hE_gt : 1 < E := (one_lt_div (sub_pos.mpr ht_lt)).mpr (by linarith)
  let K : ℝ := Real.sinh C * Real.sqrt (8 * E) + 2 * E
  have hK_gt : 2 < K := by
    linarith [mul_nonneg (Real.sinh_nonneg_iff.mpr hC.le) (Real.sqrt_nonneg (8 * E))]
  have hK_pos : 0 < K := by linarith
  let α : ℝ := Real.arccos (1 / (2 * K))
  have hc_lt : 1 / (2 * K) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hα_pos : 0 < α := Real.arccos_pos.mpr hc_lt
  have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by positivity)
  let δ : ℝ := min (1 / K) ρ
  refine ⟨α, ⟨hα_pos, hα_lt⟩, δ, lt_min (by positivity) hρ, fun {ξ w r} hξ hr hw hdist hclose ↦ ?_⟩
  have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ_norm ▸ one_ne_zero)
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hwr_norm : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hξ_norm, mul_one]
  have hwr_lt : ‖(r : ℂ) * ξ‖ < 1 := by rw [hwr_norm]; exact hr.2
  have htanh_le : Real.tanh (TauCeti.hyperbolicDist w ((r : ℂ) * ξ)) ≤ t := by
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    have hsub : 0 ≤ Real.sinh (C - TauCeti.hyperbolicDist w ((r : ℂ) * ξ)) :=
      Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hdist)
    rw [Real.sinh_sub] at hsub; linarith
  have hden_pos : 0 < 1 - ‖w‖ * r := by nlinarith [norm_nonneg w, hr.1, hw_norm, hr.2]
  have hp_le : |‖w‖ - r| / (1 - ‖w‖ * r) ≤ TauCeti.pseudoHyperbolicExpr w ((r : ℂ) * ξ) := by
    have hX_pos : 0 < ‖(1 : ℂ) - starRingEnd ℂ ((r : ℂ) * ξ) * w‖ :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw_norm.le hwr_lt
    have hAX : 1 - ‖w‖ * r ≤ ‖(1 : ℂ) - starRingEnd ℂ ((r : ℂ) * ξ) * w‖ := by
      have hmul_norm : ‖starRingEnd ℂ ((r : ℂ) * ξ) * w‖ = ‖w‖ * r := by
        rw [norm_mul, Complex.norm_conj, hwr_norm, mul_comm]
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ ((r : ℂ) * ξ) * w)
      rw [norm_one, hmul_norm] at htri
      exact htri
    have hone_sub := TauCeti.one_sub_pseudoHyperbolicExpr_sq hw_norm hwr_lt
    rw [hwr_norm] at hone_sub
    have hnum_nn : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - r ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg w, hw_norm]) (by nlinarith [hr.1, hr.2])
    have hdiv_le : (1 - ‖w‖ ^ 2) * (1 - r ^ 2) / ‖(1 : ℂ) - starRingEnd ℂ ((r : ℂ) * ξ) * w‖ ^ 2 ≤
        (1 - ‖w‖ ^ 2) * (1 - r ^ 2) / (1 - ‖w‖ * r) ^ 2 :=
      div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hden_pos)
        (sq_le_sq' (by linarith [hden_pos]) hAX)
    have hsq_id : 1 - (|‖w‖ - r| / (1 - ‖w‖ * r)) ^ 2 =
        (1 - ‖w‖ ^ 2) * (1 - r ^ 2) / (1 - ‖w‖ * r) ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp [hden_pos.ne']; ring
    have hsq_le :
        (|‖w‖ - r| / (1 - ‖w‖ * r)) ^ 2 ≤
          TauCeti.pseudoHyperbolicExpr w ((r : ℂ) * ξ) ^ 2 := by
      linarith
    exact (abs_of_nonneg (div_nonneg (abs_nonneg _) hden_pos.le) ▸
      abs_of_nonneg (TauCeti.pseudoHyperbolicExpr_nonneg _ _) ▸ sq_le_sq.mp hsq_le)
  have habs_le : |‖w‖ - r| ≤ t * (1 - ‖w‖ * r) :=
    (div_le_iff₀ hden_pos).mp
      (hp_le.trans ((TauCeti.tanh_hyperbolicDist hw_norm hwr_lt).symm.trans_le htanh_le))
  have h1 : (1 - t) * (1 - ‖w‖ * r) ≤ (1 + r) * (1 - ‖w‖) := by
    have : ‖w‖ - r ≤ t * (1 - ‖w‖ * r) := (abs_le.mp habs_le).2
    nlinarith
  have h2 : (1 - r) * (1 + ‖w‖) ≤ (1 + t) * (1 - ‖w‖ * r) := by
    have : -(t * (1 - ‖w‖ * r)) ≤ ‖w‖ - r := (abs_le.mp habs_le).1
    nlinarith
  have h1mr_le : 1 - r ≤ 2 * E * (1 - ‖w‖) := by
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
    calc 1 - r ≤ (1 - r) * (1 + ‖w‖) :=
          le_mul_of_one_le_right (sub_nonneg.mpr hr.2.le) (by linarith [norm_nonneg w])
      _ ≤ (1 + t) * (1 - ‖w‖ * r) := h2
      _ = E * ((1 - t) * (1 - ‖w‖ * r)) := by dsimp [E]; field_simp [h1mt.ne']
      _ ≤ E * ((1 + r) * (1 - ‖w‖)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ E * (2 * (1 - ‖w‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by linarith [hr.2]) (sub_nonneg.mpr hw_norm.le)) (by positivity)
      _ = 2 * E * (1 - ‖w‖) := by ring
  have hsqrt_le : Real.sqrt ((1 - ‖w‖ ^ 2) * (1 - r ^ 2)) ≤ Real.sqrt (8 * E) * (1 - ‖w‖) := by
    have hr_sq : 1 - r ^ 2 ≤ 4 * E * (1 - ‖w‖) := by
      calc 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
        _ ≤ 2 * (1 - r) := mul_le_mul_of_nonneg_right (by linarith [hr.2]) (sub_nonneg.mpr hr.2.le)
        _ ≤ 4 * E * (1 - ‖w‖) := by linarith
    have hprod : (1 - ‖w‖ ^ 2) * (1 - r ^ 2) ≤ (8 * E) * (1 - ‖w‖) ^ 2 :=
      (mul_le_mul (by nlinarith [norm_nonneg w] : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖))
        hr_sq (by nlinarith [hr.1, hr.2]) (by linarith [norm_nonneg w])).trans_eq (by ring)
    exact (Real.sqrt_le_sqrt hprod).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_nonneg.mpr hw_norm.le)])
  have hw_xi_le : ‖w - ξ‖ ≤ K * (1 - ‖w‖) := by
    have hsinh_le := (TauCeti.hyperbolicDist_le_iff_le_sinh hw_norm hwr_lt).mp hdist
    rw [hwr_norm] at hsinh_le
    have hrad_norm : ‖(r : ℂ) * ξ - ξ‖ = 1 - r := by
      rw [show (r : ℂ) * ξ - ξ = ((r - 1 : ℝ) : ℂ) * ξ by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), hξ_norm, mul_one,
          neg_sub]
    calc ‖w - ξ‖ ≤ ‖w - (r : ℂ) * ξ‖ + ‖(r : ℂ) * ξ - ξ‖ :=
          (norm_add_le (w - (r : ℂ) * ξ) ((r : ℂ) * ξ - ξ)).trans_eq' (by ring_nf)
      _ ≤ Real.sinh C * (Real.sqrt (8 * E) * (1 - ‖w‖)) + 2 * E * (1 - ‖w‖) :=
          add_le_add (hsinh_le.trans (mul_le_mul_of_nonneg_left hsqrt_le
            (Real.sinh_nonneg_iff.mpr hC.le))) (hrad_norm.le.trans h1mr_le)
      _ = K * (1 - ‖w‖) := by dsimp [K]; ring
  set u : ℂ := w / ξ
  have h1mu_norm : ‖1 - u‖ = ‖w - ξ‖ := by
    rw [show 1 - u = (ξ - w) / ξ by dsimp [u]; rw [one_sub_div hξ0], norm_div, hξ_norm,
      div_one, norm_sub_rev]
  have h1mu_pos : 0 < ‖1 - u‖ := by
    rw [h1mu_norm, norm_pos_iff, sub_ne_zero]; exact fun heq ↦ hw_norm.ne (heq ▸ hξ_norm)
  have hre_ge : 1 - ‖w‖ ≤ (1 - u).re := by
    rw [sub_re, one_re, ← show ‖u‖ = ‖w‖ by rw [norm_div, hξ_norm, div_one]]
    linarith [Complex.re_le_norm u]
  have hre_K : (1 / K) * ‖1 - u‖ ≤ (1 - u).re := by
    rw [one_div, inv_mul_le_iff₀ hK_pos, h1mu_norm]
    exact hw_xi_le.trans (mul_le_mul_of_nonneg_left hre_ge hK_pos.le)
  have harg_pi2 : |Complex.arg (1 - u)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hre_K))
  have hcos_ge : 1 / (2 * K) < Real.cos |Complex.arg (1 - u)| := by
    rw [Real.cos_abs, show Real.cos (Complex.arg (1 - u)) = (1 - u).re / ‖1 - u‖ by
      rw [← Complex.norm_mul_cos_arg (1 - u), mul_div_cancel_left₀ _ h1mu_pos.ne']]
    exact (one_div_lt_one_div (by positivity) hK_pos).mpr (by linarith) |>.trans_le
      ((le_div_iff₀ h1mu_pos).mpr (by linarith [hre_K]))
  have harg_lt : |Complex.arg (1 - u)| < α := by
    have hnonneg : (0 : ℝ) ≤ 1 / (2 * K) := by positivity
    rw [← Real.cos_arccos (by linarith) hc_lt.le] at hcos_ge
    exact (Real.strictAntiOn_cos.lt_iff_gt
      ⟨hα_pos.le, hα_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨abs_nonneg _, harg_pi2.le.trans (by linarith [Real.pi_pos])⟩).mp hcos_ge
  have hrho_lt : 1 - ρ < ‖w‖ := by
    have : 1 - ‖w‖ ≤ ‖w - ξ‖ := by rw [← hξ_norm, norm_sub_rev]; exact norm_sub_norm_le ξ w
    linarith [hclose, min_le_right (1 / K) ρ]
  have hhor : ‖w - ξ / 2‖ < 1 / 2 := by
    have hsq_lt : ‖1 - u‖ ^ 2 < (1 - u).re := by
      rw [sq]; exact (mul_lt_mul_of_pos_right (h1mu_norm ▸ hclose.trans_le (min_le_left _ _))
        h1mu_pos).trans_le hre_K
    have hsq1 : ‖u - 1 / 2‖ ^ 2 = 1 / 4 - (1 - u).re + ‖1 - u‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]
      norm_num; ring
    have hu_half : ‖u - 1 / 2‖ < 1 / 2 := by nlinarith [norm_nonneg (u - 1 / 2)]
    simpa [u, show w - ξ / 2 = ξ * (w / ξ - 1 / 2) by field_simp [hξ0], norm_mul, hξ_norm]
      using hu_half
  exact mem_diskStolzAngle_iff.mpr ⟨hw, harg_lt, hrho_lt, hhor⟩

end HyperbolicStolz

/-! ### 2. Koebe–Schwarz Boundary Distance and Forward Conformal Stolz-Cone Transfer -/

section ForwardConformalStolzTransfer

/-- **Koebe–Schwarz boundary distance estimate**: for every Carathéodory–Riemann conformal Jordan
parametrization $\varphi : \overline{\mathbb{D}} \to \overline{\Omega}$ and $v \in \mathbb{D}$,
$\frac{1}{4}(1 - |v|^2)|\varphi'(v)| \le \mathrm{dist}(\varphi(v), \Omega^c) \le
(1 - |v|^2)|\varphi'(v)|$. -/
theorem infDist_bounds_of_isConformalJordanParametrization
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1) :
    (1 / 4 : ℝ) * ((1 - ‖v‖ ^ 2) * ‖deriv φ v‖) ≤ infDist (φ v) Ωᶜ ∧
      infDist (φ v) Ωᶜ ≤ (1 - ‖v‖ ^ 2) * ‖deriv φ v‖ := by
  have hv_norm : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  let g : ℂ → ℂ := fun u ↦ φ (diskInvolMobius v u)
  have hbij := bijOn_diskInvolMobius_ball hv
  have hdiff_φ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := unitDisc_eq_ball ▸ hφ.differentiableOn
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hdiff_φ.comp (differentiableOn_diskInvolMobius hv_norm) hbij.mapsTo
  have hg_inj : InjOn g (ball (0 : ℂ) 1) :=
    (unitDisc_eq_ball ▸ hφ.injOn).comp hbij.injOn hbij.mapsTo
  have hg_img : g '' ball (0 : ℂ) 1 = Ω := by
    change (φ ∘ diskInvolMobius v) '' ball (0 : ℂ) 1 = Ω
    rw [Set.image_comp, hbij.image_eq, ← unitDisc_eq_ball, hφ.image_eq]
  have hmob0 : HasDerivAt (diskInvolMobius v) (-((1 - ‖v‖ ^ 2 : ℝ) : ℂ)) 0 := by
    have hfun : diskInvolMobius v = fun z : ℂ ↦ (v - z) / (1 - starRingEnd ℂ v * z) :=
      funext fun z ↦ diskInvolMobius_def v z
    have hnum : HasDerivAt (fun z : ℂ ↦ v - z) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub v
    have hden : HasDerivAt (fun z : ℂ ↦ 1 - starRingEnd ℂ v * z) (-starRingEnd ℂ v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ v)).const_sub (1 : ℂ)
    rw [hfun]
    refine (hnum.div hden (by simp)).congr_deriv ?_
    have hmul : v * starRingEnd ℂ v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    push_cast at hmul
    simp only [mul_zero, sub_zero, one_pow, div_one, neg_mul, mul_neg, sub_neg_eq_add]
    push_cast; rw [← hmul]; ring
  have hcomp : HasDerivAt g (deriv φ v * (-((1 - ‖v‖ ^ 2 : ℝ) : ℂ))) 0 := by
    have hφv : HasDerivAt φ (deriv φ (diskInvolMobius v 0)) (diskInvolMobius v 0) :=
      (hdiff_φ.differentiableAt (isOpen_ball.mem_nhds
        (by rw [diskInvolMobius_apply_zero]; exact hv))).hasDerivAt
    have hcomp' := hφv.comp 0 hmob0
    rw [diskInvolMobius_apply_zero] at hcomp'
    exact hcomp'
  have hd_norm : ‖deriv g 0‖ = (1 - ‖v‖ ^ 2) * ‖deriv φ v‖ := by
    rw [hcomp.deriv, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg v]), mul_comm]
  have hk := one_fourth_norm_deriv_le_conformalBoundaryDist_disk hg_diff hg_inj
  have hs := conformalBoundaryDist_le_norm_deriv_disk hg_diff hg_inj
  rw [conformalBoundaryDist_def, show g 0 = φ v by simp [g], hg_img, hd_norm] at hk hs
  exact ⟨hk, hs⟩

/-- **Forward conformal Stolz-cone transfer**: if $\varphi$ maps $\mathbb{D}$ conformally onto
$\Omega$ and $\varphi'$ admits a nonzero angular limit $L$ inside Stolz angles at
$\xi = e^{i\theta_0}$, then every disc Stolz angle at $\xi$ maps (sufficiently close to $\xi$)
into a domain Stolz cone `PaperLib.SmirnovDomains.domainStolzCone Ω M (φ ξ)`. -/
theorem exists_domainStolzCone_of_diskStolzAngle
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ : ℂ → ℂ} {θ₀ : ℝ} {L : ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (hL : L ≠ 0)
    (hφ_ang : ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (deriv φ)
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀)) (𝓝 L)) :
    ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      ∃ M > 1, ∃ δ > 0, ∀ w ∈ diskStolzAngle α ρ (unitCircleCurve θ₀),
        ‖w - unitCircleCurve θ₀‖ < δ →
        φ w ∈ domainStolzCone Ω M (φ (unitCircleCurve θ₀)) := by
  intro α hα ρ hρ
  set ξ : ℂ := unitCircleCurve θ₀; set ζ : ℂ := φ ξ
  have hξ_norm : ‖ξ‖ = 1 := norm_unitCircleCurve θ₀
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ_norm ▸ one_ne_zero)
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hφ_ang α hα ρ hρ)
    (‖L‖ / 2) (half_pos hL_pos)
  set δ : ℝ := min (min δ₁ ρ) (Real.cos α / 2)
  set M : ℝ := 9 / Real.cos α
  refine ⟨M, (one_lt_div hcos_pos).mpr (by linarith), δ,
    lt_min (lt_min hδ₁_pos hρ) (half_pos hcos_pos), fun w hw hclose ↦ ?_⟩
  have hw_mem := mem_diskStolzAngle_iff.mp hw
  have hw_ball : w ∈ ball (0 : ℂ) 1 := hw_mem.1
  have hφw_mem : φ w ∈ Ω := hφ.image_eq ▸ ⟨w, unitDisc_eq_ball ▸ hw_ball, rfl⟩
  let seg : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) * w + (s : ℂ) * ξ
  have hseg_Ico : ∀ s ∈ Ico (0 : ℝ) 1,
      seg s ∈ diskStolzAngle α ρ ξ ∧ ‖seg s - ξ‖ < δ := fun s hs ↦ by
    have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
    have hdist : ‖seg s - ξ‖ < δ := by
      rw [show seg s - ξ = ((1 - s : ℝ) : ℂ) * (w - ξ) by dsimp [seg]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg h1ms.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans_lt hclose
    have hhalf_xi : ‖ξ / 2‖ = 1 / 2 := by rw [norm_div, hξ_norm, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    have hhor : ‖seg s - ξ / 2‖ < 1 / 2 :=
      calc ‖seg s - ξ / 2‖ = ‖((1 - s : ℝ) : ℂ) * (w - ξ / 2) + (s : ℂ) * (ξ / 2)‖ := by
            congr 1; dsimp [seg]; push_cast; ring
        _ ≤ (1 - s) * ‖w - ξ / 2‖ + s * (1 / 2) := (norm_add_le _ _).trans_eq (by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg h1ms.le, Real.norm_of_nonneg hs.1, hhalf_xi])
        _ < (1 - s) * (1 / 2) + s * (1 / 2) := by
            have := mul_lt_mul_of_pos_left hw_mem.2.2.2 h1ms; linarith
        _ = 1 / 2 := by ring
    have hball_s : seg s ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      calc ‖seg s‖ = ‖(seg s - ξ / 2) + ξ / 2‖ := by ring_nf
        _ ≤ ‖seg s - ξ / 2‖ + ‖ξ / 2‖ := norm_add_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le hhor hhalf_xi.le
        _ = 1 := by norm_num
    have hrho_s : 1 - ρ < ‖seg s‖ := by
      have : 1 - ‖seg s‖ ≤ ‖seg s - ξ‖ := by
        rw [← hξ_norm, norm_sub_rev]; exact norm_sub_norm_le _ _
      linarith [min_le_right δ₁ ρ, min_le_left (min δ₁ ρ) (Real.cos α / 2)]
    have harg_s : |Complex.arg (1 - seg s / ξ)| < α := by
      rw [show 1 - seg s / ξ = ((1 - s : ℝ) : ℂ) * (1 - w / ξ) by
        dsimp [seg]; field_simp [hξ0]; push_cast; ring, Complex.arg_real_mul _ h1ms]
      exact hw_mem.2.1
    exact ⟨mem_diskStolzAngle_iff.mpr ⟨hball_s, harg_s, hrho_s, hhor⟩, hdist⟩
  have hseg_cb : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ closedBall (0 : ℂ) 1 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp [seg, hξ_norm]
    · exact ball_subset_closedBall (mem_diskStolzAngle_iff.mp (hseg_Ico s ⟨hs.1, hlt⟩).1).1
  let g : ℝ → ℂ := fun s ↦ φ (seg s) - L * seg s
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hφ.continuousOn_closedBall.comp (by dsimp [seg]; fun_prop : Continuous seg).continuousOn
      hseg_cb).sub (continuous_const.mul (by dsimp [seg]; fun_prop)).continuousOn
  have hg_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt g ((deriv φ (seg s) - L) * (ξ - w)) (Ici s) s := fun s hs ↦ by
    have hmem : seg s ∈ unitDisc :=
      unitDisc_eq_ball ▸ (mem_diskStolzAngle_iff.mp (hseg_Ico s hs).1).1
    have hφ_at := (hφ.differentiableOn.differentiableAt (isOpen_unitDisc.mem_nhds hmem)).hasDerivAt
    have hseg_at : HasDerivAt seg (ξ - w) s := by
      rw [show seg = fun t : ℝ ↦ w + (t : ℂ) * (ξ - w) by ext t; dsimp [seg]; push_cast; ring]
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (ξ - w)).const_add w
    have hsub := (hφ_at.scomp s hseg_at).sub (hseg_at.const_mul L)
    rw [smul_eq_mul, mul_comm (ξ - w), ← sub_mul] at hsub; exact hsub.hasDerivWithinAt
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hg_cont hg_deriv
    (fun s hs ↦ by
      obtain ⟨hs_stolz, hs_close⟩ := hseg_Ico s hs
      have hderiv_close := hδ₁ hs_stolz (by
        simpa [dist_eq_norm] using hs_close.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm] at hderiv_close
      rw [norm_mul, norm_sub_rev ξ w]
      exact mul_le_mul_of_nonneg_right hderiv_close.le (norm_nonneg _))
    1 (right_mem_Icc.mpr zero_le_one)
  have hφw_sub_le : ‖φ w - ζ‖ ≤ (3 / 2 : ℝ) * ‖L‖ * ‖w - ξ‖ := by
    have hg_diff : g 1 - g 0 = L * (w - ξ) - (φ w - ζ) := by simp [g, seg, ζ]; ring
    have htri : ‖φ w - ζ‖ ≤ ‖L‖ * ‖w - ξ‖ + ‖g 1 - g 0‖ := by
      rw [hg_diff, ← norm_mul]
      calc ‖φ w - ζ‖ = ‖L * (w - ξ) - (L * (w - ξ) - (φ w - ζ))‖ := by ring_nf
        _ ≤ ‖L * (w - ξ)‖ + ‖L * (w - ξ) - (φ w - ζ)‖ := norm_sub_le _ _
    simp only [sub_zero, mul_one] at hmvt; linarith
  have hw_deriv_ge : ‖L‖ / 2 ≤ ‖deriv φ w‖ := by
    have hdw := hδ₁ hw (by
      simpa [dist_eq_norm] using hclose.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [dist_eq_norm] at hdw
    linarith [norm_sub_norm_le L (deriv φ w), norm_sub_rev (deriv φ w) L]
  set u : ℂ := w / ξ
  have h1mu_norm : ‖1 - u‖ = ‖w - ξ‖ := by
    rw [show 1 - u = (ξ - w) / ξ by dsimp [u]; rw [one_sub_div hξ0], norm_div, hξ_norm,
      div_one, norm_sub_rev]
  have hre_ge : ‖w - ξ‖ * Real.cos α ≤ (1 - u).re := by
    have hcos_ge : Real.cos α ≤ Real.cos (Complex.arg (1 - u)) := by
      rw [← Real.cos_abs (Complex.arg (1 - u))]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hw_mem.2.1.le.trans (hα.2.le.trans (by linarith [Real.pi_pos]))⟩
        ⟨hα.1.le, hα.2.le.trans (by linarith [Real.pi_pos])⟩ hw_mem.2.1.le
    rw [← Complex.norm_mul_cos_arg (1 - u), h1mu_norm]
    exact mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg _)
  have h1mw_sq : (3 / 2 : ℝ) * Real.cos α * ‖w - ξ‖ ≤ 1 - ‖w‖ ^ 2 := by
    have hsq_id : 1 - ‖w‖ ^ 2 = 2 * (1 - u).re - ‖1 - u‖ ^ 2 := by
      rw [show ‖w‖ = ‖u‖ by rw [norm_div, hξ_norm, div_one]]
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]; ring
    have hsq_le : ‖1 - u‖ ^ 2 ≤ (Real.cos α / 2) * ‖w - ξ‖ := by
      rw [h1mu_norm, sq]
      exact mul_le_mul_of_nonneg_right (hclose.trans_le (min_le_right _ _)).le (norm_nonneg _)
    rw [hsq_id]; linarith
  have hinf_ge : (3 / 16 : ℝ) * Real.cos α * ‖L‖ * ‖w - ξ‖ ≤ infDist (φ w) Ωᶜ := by
    have hw_sq_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by
      have := mem_ball_zero_iff.mp hw_ball
      nlinarith [norm_nonneg w]
    linarith [(infDist_bounds_of_isConformalJordanParametrization hφ hw_ball).1,
      mul_le_mul h1mw_sq hw_deriv_ge (by positivity) hw_sq_nn]
  have hw_xi_pos : 0 < ‖w - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
    (mem_ball_zero_iff.mp hw_ball).ne (heq ▸ hξ_norm))
  have hM_inf : (27 / 16 : ℝ) * ‖L‖ * ‖w - ξ‖ ≤ M * infDist (φ w) Ωᶜ :=
    calc (27 / 16 : ℝ) * ‖L‖ * ‖w - ξ‖
        = (9 / Real.cos α) * ((3 / 16 : ℝ) * Real.cos α * ‖L‖ * ‖w - ξ‖) := by
          field_simp [hcos_pos.ne']; ring
      _ ≤ M * infDist (φ w) Ωᶜ := mul_le_mul_of_nonneg_left hinf_ge (by positivity)
  have hstolz : ‖φ w - ζ‖ < M * infDist (φ w) Ωᶜ := by
    have : 0 < ‖L‖ * ‖w - ξ‖ := mul_pos hL_pos hw_xi_pos
    linarith
  exact mem_domainStolzCone_iff.mpr ⟨hφw_mem, hstolz⟩

/-- **Forward Nontangential Limit Transfer**: if $f$ has a nontangential limit $A$ at
$\varphi(\xi)$ from $\Omega$, and $\varphi'$ has a nonzero angular limit $L$ at $\xi =
e^{i\theta_0}$, then $f \circ \varphi$ has an angular limit $A$ at $\xi$ inside every
`Complex.diskStolzAngle`. -/
theorem tendsto_diskStolzAngle_comp_of_hasNontangentialLimitAt
    {Ω : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} {φ f : ℂ → ℂ} {θ₀ : ℝ} {L A : ℂ}
    (hφ : IsConformalJordanParametrization Ω γ a b φ) (hL : L ≠ 0)
    (hφ_ang : ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (deriv φ)
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀)) (𝓝 L))
    (hf : HasNontangentialLimitAt Ω f (φ (unitCircleCurve θ₀)) A) :
    ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto (f ∘ φ)
        (𝓝[diskStolzAngle α ρ (unitCircleCurve θ₀)] (unitCircleCurve θ₀)) (𝓝 A) := by
  intro α hα ρ hρ
  set ξ : ℂ := unitCircleCurve θ₀; set ζ : ℂ := φ ξ
  obtain ⟨M, hM, δ, hδ, hmap⟩ :=
    exists_domainStolzCone_of_diskStolzAngle hφ hL hφ_ang α hα ρ hρ
  have hφ_cont : Tendsto φ (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 ζ) :=
    (hφ.continuousOn_closedBall ξ (by rw [mem_closedBall_zero_iff,
      norm_unitCircleCurve])).tendsto.mono_left
      (nhdsWithin_mono ξ fun _ hw ↦ ball_subset_closedBall (mem_diskStolzAngle_iff.mp hw).1)
  have hev : ∀ᶠ w in 𝓝[diskStolzAngle α ρ ξ] ξ, φ w ∈ domainStolzCone Ω M ζ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ξ hδ),
      self_mem_nhdsWithin] with w hwb hws
    exact hmap w hws (by simpa [Metric.mem_ball, dist_eq_norm] using hwb)
  exact (hf M hM).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_cont hev)

end ForwardConformalStolzTransfer

end PaperLib.SmirnovDomains
