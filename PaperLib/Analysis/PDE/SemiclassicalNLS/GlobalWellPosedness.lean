module

public import PaperLib.Analysis.PDE.SemiclassicalNLS.Basic
public import PaperLib.Analysis.PDE.SemiclassicalNLS.Propagator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Global Well-Posedness of the 1D Periodic Semiclassical Cubic NLS

Global classical existence, uniqueness, $L^2$ mass and $H^1$ Hamiltonian energy conservation,
and $\varepsilon$-uniform sup-norm bounds for the 1D $2\pi$-periodic semiclassical cubic
nonlinear Schrödinger equation
$$i \varepsilon \partial_t u + \frac{\varepsilon^2}{2} \partial_{xx} u
  = \lambda \varepsilon |u|^2 u$$
on $[0, T] \times \mathbb{T}$ for every $\varepsilon \ne 0$, $\lambda \in \mathbb{R}$, $T \ge 0$,
and $2\pi$-periodic $C^3$ initial data.

## Main declarations

* `TauCeti.PDE.IsPeriodicSemiclassicalNLS1D.eq_of_init_eq`: classical uniqueness for 1D periodic
  semiclassical cubic NLS solutions via $L^2$ energy estimates.
* `TauCeti.PDE.exists_unique_periodicCubicNLS1D`: global classical existence, uniqueness, and
  mass/energy conservation for $2\pi$-periodic $C^3$ initial data.
* `TauCeti.PDE.exists_unique_periodicSemiclassicalNLS1D_modulated`: global classical existence,
  uniqueness, and laboratory/moving-frame mass and energy conservation for WKB-modulated initial
  data $u(0, x) = a_0(x) \exp(i \kappa x / \varepsilon)$ with $\kappa = K \varepsilon$.
* `TauCeti.PDE.exists_uniform_sup_bound_periodicCubicNLS1D_ge`: uniform-in-$\varepsilon$
  ($\varepsilon \ge \varepsilon_0 > 0$) $L^\infty$ a priori bound from mass and energy
  conservation.
* `TauCeti.PDE.periodicCubicNLS1D_planeWave_uniqueness_witness`,
  `TauCeti.PDE.exists_periodicSemiclassicalNLS1D_modulated_cos_witness`: nontrivial plane-wave
  and non-constant-modulus modulated solution witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti TauCeti.CircleSobolev
open scoped ENNReal Real NNReal

namespace TauCeti.PDE

/-- Positivity of the period `2π`. -/
local instance instFactTwoPiPosSemiclassicalGWP : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Sobolev threshold `1/2 < 1` for 1D circle algebra. -/
local instance instFactHalfLtOneSemiclassicalGWP : Fact ((1 / 2 : ℝ) < 1) := ⟨by norm_num⟩

/-- Sobolev threshold `1/2 < 3` for 1D circle algebra. -/
local instance instFactHalfLtThreeSemiclassicalGWP : Fact ((1 / 2 : ℝ) < 3) := ⟨by norm_num⟩

/-! ### Part 1: Analytical helpers and classical $L^2$ uniqueness -/

section Uniqueness

private lemma reduce_mod_two_pi' (x y : ℝ) :
    ∃ y₀ : ℝ, y₀ ≤ x ∧ x ≤ y₀ + 2 * Real.pi ∧
      ∀ {g : ℝ → ℂ}, Function.Periodic g (2 * Real.pi) → g y₀ = g y := by
  let k : ℤ := ⌊(x - y) / (2 * Real.pi)⌋
  refine ⟨y + 2 * Real.pi * k, ?_, ?_, fun {g} hg ↦ ?_⟩
  · linarith [(le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((x - y) / (2 * Real.pi)))]
  · linarith [(div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((x - y) / (2 * Real.pi)))]
  · rw [show y + 2 * Real.pi * (k : ℝ) = y + (k : ℝ) * (2 * Real.pi) by ring, hg.int_mul k y]

private lemma periodic_deriv_two_pi' {f : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  rw [← deriv_comp_add_const f (2 * Real.pi) x]; congr 1; ext z; exact hf z

private lemma eq_zero_on_Icc_of_integral_norm_sq_eq_zero {f : ℝ → ℂ}
    (hf : Continuous f) (h0 : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hpos : 0 < ‖f x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hf.norm.pow 2).continuousAt
    (‖f x₀‖ ^ 2 / 2) (half_pos hpos)
  set c := max 0 (x₀ - δ / 2); set d := min (2 * Real.pi) (x₀ + δ / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨Real.two_pi_pos, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hc : Continuous fun x : ℝ ↦ ‖f x‖ ^ 2 := hf.norm.pow 2
  have h1 : (‖f x₀‖ ^ 2 / 2) * (d - c) ≤ ∫ x in c..d, ‖f x‖ ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ : ℝ ↦ ‖f x₀‖ ^ 2 / 2) (g := fun x : ℝ ↦ ‖f x‖ ^ 2) hcd.le
      intervalIntegrable_const (hc.intervalIntegrable c d) fun x hx ↦ by
        have hdist : dist x x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_trans (le_max_right 0 (x₀ - δ / 2)) hx.1],
            by linarith [le_trans hx.2 (min_le_right (2 * Real.pi) (x₀ + δ / 2))]⟩
        have h1 := (abs_lt.1 (Real.dist_eq _ _ ▸ hball hdist)).1
        change -(‖f x₀‖ ^ 2 / 2) < ‖f x‖ ^ 2 - ‖f x₀‖ ^ 2 at h1; linarith
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
  have h2 := intervalIntegral.integral_mono_interval (μ := volume)
    (le_max_left 0 (x₀ - δ / 2)) hcd.le (min_le_left (2 * Real.pi) (x₀ + δ / 2))
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (hc.intervalIntegrable 0 (2 * Real.pi))
  linarith [mul_pos (half_pos hpos) (sub_pos.mpr hcd)]

private lemma periodic_sup_bound_on_Icc {T : ℝ} {u : ℝ → ℝ → ℂ}
    (hcu : Continuous (Function.uncurry u))
    (hpu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) (2 * Real.pi)) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x‖ ≤ M := by
  have hK : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn hcu.continuousOn
  refine ⟨max Mu 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  obtain ⟨y, hy0, hy2, hper_y⟩ := reduce_mod_two_pi' (2 * Real.pi) x
  rw [← hper_y (hpu t ht)]
  exact (hMu (t, y) ⟨ht, ⟨by linarith, by linarith⟩⟩).trans (le_max_left _ _)

private lemma le_of_hasDerivAt_le_mul_on_Ioo {T K : ℝ} {E E' : ℝ → ℝ}
    (hcont : ContinuousOn E (Set.Icc 0 T))
    (hder : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E (E' t) t)
    (hbd : ∀ t ∈ Set.Ioo 0 T, E' t ≤ K * E t) :
    ∀ t ∈ Set.Icc 0 T, E t ≤ E 0 * Real.exp (K * t) := by
  let G : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * E t
  let G' : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * (E' t - K * E t)
  have hGc : ContinuousOn G (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hcont
  have hGd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt G (G' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -K * r) (-K) t := by
      simpa using (hasDerivAt_id t).const_mul (-K)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-K * r)) (-K * Real.exp (-K * t)) t := by
      convert h1.exp using 1; ring
    convert hexp.fun_mul (hder t ht) using 1; simp only [G']; ring
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G G' ht0
      (hGc.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs ↦ hGd s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hdiv : (G t - G 0) / (t - 0) ≤ 0 := hslope ▸ mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (sub_nonpos.mpr (hbd c ⟨hc.1, hc.2.trans_le ht.2⟩))
    have hGt : G t ≤ E 0 := by
      rw [div_nonpos_iff] at hdiv
      rcases hdiv with h | h
      · exact absurd h.2 (not_le.mpr (sub_pos.mpr ht0))
      · have hG0 : G 0 = E 0 := by simp [G]
        linarith [h.1]
    calc E t = Real.exp (K * t) * G t := by
          simp only [G, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (K * t) * E 0 := mul_le_mul_of_nonneg_left hGt (Real.exp_pos _).le
      _ = E 0 * Real.exp (K * t) := mul_comm _ _

private lemma is_const_of_hasDerivAt_zero_on_Ioo {T : ℝ} {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Icc 0 T))
    (hder : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F 0 t) :
    ∀ t ∈ Set.Icc 0 T, F t = F 0 := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) ht0
      (hcont.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs ↦ hder s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hsub : F t - F 0 = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht0.ne')
    linarith

private lemma hasDerivAt_norm_sq_complex' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) t := by
  have h := hf.norm_sq
  rwa [Complex.inner, mul_comm f' (starRingEnd ℂ (f t))] at h

private lemma integral_twoPi_conj_mul_second_deriv_im_eq_zero {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 2 f) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (f x) * deriv (deriv f) x).im = 0 := by
  have hcont2 : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦
      (starRingEnd ℂ (f y) * deriv f y).im) (fun x _ ↦ by
        have hconj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
          ((hf.differentiable (by norm_num) x).hasDerivAt)
        have hmul := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
          (hconj.fun_mul ((hf.deriv'.differentiable one_ne_zero x).hasDerivAt))
        have hnim : (starRingEnd ℂ (deriv f x) * deriv f x).im = 0 := by
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
        simpa only [Function.comp_def, Complex.imCLM_apply, ContinuousLinearEquiv.coe_coe,
          Complex.conjCLE_apply, Complex.add_im, hnim, zero_add] using hmul)
      ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))]
  have hp1 : f (2 * Real.pi) = f 0 := by simpa using hper 0
  have hp2 : deriv f (2 * Real.pi) = deriv f 0 := by simpa using periodic_deriv_two_pi' hper 0
  rw [hp1, hp2, sub_self]

private lemma continuousOn_and_hasDerivAt_integral_twoPi {T : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F))
    (hF' : ContinuousOn (Function.uncurry F') (Set.Icc 0 T ×ˢ Set.univ))
    (hder : ∀ s ∈ Set.Icc 0 T, ∀ x : ℝ, HasDerivAt (fun r ↦ F r x) (F' s x) s) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), F t x) (Set.Icc 0 T) ∧
      ∀ s ∈ Set.Ioo 0 T,
        HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), F t x)
          (∫ x in (0 : ℝ)..(2 * Real.pi), F' s x) s := by
  constructor
  · have hK : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
      (fun t _ ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun t ht ↦ ?_) (integrable_const M)
      (Eventually.of_forall fun x ↦
        (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM (t, x) ⟨ht, Set.Ioc_subset_Icc_self hx⟩
  · intro s hs
    set δ := min (s / 2) ((T - s) / 2)
    have hδ : 0 < δ := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have hsub : Set.Icc (s - δ) (s + δ) ⊆ Set.Icc 0 T := fun r hr ↦
      ⟨by linarith [hr.1, min_le_left (s / 2) ((T - s) / 2), hs.1],
       by linarith [hr.2, min_le_right (s / 2) ((T - s) / 2), hs.2]⟩
    have hK : IsCompact (Set.Icc (s - δ) (s + δ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (hF'.mono (Set.prod_mono hsub (Set.subset_univ _)))
    have hF's : Continuous (F' s) := continuousOn_univ.mp (hF'.comp
      ((continuous_const (y := s)).prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨Set.Ioo_subset_Icc_self hs, trivial⟩))
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (a := (0 : ℝ)) (b := 2 * Real.pi) (x₀ := s)
      (s := Set.Ioo (s - δ) (s + δ)) (bound := fun _ ↦ B)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun r ↦
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      hF's.aestronglyMeasurable
      (Eventually.of_forall fun x hx r hr ↦ by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at hx
        exact hB (r, x) ⟨Set.Ioo_subset_Icc_self hr, Set.Ioc_subset_Icc_self hx⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun x _ r hr ↦ hder r (hsub (Set.Ioo_subset_Icc_self hr)) x)).2

private lemma norm_cubic_complex_sub_le (u v : ℂ) {Mu Mv : ℝ}
    (hu : ‖u‖ ≤ Mu) (hv : ‖v‖ ≤ Mv) :
    ‖((‖u‖ ^ 2 : ℝ) : ℂ) * u - ((‖v‖ ^ 2 : ℝ) : ℂ) * v‖ ≤
      (Mu ^ 2 + Mu * Mv + Mv ^ 2) * ‖u - v‖ := by
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) * z = z * starRingEnd ℂ z * z := by
    rw [mul_assoc, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, mul_comm]
  rw [show ((‖u‖ ^ 2 : ℝ) : ℂ) * u - ((‖v‖ ^ 2 : ℝ) : ℂ) * v =
      (u - v) * starRingEnd ℂ u * u + v * starRingEnd ℂ (u - v) * u +
      v * starRingEnd ℂ v * (u - v) by simp only [hsq, map_sub]; ring]
  have htri := ((norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)).trans_eq (by
    simp only [norm_mul, Complex.norm_conj]; ring :
    ‖(u - v) * starRingEnd ℂ u * u‖ + ‖v * starRingEnd ℂ (u - v) * u‖ +
      ‖v * starRingEnd ℂ v * (u - v)‖ =
      ‖u - v‖ * ‖u‖ ^ 2 + ‖v‖ * ‖u - v‖ * ‖u‖ + ‖v‖ ^ 2 * ‖u - v‖)
  have hw0 : 0 ≤ ‖u - v‖ := norm_nonneg _
  have hMv0 : 0 ≤ Mv := (norm_nonneg v).trans hv
  have hbound :
      ‖u - v‖ * ‖u‖ ^ 2 + ‖v‖ * ‖u - v‖ * ‖u‖ + ‖v‖ ^ 2 * ‖u - v‖ ≤
        (Mu ^ 2 + Mu * Mv + Mv ^ 2) * ‖u - v‖ := by
    calc ‖u - v‖ * ‖u‖ ^ 2 + ‖v‖ * ‖u - v‖ * ‖u‖ + ‖v‖ ^ 2 * ‖u - v‖
        ≤ ‖u - v‖ * Mu ^ 2 + Mv * ‖u - v‖ * Mu + Mv ^ 2 * ‖u - v‖ := by gcongr
      _ = (Mu ^ 2 + Mu * Mv + Mv ^ 2) * ‖u - v‖ := by ring
  exact htri.trans hbound

/-- **Classical $L^2$ uniqueness for 1D periodic semiclassical cubic NLS**: any two solutions of
`IsPeriodicSemiclassicalNLS1D ε lam T` with the same initial profile at `t = 0` coincide on
`[0, T] × ℝ`. -/
theorem IsPeriodicSemiclassicalNLS1D.eq_of_init_eq {ε lam T : ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : IsPeriodicSemiclassicalNLS1D ε lam T u)
    (hv : IsPeriodicSemiclassicalNLS1D ε lam T v)
    (hinit : ∀ x : ℝ, u 0 x = v 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u t x = v t x := by
  obtain ⟨hcu, hpu, hC2u, _, hdxxu, _, hdtu⟩ := hu
  obtain ⟨hcv, hpv, hC2v, _, hdxxv, _, hdtv⟩ := hv
  obtain ⟨Mu, _, hMu⟩ := periodic_sup_bound_on_Icc hcu hpu
  obtain ⟨Mv, _, hMv⟩ := periodic_sup_bound_on_Icc hcv hpv
  let w : ℝ → ℝ → ℂ := fun t x ↦ u t x - v t x
  have hcw : Continuous (Function.uncurry w) := hcu.sub hcv
  have hpw : ∀ t ∈ Set.Icc 0 T, Function.Periodic (w t) (2 * Real.pi) :=
    fun t ht ↦ (hpu t ht).sub (hpv t ht)
  have hC2w : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (w t) :=
    fun t ht ↦ (hC2u t ht).sub (hC2v t ht)
  have hdxx_sub : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      deriv (deriv (w t)) x = deriv (deriv (u t)) x - deriv (deriv (v t)) x := fun t ht x ↦ by
    have hfun : deriv (w t) = fun y ↦ deriv (u t) y - deriv (v t) y := funext fun y ↦
      deriv_fun_sub ((hC2u t ht).differentiable (by norm_num) y)
        ((hC2v t ht).differentiable (by norm_num) y)
    rw [hfun]
    exact deriv_fun_sub ((hC2u t ht).deriv'.differentiable one_ne_zero x)
      ((hC2v t ht).deriv'.differentiable one_ne_zero x)
  let N : ℝ → ℝ → ℂ := fun s x ↦
    ((‖u s x‖ ^ 2 : ℝ) : ℂ) * u s x - ((‖v s x‖ ^ 2 : ℝ) : ℂ) * v s x
  let ddt : ℝ → ℝ → ℂ := fun s x ↦
    Complex.I * ((ε / 2 : ℝ) : ℂ) * (deriv (deriv (u s)) x - deriv (deriv (v s)) x) -
      Complex.I * (lam : ℂ) * N s x
  have hc_ddt : ContinuousOn
      (fun p : ℝ × ℝ ↦ 2 * (starRingEnd ℂ (w p.1 p.2) * ddt p.1 p.2).re)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hcw.continuousOn).mul
        ((continuousOn_const.mul (hdxxu.sub hdxxv)).sub
          (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))))))
  obtain ⟨hE_cont, hE_der⟩ := continuousOn_and_hasDerivAt_integral_twoPi
    (F := fun t x ↦ ‖w t x‖ ^ 2)
    (F' := fun t x ↦ 2 * (starRingEnd ℂ (w t x) * ddt t x).re)
    (by fun_prop) hc_ddt fun s hs x ↦ hasDerivAt_norm_sq_complex' (by
      convert (hdtu s hs x).fun_sub (hdtv s hs x) using 1; simp only [ddt, N]; ring)
  let K : ℝ := 2 * |lam| * (Mu ^ 2 + Mu * Mv + Mv ^ 2)
  have hE_bd : ∀ s ∈ Set.Ioo 0 T,
      (∫ x in (0 : ℝ)..(2 * Real.pi), 2 * (starRingEnd ℂ (w s x) * ddt s x).re) ≤
        K * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖w s x‖ ^ 2 := fun s hs ↦ by
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hsplit : (fun x : ℝ ↦ 2 * (starRingEnd ℂ (w s x) * ddt s x).re) = fun x ↦
        -ε * (starRingEnd ℂ (w s x) * deriv (deriv (w s)) x).im +
        (-2 * (starRingEnd ℂ (w s x) * (Complex.I * (lam : ℂ) * N s x)).re) :=
      funext fun x ↦ by
        have hdisp : 2 * (starRingEnd ℂ (w s x) * (Complex.I * ((ε / 2 : ℝ) : ℂ) *
              (deriv (deriv (u s)) x - deriv (deriv (v s)) x))).re =
            -ε * (starRingEnd ℂ (w s x) * deriv (deriv (w s)) x).im := by
          rw [← hdxx_sub s hsIcc x,
            show starRingEnd ℂ (w s x) *
                (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (w s)) x) =
              Complex.I * (((ε / 2 : ℝ) : ℂ) *
                (starRingEnd ℂ (w s x) * deriv (deriv (w s)) x)) by ring,
            Complex.I_mul_re, Complex.im_ofReal_mul]; ring
        have hsub : 2 * (starRingEnd ℂ (w s x) * ddt s x).re =
            2 * (starRingEnd ℂ (w s x) * (Complex.I * ((ε / 2 : ℝ) : ℂ) *
              (deriv (deriv (u s)) x - deriv (deriv (v s)) x))).re -
            2 * (starRingEnd ℂ (w s x) * (Complex.I * (lam : ℂ) * N s x)).re := by
          change 2 * (starRingEnd ℂ (w s x) * (Complex.I * ((ε / 2 : ℝ) : ℂ) *
            (deriv (deriv (u s)) x - deriv (deriv (v s)) x) -
            Complex.I * (lam : ℂ) * N s x)).re = _
          rw [mul_sub, Complex.sub_re]; ring
        linarith
    have hcw_s : Continuous (w s) := hcw.comp (continuous_const.prodMk continuous_id)
    have hcdxx_s : Continuous (deriv (deriv (w s))) :=
      (hC2w s hsIcc).deriv'.continuous_deriv le_rfl
    have hInt1 : IntervalIntegrable (fun x ↦
        -ε * (starRingEnd ℂ (w s x) * deriv (deriv (w s)) x).im) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hInt2 : IntervalIntegrable
        (fun x ↦ -2 * (starRingEnd ℂ (w s x) * (Complex.I * (lam : ℂ) * N s x)).re)
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_const_mul,
      integral_twoPi_conj_mul_second_deriv_im_eq_zero (hpw s hsIcc) (hC2w s hsIcc), mul_zero,
      zero_add]
    exact (intervalIntegral.integral_mono_on Real.two_pi_pos.le hInt2
      ((continuous_const.mul (hcw_s.norm.pow 2)).intervalIntegrable _ _) fun x _ ↦ by
        have hN := norm_cubic_complex_sub_le (u s x) (v s x) (hMu s hsIcc x) (hMv s hsIcc x)
        have hre : |(starRingEnd ℂ (w s x) * (Complex.I * (lam : ℂ) * N s x)).re| ≤
            ‖w s x‖ * (|lam| * ‖N s x‖) :=
          (Complex.abs_re_le_norm _).trans_eq (by
            simp only [norm_mul, Complex.norm_conj, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs])
        have hneg := neg_le_abs ((starRingEnd ℂ (w s x) * (Complex.I * (lam : ℂ) * N s x)).re)
        calc -2 * (starRingEnd ℂ (w s x) * (Complex.I * (lam : ℂ) * N s x)).re
            ≤ 2 * (‖w s x‖ * (|lam| * ‖N s x‖)) := by linarith
          _ ≤ 2 * (‖w s x‖ * (|lam| *
                ((Mu ^ 2 + Mu * Mv + Mv ^ 2) * ‖w s x‖))) := by gcongr
          _ = K * ‖w s x‖ ^ 2 := by simp only [K]; ring).trans_eq
      (intervalIntegral.integral_const_mul K _)
  have hE0 : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖w 0 x‖ ^ 2 = 0 := by simp [w, hinit]
  have hE_eq : ∀ t ∈ Set.Icc 0 T, ∫ x in (0 : ℝ)..(2 * Real.pi), ‖w t x‖ ^ 2 = 0 :=
    fun t ht ↦ le_antisymm
      (by simpa [hE0] using le_of_hasDerivAt_le_mul_on_Ioo hE_cont hE_der hE_bd t ht)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  intro t ht x
  obtain ⟨y, hy0, hy2, hper_y⟩ := reduce_mod_two_pi' (2 * Real.pi) x
  have hwy : w t y = 0 := eq_zero_on_Icc_of_integral_norm_sq_eq_zero
    (hcw.comp (continuous_const.prodMk continuous_id)) (hE_eq t ht) y ⟨by linarith, by linarith⟩
  rw [hper_y (hpw t ht)] at hwy
  exact sub_eq_zero.mp hwy

end Uniqueness

/-! ### Part 2: Classical regularity, conservation laws, and $H^3$ Grönwall estimate -/

section Regularity

private lemma differentiableAt_uncurry_of_hasDerivAt {f dx : ℝ → ℝ → ℂ} {dt : ℂ} {t₀ x₀ : ℝ}
    (hdt : HasDerivAt (fun s ↦ f s x₀) dt t₀)
    (hdx : ∀ t x, HasDerivAt (f t) (dx t x) x)
    (hcdx : ContinuousAt (Function.uncurry dx) (t₀, x₀)) :
    DifferentiableAt ℝ (Function.uncurry f) (t₀, x₀) := by
  let L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dt).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dx t₀ x₀)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨L, hasFDerivAt_iff_tendsto.2 ?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto.1 hdt) (η / 3) (by linarith))
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hcdx (η / 3) (by linarith)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, x⟩ htx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [Prod.dist_eq, max_lt_iff] at htx
  have htx1 : dist t t₀ < δ₁ := lt_of_lt_of_le htx.1 (min_le_left _ _)
  have hrem1 : ‖f t x₀ - f t₀ x₀ - (t - t₀) • dt‖ ≤ (η / 3) * ‖(t, x) - (t₀, x₀)‖ := by
    by_cases ht : t = t₀
    · subst ht; simp only [sub_self, zero_smul, norm_zero]; positivity
    · have hlt := h1 htx1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hpos : 0 < ‖t - t₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
      have hmul : ‖f t x₀ - f t₀ x₀ - (t - t₀) • dt‖ ≤ (η / 3) * ‖t - t₀‖ := by
        have hle := hlt.le
        rwa [inv_mul_le_iff₀ hpos, mul_comm] at hle
      exact hmul.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
  have hrem2 : ‖f t x - f t x₀ - (x - x₀) • dx t₀ x₀‖ ≤
      (η / 3) * ‖(t, x) - (t₀, x₀)‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ ↦ f t y - (y - x₀) • dx t₀ x₀)
      (f' := fun y : ℝ ↦ dx t y - dx t₀ x₀) (s := Set.uIcc x₀ x)
      (fun y _ ↦ ((hdx t y).fun_sub
        (by simpa using ((hasDerivAt_id y).sub_const x₀).smul_const (dx t₀ x₀))).hasDerivWithinAt)
      (fun y hy ↦ by
        have hyx : dist y x₀ < δ₂ := by
          have hdist_le : dist y x₀ ≤ dist x x₀ := by
            rw [Real.dist_eq, Real.dist_eq]
            rcases le_total x₀ x with hle | hle
            · rw [Set.uIcc_of_le hle] at hy
              rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hy.2]
            · rw [Set.uIcc_of_ge hle] at hy
              rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [hy.1]
          exact hdist_le.trans_lt (lt_of_lt_of_le htx.2 (min_le_right _ _))
        have hd : dist (t, y) (t₀, x₀) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_lt_of_le htx.1 (min_le_right _ _), hyx⟩
        exact (dist_eq_norm (dx t y) (dx t₀ x₀) ▸ h2 hd).le)
      (convex_uIcc x₀ x) Set.left_mem_uIcc Set.right_mem_uIcc
    have hmvt' : ‖f t x - f t x₀ - (x - x₀) • dx t₀ x₀‖ ≤ (η / 3) * ‖x - x₀‖ := by
      simpa only [sub_self, zero_smul, sub_zero, sub_right_comm] using hmvt
    exact hmvt'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  have hsplit : Function.uncurry f (t, x) - Function.uncurry f (t₀, x₀) -
      L ((t, x) - (t₀, x₀)) =
      (f t x₀ - f t₀ x₀ - (t - t₀) • dt) + (f t x - f t x₀ - (x - x₀) • dx t₀ x₀) := by
    simp [L]; abel
  by_cases hp : (t, x) = (t₀, x₀)
  · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp [hη]
  · have hpos : 0 < ‖(t, x) - (t₀, x₀)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    rw [hsplit]
    have htri : ‖(f t x₀ - f t₀ x₀ - (t - t₀) • dt) +
        (f t x - f t x₀ - (x - x₀) • dx t₀ x₀)‖ ≤ (2 * η / 3) * ‖(t, x) - (t₀, x₀)‖ :=
      (norm_add_le _ _).trans (by linarith)
    calc ‖(t, x) - (t₀, x₀)‖⁻¹ * _
        ≤ ‖(t, x) - (t₀, x₀)‖⁻¹ * ((2 * η / 3) * ‖(t, x) - (t₀, x₀)‖) := by gcongr
      _ = 2 * η / 3 := by field_simp [hpos.ne']
      _ < η := by linarith

private lemma integral_twoPi_toContinuousMap_conj_mul {s : ℝ} (hs : 1 / 2 < s)
    (a b : CircleSobolev s ℂ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      starRingEnd ℂ (toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))) *
        toContinuousMap (2 * Real.pi) hs b (x : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi : ℝ) : ℂ) *
        @inner ℂ (CircleSobolev 0 ℂ) _
          (CircleSobolev.inclusion (by linarith) a) (CircleSobolev.inclusion (by linarith) b) := by
  have h1 : @inner ℂ (CircleSobolev 0 ℂ) _
      (CircleSobolev.inclusion (by linarith) a) (CircleSobolev.inclusion (by linarith) b) =
      @inner ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) _
        (toLpₗᵢ (2 * Real.pi) (CircleSobolev.inclusion (by linarith) a))
        (toLpₗᵢ (2 * Real.pi) (CircleSobolev.inclusion (by linarith) b)) :=
    ((toLpₗᵢ (2 * Real.pi)).inner_map_map _ _).symm
  rw [h1, toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi) hs a,
    toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi) hs b,
    ContinuousMap.inner_toLp, AddCircle.integral_haarAddCircle]
  have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun z : AddCircle (2 * Real.pi) ↦
      toContinuousMap (2 * Real.pi) hs b z *
        starRingEnd ℂ (toContinuousMap (2 * Real.pi) hs a z))
  rw [zero_add] at hpre
  rw [← hpre, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _

private lemma integral_twoPi_norm_sq_toContinuousMap {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      ‖toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))‖ ^ 2 =
      (2 * Real.pi) * ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) a‖ ^ 2 := by
  have h := congrArg Complex.re (integral_twoPi_toContinuousMap_conj_mul hs a a)
  have hint : IntervalIntegrable
      (fun x : ℝ ↦
        starRingEnd ℂ (toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))) *
          toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi)))
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_conj.comp ((ContinuousMap.continuous _).comp
      QuotientAddGroup.continuous_mk)).mul
      ((ContinuousMap.continuous _).comp QuotientAddGroup.continuous_mk)).intervalIntegrable _ _
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint] at h
  rw [← CircleSobolev.inner_toℓ2, inner_self_eq_norm_sq_to_K, CircleSobolev.norm_toℓ2] at h
  simp only [Complex.reCLM_apply, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.coe_algebraMap,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact h

private lemma re_inner_derivative_eq_neg {a : CircleSobolev 3 ℂ} {w : CircleSobolev 1 ℂ} :
    (@inner ℂ (CircleSobolev 0 ℂ) _
      (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num) a)
      (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w)).re =
    -(@inner ℂ (CircleSobolev 0 ℂ) _
      (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 2 by norm_num)
        (derivative (2 * Real.pi) (show (2 : ℝ) + 1 ≤ 3 by norm_num) a))
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w)).re := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfac (k : ℤ) : (2 * ↑Real.pi * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (k : ℂ) := by push_cast; field_simp [hpi]
  have heq : @inner ℂ (CircleSobolev 0 ℂ) _
      (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num) a)
      (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num) w) =
    -@inner ℂ (CircleSobolev 0 ℂ) _
      (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 2 by norm_num)
        (derivative (2 * Real.pi) (show (2 : ℝ) + 1 ≤ 3 by norm_num) a))
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) w) := by
    rw [inner_eq_tsum, inner_eq_tsum, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    simp only [mul_zero, weight_zero_left, Complex.ofReal_one, one_mul, coeff_derivative,
      coeff_inclusion, smul_eq_mul, hfac, RCLike.inner_apply, map_mul, Complex.conj_I, map_intCast]
    ring
  rw [heq, Complex.neg_re]

private lemma energy_const_of_pde_and_kin_deriv {ε lam T : ℝ} {b : ℝ → ℝ → ℂ}
    (hpde : IsPeriodicSemiclassicalNLS1D ε lam T b)
    (hb_dx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (b p.1) p.2)
    (hb_dxx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (deriv (b p.1)) p.2)
    (hkin_cont : Continuous fun t ↦
      (ε ^ 2 / 2) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) x‖ ^ 2)
    (hkin_der : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun r ↦ (ε ^ 2 / 2) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b r) x‖ ^ 2)
        (-(ε ^ 2) * ∫ x in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (deriv (deriv (b t)) x) *
            (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b t)) x -
              Complex.I * (lam : ℂ) * ((‖b t x‖ ^ 2 : ℝ) : ℂ) * b t x)).re) t) :
    ∀ t ∈ Set.Icc 0 T, semiclassicalEnergy1D ε lam b t = semiclassicalEnergy1D ε lam b 0 := by
  have hb_cont : Continuous (Function.uncurry b) := hpde.1
  let bt : ℝ → ℝ → ℂ := fun t x ↦
    Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b t)) x -
      Complex.I * (lam : ℂ) * ((‖b t x‖ ^ 2 : ℝ) : ℂ) * b t x
  have hbt_cont : Continuous (Function.uncurry bt) :=
    (continuous_const.fun_mul hb_dxx_cont).fun_sub
      ((continuous_const.fun_mul
        (Complex.continuous_ofReal.comp ((continuous_pow 2).comp hb_cont.norm))).fun_mul hb_cont)
  have hpot_F_cont : Continuous (Function.uncurry fun t x ↦ ‖b t x‖ ^ 4) :=
    (continuous_pow 4).comp hb_cont.norm
  have hpot_F'_cont : Continuous
      (Function.uncurry fun t x ↦ 4 * ‖b t x‖ ^ 2 * (starRingEnd ℂ (b t x) * bt t x).re) :=
    (continuous_const.fun_mul ((continuous_pow 2).comp hb_cont.norm)).fun_mul
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp hb_cont).fun_mul hbt_cont))
  have hpot := continuousOn_and_hasDerivAt_integral_twoPi (T := T)
    (F := fun t x ↦ ‖b t x‖ ^ 4)
    (F' := fun t x ↦ 4 * ‖b t x‖ ^ 2 * (starRingEnd ℂ (b t x) * bt t x).re)
    hpot_F_cont hpot_F'_cont.continuousOn
    fun s hs x ↦ by
      have hsq := hasDerivAt_norm_sq_complex' (hpde.2.2.2.2.2.2 s hs x)
      have h4 := hsq.fun_pow 2
      convert h4 using 1
      · ext r; ring
      · simp only [bt]; ring
  have hE_split (t : ℝ) : semiclassicalEnergy1D ε lam b t =
      (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) x‖ ^ 2) +
      (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t x‖ ^ 4) := by
    have hc1 : Continuous (fun x ↦ (ε ^ 2 / 2) * ‖deriv (b t) x‖ ^ 2) :=
      continuous_const.fun_mul
        ((continuous_pow 2).comp (hb_dx_cont.comp (continuous_const.prodMk continuous_id)).norm)
    have hc2 : Continuous (fun x ↦ (lam * ε / 2) * ‖b t x‖ ^ 4) :=
      continuous_const.fun_mul
        ((continuous_pow 4).comp (hb_cont.comp (continuous_const.prodMk continuous_id)).norm)
    rw [semiclassicalEnergy1D_def,
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hE_cont : ContinuousOn (semiclassicalEnergy1D ε lam b) (Set.Icc 0 T) := by
    rw [show semiclassicalEnergy1D ε lam b = fun t ↦
        (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) x‖ ^ 2) +
        (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t x‖ ^ 4) from funext hE_split]
    exact hkin_cont.continuousOn.fun_add (continuousOn_const.fun_mul hpot.1)
  have hE_der : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt (semiclassicalEnergy1D ε lam b) 0 s := fun s hs ↦ by
    rw [show semiclassicalEnergy1D ε lam b = fun t ↦
        (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) x‖ ^ 2) +
        (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t x‖ ^ 4) from funext hE_split]
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hsum := (hkin_der s hsIcc).fun_add ((hpot.2 s hs).const_mul (lam * ε / 2))
    have hzero : -(ε ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (deriv (deriv (b s)) x) * bt s x).re) +
        (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi),
          4 * ‖b s x‖ ^ 2 * (starRingEnd ℂ (b s x) * bt s x).re) = 0 := by
      have h1s : Continuous (deriv (deriv (b s))) :=
        hb_dxx_cont.comp (continuous_const.prodMk continuous_id)
      have h2s : Continuous (b s) := hb_cont.comp (continuous_const.prodMk continuous_id)
      have hbts : Continuous (bt s) := hbt_cont.comp (continuous_const.prodMk continuous_id)
      have hcI1 : Continuous fun x : ℝ ↦ -(ε ^ 2) *
          (starRingEnd ℂ (deriv (deriv (b s)) x) * bt s x).re :=
        continuous_const.fun_mul (Complex.continuous_re.comp
          ((Complex.continuous_conj.comp h1s).fun_mul hbts))
      have hcI2 : Continuous fun x : ℝ ↦ (lam * ε / 2) *
          (4 * ‖b s x‖ ^ 2 * (starRingEnd ℂ (b s x) * bt s x).re) :=
        continuous_const.fun_mul
          ((continuous_const.fun_mul ((continuous_pow 2).comp h2s.norm)).fun_mul
            (Complex.continuous_re.comp ((Complex.continuous_conj.comp h2s).fun_mul hbts)))
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hcI1.intervalIntegrable _ _)
          (hcI2.intervalIntegrable _ _)]
      refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans intervalIntegral.integral_zero
      have hcomb : -(ε ^ 2) * (starRingEnd ℂ (deriv (deriv (b s)) x) * bt s x).re +
          (lam * ε / 2) * (4 * ‖b s x‖ ^ 2 * (starRingEnd ℂ (b s x) * bt s x).re) =
          (starRingEnd ℂ (2 * (lam : ℂ) * (ε : ℂ) * ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x -
            (ε : ℂ) ^ 2 * deriv (deriv (b s)) x) * bt s x).re := by
        simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofNat, sub_mul,
          Complex.sub_re, mul_assoc]
        have h1 : ((2 : ℂ) * ((lam : ℂ) * ((ε : ℂ) * (((‖b s x‖ ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (b s x) * bt s x))))).re =
            2 * lam * ε * ‖b s x‖ ^ 2 * (starRingEnd ℂ (b s x) * bt s x).re := by
          rw [show (2 : ℂ) * ((lam : ℂ) * ((ε : ℂ) * (((‖b s x‖ ^ 2 : ℝ) : ℂ) *
              (starRingEnd ℂ (b s x) * bt s x)))) =
            ((2 * lam * ε * ‖b s x‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (b s x) * bt s x) by
              push_cast; ring, Complex.re_ofReal_mul]
        have h2 : ((ε : ℂ) ^ 2 * (starRingEnd ℂ (deriv (deriv (b s)) x) * bt s x)).re =
            ε ^ 2 * (starRingEnd ℂ (deriv (deriv (b s)) x) * bt s x).re := by
          rw [show (ε : ℂ) ^ 2 = ((ε ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
        rw [h1, h2]; ring
      rw [hcomb]
      have hid : 2 * (lam : ℂ) * (ε : ℂ) * ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x -
          (ε : ℂ) ^ 2 * deriv (deriv (b s)) x = (2 * Complex.I * (ε : ℂ)) * bt s x := by
        simp only [bt, Complex.ofReal_div, Complex.ofReal_ofNat]; linear_combination
          -((ε : ℂ) ^ 2 * deriv (deriv (b s)) x -
            2 * (lam : ℂ) * (ε : ℂ) * ((‖b s x‖ ^ 2 : ℝ) : ℂ) * b s x) * Complex.I_sq
      rw [hid, map_mul, map_mul, map_mul, Complex.conj_ofNat, Complex.conj_I,
        Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ (bt s x)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq,
        show (2 : ℂ) * -Complex.I * (ε : ℂ) * ((‖bt s x‖ ^ 2 : ℝ) : ℂ) =
          -Complex.I * ((2 * ε * ‖bt s x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rwa [hzero] at hsum
  exact is_const_of_hasDerivAt_zero_on_Ioo hE_cont hE_der

private lemma isPeriodicSemiclassicalNLS1D_and_conserved_of_duhamel
    {ε lam T : ℝ} (hT : 0 ≤ T) {u₀ : CircleSobolev 3 ℂ}
    {u : C(Set.Icc 0 T, CircleSobolev 3 ℂ)}
    (hu : u = circleDuhamel ε lam 0 T hT u₀ u) :
    let uFull : ℝ → CircleSobolev 3 ℂ := fun t ↦ circleSchrodinger ε t
      (u₀ - (Complex.I * (lam : ℂ)) • ∫ τ in (0 : ℝ)..t,
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 T hT τ))))
    let b : ℝ → ℝ → ℂ := fun t x ↦
      toContinuousMap (2 * Real.pi) (by norm_num) (uFull t) (x : AddCircle (2 * Real.pi))
    IsPeriodicSemiclassicalNLS1D ε lam T b ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T), uFull t = u ⟨t, ht⟩) ∧
      (∀ t ∈ Set.Icc 0 T, semiclassicalMass1D b t = semiclassicalMass1D b 0) ∧
      (∀ t ∈ Set.Icc 0 T, semiclassicalEnergy1D ε lam b t = semiclassicalEnergy1D ε lam b 0) := by
  intro uFull b
  have hg : Continuous fun τ : ℝ ↦
      circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 T hT τ))) :=
    (continuous_circleSchrodinger_uncurry ε).comp (continuous_neg.prodMk
      (continuous_circleCubic.comp (u.continuous.comp continuous_projIcc)))
  let w : ℝ → CircleSobolev 3 ℂ := fun t ↦ u₀ - (Complex.I * (lam : ℂ)) •
    ∫ τ in (0 : ℝ)..t, circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 T hT τ)))
  have hw_der (t : ℝ) : HasDerivAt w (-(Complex.I * (lam : ℂ)) •
      circleSchrodinger ε (-t) (circleCubic (u (Set.projIcc 0 T hT t)))) t := by
    have h1 := ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt).const_smul (Complex.I * (lam : ℂ))
    simpa [w, neg_smul] using (hasDerivAt_const t u₀).fun_sub h1
  have huFull_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T), uFull t = u ⟨t, ht⟩ := fun t ht ↦ by
    have he := congrArg (fun f : C(Set.Icc 0 T, CircleSobolev 3 ℂ) ↦ f ⟨t, ht⟩) hu
    simpa only [uFull, circleDuhamel_apply, sub_zero, map_sub, map_smul] using he.symm
  have huFull_cont : Continuous uFull :=
    (continuous_circleSchrodinger_uncurry ε).comp (continuous_id.prodMk
      (continuous_iff_continuousAt.2 fun t ↦ (hw_der t).continuousAt))
  let D₁ := derivative (E := ℂ) (s := 2) (t := 3) (2 * Real.pi) (by norm_num)
  let D₂ := derivative (E := ℂ) (s := 1) (t := 2) (2 * Real.pi) (by norm_num)
  have hu1_der (t : ℝ) : HasDerivAt
      (fun r : ℝ ↦ CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num) (uFull r))
      ((Complex.I * ((ε / 2 : ℝ) : ℂ)) • D₂ (D₁ (uFull t)) -
        (Complex.I * (lam : ℂ)) • CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num)
          (circleCubic (u (Set.projIcc 0 T hT t)))) t := by
    let inc3 : CircleSobolev 3 ℂ →L[ℂ] CircleSobolev (1 + 2) ℂ :=
      CircleSobolev.inclusion (by norm_num)
    have hw_der' : HasDerivAt (fun r ↦ inc3 (w r))
        (inc3 (-(Complex.I * (lam : ℂ)) •
          circleSchrodinger ε (-t) (circleCubic (u (Set.projIcc 0 T hT t))))) t :=
      (inc3.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hw_der t)
    have h := hasDerivAt_inclusion_circleSchrodinger_comp (s := 1) ε hw_der'
    convert h using 1
    · ext r k; simp [uFull, w, inc3]
    · ext k
      simp only [uFull, w, D₁, D₂, inc3, coeff_sub, coeff_add, coeff_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, map_smul, coeff_inclusion, coeff_derivative,
        coeff_circleSchrodinger, smul_eq_mul]
      rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
      have h0 : -Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * (t : ℂ) +
          -Complex.I * ((ε / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 * ((-t : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul]
      ring
  let ev (s : ℝ) (hs : 1 / 2 < s) (x : ℝ) : CircleSobolev s ℂ →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi))).comp (toContinuousMap (2 * Real.pi) hs)
  have hb_cont : Continuous (Function.uncurry b) :=
    continuous_eval.comp
      ((((toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 3 by norm_num)).continuous.comp
        huFull_cont).comp continuous_fst).prodMk
        (QuotientAddGroup.continuous_mk.comp continuous_snd))
  have hb_dx (t x : ℝ) : HasDerivAt (b t)
      (toContinuousMap (2 * Real.pi) (by norm_num) (D₁ (uFull t)) (x : AddCircle (2 * Real.pi)))
      x := hasDerivAt_toContinuousMap (2 * Real.pi) (by norm_num) (by norm_num) (uFull t) x
  have hb_dxx (t x : ℝ) : HasDerivAt (deriv (b t))
      (toContinuousMap (2 * Real.pi) (by norm_num) (D₂ (D₁ (uFull t)))
        (x : AddCircle (2 * Real.pi))) x := by
    rw [show deriv (b t) = fun y : ℝ ↦ toContinuousMap (2 * Real.pi) (by norm_num) (D₁ (uFull t))
        (y : AddCircle (2 * Real.pi)) from funext fun y ↦ (hb_dx t y).deriv]
    exact hasDerivAt_toContinuousMap (2 * Real.pi) (by norm_num) (by norm_num) (D₁ (uFull t)) x
  have hb_dx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (b p.1) p.2 := by
    simp_rw [fun t x ↦ (hb_dx t x).deriv]
    exact continuous_eval.comp
      ((((toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num)).continuous.comp
        (D₁.continuous.comp huFull_cont)).comp continuous_fst).prodMk
        (QuotientAddGroup.continuous_mk.comp continuous_snd))
  have hb_dxx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (deriv (b p.1)) p.2 := by
    simp_rw [fun t x ↦ (hb_dxx t x).deriv]
    exact continuous_eval.comp
      ((((toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 1 by norm_num)).continuous.comp
        (D₂.continuous.comp (D₁.continuous.comp huFull_cont))).comp continuous_fst).prodMk
        (QuotientAddGroup.continuous_mk.comp continuous_snd))
  have hb_dt (t x : ℝ) : HasDerivAt (fun r ↦ b r x)
      (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b t)) x -
        Complex.I * (lam : ℂ) *
          toContinuousMap (2 * Real.pi) (by norm_num) (circleCubic (u (Set.projIcc 0 T hT t)))
            (x : AddCircle (2 * Real.pi))) t := by
    have hev := ((ev 1 (by norm_num) x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hu1_der t)
    convert hev using 1
    · ext r; simp [b, ev, toContinuousMap_inclusion]
    · simp only [ContinuousLinearMap.coe_restrictScalars', ev, ContinuousLinearMap.comp_apply,
        ContinuousMap.evalCLM_apply, map_sub, map_smul, toContinuousMap_inclusion,
        (hb_dxx t x).deriv, smul_eq_mul]
  have hpde : IsPeriodicSemiclassicalNLS1D ε lam T b := by
    refine ⟨hb_cont, fun t _ x ↦ by simp [b, QuotientAddGroup.mk_add_of_mem],
      fun t _ ↦ contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hb_dx t x).differentiableAt, by simp,
        contDiff_one_iff_deriv.2 ⟨fun x ↦ (hb_dxx t x).differentiableAt,
          hb_dxx_cont.comp (continuous_const.prodMk continuous_id)⟩⟩,
      hb_dx_cont.continuousOn, hb_dxx_cont.continuousOn,
      fun t _ x ↦ differentiableAt_uncurry_of_hasDerivAt (hb_dt t x) hb_dx
        (by
          have heq : Function.uncurry (fun (s y : ℝ) ↦
              toContinuousMap (2 * Real.pi) (by norm_num) (D₁ (uFull s))
                (y : AddCircle (2 * Real.pi))) =
              fun p : ℝ × ℝ ↦ deriv (b p.1) p.2 := funext fun p ↦ ((hb_dx p.1 p.2).deriv).symm
          rw [heq]; exact hb_dx_cont.continuousAt),
      fun t ht x ↦ ?_⟩
    have h := hb_dt t x
    rw [Set.projIcc_of_mem hT ht, ← huFull_eq t ht, toContinuousMap_circleCubic_apply,
      ← mul_assoc] at h
    exact h
  have hmass : ∀ t ∈ Set.Icc 0 T, semiclassicalMass1D b t = semiclassicalMass1D b 0 :=
    hpde.semiclassicalMass1D_eq
  have henergy : ∀ t ∈ Set.Icc 0 T,
      semiclassicalEnergy1D ε lam b t = semiclassicalEnergy1D ε lam b 0 := by
    let D₀ : CircleSobolev 3 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num)
    let D₁₀ : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
    have hkin_eq (t : ℝ) : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) x‖ ^ 2 =
        (2 * Real.pi) * ‖D₀ (uFull t)‖ ^ 2 := by
      calc ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) x‖ ^ 2
          = ∫ x in (0 : ℝ)..(2 * Real.pi),
              ‖toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num)
                (D₁ (uFull t)) (x : AddCircle (2 * Real.pi))‖ ^ 2 := by
              simp only [fun x ↦ (hb_dx t x).deriv]
        _ = (2 * Real.pi) *
              ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) (D₁ (uFull t))‖ ^ 2 :=
              integral_twoPi_norm_sq_toContinuousMap (show (1 / 2 : ℝ) < 2 by norm_num)
                (D₁ (uFull t))
        _ = (2 * Real.pi) * ‖D₀ (uFull t)‖ ^ 2 :=
              congrArg (fun z : CircleSobolev 0 ℂ ↦ (2 * Real.pi) * ‖z‖ ^ 2)
                (by ext k; simp [D₀, D₁])
    have hkin_der (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
        HasDerivAt (fun r ↦ (ε ^ 2 / 2) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b r) x‖ ^ 2)
          (-(ε ^ 2) * ∫ x in (0 : ℝ)..(2 * Real.pi),
            (starRingEnd ℂ (deriv (deriv (b t)) x) *
              (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b t)) x -
                Complex.I * (lam : ℂ) * ((‖b t x‖ ^ 2 : ℝ) : ℂ) * b t x)).re) t := by
      let u' : CircleSobolev 1 ℂ := (Complex.I * ((ε / 2 : ℝ) : ℂ)) • D₂ (D₁ (uFull t)) -
        (Complex.I * (lam : ℂ)) • CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num)
          (circleCubic (u (Set.projIcc 0 T hT t)))
      have hd0 : HasDerivAt (fun r ↦ D₀ (uFull r)) (D₁₀ u') t := by
        have hcomp := (D₁₀.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hu1_der t)
        convert hcomp using 1
        · ext r k; simp [D₀, D₁₀]
        · rfl
      have hnorm_der : HasDerivAt (fun r ↦ ‖D₀ (uFull r)‖ ^ 2)
          (2 * (@inner ℂ (CircleSobolev 0 ℂ) _ (D₀ (uFull t)) (D₁₀ u')).re) t := by
        have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd0.inner ℂ hd0)
        convert h using 1
        · ext r; simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
        · simp only [Complex.reCLM_apply, map_add]
          rw [← inner_conj_symm (D₀ (uFull t)) (D₁₀ u'), Complex.conj_re]; ring
      have hscaled := (hnorm_der.const_mul (2 * Real.pi)).const_mul (ε ^ 2 / 2)
      convert hscaled using 1
      · ext r; rw [hkin_eq r]
      · have hpi_eq := congrArg Complex.re
          (integral_twoPi_toContinuousMap_conj_mul (show (1 / 2 : ℝ) < 1 by norm_num)
            (D₂ (D₁ (uFull t))) u')
        have hint_pi : IntervalIntegrable
            (fun x : ℝ ↦
              starRingEnd ℂ (toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 1 by norm_num)
                (D₂ (D₁ (uFull t))) (x : AddCircle (2 * Real.pi))) *
              toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 1 by norm_num)
                u' (x : AddCircle (2 * Real.pi))) volume 0 (2 * Real.pi) :=
          ((Complex.continuous_conj.comp ((ContinuousMap.continuous _).comp
            QuotientAddGroup.continuous_mk)).mul
            ((ContinuousMap.continuous _).comp QuotientAddGroup.continuous_mk)).intervalIntegrable
            _ _
        rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_pi] at hpi_eq
        simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at hpi_eq
        have hre_neg : (@inner ℂ (CircleSobolev 0 ℂ) _ (D₀ (uFull t)) (D₁₀ u')).re =
            -(@inner ℂ (CircleSobolev 0 ℂ) _
              (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) (D₂ (D₁ (uFull t))))
              (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u')).re := by
          have hd2_eq : CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) (D₂ (D₁ (uFull t))) =
              derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 2 by norm_num)
                (derivative (2 * Real.pi) (show (2 : ℝ) + 1 ≤ 3 by norm_num) (uFull t)) := by
            ext k; simp [D₁, D₂]
          rw [hd2_eq]
          exact re_inner_derivative_eq_neg (a := uFull t) (w := u')
        have hint_eq : ∫ x in (0 : ℝ)..(2 * Real.pi),
            (starRingEnd ℂ (toContinuousMap (2 * Real.pi) (by norm_num) (D₂ (D₁ (uFull t)))
              (x : AddCircle (2 * Real.pi))) *
              toContinuousMap (2 * Real.pi) (by norm_num) u' (x : AddCircle (2 * Real.pi))).re =
            ∫ x in (0 : ℝ)..(2 * Real.pi),
              (starRingEnd ℂ (deriv (deriv (b t)) x) *
                (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b t)) x -
                  Complex.I * (lam : ℂ) * ((‖b t x‖ ^ 2 : ℝ) : ℂ) * b t x)).re := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [← (hb_dxx t x).deriv]
          congr 2
          simp only [u', map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
            toContinuousMap_inclusion, Set.projIcc_of_mem hT ht, ← huFull_eq t ht,
            toContinuousMap_circleCubic_apply, (hb_dxx t x).deriv, smul_eq_mul, b]
          ring
        rw [hre_neg, ← hint_eq, hpi_eq]; ring
    have hkin_cont : Continuous fun t ↦ (ε ^ 2 / 2) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t) x‖ ^ 2 := by
      simp_rw [hkin_eq]
      exact continuous_const.fun_mul (continuous_const.fun_mul
        ((continuous_pow 2).comp (D₀.continuous.comp huFull_cont).norm))
    exact energy_const_of_pde_and_kin_deriv hpde hb_dx_cont hb_dxx_cont hkin_cont hkin_der
  exact ⟨hpde, huFull_eq, hmass, henergy⟩

private lemma norm_h3_le_exp_of_duhamel {ε lam T M₁ : ℝ} (hT : 0 ≤ T)
    {u₀ : CircleSobolev 3 ℂ} {u : C(Set.Icc 0 T, CircleSobolev 3 ℂ)}
    (hu : u = circleDuhamel ε lam 0 T hT u₀ u)
    (hH1 : ∀ t : Set.Icc 0 T,
      ‖CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num) (u t)‖ ≤ M₁) :
    ∀ t : Set.Icc 0 T, ‖u t‖ ≤ ‖u₀‖ *
      Real.exp (|lam| * tameConst 3 * (mulConst 1 + 2 * tameConst 3) * M₁ ^ 2 * t.1) := by
  set K : ℝ := |lam| * tameConst 3 * (mulConst 1 + 2 * tameConst 3) * M₁ ^ 2
  have hK0 : 0 ≤ K := by
    have := tameConst_nonneg 3
    have : 0 ≤ mulConst 1 := zero_le_one.trans one_le_mulConst
    positivity
  let φ : ℝ → ℝ := fun τ ↦ K * ‖u (Set.projIcc 0 T hT τ)‖
  have hφ_cont : Continuous φ :=
    continuous_const.mul (u.continuous.comp continuous_projIcc).norm
  let Y : ℝ → ℝ := fun r ↦ ‖u₀‖ + ∫ τ in (0 : ℝ)..r, φ τ
  have hY_der (r : ℝ) : HasDerivAt Y (φ r) r := by
    simpa [Y] using
      (hasDerivAt_const r ‖u₀‖).fun_add (hφ_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hnorm_le (t : Set.Icc 0 T) : ‖u t‖ ≤ Y t.1 := by
    have he := congrArg (fun f : C(Set.Icc 0 T, CircleSobolev 3 ℂ) ↦ f t) hu
    rw [he]
    simp only [circleDuhamel_apply, sub_zero]
    have hnorm_I : ‖Complex.I * (lam : ℂ)‖ = |lam| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_sub_le (circleSchrodinger ε t.1 u₀)
      ((Complex.I * (lam : ℂ)) • circleSchrodinger ε t.1 (∫ τ in (0 : ℝ)..t.1,
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 T hT τ)))))
    rw [norm_circleSchrodinger, norm_smul, hnorm_I, norm_circleSchrodinger] at h1
    have hint_le : ‖∫ τ in (0 : ℝ)..t.1,
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 T hT τ)))‖ ≤
        ∫ τ in (0 : ℝ)..t.1,
          tameConst 3 * (mulConst 1 + 2 * tameConst 3) * M₁ ^ 2 *
            ‖u (Set.projIcc 0 T hT τ)‖ := by
      have hg : Continuous fun τ : ℝ ↦
          circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 T hT τ))) :=
        (continuous_circleSchrodinger_uncurry ε).comp (continuous_neg.prodMk
          (continuous_circleCubic.comp (u.continuous.comp continuous_projIcc)))
      refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
        (intervalIntegral.integral_mono_on t.2.1 (hg.norm.intervalIntegrable _ _)
          ((continuous_const.mul (u.continuous.comp continuous_projIcc).norm).intervalIntegrable
            _ _) fun τ _ ↦ ?_)
      rw [norm_circleSchrodinger]
      have htame := norm_circleCubic_tame_le (show (1 : ℝ) ≤ 3 by norm_num)
        (u (Set.projIcc 0 T hT τ))
      have ht3 := tameConst_nonneg 3
      have hm1 : 0 ≤ mulConst 1 := zero_le_one.trans one_le_mulConst
      have hh1 := hH1 (Set.projIcc 0 T hT τ)
      exact htame.trans (by gcongr)
    calc ‖circleSchrodinger ε t.1 u₀ - _‖
        ≤ ‖u₀‖ + |lam| * ‖∫ τ in (0 : ℝ)..t.1, _‖ := h1
      _ ≤ ‖u₀‖ + |lam| * ∫ τ in (0 : ℝ)..t.1,
            tameConst 3 * (mulConst 1 + 2 * tameConst 3) * M₁ ^ 2 *
              ‖u (Set.projIcc 0 T hT τ)‖ := by gcongr
      _ = Y t.1 := by
            simp only [Y, φ, K, ← intervalIntegral.integral_const_mul]; congr 1
            exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have hY_le := le_of_hasDerivAt_le_mul_on_Ioo
    (continuous_iff_continuousAt.2 fun r ↦ (hY_der r).continuousAt).continuousOn
    (fun r _ ↦ hY_der r)
    (fun r hr ↦ by
      have hrIcc := Set.Ioo_subset_Icc_self hr
      change K * ‖u (Set.projIcc 0 T hT r)‖ ≤ K * Y r
      rw [Set.projIcc_of_mem hT hrIcc]
      exact mul_le_mul_of_nonneg_left (hnorm_le ⟨r, hrIcc⟩) hK0)
  intro t
  have hY0 : Y 0 = ‖u₀‖ := by simp [Y]
  exact (hnorm_le t).trans (by simpa only [hY0] using hY_le t.1 t.2)

end Regularity

/-! ### Part 3: $C^3_{\mathrm{per}} \hookrightarrow H^3$, a priori $H^1$ bound, and continuation -/

section GlobalExistence

private lemma exists_circleSobolev3_of_periodic_contDiff {u₀ : ℝ → ℂ}
    (hper₀ : Function.Periodic u₀ (2 * Real.pi)) (hu₀ : ContDiff ℝ 3 u₀) :
    ∃ a : CircleSobolev 3 ℂ,
      ∀ x : ℝ, toContinuousMap (2 * Real.pi) (by norm_num) a (x : AddCircle (2 * Real.pi)) =
        u₀ x := by
  have hper1 : Function.Periodic (deriv u₀) (2 * Real.pi) := periodic_deriv_two_pi' hper₀
  have hper2 : Function.Periodic (deriv (deriv u₀)) (2 * Real.pi) := periodic_deriv_two_pi' hper1
  have hper3 : Function.Periodic (deriv (deriv (deriv u₀))) (2 * Real.pi) :=
    periodic_deriv_two_pi' hper2
  have hu1 : ContDiff ℝ 2 (deriv u₀) := (contDiff_succ_iff_deriv.1 hu₀).2.2
  have hu2 : ContDiff ℝ 1 (deriv (deriv u₀)) := (contDiff_succ_iff_deriv.1 hu1).2.2
  have hc0 : Continuous u₀ := hu₀.continuous
  have hc1 : Continuous (deriv u₀) := hu1.continuous
  have hc2 : Continuous (deriv (deriv u₀)) := hu2.continuous
  have hc3 : Continuous (deriv (deriv (deriv u₀))) := hu2.continuous_deriv le_rfl
  let F₀ : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper₀.lift, continuous_coinduced_dom.2 hc0⟩
  let F₁ : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper1.lift, continuous_coinduced_dom.2 hc1⟩
  let F₂ : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper2.lift, continuous_coinduced_dom.2 hc2⟩
  let F₃ : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper3.lift, continuous_coinduced_dom.2 hc3⟩
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfac (k : ℤ) : (2 * ↑Real.pi * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (k : ℂ) := by push_cast; field_simp [hpi]
  have hF1 (k : ℤ) : fourierCoeff F₁ k = (Complex.I * (k : ℂ)) * fourierCoeff F₀ k := by
    have h := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * Real.pi) (f := F₀) (g := F₁)
      (fun x ↦ by
        simpa only [F₀, F₁, ContinuousMap.coe_mk, Function.Periodic.lift_coe] using
          ((hu₀.differentiable (by norm_num) x).hasDerivAt)) F₁.continuous k
    simpa only [smul_eq_mul, hfac] using h
  have hF2 (k : ℤ) : fourierCoeff F₂ k = (Complex.I * (k : ℂ)) * fourierCoeff F₁ k := by
    have h := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * Real.pi) (f := F₁) (g := F₂)
      (fun x ↦ by
        simpa only [F₁, F₂, ContinuousMap.coe_mk, Function.Periodic.lift_coe] using
          ((hu1.differentiable (by norm_num) x).hasDerivAt)) F₂.continuous k
    simpa only [smul_eq_mul, hfac] using h
  have hF3 (k : ℤ) : fourierCoeff F₃ k = (Complex.I * (k : ℂ)) * fourierCoeff F₂ k := by
    have h := TauCeti.fourierCoeff_of_hasDerivAt (T := 2 * Real.pi) (f := F₂) (g := F₃)
      (fun x ↦ by
        simpa only [F₂, F₃, ContinuousMap.coe_mk, Function.Periodic.lift_coe] using
          ((hu2.differentiable one_ne_zero x).hasDerivAt)) F₃.continuous k
    simpa only [smul_eq_mul, hfac] using h
  have hnorm3 (k : ℤ) : ‖fourierCoeff F₃ k‖ = |(k : ℝ)| ^ 3 * ‖fourierCoeff F₀ k‖ := by
    rw [hF3, hF2, hF1]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    ring
  have hsum0 : Summable fun k : ℤ ↦ ‖fourierCoeff F₀ k‖ ^ 2 := by
    simpa only [weight_zero_left, one_mul, coeff_ofContinuousMap] using
      (hasSum_sq_weight_mul_norm_coeff (ofContinuousMap (2 * Real.pi) F₀)).summable
  have hsum3 : Summable fun k : ℤ ↦ ‖fourierCoeff F₃ k‖ ^ 2 := by
    simpa only [weight_zero_left, one_mul, coeff_ofContinuousMap] using
      (hasSum_sq_weight_mul_norm_coeff (ofContinuousMap (2 * Real.pi) F₃)).summable
  have hmem : Memℓp (fun k : ℤ ↦ weight 3 k • fourierCoeff F₀ k) 2 := by
    refine (memℓp_weight_smul_iff _).2 ?_
    refine ((hsum0.add hsum3).mul_left 32).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hw3 : weight 3 k = (1 + |(k : ℝ)|) ^ 3 := by
      rw [weight_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpoly : (1 + |(k : ℝ)|) ^ 3 ≤ 4 * (1 + |(k : ℝ)| ^ 3) := by
      have ha : 0 ≤ |(k : ℝ)| := abs_nonneg _
      nlinarith [sq_nonneg (|(k : ℝ)| - 1)]
    have h1 : weight 3 k * ‖fourierCoeff F₀ k‖ ≤
        4 * (‖fourierCoeff F₀ k‖ + ‖fourierCoeff F₃ k‖) := by
      rw [hw3, hnorm3]
      nlinarith [norm_nonneg (fourierCoeff F₀ k)]
    have h2 := pow_le_pow_left₀ (mul_nonneg (weight_nonneg 3 k) (norm_nonneg _)) h1 2
    nlinarith [sq_nonneg (‖fourierCoeff F₀ k‖ - ‖fourierCoeff F₃ k‖)]
  let a : CircleSobolev 3 ℂ := ⟨fun k ↦ fourierCoeff F₀ k, hmem⟩
  have hmap : toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 3 by norm_num) a = F₀ :=
    (toContinuousMap_eq_iff (2 * Real.pi) (by norm_num) a F₀).2 fun _ ↦ rfl
  exact ⟨a, fun x ↦ by rw [hmap]; exact hper₀.lift_coe x⟩

private lemma norm_h1_sq_le_two_mul_l2_add_deriv (a : CircleSobolev 3 ℂ) :
    ‖CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num) a‖ ^ 2 ≤
      2 * (‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num) a‖ ^ 2 +
        ‖derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num) a‖ ^ 2) := by
  have hs1 := hasSum_sq_weight_mul_norm_coeff
    (CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num) a)
  have hs0 := hasSum_sq_weight_mul_norm_coeff
    (CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num) a)
  have hsd := hasSum_sq_weight_mul_norm_coeff
    (derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num) a)
  rw [← hs1.tsum_eq, ← ((hs0.add hsd).mul_left 2).tsum_eq]
  refine hs1.summable.tsum_le_tsum (fun k ↦ ?_) ((hs0.add hsd).mul_left 2).summable
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfac : (2 * ↑Real.pi * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (k : ℂ) := by push_cast; field_simp [hpi]
  simp only [coeff_inclusion, coeff_derivative, smul_eq_mul, hfac, weight_zero_left, one_mul,
    weight_def 1, Real.rpow_one, norm_mul, Complex.norm_I, Complex.norm_intCast]
  nlinarith [sq_nonneg (‖a.coeff k‖ - |(k : ℝ)| * ‖a.coeff k‖)]

private lemma semiclassicalEnergy1D_eq_add {ε lam : ℝ} {u : ℝ → ℝ → ℂ} {t : ℝ}
    (hc : Continuous (u t)) (hdc : Continuous (deriv (u t))) :
    semiclassicalEnergy1D ε lam u t =
      (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (u t) x‖ ^ 2) +
      (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖u t x‖ ^ 4) := by
  have hc1 : Continuous fun x : ℝ ↦ (ε ^ 2 / 2) * ‖deriv (u t) x‖ ^ 2 :=
    continuous_const.mul (hdc.norm.pow 2)
  have hc2 : Continuous fun x : ℝ ↦ (lam * ε / 2) * ‖u t x‖ ^ 4 :=
    continuous_const.mul (hc.norm.pow 4)
  rw [semiclassicalEnergy1D_def,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- A priori kinetic energy bound from $L^2$ mass and Hamiltonian energy conservation, valid for
all $\varepsilon \ne 0$ and both defocusing ($\lambda \ge 0$) and focusing ($\lambda < 0$) signs. -/
private lemma kinetic_le_of_mass_energy_conservation {ε lam M₀ K₀ P₀ : ℝ} (hε : ε ≠ 0)
    (hP₀ : 0 ≤ P₀) {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f)
    (hmass : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2 = M₀)
    (henergy : (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2) +
        (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 4) =
      (ε ^ 2 / 2) * K₀ + (lam * ε / 2) * P₀) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2 ≤
      2 * (K₀ + (|lam| / |ε|) * P₀ + (|lam| / |ε|) * M₀ ^ 2 / (2 * Real.pi)) +
        2 * ((2 * |lam| / |ε|) * M₀ * Real.sqrt M₀) ^ 2 := by
  set Kt := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2
  set Pt := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 4
  have hKt : 0 ≤ Kt := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hPt : 0 ≤ Pt := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity
  have hL4 : Pt ≤ ((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt Kt) * M₀ := by
    simpa only [hmass] using periodic_integral_norm_pow_four_le hper hf
  have hεabs : 0 < |ε| := abs_pos.mpr hε
  have h1 : (ε ^ 2 / 2) * Kt ≤ (ε ^ 2 / 2) * K₀ + (|lam| * |ε| / 2) * P₀ +
      (|lam| * |ε| / 2) * Pt := by
    have hlam1 : (lam * ε / 2) * P₀ ≤ (|lam| * |ε| / 2) * P₀ := by
      have hle := le_abs_self ((lam * ε / 2) * P₀)
      rwa [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hP₀] at hle
    have hlam2 : -((lam * ε / 2) * Pt) ≤ (|lam| * |ε| / 2) * Pt := by
      have hle := neg_le_abs ((lam * ε / 2) * Pt)
      rwa [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hPt] at hle
    linarith
  have h2 : (ε ^ 2 / 2) * Kt ≤ (ε ^ 2 / 2) * K₀ + (|lam| * |ε| / 2) * P₀ +
      (|lam| * |ε| / 2) * (((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt Kt) * M₀) :=
    h1.trans (by gcongr)
  set C₁ := K₀ + (|lam| / |ε|) * P₀ + (|lam| / |ε|) * M₀ ^ 2 / (2 * Real.pi)
  set C₂ := (2 * |lam| / |ε|) * M₀ * Real.sqrt M₀
  have hquad : Kt ≤ C₁ + C₂ * Real.sqrt Kt := by
    have hmul := (le_div_iff₀' (show 0 < ε ^ 2 / 2 by positivity)).2 h2
    have hrhs : ((ε ^ 2 / 2) * K₀ + (|lam| * |ε| / 2) * P₀ +
        (|lam| * |ε| / 2) * (((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt Kt) * M₀)) /
        (ε ^ 2 / 2) = C₁ + C₂ * Real.sqrt Kt := by
      simp only [C₁, C₂, ← sq_abs ε]; field_simp [hεabs.ne']; ring
    rwa [hrhs] at hmul
  nlinarith [sq_nonneg (C₂ - Real.sqrt Kt / 2), Real.sq_sqrt hKt]

private lemma exists_global_circleSobolev_mild {ε : ℝ} (hε : ε ≠ 0) (lam : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (u₀ : CircleSobolev 3 ℂ) :
    ∃ u : C(Set.Icc 0 T, CircleSobolev 3 ℂ), u = circleDuhamel ε lam 0 T hT u₀ u := by
  let f₀ : ℝ → ℂ := fun x ↦
    toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 3 by norm_num) u₀
      (x : AddCircle (2 * Real.pi))
  let M₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f₀ x‖ ^ 2
  let K₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f₀ x‖ ^ 2
  let P₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f₀ x‖ ^ 4
  have hM₀ : 0 ≤ M₀ := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hK₀ : 0 ≤ K₀ := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hP₀ : 0 ≤ P₀ := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity
  let K_max : ℝ := 2 * (K₀ + (|lam| / |ε|) * P₀ + (|lam| / |ε|) * M₀ ^ 2 / (2 * Real.pi)) +
    2 * ((2 * |lam| / |ε|) * M₀ * Real.sqrt M₀) ^ 2
  have hK_max : 0 ≤ K_max := by positivity
  let M₁ : ℝ := Real.sqrt ((M₀ + K_max) / Real.pi)
  let R_max : ℝ := ‖u₀‖ *
    Real.exp (|lam| * tameConst 3 * (mulConst 1 + 2 * tameConst 3) * M₁ ^ 2 * T)
  let δ : ℝ := localMildTime lam 3 R_max
  have hδ_pos : 0 < δ := localMildTime_pos lam 3 R_max
  have h_apriori : ∀ {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (_ : T₁ ≤ T)
      (u : C(Set.Icc 0 T₁, CircleSobolev 3 ℂ)),
      u = circleDuhamel ε lam 0 T₁ hT₁ u₀ u →
      ∀ t : Set.Icc 0 T₁, ‖u t‖ ≤ R_max := by
    intro T₁ hT₁ hT₁T u hu
    obtain ⟨hpde, huFull_eq, hmass, henergy⟩ :=
      isPeriodicSemiclassicalNLS1D_and_conserved_of_duhamel hT₁ hu
    let uFull : ℝ → CircleSobolev 3 ℂ := fun t ↦ circleSchrodinger ε t
      (u₀ - (Complex.I * (lam : ℂ)) • ∫ τ in (0 : ℝ)..t,
        circleSchrodinger ε (-τ) (circleCubic (u (Set.projIcc 0 T₁ hT₁ τ))))
    let b : ℝ → ℝ → ℂ := fun t x ↦
      toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 3 by norm_num) (uFull t)
        (x : AddCircle (2 * Real.pi))
    have hb0 : b 0 = f₀ := funext fun x ↦ by simp [b, uFull, f₀]
    have hH1 : ∀ t : Set.Icc 0 T₁,
        ‖CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num) (u t)‖ ≤ M₁ := fun t ↦ by
      have ht_eq : uFull t.1 = u t := huFull_eq t.1 t.2
      have hbt_C1 : ContDiff ℝ 1 (b t.1) := (hpde.2.2.1 t.1 t.2).of_le (by norm_num)
      have hb0_C1 : ContDiff ℝ 1 (b 0) := (hpde.2.2.1 0 ⟨le_rfl, hT₁⟩).of_le (by norm_num)
      have hm_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t.1 x‖ ^ 2 = M₀ := by
        have hm := hmass t.1 t.2
        change semiclassicalMass1D b t.1 = semiclassicalMass1D b 0 at hm
        rw [semiclassicalMass1D_def, semiclassicalMass1D_def, hb0] at hm
        exact hm
      have hE_eq : (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t.1) x‖ ^ 2) +
            (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t.1 x‖ ^ 4) =
          (ε ^ 2 / 2) * K₀ + (lam * ε / 2) * P₀ := by
        have hEq := henergy t.1 t.2
        change semiclassicalEnergy1D ε lam b t.1 = semiclassicalEnergy1D ε lam b 0 at hEq
        rw [semiclassicalEnergy1D_eq_add hbt_C1.continuous (hbt_C1.continuous_deriv le_rfl),
          semiclassicalEnergy1D_eq_add hb0_C1.continuous (hb0_C1.continuous_deriv le_rfl),
          hb0] at hEq
        exact hEq
      have hKt_le : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t.1) x‖ ^ 2 ≤ K_max :=
        kinetic_le_of_mass_energy_conservation hε hP₀ (hpde.2.1 t.1 t.2) hbt_C1 hm_eq hE_eq
      have hl2 : (2 * Real.pi) *
          ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num) (u t)‖ ^ 2 = M₀ := by
        calc (2 * Real.pi) *
              ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num) (u t)‖ ^ 2
            = (2 * Real.pi) *
                ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 3 by norm_num) (uFull t.1)‖ ^ 2 :=
              congrArg (fun z : CircleSobolev 0 ℂ ↦ (2 * Real.pi) * ‖z‖ ^ 2)
                (by ext k; simp [ht_eq])
          _ = ∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t.1 x‖ ^ 2 :=
              (integral_twoPi_norm_sq_toContinuousMap (show (1 / 2 : ℝ) < 3 by norm_num)
                (uFull t.1)).symm
          _ = M₀ := hm_eq
      have hder_eq : (2 * Real.pi) *
          ‖derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num) (u t)‖ ^ 2 ≤ K_max := by
        let D₁ := derivative (E := ℂ) (s := 2) (t := 3) (2 * Real.pi) (by norm_num)
        have hdx (x : ℝ) : deriv (b t.1) x =
            toContinuousMap (2 * Real.pi) (by norm_num) (D₁ (uFull t.1))
              (x : AddCircle (2 * Real.pi)) :=
          (hasDerivAt_toContinuousMap (2 * Real.pi) (by norm_num) (by norm_num) (uFull t.1) x).deriv
        calc (2 * Real.pi) *
              ‖derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 3 by norm_num) (u t)‖ ^ 2
            = (2 * Real.pi) *
                ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) (D₁ (uFull t.1))‖ ^ 2 :=
              congrArg (fun z : CircleSobolev 0 ℂ ↦ (2 * Real.pi) * ‖z‖ ^ 2)
                (by ext k; simp [D₁, ht_eq])
          _ = ∫ x in (0 : ℝ)..(2 * Real.pi),
                ‖toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num)
                  (D₁ (uFull t.1)) (x : AddCircle (2 * Real.pi))‖ ^ 2 :=
              (integral_twoPi_norm_sq_toContinuousMap (show (1 / 2 : ℝ) < 2 by norm_num)
                (D₁ (uFull t.1))).symm
          _ = ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t.1) x‖ ^ 2 := by
              simp only [← hdx]
          _ ≤ K_max := hKt_le
      have hsq : ‖CircleSobolev.inclusion (show (1 : ℝ) ≤ 3 by norm_num) (u t)‖ ^ 2 ≤
          (M₀ + K_max) / Real.pi := by
        have h1 := norm_h1_sq_le_two_mul_l2_add_deriv (u t)
        have hpi : 0 < Real.pi := Real.pi_pos
        rw [le_div_iff₀ hpi]; nlinarith
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    intro t
    have hgr := norm_h3_le_exp_of_duhamel hT₁ hu hH1 t
    refine hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    have hc : 0 ≤ |lam| * tameConst 3 * (mulConst 1 + 2 * tameConst 3) * M₁ ^ 2 := by
      have := tameConst_nonneg 3
      have : 0 ≤ mulConst 1 := zero_le_one.trans one_le_mulConst
      positivity
    exact mul_le_mul_of_nonneg_left (t.2.2.trans hT₁T) hc
  have hstep : ∀ n : ℕ, ∃ u : C(Set.Icc 0 (min T ((n : ℝ) * δ)), CircleSobolev 3 ℂ),
      u = circleDuhamel ε lam 0 (min T ((n : ℝ) * δ)) (le_min hT (by positivity)) u₀ u := by
    intro n
    induction n with
    | zero =>
      have hm : min T ((0 : ℕ) * δ) = 0 := by simp [hT]
      refine exists_local_circleSobolev_mild ε lam 0 (min T ((0 : ℕ) * δ))
        (le_min hT (by positivity)) u₀ ?_
      rw [hm, sub_zero]; exact (localMildTime_pos lam 3 ‖u₀‖).le
    | succ n ih =>
      let t₁ : ℝ := min T ((n : ℝ) * δ)
      let t₂ : ℝ := min T (((n + 1 : ℕ) : ℝ) * δ)
      obtain ⟨u₁, hu₁⟩ := ih
      have ht₁ : 0 ≤ t₁ := le_min hT (by positivity)
      have ht₁₂ : t₁ ≤ t₂ := min_le_min_left T (by push_cast; nlinarith)
      have hnorm : ‖u₁ ⟨t₁, ht₁, le_rfl⟩‖ ≤ R_max :=
        h_apriori ht₁ (min_le_left _ _) u₁ hu₁ ⟨t₁, ht₁, le_rfl⟩
      have hdt : t₂ - t₁ ≤ localMildTime lam 3 ‖u₁ ⟨t₁, ht₁, le_rfl⟩‖ := by
        have hle_δ : t₂ - t₁ ≤ δ := by
          simp only [t₁, t₂]
          rcases le_total T ((n : ℝ) * δ) with h1 | h1
          · have h2 : T ≤ ((n + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
            rw [min_eq_left h1, min_eq_left h2, sub_self]; exact hδ_pos.le
          · rw [min_eq_right h1]
            have h2 : min T (((n + 1 : ℕ) : ℝ) * δ) ≤ ((n + 1 : ℕ) : ℝ) * δ := min_le_right _ _
            push_cast at h2 ⊢; linarith
        exact hle_δ.trans (localMildTime_le_of_le lam 3 (norm_nonneg _) hnorm)
      obtain ⟨u₂, hu₂⟩ :=
        exists_local_circleSobolev_mild ε lam t₁ t₂ ht₁₂ (u₁ ⟨t₁, ht₁, le_rfl⟩) hdt
      exact exists_glue_circleDuhamel ht₁ ht₁₂ hu₁ hu₂
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hTn : T ≤ (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hn |>.le
  have hmin : min T ((n : ℝ) * δ) = T := min_eq_left hTn
  have hcast : ∀ {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂), t₁ = t₂ →
      (∃ u : C(Set.Icc 0 t₁, CircleSobolev 3 ℂ), u = circleDuhamel ε lam 0 t₁ ht₁ u₀ u) →
      ∃ u : C(Set.Icc 0 t₂, CircleSobolev 3 ℂ), u = circleDuhamel ε lam 0 t₂ ht₂ u₀ u := by
    rintro t₁ _ ht₁ _ rfl h; exact h
  exact hcast (le_min hT (by positivity)) hT hmin (hstep n)

end GlobalExistence

/-! ### Part 4: Global well-posedness and $\varepsilon$-uniform sup-norm bounds -/

section MainTheorems

/-- **Global classical well-posedness for the 1D periodic semiclassical cubic NLS**: for every
$\varepsilon \ne 0$, $\lambda \in \mathbb{R}$, $T \ge 0$, and $2\pi$-periodic $C^3$ initial datum
$u_0$, there exists a unique classical solution of `IsPeriodicSemiclassicalNLS1D ε lam T` with
initial value $u(0, x) = u_0(x)$, and it conserves both $L^2$ mass and Hamiltonian energy on
$[0, T]$. -/
theorem exists_unique_periodicCubicNLS1D {ε : ℝ} (hε : ε ≠ 0) (lam : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {u₀ : ℝ → ℂ} (hper₀ : Function.Periodic u₀ (2 * Real.pi)) (hu₀ : ContDiff ℝ 3 u₀) :
    ∃ u : ℝ → ℝ → ℂ,
      IsPeriodicSemiclassicalNLS1D ε lam T u ∧
      (∀ x : ℝ, u 0 x = u₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, semiclassicalMass1D u t = semiclassicalMass1D u 0) ∧
      (∀ t ∈ Set.Icc 0 T, semiclassicalEnergy1D ε lam u t = semiclassicalEnergy1D ε lam u 0) ∧
      (∀ v : ℝ → ℝ → ℂ, IsPeriodicSemiclassicalNLS1D ε lam T v → (∀ x : ℝ, v 0 x = u₀ x) →
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, v t x = u t x) := by
  obtain ⟨a₀, ha₀⟩ := exists_circleSobolev3_of_periodic_contDiff hper₀ hu₀
  obtain ⟨uMild, huMild⟩ := exists_global_circleSobolev_mild hε lam hT a₀
  obtain ⟨hpde, _, hmass, henergy⟩ :=
    isPeriodicSemiclassicalNLS1D_and_conserved_of_duhamel hT huMild
  refine ⟨_, hpde, fun x ↦ ?_, hmass, henergy, fun v hv hv0 ↦
    hv.eq_of_init_eq hpde fun x ↦ by rw [hv0 x]; simp [ha₀ x]⟩
  simp [ha₀ x]

/-- **Global classical well-posedness for WKB-modulated initial data**: for every
$\varepsilon \ne 0$, $\lambda \in \mathbb{R}$, $T \ge 0$, quantized wavenumber
$\kappa = K \varepsilon$ ($K \in \mathbb{Z}$), and $2\pi$-periodic $C^3$ envelope $a_0$, there
exists a unique classical solution of `IsPeriodicSemiclassicalNLS1D ε lam T` with initial datum
$u(0, x) = a_0(x) e^{i \kappa x / \varepsilon}$, conserving $L^2$ mass as well as both the
laboratory-frame and moving-frame Hamiltonian energies on $[0, T]$. -/
theorem exists_unique_periodicSemiclassicalNLS1D_modulated {ε : ℝ} (hε : ε ≠ 0) (lam : ℝ)
    {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} {K : ℤ} (hκ : κ = (K : ℝ) * ε)
    {a₀ : ℝ → ℂ} (hper₀ : Function.Periodic a₀ (2 * Real.pi)) (ha₀ : ContDiff ℝ 3 a₀) :
    ∃ u : ℝ → ℝ → ℂ,
      IsPeriodicSemiclassicalNLS1D ε lam T u ∧
      (∀ x : ℝ, u 0 x = a₀ x * carrierWave1D κ ε 0 x) ∧
      (∀ t ∈ Set.Icc 0 T, semiclassicalMass1D u t = semiclassicalMass1D u 0) ∧
      (∀ t ∈ Set.Icc 0 T, semiclassicalEnergy1D ε lam u t = semiclassicalEnergy1D ε lam u 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        semiclassicalEnergy1D ε lam (toMovingFrame κ ε u) t =
          semiclassicalEnergy1D ε lam (toMovingFrame κ ε u) 0) ∧
      (∀ v : ℝ → ℝ → ℂ, IsPeriodicSemiclassicalNLS1D ε lam T v →
        (∀ x : ℝ, v 0 x = a₀ x * carrierWave1D κ ε 0 x) →
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, v t x = u t x) := by
  obtain ⟨b, hb, hb0, _, hbE, _⟩ := exists_unique_periodicCubicNLS1D hε lam hT hper₀ ha₀
  let u : ℝ → ℝ → ℂ := fromMovingFrame κ ε b
  have hu : IsPeriodicSemiclassicalNLS1D ε lam T u := hb.fromMovingFrame hκ hε
  have hu0 : ∀ x : ℝ, u 0 x = a₀ x * carrierWave1D κ ε 0 x := fun x ↦ by
    simp [u, fromMovingFrame_def, hb0 x]
  have hto : toMovingFrame κ ε u = b := funext fun t ↦ funext fun x ↦
    toMovingFrame_fromMovingFrame κ ε b t x
  have hper_init : Function.Periodic (fun x ↦ a₀ x * carrierWave1D κ ε 0 x) (2 * Real.pi) :=
    hper₀.mul (periodic_carrierWave1D hκ hε 0)
  have hC3_init : ContDiff ℝ 3 (fun x ↦ a₀ x * carrierWave1D κ ε 0 x) := by
    refine ha₀.mul ?_
    have hcar : carrierWave1D κ ε 0 = fun x ↦
        Complex.exp (Complex.I * (((κ * x) / ε : ℝ) : ℂ)) :=
      funext fun x ↦ by simp [carrierWave1D_def]
    rw [hcar]
    exact Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul contDiff_id).div_const ε)))
  obtain ⟨u', hu', hu'0, _, hu'E, _⟩ :=
    exists_unique_periodicCubicNLS1D hε lam hT hper_init hC3_init
  have hu_eq_u' : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u t x = u' t x :=
    hu.eq_of_init_eq hu' fun x ↦ by rw [hu0 x, hu'0 x]
  have huE : ∀ t ∈ Set.Icc 0 T,
      semiclassicalEnergy1D ε lam u t = semiclassicalEnergy1D ε lam u 0 := fun t ht ↦ by
    have hfun : u t = u' t := funext (hu_eq_u' t ht)
    have hfun0 : u 0 = u' 0 := funext (hu_eq_u' 0 ⟨le_rfl, hT⟩)
    simp only [semiclassicalEnergy1D_def, hfun, hfun0]
    exact hu'E t ht
  exact ⟨u, hu, hu0, hu.semiclassicalMass1D_eq, huE, by simpa [hto] using hbE,
    fun v hv hv0 ↦ hv.eq_of_init_eq hu fun x ↦ by rw [hv0 x, hu0 x]⟩

/-- **$\varepsilon$-uniform sup-norm a priori bound for $\varepsilon \ge \varepsilon_0 > 0$**:
for any $\lambda \in \mathbb{R}$, $\varepsilon_0 > 0$, $T \in \mathbb{R}$, and $C^1$ initial datum
$u_0$, there is a constant $B \ge 0$ depending only on $(\lambda, \varepsilon_0, u_0)$ such that
every classical solution of `IsPeriodicSemiclassicalNLS1D ε lam T` with
$\varepsilon \ge \varepsilon_0$, initial datum $u_0$, and conserved Hamiltonian energy satisfies
$\|u(t, x)\| \le B$ on $[0, T] \times \mathbb{R}$. -/
theorem exists_uniform_sup_bound_periodicCubicNLS1D_ge (lam : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (T : ℝ) {u₀ : ℝ → ℂ} (hu₀ : ContDiff ℝ 1 u₀) :
    ∃ B ≥ 0, ∀ ε : ℝ, ε₀ ≤ ε → ∀ u : ℝ → ℝ → ℂ,
      IsPeriodicSemiclassicalNLS1D ε lam T u →
      (∀ x : ℝ, u 0 x = u₀ x) →
      (∀ t ∈ Set.Icc 0 T, semiclassicalEnergy1D ε lam u t = semiclassicalEnergy1D ε lam u 0) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, ‖u t x‖ ≤ B := by
  let M₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖u₀ x‖ ^ 2
  let K₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv u₀ x‖ ^ 2
  let P₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖u₀ x‖ ^ 4
  have hM₀ : 0 ≤ M₀ := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hP₀ : 0 ≤ P₀ := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity
  let K_max : ℝ := 2 * (K₀ + (|lam| / ε₀) * P₀ + (|lam| / ε₀) * M₀ ^ 2 / (2 * Real.pi)) +
    2 * ((2 * |lam| / ε₀) * M₀ * Real.sqrt M₀) ^ 2
  let B : ℝ := Real.sqrt ((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt K_max)
  refine ⟨B, Real.sqrt_nonneg _, fun ε hε u hu hu0 hE t ht x ↦ ?_⟩
  have hε_pos : 0 < ε := hε₀.trans_le hε
  have hbt_C1 : ContDiff ℝ 1 (u t) := (hu.2.2.1 t ht).of_le (by norm_num)
  have hm_eq : ∫ y in (0 : ℝ)..(2 * Real.pi), ‖u t y‖ ^ 2 = M₀ := by
    have hm := hu.semiclassicalMass1D_eq t ht
    simpa only [semiclassicalMass1D_def, hu0] using hm
  have hE_eq : (ε ^ 2 / 2) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖deriv (u t) y‖ ^ 2) +
        (lam * ε / 2) * (∫ y in (0 : ℝ)..(2 * Real.pi), ‖u t y‖ ^ 4) =
      (ε ^ 2 / 2) * K₀ + (lam * ε / 2) * P₀ := by
    have hEq := hE t ht
    rw [semiclassicalEnergy1D_eq_add hbt_C1.continuous (hbt_C1.continuous_deriv le_rfl),
      semiclassicalEnergy1D_eq_add (by simpa [show u 0 = u₀ from funext hu0] using hu₀.continuous)
        (by simpa [show u 0 = u₀ from funext hu0] using hu₀.continuous_deriv le_rfl)] at hEq
    simpa only [show u 0 = u₀ from funext hu0] using hEq
  have hKt_le_eps := kinetic_le_of_mass_energy_conservation hε_pos.ne' hP₀ (hu.2.1 t ht) hbt_C1
    hm_eq hE_eq
  have hinv_le : |lam| / |ε| ≤ |lam| / ε₀ := by
    rw [abs_of_pos hε_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hε₀ hε
  have hKt_le : ∫ y in (0 : ℝ)..(2 * Real.pi), ‖deriv (u t) y‖ ^ 2 ≤ K_max := by
    refine hKt_le_eps.trans ?_
    simp only [K_max]
    have h1 : (|lam| / |ε|) * P₀ ≤ (|lam| / ε₀) * P₀ :=
      mul_le_mul_of_nonneg_right hinv_le hP₀
    have h2 : (|lam| / |ε|) * M₀ ^ 2 / (2 * Real.pi) ≤ (|lam| / ε₀) * M₀ ^ 2 / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _))
        Real.two_pi_pos.le
    have h3 : (2 * |lam| / |ε|) * M₀ * Real.sqrt M₀ ≤ (2 * |lam| / ε₀) * M₀ * Real.sqrt M₀ := by
      have h2inv : 2 * |lam| / |ε| ≤ 2 * |lam| / ε₀ := by
        rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hinv_le zero_le_two
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2inv hM₀) (Real.sqrt_nonneg _)
    have h4 : 0 ≤ (2 * |lam| / |ε|) * M₀ * Real.sqrt M₀ := by positivity
    nlinarith
  have hgn := periodic_norm_sq_le_gagliardoNirenberg (hu.2.1 t ht) hbt_C1 x
  rw [hm_eq] at hgn
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (hgn.trans (by gcongr)))

end MainTheorems

/-! ### Part 5: Nontrivial solution witnesses -/

section Witnesses

/-- **Nontrivial plane-wave uniqueness witness**: any solution of `IsPeriodicSemiclassicalNLS1D`
matching the plane-wave initial profile $A e^{i k x}$ at $t = 0$ coincides identically with the
exact plane wave `semiclassicalPlaneWave ε lam (fun _ ↦ k) A` on $[0, T] \times \mathbb{R}$. -/
theorem periodicCubicNLS1D_planeWave_uniqueness_witness {ε : ℝ} (hε : ε ≠ 0) (lam : ℝ)
    {T : ℝ} (k : ℤ) (A : ℂ) {u : ℝ → ℝ → ℂ} (hu : IsPeriodicSemiclassicalNLS1D ε lam T u)
    (hu0 : ∀ x : ℝ, u 0 x = A * Complex.exp (Complex.I * ((k : ℝ) * x : ℂ))) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u t x = semiclassicalPlaneWave ε lam (fun _ : Fin 1 ↦ k) A t (fun _ ↦ x) :=
  hu.eq_of_init_eq (isPeriodicSemiclassicalNLS1D_planeWave hε lam T k A) fun x ↦ by
    rw [hu0 x]; simp [semiclassicalPlaneWave_def]

/-- **Nontrivial non-constant-modulus modulated witness**: for the real cosine envelope
$a_0(x) = \cos x$ (whose modulus $|\cos x|$ is genuinely non-constant), there exists a global
classical modulated solution of `IsPeriodicSemiclassicalNLS1D ε lam T` with strictly positive
conserved $L^2$ mass on $[0, T]$. -/
theorem exists_periodicSemiclassicalNLS1D_modulated_cos_witness {ε : ℝ} (hε : ε ≠ 0) (lam : ℝ)
    {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} {K : ℤ} (hκ : κ = (K : ℝ) * ε) :
    ∃ u : ℝ → ℝ → ℂ,
      IsPeriodicSemiclassicalNLS1D ε lam T u ∧
      (∀ x : ℝ, u 0 x = ((Real.cos x : ℝ) : ℂ) * carrierWave1D κ ε 0 x) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < semiclassicalMass1D u t) := by
  let a₀ : ℝ → ℂ := fun x ↦ ((Real.cos x : ℝ) : ℂ)
  have hper₀ : Function.Periodic a₀ (2 * Real.pi) := fun x ↦ by
    simp only [a₀, Real.cos_add_two_pi]
  have ha₀ : ContDiff ℝ 3 a₀ := Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  obtain ⟨u, hu, hu0, hmass, _, _, _⟩ :=
    exists_unique_periodicSemiclassicalNLS1D_modulated hε lam hT hκ hper₀ ha₀
  refine ⟨u, hu, hu0, fun t ht ↦ ?_⟩
  rw [hmass t ht, semiclassicalMass1D_def]
  have hnorm0 (x : ℝ) : ‖u 0 x‖ ^ 2 = Real.cos x ^ 2 := by
    rw [hu0 x, norm_mul, norm_carrierWave1D, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm0]
  have hpos : 0 < ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 := by
    have hcont : Continuous fun x : ℝ ↦ Real.cos x ^ 2 := Real.continuous_cos.pow 2
    have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ Real.cos x ^ 2 := fun _ _ ↦ sq_nonneg _
    by_contra hle
    push Not at hle
    have hzero : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖((Real.cos x : ℝ) : ℂ)‖ ^ 2 = 0 := by
      have heq : (fun x : ℝ ↦ ‖((Real.cos x : ℝ) : ℂ)‖ ^ 2) = fun x ↦ Real.cos x ^ 2 :=
        funext fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact le_antisymm hle (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun x _ ↦
        sq_nonneg _)
    have hc0 := eq_zero_on_Icc_of_integral_norm_sq_eq_zero
      (Complex.ofRealCLM.continuous.comp Real.continuous_cos) hzero 0 ⟨le_rfl, Real.two_pi_pos.le⟩
    simp at hc0
  exact hpos

end Witnesses

end TauCeti.PDE
