module

public import PaperLib.NumberTheory.JensenPolynomial.SaddlePointXi
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Saddle-Point Window Localization and Phase Taylor Expansion for $F(x)$

This module localizes Riemann's theta moment integral
$$F(x) = \int_1^\infty (\log t)^x\,t^{-3/4}\,\psi(t)\,dt$$
to the saddle-point neighborhood $t = e^{L(x)}(1 + u)$ ($|u| \le x^{-2/5}$, where
$L(x) = \mathrm{riemannThetaSaddleL}(x)$) and proves all-orders polynomial Taylor bounds for the
shifted logarithmic saddle phase `saddlePhaseFun` and its truncated exponential polynomial.

## Main Definitions

* `riemannThetaLeadMoment`: the single-exponential moment integral
  $F_1(x) = \int_1^\infty (\log t)^x\,t^{-3/4}\,e^{-\pi t}\,dt$.
* `saddlePhaseFun`: the normalized logarithmic saddle phase around $t = e^{L(x)}$.

## Main Results

* `riemannThetaLeadIntegrand_mono_antitone`: unimodality and global peak bound of
  `riemannThetaLeadIntegrand x` at $e^{L(x)}$.
* `isBigO_riemannThetaMoment_sub_leadMoment`: super-polynomial exponential smallness of
  $(F(x) - F_1(x)) / \mathrm{riemannThetaPrefactor}(x)$.
* `exists_abs_saddlePhaseFun_sub_le`: uniform Taylor approximation of `saddlePhaseFun` to arbitrary
  order $D \ge 3$ on $|u| \le 1 / 4$.
* `isBigO_leadMoment_sub_saddleWindow`: localization of $F_1(x)$ to $|u| \le x^{-2/5}$ up to
  $O(x^{-(N + 1)})$ for every $N \in \mathbb{N}$.
* `exists_truncExpPoly_saddlePhasePolyR_coeff_bound`: polynomial growth bound in
  $x^{\lfloor i / 3 \rfloor}$
  for the coefficients of `truncExpPoly J (saddlePhasePolyR D x ε)`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Polynomial

/-! ### 1. Subleading Jacobi Theta Tail and Global Saddle-Peak Monotonicity -/

private lemma riemannPsi_sub_exp_bounds {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ Real.riemannPsi t - Real.exp (-Real.pi * t) ∧
      Real.riemannPsi t - Real.exp (-Real.pi * t) ≤ 2 * Real.exp (-4 * Real.pi * t) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hsum := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_riemannPsi ht_pos)
  rw [Finset.sum_range_one] at hsum
  simp only [Nat.zero_add, Nat.cast_one, one_pow, mul_one] at hsum
  have hnn : 0 ≤ Real.riemannPsi t - Real.exp (-Real.pi * t) :=
    hsum.nonneg fun m ↦ (Real.exp_pos _).le
  have hgeom : HasSum (fun m : ℕ ↦ Real.exp (-4 * Real.pi * t) * (Real.exp (-1)) ^ m)
      (Real.exp (-4 * Real.pi * t) * (1 - Real.exp (-1))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hle : Real.riemannPsi t - Real.exp (-Real.pi * t) ≤
      Real.exp (-4 * Real.pi * t) * (1 - Real.exp (-1))⁻¹ := by
    refine hasSum_le (fun m ↦ ?_) hsum hgeom
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (4 : ℝ) + m ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hpit : 1 ≤ Real.pi * t := by nlinarith
    calc
      -Real.pi * ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * t
        = -(((m + 1 + 1 : ℕ) : ℝ) ^ 2 * (Real.pi * t)) := by ring
      _ ≤ -((4 + (m : ℝ)) * (Real.pi * t)) := by nlinarith
      _ = -4 * Real.pi * t - (m : ℝ) * (Real.pi * t) := by ring
      _ ≤ -4 * Real.pi * t - (m : ℝ) * 1 := by nlinarith
      _ = -4 * Real.pi * t + ↑m * -1 := by ring
  refine ⟨hnn, hle.trans ?_⟩
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith [Real.exp_pos (-4 * Real.pi * t)]

/-- Single-exponential leading theta moment
$$F_1(x) := \int_1^\infty (\log t)^x\,t^{-3/4}\,e^{-\pi t}\,dt.$$ -/
noncomputable def riemannThetaLeadMoment (x : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), riemannThetaLeadIntegrand x t

/-- Definitional formula for `riemannThetaLeadMoment`. -/
theorem riemannThetaLeadMoment_def (x : ℝ) :
    riemannThetaLeadMoment x = ∫ t in Ioi (1 : ℝ), riemannThetaLeadIntegrand x t :=
  rfl

/-- Integrability of `riemannThetaLeadIntegrand x` on `(1, ∞)` for `x ≥ 0`. -/
theorem integrableOn_riemannThetaLeadIntegrand {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (riemannThetaLeadIntegrand x) (Ioi (1 : ℝ)) := by
  have hmaj : IntegrableOn
      (fun t : ℝ ↦ (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t) (Ioi (1 : ℝ)) := by
    simpa using integrableOn_riemannThetaMoment_exp hx 0
  have hcont : ContinuousOn (riemannThetaLeadIntegrand x) (Ioi (1 : ℝ)) := by
    rw [show riemannThetaLeadIntegrand x =
      fun t : ℝ ↦ (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.exp (-Real.pi * t) from
      funext (riemannThetaLeadIntegrand_def x)]
    have hln_c : ContinuousOn Real.log (Ioi (1 : ℝ)) :=
      Real.continuousOn_log.mono fun t (ht : 1 < t) ↦ (zero_lt_one.trans ht).ne'
    have h1 : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ x) (Ioi (1 : ℝ)) :=
      hln_c.rpow_const fun t (ht : 1 < t) ↦ Or.inl (Real.log_pos ht).ne'
    have h2 : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 4 : ℝ))) (Ioi (1 : ℝ)) :=
      continuousOn_id.rpow_const fun t (ht : 1 < t) ↦ Or.inl (zero_lt_one.trans ht).ne'
    exact (h1.mul h2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hpsi := (riemannPsi_sub_exp_bounds ht.le).1
  rw [riemannThetaLeadIntegrand_def, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma hasDerivAt_log_leadIntegrand {x t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ x * Real.log (Real.log u) - 3 / 4 * Real.log u - Real.pi * u)
      ((x - riemannThetaSaddleMap (Real.log t)) / (t * Real.log t)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hln : 0 < Real.log t := Real.log_pos ht
  have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have hd2 : HasDerivAt (fun u ↦ Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
    (Real.hasDerivAt_log hln.ne').comp t hd1
  have hd := ((hd2.const_mul x).sub (hd1.const_mul (3 / 4 : ℝ))).sub
    ((hasDerivAt_id t).const_mul Real.pi)
  refine hd.congr_deriv ?_
  rw [riemannThetaSaddleMap_def, Real.exp_log ht0]
  have ht_ne : t ≠ 0 := ht0.ne'
  have hln_ne : Real.log t ≠ 0 := hln.ne'
  field_simp [ht_ne, hln_ne]
  ring

private lemma riemannThetaLeadIntegrand_eq_exp_log {x t : ℝ} (ht : 1 < t) :
    riemannThetaLeadIntegrand x t =
      Real.exp (x * Real.log (Real.log t) - 3 / 4 * Real.log t - Real.pi * t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hln : 0 < Real.log t := Real.log_pos ht
  rw [riemannThetaLeadIntegrand_def, Real.rpow_def_of_pos hln, Real.rpow_def_of_pos ht0,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Monotonicity of `riemannThetaLeadIntegrand x` on `(1, exp (riemannThetaSaddleL x)]` and
antitonicity on `[exp (riemannThetaSaddleL x), ∞)`, yielding the global peak bound. -/
theorem riemannThetaLeadIntegrand_mono_antitone {x : ℝ} (hx : 0 < x) :
    let a := Real.exp (riemannThetaSaddleL x)
    MonotoneOn (riemannThetaLeadIntegrand x) (Ioc 1 a) ∧
      AntitoneOn (riemannThetaLeadIntegrand x) (Ici a) ∧
      (∀ t : ℝ, 1 < t → riemannThetaLeadIntegrand x t ≤ riemannThetaLeadIntegrand x a) := by
  intro a
  set L : ℝ := riemannThetaSaddleL x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have ha_gt1 : 1 < a := Real.one_lt_exp_iff.mpr hL
  let g : ℝ → ℝ := fun u ↦ x * Real.log (Real.log u) - 3 / 4 * Real.log u - Real.pi * u
  have hg_cont : ContinuousOn g (Ioi 1) := by
    have hln_cont : ContinuousOn Real.log (Ioi (1 : ℝ)) :=
      Real.continuousOn_log.mono fun u (hu : 1 < u) ↦ (zero_lt_one.trans hu).ne'
    exact ((continuousOn_const.mul
      (Real.continuousOn_log.comp hln_cont fun u (hu : 1 < u) ↦ (Real.log_pos hu).ne')).sub
      (continuousOn_const.mul hln_cont)).sub (continuousOn_const.mul continuousOn_id)
  have hspec_map : riemannThetaSaddleMap L = x := by
    rw [riemannThetaSaddleMap_def]; exact riemannThetaSaddleL_spec hx
  have hmono_g : MonotoneOn g (Ioc 1 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 1 a) (hg_cont.mono Ioc_subset_Ioi_self)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu1 : 1 < u := (interior_subset hu).1
      exact (hasDerivAt_log_leadIntegrand hu1).differentiableAt.differentiableWithinAt
    · have hu_mem : u ∈ Ioo 1 a := by rwa [interior_Ioc] at hu
      rw [(hasDerivAt_log_leadIntegrand hu_mem.1).deriv]
      have hln_pos : 0 < Real.log u := Real.log_pos hu_mem.1
      have hln_le : Real.log u ≤ L := (Real.log_le_iff_le_exp (zero_lt_one.trans hu_mem.1)).mpr
        hu_mem.2.le
      have hmap_le : riemannThetaSaddleMap (Real.log u) ≤ x := by
        rw [← hspec_map]
        exact strictMonoOn_riemannThetaSaddleMap.monotoneOn hln_pos.le hL.le hln_le
      exact div_nonneg (by linarith) (mul_pos (zero_lt_one.trans hu_mem.1) hln_pos).le
  have hanti_g : AntitoneOn g (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a)
      (hg_cont.mono fun u (hu : a ≤ u) ↦ lt_of_lt_of_le ha_gt1 hu)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu1 : 1 < u := lt_of_lt_of_le ha_gt1 (interior_subset hu)
      exact (hasDerivAt_log_leadIntegrand hu1).differentiableAt.differentiableWithinAt
    · have hu_gt : a < u := by simpa [interior_Ici] using hu
      have hu1 : 1 < u := lt_of_lt_of_le ha_gt1 hu_gt.le
      rw [(hasDerivAt_log_leadIntegrand hu1).deriv]
      have hln_ge : L ≤ Real.log u :=
        (Real.le_log_iff_exp_le (zero_lt_one.trans hu1)).mpr hu_gt.le
      have hmap_ge : x ≤ riemannThetaSaddleMap (Real.log u) := by
        rw [← hspec_map]
        exact strictMonoOn_riemannThetaSaddleMap.monotoneOn hL.le (hL.le.trans hln_ge) hln_ge
      exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_pos (zero_lt_one.trans hu1) (Real.log_pos hu1)).le
  have hmono : MonotoneOn (riemannThetaLeadIntegrand x) (Ioc 1 a) := fun u hu v hv huv ↦ by
    rw [riemannThetaLeadIntegrand_eq_exp_log hu.1, riemannThetaLeadIntegrand_eq_exp_log hv.1]
    exact Real.exp_le_exp.mpr (hmono_g hu hv huv)
  have hanti : AntitoneOn (riemannThetaLeadIntegrand x) (Ici a) := fun u hu v hv huv ↦ by
    rw [riemannThetaLeadIntegrand_eq_exp_log (lt_of_lt_of_le ha_gt1 hu),
      riemannThetaLeadIntegrand_eq_exp_log (lt_of_lt_of_le ha_gt1 hv)]
    exact Real.exp_le_exp.mpr (hanti_g hu hv huv)
  refine ⟨hmono, hanti, fun t ht ↦ ?_⟩
  rcases le_or_gt t a with hta | hta
  · exact hmono ⟨ht, hta⟩ ⟨ha_gt1, le_rfl⟩ hta
  · exact hanti (le_refl a) hta.le hta.le

private lemma riemannThetaLeadIntegrand_far_tail_le {x t : ℝ} (hx : 0 < x)
    (hL4 : 4 ≤ riemannThetaSaddleL x) (ht : 4 * Real.exp (riemannThetaSaddleL x) ≤ t) :
    riemannThetaLeadIntegrand x t ≤
      riemannThetaLeadIntegrand x (4 * Real.exp (riemannThetaSaddleL x)) *
        Real.exp (4 * Real.exp (riemannThetaSaddleL x) - t) := by
  set L : ℝ := riemannThetaSaddleL x
  set a : ℝ := Real.exp L
  have ha_ge5 : 5 ≤ a := by linarith [Real.add_one_le_exp L]
  have h4a_gt1 : 1 < 4 * a := by linarith
  let h : ℝ → ℝ := fun u ↦ x * Real.log (Real.log u) - 3 / 4 * Real.log u - Real.pi * u + u
  have hh_anti : AntitoneOn h (Ici (4 * a)) := by
    have hcont : ContinuousOn h (Ici (4 * a)) := by
      have hsub : Ici (4 * a) ⊆ Ioi (1 : ℝ) := fun u (hu : 4 * a ≤ u) ↦ lt_of_lt_of_le h4a_gt1 hu
      have hln : ContinuousOn Real.log (Ici (4 * a)) :=
        Real.continuousOn_log.mono fun u hu ↦ (zero_lt_one.trans (hsub hu)).ne'
      exact (((continuousOn_const.mul
        (Real.continuousOn_log.comp hln fun u hu ↦ (Real.log_pos (hsub hu)).ne')).sub
        (continuousOn_const.mul hln)).sub (continuousOn_const.mul continuousOn_id)).add
        continuousOn_id
    refine antitoneOn_of_deriv_nonpos (convex_Ici (4 * a)) hcont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu1 : 1 < u := lt_of_lt_of_le h4a_gt1 (interior_subset hu)
      exact ((hasDerivAt_log_leadIntegrand (x := x) hu1).add (hasDerivAt_id u)).differentiableAt
        |>.differentiableWithinAt
    · have hu_gt : 4 * a < u := by simpa [interior_Ici] using hu
      have hu1 : 1 < u := lt_of_lt_of_le h4a_gt1 hu_gt.le
      have hd : HasDerivAt h
          ((x - riemannThetaSaddleMap (Real.log u)) / (u * Real.log u) + 1) u :=
        (hasDerivAt_log_leadIntegrand (x := x) hu1).add (hasDerivAt_id u)
      rw [hd.deriv]
      have hln_gt : L < Real.log u := by
        rw [Real.lt_log_iff_exp_lt (zero_lt_one.trans hu1)]; dsimp [a] at hu_gt; linarith
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hx_eq := riemannThetaSaddleL_spec hx
      have hx_lt : x < 2 * Real.pi * L * a := by
        have h34 : (3 / 4 : ℝ) < Real.pi * a := by nlinarith
        dsimp [L, a] at h34 ha_ge5 hL4 ⊢
        nlinarith
      have hmap_gt : 4 * Real.pi * L * a < riemannThetaSaddleMap (Real.log u) := by
        rw [riemannThetaSaddleMap_def, Real.exp_log (zero_lt_one.trans hu1)]
        have h1 : L * (4 * Real.pi * a) < Real.log u * (Real.pi * u + 3 / 4) :=
          mul_lt_mul'' hln_gt (by nlinarith) (by positivity) (by positivity)
        linarith
      have hnum : x - riemannThetaSaddleMap (Real.log u) ≤ -(u * Real.log u) := by
        rw [riemannThetaSaddleMap_def, Real.exp_log (zero_lt_one.trans hu1)] at hmap_gt ⊢
        nlinarith
      have hdiv_le : (x - riemannThetaSaddleMap (Real.log u)) / (u * Real.log u) ≤ -1 := by
        rw [div_le_iff₀ (mul_pos (zero_lt_one.trans hu1) (Real.log_pos hu1))]
        linarith
      linarith
  have hle := hh_anti (le_refl (4 * a)) ht ht
  rw [riemannThetaLeadIntegrand_eq_exp_log (lt_of_lt_of_le h4a_gt1 ht),
    riemannThetaLeadIntegrand_eq_exp_log h4a_gt1, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [h] at hle; linarith)

private lemma riemannThetaIntegrand_sub_lead_bounds {x t : ℝ} (hx_pos : 0 < x)
    (hL4 : 4 ≤ riemannThetaSaddleL x) (ht : 1 < t) :
    let L := riemannThetaSaddleL x
    let a := Real.exp L
    0 ≤ (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t -
          riemannThetaLeadIntegrand x t ∧
      (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t -
          riemannThetaLeadIntegrand x t ≤
        6 * riemannThetaLeadIntegrand x a * Real.exp (-(x / (2 * L))) * Real.exp (-t) := by
  intro L a
  have hpeak := (riemannThetaLeadIntegrand_mono_antitone hx_pos).2.2
  rw [riemannThetaLeadIntegrand_def x t, ← mul_sub]
  obtain ⟨hpsi0, hpsi_ub⟩ := riemannPsi_sub_exp_bounds ht.le
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hln0 : 0 < Real.log t := Real.log_pos ht
  refine ⟨mul_nonneg (by positivity) hpsi0, ?_⟩
  have h3t_gt1 : 1 < 3 * t := by linarith
  have hf3t : riemannThetaLeadIntegrand x (3 * t) ≤ riemannThetaLeadIntegrand x a :=
    hpeak (3 * t) h3t_gt1
  have h3rpow : t ^ (-(3 / 4 : ℝ)) ≤ 3 * (3 * t) ^ (-(3 / 4 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) ht0.le]
    have h3 : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [show (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    nlinarith [Real.rpow_pos_of_pos ht0 (-(3 / 4 : ℝ))]
  by_cases hcase : 3 * t ≤ Real.exp (2 * L)
  · have hln3t_pos : 0 < Real.log (3 * t) := Real.log_pos h3t_gt1
    have hln3t_le : Real.log (3 * t) ≤ 2 * L :=
      (Real.log_le_iff_le_exp (by positivity)).mpr hcase
    have hln3_gt1 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hb := Real.exp_bound' zero_le_one le_rfl (n := 2) two_pos
      norm_num [Finset.sum_range_succ] at hb; linarith
    have hratio : Real.log t ≤ Real.log (3 * t) * Real.exp (-(1 / (2 * L))) := by
      have hsub : Real.log t ≤ Real.log (3 * t) * (1 - 1 / (2 * L)) := by
        have hmul : Real.log (3 * t) * (1 / (2 * L)) ≤ Real.log 3 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
        have heq : Real.log t = Real.log (3 * t) - Real.log 3 := by
          rw [Real.log_mul (by norm_num) ht0.ne']; ring
        linarith
      have hexp1 : 1 - 1 / (2 * L) ≤ Real.exp (-(1 / (2 * L))) := by
        linarith [Real.add_one_le_exp (-(1 / (2 * L)))]
      exact hsub.trans (mul_le_mul_of_nonneg_left hexp1 hln3t_pos.le)
    have hlx : (Real.log t) ^ x ≤ (Real.log (3 * t)) ^ x * Real.exp (-(x / (2 * L))) := by
      calc
        (Real.log t) ^ x
          ≤ (Real.log (3 * t) * Real.exp (-(1 / (2 * L)))) ^ x :=
            Real.rpow_le_rpow hln0.le hratio hx_pos.le
        _ = (Real.log (3 * t)) ^ x * Real.exp (-(x / (2 * L))) := by
            rw [Real.mul_rpow hln3t_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; ring
    have hexp4 : Real.exp (-4 * Real.pi * t) ≤ Real.exp (-Real.pi * (3 * t)) * Real.exp (-t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    calc
      (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * (Real.riemannPsi t - Real.exp (-Real.pi * t))
        ≤ ((Real.log (3 * t)) ^ x * Real.exp (-(x / (2 * L)))) *
            (3 * (3 * t) ^ (-(3 / 4 : ℝ))) *
            (2 * (Real.exp (-Real.pi * (3 * t)) * Real.exp (-t))) :=
          mul_le_mul (mul_le_mul hlx h3rpow (by positivity) (by positivity))
            (hpsi_ub.trans (mul_le_mul_of_nonneg_left hexp4 zero_le_two))
            hpsi0 (by positivity)
      _ = 6 * riemannThetaLeadIntegrand x (3 * t) * Real.exp (-(x / (2 * L))) *
            Real.exp (-t) := by
          rw [riemannThetaLeadIntegrand_def]; ring
      _ ≤ 6 * riemannThetaLeadIntegrand x a * Real.exp (-(x / (2 * L))) * Real.exp (-t) := by
          gcongr
  · have hgt : Real.exp (2 * L) < 3 * t := lt_of_not_ge hcase
    have hlx : (Real.log t) ^ x ≤ (Real.log (3 * t)) ^ x :=
      Real.rpow_le_rpow hln0.le (Real.log_le_log ht0 (by linarith)) hx_pos.le
    have hx_le : x / L ≤ t := by
      have hspec := riemannThetaSaddleL_spec hx_pos
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have heL : 12 < Real.exp L := by
        have hs := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 4) 5
        have he4 : Real.exp 4 ≤ Real.exp L := Real.exp_le_exp.mpr hL4
        norm_num [Finset.sum_range_succ, Nat.factorial] at hs
        linarith
      have hxL : x / L ≤ 4 * Real.exp L := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : Real.pi * Real.exp L + 3 / 4 ≤ 4 * Real.exp L := by nlinarith
        calc
          x = L * (Real.pi * Real.exp L + 3 / 4) := hspec.symm
          _ ≤ L * (4 * Real.exp L) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * Real.exp L * L := by ring
      have he2L : 12 * Real.exp L < Real.exp (2 * L) := by
        rw [show 2 * L = L + L by ring, Real.exp_add]
        nlinarith [Real.exp_pos L]
      linarith
    have hx2_le : x / (2 * L) ≤ t / 2 := by
      have hx_mul : x ≤ t * L := (div_le_iff₀ (by linarith : 0 < L)).mp hx_le
      rw [div_le_div_iff₀ (by linarith : 0 < 2 * L) two_pos]
      nlinarith
    have hexp4 : Real.exp (-4 * Real.pi * t) ≤
        Real.exp (-Real.pi * (3 * t)) * Real.exp (-(x / (2 * L))) * Real.exp (-t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [Real.pi_gt_three]
    have hln3t_pos : 0 < Real.log (3 * t) := Real.log_pos h3t_gt1
    calc
      (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * (Real.riemannPsi t - Real.exp (-Real.pi * t))
        ≤ (Real.log (3 * t)) ^ x * (3 * (3 * t) ^ (-(3 / 4 : ℝ))) *
            (2 * (Real.exp (-Real.pi * (3 * t)) * Real.exp (-(x / (2 * L))) * Real.exp (-t))) :=
          mul_le_mul (mul_le_mul hlx h3rpow (by positivity) (by positivity))
            (hpsi_ub.trans (mul_le_mul_of_nonneg_left hexp4 zero_le_two))
            hpsi0 (by positivity)
      _ = 6 * riemannThetaLeadIntegrand x (3 * t) * Real.exp (-(x / (2 * L))) *
            Real.exp (-t) := by
          rw [riemannThetaLeadIntegrand_def]; ring
      _ ≤ 6 * riemannThetaLeadIntegrand x a * Real.exp (-(x / (2 * L))) * Real.exp (-t) := by
          gcongr

/-- Super-polynomial decay of `(riemannThetaMoment x - riemannThetaLeadMoment x) /
riemannThetaPrefactor x`. -/
theorem isBigO_riemannThetaMoment_sub_leadMoment (N : ℕ) :
    (fun x : ℝ ↦
      (riemannThetaMoment x - riemannThetaLeadMoment x) / riemannThetaPrefactor x) =O[atTop]
      (fun x : ℝ ↦ 1 / x ^ (N + 1)) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  have hlog_o := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound : ∀ᶠ x : ℝ in atTop,
      |(riemannThetaMoment x - riemannThetaLeadMoment x) / riemannThetaPrefactor x| ≤
        6 * x * Real.exp (-(1 / 2) * x ^ (1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max X₀ 16), hlog_o.bound one_pos] with x hx hln_sq
    have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans hx
    have hx_pos : 0 < x := by linarith
    set L : ℝ := riemannThetaSaddleL x
    set a : ℝ := Real.exp L
    have hL4 : 4 ≤ L := hX₀ x ((le_max_left X₀ 16).trans hx)
    have hL_lt : L < Real.log x := riemannThetaSaddleL_lt_log (by linarith)
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t) (Ioi 1) := by
      simpa using integrableOn_riemannThetaMoment_exp hx_pos.le 0
    have hint2 := integrableOn_riemannThetaLeadIntegrand hx_pos.le
    rw [riemannThetaMoment_def, riemannThetaLeadMoment_def, ← integral_sub hint1 hint2]
    have hpt : ∀ t > (1 : ℝ),
        0 ≤ (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t -
              riemannThetaLeadIntegrand x t ∧
          (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t -
              riemannThetaLeadIntegrand x t ≤
            6 * riemannThetaLeadIntegrand x a * Real.exp (-(x / (2 * L))) * Real.exp (-t) :=
      fun t ht ↦ riemannThetaIntegrand_sub_lead_bounds hx_pos hL4 ht
    have hint_ub : IntegrableOn
        (fun t : ℝ ↦ 6 * riemannThetaLeadIntegrand x a * Real.exp (-(x / (2 * L))) * Real.exp (-t))
        (Ioi 1) := (integrableOn_exp_neg_Ioi 1).const_mul _
    have hint_le := setIntegral_mono_on (hint1.sub hint2) hint_ub measurableSet_Ioi
      fun t ht ↦ (hpt t ht).2
    have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ),
        ((Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t -
          riemannThetaLeadIntegrand x t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦ (hpt t ht).1
    rw [integral_const_mul, integral_exp_neg_Ioi] at hint_le
    have hpre_pos := riemannThetaPrefactor_pos hx_pos
    rw [abs_div, abs_of_nonneg hint_nn, abs_of_pos hpre_pos,
      ← riemannThetaPrefactor_eq_saddle_peak hx_pos]
    have hfa_pos : 0 < riemannThetaLeadIntegrand x a := by
      rw [riemannThetaLeadIntegrand_def]; dsimp [a]; rw [Real.log_exp]; positivity
    have hK_bounds := riemannThetaSaddleK_bounds hx_pos
    have hK_le : riemannThetaSaddleK x ≤ x ^ 2 := by
      have h1 := hK_bounds.2.2
      have h2 : (1 + L) * x / L ^ 2 ≤ x ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hL2 : 1 + L ≤ L ^ 2 := by nlinarith
        have hxx : x ≤ x ^ 2 := by nlinarith
        calc
          (1 + L) * x ≤ L ^ 2 * x := mul_le_mul_of_nonneg_right hL2 hx_pos.le
          _ ≤ L ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hxx (by positivity)
          _ = x ^ 2 * L ^ 2 := by ring
      exact h1.le.trans h2
    have hsqrt_ge : 1 / x ≤ Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) := by
      have h1 : 1 / x ^ 2 ≤ 2 * Real.pi / riemannThetaSaddleK x := by
        rw [div_le_div_iff₀ (by positivity) hK_bounds.1]
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith
      calc
        1 / x = Real.sqrt (1 / x ^ 2) := by
          rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_sq hx_pos.le]
        _ ≤ Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) := Real.sqrt_le_sqrt h1
    have hln_le_sq : L ≤ x ^ (1 / 2 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hln_sq
      exact hL_lt.le.trans hln_sq
    have hexp_sq : Real.exp (-(x / (2 * L))) ≤ Real.exp (-(1 / 2) * x ^ (1 / 2 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hhalf : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hdiv : x ^ (1 / 2 : ℝ) / 2 ≤ x / (2 * L) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 2 : ℝ)]
      linarith
    have he_m1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have ha_ge1 : 1 ≤ a := Real.one_le_exp (by linarith)
    have hden_ge : riemannThetaLeadIntegrand x a * (1 / x) ≤
        a * riemannThetaLeadIntegrand x a * Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) := by
      calc
        riemannThetaLeadIntegrand x a * (1 / x)
          ≤ (a * riemannThetaLeadIntegrand x a) * (1 / x) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ (a * riemannThetaLeadIntegrand x a) *
              Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) :=
            mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
    calc
      (∫ t in Ioi (1 : ℝ),
          ((Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.riemannPsi t -
            riemannThetaLeadIntegrand x t)) /
          (a * riemannThetaLeadIntegrand x a * Real.sqrt (2 * Real.pi / riemannThetaSaddleK x))
        ≤ (6 * riemannThetaLeadIntegrand x a * Real.exp (-(x / (2 * L))) * 1) /
            (riemannThetaLeadIntegrand x a * (1 / x)) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hden_ge
            exact hint_le.trans (mul_le_mul_of_nonneg_left he_m1 (by positivity))
      _ = 6 * x * Real.exp (-(x / (2 * L))) := by
            have hfa_ne : riemannThetaLeadIntegrand x a ≠ 0 := hfa_pos.ne'
            have hx_ne : x ≠ 0 := hx_pos.ne'
            field_simp [hfa_ne, hx_ne]
      _ ≤ 6 * x * Real.exp (-(1 / 2) * x ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_sq (by positivity)
  have hexp_O := isBigO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (N + 2)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans
    ((Asymptotics.isBigO_refl (fun x : ℝ ↦ 6 * x) atTop).mul hexp_O |>.trans ?_)
  · filter_upwards [hbound, eventually_ge_atTop 1] with x hbx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    simpa [neg_mul] using hbx
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with x hx1
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ']
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hxp_ne : x ^ (N + 1) ≠ 0 := pow_ne_zero _ hx_ne
    field_simp [hx_ne, hxp_ne]
    exact le_rfl

/-! ### 2. Saddle Phase Function and All-Orders Phase Taylor Remainder -/

/-- Normalized logarithmic saddle phase of `riemannThetaLeadIntegrand` around
`t = exp (riemannThetaSaddleL x)`. -/
noncomputable def saddlePhaseFun (x u : ℝ) : ℝ :=
  x * Real.log (1 + (riemannThetaSaddleL x)⁻¹ * Real.log (1 + u)) -
    3 / 4 * Real.log (1 + u) - (riemannThetaSaddleL x)⁻¹ * x * u + 3 / 4 * u

/-- Definitional formula for `saddlePhaseFun`. -/
theorem saddlePhaseFun_def (x u : ℝ) :
    saddlePhaseFun x u =
      x * Real.log (1 + (riemannThetaSaddleL x)⁻¹ * Real.log (1 + u)) -
        3 / 4 * Real.log (1 + u) - (riemannThetaSaddleL x)⁻¹ * x * u + 3 / 4 * u :=
  rfl

private lemma riemannThetaLeadIntegrand_saddle_shift {x u : ℝ} (hx : 0 < x)
    (hL4 : 4 ≤ riemannThetaSaddleL x) (hu : |u| ≤ 1 / 4) :
    riemannThetaLeadIntegrand x (Real.exp (riemannThetaSaddleL x) * (1 + u)) =
      riemannThetaLeadIntegrand x (Real.exp (riemannThetaSaddleL x)) *
        Real.exp (saddlePhaseFun x u) := by
  set L : ℝ := riemannThetaSaddleL x
  set a : ℝ := Real.exp L
  have hL_pos : 0 < L := by linarith
  have h1u : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hln_bd : |Real.log (1 + u)| ≤ 2 * |u| := by
    simpa [Real.logTaylorPoly_zero] using
      Real.abs_log_one_add_sub_logTaylorPoly_le 0 (by linarith : |u| ≤ 1 / 2)
  have h1eps : 0 < 1 + L⁻¹ * Real.log (1 + u) := by
    have hL_inv : L⁻¹ ≤ 1 / 4 := (inv_anti₀ (by norm_num) hL4).trans_eq (by norm_num)
    have h1 : |L⁻¹ * Real.log (1 + u)| ≤ 1 / 4 * (1 / 2) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
      exact mul_le_mul hL_inv (by linarith) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp h1).1]
  have hln_au : Real.log (a * (1 + u)) = L * (1 + L⁻¹ * Real.log (1 + u)) := by
    rw [Real.log_mul (Real.exp_pos L).ne' h1u.ne', Real.log_exp]
    have hL_ne : L ≠ 0 := hL_pos.ne'
    field_simp [hL_ne]
  have hpi_a : Real.pi * a = L⁻¹ * x - 3 / 4 := by
    have hspec := riemannThetaSaddleL_spec hx
    have hL_ne : L ≠ 0 := hL_pos.ne'
    dsimp [a, L] at *
    field_simp [hL_ne]; linarith
  rw [riemannThetaLeadIntegrand_def, riemannThetaLeadIntegrand_def, hln_au,
    Real.mul_rpow hL_pos.le h1eps.le, Real.mul_rpow (Real.exp_pos L).le h1u.le,
    Real.rpow_def_of_pos h1eps, Real.rpow_def_of_pos h1u]
  dsimp [a]
  rw [Real.log_exp, saddlePhaseFun]
  have hexp_split : Real.exp (-Real.pi * (Real.exp L * (1 + u))) =
      Real.exp (-Real.pi * Real.exp L) * Real.exp (-(L⁻¹ * x * u) + 3 / 4 * u) := by
    rw [← Real.exp_add]
    congr 1
    have h1 : Real.pi * Real.exp L = L⁻¹ * x - 3 / 4 := hpi_a
    linear_combination -u * h1
  rw [hexp_split]
  have hcomb : Real.exp (Real.log (1 + L⁻¹ * Real.log (1 + u)) * x) *
        Real.exp (Real.log (1 + u) * -(3 / 4 : ℝ)) *
        Real.exp (-(L⁻¹ * x * u) + 3 / 4 * u) =
      Real.exp (x * Real.log (1 + L⁻¹ * Real.log (1 + u)) -
        3 / 4 * Real.log (1 + u) - L⁻¹ * x * u + 3 / 4 * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc
    L ^ x * Real.exp (Real.log (1 + L⁻¹ * Real.log (1 + u)) * x) *
        (Real.exp L ^ (-(3 / 4 : ℝ)) * Real.exp (Real.log (1 + u) * -(3 / 4 : ℝ))) *
        (Real.exp (-Real.pi * Real.exp L) * Real.exp (-(L⁻¹ * x * u) + 3 / 4 * u))
      = L ^ x * Real.exp L ^ (-(3 / 4 : ℝ)) * Real.exp (-Real.pi * Real.exp L) *
          (Real.exp (Real.log (1 + L⁻¹ * Real.log (1 + u)) * x) *
            Real.exp (Real.log (1 + u) * -(3 / 4 : ℝ)) *
            Real.exp (-(L⁻¹ * x * u) + 3 / 4 * u)) := by ring
    _ = L ^ x * Real.exp L ^ (-(3 / 4 : ℝ)) * Real.exp (-Real.pi * Real.exp L) *
          Real.exp (x * Real.log (1 + L⁻¹ * Real.log (1 + u)) -
            3 / 4 * Real.log (1 + u) - L⁻¹ * x * u + 3 / 4 * u) := by rw [hcomb]

private lemma abs_log_one_add_sub_log_one_add_le {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ 2 * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hdiff : ∀ u ∈ Icc b a, HasDerivWithinAt (fun t ↦ Real.log (1 + t)) ((1 + u)⁻¹)
      (Icc b a) u := fun u hu ↦ by
    have hpos : 0 < 1 + u := by linarith [(abs_le.mp hb).1, hu.1]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + u)⁻¹ * (0 + 1)) u :=
      HasDerivAt.comp u (Real.hasDerivAt_log hpos.ne')
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u))
    rw [zero_add, mul_one] at hd
    exact hd.hasDerivWithinAt
  have hbd : ∀ u ∈ Icc b a, ‖(1 + u)⁻¹‖ ≤ (2 : ℝ) := fun u hu ↦ by
    have hhalf : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hb).1, hu.1]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbd (convex_Icc b a) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs] using hmvt

private lemma saddleMercatorPoly_eval_eq_logTaylorPoly (D : ℕ) (u : ℝ) :
    ((∑ a ∈ Finset.Icc 1 D, Polynomial.monomial a (saddleMercatorRat a)).map
      (algebraMap ℚ ℝ)).eval u = Real.logTaylorPoly D u := by
  rw [Real.logTaylorPoly_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, saddleMercatorRat_def]
  simp only [ha0, ↓reduceIte, eq_ratCast]
  push_cast; ring

private noncomputable def saddleMercatorPolyR (D : ℕ) : ℝ[X] :=
  ((∑ a ∈ Finset.Icc 1 D, Polynomial.monomial a (saddleMercatorRat a)).map (algebraMap ℚ ℝ))

private noncomputable def saddleFullPolyR (D : ℕ) (x : ℝ) : ℝ[X] :=
  let ε := (riemannThetaSaddleL x)⁻¹
  let PM := saddleMercatorPolyR D
  Polynomial.C x * (∑ d ∈ Finset.Icc 1 D,
    Polynomial.C ((saddleMercatorRat d : ℝ) * ε ^ d) * PM ^ d) -
  Polynomial.C (3 / 4 : ℝ) * PM +
  Polynomial.monomial 1 (-ε * x + 3 / 4)

private lemma saddleMercatorPowCoeff_zero_eq (r : ℕ) :
    saddleMercatorPowCoeff 0 r = if r = 0 then 1 else 0 := by
  rcases r with _ | r <;> rfl

private lemma saddleMercatorPowCoeff_eq_zero_of_lt {d r : ℕ} (h : r < d) :
    saddleMercatorPowCoeff d r = 0 := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    rw [saddleMercatorPowCoeff_def]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
    · simp [saddleMercatorRat_def]
    · rw [ih (by omega : r - a < d), mul_zero]

private lemma saddleFullPolyR_coeff_eq_of_le (D : ℕ) (_hD : 3 ≤ D) (x : ℝ) {r : ℕ} (hr : r ≤ D) :
    (saddleFullPolyR D x).coeff r =
      (-(Polynomial.monomial 2 (riemannThetaSaddleK x / 2)) +
        saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹).coeff r := by
  set L : ℝ := riemannThetaSaddleL x
  set ε : ℝ := L⁻¹
  let PM : ℝ[X] := saddleMercatorPolyR D
  have hPM_pow_c : ∀ d m, m ≤ D → (PM ^ d).coeff m = (saddleMercatorPowCoeff d m : ℝ) := by
    intro d m hm
    dsimp [PM, saddleMercatorPolyR]
    rw [← Polynomial.map_pow, Polynomial.coeff_map, mercatorPoly_pow_coeff_eq D d m hm]
    rfl
  dsimp [saddleFullPolyR]
  change (Polynomial.C x * (∑ d ∈ Finset.Icc 1 D,
      Polynomial.C ((saddleMercatorRat d : ℝ) * ε ^ d) * PM ^ d) -
    Polynomial.C (3 / 4 : ℝ) * PM + Polynomial.monomial 1 (-ε * x + 3 / 4)).coeff r = _
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  by_cases hr3 : 3 ≤ r
  · have h1r : ¬ (1 = r) := by omega
    have h2r : ¬ (2 = r) := by omega
    have hPM_r : PM.coeff r = (saddleMercatorRat r : ℝ) := by
      have h := hPM_pow_c 1 r hr
      rw [pow_one] at h; rw [h]
      rw [show (1 : ℕ) = 0 + 1 from rfl, saddleMercatorPowCoeff_def,
        Finset.sum_eq_single r
          (fun a ha _ ↦ by
            have hne : r - a ≠ 0 := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); omega
            rw [saddleMercatorPowCoeff_zero_eq]
            simp only [hne, ↓reduceIte, mul_zero])
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self r))))]
      simp [saddleMercatorPowCoeff_zero_eq]
    rw [saddlePhasePolyR_def, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, h1r, h2r, ↓reduceIte,
      neg_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp only [hbr, ↓reduceIte])
      (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨hr3, hr⟩)))]
    simp only [↓reduceIte]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hsum_d : (∑ d ∈ Finset.Icc 1 D, (saddleMercatorRat d : ℝ) * ε ^ d * (PM ^ d).coeff r) =
        ∑ d ∈ Finset.range (r + 1), (saddlePhaseCoeff r 1 d : ℝ) * ε ^ d * x ^ 0 := by
      have hsub : Finset.Icc 1 r ⊆ Finset.Icc 1 D := Finset.Icc_subset_Icc_right hr
      rw [← Finset.sum_subset hsub (fun d hd hnot ↦ by
        have hdr : r < d := by rw [Finset.mem_Icc] at hd hnot; omega
        rw [hPM_pow_c d r hr, saddleMercatorPowCoeff_eq_zero_of_lt hdr]; simp)]
      rw [Finset.sum_range_succ',
        show (saddlePhaseCoeff r 1 0 : ℝ) * ε ^ 0 * x ^ 0 = 0 by rw [saddlePhaseCoeff_def]; simp,
        add_zero]
      refine (Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun d hd ↦ ⟨d - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega),
          by have := (Finset.mem_Icc.mp hd).1; omega⟩)
        (fun i hi ↦ ?_)).symm
      have hi_le : i + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      rw [hPM_pow_c (i + 1) r hr, saddlePhaseCoeff_def]
      simp only [show ¬(r < 3) by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        Nat.le_add_left, hi_le, and_self, pow_zero, mul_one]
      push_cast; ring
    rw [hsum_d, hPM_r]
    have hs0 : (∑ d ∈ Finset.range (r + 1), (saddlePhaseCoeff r 0 d : ℝ) * ε ^ d * x ^ 0) =
        -(3 / 4 : ℝ) * (saddleMercatorRat r : ℝ) := by
      rw [Finset.sum_eq_single 0
        (fun d _ hd0 ↦ by rw [saddlePhaseCoeff_def]; simp [show ¬(r < 3) by omega, hd0])
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ r))))]
      rw [saddlePhaseCoeff_def]
      simp only [show ¬(r < 3) by omega, ↓reduceIte, pow_zero, mul_one]
      push_cast; ring
    rw [hs0, Finset.mul_sum]
    have hs1_x : (∑ d ∈ Finset.range (r + 1), x * ((saddlePhaseCoeff r 1 d : ℝ) * ε ^ d * x ^ 0)) =
        ∑ d ∈ Finset.range (r + 1), (saddlePhaseCoeff r 1 d : ℝ) * ε ^ d * x ^ 1 :=
      Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hs1_x]; ring
  · have hph_r : (saddlePhasePolyR D x ε).coeff r = 0 := by
      rw [saddlePhasePolyR_def, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbr : b ≠ r := by have := (Finset.mem_Icc.mp hb).1; omega
      rw [Polynomial.coeff_monomial_apply]; simp only [hbr, ↓reduceIte]
    rw [hph_r, add_zero]
    have hr_lt3 : r < 3 := by omega
    interval_cases r
    · have h0 : ∀ d ∈ Finset.Icc 1 D, (PM ^ d).coeff 0 = 0 := fun d hd ↦ by
        rw [hPM_pow_c d 0 (Nat.zero_le D),
          saddleMercatorPowCoeff_eq_zero_of_lt (Finset.mem_Icc.mp hd).1]; simp
      have hPM0 : PM.coeff 0 = 0 := by
        have := hPM_pow_c 1 0 (Nat.zero_le D); rw [pow_one] at this
        rw [this, saddleMercatorPowCoeff_eq_zero_of_lt zero_lt_one]; simp
      rw [Finset.sum_eq_zero fun d hd ↦ by rw [h0 d hd, mul_zero], hPM0]; simp
    · have hsub1 : Finset.Icc 1 1 ⊆ Finset.Icc 1 D := Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_subset hsub1 (fun d hd hnot ↦ by
        have : 1 < d := by rw [Finset.mem_Icc] at hd hnot; omega
        rw [hPM_pow_c d 1 (by omega), saddleMercatorPowCoeff_eq_zero_of_lt this]; simp)]
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
      have hPM1 : PM.coeff 1 = 1 := by
        have := hPM_pow_c 1 1 (by omega); rw [pow_one] at this
        rw [this]; change (saddleMercatorPowCoeff (0 + 1) 1 : ℝ) = 1
        rw [saddleMercatorPowCoeff_def]
        simp [Finset.sum_range_succ, saddleMercatorPowCoeff_zero_eq, saddleMercatorRat_def]
      rw [hPM1, saddleMercatorRat_def]; norm_num; ring
    · have hsub2 : Finset.Icc 1 2 ⊆ Finset.Icc 1 D := Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_subset hsub2 (fun d hd hnot ↦ by
        have : 2 < d := by rw [Finset.mem_Icc] at hd hnot; omega
        rw [hPM_pow_c d 2 (by omega), saddleMercatorPowCoeff_eq_zero_of_lt this]; simp)]
      have hIcc2 : Finset.Icc 1 2 = {1, 2} := rfl
      rw [hIcc2, Finset.sum_pair (by norm_num)]
      have hPM2 : PM.coeff 2 = -1 / 2 := by
        have := hPM_pow_c 1 2 (by omega); rw [pow_one] at this
        rw [this]; change (saddleMercatorPowCoeff (0 + 1) 2 : ℝ) = -1 / 2
        rw [saddleMercatorPowCoeff_def]
        simp [Finset.sum_range_succ, saddleMercatorPowCoeff_zero_eq, saddleMercatorRat_def]
        norm_num
      have hPM22 : (PM ^ 2).coeff 2 = 1 := by
        rw [hPM_pow_c 2 2 (by omega)]
        change (saddleMercatorPowCoeff (1 + 1) 2 : ℝ) = 1
        rw [saddleMercatorPowCoeff_def]
        simp [Finset.sum_range_succ, saddleMercatorPowCoeff_def, saddleMercatorPowCoeff_zero_eq,
          saddleMercatorRat_def]
      rw [pow_one, hPM2, hPM22, saddleMercatorRat_def, saddleMercatorRat_def,
        riemannThetaSaddleK_def]
      dsimp [ε, L]; norm_num; simp only [div_eq_mul_inv, hPM2]; ring

private lemma abs_saddlePhaseFun_sub_fullPoly_le (D : ℕ) (hD : 3 ≤ D) {x u : ℝ}
    (hx : 0 < x) (hL4 : 4 ≤ riemannThetaSaddleL x) (hu : |u| ≤ 1 / 4) :
    |saddlePhaseFun x u - (saddleFullPolyR D x).eval u| ≤ (3 * x + 2) * |u| ^ (D + 1) := by
  let PM : ℝ[X] := saddleMercatorPolyR D
  set L : ℝ := riemannThetaSaddleL x
  set ε : ℝ := L⁻¹
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := inv_pos.mpr hL_pos
  have hε_le : ε ≤ 1 / 4 := (inv_anti₀ (by norm_num) hL4).trans_eq (by norm_num)
  have hln_err : |Real.log (1 + u) - PM.eval u| ≤ 2 * |u| ^ (D + 1) := by
    dsimp [PM, saddleMercatorPolyR]
    rw [saddleMercatorPoly_eval_eq_logTaylorPoly]
    exact (Real.abs_log_one_add_sub_logTaylorPoly_le D (by linarith)).trans
      (div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (D : ℝ) + 1))
  have hln_bd : |Real.log (1 + u)| ≤ 2 * |u| := by
    simpa [Real.logTaylorPoly_zero] using
      Real.abs_log_one_add_sub_logTaylorPoly_le 0 (by linarith : |u| ≤ 1 / 2)
  have hPM_bd : |PM.eval u| ≤ 3 * |u| := by
    have hpow : |u| ^ (D + 1) ≤ (1 / 2) * |u| := by
      rw [pow_succ]
      have h1 : |u| ^ D ≤ (1 / 4) ^ 3 :=
        (pow_le_pow_left₀ (abs_nonneg u) hu D).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hD)
      nlinarith [abs_nonneg u]
    have := abs_sub_abs_le_abs_sub (PM.eval u) (Real.log (1 + u))
    rw [abs_sub_comm] at this; linarith
  have heps_ln_bd : |ε * Real.log (1 + u)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hε_pos]; nlinarith [abs_nonneg u]
  have heps_PM_bd : |ε * PM.eval u| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hε_pos]; nlinarith [abs_nonneg u]
  have heps_PM_u : |ε * PM.eval u| ≤ |u| := by
    rw [abs_mul, abs_of_pos hε_pos]; nlinarith [abs_nonneg u]
  have hstep1 : |Real.log (1 + ε * Real.log (1 + u)) - Real.log (1 + ε * PM.eval u)| ≤
      |u| ^ (D + 1) := by
    have h1 := abs_log_one_add_sub_log_one_add_le heps_ln_bd heps_PM_bd
    rw [← mul_sub, abs_mul, abs_of_pos hε_pos] at h1
    nlinarith [pow_nonneg (abs_nonneg u) (D + 1)]
  have hstep2 : |Real.log (1 + ε * PM.eval u) - Real.logTaylorPoly D (ε * PM.eval u)| ≤
      2 * |u| ^ (D + 1) := by
    have h1 := (Real.abs_log_one_add_sub_logTaylorPoly_le D heps_PM_bd).trans
      (div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (D : ℝ) + 1))
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) heps_PM_u (D + 1)) zero_le_two)
  have hRfull_eval : (saddleFullPolyR D x).eval u =
      x * Real.logTaylorPoly D (ε * PM.eval u) - 3 / 4 * PM.eval u - ε * x * u + 3 / 4 * u := by
    dsimp [saddleFullPolyR, PM, ε, L]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_monomial, pow_one]
    have hsum_eq : (∑ d ∈ Finset.Icc 1 D,
        (saddleMercatorRat d : ℝ) * (riemannThetaSaddleL x)⁻¹ ^ d *
          (saddleMercatorPolyR D).eval u ^ d) =
        Real.logTaylorPoly D ((riemannThetaSaddleL x)⁻¹ * (saddleMercatorPolyR D).eval u) := by
      rw [Real.logTaylorPoly_def]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      rw [saddleMercatorRat_def]
      simp only [hd0, ↓reduceIte, mul_pow]
      push_cast; ring
    rw [hsum_eq]; ring
  rw [saddlePhaseFun, hRfull_eval]
  have hrew : (x * Real.log (1 + ε * Real.log (1 + u)) - 3 / 4 * Real.log (1 + u) -
        ε * x * u + 3 / 4 * u) -
      (x * Real.logTaylorPoly D (ε * PM.eval u) - 3 / 4 * PM.eval u - ε * x * u + 3 / 4 * u) =
    x * ((Real.log (1 + ε * Real.log (1 + u)) - Real.log (1 + ε * PM.eval u)) +
          (Real.log (1 + ε * PM.eval u) - Real.logTaylorPoly D (ε * PM.eval u))) -
      (3 / 4 : ℝ) * (Real.log (1 + u) - PM.eval u) := by ring
  dsimp [ε, L] at hrew ⊢
  rw [hrew]
  have htri := abs_sub (x * ((Real.log (1 + L⁻¹ * Real.log (1 + u)) -
      Real.log (1 + L⁻¹ * PM.eval u)) +
      (Real.log (1 + L⁻¹ * PM.eval u) - Real.logTaylorPoly D (L⁻¹ * PM.eval u))))
    ((3 / 4 : ℝ) * (Real.log (1 + u) - PM.eval u))
  rw [abs_mul, abs_of_pos hx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at htri
  have htri2 := abs_add_le
    (Real.log (1 + L⁻¹ * Real.log (1 + u)) - Real.log (1 + L⁻¹ * PM.eval u))
    (Real.log (1 + L⁻¹ * PM.eval u) - Real.logTaylorPoly D (L⁻¹ * PM.eval u))
  nlinarith [pow_nonneg (abs_nonneg u) (D + 1)]

/-- All-orders Taylor remainder bound on `|u| ≤ 1 / 4` for `saddlePhaseFun`. -/
theorem exists_abs_saddlePhaseFun_sub_le (D : ℕ) (hD : 3 ≤ D) :
    ∃ C_ph : ℝ, 0 ≤ C_ph ∧ ∀ {x u : ℝ}, 0 < x → 4 ≤ riemannThetaSaddleL x → |u| ≤ 1 / 4 →
      |saddlePhaseFun x u -
          (-(riemannThetaSaddleK x * u ^ 2 / 2) +
            (saddlePhasePolyR D x (riemannThetaSaddleL x)⁻¹).eval u)| ≤
        C_ph * (x + 1) * |u| ^ (D + 1) := by
  let PM : ℝ[X] := saddleMercatorPolyR D
  let tailConst : ℝ := ∑ d ∈ Finset.Icc 1 D,
    ∑ r ∈ Finset.Icc (D + 1) (D * D), |(PM ^ d).coeff r|
  refine ⟨4 + tailConst, by positivity, fun {x u} hx hL4 hu ↦ ?_⟩
  set L : ℝ := riemannThetaSaddleL x
  set ε : ℝ := L⁻¹
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := inv_pos.mpr hL_pos
  have hε_le : ε ≤ 1 / 4 := (inv_anti₀ (by norm_num) hL4).trans_eq (by norm_num)
  let Rfull : ℝ[X] := saddleFullPolyR D x
  have hdiff_Rfull := abs_saddlePhaseFun_sub_fullPoly_le D hD hx hL4 hu
  have hPM_deg : PM.natDegree ≤ D := by
    dsimp [PM, saddleMercatorPolyR]
    refine Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun a ha ↦
      (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp ha).2⟩
  have hRfull_deg : Rfull.natDegree ≤ D * D := by
    have h1D : 1 ≤ D * D := by nlinarith
    dsimp [Rfull, saddleFullPolyR]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_sum_le _ _).trans ?_)
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun d hd ↦ ?_⟩
        dsimp only [Function.comp_def]
        refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
        exact Nat.mul_le_mul (Finset.mem_Icc.mp hd).2 hPM_deg
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (hPM_deg.trans (Nat.le_mul_self D))
    · exact (Polynomial.natDegree_monomial_le _).trans h1D
  let P_low : ℝ[X] := -(Polynomial.monomial 2 (riemannThetaSaddleK x / 2)) + saddlePhasePolyR D x ε
  have hP_low_deg : P_low.natDegree ≤ D := by
    dsimp [P_low]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · rw [saddlePhasePolyR_def]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun r hr ↦
        (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp hr).2⟩
  have hP_low_eval : P_low.eval u =
      -(riemannThetaSaddleK x * u ^ 2 / 2) + (saddlePhasePolyR D x ε).eval u := by
    dsimp [P_low]
    rw [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_monomial]
    ring
  have hhigh_diff : |Rfull.eval u - P_low.eval u| ≤ x * tailConst * |u| ^ (D + 1) := by
    have hdeg_sub : (Rfull - P_low).natDegree ≤ D * D :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hRfull_deg (hP_low_deg.trans (Nat.le_mul_self D)))
    rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_sub)]
    have hsplit : Finset.range (D * D + 1) =
        Finset.range (D + 1) ∪ Finset.Icc (D + 1) (D * D) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      have : D ≤ D * D := Nat.le_mul_self D
      omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
      have := Finset.mem_range.mp ha; have := (Finset.mem_Icc.mp hb).1; omega)]
    have hzero_low : (∑ r ∈ Finset.range (D + 1), (Rfull - P_low).coeff r * u ^ r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [Polynomial.coeff_sub,
          saddleFullPolyR_coeff_eq_of_le D hD x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
          sub_self, zero_mul]
    rw [hzero_low, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcoeff_high : ∀ r ∈ Finset.Icc (D + 1) (D * D),
        |(Rfull - P_low).coeff r * u ^ r| ≤
          (x * ∑ d ∈ Finset.Icc 1 D, |(PM ^ d).coeff r|) * |u| ^ (D + 1) := by
      intro r hr
      have hrD : D < r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hP0 : P_low.coeff r = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hP_low_deg.trans_lt hrD)
      have hPM0 : (saddleMercatorPolyR D).coeff r = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hPM_deg.trans_lt hrD)
      rw [Polynomial.coeff_sub, hP0, sub_zero]
      dsimp only [Rfull, saddleFullPolyR]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, hPM0, mul_zero, sub_zero,
        show (1 : ℕ) ≠ r by omega, ↓reduceIte, add_zero]
      rw [abs_mul, abs_mul, abs_of_pos hx, abs_pow]
      have hpow_u : |u| ^ r ≤ |u| ^ (D + 1) :=
        pow_le_pow_of_le_one (abs_nonneg u) (by linarith) (Finset.mem_Icc.mp hr).1
      have hsum_c : |∑ d ∈ Finset.Icc 1 D,
          (saddleMercatorRat d : ℝ) * L⁻¹ ^ d * (PM ^ d).coeff r| ≤
          ∑ d ∈ Finset.Icc 1 D, |(PM ^ d).coeff r| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hm_le1 : |(saddleMercatorRat d : ℝ)| ≤ 1 := by
          rw [saddleMercatorRat_def]
          simp only [show d ≠ 0 by omega, ↓reduceIte]
          push_cast
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
          exact div_le_one_of_le₀ (by exact_mod_cast hd1) (Nat.cast_nonneg d)
        have heps_le1 : |L⁻¹ ^ d| ≤ 1 := by
          rw [abs_pow, abs_of_pos hε_pos]
          exact pow_le_one₀ hε_pos.le (by linarith)
        rw [abs_mul, abs_mul]
        calc
          |(saddleMercatorRat d : ℝ)| * |L⁻¹ ^ d| * |(PM ^ d).coeff r|
            ≤ 1 * 1 * |(PM ^ d).coeff r| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hm_le1 heps_le1 (abs_nonneg _) zero_le_one)
                (abs_nonneg _)
          _ = |(PM ^ d).coeff r| := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_c hx.le) hpow_u (by positivity)
        (by positivity)
    refine (Finset.sum_le_sum hcoeff_high).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [tailConst]
    rw [Finset.sum_comm]
  rw [← hP_low_eval]
  have htc_nn : 0 ≤ tailConst := by dsimp [tailConst]; positivity
  have htri := abs_sub_le (saddlePhaseFun x u) (Rfull.eval u) (P_low.eval u)
  nlinarith [pow_nonneg (abs_nonneg u) (D + 1)]

/-! ### 3. Saddle Window Localization and Truncated Gaussian Expansion -/

/-- Coefficient and cubic evaluation bounds on `saddlePhasePolyR D x ε` for `ε ∈ [0, 1]`. -/
theorem exists_saddlePhasePolyR_bounds (D : ℕ) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ {x ε : ℝ}, 0 ≤ x → 0 ≤ ε → ε ≤ 1 →
      (∀ r : ℕ, |(saddlePhasePolyR D x ε).coeff r| ≤ C_P * (x + 1)) ∧
        (∀ {u : ℝ}, |u| ≤ 1 → |(saddlePhasePolyR D x ε).eval u| ≤ C_P * (x + 1) * |u| ^ 3) := by
  let C_raw : ℝ := ∑ r ∈ Finset.Icc 3 D,
    ∑ s ∈ Finset.range 2, ∑ d ∈ Finset.range (r + 1), |(saddlePhaseCoeff r s d : ℝ)|
  have hC_raw_nn : 0 ≤ C_raw := by dsimp [C_raw]; positivity
  refine ⟨C_raw, hC_raw_nn, fun {x ε} hx hε0 hε1 ↦ ?_⟩
  have hdeg : (saddlePhasePolyR D x ε).natDegree ≤ D := by
    rw [saddlePhasePolyR_def]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun r hr ↦
      (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp hr).2⟩
  have hterm_bd : ∀ r ∈ Finset.Icc 3 D,
      |∑ s ∈ Finset.range 2, ∑ d ∈ Finset.range (r + 1),
        (saddlePhaseCoeff r s d : ℝ) * ε ^ d * x ^ s| ≤
      (∑ s ∈ Finset.range 2, ∑ d ∈ Finset.range (r + 1),
        |(saddlePhaseCoeff r s d : ℝ)|) * (x + 1) := by
    intro r _
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    have heps_d : |ε ^ d| ≤ 1 := by rw [abs_pow, abs_of_nonneg hε0]; exact pow_le_one₀ hε0 hε1
    have hx_s : |x ^ s| ≤ x + 1 := by
      have hs2 : s < 2 := Finset.mem_range.mp hs
      rw [abs_pow, abs_of_nonneg hx]
      interval_cases s <;> linarith
    rw [abs_mul, abs_mul]
    calc
      |(saddlePhaseCoeff r s d : ℝ)| * |ε ^ d| * |x ^ s|
        ≤ |(saddlePhaseCoeff r s d : ℝ)| * 1 * (x + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left heps_d (abs_nonneg _)) hx_s
            (abs_nonneg _) (by positivity)
      _ = |(saddlePhaseCoeff r s d : ℝ)| * (x + 1) := by ring
  refine ⟨fun r ↦ ?_, fun {u} hu1 ↦ ?_⟩
  · rw [saddlePhasePolyR_def, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    by_cases hr : r ∈ Finset.Icc 3 D
    · rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp only [hbr, ↓reduceIte])
        (fun hnot ↦ False.elim (hnot hr))]
      simp only [↓reduceIte]
      refine (hterm_bd r hr).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Finset.single_le_sum
        (f := fun b ↦ ∑ s ∈ Finset.range 2, ∑ d ∈ Finset.range (b + 1),
          |(saddlePhaseCoeff b s d : ℝ)|)
        (fun b _ ↦ by positivity) hr
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hbr : b ≠ r := fun h ↦ hr (h ▸ hb)
        simp only [hbr, ↓reduceIte], abs_zero]
      exact mul_nonneg hC_raw_nn (by positivity)
  · rw [saddlePhasePolyR_def, Polynomial.eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_u : ∀ r ∈ Finset.Icc 3 D,
        |(Polynomial.monomial r
          (∑ s ∈ Finset.range 2, ∑ d ∈ Finset.range (r + 1),
            (saddlePhaseCoeff r s d : ℝ) * ε ^ d * x ^ s)).eval u| ≤
        ((∑ s ∈ Finset.range 2, ∑ d ∈ Finset.range (r + 1),
          |(saddlePhaseCoeff r s d : ℝ)|) * (x + 1)) * |u| ^ 3 := by
      intro r hr
      rw [Polynomial.eval_monomial, abs_mul, abs_pow]
      exact mul_le_mul (hterm_bd r hr)
        (pow_le_pow_of_le_one (abs_nonneg u) hu1 (Finset.mem_Icc.mp hr).1)
        (by positivity) (by positivity)
    refine (Finset.sum_le_sum hsum_u).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma leadMoment_sub_window_endpoint_le {x η : ℝ} (hx_pos : 0 < x)
    (hL4 : 4 ≤ riemannThetaSaddleL x) (hη_pos : 0 < η) (heta4 : η ≤ 1 / 4) :
    let a := Real.exp (riemannThetaSaddleL x)
    0 ≤ riemannThetaLeadMoment x -
          a * riemannThetaLeadIntegrand x a * ∫ u in (-η)..η, Real.exp (saddlePhaseFun x u) ∧
      riemannThetaLeadMoment x -
          a * riemannThetaLeadIntegrand x a * ∫ u in (-η)..η, Real.exp (saddlePhaseFun x u) ≤
        a * riemannThetaLeadIntegrand x (a * (1 - η)) +
          4 * a * riemannThetaLeadIntegrand x (a * (1 + η)) := by
  intro a
  set L : ℝ := riemannThetaSaddleL x
  have ha_ge5 : 5 ≤ a := by dsimp [a]; linarith [Real.add_one_le_exp L]
  have h1_lt_am : 1 < a * (1 - η) := by nlinarith
  have ham_le_ap : a * (1 - η) ≤ a * (1 + η) := by nlinarith
  have hap_le_4a : a * (1 + η) ≤ 4 * a := by nlinarith
  have hint_all := integrableOn_riemannThetaLeadIntegrand hx_pos.le
  have hset_eq : Ioi (1 : ℝ) =
      Ioc 1 (a * (1 - η)) ∪
        (Ioc (a * (1 - η)) (a * (1 + η)) ∪ (Ioc (a * (1 + η)) (4 * a) ∪ Ioi (4 * a))) := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t (a * (1 - η)) with h1 | h1
      · exact Or.inl ⟨ht, h1⟩
      · rcases le_or_gt t (a * (1 + η)) with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · rcases le_or_gt t (4 * a) with h3 | h3
          · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
          · exact Or.inr (Or.inr (Or.inr h3))
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ht) <;> linarith
  have hdisj1 : Disjoint (Ioc 1 (a * (1 - η)))
      (Ioc (a * (1 - η)) (a * (1 + η)) ∪ (Ioc (a * (1 + η)) (4 * a) ∪ Ioi (4 * a))) := by
    rw [Set.disjoint_left]
    rintro t ⟨_, ht1⟩ (⟨ht2, _⟩ | ⟨ht2, _⟩ | (ht2 : 4 * a < t)) <;> linarith
  have hdisj2 : Disjoint (Ioc (a * (1 - η)) (a * (1 + η)))
      (Ioc (a * (1 + η)) (4 * a) ∪ Ioi (4 * a)) := by
    rw [Set.disjoint_left]
    rintro t ⟨_, ht1⟩ (⟨ht2, _⟩ | (ht2 : 4 * a < t)) <;> linarith
  have hdisj3 : Disjoint (Ioc (a * (1 + η)) (4 * a)) (Ioi (4 * a)) := by
    rw [Set.disjoint_left]
    rintro t ⟨_, ht1⟩ ht2; exact not_lt.mpr ht1 ht2
  have hsplit_int : riemannThetaLeadMoment x =
      (∫ t in Ioc 1 (a * (1 - η)), riemannThetaLeadIntegrand x t) +
      ((∫ t in Ioc (a * (1 - η)) (a * (1 + η)), riemannThetaLeadIntegrand x t) +
       ((∫ t in Ioc (a * (1 + η)) (4 * a), riemannThetaLeadIntegrand x t) +
        (∫ t in Ioi (4 * a), riemannThetaLeadIntegrand x t))) := by
    have hs1 : Ioc 1 (a * (1 - η)) ⊆ Ioi 1 := by rw [hset_eq]; exact subset_union_left
    have hs234 : Ioc (a * (1 - η)) (a * (1 + η)) ∪
        (Ioc (a * (1 + η)) (4 * a) ∪ Ioi (4 * a)) ⊆ Ioi 1 := by
      rw [hset_eq]; exact subset_union_right
    rw [riemannThetaLeadMoment_def, hset_eq,
      setIntegral_union hdisj1
        (measurableSet_Ioc.union (measurableSet_Ioc.union measurableSet_Ioi))
        (hint_all.mono_set hs1) (hint_all.mono_set hs234),
      setIntegral_union hdisj2 (measurableSet_Ioc.union measurableSet_Ioi)
        (hint_all.mono_set (subset_union_left.trans hs234))
        (hint_all.mono_set (subset_union_right.trans hs234)),
      setIntegral_union hdisj3 measurableSet_Ioi
        (hint_all.mono_set (subset_union_left.trans (subset_union_right.trans hs234)))
        (hint_all.mono_set (subset_union_right.trans (subset_union_right.trans hs234)))]
  have hwin_eq : (∫ t in Ioc (a * (1 - η)) (a * (1 + η)), riemannThetaLeadIntegrand x t) =
      a * riemannThetaLeadIntegrand x a *
        ∫ u in (-η)..η, Real.exp (saddlePhaseFun x u) := by
    rw [← intervalIntegral.integral_of_le ham_le_ap,
      show a * (1 - η) = a * (-η) + a by ring, show a * (1 + η) = a * η + a by ring,
      ← intervalIntegral.smul_integral_comp_mul_add (f := riemannThetaLeadIntegrand x) a a,
      smul_eq_mul]
    have hcongr : (∫ u in (-η)..η, riemannThetaLeadIntegrand x (a * u + a)) =
        riemannThetaLeadIntegrand x a * ∫ u in (-η)..η, Real.exp (saddlePhaseFun x u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hu_abs : |u| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [show a * u + a = a * (1 + u) by ring]
      exact riemannThetaLeadIntegrand_saddle_shift hx_pos hL4 hu_abs
    rw [hcongr, mul_assoc]
  obtain ⟨hmono, hanti, _⟩ := riemannThetaLeadIntegrand_mono_antitone hx_pos
  have hnn_f : ∀ t > (1 : ℝ), 0 ≤ riemannThetaLeadIntegrand x t := fun t ht ↦ by
    rw [riemannThetaLeadIntegrand_eq_exp_log ht]; positivity
  have hI1_nn : 0 ≤ ∫ t in Ioc 1 (a * (1 - η)), riemannThetaLeadIntegrand x t :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hnn_f t ht.1
  have hI2_nn : 0 ≤ ∫ t in Ioc (a * (1 + η)) (4 * a), riemannThetaLeadIntegrand x t :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      hnn_f t (lt_of_lt_of_le h1_lt_am (ham_le_ap.trans ht.1.le))
  have hI3_nn : 0 ≤ ∫ t in Ioi (4 * a), riemannThetaLeadIntegrand x t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      hnn_f t (lt_trans h1_lt_am (lt_of_le_of_lt (ham_le_ap.trans hap_le_4a) ht))
  have hI1_le : (∫ t in Ioc 1 (a * (1 - η)), riemannThetaLeadIntegrand x t) ≤
      a * riemannThetaLeadIntegrand x (a * (1 - η)) := by
    have hle := setIntegral_mono_on (hint_all.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun t ht ↦ hmono ⟨ht.1, ht.2.trans (by nlinarith)⟩
        ⟨h1_lt_am, by nlinarith⟩ ht.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le h1_lt_am.le, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hnn_f _ h1_lt_am))
  have hI2_le : (∫ t in Ioc (a * (1 + η)) (4 * a), riemannThetaLeadIntegrand x t) ≤
      3 * a * riemannThetaLeadIntegrand x (a * (1 + η)) := by
    have hsub2 : Ioc (a * (1 + η)) (4 * a) ⊆ Ioi 1 :=
      fun t ht ↦ lt_of_lt_of_le h1_lt_am (ham_le_ap.trans ht.1.le)
    have hle := setIntegral_mono_on
      (hint_all.mono_set hsub2)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun t ht ↦ hanti (show a ≤ a * (1 + η) by nlinarith)
        (show a ≤ t by nlinarith [ht.1]) ht.1.le
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hap_le_4a, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (hnn_f _ (lt_of_lt_of_le h1_lt_am ham_le_ap)))
  have hI3_le : (∫ t in Ioi (4 * a), riemannThetaLeadIntegrand x t) ≤
      a * riemannThetaLeadIntegrand x (a * (1 + η)) := by
    have hub_int : IntegrableOn
        (fun t : ℝ ↦ riemannThetaLeadIntegrand x (4 * a) * Real.exp (4 * a) * Real.exp (-t))
        (Ioi (4 * a)) := (integrableOn_exp_neg_Ioi (4 * a)).const_mul _
    have hsub3 : Ioi (4 * a) ⊆ Ioi 1 := fun t ht ↦ lt_trans (by linarith : 1 < 4 * a) ht
    have hle := setIntegral_mono_on
      (hint_all.mono_set hsub3)
      hub_int measurableSet_Ioi fun t (ht : 4 * a < t) ↦ by
        have hft := riemannThetaLeadIntegrand_far_tail_le hx_pos hL4 ht.le
        rwa [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc] at hft
    rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one] at hle
    have hf4a : riemannThetaLeadIntegrand x (4 * a) ≤
        riemannThetaLeadIntegrand x (a * (1 + η)) :=
      hanti (show a ≤ a * (1 + η) by nlinarith) (show a ≤ 4 * a by linarith) hap_le_4a
    exact hle.trans (hf4a.trans (by
      nlinarith [hnn_f (a * (1 + η)) (lt_of_lt_of_le h1_lt_am ham_le_ap)]))
  rw [hsplit_int, hwin_eq]
  exact ⟨by linarith, by linarith⟩

private lemma riemannThetaLeadIntegrand_window_endpt_le
    {C_ph C_P x u : ℝ} (hC_ph : 0 ≤ C_ph) (hx16 : 16 ≤ x) (hL4 : 4 ≤ riemannThetaSaddleL x)
    (hln_10 : ‖Real.log x‖ ≤ 1 * ‖x ^ (1 / 10 : ℝ)‖)
    (hrem_lt1 : (C_P + C_ph) * (x + 1) * x ^ (-(6 / 5 : ℝ)) < 1)
    (heta4 : x ^ (-(2 / 5 : ℝ)) ≤ 1 / 4)
    (hu_eq : |u| = x ^ (-(2 / 5 : ℝ)))
    (hph : |saddlePhaseFun x u -
      (-(riemannThetaSaddleK x * u ^ 2 / 2) +
        (saddlePhasePolyR 3 x (riemannThetaSaddleL x)⁻¹).eval u)| ≤
      C_ph * (x + 1) * |u| ^ 4)
    (hP_ev : |(saddlePhasePolyR 3 x (riemannThetaSaddleL x)⁻¹).eval u| ≤
      C_P * (x + 1) * |u| ^ 3) :
    let a : ℝ := Real.exp (riemannThetaSaddleL x)
    riemannThetaLeadIntegrand x (a * (1 + u)) ≤
      riemannThetaLeadIntegrand x a *
        Real.exp 1 * Real.exp (-(1 / 2) * x ^ (1 / 10 : ℝ)) := by
  intro a
  have hx_pos : 0 < x := by linarith
  set L : ℝ := riemannThetaSaddleL x
  set η : ℝ := x ^ (-(2 / 5 : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hx_pos _
  have hfa_pos : 0 < riemannThetaLeadIntegrand x a := by
    rw [riemannThetaLeadIntegrand_def]; dsimp [a]; rw [Real.log_exp]; positivity
  have hu4 : |u| ≤ 1 / 4 := hu_eq ▸ heta4
  rw [riemannThetaLeadIntegrand_saddle_shift hx_pos hL4 hu4, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfa_pos.le
  have hrem_u : |(saddlePhasePolyR 3 x L⁻¹).eval u| + C_ph * (x + 1) * |u| ^ 4 ≤
      (C_P + C_ph) * (x + 1) * η ^ 3 := by
    rw [hu_eq] at hP_ev ⊢
    have hη4 : η ^ 4 ≤ η ^ 3 := pow_le_pow_of_le_one hη_pos.le (by linarith) (by omega)
    have h43 : C_ph * (x + 1) * η ^ 4 ≤ C_ph * (x + 1) * η ^ 3 :=
      mul_le_mul_of_nonneg_left hη4 (by positivity)
    linarith
  have hη3_eq : η ^ 3 = x ^ (-(6 / 5 : ℝ)) := by
    dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  rw [hη3_eq] at hrem_u
  have hK_eta : x ^ (1 / 10 : ℝ) ≤ riemannThetaSaddleK x * u ^ 2 := by
    have hu_sq : u ^ 2 = x ^ (-(4 / 5 : ℝ)) := by
      rw [← sq_abs, hu_eq]; dsimp [η]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hu_sq]
    have hKb := (riemannThetaSaddleK_bounds hx_pos).2.1
    have hL_le_10 : L ≤ x ^ (1 / 10 : ℝ) := by
      have hL_lt := riemannThetaSaddleL_lt_log (by linarith : 4 ≤ x)
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hln_10
      exact hL_lt.le.trans hln_10
    have hprod : x ^ (1 / 10 : ℝ) * x ^ (1 / 10 : ℝ) * x ^ (4 / 5 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have h1 : x ^ (1 / 10 : ℝ) ≤ (x / L) * x ^ (-(4 / 5 : ℝ)) := by
      rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 10 : ℝ),
        Real.rpow_pos_of_pos hx_pos (4 / 5 : ℝ)]
    exact h1.trans (mul_le_mul_of_nonneg_right hKb.le (by positivity))
  dsimp [L] at hrem_u
  have hph_up : saddlePhaseFun x u ≤
      -(riemannThetaSaddleK x * u ^ 2 / 2) +
        (saddlePhasePolyR 3 x (riemannThetaSaddleL x)⁻¹).eval u +
        C_ph * (x + 1) * |u| ^ 4 := by
    have := (abs_le.mp hph).2
    linarith
  have hev_le := le_abs_self ((saddlePhasePolyR 3 x (riemannThetaSaddleL x)⁻¹).eval u)
  linarith

/-- Saddle-window localization of `riemannThetaLeadMoment x` to `|u| ≤ x ^ (-2 / 5)`. -/
theorem isBigO_leadMoment_sub_saddleWindow (N : ℕ) :
    (fun x : ℝ ↦
      (riemannThetaLeadMoment x -
        Real.exp (riemannThetaSaddleL x) *
          riemannThetaLeadIntegrand x (Real.exp (riemannThetaSaddleL x)) *
          ∫ u in (-(x ^ (-(2 / 5 : ℝ))))..(x ^ (-(2 / 5 : ℝ))),
            Real.exp (saddlePhaseFun x u)) /
        riemannThetaPrefactor x) =O[atTop]
      (fun x : ℝ ↦ 1 / x ^ (N + 1)) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  obtain ⟨C_ph, hC_ph, hph_bd⟩ := exists_abs_saddlePhaseFun_sub_le 3 le_rfl
  obtain ⟨C_P, hC_P, hP_bd⟩ := exists_saddlePhasePolyR_bounds 3
  have hlog_o := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hrpow_t0 : Tendsto (fun x : ℝ ↦ (C_P + C_ph) * (x + 1) * x ^ (-(6 / 5 : ℝ)))
      atTop (𝓝 0) := by
    have hlin := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).add
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6 / 5))).const_mul (C_P + C_ph)
    rw [add_zero, mul_zero] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx1 : x * x ^ (-(6 / 5 : ℝ)) = x ^ (-(1 / 5 : ℝ)) := by
      calc
        x * x ^ (-(6 / 5 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(6 / 5 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_add hx]; norm_num
    rw [← hx1]; ring
  have heta_quarter : ∀ᶠ x : ℝ in atTop, x ^ (-(2 / 5 : ℝ)) ≤ 1 / 4 := by
    have ht := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)
    filter_upwards [(tendsto_order.mp ht).2 (1 / 4) (by norm_num)] with x hx
    exact hx.le
  have hbound : ∀ᶠ x : ℝ in atTop,
      |(riemannThetaLeadMoment x -
        Real.exp (riemannThetaSaddleL x) *
          riemannThetaLeadIntegrand x (Real.exp (riemannThetaSaddleL x)) *
          ∫ u in (-(x ^ (-(2 / 5 : ℝ))))..(x ^ (-(2 / 5 : ℝ))),
            Real.exp (saddlePhaseFun x u)) /
        riemannThetaPrefactor x| ≤
      5 * Real.exp 1 * x * Real.exp (-(1 / 2) * x ^ (1 / 10 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max X₀ 16), hlog_o.bound one_pos,
      (tendsto_order.mp hrpow_t0).2 1 one_pos, heta_quarter] with x hx hln_10 hrem_lt1 heta4
    have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans hx
    have hx_pos : 0 < x := by linarith
    set L : ℝ := riemannThetaSaddleL x
    set a : ℝ := Real.exp L
    set η : ℝ := x ^ (-(2 / 5 : ℝ))
    have hL4 : 4 ≤ L := hX₀ x ((le_max_left X₀ 16).trans hx)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hx_pos _
    obtain ⟨hdiff_nn, hdiff_ub⟩ := leadMoment_sub_window_endpoint_le hx_pos hL4 hη_pos heta4
    have hfa_pos : 0 < riemannThetaLeadIntegrand x a := by
      rw [riemannThetaLeadIntegrand_def]; dsimp [a]; rw [Real.log_exp]; positivity
    have hendpt : ∀ u : ℝ, |u| = η →
        riemannThetaLeadIntegrand x (a * (1 + u)) ≤
          riemannThetaLeadIntegrand x a *
            Real.exp 1 * Real.exp (-(1 / 2) * x ^ (1 / 10 : ℝ)) := fun u hu_eq ↦ by
      have hu4 : |u| ≤ 1 / 4 := hu_eq ▸ heta4
      exact riemannThetaLeadIntegrand_window_endpt_le hC_ph hx16 hL4 hln_10 hrem_lt1 heta4 hu_eq
        (hph_bd hx_pos hL4 hu4)
        ((hP_bd hx_pos.le (by positivity)
          ((inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ L)).trans_eq inv_one)).2
          (hu4.trans (by norm_num)))
    have hfm := hendpt (-η) (by rw [abs_neg, abs_of_pos hη_pos])
    have hfp := hendpt η (abs_of_pos hη_pos)
    rw [show a * (1 + -η) = a * (1 - η) by ring] at hfm
    have hsum_ub : riemannThetaLeadMoment x -
          a * riemannThetaLeadIntegrand x a * ∫ u in (-η)..η, Real.exp (saddlePhaseFun x u) ≤
        5 * a * riemannThetaLeadIntegrand x a *
          Real.exp 1 * Real.exp (-(1 / 2) * x ^ (1 / 10 : ℝ)) := by
      nlinarith [Real.exp_pos L]
    rw [abs_div, abs_of_nonneg hdiff_nn,
      abs_of_pos (riemannThetaPrefactor_pos hx_pos),
      ← riemannThetaPrefactor_eq_saddle_peak hx_pos]
    have hK_bounds := riemannThetaSaddleK_bounds hx_pos
    have hK_le : riemannThetaSaddleK x ≤ x ^ 2 := by
      have h1 := hK_bounds.2.2
      have h2 : (1 + L) * x / L ^ 2 ≤ x ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hL2 : 1 + L ≤ L ^ 2 := by nlinarith
        have hxx : x ≤ x ^ 2 := by nlinarith
        calc
          (1 + L) * x ≤ L ^ 2 * x := mul_le_mul_of_nonneg_right hL2 hx_pos.le
          _ ≤ L ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hxx (by positivity)
          _ = x ^ 2 * L ^ 2 := by ring
      exact h1.le.trans h2
    have hsqrt_ge : 1 / x ≤ Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) := by
      have h1 : 1 / x ^ 2 ≤ 2 * Real.pi / riemannThetaSaddleK x := by
        rw [div_le_div_iff₀ (by positivity) hK_bounds.1]; nlinarith [Real.pi_gt_three]
      calc
        1 / x = Real.sqrt (1 / x ^ 2) := by
          rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_sq hx_pos.le]
        _ ≤ Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) := Real.sqrt_le_sqrt h1
    calc
      (riemannThetaLeadMoment x -
          a * riemannThetaLeadIntegrand x a * ∫ u in (-η)..η, Real.exp (saddlePhaseFun x u)) /
          (a * riemannThetaLeadIntegrand x a * Real.sqrt (2 * Real.pi / riemannThetaSaddleK x))
        ≤ (5 * a * riemannThetaLeadIntegrand x a *
            Real.exp 1 * Real.exp (-(1 / 2) * x ^ (1 / 10 : ℝ))) /
            (a * riemannThetaLeadIntegrand x a * (1 / x)) := by
            refine div_le_div₀ (by positivity) hsum_ub (by positivity) ?_
            exact mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      _ = 5 * Real.exp 1 * x * Real.exp (-(1 / 2) * x ^ (1 / 10 : ℝ)) := by
            have ha_ne : a ≠ 0 := (Real.exp_pos L).ne'
            have hfa_ne : riemannThetaLeadIntegrand x a ≠ 0 := hfa_pos.ne'
            have hx_ne : x ≠ 0 := hx_pos.ne'
            field_simp [ha_ne, hfa_ne, hx_ne]
  have hexp_O := isBigO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 10) (N + 2)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans
    (((Asymptotics.isBigO_refl (fun x : ℝ ↦ 5 * Real.exp 1 * x) atTop).mul hexp_O).trans ?_)
  · filter_upwards [hbound, eventually_ge_atTop 1] with x hbx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    simpa [neg_mul] using hbx
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5 * Real.exp 1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with x hx1
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ']
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hxp_ne : x ^ (N + 1) ≠ 0 := pow_ne_zero _ hx_ne
    field_simp [hx_ne, hxp_ne]
    exact le_rfl

/-- Polynomial growth bound `|(truncExpPoly J (saddlePhasePolyR D x ε)).coeff i| ≤ C * x ^ (i / 3)`
for `x ≥ 1` and `ε ∈ [0, 1]`. -/
theorem exists_truncExpPoly_saddlePhasePolyR_coeff_bound (D J i : ℕ) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∀ {x ε : ℝ}, 1 ≤ x → 0 ≤ ε → ε ≤ 1 →
      |(Polynomial.truncExpPoly J (saddlePhasePolyR D x ε)).coeff i| ≤ C_Q * x ^ (i / 3) := by
  obtain ⟨C_P, hC_P, hP_bd⟩ := exists_saddlePhasePolyR_bounds D
  let B : ℝ := 2 * (D + 1 : ℝ) * C_P
  have hB_nn : 0 ≤ B := by positivity
  have hpow : ∀ (m k : ℕ) {x ε : ℝ}, 1 ≤ x → 0 ≤ ε → ε ≤ 1 →
      (k < 3 * m → ((saddlePhasePolyR D x ε) ^ m).coeff k = 0) ∧
        |((saddlePhasePolyR D x ε) ^ m).coeff k| ≤ B ^ m * x ^ m := by
    intro m
    induction m with
    | zero =>
      intro k x ε _ _ _
      refine ⟨fun h ↦ by omega, ?_⟩
      rcases k with _ | k <;> simp [Polynomial.coeff_one]
    | succ m ih =>
      intro k x ε hx1 hε0 hε1
      have hdegP : (saddlePhasePolyR D x ε).natDegree ≤ D := by
        rw [saddlePhasePolyR_def]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun r hr ↦
          (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp hr).2⟩
      have hP0 : ∀ r < 3, (saddlePhasePolyR D x ε).coeff r = 0 := fun r hr3 ↦ by
        rw [saddlePhasePolyR_def, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbr : b ≠ r := by have := (Finset.mem_Icc.mp hb).1; omega
        rw [Polynomial.coeff_monomial_apply]; simp only [hbr, ↓reduceIte]
      rw [pow_succ', Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine ⟨fun hlt ↦ Finset.sum_eq_zero fun r hr ↦ ?_, ?_⟩
      · have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hr3 : r < 3
        · rw [hP0 r hr3, zero_mul]
        · rw [(ih (k - r) hx1 hε0 hε1).1 (by omega), mul_zero]
      · have hsub : (∑ r ∈ Finset.range (k + 1),
            (saddlePhasePolyR D x ε).coeff r *
              ((saddlePhasePolyR D x ε) ^ m).coeff (k - r)) =
            ∑ r ∈ Finset.range (min k D + 1),
              (saddlePhasePolyR D x ε).coeff r *
                ((saddlePhasePolyR D x ε) ^ m).coeff (k - r) := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot ↦ ?_).symm
          have hrD : D < r := by
            rw [Finset.mem_range] at hr hnot; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegP.trans_lt hrD), zero_mul]
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ r ∈ Finset.range (min k D + 1),
            |(saddlePhasePolyR D x ε).coeff r *
              ((saddlePhasePolyR D x ε) ^ m).coeff (k - r)| ≤
            (2 * C_P * x) * (B ^ m * x ^ m) := by
          intro r _
          rw [abs_mul]
          have hc1 := (hP_bd (zero_le_one.trans hx1) hε0 hε1).1 r
          have hc1' : |(saddlePhasePolyR D x ε).coeff r| ≤ 2 * C_P * x := by nlinarith
          exact mul_le_mul hc1' (ih (k - r) hx1 hε0 hε1).2 (abs_nonneg _) (by positivity)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcard : ((min k D + 1 : ℕ) : ℝ) ≤ D + 1 := by
          exact_mod_cast Nat.succ_le_succ (min_le_right k D)
        calc
          ((min k D + 1 : ℕ) : ℝ) * ((2 * C_P * x) * (B ^ m * x ^ m))
            ≤ (D + 1 : ℝ) * ((2 * C_P * x) * (B ^ m * x ^ m)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = B ^ (m + 1) * x ^ (m + 1) := by dsimp [B]; rw [pow_succ', pow_succ']; ring
  refine ⟨∑ m ∈ Finset.range (J + 1), ((m.factorial : ℝ)⁻¹ * B ^ m), by positivity,
    fun {x ε} hx1 hε0 hε1 ↦ ?_⟩
  rw [Polynomial.truncExpPoly_def, Polynomial.finsetSum_coeff, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [Polynomial.coeff_C_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ)⁻¹)]
  by_cases hlt : i < 3 * m
  · rw [(hpow m i hx1 hε0 hε1).1 hlt, abs_zero, mul_zero]; positivity
  · have hm_le : m ≤ i / 3 := by omega
    have h1 := (hpow m i hx1 hε0 hε1).2
    calc
      (m.factorial : ℝ)⁻¹ * |((saddlePhasePolyR D x ε) ^ m).coeff i|
        ≤ (m.factorial : ℝ)⁻¹ * (B ^ m * x ^ m) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (m.factorial : ℝ)⁻¹ * (B ^ m * x ^ (i / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hm_le) (by positivity))
            (by positivity)
      _ = (m.factorial : ℝ)⁻¹ * B ^ m * x ^ (i / 3) := by ring


end
