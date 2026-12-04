/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.DiscMoebius

import PaperLib.Analysis.Complex.SmirnovDomains.HardyOneStolz
import Mathlib.Analysis.Complex.JensenFormula

/-!
# $H^1(\mathbb{D})$ Möbius Pullbacks and Szegő–Jensen Circle Vanishing

Building on `PaperLib.Analysis.Complex.SmirnovDomains.DiscMoebius` and
`PaperLib.Analysis.Complex.SmirnovDomains.HardyOneStolz`, this module establishes (under standard
Lean
axioms):

1. `PaperLib.SmirnovDomains.ae_tendsto_unitDiscRadialLimit_comp_unitDiscMoebiusPos` and
   `PaperLib.SmirnovDomains.ae_unitDiscRadialLimit_comp_unitDiscMoebiusPos`: for every $F \in
   H^1(\mathbb{D})$ and
   $w \in \mathbb{D}$, $F(m_w(r e^{it})) \to F^*(e^{i\theta_w(t)})$ as $r \to 1^-$ for Lebesgue
   almost every $t \in \mathbb{R}$.
2. `PaperLib.SmirnovDomains.circleAverage_log_norm_one_add_conj_mul`:
   $\int_0^{2\pi} \log \|1 + \overline{w} e^{it}\|\,dt = 0$ whenever $w \in \mathbb{D}$.

## Main results

* `PaperLib.SmirnovDomains.ae_tendsto_unitDiscRadialLimit_comp_unitDiscMoebiusPos`,
  `PaperLib.SmirnovDomains.ae_unitDiscRadialLimit_comp_unitDiscMoebiusPos`: Möbius
  pullback of $H^1(\mathbb{D})$ radial boundary limits.
* `PaperLib.SmirnovDomains.circleAverage_log_norm_one_add_conj_mul`: Szegő–Jensen
  vanishing circle average of $\log \|1 + \overline{w} e^{it}\|$.

## References

* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 2.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 6–7.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

private lemma unitCircleCurve_add_two_pi_pb (t : ℝ) :
    unitCircleCurve (t + 2 * Real.pi) = unitCircleCurve t := by
  rw [unitCircleCurve_apply, unitCircleCurve_apply]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma ae_periodic_restrict_Icc_to_volume {p : ℝ → Prop}
    (hp_per : ∀ θ : ℝ, p (θ + 2 * Real.pi) ↔ p θ)
    (hp : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))), p θ) :
    ∀ᵐ θ ∂volume, p θ := by
  have hp_int : ∀ k : ℤ, volume ({θ : ℝ | ¬ p θ} ∩ Icc ((k : ℝ) * (2 * Real.pi))
      (((k : ℝ) + 1) * (2 * Real.pi))) = 0 := fun k ↦ by
    have h0 : volume ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hp
      refine measure_mono_null (fun θ hθ ↦ ?_) hp
      simpa only [mem_ofPred_eq, not_imp] using ⟨hθ.2, hθ.1⟩
    have hnat : ∀ (n : ℕ) (θ : ℝ), p (θ + (n : ℝ) * (2 * Real.pi)) ↔ p θ := fun n ↦ by
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        push_cast
        rw [show θ + ((n : ℝ) + 1) * (2 * Real.pi) =
            (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, hp_per, ih]
    have hneg : ∀ (n : ℕ) (θ : ℝ), p (θ - (n : ℝ) * (2 * Real.pi)) ↔ p θ := fun n ↦ by
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
        intro θ
        push_cast
        rw [← hp_per (θ - ((n : ℝ) + 1) * (2 * Real.pi)),
          show θ - ((n : ℝ) + 1) * (2 * Real.pi) + 2 * Real.pi =
            θ - (n : ℝ) * (2 * Real.pi) by ring, ih]
    have hper_k : ∀ θ : ℝ, p (θ + (k : ℝ) * (2 * Real.pi)) ↔ p θ := fun θ ↦ by
      cases k with
      | ofNat n => simpa using hnat n θ
      | negSucc n =>
        have h := hneg (n + 1) θ
        push_cast at h ⊢
        rwa [show θ + -((n : ℝ) + 1) * (2 * Real.pi) =
            θ - ((n : ℝ) + 1) * (2 * Real.pi) by ring]
    have himg : (fun θ : ℝ ↦ θ + (k : ℝ) * (2 * Real.pi)) ''
        ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) =
        {θ : ℝ | ¬ p θ} ∩ Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨(hper_k x).not.mpr hx1, by linarith [hx2.1], by linarith [hx2.2]⟩
      · rintro ⟨hy1, hy2⟩
        refine ⟨y - (k : ℝ) * (2 * Real.pi), ⟨?_, by linarith [hy2.1], by linarith [hy2.2]⟩,
          by ring⟩
        have hy1' : ¬ p y := hy1
        exact (hper_k (y - (k : ℝ) * (2 * Real.pi))).not.mp
          (by simpa only [sub_add_cancel] using hy1')
    rw [← himg]
    have hpre : (fun θ : ℝ ↦ θ + (k : ℝ) * (2 * Real.pi)) ''
        ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) =
        (fun y : ℝ ↦ y + (-(k : ℝ) * (2 * Real.pi))) ⁻¹'
          ({θ : ℝ | ¬ p θ} ∩ Icc (0 : ℝ) (2 * Real.pi)) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [mem_preimage, add_assoc, add_neg_cancel, add_zero, neg_mul] using hx
      · intro hy
        exact ⟨y + (-(k : ℝ) * (2 * Real.pi)), hy, by ring⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right, h0]
  have hcov : {θ : ℝ | ¬ p θ} = ⋃ k : ℤ,
      {θ : ℝ | ¬ p θ} ∩ Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi)) := by
    ext θ
    refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
    · refine mem_iUnion.mpr ⟨Int.floor (θ / (2 * Real.pi)), hθ, ?_, ?_⟩
      · exact (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
      · exact (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _) |>.le
    · obtain ⟨_, h, _⟩ := mem_iUnion.mp hθ
      exact h
  rw [ae_iff, hcov]
  exact measure_iUnion_null hp_int

private lemma tendsto_unitDiscMoebiusPos_diskStolzAngle
    {w : ℂ} (hw : w ∈ unitDisc) (t : ℝ) :
    Tendsto (fun r : ℝ ↦ unitDiscMoebiusPos w (scaledCircleCurve r t))
      (nhdsWithin (1 : ℝ) (Iio 1))
      (nhdsWithin (unitCircleCurve (moebiusBoundaryAngle w t))
        (diskStolzAngle (Real.pi / 4) (1 / 2)
          (unitCircleCurve (moebiusBoundaryAngle w t)))) := by
  set ζ : ℂ := unitCircleCurve t
  set ξ : ℂ := unitCircleCurve (moebiusBoundaryAngle w t)
  have hξ_eq : ξ = unitDiscMoebiusPos w ζ := unitCircleCurve_moebiusBoundaryAngle hw t
  have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  have hξ_norm : ‖ξ‖ = 1 := norm_unitCircleCurve _
  have hu_ne : 1 + starRingEnd ℂ w * ζ ≠ 0 := unitDiscMoebiusPos_denom_ne_zero hw hζ_cl
  have hconj_z : 1 + w * starRingEnd ℂ ζ ≠ 0 := by
    have h1 : 1 + w * starRingEnd ℂ ζ = starRingEnd ℂ (1 + starRingEnd ℂ w * ζ) := by
      simp [map_add, map_mul]
    rw [h1]
    exact starRingEnd_apply (R := ℂ) _ ▸ map_ne_zero (starRingEnd ℂ) |>.mpr hu_ne
  let q : ℝ → ℂ := fun r ↦
    ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) /
      ((1 + starRingEnd ℂ w * scaledCircleCurve r t) * (1 + w * starRingEnd ℂ ζ))
  have hsc_tend : Tendsto (fun r : ℝ ↦ scaledCircleCurve r t)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 ζ) := by
    have h1 : Tendsto (fun r : ℝ ↦ ((r : ℂ) * ζ)) (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 ζ) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
        tendsto_const_nhds
    simpa [scaledCircleCurve_apply, ζ, unitCircleCurve_apply] using h1
  have hz_tend : Tendsto (fun r : ℝ ↦ unitDiscMoebiusPos w (scaledCircleCurve r t))
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 ξ) := by
    rw [hξ_eq]
    exact (continuousOn_unitDiscMoebiusPos hw ζ hζ_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsc_tend
        (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          rw [mem_closedBall_zero_iff, norm_scaledCircleCurve hr.1.le]
          exact hr.2.le))
  have h_quot : ∀ r ∈ Ioo (0 : ℝ) 1,
      (1 - unitDiscMoebiusPos w (scaledCircleCurve r t) / ξ) / ((1 - r : ℝ) : ℂ) = q r := by
    intro r hr
    have hr_cl : scaledCircleCurve r t ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_scaledCircleCurve hr.1.le]; exact hr.2.le
    have hur_ne : 1 + starRingEnd ℂ w * scaledCircleCurve r t ≠ 0 :=
      unitDiscMoebiusPos_denom_ne_zero hw hr_cl
    have hξ_ne : ξ ≠ 0 := by rw [← norm_pos_iff, hξ_norm]; exact zero_lt_one
    have h1mr_ne : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hr.2).ne'
    have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitCircleCurve, one_pow,
        Complex.ofReal_one]
    have hξ_mul : ξ * (1 + starRingEnd ℂ w * ζ) = ζ * (1 + w * starRingEnd ℂ ζ) := by
      rw [hξ_eq, unitDiscMoebiusPos_def, div_mul_cancel₀ _ hu_ne]
      calc w + ζ = w * (ζ * starRingEnd ℂ ζ) + ζ := by rw [hζ_conj, mul_one]
        _ = ζ * (1 + w * starRingEnd ℂ ζ) := by ring
    have hconj_w : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsc_eq : scaledCircleCurve r t = (r : ℂ) * ζ := by
      simp [scaledCircleCurve_apply, ζ, unitCircleCurve_apply]
    have hdiff_eq : ξ - unitDiscMoebiusPos w (scaledCircleCurve r t) =
        ζ * ((1 - r : ℝ) : ℂ) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) /
          ((1 + starRingEnd ℂ w * ζ) * (1 + starRingEnd ℂ w * scaledCircleCurve r t)) := by
      have hu_ne' : 1 + ζ * starRingEnd ℂ w ≠ 0 := by rw [mul_comm]; exact hu_ne
      have hur_ne' : 1 + ζ * starRingEnd ℂ w * (r : ℂ) ≠ 0 := by
        rw [show ζ * starRingEnd ℂ w * (r : ℂ) =
          starRingEnd ℂ w * ((r : ℂ) * ζ) by ring, ← hsc_eq]
        exact hur_ne
      rw [hξ_eq, unitDiscMoebiusPos_def, unitDiscMoebiusPos_def, hsc_eq]
      field_simp [hu_ne', hur_ne']
      push_cast
      rw [← hconj_w]
      ring
    calc (1 - unitDiscMoebiusPos w (scaledCircleCurve r t) / ξ) / ((1 - r : ℝ) : ℂ)
        = (ξ - unitDiscMoebiusPos w (scaledCircleCurve r t)) / (ξ * ((1 - r : ℝ) : ℂ)) := by
          field_simp [hξ_ne, h1mr_ne]
      _ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (ζ * (1 + w * starRingEnd ℂ ζ)) /
            ((1 + starRingEnd ℂ w * scaledCircleCurve r t) * (1 + w * starRingEnd ℂ ζ) *
              (ξ * (1 + starRingEnd ℂ w * ζ))) := by
          rw [hdiff_eq]
          field_simp [hξ_ne, h1mr_ne, hu_ne, hur_ne, hconj_z]
      _ = q r := by
          rw [← hξ_mul]
          dsimp [q]
          field_simp [hξ_ne, hu_ne, hur_ne, hconj_z]
  let c : ℝ := (1 - ‖w‖ ^ 2) / ‖1 + starRingEnd ℂ w * ζ‖ ^ 2
  have hc_pos : 0 < c := by
    have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_unitDisc_iff.mp hw]
    have hden : 0 < ‖1 + starRingEnd ℂ w * ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    exact div_pos hw1 hden
  have hden_lim : (1 + starRingEnd ℂ w * ζ) * (1 + w * starRingEnd ℂ ζ) =
      ((‖1 + starRingEnd ℂ w * ζ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : 1 + w * starRingEnd ℂ ζ = starRingEnd ℂ (1 + starRingEnd ℂ w * ζ) := by
      simp [map_add, map_mul]
    rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq_tend : Tendsto q (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (c : ℂ)) := by
    have hprod_ne : (1 + starRingEnd ℂ w * ζ) * (1 + w * starRingEnd ℂ ζ) ≠ 0 :=
      mul_ne_zero hu_ne hconj_z
    have ht := (tendsto_const_nhds (x := ((1 - ‖w‖ ^ 2 : ℝ) : ℂ))).div
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hsc_tend)).mul tendsto_const_nhds) hprod_ne
    refine ht.congr' (Eventually.of_forall fun r ↦ rfl) |>.mono_right (le_of_eq ?_)
    congr 1
    rw [hden_lim]
    dsimp [c]
    push_cast
    rfl
  have harg_tend : Tendsto (fun r ↦ Complex.arg (q r)) (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0) := by
    have harg_c : Complex.arg (c : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hc_pos.le
    rw [← harg_c]
    exact (Complex.continuousAt_arg (Or.inl hc_pos)).tendsto.comp hq_tend
  have hnorm_tend : Tendsto (fun r ↦ ‖unitDiscMoebiusPos w (scaledCircleCurve r t)‖)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 1) := by
    simpa [hξ_norm] using hz_tend.norm
  have hre_tend : Tendsto (fun r ↦ -(q r).re + (1 - r) * ‖q r‖ ^ 2)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (-c)) := by
    have h1 : Tendsto (fun r ↦ -(q r).re) (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (-c)) := by
      simpa using (Complex.continuous_re.tendsto (c : ℂ) |>.comp hq_tend).neg
    have h2 : Tendsto (fun r : ℝ ↦ (1 - r) * ‖q r‖ ^ 2)
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds)).mul ((hq_tend.norm).pow 2)
    simpa using h1.add h2
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    harg_tend (Ioo_mem_nhds (by linarith [Real.pi_pos] : -(Real.pi / 4) < 0)
      (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 4)),
    hnorm_tend (Ioi_mem_nhds (by norm_num : (1 : ℝ) - 1 / 2 < 1)),
    hre_tend (Iio_mem_nhds (neg_neg_of_pos hc_pos))] with r hr harg hnorm hre
  have hsc_disc : scaledCircleCurve r t ∈ unitDisc := scaledCircleCurve_mem_unitDisc hr.1.le hr.2 t
  have hz_ball : unitDiscMoebiusPos w (scaledCircleCurve r t) ∈ ball (0 : ℂ) 1 :=
    unitDisc_eq_ball ▸ mapsTo_unitDisc_unitDiscMoebiusPos hw hsc_disc
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hq_eq := h_quot r hr
  have harg_eq : Complex.arg (1 - unitDiscMoebiusPos w (scaledCircleCurve r t) / ξ) =
      Complex.arg (q r) := by
    have h1 : 1 - unitDiscMoebiusPos w (scaledCircleCurve r t) / ξ = ((1 - r : ℝ) : ℂ) * q r := by
      rw [← hq_eq, mul_div_cancel₀ _ (by exact_mod_cast h1mr.ne')]
    rw [h1, Complex.arg_real_mul _ h1mr]
  have hdist_half : ‖unitDiscMoebiusPos w (scaledCircleCurve r t) - ξ / 2‖ < 1 / 2 := by
    have hsub_id : ‖unitDiscMoebiusPos w (scaledCircleCurve r t) - ξ / 2‖ ^ 2 =
        1 / 4 + (1 - r) * (-(q r).re + (1 - r) * ‖q r‖ ^ 2) := by
      set u := 1 - unitDiscMoebiusPos w (scaledCircleCurve r t) / ξ
      have hu_eq : u = ((1 - r : ℝ) : ℂ) * q r := by
        rw [← hq_eq, mul_div_cancel₀ _ (by exact_mod_cast h1mr.ne')]
      have hu_nsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hu_sq : ‖(1 / 2 : ℂ) - u‖ ^ 2 = 1 / 4 - u.re + ‖u‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat, Complex.sub_im,
          Complex.one_im, zero_div, zero_sub]
        linarith [hu_nsq]
      have hscale : ‖unitDiscMoebiusPos w (scaledCircleCurve r t) - ξ / 2‖ = ‖(1 / 2 : ℂ) - u‖ := by
        have hmul : ξ * ((1 / 2 : ℂ) - u) =
            unitDiscMoebiusPos w (scaledCircleCurve r t) - ξ / 2 := by
          dsimp [u]
          have hξ_ne : ξ ≠ 0 := by rw [← norm_pos_iff, hξ_norm]; exact zero_lt_one
          field_simp [hξ_ne]
          ring
        rw [← hmul, norm_mul, hξ_norm, one_mul]
      rw [hscale, hu_sq, hu_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mr.le, mul_pow]
      ring
    have hlt_sq : ‖unitDiscMoebiusPos w (scaledCircleCurve r t) - ξ / 2‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [hsub_id]
      have hneg : (1 - r) * (-(q r).re + (1 - r) * ‖q r‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg h1mr hre
      linarith
    exact (abs_lt_of_sq_lt_sq' hlt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
  rw [mem_diskStolzAngle_iff]
  exact ⟨hz_ball, abs_lt.mpr ⟨by linarith [harg_eq, harg.1], by linarith [harg_eq, harg.2]⟩,
    hnorm, hdist_half⟩

/-- **Möbius pullback of $H^1(\mathbb{D})$ radial boundary values**: for any $F \in H^1(\mathbb{D})$
and $w \in \mathbb{D}$, $F(m_w(r e^{it})) \to F^*(e^{i \theta_w(t)})$ as $r \to 1^-$ for
Lebesgue-almost every $t \in \mathbb{R}$. -/
theorem ae_tendsto_unitDiscRadialLimit_comp_unitDiscMoebiusPos
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {w : ℂ} (hw : w ∈ unitDisc) :
    ∀ᵐ t ∂volume,
      Tendsto (fun r : ℝ ↦ F (unitDiscMoebiusPos w (scaledCircleCurve r t)))
        (nhdsWithin (1 : ℝ) (Iio 1))
        (𝓝 (unitDiscRadialLimit F (moebiusBoundaryAngle w t))) := by
  have h_ang_Icc := ae_hasAngularLimitAt_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd
  have h_ang_vol : ∀ᵐ θ ∂volume, ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ ρ > 0,
      Tendsto F (nhdsWithin (unitCircleCurve θ) (diskStolzAngle α ρ (unitCircleCurve θ)))
        (𝓝 (unitDiscRadialLimit F θ)) := by
    refine ae_periodic_restrict_Icc_to_volume (fun θ ↦ ?_) h_ang_Icc
    have huc : unitCircleCurve (θ + 2 * Real.pi) = unitCircleCurve θ :=
      unitCircleCurve_add_two_pi_pb θ
    have hlim : unitDiscRadialLimit F (θ + 2 * Real.pi) = unitDiscRadialLimit F θ := by
      simp only [unitDiscRadialLimit_def]
      congr 1
      funext r
      rw [scaledCircleCurve_apply, scaledCircleCurve_apply, ← unitCircleCurve_apply,
        ← unitCircleCurve_apply, huc]
    rw [huc, hlim]
  filter_upwards [ae_comp_moebiusBoundaryAngle hw h_ang_vol] with t ht
  exact (ht (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ (1 / 2)
    (by norm_num)).comp (tendsto_unitDiscMoebiusPos_diskStolzAngle hw t)

/-- Almost-everywhere identification of the radial limit of $F \circ m_w$ with
$F^* \circ \theta_w$. -/
theorem ae_unitDiscRadialLimit_comp_unitDiscMoebiusPos
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {w : ℂ} (hw : w ∈ unitDisc) :
    ∀ᵐ t ∂volume,
      unitDiscRadialLimit (fun z ↦ F (unitDiscMoebiusPos w z)) t =
        unitDiscRadialLimit F (moebiusBoundaryAngle w t) := by
  filter_upwards [ae_tendsto_unitDiscRadialLimit_comp_unitDiscMoebiusPos hF_diff hF_bd hw] with
    t ht
  exact unitDiscRadialLimit_eq_of_tendsto ht

/-- Szegő–Jensen integral vanishing for the Möbius denominator:
$\int_0^{2\pi} \log \|1 + \overline{w} e^{it}\|\,dt = 0$ whenever $w \in \mathbb{D}$. -/
theorem circleAverage_log_norm_one_add_conj_mul {w : ℂ} (hw : w ∈ unitDisc) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖1 + starRingEnd ℂ w * unitCircleCurve t‖ = 0 := by
  let g : ℂ → ℂ := fun z ↦ 1 + starRingEnd ℂ w * z
  have hg_an : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) |(1 : ℝ)|) :=
    (((differentiable_const (1 : ℂ)).add
      (differentiable_id.const_mul _)).differentiableOn.analyticOnNhd isOpen_univ).mono
      (subset_univ _)
  have hg_nz : ∀ u ∈ closedBall (0 : ℂ) |(1 : ℝ)|, g u ≠ 0 := fun u hu ↦
    unitDiscMoebiusPos_denom_ne_zero hw (by simpa only [abs_one] using hu)
  have havg := hg_an.circleAverage_log_norm_of_ne_zero hg_nz
  rw [Real.circleAverage_def] at havg
  have h0 : (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖1 + starRingEnd ℂ w * unitCircleCurve t‖ = 0 := by
    simpa only [g, mul_zero, add_zero, norm_one, Real.log_one, smul_eq_mul,
      ← unitCircleCurve_eq_circleMap] using havg
  exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero Real.two_pi_pos.ne')

end PaperLib.SmirnovDomains
