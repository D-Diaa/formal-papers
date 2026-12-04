module

public import PaperLib.Geometry.Convex.Schmuckenschlager.Asymptotics

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Negative-Power Integrability and Euclidean-Ball Asymptotics for Autoconvolutions

This module derives the main consequences of Schmuckenschläger's distribution-function limit
theorem: $L^1$ integrability of `x ↦ (autoconvolution Ω x) ^ (-d)` on `Ω + Ω` for
`d < 2 / (dim E + 1)`, strict positivity of the Schmuckenschläger limit on Euclidean balls
`ball c R`, and a non-constancy witness `Convex.exists_tendsto_volume_sublevel_autoconvolution_ne`
separating the unit ball from the degenerate singleton `{0}`.

## Main declarations

- **Negative-power integrability**: `Convex.integrableOn_autoconvolution_rpow_neg`.
- **Euclidean-ball asymptotics & non-constancy**:
  `Convex.tendsto_volume_sublevel_autoconvolution_ball`,
  `Convex.exists_tendsto_volume_sublevel_autoconvolution_ne`.
-/

public section

open MeasureTheory Metric Module Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

section BallAndIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Negative-power integrability of convex autoconvolutions**: for any bounded convex set
`Ω ⊆ E` and any exponent `d < 2 / (dim E + 1)`, the function `x ↦ (autoconvolution Ω x) ^ (-d)`
is integrable on `Ω + Ω`. -/
theorem integrableOn_autoconvolution_rpow_neg {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {d : ℝ} (hd : d < 2 / ((Module.finrank ℝ E : ℝ) + 1)) :
    IntegrableOn (fun x : E ↦ (autoconvolution Ω x) ^ (-d)) (Ω + Ω) volume := by
  have hΩ_fin : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hadd_fin : volume (Ω + Ω) ≠ ⊤ := (hΩ_bdd.add hΩ_bdd).measure_lt_top.ne
  have hω_meas : Measurable (autoconvolution Ω) :=
    measurable_autoconvolution (hΩ_conv.nullMeasurableSet volume)
  let μ : Measure E := volume.restrict (Ω + Ω)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using lt_top_iff_ne_top.mpr hadd_fin⟩
  rcases le_or_gt d 0 with hd0 | hd_pos
  · refine Integrable.mono' (integrable_const ((volume.real Ω) ^ (-d)))
      (hω_meas.pow_const (-d)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (autoconvolution_nonneg _ _) _)]
    exact Real.rpow_le_rpow (autoconvolution_nonneg _ _) (autoconvolution_le_volume_real hΩ_fin x)
      (neg_nonneg.mpr hd0)
  obtain ⟨K, hK_pos, hsub_le⟩ := exists_volume_sublevel_autoconvolution_le hΩ_conv hΩ_bdd
  let p : ℝ := 2 / ((Module.finrank ℝ E : ℝ) + 1)
  have hμ_sub (t : ℝ) (ht : 0 < t) :
      μ {x : E | autoconvolution Ω x < t} ≤ ENNReal.ofReal (K * t ^ p) := by
    dsimp only [μ]
    rw [Measure.restrict_apply (show MeasurableSet {x : E | autoconvolution Ω x < t} from
        hω_meas measurableSet_Iio),
      show {x : E | autoconvolution Ω x < t} ∩ (Ω + Ω) = {x ∈ Ω + Ω | autoconvolution Ω x < t} by
        ext x; simp [and_comm],
      ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hadd_fin
        (measure_mono (s := {x ∈ Ω + Ω | autoconvolution Ω x < t}) (fun _ h ↦ h.1)))]
    exact ENNReal.ofReal_le_ofReal (hsub_le t ht)
  have hae_pos : ∀ᵐ x ∂μ, 0 < autoconvolution Ω x := by
    have h0 : μ {x : E | autoconvolution Ω x = 0} = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
      refine le_antisymm ?_ measureReal_nonneg
      have hlim : Tendsto (fun k : ℕ ↦ K * ((1 : ℝ) / ((k : ℝ) + 1)) ^ p) atTop (𝓝 0) := by
        simpa [one_div, Real.zero_rpow (by positivity : p ≠ 0)] using
          tendsto_const_nhds.mul (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            tendsto_const_nhds).inv_tendsto_atTop.rpow_const (Or.inr (by positivity : 0 ≤ p)))
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK_pos.le (Real.rpow_nonneg hk.le _)) <|
          (measure_mono (s := {x : E | autoconvolution Ω x = 0}) fun x hx ↦ by
            rw [mem_ofPred_eq] at hx ⊢; rw [hx]; exact hk).trans (hμ_sub _ hk)
    exact ae_iff.mpr <| measure_mono_null (fun x hx ↦
      le_antisymm (not_lt.mp hx) (autoconvolution_nonneg _ _)) h0
  let f : E → ℝ := fun x ↦ (autoconvolution Ω x)⁻¹
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (autoconvolution_nonneg _ _))
    hω_meas.inv.aemeasurable hd_pos
  have hlt_top : ∫⁻ x, ENNReal.ofReal (f x ^ d) ∂μ < ⊤ := by
    rw [hlayer]; refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine lt_of_le_of_lt ((lintegral_mono_set (s := Ioi 0) (t := Ioo 0 1 ∪ Ici 1)
        (fun t (ht : 0 < t) ↦ (lt_or_ge t 1).imp (fun hlt ↦ ⟨ht, hlt⟩) id)).trans
      (lintegral_union_le _ _ _)) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · let M0 : ℝ := μ.real univ
      have hint1 : IntegrableOn (fun t : ℝ ↦ M0 * t ^ (d - 1)) (Ioo 0 1) volume :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul M0
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
        (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg measureReal_nonneg
            (Real.rpow_nonneg (Set.mem_Ioo.mp ht).1.le _))]) hint1.hasFiniteIntegral)
      calc μ {x | t < f x} * ENNReal.ofReal (t ^ (d - 1))
          ≤ ENNReal.ofReal M0 * ENNReal.ofReal (t ^ (d - 1)) := by
            gcongr; dsimp [M0]; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact measure_mono (subset_univ _)
        _ = ENNReal.ofReal (M0 * t ^ (d - 1)) := (ENNReal.ofReal_mul measureReal_nonneg).symm
    · rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      have hint2 : IntegrableOn (fun t : ℝ ↦ K * t ^ (d - 1 - p)) (Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul K
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
        (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg hK_pos.le
            (Real.rpow_nonneg (zero_lt_one.trans ht).le _))]) hint2.hasFiniteIntegral)
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hsub : {x : E | t < f x} ⊆ {x : E | autoconvolution Ω x < t⁻¹} := fun x hx ↦ by
        rw [mem_ofPred_eq] at hx ⊢
        have hpos : 0 < autoconvolution Ω x := by
          by_contra hle; push Not at hle
          have h0 := le_antisymm hle (autoconvolution_nonneg _ _)
          dsimp [f] at hx; rw [h0, inv_zero] at hx; linarith
        exact (lt_inv_comm₀ ht_pos hpos).mp hx
      calc μ {x | t < f x} * ENNReal.ofReal (t ^ (d - 1))
          ≤ ENNReal.ofReal (K * (t⁻¹) ^ p) * ENNReal.ofReal (t ^ (d - 1)) := by
            gcongr; exact (measure_mono hsub).trans (hμ_sub t⁻¹ (inv_pos.mpr ht_pos))
        _ = ENNReal.ofReal (K * (t⁻¹) ^ p * t ^ (d - 1)) :=
            (ENNReal.ofReal_mul
              (mul_nonneg hK_pos.le (Real.rpow_nonneg (inv_nonneg.mpr ht_pos.le) _))).symm
        _ = ENNReal.ofReal (K * t ^ (d - 1 - p)) := by
            congr 1; rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, mul_assoc,
              ← Real.rpow_add ht_pos]; ring_nf
  refine ⟨(hω_meas.pow_const (-d)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; convert hlt_top using 1
  refine lintegral_congr_ae ?_; filter_upwards [hae_pos] with x hx
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (autoconvolution_nonneg _ _) _),
    Real.rpow_neg hx.le, ← Real.inv_rpow hx.le]

/-- **Euclidean-ball distribution asymptotics**: for every nontrivial finite-dimensional real inner
product space `E`, center `c : E`, and radius `R > 0`, the Schmuckenschläger limit of `ball c R` is
strictly positive. -/
theorem tendsto_volume_sublevel_autoconvolution_ball [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun t : ℝ ↦
        volume.real {x ∈ ball c R + ball c R | autoconvolution (ball c R) x < t} /
          t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨C, _, hlim⟩ :=
    exists_tendsto_volume_sublevel_autoconvolution (convex_ball c R) isBounded_ball
  obtain ⟨c₂, hc₂_pos, hball_le⟩ := autoconvolution_ball_le (E := E)
  set n : ℕ := Module.finrank ℝ E; have hn_pos : 1 ≤ n := Module.finrank_pos
  let p : ℝ := 2 / ((n : ℝ) + 1); let q : ℝ := ((n : ℝ) + 1) / 2
  let M : ℝ := c₂ * R ^ (((n : ℝ) - 1) / 2); have hM_pos : 0 < M := by positivity
  let ω_ball : ℝ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ω_ball :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_ne_top
  let c_lb : ℝ := ω_ball * (2 * R) ^ (n - 1) * (1 / 2) * (2 * M) ^ (-p)
  have hc_lb_pos : 0 < c_lb := by positivity
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c_lb ≤ volume.real {x ∈ ball c R + ball c R | autoconvolution (ball c R) x < t} / t ^ p := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (2 * M) * R ^ q)] with t ⟨ht0, ht_ub⟩
    let δ : ℝ := (t / (2 * M)) ^ p; have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) p
    have hδ_lt : δ < R := by
      have h2 := Real.rpow_lt_rpow (by positivity) ((div_lt_iff₀' (by positivity)).mpr ht_ub)
        (by positivity : 0 < p)
      rwa [← Real.rpow_mul hR.le, show q * p = 1 by dsimp [q, p]; field_simp, Real.rpow_one] at h2
    have hsub_nn : 0 ≤ 2 * R - δ / 2 := by linarith
    have hsub : ball (2 • c) (2 * R) \ ball (2 • c) (2 * R - δ / 2) ⊆
        {x ∈ ball c R + ball c R | autoconvolution (ball c R) x < t} := by
      rintro x ⟨hx_in, hx_out⟩
      rw [mem_ball, dist_eq_norm] at hx_in hx_out; push Not at hx_out
      have hx_add : x ∈ ball c R + ball c R := by
        refine ⟨(1 / 2 : ℝ) • x, ?_, (1 / 2 : ℝ) • x, ?_, by module⟩
        all_goals
          rw [mem_ball, dist_eq_norm, show (1 / 2 : ℝ) • x - c = (1 / 2 : ℝ) • (x - 2 • c) by
            rw [two_smul]; module, norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith
      refine ⟨hx_add, lt_of_le_of_lt (hball_le c hR x) ?_⟩
      calc M * (max (2 * R - ‖x - 2 • c‖) 0) ^ q ≤ M * δ ^ q :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
              (max_le (by linarith) hδ_pos.le) (by positivity)) hM_pos.le
        _ = M * (t / (2 * M)) := by
            dsimp [δ]; rw [← Real.rpow_mul (by positivity),
              show p * q = 1 by dsimp [p, q]; field_simp, Real.rpow_one]
        _ = t / 2 := by field_simp [hM_pos.ne']
        _ < t := half_lt_self ht0
    have hball_sub : ball (2 • c) (2 * R - δ / 2) ⊆ ball (2 • c) (2 * R) :=
      ball_subset_ball (by linarith)
    have h_sdiff_vol : volume.real (ball (2 • c) (2 * R) \ ball (2 • c) (2 * R - δ / 2)) =
        ω_ball * ((2 * R) ^ n - (2 * R - δ / 2) ^ n) := by
      rw [measureReal_def, measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet
          measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hball_sub)
          measure_ball_lt_top.ne, ← measureReal_def, ← measureReal_def,
        measureReal_def, Measure.addHaar_ball_of_pos volume (2 • c) (by positivity),
        measureReal_def, Measure.addHaar_ball_of_pos volume (2 • c) (by linarith),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (pow_nonneg hsub_nn _)]
      dsimp [ω_ball]; rw [measureReal_def]; ring
    have h_diff_pow : (2 * R) ^ n - (2 * R - δ / 2) ^ n ≥ (2 * R) ^ (n - 1) * (δ / 2) := by
      have hg := geom_sum₂_mul (2 * R) (2 * R - δ / 2) n
      rw [show 2 * R - (2 * R - δ / 2) = δ / 2 by ring] at hg
      have hterm : (2 * R) ^ (n - 1) ≤
          ∑ k ∈ Finset.range n, (2 * R) ^ k * (2 * R - δ / 2) ^ (n - 1 - k) := by
        have h_eq : (2 * R) ^ (n - 1) =
            (2 * R) ^ (n - 1) * (2 * R - δ / 2) ^ (n - 1 - (n - 1)) := by simp
        rw [h_eq]
        exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (pow_nonneg (by positivity) k)
          (pow_nonneg hsub_nn _)) (Finset.mem_range.mpr (Nat.sub_lt hn_pos zero_lt_one))
      nlinarith
    have hδ_mul : δ = (2 * M) ^ (-p) * t ^ p := by
      dsimp [δ]; rw [div_eq_inv_mul, Real.mul_rpow (by positivity) ht0.le,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have hvol_lb : c_lb * t ^ p ≤
        volume.real {x ∈ ball c R + ball c R | autoconvolution (ball c R) x < t} := calc
      c_lb * t ^ p = ω_ball * ((2 * R) ^ (n - 1) * (δ / 2)) := by dsimp [c_lb]; rw [hδ_mul]; ring
      _ ≤ ω_ball * ((2 * R) ^ n - (2 * R - δ / 2) ^ n) :=
          mul_le_mul_of_nonneg_left h_diff_pow hω_pos.le
      _ = volume.real (ball (2 • c) (2 * R) \ ball (2 • c) (2 * R - δ / 2)) := h_sdiff_vol.symm
      _ ≤ volume.real {x ∈ ball c R + ball c R | autoconvolution (ball c R) x < t} :=
          measureReal_mono hsub (ne_top_of_le_ne_top
            (isBounded_ball.add isBounded_ball).measure_lt_top.ne (measure_mono fun _ h ↦ h.1))
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht0 p)).mpr hvol_lb
  exact ⟨C, hc_lb_pos.trans_le (ge_of_tendsto hlim h_ev), hlim⟩

/-- **Non-constancy of the Schmuckenschläger limit**: in any nontrivial finite-dimensional real
inner product space `E`, there exist bounded convex sets `Ω₁, Ω₂ ⊆ E` with distinct
Schmuckenschläger limits (proven by separating the unit ball `ball 0 1`, whose limit is strictly
positive, from the degenerate singleton `{0}`, whose limit is `0`). -/
theorem exists_tendsto_volume_sublevel_autoconvolution_ne [Nontrivial E] :
    ∃ Ω₁ Ω₂ : Set E, Convex ℝ Ω₁ ∧ Bornology.IsBounded Ω₁ ∧ Convex ℝ Ω₂ ∧ Bornology.IsBounded Ω₂ ∧
      ∀ C₁ C₂ : ℝ,
        Tendsto (fun t : ℝ ↦
          volume.real {x ∈ Ω₁ + Ω₁ | autoconvolution Ω₁ x < t} /
            t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C₁) →
        Tendsto (fun t : ℝ ↦
          volume.real {x ∈ Ω₂ + Ω₂ | autoconvolution Ω₂ x < t} /
            t ^ (2 / ((Module.finrank ℝ E : ℝ) + 1))) (𝓝[>] 0) (𝓝 C₂) → C₁ ≠ C₂ := by
  refine ⟨ball (0 : E) 1, {(0 : E)}, convex_ball 0 1, isBounded_ball, convex_singleton 0,
    Bornology.isBounded_singleton, fun C₁ C₂ h1 h2 ↦ ?_⟩
  obtain ⟨C, hC_pos, hC_lim⟩ := tendsto_volume_sublevel_autoconvolution_ball (0 : E) zero_lt_one
  have hC1 : C₁ = C := tendsto_nhds_unique h1 hC_lim
  have hvol0 (t : ℝ) : volume.real {x ∈ ({(0 : E)} : Set E) + {(0 : E)} |
      autoconvolution {(0 : E)} x < t} = 0 := by
    rw [measureReal_def,
      measure_mono_null (s := {x ∈ ({(0 : E)} : Set E) + {(0 : E)} |
          autoconvolution {(0 : E)} x < t})
        (fun _ hx ↦ hx.1)
        (by rw [singleton_add_singleton]; exact measure_singleton ((0 : E) + 0)),
      ENNReal.toReal_zero]
  have hC2 : C₂ = 0 :=
    tendsto_nhds_unique h2 (by simp_rw [hvol0, zero_div]; exact tendsto_const_nhds)
  linarith

end BallAndIntegrability

end Convex
