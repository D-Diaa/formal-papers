module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszSchur
public import PaperLib.Analysis.MetricMeasure.MaximalFunction

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Off-Set Riesz Square-Function $T(1)$ Theorem on ADR Sets

This module completes the off-set Riesz square-function $T(1)$ reduction on any $(n, C)$-Ahlfors–
David regular (ADR) subset $E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$):

1. **Far-tail $L^2$ bound (Theorem 1B)**: `MeasureTheory.exists_lintegral_rieszTheta_far_le`
   bounds $\int_{E^c \setminus \mathrm{nearSet}\,E} \mathrm{dist}(x, E)^{-1}
   |\Theta_{j,k} f(x)|^2 \, dx \le C_{\mathrm{far}} \lVert f \rVert_{L^2(E)}^2$ unconditionally
   for every $(n, C)$-ADR set $E$.
2. **Doubling measure and Carleson embedding**:
   `MeasureTheory.IsADRegularSetWith.rzDoublingMeasure_comap` proves that
   $\mathcal{H}^n \llcorner_E$ pulled back to $E$ is globally doubling, and
   `MeasureTheory.exists_lintegral_tentAvg_sq_mul_le_of_isCarlesonWeightOn` establishes the
   Carleson embedding inequality for `MeasureTheory.rTentAvg` via Vitali covering and the
   $L^2$-boundedness of `TauCeti.uncenteredMaximalFunction`.
3. **Carleson-to-$L^2$ sufficiency (Theorem 1C)**:
   `MeasureTheory.exists_lintegral_rieszTheta_le_of_carleson` and
   `MeasureTheory.exists_lintegral_vectorRiesz_le_of_carleson` combine Theorem 1A
   (`MeasureTheory.exists_lintegral_rieszCancelOp_sq_le`), Carleson embedding, and Theorem 1B
   to reduce the full off-set $L^2$ square-function bound for
   `MeasureTheory.vectorRieszLayerPotential` to the Carleson packing condition for
   `MeasureTheory.rieszThetaOne`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Far-Tail $L^2$ Estimate (Theorem 1B) -/

section FarTail

/-- Exterior radial integral bound on $\mathbb{R}^{n+1} \setminus B(z_0, r)$ ($n \ge 1$, $r > 0$):
$\int_{\mathbb{R}^{n+1} \setminus B(z_0, r)} \lVert x - z_0 \rVert^{-(2n+1)} \, dx
\le 2 \cdot 2^{n+1} \omega_{n+1} r^{-n}$. -/
private lemma lintegral_rpow_neg_compl_ball_le (n : ℕ) (hn : 1 ≤ n)
    (z₀ : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in (Metric.ball z₀ r)ᶜ,
        ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (n + 1) *
        (√Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)) *
        r ^ (-(n : ℝ))) := by
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  let A (m : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball z₀ ((2 : ℝ) ^ (m + 1) * r) \ Metric.ball z₀ ((2 : ℝ) ^ m * r)
  have hcov : (Metric.ball z₀ r)ᶜ ⊆ ⋃ m : ℕ, A m := fun x hx ↦ by
    have hge : r ≤ ‖x - z₀‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hfl_pos : 0 < Nat.floor (‖x - z₀‖ / r) :=
      Nat.floor_pos.mpr ((one_le_div hr).mpr hge)
    let m : ℕ := Nat.log 2 (Nat.floor (‖x - z₀‖ / r))
    refine mem_iUnion.mpr ⟨m, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hlt : ‖x - z₀‖ / r < ((2 ^ (m + 1) : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le
          (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
      have hc : ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by push_cast; rfl
      rwa [← div_lt_iff₀ hr, ← hc]
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have hle : ((2 ^ m : ℕ) : ℝ) ≤ ‖x - z₀‖ / r :=
        (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl_pos.ne')).trans
          (Nat.floor_le (by positivity))
      have hc : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
      rwa [← le_div_iff₀ hr, ← hc]
  have hAm_le (m : ℕ) :
      ∫⁻ x in A m, ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ)))) ^ m := by
    have hpt : ∀ x ∈ A m,
        ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ≤
          ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ (-((2 * n + 1 : ℕ) : ℝ))) := fun x hx ↦ by
      have hlow : (2 : ℝ) ^ m * r ≤ ‖x - z₀‖ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx.2
      have hexp_np : -((2 * n + 1 : ℕ) : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by positivity) hlow hexp_np)
    have hvol : volume (A m) ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1) * r) ^ (n + 1) * ω) := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      rw [EuclideanSpace.volume_ball, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hmeas_Am : MeasurableSet (A m) := measurableSet_ball.diff measurableSet_ball
    refine (setLIntegral_mono' hmeas_Am hpt).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right hvol _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h1 : ((2 : ℝ) ^ m * r) ^ (-((2 * n + 1 : ℕ) : ℝ)) =
        ((2 : ℝ) ^ m) ^ (-((2 * n + 1 : ℕ) : ℝ)) * r ^ (-((2 * n + 1 : ℕ) : ℝ)) :=
      Real.mul_rpow (by positivity) hr.le
    have h2 : ((2 : ℝ) ^ (m + 1) * r) ^ (n + 1) =
        (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m) ^ (n + 1) * r ^ (n + 1) := by
      rw [mul_pow, pow_succ (2 : ℝ) m, mul_pow]; ring
    have hrpow : r ^ (-((2 * n + 1 : ℕ) : ℝ)) * r ^ (n + 1) = r ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast r (n + 1), ← Real.rpow_add hr]
      congr 1; push_cast; ring
    have h2pow : ((2 : ℝ) ^ m) ^ (-((2 * n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m) ^ (n + 1) =
        ((2 : ℝ) ^ (-(n : ℝ))) ^ m := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ m) (n + 1), ← Real.rpow_add (by positivity),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ))) m, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    rw [h1, h2]
    calc ((2 : ℝ) ^ m) ^ (-((2 * n + 1 : ℕ) : ℝ)) * r ^ (-((2 * n + 1 : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m) ^ (n + 1) * r ^ (n + 1) * ω)
        = (2 : ℝ) ^ (n + 1) * ω * (r ^ (-((2 * n + 1 : ℕ) : ℝ)) * r ^ (n + 1)) *
          (((2 : ℝ) ^ m) ^ (-((2 * n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m) ^ (n + 1)) := by ring
      _ = (2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ)) * ((2 : ℝ) ^ (-(n : ℝ))) ^ m := by
          rw [hrpow, h2pow]
  have h2neg_le : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 2 := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have hgeom : (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))))⁻¹ ≤ ENNReal.ofReal 2 := by
    have h1sub : ENNReal.ofReal (1 / 2) ≤ 1 - ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))))⁻¹
        ≤ (ENNReal.ofReal (1 / 2))⁻¹ := ENNReal.inv_le_inv.mpr h1sub
      _ = ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          norm_num
  calc ∫⁻ x in (Metric.ball z₀ r)ᶜ,
        ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume
      ≤ ∫⁻ x in ⋃ m : ℕ, A m,
          ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
          lintegral_mono_set hcov
    _ ≤ ∑' m : ℕ, ∫⁻ x in A m,
          ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
          lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ)))) ^ m :=
          tsum_le_tsum hAm_le
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) * ENNReal.ofReal 2 := by
          gcongr
    _ = ENNReal.ofReal (2 * (2 : ℝ) ^ (n + 1) * ω * r ^ (-(n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Theorem 1B (Far-Tail $L^2$ Bound)**: For every $(n, C)$-ADR set
$E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$), every $j, k \in \mathrm{Fin}(n+1)$, and every
$f \in L^2(\mathcal{H}^n \llcorner_E)$, the off-set square-function integral of
$\Theta_{j,k} f$ over the far region $E^c \setminus \mathrm{nearSet}\,E$ is bounded by
$C_{\mathrm{far}}(n, C) \lVert f \rVert_{L^2(E)}^2$. -/
theorem exists_lintegral_rieszTheta_far_le (n : ℕ) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
          MemLp f 2 (μH[n].restrict E) →
            ∫⁻ x in Eᶜ \ nearSet E,
                ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
              ENNReal.ofReal C_far * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  set C_far : ℝ := ((n : ℝ) + 2) ^ 2 * (33 : ℝ) ^ (2 * (n + 1)) * (5 : ℝ) ^ (n + 1) * C *
    (2 * (2 : ℝ) ^ (n + 1) * ω * (32 : ℝ) ^ n)
  refine ⟨C_far, by positivity, fun E hE j k f hf ↦ ?_⟩
  by_cases hdiam_top : Metric.ediam E = ⊤
  · have hemp : Eᶜ \ nearSet E = ∅ := by
      ext x
      simp [hdiam_top]
    rw [hemp, setLIntegral_empty]; exact bot_le
  · have hdiam_lt : Metric.ediam E < ⊤ := lt_top_iff_ne_top.mpr hdiam_top
    have hdiam_pos : 0 < Metric.ediam E := hE.ediam_pos hn
    set D : ℝ := (Metric.ediam E).toReal
    have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam_top
    have hD_eq : ENNReal.ofReal D = Metric.ediam E := ENNReal.ofReal_toReal hdiam_top
    obtain ⟨z₀, hz₀⟩ := hE.nonempty
    have hE_meas_le : μH[n] E ≤ ENNReal.ofReal ((5 : ℝ) ^ (n + 1) * C * D ^ n) :=
      hE.measure_le_of_ediam_lt_top hn hdiam_lt
    have hE_fin : μH[n] E < ∞ := hE_meas_le.trans_lt ENNReal.ofReal_lt_top
    have hE_toReal : (μH[n] E).toReal ≤ (5 : ℝ) ^ (n + 1) * C * D ^ n := by
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ (5 : ℝ) ^ (n + 1) * C * D ^ n)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_meas_le
    have h1_mem2 :
        MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ)) 2 (μH[n].restrict E) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr
        (by simp only [one_pow]; exact integrableOn_const hE_fin.ne)
    have hf_l1 : Integrable (fun y ↦ ‖f y‖) (μH[n].restrict E) :=
      (h1_mem2.integrable_mul hf.norm).congr (ae_of_all _ fun _ ↦ one_mul _)
    have hf2_nn : 0 ≤ ∫ y in E, f y ^ 2 ∂μH[n] := integral_nonneg fun _ ↦ sq_nonneg _
    have hcs_f : (∫ y in E, ‖f y‖ ∂μH[n]) ^ 2 ≤
        (5 : ℝ) ^ (n + 1) * C * D ^ n * ∫ y in E, f y ^ 2 ∂μH[n] := by
      have hcs := integral_mul_sq_le_mul h1_mem2 hf.norm
      simp only [one_mul, one_pow, integral_const, Measure.real_def, Measure.restrict_apply_univ,
        smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs] at hcs
      have heq_f : ∫ y in E, ‖f y‖ ∂μH[n] = ∫ y in E, |f y| ∂μH[n] := by
        simp_rw [Real.norm_eq_abs]
      rw [heq_f]
      exact hcs.trans (mul_le_mul_of_nonneg_right hE_toReal hf2_nn)
    have hsub_far : Eᶜ \ nearSet E ⊆ (Metric.ball z₀ (D / 32))ᶜ := fun x hx ↦ by
      have ht_pos : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
      have hlt_ediam : Metric.ediam E < ENNReal.ofReal (32 * Metric.infDist x E) := by
        by_contra hle; push Not at hle; exact hx.2 ⟨hx.1, hle⟩
      have hD_lt : D < 32 * Metric.infDist x E := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 32 * Metric.infDist x E), hD_eq]
        exact hlt_ediam
      have ht_le_z₀ : Metric.infDist x E ≤ ‖x - z₀‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz₀
      rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
      linarith
    set M_f : ℝ := ((n : ℝ) + 2) ^ 2 * (33 : ℝ) ^ (2 * (n + 1)) * (5 : ℝ) ^ (n + 1) * C *
      D ^ n * ∫ y in E, f y ^ 2 ∂μH[n]
    have hMf_nn : 0 ≤ M_f := by dsimp only [M_f]; positivity
    have hpt : ∀ x ∈ Eᶜ \ nearSet E,
        ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ≤
          ENNReal.ofReal M_f *
            ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) := fun x hx ↦ by
      set t : ℝ := Metric.infDist x E
      have ht_pos : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
      have hlt_ediam : Metric.ediam E < ENNReal.ofReal (32 * t) := by
        by_contra hle; push Not at hle; exact hx.2 ⟨hx.1, hle⟩
      have hD_lt : D < 32 * t := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 32 * t), hD_eq]
        exact hlt_ediam
      have ht_le_z₀ : t ≤ ‖x - z₀‖ := by
        simpa [t, dist_eq_norm] using Metric.infDist_le_dist_of_mem hz₀
      have hxz₀_pos : 0 < ‖x - z₀‖ := lt_of_lt_of_le ht_pos ht_le_z₀
      set A_x : ℝ := ((n : ℝ) + 2) * (33 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ (-((n : ℝ) + 1))
      have hAx_nn : 0 ≤ A_x := by positivity
      have hker_le : ∀ y ∈ E, |rieszDerivKernel n j k (x - y)| ≤ A_x := fun y hy ↦ by
        have hxy_ge : t ≤ ‖x - y‖ := by
          simpa [t, dist_eq_norm] using Metric.infDist_le_dist_of_mem hy
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le ht_pos hxy_ge
        have hyz₀ : ‖y - z₀‖ ≤ D := by
          rw [← dist_eq_norm, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
          exact ENNReal.toReal_mono hdiam_top (Metric.edist_le_ediam_of_mem hy hz₀)
        have htri : ‖x - z₀‖ ≤ 33 * ‖x - y‖ := by
          have h1 : ‖x - z₀‖ ≤ ‖x - y‖ + ‖y - z₀‖ := by
            simpa [dist_eq_norm] using dist_triangle x y z₀
          linarith
        have hpow : ‖x - y‖ ^ (-((n : ℝ) + 1)) ≤
            (33 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ (-((n : ℝ) + 1)) := by
          have h33 : ‖x - z₀‖ / 33 ≤ ‖x - y‖ := by linarith
          calc ‖x - y‖ ^ (-((n : ℝ) + 1))
              ≤ (‖x - z₀‖ / 33) ^ (-((n : ℝ) + 1)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h33 (by linarith)
            _ = (33 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ (-((n : ℝ) + 1)) := by
                rw [Real.div_rpow hxz₀_pos.le (by norm_num), div_eq_mul_inv,
                  ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 33), neg_neg,
                  show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
                  Real.rpow_natCast]
                ring
        calc |rieszDerivKernel n j k (x - y)|
            ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) :=
              abs_rieszDerivKernel_le j k (norm_pos_iff.mp hxy_pos)
          _ ≤ ((n : ℝ) + 2) * ((33 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ (-((n : ℝ) + 1))) := by
              gcongr
          _ = A_x := by ring
      have hint_abs : |∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]| ≤
          A_x * ∫ y in E, ‖f y‖ ∂μH[n] := by
        have hle1 : |∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]| ≤
            ∫ y in E, |rieszDerivKernel n j k (x - y) * f y| ∂μH[n] := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ rieszDerivKernel n j k (x - y) * f y)
        have hle2 : ∫ y in E, |rieszDerivKernel n j k (x - y) * f y| ∂μH[n] ≤
            ∫ y in E, A_x * ‖f y‖ ∂μH[n] := by
          refine integral_mono_ae
            ((hE.integrableOn_rieszDerivKernel_mul hn j k hf hx.1).norm.congr
              (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
            (hf_l1.const_mul A_x) ?_
          filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
          rw [abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hker_le y hy) (abs_nonneg _)
        rw [integral_const_mul] at hle2
        exact hle1.trans hle2
      have hpow_z₀ : ‖x - z₀‖ * (‖x - z₀‖ ^ (-((n : ℝ) + 1))) ^ 2 =
          ‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxz₀_pos.le]
        have h1 : ‖x - z₀‖ ^ (1 : ℝ) * ‖x - z₀‖ ^ (-((n : ℝ) + 1) * (2 : ℕ)) =
            ‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hxz₀_pos]; congr 1; push_cast; ring
        simpa only [Real.rpow_one] using h1
      have hAx_sq : A_x ^ 2 = ((n : ℝ) + 2) ^ 2 * (33 : ℝ) ^ (2 * (n + 1)) *
          (‖x - z₀‖ ^ (-((n : ℝ) + 1))) ^ 2 := by
        dsimp only [A_x]
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n + 1) 2]
      have hmain : (rieszTheta n j k E f x) ^ 2 / t ≤
          M_f * ‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
        have htheta_sq : (rieszTheta n j k E f x) ^ 2 / t =
            t * (∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]) ^ 2 := by
          rw [rieszTheta_def]; dsimp only [t]; field_simp
        rw [htheta_sq]
        have hsq_le : (∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]) ^ 2 ≤
            A_x ^ 2 * (∫ y in E, ‖f y‖ ∂μH[n]) ^ 2 := by
          rw [← sq_abs (∫ y in E, _ ∂μH[n]), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hint_abs 2
        calc t * (∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]) ^ 2
            ≤ ‖x - z₀‖ * (A_x ^ 2 * ((5 : ℝ) ^ (n + 1) * C * D ^ n *
                ∫ y in E, f y ^ 2 ∂μH[n])) := by
                refine mul_le_mul ht_le_z₀ (hsq_le.trans
                  (mul_le_mul_of_nonneg_left hcs_f (sq_nonneg _)))
                  (sq_nonneg _) hxz₀_pos.le
          _ = M_f * (‖x - z₀‖ * (‖x - z₀‖ ^ (-((n : ℝ) + 1))) ^ 2) := by
                rw [hAx_sq]; dsimp only [M_f]; ring
          _ = M_f * ‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ)) := by
                rw [hpow_z₀]
      rw [← ENNReal.ofReal_mul hMf_nn]
      exact ENNReal.ofReal_le_ofReal hmain
    have hfar_meas : MeasurableSet (Eᶜ \ nearSet E) :=
      hE.isClosed.measurableSet.compl.diff (measurableSet_nearSet hE.isClosed)
    have hf2_eq : ENNReal.ofReal (∫ y in E, f y ^ 2 ∂μH[n]) =
        ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] :=
      ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hD_cancel : D ^ n * (D / 32) ^ (-(n : ℝ)) = (32 : ℝ) ^ n := by
      rw [Real.div_rpow hD_pos.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 32), neg_neg, Real.rpow_natCast,
        ← mul_assoc, ← Real.rpow_natCast D n, ← Real.rpow_add hD_pos, add_neg_cancel,
        Real.rpow_zero, one_mul]
    calc ∫⁻ x in Eᶜ \ nearSet E,
          ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume
        ≤ ∫⁻ x in Eᶜ \ nearSet E,
            ENNReal.ofReal M_f *
            ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
            setLIntegral_mono' hfar_meas hpt
      _ = ENNReal.ofReal M_f *
            ∫⁻ x in Eᶜ \ nearSet E,
              ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M_f *
            ∫⁻ x in (Metric.ball z₀ (D / 32))ᶜ,
              ENNReal.ofReal (‖x - z₀‖ ^ (-((2 * n + 1 : ℕ) : ℝ))) ∂volume := by
            gcongr
      _ ≤ ENNReal.ofReal M_f *
            ENNReal.ofReal (2 * (2 : ℝ) ^ (n + 1) * ω * (D / 32) ^ (-(n : ℝ))) := by
            gcongr; exact lintegral_rpow_neg_compl_ball_le n hn z₀ (by positivity)
      _ = ENNReal.ofReal C_far * ENNReal.ofReal (∫ y in E, f y ^ 2 ∂μH[n]) := by
            rw [← ENNReal.ofReal_mul hMf_nn, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp only [M_f, C_far]
            calc ((n : ℝ) + 2) ^ 2 * (33 : ℝ) ^ (2 * (n + 1)) * (5 : ℝ) ^ (n + 1) * C *
                  D ^ n * (∫ y in E, f y ^ 2 ∂μH[n]) *
                  (2 * (2 : ℝ) ^ (n + 1) * ω * (D / 32) ^ (-(n : ℝ)))
                = ((n : ℝ) + 2) ^ 2 * (33 : ℝ) ^ (2 * (n + 1)) * (5 : ℝ) ^ (n + 1) * C *
                  (2 * (2 : ℝ) ^ (n + 1) * ω * (D ^ n * (D / 32) ^ (-(n : ℝ)))) *
                  ∫ y in E, f y ^ 2 ∂μH[n] := by ring
              _ = _ := by rw [hD_cancel]
      _ = ENNReal.ofReal C_far * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by rw [hf2_eq]

end FarTail

/-! ### Section 2: Doubling Measure on ADR Sets and Carleson Embedding -/

section CarlesonEmbedding

/-- A nonnegative weight $w : \mathbb{R}^{n+1} \to [0, \infty]$ satisfies a Carleson packing
condition with constant $A$ on an $n$-ADR set $E$ if for every center $y \in E$ and every radius
$0 < r \le \mathrm{diam}\,E$,
$\int_{B(y, r) \cap \mathrm{nearSet}\,E} w(x) \, dx \le A \, r^n$. -/
def IsCarlesonWeightOn (n : ℕ) (A : ℝ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) : Prop :=
  ∀ ⦃y : EuclideanSpace ℝ (Fin (n + 1))⦄, y ∈ E → ∀ ⦃r : ℝ⦄, 0 < r →
    ENNReal.ofReal r ≤ Metric.ediam E →
      ∫⁻ x in Metric.ball y r ∩ nearSet E, w x ∂volume ≤ ENNReal.ofReal (A * r ^ n)

/-- On any $(n, C)$-ADR subset $E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$), the pullback measure
$\mu_E = \mathrm{comap}\; (\uparrow) \; \mathcal{H}^n$ on the subtype $E$ is globally doubling
with an explicit constant depending only on $n$ and $C$. -/
theorem IsADRegularSetWith.rzDoublingMeasure_comap {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E) (hn : 1 ≤ n) :
    IsDoublingMeasureWith
      ⟨max 1 ((20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C ^ 2), le_max_of_le_left zero_le_one⟩
      (Measure.comap (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) μH[n]) := by
  have hC_pos := hE.pos_constant
  set C_d : ℝ := max 1 ((20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C ^ 2)
  let C_nn : ℝ≥0 := ⟨C_d, le_max_of_le_left zero_le_one⟩
  have h1_le : (1 : ℝ) ≤ C_d := le_max_left _ _
  have hCd_ge : (20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C ^ 2 ≤ C_d := le_max_right _ _
  intro x r hr
  have himg (s : ℝ) :
      (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) '' Metric.closedBall x s =
        E ∩ Metric.closedBall x.1 s := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, hzx, rfl⟩
      exact ⟨hz, by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hzx⟩
    · rintro ⟨hy, hyx⟩
      exact ⟨⟨y, hy⟩, by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hyx, rfl⟩
  rw [comap_subtype_coe_apply hE.isClosed.measurableSet,
    comap_subtype_coe_apply hE.isClosed.measurableSet, himg, himg]
  by_cases hdiam : ENNReal.ofReal r ≤ Metric.ediam E
  · have hup := hE.upper_bound_closedBall_all hn x.1 (by positivity : 0 < 2 * r)
    have hlo : ENNReal.ofReal (C⁻¹ * r ^ n) ≤ μH[n] (E ∩ Metric.closedBall x.1 r) :=
      (hE.lower_bound x.2 hr hdiam).trans
        (measure_mono (inter_subset_inter_right E Metric.ball_subset_closedBall))
    have hcoeff : ENNReal.ofReal ((20 : ℝ) ^ (n + 1) * C * (2 * r) ^ n) ≤
        (C_nn : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ n) := by
      have hcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_d :=
        (ENNReal.ofReal_eq_coe_nnreal (le_max_of_le_left zero_le_one)).symm
      rw [hcoe, ← ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow]
      calc (20 : ℝ) ^ (n + 1) * C * ((2 : ℝ) ^ n * r ^ n)
          = ((20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C ^ 2) * (C⁻¹ * r ^ n) := by field_simp
        _ ≤ C_d * (C⁻¹ * r ^ n) := by gcongr
    exact hup.trans (hcoeff.trans (mul_le_mul_right hlo _))
  · rw [not_le] at hdiam
    have hsub_r : E ⊆ Metric.closedBall x.1 r := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      have hed : edist y x.1 < ENNReal.ofReal r :=
        (Metric.edist_le_ediam_of_mem hy x.2).trans_lt hdiam
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hed
      exact hed.le
    have hEq : E ∩ Metric.closedBall x.1 r = E := inter_eq_left.mpr hsub_r
    have hEq2 : E ∩ Metric.closedBall x.1 (2 * r) = E :=
      inter_eq_left.mpr (hsub_r.trans (Metric.closedBall_subset_closedBall (by linarith)))
    rw [hEq, hEq2]
    have h1 : (1 : ℝ≥0∞) ≤ (C_nn : ℝ≥0∞) := by exact_mod_cast h1_le
    calc μH[n] E = 1 * μH[n] E := (one_mul _).symm
      _ ≤ (C_nn : ℝ≥0∞) * μH[n] E := mul_le_mul_left h1 _

/-- Dyadic layer-cake geometric sum bound for the uncentered maximal function. -/
private lemma tsum_dyadic_indicator_le {C_avg : ℝ} (hC : 0 < C_avg) (v : ℝ≥0∞) :
    ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
        (if ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ v then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (16 / 3 * C_avg ^ 2) * v ^ (2 : ℝ) := by
  by_cases hv0 : v = 0
  · subst hv0
    have hzero : ∀ k : ℤ, ¬ ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ 0 := fun k hle ↦ by
      have hpos : 0 < ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) :=
        ENNReal.ofReal_pos.mpr (div_pos (zpow_pos zero_lt_two k) hC)
      exact not_lt_of_ge hle hpos
    simp [hzero]
  by_cases hvtop : v = ⊤
  · subst hvtop
    have hpos : ENNReal.ofReal (16 / 3 * C_avg ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.mul_top hpos]
    exact le_top
  set t : ℝ := v.toReal
  have ht_pos : 0 < t := ENNReal.toReal_pos hv0 hvtop
  have hv_eq : v = ENNReal.ofReal t := (ENNReal.ofReal_toReal hvtop).symm
  set k₀ : ℤ := Int.floor (Real.logb 2 (C_avg * t))
  have hk_iff (k : ℤ) : ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ v ↔ k ≤ k₀ := by
    rw [hv_eq, ENNReal.ofReal_le_ofReal_iff ht_pos.le, div_le_iff₀ hC, mul_comm t C_avg,
      show (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) from (Real.rpow_intCast 2 k).symm,
      ← Real.le_logb_iff_rpow_le one_lt_two (by positivity), Int.le_floor]
  have h2k₀_le : (2 : ℝ) ^ k₀ ≤ C_avg * t := by
    have hle : (k₀ : ℝ) ≤ Real.logb 2 (C_avg * t) := Int.floor_le _
    rwa [← Real.rpow_intCast 2 k₀, ← Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let F' : Finset ℤ := F.filter (· ≤ k₀)
  have hF_eq : ∑ k ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
      (if ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ v then (1 : ℝ≥0∞) else 0) =
      ∑ k ∈ F', ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hk_iff k]
  rw [hF_eq]
  let idx : ℤ → ℕ := fun k ↦ (k₀ - k).toNat
  have hinj : Set.InjOn idx (F' : Set ℤ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 : k₁ ≤ k₀ := (Finset.mem_filter.mp hk₁).2
    have h2 : k₂ ≤ k₀ := (Finset.mem_filter.mp hk₂).2
    have h1' : (idx k₁ : ℤ) = k₀ - k₁ := Int.toNat_of_nonneg (sub_nonneg.mpr h1)
    have h2' : (idx k₂ : ℤ) = k₀ - k₂ := Int.toNat_of_nonneg (sub_nonneg.mpr h2)
    have h3 : k₀ - k₁ = k₀ - k₂ := by rw [← h1', ← h2', heq]
    omega
  set M : ℕ := F'.sup idx
  have hterm (k : ℤ) (hk : k ∈ F') :
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) =
        ENNReal.ofReal (4 * ((2 : ℝ) ^ k₀) ^ 2) * (ENNReal.ofReal (1 / 4)) ^ (idx k) := by
    have hk_le : k ≤ k₀ := (Finset.mem_filter.mp hk).2
    have hk_eq : k = k₀ - (idx k : ℤ) := by
      have h1 : (idx k : ℤ) = k₀ - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk_le)
      omega
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    conv_lhs => rw [hk_eq]
    have h2sub : (2 : ℝ) ^ (2 * (k₀ - (idx k : ℤ) + 1)) =
        (2 : ℝ) ^ (2 * k₀ + 2) * (2 : ℝ) ^ (-(2 * (idx k : ℤ))) := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    have h2pos : (2 : ℝ) ^ (2 * k₀ + 2) = 4 * ((2 : ℝ) ^ k₀) ^ 2 := by
      rw [zpow_add₀ two_ne_zero, mul_comm 2 k₀, zpow_mul, zpow_two, zpow_two]; ring
    have h2neg : (2 : ℝ) ^ (-(2 * (idx k : ℤ))) = (1 / 4 : ℝ) ^ (idx k) := by
      rw [zpow_neg, zpow_mul, zpow_two, zpow_natCast, ← inv_pow]; norm_num
    rw [h2sub, h2pos, h2neg]
  have hsum_img : ∑ k ∈ F', ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) ≤
      ∑ m ∈ Finset.range (M + 1),
        ENNReal.ofReal (4 * ((2 : ℝ) ^ k₀) ^ 2) * (ENNReal.ofReal (1 / 4)) ^ m := by
    let term : ℕ → ℝ≥0∞ := fun m ↦
      ENNReal.ofReal (4 * ((2 : ℝ) ^ k₀) ^ 2) * (ENNReal.ofReal (1 / 4)) ^ m
    calc ∑ k ∈ F', ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1)))
        = ∑ k ∈ F', term (idx k) := Finset.sum_congr rfl hterm
      _ = ∑ m ∈ F'.image idx, term m := (Finset.sum_image (f := term) hinj).symm
      _ ≤ ∑ m ∈ Finset.range (M + 1), term m := by
          refine Finset.sum_le_sum_of_subset fun m hm ↦ ?_
          obtain ⟨k, hkF', rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) hkF'))
  have hgeom : (1 - ENNReal.ofReal (1 / 4))⁻¹ = ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 4)]
    norm_num
  have hv_sq : v ^ (2 : ℝ) = ENNReal.ofReal (t ^ 2) := by
    rw [hv_eq, ENNReal.ofReal_rpow_of_pos ht_pos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc ∑ k ∈ F', ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1)))
      ≤ ∑' m : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ k₀) ^ 2) *
          (ENNReal.ofReal (1 / 4)) ^ m :=
        hsum_img.trans (sum_le_tsum _)
    _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ k₀) ^ 2) * (1 - ENNReal.ofReal (1 / 4))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (16 / 3 * ((2 : ℝ) ^ k₀) ^ 2) := by
        rw [hgeom, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (16 / 3 * (C_avg * t) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : ((2 : ℝ) ^ k₀) ^ 2 ≤ (C_avg * t) ^ 2 :=
          pow_le_pow_left₀ (zpow_nonneg zero_le_two k₀) h2k₀_le 2
        gcongr
    _ = ENNReal.ofReal (16 / 3 * C_avg ^ 2) * v ^ (2 : ℝ) := by
        rw [hv_sq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Pointwise domination of the tent average `rTentAvg n E f x` ($x \in \mathrm{nearSet}\,E$)
by `TauCeti.uncenteredMaximalFunction` at every point $z \in E \cap B(y_0, 9\,\mathrm{dist}(x,E))$
near a closest point $y_0 \in E$. -/
private lemma ofReal_abs_tentAvg_le_maximal {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E) (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x y₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ nearSet E) (hy₀ : y₀ ∈ E) (hxy₀ : dist x y₀ = Metric.infDist x E)
    {z : E} (hz : z.1 ∈ Metric.ball y₀ (9 * Metric.infDist x E)) :
    ENNReal.ofReal |rTentAvg n E f x| ≤
      ENNReal.ofReal (2 * (10 : ℝ) ^ (n + 1) * (9 : ℝ) ^ n * C ^ 2) *
        TauCeti.uncenteredMaximalFunction
          (Measure.comap (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) μH[n])
          (f ∘ Subtype.val) z := by
  have hC_pos := hE.pos_constant
  set t : ℝ := Metric.infDist x E
  have ht_pos : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
  have hW_lo : C⁻¹ * t ^ n ≤ tentWeight n E x := (hE.tentWeight_bounds hn hx).1
  have hW_pos : 0 < tentWeight n E x := lt_of_lt_of_le (by positivity) hW_lo
  have hWinv_le : (tentWeight n E x)⁻¹ ≤ C * (t ^ n)⁻¹ := by
    have h1 := inv_anti₀ (by positivity : 0 < C⁻¹ * t ^ n) hW_lo
    rwa [mul_inv, inv_inv] at h1
  let μE : Measure E := Measure.comap (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) μH[n]
  let B : Set E := Metric.ball (⟨y₀, hy₀⟩ : E) (9 * t)
  have hB_img : (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) '' B =
      E ∩ Metric.ball y₀ (9 * t) := by
    ext y
    constructor
    · rintro ⟨⟨w, hw⟩, hwb, rfl⟩
      exact ⟨hw, by simpa [B, Metric.mem_ball, Subtype.dist_eq] using hwb⟩
    · rintro ⟨hy, hyb⟩
      exact ⟨⟨y, hy⟩, by simpa [B, Metric.mem_ball, Subtype.dist_eq] using hyb, rfl⟩
  have hB_meas : μE B = μH[n] (E ∩ Metric.ball y₀ (9 * t)) := by
    rw [comap_subtype_coe_apply hE.isClosed.measurableSet, hB_img]
  have hB_upper : μE B ≤ ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (9 * t) ^ n) := by
    rw [hB_meas]; exact hE.upper_bound_all hn y₀ (by positivity)
  have hB_ne_top : μE B ≠ ∞ := (hB_upper.trans_lt ENNReal.ofReal_lt_top).ne
  have hint_le : ENNReal.ofReal |∫ y in E, rTentKer E x y * f y ∂μH[n]| ≤
      ENNReal.ofReal 2 * ∫⁻ w in B, ‖(f ∘ Subtype.val) w‖ₑ ∂μE := by
    have h1 : ENNReal.ofReal |∫ y in E, rTentKer E x y * f y ∂μH[n]| ≤
        ∫⁻ y in E, ‖rTentKer E x y * f y‖ₑ ∂μH[n] := by
      rw [← Real.eNorm_eq_ofReal_abs]
      exact eNorm_integral_le_lintegral_eNorm _
    have h2 : ∫⁻ y in E, ‖rTentKer E x y * f y‖ₑ ∂μH[n] ≤
        ∫⁻ y in E ∩ Metric.ball y₀ (9 * t), ENNReal.ofReal 2 * ‖f y‖ₑ ∂μH[n] := by
      rw [← lintegral_indicator (hE.isClosed.measurableSet.inter measurableSet_ball),
        ← lintegral_indicator hE.isClosed.measurableSet]
      refine lintegral_mono fun y ↦ ?_
      by_cases hyE : y ∈ E
      · by_cases hyB : y ∈ Metric.ball y₀ (9 * t)
        · rw [Set.indicator_of_mem (s := E) hyE,
            Set.indicator_of_mem (s := E ∩ Metric.ball y₀ (9 * t)) ⟨hyE, hyB⟩, eNorm_mul,
            Real.eNorm_eq_ofReal (rTentKer_nonneg E x y)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (rTentKer_le_two E x y)) _
        · rw [Set.indicator_of_mem (s := E) hyE,
            Set.indicator_of_notMem (s := E ∩ Metric.ball y₀ (9 * t)) (fun h ↦ hyB h.2)]
          have hfar : 8 * t ≤ ‖x - y‖ := by
            have hge : 9 * t ≤ dist y y₀ := by simpa [Metric.mem_ball] using hyB
            have htri : dist y y₀ ≤ dist x y + dist x y₀ := by
              rw [dist_comm x y]; exact dist_triangle y x y₀
            rw [hxy₀, dist_eq_norm, dist_eq_norm] at htri
            rw [dist_eq_norm] at hge
            linarith
          rw [tentKernel_eq_zero_of_le ht_pos hfar, zero_mul, eNorm_zero]
      · rw [Set.indicator_of_notMem (s := E) hyE,
          Set.indicator_of_notMem (s := E ∩ Metric.ball y₀ (9 * t)) (fun h ↦ hyE h.1)]
    have h3 :
        ∫⁻ y in E ∩ Metric.ball y₀ (9 * t), ENNReal.ofReal 2 * ‖f y‖ₑ ∂μH[n] =
          ENNReal.ofReal 2 * ∫⁻ w in B, ‖(f ∘ Subtype.val) w‖ₑ ∂μE := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hB_img,
        ← setLIntegral_subtype hE.isClosed.measurableSet]
      rfl
    exact h1.trans (h2.trans_eq h3)
  have havg_le : ∫⁻ w in B, ‖(f ∘ Subtype.val) w‖ₑ ∂μE ≤
      μE B * TauCeti.uncenteredMaximalFunction μE (f ∘ Subtype.val) z := by
    by_cases hB0 : μE B = 0
    · rw [setLIntegral_measure_zero B _ hB0]; exact bot_le
    · have hzB : z ∈ B := by simpa [B, Metric.mem_ball, Subtype.dist_eq] using hz
      have hmul : ∫⁻ w in B, ‖(f ∘ Subtype.val) w‖ₑ ∂μE =
          μE B * ⨍⁻ w in B, ‖(f ∘ Subtype.val) w‖ₑ ∂μE := by
        rw [laverage_eq, Measure.restrict_apply_univ, ENNReal.mul_div_cancel hB0 hB_ne_top]
      rw [hmul]
      exact mul_le_mul_right (TauCeti.setLAverage_le_uncenteredMaximalFunction μE _ hzB) _
  have habs_eq : |rTentAvg n E f x| =
      (tentWeight n E x)⁻¹ * |∫ y in E, rTentKer E x y * f y ∂μH[n]| := by
    rw [tentAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hW_pos)]
  calc ENNReal.ofReal |rTentAvg n E f x|
      = ENNReal.ofReal (tentWeight n E x)⁻¹ *
          ENNReal.ofReal |∫ y in E, rTentKer E x y * f y ∂μH[n]| := by
          rw [habs_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hW_pos.le)]
    _ ≤ ENNReal.ofReal (C * (t ^ n)⁻¹) *
          (ENNReal.ofReal 2 *
            (μE B * TauCeti.uncenteredMaximalFunction μE (f ∘ Subtype.val) z)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hWinv_le)
            (hint_le.trans (mul_le_mul_right havg_le _))
    _ ≤ ENNReal.ofReal (C * (t ^ n)⁻¹) *
          (ENNReal.ofReal 2 * (ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (9 * t) ^ n) *
            TauCeti.uncenteredMaximalFunction μE (f ∘ Subtype.val) z)) := by gcongr
    _ = ENNReal.ofReal (2 * (10 : ℝ) ^ (n + 1) * (9 : ℝ) ^ n * C ^ 2) *
          TauCeti.uncenteredMaximalFunction μE (f ∘ Subtype.val) z := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [mul_pow]; field_simp

/-- **Carleson Embedding Theorem for Tent Averages**: For any $(n, C)$-ADR set
$E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$) and any Carleson weight $w$ with constant $A \ge 0$ on
$E$,
$\int_{\mathrm{nearSet}\,E} |A_x f|^2 \, w(x) \, dx \le C_{\mathrm{emb}}(n, C) \, A
\lVert f \rVert_{L^2(E)}^2$ for every $f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem exists_lintegral_tentAvg_sq_mul_le_of_isCarlesonWeightOn (n : ℕ) (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 < C) :
    ∃ C_emb : ℝ, 0 < C_emb ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ ⦃A : ℝ⦄, 0 ≤ A →
          ∀ ⦃w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞⦄,
            IsCarlesonWeightOn n A E w →
            ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
              MemLp f 2 (μH[n].restrict E) →
              ∫⁻ x in nearSet E, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume ≤
                ENNReal.ofReal (C_emb * A) * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  set C_d : ℝ := max 1 ((20 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C ^ 2)
  have hCd_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_avg : ℝ := 2 * (10 : ℝ) ^ (n + 1) * (9 : ℝ) ^ n * C ^ 2
  have hCavg_pos : 0 < C_avg := by positivity
  set C_emb : ℝ := (8 : ℝ) ^ n * C * (16 / 3 * C_avg ^ 2) * (8 * C_d ^ 6)
  refine ⟨C_emb, by positivity, fun E hE A hA w hw f hf ↦ ?_⟩
  let μE : Measure E := Measure.comap (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) μH[n]
  let M : E → ℝ≥0∞ := TauCeti.uncenteredMaximalFunction μE (f ∘ Subtype.val)
  let S (k : ℤ) : Set E := {z : E | ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ M z}
  have hS_meas (k : ℤ) : MeasurableSet (S k) :=
    measurableSet_le measurable_const (TauCeti.measurable_uncenteredMaximalFunction μE _)
  have hf_aem : AEMeasurable (f ∘ Subtype.val) μE := by
    have hfm := hf.aestronglyMeasurable.aemeasurable
    refine ⟨hfm.mk f ∘ Subtype.val, hfm.measurable_mk.comp measurable_subtype_coe, ?_⟩
    change ∀ᵐ z ∂μE, f z.1 = hfm.mk f z.1
    rw [ae_iff]
    have himg : (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) ''
        {z : E | ¬ f z.1 = hfm.mk f z.1} = E ∩ {y | ¬ f y = hfm.mk f y} := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hne, rfl⟩; exact ⟨hz, hne⟩
      · rintro ⟨hy, hne⟩; exact ⟨⟨y, hy⟩, hne, rfl⟩
    rw [comap_subtype_coe_apply hE.isClosed.measurableSet, himg]
    have hzero : (μH[n].restrict E) {y | ¬ f y = hfm.mk f y} = 0 := ae_iff.mp hfm.ae_eq_mk
    rw [Measure.restrict_apply' hE.isClosed.measurableSet, inter_comm] at hzero
    exact hzero
  -- Exhaust `nearSet E` by bounded-distance subsets `nearCap N` so Vitali radii are bounded.
  let nearCap (N : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    nearSet E ∩ {x | Metric.infDist x E ≤ (N : ℝ) + 1}
  have hcap_mono : Monotone nearCap := fun N₁ N₂ hN x ⟨hx, hle⟩ ↦
    ⟨hx, (Set.mem_ofPred_eq.mp hle).trans (by exact_mod_cast Nat.add_le_add_right hN 1)⟩
  have hcap_union : ⋃ N : ℕ, nearCap N = nearSet E := by
    ext x
    simp only [nearCap, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      ⟨Nat.floor (Metric.infDist x E), hx, (Nat.lt_floor_add_one _).le⟩⟩
  rw [← hcap_union, setLIntegral_iUnion_of_directed _ hcap_mono.directed_le]
  refine iSup_le fun N ↦ ?_
  let Ω (k : ℤ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x ∈ nearCap N |
      (2 : ℝ) ^ k ≤ |rTentAvg n E f x| ∧ |rTentAvg n E f x| < (2 : ℝ) ^ (k + 1)}
  let Ω0 : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x ∈ nearCap N | rTentAvg n E f x = 0}
  have hcov_cap : nearCap N ⊆ Ω0 ∪ ⋃ k : ℤ, Ω k := fun x hx ↦ by
    by_cases hz : rTentAvg n E f x = 0
    · exact Or.inl ⟨hx, hz⟩
    · right
      have hpos : 0 < |rTentAvg n E f x| := abs_pos.mpr hz
      let k : ℤ := Int.floor (Real.logb 2 |rTentAvg n E f x|)
      refine mem_iUnion.mpr ⟨k, hx, ?_, ?_⟩
      · rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) from (Real.rpow_intCast 2 k).symm,
          ← Real.le_logb_iff_rpow_le one_lt_two hpos]
        exact Int.floor_le _
      · rw [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ ((k + 1 : ℤ) : ℝ) from
            (Real.rpow_intCast 2 (k + 1)).symm,
          ← Real.logb_lt_iff_lt_rpow one_lt_two hpos]
        push_cast
        exact Int.lt_floor_add_one _
  -- Vitali covering estimate on each dyadic level set `Ω k`.
  have hΩ_le (k : ℤ) : ∫⁻ x in Ω k, w x ∂volume ≤
      ENNReal.ofReal (A * (8 : ℝ) ^ n * C) * μE (S k) := by
    have hclose (x : EuclideanSpace ℝ (Fin (n + 1))) :
        ∃ y ∈ E, dist x y = Metric.infDist x E :=
      exists_dist_eq_infDist hE.isClosed hE.nonempty x
    choose yx hyxE hdist using hclose
    let rx : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ 2 * Metric.infDist x E
    have hrx_pos (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Ω k) : 0 < rx x := by
      have ht : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1.1.1
      dsimp only [rx]; positivity
    have hrx_le (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Ω k) :
        rx x ≤ 2 * ((N : ℝ) + 1) := by
      have hle : Metric.infDist x E ≤ (N : ℝ) + 1 := hx.1.2
      dsimp only [rx]; linarith
    obtain ⟨u, huΩ, hudisj, hucov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (Ω k) yx rx (2 * ((N : ℝ) + 1))
        hrx_le 4 (by norm_num)
    have hucount : u.Countable :=
      hudisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
        (fun a ha ↦ nonempty_ball.mpr (hrx_pos a (huΩ ha)))
    have : Countable u := hucount.to_subtype
    have hΩ_cov :
        Ω k ⊆ ⋃ a : u, (Metric.ball (yx a.1) (4 * rx a.1) ∩ nearSet E) := fun x hx ↦ by
      obtain ⟨a, hau, ha⟩ := hucov x hx
      refine mem_iUnion.mpr ⟨⟨a, hau⟩, ha ?_, hx.1.1⟩
      rw [Metric.mem_ball, hdist x]
      have ht : 0 < Metric.infDist x E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1.1.1
      dsimp only [rx]; linarith
    have hball_w (a : u) :
        ∫⁻ x in Metric.ball (yx a.1) (4 * rx a.1) ∩ nearSet E, w x ∂volume ≤
          ENNReal.ofReal (A * (8 : ℝ) ^ n * C) *
            μE (Metric.ball (⟨yx a.1, hyxE a.1⟩ : E) (rx a.1)) := by
      have haΩ : a.1 ∈ Ω k := huΩ a.2
      have hta_pos : 0 < Metric.infDist a.1 E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp haΩ.1.1.1
      have h4r_eq : 4 * rx a.1 = 8 * Metric.infDist a.1 E := by dsimp only [rx]; ring
      have hdiam_8 : ENNReal.ofReal (4 * rx a.1) ≤ Metric.ediam E :=
        (ENNReal.ofReal_le_ofReal (by rw [h4r_eq]; linarith)).trans haΩ.1.1.2
      have hdiam_2 : ENNReal.ofReal (rx a.1) ≤ Metric.ediam E :=
        (ENNReal.ofReal_le_ofReal (by dsimp only [rx]; linarith)).trans haΩ.1.1.2
      have hw_le := hw (hyxE a.1) (by positivity : 0 < 4 * rx a.1) hdiam_8
      have hlo := hE.lower_bound (hyxE a.1) (hrx_pos a.1 haΩ) hdiam_2
      have himg : (Subtype.val : E → EuclideanSpace ℝ (Fin (n + 1))) ''
          Metric.ball (⟨yx a.1, hyxE a.1⟩ : E) (rx a.1) =
            E ∩ Metric.ball (yx a.1) (rx a.1) := by
        ext y
        constructor
        · rintro ⟨⟨z, hz⟩, hzb, rfl⟩
          exact ⟨hz, by simpa [Metric.mem_ball, Subtype.dist_eq] using hzb⟩
        · rintro ⟨hy, hyb⟩
          exact ⟨⟨y, hy⟩, by simpa [Metric.mem_ball, Subtype.dist_eq] using hyb, rfl⟩
      rw [comap_subtype_coe_apply hE.isClosed.measurableSet, himg]
      have hcoeff : ENNReal.ofReal (A * (4 * rx a.1) ^ n) ≤
          ENNReal.ofReal (A * (8 : ℝ) ^ n * C) * ENNReal.ofReal (C⁻¹ * (rx a.1) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h4r_eq, mul_pow]
        dsimp only [rx]
        rw [mul_pow]
        have h1_2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
        have hcalc : A * ((8 : ℝ) ^ n * Metric.infDist a.1 E ^ n) * 1 ≤
            A * ((8 : ℝ) ^ n * Metric.infDist a.1 E ^ n) * (2 : ℝ) ^ n := by gcongr
        have hrhs : A * (8 : ℝ) ^ n * C * (C⁻¹ * ((2 : ℝ) ^ n * Metric.infDist a.1 E ^ n)) =
            A * ((8 : ℝ) ^ n * Metric.infDist a.1 E ^ n) * (2 : ℝ) ^ n := by field_simp
        rw [hrhs]; linarith
      exact hw_le.trans (hcoeff.trans (mul_le_mul_right hlo _))
    have hdisj_E : Pairwise (Function.onFun Disjoint fun a : u ↦
        Metric.ball (⟨yx a.1, hyxE a.1⟩ : E) (rx a.1)) := fun a b hab ↦
      Set.disjoint_left.mpr fun z hza hzb ↦
        Set.disjoint_left.mp (hudisj a.2 b.2 (Subtype.coe_injective.ne hab))
          (by simpa [Metric.mem_ball, Subtype.dist_eq] using hza)
          (by simpa [Metric.mem_ball, Subtype.dist_eq] using hzb)
    have hunion_sub : (⋃ a : u, Metric.ball (⟨yx a.1, hyxE a.1⟩ : E) (rx a.1)) ⊆ S k := by
      refine iUnion_subset fun a z hz ↦ ?_
      have haΩ : a.1 ∈ Ω k := huΩ a.2
      have hta_pos : 0 < Metric.infDist a.1 E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp haΩ.1.1.1
      have hz9 : z.1 ∈ Metric.ball (yx a.1) (9 * Metric.infDist a.1 E) := by
        have hz2 : dist z.1 (yx a.1) < 2 * Metric.infDist a.1 E := by
          simpa [rx, Metric.mem_ball, Subtype.dist_eq] using hz
        rw [Metric.mem_ball]; linarith
      have hdom := ofReal_abs_tentAvg_le_maximal hE hn (f := f) haΩ.1.1 (hyxE a.1) (hdist a.1) hz9
      have h2k_le : ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ENNReal.ofReal |rTentAvg n E f a.1| :=
        ENNReal.ofReal_le_ofReal haΩ.2.1
      have hle : ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ENNReal.ofReal C_avg * M z :=
        h2k_le.trans hdom
      change ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ M z
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (zpow_nonneg zero_le_two k),
        ENNReal.ofReal_inv_of_pos hCavg_pos, mul_comm]
      exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hCavg_pos).ne'
        ENNReal.ofReal_ne_top).mpr hle
    calc ∫⁻ x in Ω k, w x ∂volume
        ≤ ∫⁻ x in ⋃ a : u, (Metric.ball (yx a.1) (4 * rx a.1) ∩ nearSet E),
            w x ∂volume :=
            lintegral_mono_set hΩ_cov
      _ ≤ ∑' a : u, ∫⁻ x in Metric.ball (yx a.1) (4 * rx a.1) ∩ nearSet E,
            w x ∂volume :=
            lintegral_iUnion_le _ _
      _ ≤ ∑' a : u, ENNReal.ofReal (A * (8 : ℝ) ^ n * C) *
            μE (Metric.ball (⟨yx a.1, hyxE a.1⟩ : E) (rx a.1)) :=
            tsum_le_tsum hball_w
      _ = ENNReal.ofReal (A * (8 : ℝ) ^ n * C) *
            ∑' a : u, μE (Metric.ball (⟨yx a.1, hyxE a.1⟩ : E) (rx a.1)) :=
            ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (A * (8 : ℝ) ^ n * C) *
            μE (⋃ a : u, Metric.ball (⟨yx a.1, hyxE a.1⟩ : E) (rx a.1)) := by
            rw [measure_iUnion hdisj_E (fun _ ↦ measurableSet_ball)]
      _ ≤ ENNReal.ofReal (A * (8 : ℝ) ^ n * C) * μE (S k) := by gcongr
  -- Combine level sets via dyadic layer-cake sum and the L² maximal inequality.
  have hcap_meas : MeasurableSet (nearCap N) :=
    (measurableSet_nearSet hE.isClosed).inter
      (measurableSet_le (Metric.continuous_infDist_pt E).measurable measurable_const)
  have hΩ0_zero : ∫⁻ x in Ω0, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume = 0 := by
    have hΩ0_eq :
        ∀ x ∈ Ω0, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x = 0 := fun x hx ↦ by
      simp [hx.2]
    refine le_antisymm ?_ bot_le
    have hΩ0_meas : MeasurableSet Ω0 := by
      have hcont : Continuous ((nearCap N).domRestrict (rTentAvg n E f)) :=
        continuousOn_iff_continuous_domRestrict.mp
          ((hE.continuousOn_tentAvg hn hf).mono inter_subset_left)
      have heq : Ω0 = (Subtype.val : nearCap N → EuclideanSpace ℝ (Fin (n + 1))) ''
          ((nearCap N).domRestrict (rTentAvg n E f) ⁻¹' {0}) := by
        ext x
        constructor
        · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
        · rintro ⟨⟨y, hy⟩, h0, rfl⟩; exact ⟨hy, h0⟩
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe hcap_meas).measurableSet_image.mpr
        (hcont.measurable (measurableSet_singleton 0))
    calc ∫⁻ x in Ω0, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume
        ≤ ∫⁻ _x in Ω0, (0 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' hΩ0_meas fun x hx ↦ (hΩ0_eq x hx).le
      _ = 0 := lintegral_zero
  have hΩ_sq (k : ℤ) :
      ∫⁻ x in Ω k, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) * ∫⁻ x in Ω k, w x ∂volume := by
    have hΩ_meas : MeasurableSet (Ω k) := by
      have hcont : Continuous ((nearCap N).domRestrict (fun x ↦ |rTentAvg n E f x|)) :=
        continuousOn_iff_continuous_domRestrict.mp
          (((hE.continuousOn_tentAvg hn hf).mono inter_subset_left).abs)
      have heq : Ω k = (Subtype.val : nearCap N → EuclideanSpace ℝ (Fin (n + 1))) ''
          ((nearCap N).domRestrict (fun x ↦ |rTentAvg n E f x|) ⁻¹'
            Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
        ext x
        constructor
        · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
        · rintro ⟨⟨y, hy⟩, hI, rfl⟩; exact ⟨hy, hI⟩
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe hcap_meas).measurableSet_image.mpr
        (hcont.measurable measurableSet_Ico)
    calc ∫⁻ x in Ω k, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume
        ≤ ∫⁻ x in Ω k, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) * w x ∂volume := by
          refine setLIntegral_mono' hΩ_meas fun x hx ↦
            mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          rw [← sq_abs, show (2 : ℝ) ^ (2 * (k + 1)) = ((2 : ℝ) ^ (k + 1)) ^ 2 by
            rw [mul_comm, zpow_mul, zpow_two, sq]]
          exact pow_le_pow_left₀ (abs_nonneg _) hx.2.2.le 2
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) * ∫⁻ x in Ω k, w x ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hlayer : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) * μE (S k) ≤
      ENNReal.ofReal (16 / 3 * C_avg ^ 2) * ∫⁻ z, M z ^ (2 : ℝ) ∂μE := by
    have hterm (k : ℤ) : ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) * μE (S k) =
        ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
          (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μE := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (hS_meas k),
        setLIntegral_const, one_mul]
    simp_rw [hterm]
    rw [← lintegral_tsum fun k ↦
      ((measurable_const.indicator (hS_meas k)).const_mul _).aemeasurable]
    calc ∫⁻ z, ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
            (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μE
        ≤ ∫⁻ z, ENNReal.ofReal (16 / 3 * C_avg ^ 2) * M z ^ (2 : ℝ) ∂μE := by
          refine lintegral_mono fun z ↦ ?_
          have hconv : (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
              (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) =
              fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
                (if ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ M z then 1 else 0) := by
            ext k
            by_cases hz : ENNReal.ofReal ((2 : ℝ) ^ k / C_avg) ≤ M z
            · simp [S, hz]
            · simp [S, hz]
          rw [hconv]
          exact tsum_dyadic_indicator_le hCavg_pos (M z)
      _ = ENNReal.ofReal (16 / 3 * C_avg ^ 2) * ∫⁻ z, M z ^ (2 : ℝ) ∂μE :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hmax_l2 : ∫⁻ z, M z ^ (2 : ℝ) ∂μE ≤
      ENNReal.ofReal (8 * C_d ^ 6) * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
    have hM := (hE.rzDoublingMeasure_comap hn).lintegral_rpow_uncenteredMaximalFunction_le
      hf_aem (p := 2) one_lt_two
    let C_nn : ℝ≥0 := ⟨C_d, le_max_of_le_left zero_le_one⟩
    have hc_eq : ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (C_nn : ℝ≥0∞) ^ 6 =
        ENNReal.ofReal (8 * C_d ^ 6) := by
      have hcoe : (C_nn : ℝ≥0∞) = ENNReal.ofReal C_d :=
        (ENNReal.ofReal_eq_coe_nnreal (le_max_of_le_left zero_le_one)).symm
      rw [hcoe, ← ENNReal.ofReal_pow hCd_pos.le, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num
    have hfun_eq : ∫⁻ z, ‖(f ∘ Subtype.val) z‖ₑ ^ (2 : ℝ) ∂μE =
        ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
      have hpt : (fun z : E ↦ ‖(f ∘ Subtype.val) z‖ₑ ^ (2 : ℝ)) =
          fun z : E ↦ ENNReal.ofReal (f z.1 ^ 2) := by
        ext z
        rw [Function.comp_apply, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      rw [hpt]
      exact lintegral_subtype_comap hE.isClosed.measurableSet (fun y ↦ ENNReal.ofReal (f y ^ 2))
    rwa [hc_eq, hfun_eq] at hM
  calc ∫⁻ x in nearCap N, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume
      ≤ ∫⁻ x in Ω0 ∪ ⋃ k : ℤ, Ω k,
          ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume :=
          lintegral_mono_set hcov_cap
    _ ≤ ∫⁻ x in Ω0, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume +
          ∫⁻ x in ⋃ k : ℤ, Ω k, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume :=
          lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k : ℤ, Ω k, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume := by
          rw [hΩ0_zero, zero_add]
    _ ≤ ∑' k : ℤ, ∫⁻ x in Ω k, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) * w x ∂volume :=
          lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
          (ENNReal.ofReal (A * (8 : ℝ) ^ n * C) * μE (S k)) :=
          tsum_le_tsum fun k ↦ (hΩ_sq k).trans (mul_le_mul_right (hΩ_le k) _)
    _ = ENNReal.ofReal (A * (8 : ℝ) ^ n * C) *
          ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) * μE (S k) := by
          have hswap : ∀ k : ℤ,
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) *
                (ENNReal.ofReal (A * (8 : ℝ) ^ n * C) * μE (S k)) =
                ENNReal.ofReal (A * (8 : ℝ) ^ n * C) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (2 * (k + 1))) * μE (S k)) := fun k ↦ by ring
          simp_rw [hswap]
          exact ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (A * (8 : ℝ) ^ n * C) *
          (ENNReal.ofReal (16 / 3 * C_avg ^ 2) *
            (ENNReal.ofReal (8 * C_d ^ 6) *
              ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])) := by
          gcongr; exact hlayer.trans (mul_le_mul_right hmax_l2 _)
    _ = ENNReal.ofReal (C_emb * A) * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp only [C_emb]; ring

end CarlesonEmbedding

/-! ### Section 3: Theorem 1C — Carleson Sufficiency for Riesz Square Functions -/

section CarlesonSufficiency

/-- **Theorem 1C (Coordinate Riesz Square-Function $T(1)$ Theorem)**: On any $(n, C)$-ADR set
$E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$), if the constant-input square-function weight
$x \mapsto \mathrm{dist}(x, E)^{-1} |\Theta_{j,k}(1)(x)|^2$ satisfies the Carleson packing
condition with constant $A \ge 0$, then
$\int_{E^c} \mathrm{dist}(x, E)^{-1} |\Theta_{j,k} f(x)|^2 \, dx
\le (C_0 + C_1 A) \lVert f \rVert_{L^2(E)}^2$ for every $f \in L^2(\mathcal{H}^n \llcorner_E)$,
where $C_0, C_1 > 0$ depend only on $n$ and $C$. -/
theorem exists_lintegral_rieszTheta_le_of_carleson (n : ℕ) (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 < C) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ (j k : Fin (n + 1)) {A : ℝ}, 0 ≤ A →
          IsCarlesonWeightOn n A E
            (fun x ↦ ENNReal.ofReal ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)) →
          ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
            ∫⁻ x in Eᶜ,
                ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
              ENNReal.ofReal (C₀ + C₁ * A) *
                ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  obtain ⟨C_can, hCcan_pos, hcan⟩ := exists_lintegral_rieszCancelOp_sq_le hn hC
  obtain ⟨C_far, hCfar_pos, hfar⟩ := exists_lintegral_rieszTheta_far_le n hn hC
  obtain ⟨C_emb, hCemb_pos, hemb⟩ :=
    exists_lintegral_tentAvg_sq_mul_le_of_isCarlesonWeightOn n hn hC
  refine ⟨2 * C_can + C_far, 2 * C_emb, by positivity, by positivity,
    fun E hE j k A hA hCarl f hf ↦ ?_⟩
  have hnear_sub : nearSet E ⊆ Eᶜ := fun _ hx ↦ hx.1
  have hcompl_eq : Eᶜ = nearSet E ∪ (Eᶜ \ nearSet E) := (union_sdiff_cancel hnear_sub).symm
  have hcan_meas : AEMeasurable
      (fun x ↦ ENNReal.ofReal (2 * ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E)))
      (volume.restrict (nearSet E)) := by
    have hcont : ContinuousOn
        (fun x ↦ 2 * ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E)) (nearSet E) :=
      continuousOn_const.mul (((hE.continuousOn_rieszCancelOp hn j k hf).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          ((hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1).ne')
    exact (hcont.aestronglyMeasurable
      (measurableSet_nearSet hE.isClosed)).aemeasurable.ennreal_ofReal
  have hnear_le :
      ∫⁻ x in nearSet E,
          ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
        ENNReal.ofReal (2 * C_can + 2 * C_emb * A) *
          ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
    have hpt : ∀ x ∈ nearSet E,
        ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ≤
          ENNReal.ofReal (2 * ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E)) +
            ENNReal.ofReal 2 * (ENNReal.ofReal ((rTentAvg n E f x) ^ 2) *
              ENNReal.ofReal ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)) :=
      fun x hx ↦ by
        have ht_pos : 0 < Metric.infDist x E :=
          (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
        have hdecomp : rieszTheta n j k E f x =
            rieszCancelOp n j k E f x + rieszThetaOne n j k E x * rTentAvg n E f x := by
          rw [rieszCancelOp_def]; ring
        have hsq : (rieszTheta n j k E f x) ^ 2 ≤
            2 * (rieszCancelOp n j k E f x) ^ 2 +
              2 * ((rTentAvg n E f x) ^ 2 * (rieszThetaOne n j k E x) ^ 2) := by
          rw [hdecomp]
          nlinarith [sq_nonneg (rieszCancelOp n j k E f x -
            rieszThetaOne n j k E x * rTentAvg n E f x)]
        have hdiv : (rieszTheta n j k E f x) ^ 2 / Metric.infDist x E ≤
            2 * ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) +
              2 * ((rTentAvg n E f x) ^ 2 *
                ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)) := by
          rw [div_le_iff₀ ht_pos]
          calc (rieszTheta n j k E f x) ^ 2
              ≤ 2 * (rieszCancelOp n j k E f x) ^ 2 +
                  2 * ((rTentAvg n E f x) ^ 2 * (rieszThetaOne n j k E x) ^ 2) := hsq
            _ = (2 * ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) +
                  2 * ((rTentAvg n E f x) ^ 2 *
                    ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E))) *
                  Metric.infDist x E := by field_simp
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hdiv
    calc ∫⁻ x in nearSet E,
          ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume
        ≤ ∫⁻ x in nearSet E,
            (ENNReal.ofReal (2 * ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E)) +
              ENNReal.ofReal 2 * (ENNReal.ofReal ((rTentAvg n E f x) ^ 2) *
                ENNReal.ofReal ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E))) ∂volume :=
            setLIntegral_mono' (measurableSet_nearSet hE.isClosed) hpt
      _ = (∫⁻ x in nearSet E,
            ENNReal.ofReal (2 * ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E)) ∂volume) +
          (∫⁻ x in nearSet E, ENNReal.ofReal 2 * (ENNReal.ofReal ((rTentAvg n E f x) ^ 2) *
            ENNReal.ofReal ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E)) ∂volume) :=
            lintegral_add_left' hcan_meas _
      _ = ENNReal.ofReal 2 *
            (∫⁻ x in nearSet E,
              ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) ∂volume) +
          ENNReal.ofReal 2 *
            (∫⁻ x in nearSet E, ENNReal.ofReal ((rTentAvg n E f x) ^ 2) *
              ENNReal.ofReal ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E) ∂volume) := by
            simp_rw [ENNReal.ofReal_mul zero_le_two]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal 2 *
            (ENNReal.ofReal C_can * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) +
          ENNReal.ofReal 2 *
            (ENNReal.ofReal (C_emb * A) * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) := by
            gcongr
            · exact hcan hE j k hf
            · exact hemb hE hA hCarl hf
      _ = ENNReal.ofReal (2 * C_can + 2 * C_emb * A) *
            ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
            rw [← mul_assoc, ← mul_assoc, ← add_mul,
              ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2; ring
  calc ∫⁻ x in Eᶜ,
        ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume
      = ∫⁻ x in nearSet E ∪ (Eᶜ \ nearSet E),
          ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume := by
          rw [← hcompl_eq]
    _ ≤ (∫⁻ x in nearSet E,
          ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume) +
        (∫⁻ x in Eᶜ \ nearSet E,
          ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume) :=
          lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * C_can + 2 * C_emb * A) *
          (∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) +
        ENNReal.ofReal C_far * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] :=
          add_le_add hnear_le (hfar hE j k hf)
    _ = ENNReal.ofReal ((2 * C_can + C_far) + (2 * C_emb) * A) *
          ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hCfar_pos.le]
          congr 2; ring

/-- **Theorem 1C (Vector Riesz Layer Potential Square-Function $T(1)$ Theorem)**: On any
$(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$), if every coordinate constant-input
weight $x \mapsto \mathrm{dist}(x, E)^{-1} |\Theta_{j,k}(1)(x)|^2$ ($j, k \in \mathrm{Fin}(n+1)$)
satisfies `MeasureTheory.IsCarlesonWeightOn n A E`, then
$\int_{E^c} \mathrm{dist}(x, E) \lVert D(\mathcal{R}_E f)(x) \rVert^2 \, dx
\le (C_0 + C_1 A) \lVert f \rVert_{L^2(E)}^2$ for every $f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem exists_lintegral_vectorRiesz_le_of_carleson (n : ℕ) (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 < C) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ {A : ℝ}, 0 ≤ A →
          (∀ j k : Fin (n + 1), IsCarlesonWeightOn n A E
            (fun x ↦ ENNReal.ofReal ((rieszThetaOne n j k E x) ^ 2 / Metric.infDist x E))) →
          ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
            ∫⁻ x in Eᶜ,
                ENNReal.ofReal (Metric.infDist x E *
                  ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
              ENNReal.ofReal (C₀ + C₁ * A) *
                ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hcoord⟩ :=
    exists_lintegral_rieszTheta_le_of_carleson n hn hC
  set N2 : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hN2_pos : 0 < N2 := by positivity
  refine ⟨N2 * c₀, N2 * c₁, by positivity, by positivity, fun E hE A hA hCarl f hf ↦ ?_⟩
  have hmeas_jk (j k : Fin (n + 1)) : AEMeasurable
      (fun x ↦ ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E))
      (volume.restrict Eᶜ) := by
    have hcont : ContinuousOn
        (fun x ↦ (rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) Eᶜ :=
      ((hE.continuousOn_rieszTheta hn j k hf).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          ((hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx).ne'
    exact (hcont.aestronglyMeasurable hE.isClosed.measurableSet.compl).aemeasurable.ennreal_ofReal
  have hpt : ∀ x ∈ Eᶜ,
      ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ≤
      ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) := fun x hx ↦ by
    have ht_pos : 0 < Metric.infDist x E :=
      (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
    have hhs := norm_fderiv_vectorRieszLayerPotential_sq_le ⟨C, hE⟩ hf hx
    have hsum_eq :
        Metric.infDist x E * ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]) ^ 2 =
        ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (rieszTheta n j k E f x) ^ 2 / Metric.infDist x E := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rieszTheta_def]; field_simp
    have hreal : Metric.infDist x E * ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2 ≤
        ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (rieszTheta n j k E f x) ^ 2 / Metric.infDist x E :=
      (mul_le_mul_of_nonneg_left hhs ht_pos.le).trans_eq hsum_eq
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity
  calc ∫⁻ x in Eᶜ,
        ENNReal.ofReal (Metric.infDist x E *
          ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume
      ≤ ∫⁻ x in Eᶜ, ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E) ∂volume :=
          setLIntegral_mono' hE.isClosed.measurableSet.compl hpt
    _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          ∫⁻ x in Eᶜ, ENNReal.ofReal ((rieszTheta n j k E f x) ^ 2 / Metric.infDist x E)
            ∂volume := by
          rw [lintegral_finsetSum' _ fun j _ ↦
            Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas_jk j k]
          refine Finset.sum_congr rfl fun j _ ↦
            lintegral_finsetSum' _ fun k _ ↦ hmeas_jk j k
    _ ≤ ∑ _j : Fin (n + 1), ∑ _k : Fin (n + 1),
          ENNReal.ofReal (c₀ + c₁ * A) * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            hcoord hE j k hA (hCarl j k) hf
    _ = ENNReal.ofReal (N2 * c₀ + N2 * c₁ * A) *
          ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc]
          have hcard :
              ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal N2 := by
            dsimp only [N2]
            rw [sq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          rw [hcard, ← ENNReal.ofReal_mul hN2_pos.le]
          congr 2; ring

end CarlesonSufficiency

end MeasureTheory
