module

public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraph
public import PaperLib.Analysis.QuantitativeRectifiability.RieszSquareFunction

import PaperLib.Analysis.QuantitativeRectifiability.LipschitzGraphFTC
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Coordinate Riesz Square-Function Bounds on Rotated Lipschitz Graphs

This module establishes the uniform $L^2$ square-function bound for the normalized coordinate
Riesz derivative operators `MeasureTheory.rieszTheta` on every rotated $M$-Lipschitz graph
$\Gamma \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$):

1. **Clifford-free algebraic inversion and Carleson packing**:
   Combining the tangential FTC identity
   `MeasureTheory.rieszTheta_graphWeightB_add_graphWeightBk_eq_zero` with symmetry and trace-zero
   harmonicity of the Hessian matrix $m_{j,k}(x) = \Theta_{j,k}(1)(x)$ inverts the approximate
   nullity relations pointwise against the cancellation operators $R_{p, q}(b)$ and
   $R_{p, n}(b_q)$. Localizing to $B(y_0, 10 r)$ and applying Theorem 1A
   (`MeasureTheory.exists_lintegral_rieszCancelOp_sq_le`) proves
   `MeasureTheory.IsCarlesonWeightOn` for $\mathrm{dist}(x, \Gamma)^{-1} |\Theta_{j,k}(1)(x)|^2$.
2. **Theorem 1C and orthogonal invariance**:
   Applying Theorem 1C (`MeasureTheory.exists_lintegral_rieszTheta_le_of_carleson`) and the
   orthogonal transformation law `MeasureTheory.rieszDerivKernel_linearIsometryEquiv` yields the
   uniform coordinate square-function bound
   `MeasureTheory.exists_lintegral_rieszTheta_le_of_isRotatedLipschitzGraphWith` on all rotated
   $M$-Lipschitz graphs.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Clifford-Free Algebraic Inversion and Carleson Packing on Unrotated Graphs -/

section CarlesonUnrotated

/-- Pointwise Semmes algebraic inversion for symmetric trace-zero matrices. -/
private lemma abs_matrix_le_of_symm_trace_zero {n : ℕ}
    (m : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsymm : ∀ j k, m j k = m k j)
    (htrace : ∑ j : Fin (n + 1), m j j = 0)
    {a c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) (ha_lo : c ≤ a) (ha_hi : a ≤ 1)
    (ak : Fin n → ℝ) (hak : ∀ k, |ak k| ≤ 1)
    (E : Fin (n + 1) → Fin n → ℝ)
    (hE : ∀ j k, m j k.castSucc * a + m j (Fin.last n) * ak k = E j k)
    (j k : Fin (n + 1)) :
    |m j k| ≤ 4 * c⁻¹ ^ 4 * ∑ p : Fin (n + 1), ∑ q : Fin n, |E p q| := by
  set S : ℝ := ∑ p : Fin (n + 1), ∑ q : Fin n, |E p q|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcinv_ge : 1 ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le
  have ha_pos : 0 < a := lt_of_lt_of_le hc_pos ha_lo
  have hainv_le : a⁻¹ ≤ c⁻¹ := inv_anti₀ hc_pos ha_lo
  have hEpq_le (p : Fin (n + 1)) (q : Fin n) : |E p q| ≤ S := by
    calc |E p q|
        ≤ ∑ r : Fin n, |E p r| :=
          Finset.single_le_sum (f := fun r ↦ |E p r|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
      _ ≤ S := Finset.single_le_sum (f := fun p' ↦ ∑ r : Fin n, |E p' r|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  have hlast_eq : m (Fin.last n) (Fin.last n) * (a ^ 2 + ∑ q : Fin n, ak q ^ 2) =
      (∑ q : Fin n, E (Fin.last n) q * ak q) - a * ∑ q : Fin n, E q.castSucc q := by
    have h1 : ∑ q : Fin n, E (Fin.last n) q * ak q =
        (∑ q : Fin n, m (Fin.last n) q.castSucc * a * ak q) +
          m (Fin.last n) (Fin.last n) * ∑ q : Fin n, ak q ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hE (Fin.last n) q]; ring
    have h2 : a * ∑ q : Fin n, E q.castSucc q =
        (∑ q : Fin n, m q.castSucc q.castSucc) * a ^ 2 +
          ∑ q : Fin n, m (Fin.last n) q.castSucc * a * ak q := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hE q.castSucc q, hsymm (Fin.last n) q.castSucc]; ring
    have htr : ∑ q : Fin n, m q.castSucc q.castSucc = - m (Fin.last n) (Fin.last n) := by
      rw [Fin.sum_univ_castSucc] at htrace; linarith
    rw [h1, h2, htr]; ring
  have hdenom_ge : c ^ 2 ≤ a ^ 2 + ∑ q : Fin n, ak q ^ 2 := by
    have hsum_nn : 0 ≤ ∑ q : Fin n, ak q ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : c ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hc_pos.le ha_lo 2
    linarith
  have hsum1_le : |∑ q : Fin n, E (Fin.last n) q * ak q| ≤ S := by
    calc |∑ q : Fin n, E (Fin.last n) q * ak q|
        ≤ ∑ q : Fin n, |E (Fin.last n) q * ak q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin n, |E (Fin.last n) q| := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hak q)
      _ ≤ S := Finset.single_le_sum (f := fun p ↦ ∑ q : Fin n, |E p q|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Fin.last n))
  have hsum2_le : |a * ∑ q : Fin n, E q.castSucc q| ≤ S := by
    rw [abs_mul, abs_of_pos ha_pos]
    calc a * |∑ q : Fin n, E q.castSucc q|
        ≤ 1 * ∑ q : Fin n, |E q.castSucc q| :=
          mul_le_mul ha_hi (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ = ∑ q : Fin n, |E q.castSucc q| := one_mul _
      _ ≤ ∑ q : Fin n, ∑ p : Fin (n + 1), |E p q| :=
          Finset.sum_le_sum fun q _ ↦
            Finset.single_le_sum (f := fun p ↦ |E p q|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ q.castSucc)
      _ = S := Finset.sum_comm
  have hlast_le : |m (Fin.last n) (Fin.last n)| ≤ 2 * c⁻¹ ^ 2 * S := by
    have hpos_d : 0 < a ^ 2 + ∑ q : Fin n, ak q ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hc_pos) hdenom_ge
    have hmul : |m (Fin.last n) (Fin.last n)| * (a ^ 2 + ∑ q : Fin n, ak q ^ 2) ≤ 2 * S := by
      rw [← abs_of_pos hpos_d, ← abs_mul, hlast_eq]
      exact (abs_sub _ _).trans (by linarith [hsum1_le, hsum2_le])
    have hmul2 : |m (Fin.last n) (Fin.last n)| * c ^ 2 ≤ 2 * S :=
      (mul_le_mul_of_nonneg_left hdenom_ge (abs_nonneg _)).trans hmul
    calc |m (Fin.last n) (Fin.last n)|
        = (|m (Fin.last n) (Fin.last n)| * c ^ 2) * c⁻¹ ^ 2 := by rw [inv_pow]; field_simp
      _ ≤ (2 * S) * c⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hmul2 (by positivity)
      _ = 2 * c⁻¹ ^ 2 * S := by ring
  have hrow_le (q : Fin n) : |m (Fin.last n) q.castSucc| ≤ 3 * c⁻¹ ^ 3 * S := by
    have heq : m (Fin.last n) q.castSucc =
        a⁻¹ * (E (Fin.last n) q - m (Fin.last n) (Fin.last n) * ak q) := by
      have h := hE (Fin.last n) q; field_simp; linarith
    calc |m (Fin.last n) q.castSucc|
        = a⁻¹ * |E (Fin.last n) q - m (Fin.last n) (Fin.last n) * ak q| := by
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
      _ ≤ c⁻¹ * (|E (Fin.last n) q| + |m (Fin.last n) (Fin.last n)| * |ak q|) := by
          gcongr
          simpa [abs_mul] using abs_sub (E (Fin.last n) q) (m (Fin.last n) (Fin.last n) * ak q)
      _ ≤ c⁻¹ * (S + (2 * c⁻¹ ^ 2 * S) * 1) := by
          gcongr
          · exact hEpq_le (Fin.last n) q
          · exact hak q
      _ = c⁻¹ * S + 2 * c⁻¹ ^ 3 * S := by ring
      _ ≤ c⁻¹ ^ 3 * S + 2 * c⁻¹ ^ 3 * S := by
          have hc3 : c⁻¹ ≤ c⁻¹ ^ 3 := by nlinarith
          gcongr
      _ = 3 * c⁻¹ ^ 3 * S := by ring
  have h34 : 3 * c⁻¹ ^ 3 ≤ 4 * c⁻¹ ^ 4 := by
    have h1 : c⁻¹ ^ 3 ≤ c⁻¹ ^ 4 := by
      calc c⁻¹ ^ 3 = c⁻¹ ^ 3 * 1 := (mul_one _).symm
        _ ≤ c⁻¹ ^ 3 * c⁻¹ := mul_le_mul_of_nonneg_left hcinv_ge (by positivity)
        _ = c⁻¹ ^ 4 := by ring
    linarith [show (0 : ℝ) ≤ c⁻¹ ^ 4 by positivity]
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · refine Fin.lastCases ?_ (fun q ↦ ?_) k
    · have h24 : 2 * c⁻¹ ^ 2 ≤ 4 * c⁻¹ ^ 4 := by nlinarith [sq_nonneg (c⁻¹ - 1)]
      exact hlast_le.trans (mul_le_mul_of_nonneg_right h24 hS_nn)
    · exact (hrow_le q).trans (mul_le_mul_of_nonneg_right h34 hS_nn)
  · refine Fin.lastCases ?_ (fun q ↦ ?_) k
    · rw [hsymm]; exact (hrow_le i).trans (mul_le_mul_of_nonneg_right h34 hS_nn)
    · have heq : m i.castSucc q.castSucc =
          a⁻¹ * (E i.castSucc q - m i.castSucc (Fin.last n) * ak q) := by
        have h := hE i.castSucc q; field_simp; linarith
      have h3 : |m i.castSucc (Fin.last n)| ≤ 3 * c⁻¹ ^ 3 * S := by
        rw [hsymm]; exact hrow_le i
      calc |m i.castSucc q.castSucc|
          = a⁻¹ * |E i.castSucc q - m i.castSucc (Fin.last n) * ak q| := by
            rw [heq, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
        _ ≤ c⁻¹ * (|E i.castSucc q| + |m i.castSucc (Fin.last n)| * |ak q|) := by
            gcongr
            simpa [abs_mul] using abs_sub (E i.castSucc q) (m i.castSucc (Fin.last n) * ak q)
        _ ≤ c⁻¹ * (S + (3 * c⁻¹ ^ 3 * S) * 1) := by
            gcongr
            · exact hEpq_le i.castSucc q
            · exact hak q
        _ = c⁻¹ * S + 3 * c⁻¹ ^ 4 * S := by ring
        _ ≤ c⁻¹ ^ 4 * S + 3 * c⁻¹ ^ 4 * S := by
            have hsq : 1 ≤ c⁻¹ ^ 2 := by nlinarith
            have hc4 : c⁻¹ ≤ c⁻¹ ^ 4 := by nlinarith
            gcongr
        _ = 4 * c⁻¹ ^ 4 * S := by ring

/-- Localization decomposition of `rieszCancelOp n j k E g` on `B(y₀, r) ∩ nearSet E`:
splits `g` into its `L²` local part on `B(y₀, 10r)` and its smooth tail outside `B(y₀, 10r)`,
proving continuity and the exact additive decomposition. -/
private lemma rieszCancelOp_bounded_ball_decomp {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (j k : Fin (n + 1)) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ 1)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hy₀ : y₀ ∈ E) {r : ℝ} (hr : 0 < r) :
    let B10 := Metric.ball y₀ (10 * r)
    MemLp (B10.indicator g) 2 (μH[n].restrict E) ∧
    ContinuousOn (rieszCancelOp n j k E g) (Metric.ball y₀ r ∩ nearSet E) ∧
    ∀ x ∈ Metric.ball y₀ r ∩ nearSet E,
      rieszCancelOp n j k E g x =
        rieszCancelOp n j k E (B10.indicator g) x +
          rieszTheta n j k E (B10ᶜ.indicator g) x ∧
      |rieszTheta n j k E (B10ᶜ.indicator g) x| ≤
        (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) *
          ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹))) *
          (Metric.infDist x E / r) := by
  intro B10
  let gLoc := B10.indicator g
  let gTail := B10ᶜ.indicator g
  have hB10_meas : MeasurableSet B10 := measurableSet_ball
  have hB10_fin : μH[n] (E ∩ B10) < ∞ :=
    (hE.upper_bound_all hn y₀ (by positivity)).trans_lt ENNReal.ofReal_lt_top
  have hgLoc_mem2 : MemLp gLoc 2 (μH[n].restrict E) := by
    refine (memLp_two_iff_integrable_sq (hg_meas.indicator hB10_meas).aestronglyMeasurable).mpr ?_
    have hdom : Integrable (B10.indicator (fun _ ↦ (1 : ℝ))) (μH[n].restrict E) := by
      refine (integrable_indicator_iff hB10_meas).mpr ?_
      rw [IntegrableOn, Measure.restrict_restrict hB10_meas, inter_comm]
      exact integrableOn_const (by simpa [inter_comm] using hB10_fin.ne)
    refine hdom.mono' ((hg_meas.indicator hB10_meas).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ B10
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      nlinarith [hg_bdd y, abs_nonneg (g y), sq_abs (g y)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_pow two_ne_zero]
  have htail_dom (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Metric.ball y₀ r ∩ nearSet E)
      (y : EuclideanSpace ℝ (Fin (n + 1))) (hyE : y ∈ E) :
      |rieszDerivKernel n j k (x - y) * gTail y| ≤
        ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (r + ‖y₀ - y‖) ^ (-((n : ℝ) + 1)) := by
    by_cases hy : y ∈ B10
    · have hg0 : gTail y = 0 := Set.indicator_of_notMem (by simpa using hy) _
      rw [hg0, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx.2.1 (h ▸ hyE)
      have hy_ge : 10 * r ≤ ‖y₀ - y‖ := by
        simpa [B10, Metric.mem_ball, dist_comm, dist_eq_norm] using hy
      have hx_lt : ‖y₀ - x‖ < r := by
        simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hx.1
      have hxy_ge : (1 / 2 : ℝ) * (r + ‖y₀ - y‖) ≤ ‖x - y‖ := by
        have htri : ‖y₀ - y‖ ≤ ‖y₀ - x‖ + ‖x - y‖ := by
          simpa [dist_eq_norm] using dist_triangle y₀ x y
        linarith
      have hpow : ‖x - y‖ ^ (-((n : ℝ) + 1)) ≤
          (2 : ℝ) ^ (n + 1) * (r + ‖y₀ - y‖) ^ (-((n : ℝ) + 1)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge
          (by linarith : -((n : ℝ) + 1) ≤ 0)
        rw [Real.mul_rpow (by positivity) (by positivity)] at h1
        have h2eq : ((1 / 2 : ℝ)) ^ (-((n : ℝ) + 1)) = (2 : ℝ) ^ (n + 1) := by
          rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
            ← Real.rpow_natCast (2 : ℝ) (n + 1)]
          push_cast; rfl
        rwa [h2eq] at h1
      have hgt : |gTail y| ≤ 1 := by
        dsimp only [gTail]; rw [Set.indicator_of_mem hy]; exact hg_bdd y
      rw [abs_mul]
      calc |rieszDerivKernel n j k (x - y)| * |gTail y|
          ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) * 1 :=
            mul_le_mul (abs_rieszDerivKernel_le j k hne) hgt (abs_nonneg _) (by positivity)
        _ = ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) := mul_one _
        _ ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * (r + ‖y₀ - y‖) ^ (-((n : ℝ) + 1))) := by gcongr
        _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (r + ‖y₀ - y‖) ^ (-((n : ℝ) + 1)) := by ring
  have hsplit (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ∈ Metric.ball y₀ r ∩ nearSet E) :
      rieszCancelOp n j k E g x =
        rieszCancelOp n j k E gLoc x + rieszTheta n j k E gTail x := by
    have ht_pos : 0 < Metric.infDist x E :=
      (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.2.1
    have ht_lt : Metric.infDist x E < r :=
      (Metric.infDist_le_dist_of_mem hy₀).trans_lt (Metric.mem_ball.mp hx.1)
    have havg_eq : rTentAvg n E g x = rTentAvg n E gLoc x := by
      rw [tentAvg_def, tentAvg_def]; congr 1
      refine setIntegral_congr_fun hE.isClosed.measurableSet fun y _ ↦ ?_
      by_cases hy : y ∈ B10
      · simp [gLoc, hy]
      · have hfar : 8 * Metric.infDist x E ≤ ‖x - y‖ := by
          have hy_ge : 10 * r ≤ dist y y₀ := by simpa [B10, Metric.mem_ball] using hy
          have hx_lt : dist x y₀ < r := Metric.mem_ball.mp hx.1
          have htri : dist y y₀ ≤ dist x y + dist x y₀ := by
            rw [dist_comm x y]; exact dist_triangle y x y₀
          rw [← dist_eq_norm]; linarith
        simp [gLoc, hy, tentKernel_eq_zero_of_le ht_pos hfar]
    have hint_loc : IntegrableOn (fun y ↦ rieszDerivKernel n j k (x - y) * gLoc y) E μH[n] := by
      refine (hE.integrableOn_rieszDerivKernel hn j k hx.2.1).norm.mono'
        ((hE.integrableOn_rieszDerivKernel hn j k hx.2.1).aestronglyMeasurable.mul
          (hg_meas.indicator hB10_meas).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      by_cases hy : y ∈ B10 <;> simp [gLoc, hy, hg_bdd y]
    have hint_tail : IntegrableOn (fun y ↦ rieszDerivKernel n j k (x - y) * gTail y) E μH[n] := by
      refine (hE.integrableOn_rieszDerivKernel hn j k hx.2.1).norm.mono'
        ((hE.integrableOn_rieszDerivKernel hn j k hx.2.1).aestronglyMeasurable.mul
          (hg_meas.indicator hB10_meas.compl).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      by_cases hy : y ∈ B10ᶜ <;> simp [gTail, hy, hg_bdd y]
    rw [rieszCancelOp_def, rieszCancelOp_def, havg_eq, rieszTheta_def, rieszTheta_def,
      rieszTheta_def]
    have hadd : (fun y ↦ rieszDerivKernel n j k (x - y) * g y) =
        fun y ↦ rieszDerivKernel n j k (x - y) * gLoc y +
          rieszDerivKernel n j k (x - y) * gTail y := by
      ext y; by_cases hy : y ∈ B10 <;> simp [gLoc, gTail, hy]
    rw [hadd, integral_add hint_loc hint_tail]; ring
  have hcont_tail : ContinuousOn (rieszTheta n j k E gTail) (Metric.ball y₀ r ∩ nearSet E) := by
    refine (Metric.continuous_infDist_pt E).continuousOn.mul ?_
    have hdom := (hE.integrable_add_norm_rpow_neg hn y₀ hr zero_lt_one).const_mul
      (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1))
    refine continuousOn_of_dominated (μ := μH[n].restrict E) ?_ ?_ hdom ?_
    · intro x hx
      exact (hE.integrableOn_rieszDerivKernel hn j k hx.2.1).aestronglyMeasurable.mul
        (hg_meas.indicator hB10_meas.compl).aestronglyMeasurable
    · intro x hx
      filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hyE
      rw [Real.norm_eq_abs]; exact htail_dom x hx y hyE
    · filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hyE
      exact ((continuousOn_rieszDerivKernel n j k).comp
        (s := Metric.ball y₀ r ∩ nearSet E)
        (continuous_id.sub continuous_const).continuousOn fun x hx ↦
          sub_ne_zero.mpr fun (h : x = y) ↦ hx.2.1 (h ▸ hyE)).mul continuousOn_const
  have hcont : ContinuousOn (rieszCancelOp n j k E g) (Metric.ball y₀ r ∩ nearSet E) :=
    (((hE.continuousOn_rieszCancelOp hn j k hgLoc_mem2).mono Set.inter_subset_right).add
      hcont_tail).congr hsplit
  refine ⟨hgLoc_mem2, hcont, fun x hx ↦ ⟨hsplit x hx, ?_⟩⟩
  have ht_pos : 0 < Metric.infDist x E :=
    (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.2.1
  have hint_dom := hE.integrable_add_norm_rpow_neg hn y₀ hr zero_lt_one
  have hint_tail : IntegrableOn (fun y ↦ rieszDerivKernel n j k (x - y) * gTail y) E μH[n] := by
    refine (hE.integrableOn_rieszDerivKernel hn j k hx.2.1).norm.mono'
      ((hE.integrableOn_rieszDerivKernel hn j k hx.2.1).aestronglyMeasurable.mul
        (hg_meas.indicator hB10_meas.compl).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    by_cases hy : y ∈ B10ᶜ <;> simp [gTail, hy, hg_bdd y]
  have hint_val : ∫ y in E, (r + ‖y₀ - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] ≤
      ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹)) * r⁻¹ := by
    have hlin := hE.lintegral_add_norm_rpow_neg_le hn y₀ hr zero_lt_one
    rw [Real.rpow_neg_one, Real.rpow_neg_one] at hlin
    have heq := ofReal_integral_eq_lintegral_ofReal hint_dom
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (by positivity) _)
    rw [← heq] at hlin
    have hC_pos := hE.pos_constant
    have h1sub : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ := by norm_num
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin
  rw [rieszTheta_def, abs_mul, abs_of_pos ht_pos]
  calc Metric.infDist x E * |∫ y in E, rieszDerivKernel n j k (x - y) * gTail y ∂μH[n]|
      ≤ Metric.infDist x E * ∫ y in E, |rieszDerivKernel n j k (x - y) * gTail y| ∂μH[n] :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ht_pos.le
    _ ≤ Metric.infDist x E * ∫ y in E,
          ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (r + ‖y₀ - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint_tail.abs (hint_dom.const_mul _)
            hE.isClosed.measurableSet fun y hyE ↦ htail_dom x hx y hyE) ht_pos.le
    _ = Metric.infDist x E * (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) *
          ∫ y in E, (r + ‖y₀ - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n]) := by rw [integral_const_mul]
    _ ≤ Metric.infDist x E * (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) *
          (((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹)) * r⁻¹)) := by
        gcongr
    _ = _ := by ring

/-- Localized Carleson-box square-function bound for `rieszCancelOp` applied to any bounded
measurable function $g$ ($|g| \le 1$) on an $(n, C)$-ADR set $E$. -/
private lemma lintegral_rieszCancelOp_bounded_ball_le {n : ℕ} (hn : 1 ≤ n)
    {C C_can : ℝ} (hC : 0 < C) (hCcan_pos : 0 < C_can)
    (hcan : ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
      ∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
        MemLp f 2 (μH[n].restrict E) →
        ∫⁻ x in nearSet E,
            ENNReal.ofReal ((rieszCancelOp n j k E f x) ^ 2 / Metric.infDist x E) ∂volume ≤
          ENNReal.ofReal C_can * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (j k : Fin (n + 1)) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ 1)
    {y₀ : EuclideanSpace ℝ (Fin (n + 1))} (hy₀ : y₀ ∈ E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.ball y₀ r ∩ nearSet E,
        ENNReal.ofReal ((rieszCancelOp n j k E g x) ^ 2 / Metric.infDist x E) ∂volume ≤
      ENNReal.ofReal
        (2 * C_can * ((10 : ℝ) ^ (n + 1) * C * (10 : ℝ) ^ n) +
          2 * (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) *
            ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹))) ^ 2 *
            (√Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1))) *
        ENNReal.ofReal (r ^ n) := by
  let B10 := Metric.ball y₀ (10 * r)
  let gLoc := B10.indicator g
  let gTail := B10ᶜ.indicator g
  obtain ⟨hgLoc_mem2, _, hdec⟩ :=
    rieszCancelOp_bounded_ball_decomp hn hE j k hg_meas hg_bdd hy₀ hr
  have hB10_fin : μH[n] (E ∩ B10) ≤ ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (10 * r) ^ n) :=
    hE.upper_bound_all hn y₀ (by positivity)
  have hgLoc_l2 : ∫⁻ y in E, ENNReal.ofReal (gLoc y ^ 2) ∂μH[n] ≤
      ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (10 * r) ^ n) := by
    calc ∫⁻ y in E, ENNReal.ofReal (gLoc y ^ 2) ∂μH[n]
        ≤ ∫⁻ y in E, B10.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μH[n] := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ B10
          · dsimp only [gLoc]
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [hg_bdd y, abs_nonneg (g y), sq_abs (g y)])
          · simp [gLoc, hy]
      _ = μH[n] (E ∩ B10) := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_one,
            Measure.restrict_apply measurableSet_ball, inter_comm]
      _ ≤ ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (10 * r) ^ n) := hB10_fin
  set C_tail : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) *
    ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹))
  have h1sub : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ := by norm_num
  have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
  have hpt : ∀ x ∈ Metric.ball y₀ r ∩ nearSet E,
      ENNReal.ofReal ((rieszCancelOp n j k E g x) ^ 2 / Metric.infDist x E) ≤
        ENNReal.ofReal 2 *
          ENNReal.ofReal ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) +
        ENNReal.ofReal (2 * C_tail ^ 2 / r) := fun x hx ↦ by
    have ht_pos : 0 < Metric.infDist x E :=
      (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.2.1
    have ht_lt : Metric.infDist x E < r :=
      (Metric.infDist_le_dist_of_mem hy₀).trans_lt (Metric.mem_ball.mp hx.1)
    obtain ⟨hdecomp, htail_le⟩ := hdec x hx
    have htail_sq : (rieszTheta n j k E gTail x) ^ 2 / Metric.infDist x E ≤ C_tail ^ 2 / r := by
      have hsq : (rieszTheta n j k E gTail x) ^ 2 ≤ C_tail ^ 2 * (Metric.infDist x E / r) ^ 2 := by
        calc (rieszTheta n j k E gTail x) ^ 2
            = |rieszTheta n j k E gTail x| ^ 2 := (sq_abs _).symm
          _ ≤ (C_tail * (Metric.infDist x E / r)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) htail_le 2
          _ = C_tail ^ 2 * (Metric.infDist x E / r) ^ 2 := mul_pow _ _ 2
      rw [div_le_iff₀ ht_pos]
      calc (rieszTheta n j k E gTail x) ^ 2
          ≤ C_tail ^ 2 * (Metric.infDist x E / r) ^ 2 := hsq
        _ = (C_tail ^ 2 / r) * Metric.infDist x E * (Metric.infDist x E / r) := by ring
        _ ≤ (C_tail ^ 2 / r) * Metric.infDist x E * 1 := by
            gcongr; exact (div_le_one hr).mpr ht_lt.le
        _ = C_tail ^ 2 / r * Metric.infDist x E := mul_one _
    have hsq_real : (rieszCancelOp n j k E g x) ^ 2 / Metric.infDist x E ≤
        2 * ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) + 2 * C_tail ^ 2 / r := by
      rw [hdecomp]
      have h2 : (rieszCancelOp n j k E gLoc x + rieszTheta n j k E gTail x) ^ 2 ≤
          2 * (rieszCancelOp n j k E gLoc x) ^ 2 + 2 * (rieszTheta n j k E gTail x) ^ 2 := by
        nlinarith [sq_nonneg (rieszCancelOp n j k E gLoc x - rieszTheta n j k E gTail x)]
      calc (rieszCancelOp n j k E gLoc x + rieszTheta n j k E gTail x) ^ 2 / Metric.infDist x E
          ≤ (2 * (rieszCancelOp n j k E gLoc x) ^ 2 +
              2 * (rieszTheta n j k E gTail x) ^ 2) / Metric.infDist x E :=
            div_le_div_of_nonneg_right h2 ht_pos.le
        _ = 2 * ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) +
              2 * ((rieszTheta n j k E gTail x) ^ 2 / Metric.infDist x E) := by ring
        _ ≤ 2 * ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) +
              2 * (C_tail ^ 2 / r) := by gcongr
        _ = 2 * ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) +
              2 * C_tail ^ 2 / r := by ring
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hsq_real
  have hmeas_set : MeasurableSet (Metric.ball y₀ r ∩ nearSet E) :=
    measurableSet_ball.inter (measurableSet_nearSet hE.isClosed)
  have hloc_meas : AEMeasurable
      (fun x ↦ ENNReal.ofReal 2 *
        ENNReal.ofReal ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E))
      (volume.restrict (Metric.ball y₀ r ∩ nearSet E)) := by
    have hcont : ContinuousOn
        (fun x ↦ (rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) (nearSet E) :=
      ((hE.continuousOn_rieszCancelOp hn j k hgLoc_mem2).pow 2).div
        (Metric.continuous_infDist_pt E).continuousOn fun x hx ↦
          ((hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1).ne'
    exact aemeasurable_const.mul
      ((hcont.mono Set.inter_subset_right).aestronglyMeasurable
        hmeas_set).aemeasurable.ennreal_ofReal
  set ω : ℝ := √Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)
  have hω_pos : 0 < ω :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  have hvol_ball : volume (Metric.ball y₀ r) = ENNReal.ofReal (r ^ (n + 1) * ω) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  calc ∫⁻ x in Metric.ball y₀ r ∩ nearSet E,
        ENNReal.ofReal ((rieszCancelOp n j k E g x) ^ 2 / Metric.infDist x E) ∂volume
      ≤ ∫⁻ x in Metric.ball y₀ r ∩ nearSet E,
          (ENNReal.ofReal 2 *
            ENNReal.ofReal ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) +
            ENNReal.ofReal (2 * C_tail ^ 2 / r)) ∂volume :=
        setLIntegral_mono' hmeas_set hpt
    _ = (∫⁻ x in Metric.ball y₀ r ∩ nearSet E, ENNReal.ofReal 2 *
          ENNReal.ofReal ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) ∂volume) +
        (∫⁻ _ in Metric.ball y₀ r ∩ nearSet E, ENNReal.ofReal (2 * C_tail ^ 2 / r) ∂volume) :=
        lintegral_add_left' hloc_meas _
    _ ≤ ENNReal.ofReal 2 *
          (∫⁻ x in nearSet E,
            ENNReal.ofReal ((rieszCancelOp n j k E gLoc x) ^ 2 / Metric.infDist x E) ∂volume) +
        ENNReal.ofReal (2 * C_tail ^ 2 / r) * volume (Metric.ball y₀ r) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
        exact add_le_add (mul_le_mul_right (lintegral_mono_set Set.inter_subset_right) _)
          (mul_le_mul_right (measure_mono Set.inter_subset_left) _)
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C_can *
          ENNReal.ofReal ((10 : ℝ) ^ (n + 1) * C * (10 * r) ^ n)) +
        ENNReal.ofReal (2 * C_tail ^ 2 / r) * ENNReal.ofReal (r ^ (n + 1) * ω) := by
        rw [hvol_ball]
        exact add_le_add (mul_le_mul_right ((hcan hE j k hgLoc_mem2).trans
          (mul_le_mul_right hgLoc_l2 _)) _) le_rfl
    _ = ENNReal.ofReal (2 * C_can * ((10 : ℝ) ^ (n + 1) * C * (10 : ℝ) ^ n) +
          2 * C_tail ^ 2 * ω) * ENNReal.ofReal (r ^ n) := by
        rw [← ENNReal.ofReal_mul hCcan_pos.le, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [mul_pow, pow_succ r n]; field_simp

/-- Carleson packing condition for `rieszThetaOne` on every unrotated $M$-Lipschitz graph. -/
private lemma exists_isCarlesonWeightOn_unrotated_graph (n : ℕ) (hn : 1 ≤ n) (M : ℝ≥0) :
    ∃ A_LG : ℝ, 0 < A_LG ∧
      ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, LipschitzWith M φ →
        ∀ j k : Fin (n + 1),
          IsCarlesonWeightOn n A_LG
            (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))
            (fun x ↦ ENNReal.ofReal
              ((rieszThetaOne n j k
                (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)) x) ^ 2 /
                Metric.infDist x
                  (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)))) := by
  set C : ℝ := lipschitzGraphADRConst n M
  have hC : 0 < C := lipschitzGraphADRConst_pos n M
  obtain ⟨C_can, hCcan_pos, hcan⟩ := exists_lintegral_rieszCancelOp_sq_le hn hC
  set K_box : ℝ :=
    2 * C_can * ((10 : ℝ) ^ (n + 1) * C * (10 : ℝ) ^ n) +
      2 * (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) *
        ((10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C / (1 - (2 : ℝ)⁻¹))) ^ 2 *
        (√Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1))
  have hKbox_pos : 0 < K_box := by
    have h1sub : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ := by norm_num
    have hγ : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [K_box]; positivity
  set cM : ℝ := (Real.sqrt (1 + (M : ℝ) ^ 2))⁻¹
  have hcM_pos : 0 < cM := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hcM_le : cM ≤ 1 := inv_le_one_of_one_le₀ (by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (M : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (M : ℝ)]))
  set N_idx : ℝ := ((n + 1 : ℕ) : ℝ) * (n : ℝ)
  have hN_pos : 0 < N_idx := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
    dsimp only [N_idx]; positivity
  set A_LG : ℝ := 64 * cM⁻¹ ^ 8 * N_idx ^ 2 * K_box
  refine ⟨A_LG, by positivity, fun {φ} hφ j k y₀ hy₀ r hr _ ↦ ?_⟩
  set Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)
  have hΓ : IsADRegularSetWith n C Γ :=
    (isRotatedLipschitzGraphWith_range_snocCoords hφ).isADRegularSetWith
  have hpt : ∀ x ∈ Metric.ball y₀ r ∩ nearSet Γ,
      ENNReal.ofReal ((rieszThetaOne n j k Γ x) ^ 2 / Metric.infDist x Γ) ≤
        ENNReal.ofReal (32 * cM⁻¹ ^ 8 * N_idx) *
          ∑ p : Fin (n + 1), ∑ q : Fin n,
            (ENNReal.ofReal ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 /
                Metric.infDist x Γ) +
              ENNReal.ofReal ((rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
                Metric.infDist x Γ)) := fun x ⟨_, hxNear⟩ ↦ by
    have ht_pos : 0 < Metric.infDist x Γ :=
      (hΓ.isClosed.notMem_iff_infDist_pos hΓ.nonempty).mp hxNear.1
    let m : Fin (n + 1) → Fin (n + 1) → ℝ := fun p q ↦ rieszThetaOne n p q Γ x
    let a : ℝ := rTentAvg n Γ (graphWeightB φ) x
    let ak : Fin n → ℝ := fun q ↦ rTentAvg n Γ (graphWeightBk φ q) x
    let E_err : Fin (n + 1) → Fin n → ℝ := fun p q ↦
      -(rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x +
        rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x)
    have hsymm (p q : Fin (n + 1)) : m p q = m q p := by
      dsimp only [m]; rw [rieszThetaOne_eq, rieszThetaOne_eq]; congr 1
      refine setIntegral_congr_fun hΓ.isClosed.measurableSet fun y hy ↦ ?_
      exact rieszDerivKernel_symm p q (sub_ne_zero.mpr fun h ↦ hxNear.1 (h ▸ hy))
    have htrace : ∑ p : Fin (n + 1), m p p = 0 := by
      dsimp only [m]; simp_rw [rieszThetaOne_eq]
      rw [← Finset.mul_sum, ← integral_finsetSum _ fun p _ ↦
        hΓ.integrableOn_rieszDerivKernel hn p p hxNear.1]
      have hzero : ∫ y in Γ, ∑ p : Fin (n + 1), rieszDerivKernel n p p (x - y) ∂μH[n] = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
          sum_rieszDerivKernel_diag (sub_ne_zero.mpr fun h ↦ hxNear.1 (h ▸ hy))
      rw [hzero, mul_zero]
    have hW_pos : 0 < tentWeight n Γ x := hΓ.tentWeight_pos hn hxNear
    have hint_tk := hΓ.integrableOn_tentKernel hn hxNear.1
    have hint_b_tk : IntegrableOn (fun y ↦ rTentKer Γ x y * graphWeightB φ y) Γ μH[n] := by
      refine hint_tk.norm.mono'
        (hint_tk.aestronglyMeasurable.mul (measurable_graphWeightB φ).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
        (lt_of_lt_of_le hcM_pos (graphWeightB_bounds hφ y).1).le]
      exact mul_le_of_le_one_right (abs_nonneg _) (graphWeightB_bounds hφ y).2
    have ha_lo : cM ≤ a := by
      dsimp only [a]; rw [tentAvg_def]
      have hle : ∫ y in Γ, rTentKer Γ x y * cM ∂μH[n] ≤
          ∫ y in Γ, rTentKer Γ x y * graphWeightB φ y ∂μH[n] :=
        integral_mono (hint_tk.mul_const cM) hint_b_tk fun y ↦
          mul_le_mul_of_nonneg_left (graphWeightB_bounds hφ y).1 (rTentKer_nonneg Γ x y)
      rw [integral_mul_const] at hle
      calc cM = (tentWeight n Γ x)⁻¹ * (tentWeight n Γ x * cM) := by field_simp
        _ ≤ (tentWeight n Γ x)⁻¹ * ∫ y in Γ, rTentKer Γ x y * graphWeightB φ y ∂μH[n] :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hW_pos.le)
    have ha_hi : a ≤ 1 := by
      dsimp only [a]; rw [tentAvg_def]
      have hle : ∫ y in Γ, rTentKer Γ x y * graphWeightB φ y ∂μH[n] ≤ tentWeight n Γ x :=
        integral_mono hint_b_tk hint_tk fun y ↦
          mul_le_of_le_one_right (rTentKer_nonneg Γ x y) (graphWeightB_bounds hφ y).2
      calc (tentWeight n Γ x)⁻¹ * ∫ y in Γ, rTentKer Γ x y * graphWeightB φ y ∂μH[n]
          ≤ (tentWeight n Γ x)⁻¹ * tentWeight n Γ x :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hW_pos.le)
        _ = 1 := inv_mul_cancel₀ hW_pos.ne'
    have hak (q : Fin n) : |ak q| ≤ 1 := by
      dsimp only [ak]; rw [tentAvg_def, abs_mul, abs_of_pos (inv_pos.mpr hW_pos)]
      have hint_bk_tk : IntegrableOn (fun y ↦ rTentKer Γ x y * graphWeightBk φ q y) Γ μH[n] := by
        refine hint_tk.norm.mono'
          (hint_tk.aestronglyMeasurable.mul
            (measurable_graphWeightBk φ q).aestronglyMeasurable) ?_
        filter_upwards with y
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_graphWeightBk_le_one φ q y)
      have hle : |∫ y in Γ, rTentKer Γ x y * graphWeightBk φ q y ∂μH[n]| ≤ tentWeight n Γ x := by
        calc |∫ y in Γ, rTentKer Γ x y * graphWeightBk φ q y ∂μH[n]|
            ≤ ∫ y in Γ, |rTentKer Γ x y * graphWeightBk φ q y| ∂μH[n] :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y in Γ, rTentKer Γ x y ∂μH[n] :=
              integral_mono hint_bk_tk.abs hint_tk fun y ↦ by
                rw [abs_mul, abs_of_nonneg (rTentKer_nonneg Γ x y)]
                exact mul_le_of_le_one_right (rTentKer_nonneg Γ x y)
                  (abs_graphWeightBk_le_one φ q y)
      calc (tentWeight n Γ x)⁻¹ * |∫ y in Γ, rTentKer Γ x y * graphWeightBk φ q y ∂μH[n]|
          ≤ (tentWeight n Γ x)⁻¹ * tentWeight n Γ x :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hW_pos.le)
        _ = 1 := inv_mul_cancel₀ hW_pos.ne'
    have hrel (p : Fin (n + 1)) (q : Fin n) :
        m p q.castSucc * a + m p (Fin.last n) * ak q = E_err p q := by
      dsimp only [m, a, ak, E_err]
      rw [rieszCancelOp_def, rieszCancelOp_def]
      have hftc := rieszTheta_graphWeightB_add_graphWeightBk_eq_zero hn hφ p q hxNear.1
      linarith
    have hinv := abs_matrix_le_of_symm_trace_zero m hsymm htrace hcM_pos hcM_le ha_lo ha_hi
      ak hak E_err hrel j k
    have hcs : (∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q|) ^ 2 ≤
        N_idx * ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2 := by
      have hprod : ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| =
          ∑ pq : Fin (n + 1) × Fin n, |E_err pq.1 pq.2| :=
        (Fintype.sum_prod_type (f := fun pq : Fin (n + 1) × Fin n ↦ |E_err pq.1 pq.2|)).symm
      have hprod2 : ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2 =
          ∑ pq : Fin (n + 1) × Fin n, |E_err pq.1 pq.2| ^ 2 :=
        (Fintype.sum_prod_type (f := fun pq : Fin (n + 1) × Fin n ↦ |E_err pq.1 pq.2| ^ 2)).symm
      rw [hprod, hprod2]
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n + 1) × Fin n)))
        (f := fun pq ↦ |E_err pq.1 pq.2|)
      simpa [N_idx, Fintype.card_prod, Fintype.card_fin] using h1
    have hE_sq (p : Fin (n + 1)) (q : Fin n) :
        |E_err p q| ^ 2 ≤
          2 * (rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 +
            2 * (rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 := by
      rw [sq_abs]; dsimp only [E_err]
      nlinarith [sq_nonneg (rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x -
        rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x)]
    have hreal : (rieszThetaOne n j k Γ x) ^ 2 / Metric.infDist x Γ ≤
        32 * cM⁻¹ ^ 8 * N_idx *
          ∑ p : Fin (n + 1), ∑ q : Fin n,
            ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 / Metric.infDist x Γ +
              (rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
                Metric.infDist x Γ) := by
      have hm_sq : (rieszThetaOne n j k Γ x) ^ 2 ≤
          16 * cM⁻¹ ^ 8 * N_idx * ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2 := by
        calc (rieszThetaOne n j k Γ x) ^ 2
            = |m j k| ^ 2 := (sq_abs _).symm
          _ ≤ (4 * cM⁻¹ ^ 4 * ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hinv 2
          _ = 16 * cM⁻¹ ^ 8 * (∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q|) ^ 2 := by ring
          _ ≤ 16 * cM⁻¹ ^ 8 * (N_idx * ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2) := by
              gcongr
          _ = 16 * cM⁻¹ ^ 8 * N_idx * ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2 := by ring
      have hdiv_sum : (∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2) / Metric.infDist x Γ ≤
          2 * ∑ p : Fin (n + 1), ∑ q : Fin n,
            ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 / Metric.infDist x Γ +
              (rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
                Metric.infDist x Γ) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        calc |E_err p q| ^ 2 / Metric.infDist x Γ
            ≤ (2 * (rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 +
                2 * (rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2) /
                Metric.infDist x Γ := div_le_div_of_nonneg_right (hE_sq p q) ht_pos.le
          _ = 2 * ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 / Metric.infDist x Γ +
                (rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
                  Metric.infDist x Γ) := by ring
      calc (rieszThetaOne n j k Γ x) ^ 2 / Metric.infDist x Γ
          ≤ (16 * cM⁻¹ ^ 8 * N_idx * ∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2) /
              Metric.infDist x Γ := div_le_div_of_nonneg_right hm_sq ht_pos.le
        _ = 16 * cM⁻¹ ^ 8 * N_idx *
              ((∑ p : Fin (n + 1), ∑ q : Fin n, |E_err p q| ^ 2) / Metric.infDist x Γ) := by ring
        _ ≤ 16 * cM⁻¹ ^ 8 * N_idx * (2 * ∑ p : Fin (n + 1), ∑ q : Fin n,
              ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 / Metric.infDist x Γ +
                (rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
                  Metric.infDist x Γ)) := by gcongr
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun q _ ↦ ENNReal.ofReal_add (by positivity) (by positivity)
  have hmeas_set : MeasurableSet (Metric.ball y₀ r ∩ nearSet Γ) :=
    measurableSet_ball.inter (measurableSet_nearSet hΓ.isClosed)
  have hb_bdd (y : EuclideanSpace ℝ (Fin (n + 1))) : |graphWeightB φ y| ≤ 1 := by
    rw [abs_of_nonneg (lt_of_lt_of_le hcM_pos (graphWeightB_bounds hφ y).1).le]
    exact (graphWeightB_bounds hφ y).2
  have hterm_meas (p q : Fin (n + 1)) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ 1) :
      AEMeasurable (fun x ↦ ENNReal.ofReal ((rieszCancelOp n p q Γ g x) ^ 2 / Metric.infDist x Γ))
        (volume.restrict (Metric.ball y₀ r ∩ nearSet Γ)) := by
    have hcont_g := (rieszCancelOp_bounded_ball_decomp hn hΓ p q hg_meas hg_bdd hy₀ hr).2.1
    have hcont_div : ContinuousOn
        (fun x ↦ (rieszCancelOp n p q Γ g x) ^ 2 / Metric.infDist x Γ)
        (Metric.ball y₀ r ∩ nearSet Γ) :=
      (hcont_g.pow 2).div (Metric.continuous_infDist_pt Γ).continuousOn fun x hx ↦
        ((hΓ.isClosed.notMem_iff_infDist_pos hΓ.nonempty).mp hx.2.1).ne'
    exact (hcont_div.aestronglyMeasurable hmeas_set).aemeasurable.ennreal_ofReal
  have hsum_q (p : Fin (n + 1)) (q : Fin n) :
      AEMeasurable (fun x ↦
        ENNReal.ofReal ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 /
            Metric.infDist x Γ) +
          ENNReal.ofReal ((rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
            Metric.infDist x Γ))
        (volume.restrict (Metric.ball y₀ r ∩ nearSet Γ)) :=
    (hterm_meas p q.castSucc (measurable_graphWeightB φ) hb_bdd).add
      (hterm_meas p (Fin.last n) (measurable_graphWeightBk φ q) (abs_graphWeightBk_le_one φ q))
  have hsum_p (p : Fin (n + 1)) :
      AEMeasurable (fun x ↦ ∑ q : Fin n,
        (ENNReal.ofReal ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 /
            Metric.infDist x Γ) +
          ENNReal.ofReal ((rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
            Metric.infDist x Γ)))
        (volume.restrict (Metric.ball y₀ r ∩ nearSet Γ)) :=
    Finset.aemeasurable_fun_sum _ fun q _ ↦ hsum_q p q
  calc ∫⁻ x in Metric.ball y₀ r ∩ nearSet Γ,
        ENNReal.ofReal ((rieszThetaOne n j k Γ x) ^ 2 / Metric.infDist x Γ) ∂volume
      ≤ ∫⁻ x in Metric.ball y₀ r ∩ nearSet Γ,
          ENNReal.ofReal (32 * cM⁻¹ ^ 8 * N_idx) *
            ∑ p : Fin (n + 1), ∑ q : Fin n,
              (ENNReal.ofReal ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 /
                  Metric.infDist x Γ) +
                ENNReal.ofReal ((rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
                  Metric.infDist x Γ)) ∂volume :=
        setLIntegral_mono' hmeas_set hpt
    _ = ENNReal.ofReal (32 * cM⁻¹ ^ 8 * N_idx) *
          ∑ p : Fin (n + 1), ∑ q : Fin n,
            ((∫⁻ x in Metric.ball y₀ r ∩ nearSet Γ,
                ENNReal.ofReal ((rieszCancelOp n p q.castSucc Γ (graphWeightB φ) x) ^ 2 /
                  Metric.infDist x Γ) ∂volume) +
              (∫⁻ x in Metric.ball y₀ r ∩ nearSet Γ,
                ENNReal.ofReal ((rieszCancelOp n p (Fin.last n) Γ (graphWeightBk φ q) x) ^ 2 /
                  Metric.infDist x Γ) ∂volume)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [lintegral_finsetSum' _ fun p _ ↦ hsum_p p]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [lintegral_finsetSum' _ fun q _ ↦ hsum_q p q]
        refine Finset.sum_congr rfl fun q _ ↦
          lintegral_add_left' (hterm_meas p q.castSucc (measurable_graphWeightB φ) hb_bdd) _
    _ ≤ ENNReal.ofReal (32 * cM⁻¹ ^ 8 * N_idx) *
          ∑ _p : Fin (n + 1), ∑ _q : Fin n,
            (ENNReal.ofReal K_box * ENNReal.ofReal (r ^ n) +
              ENNReal.ofReal K_box * ENNReal.ofReal (r ^ n)) := by
        gcongr with p _ q _
        · exact lintegral_rieszCancelOp_bounded_ball_le hn hC hCcan_pos hcan hΓ p q.castSucc
            (measurable_graphWeightB φ) hb_bdd hy₀ hr
        · exact lintegral_rieszCancelOp_bounded_ball_le hn hC hCcan_pos hcan hΓ p (Fin.last n)
            (measurable_graphWeightBk φ q) (abs_graphWeightBk_le_one φ q) hy₀ hr
    _ = ENNReal.ofReal (A_LG * r ^ n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2k : ENNReal.ofReal K_box * ENNReal.ofReal (r ^ n) +
            ENNReal.ofReal K_box * ENNReal.ofReal (r ^ n) =
            ENNReal.ofReal (2 * K_box * r ^ n) := by
          rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
        rw [h2k]
        have hN_cast : ((n + 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) = ENNReal.ofReal N_idx := by
          dsimp only [N_idx]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]
        rw [← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal _), hN_cast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [A_LG]; ring

end CarlesonUnrotated

/-! ### Section 2: Orthogonal Transformation Law and Rotated Lipschitz Graphs -/

section RotatedLipschitzGraphs

/-- Orthogonal transformation law for `MeasureTheory.rieszDerivKernel`:
for any linear isometry equivalence $R \in \mathrm{O}(n + 1)$ and $z \ne 0$,
$\partial_k K_{n, j}(R z) = \sum_{a, b} R_{j, a} R_{k, b} \partial_b K_{n, a}(z)$
where $R_{p, q} = (R e_q)_p$. -/
theorem rieszDerivKernel_linearIsometryEquiv {n : ℕ}
    (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (j k : Fin (n + 1)) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ≠ 0) :
    rieszDerivKernel n j k (R z) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (R (EuclideanSpace.single a 1) j) * (R (EuclideanSpace.single b 1) k) *
          rieszDerivKernel n a b z := by
  have hRz : R z ≠ 0 := by intro h; exact hz (R.injective (h.trans (map_zero R).symm))
  rw [rieszDerivKernel_of_ne_zero j k hRz, R.norm_map]
  have hcoord (p : Fin (n + 1)) :
      (R z) p = ∑ a : Fin (n + 1), R (EuclideanSpace.single a 1) p * z a := by
    have hz_exp : z = ∑ a : Fin (n + 1), z a • EuclideanSpace.single a (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz_exp, _root_.map_sum]
    have hsum : (∑ a : Fin (n + 1), R (z a • EuclideanSpace.single a (1 : ℝ))) p =
        ∑ a : Fin (n + 1), (R (z a • EuclideanSpace.single a (1 : ℝ))) p := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have horth : ∑ a : Fin (n + 1),
      R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single a 1) k =
      if j = k then (1 : ℝ) else 0 := by
    have hmat (p a : Fin (n + 1)) : R (EuclideanSpace.single a 1) p =
        (R.symm (EuclideanSpace.single p 1)) a := by
      have h1 : R (EuclideanSpace.single a 1) p =
          inner ℝ (R (EuclideanSpace.single a 1)) (EuclideanSpace.single p 1) := by
        simp [EuclideanSpace.inner_single_right]
      have h2 : (R.symm (EuclideanSpace.single p 1)) a =
          inner ℝ (EuclideanSpace.single a 1) (R.symm (EuclideanSpace.single p 1)) := by
        simp [EuclideanSpace.inner_single_left]
      have h3 : inner ℝ (EuclideanSpace.single a 1) (R.symm (EuclideanSpace.single p 1)) =
          inner ℝ (R (EuclideanSpace.single a 1)) (R (R.symm (EuclideanSpace.single p 1))) :=
        (R.inner_map_map _ _).symm
      rw [h1, h2, h3, R.apply_symm_apply]
    simp_rw [hmat]
    have hinner : ∑ a : Fin (n + 1),
        (R.symm (EuclideanSpace.single j 1)) a * (R.symm (EuclideanSpace.single k 1)) a =
        inner ℝ (R.symm (EuclideanSpace.single j 1)) (R.symm (EuclideanSpace.single k 1)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinner, R.symm.inner_map_map, EuclideanSpace.inner_single_right, one_mul,
      EuclideanSpace.single, PiLp.single_apply]
    by_cases h : j = k <;> simp [h, eq_comm]
  have hrhs : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
        rieszDerivKernel n a b z =
      (∑ a : Fin (n + 1), R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single a 1) k) *
          ‖z‖ ^ (-(n : ℝ) - 1) -
        ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
          (∑ a : Fin (n + 1), R (EuclideanSpace.single a 1) j * z a) *
          (∑ b : Fin (n + 1), R (EuclideanSpace.single b 1) k * z b) := by
    have hterm (a b : Fin (n + 1)) :
        R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
          rieszDerivKernel n a b z =
        (if a = b then R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
          ‖z‖ ^ (-(n : ℝ) - 1) else 0) -
        ((n : ℝ) + 1) * ‖z‖ ^ (-(n : ℝ) - 3) *
          (R (EuclideanSpace.single a 1) j * z a) * (R (EuclideanSpace.single b 1) k * z b) := by
      rw [rieszDerivKernel_of_ne_zero a b hz]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by simp
    · rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
  rw [hrhs, horth, hcoord j, hcoord k]
  split_ifs <;> ring

/-- **Uniform Coordinate Riesz Square-Function Bound on Rotated Lipschitz Graphs**:
For every $n \ge 1$ and $M \in [0, \infty)$, there exists $C_{\mathrm{LG}}(n, M) > 0$ such that
for every rotated $M$-Lipschitz graph $\Gamma \subseteq \mathbb{R}^{n+1}$, all
$j, k \in \mathrm{Fin}(n + 1)$, and every $f \in L^2(\mathcal{H}^n \llcorner_\Gamma)$,
$$\int_{\Gamma^c} \frac{(\Theta_{j, k}^\Gamma f(x))^2}{\mathrm{dist}(x, \Gamma)} \, dx
  \le C_{\mathrm{LG}}(n, M) \int_\Gamma f(y)^2 \, d\mathcal{H}^n(y).$$ -/
theorem exists_lintegral_rieszTheta_le_of_isRotatedLipschitzGraphWith (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ≥0) :
    ∃ C_LG : ℝ, 0 < C_LG ∧
      ∀ ⦃Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsRotatedLipschitzGraphWith M Γ →
        ∀ (j k : Fin (n + 1)) ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
          MemLp f 2 (μH[n].restrict Γ) →
          ∫⁻ x in Γᶜ,
              ENNReal.ofReal ((rieszTheta n j k Γ f x) ^ 2 / Metric.infDist x Γ) ∂volume ≤
            ENNReal.ofReal C_LG * ∫⁻ y in Γ, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  set C : ℝ := lipschitzGraphADRConst n M
  have hC : 0 < C := lipschitzGraphADRConst_pos n M
  obtain ⟨C₀, C₁, hC₀_pos, hC₁_pos, hT1C⟩ := exists_lintegral_rieszTheta_le_of_carleson n hn hC
  obtain ⟨A_LG, hA_pos, hCarl⟩ := exists_isCarlesonWeightOn_unrotated_graph n hn M
  set C_unrot : ℝ := C₀ + C₁ * A_LG
  have hCunrot_pos : 0 < C_unrot := by positivity
  set C_LG : ℝ := ((n + 1 : ℕ) : ℝ) ^ 4 * C_unrot
  refine ⟨C_LG, by positivity, fun Γ hΓ j k f hf ↦ ?_⟩
  obtain ⟨R, φ, hφ, rfl⟩ := hΓ
  set Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u)
  have hΓ₀_adr : IsADRegularSetWith n C Γ₀ :=
    (isRotatedLipschitzGraphWith_range_snocCoords hφ).isADRegularSetWith
  have hR_mp_H : MeasurePreserving R μH[n] μH[n] :=
    R.toIsometryEquiv.measurePreserving_hausdorffMeasure n
  have hR_mp_vol : MeasurePreserving R volume volume := R.measurePreserving
  have hR_emb : MeasurableEmbedding R := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hΓ_eq : (R '' Γ₀)ᶜ = R '' Γ₀ᶜ := (Set.image_compl_eq R.bijective).symm
  let f₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := f ∘ R
  have hf₀ : MemLp f₀ 2 (μH[n].restrict Γ₀) := by
    have hmap : Measure.map R (μH[n].restrict Γ₀) = μH[n].restrict (R '' Γ₀) := by
      have h1 := hR_emb.restrict_map μH[n] (R '' Γ₀)
      rw [hR_mp_H.map_eq, Set.preimage_image_eq Γ₀ R.injective] at h1
      exact h1.symm
    have hf_map : MemLp f 2 (Measure.map R (μH[n].restrict Γ₀)) := hmap.symm ▸ hf
    exact (memLp_map_measure_iff hf_map.aestronglyMeasurable
      R.continuous.measurable.aemeasurable).mp hf_map
  have hf₀_norm : ∫⁻ y in Γ₀, ENNReal.ofReal (f₀ y ^ 2) ∂μH[n] =
      ∫⁻ y in R '' Γ₀, ENNReal.ofReal (f y ^ 2) ∂μH[n] :=
    hR_mp_H.setLIntegral_comp_emb hR_emb (fun y ↦ ENNReal.ofReal (f y ^ 2)) Γ₀
  have hrot (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (hx₀ : x₀ ∈ Γ₀ᶜ) :
      rieszTheta n j k (R '' Γ₀) f (R x₀) =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
            rieszTheta n a b Γ₀ f₀ x₀ := by
    rw [rieszTheta_def, Metric.infDist_image R.isometry, hR_mp_H.setIntegral_image_emb hR_emb]
    have hcongr : ∫ y in Γ₀, rieszDerivKernel n j k (R x₀ - R y) * f (R y) ∂μH[n] =
        ∫ y in Γ₀, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
            (rieszDerivKernel n a b (x₀ - y) * f₀ y) ∂μH[n] := by
      refine setIntegral_congr_fun hΓ₀_adr.isClosed.measurableSet fun y hy ↦ ?_
      have hne : x₀ - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ hy)
      rw [← map_sub, rieszDerivKernel_linearIsometryEquiv R j k hne, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [f₀, Function.comp_apply]; ring
    rw [hcongr, integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦
        (hΓ₀_adr.integrableOn_rieszDerivKernel_mul hn a b hf₀ hx₀).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦
      (hΓ₀_adr.integrableOn_rieszDerivKernel_mul hn a b hf₀ hx₀).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, rieszTheta_def]; ring
  have hpt : ∀ x₀ ∈ Γ₀ᶜ,
      ENNReal.ofReal ((rieszTheta n j k (R '' Γ₀) f (R x₀)) ^ 2 /
        Metric.infDist (R x₀) (R '' Γ₀)) ≤
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) *
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            ENNReal.ofReal ((rieszTheta n a b Γ₀ f₀ x₀) ^ 2 / Metric.infDist x₀ Γ₀) :=
    fun x₀ hx₀ ↦ by
      have ht_pos : 0 < Metric.infDist x₀ Γ₀ :=
        (hΓ₀_adr.isClosed.notMem_iff_infDist_pos hΓ₀_adr.nonempty).mp hx₀
      have hdist : Metric.infDist (R x₀) (R '' Γ₀) = Metric.infDist x₀ Γ₀ :=
        Metric.infDist_image R.isometry
      have hR_le (p q : Fin (n + 1)) : |R (EuclideanSpace.single q 1) p| ≤ 1 := by
        have h1 : |R (EuclideanSpace.single q 1) p| ≤ ‖R (EuclideanSpace.single q 1)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R (EuclideanSpace.single q 1)) p
        rwa [R.norm_map, show ‖EuclideanSpace.single q (1 : ℝ)‖ = 1 by
          simp [EuclideanSpace.single, PiLp.norm_single]] at h1
      have hsq_real : (rieszTheta n j k (R '' Γ₀) f (R x₀)) ^ 2 ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 * ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            (rieszTheta n a b Γ₀ f₀ x₀) ^ 2 := by
        rw [hrot x₀ hx₀]
        have hsum_abs : |∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
              R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
                rieszTheta n a b Γ₀ f₀ x₀| ≤
            ∑ ab : Fin (n + 1) × Fin (n + 1), |rieszTheta n ab.1 ab.2 Γ₀ f₀ x₀| := by
          rw [Fintype.sum_prod_type]
          calc |∑ a, ∑ b, _|
              ≤ ∑ a, |∑ b, _| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ a, ∑ b, |R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
                  rieszTheta n a b Γ₀ f₀ x₀| :=
                Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ a, ∑ b, |rieszTheta n a b Γ₀ f₀ x₀| := by
                refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
                rw [abs_mul, abs_mul]
                have hprod : |R (EuclideanSpace.single a 1) j| *
                    |R (EuclideanSpace.single b 1) k| ≤ 1 := by
                  calc |R (EuclideanSpace.single a 1) j| * |R (EuclideanSpace.single b 1) k|
                      ≤ 1 * 1 := mul_le_mul (hR_le j a) (hR_le k b) (abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
                exact mul_le_of_le_one_left (abs_nonneg _) hprod
        have hcs := sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))))
          (f := fun ab ↦ |rieszTheta n ab.1 ab.2 Γ₀ f₀ x₀|)
        calc (∑ a, ∑ b, R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
                rieszTheta n a b Γ₀ f₀ x₀) ^ 2
            = |∑ a, ∑ b, R (EuclideanSpace.single a 1) j * R (EuclideanSpace.single b 1) k *
                rieszTheta n a b Γ₀ f₀ x₀| ^ 2 := (sq_abs _).symm
          _ ≤ (∑ ab : Fin (n + 1) × Fin (n + 1), |rieszTheta n ab.1 ab.2 Γ₀ f₀ x₀|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
          _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
                ∑ ab : Fin (n + 1) × Fin (n + 1), |rieszTheta n ab.1 ab.2 Γ₀ f₀ x₀| ^ 2 := by
              simpa [Fintype.card_prod, Fintype.card_fin, sq] using hcs
          _ = ((n + 1 : ℕ) : ℝ) ^ 2 *
                ∑ a, ∑ b, (rieszTheta n a b Γ₀ f₀ x₀) ^ 2 := by
              rw [Fintype.sum_prod_type]
              congr 1; refine Finset.sum_congr rfl fun a _ ↦
                Finset.sum_congr rfl fun b _ ↦ sq_abs _
      have hdiv : (rieszTheta n j k (R '' Γ₀) f (R x₀)) ^ 2 / Metric.infDist (R x₀) (R '' Γ₀) ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 * ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            ((rieszTheta n a b Γ₀ f₀ x₀) ^ 2 / Metric.infDist x₀ Γ₀) := by
        rw [hdist]
        calc (rieszTheta n j k (R '' Γ₀) f (R x₀)) ^ 2 / Metric.infDist x₀ Γ₀
            ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * ∑ a, ∑ b, (rieszTheta n a b Γ₀ f₀ x₀) ^ 2) /
                Metric.infDist x₀ Γ₀ := div_le_div_of_nonneg_right hsq_real ht_pos.le
          _ = ((n + 1 : ℕ) : ℝ) ^ 2 * ∑ a, ∑ b,
                ((rieszTheta n a b Γ₀ f₀ x₀) ^ 2 / Metric.infDist x₀ Γ₀) := by
              rw [mul_div_assoc, Finset.sum_div]
              congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_div _ _ _
      refine (ENNReal.ofReal_le_ofReal hdiv).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
  have hmeas_ab (a b : Fin (n + 1)) : AEMeasurable
      (fun x₀ ↦ ENNReal.ofReal ((rieszTheta n a b Γ₀ f₀ x₀) ^ 2 / Metric.infDist x₀ Γ₀))
      (volume.restrict Γ₀ᶜ) := by
    have hcont : ContinuousOn
        (fun x₀ ↦ (rieszTheta n a b Γ₀ f₀ x₀) ^ 2 / Metric.infDist x₀ Γ₀) Γ₀ᶜ :=
      ((hΓ₀_adr.continuousOn_rieszTheta hn a b hf₀).pow 2).div
        (Metric.continuous_infDist_pt Γ₀).continuousOn fun x₀ hx₀ ↦
          ((hΓ₀_adr.isClosed.notMem_iff_infDist_pos hΓ₀_adr.nonempty).mp hx₀).ne'
    exact (hcont.aestronglyMeasurable
      hΓ₀_adr.isClosed.measurableSet.compl).aemeasurable.ennreal_ofReal
  calc ∫⁻ x in (R '' Γ₀)ᶜ,
        ENNReal.ofReal ((rieszTheta n j k (R '' Γ₀) f x) ^ 2 / Metric.infDist x (R '' Γ₀)) ∂volume
      = ∫⁻ x₀ in Γ₀ᶜ,
          ENNReal.ofReal ((rieszTheta n j k (R '' Γ₀) f (R x₀)) ^ 2 /
            Metric.infDist (R x₀) (R '' Γ₀)) ∂volume := by
        rw [hΓ_eq]
        exact (hR_mp_vol.setLIntegral_comp_emb hR_emb _ Γ₀ᶜ).symm
    _ ≤ ∫⁻ x₀ in Γ₀ᶜ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) *
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            ENNReal.ofReal ((rieszTheta n a b Γ₀ f₀ x₀) ^ 2 / Metric.infDist x₀ Γ₀) ∂volume :=
        setLIntegral_mono' hΓ₀_adr.isClosed.measurableSet.compl hpt
    _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) *
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            ∫⁻ x₀ in Γ₀ᶜ,
              ENNReal.ofReal ((rieszTheta n a b Γ₀ f₀ x₀) ^ 2 / Metric.infDist x₀ Γ₀) ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun a _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦ hmeas_ab a b]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ lintegral_finsetSum' _ fun b _ ↦ hmeas_ab a b
    _ ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) *
          ∑ _a : Fin (n + 1), ∑ _b : Fin (n + 1),
            ENNReal.ofReal C_unrot * ∫⁻ y in Γ₀, ENNReal.ofReal (f₀ y ^ 2) ∂μH[n] := by
        gcongr with a _ b _
        exact hT1C hΓ₀_adr a b hA_pos.le (hCarl hφ a b) hf₀
    _ = ENNReal.ofReal C_LG * ∫⁻ y in R '' Γ₀, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
        rw [hf₀_norm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcard : ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) := by
          rw [sq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) *
              (((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) *
                (ENNReal.ofReal C_unrot * ∫⁻ y in R '' Γ₀, ENNReal.ofReal (f y ^ 2) ∂μH[n])))
            = (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) *
                (((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal C_unrot) *
                ∫⁻ y in R '' Γ₀, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by ring
          _ = (ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) *
                ENNReal.ofReal C_unrot) *
                ∫⁻ y in R '' Γ₀, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by rw [hcard]
          _ = ENNReal.ofReal C_LG * ∫⁻ y in R '' Γ₀, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 2; dsimp only [C_LG]; ring

end RotatedLipschitzGraphs

end MeasureTheory
