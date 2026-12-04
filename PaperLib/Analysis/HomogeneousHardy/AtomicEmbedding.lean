module

public import PaperLib.Analysis.HomogeneousHardy.HardySpace

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Forward Atomic Embedding in $H^p(\mathbb{H}^n)$ and Radial Gaussian Convolutions

This module establishes the forward atomic embedding into the homogeneous Hardy space
$H^p(\mathbb{H}^n)$ ($0 < p \le 1$) on `CRHeisenberg n`, together with the normalized radial
Gaussian Schwartz kernel and uniform atomic $L^1$ convolution bounds, strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `CRHeisenberg.grandMaximalFn_toTemperedDistOfIntegrable_le_maximalFunction`: pointwise domination
  of `grandMaximalFn` by `TauCeti.maximalFunction` for $N \ge Q + 1$.
- `CRHeisenberg.exists_atom_hardyQuasiNorm_const`, `CRHeisenberg.memHardySpace_of_hasSum_atoms`,
  `CRHeisenberg.exists_atomicSeries_hardyQuasiNorm_const`,
  `CRHeisenberg.memHardySpace_simpleStepAtom`: uniform atomic $H^p$ bounds, forward atomic
  embedding with $H^p$ partial-sum convergence, and non-vacuity witness on `simpleStepAtom n`.
- `CRHeisenberg.gaussianSchwartz`, `CRHeisenberg.gaussianSchwartz_apply`,
  `CRHeisenberg.schwartzEval_gaussianSchwartz`,
  `CRHeisenberg.integral_schwartzEval_gaussianSchwartz`,
  `CRHeisenberg.schwartzEval_gaussianSchwartz_circleInvariant`,
  `CRHeisenberg.integrable_distConv_of_integrable`,
  `CRHeisenberg.exists_atom_conv_gaussian_l1_bound`: normalized radial Gaussian Schwartz kernel and
  uniform atomic $L^1$ convolution bounds.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform NNReal Pointwise SchwartzMap

namespace CRHeisenberg

/-! ### 1. Pointwise Control by Hardy–Littlewood Maximal Function and Inner Ball Bounds -/

section PointwiseAndInnerBound

private lemma haarMeasure_ball_one_pos' (n : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R) :=
  Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self hR⟩

private lemma haarMeasure_ball_one_ne_top' (n : ℕ) {R : ℝ} (hR : 0 < R) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) R) ≠ ∞ := by
  have h1 : HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) 1) <
      ⊤ := (measure_mono Metric.ball_subset_closedBall).trans_lt
        (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top
  rw [haarMeasure_ball 1 hR]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1.ne

private lemma norm_schwartzEval_le_inv_pow {n N m : ℕ} (hm : m ≤ N) (φ : SchwartzSpace n)
    (y : CRHeisenberg n) :
    ‖schwartzEval φ y‖ ≤ heisenbergSchwartzNorm n N φ / (1 + koranyiNorm y) ^ m := by
  have h1 : 1 ≤ 1 + koranyiNorm y := by linarith [koranyiNorm_nonneg y]
  rw [le_div_iff₀ (pow_pos (by linarith) m), mul_comm]
  have h0 := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm (Nat.zero_le N) φ y
  rw [show (schwartzEval φ ∘ (euclidCoords n).symm) = ⇑φ from
    funext (schwartzEval_comp_euclidCoords_symm φ), norm_iteratedFDeriv_zero] at h0
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hm) (norm_nonneg _)).trans h0

/-- Pointwise domination of `CRHeisenberg.grandMaximalFn` by the centered Hardy–Littlewood maximal
operator `TauCeti.maximalFunction` for any Haar-integrable function `b` and order `N ≥ Q + 1`. -/
theorem grandMaximalFn_toTemperedDistOfIntegrable_le_maximalFunction {n N : ℕ}
    (hN : homogDim n + 1 ≤ N) {b : CRHeisenberg n → ℂ}
    (hb : Integrable b (HomogeneousGroup.haarMeasure (CRHeisenberg n))) (x : CRHeisenberg n) :
    grandMaximalFn n N (toTemperedDistOfIntegrable b hb) x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (homogDim n + 2)) *
        HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) 1) *
        TauCeti.maximalFunction (HomogeneousGroup.haarMeasure (CRHeisenberg n)) b x := by
  classical
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Q : ℕ := homogDim n
  rw [grandMaximalFn_def]
  refine iSup₂_le fun φ r ↦ ?_
  have hr : 0 < r.1 := r.2
  rw [distConv_toTemperedDistOfIntegrable]
  let w : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (Q + 1) * ((2 : ℝ)⁻¹ ^ (Q + 1)) ^ m * r.1 ^ (-(Q : ℝ))
  have hpt : ∀ y : CRHeisenberg n,
      ‖b y * (((r.1 ^ (-(Q : ℝ)) : ℝ) : ℂ) *
        schwartzEval φ.1 (dilation r.1⁻¹ (y⁻¹ * x)))‖ₑ ≤
      ∑' m : ℕ, ENNReal.ofReal (w m) *
        (Metric.ball x ((2 : ℝ) ^ m * r.1)).indicator (fun z ↦ ‖b z‖ₑ) y := fun y ↦ by
    have hK_eq : koranyiNorm (dilation r.1⁻¹ (y⁻¹ * x)) = dist y x / r.1 := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr), dist_def, inv_mul_eq_div]
    have hφ_le : ‖schwartzEval φ.1 (dilation r.1⁻¹ (y⁻¹ * x))‖ ≤
        ((1 + dist y x / r.1) ^ (Q + 1))⁻¹ := by
      have h1 := norm_schwartzEval_le_inv_pow hN φ.1 (dilation r.1⁻¹ (y⁻¹ * x))
      rw [hK_eq] at h1
      exact h1.trans (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right φ.2 (by positivity))
    have hcoeff : ∃ m : ℕ, y ∈ Metric.ball x ((2 : ℝ) ^ m * r.1) ∧
        r.1 ^ (-(Q : ℝ)) * ‖schwartzEval φ.1 (dilation r.1⁻¹ (y⁻¹ * x))‖ ≤ w m := by
      have hrQ : 0 ≤ r.1 ^ (-(Q : ℝ)) := Real.rpow_nonneg hr.le (-(Q : ℝ))
      by_cases hlt : dist y x < r.1
      · refine ⟨0, by simpa [Metric.mem_ball] using hlt, ?_⟩
        have hinv : ((1 + dist y x / r.1) ^ (Q + 1))⁻¹ ≤ (2 : ℝ) ^ (Q + 1) :=
          (inv_le_one_of_one_le₀ (one_le_pow₀
            (by linarith [div_nonneg (dist_nonneg (x := y) (y := x)) hr.le]))).trans
            (one_le_pow₀ one_le_two)
        simpa [w, mul_comm] using
          (mul_le_mul_of_nonneg_left hφ_le hrQ).trans (mul_le_mul_of_nonneg_left hinv hrQ)
      · push Not at hlt
        have hex : ∃ m : ℕ, dist y x / r.1 < (2 : ℝ) ^ m :=
          pow_unbounded_of_one_lt (dist y x / r.1) one_lt_two
        have hm_lt : dist y x / r.1 < (2 : ℝ) ^ (Nat.find hex) := Nat.find_spec hex
        have hm_ne0 : Nat.find hex ≠ 0 := fun h0 ↦ by
          rw [h0, pow_zero] at hm_lt; linarith [(one_le_div hr).mpr hlt]
        obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
        have hm_lt' : dist y x / r.1 < (2 : ℝ) ^ (k + 1) := by simpa [hk_eq] using hm_lt
        have hk_ge : (2 : ℝ) ^ k ≤ dist y x / r.1 := not_lt.mp (Nat.find_min hex (by omega))
        refine ⟨k + 1, Metric.mem_ball.mpr ((div_lt_iff₀ hr).mp hm_lt'), ?_⟩
        have hinv : ((1 + dist y x / r.1) ^ (Q + 1))⁻¹ ≤ (((2 : ℝ) ^ k) ^ (Q + 1))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) (Q + 1))
        have hrew : (((2 : ℝ) ^ k) ^ (Q + 1))⁻¹ =
            (2 : ℝ) ^ (Q + 1) * ((2 : ℝ)⁻¹ ^ (Q + 1)) ^ (k + 1) := by
          rw [pow_succ' ((2 : ℝ)⁻¹ ^ (Q + 1)) k, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ two_ne_zero, one_pow, one_mul, inv_pow, inv_pow, ← pow_mul,
            ← pow_mul, mul_comm]
        have hle := (mul_le_mul_of_nonneg_left hφ_le hrQ).trans (mul_le_mul_of_nonneg_left hinv hrQ)
        rw [hrew] at hle; simpa [w, mul_comm, mul_left_comm, mul_assoc] using hle
    obtain ⟨m, hy_mem, hle⟩ := hcoeff
    calc ‖b y * (((r.1 ^ (-(Q : ℝ)) : ℝ) : ℂ) * schwartzEval φ.1 (dilation r.1⁻¹ (y⁻¹ * x)))‖ₑ
        = ‖b y‖ₑ * ENNReal.ofReal (r.1 ^ (-(Q : ℝ)) *
            ‖schwartzEval φ.1 (dilation r.1⁻¹ (y⁻¹ * x))‖) := by
          rw [eNorm_mul, ← ofReal_norm (((r.1 ^ (-(Q : ℝ)) : ℝ) : ℂ) * _), norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
      _ ≤ ‖b y‖ₑ * ENNReal.ofReal (w m) := mul_le_mul_right (ENNReal.ofReal_le_ofReal hle) _
      _ = ENNReal.ofReal (w m) * (Metric.ball x ((2 : ℝ) ^ m * r.1)).indicator (fun z ↦ ‖b z‖ₑ) y :=
          by rw [Set.indicator_of_mem hy_mem, mul_comm]
      _ ≤ _ := le_tsum (f := fun m : ℕ ↦ ENNReal.ofReal (w m) *
          (Metric.ball x ((2 : ℝ) ^ m * r.1)).indicator (fun z ↦ ‖b z‖ₑ) y) m
  have hball_term : ∀ m : ℕ,
      ENNReal.ofReal (w m) * ∫⁻ y in Metric.ball x ((2 : ℝ) ^ m * r.1), ‖b y‖ₑ ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (Q + 1)) * μ (Metric.ball (1 : CRHeisenberg n) 1) *
          TauCeti.maximalFunction μ b x * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := fun m ↦ by
    have hrad : 0 < (2 : ℝ) ^ m * r.1 := by positivity
    have havg := TauCeti.setLAverage_le_maximalFunction μ b x hrad; rw [setLAverage_eq] at havg
    have hvol := haarMeasure_ball x hrad
    have hvol_ne : μ (Metric.ball x ((2 : ℝ) ^ m * r.1)) ≠ ∞ := by
      rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (haarMeasure_ball_one_ne_top' n zero_lt_one)
    have hvol_pos : μ (Metric.ball x ((2 : ℝ) ^ m * r.1)) ≠ 0 := by
      rw [hvol]; exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (haarMeasure_ball_one_pos' n zero_lt_one).ne'
    have hint_le : ∫⁻ y in Metric.ball x ((2 : ℝ) ^ m * r.1), ‖b y‖ₑ ∂μ ≤
        μ (Metric.ball x ((2 : ℝ) ^ m * r.1)) * TauCeti.maximalFunction μ b x :=
      ((ENNReal.div_le_iff_le_mul (.inl hvol_pos) (.inl hvol_ne)).mp havg).trans_eq (mul_comm _ _)
    have hreal : w m * ((2 : ℝ) ^ m * r.1) ^ Q = (2 : ℝ) ^ (Q + 1) * (2 : ℝ)⁻¹ ^ m := by
      dsimp [w]; rw [mul_pow, Real.rpow_neg hr.le, Real.rpow_natCast]
      have hpow2 : ((2 : ℝ)⁻¹ ^ (Q + 1)) ^ m * ((2 : ℝ) ^ m) ^ Q = (2 : ℝ)⁻¹ ^ m := by
        rw [← pow_mul, ← pow_mul, mul_comm m Q, show (Q + 1) * m = Q * m + m by ring, pow_add,
          mul_right_comm, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      calc _ = (2 : ℝ) ^ (Q + 1) * (((2 : ℝ)⁻¹ ^ (Q + 1)) ^ m * ((2 : ℝ) ^ m) ^ Q) *
              ((r.1 ^ Q)⁻¹ * r.1 ^ Q) := by ring
        _ = (2 : ℝ) ^ (Q + 1) * (2 : ℝ)⁻¹ ^ m := by
            rw [hpow2, inv_mul_cancel₀ (pow_ne_zero Q hr.ne'), mul_one]
    calc ENNReal.ofReal (w m) * ∫⁻ y in Metric.ball x ((2 : ℝ) ^ m * r.1), ‖b y‖ₑ ∂μ
        ≤ ENNReal.ofReal (w m) * (μ (Metric.ball x ((2 : ℝ) ^ m * r.1)) *
            TauCeti.maximalFunction μ b x) := mul_le_mul_right hint_le _
      _ = (ENNReal.ofReal (w m) * ENNReal.ofReal (((2 : ℝ) ^ m * r.1) ^ Q)) *
            μ (Metric.ball (1 : CRHeisenberg n) 1) * TauCeti.maximalFunction μ b x := by
          rw [hvol]; ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (Q + 1)) * μ (Metric.ball (1 : CRHeisenberg n) 1) *
            TauCeti.maximalFunction μ b x * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
          rw [← ENNReal.ofReal_mul (by positivity), hreal, ENNReal.ofReal_mul (by positivity)]
          ring
  have hgeom : (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m)) = ENNReal.ofReal 2 := by
    have hsum : HasSum (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) 2 := by
      simpa [show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num] using
        hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq]
  calc ‖∫ y : CRHeisenberg n, b y * (((r.1 ^ (-(Q : ℝ)) : ℝ) : ℂ) *
          schwartzEval φ.1 (dilation r.1⁻¹ (y⁻¹ * x))) ∂μ‖ₑ
      ≤ ∫⁻ y : CRHeisenberg n, ∑' m : ℕ, ENNReal.ofReal (w m) *
          (Metric.ball x ((2 : ℝ) ^ m * r.1)).indicator (fun z ↦ ‖b z‖ₑ) y ∂μ :=
        (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)
    _ = ∑' m : ℕ, ENNReal.ofReal (w m) * ∫⁻ y in Metric.ball x ((2 : ℝ) ^ m * r.1), ‖b y‖ₑ ∂μ := by
        rw [lintegral_tsum fun m ↦ (hb.aestronglyMeasurable.eNorm.indicator
          Metric.isOpen_ball.measurableSet).const_mul _]
        exact tsum_congr fun m ↦ by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_indicator Metric.isOpen_ball.measurableSet]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (Q + 1)) * μ (Metric.ball (1 : CRHeisenberg n) 1) *
          TauCeti.maximalFunction μ b x * ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hball_term
    _ = ENNReal.ofReal ((2 : ℝ) ^ (Q + 2)) * μ (Metric.ball (1 : CRHeisenberg n) 1) *
          TauCeti.maximalFunction μ b x := by
        rw [hgeom, mul_right_comm, mul_right_comm (ENNReal.ofReal ((2 : ℝ) ^ (Q + 1))),
          ← ENNReal.ofReal_mul (by positivity), ← pow_succ]

private lemma exists_unitAtom_inner_maximal_lintegral_bound (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {b : CRHeisenberg n → ℂ} (_hb : IsAtom n p q s 1 1 b),
      ∫⁻ x in Metric.ball (1 : CRHeisenberg n) 2,
          TauCeti.maximalFunction (HomogeneousGroup.haarMeasure (CRHeisenberg n)) b x ^ p
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤ K := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  have hD := isDoublingMeasureWith_haarMeasure n
  have hp0 : 0 < p := hadm.p_pos
  have hB2_ne := haarMeasure_ball_one_ne_top' n zero_lt_two
  have hB1_pos := haarMeasure_ball_one_pos' n zero_lt_one
  have hB1_ne := haarMeasure_ball_one_ne_top' n zero_lt_one
  by_cases hq_top : q = ⊤
  · subst hq_top
    refine ⟨μ (Metric.ball (1 : CRHeisenberg n) 2) *
        (μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ (-1 : ℝ),
      ENNReal.mul_ne_top hB2_ne (ENNReal.rpow_ne_top_of_nonneg' hB1_pos hB1_ne), fun {b} hb ↦ ?_⟩
    have hpt : ∀ x, TauCeti.maximalFunction μ b x ^ p ≤
        (μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ (-1 : ℝ) := fun x ↦ by
      have h2 := hb.eLpNorm_le
      rw [eLpNorm_exponent_top hb.aestronglyMeasurable, ENNReal.toReal_top, inv_zero,
        zero_sub] at h2
      have hM := ((TauCeti.maximalFunction_le_uncenteredMaximalFunction μ b x).trans
        (TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ b x)).trans h2
      exact (ENNReal.rpow_le_rpow hM hp0.le).trans_eq (by
        rw [← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hp0.ne'])
    exact (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x _ ↦ hpt x).trans_eq
      ((setLIntegral_const _ _).trans (mul_comm _ _))
  · rcases eq_or_lt_of_le hadm.one_le_q with rfl | hq1
    · have hp_lt1 : p < 1 := lt_of_le_of_ne hadm.p_le_one fun hp1 ↦
        hadm.ofReal_p_ne_q (hp1 ▸ ENNReal.ofReal_one)
      let Cweak : ℝ≥0∞ := (((2 : ℝ≥0) ^ homogDim n : ℝ≥0) : ℝ≥0∞) ^ 3 *
        (μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ (1 - p⁻¹)
      have hCweak_ne : Cweak ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg' hB1_pos hB1_ne)
      let K : ℝ≥0∞ := ENNReal.ofReal p *
        (μ (Metric.ball (1 : CRHeisenberg n) 2) * ENNReal.ofReal (1 / p) +
          Cweak * ENNReal.ofReal (-(1 : ℝ) ^ (p - 1) / (p - 1)))
      refine ⟨K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hB2_ne ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top hCweak_ne ENNReal.ofReal_ne_top⟩), fun {b} hb ↦ ?_⟩
      let ν : Measure (CRHeisenberg n) := μ.restrict (Metric.ball (1 : CRHeisenberg n) 2)
      have hM_meas := hD.measurable_maximalFunction hb.aestronglyMeasurable.eNorm
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        exact ⟨fun ht ↦ (lt_or_ge t 1).imp (fun h ↦ ⟨ht, h⟩) id,
          fun h ↦ h.elim And.left zero_lt_one.trans_le⟩
      have hIoo : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ν {y | ENNReal.ofReal t < TauCeti.maximalFunction μ b y} * ENNReal.ofReal (t ^ (p - 1)) ≤
          μ (Metric.ball (1 : CRHeisenberg n) 2) * ENNReal.ofReal (1 / p) := by
        refine (setLIntegral_mono' measurableSet_Ioo fun t _ ↦ mul_le_mul_left
          ((measure_mono (μ := ν) (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
          _).trans_eq ?_
        rw [lintegral_const_mul' _ _ hB2_ne,
          TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one]; simp [μ]
      have hIci : ∫⁻ t in Set.Ici (1 : ℝ),
          ν {y | ENNReal.ofReal t < TauCeti.maximalFunction μ b y} * ENNReal.ofReal (t ^ (p - 1)) ≤
          Cweak * ENNReal.ofReal (-(1 : ℝ) ^ (p - 1) / (p - 1)) := by
        rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
        have hL1 : ∫⁻ y, ‖b y‖ₑ ∂μ ≤ (μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ (1 - p⁻¹) := by
          rw [← eLpNorm_one_eq_lintegral_eNorm hb.aestronglyMeasurable]; exact hb.eLpNorm_one_le
        calc ∫⁻ t in Set.Ioi (1 : ℝ),
              ν {y | ENNReal.ofReal t < TauCeti.maximalFunction μ b y} *
                ENNReal.ofReal (t ^ (p - 1))
            ≤ ∫⁻ t in Set.Ioi (1 : ℝ), Cweak * ENNReal.ofReal (t ^ (p - 2)) :=
              setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
                have ht_pos : 0 < t := zero_lt_one.trans ht
                have hdiv : ν {y | ENNReal.ofReal t < TauCeti.maximalFunction μ b y} ≤
                    Cweak / ENNReal.ofReal t :=
                  (Measure.restrict_le_self _).trans
                    ((hD.measure_lt_maximalFunction_le b (ENNReal.ofReal_pos.mpr ht_pos).ne').trans
                      (ENNReal.div_le_div_right (mul_le_mul_right hL1 _) _))
                refine (mul_le_mul_left hdiv _).trans_eq ?_
                rw [div_eq_mul_inv, mul_assoc, ← ENNReal.ofReal_inv_of_pos ht_pos,
                  ← ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le), ← Real.rpow_neg_one,
                  ← Real.rpow_add ht_pos]; congr 3; ring
          _ = Cweak * ENNReal.ofReal (-(1 : ℝ) ^ (p - 1) / (p - 1)) := by
              rw [lintegral_const_mul' _ _ hCweak_ne,
                TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) zero_lt_one]; congr 2; ring_nf
      change ∫⁻ x, TauCeti.maximalFunction μ b x ^ p ∂ν ≤ K
      rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hM_meas.aemeasurable hp0, hsplit]
      exact mul_le_mul_right ((lintegral_union_le _ _ _).trans (add_le_add hIoo hIci)) _
    · have hqr : 1 < q.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
      have hqr_pos : 0 < q.toReal := zero_lt_one.trans hqr
      have hp_lt_q : p < q.toReal := hadm.p_le_one.trans_lt hqr
      let r : ℝ := q.toReal / p
      let r' : ℝ := q.toReal / (q.toReal - p)
      have hr_conj : r.HolderConjugate r' := Real.holderConjugate_iff.mpr
        ⟨(one_lt_div hp0).mpr hp_lt_q, by
          dsimp [r, r']; field_simp [hp0.ne', hqr_pos.ne', (sub_pos.mpr hp_lt_q).ne']; ring⟩
      let Cstrong : ℝ≥0∞ := (ENNReal.ofReal (q.toReal * 2 ^ q.toReal / (q.toReal - 1)) *
        (((2 : ℝ≥0) ^ homogDim n : ℝ≥0) : ℝ≥0∞) ^ 3) ^ (1 / r)
      let K : ℝ≥0∞ := Cstrong *
        ((μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ ((q.toReal)⁻¹ - p⁻¹)) ^ p *
        (μ (Metric.ball (1 : CRHeisenberg n) 2)) ^ (1 / r')
      have hCstrong_ne : Cstrong ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
      refine ⟨K, ENNReal.mul_ne_top (ENNReal.mul_ne_top hCstrong_ne
        (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.rpow_ne_top_of_nonneg' hB1_pos hB1_ne)))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB2_ne), fun {b} hb ↦ ?_⟩
      let ν : Measure (CRHeisenberg n) := μ.restrict (Metric.ball (1 : CRHeisenberg n) 2)
      have hM_meas := hD.measurable_maximalFunction hb.aestronglyMeasurable.eNorm
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hr_conj
        (hM_meas.pow_const p).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hholder
      have hpr : p * r = q.toReal := by dsimp [r]; exact mul_div_cancel₀ _ hp0.ne'
      simp_rw [← ENNReal.rpow_mul, hpr] at hholder
      have hstrong := (setLIntegral_le_lintegral (Metric.ball (1 : CRHeisenberg n) 2) _).trans
        (hD.lintegral_rpow_maximalFunction_le hb.aestronglyMeasurable.aemeasurable hqr)
      have hb_int : (∫⁻ x, ‖b x‖ₑ ^ q.toReal ∂μ) ^ (1 / r) ≤
          ((μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ ((q.toReal)⁻¹ - p⁻¹)) ^ p := by
        rw [show 1 / r = (1 / q.toReal) * p by dsimp [r]; field_simp [hp0.ne', hqr_pos.ne'],
          ENNReal.rpow_mul, ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hadm.q_ne_zero hq_top
            hb.aestronglyMeasurable]
        exact ENNReal.rpow_le_rpow hb.eLpNorm_le hp0.le
      calc ∫⁻ x in Metric.ball (1 : CRHeisenberg n) 2, TauCeti.maximalFunction μ b x ^ p ∂μ
          ≤ (∫⁻ x in Metric.ball (1 : CRHeisenberg n) 2,
              TauCeti.maximalFunction μ b x ^ q.toReal ∂μ) ^ (1 / r) *
              μ (Metric.ball (1 : CRHeisenberg n) 2) ^ (1 / r') := by
            dsimp [ν] at hholder; simpa only [Measure.restrict_apply_univ] using hholder
        _ ≤ Cstrong * (∫⁻ x, ‖b x‖ₑ ^ q.toReal ∂μ) ^ (1 / r) *
              μ (Metric.ball (1 : CRHeisenberg n) 2) ^ (1 / r') := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
            exact mul_le_mul_left (ENNReal.rpow_le_rpow hstrong (by positivity)) _
        _ ≤ K := by dsimp [K]; gcongr

end PointwiseAndInnerBound

/-! ### 2. Outer Atomic Decay and Forward Atomic Embedding in $H^p(\mathbb{H}^n)$ -/

section OuterDecayAndAtomicEmbedding

private lemma homogDim_mul_inv_sub_one_lt_toNat_add_one (n : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    (homogDim n : ℝ) * (p⁻¹ - 1) <
      ((Int.toNat ⌊(homogDim n : ℝ) * (1 / p - 1)⌋ : ℕ) : ℝ) + 1 := by
  have hfl_nn : 0 ≤ ⌊(homogDim n : ℝ) * (1 / p - 1)⌋ := Int.floor_nonneg.mpr (mul_nonneg
    (Nat.cast_nonneg _) (sub_nonneg.mpr (one_le_one_div hp0 hp1)))
  have hcast : ((Int.toNat ⌊(homogDim n : ℝ) * (1 / p - 1)⌋ : ℕ) : ℝ) =
      (⌊(homogDim n : ℝ) * (1 / p - 1)⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hlt := Int.lt_floor_add_one ((homogDim n : ℝ) * (1 / p - 1))
  rw [one_div] at hcast hlt ⊢; linarith

private lemma isCompact_closedBall_one (n : ℕ) :
    IsCompact (Metric.closedBall (1 : CRHeisenberg n) 1) := by
  have hB := ((isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image (homeomorphProd n).symm.continuous
  refine hB.of_isClosed_subset Metric.isClosed_closedBall fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_one_right] at hp
  refine ⟨(p.horiz, p.vert), ⟨?_, ?_⟩, rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_horiz_le_koranyiNorm p).trans hp
  · exact abs_le.mp ((abs_vert_le_sq_koranyiNorm p).trans (by nlinarith [koranyiNorm_nonneg p]))

private def rightMulInvShear (n : ℕ) (w : CRHeisenberg n) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ 2 * ∑ j : Fin n,
        ((w.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
          (w.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j))))
      map_add' := fun _ _ ↦ by
        simp only [PiLp.add_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    (2 * koranyiNorm w) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let p : CRHeisenberg n := (euclidCoords n).symm v
      have hp_sum : 2 * ∑ j : Fin n,
          ((w.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
            (w.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j)))) =
          2 * (inner ℂ p.horiz w.horiz).im := by
        rw [inner_im_eq_sum]; congr 1
      rw [Real.norm_eq_abs, hp_sum, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      have hp_norm : ‖p.horiz‖ ≤ ‖v‖ := le_of_sq_le_sq (by
        have hsq := norm_euclidCoords_sq p
        rw [(euclidCoords n).apply_symm_apply v] at hsq; nlinarith [sq_nonneg p.vert])
        (norm_nonneg _)
      have him : |(inner ℂ p.horiz w.horiz).im| ≤ koranyiNorm w * ‖v‖ :=
        (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
          ((mul_le_mul hp_norm (norm_horiz_le_koranyiNorm w) (norm_nonneg _)
            (norm_nonneg _)).trans_eq (mul_comm _ _)))
      linarith

private lemma rightMulInvShear_apply_euclidCoords {n : ℕ} (w p : CRHeisenberg n) :
    rightMulInvShear n w (euclidCoords n p) = 2 * (inner ℂ p.horiz w.horiz).im := by
  change 2 * ∑ j : Fin n,
      ((w.horiz j).im * euclidCoords n p (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
        (w.horiz j).re * euclidCoords n p (coordIdxEquiv n (Sum.inl (Sum.inr j)))) = _
  simp only [euclidCoords_apply, coords_re, coords_im, inner_im_eq_sum]

private def rightMulInvLinear (n : ℕ) (w : CRHeisenberg n) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) +
    (rightMulInvShear n w).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))

private lemma rightMulInvLinear_apply_euclidCoords {n : ℕ} (w p : CRHeisenberg n) :
    rightMulInvLinear n w (euclidCoords n p) + euclidCoords n w = euclidCoords n (p⁻¹ * w) := by
  ext i
  simp only [rightMulInvLinear, add_apply, neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, rightMulInvShear_apply_euclidCoords,
    euclidCoords_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inl j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_re]
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inr j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_im]
  · simp only [coordIdxEquiv_inr n, ite_true, mul_one]
    rw [← coordIdxEquiv_inr n, coords_vert, coords_vert, coords_vert, mul_vert, inv_vert,
      inv_horiz, inner_neg_right, Complex.neg_im, ← inner_conj_symm p.horiz w.horiz,
      Complex.conj_im]
    ring

private lemma norm_rightMulInvLinear_le {n : ℕ} (w : CRHeisenberg n) :
    ‖rightMulInvLinear n w‖ ≤ 2 * (1 + koranyiNorm w) := by
  have hshear : ‖rightMulInvShear n w‖ ≤ 2 * koranyiNorm w :=
    LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_two (koranyiNorm_nonneg w)) _
  have hsm : ‖(rightMulInvShear n w).smulRight
      (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))‖ ≤ 2 * koranyiNorm w := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (koranyiNorm_nonneg w))
      fun v ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs]
    exact ((rightMulInvShear n w).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hshear (norm_nonneg v))
  have hid : ‖-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * n + 1)))‖ ≤ 1 := by
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
  have htri := (norm_add_le (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))))
    ((rightMulInvShear n w).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ)))).trans
    (add_le_add hid hsm)
  change ‖-ContinuousLinearMap.id ℝ _ + _‖ ≤ _
  linarith [koranyiNorm_nonneg w]

private lemma norm_distConv_unitAtom_le_of_one_lt {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    {b : CRHeisenberg n → ℂ} (hb : IsAtom n p q s 1 1 b) (φ : SchwartzSpace n)
    {r : ℝ} (hr1 : 1 < r) (u : CRHeisenberg n) :
    let Q := homogDim n
    let s₀ := Int.toNat ⌊(Q : ℝ) * (1 / p - 1)⌋
    let N := hardySchwartzOrder n p
    let V₁ := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (Metric.ball (1 : CRHeisenberg n) 1)).toReal
    ‖distConv (toTemperedDistOfIntegrable b hb.integrable) φ (zero_lt_one.trans hr1) u‖ ≤
      V₁ ^ (1 - p⁻¹) * homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
        heisenbergSchwartzNorm n N φ / (r + koranyiNorm u) ^ (Q + s₀ + 1) := by
  intro Q s₀ N V₁
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hr : 0 < r := zero_lt_one.trans hr1
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hmin : min (1 : ℝ) r⁻¹ = r⁻¹ := min_eq_right (inv_le_one_of_one_le₀ hr1.le)
  let w : CRHeisenberg n := dilation r⁻¹ u
  have hw_K : koranyiNorm w = koranyiNorm u / r := by
    dsimp [w]; rw [koranyiNorm_dilation, abs_of_pos hr_inv, inv_mul_eq_div]
  let Ψ : CRHeisenberg n → ℂ := fun z ↦ schwartzEval φ (z⁻¹ * w)
  let P : CRHeisenberg n → ℂ := homogTaylorPolyAtOne s₀ Ψ
  have hPdil_mem_s₀ : (fun y ↦ P (dilation r⁻¹ y)) ∈ homogPolySubmodule n s₀ :=
    dilation_mem_homogPolySubmodule (homogTaylorPolyAtOne_mem s₀ Ψ) r⁻¹
  have hs₀_le : s₀ ≤ s.toNat := by
    have hfl : ⌊(Q : ℝ) * (1 / p - 1)⌋ ≤ s := hb.admissible.floor_le_s
    have hnn : 0 ≤ ⌊(Q : ℝ) * (1 / p - 1)⌋ := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (one_le_one_div hb.admissible.p_pos hb.admissible.p_le_one)))
    omega
  have hP_zero : ∫ y : CRHeisenberg n, b y * P (dilation r⁻¹ y) ∂μ = 0 :=
    hb.integral_mul_poly_eq_zero (homogPolySubmodule_mono hs₀_le hPdil_mem_s₀)
  have hPdil_cont := continuous_of_mem_homogPolySubmodule hPdil_mem_s₀
  obtain ⟨MP, hMP⟩ := (isCompact_closedBall_one n).bddAbove_image hPdil_cont.norm.continuousOn
  have hint_bP : Integrable (fun y ↦ b y * P (dilation r⁻¹ y)) μ :=
    (hb.integrable.norm.const_mul (max 0 MP)).mono'
      (hb.aestronglyMeasurable.mul hPdil_cont.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ Metric.ball (1 : CRHeisenberg n) 1
        · rw [norm_mul, mul_comm (max 0 MP)]
          exact mul_le_mul_of_nonneg_left
            ((hMP ⟨y, Metric.ball_subset_closedBall hy, rfl⟩).trans (le_max_right 0 MP))
            (norm_nonneg _)
        · rw [hb.eq_zero_of_notMem hy, zero_mul, norm_zero]; positivity)
  have hΨ_eq : ∀ y, schwartzEval φ (dilation r⁻¹ (y⁻¹ * u)) = Ψ (dilation r⁻¹ y) := fun y ↦ by
    dsimp [Ψ, w]; rw [map_mul, map_inv]
  have hint_bΨ : Integrable (fun y ↦ b y * Ψ (dilation r⁻¹ y)) μ := by
    have hdil : Continuous (dilation (n := n) r⁻¹) :=
      (HomogeneousGroup.continuous_dilation r⁻¹).congr fun x ↦
        homogeneousGroup_dilation_eq hr_inv.le x
    have hcont : Continuous (fun y ↦ Ψ (dilation r⁻¹ y)) := by
      rw [show (fun y ↦ Ψ (dilation r⁻¹ y)) = fun y ↦ schwartzEval φ (dilation r⁻¹ (y⁻¹ * u)) from
        funext fun y ↦ (hΨ_eq y).symm]
      exact (continuous_schwartzEval φ).comp (hdil.comp (continuous_inv.mul continuous_const))
    exact (hb.integrable.norm.mul_const (heisenbergSchwartzNorm n N φ)).mono'
      (hb.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_schwartzEval_le_heisenbergSchwartzNorm n N φ _)
          (norm_nonneg _))
  have hconv_eq : distConv (toTemperedDistOfIntegrable b hb.integrable) φ hr u =
      ((r ^ (-(Q : ℝ)) : ℝ) : ℂ) *
        ∫ y : CRHeisenberg n, b y * (Ψ (dilation r⁻¹ y) - P (dilation r⁻¹ y)) ∂μ := by
    rw [distConv_toTemperedDistOfIntegrable,
      show (fun y ↦ b y * (((r ^ (-(Q : ℝ)) : ℝ) : ℂ) *
          schwartzEval φ (dilation r⁻¹ (y⁻¹ * u)))) =
        fun y ↦ ((r ^ (-(Q : ℝ)) : ℝ) : ℂ) * (b y * Ψ (dilation r⁻¹ y)) from
        funext fun y ↦ by rw [hΨ_eq]; ring,
      integral_const_mul]
    congr 1
    rw [← sub_zero (∫ y, b y * Ψ (dilation r⁻¹ y) ∂μ), ← hP_zero, ← integral_sub hint_bΨ hint_bP]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hΨ_comp : Ψ ∘ (euclidCoords n).symm =
      fun v ↦ φ (rightMulInvLinear n w v + euclidCoords n w) := by
    ext v; dsimp [Ψ, Function.comp_apply]
    rw [schwartzEval_def, ← euclidCoords_symm_apply]
    have h := rightMulInvLinear_apply_euclidCoords w ((euclidCoords n).symm v)
    rw [(euclidCoords n).apply_symm_apply v] at h; rw [h]
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Ψ ∘ (euclidCoords n).symm) := by
    rw [hΨ_comp]
    exact (φ.smooth (⊤ : ℕ∞)).comp ((rightMulInvLinear n w).contDiff.add contDiff_const)
  have h1w_pos : 0 < 1 + koranyiNorm w := by linarith [koranyiNorm_nonneg w]
  let M : ℝ := (2 : ℝ) ^ (Q + 3 * s₀ + 3) * heisenbergSchwartzNorm n N φ /
    (1 + koranyiNorm w) ^ (Q + s₀ + 1)
  have hM_nn : 0 ≤ M :=
    div_nonneg (mul_nonneg (by positivity) (heisenbergSchwartzNorm_nonneg n N φ)) (by positivity)
  have hbound : ∀ z : CRHeisenberg n, koranyiNorm z ≤ min 1 r⁻¹ → ∀ k ≤ s₀ + 1,
      ‖iteratedFDeriv ℝ k (Ψ ∘ (euclidCoords n).symm) (euclidCoords n z)‖ ≤ M := fun z hz k hk ↦ by
    have hz1 : koranyiNorm z ≤ 1 := hz.trans (min_le_left 1 r⁻¹)
    have hD_le : ‖iteratedFDeriv ℝ k (Ψ ∘ (euclidCoords n).symm) (euclidCoords n z)‖ ≤
        ‖iteratedFDeriv ℝ k (⇑φ) (euclidCoords n (z⁻¹ * w))‖ *
          (2 * (1 + koranyiNorm w)) ^ k := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ φ (v + euclidCoords n w)) :=
        (φ.smooth (⊤ : ℕ∞)).comp (contDiff_id.add contDiff_const)
      rw [hΨ_comp, show (fun v ↦ φ (rightMulInvLinear n w v + euclidCoords n w)) =
          (fun v ↦ φ (v + euclidCoords n w)) ∘ rightMulInvLinear n w from rfl,
        (rightMulInvLinear n w).iteratedFDeriv_comp_right h1 (euclidCoords n z) (by simp),
        iteratedFDeriv_comp_add_right, rightMulInvLinear_apply_euclidCoords]
      have hcm := (iteratedFDeriv ℝ k (⇑φ)
        (euclidCoords n (z⁻¹ * w))).norm_compContinuousLinearMap_le
        (fun _ ↦ rightMulInvLinear n w)
      simp only [Finset.prod_const, Finset.card_fin] at hcm
      exact hcm.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_rightMulInvLinear_le w) k) (norm_nonneg _))
    have htri : 1 + koranyiNorm w ≤ 2 * (1 + koranyiNorm (z⁻¹ * w)) := by
      have hmul := koranyiNorm_mul_le z (z⁻¹ * w); rw [mul_inv_cancel_left] at hmul
      linarith [koranyiNorm_nonneg (z⁻¹ * w)]
    have hN_eq : N = 2 * s₀ + 2 * Q + 4 := hardySchwartzOrder_def n p
    have hS_bound : (1 + koranyiNorm (z⁻¹ * w)) ^ (Q + s₀ + 1 + k) *
        ‖iteratedFDeriv ℝ k (⇑φ) (euclidCoords n (z⁻¹ * w))‖ ≤ heisenbergSchwartzNorm n N φ := by
      have hbase := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm (by omega : k ≤ N) φ (z⁻¹ * w)
      rw [show (schwartzEval φ ∘ (euclidCoords n).symm) = ⇑φ from
        funext (schwartzEval_comp_euclidCoords_symm φ)] at hbase
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [koranyiNorm_nonneg (z⁻¹ * w)]) (by omega))
        (norm_nonneg _)).trans hbase
    have h2combine : (2 : ℝ) ^ k * (2 : ℝ) ^ (Q + s₀ + 1 + k) = (2 : ℝ) ^ (Q + s₀ + 1 + 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [le_div_iff₀ (pow_pos h1w_pos _)]
    calc ‖iteratedFDeriv ℝ k (Ψ ∘ (euclidCoords n).symm) (euclidCoords n z)‖ *
            (1 + koranyiNorm w) ^ (Q + s₀ + 1)
        ≤ (2 : ℝ) ^ k * ((1 + koranyiNorm w) ^ (Q + s₀ + 1 + k) *
            ‖iteratedFDeriv ℝ k (⇑φ) (euclidCoords n (z⁻¹ * w))‖) :=
          (mul_le_mul_of_nonneg_right hD_le (by positivity)).trans_eq (by
            rw [mul_pow, pow_add]; ring)
      _ ≤ (2 : ℝ) ^ k * ((2 * (1 + koranyiNorm (z⁻¹ * w))) ^ (Q + s₀ + 1 + k) *
            ‖iteratedFDeriv ℝ k (⇑φ) (euclidCoords n (z⁻¹ * w))‖) := by gcongr
      _ = (2 : ℝ) ^ (Q + s₀ + 1 + 2 * k) *
            ((1 + koranyiNorm (z⁻¹ * w)) ^ (Q + s₀ + 1 + k) *
              ‖iteratedFDeriv ℝ k (⇑φ) (euclidCoords n (z⁻¹ * w))‖) := by
          rw [mul_pow, ← h2combine]; ring
      _ ≤ (2 : ℝ) ^ (Q + 3 * s₀ + 3) * heisenbergSchwartzNorm n N φ :=
          mul_le_mul (pow_le_pow_right₀ one_le_two (by omega)) hS_bound
            (mul_nonneg (pow_nonneg (by linarith [koranyiNorm_nonneg (z⁻¹ * w)]) _) (norm_nonneg _))
            (by positivity)
  have hpt : ∀ y : CRHeisenberg n,
      ‖b y * (Ψ (dilation r⁻¹ y) - P (dilation r⁻¹ y))‖ ≤
        ‖b y‖ * (homogTaylorAtOneConst n s₀ * M * (r⁻¹) ^ (s₀ + 1)) := fun y ↦ by
    by_cases hy : y ∈ Metric.ball (1 : CRHeisenberg n) 1
    · have hyK : koranyiNorm y < 1 := by simpa [Metric.mem_ball, dist_one_right] using hy
      have hdK : koranyiNorm (dilation r⁻¹ y) ≤ min 1 r⁻¹ := by
        rw [hmin, koranyiNorm_dilation, abs_of_pos hr_inv]
        exact (mul_le_mul_of_nonneg_left hyK.le hr_inv.le).trans_eq (mul_one _)
      have htay := norm_sub_homogTaylorPolyAtOne_le (s := s₀) (ψ := Ψ) (R := r⁻¹) (M := M)
        hr_inv hM_nn (hΨ_smooth.of_le (mod_cast le_top)).contDiffOn hbound hdK
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (htay.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (koranyiNorm_nonneg _) (hdK.trans_eq hmin) (s₀ + 1))
          (mul_nonneg (homogTaylorAtOneConst_pos n s₀).le hM_nn))) (norm_nonneg _)
    · rw [hb.eq_zero_of_notMem hy, zero_mul, norm_zero]
      have hK_nn := (homogTaylorAtOneConst_pos n s₀).le; positivity
  have hdenom : r ^ (-(Q : ℝ)) * (r⁻¹) ^ (s₀ + 1) / (1 + koranyiNorm w) ^ (Q + s₀ + 1) =
      1 / (r + koranyiNorm u) ^ (Q + s₀ + 1) := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, ← inv_pow, ← pow_add, ← add_assoc, inv_pow, hw_K,
      div_eq_mul_inv, one_div, ← mul_inv, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
  rw [hconv_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hK_nn := (homogTaylorAtOneConst_pos n s₀).le
  have hV₁_bound : ∫ y : CRHeisenberg n, ‖b y‖ ∂μ ≤ V₁ ^ (1 - p⁻¹) := by
    simpa [V₁] using hb.integral_norm_le
  calc r ^ (-(Q : ℝ)) * ‖∫ y, b y * (Ψ (dilation r⁻¹ y) - P (dilation r⁻¹ y)) ∂μ‖
      ≤ r ^ (-(Q : ℝ)) * ((∫ y, ‖b y‖ ∂μ) * (homogTaylorAtOneConst n s₀ * M * (r⁻¹) ^ (s₀ + 1))) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hb.integrable.norm.mul_const _) (ae_of_all _ hpt)).trans_eq (integral_mul_const _ _)))
          (Real.rpow_nonneg hr.le _)
    _ ≤ r ^ (-(Q : ℝ)) * (V₁ ^ (1 - p⁻¹) * (homogTaylorAtOneConst n s₀ * M * (r⁻¹) ^ (s₀ + 1))) :=
        by gcongr
    _ = V₁ ^ (1 - p⁻¹) * homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
          heisenbergSchwartzNorm n N φ / (r + koranyiNorm u) ^ (Q + s₀ + 1) := by
        dsimp [M]
        calc _ = V₁ ^ (1 - p⁻¹) * homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
                  heisenbergSchwartzNorm n N φ *
                  (r ^ (-(Q : ℝ)) * (r⁻¹) ^ (s₀ + 1) / (1 + koranyiNorm w) ^ (Q + s₀ + 1)) := by
                ring
          _ = _ := by rw [hdenom]; ring

private lemma norm_distConv_unitAtom_outer_le {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    {b : CRHeisenberg n → ℂ} (hb : IsAtom n p q s 1 1 b) {φ : SchwartzSpace n}
    (hφ : heisenbergSchwartzNorm n (hardySchwartzOrder n p) φ ≤ 1)
    {r : ℝ} (hr : 0 < r) {x : CRHeisenberg n} (hx : 2 ≤ koranyiNorm x) :
    let Q := homogDim n
    let s₀ := Int.toNat ⌊(Q : ℝ) * (1 / p - 1)⌋
    let V₁ := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (Metric.ball (1 : CRHeisenberg n) 1)).toReal
    ‖distConv (toTemperedDistOfIntegrable b hb.integrable) φ hr x‖ ≤
      V₁ ^ (1 - p⁻¹) * max ((4 : ℝ) ^ (Q + s₀ + 1))
          (homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3)) /
        (1 + koranyiNorm x) ^ (Q + s₀ + 1) := by
  intro Q s₀ V₁
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N : ℕ := hardySchwartzOrder n p
  have h1x_pos : 0 < 1 + koranyiNorm x := by linarith [koranyiNorm_nonneg x]
  have hV₁_nn : 0 ≤ V₁ ^ (1 - p⁻¹) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  by_cases hr1 : 1 < r
  · refine (norm_distConv_unitAtom_le_of_one_lt hb φ hr1 x).trans ?_
    have hK_nn := (homogTaylorAtOneConst_pos n s₀).le
    have hnum : V₁ ^ (1 - p⁻¹) * homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
          heisenbergSchwartzNorm n N φ ≤
        V₁ ^ (1 - p⁻¹) * max ((4 : ℝ) ^ (Q + s₀ + 1))
          (homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3)) := by
      have h1 : homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
          heisenbergSchwartzNorm n N φ ≤
          homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) :=
        (mul_le_mul_of_nonneg_left hφ (by positivity)).trans_eq (mul_one _)
      rw [show V₁ ^ (1 - p⁻¹) * homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
          heisenbergSchwartzNorm n N φ = V₁ ^ (1 - p⁻¹) *
          (homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
            heisenbergSchwartzNorm n N φ) by ring]
      exact mul_le_mul_of_nonneg_left (h1.trans (le_max_right _ _)) hV₁_nn
    exact div_le_div₀ (mul_nonneg hV₁_nn (le_max_of_le_left (by positivity))) hnum
      (pow_pos h1x_pos _) (pow_le_pow_left₀ h1x_pos.le (by linarith) _)
  · push Not at hr1; rw [distConv_toTemperedDistOfIntegrable]
    have hQ_le : Q + s₀ + 1 ≤ N := by
      have hN_eq : N = 2 * s₀ + 2 * Q + 4 := hardySchwartzOrder_def n p; omega
    have hpt : ∀ y : CRHeisenberg n,
        ‖b y * (((r ^ (-(Q : ℝ)) : ℝ) : ℂ) * schwartzEval φ (dilation r⁻¹ (y⁻¹ * x)))‖ ≤
          ‖b y‖ * ((4 : ℝ) ^ (Q + s₀ + 1) / (1 + koranyiNorm x) ^ (Q + s₀ + 1)) := fun y ↦ by
      by_cases hy : y ∈ Metric.ball (1 : CRHeisenberg n) 1
      · have hyK : koranyiNorm y < 1 := by simpa [Metric.mem_ball, dist_one_right] using hy
        have htri : koranyiNorm x ≤ koranyiNorm y + koranyiNorm (y⁻¹ * x) := by
          simpa [mul_inv_cancel_left] using koranyiNorm_mul_le y (y⁻¹ * x)
        have hdil_ge :
            (1 + koranyiNorm x) / (4 * r) ≤ 1 + koranyiNorm (dilation r⁻¹ (y⁻¹ * x)) := by
          rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
          have h1 : (1 + koranyiNorm x) / (4 * r) = r⁻¹ * ((1 + koranyiNorm x) / 4) := by ring
          linarith [mul_le_mul_of_nonneg_left (by linarith : (1 + koranyiNorm x) / 4 ≤
            koranyiNorm (y⁻¹ * x)) (inv_nonneg.mpr hr.le)]
        have hφ_le' : ‖schwartzEval φ (dilation r⁻¹ (y⁻¹ * x))‖ ≤
            (4 * r) ^ (Q + s₀ + 1) / (1 + koranyiNorm x) ^ (Q + s₀ + 1) :=
          (norm_schwartzEval_le_inv_pow hQ_le φ _).trans
            ((div_le_div₀ zero_le_one hφ (by positivity)
              (pow_le_pow_left₀ (by positivity) hdil_ge _)).trans_eq (by rw [div_pow, one_div_div]))
        have hr_pow : r ^ (-(Q : ℝ)) * (4 * r) ^ (Q + s₀ + 1) ≤ (4 : ℝ) ^ (Q + s₀ + 1) := by
          rw [mul_pow, Real.rpow_neg hr.le, Real.rpow_natCast, add_assoc Q s₀ 1,
            pow_add r Q (s₀ + 1),
            show (r ^ Q)⁻¹ * ((4 : ℝ) ^ (Q + (s₀ + 1)) * (r ^ Q * r ^ (s₀ + 1))) =
              (4 : ℝ) ^ (Q + (s₀ + 1)) * r ^ (s₀ + 1) by field_simp [pow_ne_zero Q hr.ne']]
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (by positivity)).trans_eq
            (mul_one _)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hφ_le'
          (Real.rpow_nonneg hr.le _)).trans
          (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hr_pow (by positivity)))
          (norm_nonneg _)
      · rw [hb.eq_zero_of_notMem hy, zero_mul, norm_zero]; positivity
    have hV₁_bound : ∫ y : CRHeisenberg n, ‖b y‖ ∂μ ≤ V₁ ^ (1 - p⁻¹) := by
      simpa [V₁] using hb.integral_norm_le
    calc ‖∫ y, b y * (((r ^ (-(Q : ℝ)) : ℝ) : ℂ) * schwartzEval φ (dilation r⁻¹ (y⁻¹ * x))) ∂μ‖
        ≤ (∫ y, ‖b y‖ ∂μ) * ((4 : ℝ) ^ (Q + s₀ + 1) / (1 + koranyiNorm x) ^ (Q + s₀ + 1)) :=
          (norm_integral_le_integral_norm _).trans
            ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hb.integrable.norm.mul_const _) (ae_of_all _ hpt)).trans_eq (integral_mul_const _ _))
      _ ≤ V₁ ^ (1 - p⁻¹) * max ((4 : ℝ) ^ (Q + s₀ + 1))
            (homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3)) /
            (1 + koranyiNorm x) ^ (Q + s₀ + 1) := by
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact (mul_le_mul_of_nonneg_right hV₁_bound (by positivity)).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hV₁_nn)

private lemma lintegral_one_add_koranyiNorm_rpow_lt_top (n : ℕ) {L : ℝ}
    (hL : (homogDim n : ℝ) < L) :
    (∫⁻ x : CRHeisenberg n, ENNReal.ofReal ((1 + koranyiNorm x) ^ (-L))
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) < ⊤ := by
  have hL_pos : 0 < L := (Nat.cast_nonneg _).trans_lt hL
  have hfin := HomogeneousGroup.lintegral_one_add_homNorm_rpow_lt_top (G := CRHeisenberg n)
    (by rwa [homDim_eq])
  have hpt : ∀ x : CRHeisenberg n,
      ENNReal.ofReal ((1 + koranyiNorm x) ^ (-L)) ≤ ENNReal.ofReal ((2 * n + 1 : ℝ) ^ L) *
        ENNReal.ofReal ((1 + HomogeneousGroup.homNorm x) ^ (-L)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 + HomogeneousGroup.homNorm x ≤ (2 * n + 1 : ℝ) * (1 + koranyiNorm x) := by
      have hn1 : (1 : ℝ) ≤ 2 * n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [homNorm_le_koranyiNorm x, koranyiNorm_nonneg x]
    have hpow := Real.rpow_le_rpow_of_nonpos (by linarith [HomogeneousGroup.homNorm_nonneg x])
      h1 (neg_nonpos.mpr hL_pos.le)
    rw [Real.mul_rpow (by positivity) (by linarith [koranyiNorm_nonneg x])] at hpow
    calc (1 + koranyiNorm x) ^ (-L)
        = (2 * n + 1 : ℝ) ^ L * ((2 * n + 1 : ℝ) ^ (-L) * (1 + koranyiNorm x) ^ (-L)) := by
          rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 * n + 1 : ℝ) ^ L * (1 + HomogeneousGroup.homNorm x) ^ (-L) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  exact ((lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

private lemma exists_unitAtom_lintegral_rpow_grandMaximalFn_bound (n : ℕ) {p : ℝ} {q : ℝ≥0∞}
    {s : ℤ} (hadm : IsAdmissibleTriple n p q s) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {b : CRHeisenberg n → ℂ} (hb : IsAtom n p q s 1 1 b),
      ∫⁻ x : CRHeisenberg n,
          grandMaximalFn n (hardySchwartzOrder n p)
            (toTemperedDistOfIntegrable b hb.integrable) x ^ p
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤ K := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Q : ℕ := homogDim n
  let s₀ : ℕ := Int.toNat ⌊(Q : ℝ) * (1 / p - 1)⌋
  let N : ℕ := hardySchwartzOrder n p
  let V₁ : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have hp0 : 0 < p := hadm.p_pos
  obtain ⟨K_in, hK_in_ne, hK_in⟩ := exists_unitAtom_inner_maximal_lintegral_bound n hadm
  let C_hl : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (Q + 2)) * μ (Metric.ball (1 : CRHeisenberg n) 1)
  have hC_hl_ne : C_hl ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (haarMeasure_ball_one_ne_top' n zero_lt_one)
  let C_out : ℝ := V₁ ^ (1 - p⁻¹) * max ((4 : ℝ) ^ (Q + s₀ + 1))
    (homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3))
  have hC_out_nn : 0 ≤ C_out := mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (le_max_of_le_left (by positivity))
  let L : ℝ := p * ((Q + s₀ + 1 : ℕ) : ℝ)
  have hL_gt : (Q : ℝ) < L := by
    have hlt := homogDim_mul_inv_sub_one_lt_toNat_add_one n hp0 hadm.p_le_one
    have hgt : (Q : ℝ) / p < ((Q + s₀ + 1 : ℕ) : ℝ) := by
      have : (Q : ℝ) * (p⁻¹ - 1) = (Q : ℝ) / p - Q := by ring
      push_cast; linarith
    simpa [L, mul_div_cancel₀ _ hp0.ne'] using mul_lt_mul_of_pos_left hgt hp0
  let I_out : ℝ≥0∞ := ∫⁻ x : CRHeisenberg n, ENNReal.ofReal ((1 + koranyiNorm x) ^ (-L)) ∂μ
  have hI_out_ne : I_out ≠ ∞ := (lintegral_one_add_koranyiNorm_rpow_lt_top n hL_gt).ne
  refine ⟨C_hl ^ p * K_in + ENNReal.ofReal (C_out ^ p) * I_out,
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hC_hl_ne)
      hK_in_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_out_ne⟩, fun {b} hb ↦ ?_⟩
  have hN_ge : Q + 1 ≤ N := by
    have hN_eq : N = 2 * s₀ + 2 * Q + 4 := hardySchwartzOrder_def n p; omega
  rw [← lintegral_add_compl _ (s := Metric.ball (1 : CRHeisenberg n) 2)
    Metric.isOpen_ball.measurableSet]
  refine add_le_add ?_ ?_
  · calc ∫⁻ x in Metric.ball (1 : CRHeisenberg n) 2,
            grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable) x ^ p ∂μ
        ≤ ∫⁻ x in Metric.ball (1 : CRHeisenberg n) 2,
            C_hl ^ p * TauCeti.maximalFunction μ b x ^ p ∂μ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x _ ↦ by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            exact ENNReal.rpow_le_rpow
              (grandMaximalFn_toTemperedDistOfIntegrable_le_maximalFunction hN_ge hb.integrable x)
              hp0.le
      _ ≤ C_hl ^ p * K_in := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hC_hl_ne)]
          exact mul_le_mul_right (hK_in hb) _
  · calc ∫⁻ x in (Metric.ball (1 : CRHeisenberg n) 2)ᶜ,
            grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable) x ^ p ∂μ
        ≤ ∫⁻ x in (Metric.ball (1 : CRHeisenberg n) 2)ᶜ,
            ENNReal.ofReal (C_out ^ p) * ENNReal.ofReal ((1 + koranyiNorm x) ^ (-L)) ∂μ := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl fun x hx ↦ ?_
          have hx2 : 2 ≤ koranyiNorm x := by
            simpa [Set.mem_compl_iff, Metric.mem_ball, dist_one_right] using hx
          have hgm : grandMaximalFn n N (toTemperedDistOfIntegrable b hb.integrable) x ≤
              ENNReal.ofReal (C_out / (1 + koranyiNorm x) ^ (Q + s₀ + 1)) := by
            rw [grandMaximalFn_def]
            exact iSup₂_le fun φ r ↦ by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (norm_distConv_unitAtom_outer_le hb φ.2 r.2 hx2)
          have h1x_pos : 0 < 1 + koranyiNorm x := by linarith [koranyiNorm_nonneg x]
          have hrpow_eq : (C_out / (1 + koranyiNorm x) ^ (Q + s₀ + 1)) ^ p =
              C_out ^ p * (1 + koranyiNorm x) ^ (-L) := by
            rw [Real.div_rpow hC_out_nn (by positivity),
              ← Real.rpow_natCast (1 + koranyiNorm x) (Q + s₀ + 1),
              ← Real.rpow_mul h1x_pos.le, div_eq_mul_inv, ← Real.rpow_neg h1x_pos.le]
            congr 2; dsimp [L]; ring
          exact (ENNReal.rpow_le_rpow hgm hp0.le).trans_eq (by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, hrpow_eq,
              ENNReal.ofReal_mul (Real.rpow_nonneg hC_out_nn _)])
      _ ≤ ENNReal.ofReal (C_out ^ p) * I_out :=
          (setLIntegral_le_lintegral _ _).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

/-- Uniform $H^p(\mathbb{H}^n)$ boundedness of admissible $(p, q, s)$-atoms: there exists `C > 0`
depending only on `(n, p, q, s)` such that every $(p, q, s)$-atom `a` on any ball `B(x₀, R)`
belongs to `MemHardySpace n p` with `hardyQuasiNorm n p (toTemperedDistOfIntegrable a _) ≤ C`. -/
theorem exists_atom_hardyQuasiNorm_const (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ C > 0, ∀ {x₀ : CRHeisenberg n} {R : ℝ} {a : CRHeisenberg n → ℂ}
      (ha : IsAtom n p q s x₀ R a),
      MemHardySpace n p (toTemperedDistOfIntegrable a ha.integrable) ∧
        hardyQuasiNorm n p (toTemperedDistOfIntegrable a ha.integrable) ≤ C := by
  obtain ⟨K, hK_ne, hK⟩ := exists_unitAtom_lintegral_rpow_grandMaximalFn_bound n hadm
  have hp0 : 0 < p := hadm.p_pos
  refine ⟨max 1 (K.toReal ^ (1 / p)), lt_max_of_lt_left zero_lt_one, fun {x₀ R a} ha ↦ ?_⟩
  have hle : ∫⁻ x : CRHeisenberg n,
      grandMaximalFn n (hardySchwartzOrder n p)
        (toTemperedDistOfIntegrable a ha.integrable) x ^ p
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤ K := by
    rw [lintegral_rpow_grandMaximalFn_atom_eq_unitBall ha]; exact hK ha.toUnitBall
  refine ⟨(memHardySpace_iff n p _).mpr ⟨hp0, hadm.p_le_one, (hle.trans_lt hK_ne.lt_top).ne⟩, ?_⟩
  rw [hardyQuasiNorm_def]
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hK_ne hle)
    (by positivity)).trans (le_max_right 1 _)

private lemma memHardySpace_and_bound_of_hasSum_atoms {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ {x₀ : CRHeisenberg n} {R : ℝ} {a : CRHeisenberg n → ℂ} (ha : IsAtom n p q s x₀ R a),
      MemHardySpace n p (toTemperedDistOfIntegrable a ha.integrable) ∧
        hardyQuasiNorm n p (toTemperedDistOfIntegrable a ha.integrable) ≤ C)
    {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ} {a : ℕ → CRHeisenberg n → ℂ}
    (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)) {β : ℕ → ℂ}
    (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) {f : TemperedDist n}
    (hf : HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f) :
    MemHardySpace n p f ∧ hardyQuasiNorm n p f ≤ C * (∑' k : ℕ, ‖β k‖ ^ p) ^ (1 / p) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N : ℕ := hardySchwartzOrder n p
  have hp0 : 0 < p := hadm.p_pos
  have hpt : ∀ x, grandMaximalFn n N f x ^ p ≤ ∑' k : ℕ, ‖β k‖ₑ ^ p *
      grandMaximalFn n N (toTemperedDistOfIntegrable (a k) (ha k).integrable) x ^ p := fun x ↦
    ((ENNReal.rpow_le_rpow (grandMaximalFn_tsum_le hf x) hp0.le).trans
      (ennreal_tsum_rpow_le _ hp0 hadm.p_le_one)).trans_eq (tsum_congr fun k ↦ by
        rw [grandMaximalFn_smul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le])
  have hterm : ∀ k : ℕ, ∫⁻ x, grandMaximalFn n N
      (toTemperedDistOfIntegrable (a k) (ha k).integrable) x ^ p ∂μ ≤
      ENNReal.ofReal (C ^ p) := fun k ↦ by
    obtain ⟨hmem, hqn⟩ := hC (ha k); rw [← hardyQuasiNorm_rpow_p hmem]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hardyQuasiNorm_nonneg _ _ _) hqn hp0.le)
  have hlint : ∫⁻ x, grandMaximalFn n N f x ^ p ∂μ ≤
      ENNReal.ofReal (C ^ p * ∑' k : ℕ, ‖β k‖ ^ p) := by
    calc ∫⁻ x, grandMaximalFn n N f x ^ p ∂μ
        ≤ ∑' k : ℕ, ‖β k‖ₑ ^ p * ∫⁻ x, grandMaximalFn n N
            (toTemperedDistOfIntegrable (a k) (ha k).integrable) x ^ p ∂μ := by
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_tsum fun k ↦
            (((measurable_grandMaximalFn n N _).pow_const p).const_mul _).aemeasurable]
          exact tsum_congr fun k ↦
            lintegral_const_mul _ ((measurable_grandMaximalFn n N _).pow_const p)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (‖β k‖ ^ p) * ENNReal.ofReal (C ^ p) :=
          tsum_le_tsum fun k ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            exact mul_le_mul_right (hterm k) _
      _ = ENNReal.ofReal (C ^ p * ∑' k : ℕ, ‖β k‖ ^ p) := by
          rw [show (∑' k : ℕ, ENNReal.ofReal (‖β k‖ ^ p) * ENNReal.ofReal (C ^ p)) =
              ENNReal.ofReal (C ^ p) * ∑' k : ℕ, ENNReal.ofReal (‖β k‖ ^ p) by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ mul_comm _ _,
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hβ,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le _)]
  refine ⟨(memHardySpace_iff n p f).mpr
    ⟨hp0, hadm.p_le_one, (hlint.trans_lt ENNReal.ofReal_lt_top).ne⟩, ?_⟩
  rw [hardyQuasiNorm_def]
  have hsum_nn : 0 ≤ ∑' k : ℕ, ‖β k‖ ^ p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have htoReal : (∫⁻ x, grandMaximalFn n N f x ^ p ∂μ).toReal ≤ C ^ p * ∑' k : ℕ, ‖β k‖ ^ p :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hC_pos.le _) hsum_nn))
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (by positivity)).trans_eq (by
    rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) hsum_nn, ← Real.rpow_mul hC_pos.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one])

/-- Any tempered distribution represented as an $\ell^p$-weighted sum of admissible atoms belongs
to `CRHeisenberg.MemHardySpace n p`. -/
theorem memHardySpace_of_hasSum_atoms {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ}
    {a : ℕ → CRHeisenberg n → ℂ} (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k))
    {β : ℕ → ℂ} (hβ : Summable (fun k ↦ ‖β k‖ ^ p)) {f : TemperedDist n}
    (hf : HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f) :
    MemHardySpace n p f := by
  obtain ⟨C, hC_pos, hC⟩ := exists_atom_hardyQuasiNorm_const n hadm
  exact (memHardySpace_and_bound_of_hasSum_atoms hadm hC_pos hC ha hβ hf).1

private lemma hasSum_shift_sub_range {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {u : ℕ → G} {f : G} (hu : HasSum u f) (M : ℕ) :
    HasSum (fun k ↦ u (k + M)) (f - ∑ k ∈ Finset.range M, u k) :=
  (hasSum_nat_add_iff' M).mpr hu

/-- **Forward atomic embedding into $H^p(\mathbb{H}^n)$** (Folland–Stein): there exists `C > 0`
depending only on `(n, p, q, s)` such that every $\ell^p$-weighted series of $(p, q, s)$-atoms
converges in `TemperedDist n` to a distribution `f` satisfying `MemHardySpace n p f`,
`hardyQuasiNorm n p f ≤ C * (∑' k, ‖β k‖ ^ p) ^ (1 / p)`, and $H^p$-convergence of partial sums. -/
theorem exists_atomicSeries_hardyQuasiNorm_const (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) :
    ∃ C > 0, ∀ {x₀ : ℕ → CRHeisenberg n} {R : ℕ → ℝ} {a : ℕ → CRHeisenberg n → ℂ}
      (ha : ∀ k, IsAtom n p q s (x₀ k) (R k) (a k)) {β : ℕ → ℂ},
      Summable (fun k ↦ ‖β k‖ ^ p) →
      ∃ f : TemperedDist n,
        HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f ∧
        MemHardySpace n p f ∧
        hardyQuasiNorm n p f ≤ C * (∑' k : ℕ, ‖β k‖ ^ p) ^ (1 / p) ∧
        Filter.Tendsto
          (fun N : ℕ ↦ hardyQuasiNorm n p
            (f - ∑ k ∈ Finset.range N,
              β k • toTemperedDistOfIntegrable (a k) (ha k).integrable))
          Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_atom_hardyQuasiNorm_const n hadm
  have hp0 : 0 < p := hadm.p_pos
  refine ⟨C, hC_pos, fun {x₀ R a} ha {β} hβ ↦ ?_⟩
  obtain ⟨f, hf⟩ := hasSum_toTemperedDist_of_atoms hadm ha hβ
  obtain ⟨hmem, hqn⟩ := memHardySpace_and_bound_of_hasSum_atoms hadm hC_pos hC ha hβ hf
  refine ⟨f, hf, hmem, hqn, ?_⟩
  have htail_bound : ∀ M : ℕ,
      hardyQuasiNorm n p (f - ∑ k ∈ Finset.range M,
          β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) ≤
        C * (∑' k : ℕ, ‖β (k + M)‖ ^ p) ^ (1 / p) := fun M ↦
    (memHardySpace_and_bound_of_hasSum_atoms hadm hC_pos hC (fun k ↦ ha (k + M))
      (hβ.comp_injective (add_left_injective M)) (hasSum_shift_sub_range hf M)).2
  have htail_tendsto : Filter.Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖β (k + M)‖ ^ p)
      Filter.atTop (nhds 0) := by
    simp_rw [fun M ↦ (hasSum_shift_sub_range hβ.hasSum M).tsum_eq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, ‖β k‖ ^ p)).sub hβ.hasSum.tendsto_sum_nat
  have hrhs : Filter.Tendsto (fun M : ℕ ↦ C * (∑' k : ℕ, ‖β (k + M)‖ ^ p) ^ (1 / p))
      Filter.atTop (nhds 0) := by
    rw [← show C * (0 : ℝ) ^ (1 / p) = 0 by
      rw [Real.zero_rpow (one_div_ne_zero hp0.ne'), mul_zero]]
    exact ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp
      htail_tendsto).const_mul C
  exact squeeze_zero (fun _ ↦ hardyQuasiNorm_nonneg _ _ _) htail_bound hrhs

end OuterDecayAndAtomicEmbedding

/-! ### 3. Radial Gaussian Approximate Identity and Uniform Atomic $L^1$ Convolution Bounds -/

section GaussianAndAtomicConvolution

/-- Normalized radial Gaussian Schwartz function
$\Phi(v) = \pi^{-(2n+1)/2} e^{-\|v\|^2}$ on `CRHeisenberg n` via `euclidCoords n`. -/
def gaussianSchwartz (n : ℕ) : SchwartzSpace n :=
  (((Real.pi : ℂ) ^ (((2 * n + 1 : ℕ) : ℂ) / 2))⁻¹) •
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (2 * n + 1))) (b := (1 : ℂ))
      (by norm_num : 0 < (1 : ℂ).re))

/-- Pointwise evaluation of `CRHeisenberg.gaussianSchwartz` on Euclidean coordinates. -/
@[simp]
theorem gaussianSchwartz_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    gaussianSchwartz n v =
      ((Real.pi : ℂ) ^ (((2 * n + 1 : ℕ) : ℂ) / 2))⁻¹ * Complex.exp (-((‖v‖ : ℂ) ^ 2)) := by
  unfold gaussianSchwartz
  change ((Real.pi : ℂ) ^ (((2 * n + 1 : ℕ) : ℂ) / 2))⁻¹ *
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin (2 * n + 1))) (b := (1 : ℂ))
        (by norm_num : 0 < (1 : ℂ).re) v = _
  rw [SchwartzMap.gaussian_apply]; simp

/-- Pointwise evaluation of `schwartzEval (gaussianSchwartz n)` on `CRHeisenberg n`. -/
theorem schwartzEval_gaussianSchwartz (n : ℕ) (x : CRHeisenberg n) :
    schwartzEval (gaussianSchwartz n) x =
      ((Real.pi : ℂ) ^ (((2 * n + 1 : ℕ) : ℂ) / 2))⁻¹ *
        Complex.exp (-((‖euclidCoords n x‖ : ℂ) ^ 2)) := by
  rw [schwartzEval_def, gaussianSchwartz_apply]

/-- Unit-mass normalization `∫ x, schwartzEval (gaussianSchwartz n) x ∂μ = 1`. -/
theorem integral_schwartzEval_gaussianSchwartz (n : ℕ) :
    ∫ x : CRHeisenberg n, schwartzEval (gaussianSchwartz n) x
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 1 := by
  rw [integral_schwartzEval, show (gaussianSchwartz n : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ) =
      fun v ↦ ((Real.pi : ℂ) ^ (((2 * n + 1 : ℕ) : ℂ) / 2))⁻¹ *
        Complex.exp (-(1 : ℂ) * (‖v‖ : ℂ) ^ 2) from
      funext fun v ↦ by rw [gaussianSchwartz_apply]; simp, integral_const_mul]
  have hf := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin (2 * n + 1)))
    (b := (1 : ℂ)) (by norm_num : 0 < (1 : ℂ).re) 0
  rw [Real.fourier_eq, finrank_euclideanSpace_fin] at hf
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, div_one, norm_zero,
    Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, Complex.exp_zero, mul_one] at hf
  have hpi_ne : (Real.pi : ℂ) ^ (((2 * n + 1 : ℕ) : ℂ) / 2) ≠ 0 := fun h0 ↦
    Real.pi_ne_zero (Complex.ofReal_eq_zero.mp ((Complex.cpow_eq_zero_iff _ _).mp h0).1)
  rw [hf, inv_mul_cancel₀ hpi_ne]

/-- Coordinatewise $U(1)^n$ horizontal circle-invariance of `schwartzEval (gaussianSchwartz n)`. -/
theorem schwartzEval_gaussianSchwartz_circleInvariant (n : ℕ) (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    schwartzEval (gaussianSchwartz n) ⟨WithLp.toLp 2 (fun j ↦ u j * z j), t⟩ =
      schwartzEval (gaussianSchwartz n) ⟨z, t⟩ := by
  rw [schwartzEval_gaussianSchwartz, schwartzEval_gaussianSchwartz]
  have hsq : ‖euclidCoords n ⟨WithLp.toLp 2 (fun j ↦ u j * z j), t⟩‖ ^ 2 =
      ‖euclidCoords n ⟨z, t⟩‖ ^ 2 := by
    rw [norm_euclidCoords_sq, norm_euclidCoords_sq]; congr 1
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change ‖u j * z j‖ ^ 2 = ‖z j‖ ^ 2; rw [norm_mul, hu j, one_mul]
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

private lemma lintegral_enorm_distConv_le {n : ℕ} {g : CRHeisenberg n → ℂ}
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : CRHeisenberg n,
        ‖distConv (toTemperedDistOfIntegrable g hg) φ hr x‖ₑ
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
      (∫⁻ y : CRHeisenberg n, ‖g y‖ₑ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) *
        ∫⁻ z : CRHeisenberg n, ‖schwartzEval φ z‖ₑ
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let K : CRHeisenberg n → ℂ := fun z ↦
    ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * schwartzEval φ (dilation r⁻¹ z)
  have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  have hK_cont : Continuous K := continuous_const.mul ((continuous_schwartzEval φ).comp
    ((HomogeneousGroup.continuous_dilation r⁻¹).congr fun x ↦
      homogeneousGroup_dilation_eq (inv_pos.mpr hr).le x))
  have hprod_meas : AEMeasurable
      (fun p : CRHeisenberg n × CRHeisenberg n ↦ ‖g p.2‖ₑ * ‖K (p.2⁻¹ * p.1)‖ₑ) (μ.prod μ) :=
    hg.aestronglyMeasurable.eNorm.comp_snd.mul (hK_cont.eNorm.measurable.comp
      (continuous_snd.inv.mul continuous_fst).measurable).aemeasurable
  have hK_int : ∫⁻ z, ‖K z‖ₑ ∂μ = ∫⁻ z, ‖schwartzEval φ z‖ₑ ∂μ := by
    have hfun : (fun z ↦ ‖K z‖ₑ) =
        fun z ↦ ENNReal.ofReal (r ^ (-(homogDim n : ℝ))) * ‖schwartzEval φ (dilation r⁻¹ z)‖ₑ := by
      ext z; dsimp [K]
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    have hdil := HomogeneousGroup.lintegral_comp_dilation (G := CRHeisenberg n) (inv_pos.mpr hr)
      (fun z ↦ ‖schwartzEval φ z‖ₑ)
    simp_rw [homogeneousGroup_dilation_eq (inv_pos.mpr hr).le, homDim_eq] at hdil
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdil, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), Real.rpow_neg hr.le,
      Real.rpow_neg (inv_pos.mpr hr).le, Real.inv_rpow hr.le, inv_inv,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', ENNReal.ofReal_one, one_mul]
  calc ∫⁻ x, ‖distConv (toTemperedDistOfIntegrable g hg) φ hr x‖ₑ ∂μ
      ≤ ∫⁻ x, ∫⁻ y, ‖g y‖ₑ * ‖K (y⁻¹ * x)‖ₑ ∂μ ∂μ := lintegral_mono fun x ↦ by
        rw [distConv_toTemperedDistOfIntegrable]
        exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
          (lintegral_congr fun y ↦ eNorm_mul _ _)
    _ = ∫⁻ y, ∫⁻ x, ‖g y‖ₑ * ‖K (y⁻¹ * x)‖ₑ ∂μ ∂μ := lintegral_lintegral_swap hprod_meas
    _ = ∫⁻ y, ‖g y‖ₑ * (∫⁻ z, ‖schwartzEval φ z‖ₑ ∂μ) ∂μ := lintegral_congr fun y ↦ by
        rw [lintegral_const_mul' _ _ eNorm_ne_top,
          lintegral_mul_left_eq_self (fun z ↦ ‖K z‖ₑ) y⁻¹, hK_int]
    _ = (∫⁻ y, ‖g y‖ₑ ∂μ) * ∫⁻ z, ‖schwartzEval φ z‖ₑ ∂μ :=
        lintegral_mul_const' _ _ (integrable_schwartzEval φ).2.ne

/-- Distributional convolution of any Haar-integrable function with a dilated Schwartz kernel is
Haar-integrable on `CRHeisenberg n`. -/
theorem integrable_distConv_of_integrable {n : ℕ} {g : CRHeisenberg n → ℂ}
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) :
    Integrable (distConv (toTemperedDistOfIntegrable g hg) φ hr)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  ⟨(continuous_distConv _ φ hr).aestronglyMeasurable,
    (lintegral_enorm_distConv_le hg φ hr).trans_lt
      (ENNReal.mul_lt_top hg.2 (integrable_schwartzEval φ).2)⟩

private lemma integral_norm_distConv_le {n : ℕ} {g : CRHeisenberg n → ℂ}
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (φ : SchwartzSpace n) {r : ℝ} (hr : 0 < r) :
    ∫ x : CRHeisenberg n, ‖distConv (toTemperedDistOfIntegrable g hg) φ hr x‖
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
      (∫ y : CRHeisenberg n, ‖g y‖ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) *
        ∫ z : CRHeisenberg n, ‖schwartzEval φ z‖
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [integral_norm_eq_lintegral_eNorm
      (integrable_distConv_of_integrable hg φ hr).aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm (integrable_schwartzEval φ).aestronglyMeasurable,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hg.2.ne (integrable_schwartzEval φ).2.ne)
    (lintegral_enorm_distConv_le hg φ hr)

/-- Uniform $L^1$ bound for admissible $(p, q, s)$-atoms convolved with the dilated Gaussian
`gaussianSchwartz n` at fixed scale `r > 0`, independent of the atom center `x₀` and radius `R`. -/
theorem exists_atom_conv_gaussian_l1_bound (n : ℕ) {p : ℝ} {q : ℝ≥0∞} {s : ℤ}
    (hadm : IsAdmissibleTriple n p q s) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ {x₀ : CRHeisenberg n} {R : ℝ} {a : CRHeisenberg n → ℂ}
      (ha : IsAtom n p q s x₀ R a),
      ∫ x : CRHeisenberg n,
          ‖distConv (toTemperedDistOfIntegrable a ha.integrable) (gaussianSchwartz n) hr x‖
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤ C := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Q : ℕ := homogDim n
  let s₀ : ℕ := Int.toNat ⌊(Q : ℝ) * (1 / p - 1)⌋
  let N : ℕ := hardySchwartzOrder n p
  let Φ : SchwartzSpace n := gaussianSchwartz n
  let V₁ : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have hp0 : 0 < p := hadm.p_pos
  have h1p : 1 - p⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hp0).mpr hadm.p_le_one)
  have htail_pos : 0 < (Q : ℝ) * (1 - p⁻¹) + ((s₀ + 1 : ℕ) : ℝ) := by
    have hlt := homogDim_mul_inv_sub_one_lt_toNat_add_one n hp0 hadm.p_le_one
    push_cast; linarith
  let I_tail : ℝ≥0∞ := ∫⁻ v : CRHeisenberg n,
    ENNReal.ofReal ((1 + koranyiNorm v) ^ (-((Q + s₀ + 1 : ℕ) : ℝ))) ∂μ
  have hI_tail_ne : I_tail ≠ ∞ :=
    (lintegral_one_add_koranyiNorm_rpow_lt_top n (by push_cast; linarith)).ne
  let C₁ : ℝ := V₁ ^ (1 - p⁻¹) * r ^ ((Q : ℝ) * (1 - p⁻¹)) *
    ∫ z : CRHeisenberg n, ‖schwartzEval Φ z‖ ∂μ
  let C₂ : ℝ := V₁ ^ (1 - p⁻¹) * homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
    heisenbergSchwartzNorm n N Φ * I_tail.toReal * r ^ ((Q : ℝ) * (1 - p⁻¹))
  refine ⟨max 1 (max C₁ C₂), lt_max_of_lt_left zero_lt_one, fun {x₀ R a} ha ↦ ?_⟩
  have hR : 0 < R := ha.radius_pos
  by_cases hRr : r ≤ R
  · have hIΦ_nn : 0 ≤ ∫ z, ‖schwartzEval Φ z‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hRpow := Real.rpow_le_rpow_of_nonpos hr hRr
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg Q) h1p)
    exact ((integral_norm_distConv_le ha.integrable Φ hr).trans
      ((mul_le_mul_of_nonneg_right ha.integral_norm_le hIΦ_nn).trans (by dsimp [C₁]; gcongr))).trans
      ((le_max_left C₁ C₂).trans (le_max_right 1 _))
  · push Not at hRr
    let b : CRHeisenberg n → ℂ := fun y ↦ R ^ ((Q : ℝ) / p) • a (x₀ * dilation R y)
    have hb : IsAtom n p q s (1 : CRHeisenberg n) 1 b := ha.toUnitBall
    let b_scaled : CRHeisenberg n → ℂ :=
      fun y ↦ R ^ (-(Q : ℝ) / p) • b (dilation R⁻¹ (x₀⁻¹ * y))
    have ha_eq : a = b_scaled := funext fun y ↦ by
      dsimp [b_scaled, b]
      rw [dilation_dilation, mul_inv_cancel₀ hR.ne', dilation_one, MonoidHom.id_apply,
        mul_inv_cancel_left, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hR, neg_div,
        neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
    have hb_scaled_int : Integrable b_scaled μ :=
      ((integrable_comp_dilation (inv_pos.mpr hR) hb.integrable).comp_mul_left x₀⁻¹).smul
        (R ^ (-(Q : ℝ) / p))
    have hTa_eq : toTemperedDistOfIntegrable a ha.integrable =
        toTemperedDistOfIntegrable b_scaled hb_scaled_int := by ext ψ; simp [ha_eq]
    have hρ1 : 1 < r / R := (one_lt_div hR).mpr hRr
    have hρ : 0 < r / R := div_pos hr hR
    let A_const : ℝ := V₁ ^ (1 - p⁻¹) * homogTaylorAtOneConst n s₀ * (2 : ℝ) ^ (Q + 3 * s₀ + 3) *
      heisenbergSchwartzNorm n N Φ
    have hA_nn : 0 ≤ A_const := mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (homogTaylorAtOneConst_pos n s₀).le)
      (by positivity)) (heisenbergSchwartzNorm_nonneg n N Φ)
    have hpt_u : ∀ u : CRHeisenberg n,
        ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ u‖ₑ ≤
          ENNReal.ofReal (A_const * (r / R) ^ (-((Q + s₀ + 1 : ℕ) : ℝ))) *
            ENNReal.ofReal ((1 + koranyiNorm (dilation (r / R)⁻¹ u)) ^
              (-((Q + s₀ + 1 : ℕ) : ℝ))) := fun u ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((norm_distConv_unitAtom_le_of_one_lt hb Φ hρ1 u).trans_eq ?_)
      have h1 : r / R + koranyiNorm u = (r / R) * (1 + koranyiNorm (dilation (r / R)⁻¹ u)) := by
        rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hρ), mul_add, mul_one,
          mul_inv_cancel_left₀ hρ.ne']
      rw [h1, mul_pow, div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (r / R) (Q + s₀ + 1),
        ← Real.rpow_neg hρ.le,
        ← Real.rpow_natCast (1 + koranyiNorm (dilation (r / R)⁻¹ u)) (Q + s₀ + 1),
        ← Real.rpow_neg (by linarith [koranyiNorm_nonneg (dilation (r / R)⁻¹ u)])]
      dsimp [A_const]; ring
    have hint_u : ∫⁻ u, ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ u‖ₑ ∂μ ≤
        ENNReal.ofReal (A_const * (r / R) ^ (-((s₀ + 1 : ℕ) : ℝ))) * I_tail := by
      have hdil := HomogeneousGroup.lintegral_comp_dilation (G := CRHeisenberg n) (inv_pos.mpr hρ)
        (fun v ↦ ENNReal.ofReal ((1 + koranyiNorm v) ^ (-((Q + s₀ + 1 : ℕ) : ℝ))))
      simp_rw [homogeneousGroup_dilation_eq (inv_pos.mpr hρ).le, homDim_eq] at hdil
      refine ((lintegral_mono hpt_u).trans_eq
        (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdil])).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
      rw [Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le, neg_neg, mul_assoc, ← Real.rpow_add hρ]
      congr 2; push_cast; ring
    have hint_a_eq : ∫ x, ‖distConv (toTemperedDistOfIntegrable a ha.integrable) Φ hr x‖ ∂μ =
        R ^ ((Q : ℝ) * (1 - p⁻¹)) *
          ∫ u, ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ u‖ ∂μ := by
      simp_rw [fun x ↦ show ‖distConv (toTemperedDistOfIntegrable a ha.integrable) Φ hr x‖ =
          R ^ (-(Q : ℝ) / p) * ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ
            (dilation R⁻¹ (x₀⁻¹ * x))‖ by
        rw [hTa_eq, distConv_toTemperedDistOfIntegrable_dilation hR x₀ hb.integrable Φ hr x,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)]]
      rw [integral_const_mul, integral_mul_left_eq_self
        (fun y ↦ ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ (dilation R⁻¹ y)‖)
        x₀⁻¹]
      have hdil := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) (inv_pos.mpr hR)
        (fun u ↦ ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ u‖)
      simp_rw [homogeneousGroup_dilation_eq (inv_pos.mpr hR).le, homDim_eq] at hdil
      rw [hdil, smul_eq_mul, ← mul_assoc, Real.inv_rpow hR.le, Real.rpow_neg hR.le, inv_inv,
        ← Real.rpow_add hR]; congr 2; ring
    have hint_u_real : ∫ u, ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ u‖ ∂μ ≤
        A_const * (r / R) ^ (-((s₀ + 1 : ℕ) : ℝ)) * I_tail.toReal := by
      rw [integral_norm_eq_lintegral_eNorm
        (integrable_distConv_of_integrable hb.integrable Φ hρ).aestronglyMeasurable]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_tail_ne)
        hint_u).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
    have hR_bound : R ^ ((Q : ℝ) * (1 - p⁻¹)) * (r / R) ^ (-((s₀ + 1 : ℕ) : ℝ)) ≤
        r ^ ((Q : ℝ) * (1 - p⁻¹)) := by
      rw [Real.div_rpow hr.le hR.le, div_eq_mul_inv, Real.rpow_neg hR.le, inv_inv,
        ← mul_assoc, mul_comm (R ^ ((Q : ℝ) * (1 - p⁻¹))), mul_assoc, ← Real.rpow_add hR]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hRr.le htail_pos.le)
        (Real.rpow_nonneg hr.le _)).trans_eq (by rw [← Real.rpow_add hr]; congr 1; ring)
    rw [hint_a_eq]
    have hmul_u : R ^ ((Q : ℝ) * (1 - p⁻¹)) *
        ∫ u, ‖distConv (toTemperedDistOfIntegrable b hb.integrable) Φ hρ u‖ ∂μ ≤
        A_const * I_tail.toReal * (R ^ ((Q : ℝ) * (1 - p⁻¹)) * (r / R) ^ (-((s₀ + 1 : ℕ) : ℝ))) :=
      (mul_le_mul_of_nonneg_left hint_u_real (Real.rpow_nonneg hR.le _)).trans_eq (by ring)
    exact (hmul_u.trans
      ((mul_le_mul_of_nonneg_left hR_bound (mul_nonneg hA_nn ENNReal.toReal_nonneg)).trans_eq
        (by dsimp [C₂, A_const]))).trans ((le_max_right C₁ C₂).trans (le_max_right 1 _))

/-- Concrete non-vacuity witness: `CRHeisenberg.simpleStepAtom n` defines a genuine element of
$H^1(\mathbb{H}^n)$ for every `n : ℕ`. -/
theorem memHardySpace_simpleStepAtom (n : ℕ) :
    MemHardySpace n 1
      (toTemperedDistOfIntegrable (simpleStepAtom n) (isAtom_simpleStepAtom n).integrable) := by
  have ha := isAtom_simpleStepAtom n
  obtain ⟨_, _, hC⟩ := exists_atom_hardyQuasiNorm_const n ha.admissible
  exact (hC ha).1

end GaussianAndAtomicConvolution

end CRHeisenberg
