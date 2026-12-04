module

public import PaperLib.Analysis.QuasilinearElliptic.WolffStep
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Global Pointwise Upper Wolff Potential Estimate in $D^{1,p}_0(\mathbb{R}^N)$

This module establishes the global pointwise upper Wolff potential estimate for nonnegative weak
solutions of divergence-form quasilinear elliptic equations $-\mathrm{div}\, A(x, u, \nabla u) = f$
in $D^{1,p}_0(\mathbb{R}^N)$ by iterating `PDE.exists_km_quasilinear_step_const` across $K$ dyadic
balls $B(x_0, 2^{K - j} r_{\min})$, sending $K \to \infty$ via $u \in L^{p^*}(\mathbb{R}^N)$
($p^* = Np/(N - p) > s$), and passing to Lebesgue points via
`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`.

## Main declarations

* `PDE.sobolevConj_inv_add_finrank_inv`: Sobolev conjugate identity
  $(Np/(N - p))^{-1} + \dim(\mathbb{R}^N)^{-1} = p^{-1}$ in `ℝ≥0∞`.
* `PDE.exists_wolffUpper_d1p0_const`: global pointwise upper Wolff potential bound
  $u(x_0) \le K_{\mathrm{up}} \mathbf{W}_{1, p}^{f, \infty}(x_0)$ a.e. on $\mathbb{R}^N$ for
  nonnegative $D^{1,p}_0(\mathbb{R}^N)$ solutions.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

open TauCeti TauCeti.PDE

/-! ### 2. Global Pointwise Upper Wolff Potential Estimate in $D^{1,p}_0(\mathbb{R}^N)$ -/

section GlobalWolffUpper

variable {N : ℕ}

/-- Sobolev conjugate identity `(Np/(N-p))⁻¹ + dim(ℝ^N)⁻¹ = p⁻¹` in `ℝ≥0∞` for `N ≥ 1` and
`1 < p < N`. -/
theorem sobolevConj_inv_add_finrank_inv [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ)) :
    (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p)))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hN_pos,
    ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [hp0.ne', hN_pos.ne', hNp.ne']
  ring

private lemma sum_half_pow_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h m]
  linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]

private def wolffStepM (N : ℕ) (p C_KM : ℝ) : ℝ :=
  let rem := p - 1 - kmDelta N p
  let σ₁ := (p - 1) / rem
  max 1 ((2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1)))

private def wolffUpperConst (N : ℕ) (p C_KM : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ (1 / kmExpS N p) * (2 * wolffStepM N p C_KM + 1) *
    ((Real.log (3 / 2))⁻¹ * (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)))

private lemma wolffUpper_dyadic_wolff_sum {p : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ))
    {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hν_fin : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ}, 0 < r → ν (Metric.ball x₀ r) ≠ ⊤)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {W_tot : ℝ≥0∞}
    (hW_le : ∫⁻ t in Ioi (0 : ℝ), TauCeti.wolffIntegrand ν 1 p (N : ℝ) x₀ t ∂volume ≤ W_tot)
    (hW_tot_ne_top : W_tot ≠ ⊤) (K : ℕ) :
    ∑ j ∈ Finset.range K,
      ((ν (Metric.ball x₀ (r₀ / (2 : ℝ) ^ j)) *
        ENNReal.ofReal ((r₀ / (2 : ℝ) ^ j) ^ (p - (N : ℝ)))) ^ (1 / (p - 1))).toReal ≤
      ((Real.log (3 / 2))⁻¹ * (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))) * W_tot.toReal := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set C_W : ℝ := (Real.log (3 / 2))⁻¹ * (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))
  have hCW : 0 < C_W := by dsimp only [C_W]; positivity
  let rseq : ℕ → ℝ := fun j ↦ r₀ / (2 : ℝ) ^ j
  have hrseq_pos : ∀ j : ℕ, 0 < rseq j := fun j ↦ div_pos hr₀ (pow_pos two_pos j)
  let Wseq : ℕ → ℝ≥0∞ := fun j ↦
    (ν (Metric.ball x₀ (rseq j)) * ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
  have hWseq_ne_top : ∀ j : ℕ, Wseq j ≠ ⊤ := fun j ↦
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (hν_fin x₀ (hrseq_pos j)) ENNReal.ofReal_ne_top)
  let Iseq : ℕ → Set ℝ := fun j ↦ Ioc (rseq j) ((3 / 2) * rseq j)
  have hI_meas : ∀ j : ℕ, MeasurableSet (Iseq j) := fun _ ↦ measurableSet_Ioc
  have hI_disj : Pairwise (Disjoint on Iseq) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
    have h1 : rseq j ≤ rseq i / 2 := by
      dsimp only [rseq]
      have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hlt
      rw [div_div, ← pow_succ]
      exact div_le_div_of_nonneg_left hr₀.le (pow_pos two_pos _) hpow
    have h2 : (3 / 2) * rseq j < rseq i := by linarith [hrseq_pos i]
    linarith [hti.1, htj.2]
  have hI_sub : ∀ j : ℕ, Iseq j ⊆ Ioi (0 : ℝ) := fun j _ ht ↦ (hrseq_pos j).trans ht.1
  have hterm_j : ∀ j : ℕ,
      ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j ≤
        ∫⁻ t in Iseq j, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x₀ t ∂volume := fun j ↦ by
    have hpw : ∀ t ∈ Iseq j,
        ENNReal.ofReal ((3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j *
          (ENNReal.ofReal t)⁻¹ ≤
        TauCeti.wolffIntegrand ν 1 p (N : ℝ) x₀ t := fun t ht ↦ by
      have ht0 : 0 < t := (hrseq_pos j).trans ht.1
      rw [TauCeti.wolffIntegrand_def, one_mul, ENNReal.div_eq_inv_mul,
        mul_comm (ENNReal.ofReal t)⁻¹]
      refine mul_le_mul' ?_ le_rfl
      have hν_mono : ν (Metric.ball x₀ (rseq j)) ≤ ν (Metric.ball x₀ t) :=
        measure_mono (Metric.ball_subset_ball ht.1.le)
      have ht_pow : (3 / 2 : ℝ) ^ (p - (N : ℝ)) * rseq j ^ (p - (N : ℝ)) ≤
          t ^ (p - (N : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (hrseq_pos j).le]
        exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
      have hmul_le : ENNReal.ofReal ((3 / 2 : ℝ) ^ (p - (N : ℝ))) *
          (ν (Metric.ball x₀ (rseq j)) * ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ≤
          ν (Metric.ball x₀ t) * ENNReal.ofReal (t ^ (p - (N : ℝ))) := by
        calc _ = ν (Metric.ball x₀ (rseq j)) *
                  ENNReal.ofReal ((3 / 2 : ℝ) ^ (p - (N : ℝ)) * rseq j ^ (p - (N : ℝ))) := by
                rw [ENNReal.ofReal_mul (by positivity)]; ring
          _ ≤ ν (Metric.ball x₀ t) * ENNReal.ofReal (t ^ (p - (N : ℝ))) :=
                mul_le_mul' hν_mono (ENNReal.ofReal_le_ofReal ht_pow)
      have hrp := ENNReal.rpow_le_rpow hmul_le (one_div_nonneg.mpr hp_sub.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_sub.le),
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_one_div] at hrp
      exact hrp
    have hint_log : ∫⁻ t in Iseq j, (ENNReal.ofReal t)⁻¹ ∂volume =
        ENNReal.ofReal (Real.log (3 / 2)) := by
      dsimp only [Iseq]
      rw [setLIntegral_Ioc_inv_eq_log (hrseq_pos j) (by linarith [hrseq_pos j]),
        mul_div_cancel_right₀ _ (hrseq_pos j).ne']
    calc ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j
        = (ENNReal.ofReal ((3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j) *
            ∫⁻ t in Iseq j, (ENNReal.ofReal t)⁻¹ ∂volume := by
          rw [hint_log, ENNReal.ofReal_mul hlog32.le]; ring
      _ = ∫⁻ t in Iseq j, (ENNReal.ofReal ((3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
            Wseq j) * (ENNReal.ofReal t)⁻¹ ∂volume :=
          (lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWseq_ne_top j))).symm
      _ ≤ ∫⁻ t in Iseq j, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x₀ t ∂volume :=
          setLIntegral_mono' (hI_meas j) hpw
  have hsum_enn :
      ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
        (∑ j ∈ Finset.range K, Wseq j) ≤ W_tot := by
    calc _ = ∑ j ∈ Finset.range K,
              ENNReal.ofReal (Real.log (3 / 2) *
                (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) * Wseq j :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range K,
            ∫⁻ t in Iseq j, TauCeti.wolffIntegrand ν 1 p (N : ℝ) x₀ t ∂volume :=
          Finset.sum_le_sum fun j _ ↦ hterm_j j
      _ = ∫⁻ t in ⋃ j ∈ Finset.range K, Iseq j,
            TauCeti.wolffIntegrand ν 1 p (N : ℝ) x₀ t ∂volume := by
          rw [lintegral_biUnion_finset (fun i _ j _ hij ↦ hI_disj hij) (fun j _ ↦ hI_meas j)]
      _ ≤ W_tot := (lintegral_mono_set (iUnion₂_subset fun j _ ↦ hI_sub j)).trans hW_le
  have hprod_one : ENNReal.ofReal C_W *
      ENNReal.ofReal (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) = 1 := by
    rw [← ENNReal.ofReal_mul hCW.le]
    have h1 : C_W * (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) = 1 := by
      dsimp only [C_W]
      have hpow_one : (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)) *
          (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2),
          show ((N : ℝ) - p) / (p - 1) + (p - (N : ℝ)) / (p - 1) = 0 by ring, Real.rpow_zero]
      calc (Real.log (3 / 2))⁻¹ * (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)) *
              (Real.log (3 / 2) * (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))
          = ((Real.log (3 / 2))⁻¹ * Real.log (3 / 2)) *
              ((3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)) *
                (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hlog32.ne', hpow_one, mul_one]
    rw [h1, ENNReal.ofReal_one]
  have henn_le : (∑ j ∈ Finset.range K, Wseq j) ≤ ENNReal.ofReal C_W * W_tot := by
    calc (∑ j ∈ Finset.range K, Wseq j)
        = (ENNReal.ofReal C_W *
            ENNReal.ofReal (Real.log (3 / 2) *
              (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1)))) *
            (∑ j ∈ Finset.range K, Wseq j) := by rw [hprod_one, one_mul]
      _ = ENNReal.ofReal C_W *
            (ENNReal.ofReal (Real.log (3 / 2) *
              (3 / 2 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))) *
              (∑ j ∈ Finset.range K, Wseq j)) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal C_W * W_tot := mul_le_mul' le_rfl hsum_enn
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_tot_ne_top) henn_le
  rw [ENNReal.toReal_sum (fun j _ ↦ hWseq_ne_top j), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hCW.le] at htr
  exact htr

private lemma wolffUpper_init_ballAvg_le [NeZero N] {p s : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hs : 0 < s)
    (hs_le_pstar : s ≤ (N : ℝ) * p / ((N : ℝ) - p))
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hexp : (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p)))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p))
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ (TauCeti.D1p0.sobolevEmbeddingL hexp u : _ → ℝ) x)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (⨍⁻ x in Metric.ball x₀ r₀,
      ENNReal.ofReal (max (((TauCeti.D1p0.sobolevEmbeddingL hexp u : _ → ℝ) x - 0) / 1) 0) ^ s
        ∂volume) ^ (1 / s) ≤
      ENNReal.ofReal ((eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u)
        (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p))) volume).toReal /
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal ^
          (1 / ((N : ℝ) * p / ((N : ℝ) - p))) *
          r₀ ^ ((N : ℝ) / ((N : ℝ) * p / ((N : ℝ) - p))))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set pstar_real : ℝ := (N : ℝ) * p / ((N : ℝ) - p)
  have hpstar_pos : 0 < pstar_real := by dsimp only [pstar_real]; positivity
  set volU : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hvolU : 0 < volU :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set u₀ : EuclideanSpace ℝ (Fin N) → ℝ := ↑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  set U_norm : ℝ := (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u)
    (ENNReal.ofReal pstar_real) volume).toReal
  have hU_lt_top : eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u)
      (ENNReal.ofReal pstar_real) volume ≠ ⊤ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.eLpNorm_lt_top (TauCeti.D1p0.sobolevEmbeddingL hexp u)).ne
  have hU_nn : 0 ≤ U_norm := ENNReal.toReal_nonneg
  have hu_m : AEMeasurable (fun x ↦ ENNReal.ofReal (u₀ x))
      (volume.restrict (Metric.ball x₀ r₀)) :=
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable _).aemeasurable).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)
  have hcongr0 : (⨍⁻ x in Metric.ball x₀ r₀,
        ENNReal.ofReal (max ((u₀ x - 0) / 1) 0) ^ s ∂volume) ^ (1 / s) =
      (⨍⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal (u₀ x) ^ s ∂volume) ^ (1 / s) := by
    rw [setLAverage_eq, setLAverage_eq]
    refine congrArg (fun z ↦ (z / volume (Metric.ball x₀ r₀)) ^ (1 / s))
      (lintegral_congr_ae (ae_restrict_of_ae (hu_nn.mono fun x hux ↦ ?_)))
    dsimp only
    rw [sub_zero, div_one, max_eq_left hux]
  rw [hcongr0]
  have hhold := setLAverage_rpow_le_of_le (measure_ball_pos volume x₀ hr₀).ne'
    measure_ball_lt_top.ne hu_m hs hs_le_pstar
  have hvol_r0 : volume (Metric.ball x₀ r₀) = ENNReal.ofReal (volU * r₀ ^ N) := by
    rw [volume_ball_eq_ofReal_pow x₀ hr₀, ENNReal.ofReal_mul hvolU.le]
    dsimp only [volU]; rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_comm]
  have hLp_bd : (⨍⁻ x in Metric.ball x₀ r₀,
        ENNReal.ofReal (u₀ x) ^ pstar_real ∂volume) ^ (1 / pstar_real) ≤
      ENNReal.ofReal (U_norm /
        (volU ^ (1 / pstar_real) * r₀ ^ ((N : ℝ) / pstar_real))) := by
    have hint_le : ∫⁻ x in Metric.ball x₀ r₀,
          ENNReal.ofReal (u₀ x) ^ pstar_real ∂volume ≤
        eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u)
          (ENNReal.ofReal pstar_real) volume ^ pstar_real := by
      have haesm : AEStronglyMeasurable
          (fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp u) x) volume := by
        simpa using Lp.aestronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp u)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
          ENNReal.ofReal_ne_top haesm,
        ENNReal.toReal_ofReal hpstar_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hpstar_pos.ne', ENNReal.rpow_one]
      calc ∫⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal (u₀ x) ^ pstar_real ∂volume
          ≤ ∫⁻ x, ENNReal.ofReal (u₀ x) ^ pstar_real ∂volume :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ x, ‖(TauCeti.D1p0.sobolevEmbeddingL hexp u) x‖ₑ ^ pstar_real ∂volume := by
            refine lintegral_congr_ae (hu_nn.mono fun x hux ↦ ?_)
            change ENNReal.ofReal (u₀ x) ^ pstar_real = ‖u₀ x‖ₑ ^ pstar_real
            rw [Real.eNorm_eq_ofReal hux]
    rw [setLAverage_eq, hvol_r0]
    calc ((∫⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal (u₀ x) ^ pstar_real ∂volume) /
            ENNReal.ofReal (volU * r₀ ^ N)) ^ (1 / pstar_real)
        ≤ ((eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u)
              (ENNReal.ofReal pstar_real) volume ^ pstar_real) /
            ENNReal.ofReal (volU * r₀ ^ N)) ^ (1 / pstar_real) :=
          ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hint_le _) (by positivity)
      _ = ENNReal.ofReal (U_norm /
            (volU ^ (1 / pstar_real) * r₀ ^ ((N : ℝ) / pstar_real))) := by
          rw [← ENNReal.ofReal_toReal hU_lt_top,
            ENNReal.ofReal_rpow_of_nonneg hU_nn hpstar_pos.le,
            ← ENNReal.ofReal_div_of_pos (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [Real.div_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hU_nn, mul_one_div_cancel hpstar_pos.ne', Real.rpow_one,
            Real.mul_rpow hvolU.le (pow_nonneg hr₀.le N),
            ← Real.rpow_natCast r₀ N, ← Real.rpow_mul hr₀.le, mul_one_div]
  exact hhold.trans hLp_bd

private lemma wolffUpper_km_induction [NeZero N] {p C₁ C₂ C_KM : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hCKM : 0 < C_KM)
    (hstep :
      let δ : ℝ := kmDelta N p
      let rem : ℝ := p - 1 - δ
      let s : ℝ := kmExpS N p
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {f u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSol p Ω A f u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ},
            0 < r → 0 ≤ l → 0 < d →
            Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ f x) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ (r / 2),
              ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ s ∂volume) ^ (rem / s) ≤
              ENNReal.ofReal C_KM *
                (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
                  r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
                  (⨍⁻ x in Metric.ball x₀ r,
                    ENNReal.ofReal (max ((u x - l) / d) 0) ^ s ∂volume)))
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {f u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol' : IsWeakQuasilinearSol p ⊤ A f u₀)
    (hf_loc : LocallyIntegrable f volume)
    (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x) (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u₀ x)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r_min : ℝ} (hr_min : 0 < r_min)
    (K : ℕ) {τ W_sum_bound A0_bound : ℝ} (hτ : 0 < τ)
    (hA0_bound_nn : 0 ≤ A0_bound)
    (hsum_W : ∑ j ∈ Finset.range K,
      (((volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
          (Metric.ball x₀ (((2 : ℝ) ^ K * r_min) / (2 : ℝ) ^ j)) *
        ENNReal.ofReal ((((2 : ℝ) ^ K * r_min) / (2 : ℝ) ^ j) ^ (p - (N : ℝ)))) ^
          (1 / (p - 1))).toReal ≤ W_sum_bound)
    (hA0 : (⨍⁻ x in Metric.ball x₀ ((2 : ℝ) ^ K * r_min),
      ENNReal.ofReal (max ((u₀ x - 0) / 1) 0) ^ kmExpS N p ∂volume) ^ (1 / kmExpS N p) ≤
      ENNReal.ofReal A0_bound) :
    (⨍⁻ x in Metric.ball x₀ r_min, ENNReal.ofReal (u₀ x) ^ kmExpS N p ∂volume) ^
        (1 / kmExpS N p) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / kmExpS N p) *
        ((2 * wolffStepM N p C_KM + 1) * (W_sum_bound + A0_bound + 2 * τ))) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set δ : ℝ := kmDelta N p
  have hδ : 0 < δ := kmDelta_pos hp1 hpN.le
  set rem : ℝ := p - 1 - δ
  have hrem : 0 < rem := sub_one_sub_kmDelta_pos hp1 hpN.le
  set s : ℝ := kmExpS N p
  have hs : 0 < s := kmExpS_pos hp1 hpN.le
  set σ₁ : ℝ := (p - 1) / rem
  have hσ₁_gt1 : 1 < σ₁ := by dsimp only [σ₁, rem]; rw [one_lt_div hrem]; linarith
  have hσ₁_sub : 0 < σ₁ - 1 := sub_pos.mpr hσ₁_gt1
  set M : ℝ := max 1 ((2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1)))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hcontr_const : (2 * C_KM) ^ (1 / rem) * M ^ (1 - σ₁) ≤ 1 / 2 := by
    have hM_ge2 : (2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1)) ≤ M := le_max_right _ _
    have hpow : M ^ (1 - σ₁) ≤ ((2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1))) ^ (1 - σ₁) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge2 (by linarith)
    have hsimp : ((2 * (2 * C_KM) ^ (1 / rem)) ^ (1 / (σ₁ - 1))) ^ (1 - σ₁) =
        (2 * (2 * C_KM) ^ (1 / rem))⁻¹ := by
      rw [← Real.rpow_mul (by positivity),
        show 1 / (σ₁ - 1) * (1 - σ₁) = -1 by field_simp [hσ₁_sub.ne']; ring,
        Real.rpow_neg_one]
    rw [hsimp] at hpow
    calc (2 * C_KM) ^ (1 / rem) * M ^ (1 - σ₁)
        ≤ (2 * C_KM) ^ (1 / rem) * (2 * (2 * C_KM) ^ (1 / rem))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 / 2 := by field_simp [(Real.rpow_pos_of_pos (by positivity) (1 / rem)).ne']
  set r₀ : ℝ := (2 : ℝ) ^ K * r_min
  have hr₀ : 0 < r₀ := by positivity
  let rseq : ℕ → ℝ := fun j ↦ r₀ / (2 : ℝ) ^ j
  have hrseq_pos : ∀ j : ℕ, 0 < rseq j := fun j ↦ div_pos hr₀ (by positivity)
  have hrseq_K : rseq K = r_min := by
    dsimp only [rseq, r₀]; field_simp [(pow_pos (two_pos (α := ℝ)) K).ne']
  set ν : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hν_ball : ∀ {r : ℝ}, 0 < r →
      ν (Metric.ball x₀ r) = ENNReal.ofReal (∫ y in Metric.ball x₀ r, f y ∂volume) := by
    intro r hr
    have hf_int : IntegrableOn f (Metric.ball x₀ r) volume :=
      (hf_loc.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set
        Metric.ball_subset_closedBall
    rw [withDensity_apply _ measurableSet_ball,
      ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_ae hf_nn)]
  let Wseq : ℕ → ℝ≥0∞ := fun j ↦
    (ν (Metric.ball x₀ (rseq j)) * ENNReal.ofReal (rseq j ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
  have hWseq_ne_top : ∀ j : ℕ, Wseq j ≠ ⊤ := fun j ↦ by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    rw [hν_ball (hrseq_pos j)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let Afun : ℕ → ℝ → ℝ≥0∞ := fun j l ↦
    (⨍⁻ x in Metric.ball x₀ (rseq j),
      ENNReal.ofReal (max ((u₀ x - l) / 1) 0) ^ s ∂volume) ^ (1 / s)
  have hA0_le : Afun 0 0 ≤ ENNReal.ofReal A0_bound := by
    have hr0_eq : rseq 0 = r₀ := by simp [rseq]
    dsimp only [Afun]; rw [hr0_eq]; exact hA0
  have hA0_ne_top : Afun 0 0 ≠ ⊤ :=
    (lt_of_le_of_lt hA0_le ENNReal.ofReal_lt_top).ne
  let lseq : ℕ → ℝ := Nat.rec 0 fun j l ↦
    l + M * ((Wseq j).toReal + (Afun j l).toReal + τ * (1 / 2 : ℝ) ^ j)
  have hl_nn : ∀ j : ℕ, 0 ≤ lseq j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change 0 ≤ lseq j + M * ((Wseq j).toReal + (Afun j (lseq j)).toReal +
        τ * (1 / 2 : ℝ) ^ j)
      have h1 : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
      have h3 : 0 ≤ τ * (1 / 2 : ℝ) ^ j := by positivity
      linarith [mul_nonneg hM_pos.le (by linarith : 0 ≤ (Wseq j).toReal +
        (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j)]
  have hind : ∀ j : ℕ, Afun j (lseq j) ≠ ⊤ ∧
      Afun (j + 1) (lseq (j + 1)) ≤
        ENNReal.ofReal ((1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal +
          τ * (1 / 2 : ℝ) ^ j)) := by
    have hone : ∀ j : ℕ, Afun j (lseq j) ≠ ⊤ →
        Afun (j + 1) (lseq (j + 1)) ≤
          ENNReal.ofReal ((1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal +
            τ * (1 / 2 : ℝ) ^ j)) := fun j hAj_top ↦ by
      set dj : ℝ := M * ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j)
      have hsum_pos : 0 < (Wseq j).toReal + (Afun j (lseq j)).toReal +
          τ * (1 / 2 : ℝ) ^ j := by
        have h1 : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
        have h2 : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
        have h3 : 0 < τ * (1 / 2 : ℝ) ^ j := by positivity
        linarith
      have hdj : 0 < dj := mul_pos hM_pos hsum_pos
      have hr_next : rseq j / 2 = rseq (j + 1) := by
        dsimp only [rseq]; rw [pow_succ, div_div]
      have hl_next : lseq (j + 1) = lseq j + dj := rfl
      have hst := hstep hAc hAp hsol' (x₀ := x₀) (hrseq_pos j) (hl_nn j) hdj
        (subset_univ _) (ae_restrict_of_ae hf_nn) (ae_restrict_of_ae hu_nn)
      rw [hr_next, ← hl_next] at hst
      have hA_scale : ∀ (m : ℕ) (l : ℝ),
          (⨍⁻ x in Metric.ball x₀ (rseq m),
            ENNReal.ofReal (max ((u₀ x - l) / dj) 0) ^ s ∂volume) =
          (Afun m l / ENNReal.ofReal dj) ^ s := fun m l ↦ by
        dsimp only [Afun]
        rw [ENNReal.div_rpow_of_nonneg _ _ hs.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one,
          setLAverage_eq, setLAverage_eq,
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          mul_left_comm]
        congr 1
        rw [ENNReal.ofReal_rpow_of_pos hdj, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        rw [div_one, ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hs.le,
          ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hs.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_mul_inv, ← zero_mul dj⁻¹, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hdj.le),
          Real.mul_rpow (le_max_right _ _) (inv_nonneg.mpr hdj.le),
          Real.inv_rpow hdj.le, mul_comm, zero_mul]
      rw [hA_scale (j + 1) (lseq (j + 1)), hA_scale j (lseq j)] at hst
      have hW_div : ENNReal.ofReal ((∫ x in Metric.ball x₀ (rseq j), f x ∂volume) *
            rseq j ^ (p - (N : ℝ)) / dj ^ (p - 1)) ≤
          ENNReal.ofReal (M ^ (-(p - 1))) := by
        have hW_eq : ENNReal.ofReal ((∫ x in Metric.ball x₀ (rseq j), f x ∂volume) *
            rseq j ^ (p - (N : ℝ))) = Wseq j ^ (p - 1) := by
          dsimp only [Wseq]
          rw [hν_ball (hrseq_pos j), ← ENNReal.rpow_mul, one_div_mul_cancel hp_sub.ne',
            ENNReal.rpow_one, ENNReal.ofReal_mul
              (integral_nonneg_of_ae (ae_restrict_of_ae hf_nn))]
        rw [ENNReal.ofReal_div_of_pos (by positivity), hW_eq,
          ← ENNReal.ofReal_toReal (hWseq_ne_top j),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_sub.le,
          ← ENNReal.ofReal_div_of_pos (by positivity),
          ← Real.div_rpow ENNReal.toReal_nonneg hdj.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (Wseq j).toReal / dj ≤ M⁻¹ := by
          rw [div_le_iff₀ hdj, inv_mul_eq_div]
          have : dj / M = (Wseq j).toReal + (Afun j (lseq j)).toReal +
              τ * (1 / 2 : ℝ) ^ j := by
            dsimp only [dj]; field_simp [hM_pos.ne']
          rw [this]
          have : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
          have : 0 < τ * (1 / 2 : ℝ) ^ j := by positivity
          linarith
        calc ((Wseq j).toReal / dj) ^ (p - 1)
            ≤ (M⁻¹) ^ (p - 1) :=
              Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hdj.le) h1 hp_sub.le
          _ = M ^ (-(p - 1)) := by rw [Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le]
      have hA_div : (Afun j (lseq j) / ENNReal.ofReal dj) ^ s ≤
          ENNReal.ofReal (M ^ (-(p - 1))) := by
        rw [← ENNReal.ofReal_toReal hAj_top, ← ENNReal.ofReal_div_of_pos hdj,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg hdj.le) hs.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (Afun j (lseq j)).toReal / dj ≤ M⁻¹ := by
          rw [div_le_iff₀ hdj, inv_mul_eq_div]
          have : dj / M = (Wseq j).toReal + (Afun j (lseq j)).toReal +
              τ * (1 / 2 : ℝ) ^ j := by
            dsimp only [dj]; field_simp [hM_pos.ne']
          rw [this]
          have : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
          have : 0 < τ * (1 / 2 : ℝ) ^ j := by positivity
          linarith
        have hs_gt : p - 1 < s := by
          dsimp only [s]; rw [kmExpS_def]; nlinarith
        calc ((Afun j (lseq j)).toReal / dj) ^ s
            ≤ (M⁻¹) ^ s :=
              Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hdj.le) h1 hs.le
          _ = M ^ (-s) := by rw [Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le]
          _ ≤ M ^ (-(p - 1)) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
      have hcomb : (Afun (j + 1) (lseq (j + 1)) / ENNReal.ofReal dj) ^ rem ≤
          ENNReal.ofReal (2 * C_KM * M ^ (-(p - 1))) := by
        have hstep1 : ((Afun (j + 1) (lseq (j + 1)) / ENNReal.ofReal dj) ^ s) ^
              ((p - 1 - δ) / s) ≤
            ENNReal.ofReal C_KM *
              (ENNReal.ofReal (M ^ (-(p - 1))) + ENNReal.ofReal (M ^ (-(p - 1)))) :=
          hst.trans (mul_le_mul' le_rfl (add_le_add hW_div hA_div))
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs.ne'] at hstep1
        rwa [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hCKM.le,
          show C_KM * (M ^ (-(p - 1)) + M ^ (-(p - 1))) =
            2 * C_KM * M ^ (-(p - 1)) by ring] at hstep1
      have hpow := ENNReal.rpow_le_rpow hcomb (one_div_nonneg.mpr hrem.le)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hrem.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hdj).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (by positivity)] at hpow
      refine hpow.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_pos.le]
      have hM_mul : M ^ (-(p - 1) * (1 / rem)) * M = M ^ (1 - σ₁) := by
        have hexp_m : -(p - 1) * (1 / rem) + 1 = 1 - σ₁ := by dsimp only [σ₁]; ring
        rw [← Real.rpow_add_one hM_pos.ne', hexp_m]
      calc (2 * C_KM) ^ (1 / rem) * M ^ (-(p - 1) * (1 / rem)) * dj
          = ((2 * C_KM) ^ (1 / rem) * (M ^ (-(p - 1) * (1 / rem)) * M)) *
              ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) := by
            dsimp only [dj]; ring
        _ = ((2 * C_KM) ^ (1 / rem) * M ^ (1 - σ₁)) *
              ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) := by
            rw [hM_mul]
        _ ≤ (1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hcontr_const hsum_pos.le
    intro j
    induction j with
    | zero => exact ⟨hA0_ne_top, hone 0 hA0_ne_top⟩
    | succ j ih =>
      have hne : Afun (j + 1) (lseq (j + 1)) ≠ ⊤ :=
        (lt_of_le_of_lt ih.2 ENNReal.ofReal_lt_top).ne
      exact ⟨hne, hone (j + 1) hne⟩
  have ha_rec : ∀ j : ℕ, (Afun (j + 1) (lseq (j + 1))).toReal ≤
      (1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) := fun j ↦ by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hind j).2
    have hnn : 0 ≤ (1 / 2) * ((Wseq j).toReal + (Afun j (lseq j)).toReal +
        τ * (1 / 2 : ℝ) ^ j) := by
      have : 0 ≤ (Wseq j).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ (Afun j (lseq j)).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ τ * (1 / 2 : ℝ) ^ j := by positivity
      linarith
    rwa [ENNReal.toReal_ofReal hnn] at h1
  have hl_sum : ∀ m : ℕ, lseq m =
      M * ((∑ j ∈ Finset.range m, (Wseq j).toReal) +
        (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) +
        (∑ j ∈ Finset.range m, τ * (1 / 2 : ℝ) ^ j)) := by
    intro m
    induction m with
    | zero => simp [lseq]
    | succ m ih =>
      change lseq m + M * ((Wseq m).toReal + (Afun m (lseq m)).toReal +
        τ * (1 / 2 : ℝ) ^ m) = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [ih]
  have hsum_A : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) + 2 * (Afun m (lseq m)).toReal ≤
        2 * (Afun 0 0).toReal + (∑ j ∈ Finset.range m, (Wseq j).toReal) +
        (∑ j ∈ Finset.range m, τ * (1 / 2 : ℝ) ^ j) := fun m ↦ by
    have htele : ∑ j ∈ Finset.range m, (Afun (j + 1) (lseq (j + 1))).toReal =
        (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) - (Afun 0 0).toReal +
          (Afun m (lseq m)).toReal := by
      induction m with
      | zero => simp [lseq]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    have hsum_step : ∑ j ∈ Finset.range m, (Afun (j + 1) (lseq (j + 1))).toReal ≤
        (1 / 2) * ((∑ j ∈ Finset.range m, (Wseq j).toReal) +
          (∑ j ∈ Finset.range m, (Afun j (lseq j)).toReal) +
          (∑ j ∈ Finset.range m, τ * (1 / 2 : ℝ) ^ j)) := by
      calc ∑ j ∈ Finset.range m, (Afun (j + 1) (lseq (j + 1))).toReal
          ≤ ∑ j ∈ Finset.range m, (1 / 2) * ((Wseq j).toReal +
              (Afun j (lseq j)).toReal + τ * (1 / 2 : ℝ) ^ j) :=
            Finset.sum_le_sum fun j _ ↦ ha_rec j
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have havg_K : (⨍⁻ x in Metric.ball x₀ r_min, ENNReal.ofReal (u₀ x) ^ s ∂volume) ^ (1 / s) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) * (lseq K + (Afun K (lseq K)).toReal)) := by
    have hpw : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r_min),
        ENNReal.ofReal (u₀ x) ^ s ≤
          ENNReal.ofReal ((2 : ℝ) ^ s) *
            (ENNReal.ofReal (lseq K) ^ s +
              ENNReal.ofReal (max ((u₀ x - lseq K) / 1) 0) ^ s) := by
      filter_upwards [ae_restrict_of_ae hu_nn] with x hux
      have hle_sum : u₀ x ≤ lseq K + max ((u₀ x - lseq K) / 1) 0 := by
        rw [div_one]; linarith [le_max_left (u₀ x - lseq K) 0]
      set a := lseq K
      set b := max ((u₀ x - lseq K) / 1) 0
      have ha : 0 ≤ a := hl_nn K
      have hb : 0 ≤ b := le_max_right _ _
      have hrpow : u₀ x ^ s ≤ (2 : ℝ) ^ s * (a ^ s + b ^ s) := by
        calc u₀ x ^ s ≤ (2 * max a b) ^ s :=
              Real.rpow_le_rpow hux (by linarith [le_max_left a b, le_max_right a b]) hs.le
          _ = (2 : ℝ) ^ s * max a b ^ s := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
          _ ≤ (2 : ℝ) ^ s * (a ^ s + b ^ s) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total a b with hab | hba
              · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha s]
              · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb s]
      rw [ENNReal.ofReal_rpow_of_nonneg hux hs.le, ENNReal.ofReal_rpow_of_nonneg ha hs.le,
        ENNReal.ofReal_rpow_of_nonneg hb hs.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hrpow
    have havg_le : ⨍⁻ x in Metric.ball x₀ r_min, ENNReal.ofReal (u₀ x) ^ s ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal (lseq K) ^ s + Afun K (lseq K) ^ s) := by
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
      calc (volume (Metric.ball x₀ r_min))⁻¹ *
            ∫⁻ x in Metric.ball x₀ r_min, ENNReal.ofReal (u₀ x) ^ s ∂volume
          ≤ (volume (Metric.ball x₀ r_min))⁻¹ *
              ∫⁻ x in Metric.ball x₀ r_min,
                ENNReal.ofReal ((2 : ℝ) ^ s) *
                  (ENNReal.ofReal (lseq K) ^ s +
                    ENNReal.ofReal (max ((u₀ x - lseq K) / 1) 0) ^ s) ∂volume :=
            mul_le_mul' le_rfl (lintegral_mono_ae hpw)
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
              ((volume (Metric.ball x₀ r_min))⁻¹ *
                ∫⁻ x in Metric.ball x₀ r_min,
                  (ENNReal.ofReal (lseq K) ^ s +
                    ENNReal.ofReal (max ((u₀ x - lseq K) / 1) 0) ^ s) ∂volume) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal (lseq K) ^ s + Afun K (lseq K) ^ s) := by
            congr 1
            rw [lintegral_add_left measurable_const, setLIntegral_const,
              mul_add, mul_left_comm, ENNReal.inv_mul_cancel (measure_ball_pos volume x₀ hr_min).ne'
                measure_ball_lt_top.ne, mul_one]
            dsimp only [Afun]
            rw [hrseq_K, ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one,
              setLAverage_eq, ENNReal.div_eq_inv_mul]
    have hrp := ENNReal.rpow_le_rpow havg_le (one_div_nonneg.mpr hs.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs.le),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul zero_le_two,
      mul_one_div_cancel hs.ne', Real.rpow_one] at hrp
    have hsum_le : ENNReal.ofReal (lseq K) ^ s + Afun K (lseq K) ^ s ≤
        ENNReal.ofReal (2 * (lseq K + (Afun K (lseq K)).toReal) ^ s) := by
      have hAK_eq : Afun K (lseq K) = ENNReal.ofReal (Afun K (lseq K)).toReal :=
        (ENNReal.ofReal_toReal (hind K).1).symm
      conv_lhs => rw [hAK_eq]
      rw [ENNReal.ofReal_rpow_of_nonneg (hl_nn K) hs.le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le,
        ← ENNReal.ofReal_add (Real.rpow_nonneg (hl_nn K) s)
          (Real.rpow_nonneg ENNReal.toReal_nonneg s)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha1 : lseq K ^ s ≤ (lseq K + (Afun K (lseq K)).toReal) ^ s :=
        Real.rpow_le_rpow (hl_nn K)
          (by linarith [ENNReal.toReal_nonneg (a := Afun K (lseq K))]) hs.le
      have ha2 : (Afun K (lseq K)).toReal ^ s ≤ (lseq K + (Afun K (lseq K)).toReal) ^ s :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (by linarith [hl_nn K]) hs.le
      linarith
    have hrp2 := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hs.le)
    have hsum_nn : 0 ≤ lseq K + (Afun K (lseq K)).toReal :=
      add_nonneg (hl_nn K) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg zero_le_two (Real.rpow_nonneg hsum_nn s)) (one_div_nonneg.mpr hs.le),
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hsum_nn s),
      ← Real.rpow_mul hsum_nn,
      mul_one_div_cancel hs.ne', Real.rpow_one] at hrp2
    refine hrp.trans ((mul_le_mul' le_rfl hrp2).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hA0_tr : (Afun 0 0).toReal ≤ A0_bound := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA0_le
    rwa [ENNReal.toReal_ofReal hA0_bound_nn] at h1
  have hτ_sum : ∑ j ∈ Finset.range K, τ * (1 / 2 : ℝ) ^ j ≤ 2 * τ := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_half_pow_le_two K) hτ.le).trans_eq (mul_comm _ _)
  have hW_nn : 0 ≤ ∑ j ∈ Finset.range K, (Wseq j).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hA_K_nn : 0 ≤ (Afun K (lseq K)).toReal := ENNReal.toReal_nonneg
  have hA0_nn : 0 ≤ (Afun 0 0).toReal := ENNReal.toReal_nonneg
  have hbound_K : lseq K + (Afun K (lseq K)).toReal ≤
      (2 * M + 1) * ((∑ j ∈ Finset.range K, (Wseq j).toReal) + (Afun 0 0).toReal + 2 * τ) := by
    have h1 := hl_sum K
    have h2 := hsum_A K
    nlinarith
  dsimp only [wolffStepM, σ₁, rem, δ, s] at *
  refine havg_K.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (hbound_K.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (by positivity)
  linarith [hsum_W, hA0_tr]

private lemma exists_km_step_rpow_outside [NeZero N] {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    ∃ C_KM : ℝ, 0 < C_KM ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {f u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSol p Ω A f u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ},
            0 < r → 0 ≤ l → 0 < d →
            Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ f x) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ (r / 2),
              ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ kmExpS N p ∂volume) ^
                ((p - 1 - kmDelta N p) / kmExpS N p) ≤
              ENNReal.ofReal C_KM *
                (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
                  r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
                  (⨍⁻ x in Metric.ball x₀ r,
                    ENNReal.ofReal (max ((u x - l) / d) 0) ^ kmExpS N p ∂volume)) := by
  obtain ⟨C_KM, hCKM, hstep⟩ := exists_km_quasilinear_step_const (N := N) hp1 hpN hC1 hC2
  have hs : 0 < kmExpS N p := kmExpS_pos hp1 hpN.le
  refine ⟨C_KM, hCKM, fun {Ω A} hAc hAp {f u} hsol {x₀ r l d} hr hl hd hcb hf hu ↦ ?_⟩
  have h := hstep hAc hAp hsol hr hl hd hcb hf hu
  have hcongr :
      (⨍⁻ x in Metric.ball x₀ r,
        ENNReal.ofReal (max ((u x - l) / d) 0 ^ kmExpS N p) ∂volume) =
      (⨍⁻ x in Metric.ball x₀ r,
        ENNReal.ofReal (max ((u x - l) / d) 0) ^ kmExpS N p ∂volume) := by
    rw [setLAverage_eq, setLAverage_eq]
    refine congrArg (· / volume (Metric.ball x₀ r)) (lintegral_congr fun x ↦ ?_)
    exact (ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hs.le).symm
  rwa [hcongr] at h

private lemma wolffUpper_limit_K_tau {s C_W M U_norm volU pstar_real r_min W_real : ℝ}
    (hvolU : 0 < volU) (hpstar_pos : 0 < pstar_real) (hr_min : 0 < r_min)
    {N : ℕ} [NeZero N] {L : ℝ≥0∞}
    (hK : ∀ (K : ℕ) {τ : ℝ}, 0 < τ →
      L ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) *
        ((2 * M + 1) * (C_W * W_real +
          U_norm / (volU ^ (1 / pstar_real) *
            ((2 : ℝ) ^ K * r_min) ^ ((N : ℝ) / pstar_real)) + 2 * τ)))) :
    L ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) * ((2 * M + 1) * C_W) * W_real) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have htau_bound : ∀ {τ : ℝ}, 0 < τ →
      L ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) *
        ((2 * M + 1) * (C_W * W_real + 2 * τ))) := by
    intro τ hτ
    have hK_lim' : Tendsto (fun K : ℕ ↦
        ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) * ((2 * M + 1) * (C_W * W_real +
          U_norm / (volU ^ (1 / pstar_real) *
            ((2 : ℝ) ^ K * r_min) ^ ((N : ℝ) / pstar_real)) + 2 * τ))))
        atTop (𝓝 (ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) *
          ((2 * M + 1) * (C_W * W_real + 0 + 2 * τ))))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul
          ((tendsto_const_nhds.add ?_).add tendsto_const_nhds)))
      have hpow : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ K) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      have hmul_r : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ K * r_min) atTop atTop :=
        hpow.atTop_mul_const hr_min
      have hrpow_top : Tendsto (fun K : ℕ ↦
          ((2 : ℝ) ^ K * r_min) ^ ((N : ℝ) / pstar_real)) atTop atTop :=
        (tendsto_rpow_atTop (by positivity)).comp hmul_r
      have hdenom_top : Tendsto (fun K : ℕ ↦
          volU ^ (1 / pstar_real) * ((2 : ℝ) ^ K * r_min) ^ ((N : ℝ) / pstar_real))
          atTop atTop :=
        hrpow_top.const_mul_atTop (by positivity)
      exact tendsto_const_nhds.div_atTop hdenom_top
    have hlim := le_of_tendsto_of_tendsto' tendsto_const_nhds hK_lim' (fun K ↦ hK K hτ)
    simpa only [add_zero] using hlim
  have ht : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) *
        ((2 * M + 1) * (C_W * W_real + 2 * ((k : ℝ) + 1)⁻¹))))
      atTop (𝓝 (ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / s) * ((2 * M + 1) * C_W) * W_real))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlin : Tendsto (fun k : ℕ ↦ 2 * (2 : ℝ) ^ (1 / s) *
        ((2 * M + 1) * (C_W * W_real + 2 * ((k : ℝ) + 1)⁻¹))) atTop
        (𝓝 (2 * (2 : ℝ) ^ (1 / s) * ((2 * M + 1) * (C_W * W_real + 2 * 0)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)))
    simpa only [mul_zero, add_zero, mul_assoc] using hlin
  exact ge_of_tendsto ht (Eventually.of_forall fun k ↦ htau_bound (by positivity))

private lemma wolffUpper_ballAvg_le [NeZero N] {p C₁ C₂ C_KM : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hCKM : 0 < C_KM)
    (hstep :
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {f u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSol p Ω A f u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r l d : ℝ},
            0 < r → 0 ≤ l → 0 < d →
            Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ f x) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ r), 0 ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ (r / 2),
              ENNReal.ofReal (max ((u x - (l + d)) / d) 0) ^ kmExpS N p ∂volume) ^
                ((p - 1 - kmDelta N p) / kmExpS N p) ≤
              ENNReal.ofReal C_KM *
                (ENNReal.ofReal ((∫ x in Metric.ball x₀ r, f x ∂volume) *
                  r ^ (p - (N : ℝ)) / d ^ (p - 1)) +
                  (⨍⁻ x in Metric.ball x₀ r,
                    ENNReal.ofReal (max ((u x - l) / d) 0) ^ kmExpS N p ∂volume)))
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hexp : (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p)))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p))
    (hsol : IsWeakQuasilinearSol p ⊤ A f (TauCeti.D1p0.sobolevEmbeddingL hexp u))
    (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ (TauCeti.D1p0.sobolevEmbeddingL hexp u : _ → ℝ) x)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r_min : ℝ} (hr_min : 0 < r_min) :
    (⨍⁻ x in Metric.ball x₀ r_min,
      ENNReal.ofReal ((TauCeti.D1p0.sobolevEmbeddingL hexp u : _ → ℝ) x) ^ kmExpS N p ∂volume) ^
        (1 / kmExpS N p) ≤
      ENNReal.ofReal (wolffUpperConst N p C_KM) *
        ∫⁻ t in Ioi (0 : ℝ),
          TauCeti.wolffIntegrand
            (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) 1 p (N : ℝ) x₀ t ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hs : 0 < kmExpS N p := kmExpS_pos hp1 hpN.le
  have hM_pos : 0 < wolffStepM N p C_KM := zero_lt_one.trans_le (le_max_left _ _)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hKup : 0 < wolffUpperConst N p C_KM := by dsimp only [wolffUpperConst]; positivity
  set pstar_real : ℝ := (N : ℝ) * p / ((N : ℝ) - p)
  have hpstar_pos : 0 < pstar_real := by dsimp only [pstar_real]; positivity
  have hs_lt_pstar : kmExpS N p < pstar_real := by
    have h1 := kmExpS_lt_kmExpQ hp1 hpN.le
    have h2 : kmExpQ N p ≤ pstar_real := by
      have hκ_le : sobolevGain N p ≤ (N : ℝ) / ((N : ℝ) - p) := by
        rw [TauCeti.PDE.sobolevGain_def]
        have h2Np : 0 < 2 * (N : ℝ) - p := by linarith
        rw [div_le_div_iff₀ h2Np hNp]
        nlinarith
      have hle : p - 1 - kmDelta N p ≤ p := by linarith [kmDelta_pos hp1 hpN.le]
      dsimp only [pstar_real]
      change sobolevGain N p * (p - 1 - kmDelta N p) ≤ (N : ℝ) * p / ((N : ℝ) - p)
      calc sobolevGain N p * (p - 1 - kmDelta N p)
          ≤ ((N : ℝ) / ((N : ℝ) - p)) * p :=
            mul_le_mul hκ_le hle (sub_one_sub_kmDelta_pos hp1 hpN.le).le (by positivity)
        _ = (N : ℝ) * p / ((N : ℝ) - p) := by ring
    exact h1.trans_le h2
  set volU : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hvolU : 0 < volU :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set u₀ : EuclideanSpace ℝ (Fin N) → ℝ := ↑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  rcases hsol with ⟨gu, hgu, hf_loc, heq⟩
  have hsol' : IsWeakQuasilinearSol p ⊤ A f u₀ := ⟨gu, hgu, hf_loc, heq⟩
  set ν : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hf_loc' : LocallyIntegrable f volume :=
    locallyIntegrableOn_univ.mp (by simpa [Opens.coe_top] using hf_loc)
  have hν_ball : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ}, 0 < r →
      ν (Metric.ball x₀ r) = ENNReal.ofReal (∫ y in Metric.ball x₀ r, f y ∂volume) := by
    intro x₀ r hr
    have hf_int : IntegrableOn f (Metric.ball x₀ r) volume :=
      (hf_loc'.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set
        Metric.ball_subset_closedBall
    rw [withDensity_apply _ measurableSet_ball,
      ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_ae hf_nn)]
  have hν_fin : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ}, 0 < r → ν (Metric.ball x₀ r) ≠ ⊤ :=
    fun x₀ {r} hr ↦ by rw [hν_ball x₀ hr]; exact ENNReal.ofReal_ne_top
  set W_tot : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), TauCeti.wolffIntegrand ν 1 p (N : ℝ) x₀ t ∂volume
  by_cases hW_top : W_tot = ⊤
  · rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hKup).ne']; exact le_top
  have hW_tot_ne_top : W_tot ≠ ⊤ := hW_top
  set U_norm : ℝ := (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u)
    (ENNReal.ofReal pstar_real) volume).toReal
  have hlim := wolffUpper_limit_K_tau hvolU hpstar_pos hr_min
    (C_W := (Real.log (3 / 2))⁻¹ * (3 / 2 : ℝ) ^ (((N : ℝ) - p) / (p - 1)))
    (M := wolffStepM N p C_KM) (U_norm := U_norm) (W_real := W_tot.toReal) fun K τ hτ ↦ by
      set r₀ : ℝ := (2 : ℝ) ^ K * r_min
      have hr₀ : 0 < r₀ := by positivity
      exact wolffUpper_km_induction hp1 hpN hCKM hstep hAc hAp hsol' hf_loc' hf_nn hu_nn
        x₀ hr_min K hτ (by positivity)
        (wolffUpper_dyadic_wolff_sum hp1 hpN hν_fin x₀ hr₀ le_rfl hW_tot_ne_top K)
        (wolffUpper_init_ballAvg_le hp1 hpN hs hs_lt_pstar.le hexp u hu_nn x₀ hr₀)
  refine hlim.trans_eq ?_
  dsimp only [wolffUpperConst]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hW_tot_ne_top]
  congr 2; ring

private lemma wolffUpper_lebesgue_point {s C_0 : ℝ}
    (hs : 0 < s) (hC0 : 0 < C_0)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_loc : LocallyIntegrable u₀ volume)
    {W_tot : ℝ≥0∞} {x₀ : EuclideanSpace ℝ (Fin N)}
    (havg_le : ∀ (r_min : ℝ), 0 < r_min →
      (⨍⁻ x in Metric.ball x₀ r_min, ENNReal.ofReal (u₀ x) ^ s ∂volume) ^ (1 / s) ≤
        ENNReal.ofReal C_0 * W_tot)
    (hx₀ : ∀ {ι : Type} {l : Filter ι} (w : ι → EuclideanSpace ℝ (Fin N)) (δ : ι → ℝ),
      Tendsto δ l (𝓝[>] 0) →
        (∀ᶠ j in l, x₀ ∈ Metric.closedBall (w j) (1 * δ j)) →
          Tendsto (fun j ↦ ⨍ y in Metric.closedBall (w j) (δ j), ‖u₀ y - u₀ x₀‖ ∂volume) l (𝓝 0))
    (hux₀ : 0 ≤ u₀ x₀) :
    ENNReal.ofReal (u₀ x₀) ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / s) * C_0) * W_tot := by
  by_cases hW_top : W_tot = ⊤
  · rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hW_ne_top : W_tot ≠ ⊤ := hW_top
  rcases eq_or_lt_of_le hux₀ with hu0 | hupos
  · rw [← hu0]; simp
  have hdiff_tendsto : Tendsto (fun k : ℕ ↦
      ⨍ y in Metric.ball x₀ (((k : ℝ) + 1)⁻¹), ‖u₀ y - u₀ x₀‖ ∂volume) atTop (𝓝 0) := by
    let δseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hδ_pos : ∀ k : ℕ, 0 < δseq k := fun _ ↦ by positivity
    have hδ_lim : Tendsto δseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall hδ_pos)
    have hcb_lim := hx₀ (fun _ ↦ x₀) δseq hδ_lim
      (Eventually.of_forall fun k ↦ by simp [Metric.mem_closedBall, (hδ_pos k).le])
    have havg_nn : ∀ k : ℕ, 0 ≤ ⨍ y in Metric.ball x₀ (δseq k), ‖u₀ y - u₀ x₀‖ ∂volume := fun k ↦ by
      rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
      exact div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) ENNReal.toReal_nonneg
    refine squeeze_zero havg_nn (fun k ↦ ?_)
      (by simpa only [mul_zero] using hcb_lim.const_mul ((2 : ℝ) ^ N))
    have hvol_le : volume (Metric.closedBall x₀ (δseq k)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball x₀ (δseq k)) := by
      calc volume (Metric.closedBall x₀ (δseq k))
          ≤ volume (Metric.ball x₀ (2 * δseq k)) :=
            measure_mono (Metric.closedBall_subset_ball (by linarith [hδ_pos k]))
        _ = ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball x₀ (δseq k)) := by
            rw [volume_ball_eq_ofReal_pow x₀ (by positivity),
              volume_ball_eq_ofReal_pow x₀ (hδ_pos k),
              mul_pow 2 (δseq k) N, ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hvol_tr_le : (volume (Metric.closedBall x₀ (δseq k))).toReal ≤
        (2 : ℝ) ^ N * (volume (Metric.ball x₀ (δseq k))).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hvol_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    rw [setAverage_eq, setAverage_eq, Measure.real, Measure.real, smul_eq_mul, smul_eq_mul]
    have hpos_b : 0 < (volume (Metric.ball x₀ (δseq k))).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ (hδ_pos k)).ne' measure_ball_lt_top.ne
    have hpos_cb : 0 < (volume (Metric.closedBall x₀ (δseq k))).toReal :=
      lt_of_lt_of_le hpos_b (ENNReal.toReal_mono measure_closedBall_lt_top.ne
        (measure_mono Metric.ball_subset_closedBall))
    have hint_le : ∫ y in Metric.ball x₀ (δseq k), ‖u₀ y - u₀ x₀‖ ∂volume ≤
        ∫ y in Metric.closedBall x₀ (δseq k), ‖u₀ y - u₀ x₀‖ ∂volume :=
      setIntegral_mono_set ((hu₀_loc.sub (locallyIntegrable_const (u₀ x₀))).integrableOn_isCompact
        (isCompact_closedBall x₀ (δseq k))).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) Metric.ball_subset_closedBall.eventuallySubset
    calc (volume (Metric.ball x₀ (δseq k))).toReal⁻¹ *
            ∫ y in Metric.ball x₀ (δseq k), ‖u₀ y - u₀ x₀‖ ∂volume
        ≤ ((2 : ℝ) ^ N * (volume (Metric.closedBall x₀ (δseq k))).toReal⁻¹) *
            ∫ y in Metric.closedBall x₀ (δseq k), ‖u₀ y - u₀ x₀‖ ∂volume := by
          refine mul_le_mul ?_ hint_le (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
          rw [← div_eq_mul_inv, le_div_iff₀ hpos_cb, inv_mul_le_iff₀ hpos_b]
          linarith
      _ = _ := by ring
  have heps_bd : ∀ {ε : ℝ}, 0 < ε → ε < u₀ x₀ →
      u₀ x₀ - ε ≤ ((2 : ℝ) ^ (1 / s) * C_0) * W_tot.toReal := by
    intro ε hε hε_lt
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hdiff_tendsto) (ε / 2) (by positivity)
    specialize hk k le_rfl
    set rk : ℝ := ((k : ℝ) + 1)⁻¹
    have hrk : 0 < rk := by positivity
    have hk_avg : ⨍ y in Metric.ball x₀ rk, ‖u₀ y - u₀ x₀‖ ∂volume < ε / 2 := by
      have hnn : 0 ≤ ⨍ y in Metric.ball x₀ rk, ‖u₀ y - u₀ x₀‖ ∂volume := by
        rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
        exact div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) ENNReal.toReal_nonneg
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
    set E_bad : Set (EuclideanSpace ℝ (Fin N)) :=
      {y | ENNReal.ofReal ε ≤ ‖u₀ y - u₀ x₀‖ₑ}
    have hbad_le : (volume.restrict (Metric.ball x₀ rk)) E_bad ≤
        ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk) := by
      have hint_diff : IntegrableOn (fun y ↦ ‖u₀ y - u₀ x₀‖) (Metric.ball x₀ rk) volume :=
        IntegrableOn.mono_set
          (((hu₀_loc.sub (locallyIntegrable_const (u₀ x₀))).integrableOn_isCompact
            (isCompact_closedBall x₀ rk)).norm)
          Metric.ball_subset_closedBall
      have hmarkov : ENNReal.ofReal ε * (volume.restrict (Metric.ball x₀ rk)) E_bad ≤
          ∫⁻ y in Metric.ball x₀ rk, ‖u₀ y - u₀ x₀‖ₑ ∂volume :=
        mul_meas_ge_le_lintegral₀
          ((hu₀_loc.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.restrict)
          (ENNReal.ofReal ε)
      have hl_eq : ∫⁻ y in Metric.ball x₀ rk, ‖u₀ y - u₀ x₀‖ₑ ∂volume =
          ENNReal.ofReal (∫ y in Metric.ball x₀ rk, ‖u₀ y - u₀ x₀‖ ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_diff
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        refine lintegral_congr fun y ↦ ?_
        exact (ofReal_norm (u₀ y - u₀ x₀)).symm
      rw [hl_eq] at hmarkov
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
      have hvol_pos : 0 < (volume (Metric.ball x₀ rk)).toReal :=
        ENNReal.toReal_pos (measure_ball_pos volume x₀ hrk).ne' measure_ball_lt_top.ne
      rw [setAverage_eq, Measure.real, smul_eq_mul, inv_mul_lt_iff₀ hvol_pos] at hk_avg
      have hvol_bad : ((volume.restrict (Metric.ball x₀ rk)) E_bad).toReal ≤
          (1 / 2) * (volume (Metric.ball x₀ rk)).toReal := by nlinarith
      have hE_fin : (volume.restrict (Metric.ball x₀ rk)) E_bad ≠ ⊤ :=
        ((measure_mono (subset_univ _)).trans_lt (by simpa using measure_ball_lt_top)).ne
      rw [← ENNReal.ofReal_toReal hE_fin,
        ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := x₀) (r := rk)).ne,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hvol_bad
    set E_good : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ rk \ E_bad
    have hgood_ge : ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk) ≤ volume E_good := by
      have hbad_eq : (volume.restrict (Metric.ball x₀ rk)) E_bad =
          volume (Metric.ball x₀ rk ∩ E_bad) := by
        rw [Measure.restrict_apply' measurableSet_ball, Set.inter_comm]
      have hunion : volume (Metric.ball x₀ rk) ≤
          volume E_good + (volume.restrict (Metric.ball x₀ rk)) E_bad := by
        rw [hbad_eq]
        calc volume (Metric.ball x₀ rk)
            ≤ volume (E_good ∪ (Metric.ball x₀ rk ∩ E_bad)) := measure_mono fun y hy ↦ by
              by_cases h : y ∈ E_bad <;> simp [E_good, hy]
          _ ≤ volume E_good + volume (Metric.ball x₀ rk ∩ E_bad) := measure_union_le _ _
      have h1 : ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk) +
            ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk) =
          volume (Metric.ball x₀ rk) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num
      have hE_fin : (volume.restrict (Metric.ball x₀ rk)) E_bad ≠ ⊤ :=
        ((measure_mono (subset_univ _)).trans_lt (by simpa using measure_ball_lt_top)).ne
      refine ENNReal.le_of_add_le_add_right hE_fin ?_
      calc ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk) +
              (volume.restrict (Metric.ball x₀ rk)) E_bad
          ≤ ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk) +
              ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk) :=
            add_le_add le_rfl hbad_le
        _ = volume (Metric.ball x₀ rk) := h1
        _ ≤ volume E_good + (volume.restrict (Metric.ball x₀ rk)) E_bad := hunion
    have hE_good_nm : NullMeasurableSet E_good volume :=
      measurableSet_ball.nullMeasurableSet.diff
        ((hu₀_loc.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.nullMeasurable
          measurableSet_Ici)
    have havg_ge : ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / s) * (u₀ x₀ - ε)) ≤
        (⨍⁻ y in Metric.ball x₀ rk, ENNReal.ofReal (u₀ y) ^ s ∂volume) ^ (1 / s) := by
      have hint_ge : ENNReal.ofReal (u₀ x₀ - ε) ^ s *
            (ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk)) ≤
          ∫⁻ y in Metric.ball x₀ rk, ENNReal.ofReal (u₀ y) ^ s ∂volume := by
        calc ENNReal.ofReal (u₀ x₀ - ε) ^ s *
              (ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk))
            ≤ ENNReal.ofReal (u₀ x₀ - ε) ^ s * volume E_good :=
              mul_le_mul' le_rfl hgood_ge
          _ = ∫⁻ _ in E_good, ENNReal.ofReal (u₀ x₀ - ε) ^ s ∂volume :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ y in E_good, ENNReal.ofReal (u₀ y) ^ s ∂volume := by
              refine lintegral_mono_ae ((ae_restrict_mem₀ hE_good_nm).mono fun y hy ↦ ?_)
              have hnot_bad : ¬ ENNReal.ofReal ε ≤ ‖u₀ y - u₀ x₀‖ₑ := hy.2
              rw [not_le, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε,
                Real.norm_eq_abs, abs_sub_lt_iff] at hnot_bad
              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hs.le
          _ ≤ ∫⁻ y in Metric.ball x₀ rk, ENNReal.ofReal (u₀ y) ^ s ∂volume :=
              lintegral_mono_set Set.sdiff_subset
      have hdiv_ge : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (u₀ x₀ - ε) ^ s ≤
          ⨍⁻ y in Metric.ball x₀ rk, ENNReal.ofReal (u₀ y) ^ s ∂volume := by
        rw [setLAverage_eq,
          ENNReal.le_div_iff_mul_le (Or.inl (measure_ball_pos volume x₀ hrk).ne')
            (Or.inl measure_ball_lt_top.ne)]
        calc (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (u₀ x₀ - ε) ^ s) *
              volume (Metric.ball x₀ rk)
            = ENNReal.ofReal (u₀ x₀ - ε) ^ s *
                (ENNReal.ofReal (1 / 2) * volume (Metric.ball x₀ rk)) := by ring
          _ ≤ _ := hint_ge
      have hrp := ENNReal.rpow_le_rpow hdiv_ge (one_div_nonneg.mpr hs.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs.le),
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one,
        ← ENNReal.ofReal_mul (by positivity)] at hrp
      exact hrp
    have hcomb := havg_ge.trans (havg_le rk hrk)
    rw [← ENNReal.ofReal_toReal hW_ne_top, ← ENNReal.ofReal_mul hC0.le] at hcomb
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htr
    have h2s : (2 : ℝ) ^ (1 / s) * ((1 / 2 : ℝ) ^ (1 / s) * (u₀ x₀ - ε)) = u₀ x₀ - ε := by
      rw [← mul_assoc, ← Real.mul_rpow zero_le_two (by positivity)]
      norm_num
    calc u₀ x₀ - ε
        = (2 : ℝ) ^ (1 / s) * ((1 / 2 : ℝ) ^ (1 / s) * (u₀ x₀ - ε)) := h2s.symm
      _ ≤ (2 : ℝ) ^ (1 / s) * (C_0 * W_tot.toReal) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = ((2 : ℝ) ^ (1 / s) * C_0) * W_tot.toReal := by ring
  have hu_le_W : u₀ x₀ ≤ ((2 : ℝ) ^ (1 / s) * C_0) * W_tot.toReal := by
    by_contra hgt
    have hdiff : 0 < u₀ x₀ - ((2 : ℝ) ^ (1 / s) * C_0) * W_tot.toReal :=
      sub_pos.mpr (not_le.mp hgt)
    set ε : ℝ := min (u₀ x₀ / 2) ((u₀ x₀ - ((2 : ℝ) ^ (1 / s) * C_0) * W_tot.toReal) / 2)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_lt : ε < u₀ x₀ := (min_le_left _ _).trans_lt (by linarith)
    have hb := heps_bd hε hε_lt
    have hε_le2 : ε ≤ (u₀ x₀ - ((2 : ℝ) ^ (1 / s) * C_0) * W_tot.toReal) / 2 := min_le_right _ _
    linarith
  rw [← ENNReal.ofReal_toReal hW_ne_top, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hu_le_W

/-- **Global pointwise upper Wolff potential estimate in $D^{1,p}_0(\mathbb{R}^N)$**: for
`N ≥ 1`, `1 < p < N`, and a Carathéodory `p`-structure operator `A`, there exists
`K_up(N, p, C₁, C₂) > 0` such that every nonnegative weak solution `u ∈ D^{1,p}_0(ℝ^N)` of
`-div A(x, u, ∇u) = f` with `f ≥ 0` a.e. satisfies
`u(x₀) ≤ K_up * W_{1, p, N}^{f dx, ∞}(x₀)` for a.e. `x₀ ∈ ℝ^N`. -/
theorem exists_wolffUpper_d1p0_const [NeZero N] {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    ∃ K_up : ℝ, 0 < K_up ∧
      let pstar : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - p))
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        (hexp : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ =
          (ENNReal.ofReal p)⁻¹)
        {A : EuclideanSpace ℝ (Fin N) → ℝ →
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ}
          (u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p)),
          let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := TauCeti.D1p0.sobolevEmbeddingL hexp u
          IsWeakQuasilinearSol p ⊤ A f u₀ →
          (∀ᵐ x ∂volume, 0 ≤ f x) →
          (∀ᵐ x ∂volume, 0 ≤ u₀ x) →
          ∀ᵐ x₀ ∂volume,
            ENNReal.ofReal (u₀ x₀) ≤
              ENNReal.ofReal K_up *
                ∫⁻ t in Ioi (0 : ℝ),
                  TauCeti.wolffIntegrand
                    (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) 1 p (N : ℝ) x₀ t
                    ∂volume := by
  obtain ⟨C_KM, hCKM, hstep⟩ := exists_km_step_rpow_outside (N := N) hp1 hpN hC1 hC2
  have hs : 0 < kmExpS N p := kmExpS_pos hp1 hpN.le
  have hM_pos : 0 < wolffStepM N p C_KM := zero_lt_one.trans_le (le_max_left _ _)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hC0 : 0 < wolffUpperConst N p C_KM := by dsimp only [wolffUpperConst]; positivity
  refine ⟨(2 : ℝ) ^ (1 / kmExpS N p) * wolffUpperConst N p C_KM, by positivity, ?_⟩
  dsimp only
  intro _ hexp A hAc hAp f u hsol hf_nn hu_nn
  set u₀ : EuclideanSpace ℝ (Fin N) → ℝ := ↑(TauCeti.D1p0.sobolevEmbeddingL hexp u)
  rcases hsol with ⟨gu, hgu, hf_loc, heq⟩
  have hsol' : IsWeakQuasilinearSol p ⊤ A f u₀ := ⟨gu, hgu, hf_loc, heq⟩
  have havg_le :=
    wolffUpper_ballAvg_le hp1 hpN hCKM hstep hexp hAc hAp u hsol' hf_nn hu_nn
  have hu₀_loc : LocallyIntegrable u₀ volume := fun x ↦ by
    have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
      ⟨by simpa using measure_ball_lt_top⟩
    exact ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      (hgu.memLp_ball (subset_univ _ : Metric.closedBall x 1 ⊆ _)).1.integrable
        (ENNReal.one_le_ofReal.mpr hp1.le)⟩
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hu₀_loc 1
  filter_upwards [hleb, hu_nn] with x₀ hx₀ hux₀
  exact wolffUpper_lebesgue_point hs hC0 hu₀_loc
    (fun _ hr_min ↦ havg_le x₀ hr_min) hx₀ hux₀

end GlobalWolffUpper

end PDE
