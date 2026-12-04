module

public import PaperLib.Statistics.GoodnessOfFit.CompositePearson
public import PaperLib.Statistics.GoodnessOfFit.PearsonChiSquared
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Chernoff–Lehmann Counterexample for Ungrouped MLE Pearson Statistics

Counterexample of Chernoff and Lehmann (1954) showing that substituting the ungrouped sample-mean
MLE $\hat{\mu}_m = \bar{X}_m$ into `Statistics.pearsonChiSquaredStat` for a $3$-cell Gaussian
location model yields a weighted $\chi^2$ mixture $Z_1^2 + \lambda_2 Z_2^2$ with
$\lambda_2 \in (0, 1)$ rather than `chiSquaredMeasure 1`, together with an active grouped-MLE
$\chi^2_1$ witness, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
corresponding:

1. `\label{thm:chernoff_lehmann_counterexample}`:
   `Statistics.not_tendstoInDistribution_pearsonChiSquaredStat_ungroupedMLE`.
2. `\label{thm:grouped_mle_witness}`:
   `Statistics.exists_groupedMLE_pearsonChiSquared_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Statistics

/-! ### Chernoff–Lehmann (1954) Ungrouped-MLE Counterexample and Active Witness -/

section ChernoffLehmannCounterexample

private lemma ncard_filter_eq_sum_ite {Ω : Type*} (X : ℕ → Ω → ℝ) (C : Set ℝ)
    [DecidablePred (· ∈ C)] (m : ℕ) (ω : Ω) :
    (({k : Fin m | X k ω ∈ C} : Set (Fin m)).ncard : ℝ) =
      ∑ k ∈ Finset.range m, if X k ω ∈ C then (1 : ℝ) else 0 := by
  rw [show ({k : Fin m | X k ω ∈ C} : Set (Fin m)) =
      ↑((Finset.univ : Finset (Fin m)).filter fun k ↦ X k.val ω ∈ C) by ext k; simp,
    Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  simpa using (Fin.sum_univ_eq_sum_range (fun k ↦ if X k ω ∈ C then (1 : ℝ) else 0) m)

private lemma aemeasurable_ncard_cell {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) {C : Set ℝ} (hC : MeasurableSet C) (m : ℕ) :
    AEMeasurable (fun ω ↦ ({k : Fin m | X k ω ∈ C} : Set (Fin m)).ncard) P := by
  classical
  refine (Finset.aemeasurable_fun_sum (Finset.range m) fun k _ ↦
    ((measurable_const : Measurable fun _ : ℝ ↦ (1 : ℕ)).indicator hC).comp_aemeasurable
      (hX k)).congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, Set.indicator_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if X k ω ∈ C then (1 : ℕ) else 0) m,
    ← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1; ext k; simp

private lemma chernoffLehmann_tail_gt_two_phi_sq :
    let α : ℝ := cdf (gaussianReal 0 1) (-1 / 4)
    let φ : ℝ := gaussianPDFReal 0 1 (1 / 4)
    0 < α ∧ 2 * α < 1 ∧ 0 < φ ∧ 2 * φ ^ 2 < α := by
  intro α φ
  have hα_pos : 0 < α := cdf_gaussianReal_pos 0 one_ne_zero (-1 / 4)
  have h2α_lt : 2 * α < 1 := by
    have hlt := strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num : (-1 / 4 : ℝ) < 0)
    change α < cdf (gaussianReal 0 1) 0 at hlt
    rw [cdf_gaussianReal_self 0 one_ne_zero] at hlt
    norm_num at hlt
    linarith
  have hφ_pos : 0 < φ := by dsimp only [φ]; rw [gaussianPDFReal_zero_one]; positivity
  refine ⟨hα_pos, h2α_lt, hφ_pos, ?_⟩
  let lb : ℝ → ℝ := fun t ↦ (√(2 * π))⁻¹ * exp (-1 / 2) * (3 / 2 - t ^ 2 / 2)
  have hpt (t : ℝ) : lb t ≤ gaussianPDFReal 0 1 t := by
    dsimp only [lb]; rw [gaussianPDFReal_zero_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc exp (-1 / 2) * (3 / 2 - t ^ 2 / 2) ≤ exp (-1 / 2) * exp ((1 - t ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((1 - t ^ 2) / 2)])
            (Real.exp_pos _).le
      _ = exp (-(t ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hint_lb : ∫ t in (1 / 4 : ℝ)..(3 / 2), lb t =
      (505 / 384 : ℝ) * (√(2 * π))⁻¹ * exp (-1 / 2) := by
    let F : ℝ → ℝ := fun t ↦ (√(2 * π))⁻¹ * exp (-1 / 2) * (3 / 2 * t - t ^ 3 / 6)
    have hF (t : ℝ) (_ : t ∈ uIcc (1 / 4 : ℝ) (3 / 2)) : HasDerivAt F (lb t) t := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y - y ^ 3 / 6) (3 / 2 - t ^ 2 / 2) t := by
        have ha : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * y) (3 / 2) t := by
          simpa using (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
        have hb : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (t ^ 2 / 2) t :=
          (((hasDerivAt_id t).pow 3).div_const 6).congr_deriv
            (by simp only [id_eq]; norm_num; ring)
        exact ha.sub hb
      exact h1.const_mul ((√(2 * π))⁻¹ * exp (-1 / 2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous lb).intervalIntegrable _ _)]
    dsimp only [F]; ring
  have hα_lb : (505 / 384 : ℝ) * (√(2 * π))⁻¹ * exp (-1 / 2) ≤ α := by
    have hα_eq : α = ∫ t in Ioi (1 / 4 : ℝ), gaussianPDFReal 0 1 t := by
      have hi := (TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero
        (1 / 4)).symm
      norm_num at hi
      simpa [α, show (-1 / 4 : ℝ) = -4⁻¹ by norm_num] using hi
    rw [← hint_lb, hα_eq]
    have hint_g : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
    refine (intervalIntegral.integral_mono (by norm_num : (1 / 4 : ℝ) ≤ 3 / 2)
      ((by fun_prop : Continuous lb).intervalIntegrable _ _)
      (@MeasureTheory.Integrable.intervalIntegrable ℝ _ _ (gaussianPDFReal 0 1) (1 / 4) (3 / 2)
        volume hint_g) hpt).trans ?_
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set hint_g.integrableOn
      (.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _)
      (.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
  have h2φ : 2 * φ ^ 2 = exp (-1 / 16) / π := by
    dsimp only [φ]; rw [gaussianPDFReal_zero_one, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul, show (2 : ℕ) * (-((1 / 4 : ℝ) ^ 2 / 2)) = -1 / 16 by norm_num]
    ring
  have he1 : exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h := Real.add_one_le_exp (-1 / 4 : ℝ)
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.exp_neg] at h
    nlinarith [inv_mul_cancel₀ (Real.exp_pos (1 / 4 : ℝ)).ne']
  have he2 : exp (3 / 16 : ℝ) ≤ 16 / 13 := by
    have h := Real.add_one_le_exp (-3 / 16 : ℝ)
    rw [show (-3 / 16 : ℝ) = -(3 / 16) by norm_num, Real.exp_neg] at h
    nlinarith [inv_mul_cancel₀ (Real.exp_pos (3 / 16 : ℝ)).ne']
  have he716 : exp (7 / 16 : ℝ) ≤ 64 / 39 := by
    rw [show (7 / 16 : ℝ) = 1 / 4 + 3 / 16 by norm_num, Real.exp_add]
    exact (mul_le_mul he1 he2 (Real.exp_pos _).le (by positivity)).trans (by norm_num)
  have hrhs_gt : exp (7 / 16 : ℝ) < (505 / 384 : ℝ) * √(π / 2) := by
    have hsqrt_pi : (5 / 4 : ℝ) < √(π / 2) := by
      rw [Real.lt_sqrt (by positivity)]; linarith [Real.pi_gt_d2]
    exact he716.trans_lt (by
      linarith [mul_lt_mul_of_pos_left hsqrt_pi (by positivity : (0 : ℝ) < 505 / 384)])
  have hmul : exp (-1 / 16 : ℝ) / π < (505 / 384 : ℝ) * (√(2 * π))⁻¹ * exp (-1 / 2) := by
    have hscale : (√(2 * π))⁻¹ * π = √(π / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div Real.pi_pos.le]
      have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
      nlinarith [hsq, h2]
    have hm := mul_lt_mul_of_pos_left hrhs_gt (div_pos (Real.exp_pos (-1 / 2)) Real.pi_pos)
    have hL : exp (-1 / 2 : ℝ) / π * exp (7 / 16 : ℝ) = exp (-1 / 16 : ℝ) / π := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; norm_num
    have hR : exp (-1 / 2 : ℝ) / π * ((505 / 384 : ℝ) * √(π / 2)) =
        (505 / 384 : ℝ) * (√(2 * π))⁻¹ * exp (-1 / 2) := by
      rw [← hscale]; field_simp [Real.pi_pos.ne']
    rw [hL, hR] at hm
    exact hm
  linarith [h2φ, hα_lb]

private lemma integral_gaussian_cells_mul_id (j : Fin 3) :
    let C : Fin 3 → Set ℝ := ![Iic (-1 / 4 : ℝ), Ioc (-1 / 4) (1 / 4), Ioi (1 / 4)]
    let φ : ℝ := gaussianPDFReal 0 1 (1 / 4)
    ∫ x in C j, x * gaussianPDFReal 0 1 x = ![-φ, 0, φ] j := by
  intro C φ
  have hint : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
    simpa [smul_eq_mul, mul_comm] using (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp ((memLp_id_gaussianReal 2).integrable one_le_two)
  have hderiv (x : ℝ) : HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t)
      (x * gaussianPDFReal 0 1 x) x := by
    simpa [sub_zero, neg_div, neg_neg, one_mul] using (hasDerivAt_gaussianPDFReal 0 1 x).fun_neg
  have hlim_cc : Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) (cocompact ℝ) (𝓝 0) := by
    simp_rw [gaussianPDFReal_zero_one]
    have hnorm : Tendsto (fun x : ℝ ↦ ‖x‖ ^ 2) (cocompact ℝ) atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp (tendsto_norm_cocompact_atTop (E := ℝ))
    have hdiv : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) (cocompact ℝ) atTop := by
      simpa [Real.norm_eq_abs, sq_abs] using hnorm.atTop_div_const (by positivity : (0 : ℝ) < 2)
    have hsq : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) (cocompact ℝ) atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsq)).neg
  have hneg : gaussianPDFReal 0 1 (-1 / 4) = φ := by
    simpa [φ, neg_div] using gaussianPDFReal_zero_neg 1 (1 / 4)
  fin_cases j <;> dsimp [C]
  · rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint.integrableOn
      (hlim_cc.mono_left atBot_le_cocompact)]; simp [φ, hneg]
  · rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hderiv x) hint.intervalIntegrable]; simp [φ, hneg]
  · rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint.integrableOn
      (hlim_cc.mono_left atTop_le_cocompact)]; simp [φ]

private lemma chernoffLehmann_orthog_matrix {α φ : ℝ} (hα : 0 < α) (h2α : 2 * α < 1) :
    let q : Fin 3 → ℝ := ![√α, √(1 - 2 * α), √α]
    let b : Fin 3 → ℝ := ![-φ / √α, 0, φ / √α]
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
      ![![√α, √((1 - 2 * α) / 2), -1 / √2],
        ![√(1 - 2 * α), -√(2 * α), 0],
        ![√α, √((1 - 2 * α) / 2), 1 / √2]]
    V * V.transpose = 1 ∧ V.transpose * (1 - Matrix.vecMulVec q q - Matrix.vecMulVec b b) * V =
      Matrix.diagonal ![0, 1, 1 - 2 * φ ^ 2 / α] := by
  intro q b V
  have h12α : 0 ≤ 1 - 2 * α := by linarith
  have hsα := Real.mul_self_sqrt hα.le; have hs12 := Real.mul_self_sqrt h12α
  have hs2 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
  have hcross : √α * (√(1 - 2 * α) / √2) * 2 = √(1 - 2 * α) * (√2 * √α) := by
    have hmul : (√α * (√(1 - 2 * α) / √2) * 2) * √2 = (√(1 - 2 * α) * (√2 * √α)) * √2 := by
      calc (√α * (√(1 - 2 * α) / √2) * 2) * √2
          = √α * √(1 - 2 * α) * (√2 / √2) * 2 := by ring
        _ = √α * √(1 - 2 * α) * 1 * 2 := by rw [div_self h2ne]
        _ = √(1 - 2 * α) * ((√2 * √2) * √α) := by rw [hs2]; ring
        _ = (√(1 - 2 * α) * (√2 * √α)) * √2 := by ring
    exact mul_right_cancel₀ h2ne hmul
  have hVtV : V.transpose * V = 1 := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      dsimp
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 0 = √α from rfl, hsα, hs12]; ring
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 0 = √α from rfl,
        show ![√α, √((1 - 2 * α) / 2), 1 / √2] 1 = √((1 - 2 * α) / 2) from rfl,
        Real.sqrt_div h12α, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      linarith [hcross]
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 0 = √α from rfl,
        show ![√α, √((1 - 2 * α) / 2), 1 / √2] 2 = 1 / √2 from rfl]
      ring
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 1 = √((1 - 2 * α) / 2) from rfl,
        show ![√α, √((1 - 2 * α) / 2), 1 / √2] 0 = √α from rfl,
        Real.sqrt_div h12α, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      linarith [hcross]
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 1 = √((1 - 2 * α) / 2) from rfl,
        Real.sqrt_div h12α, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hsq2_4 : √2 ^ 4 = 4 := by
        calc √2 ^ 4 = (√2 * √2) * (√2 * √2) := by ring
          _ = 4 := by rw [hs2]; norm_num
      field_simp [h2ne]; rw [hsq2_4]; simp_rw [sq, hs12, hsα]; linarith
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 1 = √((1 - 2 * α) / 2) from rfl,
        show ![√α, √((1 - 2 * α) / 2), 1 / √2] 2 = 1 / √2 from rfl]
      ring
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 2 = 1 / √2 from rfl,
        show ![√α, √((1 - 2 * α) / 2), 1 / √2] 0 = √α from rfl]
      ring
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 2 = 1 / √2 from rfl,
        show ![√α, √((1 - 2 * α) / 2), 1 / √2] 1 = √((1 - 2 * α) / 2) from rfl]
      ring
    · rw [show ![√α, √((1 - 2 * α) / 2), 1 / √2] 2 = 1 / √2 from rfl]
      field_simp [h2ne]; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; norm_num
  have hVVt : V * V.transpose = 1 := by
    have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr fun hdet ↦ by
      have h0 : (V.transpose * V).det = 0 := by rw [Matrix.det_mul, hdet, mul_zero]
      rw [hVtV, Matrix.det_one] at h0; exact one_ne_zero h0
    calc V * V.transpose = V * (V.transpose * (V * V⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = V * (V.transpose * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVtV, Matrix.mul_one, Matrix.mul_nonsing_inv _ hu]
  refine ⟨hVVt, ?_⟩
  have hVq (i : Fin 3) : ∑ k : Fin 3, V k i * q k = ![1, 0, 0] i := by
    fin_cases i <;> simp [V, q, Fin.sum_univ_three]
    · nlinarith [hsα, hs12]
    · linarith [hcross]
    · ring
  have hVb (i : Fin 3) : ∑ k : Fin 3, V k i * b k = ![0, 0, 2 * φ / (√α * √2)] i := by
    fin_cases i <;> simp [V, b, Fin.sum_univ_three] <;>
      field_simp [(Real.sqrt_pos.mpr hα).ne', h2ne] <;> ring
  have hVb_sq : (2 * φ / (√α * √2)) * (2 * φ / (√α * √2)) = 2 * φ ^ 2 / α := by
    calc (2 * φ / (√α * √2)) * (2 * φ / (√α * √2))
        = 4 * φ ^ 2 / ((√α * √α) * (√2 * √2)) := by ring
      _ = 2 * φ ^ 2 / α := by rw [hsα, hs2]; ring
  ext i j
  have hM : (V.transpose * (1 - Matrix.vecMulVec q q - Matrix.vecMulVec b b) * V) i j =
      (V.transpose * V) i j - (∑ k : Fin 3, V k i * q k) * (∑ k : Fin 3, V k j * q k) -
        (∑ k : Fin 3, V k i * b k) * (∑ k : Fin 3, V k j * b k) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three]; ring
  rw [hM, hVtV, hVq i, hVq j, hVb i, hVb j]
  fin_cases i <;> fin_cases j <;> simp [hVb_sq]

private lemma chernoffLehmann_orthog_sigma {α φ : ℝ} [DecidableEq (Fin 3)]
    (hα : 0 < α) (h2α : 2 * α < 1)
    (q b : Fin 3 → ℝ) (hq : q = ![√α, √(1 - 2 * α), √α])
    (hb : b = ![-φ / √α, 0, φ / √α]) :
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
      ![![√α, √((1 - 2 * α) / 2), -1 / √2],
        ![√(1 - 2 * α), -√(2 * α), 0],
        ![√α, √((1 - 2 * α) / 2), 1 / √2]]
    V * V.transpose = 1 ∧
      V.transpose * (1 - Matrix.vecMulVec q q - Matrix.vecMulVec b b) * V =
        Matrix.diagonal ![0, 1, 1 - 2 * φ ^ 2 / α] := by
  intro V
  have hinst : ‹DecidableEq (Fin 3)› = instDecidableEqFin 3 := Subsingleton.elim _ _
  subst hinst hq hb
  exact chernoffLehmann_orthog_matrix hα h2α

private lemma chernoffLehmann_mgf_ne_chiSquared {lam₂ : ℝ} (hlam₂_pos : 0 < lam₂)
    (h_eq : (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).map
      (fun c : Fin 3 → ℝ ↦ ∑ i : Fin 3, ![0, 1, lam₂] i * c i ^ 2) = chiSquaredMeasure 1) :
    False := by
  let d_eig : Fin 3 → ℝ := ![0, 1, lam₂]
  have hd_nn (i : Fin 3) : 0 ≤ d_eig i := by fin_cases i <;> simp [d_eig, hlam₂_pos.le]
  have hm_c : Measurable (fun c : Fin 3 → ℝ ↦ ∑ i : Fin 3, d_eig i * c i ^ 2) := by fun_prop
  have hmgf_lhs : mgf id ((Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).map
      (fun c : Fin 3 → ℝ ↦ ∑ i : Fin 3, d_eig i * c i ^ 2)) (-1) =
      (3 : ℝ) ^ (-1 / 2 : ℝ) * (1 + 2 * lam₂) ^ (-1 / 2 : ℝ) := by
    rw [mgf_map hm_c.aemeasurable (by fun_prop),
      show (id ∘ fun c : Fin 3 → ℝ ↦ ∑ i : Fin 3, d_eig i * c i ^ 2) =
        fun c ↦ ∑ i : Fin 3, d_eig i * c i ^ 2 from rfl,
      TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal (fun i ↦ by
        have := hd_nn i; linarith)]
    simp only [Fin.prod_univ_three, d_eig, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead,
      Matrix.vecTail]
    norm_num
  have hmgf_rhs : mgf id (chiSquaredMeasure 1) (-1) = (3 : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure (by norm_num) (by norm_num)]; norm_num
  have hmgf_eq := congrArg (fun μ ↦ mgf id μ (-1)) h_eq
  rw [hmgf_lhs, hmgf_rhs] at hmgf_eq
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h12 : (1 + 2 * lam₂) ^ (-1 / 2 : ℝ) = 1 :=
    mul_left_cancel₀ h3_pos.ne' (by simpa using hmgf_eq)
  have hlt := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1)
    (by linarith : (1 : ℝ) < 1 + 2 * lam₂) (by norm_num : (-1 / 2 : ℝ) < 0)
  rw [Real.one_rpow, h12] at hlt; exact lt_irrefl 1 hlt

/-- **Chernoff–Lehmann (1954) counterexample for ungrouped MLE plug-in**: for $K = 3$ cells
$C_0 = (-\infty, -1/4]$, $C_1 = (-1/4, 1/4]$, $C_2 = (1/4, \infty)$ and the $p = 1$ Gaussian
location model $\mathcal{N}(\mu, 1)$ at $\mu_0 = 0$ (whose grouped Fisher information is strictly
positive), plugging the ungrouped sample-mean MLE $\hat{\mu}_m(\omega) = m^{-1} \sum_{k<m}
X_k(\omega)$ into `Statistics.pearsonChiSquaredStat` makes the statistic converge in distribution to
$Z_1^2 + \lambda_2 Z_2^2$ with $\lambda_2 = 1 - \frac{2\phi(1/4)^2}{\Phi(-1/4)} \in (0, 1)$
instead of `chiSquaredMeasure ((3 : ℝ) - 1 - 1)`. -/
theorem not_tendstoInDistribution_pearsonChiSquaredStat_ungroupedMLE
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (gaussianReal 0 1) P) :
    let C : Fin 3 → Set ℝ := ![Iic (-1 / 4 : ℝ), Ioc (-1 / 4) (1 / 4), Ioi (1 / 4)]
    let pCell : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
      fun μ j ↦ (gaussianReal (μ.ofLp 0) 1).real (C j)
    let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
    let μ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun m ω ↦ WithLp.toLp 2 fun _ ↦ (∑ k : Fin m, X k.val ω) / (m : ℝ)
    let lam₂ : ℝ := 1 - 2 * gaussianPDFReal 0 1 (1 / 4) ^ 2 / cdf (gaussianReal 0 1) (-1 / 4)
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((3 : ℝ) - 1 - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    0 < ((3 : ℝ) - 1 - 1) ∧ lam₂ ∈ Set.Ioo 0 1 ∧ (groupedFisherMatrix pCell θ₀).PosDef ∧
      TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m
          (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (fun j ↦ pCell (μ_hat m ω) j))
        atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z : ℝ × ℝ ↦ z.1 ^ 2 +
          lam₂ * z.2 ^ 2) ∧
      ¬ TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m
          (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (fun j ↦ pCell (μ_hat m ω) j))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure ((3 : ℝ) - 1 - 1)) := by
  classical
  intro C pCell θ₀ μ_hat lam₂ _
  obtain ⟨hα_pos, h2α_lt, hφ_pos, h2φ_lt⟩ := chernoffLehmann_tail_gt_two_phi_sq
  set α : ℝ := cdf (gaussianReal 0 1) (-1 / 4); set φ : ℝ := gaussianPDFReal 0 1 (1 / 4)
  have hlam₂_pos : 0 < lam₂ := sub_pos.mpr ((div_lt_one hα_pos).mpr h2φ_lt)
  have hlam₂_lt : lam₂ < 1 := sub_lt_self _ (div_pos (by positivity) hα_pos)
  have hp₀_val (j : Fin 3) : pCell θ₀ j = ![α, 1 - 2 * α, α] j := by
    fin_cases j <;> dsimp [pCell, θ₀, C]
    · rw [← cdf_eq_real]
    · rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) Ioo_subset_Ioc_self Ioc_subset_Icc_self]
      have hneg := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (1 / 4 : ℝ)
      have hα_neg : (cdf (gaussianReal 0 1) (-(1 / 4 : ℝ)) : ℝ) = α := by
        dsimp only [α]; norm_num
      norm_num at hneg ⊢
      linarith
    · have hi := TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (1 / 4)
      norm_num at hi
      simpa [α, show (-1 / 4 : ℝ) = -4⁻¹ by norm_num] using hi
  have hp₀_pos (j : Fin 3) : 0 < pCell θ₀ j := by
    rw [hp₀_val]; fin_cases j <;> simp <;> linarith
  have hC_meas (j : Fin 3) : MeasurableSet (C j) := by
    fin_cases j <;> simp [C, measurableSet_Iic, measurableSet_Ioc, measurableSet_Ioi]
  have hC_disj : Pairwise fun i j : Fin 3 ↦ Disjoint (C i) (C j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [C]
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Iic] at hx1; rw [Set.mem_Ioc] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Iic] at hx1; rw [Set.mem_Ioi] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioc] at hx1; rw [Set.mem_Iic] at hx2; linarith
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioc] at hx1; rw [Set.mem_Ioi] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioi] at hx1; rw [Set.mem_Iic] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioi] at hx1; rw [Set.mem_Ioc] at hx2; linarith
    · exact absurd rfl hij
  let dC : Fin 3 → ℝ := ![-φ, 0, φ]
  have hp_hasDeriv (j : Fin 3) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (gaussianReal s 1).real (C j))
      (gaussianPDFRealEReal t 1 (![(⊥ : EReal), ((-1 / 4 : ℝ) : EReal), ((1 / 4 : ℝ) : EReal)] j) -
       gaussianPDFRealEReal t 1 (![(((-1 / 4 : ℝ) : EReal)), ((1 / 4 : ℝ) : EReal),
         (⊤ : EReal)] j)) t := by
    fin_cases j <;> dsimp [C]
    · refine TauCeti.Probability.hasDerivAt_measureReal_gaussianReal one_ne_zero
        bot_le (fun x hx ↦ ?_) (fun x hx ↦ ?_) t
      · simp only [Set.mem_preimage, Set.mem_Ioo, bot_lt_iff_ne_bot, ne_eq,
          EReal.coe_ne_bot, not_false_eq_true, EReal.coe_lt_coe_iff, true_and] at hx
        exact hx.le
      · exact ⟨bot_le, EReal.coe_le_coe_iff.2 hx⟩
    · refine TauCeti.Probability.hasDerivAt_measureReal_gaussianReal one_ne_zero
        (by exact_mod_cast (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)) (fun x hx ↦ ?_) (fun x hx ↦ ?_) t
      · simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hx
        exact ⟨hx.1, hx.2.le⟩
      · simp only [Set.mem_Ioc] at hx
        exact ⟨EReal.coe_le_coe_iff.2 hx.1.le, EReal.coe_le_coe_iff.2 hx.2⟩
    · refine TauCeti.Probability.hasDerivAt_measureReal_gaussianReal one_ne_zero
        le_top (fun x hx ↦ ?_) (fun x hx ↦ ?_) t
      · simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff, lt_top_iff_ne_top,
          ne_eq, EReal.coe_ne_top, not_false_eq_true, and_true] at hx
        exact hx
      · exact ⟨EReal.coe_le_coe_iff.2 hx.le, le_top⟩
  have hp_cont_all (j : Fin 3) : Continuous (fun μ : EuclideanSpace ℝ (Fin 1) ↦ pCell μ j) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hp_hasDeriv j t).continuousAt).comp
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hp_fderiv (j : Fin 3) :
      HasFDerivAt (fun μ : EuclideanSpace ℝ (Fin 1) ↦ pCell μ j)
        (dC j • (EuclideanSpace.proj (𝕜 := ℝ) 0)) θ₀ := by
    have h0 : HasDerivAt (fun s : ℝ ↦ (gaussianReal s 1).real (C j)) (dC j) 0 := by
      convert hp_hasDeriv j 0 using 1
      fin_cases j
      · simp [dC, φ, gaussianPDFRealEReal_bot, gaussianPDFRealEReal_coe]
        simpa [neg_div] using (gaussianPDFReal_zero_neg 1 (1 / 4)).symm
      · simp [dC, gaussianPDFRealEReal_coe]
        have hneg : gaussianPDFReal 0 1 (-1 / 4) = gaussianPDFReal 0 1 (1 / 4) := by
          simpa [neg_div] using gaussianPDFReal_zero_neg 1 (1 / 4)
        linarith
      · simp [dC, φ, gaussianPDFRealEReal_top, gaussianPDFRealEReal_coe]
    simpa [pCell, θ₀, Function.comp_def, smul_eq_mul] using
      h0.comp_hasFDerivAt θ₀ (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  let b : Fin 3 → ℝ := ![-φ / √α, 0, φ / √α]
  have hb_eq (j : Fin 3) : (√(pCell θ₀ j))⁻¹ * fderiv ℝ (fun μ ↦ pCell μ j) θ₀
      (EuclideanSpace.single 0 1) = b j := by
    rw [(hp_fderiv j).fderiv]
    change (√(pCell θ₀ j))⁻¹ * (dC j * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0) = b j
    have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
    rw [hsingle, mul_one, hp₀_val j]
    fin_cases j <;> simp [dC, b, div_eq_inv_mul]
  have hI_pos : (groupedFisherMatrix pCell θ₀).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact isSymm_groupedFisherMatrix _ _
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun (i : Fin 1) ↦ by fin_cases i; exact h)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
        groupedFisherMatrix_apply, Fin.sum_univ_three, groupedScoreMatrix_apply, hb_eq, b,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail, mul_zero,
        add_zero]
      have h1 : (-φ / √α) * (-φ / √α) = φ ^ 2 / α := by
        rw [neg_div, neg_mul_neg, div_mul_div_comm, ← sq, Real.mul_self_sqrt hα_pos.le]
      have h2 : (φ / √α) * (φ / √α) = φ ^ 2 / α := by
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hα_pos.le]
      rw [h1, h2]
      have hpos : 0 < φ ^ 2 / α + φ ^ 2 / α := by positivity
      nlinarith [sq_pos_iff.mpr hx0]
  let q : Fin 3 → ℝ := fun j ↦ √(pCell θ₀ j)
  let ind : ℝ → EuclideanSpace ℝ (Fin 4) := fun x ↦ WithLp.toLp 2 fun i ↦
    if h : i.val < 3 then (if x ∈ C ⟨i.val, h⟩ then (1 : ℝ) else 0) / √(pCell θ₀ ⟨i.val, h⟩) else x
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun k ω ↦ ind (X k ω)
  have hind_meas : Measurable ind := (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i.val < 3
      · simp only [hi, ↓reduceDIte]
        exact (Measurable.ite (hC_meas ⟨i.val, hi⟩) measurable_const measurable_const).div_const _
      · simp only [hi, ↓reduceDIte]; exact measurable_id)
  have hX_Lp (k : ℕ) : MemLp (X k) 2 P :=
    (hX k).memLp (memLp_id_gaussianReal 2)
  have hW_Lp : MemLp (W 0) 2 P := by
    rw [show W 0 = fun ω ↦ ∑ i : Fin 4, (W 0 ω).ofLp i • EuclideanSpace.single i (1 : ℝ) from
      funext fun ω ↦ by ext k; simp [Finset.sum_apply, Pi.single_apply]]
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    have hi_Lp : MemLp (fun ω ↦ (W 0 ω).ofLp i) 2 P := by
      by_cases hi : i.val < 3
      · refine MemLp.of_bound (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
            hind_meas).comp_aemeasurable (hX 0).aemeasurable).aestronglyMeasurable
            (√(pCell θ₀ ⟨i.val, hi⟩))⁻¹ (.of_forall fun ω ↦ ?_)
        simp only [W, ind, hi, ↓reduceDIte, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (hp₀_pos ⟨i.val, hi⟩)),
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp₀_pos ⟨i.val, hi⟩)).ne']
        split_ifs <;> norm_num
      · exact (hX_Lp 0).ae_eq (.of_forall fun ω ↦ by simp [W, ind, hi])
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
      hi_Lp
  have hW_coord (j : Fin 3) : ∫ ω, (W 0 ω).ofLp j.castSucc ∂P = q j := by
    rw [show (fun ω ↦ (W 0 ω).ofLp j.castSucc) = fun ω ↦
        (C j).indicator (fun _ ↦ (√(pCell θ₀ j))⁻¹) (X 0 ω) from by
      ext ω; simp [W, ind, Set.indicator, div_eq_mul_inv], ← integral_map
      (hX 0).aemeasurable (measurable_const.indicator (hC_meas j)).aestronglyMeasurable,
      (hX 0).map_eq, integral_indicator (hC_meas j), setIntegral_const, smul_eq_mul,
      Measure.real_def, show (gaussianReal 0 1 (C j)).toReal = pCell θ₀ j from rfl]
    calc pCell θ₀ j * (√(pCell θ₀ j))⁻¹ = (√(pCell θ₀ j) * √(pCell θ₀ j)) *
          (√(pCell θ₀ j))⁻¹ := by rw [Real.mul_self_sqrt (hp₀_pos j).le]
      _ = q j := by rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp₀_pos j)).ne', mul_one]
  have hW_3 : ∫ ω, (W 0 ω).ofLp 3 ∂P = 0 := by
    rw [show (fun ω ↦ (W 0 ω).ofLp 3) = X 0 from funext fun ω ↦ by simp [W, ind],
      (hX 0).integral_eq, integral_id_gaussianReal]
  let m_W : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i ↦
    if h : i.val < 3 then q ⟨i.val, h⟩ else 0
  have hW_mean : ∫ ω, W 0 ω ∂P = m_W := by
    ext i; change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, W 0 ω ∂P) = m_W.ofLp i
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hW_Lp.integrable one_le_two)]
    by_cases hi : i.val < 3
    · have hi' : i = Fin.castSucc ⟨i.val, hi⟩ := by ext; rfl
      rw [hi']; exact (hW_coord ⟨i.val, hi⟩).trans (by simp [m_W, hi])
    · have hi3 : i = 3 := by fin_cases i <;> simp_all
      rw [hi3]; exact hW_3.trans (by simp [m_W])
  let S₄ : Matrix (Fin 4) (Fin 4) ℝ := TauCeti.covMatrix (P.map (W 0))
  have hS4_00 (j l : Fin 3) : S₄ j.castSucc l.castSucc = (if j = l then 1 else 0) - q j * q l := by
    dsimp only [S₄]
    rw [covMatrix_map_apply hW_Lp _ _, covariance_eq_sub (hW_Lp.eval_piLp _) (hW_Lp.eval_piLp _)]
    have hprod : ∫ ω, (W 0 ω).ofLp j.castSucc * (W 0 ω).ofLp l.castSucc ∂P =
        if j = l then 1 else 0 := by
      by_cases hjl : j = l
      · subst hjl; rw [show (fun ω ↦ (W 0 ω).ofLp j.castSucc * (W 0 ω).ofLp j.castSucc) = fun ω ↦
            (C j).indicator (fun _ ↦ (pCell θ₀ j)⁻¹) (X 0 ω) from by
          ext ω; simp only [W, ind, Fin.val_castSucc, Fin.isLt, ↓reduceDIte,
            Fin.eta]; split_ifs with h
          · rw [Set.indicator_of_mem h, div_eq_mul_inv, one_mul, ← mul_inv,
              Real.mul_self_sqrt (hp₀_pos j).le]
          · simp [Set.indicator_of_notMem h], ← integral_map (hX 0).aemeasurable
            (measurable_const.indicator (hC_meas j)).aestronglyMeasurable, (hX 0).map_eq,
          integral_indicator (hC_meas j), setIntegral_const, smul_eq_mul, Measure.real_def,
          show (gaussianReal 0 1 (C j)).toReal = pCell θ₀ j from rfl,
          mul_inv_cancel₀ (hp₀_pos j).ne', ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [show (fun ω ↦ (W 0 ω).ofLp j.castSucc * (W 0 ω).ofLp l.castSucc) = fun _ ↦ (0 : ℝ)
            from by
          ext ω; simp only [W, ind, Fin.val_castSucc, Fin.isLt, ↓reduceDIte,
            Fin.eta]; split_ifs with hj hl
          · exact absurd (Set.disjoint_left.mp (hC_disj hjl) hj hl) id
          all_goals simp, integral_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hjl]
    change ∫ ω, (W 0 ω).ofLp j.castSucc * (W 0 ω).ofLp l.castSucc ∂P -
      (∫ ω, (W 0 ω).ofLp j.castSucc ∂P) * (∫ ω, (W 0 ω).ofLp l.castSucc ∂P) = _
    rw [hprod, hW_coord j, hW_coord l]
  have hS4_03 (j : Fin 3) : S₄ j.castSucc 3 = b j := by
    dsimp only [S₄]
    rw [covMatrix_map_apply hW_Lp _ _, covariance_eq_sub (hW_Lp.eval_piLp _) (hW_Lp.eval_piLp _)]
    change ∫ ω, (W 0 ω).ofLp j.castSucc * (W 0 ω).ofLp 3 ∂P -
      (∫ ω, (W 0 ω).ofLp j.castSucc ∂P) * (∫ ω, (W 0 ω).ofLp 3 ∂P) = b j
    rw [hW_3, mul_zero, sub_zero, show (fun ω ↦ (W 0 ω).ofLp j.castSucc * (W 0 ω).ofLp 3) =
        fun ω ↦ (C j).indicator (fun x ↦ (√(pCell θ₀ j))⁻¹ * x) (X 0 ω) from by
      ext ω
      have hjlt : j.castSucc.val < 3 := j.isLt
      have h3not : ¬((3 : Fin 4).val < 3) := by decide
      simp only [W, ind, hjlt, ↓reduceDIte, h3not]
      by_cases hx : X 0 ω ∈ C j
      · simp [hx, div_eq_mul_inv, mul_comm]
      · simp [hx]]
    have hmap_int : ∫ ω, (C j).indicator (fun x ↦ (√(pCell θ₀ j))⁻¹ * x) (X 0 ω) ∂P =
        ∫ x, (C j).indicator (fun x ↦ (√(pCell θ₀ j))⁻¹ * x) x ∂gaussianReal 0 1 := by
      have hi := integral_map (hX 0).aemeasurable
        ((measurable_id.const_mul (√(pCell θ₀ j))⁻¹).indicator (hC_meas j)).aestronglyMeasurable
      rw [(hX 0).map_eq] at hi
      exact hi.symm
    rw [hmap_int, integral_gaussianReal_eq_integral_smul one_ne_zero]
    rw [show (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
        (C j).indicator (fun x ↦ (√(pCell θ₀ j))⁻¹ * x) x) = fun x ↦ (√(pCell θ₀ j))⁻¹ •
          (C j).indicator (fun x ↦ x * gaussianPDFReal 0 1 x) x from by
        ext x; by_cases hx : x ∈ C j <;> simp [hx, smul_eq_mul]; ring,
      integral_smul, integral_indicator (hC_meas j), integral_gaussian_cells_mul_id j, smul_eq_mul]
    have hφ_eq : gaussianPDFReal 0 1 (1 / 4) = φ := rfl
    rw [hp₀_val j]
    fin_cases j
    · simp [b, div_eq_inv_mul, ← hφ_eq]
    · simp [b]
    · simp [b, div_eq_inv_mul, ← hφ_eq]
  have hS4_30 (j : Fin 3) : S₄ 3 j.castSucc = b j := by
    dsimp only [S₄]
    rw [covMatrix_map_apply hW_Lp _ _, covariance_comm,
      ← covMatrix_map_apply hW_Lp _ _]; exact hS4_03 j
  have hS4_33 : S₄ 3 3 = 1 := by
    dsimp only [S₄]
    rw [covMatrix_map_apply hW_Lp _ _, show (fun ω ↦ (W 0 ω).ofLp 3) = X 0 from funext fun ω ↦ by
      simp [W, ind], covariance_self (hX 0).aemeasurable, (hX 0).variance_eq,
      variance_id_gaussianReal]; simp
  let A_mat : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun j i ↦
    if i.val = 3 then -b j else if i.val = j.val then 1 else 0
  have hASA : A_mat * S₄ * A_mat.transpose = 1 - Matrix.vecMulVec q q - Matrix.vecMulVec b b := by
    ext j l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_castSucc (n := 3), Fin.sum_univ_three]
    have hlast3 : (Fin.last 3 : Fin 4) = 3 := rfl
    have hA_val (r s : Fin 3) : A_mat r s.castSucc = if s = r then 1 else 0 := by
      simp [A_mat, Fin.ext_iff, Nat.ne_of_lt s.isLt]
    have hA_3 (r : Fin 3) : A_mat r 3 = -b r := by simp [A_mat]
    simp only [hlast3, hA_val, hA_3, hS4_00, hS4_03, hS4_30, hS4_33]
    fin_cases j <;> fin_cases l <;> simp <;> ring
  have hW_clt : TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ •
      (∑ k ∈ Finset.range m, W k ω - m • m_W)) atTop (id : EuclideanSpace ℝ (Fin 4) → _)
      (fun _ ↦ P) (multivariateGaussian 0 S₄) := by
    refine (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian (P := P)
      (P' := multivariateGaussian 0 S₄) (Z := id) (hind.comp (fun _ ↦ ind) (fun _ ↦ hind_meas))
      (fun k ↦ (⟨(hX k).aemeasurable, (hX 0).aemeasurable,
        (hX k).map_eq.trans (hX 0).map_eq.symm⟩ : IdentDistrib (X k) (X 0) P P).comp hind_meas)
      hW_Lp HasLaw.id).congr (fun m ↦ .of_forall fun ω ↦ ?_) .rfl
    simp [W, hW_mean, Nat.cast_smul_eq_nsmul]
  let proj3 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 1) :=
    fun w ↦ WithLp.toLp 2 ![w.ofLp 3]
  have hproj3_eq (m : ℕ) (ω : Ω) :
      proj3 ((√(m : ℝ))⁻¹ • (∑ k ∈ Finset.range m, W k ω - m • m_W)) =
        (m : ℝ).sqrt • (μ_hat m ω - θ₀) := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    by_cases hm : m = 0
    · subst hm; simp [proj3, μ_hat, θ₀]
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hsm := (Real.sqrt_pos.mpr hm_pos).ne'
      have h3m : m_W.ofLp 3 = 0 := by simp [m_W]
      simp only [proj3, μ_hat, θ₀, sub_zero, PiLp.smul_apply, PiLp.sub_apply,
        WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Matrix.cons_val_zero,
        nsmul_eq_mul, h3m, mul_zero,
        show ∀ k, (W k ω).ofLp 3 = X k ω from fun k ↦ by simp [W, ind]]
      rw [← Fin.sum_univ_eq_sum_range]
      field_simp [hsm, hm_pos.ne']
      rw [Real.sq_sqrt hm_pos.le]
      ring
  have hu_clt : TendstoInDistribution (fun (m : ℕ) ω ↦ (m : ℝ).sqrt • (μ_hat m ω - θ₀)) atTop
      proj3 (fun _ ↦ P) (multivariateGaussian 0 S₄) :=
    (TendstoInDistribution.continuous_comp (g := proj3)
      (LinearMap.continuous_of_finiteDimensional (show EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1) from {
          toFun := proj3
          map_add' := fun u v ↦ by ext i; fin_cases i; simp [proj3]
          map_smul' := fun c u ↦ by ext i; fin_cases i; simp [proj3] })) hW_clt).congr
      (fun m ↦ .of_forall fun ω ↦ hproj3_eq m ω) .rfl
  let N_cnt (m : ℕ) (ω : Ω) (j : Fin 3) : ℕ := ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard
  let V_m (m : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 3) :=
    A_mat.toEuclideanLin ((√(m : ℝ))⁻¹ • (∑ k ∈ Finset.range m, W k ω - m • m_W))
  let U_m (m : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦
    ((N_cnt m ω j : ℝ) - (m : ℝ) * pCell (μ_hat m ω) j) / √((m : ℝ) * pCell θ₀ j)
  let SigmaCL := 1 - Matrix.vecMulVec q q - Matrix.vecMulVec b b
  have hS4_psd : S₄.PosSemidef := by
    refine TauCeti.posSemidef_covMatrix (P.map (W 0)) ?_
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (hind_meas.comp_aemeasurable (hX 0).aemeasurable)).mpr hW_Lp
  have hSigmaCL_psd : SigmaCL.PosSemidef := by
    change (1 - Matrix.vecMulVec q q - Matrix.vecMulVec b b).PosSemidef
    rw [← hASA]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS4_psd.mul_mul_conjTranspose_same A_mat
  have hV_clt : TendstoInDistribution V_m atTop (id : EuclideanSpace ℝ (Fin 3) → _) (fun _ ↦ P)
      (multivariateGaussian 0 SigmaCL) := by
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) S₄).map A_mat.toEuclideanLin =
        multivariateGaussian 0 SigmaCL := by
      simpa only [map_zero, add_zero,
        hASA] using TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 4)) hS4_psd A_mat 0
    have hV_comp := TendstoInDistribution.continuous_comp
      (g := A_mat.toEuclideanLin) (LinearMap.continuous_of_finiteDimensional _) hW_clt
    refine {
      forall_aemeasurable := hV_comp.forall_aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := ?_ }
    have hlim1 : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) S₄).map
        (A_mat.toEuclideanLin ∘ id), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 3))) =
        ⟨multivariateGaussian 0 SigmaCL, inferInstance⟩ :=
      Subtype.ext hmap
    have hlim2 : (⟨(multivariateGaussian 0 SigmaCL).map id, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 3))) =
        ⟨multivariateGaussian 0 SigmaCL, inferInstance⟩ :=
      Subtype.ext Measure.map_id
    have ht := hV_comp.tendsto
    rw [hlim1] at ht
    rw [hlim2]
    exact ht
  have hV_def (m : ℕ) (hm1 : 1 ≤ m) (ω : Ω) (j : Fin 3) : (V_m m ω).ofLp j =
      ((N_cnt m ω j : ℝ) - (m : ℝ) * pCell θ₀ j) / √((m : ℝ) * pCell θ₀ j) -
        (√(pCell θ₀ j))⁻¹ * fderiv ℝ (fun θ ↦ pCell θ j) θ₀ ((m : ℝ).sqrt • (μ_hat m ω - θ₀)) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hsm := (Real.sqrt_pos.mpr hm_pos).ne'
    dsimp only [V_m]; rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_castSucc]
    have hlast3 : (Fin.last 3 : Fin 4) = 3 := rfl
    have hA_val (s : Fin 3) : A_mat j s.castSucc = if s = j then 1 else 0 := by
      simp [A_mat, Fin.ext_iff, Nat.ne_of_lt s.isLt]
    have hA_3 : A_mat j 3 = -b j := by simp [A_mat]
    simp only [hlast3, hA_val, hA_3, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, nsmul_eq_mul]
    have hsum_j : ∑ s : Fin 3, (if s = j then 1 else 0) * ((√(m : ℝ))⁻¹ *
        (∑ k ∈ Finset.range m, (W k ω).ofLp s.castSucc - (m : ℝ) * m_W.ofLp s.castSucc)) =
        ((N_cnt m ω j : ℝ) - (m : ℝ) * pCell θ₀ j) / √((m : ℝ) * pCell θ₀ j) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show ∑ k ∈ Finset.range m, (W k ω).ofLp j.castSucc =
          (N_cnt m ω j : ℝ) / √(pCell θ₀ j) from by
        simp only [W, ind, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta]
        rw [ncard_filter_eq_sum_ite, Finset.sum_div],
        show m_W.ofLp j.castSucc = √(pCell θ₀ j) from by simp [m_W, q],
        Real.sqrt_mul hm_pos.le]
      field_simp [hsm, (Real.sqrt_pos.mpr (hp₀_pos j)).ne']; rw [Real.sq_sqrt (hp₀_pos j).le]; ring
    have hf_3 : -b j * ((√(m : ℝ))⁻¹ * (∑ k ∈ Finset.range m, (W k ω).ofLp 3 -
        (m : ℝ) * m_W.ofLp 3)) = -(√(pCell θ₀ j))⁻¹ * fderiv ℝ (fun μ ↦ pCell μ j) θ₀
        ((m : ℝ).sqrt • (μ_hat m ω - θ₀)) := by
      have h3eq : (√(m : ℝ))⁻¹ * (∑ k ∈ Finset.range m, (W k ω).ofLp 3 - (m : ℝ) * m_W.ofLp 3) =
          ((m : ℝ).sqrt • (μ_hat m ω - θ₀)).ofLp 0 := by
        simpa [proj3] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hproj3_eq m ω)
      rw [h3eq, (hp_fderiv j).fderiv]
      change -b j * ((m : ℝ).sqrt • (μ_hat m ω - θ₀)).ofLp 0 =
        -(√(pCell θ₀ j))⁻¹ * (dC j * ((m : ℝ).sqrt • (μ_hat m ω - θ₀)).ofLp 0)
      have hbc : b j = (√(pCell θ₀ j))⁻¹ * dC j := by
        simpa [(hp_fderiv j).fderiv] using (hb_eq j).symm
      rw [hbc]; ring
    linarith [hsum_j, hf_3]
  have hμ_aem (m : ℕ) : AEMeasurable (μ_hat m) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun _ ↦ (Finset.aemeasurable_fun_sum Finset.univ
        fun k _ ↦ (hX k.val).aemeasurable).div_const _)
  have hU_aem (m : ℕ) : AEMeasurable (U_m m) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ ((measurable_from_nat.comp_aemeasurable
        (aemeasurable_ncard_cell (fun k ↦ (hX k).aemeasurable) (hC_meas j) m)).sub
          (((hp_cont_all j).measurable.comp_aemeasurable (hμ_aem m)).const_mul
            (m : ℝ))).div_const _)
  have hU_clt : TendstoInDistribution U_m atTop (id : EuclideanSpace ℝ (Fin 3) → _) (fun _ ↦ P)
      (multivariateGaussian 0 SigmaCL) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hV_clt hU_aem fun ε hε ↦
      tendsto_measureReal_plugInResidual_sub_lin hp₀_pos (fun j ↦ (hp_fderiv j).differentiableAt)
        hV_def hu_clt (fun δ hδ ↦ by simp [sub_self, norm_zero, not_le.mpr hδ]) hε
  have hstat_clt := tendstoInDistribution_pearsonChiSquaredStat_of_plugInResidual (by omega)
    (fun j ↦ (hp_cont_all j).measurable) hp₀_pos (fun j ↦ (hp_cont_all j).continuousAt)
    (fun m j ↦ aemeasurable_ncard_cell (fun k ↦ (hX k).aemeasurable) (hC_meas j) m)
    hμ_aem (fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hu_clt hδ) hU_clt
  let V_orth : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![√α, √((1 - 2 * α) / 2), -1 / √2],
      ![√(1 - 2 * α), -√(2 * α), 0],
      ![√α, √((1 - 2 * α) / 2), 1 / √2]]
  have hq' : q = ![√α, √(1 - 2 * α), √α] := by ext k; fin_cases k <;> simp [q, hp₀_val]
  obtain ⟨hVVt, hVdiag⟩ := chernoffLehmann_orthog_sigma (φ := φ) hα_pos h2α_lt q b hq' rfl
  let d_eig : Fin 3 → ℝ := ![0, 1, lam₂]
  have hd_nn (i : Fin 3) : 0 ≤ d_eig i := by fin_cases i <;> simp [d_eig, hlam₂_pos.le]
  have hdiag : V_orth.transpose * SigmaCL * V_orth = Matrix.diagonal d_eig :=
    hVdiag
  have hlaw_pi : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) SigmaCL).map
      (fun z ↦ ‖z‖ ^ 2) =
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).map (fun c ↦ ∑ i : Fin 3, d_eig i * c i ^ 2) :=
    map_norm_sq_multivariateGaussian_of_orthog_diag hSigmaCL_psd hVVt hd_nn hdiag
  have hmap_prod : (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).map
      (fun c : Fin 3 → ℝ ↦ (c 1, c 2)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply (by fun_prop) (hs.prod ht),
      show (fun c : Fin 3 → ℝ ↦ (c 1, c 2)) ⁻¹' (s ×ˢ t) = Set.univ.pi ![Set.univ, s, t] from by
        ext c; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
        exact ⟨fun h i ↦ by fin_cases i <;> simp [h.1, h.2],
          fun h ↦ ⟨by simpa using h 1, by simpa using h 2⟩⟩,
      Measure.pi_pi]
    simp [Fin.prod_univ_three]
  have hlaw_prod : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) SigmaCL).map
      (fun z ↦ ‖z‖ ^ 2) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z : ℝ × ℝ ↦ z.1 ^ 2 +
        lam₂ * z.2 ^ 2 := by
    rw [hlaw_pi, ← hmap_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext c; simp [d_eig, Fin.sum_univ_three]
  have hclt_prod : TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m
      (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (fun j ↦ pCell (μ_hat m ω) j))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z : ℝ × ℝ ↦ z.1 ^ 2 +
        lam₂ * z.2 ^ 2) := by
    let _ : IsProbabilityMeasure
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z : ℝ × ℝ ↦ z.1 ^ 2 +
          lam₂ * z.2 ^ 2) :=
      (Measure.isProbabilityMeasure_map_iff
        (by fun_prop : Measurable fun z : ℝ × ℝ ↦ z.1 ^ 2 + lam₂ * z.2 ^ 2).aemeasurable).mpr
        inferInstance
    refine {
      forall_aemeasurable := hstat_clt.forall_aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := ?_ }
    have hlim : (⟨Measure.map id ((multivariateGaussian 0 SigmaCL).map
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨Measure.map id (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          fun z : ℝ × ℝ ↦ z.1 ^ 2 + lam₂ * z.2 ^ 2), inferInstance⟩ :=
      Subtype.ext (congrArg (Measure.map id) hlaw_prod)
    have ht := hstat_clt.tendsto
    rw [hlim] at ht
    exact ht
  refine ⟨by norm_num, ⟨hlam₂_pos, hlam₂_lt⟩, hI_pos, hclt_prod, fun hchi ↦
    chernoffLehmann_mgf_ne_chiSquared hlam₂_pos ?_⟩
  have hu := tendstoInDistribution_unique _ hstat_clt hchi
  simpa [Measure.map_id, hlaw_pi, show (3 : ℝ) - 1 - 1 = 1 by norm_num] using hu

/-- **Active grouped-MLE witness**: for $K = 3$ cells $C_0 = (-\infty, -1/4]$,
$C_1 = (-1/4, 1/4]$, $C_2 = (1/4, \infty)$ and the $p = 1$ parametric cell family
$p(\theta) = (1/4 + \theta_0, 1/2 - 2\theta_0, 1/4 + \theta_0)$ at $\theta_0 = 0$ with
$I_{\mathrm{grp}} = 16 > 0$, the closed-form grouped MLE
$\hat{\theta}_m = \frac{N_0 + N_2 - N_1}{4m}$ satisfies the grouped score Bahadur expansion
identically for all $m \ge 1$ and drives `Statistics.pearsonChiSquaredStat` in distribution to
`chiSquaredMeasure 1`. -/
theorem exists_groupedMLE_pearsonChiSquared_witness :
    let C : Fin 3 → Set ℝ := ![Iic (-1 / 4 : ℝ), Ioc (-1 / 4) (1 / 4), Ioi (1 / 4)]
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {θ | |θ.ofLp 0| < 1 / 4}
    let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
    let pCell : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
      fun θ ↦ ![1 / 4 + θ.ofLp 0, 1 / 2 - 2 * θ.ofLp 0, 1 / 4 + θ.ofLp 0]
    let Q : Measure ℝ := ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-1) +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1
    let _ : IsProbabilityMeasure Q := ⟨by
      simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      norm_cast
      norm_num⟩
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    let θ_hat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) := fun m ω ↦ WithLp.toLp 2 fun _ ↦
      ((({k : Fin m | X k ω ∈ C 0} : Set (Fin m)).ncard : ℝ) +
        ({k : Fin m | X k ω ∈ C 2} : Set (Fin m)).ncard -
        ({k : Fin m | X k ω ∈ C 1} : Set (Fin m)).ncard) / (4 * m)
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    IsOpen U ∧ θ₀ ∈ U ∧ (∀ θ ∈ U, ∀ j, 0 < pCell θ j) ∧ (∀ θ ∈ U, ∑ j, pCell θ j = 1) ∧
      groupedFisherMatrix pCell θ₀ = !![16] ∧ (groupedFisherMatrix pCell θ₀).PosDef ∧
      iIndepFun X P ∧ (∀ k, HasLaw (X k) Q P) ∧ (∀ j, Q.real (C j) = pCell θ₀ j) ∧
      TendstoInDistribution (fun (m : ℕ) ω ↦ pearsonChiSquaredStat m
          (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (fun j ↦ pCell (θ_hat m ω) j))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 1) := by
  classical
  intro C U θ₀ pCell Q _ P X θ_hat _
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
    continuous_const
  have hθ₀ : θ₀ ∈ U := by simp [U, θ₀]
  have hp_pos : ∀ θ ∈ U, ∀ j : Fin 3, 0 < pCell θ j := fun θ hθ j ↦ by
    have hlt := abs_lt.mp (show |θ.ofLp 0| < 1 / 4 from hθ)
    fin_cases j <;> simp [pCell] <;> linarith
  have hp_sum : ∀ θ ∈ U, ∑ j : Fin 3, pCell θ j = 1 := fun θ _ ↦ by
    simp [pCell, Fin.sum_univ_three]; ring
  have hp_meas (j : Fin 3) : Measurable (fun θ ↦ pCell θ j) := by
    fin_cases j
    · exact (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurable
    · exact (continuous_const.sub
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).measurable
    · exact (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurable
  have hp_fderiv (j : Fin 3) : HasFDerivAt (fun θ ↦ pCell θ j)
      ((![1, -2, 1] j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) θ₀ := by
    fin_cases j <;> dsimp [pCell]
    · have h1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) + θ.ofLp 0)
          ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) + EuclideanSpace.proj (𝕜 := ℝ) 0) θ₀ :=
        (hasFDerivAt_const (1 / 4 : ℝ) θ₀).add (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
      simpa using h1
    · have h2 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) - 2 * θ.ofLp 0)
          ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) -
            (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) θ₀ :=
        (hasFDerivAt_const (1 / 2 : ℝ) θ₀).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_mul 2)
      simpa [neg_smul] using h2
    · have h3 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) + θ.ofLp 0)
          ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) + EuclideanSpace.proj (𝕜 := ℝ) 0) θ₀ :=
        (hasFDerivAt_const (1 / 4 : ℝ) θ₀).add (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
      simpa using h3
  have hB : groupedScoreMatrix pCell θ₀ = Matrix.of ![![2], ![-2 * √2], ![2]] := by
    ext j a
    obtain rfl : a = 0 := Subsingleton.elim a 0
    rw [groupedScoreMatrix_apply, (hp_fderiv j).fderiv]
    have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp only [pCell, θ₀, WithLp.ofLp_zero, Pi.zero_apply, add_zero, Matrix.of_apply,
        Matrix.cons_val_zero, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, hsingle,
        smul_eq_mul, mul_one]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      norm_num
    · simp only [pCell, θ₀, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, sub_zero, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, FunLike.coe_smul, Pi.smul_apply,
        PiLp.proj_apply, hsingle, smul_eq_mul, mul_one]
      rw [show √(1 / 2 : ℝ) = (√2)⁻¹ by rw [Real.sqrt_div (by positivity), Real.sqrt_one, one_div],
        inv_inv]
      ring
    · simp only [pCell, θ₀, WithLp.ofLp_zero, Pi.zero_apply, add_zero, Matrix.of_apply,
        Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Function.comp_apply,
        Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail, FunLike.coe_smul, Pi.smul_apply,
        PiLp.proj_apply, hsingle, smul_eq_mul, mul_one]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      norm_num
  have hI_eq : groupedFisherMatrix pCell θ₀ = !![16] := by
    ext a b
    obtain rfl : a = 0 := Subsingleton.elim a 0
    obtain rfl : b = 0 := Subsingleton.elim b 0
    simp only [groupedFisherMatrix_def, hB, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.vecHead, Matrix.vecTail]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
    linarith [h2]
  have hI_pos : (groupedFisherMatrix pCell θ₀).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact isSymm_groupedFisherMatrix _ _
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun (i : Fin 1) ↦ by fin_cases i; exact h)
      rw [hI_eq]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero]
      nlinarith [sq_pos_iff.mpr hx0]
  have hC_meas (j : Fin 3) : MeasurableSet (C j) := by
    fin_cases j <;> simp [C, measurableSet_Iic, measurableSet_Ioc, measurableSet_Ioi]
  have hC_disj : Pairwise fun i j : Fin 3 ↦ Disjoint (C i) (C j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [C]
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Iic] at hx1; rw [Set.mem_Ioc] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Iic] at hx1; rw [Set.mem_Ioi] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioc] at hx1; rw [Set.mem_Iic] at hx2; linarith
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioc] at hx1; rw [Set.mem_Ioi] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioi] at hx1; rw [Set.mem_Iic] at hx2; linarith
    · exact Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Set.mem_Ioi] at hx1; rw [Set.mem_Ioc] at hx2; linarith
    · exact absurd rfl hij
  have hQ_eq (j : Fin 3) : Q.real (C j) = pCell θ₀ j := by
    fin_cases j <;> simp [Q, C, pCell, θ₀, Measure.real_def] <;> norm_num
  have hind : iIndepFun X P := ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hX (k : ℕ) : HasLaw (X k) Q P :=
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval_infinitePi (fun _ ↦ Q) k).map_eq⟩
  have hI_inv : (groupedFisherMatrix pCell θ₀)⁻¹ = !![(1 / 16 : ℝ)] := by
    refine Matrix.inv_eq_left_inv ?_; rw [hI_eq]; ext a b; fin_cases a; fin_cases b; norm_num
  have hθ_aem (m : ℕ) : AEMeasurable (θ_hat m) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun _ ↦ (((measurable_from_nat.comp_aemeasurable
        (aemeasurable_ncard_cell (fun k ↦ (hX k).aemeasurable) (hC_meas 0) m)).add
          (measurable_from_nat.comp_aemeasurable
            (aemeasurable_ncard_cell (fun k ↦ (hX k).aemeasurable) (hC_meas 2) m))).sub
          (measurable_from_nat.comp_aemeasurable
            (aemeasurable_ncard_cell (fun k ↦ (hX k).aemeasurable) (hC_meas 1) m))).div_const _)
  have hbah : ∀ ε : ℝ, 0 < ε →
    Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ ‖(m : ℝ).sqrt • (θ_hat m ω - θ₀) -
      (groupedFisherMatrix pCell θ₀)⁻¹.toEuclideanLin
        ((groupedScoreMatrix pCell θ₀).transpose.toEuclideanLin
          (standardizedCellResidual m (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard)
            (pCell θ₀)))‖}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hsm := (Real.sqrt_pos.mpr hm_pos).ne'
    have hzero (ω : ℕ → ℝ) : (m : ℝ).sqrt • (θ_hat m ω - θ₀) -
        (groupedFisherMatrix pCell θ₀)⁻¹.toEuclideanLin
          ((groupedScoreMatrix pCell θ₀).transpose.toEuclideanLin (standardizedCellResidual m
            (fun j ↦ ({k : Fin m | X k ω ∈ C j} : Set (Fin m)).ncard) (pCell θ₀))) = 0 := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hp0 : pCell θ₀ 0 = 1 / 4 := by simp [pCell, θ₀]
      have hp1 : pCell θ₀ 1 = 1 / 2 := by simp [pCell, θ₀]
      have hp2 : pCell θ₀ 2 = 1 / 4 := by simp [pCell, θ₀]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, θ_hat, θ₀, sub_zero,
        Matrix.toLpLin_apply, hI_inv, hB, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Fin.sum_univ_three, Fin.isValue, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
        Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail, standardizedCellResidual_apply,
        hp0, hp1, hp2, PiLp.zero_apply]
      rw [show (m : ℝ) * (1 / 4 : ℝ) = (m : ℝ) / 4 by ring,
        show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring,
        show √((m : ℝ) / 4) = √(m : ℝ) / 2 by
          rw [Real.sqrt_div hm_pos.le, show (4 : ℝ) =
            2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)],
        show √((m : ℝ) / 2) = √(m : ℝ) / √2 by rw [Real.sqrt_div hm_pos.le]]
      have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
      have hm2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm_pos.le
      field_simp [hsm, (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
      rw [h2, hm2]
      ring
    simp_rw [hzero, norm_zero, not_le.mpr hε]
    simp
  have hclt := tendstoInDistribution_pearsonChiSquaredStat_groupedMLE (K := 3) (p := 1) (by omega)
    hU hθ₀ hp_meas (fun j ↦ hp_pos θ₀ hθ₀ j) hp_sum (fun j ↦ (hp_fderiv j).differentiableAt)
    hI_pos hC_meas hC_disj hQ_eq hind hX hθ_aem hbah
  refine ⟨hU, hθ₀, hp_pos, hp_sum, hI_eq, hI_pos, hind, hX, hQ_eq, ?_⟩
  simpa [show (3 : ℝ) - 1 - 1 = 1 by norm_num] using hclt

end ChernoffLehmannCounterexample

end Statistics

end
