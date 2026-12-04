module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyMaximal

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated Littlewood–Paley $g_R$-Function Bounds on the Unit Disc

This module establishes the Hilbert-space-valued truncated Littlewood–Paley $g_R$-function
inequalities on `AddCircle (1 : ℝ)` equipped with its probability Haar measure `unitCircleMeasure`:

1. `gFunSq R F θ = ∫ r in Ioc 0 R, (1 - r) * ‖deriv F (r * e^{2πiθ})‖^2` and
   `gFun R F θ = √(gFunSq R F θ)`.
2. `integral_gFunSq_le`: Hilbert-space $L^2$ identity/bound `∫ gFunSq R G ≤ (1 / 2) * ∫ ‖G‖^2`
   via Parseval and exact Beta radial integration.
3. `exists_integral_gFun_rpow_le`: 1-shot division-free outer-factorization bound
   `∫ (gFun R F)^p ≤ C_p * ∫ ‖F‖^p` for all `0 < p < 2`, uniform over all `0 ≤ R < 1`,
   all `F` holomorphic on `Metric.ball 0 R₀` (`1 < R₀`), and all complex Hilbert spaces `H`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore PolydiscHardyMaximal

namespace PolydiscHardyLittlewood

/-- Squared truncated Littlewood–Paley $g_R$-function
`gFunSq R F θ = ∫_{r ∈ (0, R]} (1 - r) * ‖deriv F (r * e^{2πiθ})‖^2 dr`. -/
noncomputable def gFunSq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℝ) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) : ℝ :=
  ∫ r in Set.Ioc (0 : ℝ) R, (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2

/-- Truncated Littlewood–Paley $g_R$-function `gFun R F θ = sqrt (gFunSq R F θ)`. -/
noncomputable def gFun {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℝ) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) : ℝ :=
  Real.sqrt (gFunSq R F θ)

theorem gFunSq_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℝ) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) :
    gFunSq R F θ =
      ∫ r in Set.Ioc (0 : ℝ) R, (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2 := rfl

theorem gFun_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℝ) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) :
    gFun R F θ = Real.sqrt (gFunSq R F θ) := rfl

@[simp]
theorem gFunSq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : ℂ → H) (θ : AddCircle (1 : ℝ)) : gFunSq 0 F θ = 0 := by
  simp [gFunSq]

@[simp]
theorem gFun_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : ℂ → H) (θ : AddCircle (1 : ℝ)) : gFun 0 F θ = 0 := by
  simp [gFun]

theorem gFunSq_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R : ℝ} (hR : R ≤ 1) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) : 0 ≤ gFunSq R F θ :=
  setIntegral_nonneg measurableSet_Ioc fun _ hr ↦
    mul_nonneg (sub_nonneg.mpr (hr.2.trans hR)) (sq_nonneg _)

theorem gFun_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℝ) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) : 0 ≤ gFun R F θ :=
  Real.sqrt_nonneg _

theorem sq_gFun {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R : ℝ} (hR : R ≤ 1) (F : ℂ → H) (θ : AddCircle (1 : ℝ)) :
    gFun R F θ ^ 2 = gFunSq R F θ :=
  Real.sq_sqrt (gFunSq_nonneg hR F θ)

/-- Continuity of `gFunSq R F` when `F` is holomorphic on `Metric.ball 0 1` and `0 ≤ R < 1`. -/
theorem continuous_gFunSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℂ → H} (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    {R : ℝ} (_hR0 : 0 ≤ R) (hR1 : R < 1) :
    Continuous (gFunSq R F) := by
  have hderiv_cont : ContinuousOn (deriv F) (Metric.closedBall (0 : ℂ) R) := by
    have hAn : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) := hF.analyticOnNhd Metric.isOpen_ball
    exact (hAn.deriv.continuousOn).mono
      (Metric.closedBall_subset_ball hR1)
  have hjoint : ContinuousOn
      (fun p : AddCircle (1 : ℝ) × ℝ ↦
        (1 - p.2) * ‖deriv F ((p.2 : ℂ) * circleChar p.1)‖ ^ 2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) R) := by
    have harg : Continuous (fun p : AddCircle (1 : ℝ) × ℝ ↦
        (p.2 : ℂ) * circleChar p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_circleChar.comp continuous_fst)
    have hmaps : MapsTo (fun p : AddCircle (1 : ℝ) × ℝ ↦ (p.2 : ℂ) * circleChar p.1)
        (Set.univ ×ˢ Set.Icc (0 : ℝ) R) (Metric.closedBall (0 : ℂ) R) := fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hp.2.1, norm_circleChar, mul_one]
      exact hp.2.2
    exact (continuousOn_const.sub continuous_snd.continuousOn).mul
      (((hderiv_cont.comp harg.continuousOn hmaps).norm).pow 2)
  obtain ⟨M, hM⟩ :=
    (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn
      hjoint
  rw [continuous_iff_continuousAt]
  intro θ₀
  refine continuousAt_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_
    (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
  · refine Eventually.of_forall fun θ ↦ ?_
    have hct : ContinuousOn
        (fun r : ℝ ↦ (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2) (Set.Icc 0 R) :=
      hjoint.comp (continuous_const.prodMk continuous_id).continuousOn fun r hr ↦ ⟨trivial, hr⟩
    exact (hct.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Eventually.of_forall fun θ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hM (θ, r) ⟨trivial, hr.1.le, hr.2⟩).trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hct : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2) :=
      continuous_const.mul
        (((hderiv_cont.comp_continuous (continuous_const.mul continuous_circleChar) fun θ ↦ by
          dsimp only [Pi.mul_apply]
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le, norm_circleChar, mul_one]
          exact hr.2).norm).pow 2)
    exact hct.continuousAt

private lemma integral_fourier_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ ψ : AddCircle (1 : ℝ), fourier (T := 1) n ψ ∂unitCircleMeasure = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-n)
  simp only [Pi.single_apply, neg_eq_zero, hn, ↓reduceIte, fourierCoeff, neg_neg, smul_eq_mul,
    mul_one] at hfc
  exact hfc

private lemma integrableOn_radial_deriv_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Q : ℂ → E} (hQ : DifferentiableOn ℂ Q (Metric.ball (0 : ℂ) 1))
    {R : ℝ} (hR1 : R < 1) (θ : AddCircle (1 : ℝ)) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) * ‖deriv Q ((r : ℂ) * circleChar θ)‖ ^ 2)
      (Set.Ioc (0 : ℝ) R) volume := by
  have hc : ContinuousOn (deriv Q) (Metric.closedBall (0 : ℂ) R) :=
    ((hQ.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).mono
      (Metric.closedBall_subset_ball hR1)
  have hct : ContinuousOn (fun r : ℝ ↦ (1 - r) * ‖deriv Q ((r : ℂ) * circleChar θ)‖ ^ 2)
      (Set.Icc (0 : ℝ) R) :=
    (continuousOn_const.sub continuousOn_id).mul
      (((hc.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
        fun r hr ↦ by
          dsimp only [Pi.mul_apply]
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]; exact hr.2).norm).pow 2)
  exact hct.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- Parseval identity on `AddCircle (1 : ℝ)` for an absolutely convergent Hilbert-space-valued
analytic Fourier series `f(θ) = ∑' n, e^{2πinθ} • b n`. -/
private lemma hasSum_integral_norm_sq_of_hasSum_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {b : ℕ → H} {f : AddCircle (1 : ℝ) → H}
    (hb : Summable (fun n ↦ ‖b n‖))
    (hf : ∀ θ : AddCircle (1 : ℝ), HasSum (fun n : ℕ ↦ circleChar θ ^ n • b n) (f θ)) :
    HasSum (fun n : ℕ ↦ ‖b n‖ ^ 2)
      (∫ θ : AddCircle (1 : ℝ), ‖f θ‖ ^ 2 ∂unitCircleMeasure) := by
  let S : ℕ → AddCircle (1 : ℝ) → H := fun N θ ↦
    ∑ n ∈ Finset.range N, circleChar θ ^ n • b n
  have hSN_int : ∀ N : ℕ,
      ∫ θ : AddCircle (1 : ℝ), ‖S N θ‖ ^ 2 ∂unitCircleMeasure =
        ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 := by
    intro N
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        ‖S N θ‖ ^ 2 =
          (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
              inner ℂ (b m) (b n)).re := fun θ ↦ by
      have hinner : ((‖S N θ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (S N θ) (S N θ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [← Complex.ofReal_re (‖S N θ‖ ^ 2), hinner]
      congr 1
      dsimp only [S]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [inner_smul_left, inner_smul_right]; ring
    simp_rw [hpt]
    have hint_c : Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            inner ℂ (b m) (b n)) unitCircleMeasure :=
      (continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun n _ ↦
        ((continuous_circleChar.pow n).mul
          (Complex.continuous_conj.comp (continuous_circleChar.pow m))).mul
          continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm :
        (∫ θ : AddCircle (1 : ℝ),
          (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
              inner ℂ (b m) (b n)).re ∂unitCircleMeasure) =
        (∫ θ : AddCircle (1 : ℝ),
          (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
              inner ℂ (b m) (b n)) ∂unitCircleMeasure).re :=
      Complex.reCLM.integral_comp_comm hint_c
    rw [hcomm]
    have hsum_int :
        (∫ θ : AddCircle (1 : ℝ),
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
              inner ℂ (b m) (b n) ∂unitCircleMeasure) =
        ∑ m ∈ Finset.range N, ((‖b m‖ ^ 2 : ℝ) : ℂ) := by
      have ho : ∀ m ∈ Finset.range N, Integrable (fun θ : AddCircle (1 : ℝ) ↦
          ∑ n ∈ Finset.range N,
            (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
              inner ℂ (b m) (b n)) unitCircleMeasure := fun m _ ↦
        (continuous_finsetSum _ fun n _ ↦
          ((continuous_circleChar.pow n).mul
            (Complex.continuous_conj.comp (continuous_circleChar.pow m))).mul
            continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ ho]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hi : ∀ n ∈ Finset.range N, Integrable (fun θ : AddCircle (1 : ℝ) ↦
          (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
            inner ℂ (b m) (b n)) unitCircleMeasure := fun n _ ↦
        (((continuous_circleChar.pow n).mul
          (Complex.continuous_conj.comp (continuous_circleChar.pow m))).mul
          continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ hi]
      have hterm : ∀ n ∈ Finset.range N,
          (∫ θ : AddCircle (1 : ℝ),
            (circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m)) *
              inner ℂ (b m) (b n) ∂unitCircleMeasure) =
          if n = m then ((‖b m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ ↦ by
        rw [integral_mul_const]
        have hchar : ∀ θ : AddCircle (1 : ℝ),
            circleChar θ ^ n * starRingEnd ℂ (circleChar θ ^ m) =
              fourier (T := 1) ((n : ℤ) - m) θ := fun θ ↦ by
          rw [← Complex.star_def, star_pow, ← circleChar_inv, inv_pow, ← circleChar_zpow,
            sub_eq_add_neg, zpow_add₀ (circleChar_ne_zero θ), zpow_neg, zpow_natCast, zpow_natCast]
        simp_rw [hchar]
        by_cases hnm : n = m
        · subst hnm
          simp only [sub_self, fourier_zero, integral_const, probReal_univ, one_smul, one_mul,
            ↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
        · have hne : (n : ℤ) - m ≠ 0 := by omega
          rw [integral_fourier_eq_zero hne, zero_mul]
          simp [hnm]
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_eq_single m (fun n _ hne ↦ by simp [hne]) (fun hnot ↦ absurd hm hnot)]
      simp
    rw [hsum_int, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
  simp_rw [← hSN_int]
  set B : ℝ := (∑' n : ℕ, ‖b n‖) ^ 2
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
  · intro N
    exact ((continuous_finsetSum _ fun n _ ↦
      (continuous_circleChar.pow n).smul continuous_const).norm.pow 2).aestronglyMeasurable
  · intro N
    refine Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖S N θ‖ ≤ ∑' n : ℕ, ‖b n‖ := by
      calc
        ‖S N θ‖ ≤ ∑ n ∈ Finset.range N, ‖circleChar θ ^ n • b n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖b n‖ := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [norm_smul, norm_pow, norm_circleChar, one_pow, one_mul]
        _ ≤ ∑' n : ℕ, ‖b n‖ := hb.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · refine Eventually.of_forall fun θ ↦ ?_
    exact ((hf θ).tendsto_sum_nat.norm).pow 2

/-- **Hilbert-space $L^2$ truncated Littlewood–Paley $g_R$-function bound**: for every `G : ℂ → H`
holomorphic on `Metric.ball 0 1` and continuous on `Metric.closedBall 0 1`, and every `0 ≤ R < 1`,
`∫ gFunSq R G ≤ (1 / 2) * ∫ ‖G‖^2`. -/
theorem integral_gFunSq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : ℂ → H}
    (hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1))
    (hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∫ θ : AddCircle (1 : ℝ), gFunSq R G θ ∂unitCircleMeasure ≤
      (1 / 2 : ℝ) * ∫ θ : AddCircle (1 : ℝ), ‖G (circleChar θ)‖ ^ 2 ∂unitCircleMeasure := by
  let a : ℕ → H := fun n ↦
    Complex.holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ G (z 0)) (fun _ ↦ 0) (fun _ ↦ n)
  have hG1 : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ G (z 0))
      {z : Fin 1 → ℂ | ‖z 0‖ < 1} :=
    hG_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hz
  have hopen1 : IsOpen {z : Fin 1 → ℂ | ‖z 0‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const
  -- Cauchy bound + Taylor series on every ball 0 ρ with 0 < ρ < 1
  have htaylor : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖a n‖ ≤ M * ρ⁻¹ ^ n) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ρ, HasSum (fun n : ℕ ↦ z ^ n • a n) (G z)) := by
    intro ρ hρ0 hρ1
    have hsub : (Set.univ.pi fun _ : Fin 1 ↦ Metric.closedBall (0 : ℂ) ρ) ⊆
        {z : Fin 1 → ℂ | ‖z 0‖ < 1} := fun z hz ↦ by
      have h0 := hz 0 trivial
      rw [Metric.mem_closedBall, dist_zero_right] at h0
      exact lt_of_le_of_lt h0 hρ1
    have hK : IsCompact (Set.univ.pi fun _ : Fin 1 ↦ Metric.sphere (0 : ℂ) ρ) :=
      isCompact_univ_pi fun _ ↦ isCompact_sphere 0 ρ
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
      (hG1.continuousOn.mono ((Set.pi_mono fun _ _ ↦ Metric.sphere_subset_closedBall).trans hsub))
    refine ⟨⟨max M₀ 0, le_max_right _ _, fun n ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have hb := Complex.norm_holomorphicTaylorCoeff_le (M := max M₀ 0) hopen1 hG1
        (fun _ ↦ hρ0) hsub (fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)) (fun _ ↦ n)
      simpa [a, inv_pow] using hb
    · have hz1 : (fun _ : Fin 1 ↦ z) ∈ Set.univ.pi (fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) ρ) := by
        intro _ _; exact hz
      have hs := Complex.hasSum_holomorphicTaylorCoeff hopen1 hG1 (fun _ ↦ hρ0) hsub hz1
      let e : ℕ ≃ (Fin 1 → ℕ) :=
        { toFun := fun n _ ↦ n
          invFun := fun α ↦ α 0
          left_inv := fun _ ↦ rfl
          right_inv := fun α ↦ funext fun i ↦ by fin_cases i; rfl }
      refine (e.hasSum_iff.mpr hs).congr_fun fun n ↦ ?_
      simp [e, a]
  -- Bound ∑' n, ‖a (n + 1)‖^2 ≤ ∫ ‖G‖^2 via Parseval on radius s → 1⁻
  have hsum_a_le :
      Summable (fun n : ℕ ↦ ‖a (n + 1)‖ ^ 2) ∧
      ∑' n : ℕ, ‖a (n + 1)‖ ^ 2 ≤
        ∫ θ : AddCircle (1 : ℝ), ‖G (circleChar θ)‖ ^ 2 ∂unitCircleMeasure := by
    have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ‖a (n + 1)‖ ^ 2 ≤
          ∫ θ : AddCircle (1 : ℝ), ‖G (circleChar θ)‖ ^ 2 ∂unitCircleMeasure := by
      intro N
      let s : ℕ → ℝ := fun k ↦ 1 - (k + 2 : ℝ)⁻¹
      have hs0 : ∀ k, 0 < s k := fun k ↦ by
        dsimp [s]; have : (k + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
      have hs1 : ∀ k, s k < 1 := fun k ↦ by
        dsimp [s]; have hinv : (0 : ℝ) < (k + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity); linarith
      have hs_tend : Tendsto s atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      have hk_bound : ∀ k : ℕ,
          ∑ n ∈ Finset.range N, (s k) ^ (2 * (n + 1)) * ‖a (n + 1)‖ ^ 2 ≤
            ∫ θ : AddCircle (1 : ℝ), ‖G ((s k : ℂ) * circleChar θ)‖ ^ 2 ∂unitCircleMeasure := by
        intro k
        set ρk : ℝ := (s k + 1) / 2
        have hρk0 : 0 < ρk := by dsimp [ρk]; linarith [hs0 k]
        have hρk1 : ρk < 1 := by dsimp [ρk]; linarith [hs1 k]
        have hsk_lt : s k < ρk := by dsimp [ρk]; linarith [hs1 k]
        obtain ⟨⟨Mk, hMk, hca⟩, hser⟩ := htaylor hρk0 hρk1
        have hb_sum : Summable (fun n : ℕ ↦ ‖(s k : ℂ) ^ n • a n‖) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            ((summable_geometric_of_lt_one (div_nonneg (hs0 k).le hρk0.le)
              ((div_lt_one hρk0).mpr hsk_lt)).mul_left Mk)
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hs0 k).le]
          calc
            (s k) ^ n * ‖a n‖ ≤ (s k) ^ n * (Mk * ρk⁻¹ ^ n) :=
              mul_le_mul_of_nonneg_left (hca n) (pow_nonneg (hs0 k).le n)
            _ = Mk * (s k / ρk) ^ n := by rw [div_pow, inv_pow]; ring
        have hpars := hasSum_integral_norm_sq_of_hasSum_pow hb_sum fun θ ↦ by
          have hmem : (s k : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) ρk := by
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hs0 k).le, norm_circleChar, mul_one]
            exact hsk_lt
          refine (hser _ hmem).congr_fun fun n ↦ ?_
          rw [mul_pow, smul_smul, mul_comm]
        have hle_tot : ∑ m ∈ Finset.range (N + 1), ‖(s k : ℂ) ^ m • a m‖ ^ 2 ≤
            ∫ θ : AddCircle (1 : ℝ), ‖G ((s k : ℂ) * circleChar θ)‖ ^ 2 ∂unitCircleMeasure :=
          hpars.summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _) |>.trans_eq hpars.tsum_eq
        refine le_trans ?_ hle_tot
        rw [Finset.sum_range_succ']
        have hle_shift : ∑ n ∈ Finset.range N, (s k) ^ (2 * (n + 1)) * ‖a (n + 1)‖ ^ 2 =
            ∑ n ∈ Finset.range N, ‖(s k : ℂ) ^ (n + 1) • a (n + 1)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hs0 k).le, mul_pow,
            ← pow_mul, mul_comm (n + 1) 2]
        rw [hle_shift]
        linarith [sq_nonneg ‖(s k : ℂ) ^ 0 • a 0‖]
      have hlhs_tend : Tendsto
          (fun k : ℕ ↦ ∑ n ∈ Finset.range N, (s k) ^ (2 * (n + 1)) * ‖a (n + 1)‖ ^ 2)
          atTop (𝓝 (∑ n ∈ Finset.range N, ‖a (n + 1)‖ ^ 2)) := by
        simpa only [one_pow, one_mul] using
          tendsto_finsetSum (Finset.range N) fun n _ ↦
            (hs_tend.pow (2 * (n + 1))).mul_const (‖a (n + 1)‖ ^ 2)
      obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG_cont
      have hrhs_tend : Tendsto
          (fun k : ℕ ↦ ∫ θ : AddCircle (1 : ℝ), ‖G ((s k : ℂ) * circleChar θ)‖ ^ 2
            ∂unitCircleMeasure)
          atTop (𝓝 (∫ θ : AddCircle (1 : ℝ), ‖G (circleChar θ)‖ ^ 2 ∂unitCircleMeasure)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (max Mb 0) ^ 2) ?_
          (integrable_const _) ?_ ?_
        · intro k
          exact ((hG_cont.comp_continuous (continuous_const.mul continuous_circleChar) fun θ ↦ by
            dsimp only [Pi.mul_apply]
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hs0 k).le, norm_circleChar, mul_one]
            exact (hs1 k).le).norm.pow 2).aestronglyMeasurable
        · intro k
          refine Eventually.of_forall fun θ ↦ ?_
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hmem : (s k : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hs0 k).le, norm_circleChar, mul_one]
            exact (hs1 k).le
          exact pow_le_pow_left₀ (norm_nonneg _) ((hMb _ hmem).trans (le_max_left _ _)) 2
        · refine Eventually.of_forall fun θ ↦ ?_
          have harg : Tendsto (fun k : ℕ ↦ (s k : ℂ) * circleChar θ) atTop
              (𝓝[Metric.closedBall (0 : ℂ) 1] (circleChar θ)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
              (Eventually.of_forall fun k ↦ by
                rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hs0 k).le, norm_circleChar, mul_one]
                exact (hs1 k).le)
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hs_tend).mul_const
              (circleChar θ)
          exact (((hG_cont (circleChar θ) (by simp)).tendsto.comp harg).norm).pow 2
      exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hk_bound)
    exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart,
      Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart⟩
  -- Power series of deriv G on closedBall 0 R via hasDerivAt_tsum_of_isPreconnected
  set ρ₁ : ℝ := (R + 1) / 2
  set ρ₂ : ℝ := (ρ₁ + 1) / 2
  have hR_lt_ρ₁ : R < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := by dsimp [ρ₂, ρ₁]; linarith
  have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂, ρ₁]; linarith
  have hρ₂_lt_one : ρ₂ < 1 := by dsimp [ρ₂, ρ₁]; linarith
  obtain ⟨⟨M₂, hM₂, hca₂⟩, hser₂⟩ := htaylor hρ₂_pos hρ₂_lt_one
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * ρ₁ ^ (n - 1) * (M₂ * ρ₂⁻¹ ^ n)
  have hu_sum : Summable u := by
    have hq_lt : ‖ρ₁ / ρ₂‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg hρ₁_pos.le hρ₂_pos.le)]
      exact (div_lt_one hρ₂_pos).mpr hρ₁_lt_ρ₂
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (ρ₁ / ρ₂) ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_lt
    refine Summable.of_nonneg_of_le (fun n ↦ by dsimp [u]; positivity) (fun n ↦ ?_)
      (h1.mul_left (M₂ / ρ₁))
    rcases n with _ | m
    · simp [u]
    · dsimp only [u]
      rw [Nat.add_sub_cancel, div_pow ρ₁ ρ₂, inv_pow, pow_succ ρ₁ m]
      have hρ₁_ne : ρ₁ ≠ 0 := hρ₁_pos.ne'
      have hρ₂_ne : ρ₂ ≠ 0 := hρ₂_pos.ne'
      refine le_of_eq ?_
      field_simp [hρ₁_ne, hρ₂_ne]
  have hderiv_ser : ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      HasSum (fun n : ℕ ↦ (((n + 1 : ℂ) * z ^ n)) • a (n + 1)) (deriv G z) := by
    intro z hz
    have htsum_eq : Set.EqOn (fun w ↦ ∑' n : ℕ, w ^ n • a n) G (Metric.ball (0 : ℂ) ρ₁) :=
      fun w hw ↦ (hser₂ w (Metric.ball_subset_ball hρ₁_lt_ρ₂.le hw)).tsum_eq
    have hhd := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball (0 : ℂ) ρ₁).isPreconnected
      (fun n y _ ↦ (hasDerivAt_pow n y).smul_const (a n))
      (fun n y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
        dsimp [u]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg y) hy.le (n - 1)) (Nat.cast_nonneg n))
          (hca₂ n) (norm_nonneg _) (by positivity))
      (Metric.mem_ball_self hρ₁_pos)
      (hser₂ 0 (Metric.mem_ball_self hρ₂_pos)).summable hz
    have hderiv_eq : deriv G z = ∑' n : ℕ, (((n : ℂ) * z ^ (n - 1)) • a n) := by
      have hcongr : deriv (fun w ↦ ∑' n : ℕ, w ^ n • a n) z = deriv G z :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) htsum_eq)
      rw [← hcongr, hhd.deriv]
    have hsum_d : Summable (fun n : ℕ ↦ (((n : ℂ) * z ^ (n - 1)) • a n)) := by
      refine Summable.of_norm_bounded hu_sum fun n ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
      dsimp [u]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg z) hz.le (n - 1)) (Nat.cast_nonneg n))
        (hca₂ n) (norm_nonneg _) (by positivity)
    have hsum_d_has : HasSum (fun n : ℕ ↦ (((n : ℂ) * z ^ (n - 1)) • a n)) (deriv G z) := by
      rw [hderiv_eq]; exact hsum_d.hasSum
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum_d_has
    simpa [Finset.sum_range_one] using hshift
  -- Parseval for deriv G on each circle of radius r ∈ [0, R]
  have hderiv_pars : ∀ r ∈ Set.Icc (0 : ℝ) R,
      HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2 * r ^ (2 * n)) * ‖a (n + 1)‖ ^ 2)
        (∫ θ : AddCircle (1 : ℝ), ‖deriv G ((r : ℂ) * circleChar θ)‖ ^ 2
          ∂unitCircleMeasure) := by
    intro r hr
    have hb_sum : Summable (fun n : ℕ ↦ ‖(((n + 1 : ℂ) * (r : ℂ) ^ n)) • a (n + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_nat_add_iff 1).mpr hu_sum)
      rw [norm_smul, norm_mul,
        show ‖((n + 1 : ℂ))‖ = (n + 1 : ℝ) by
          rw [← Nat.cast_succ, Complex.norm_natCast]; push_cast; rfl,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1]
      dsimp [u]
      rw [Nat.cast_add, Nat.cast_one]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr.1 (hr.2.trans hR_lt_ρ₁.le) n) (by positivity))
        (hca₂ (n + 1)) (norm_nonneg _) (by positivity)
    have hp := hasSum_integral_norm_sq_of_hasSum_pow hb_sum fun θ ↦ by
      have hmem : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) ρ₁ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
        exact hr.2.trans_lt hR_lt_ρ₁
      refine (hderiv_ser _ hmem).congr_fun fun n ↦ ?_
      rw [mul_pow, smul_smul]; congr 1; ring
    refine hp.congr_fun fun n ↦ ?_
    rw [norm_smul, norm_mul,
      show ‖((n + 1 : ℂ))‖ = (n + 1 : ℝ) by
        rw [← Nat.cast_succ, Complex.norm_natCast]; push_cast; rfl,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow, mul_pow, ← pow_mul,
      mul_comm n 2]
  -- Fubini on AddCircle 1 × Ioc 0 R + exchange sum and radial integral
  have hderiv_cont : ContinuousOn (deriv G) (Metric.closedBall (0 : ℂ) R) :=
    ((hG_diff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).mono
      (Metric.closedBall_subset_ball hR1)
  have hprod_int : Integrable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦
        (1 - p.2) * ‖deriv G ((p.2 : ℂ) * circleChar p.1)‖ ^ 2)
      (unitCircleMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) R))) := by
    have hcont_on : ContinuousOn
        (fun p : AddCircle (1 : ℝ) × ℝ ↦
          (1 - p.2) * ‖deriv G ((p.2 : ℂ) * circleChar p.1)‖ ^ 2)
        (Set.univ ×ˢ Set.Icc (0 : ℝ) R) := by
      have harg : Continuous (fun p : AddCircle (1 : ℝ) × ℝ ↦
          (p.2 : ℂ) * circleChar p.1) :=
        (Complex.continuous_ofReal.comp continuous_snd).mul
          (continuous_circleChar.comp continuous_fst)
      have hmaps : MapsTo (fun p : AddCircle (1 : ℝ) × ℝ ↦ (p.2 : ℂ) * circleChar p.1)
          (Set.univ ×ˢ Set.Icc (0 : ℝ) R) (Metric.closedBall (0 : ℂ) R) := fun p hp ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hp.2.1, norm_circleChar, mul_one]
        exact hp.2.2
      exact (continuousOn_const.sub continuous_snd.continuousOn).mul
        (((hderiv_cont.comp harg.continuousOn hmaps).norm).pow 2)
    obtain ⟨Mp, hMp⟩ :=
      (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn
        hcont_on
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hprod_eq : (unitCircleMeasure.prod volume).restrict (Set.univ ×ˢ Set.Ioc (0 : ℝ) R) =
        unitCircleMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) R)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine Integrable.mono' (integrable_const (max Mp 0)) ?_ ?_
    · have hmeas : MeasurableSet ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ Set.Ioc (0 : ℝ) R) :=
        MeasurableSet.univ.prod measurableSet_Ioc
      have haesm : AEStronglyMeasurable
          (fun p : AddCircle (1 : ℝ) × ℝ ↦
            (1 - p.2) * ‖deriv G ((p.2 : ℂ) * circleChar p.1)‖ ^ 2)
          ((unitCircleMeasure.prod volume).restrict (Set.univ ×ˢ Set.Ioc (0 : ℝ) R)) :=
        (hcont_on.mono (Set.prod_mono Subset.rfl Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          hmeas
      rwa [hprod_eq] at haesm
    · have hmem_ae : ∀ᵐ p ∂(unitCircleMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) R))),
          p.2 ∈ Set.Ioc (0 : ℝ) R := by
        rw [← hprod_eq]
        have hmeas : MeasurableSet ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ Set.Ioc (0 : ℝ) R) :=
          MeasurableSet.univ.prod measurableSet_Ioc
        filter_upwards [ae_restrict_mem hmeas] with p hp
        exact hp.2
      filter_upwards [hmem_ae] with p hp
      exact (hMp p ⟨trivial, hp.1.le, hp.2⟩).trans (le_max_left _ _)
  have hfubini :
      ∫ θ : AddCircle (1 : ℝ), gFunSq R G θ ∂unitCircleMeasure =
        ∫ r in Set.Ioc (0 : ℝ) R, (1 - r) *
          (∫ θ : AddCircle (1 : ℝ), ‖deriv G ((r : ℂ) * circleChar θ)‖ ^ 2
            ∂unitCircleMeasure) := by
    simp_rw [gFunSq_def]
    rw [integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [integral_const_mul]
  have hu2_sum : Summable (fun n : ℕ ↦ (u (n + 1)) ^ 2) := by
    have hu1 : Summable (fun n : ℕ ↦ u (n + 1)) := (summable_nat_add_iff 1).mpr hu_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (hu1.mul_left (max (∑' k, u (k + 1)) 1))
    have hnn : 0 ≤ u (n + 1) := by dsimp [u]; positivity
    have hle : u (n + 1) ≤ max (∑' k, u (k + 1)) 1 :=
      (hu1.le_tsum n fun _ _ ↦ by dsimp [u]; positivity).trans (le_max_left _ _)
    nlinarith
  have htsum_rad : HasSum
      (fun n : ℕ ↦
        (∫ r in Set.Ioc (0 : ℝ) R, (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n))) *
          ‖a (n + 1)‖ ^ 2)
      (∫ r in Set.Ioc (0 : ℝ) R, (1 - r) *
        (∫ θ : AddCircle (1 : ℝ), ‖deriv G ((r : ℂ) * circleChar θ)‖ ^ 2
          ∂unitCircleMeasure)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hhs := hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) R))
      (F := fun (n : ℕ) (r : ℝ) ↦ (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n) * ‖a (n + 1)‖ ^ 2))
      (fun (n : ℕ) _ ↦ (u (n + 1)) ^ 2)
      (fun n ↦ (by fun_prop : Continuous fun r : ℝ ↦
        (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n) * ‖a (n + 1)‖ ^ 2)).aestronglyMeasurable)
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have h1r : 1 - r ≤ 1 := by linarith [hr.1]
        have hnn : 0 ≤ (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n) * ‖a (n + 1)‖ ^ 2) :=
          mul_nonneg (by linarith [hr.2, hR1])
            (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr.1.le _)) (sq_nonneg _))
        rw [Real.norm_of_nonneg hnn]
        have hterm_le : (n + 1 : ℝ) * r ^ n * ‖a (n + 1)‖ ≤ u (n + 1) := by
          dsimp [u]
          rw [Nat.cast_add, Nat.cast_one]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hr.1.le (hr.2.trans hR_lt_ρ₁.le) n) (by positivity))
            (hca₂ (n + 1)) (norm_nonneg _) (by positivity)
        have hsq : (n + 1 : ℝ) ^ 2 * r ^ (2 * n) * ‖a (n + 1)‖ ^ 2 ≤ (u (n + 1)) ^ 2 := by
          have : ((n + 1 : ℝ) * r ^ n * ‖a (n + 1)‖) ^ 2 =
              (n + 1 : ℝ) ^ 2 * r ^ (2 * n) * ‖a (n + 1)‖ ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2]
          rw [← this]
          exact pow_le_pow_left₀
            (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr.1.le n)) (norm_nonneg _))
            hterm_le 2
        have hpos_f : 0 ≤ (n + 1 : ℝ) ^ 2 * r ^ (2 * n) * ‖a (n + 1)‖ ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr.1.le _)) (sq_nonneg _)
        nlinarith)
      (Eventually.of_forall fun _ ↦ hu2_sum)
      (integrable_const _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact (hderiv_pars r ⟨hr.1.le, hr.2⟩).mul_left (1 - r))
    refine hhs.congr_fun fun n ↦ ?_
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
  have hbeta : ∀ n : ℕ,
      ∫ r in Set.Ioc (0 : ℝ) R, (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n)) ≤ 1 / 2 := by
    intro n
    have hint1 : IntegrableOn (fun r : ℝ ↦ (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n)))
        (Set.Ioc (0 : ℝ) 1) volume :=
      ((continuous_const.sub continuous_id).mul
        (continuous_const.mul (continuous_id.pow (2 * n)))).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    have hmono : ∫ r in Set.Ioc (0 : ℝ) R, (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n)) ≤
        ∫ r in Set.Ioc (0 : ℝ) 1, (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n)) :=
      setIntegral_mono_set hint1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
          mul_nonneg (sub_nonneg.mpr hr.2) (mul_nonneg (by positivity) (pow_nonneg hr.1.le _)))
        (Eventually.of_forall fun r hr ↦ ⟨hr.1, hr.2.trans hR1.le⟩)
    have hval : ∫ r in Set.Ioc (0 : ℝ) 1, (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n)) =
        (n + 1 : ℝ) ^ 2 * (1 / (2 * n + 1 : ℝ) - 1 / (2 * n + 2 : ℝ)) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hrew : ∀ r : ℝ, (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n)) =
          (n + 1 : ℝ) ^ 2 * (r ^ (2 * n) - r ^ (2 * n + 1)) := fun r ↦ by
        rw [pow_succ]; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((continuous_pow (2 * n)).intervalIntegrable 0 1)
          ((continuous_pow (2 * n + 1)).intervalIntegrable 0 1),
        integral_pow, integral_pow]
      have h0a : (0 : ℝ) ^ (2 * n + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      have h0b : (0 : ℝ) ^ (2 * n + 1 + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      rw [one_pow, one_pow, h0a, h0b, sub_zero]
      push_cast; ring
    have hle_half : (n + 1 : ℝ) ^ 2 * (1 / (2 * n + 1 : ℝ) - 1 / (2 * n + 2 : ℝ)) ≤ 1 / 2 := by
      have hpos1 : (0 : ℝ) < 2 * n + 1 := by positivity
      have hpos2 : (0 : ℝ) < 2 * n + 2 := by positivity
      have hsimp : (n + 1 : ℝ) ^ 2 * (1 / (2 * n + 1 : ℝ) - 1 / (2 * n + 2 : ℝ)) =
          (n + 1 : ℝ) / (2 * (2 * n + 1 : ℝ)) := by
        field_simp [hpos1.ne', hpos2.ne']; ring
      rw [hsimp, div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    linarith
  rw [hfubini, ← htsum_rad.tsum_eq]
  calc
    ∑' n : ℕ,
        (∫ r in Set.Ioc (0 : ℝ) R, (1 - r) * ((n + 1 : ℝ) ^ 2 * r ^ (2 * n))) * ‖a (n + 1)‖ ^ 2
        ≤ ∑' n : ℕ, (1 / 2 : ℝ) * ‖a (n + 1)‖ ^ 2 :=
          Summable.tsum_le_tsum
            (fun n ↦ mul_le_mul_of_nonneg_right (hbeta n) (sq_nonneg _))
            htsum_rad.summable (hsum_a_le.1.mul_left _)
    _ = (1 / 2 : ℝ) * ∑' n : ℕ, ‖a (n + 1)‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / 2 : ℝ) * ∫ θ : AddCircle (1 : ℝ), ‖G (circleChar θ)‖ ^ 2 ∂unitCircleMeasure :=
          mul_le_mul_of_nonneg_left hsum_a_le.2 (by positivity)

/-- **1-shot Hilbert-space Littlewood–Paley $g_R$-function inequality for all `0 < p < 2`**,
proved via division-free outer factorization `deriv F = ((2-p)/p) (deriv H₀) K + h (deriv G)`,
radial maximal theorem, and the $L^2$ $g_R$-function bound. Uniform over all `0 ≤ R < 1`, all
`F` holomorphic on `Metric.ball 0 R₀` (`1 < R₀`), and all complex Hilbert spaces `H`. -/
theorem exists_integral_gFun_rpow_le {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {F : ℂ → H} {R₀ : ℝ} (_hR₀ : 1 < R₀)
      (_hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) R₀)) {R : ℝ} (_hR0 : 0 ≤ R) (_hR1 : R < 1),
      ∫ θ : AddCircle (1 : ℝ), gFun R F θ ^ p ∂unitCircleMeasure ≤
        C * ∫ θ : AddCircle (1 : ℝ), ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure := by
  set α : ℝ := (2 - p) / p
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp2) hp0
  set C₁ : ℝ := (2 : ℝ) ^ p * (Real.sqrt 2 * α) ^ p
  set C₂ : ℝ := (2 : ℝ) ^ p * (Real.sqrt 2) ^ p
  set C : ℝ := (C₁ + C₂) * (1 / 2 + 131072)
  refine ⟨C, by positivity, fun {H} _ _ _ {F} {R₀} hR₀ hF {R} hR0 hR1 ↦ ?_⟩
  have hF_ball : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    hF.mono (Metric.ball_subset_ball hR₀.le)
  have hF_closed : ContinuousOn F (Metric.closedBall (0 : ℂ) 1) :=
    hF.continuousOn.mono (Metric.closedBall_subset_ball hR₀)
  have hF_circ_smooth : ContDiff ℝ 2 (fun x : ℝ ↦ F (circleChar (x : AddCircle (1 : ℝ)))) := by
    have hAn : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) R₀) :=
      hF.analyticOnNhd Metric.isOpen_ball
    have hF_cd : ContDiffOn ℝ 2 F (Metric.ball (0 : ℂ) R₀) :=
      ((hAn.contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
    have hexp_cd : ContDiff ℝ 2 (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) :=
      (Complex.contDiff_exp (n := 2) : ContDiff ℂ 2 Complex.exp).restrict_scalars ℝ |>.comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have hmaps : ∀ x : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ∈ Metric.ball (0 : ℂ) R₀ := fun x ↦ by
      rw [Metric.mem_ball, dist_zero_right, ← circleChar_coe_real, norm_circleChar]
      exact hR₀
    simpa only [Function.comp_def, ← circleChar_coe_real] using hF_cd.comp_contDiff hexp_cd hmaps
  -- Step 1: regularized ε-bound via division-free outer factorization
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      ∫ θ : AddCircle (1 : ℝ), gFun R F θ ^ p ∂unitCircleMeasure ≤
        C * ∫ θ : AddCircle (1 : ℝ), (‖F (circleChar θ)‖ ^ 2 + ε ^ 2) ^ (p / 2)
          ∂unitCircleMeasure := by
    intro ε hε
    let u : AddCircle (1 : ℝ) → ℝ := fun ψ ↦ Real.sqrt (‖F (circleChar ψ)‖ ^ 2 + ε ^ 2)
    have hu_pos : ∀ ψ, 0 < u ψ := fun ψ ↦ Real.sqrt_pos.mpr (by positivity)
    have hu_smooth : ContDiff ℝ 2 (fun x : ℝ ↦ u x) :=
      ((hF_circ_smooth.norm_sq ℂ).add contDiff_const).sqrt fun _ ↦ by positivity
    let H₀ : ℂ → ℂ := outerFun u (p / 2)
    let h : ℂ → ℂ := outerFun u (1 - p / 2)
    let G : ℂ → H := fun z ↦ outerFun u (p / 2 - 1) z • F z
    let K : ℂ → H := fun z ↦ outerFun u (-p / 2) z • F z
    obtain ⟨hH₀_diff, hH₀_cont⟩ := outerFun_differentiableOn hu_pos hu_smooth (p / 2)
    obtain ⟨hh_diff, hh_cont⟩ := outerFun_differentiableOn hu_pos hu_smooth (1 - p / 2)
    obtain ⟨hm1_diff, hm1_cont⟩ := outerFun_differentiableOn hu_pos hu_smooth (p / 2 - 1)
    obtain ⟨hm2_diff, hm2_cont⟩ := outerFun_differentiableOn hu_pos hu_smooth (-p / 2)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := hm1_diff.smul hF_ball
    have hG_cont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1) := hm1_cont.smul hF_closed
    have hK_diff : DifferentiableOn ℂ K (Metric.ball (0 : ℂ) 1) := hm2_diff.smul hF_ball
    have hK_cont : ContinuousOn K (Metric.closedBall (0 : ℂ) 1) := hm2_cont.smul hF_closed
    -- Exact division-free derivative identity on ball 0 1
    have hderiv_id : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv F z = (α : ℂ) • (deriv H₀ z • K z) + h z • deriv G z := by
      intro z hz
      have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
      have hF_eq : Set.EqOn F (fun w ↦ h w • G w) (Metric.ball (0 : ℂ) 1) := fun w _ ↦ by
        dsimp only [h, G]
        rw [smul_smul, outerFun_mul_outerFun, show (1 - p / 2) + (p / 2 - 1) = 0 by ring,
          outerFun_zero_param, one_smul]
      have hhd_h : HasDerivAt h (deriv h z) z := (hh_diff.differentiableAt hnhds).hasDerivAt
      have hhd_G : HasDerivAt G (deriv G z) z := (hG_diff.differentiableAt hnhds).hasDerivAt
      have hprod := hhd_h.smul hhd_G
      have hEq : deriv F z = deriv h z • G z + h z • deriv G z := by
        rw [(Filter.eventuallyEq_of_mem hnhds hF_eq).deriv_eq,
          show (fun w ↦ h w • G w) = h • G from rfl, hprod.deriv, add_comm]
      rw [hEq]
      congr 1
      dsimp only [h, H₀, G, K]
      rw [deriv_outerFun hu_pos hu_smooth (1 - p / 2) hz,
        deriv_outerFun hu_pos hu_smooth (p / 2) hz,
        smul_smul, smul_smul, smul_smul, mul_assoc, outerFun_mul_outerFun,
        show (1 - p / 2) + (p / 2 - 1) = 0 by ring, outerFun_zero_param, mul_one,
        mul_assoc, mul_assoc, outerFun_mul_outerFun, show p / 2 + -p / 2 = 0 by ring,
        outerFun_zero_param, mul_one]
      congr 1
      dsimp only [α]
      push_cast
      have hpne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
      field_simp [hpne]
    -- Pointwise g_R(F) bound in ℝ≥0∞
    have hpt_g : ∀ θ : AddCircle (1 : ℝ),
        ENNReal.ofReal (gFun R F θ) ≤
          ENNReal.ofReal (Real.sqrt 2 * α) * (radialMaximalE K θ * ENNReal.ofReal (gFun R H₀ θ)) +
          ENNReal.ofReal (Real.sqrt 2) * (radialMaximalE h θ * ENNReal.ofReal (gFun R G θ)) := by
      intro θ
      obtain ⟨MK, hMK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hK_cont
      have hfinK : radialMaximalE K θ ≠ ∞ := by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max MK 0)) ?_
        exact iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hMK _ (by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0, norm_circleChar, mul_one]; exact hr1.le)).trans
            (le_max_left _ _))
      obtain ⟨Mh, hMh⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hh_cont
      have hfin_h : radialMaximalE h θ ≠ ∞ := by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max Mh 0)) ?_
        exact iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hMh _ (by
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0, norm_circleChar, mul_one]; exact hr1.le)).trans
            (le_max_left _ _))
      set nK : ℝ := (radialMaximalE K θ).toReal
      set nh : ℝ := (radialMaximalE h θ).toReal
      have hnK_eq : radialMaximalE K θ = ENNReal.ofReal nK := (ENNReal.ofReal_toReal hfinK).symm
      have hnh_eq : radialMaximalE h θ = ENNReal.ofReal nh := (ENNReal.ofReal_toReal hfin_h).symm
      have hK_le : ∀ r ∈ Set.Ioc (0 : ℝ) R, ‖K ((r : ℂ) * circleChar θ)‖ ≤ nK := fun r hr ↦ by
        have h1 := enorm_apply_le_radialMaximalE K hr.1.le (hr.2.trans_lt hR1) θ
        rw [← ofReal_norm, hnK_eq] at h1
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
      have hh_le : ∀ r ∈ Set.Ioc (0 : ℝ) R, ‖h ((r : ℂ) * circleChar θ)‖ ≤ nh := fun r hr ↦ by
        have h1 := enorm_apply_le_radialMaximalE h hr.1.le (hr.2.trans_lt hR1) θ
        rw [← ofReal_norm, hnh_eq] at h1
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
      have hpt_r : ∀ r ∈ Set.Ioc (0 : ℝ) R,
          (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2 ≤
            (2 * α ^ 2 * nK ^ 2) *
              ((1 - r) * ‖deriv H₀ ((r : ℂ) * circleChar θ)‖ ^ 2) +
            (2 * nh ^ 2) *
              ((1 - r) * ‖deriv G ((r : ℂ) * circleChar θ)‖ ^ 2) := fun r hr ↦ by
        have hmem : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le, norm_circleChar, mul_one]
          exact hr.2.trans_lt hR1
        have htri : ‖deriv F ((r : ℂ) * circleChar θ)‖ ≤
            α * nK * ‖deriv H₀ ((r : ℂ) * circleChar θ)‖ +
            nh * ‖deriv G ((r : ℂ) * circleChar θ)‖ := by
          rw [hderiv_id _ hmem]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
            have h1 := mul_le_mul_of_nonneg_left (hK_le r hr)
              (norm_nonneg (deriv H₀ ((r : ℂ) * circleChar θ)))
            have h2 := mul_le_mul_of_nonneg_left h1 hα_pos.le
            exact h2.trans_eq (by ring)
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hh_le r hr) (norm_nonneg _)
        have hsq : ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2 ≤
            2 * (α * nK * ‖deriv H₀ ((r : ℂ) * circleChar θ)‖) ^ 2 +
            2 * (nh * ‖deriv G ((r : ℂ) * circleChar θ)‖) ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (α * nK * ‖deriv H₀ ((r : ℂ) * circleChar θ)‖ -
            nh * ‖deriv G ((r : ℂ) * circleChar θ)‖)]
        have h1r : 0 ≤ 1 - r := by linarith [hr.2]
        calc
          (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2
              ≤ (1 - r) * (2 * (α * nK * ‖deriv H₀ ((r : ℂ) * circleChar θ)‖) ^ 2 +
                  2 * (nh * ‖deriv G ((r : ℂ) * circleChar θ)‖) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq h1r
          _ = _ := by ring
      have hgSq_le : gFunSq R F θ ≤
          (2 * α ^ 2 * nK ^ 2) * gFunSq R H₀ θ + (2 * nh ^ 2) * gFunSq R G θ := by
        have hint_F := integrableOn_radial_deriv_sq hF_ball hR1 θ
        have hint_H₀ := (integrableOn_radial_deriv_sq hH₀_diff hR1 θ).const_mul
          (2 * α ^ 2 * nK ^ 2)
        have hint_G := (integrableOn_radial_deriv_sq hG_diff hR1 θ).const_mul (2 * nh ^ 2)
        simp_rw [gFunSq_def]
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_H₀ hint_G]
        exact setIntegral_mono_on hint_F (hint_H₀.add hint_G) measurableSet_Ioc hpt_r
      have hg_real : gFun R F θ ≤
          (Real.sqrt 2 * α) * (nK * gFun R H₀ θ) + Real.sqrt 2 * (nh * gFun R G θ) := by
        have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
            Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb ↦ by
          rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
          nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
        have h1 : Real.sqrt ((2 * α ^ 2 * nK ^ 2) * gFunSq R H₀ θ) =
            (Real.sqrt 2 * α) * (nK * gFun R H₀ θ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul zero_le_two, Real.sqrt_sq hα_pos.le,
            Real.sqrt_sq ENNReal.toReal_nonneg, gFun_def]; ring
        have h2 : Real.sqrt ((2 * nh ^ 2) * gFunSq R G θ) =
            Real.sqrt 2 * (nh * gFun R G θ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
            Real.sqrt_sq ENNReal.toReal_nonneg, gFun_def]; ring
        calc
          gFun R F θ = Real.sqrt (gFunSq R F θ) := rfl
          _ ≤ Real.sqrt ((2 * α ^ 2 * nK ^ 2) * gFunSq R H₀ θ +
                (2 * nh ^ 2) * gFunSq R G θ) := Real.sqrt_le_sqrt hgSq_le
          _ ≤ Real.sqrt ((2 * α ^ 2 * nK ^ 2) * gFunSq R H₀ θ) +
                Real.sqrt ((2 * nh ^ 2) * gFunSq R G θ) :=
              hsqrt_add _ _ (mul_nonneg (by positivity) (gFunSq_nonneg hR1.le _ _))
                (mul_nonneg (by positivity) (gFunSq_nonneg hR1.le _ _))
          _ = (Real.sqrt 2 * α) * (nK * gFun R H₀ θ) +
                Real.sqrt 2 * (nh * gFun R G θ) := by rw [h1, h2]
      rw [hnK_eq, hnh_eq]
      calc
        ENNReal.ofReal (gFun R F θ)
            ≤ ENNReal.ofReal ((Real.sqrt 2 * α) * (nK * gFun R H₀ θ) +
                Real.sqrt 2 * (nh * gFun R G θ)) := ENNReal.ofReal_le_ofReal hg_real
        _ = ENNReal.ofReal (Real.sqrt 2 * α) *
              (ENNReal.ofReal nK * ENNReal.ofReal (gFun R H₀ θ)) +
            ENNReal.ofReal (Real.sqrt 2) *
              (ENNReal.ofReal nh * ENNReal.ofReal (gFun R G θ)) := by
              have hA : ENNReal.ofReal ((Real.sqrt 2 * α) * (nK * gFun R H₀ θ)) =
                  ENNReal.ofReal (Real.sqrt 2 * α) *
                    (ENNReal.ofReal nK * ENNReal.ofReal (gFun R H₀ θ)) := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg]
              have hB : ENNReal.ofReal (Real.sqrt 2 * (nh * gFun R G θ)) =
                  ENNReal.ofReal (Real.sqrt 2) *
                    (ENNReal.ofReal nh * ENNReal.ofReal (gFun R G θ)) := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg]
              rw [ENNReal.ofReal_add (mul_nonneg (by positivity)
                  (mul_nonneg ENNReal.toReal_nonneg (gFun_nonneg _ _ _)))
                  (mul_nonneg (by positivity)
                    (mul_nonneg ENNReal.toReal_nonneg (gFun_nonneg _ _ _))), hA, hB]
    -- Apply (a + b)^p ≤ 2^p (a^p + b^p) and Young's inequality with P = 2/p, Q = 2/(2-p)
    have hconj : (2 / p).HolderConjugate (2 / (2 - p)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hp0).mpr hp2, ?_⟩
      field_simp [hp0.ne', (sub_pos.mpr hp2).ne']
      ring
    set s : ℝ := 2 * p / (2 - p)
    have hs_pos : 0 < s := div_pos (by positivity) (sub_pos.mpr hp2)
    have hadd_rpow : ∀ a b : ℝ≥0∞, (a + b) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (a ^ p + b ^ p) :=
      fun a b ↦ by
        have hle : a + b ≤ 2 * max a b := by
          rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
        calc
          (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow hle hp0.le
          _ = (2 : ℝ≥0∞) ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (a ^ p + b ^ p) := by
                rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le, ENNReal.ofReal_ofNat]
                refine mul_le_mul_right ?_ _
                rcases le_total a b with hab | hba
                · rw [max_eq_right hab]; exact le_add_self
                · rw [max_eq_left hba]; exact le_self_add
    have hyoung : ∀ (x y : ℝ≥0∞),
        (x * y) ^ p ≤ x ^ s + y ^ (2 : ℝ) := fun x y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      have hy := ENNReal.young_inequality (y ^ p) (x ^ p) hconj
      rw [mul_comm] at hy
      have h1 : (y ^ p) ^ (2 / p) = y ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
      have h2 : (x ^ p) ^ (2 / (2 - p)) = x ^ s := by
        rw [← ENNReal.rpow_mul]; congr 1; dsimp [s]; ring
      have hd1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / p) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div hp0).mpr hp2.le)
      have hd2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / (2 - p)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div (sub_pos.mpr hp2)).mpr (by linarith))
      rw [h1, h2] at hy
      calc
        x ^ p * y ^ p ≤ y ^ (2 : ℝ) / ENNReal.ofReal (2 / p) +
            x ^ s / ENNReal.ofReal (2 / (2 - p)) := hy
        _ ≤ y ^ (2 : ℝ) / 1 + x ^ s / 1 :=
            add_le_add (ENNReal.div_le_div_left hd1 _) (ENNReal.div_le_div_left hd2 _)
        _ = x ^ s + y ^ (2 : ℝ) := by simp [add_comm]
    have hpt_rpow : ∀ θ : AddCircle (1 : ℝ),
        ENNReal.ofReal (gFun R F θ ^ p) ≤
          (ENNReal.ofReal C₁ * ENNReal.ofReal (gFunSq R H₀ θ) +
            ENNReal.ofReal C₂ * ENNReal.ofReal (gFunSq R G θ)) +
          (ENNReal.ofReal C₁ * radialMaximalE K θ ^ s +
            ENNReal.ofReal C₂ * radialMaximalE h θ ^ s) := fun θ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (gFun_nonneg _ _ _) hp0.le]
      have hsq_H₀ : ENNReal.ofReal (gFun R H₀ θ) ^ (2 : ℝ) = ENNReal.ofReal (gFunSq R H₀ θ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (gFun_nonneg _ _ _) zero_le_two,
          show (gFun R H₀ θ) ^ (2 : ℝ) = gFun R H₀ θ ^ 2 by exact_mod_cast Real.rpow_natCast _ 2,
          sq_gFun hR1.le]
      have hsq_G : ENNReal.ofReal (gFun R G θ) ^ (2 : ℝ) = ENNReal.ofReal (gFunSq R G θ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (gFun_nonneg _ _ _) zero_le_two,
          show (gFun R G θ) ^ (2 : ℝ) = gFun R G θ ^ 2 by exact_mod_cast Real.rpow_natCast _ 2,
          sq_gFun hR1.le]
      calc
        ENNReal.ofReal (gFun R F θ) ^ p
            ≤ (ENNReal.ofReal (Real.sqrt 2 * α) *
                  (radialMaximalE K θ * ENNReal.ofReal (gFun R H₀ θ)) +
               ENNReal.ofReal (Real.sqrt 2) *
                  (radialMaximalE h θ * ENNReal.ofReal (gFun R G θ))) ^ p :=
              ENNReal.rpow_le_rpow (hpt_g θ) hp0.le
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
              ((ENNReal.ofReal (Real.sqrt 2 * α) *
                  (radialMaximalE K θ * ENNReal.ofReal (gFun R H₀ θ))) ^ p +
               (ENNReal.ofReal (Real.sqrt 2) *
                  (radialMaximalE h θ * ENNReal.ofReal (gFun R G θ))) ^ p) :=
              hadd_rpow _ _
        _ = ENNReal.ofReal C₁ * (radialMaximalE K θ * ENNReal.ofReal (gFun R H₀ θ)) ^ p +
            ENNReal.ofReal C₂ * (radialMaximalE h θ * ENNReal.ofReal (gFun R G θ)) ^ p := by
              have hT1 : ENNReal.ofReal ((2 : ℝ) ^ p) *
                  (ENNReal.ofReal (Real.sqrt 2 * α) *
                    (radialMaximalE K θ * ENNReal.ofReal (gFun R H₀ θ))) ^ p =
                  ENNReal.ofReal C₁ *
                    (radialMaximalE K θ * ENNReal.ofReal (gFun R H₀ θ)) ^ p := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc,
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
                  ← ENNReal.ofReal_mul (by positivity)]
              have hT2 : ENNReal.ofReal ((2 : ℝ) ^ p) *
                  (ENNReal.ofReal (Real.sqrt 2) *
                    (radialMaximalE h θ * ENNReal.ofReal (gFun R G θ))) ^ p =
                  ENNReal.ofReal C₂ *
                    (radialMaximalE h θ * ENNReal.ofReal (gFun R G θ)) ^ p := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc,
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
                  ← ENNReal.ofReal_mul (by positivity)]
              rw [mul_add, hT1, hT2]
        _ ≤ ENNReal.ofReal C₁ * (radialMaximalE K θ ^ s + ENNReal.ofReal (gFunSq R H₀ θ)) +
            ENNReal.ofReal C₂ * (radialMaximalE h θ ^ s + ENNReal.ofReal (gFunSq R G θ)) := by
              rw [← hsq_H₀, ← hsq_G]
              exact add_le_add
                (mul_le_mul_right (hyoung _ _) _) (mul_le_mul_right (hyoung _ _) _)
        _ = (ENNReal.ofReal C₁ * ENNReal.ofReal (gFunSq R H₀ θ) +
              ENNReal.ofReal C₂ * ENNReal.ofReal (gFunSq R G θ)) +
            (ENNReal.ofReal C₁ * radialMaximalE K θ ^ s +
              ENNReal.ofReal C₂ * radialMaximalE h θ ^ s) := by ring
    -- Integrate both sides in ℝ≥0∞
    have hbound_u : ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure =
        ENNReal.ofReal (∫ θ, (‖F (circleChar θ)‖ ^ 2 + ε ^ 2) ^ (p / 2) ∂unitCircleMeasure) := by
      have hu_eq : ∀ θ, u θ ^ p = (‖F (circleChar θ)‖ ^ 2 + ε ^ 2) ^ (p / 2) := fun θ ↦ by
        dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
      simp_rw [hu_eq]
      have hc : Continuous (fun θ : AddCircle (1 : ℝ) ↦
          (‖F (circleChar θ)‖ ^ 2 + ε ^ 2) ^ (p / 2)) :=
        (((hF_closed.comp_continuous continuous_circleChar fun _ ↦ by simp).norm.pow 2).add
          continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)
      exact (ofReal_integral_eq_lintegral_ofReal
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ by positivity)).symm
    have hL2_H₀ : ∫⁻ θ, ENNReal.ofReal (gFunSq R H₀ θ) ∂unitCircleMeasure ≤
        ENNReal.ofReal (1 / 2) * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure := by
      have hint_H₀ : Integrable (gFunSq R H₀) unitCircleMeasure :=
        (continuous_gFunSq hH₀_diff hR0 hR1).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h1 := integral_gFunSq_le hH₀_diff hH₀_cont hR0 hR1
      have hnorm : ∀ θ, ‖outerFun u (p / 2) (circleChar θ)‖ ^ 2 = u θ ^ p := fun θ ↦ by
        rw [norm_outerFun_circleChar hu_pos hu_smooth (p / 2) θ, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (hu_pos θ).le]
        congr 1; ring
      simp_rw [hnorm] at h1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_H₀
        (Eventually.of_forall fun θ ↦ gFunSq_nonneg hR1.le _ _), hbound_u,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (h1.trans_eq ?_)
      congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hL2_G : ∫⁻ θ, ENNReal.ofReal (gFunSq R G θ) ∂unitCircleMeasure ≤
        ENNReal.ofReal (1 / 2) * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure := by
      have hint_G : Integrable (gFunSq R G) unitCircleMeasure :=
        (continuous_gFunSq hG_diff hR0 hR1).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h1 := integral_gFunSq_le hG_diff hG_cont hR0 hR1
      have hnorm : ∀ θ, ‖G (circleChar θ)‖ ^ 2 ≤ u θ ^ p := fun θ ↦ by
        dsimp [G]
        rw [norm_smul, norm_outerFun_circleChar hu_pos hu_smooth (p / 2 - 1) θ]
        have hFu : ‖F (circleChar θ)‖ ≤ u θ :=
          Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
        have hmul : u θ ^ (p / 2 - 1) * ‖F (circleChar θ)‖ ≤ u θ ^ (p / 2) := by
          calc
            u θ ^ (p / 2 - 1) * ‖F (circleChar θ)‖
                ≤ u θ ^ (p / 2 - 1) * u θ ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
                  exact mul_le_mul_of_nonneg_left hFu (by positivity)
            _ = u θ ^ (p / 2) := by
                  rw [← Real.rpow_add (hu_pos θ)]; congr 1; ring
        calc
          (u θ ^ (p / 2 - 1) * ‖F (circleChar θ)‖) ^ 2 ≤ (u θ ^ (p / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
          _ = u θ ^ p := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos θ).le]; congr 1; ring
      have hcG : Continuous (fun θ : AddCircle (1 : ℝ) ↦ ‖G (circleChar θ)‖ ^ 2) :=
        ((hG_cont.comp_continuous continuous_circleChar fun _ ↦ by simp).norm).pow 2
      have hcu : Continuous (fun θ : AddCircle (1 : ℝ) ↦ u θ ^ p) :=
        (((hF_closed.comp_continuous continuous_circleChar fun _ ↦ by simp).norm.pow 2).add
          continuous_const).sqrt.rpow_const fun _ ↦ Or.inr hp0.le
      have hle_u : ∫ θ, ‖G (circleChar θ)‖ ^ 2 ∂unitCircleMeasure ≤
          ∫ θ, u θ ^ p ∂unitCircleMeasure :=
        integral_mono (hcG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hnorm
      rw [← ofReal_integral_eq_lintegral_ofReal hint_G
        (Eventually.of_forall fun θ ↦ gFunSq_nonneg hR1.le _ _), hbound_u,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal
        ((h1.trans (mul_le_mul_of_nonneg_left hle_u (by positivity))).trans_eq ?_)
      congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hNh_le : ∫⁻ θ, radialMaximalE h θ ^ s ∂unitCircleMeasure ≤
        131072 * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure := by
      refine (lintegral_radialMaximalE_rpow_le hh_diff hh_cont hs_pos).trans
        (mul_le_mul_right (lintegral_mono fun θ ↦ ?_) _)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_outerFun_circleChar hu_pos hu_smooth (1 - p / 2) θ,
        ← Real.rpow_mul (hu_pos θ).le]
      have hexp : (1 - p / 2) * s = p := by
        dsimp [s]; field_simp [(sub_pos.mpr hp2).ne']
      rw [hexp]
    have hmeas_g1 : Measurable (fun θ : AddCircle (1 : ℝ) ↦
        ENNReal.ofReal C₁ * ENNReal.ofReal (gFunSq R H₀ θ)) :=
      measurable_const.mul (continuous_gFunSq hH₀_diff hR0 hR1).measurable.ennreal_ofReal
    have hmeas_g2 : Measurable (fun θ : AddCircle (1 : ℝ) ↦
        ENNReal.ofReal C₂ * ENNReal.ofReal (gFunSq R G θ)) :=
      measurable_const.mul (continuous_gFunSq hG_diff hR0 hR1).measurable.ennreal_ofReal
    have hmeas_g12 : Measurable (fun θ : AddCircle (1 : ℝ) ↦
        ENNReal.ofReal C₁ * ENNReal.ofReal (gFunSq R H₀ θ) +
        ENNReal.ofReal C₂ * ENNReal.ofReal (gFunSq R G θ)) :=
      hmeas_g1.add hmeas_g2
    -- Majorize radialMaximalE K ^ s by measurable 256 * M_u(...)^2 to split lintegral sum
    have hmeas_MK : Measurable (fun θ : AddCircle (1 : ℝ) ↦
        ENNReal.ofReal C₁ *
          (256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ))) :=
      measurable_const.mul (measurable_const.mul
        ((TauCeti.measurable_uncenteredMaximalFunction unitCircleMeasure _).pow_const 2))
    have hpt_K_M : ∀ θ : AddCircle (1 : ℝ),
        radialMaximalE K θ ^ s ≤
          256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ) := fun θ ↦ by
      calc
        radialMaximalE K θ ^ s
            = (radialMaximalE K θ ^ (s / 2)) ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
        _ ≤ (16 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow
                (radialMaximalE_rpow_le_sixteen_mul_uncenteredMaximal hK_diff hK_cont
                  (half_pos hs_pos) θ) zero_le_two
        _ = 256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; congr 1; norm_num
    have hMK_int :
        ∫⁻ θ, 256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ) ∂unitCircleMeasure ≤
          131072 * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure := by
      have hg_meas : AEMeasurable (fun ψ : AddCircle (1 : ℝ) ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2))
          unitCircleMeasure :=
        (((hK_cont.comp_continuous continuous_circleChar fun _ ↦ by
          simp).eNorm).measurable.pow_const (s / 2)).aemeasurable
      have hM2 := lintegral_rpow_uncenteredMaximal_circle_le hg_meas one_lt_two
      have hrhs : (fun ψ : AddCircle (1 : ℝ) ↦ (‖K (circleChar ψ)‖ₑ ^ (s / 2)) ^ (2 : ℝ)) =
          fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ s := by
        funext ψ; rw [← ENNReal.rpow_mul, show s / 2 * 2 = s by ring]
      rw [hrhs] at hM2
      calc
        ∫⁻ θ, 256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
            (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ) ∂unitCircleMeasure
            = 256 * ∫⁻ θ, TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ) ∂unitCircleMeasure :=
              lintegral_const_mul' 256 _ (by simp)
        _ ≤ 256 * (ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
              ∫⁻ θ, ‖K (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure) := mul_le_mul_right hM2 _
        _ = 131072 * ∫⁻ θ, ‖K (circleChar θ)‖ₑ ^ s ∂unitCircleMeasure := by
              rw [← mul_assoc]; congr 1
              have h8 : (2 : ℝ) * 2 ^ (2 : ℝ) / (2 - 1) = 8 := by norm_num
              rw [h8, ENNReal.ofReal_ofNat]; norm_num
        _ ≤ 131072 * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure := by
              refine mul_le_mul_right (lintegral_mono fun θ ↦ ?_) _
              rw [← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp [K]
              rw [norm_smul, norm_outerFun_circleChar hu_pos hu_smooth (-p / 2) θ]
              have hFu : ‖F (circleChar θ)‖ ≤ u θ :=
                Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
              have hmul : u θ ^ (-p / 2) * ‖F (circleChar θ)‖ ≤ u θ ^ ((2 - p) / 2) := by
                calc
                  u θ ^ (-p / 2) * ‖F (circleChar θ)‖
                      ≤ u θ ^ (-p / 2) * u θ ^ (1 : ℝ) := by
                        rw [Real.rpow_one]
                        exact mul_le_mul_of_nonneg_left hFu (by positivity)
                  _ = u θ ^ ((2 - p) / 2) := by
                        rw [← Real.rpow_add (hu_pos θ)]; congr 1; ring
              calc
                (u θ ^ (-p / 2) * ‖F (circleChar θ)‖) ^ s ≤ (u θ ^ ((2 - p) / 2)) ^ s :=
                  Real.rpow_le_rpow (by positivity) hmul hs_pos.le
                _ = u θ ^ p := by
                  rw [← Real.rpow_mul (hu_pos θ).le]; congr 1; dsimp [s]
                  field_simp [(sub_pos.mpr hp2).ne']
    have hint_gF : Integrable (fun θ : AddCircle (1 : ℝ) ↦ gFun R F θ ^ p) unitCircleMeasure :=
      ((continuous_gFunSq hF_ball hR0 hR1).sqrt.rpow_const fun _ ↦
        Or.inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlint :
        ENNReal.ofReal (∫ θ, gFun R F θ ^ p ∂unitCircleMeasure) ≤
          ENNReal.ofReal (C * ∫ θ, (‖F (circleChar θ)‖ ^ 2 + ε ^ 2) ^ (p / 2)
            ∂unitCircleMeasure) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_gF
        (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (gFun_nonneg _ _ _) p)]
      calc
        ∫⁻ θ, ENNReal.ofReal (gFun R F θ ^ p) ∂unitCircleMeasure
            ≤ ∫⁻ θ, (ENNReal.ofReal C₁ * ENNReal.ofReal (gFunSq R H₀ θ) +
                ENNReal.ofReal C₂ * ENNReal.ofReal (gFunSq R G θ)) +
              (ENNReal.ofReal C₁ *
                (256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
                  (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ)) +
                ENNReal.ofReal C₂ * radialMaximalE h θ ^ s) ∂unitCircleMeasure :=
              lintegral_mono fun θ ↦ (hpt_rpow θ).trans
                (add_le_add le_rfl (add_le_add (mul_le_mul_right (hpt_K_M θ) _) le_rfl))
        _ = (∫⁻ θ, ENNReal.ofReal C₁ * ENNReal.ofReal (gFunSq R H₀ θ) ∂unitCircleMeasure +
             ∫⁻ θ, ENNReal.ofReal C₂ * ENNReal.ofReal (gFunSq R G θ) ∂unitCircleMeasure) +
            (∫⁻ θ, ENNReal.ofReal C₁ *
              (256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ)) ∂unitCircleMeasure +
             ∫⁻ θ, ENNReal.ofReal C₂ * radialMaximalE h θ ^ s ∂unitCircleMeasure) := by
              rw [lintegral_add_left hmeas_g12, lintegral_add_left hmeas_g1,
                lintegral_add_left hmeas_MK]
        _ = (ENNReal.ofReal C₁ * ∫⁻ θ, ENNReal.ofReal (gFunSq R H₀ θ) ∂unitCircleMeasure +
             ENNReal.ofReal C₂ * ∫⁻ θ, ENNReal.ofReal (gFunSq R G θ) ∂unitCircleMeasure) +
            (ENNReal.ofReal C₁ * ∫⁻ θ,
              256 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
                (fun ψ ↦ ‖K (circleChar ψ)‖ₑ ^ (s / 2)) θ ^ (2 : ℝ) ∂unitCircleMeasure +
             ENNReal.ofReal C₂ * ∫⁻ θ, radialMaximalE h θ ^ s ∂unitCircleMeasure) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ (ENNReal.ofReal C₁ *
              (ENNReal.ofReal (1 / 2) * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure) +
             ENNReal.ofReal C₂ *
              (ENNReal.ofReal (1 / 2) * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure)) +
            (ENNReal.ofReal C₁ *
              (131072 * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure) +
             ENNReal.ofReal C₂ *
              (131072 * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure)) :=
              add_le_add
                (add_le_add (mul_le_mul_right hL2_H₀ _) (mul_le_mul_right hL2_G _))
                (add_le_add (mul_le_mul_right hMK_int _) (mul_le_mul_right hNh_le _))
        _ = ENNReal.ofReal C * ∫⁻ θ, ENNReal.ofReal (u θ ^ p) ∂unitCircleMeasure := by
              have hC_eq : ENNReal.ofReal C =
                  (ENNReal.ofReal C₁ + ENNReal.ofReal C₂) *
                    (ENNReal.ofReal (1 / 2) + 131072) := by
                dsimp only [C]
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
                  (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_ofNat]
              rw [hC_eq]; ring
        _ = ENNReal.ofReal (C * ∫ θ, (‖F (circleChar θ)‖ ^ 2 + ε ^ 2) ^ (p / 2)
              ∂unitCircleMeasure) := by
              rw [hbound_u, ← ENNReal.ofReal_mul (by positivity)]
    have hnn_rhs : 0 ≤ C * ∫ θ, (‖F (circleChar θ)‖ ^ 2 + ε ^ 2) ^ (p / 2) ∂unitCircleMeasure :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
    exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hlint
  -- Step 2: let ε = (n + 1)⁻¹ → 0⁺ by dominated convergence
  have hF_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ F (circleChar θ)) :=
    hF_closed.comp_continuous continuous_circleChar fun _ ↦ by simp
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  have hlim : Tendsto
      (fun n : ℕ ↦ C * ∫ θ, (‖F (circleChar θ)‖ ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2) ^ (p / 2)
        ∂unitCircleMeasure)
      atTop (𝓝 (C * ∫ θ, ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure)) := by
    refine tendsto_const_nhds.mul ?_
    set B : ℝ := (max M 0 ^ 2 + 1) ^ (p / 2)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
    · intro n
      exact (((hF_cont.norm.pow 2).add continuous_const).rpow_const fun _ ↦
        Or.inr (by positivity)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have h1 : ((n + 1 : ℝ)⁻¹) ^ 2 ≤ 1 := by
        have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        nlinarith [show (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ by positivity]
      have hFn : ‖F (circleChar θ)‖ ≤ max M 0 := (hM θ trivial).trans (le_max_left _ _)
      nlinarith [norm_nonneg (F (circleChar θ))]
    · refine Eventually.of_forall fun θ ↦ ?_
      have ht0 : Tendsto (fun n : ℕ ↦ ‖F (circleChar θ)‖ ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)
          atTop (𝓝 (‖F (circleChar θ)‖ ^ 2 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hinv.pow 2
      rw [add_zero] at ht0
      have hrpow := ((continuous_id.rpow_const (p := p / 2) fun _ ↦ Or.inr (by positivity)).tendsto
        (‖F (circleChar θ)‖ ^ 2)).comp ht0
      dsimp only [Function.comp_def, id_eq] at hrpow
      have heq : (‖F (circleChar θ)‖ ^ 2) ^ (p / 2) = ‖F (circleChar θ)‖ ^ p := by
        rw [← Real.rpow_natCast (‖F (circleChar θ)‖) 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; norm_num; ring
      rwa [heq] at hrpow
  exact ge_of_tendsto hlim
    (Eventually.of_forall fun n ↦ hε_bound ((n + 1 : ℝ)⁻¹) (inv_pos.mpr (by positivity)))

end PolydiscHardyLittlewood
