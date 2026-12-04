module

public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Triangle
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Definiteness, Weak Convergence, Approximation, and Discrete WFR Theory

Completes the metric, topological, approximation, and discrete semi-coupling theory for
`MeasureTheory.wfrDist` (re-exporting `Defs` and `Triangle`, including `Metric.GeodesicSphere`,
`MeasureTheory.lintegral_sqrt_rnDeriv_mul_le_map`, and `MeasureTheory.wfrDist_triangle`):

1. **Bounded-Lipschitz comparison, definiteness, and weak convergence**:
   `abs_sqrt_measureReal_sub_le_wfrDist`, `abs_integral_sub_integral_le_wfrDist`,
   `wfrDist_eq_zero_iff`, `wfrDist_to_weak`, and `wfrDist_to_weak_continuous`.
2. **Finitely supported and balanced spherical approximation**:
   `exists_finset_dirac_wfrDist_lt`,
   `exists_finset_dirac_geodesicSphere_wfrDist_lt_and_integral_eq_zero`, and
   `exists_finset_dirac_sphere_wfrDist_lt_and_integral_eq_zero`.
3. **Discrete finite-support semi-coupling extraction and witnesses**:
   `wfrFunctional_finset_dirac_eq`, `wfrFunctional_finset_dirac_ge`,
   `exists_discrete_weights_wfrDist_sq_add_gt`, and nontrivial witnesses on `ℝ` and the geodesic
   $2$-sphere.

## Main declarations

- `MeasureTheory.abs_sqrt_measureReal_sub_le_wfrDist`,
  `MeasureTheory.abs_integral_sub_integral_le_wfrDist`, `MeasureTheory.wfrDist_eq_zero_iff`,
  `MeasureTheory.wfrDist_to_weak`, `MeasureTheory.wfrDist_to_weak_continuous`.
- `MeasureTheory.exists_finset_dirac_wfrDist_lt`,
  `MeasureTheory.exists_finset_dirac_geodesicSphere_wfrDist_lt_and_integral_eq_zero`,
  `MeasureTheory.exists_finset_dirac_sphere_wfrDist_lt_and_integral_eq_zero`.
- `MeasureTheory.wfrFunctional_finset_dirac_eq`, `MeasureTheory.wfrFunctional_finset_dirac_ge`,
  `MeasureTheory.exists_discrete_weights_wfrDist_sq_add_gt`,
  `MeasureTheory.wfrDist_dirac_zero_one_pos_witness`,
  `MeasureTheory.exists_balanced_and_unbalanced_geodesicSphere_witness`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Bounded-Lipschitz Comparison, Definiteness, and Weak Convergence -/

section DefinitenessAndWeak

private lemma integral_mul_le_sqrt_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ; set B := ∫ x, g x ^ 2 ∂μ; set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [show ∀ x, (t * f x - g x) ^ 2 = (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2
      from fun _ ↦ by ring] at h0
    have hs1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf2.const_mul _).sub (hfg.const_mul _)
    rwa [integral_add hs1 hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h0
  rcases hA.eq_or_lt with hA0 | hApos
  · have hC0 : C = 0 := by
      by_contra hne
      have h := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub, show 2 * ((B + 1) / (2 * C)) * C = B + 1 by
        field_simp [hne]] at h
      linarith
    rw [hC0, ← hA0, Real.sqrt_zero, zero_mul]
  · have h := mul_nonneg (hquad (C / A)) hApos.le
    rw [show ((C / A) ^ 2 * A - 2 * (C / A) * C + B) * A = A * B - C ^ 2 by
      field_simp [hApos.ne']; ring] at h
    calc C ≤ |C| := le_abs_self C
      _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- **Total-mass Hellinger bound**: for `0 < δ` and finite measures `μ, ν`,
`|√(μ.real univ) - √(ν.real univ)| ≤ wfrDist δ μ ν / (2 * δ)`. -/
theorem abs_sqrt_measureReal_sub_le_wfrDist {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N]
    [OpensMeasurableSpace (N × N)] {δ : ℝ} (hδ : 0 < δ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |Real.sqrt (μ.real univ) - Real.sqrt (ν.real univ)| ≤ wfrDist δ μ ν / (2 * δ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)]
  refine le_wfrDist_of_forall δ fun γ₀ γ₁ hsc ↦ ?_
  have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
  set γ := γ₀ + γ₁
  have h₀ : γ₀ ≪ γ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have h₁ : γ₁ ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hμ : ∫ z, (γ₀.rnDeriv γ z).toReal ∂γ = μ.real univ := by
    rw [← hsc.1, Measure.real, Measure.map_apply measurable_fst .univ, preimage_univ]
    simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₀
  have hν : ∫ z, (γ₁.rnDeriv γ z).toReal ∂γ = ν.real univ := by
    rw [← hsc.2, Measure.real, Measure.map_apply measurable_snd .univ, preimage_univ]
    simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₁
  have hfg : Integrable (fun z ↦ Real.sqrt (γ₀.rnDeriv γ z).toReal *
      Real.sqrt (γ₁.rnDeriv γ z).toReal) γ := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := γ₀) (ν := γ)).add
      (Measure.integrable_toReal_rnDeriv (μ := γ₁) (ν := γ))).div_const 2).mono'
      (((Measure.measurable_rnDeriv γ₀ γ).ennreal_toReal.sqrt).mul
        (Measure.measurable_rnDeriv γ₁ γ).ennreal_toReal.sqrt).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    dsimp only [Pi.add_apply]
    have := Real.sq_sqrt (ENNReal.toReal_nonneg (a := γ₀.rnDeriv γ z))
    have := Real.sq_sqrt (ENNReal.toReal_nonneg (a := γ₁.rnDeriv γ z))
    nlinarith [sq_nonneg (Real.sqrt (γ₀.rnDeriv γ z).toReal - Real.sqrt (γ₁.rnDeriv γ z).toReal)]
  have hf2 : Integrable (fun z ↦ (Real.sqrt (γ₀.rnDeriv γ z).toReal) ^ 2) γ := by
    simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using
      (Measure.integrable_toReal_rnDeriv : Integrable (fun z ↦ (γ₀.rnDeriv γ z).toReal) γ)
  have hg2 : Integrable (fun z ↦ (Real.sqrt (γ₁.rnDeriv γ z).toReal) ^ 2) γ := by
    simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using
      (Measure.integrable_toReal_rnDeriv : Integrable (fun z ↦ (γ₁.rnDeriv γ z).toReal) γ)
  have hcs : ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal ∂γ ≤
      Real.sqrt (μ.real univ) * Real.sqrt (ν.real univ) := by
    simpa only [Real.sq_sqrt ENNReal.toReal_nonneg, hμ, hν] using
      integral_mul_le_sqrt_sq_mul hf2 hg2 hfg
  have hsum : Integrable (fun z ↦ (γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) γ :=
    Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv
  have h1 : ∫ z, ((γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal -
      2 * (Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal)) ∂γ ≤
      ∫ z, wfrIntegrand δ γ₀ γ₁ γ z ∂γ :=
    integral_mono (hsum.sub (hfg.const_mul 2)) (integrable_wfrIntegrand δ γ₀ γ₁ γ) fun z ↦ by
      rw [wfrIntegrand_def]
      have := wfrKernel_le_one δ z.1 z.2
      have : 0 ≤ 2 * Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal :=
        by positivity
      nlinarith
  rw [integral_sub hsum (hfg.const_mul 2),
    integral_add Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv,
    integral_const_mul, hμ, hν] at h1
  have hle : (Real.sqrt (μ.real univ) - Real.sqrt (ν.real univ)) ^ 2 ≤
      ∫ z, wfrIntegrand δ γ₀ γ₁ γ z ∂γ := by
    have := Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := univ))
    have := Real.sq_sqrt (measureReal_nonneg (μ := ν) (s := univ))
    nlinarith [show (Real.sqrt (μ.real univ) - Real.sqrt (ν.real univ)) ^ 2 =
      Real.sqrt (μ.real univ) ^ 2 + Real.sqrt (ν.real univ) ^ 2 -
        2 * (Real.sqrt (μ.real univ) * Real.sqrt (ν.real univ)) by ring]
  rw [wfrFunctional_eq_integral_wfrIntegrand]
  have h2δ : (0 : ℝ) ≤ 2 * δ := by positivity
  calc |Real.sqrt (μ.real univ) - Real.sqrt (ν.real univ)| * (2 * δ)
      = 2 * δ * Real.sqrt ((Real.sqrt (μ.real univ) - Real.sqrt (ν.real univ)) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, mul_comm]
    _ ≤ 2 * δ * Real.sqrt (∫ z, wfrIntegrand δ γ₀ γ₁ γ z ∂γ) := by gcongr
    _ = Real.sqrt (4 * δ ^ 2 * ∫ z, wfrIntegrand δ γ₀ γ₁ (γ₀ + γ₁) z ∂(γ₀ + γ₁)) := by
        dsimp only [γ]
        rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ]

private lemma wfrIntegrand_pointwise_bl {N : Type*} [PseudoMetricSpace N] {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) {L : ℝ≥0} {φ : N → ℝ} (hφM : ∀ x, |φ x| ≤ M) (hφL : LipschitzWith L φ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : N) :
    let W := a + b - 2 * Real.sqrt a * Real.sqrt b * wfrKernel δ u v
    |a * φ u - b * φ v| ≤
      (3 / 2 * M + δ * L * Real.pi / 2) * ((Real.sqrt a + Real.sqrt b) * Real.sqrt W) := by
  intro W
  set x := Real.sqrt a; set y := Real.sqrt b; set θ := min (dist u v / (2 * δ)) Real.pi
  have hx : 0 ≤ x := Real.sqrt_nonneg a; have hy : 0 ≤ y := Real.sqrt_nonneg b
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha; have hy2 : y ^ 2 = b := Real.sq_sqrt hb
  have hθ0 : 0 ≤ θ := le_min (div_nonneg dist_nonneg (by positivity)) Real.pi_nonneg
  have hθpi : θ ≤ Real.pi := min_le_right _ _
  have hsin0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hW_eq : W = (x - y) ^ 2 + 4 * x * y * Real.sin (θ / 2) ^ 2 := by
    have hcos := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    have h1 : W = a + b - 2 * x * y * Real.cos θ := by dsimp only [W, x, y, θ]; rw [wfrKernel_def]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h4nn : 0 ≤ 4 * x * y * Real.sin (θ / 2) ^ 2 := by positivity
  have hW : 0 ≤ W := by nlinarith [sq_nonneg (x - y)]
  have hdiff_le : |x - y| ≤ Real.sqrt W := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hxy_sin : 4 * x * y * Real.sin (θ / 2) ≤ (x + y) * Real.sqrt W := by
    have hsq : (4 * x * y * Real.sin (θ / 2)) ^ 2 ≤ ((x + y) * Real.sqrt W) ^ 2 := by
      rw [mul_pow, show ((x + y) * Real.sqrt W) ^ 2 = (x + y) ^ 2 * W by
        rw [mul_pow, Real.sq_sqrt hW]]
      have hW4 : 4 * x * y * Real.sin (θ / 2) ^ 2 ≤ W := by nlinarith [sq_nonneg (x - y)]
      have ham : 4 * x * y ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
      nlinarith [sq_nonneg (Real.sin (θ / 2))]
    exact (Real.sqrt_sq (by positivity)).symm.le.trans
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hφ_diff : |φ u - φ v| ≤ (2 * δ * L * Real.pi + 2 * M) * Real.sin (θ / 2) := by
    by_cases hle : dist u v / (2 * δ) ≤ Real.pi
    · have hsin_ge := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
      have hdist_le : dist u v ≤ 2 * δ * Real.pi * Real.sin (θ / 2) := by
        have h1 : θ ≤ Real.pi * Real.sin (θ / 2) := by
          have := mul_le_mul_of_nonneg_left hsin_ge Real.pi_nonneg
          have hcancel : Real.pi * (2 / Real.pi * (θ / 2)) = θ := by field_simp [Real.pi_pos.ne']
          linarith
        have h2 : dist u v = 2 * δ * θ := by
          dsimp only [θ]; rw [min_eq_left hle]; field_simp [hδ.ne']
        nlinarith
      have hlip : |φ u - φ v| ≤ L * dist u v := by simpa [Real.dist_eq] using hφL.dist_le_mul u v
      calc |φ u - φ v| ≤ L * (2 * δ * Real.pi * Real.sin (θ / 2)) :=
            hlip.trans (mul_le_mul_of_nonneg_left hdist_le L.coe_nonneg)
        _ ≤ _ := by nlinarith
    · rw [show θ = Real.pi from min_eq_right (le_of_not_ge hle), Real.sin_pi_div_two, mul_one]
      have : |φ u - φ v| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hφM u, hφM v])
      have : 0 ≤ 2 * δ * (L : ℝ) * Real.pi := by positivity [Real.pi_pos]
      linarith
  have hid : a * φ u - b * φ v = (x - y) * (x * φ u + y * φ v) + x * y * (φ u - φ v) := by
    rw [← hx2, ← hy2]; ring
  have hterm1 : |(x - y) * (x * φ u + y * φ v)| ≤ M * (x + y) * Real.sqrt W := by
    rw [abs_mul]
    have h2 : |x * φ u + y * φ v| ≤ M * (x + y) :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith [hφM u, hφM v]
    calc |x - y| * |x * φ u + y * φ v| ≤ Real.sqrt W * (M * (x + y)) :=
          mul_le_mul hdiff_le h2 (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = M * (x + y) * Real.sqrt W := by ring
  have hterm2 : |x * y * (φ u - φ v)| ≤
      (2 * δ * L * Real.pi + 2 * M) / 4 * ((x + y) * Real.sqrt W) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc x * y * |φ u - φ v|
        ≤ x * y * ((2 * δ * L * Real.pi + 2 * M) * Real.sin (θ / 2)) :=
          mul_le_mul_of_nonneg_left hφ_diff (by positivity)
      _ = (2 * δ * L * Real.pi + 2 * M) / 4 * (4 * x * y * Real.sin (θ / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy_sin (by positivity [Real.pi_pos])
  rw [hid]
  exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- **Quantitative Bounded-Lipschitz comparison**: for `0 < δ`, any bounded `L`-Lipschitz
function `φ : N → ℝ` (`∀ x, |φ x| ≤ M`), and finite measures `μ, ν`,
`|∫ φ dμ - ∫ φ dν| ≤ (3 * M / (4 * δ) + L * π / 4) * √(2 * (μ.real univ + ν.real univ)) *
  wfrDist δ μ ν`. -/
theorem abs_integral_sub_integral_le_wfrDist {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N]
    [OpensMeasurableSpace N] [OpensMeasurableSpace (N × N)] {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {L : ℝ≥0} {φ : N → ℝ} (hφM : ∀ x, |φ x| ≤ M) (hφL : LipschitzWith L φ)
    (μ ν : Measure N) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤
      (3 * M / (4 * δ) + L * Real.pi / 4) *
        Real.sqrt (2 * (μ.real univ + ν.real univ)) * wfrDist δ μ ν := by
  set K : ℝ := 3 * M / (4 * δ) + L * Real.pi / 4
  set S : ℝ := Real.sqrt (2 * (μ.real univ + ν.real univ))
  by_cases hKS : K * S = 0
  · rcases mul_eq_zero.1 hKS with hK_eq | hS_eq
    · have hM0 : M = 0 := by
        have h3 : 3 * M / (4 * δ) = 0 := by
          have : 0 ≤ 3 * M / (4 * δ) := by positivity
          have : 0 ≤ (L : ℝ) * Real.pi / 4 := by positivity [Real.pi_pos]
          linarith [show 3 * M / (4 * δ) + (L : ℝ) * Real.pi / 4 = 0 from hK_eq]
        exact (mul_eq_zero.1 ((div_eq_zero_iff.1 h3).resolve_right (by positivity))).resolve_left
          (by norm_num)
      have hφ0 : φ = 0 := funext fun x ↦ abs_nonpos_iff.1 ((hφM x).trans_eq hM0)
      simp [hφ0, hKS]
    · have hμ0_nn : 0 ≤ μ.real univ := measureReal_nonneg
      have hν0_nn : 0 ≤ ν.real univ := measureReal_nonneg
      have htot : μ.real univ + ν.real univ = 0 := by
        have hsq := congrArg (· ^ 2) hS_eq
        dsimp only [S] at hsq
        rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsq; linarith
      have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 <|
        ((ENNReal.toReal_eq_zero_iff _).1 (show (μ univ).toReal = 0 from
          show μ.real univ = 0 by linarith)).resolve_right (measure_ne_top μ univ)
      have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 <|
        ((ENNReal.toReal_eq_zero_iff _).1 (show (ν univ).toReal = 0 from
          show ν.real univ = 0 by linarith)).resolve_right (measure_ne_top ν univ)
      simp [hμ0, hν0, hKS]
  have hKS_pos : 0 < K * S := lt_of_le_of_ne
    (mul_nonneg (by positivity [Real.pi_pos]) (Real.sqrt_nonneg _)) (Ne.symm hKS)
  rw [← div_le_iff₀' hKS_pos]
  refine le_wfrDist_of_forall δ fun γ₀ γ₁ hsc ↦ ?_
  rw [div_le_iff₀' hKS_pos]
  have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
  set γ := γ₀ + γ₁
  have h₀ : γ₀ ≪ γ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have h₁ : γ₁ ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hφ_meas : Measurable φ := hφL.continuous.measurable
  have hμ_int : ∫ x, φ x ∂μ = ∫ z, (γ₀.rnDeriv γ z).toReal * φ z.1 ∂γ := by
    rw [← hsc.1, integral_map measurable_fst.aemeasurable hφ_meas.aestronglyMeasurable,
      ← MeasureTheory.integral_toReal_rnDeriv_mul h₀]
  have hν_int : ∫ x, φ x ∂ν = ∫ z, (γ₁.rnDeriv γ z).toReal * φ z.2 ∂γ := by
    rw [← hsc.2, integral_map measurable_snd.aemeasurable hφ_meas.aestronglyMeasurable,
      ← MeasureTheory.integral_toReal_rnDeriv_mul h₁]
  have hint_prod (m : Measure (N × N)) [IsFiniteMeasure m] (p : N × N → N) (hp : Measurable p) :
      Integrable (fun z ↦ (m.rnDeriv γ z).toReal * φ (p z)) γ :=
    (Measure.integrable_toReal_rnDeriv.mul_const M).mono'
      ((Measure.measurable_rnDeriv m γ).ennreal_toReal.mul (hφ_meas.comp hp)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hφM (p z)) ENNReal.toReal_nonneg)
  have hint₀ := hint_prod γ₀ Prod.fst measurable_fst
  have hint₁ := hint_prod γ₁ Prod.snd measurable_snd
  set C₀ : ℝ := 3 / 2 * M + δ * L * Real.pi / 2
  have hC₀ : C₀ / (2 * δ) = K := by simp only [C₀, K]; field_simp [hδ.ne']; ring
  set f := fun z : N × N ↦ Real.sqrt (γ₀.rnDeriv γ z).toReal + Real.sqrt (γ₁.rnDeriv γ z).toReal
  set g := fun z : N × N ↦ Real.sqrt (wfrIntegrand δ γ₀ γ₁ γ z)
  have hf_meas : Measurable f :=
    (Measure.measurable_rnDeriv γ₀ γ).ennreal_toReal.sqrt.add
      (Measure.measurable_rnDeriv γ₁ γ).ennreal_toReal.sqrt
  have hg_meas : Measurable g :=
    (((Measure.measurable_rnDeriv γ₀ γ).ennreal_toReal.add
      (Measure.measurable_rnDeriv γ₁ γ).ennreal_toReal).sub
      (((measurable_const.mul (Measure.measurable_rnDeriv γ₀ γ).ennreal_toReal.sqrt).mul
        (Measure.measurable_rnDeriv γ₁ γ).ennreal_toReal.sqrt).mul (measurable_wfrKernel δ))).sqrt
  have hf2 : Integrable (fun z ↦ f z ^ 2) γ := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := γ₀) (ν := γ)).add
      (Measure.integrable_toReal_rnDeriv (μ := γ₁) (ν := γ))).const_mul 2).mono'
      (hf_meas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have := Real.sq_sqrt (ENNReal.toReal_nonneg (a := γ₀.rnDeriv γ z))
    have := Real.sq_sqrt (ENNReal.toReal_nonneg (a := γ₁.rnDeriv γ z))
    nlinarith [sq_nonneg (Real.sqrt (γ₀.rnDeriv γ z).toReal - Real.sqrt (γ₁.rnDeriv γ z).toReal)]
  have hg2 : Integrable (fun z ↦ g z ^ 2) γ := by
    simpa only [g, Real.sq_sqrt (wfrIntegrand_nonneg δ γ₀ γ₁ γ _)] using
      integrable_wfrIntegrand δ γ₀ γ₁ γ
  have hfg : Integrable (fun z ↦ f z * g z) γ := by
    refine ((hf2.add hg2).div_const 2).mono' (hf_meas.mul hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f z - g z)]
  have hf2_le : Real.sqrt (∫ z, f z ^ 2 ∂γ) ≤ S := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : ∫ z, f z ^ 2 ∂γ ≤
        ∫ z, 2 * ((γ₀.rnDeriv γ z).toReal + (γ₁.rnDeriv γ z).toReal) ∂γ :=
      integral_mono hf2
        ((Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).const_mul 2)
        fun z ↦ by
          have := Real.sq_sqrt (ENNReal.toReal_nonneg (a := γ₀.rnDeriv γ z))
          have := Real.sq_sqrt (ENNReal.toReal_nonneg (a := γ₁.rnDeriv γ z))
          nlinarith [sq_nonneg (Real.sqrt (γ₀.rnDeriv γ z).toReal -
            Real.sqrt (γ₁.rnDeriv γ z).toReal)]
    have hμ : ∫ z, (γ₀.rnDeriv γ z).toReal ∂γ = μ.real univ := by
      rw [← hsc.1, Measure.real, Measure.map_apply measurable_fst .univ, preimage_univ]
      simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₀
    have hν : ∫ z, (γ₁.rnDeriv γ z).toReal ∂γ = ν.real univ := by
      rw [← hsc.2, Measure.real, Measure.map_apply measurable_snd .univ, preimage_univ]
      simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₁
    rwa [integral_const_mul, integral_add Measure.integrable_toReal_rnDeriv
      Measure.integrable_toReal_rnDeriv, hμ, hν] at h1
  have h2δ : (0 : ℝ) < 2 * δ := by positivity
  calc |∫ x, φ x ∂μ - ∫ x, φ x ∂ν|
      = |∫ z, ((γ₀.rnDeriv γ z).toReal * φ z.1 - (γ₁.rnDeriv γ z).toReal * φ z.2) ∂γ| := by
        rw [hμ_int, hν_int, integral_sub hint₀ hint₁]
    _ ≤ ∫ z, |(γ₀.rnDeriv γ z).toReal * φ z.1 - (γ₁.rnDeriv γ z).toReal * φ z.2| ∂γ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, C₀ * (f z * g z) ∂γ := integral_mono (hint₀.sub hint₁).abs (hfg.const_mul C₀) fun z ↦
        wfrIntegrand_pointwise_bl hδ hM hφM hφL ENNReal.toReal_nonneg ENNReal.toReal_nonneg z.1 z.2
    _ = C₀ * ∫ z, f z * g z ∂γ := integral_const_mul _ _
    _ ≤ C₀ * (Real.sqrt (∫ z, f z ^ 2 ∂γ) * Real.sqrt (∫ z, g z ^ 2 ∂γ)) :=
        mul_le_mul_of_nonneg_left (integral_mul_le_sqrt_sq_mul hf2 hg2 hfg)
          (by positivity [Real.pi_pos])
    _ ≤ C₀ * (S * Real.sqrt (∫ z, wfrIntegrand δ γ₀ γ₁ γ z ∂γ)) := by
        rw [show ∫ z, g z ^ 2 ∂γ = ∫ z, wfrIntegrand δ γ₀ γ₁ γ z ∂γ from
          integral_congr_ae (Filter.Eventually.of_forall fun z ↦
            Real.sq_sqrt (wfrIntegrand_nonneg δ γ₀ γ₁ γ z))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hf2_le (Real.sqrt_nonneg _)) (by positivity [Real.pi_pos])
    _ = K * S * Real.sqrt (wfrFunctional δ γ₀ γ₁) := by
        dsimp only [γ]
        rw [wfrFunctional_eq_integral_wfrIntegrand, show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ.le, ← hC₀]
        field_simp [hδ.ne']

/-- **Definiteness of `MeasureTheory.wfrDist`**: on a second-countable Borel metric space,
`wfrDist δ μ ν = 0 ↔ μ = ν` for all finite measures `μ, ν` and `0 < δ`. -/
theorem wfrDist_eq_zero_iff {N : Type*} [MetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    wfrDist δ μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact wfrDist_self δ μ⟩
  have hlip_eq : ∀ {M : ℝ} {L : ℝ≥0} {φ : N → ℝ},
      0 ≤ M → (∀ x, |φ x| ≤ M) → LipschitzWith L φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν :=
    fun hM hφM hφL ↦ by
      have hle := abs_integral_sub_integral_le_wfrDist hδ hM hφM hφL μ ν
      rw [h, mul_zero] at hle; exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
  have hclosed : ∀ F : Set N, IsClosed F → μ F = ν F := fun F hF ↦ by
    by_cases hFe : F = ∅
    · simp [hFe]
    have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.2 hFe
    set φ : ℕ → N → ℝ := fun n x ↦ max (1 - ((n : ℝ) + 1) * Metric.infDist x F) 0
    have hφ_bd : ∀ n x, |φ n x| ≤ 1 := fun n x ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by nlinarith [Metric.infDist_nonneg (x := x) (s := F)]) zero_le_one
    have hφ_lip : ∀ n : ℕ, LipschitzWith ((n : ℝ≥0) + 1) (φ n) := fun n ↦ by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq]
      have h1 := abs_max_sub_max_le_abs (1 - ((n : ℝ) + 1) * Metric.infDist x F)
        (1 - ((n : ℝ) + 1) * Metric.infDist y F) 0
      have h2 : |(1 - ((n : ℝ) + 1) * Metric.infDist x F) -
          (1 - ((n : ℝ) + 1) * Metric.infDist y F)| =
          ((n : ℝ) + 1) * |Metric.infDist x F - Metric.infDist y F| := by
        rw [show (1 - ((n : ℝ) + 1) * Metric.infDist x F) -
          (1 - ((n : ℝ) + 1) * Metric.infDist y F) =
          -((n : ℝ) + 1) * (Metric.infDist x F - Metric.infDist y F) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have h3 : |Metric.infDist x F - Metric.infDist y F| ≤ dist x y := by
        simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt F).dist_le_mul x y
      simpa using h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
    have hφ_tendsto : ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) x)) :=
      fun x ↦ by
        by_cases hx : x ∈ F
        · simp only [indicator_of_mem hx, φ, Metric.infDist_zero_of_mem hx, mul_zero, sub_zero,
            max_eq_left zero_le_one]; exact tendsto_const_nhds
        · rw [indicator_of_notMem hx]
          have hpos : 0 < Metric.infDist x F :=
            lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ hx <|
              (hF.mem_iff_infDist_zero hFne).2 h0.symm
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / Metric.infDist x F))
            fun n hn ↦ max_eq_right ?_
          have := (div_le_iff₀ hpos).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn)); linarith
    have hlim (m : Measure N) [IsFiniteMeasure m] :
        Tendsto (fun n ↦ ∫ x, φ n x ∂m) atTop (𝓝 (m.real F)) := by
      have h := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hφ_lip n).continuous.measurable.aestronglyMeasurable)
        (integrable_const (μ := m) 1)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bd n x)
        (Filter.Eventually.of_forall hφ_tendsto)
      rw [show (fun x ↦ F.indicator (fun _ ↦ (1 : ℝ)) x) = F.indicator 1 from rfl,
        integral_indicator_one hF.measurableSet] at h
      exact h
    have heq_n : (fun n ↦ ∫ x, φ n x ∂μ) = fun n ↦ ∫ x, φ n x ∂ν :=
      funext fun n ↦ hlip_eq zero_le_one (hφ_bd n) (hφ_lip n)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ F) (measure_ne_top ν F)).1
      (tendsto_nhds_unique (hlim μ) (heq_n ▸ hlim ν))
  exact ext_of_generate_finite {s | IsClosed s}
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed hclosed
    (hclosed univ isClosed_univ)

private lemma eventually_measureReal_le_of_tendsto_wfrDist {N ι : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] {δ : ℝ} (hδ : 0 < δ) {l : Filter ι}
    {μs : ι → Measure N} {μ : Measure N} [∀ k, IsFiniteMeasure (μs k)] [IsFiniteMeasure μ]
    (ht : Tendsto (fun k ↦ wfrDist δ (μs k) μ) l (𝓝 0)) :
    ∀ᶠ k in l, (μs k).real univ ≤ (Real.sqrt (μ.real univ) + 1) ^ 2 := by
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 2 * δ))]
    with k hk
  have hlt : wfrDist δ (μs k) μ < 2 * δ := by
    simpa [Real.dist_eq, abs_of_nonneg (wfrDist_nonneg δ _ _)] using hk
  have hdiv : wfrDist δ (μs k) μ / (2 * δ) < 1 := (div_lt_one (by positivity)).2 hlt
  have hsqrt : Real.sqrt ((μs k).real univ) ≤ Real.sqrt (μ.real univ) + 1 := by
    linarith [(abs_le.1 (abs_sqrt_measureReal_sub_le_wfrDist hδ (μs k) μ)).2]
  calc (μs k).real univ = Real.sqrt ((μs k).real univ) ^ 2 :=
        (Real.sq_sqrt measureReal_nonneg).symm
    _ ≤ (Real.sqrt (μ.real univ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg ((μs k).real univ)]

/-- **Weak convergence against bounded Lipschitz test functions**: convergence in `wfrDist δ`
(`0 < δ`) implies convergence of integrals for every bounded Lipschitz `φ : N → ℝ`. -/
theorem wfrDist_to_weak {N ι : Type*} [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ) {l : Filter ι}
    {μs : ι → Measure N} {μ : Measure N} [∀ k, IsFiniteMeasure (μs k)] [IsFiniteMeasure μ]
    (ht : Tendsto (fun k ↦ wfrDist δ (μs k) μ) l (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) {L : ℝ≥0} {φ : N → ℝ}
    (hφM : ∀ x, |φ x| ≤ M) (hφL : LipschitzWith L φ) :
    Tendsto (fun k ↦ ∫ x, φ x ∂(μs k)) l (𝓝 (∫ x, φ x ∂μ)) := by
  set C : ℝ := (3 * M / (4 * δ) + L * Real.pi / 4) *
    Real.sqrt (2 * ((Real.sqrt (μ.real univ) + 1) ^ 2 + μ.real univ))
  rw [Metric.tendsto_nhds]; intro ε hε
  have hmul : Tendsto (fun k ↦ C * wfrDist δ (μs k) μ) l (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C
  filter_upwards [eventually_measureReal_le_of_tendsto_wfrDist hδ ht,
    hmul.eventually (gt_mem_nhds hε)] with k hmass hlt
  rw [Real.dist_eq]
  have hbd := abs_integral_sub_integral_le_wfrDist hδ hM hφM hφL (μs k) μ
  have hS : Real.sqrt (2 * ((μs k).real univ + μ.real univ)) ≤
      Real.sqrt (2 * ((Real.sqrt (μ.real univ) + 1) ^ 2 + μ.real univ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hstep : (3 * M / (4 * δ) + L * Real.pi / 4) *
      Real.sqrt (2 * ((μs k).real univ + μ.real univ)) * wfrDist δ (μs k) μ ≤
      C * wfrDist δ (μs k) μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity [Real.pi_pos]))
      (wfrDist_nonneg δ _ _)
  exact (hbd.trans hstep).trans_lt hlt

private lemma exists_lipschitz_uniform_approx {N : Type*} [MetricSpace N] [CompactSpace N]
    (f : C(N, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (L : ℝ≥0) (g : N → ℝ),
      0 ≤ M ∧ (∀ x, |g x| ≤ M) ∧ LipschitzWith L g ∧ ∀ x, |f x - g x| ≤ ε := by
  rcases isEmpty_or_nonempty N with hE | ⟨⟨x₀⟩⟩
  · exact ⟨0, 0, fun _ ↦ 0, le_rfl, fun x ↦ hE.elim x, LipschitzWith.const 0, fun x ↦ hE.elim x⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_range f.continuous).isBounded.subset_closedBall 0
  set M : ℝ := max M₀ 0
  have hfM : ∀ x, |f x| ≤ M := fun x ↦ by
    have hx : dist (f x) 0 ≤ M₀ := mem_closedBall.1 (hM₀ ⟨x, rfl⟩)
    rw [Real.dist_eq, sub_zero] at hx; exact hx.trans (le_max_left _ _)
  obtain ⟨r, hr, hru⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  set Lr : ℝ := 2 * M / r + 1
  have hLr : 0 < Lr := by positivity [le_max_right M₀ 0]
  set r' : ℝ := min r (ε / (2 * Lr))
  have hr' : 0 < r' := lt_min hr (by positivity)
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : N ↦ Metric.ball y r') (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hr'⟩)
  have hSne : S.Nonempty := by
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.1 (hScov (mem_univ x₀)); exact ⟨y, hy⟩
  set g : N → ℝ := fun x ↦ S.inf' hSne fun y ↦ f y + Lr * dist x y
  have hlip : LipschitzWith ⟨Lr, hLr.le⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq]; change |g x₁ - g x₂| ≤ Lr * dist x₁ x₂
    have hside (a b : N) : g a - g b ≤ Lr * dist a b := by
      obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_inf' hSne fun y ↦ f y + Lr * dist b y
      have hle : g a ≤ f y + Lr * dist a y := Finset.inf'_le (fun y ↦ f y + Lr * dist a y) hy
      have hgb : g b = f y + Lr * dist b y := hymin
      nlinarith [dist_triangle a b y]
    exact abs_le.2 ⟨by have h21 := hside x₂ x₁; rw [dist_comm] at h21; linarith, hside x₁ x₂⟩
  have happrox : ∀ x, |f x - g x| ≤ ε := fun x ↦ by
    rw [abs_le]
    constructor
    · obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.1 (hScov (mem_univ x))
      have hdist : dist x y < r' := Metric.mem_ball.1 hxy
      have hfxy : |f x - f y| < ε / 2 := by
        simpa [Real.dist_eq] using hru (hdist.trans_le (min_le_left _ _))
      have hgle := Finset.inf'_le (fun y ↦ f y + Lr * dist x y) hyS
      have hLmul : Lr * dist x y < ε / 2 := by
        have := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hLr
        rwa [show Lr * (ε / (2 * Lr)) = ε / 2 by field_simp [hLr.ne']] at this
      linarith [(abs_lt.1 hfxy).1]
    · suffices f x - ε ≤ g x by linarith
      refine Finset.le_inf' hSne _ fun y _ ↦ ?_
      by_cases hlt : dist x y < r
      · have hfxy : |f x - f y| < ε / 2 := by simpa [Real.dist_eq] using hru hlt
        have : 0 ≤ Lr * dist x y := mul_nonneg hLr.le dist_nonneg
        linarith [(abs_lt.1 hfxy).2]
      · have hge : r ≤ dist x y := not_lt.1 hlt
        have h1 : 2 * M ≤ Lr * dist x y :=
          (by field_simp [hr.ne'] : 2 * M = (2 * M / r) * r).le.trans
            ((mul_le_mul_of_nonneg_right (by linarith) hr.le).trans
              (mul_le_mul_of_nonneg_left hge hLr.le))
        linarith [(abs_le.1 (hfM x)).2, (abs_le.1 (hfM y)).1]
  refine ⟨M + ε, ⟨Lr, hLr.le⟩, g, by linarith [le_max_right M₀ 0], fun x ↦ ?_, hlip, happrox⟩
  linarith [happrox x, hfM x, abs_sub_abs_le_abs_sub (g x) (f x), abs_sub_comm (f x) (g x)]

/-- **Weak convergence on compact metric spaces**: convergence in `wfrDist δ` (`0 < δ`) implies
convergence of integrals against every continuous function `f : C(N, ℝ)`. -/
theorem wfrDist_to_weak_continuous {N ι : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] {δ : ℝ} (hδ : 0 < δ) {l : Filter ι}
    {μs : ι → Measure N} {μ : Measure N} [∀ k, IsFiniteMeasure (μs k)] [IsFiniteMeasure μ]
    (ht : Tendsto (fun k ↦ wfrDist δ (μs k) μ) l (𝓝 0)) (f : C(N, ℝ)) :
    Tendsto (fun k ↦ ∫ x, f x ∂(μs k)) l (𝓝 (∫ x, f x ∂μ)) := by
  have : SecondCountableTopology N := UniformSpace.secondCountable_of_separable N
  set B : ℝ := (Real.sqrt (μ.real univ) + 1) ^ 2 + μ.real univ + 1
  have hB : 0 < B := by positivity [measureReal_nonneg (μ := μ) (s := univ)]
  rw [Metric.tendsto_nhds]; intro ε hε
  set η : ℝ := ε / (3 * B); have hη : 0 < η := by positivity
  obtain ⟨Mg, Lg, g, hMg, hgM, hgL, hfg⟩ := exists_lipschitz_uniform_approx f hη
  have hgt := Metric.tendsto_nhds.1 (wfrDist_to_weak hδ ht hMg hgM hgL) (ε / 3) (by positivity)
  have hf_int (m : Measure N) [IsFiniteMeasure m] : Integrable f m :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hg_int (m : Measure N) [IsFiniteMeasure m] : Integrable g m :=
    (integrable_const Mg).mono' hgL.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgM x)
  have hdiff_int (m : Measure N) [IsFiniteMeasure m] :
      |∫ x, f x ∂m - ∫ x, g x ∂m| ≤ η * m.real univ := by
    rw [← integral_sub (hf_int m) (hg_int m)]
    calc |∫ x, (f x - g x) ∂m| ≤ ∫ x, |f x - g x| ∂m := abs_integral_le_integral_abs
      _ ≤ ∫ _ : N, η ∂m := integral_mono ((hf_int m).sub (hg_int m)).abs (integrable_const η) hfg
      _ = η * m.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  filter_upwards [eventually_measureReal_le_of_tendsto_wfrDist hδ ht, hgt] with k hmass hgk
  rw [Real.dist_eq] at hgk ⊢
  have htri : |∫ x, f x ∂(μs k) - ∫ x, f x ∂μ| ≤
      |∫ x, f x ∂(μs k) - ∫ x, g x ∂(μs k)| + |∫ x, g x ∂(μs k) - ∫ x, g x ∂μ| +
        |∫ x, f x ∂μ - ∫ x, g x ∂μ| := by
    have hsplit : (∫ x, f x ∂(μs k)) - (∫ x, f x ∂μ) =
        ((∫ x, f x ∂(μs k)) - (∫ x, g x ∂(μs k))) +
          (((∫ x, g x ∂(μs k)) - (∫ x, g x ∂μ)) - ((∫ x, f x ∂μ) - (∫ x, g x ∂μ))) := by ring
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))).trans_eq (by ring)
  have hηB : η * ((μs k).real univ + μ.real univ) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (by linarith : (μs k).real univ + μ.real univ ≤ B) hη.le).trans_eq
      (by simp only [η]; field_simp [hB.ne'])
  linarith [hdiff_int (μs k), hdiff_int μ]

end DefinitenessAndWeak

/-! ### 2. Finitely Supported and Balanced Spherical Approximation -/

section Approximation

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, m i) E = ∑ i ∈ s, m i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma exists_partition_dirac_approx {N : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] {δ : ℝ} (hδ : 0 < δ) (μ : Measure N) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (u : Fin n → N) (T : N → N),
      Measurable T ∧ (∀ x, dist x (T x) < r) ∧ (∀ i, 0 ≤ a i) ∧
      μ.map T = ∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (u i) ∧
      wfrDist δ μ (μ.map T) ≤ r * Real.sqrt (μ.real univ) := by
  have : SecondCountableTopology N := UniformSpace.secondCountable_of_separable N
  rcases isEmpty_or_nonempty N with hE | ⟨⟨x₀⟩⟩
  · refine ⟨0, Fin.elim0, Fin.elim0, id, measurable_id, fun x ↦ hE.elim x, fun i ↦ i.elim0,
      by simp [Measure.eq_zero_of_isEmpty μ], by simp [Measure.eq_zero_of_isEmpty μ, wfrDist_self]⟩
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : N ↦ Metric.ball y r) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hr⟩)
  set n := S.card
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  set u : Fin n → N := fun i ↦ (e i).1
  have hcov : ∀ x : N, ∃ i : Fin n, x ∈ Metric.ball (u i) r := fun x ↦ by
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.1 (hScov (mem_univ x))
    exact ⟨e.symm ⟨y, hyS⟩, by simpa [u] using hxy⟩
  set B : Fin n → Set N := fun i ↦
    Metric.ball (u i) r \ ⋃ (j : Fin n) (_ : j < i), Metric.ball (u j) r
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦
    Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.2 fun x hxi hxj ↦ hxj.2 (mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩)
    · exact Set.disjoint_left.2 fun x hxi hxj ↦ hxi.2 (mem_iUnion₂.2 ⟨j, hgt, hxj.1⟩)
  have hB_cover : ∀ x : N, ∃! i : Fin n, x ∈ B i := fun x ↦ by
    classical
    have hne : {k : ℕ | ∃ hk : k < n, x ∈ Metric.ball (u ⟨k, hk⟩) r}.Nonempty := by
      obtain ⟨i, hi⟩ := hcov x; exact ⟨i.1, i.2, hi⟩
    obtain ⟨hk, hmem⟩ := Nat.find_spec hne
    refine ⟨⟨Nat.find hne, hk⟩, ⟨hmem, fun hp ↦ ?_⟩, fun j hj ↦ ?_⟩
    · obtain ⟨j, hjl, hjmem⟩ := mem_iUnion₂.1 hp; exact Nat.find_min hne hjl ⟨j.2, hjmem⟩
    · by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Nat.find_min hne hlt ⟨j.2, hj.1⟩
      · exact hj.2 (mem_iUnion₂.2 ⟨⟨Nat.find hne, hk⟩, hgt, hmem⟩)
  classical
  set T : N → N := fun x ↦ u (Classical.choose (hB_cover x))
  have hT_eq : ∀ i x, x ∈ B i → T x = u i := fun i x hx ↦ by
    rw [(Classical.choose_spec (hB_cover x)).2 i hx]
  have hT_dist : ∀ x, dist x (T x) < r := fun x ↦
    Metric.mem_ball.1 (Classical.choose_spec (hB_cover x)).1.1
  have hT_meas : Measurable T := fun s hs ↦ by
    have hpre : T ⁻¹' s = ⋃ (i : Fin n) (_ : u i ∈ s), B i := by
      ext x; simp only [mem_preimage, mem_iUnion]
      exact ⟨fun hx ↦ let ⟨i, hi, _⟩ := hB_cover x; ⟨i, hT_eq i x hi ▸ hx, hi⟩,
        fun ⟨i, his, hi⟩ ↦ by rwa [hT_eq i x hi]⟩
    rw [hpre]; exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hB_meas i
  set a : Fin n → ℝ := fun i ↦ μ.real (B i)
  have hmap_eq : μ.map T = ∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (u i) := by
    ext s hs
    rw [Measure.map_apply hT_meas hs, measure_finset_sum_apply]
    have hpre : T ⁻¹' s = ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ u i ∈ s), B i := by
      ext x; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ let ⟨i, hi, _⟩ := hB_cover x; ⟨i, hT_eq i x hi ▸ hx, hi⟩,
        fun ⟨i, his, hi⟩ ↦ by rwa [hT_eq i x hi]⟩
    rw [hpre, measure_biUnion_finset (fun i _ j _ hij ↦ hB_disj hij) (fun i _ ↦ hB_meas i),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ u i ∈ s)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ u i ∈ s),
        (ENNReal.ofReal (a i) • Measure.dirac (u i)) s = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [Measure.dirac_apply' _ hs, indicator_of_notMem (Finset.mem_filter.1 hi).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [smul_apply, Measure.dirac_apply' _ hs, indicator_of_mem (Finset.mem_filter.1 hi).2,
      a, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  set G : N → N × N := fun x ↦ (x, T x)
  have hG : Measurable G := measurable_id.prodMk hT_meas
  set γ : Measure (N × N) := μ.map G
  have : IsFiniteMeasure γ := Measure.isFiniteMeasure_map μ G
  have : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  have hsc : IsSemiCoupling γ γ μ (μ.map T) :=
    ⟨by rw [Measure.map_map measurable_fst hG]; exact Measure.map_id,
      by rw [Measure.map_map measurable_snd hG]; rfl⟩
  have hfunc : wfrFunctional δ γ γ ≤ r ^ 2 * μ.real univ := by
    rw [← wfrFunctionalWith_eq_wfrFunctional δ Measure.AbsolutelyContinuous.rfl
      Measure.AbsolutelyContinuous.rfl, wfrFunctionalWith_def]
    have hγreal : γ.real univ = μ.real univ := by
      simp [γ, Measure.real, Measure.map_apply hG .univ]
    have hae_ker : (fun z ↦ Real.sqrt (γ.rnDeriv γ z).toReal * Real.sqrt (γ.rnDeriv γ z).toReal *
        wfrKernel δ z.1 z.2) =ᵐ[γ] fun z ↦ wfrKernel δ z.1 z.2 := by
      filter_upwards [Measure.rnDeriv_self γ] with z hz; simp [hz]
    have hint_eq : ∫ z, Real.sqrt (γ.rnDeriv γ z).toReal * Real.sqrt (γ.rnDeriv γ z).toReal *
        wfrKernel δ z.1 z.2 ∂γ = ∫ x, wfrKernel δ x (T x) ∂μ := by
      rw [integral_congr_ae hae_ker,
        integral_map hG.aemeasurable (measurable_wfrKernel δ).aestronglyMeasurable]
    have hker_ge : ∀ x, 1 - (r / (2 * δ)) ^ 2 / 2 ≤ wfrKernel δ x (T x) := fun x ↦ by
      set θ := min (dist x (T x) / (2 * δ)) Real.pi
      have hθ0 : 0 ≤ θ := le_min (div_nonneg dist_nonneg (by positivity)) Real.pi_nonneg
      have hθr : θ ≤ r / (2 * δ) :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_right (hT_dist x).le (by positivity))
      have hsin := Real.sin_le (by linarith : 0 ≤ θ / 2)
      have hsin0 : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          ((div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans
            (by linarith [Real.pi_pos]))
      have hcos := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hcos
      have hsq : Real.sin (θ / 2) ^ 2 ≤ (r / (2 * δ) / 2) ^ 2 := by nlinarith
      rw [wfrKernel_def]; change 1 - (r / (2 * δ)) ^ 2 / 2 ≤ Real.cos θ
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hint_ker : Integrable (fun x ↦ wfrKernel δ x (T x)) μ :=
      (integrable_const 1).mono' ((measurable_wfrKernel δ).comp hG).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using abs_wfrKernel_le_one δ x (T x))
    have hge : (1 - (r / (2 * δ)) ^ 2 / 2) * μ.real univ ≤ ∫ x, wfrKernel δ x (T x) ∂μ :=
      (by rw [integral_const, smul_eq_mul, mul_comm] :
        (1 - (r / (2 * δ)) ^ 2 / 2) * μ.real univ =
          ∫ _ : N, (1 - (r / (2 * δ)) ^ 2 / 2) ∂μ).le.trans
        (integral_mono (integrable_const _) hint_ker hker_ge)
    rw [hγreal, hint_eq]
    have hcalc : 4 * δ ^ 2 * (μ.real univ + μ.real univ -
        2 * ((1 - (r / (2 * δ)) ^ 2 / 2) * μ.real univ)) = r ^ 2 * μ.real univ := by
      field_simp [hδ.ne']; ring
    have h4 : (0 : ℝ) ≤ 4 * δ ^ 2 := by positivity
    nlinarith
  refine ⟨n, a, u, T, hT_meas, hT_dist, fun _ ↦ measureReal_nonneg, hmap_eq, ?_⟩
  calc wfrDist δ μ (μ.map T)
      ≤ Real.sqrt (wfrFunctional δ γ γ) := wfrDist_le_sqrt_wfrFunctional δ hsc
    _ ≤ Real.sqrt (r ^ 2 * μ.real univ) := Real.sqrt_le_sqrt hfunc
    _ = r * Real.sqrt (μ.real univ) := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- **Density of finitely supported measures**: on any compact Borel metric space, every finite
measure can be approximated arbitrarily closely in `wfrDist δ` (`0 < δ`) by a nonnegative finite
linear combination of Dirac masses. -/
theorem exists_finset_dirac_wfrDist_lt {N : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] {δ : ℝ} (hδ : 0 < δ) (μ : Measure N) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (u : Fin n → N),
      (∀ i, 0 ≤ a i) ∧
      wfrDist δ μ (∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (u i)) < ε := by
  set r : ℝ := ε / (Real.sqrt (μ.real univ) + 1)
  have hr : 0 < r := by positivity [Real.sqrt_nonneg (μ.real univ)]
  obtain ⟨n, a, u, T, -, -, ha, hmap, hdist⟩ := exists_partition_dirac_approx hδ μ hr
  refine ⟨n, a, u, ha, ?_⟩
  rw [← hmap]
  refine hdist.trans_lt ?_
  calc r * Real.sqrt (μ.real univ) < r * (Real.sqrt (μ.real univ) + 1) := by nlinarith
    _ = ε := by simp only [r]; field_simp [show Real.sqrt (μ.real univ) + 1 ≠ 0 by positivity]

private lemma exists_finset_dirac_balanced_wfrDist_lt {N E : Type*} [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : N → E) (hφ_cont : Continuous φ) {C : ℝ} (hC : 0 ≤ C)
    (hφ_lip : ∀ x y, ‖φ x - φ y‖ ≤ C * dist x y)
    (hφ_surj : ∀ v : E, ‖v‖ = 1 → ∃ u : N, φ u = v)
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure N) [IsFiniteMeasure μ]
    (hbal : ∫ u, φ u ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (u : Fin n → N),
      (∀ i, 0 ≤ a i) ∧
      ∫ x, φ x ∂(∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (u i)) = 0 ∧
      wfrDist δ μ (∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (u i)) < ε := by
  have : SecondCountableTopology N := UniformSpace.secondCountable_of_separable N
  have : StandardBorelSpace N := inferInstance
  set M := μ.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  set r₁ : ℝ := (ε / 2) / (Real.sqrt M + 1)
  set r₂ : ℝ := (ε / (4 * δ)) ^ 2 / (C * M + 1)
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min (by positivity [Real.sqrt_nonneg M]) (by positivity)
  obtain ⟨n, a, u, T, hT_meas, hT_dist, ha, hmap, hdist₁⟩ := exists_partition_dirac_approx hδ μ hr
  set μ₁ := μ.map T
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map μ T
  set v : E := ∫ x, φ x ∂μ₁
  have hφ_int (m : Measure N) [IsFiniteMeasure m] : Integrable φ m :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hv_norm : ‖v‖ ≤ C * r * M := by
    have hT_int : Integrable (fun x ↦ φ (T x)) μ := (hφ_int μ₁).comp_measurable hT_meas
    have hv_eq : v = ∫ x, (φ (T x) - φ x) ∂μ := by
      have h1 : v = ∫ x, φ (T x) ∂μ :=
        integral_map hT_meas.aemeasurable hφ_cont.aestronglyMeasurable
      rw [h1, integral_sub hT_int (hφ_int μ), hbal, sub_zero]
    rw [hv_eq]
    calc ‖∫ x, (φ (T x) - φ x) ∂μ‖ ≤ ∫ x, ‖φ (T x) - φ x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : N, (C * r) ∂μ := integral_mono (hT_int.sub (hφ_int μ)).norm (integrable_const _)
          fun x ↦ (hφ_lip (T x) x).trans
            (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact (hT_dist x).le) hC)
      _ = C * r * M := by rw [integral_const, smul_eq_mul, mul_comm]
  have hdist₁_lt : wfrDist δ μ μ₁ < ε / 2 := by
    have hr₁_pos : 0 < r₁ := by positivity [Real.sqrt_nonneg M]
    calc wfrDist δ μ μ₁ ≤ r * Real.sqrt M := hdist₁
      _ ≤ r₁ * Real.sqrt M := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg M)
      _ < r₁ * (Real.sqrt M + 1) := by nlinarith
      _ = ε / 2 := by simp only [r₁]; field_simp [show Real.sqrt M + 1 ≠ 0 by positivity]
  by_cases hv0 : v = 0
  · exact ⟨n, a, u, ha, by rwa [← hmap], by rw [← hmap]; linarith⟩
  · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    obtain ⟨w, hw⟩ := hφ_surj (-(‖v‖⁻¹ • v)) (by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne'])
    set ν_extra : Measure N := ENNReal.ofReal ‖v‖ • Measure.dirac w
    have : IsFiniteMeasure ν_extra := ⟨by simp [ν_extra]⟩
    set μ₀ : Measure N := μ₁ + ν_extra
    have hbal₀ : ∫ x, φ x ∂μ₀ = 0 := by
      rw [integral_add_measure (hφ_int μ₁) (hφ_int ν_extra), integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal (norm_nonneg v), hw, smul_neg, smul_smul,
        mul_inv_cancel₀ hvn.ne', one_smul]
      exact add_neg_cancel v
    have hdist₂_lt : wfrDist δ μ₁ μ₀ < ε / 2 := by
      have h1 := wfrDist_le_two_mul_abs_delta_mul_sqrt_add δ μ₁ ν_extra
      rw [abs_of_pos hδ, show ν_extra.real univ = ‖v‖ by simp [ν_extra, Measure.real]] at h1
      have hr₂_pos : 0 < r₂ := by positivity
      have hvn_lt : ‖v‖ < (ε / (4 * δ)) ^ 2 := by
        calc ‖v‖ ≤ r * (C * M) := by linarith
          _ ≤ r₂ * (C * M) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ < r₂ * (C * M + 1) := by nlinarith
          _ = (ε / (4 * δ)) ^ 2 := by simp only [r₂]; field_simp [show C * M + 1 ≠ 0 by positivity]
      calc wfrDist δ μ₁ μ₀ ≤ 2 * δ * Real.sqrt ‖v‖ := h1
        _ < 2 * δ * Real.sqrt ((ε / (4 * δ)) ^ 2) :=
            mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (norm_nonneg v) hvn_lt) (by positivity)
        _ = ε / 2 := by rw [Real.sqrt_sq (by positivity)]; field_simp [hδ.ne']; ring
    set a' : Fin (n + 1) → ℝ := Fin.snoc a ‖v‖
    set u' : Fin (n + 1) → N := Fin.snoc u w
    have hsum : ∑ i : Fin (n + 1), ENNReal.ofReal (a' i) • Measure.dirac (u' i) = μ₀ := by
      rw [Fin.sum_univ_castSucc]
      simp [a', u', hmap, μ₀, ν_extra]
    refine ⟨n + 1, a', u', fun i ↦ ?_, by rwa [hsum], ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [a']
      · simpa [a'] using ha j
    · rw [hsum]; exact (wfrDist_triangle hδ μ μ₁ μ₀).trans_lt (by linarith)

/-- **Balanced Dirac approximation on the geodesic unit sphere** `Metric.GeodesicSphere`:
every finite centered Borel measure on $S^{n-1}$ (`∫ u, u.val.1 ∂μ = 0`) can be approximated
arbitrarily closely in `wfrDist δ` (`0 < δ`) by a centered finitely supported measure. -/
theorem exists_finset_dirac_geodesicSphere_wfrDist_lt_and_integral_eq_zero {n : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure (Metric.GeodesicSphere (EuclideanSpace ℝ (Fin n))))
    [IsFiniteMeasure μ]
    (hbal : ∫ u, (u.val : EuclideanSpace ℝ (Fin n)) ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (u : Fin m → Metric.GeodesicSphere (EuclideanSpace ℝ (Fin n))),
      (∀ i, 0 ≤ a i) ∧
      ∫ x, (x.val : EuclideanSpace ℝ (Fin n))
          ∂(∑ i : Fin m, ENNReal.ofReal (a i) • Measure.dirac (u i)) = 0 ∧
      wfrDist δ μ (∑ i : Fin m, ENNReal.ofReal (a i) • Measure.dirac (u i)) < ε :=
  exists_finset_dirac_balanced_wfrDist_lt
    (fun u : Metric.GeodesicSphere (EuclideanSpace ℝ (Fin n)) ↦
      (u.val : EuclideanSpace ℝ (Fin n)))
    Metric.GeodesicSphere.continuous_coe_val zero_le_one
    (fun x y ↦ by simpa only [one_mul] using Metric.GeodesicSphere.norm_sub_le_dist x y)
    (fun v hv ↦ ⟨⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩⟩, rfl⟩)
    hδ μ hbal hε

/-- **Balanced Dirac approximation on the Euclidean unit sphere** `Metric.sphere 0 1`:
every finite centered Borel measure on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` can be
approximated arbitrarily closely in `wfrDist δ` (`0 < δ`) by a centered finitely supported
measure. -/
theorem exists_finset_dirac_sphere_wfrDist_lt_and_integral_eq_zero {n : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    [IsFiniteMeasure μ]
    (hbal : ∫ u, (u : EuclideanSpace ℝ (Fin n)) ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (∀ i, 0 ≤ a i) ∧
      ∫ x, (x : EuclideanSpace ℝ (Fin n))
          ∂(∑ i : Fin m, ENNReal.ofReal (a i) • Measure.dirac (u i)) = 0 ∧
      wfrDist δ μ (∑ i : Fin m, ENNReal.ofReal (a i) • Measure.dirac (u i)) < ε := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact exists_finset_dirac_balanced_wfrDist_lt
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (u : EuclideanSpace ℝ (Fin n)))
    continuous_subtype_val zero_le_one
    (fun x y ↦ by rw [one_mul, Subtype.dist_eq, dist_eq_norm])
    (fun v hv ↦ ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩)
    hδ μ hbal hε

end Approximation

/-! ### 3. Discrete Finite-Support Semi-Coupling Extraction and Witnesses -/

section Discrete

private lemma isFiniteMeasure_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (a : ι → ℝ) (u : ι → α) :
    IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i)) :=
  ⟨by rw [measure_finset_sum_apply]; exact ENNReal.sum_lt_top.2 fun _ _ ↦ by simp⟩

private lemma finset_sum_dirac_singleton {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset ι} {u : ι → α} (hu : Set.InjOn u s)
    (a : ι → ℝ) {i : ι} (hi : i ∈ s) :
    (∑ k ∈ s, ENNReal.ofReal (a k) • Measure.dirac (u k)) {u i} = ENNReal.ofReal (a i) := by
  rw [measure_finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    have hne : u i ≠ u k := fun heq ↦ hki (hu (Finset.mem_coe.2 hk) (Finset.mem_coe.2 hi) heq.symm)
    simp [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne.symm)]
  · exact fun h ↦ absurd hi h

private lemma finset_sum_dirac_real_univ {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (u : ι → α) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i)).real univ = ∑ i ∈ s, a i := by
  rw [Measure.real, measure_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i hi ↦ ENNReal.toReal_ofReal (ha i hi)

private lemma sum_measureReal_singleton_fst_le {N ι κ : Type*} [MeasurableSpace N]
    [MeasurableSingletonClass N] {s : Finset ι} {t : Finset κ}
    {u : ι → N} (hu : Set.InjOn u s) {v : κ → N} (hv : Set.InjOn v t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {γ₀ : Measure (N × N)} [IsFiniteMeasure γ₀]
    (hfst : γ₀.map Prod.fst = ∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i))
    {i : ι} (hi : i ∈ s) :
    ∑ j ∈ t, γ₀.real {(u i, v j)} ≤ a i := by
  have hdisj : Set.PairwiseDisjoint (t : Set κ) (fun j ↦ ({(u i, v j)} : Set (N × N))) :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ Set.disjoint_singleton.2 fun heq ↦
      hne (hv hj₁ hj₂ (Prod.mk.inj heq).2)
  have hle_meas : ∑ j ∈ t, γ₀ {(u i, v j)} ≤ ENNReal.ofReal (a i) :=
    calc ∑ j ∈ t, γ₀ {(u i, v j)}
        = γ₀ (⋃ j ∈ t, {(u i, v j)}) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _).symm
      _ ≤ γ₀ (Prod.fst ⁻¹' {u i}) :=
          measure_mono (Set.iUnion₂_subset fun j _ _ hz ↦ by simp [Set.mem_singleton_iff.1 hz])
      _ = (γ₀.map Prod.fst) {u i} :=
          (Measure.map_apply measurable_fst (measurableSet_singleton _)).symm
      _ = ENNReal.ofReal (a i) := by rw [hfst, finset_sum_dirac_singleton hu a hi]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_meas
  rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top γ₀ _), ENNReal.toReal_ofReal (ha i hi)]
    at htoReal

private lemma measureReal_singleton_mul_sqrt_rnDeriv {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (γ₀ γ₁ : Measure α) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    (z : α) :
    (γ₀ + γ₁).real {z} *
        (Real.sqrt (γ₀.rnDeriv (γ₀ + γ₁) z).toReal *
          Real.sqrt (γ₁.rnDeriv (γ₀ + γ₁) z).toReal) =
      Real.sqrt (γ₀.real {z}) * Real.sqrt (γ₁.real {z}) := by
  set γ := γ₀ + γ₁
  have hrn (m : Measure α) [IsFiniteMeasure m] (hm : m ≤ γ) :
      m {z} = m.rnDeriv γ z * γ {z} := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq m γ hm.absolutelyContinuous]
    rw [withDensity_apply _ (measurableSet_singleton z), lintegral_singleton]
  by_cases hz : γ {z} = 0
  · have h0 : γ₀ {z} = 0 := nonpos_iff_eq_zero.1 ((Measure.le_add_right le_rfl {z}).trans_eq hz)
    have h1 : γ₁ {z} = 0 := nonpos_iff_eq_zero.1 ((Measure.le_add_left le_rfl {z}).trans_eq hz)
    simp [Measure.real, hz, h0, h1]
  · have hlt (m : Measure α) [IsFiniteMeasure m] (hm : m ≤ γ) :
        Real.sqrt (m.real {z}) = Real.sqrt (m.rnDeriv γ z).toReal * Real.sqrt (γ.real {z}) := by
      have heq := hrn m hm
      have htop : m.rnDeriv γ z ≠ ∞ := fun ht ↦
        measure_ne_top m {z} (heq.trans (by rw [ht, ENNReal.top_mul hz]))
      rw [Measure.real, heq, ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg]; rfl
    rw [hlt γ₀ (Measure.le_add_right le_rfl), hlt γ₁ (Measure.le_add_left le_rfl)]
    have hsq : Real.sqrt (γ.real {z}) * Real.sqrt (γ.real {z}) = γ.real {z} :=
      Real.mul_self_sqrt measureReal_nonneg
    calc γ.real {z} * (Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal)
        = (Real.sqrt (γ.real {z}) * Real.sqrt (γ.real {z})) *
            (Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal) := by rw [hsq]
      _ = _ := by ring

/-- **Exact discrete semi-coupling evaluation**: for any semi-coupling `(γ₀, γ₁)` between finitely
supported nonnegative Dirac sums on injective support families `u` on `s` and `v` on `t`, the
atom weights `A i j := γ₀.real {(u i, v j)}` and `B i j := γ₁.real {(u i, v j)}` are nonnegative,
have row/column sums bounded by `a i` and `b j`, and satisfy the exact `wfrFunctional` formula. -/
theorem wfrFunctional_finset_dirac_eq {N ι κ : Type*} [PseudoMetricSpace N] [MeasurableSpace N]
    [MeasurableSingletonClass N] (δ : ℝ) {s : Finset ι} {t : Finset κ}
    {u : ι → N} (hu : Set.InjOn u s) {v : κ → N} (hv : Set.InjOn v t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j ∈ t, 0 ≤ b j)
    {γ₀ γ₁ : Measure (N × N)}
    (hsc : IsSemiCoupling γ₀ γ₁
      (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i))
      (∑ j ∈ t, ENNReal.ofReal (b j) • Measure.dirac (v j))) :
    let A : ι → κ → ℝ := fun i j ↦ γ₀.real {(u i, v j)}
    let B : ι → κ → ℝ := fun i j ↦ γ₁.real {(u i, v j)}
    (∀ i ∈ s, ∀ j ∈ t, 0 ≤ A i j ∧ 0 ≤ B i j) ∧
      (∀ i ∈ s, ∑ j ∈ t, A i j ≤ a i) ∧
      (∀ j ∈ t, ∑ i ∈ s, B i j ≤ b j) ∧
      wfrFunctional δ γ₀ γ₁ =
        4 * δ ^ 2 * (∑ i ∈ s, a i + ∑ j ∈ t, b j -
          2 * ∑ i ∈ s, ∑ j ∈ t,
            Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) := by
  classical
  set μ := ∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i)
  set ν := ∑ j ∈ t, ENNReal.ofReal (b j) • Measure.dirac (v j)
  have : IsFiniteMeasure μ := isFiniteMeasure_finset_sum_dirac s a u
  have : IsFiniteMeasure ν := isFiniteMeasure_finset_sum_dirac t b v
  have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
  set A : ι → κ → ℝ := fun i j ↦ γ₀.real {(u i, v j)}
  set B : ι → κ → ℝ := fun i j ↦ γ₁.real {(u i, v j)}
  have hcol : ∀ j ∈ t, ∑ i ∈ s, B i j ≤ b j := fun j hj ↦ by
    have hsw := sum_measureReal_singleton_fst_le hv hu hb hsc.swap.1 hj
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le hsw
    dsimp only [B]
    rw [Measure.real, Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' {(v j, u i)} = {(u i, v j)} by ext ⟨x, y⟩; simp [and_comm]]
  refine ⟨fun _ _ _ _ ↦ ⟨measureReal_nonneg, measureReal_nonneg⟩,
    fun i hi ↦ sum_measureReal_singleton_fst_le hu hv ha hsc.1 hi, hcol, ?_⟩
  set γ := γ₀ + γ₁
  set U : Set N := u '' (s : Set ι); set V : Set N := v '' (t : Set κ)
  have hU : MeasurableSet U := (s.finite_toSet.image u).measurableSet
  have hV : MeasurableSet V := (t.finite_toSet.image v).measurableSet
  have hγ₀_out : ∀ᵐ z ∂γ, z.1 ∉ U → γ₀.rnDeriv γ z = 0 := by
    have hμU : μ Uᶜ = 0 := by
      rw [measure_finset_sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem : u i ∉ Uᶜ := fun hc ↦ hc ⟨i, Finset.mem_coe.2 hi, rfl⟩
      simp [smul_apply, Measure.dirac_apply' _ hU.compl, indicator_of_notMem hmem]
    have h0 : γ₀ (Prod.fst ⁻¹' Uᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst hU.compl, hsc.1, hμU]
    have hwd : ∫⁻ z in Prod.fst ⁻¹' Uᶜ, γ₀.rnDeriv γ z ∂γ = 0 := by
      rw [← withDensity_apply _ (hU.compl.preimage measurable_fst),
        Measure.withDensity_rnDeriv_eq γ₀ γ (Measure.le_add_right le_rfl).absolutelyContinuous, h0]
    exact (setLIntegral_eq_zero_iff' (hU.compl.preimage measurable_fst)
      (Measure.measurable_rnDeriv _ _).aemeasurable).1 hwd
  have hγ₁_out : ∀ᵐ z ∂γ, z.2 ∉ V → γ₁.rnDeriv γ z = 0 := by
    have hνV : ν Vᶜ = 0 := by
      rw [measure_finset_sum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hmem : v j ∉ Vᶜ := fun hc ↦ hc ⟨j, Finset.mem_coe.2 hj, rfl⟩
      simp [smul_apply, Measure.dirac_apply' _ hV.compl, indicator_of_notMem hmem]
    have h0 : γ₁ (Prod.snd ⁻¹' Vᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd hV.compl, hsc.2, hνV]
    have hwd : ∫⁻ z in Prod.snd ⁻¹' Vᶜ, γ₁.rnDeriv γ z ∂γ = 0 := by
      rw [← withDensity_apply _ (hV.compl.preimage measurable_snd),
        Measure.withDensity_rnDeriv_eq γ₁ γ (Measure.le_add_left le_rfl).absolutelyContinuous, h0]
    exact (setLIntegral_eq_zero_iff' (hV.compl.preimage measurable_snd)
      (Measure.measurable_rnDeriv _ _).aemeasurable).1 hwd
  set S : Finset (N × N) := (s ×ˢ t).image fun p ↦ (u p.1, v p.2)
  set F : N × N → ℝ := fun z ↦
    Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2
  have hF_ae : F =ᵐ[γ] fun z ↦ ∑ w ∈ S, ({w} : Set (N × N)).indicator (fun _ ↦ F w) z := by
    filter_upwards [hγ₀_out, hγ₁_out] with z hz₀ hz₁
    by_cases hz : z ∈ S
    · rw [Finset.sum_eq_single z]
      · simp
      · intro w _ hwz; simp [indicator_of_notMem (Set.mem_singleton_iff.not.2 hwz.symm)]
      · exact fun h ↦ absurd hz h
    · rw [Finset.sum_eq_zero fun w hw ↦ by
        have hne : z ∉ ({w} : Set (N × N)) := fun hzw ↦ hz (Set.mem_singleton_iff.1 hzw ▸ hw)
        rw [indicator_of_notMem hne]]
      by_cases hzU : z.1 ∈ U
      · have hzV : z.2 ∉ V := fun ⟨j, hj, hjz⟩ ↦ by
          obtain ⟨i, hi, hiz⟩ := hzU
          exact hz (Finset.mem_image.2 ⟨(i, j),
            Finset.mem_product.2 ⟨Finset.mem_coe.1 hi, Finset.mem_coe.1 hj⟩, Prod.ext hiz hjz⟩)
        simp [F, hz₁ hzV]
      · simp [F, hz₀ hzU]
  have hint_eq : ∫ z, F z ∂γ =
      ∑ i ∈ s, ∑ j ∈ t, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) := by
    rw [integral_congr_ae hF_ae, integral_finsetSum S fun w _ ↦
      (integrable_const (F w)).indicator (measurableSet_singleton w)]
    simp_rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
    have hinj : Set.InjOn (fun p : ι × κ ↦ (u p.1, v p.2)) (s ×ˢ t : Finset (ι × κ)) :=
      fun p hp q hq heq ↦ Prod.ext
        (hu (Finset.mem_product.1 hp).1 (Finset.mem_product.1 hq).1 (Prod.mk.inj heq).1)
        (hv (Finset.mem_product.1 hp).2 (Finset.mem_product.1 hq).2 (Prod.mk.inj heq).2)
    rw [Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc γ.real {(u i, v j)} * F (u i, v j)
        = (γ.real {(u i, v j)} *
            (Real.sqrt (γ₀.rnDeriv γ (u i, v j)).toReal *
              Real.sqrt (γ₁.rnDeriv γ (u i, v j)).toReal)) * wfrKernel δ (u i) (v j) := by ring
      _ = Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j) := by
          rw [measureReal_singleton_mul_sqrt_rnDeriv]
  have hγ₀_univ : γ₀.real univ = ∑ i ∈ s, a i := by
    have hμ_eq : γ₀.real univ = μ.real univ := by
      rw [← hsc.1, Measure.real, Measure.real,
        Measure.map_apply measurable_fst .univ, preimage_univ]
    rw [hμ_eq, finset_sum_dirac_real_univ s u ha]
  have hγ₁_univ : γ₁.real univ = ∑ j ∈ t, b j := by
    have hν_eq : γ₁.real univ = ν.real univ := by
      rw [← hsc.2, Measure.real, Measure.real,
        Measure.map_apply measurable_snd .univ, preimage_univ]
    rw [hν_eq, finset_sum_dirac_real_univ t v hb]
  rw [wfrFunctional_def, wfrFunctionalWith_def, hγ₀_univ, hγ₁_univ, hint_eq]

/-- **Lower bound on `wfrFunctional` for discrete marginals**: for any semi-coupling `(γ₀, γ₁)`
between finitely supported nonnegative Dirac sums on injective support families `u` on `s` and `v`
on `t`, the atom weights `A i j := γ₀.real {(u i, v j)}` and `B i j := γ₁.real {(u i, v j)}` are
nonnegative, satisfy the row/column marginal inequalities, and bound `wfrFunctional δ γ₀ γ₁` from
below. -/
theorem wfrFunctional_finset_dirac_ge {N ι κ : Type*} [PseudoMetricSpace N] [MeasurableSpace N]
    [MeasurableSingletonClass N] (δ : ℝ) {s : Finset ι} {t : Finset κ}
    {u : ι → N} (hu : Set.InjOn u s) {v : κ → N} (hv : Set.InjOn v t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j ∈ t, 0 ≤ b j)
    {γ₀ γ₁ : Measure (N × N)}
    (hsc : IsSemiCoupling γ₀ γ₁
      (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i))
      (∑ j ∈ t, ENNReal.ofReal (b j) • Measure.dirac (v j))) :
    let A : ι → κ → ℝ := fun i j ↦ γ₀.real {(u i, v j)}
    let B : ι → κ → ℝ := fun i j ↦ γ₁.real {(u i, v j)}
    (∀ i ∈ s, ∀ j ∈ t, 0 ≤ A i j ∧ 0 ≤ B i j) ∧
      (∀ i ∈ s, ∑ j ∈ t, A i j ≤ a i) ∧
      (∀ j ∈ t, ∑ i ∈ s, B i j ≤ b j) ∧
      4 * δ ^ 2 * (∑ i ∈ s, a i + ∑ j ∈ t, b j -
        2 * ∑ i ∈ s, ∑ j ∈ t, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) ≤
          wfrFunctional δ γ₀ γ₁ := by
  obtain ⟨hnn, hrow, hcol, heq⟩ := wfrFunctional_finset_dirac_eq δ hu hv ha hb hsc
  exact ⟨hnn, hrow, hcol, heq.symm.le⟩

/-- **Discrete weight-matrix extraction up to `ε`**: for finitely supported nonnegative Dirac sums
on injective support families `u` on `s` and `v` on `t` and any `0 < ε`, there exist nonnegative
weight matrices `A, B : ι → κ → ℝ` with row sums `≤ a i` and column sums `≤ b j` whose discrete
WFR energy is strictly below `wfrDist δ μ ν ^ 2 + ε`. -/
theorem exists_discrete_weights_wfrDist_sq_add_gt {N ι κ : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [MeasurableSingletonClass N] (δ : ℝ) {s : Finset ι} {t : Finset κ}
    {u : ι → N} (hu : Set.InjOn u s) {v : κ → N} (hv : Set.InjOn v t)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j ∈ t, 0 ≤ b j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : ι → κ → ℝ,
      (∀ i ∈ s, ∀ j ∈ t, 0 ≤ A i j ∧ 0 ≤ B i j) ∧
      (∀ i ∈ s, ∑ j ∈ t, A i j ≤ a i) ∧
      (∀ j ∈ t, ∑ i ∈ s, B i j ≤ b j) ∧
      4 * δ ^ 2 * (∑ i ∈ s, a i + ∑ j ∈ t, b j -
        2 * ∑ i ∈ s, ∑ j ∈ t, Real.sqrt (A i j) * Real.sqrt (B i j) * wfrKernel δ (u i) (v j)) <
          wfrDist δ
            (∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i))
            (∑ j ∈ t, ENNReal.ofReal (b j) • Measure.dirac (v j)) ^ 2 + ε := by
  set μ := ∑ i ∈ s, ENNReal.ofReal (a i) • Measure.dirac (u i)
  set ν := ∑ j ∈ t, ENNReal.ofReal (b j) • Measure.dirac (v j)
  have : IsFiniteMeasure μ := isFiniteMeasure_finset_sum_dirac s a u
  have : IsFiniteMeasure ν := isFiniteMeasure_finset_sum_dirac t b v
  have hlt : sInf {r : ℝ | ∃ γ₀ γ₁, IsSemiCoupling γ₀ γ₁ μ ν ∧ wfrFunctional δ γ₀ γ₁ = r} <
      wfrDist δ μ ν ^ 2 + ε := by rw [← wfrDist_sq_eq_sInf]; linarith
  obtain ⟨_, ⟨γ₀, γ₁, hsc, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt (wfrFunctional_set_nonempty δ μ ν) hlt
  obtain ⟨hnn, hrow, hcol, heq⟩ := wfrFunctional_finset_dirac_eq δ hu hv ha hb hsc
  exact ⟨fun i j ↦ γ₀.real {(u i, v j)}, fun i j ↦ γ₁.real {(u i, v j)},
    hnn, hrow, hcol, heq ▸ hr⟩

/-- Nontrivial separation and upper-bound witness on `ℝ`: `Measure.dirac 0` and `Measure.dirac 1`
have strictly positive `wfrDist 1`, bounded above by `2 * √(2 - 2 * cos (1 / 2))`. -/
theorem wfrDist_dirac_zero_one_pos_witness :
    0 < wfrDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ∧
      wfrDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) ≤
        2 * Real.sqrt (2 - 2 * Real.cos (1 / 2)) := by
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (wfrDist_nonneg 1 _ _) fun h ↦ ?_
    have heq := (wfrDist_eq_zero_iff zero_lt_one _ _).1 h.symm
    have h0 := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) heq
    simp at h0
  · set γ : Measure (ℝ × ℝ) := Measure.dirac ((0 : ℝ), (1 : ℝ))
    have hsc : IsSemiCoupling γ γ (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) :=
      ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
    have hfunc : wfrFunctional 1 γ γ = 4 * (2 - 2 * Real.cos (1 / 2)) := by
      have h := wfrFunctional_finset_sum (N := ℝ) 1 (s := ({0} : Finset ℕ)) (t := ({0} : Finset ℕ))
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (by simp [Set.InjOn])
        (A := fun _ _ ↦ 1) (B := fun _ _ ↦ 1) (by simp) (by simp)
      simp only [Finset.sum_singleton, ENNReal.ofReal_one, one_smul, one_pow, mul_one,
        Real.sqrt_one] at h
      have hk : wfrKernel 1 (0 : ℝ) 1 = Real.cos (1 / 2) := by
        rw [wfrKernel_def, Real.dist_eq, zero_sub, abs_neg, abs_one, mul_one,
          min_eq_left (by linarith [Real.pi_gt_three])]
      rw [h, hk]; ring
    calc wfrDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))
        ≤ Real.sqrt (wfrFunctional 1 γ γ) := wfrDist_le_sqrt_wfrFunctional 1 hsc
      _ = 2 * Real.sqrt (2 - 2 * Real.cos (1 / 2)) := by
          rw [hfunc, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]

/-- Positive and negative balanced-measure witnesses on the geodesic unit $2$-sphere
`Metric.GeodesicSphere (EuclideanSpace ℝ (Fin 3))`. -/
theorem exists_balanced_and_unbalanced_geodesicSphere_witness :
    (∃ μ : Measure (Metric.GeodesicSphere (EuclideanSpace ℝ (Fin 3))),
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧
        ∫ u, (u.val : EuclideanSpace ℝ (Fin 3)) ∂μ = 0) ∧
    (∃ μ : Measure (Metric.GeodesicSphere (EuclideanSpace ℝ (Fin 3))),
      IsFiniteMeasure μ ∧
        ∫ u, (u.val : EuclideanSpace ℝ (Fin 3)) ∂μ ≠ 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let p : Metric.GeodesicSphere (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩⟩
  let q : Metric.GeodesicSphere (EuclideanSpace ℝ (Fin 3)) :=
    ⟨⟨-e₀, mem_sphere_zero_iff_norm.2 (by simp [he₀])⟩⟩
  have hcont : Continuous fun u : Metric.GeodesicSphere (EuclideanSpace ℝ (Fin 3)) ↦
      (u.val : EuclideanSpace ℝ (Fin 3)) := Metric.GeodesicSphere.continuous_coe_val
  refine ⟨⟨Measure.dirac p + Measure.dirac q, inferInstance,
      Measure.measure_univ_ne_zero.1 (by simp), ?_⟩,
    ⟨Measure.dirac p, inferInstance, ?_⟩⟩
  · rw [integral_add_measure
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_dirac, integral_dirac]
    exact add_neg_cancel e₀
  · rw [integral_dirac]
    intro h0; have := congrArg norm h0; simp [p, he₀] at this

end Discrete

end MeasureTheory
