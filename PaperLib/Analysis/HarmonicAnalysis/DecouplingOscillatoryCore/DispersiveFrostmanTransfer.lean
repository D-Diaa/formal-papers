module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Analysis.PDE.DispersiveDivergence.FractalMaximalKernel
import PaperLib.MeasureTheory.Geometric.FrostmanLemma

/-!
# Dispersive Frostman Maximal-to-Dimension Transfer

Abstract Frostman transfer machinery for radial-phase dispersive operators on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. Linearity, uniform Sobolev bounds, and continuity of
   `PaperLib.DispersiveDivergence.smoothRadialDispersiveOp`.
2. Borel-measurable null-superset extraction from an $L^p(\mu)$ Schwartz $(N, t)$-maximal bound.
3. Frostman maximal-to-dimension transfer bounding
   `PaperLib.DispersiveDivergence.dispersiveDivergenceDim`.

## Main definitions

No new public data types are introduced; all results operate on
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace`,
`PaperLib.DispersiveDivergence.smoothRadialDispersiveOp`,
`PaperLib.DispersiveDivergence.dispersiveDivergenceDim`, and `MeasureTheory.IsFrostmanMeasure`.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` (continuity):
  `smoothRadialDispersiveOp_add`, `smoothRadialDispersiveOp_smul`,
  `norm_smoothRadialDispersiveOp_le`, `continuous_smoothRadialDispersiveOp_time`,
  `continuous_smoothRadialDispersiveOp_space`, `continuous_smoothRadialDispersiveOp_sobolev`.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` (Borel null superset):
  `exists_measurable_null_superset_of_schwartz_maximal`,
  `exists_measurable_null_superset_of_schwartz_eLpNorm_maximal`.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` (Frostman transfer):
  `dispersiveDivergenceDim_le_of_frostman_schwartz_maximal`.

## References

* L. Carleson, *Some analytic problems related to statistical mechanics*, Lecture Notes in Math.
  779, Springer (1980), 5–45.
* B. E. J. Dahlberg and C. E. Kenig, *A note on the almost everywhere behavior of solutions to the
  Schrödinger equation*, Lecture Notes in Math. 908, Springer (1982), 205–209.
* P. Sjölin, *Regularity of solutions to the Schrödinger equation*, Duke Math. J. 55 (1987),
  699–715.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators
open scoped SchwartzMap

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

open PaperLib.DispersiveDivergence

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma norm_exp_I_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma measurable_oscPhase {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ) (t : ℝ) (x : Euc n) :
    Measurable fun ξ : Euc n ↦ Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) :=
  Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
    Complex.continuous_ofReal.measurable.comp <|
      (continuous_const.inner continuous_id).measurable.add
        (measurable_const.mul (hψ.comp continuous_norm.measurable))

private lemma measurable_gaussianCutoff {n : ℕ} (N : ℕ) :
    Measurable fun ξ : Euc n ↦ dispersiveGaussianCutoff N ξ := by
  simp_rw [dispersiveGaussianCutoff_apply]
  exact Real.continuous_exp.measurable.comp (((continuous_norm.pow 2).div_const _).neg.measurable)

private lemma integrable_gauss_euc {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : Euc n ↦ Real.exp (-a * ‖ξ‖ ^ 2)) volume := by
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  change Integrable (fun x : Fin n → ℝ ↦
    Real.exp (-a * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2)) volume
  rw [show (fun x : Fin n → ℝ ↦ Real.exp (-a * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (x i) ^ 2) by
    funext x; rw [show ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 by
      simp [EuclideanSpace.norm_sq_eq], Finset.mul_sum, Real.exp_sum]]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha

private lemma gaussianCutoff_weight_bound {n : ℕ} (N : ℕ) (s : ℝ) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ ξ : Euc n,
      (dispersiveGaussianCutoff (N + 1) ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) ≤
        A * Real.exp (-a * ‖ξ‖ ^ 2) := by
  let a : ℝ := (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹; let k : ℕ := ⌈max (-s) 0⌉₊ + 1
  let c : ℝ := ((k : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2))⁻¹
  refine ⟨(c⁻¹) ^ k, a, by positivity, by positivity, fun ξ ↦ ?_⟩
  have hc_pos : 0 < c := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hrpow : (1 + ‖ξ‖ ^ 2) ^ (-s) ≤ (1 + ‖ξ‖ ^ 2) ^ k := by
    rw [← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) k]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖])
      ((le_max_left (-s) 0).trans ((Nat.le_ceil _).trans (by norm_cast; omega)))
  have hlin : 1 + ‖ξ‖ ^ 2 ≤ c⁻¹ * Real.exp (c * ‖ξ‖ ^ 2) := by
    have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
      (by exact_mod_cast Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)))
    calc 1 + ‖ξ‖ ^ 2 = c⁻¹ * (c + c * ‖ξ‖ ^ 2) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * Real.exp (c * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (c * ‖ξ‖ ^ 2)]) (by positivity)
  have hpow : (1 + ‖ξ‖ ^ 2) ^ k ≤ (c⁻¹) ^ k * Real.exp (a * ‖ξ‖ ^ 2) :=
    (pow_le_pow_left₀ (by positivity) hlin k).trans_eq (by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; dsimp [a, c]; field_simp [hk_pos.ne'])
  calc (dispersiveGaussianCutoff (N + 1) ξ) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s)
      = Real.exp (-2 * a * ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ (-s) := by
        rw [dispersiveGaussianCutoff_apply, ← Real.exp_nat_mul]; congr 2; dsimp [a]; push_cast; ring
    _ ≤ Real.exp (-2 * a * ‖ξ‖ ^ 2) * ((c⁻¹) ^ k * Real.exp (a * ‖ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hrpow.trans hpow) (Real.exp_pos _).le
    _ = (c⁻¹) ^ k * Real.exp (-a * ‖ξ‖ ^ 2) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma integrable_cutoff_sobolev {n : ℕ} {s : ℝ} (N : ℕ) (f : DispersiveSobolevSpace n s) :
    Integrable (fun ξ : Euc n ↦ |dispersiveGaussianCutoff (N + 1) ξ| * ‖f ξ‖) volume := by
  obtain ⟨_, a, _, ha, hbd⟩ := gaussianCutoff_weight_bound (n := n) N s
  exact gaussian_mult_integrable ha (measurable_gaussianCutoff (N + 1)) hbd f

private lemma integrable_cutoff_oscPhase_sobolev {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (N : ℕ) (t : ℝ) (f : DispersiveSobolevSpace n s) (x : Euc n) :
    Integrable (fun ξ : Euc n ↦ (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) volume :=
  (integrable_cutoff_sobolev N f).mono'
    (((Complex.continuous_ofReal.measurable.comp (measurable_gaussianCutoff (N + 1))).mul
      (measurable_oscPhase hψ t x)).aestronglyMeasurable.mul (sobolev_aestronglyMeasurable f))
    (ae_of_all _ fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one])

/-!
### Section 1: Continuity and Linearity of
`PaperLib.DispersiveDivergence.smoothRadialDispersiveOp`
-/

/-- Additivity of `PaperLib.DispersiveDivergence.smoothRadialDispersiveOp` in the Sobolev data
argument. -/
theorem smoothRadialDispersiveOp_add {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (N : ℕ) (t : ℝ) (f g : DispersiveSobolevSpace n s) (x : EuclideanSpace ℝ (Fin n)) :
    smoothRadialDispersiveOp ψ (N + 1) t (f + g) x =
      smoothRadialDispersiveOp ψ (N + 1) t f x +
        smoothRadialDispersiveOp ψ (N + 1) t g x := by
  simp_rw [smoothRadialDispersiveOp_apply]
  rw [← smul_add, ← integral_add (integrable_cutoff_oscPhase_sobolev hψ N t f x)
    (integrable_cutoff_oscPhase_sobolev hψ N t g x)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [weightMeasure_ae_eq_iff.mp (Lp.coeFn_add f g)] with ξ hξ
  rw [hξ, Pi.add_apply, mul_add]

/-- Scalar homogeneity of `PaperLib.DispersiveDivergence.smoothRadialDispersiveOp` in the Sobolev
data argument. -/
theorem smoothRadialDispersiveOp_smul {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    (N : ℕ) (t : ℝ) (c : ℂ) (f : DispersiveSobolevSpace n s)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothRadialDispersiveOp ψ (N + 1) t (c • f) x =
      c * smoothRadialDispersiveOp ψ (N + 1) t f x := by
  simp_rw [smoothRadialDispersiveOp_apply]
  have heq : (∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * (c • f) ξ) =
      ∫ ξ : Euc n, c * ((dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [weightMeasure_ae_eq_iff.mp (Lp.coeFn_smul c f)] with ξ hξ
    rw [hξ, Pi.smul_apply, smul_eq_mul]; ring
  rw [Complex.real_smul, Complex.real_smul, heq, integral_const_mul c]; ring

private lemma cauchy_schwarz_unit_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hpq : Integrable (fun a ↦ p a * q a) μ)
    (hp2 : Integrable (fun a ↦ (p a) ^ 2) μ) (hq2 : Integrable (fun a ↦ (q a) ^ 2) μ)
    (hp_bd : (∫ a, (p a) ^ 2 ∂μ) ≤ 1) (hq_bd : (∫ a, (q a) ^ 2 ∂μ) ≤ 1) :
    (∫ a, p a * q a ∂μ) ≤ 1 := by
  have hle := integral_mono hpq ((hp2.add hq2).const_mul (1 / 2 : ℝ)) fun a ↦ by
    have : 0 ≤ (p a - q a) ^ 2 := sq_nonneg _
    change p a * q a ≤ (1 / 2 : ℝ) * ((p a) ^ 2 + (q a) ^ 2); linarith
  have hsum : (∫ a, (1 / 2 : ℝ) * ((p a) ^ 2 + (q a) ^ 2) ∂μ) ≤ 1 := by
    rw [integral_const_mul, integral_add hp2 hq2]; linarith
  exact hle.trans (by simpa only [Pi.add_apply] using hsum)

/-- Uniform pointwise bound on
`PaperLib.DispersiveDivergence.smoothRadialDispersiveOp ψ (N + 1) t f x`. -/
theorem norm_smoothRadialDispersiveOp_le {n : ℕ} {s : ℝ} (ψ : ℝ → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : DispersiveSobolevSpace n s) (t : ℝ)
      (x : EuclideanSpace ℝ (Fin n)),
      ‖smoothRadialDispersiveOp ψ (N + 1) t f x‖ ≤ C * ‖f‖ := by
  have h2pi := two_pi_pos
  obtain ⟨A, a, _, ha, hbd⟩ := gaussianCutoff_weight_bound (n := n) N s
  let pFn : Euc n → ℝ := fun ξ ↦ |dispersiveGaussianCutoff (N + 1) ξ| *
    (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2)
  have hp2_int : Integrable (fun ξ : Euc n ↦ (pFn ξ) ^ 2) volume := by
    refine ((integrable_gauss_euc ha).const_mul (A * (2 * Real.pi) ^ n)).mono'
      ((((continuous_abs.measurable.comp (measurable_gaussianCutoff (N + 1))).mul
        (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
          Or.inl (by simp only [Pi.add_apply, Pi.pow_apply]; positivity)).measurable)).mul
        measurable_const).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; have h1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [show (pFn ξ) ^ 2 = ((dispersiveGaussianCutoff (N + 1) ξ) ^ 2 *
        (1 + ‖ξ‖ ^ 2) ^ (-s)) * (2 * Real.pi) ^ n from by
      dsimp [pFn]; rw [mul_pow, mul_pow, sq_abs, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)),
        ← Real.rpow_mul h1.le, show -s / 2 * 2 = -s by ring, ← Real.rpow_two ((2 * Real.pi) ^
        ((n : ℝ) / 2)), ← Real.rpow_mul h2pi.le, show (n : ℝ) / 2 * 2 = (n : ℝ) by ring,
        Real.rpow_natCast],
      show A * (2 * Real.pi) ^ n * Real.exp (-a * ‖ξ‖ ^ 2) =
        A * Real.exp (-a * ‖ξ‖ ^ 2) * (2 * Real.pi) ^ n by ring]
    exact mul_le_mul_of_nonneg_right (hbd ξ) (pow_nonneg h2pi.le n)
  let M₁ : ℝ := Real.sqrt (∫ ξ : Euc n, (pFn ξ) ^ 2) + 1
  have hpi_inv_nn : 0 ≤ ((2 * Real.pi) ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg h2pi.le n)
  refine ⟨((2 * Real.pi) ^ n)⁻¹ * M₁, mul_nonneg hpi_inv_nn (by positivity), fun f t x ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [smoothRadialDispersiveOp_apply, norm_zero, mul_zero]
    have hint0 : (∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        (0 : DispersiveSobolevSpace n s) ξ) = 0 := by
      rw [← integral_zero (α := Euc n) (G := ℂ) (μ := volume)]
      refine integral_congr_ae ?_
      filter_upwards [weightMeasure_ae_eq_iff.mp
        (Lp.coeFn_zero ℂ 2 (dispersiveSobolevWeightMeasure n s))] with ξ hξ
      rw [hξ, Pi.zero_apply, mul_zero]
    rw [hint0, smul_zero, norm_zero]
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0; have hM₁_pos : 0 < M₁ := by positivity
    let qFn : Euc n → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) / (2 * Real.pi) ^ ((n : ℝ) / 2) * ‖f ξ‖
    have hq2 : ∀ ξ, (qFn ξ) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2 := fun ξ ↦ by
      have h1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      dsimp [qFn]; rw [mul_pow, div_pow, ← Real.rpow_two ((1 + ‖ξ‖ ^ 2) ^ (s / 2)),
        ← Real.rpow_mul h1.le, show s / 2 * 2 = s by ring, ← Real.rpow_two ((2 * Real.pi) ^
        ((n : ℝ) / 2)), ← Real.rpow_mul h2pi.le, show (n : ℝ) / 2 * 2 = (n : ℝ) by ring,
        Real.rpow_natCast]
    have hpq : ∀ ξ, pFn ξ * qFn ξ = |dispersiveGaussianCutoff (N + 1) ξ| * ‖f ξ‖ := fun ξ ↦ by
      have h1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      have hrp : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
      calc pFn ξ * qFn ξ = |dispersiveGaussianCutoff (N + 1) ξ| * ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) *
            (1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ((2 * Real.pi) ^ ((n : ℝ) / 2) /
            (2 * Real.pi) ^ ((n : ℝ) / 2)) * ‖f ξ‖ := by dsimp [pFn, qFn]; ring
        _ = _ := by rw [← Real.rpow_add h1, show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero,
            div_self hrp, mul_one, mul_one]
    have hcs : ∫ ξ : Euc n, pFn ξ * qFn ξ ≤ M₁ * ‖f‖ := by
      have hdiv := cauchy_schwarz_unit_L2 (p := fun ξ ↦ pFn ξ / M₁) (q := fun ξ ↦ qFn ξ / ‖f‖)
        ((((by simpa only [hpq] using integrable_cutoff_sobolev N f) :
          Integrable (fun ξ ↦ pFn ξ * qFn ξ) volume).div_const (M₁ * ‖f‖)).congr
          (ae_of_all _ fun ξ ↦ by dsimp only; ring_nf))
        ((hp2_int.div_const (M₁ ^ 2)).congr (ae_of_all _ fun ξ ↦ by dsimp only; rw [div_pow]))
        ((((by simpa only [hq2] using sobolev_integrable_weighted_sq f) :
          Integrable (fun ξ ↦ (qFn ξ) ^ 2) volume).div_const (‖f‖ ^ 2)).congr
          (ae_of_all _ fun ξ ↦ by dsimp only; rw [div_pow]))
        (by simp_rw [div_pow]; rw [integral_div]
            have hsq := Real.sq_sqrt
              (integral_nonneg (μ := volume) fun ξ : Euc n ↦ sq_nonneg (pFn ξ))
            exact div_le_one_of_le₀
              (by nlinarith [Real.sqrt_nonneg (∫ ξ : Euc n, (pFn ξ) ^ 2)]) (sq_nonneg M₁))
        (by simp_rw [div_pow, hq2]; rw [integral_div, ← norm_sobolev_sq f,
              div_self (pow_ne_zero 2 hf_pos.ne')])
      rw [show (fun ξ : Euc n ↦ (pFn ξ / M₁) * (qFn ξ / ‖f‖)) =
          fun ξ ↦ (pFn ξ * qFn ξ) / (M₁ * ‖f‖) from funext fun ξ ↦ by ring_nf, integral_div] at hdiv
      exact (div_le_one (by positivity)).mp hdiv
    rw [smoothRadialDispersiveOp_apply, norm_smul, Real.norm_of_nonneg hpi_inv_nn]
    exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one, hpq ξ])) |>.trans hcs)
      hpi_inv_nn).trans_eq (by ring)

private lemma continuous_smoothRadialDispersiveOp_param {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    (N : ℕ) (f : DispersiveSobolevSpace n s) {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] (tFn : α → ℝ) (xFn : α → Euc n) (ht : Continuous tFn)
    (hx : Continuous xFn)
    (hint : ∀ a : α, Integrable (fun ξ : Euc n ↦ (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
      Complex.exp (Complex.I * ((⟪xFn a, ξ⟫_ℝ + tFn a * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) volume) :
    Continuous fun a : α ↦ smoothRadialDispersiveOp ψ (N + 1) (tFn a) f (xFn a) := by
  simp_rw [smoothRadialDispersiveOp_apply]
  exact Continuous.const_smul (M := ℝ) (continuous_of_dominated
    (bound := fun ξ ↦ |dispersiveGaussianCutoff (N + 1) ξ| * ‖f ξ‖)
    (fun a ↦ (hint a).aestronglyMeasurable) (fun _ ↦ ae_of_all _ fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one])
    (integrable_cutoff_sobolev N f) (ae_of_all _ fun ξ ↦
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((hx.inner continuous_const).add
          (ht.mul continuous_const)))))).mul continuous_const)) _

/-- Time continuity of
`t ↦ PaperLib.DispersiveDivergence.smoothRadialDispersiveOp ψ (N + 1) t f x`. -/
theorem continuous_smoothRadialDispersiveOp_time {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (N : ℕ) (f : DispersiveSobolevSpace n s)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun t : ℝ ↦ smoothRadialDispersiveOp ψ (N + 1) t f x :=
  continuous_smoothRadialDispersiveOp_param N f id (fun _ ↦ x) continuous_id continuous_const
    (fun t ↦ integrable_cutoff_oscPhase_sobolev hψ N t f x)

/-- Spatial continuity of
`x ↦ PaperLib.DispersiveDivergence.smoothRadialDispersiveOp ψ (N + 1) t f x`. -/
theorem continuous_smoothRadialDispersiveOp_space {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (N : ℕ) (t : ℝ) (f : DispersiveSobolevSpace n s) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      smoothRadialDispersiveOp ψ (N + 1) t f x :=
  continuous_smoothRadialDispersiveOp_param N f (fun _ ↦ t) id continuous_const continuous_id
    (fun x ↦ integrable_cutoff_oscPhase_sobolev hψ N t f x)

/-- Continuity of
`f ↦ PaperLib.DispersiveDivergence.smoothRadialDispersiveOp ψ (N + 1) t f x`. -/
theorem continuous_smoothRadialDispersiveOp_sobolev {n : ℕ} {s : ℝ} {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (N : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun f : DispersiveSobolevSpace n s ↦
      smoothRadialDispersiveOp ψ (N + 1) t f x := by
  obtain ⟨C, hC_nn, hbd⟩ := norm_smoothRadialDispersiveOp_le (n := n) (s := s) ψ N
  refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε / (C + 1), by positivity, fun {g} hgf ↦ ?_⟩
  have hsub : smoothRadialDispersiveOp ψ (N + 1) t g x -
      smoothRadialDispersiveOp ψ (N + 1) t f x =
        smoothRadialDispersiveOp ψ (N + 1) t (g - f) x := by
    have hadd := smoothRadialDispersiveOp_add hψ N t (g - f) f x
    rw [sub_add_cancel] at hadd; exact (eq_sub_iff_add_eq.mpr hadd.symm).symm
  rw [dist_eq_norm, hsub]
  calc ‖smoothRadialDispersiveOp ψ (N + 1) t (g - f) x‖ ≤ C * ‖g - f‖ := hbd (g - f) t x
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hgf.le) hC_nn
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Section 2: Borel Superset and Maximal-to-Convergence Theorem -/

private def schwartzFreqRep {n : ℕ} (s : ℝ) (φ : 𝓢(Euc n, ℂ)) :
    DispersiveSobolevSpace n s :=
  physFourierCLE n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)

private lemma denseRange_schwartzFreqRep {n : ℕ} (s : ℝ) :
    DenseRange (schwartzFreqRep (n := n) s) :=
  (physFourierCLE n s).surjective.denseRange.comp
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    (physFourierCLE n s).continuous

private lemma schwartzFreqRep_ae_fourier {n : ℕ} (s : ℝ) (φ : 𝓢(Euc n, ℂ)) :
    (schwartzFreqRep (n := n) s φ : Euc n → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
  filter_upwards [physFourierCLE_toBesselPotentialSpaceCLM_ae s φ] with ξ hξ
  rw [schwartzFreqRep, hξ, SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hchar : Complex.exp (-(Complex.I * ⟪y, ξ⟫_ℝ)) =
      (𝐞 (-⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) : ℂ) := by
    rw [Real.fourierChar_apply, inner_smul_right]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  rw [hchar, Circle.smul_def, smul_eq_mul]

private lemma integrable_schwartz_fourier_scaled {n : ℕ} (φ : 𝓢(Euc n, ℂ)) :
    Integrable (fun ξ : Euc n ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)) volume := by
  let ψSch : 𝓢(Euc n, ℂ) := 𝓕 φ
  have hemb : MeasurableEmbedding (fun ξ : Euc n ↦ (2 * Real.pi)⁻¹ • ξ) :=
    (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹ (inv_ne_zero two_pi_pos.ne')).measurableEmbedding
  have hmap : Measure.map (fun ξ : Euc n ↦ (2 * Real.pi)⁻¹ • ξ) volume =
      ENNReal.ofReal (|((2 * Real.pi)⁻¹) ^ n|⁻¹) • volume := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (μ := (volume : Measure (Euc n))) (inv_ne_zero two_pi_pos.ne')
  rw [show (fun ξ : Euc n ↦ ψSch ((2 * Real.pi)⁻¹ • ξ)) =
      (ψSch : Euc n → ℂ) ∘ (fun ξ ↦ (2 * Real.pi)⁻¹ • ξ) from rfl,
    ← hemb.integrable_map_iff, hmap]
  exact ψSch.integrable.smul_measure ENNReal.ofReal_ne_top

private lemma iSup_Ioo_eNorm_eq_rat {δ₀ : ℝ} (qSeq : ℕ → ℚ)
    (hqSeq : Function.Surjective qSeq) {g : ℝ → ℂ} (hg : Continuous g) :
    (⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖g t‖ₑ) =
      ⨆ k : ℕ, if (qSeq k : ℝ) ∈ Set.Ioo (-δ₀) δ₀ then ‖g (qSeq k)‖ₑ else 0 := by
  refine le_antisymm (iSup₂_le fun t ht ↦ le_of_forall_lt fun r hr ↦ ?_) (iSup_le fun k ↦ ?_)
  · obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
      (isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_eNorm.comp hg))) ⟨t, ht, hr⟩
    obtain ⟨k, rfl⟩ := hqSeq q
    exact lt_of_lt_of_le (by simp only [hq.1, ↓reduceIte]; exact hq.2) (le_iSup (fun j : ℕ ↦
      if (qSeq j : ℝ) ∈ Set.Ioo (-δ₀) δ₀ then ‖g (qSeq j)‖ₑ else 0) k)
  · split_ifs with hk
    · exact le_iSup₂ (f := fun t _ ↦ ‖g t‖ₑ) (qSeq k : ℝ) hk
    · exact bot_le

private lemma measurable_iSup_Ioo_eNorm {n : ℕ} (δ₀ : ℝ) {F : ℝ → Euc n → ℂ}
    (hFt : ∀ x, Continuous fun t ↦ F t x) (hFx : ∀ t, Continuous fun x ↦ F t x) :
    Measurable fun x : Euc n ↦ ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖F t x‖ₑ := by
  obtain ⟨qSeq, hqSeq⟩ := exists_surjective_nat ℚ
  rw [show (fun x : Euc n ↦ ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖F t x‖ₑ) =
      fun x : Euc n ↦ ⨆ k : ℕ, if (qSeq k : ℝ) ∈ Set.Ioo (-δ₀) δ₀ then ‖F (qSeq k) x‖ₑ else 0
      from funext fun x ↦ iSup_Ioo_eNorm_eq_rat qSeq hqSeq (hFt x)]
  refine Measurable.iSup fun k ↦ ?_
  by_cases hk : (qSeq k : ℝ) ∈ Set.Ioo (-δ₀) δ₀
  · simp only [hk, ↓reduceIte]; exact (continuous_eNorm.comp (hFx (qSeq k : ℝ))).measurable
  · simp only [hk, ↓reduceIte, measurable_const]

private lemma uniform_cauchy_schwartzFreqRep {n : ℕ} (s : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (φ : 𝓢(Euc n, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ N₁ ≥ M₀, ∀ N₂ ≥ M₀, ∀ (t : ℝ) (x : Euc n),
      ‖smoothRadialDispersiveOp ψ (N₁ + 1) t (schwartzFreqRep s φ) x -
        smoothRadialDispersiveOp ψ (N₂ + 1) t (schwartzFreqRep s φ) x‖ ≤ ε := by
  let F₀ : Euc n → ℂ := fun ξ ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)
  have hF₀ := integrable_schwartz_fourier_scaled φ; have hF₀_ae := schwartzFreqRep_ae_fourier s φ
  have hdiff_le : ∀ (N : ℕ) (t : ℝ) (x : Euc n),
      ‖smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s φ) x -
        fourierDispersiveOp ψ t F₀ x‖ ≤ ((2 * Real.pi) ^ n)⁻¹ *
          ∫ ξ : Euc n, |dispersiveGaussianCutoff (N + 1) ξ - 1| * ‖F₀ ξ‖ := fun N t x ↦ by
    rw [smoothRadialDispersiveOp_apply, fourierDispersiveOp_apply,
      integral_congr_ae (by filter_upwards [hF₀_ae] with ξ hξ; rw [hξ]), ← smul_sub]
    have hint1 : Integrable (fun ξ : Euc n ↦ (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * F₀ ξ) volume :=
      hF₀.norm.mono' (((Complex.continuous_ofReal.measurable.comp
        (measurable_gaussianCutoff (N + 1))).mul
        (measurable_oscPhase hψ t x)).aestronglyMeasurable.mul
        hF₀.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one]
          exact mul_le_of_le_one_left (norm_nonneg _) (by
            rw [dispersiveGaussianCutoff_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
            exact neg_nonpos.mpr (by positivity)))
    have hint2 : Integrable (fun ξ : Euc n ↦
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * F₀ ξ) volume :=
      hF₀.norm.mono' ((measurable_oscPhase hψ t x).aestronglyMeasurable.mul
        hF₀.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by rw [norm_mul, norm_exp_I_real, one_mul])
    rw [← integral_sub hint1 hint2, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))) (by positivity)
    dsimp only; rw [show (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * F₀ ξ -
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * F₀ ξ =
        ((dispersiveGaussianCutoff (N + 1) ξ - 1 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * F₀ ξ) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, one_mul]
  have htend : Tendsto (fun N : ℕ ↦ ∫ ξ : Euc n,
      |dispersiveGaussianCutoff (N + 1) ξ - 1| * ‖F₀ ξ‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Euc n, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖F₀ ξ‖) (fun N ↦
      (((measurable_gaussianCutoff (N + 1)).sub measurable_const).norm).aestronglyMeasurable.mul
        hF₀.norm.aestronglyMeasurable) hF₀.norm (fun N ↦ ae_of_all _ fun ξ ↦ ?_)
      (ae_of_all _ fun ξ ↦ ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      have h0 : 0 ≤ dispersiveGaussianCutoff (N + 1) ξ := by
        rw [dispersiveGaussianCutoff_apply]; positivity
      have h1 : dispersiveGaussianCutoff (N + 1) ξ ≤ 1 := by
        rw [dispersiveGaussianCutoff_apply, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h0 : Tendsto (fun N : ℕ ↦ -(‖ξ‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 0) :=
        (((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (‖ξ‖ ^ 2)).neg.congr
          fun N ↦ by push_cast; rw [one_div, inv_pow, div_eq_mul_inv]).trans (by simp)
      have hcut : Tendsto (fun N : ℕ ↦ dispersiveGaussianCutoff (N + 1) ξ) atTop (𝓝 1) := by
        have hexp := (Real.continuous_exp.tendsto (0 : ℝ)).comp h0; rw [Real.exp_zero] at hexp
        exact hexp.congr fun N ↦ (dispersiveGaussianCutoff_apply (N + 1) ξ).symm
      simpa [sub_self, abs_zero, zero_mul] using
        ((hcut.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul_const ‖F₀ ξ‖
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (by
    simpa only [mul_zero] using htend.const_mul (((2 * Real.pi) ^ n)⁻¹))) (ε / 2) (by positivity)
  refine ⟨M₀, fun N₁ hN₁ N₂ hN₂ t x ↦ ?_⟩
  have hbd : ∀ N ≥ M₀, ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ : Euc n,
      |dispersiveGaussianCutoff (N + 1) ξ - 1| * ‖F₀ ξ‖ < ε / 2 := fun N hN ↦ by
    have := hM₀ N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)))] at this
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (smoothRadialDispersiveOp ψ (N₁ + 1) t (schwartzFreqRep s φ) x)
    (fourierDispersiveOp ψ t F₀ x) (smoothRadialDispersiveOp ψ (N₂ + 1) t (schwartzFreqRep s φ) x)
  rw [norm_sub_rev (fourierDispersiveOp ψ t F₀ x)] at htri
  linarith [htri, (hdiff_le N₁ t x).trans (hbd N₁ hN₁).le, (hdiff_le N₂ t x).trans (hbd N₂ hN₂).le]

private lemma lintegral_ratMax_le_of_schwartz_maximal {n : ℕ} {s p δ₀ : ℝ} (hp : 0 < p)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {μ : Measure (Euc n)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmax : ∀ φ : 𝓢(Euc n, ℂ), ∫⁻ x : Euc n, (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
        ‖smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s φ) x‖ₑ) ^ p ∂μ ≤
        C * ENNReal.ofReal (‖schwartzFreqRep s φ‖ ^ p)) (g : DispersiveSobolevSpace n s) :
    ∫⁻ x : Euc n, (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
      ‖smoothRadialDispersiveOp ψ (N + 1) t g x‖ₑ) ^ p ∂μ ≤ C * ENNReal.ofReal (‖g‖ ^ p) := by
  let M : DispersiveSobolevSpace n s → Euc n → ℝ≥0∞ := fun h x ↦
    ⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖smoothRadialDispersiveOp ψ (N + 1) t h x‖ₑ
  have hM_meas : ∀ h, Measurable (M h) := fun h ↦ Measurable.iSup fun N ↦
    measurable_iSup_Ioo_eNorm δ₀ (continuous_smoothRadialDispersiveOp_time hψ N h)
      (fun t ↦ continuous_smoothRadialDispersiveOp_space hψ N t h)
  obtain ⟨uSeq, huSeq_mem, huSeq_tend⟩ :=
    mem_closure_iff_seq_limit.mp ((denseRange_schwartzFreqRep (n := n) s) g)
  choose φSeq hφSeq using fun m ↦ huSeq_mem m
  have hφ_tend : Tendsto (fun m ↦ schwartzFreqRep s (φSeq m)) atTop (𝓝 g) := by
    simpa only [hφSeq] using huSeq_tend
  have hliminf_pt : ∀ x : Euc n, (M g x) ^ p ≤
      Filter.liminf (fun m : ℕ ↦ (M (schwartzFreqRep s (φSeq m)) x) ^ p) atTop := fun x ↦ by
    by_contra hnot; obtain ⟨r, hr1, hr2⟩ := exists_between (not_le.mp hnot)
    have hrp : r ^ (1 / p) < M g x := by
      have := ENNReal.rpow_lt_rpow hr2 (show 0 < 1 / p by positivity)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at this
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hrp; obtain ⟨t, ht_lt⟩ := lt_iSup_iff.mp hN
    obtain ⟨ht, ht_lt'⟩ := lt_iSup_iff.mp ht_lt
    have hev : ∀ᶠ m in atTop, r ≤ (M (schwartzFreqRep s (φSeq m)) x) ^ p := by
      filter_upwards [(((continuous_eNorm.comp
        (continuous_smoothRadialDispersiveOp_sobolev hψ N t x)).tendsto g).comp
        hφ_tend).eventually (Ioi_mem_nhds ht_lt')] with m hm
      have hm1 : r ^ (1 / p) < M (schwartzFreqRep s (φSeq m)) x :=
        hm.trans_le (le_iSup₂_of_le N t (le_iSup (fun _ : t ∈ Set.Ioo (-δ₀) δ₀ ↦
          ‖smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s (φSeq m)) x‖ₑ) ht))
      have hm2 := ENNReal.rpow_lt_rpow hm1 hp
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hm2; exact hm2.le
    exact hr1.not_ge (Filter.le_liminf_of_le (h := hev))
  have hfatou := (lintegral_mono hliminf_pt).trans
    (MeasureTheory.lintegral_liminf_le (μ := μ) fun m ↦ (hM_meas _).pow_const p)
  have hrhs_tend : Tendsto (fun m : ℕ ↦ C * ENNReal.ofReal (‖schwartzFreqRep s (φSeq m)‖ ^ p))
      atTop (𝓝 (C * ENNReal.ofReal (‖g‖ ^ p))) := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_ofReal (((continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).tendsto g).comp
      hφ_tend)) (Or.inr hC)
  refine hfatou.trans ?_; rw [← hrhs_tend.liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall fun m ↦ hmax (φSeq m))

private lemma exists_borelSuperset_uniform {n : ℕ} {s δ₀ : ℝ} (hδ₀ : 0 < δ₀) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (f : DispersiveSobolevSpace n s) :
    ∃ E : Set (Euc n), MeasurableSet E ∧ radialDispersiveDivergenceSet ψ f ⊆ E ∧
      ∀ {p : ℝ}, 1 ≤ p → ∀ {μ : Measure (Euc n)} [IsFiniteMeasure μ] {C : ℝ≥0∞}, C ≠ ⊤ →
        (∀ φ : 𝓢(Euc n, ℂ), ∫⁻ x : Euc n, (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
            ‖smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s φ) x‖ₑ) ^ p ∂μ ≤
            C * ENNReal.ofReal (‖schwartzFreqRep s φ‖ ^ p)) → μ E = 0 := by
  let S : ℕ → ℝ → DispersiveSobolevSpace n s → Euc n → ℂ :=
    fun N t h x ↦ smoothRadialDispersiveOp ψ (N + 1) t h x
  let osc : ℕ → Euc n → ℝ≥0∞ := fun M₀ x ↦ ⨆ N₁ : ℕ, ⨆ (_ : M₀ ≤ N₁), ⨆ N₂ : ℕ, ⨆ (_ : M₀ ≤ N₂),
    ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖S N₁ t f x - S N₂ t f x‖ₑ
  have hosc_meas : ∀ M₀, Measurable (osc M₀) := fun M₀ ↦
    Measurable.iSup fun N₁ ↦ Measurable.iSup fun _ ↦ Measurable.iSup fun N₂ ↦
      Measurable.iSup fun _ ↦ measurable_iSup_Ioo_eNorm δ₀
        (fun x ↦ (continuous_smoothRadialDispersiveOp_time hψ N₁ f x).sub
          (continuous_smoothRadialDispersiveOp_time hψ N₂ f x))
        (fun t ↦ (continuous_smoothRadialDispersiveOp_space hψ N₁ t f).sub
          (continuous_smoothRadialDispersiveOp_space hψ N₂ t f))
  let E_good : Set (Euc n) :=
    {x | ∀ j : ℕ, ∃ M₀ : ℕ, osc M₀ x ≤ ENNReal.ofReal (((j : ℝ) + 1)⁻¹)}
  have hE_meas : MeasurableSet E_good := by
    rw [show E_good = ⋂ j : ℕ, ⋃ M₀ : ℕ, {x | osc M₀ x ≤ ENNReal.ofReal (((j : ℝ) + 1)⁻¹)} from
      by ext x; simp [E_good]]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun M₀ ↦
      measurableSet_le (hosc_meas M₀) measurable_const
  refine ⟨E_goodᶜ, hE_meas.compl, ?_, ?_⟩
  · intro x hx_div; by_contra hx_good; rw [mem_compl_iff, not_not] at hx_good
    have hosc_le : ∀ {M₀ N₁ N₂ : ℕ} {t : ℝ}, M₀ ≤ N₁ → M₀ ≤ N₂ → t ∈ Set.Ioo (-δ₀) δ₀ →
        ‖S N₁ t f x - S N₂ t f x‖ₑ ≤ osc M₀ x := fun {M₀ N₁ N₂ t} hN₁ hN₂ ht ↦
      le_iSup₂_of_le N₁ hN₁ (le_iSup₂_of_le N₂ hN₂
        (le_iSup₂ (f := fun t _ ↦ ‖S N₁ t f x - S N₂ t f x‖ₑ) t ht))
    have hsol_ex : ∀ t ∈ Set.Ioo (-δ₀) δ₀,
        ∃ v : ℂ, HasRadialDispersiveCanonicalSol ψ f t x v := fun t ht ↦ by
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε; obtain ⟨M₀, hM₀⟩ := hx_good j
      refine ⟨M₀, fun N₁ hN₁ N₂ hN₂ ↦ ?_⟩
      have hlt := (hosc_le hN₁ hN₂ ht).trans hM₀
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlt
      rw [dist_eq_norm]; exact hlt.trans_lt (by simpa [one_div] using hj)
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩
    obtain ⟨v₀, hv₀⟩ := hsol_ex 0 h0_mem
    have hnebot : (𝓝 (0 : ℝ) ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x \ {0})).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
      let t₀ : ℝ := min (ε / 2) (δ₀ / 2); have ht₀ : 0 < t₀ := lt_min (half_pos hε) (half_pos hδ₀)
      refine ⟨t₀, ⟨mem_radialDispersiveTimeDomain_iff.mpr (hsol_ex t₀
        ⟨by linarith, by linarith [min_le_right (ε / 2) (δ₀ / 2)]⟩), ht₀.ne'⟩, ?_⟩
      rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos ht₀]
      linarith [min_le_left (ε / 2) (δ₀ / 2)]
    let sol := fun t ↦ radialDispersiveCanonicalSol ψ f t x
    have hcont0 : Tendsto sol (𝓝 (0 : ℝ) ⊓ 𝓟 (radialDispersiveTimeDomain ψ f x)) (𝓝 v₀) := by
      refine tendsto_inf_left ?_; rw [Metric.tendsto_nhds_nhds]; intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
      obtain ⟨M₀, hM₀⟩ := hx_good j
      have hev : ∀ t ∈ Set.Ioo (-δ₀) δ₀, ‖S M₀ t f x - sol t‖ ≤ ((j : ℝ) + 1)⁻¹ := fun t ht ↦ by
        obtain ⟨vt, hvt⟩ := hsol_ex t ht; dsimp only [sol]
        rw [radialDispersiveCanonicalSol_apply, hvt.limUnder_eq]
        refine le_of_tendsto (Tendsto.norm (tendsto_const_nhds.sub hvt))
          (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
        have hlt := (hosc_le le_rfl hM ht).trans hM₀
        rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlt
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
        (continuous_smoothRadialDispersiveOp_time hψ M₀ f x).continuousAt (ε / 3) (by positivity)
      refine ⟨min δ₁ δ₀, lt_min hδ₁_pos hδ₀, fun {t} ht ↦ ?_⟩
      have ht_Ioo : t ∈ Set.Ioo (-δ₀) δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_lt] at ht
        exact ⟨by linarith [min_le_right δ₁ δ₀], by linarith [min_le_right δ₁ δ₀]⟩
      rw [← show sol 0 = v₀ from by dsimp only [sol]; rw [radialDispersiveCanonicalSol_apply,
        hv₀.limUnder_eq], dist_eq_norm]
      have h1 := hev t ht_Ioo; have h3 := hev 0 h0_mem
      have h2 : ‖S M₀ t f x - S M₀ 0 f x‖ < ε / 3 := by
        dsimp only [S]; simpa [dist_eq_norm] using hδ₁ (lt_of_lt_of_le ht (min_le_left δ₁ δ₀))
      have hinv : ((j : ℝ) + 1)⁻¹ < ε / 3 := by simpa [one_div] using hj
      have htri : ‖sol t - sol 0‖ ≤ ‖S M₀ t f x - sol t‖ + ‖S M₀ t f x - S M₀ 0 f x‖ +
          ‖S M₀ 0 f x - sol 0‖ := by
        rw [add_assoc]; exact (norm_sub_le_norm_sub_add_norm_sub _ (S M₀ t f x) _).trans
          (add_le_add (by rw [norm_sub_rev]) (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      linarith
    exact hx_div ⟨v₀, hv₀, hnebot, hcont0⟩
  · intro p hp μ _ C hC hmax; have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    rw [show E_goodᶜ = ⋃ j : ℕ, {x | ∀ M₀ : ℕ, ENNReal.ofReal (((j : ℝ) + 1)⁻¹) < osc M₀ x} from
      by ext x; simp [E_good]]
    refine measure_iUnion_null fun j ↦ ?_
    let ε : ℝ := ((j : ℝ) + 1)⁻¹
    let A_j : Set (Euc n) := {x | ∀ M₀ : ℕ, ENNReal.ofReal ε < osc M₀ x}
    suffices hle : ∀ η : ℝ, 0 < η →
        (ENNReal.ofReal (ε / 4)) ^ p * μ A_j ≤ C * ENNReal.ofReal (η ^ p) by
      by_contra hpos; have hμ_pos : 0 < μ A_j := pos_iff_ne_zero.mpr hpos
      have hc0 : (ENNReal.ofReal (ε / 4)) ^ p ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
      have hc_top : (ENNReal.ofReal (ε / 4)) ^ p ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
      have hLHS : 0 < (ENNReal.ofReal (ε / 4)) ^ p * μ A_j := ENNReal.mul_pos hc0 hμ_pos.ne'
      rcases eq_or_ne C 0 with rfl | hC0
      · have := hle 1 zero_lt_one; rw [zero_mul] at this; exact absurd this (not_le_of_gt hLHS)
      · have hC_pos : 0 < C.toReal := ENNReal.toReal_pos hC0 hC
        have hlhs_top : (ENNReal.ofReal (ε / 4)) ^ p * μ A_j ≠ ⊤ :=
          ENNReal.mul_ne_top hc_top (measure_ne_top μ A_j)
        set L : ℝ := ((ENNReal.ofReal (ε / 4)) ^ p * μ A_j).toReal
        have hL_pos : 0 < L := ENNReal.toReal_pos hLHS.ne' hlhs_top
        set η : ℝ := (L / (2 * C.toReal)) ^ (1 / p)
        have hbound := hle η (Real.rpow_pos_of_pos (by positivity) _)
        rw [← ENNReal.ofReal_toReal hlhs_top, ← ENNReal.ofReal_toReal hC,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (by positivity)),
          show η ^ p = L / (2 * C.toReal) from by
            dsimp [η]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne',
              Real.rpow_one]] at hbound
        have hhalf : C.toReal * (L / (2 * C.toReal)) = L / 2 := by field_simp [hC_pos.ne']
        linarith
    intro η hη
    obtain ⟨v, ⟨φ, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp ((denseRange_schwartzFreqRep (n := n) s) f) η hη
    let h : DispersiveSobolevSpace n s := schwartzFreqRep s φ; let g := f - h
    have hg_norm : ‖g‖ < η := by simpa [g, h, dist_eq_norm] using hdist
    obtain ⟨M₀, hM₀⟩ := uniform_cauchy_schwartzFreqRep s hψ φ (show 0 < ε / 2 by positivity)
    let M_g : Euc n → ℝ≥0∞ := fun x ↦ ⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖S N t g x‖ₑ
    have hM_meas : Measurable M_g := Measurable.iSup fun N ↦
      measurable_iSup_Ioo_eNorm δ₀ (continuous_smoothRadialDispersiveOp_time hψ N g)
        (fun t ↦ continuous_smoothRadialDispersiveOp_space hψ N t g)
    have hsub : A_j ⊆ {x | ENNReal.ofReal (ε / 4) ^ p ≤ (M_g x) ^ p} := fun x hx ↦ by
      have hle_Mg : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Ioo (-δ₀) δ₀ → ‖S N t g x‖ₑ ≤ M_g x :=
        fun N t ht ↦ le_iSup₂_of_le N t (le_iSup (fun _ : t ∈ Set.Ioo (-δ₀) δ₀ ↦ ‖S N t g x‖ₑ) ht)
      have hosc_bd : osc M₀ x ≤ ENNReal.ofReal (ε / 2) + 2 * M_g x := by
        refine iSup₂_le fun N₁ hN₁ ↦ iSup₂_le fun N₂ hN₂ ↦ iSup₂_le fun t ht ↦ ?_
        have hlin : S N₁ t f x - S N₂ t f x =
            (S N₁ t h x - S N₂ t h x) + (S N₁ t g x - S N₂ t g x) := by
          have hfg : f = g + h := (sub_add_cancel f h).symm; conv_lhs => rw [hfg]
          dsimp only [S]; rw [smoothRadialDispersiveOp_add hψ N₁ t g h x,
            smoothRadialDispersiveOp_add hψ N₂ t g h x]; ring
        rw [hlin]; refine (eNorm_add_le _ _).trans (add_le_add
          (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM₀ N₁ hN₁ N₂ hN₂ t x))
          (eNorm_sub_le.trans (by rw [two_mul]; exact add_le_add (hle_Mg N₁ ht) (hle_Mg N₂ ht))))
      have hlt_2M : ENNReal.ofReal (ε / 2) < 2 * M_g x := (ENNReal.add_lt_add_iff_left
        ENNReal.ofReal_ne_top).mp <| ((hx M₀).trans_le hosc_bd).trans_eq' (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])
      rw [← show (2 : ℝ≥0∞) * ENNReal.ofReal (ε / 4) = ENNReal.ofReal (ε / 2) from by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring] at hlt_2M
      exact ENNReal.rpow_le_rpow
        ((ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).mp hlt_2M).le hp_pos.le
    calc (ENNReal.ofReal (ε / 4)) ^ p * μ A_j
        ≤ (ENNReal.ofReal (ε / 4)) ^ p * μ {x | ENNReal.ofReal (ε / 4) ^ p ≤ (M_g x) ^ p} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ x : Euc n, (M_g x) ^ p ∂μ :=
          MeasureTheory.mul_meas_ge_le_lintegral₀ (hM_meas.pow_const p).aemeasurable _
      _ ≤ C * ENNReal.ofReal (‖g‖ ^ p) :=
          lintegral_ratMax_le_of_schwartz_maximal hp_pos hψ hC hmax g
      _ ≤ C * ENNReal.ofReal (η ^ p) := mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hg_norm.le hp_pos.le)) C

/-- **Borel-measurable null-superset extraction from an $L^p(\mu)$ Schwartz maximal bound.** -/
theorem exists_measurable_null_superset_of_schwartz_maximal
    {n : ℕ} {s p δ₀ : ℝ} (hp : 1 ≤ p) (hδ₀ : 0 < δ₀) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmax : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∫⁻ x : EuclideanSpace ℝ (Fin n), (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
          ‖smoothRadialDispersiveOp ψ (N + 1) t
            (physFourierCLE n s
              (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) x‖ₑ) ^ p ∂μ ≤
        C * ENNReal.ofReal (‖physFourierCLE n s
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)‖ ^ p))
    (f : DispersiveSobolevSpace n s) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet E ∧ radialDispersiveDivergenceSet ψ f ⊆ E ∧ μ E = 0 := by
  obtain ⟨E, hE_meas, hE_sub, hE_null⟩ := exists_borelSuperset_uniform hδ₀ hψ f
  exact ⟨E, hE_meas, hE_sub, hE_null hp hC hmax⟩

/-- Corollary of `exists_measurable_null_superset_of_schwartz_maximal` using the $L^p(\mu)$ norm
bound `(∫⁻ x, (...) ^ p ∂μ) ^ (1 / p) ≤ C * ENNReal.ofReal ‖...‖`. -/
theorem exists_measurable_null_superset_of_schwartz_eLpNorm_maximal
    {n : ℕ} {s p δ₀ : ℝ} (hp : 1 ≤ p) (hδ₀ : 0 < δ₀) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hmax : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∫⁻ x : EuclideanSpace ℝ (Fin n), (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
          ‖smoothRadialDispersiveOp ψ (N + 1) t
            (physFourierCLE n s
              (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) x‖ₑ) ^ p ∂μ) ^ (1 / p) ≤
        C * ENNReal.ofReal ‖physFourierCLE n s
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)‖)
    (f : DispersiveSobolevSpace n s) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet E ∧ radialDispersiveDivergenceSet ψ f ⊆ E ∧ μ E = 0 := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine exists_measurable_null_superset_of_schwartz_maximal hp hδ₀ hψ
    (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hC) (fun φ ↦ ?_) f
  have h1 := ENNReal.rpow_le_rpow (hmax φ) hp_pos.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le] at h1

/-! ### Section 3: Main Frostman Maximal-to-Dimension Transfer Theorem -/

/-- **Frostman maximal-to-dimension transfer theorem on Schwartz test functions.** -/
theorem dispersiveDivergenceDim_le_of_frostman_schwartz_maximal
    {n : ℕ} {s α₀ p δ₀ : ℝ} (_hα₀ : 0 ≤ α₀) (hp : 1 ≤ p) (hδ₀ : 0 < δ₀)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hmax : ∀ {α : ℝ}, α₀ < α →
      ∀ {B : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet B →
        ∀ {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
          {C_F : ℝ≥0∞}, MeasureTheory.IsFrostmanMeasure μ α C_F ⊤ → C_F ≠ ⊤ → μ Bᶜ = 0 →
          ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
            ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∫⁻ x in B, (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
                  ‖smoothRadialDispersiveOp ψ (N + 1) t
                    (physFourierCLE n s
                      (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) x‖ₑ) ^ p ∂μ ≤
              C * ENNReal.ofReal (‖physFourierCLE n s
                (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)‖ ^ p)) :
    dispersiveDivergenceDim ψ n s ≤ ENNReal.ofReal α₀ := by
  rw [dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim,
    radialDispersiveDivergenceDim_def]
  refine iSup_le fun f ↦ dimH_le fun d' hd' ↦ ?_
  by_contra hlt; rw [not_le] at hlt
  have hd'_gt : α₀ < (d' : ℝ) := by
    by_contra hle; exact hlt.not_ge (by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (not_lt.mp hle))
  obtain ⟨E, hE_meas, hE_sub, hE_null⟩ := exists_borelSuperset_uniform hδ₀ hψ f
  have hE_pos : 0 < μH[(d' : ℝ)] E :=
    lt_of_lt_of_le (by rw [hd']; exact bot_lt_top) (measure_mono hE_sub)
  obtain ⟨μ, C_F, hμ_fin, hμ_supp, hμ_pos, hμ_frost⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_measurableSet d'.coe_nonneg hE_meas hE_pos
  obtain ⟨C, hC_top, hC_max⟩ := hmax hd'_gt hE_meas hμ_frost hμ_frost.const_ne_top hμ_supp
  exact hμ_pos.ne' (hE_null hp hC_top fun φ ↦ by
    have hrest : μ.restrict E = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)
    have hφ := hC_max φ; rwa [hrest] at hφ)


end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
