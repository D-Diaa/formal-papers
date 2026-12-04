module

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import PaperLib.Statistics.Nonparametric.ParzenNadarayaWatson.HigherOrderKernel
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.Convex.LpStrongConvex
import PaperLib.Analysis.Holder.IntervalHolder
import PaperLib.Data.Finset.MultiIndex
import PaperLib.Data.Finset.MultiIndexOrder
import PaperLib.Statistics.Nonparametric.GaussianKernel
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Density

/-!
# Multivariate Parzen–Rosenblatt KDE, Minimax MISE Rates, and Nadaraya–Watson Bounds

Multivariate Parzen–Rosenblatt kernel density estimation and Nadaraya–Watson regression on
`EuclideanSpace ℝ (Fin d)` using higher-order smoothing kernels
(`ProbabilityTheory.IsHigherOrderKernel`), including exact pointwise MSE and global $L^2$-MISE
bias–variance decompositions, higher-order $(\beta, L)$-Hölder bias bounds, and finite-sample
variance bounds yielding Stone–Tsybakov minimax rates.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multivariate Parzen–Rosenblatt KDE and 1D Bridge -/

section ParzenRosenblattKDE

variable {d : ℕ} {κ : Type*} [Fintype κ]

/-- Multivariate Parzen–Rosenblatt kernel density estimator on `EuclideanSpace ℝ (Fin d)`:
$\hat{f}_{K, h}(x; z) = |\kappa|^{-1} \sum_{i \in \kappa} K_h(z - x_i)$. -/
noncomputable def mvParzenRosenblattKDE
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : κ → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ProbabilityTheory.rescaledMvKernel h K (z - x i)

/-- Definitional equality for `ProbabilityTheory.mvParzenRosenblattKDE`. -/
theorem mvParzenRosenblattKDE_def
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (x : κ → EuclideanSpace ℝ (Fin d)) :
    mvParzenRosenblattKDE K h x = fun z ↦
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ProbabilityTheory.rescaledMvKernel h K (z - x i) := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.mvParzenRosenblattKDE`. -/
@[simp, grind =]
theorem mvParzenRosenblattKDE_apply
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (x : κ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    mvParzenRosenblattKDE K h x z =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ProbabilityTheory.rescaledMvKernel h K (z - x i) := by
  rfl

/-- Explicit $(n h^d)^{-1} \sum_i K((z - x_i) / h)$ expansion of `mvParzenRosenblattKDE`. -/
theorem mvParzenRosenblattKDE_eq_inv_card_mul_pow
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (x : κ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    mvParzenRosenblattKDE K h x z =
      ((Fintype.card κ : ℝ) * h ^ d)⁻¹ * ∑ i, K (h⁻¹ • (z - x i)) := by
  simp only [mvParzenRosenblattKDE_apply, ProbabilityTheory.rescaledMvKernel_apply]
  rw [← Finset.mul_sum, mul_inv]; ring

/-- On an empty index set, `mvParzenRosenblattKDE` vanishes identically. -/
theorem mvParzenRosenblattKDE_of_isEmpty [IsEmpty κ]
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (x : κ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    mvParzenRosenblattKDE K h x z = 0 := by
  simp [mvParzenRosenblattKDE_apply]

/-- Reindexing a finite sample by an equivalence preserves `mvParzenRosenblattKDE`. -/
theorem mvParzenRosenblattKDE_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (x : κ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    mvParzenRosenblattKDE K h (x ∘ e) z = mvParzenRosenblattKDE K h x z := by
  simp only [mvParzenRosenblattKDE_apply, Fintype.card_congr e, Function.comp_apply]
  exact congrArg _ (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

/-- Borel measurability of `z ↦ mvParzenRosenblattKDE K h x z` for measurable `K`. -/
theorem measurable_mvParzenRosenblattKDE {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable K) (h : ℝ) (x : κ → EuclideanSpace ℝ (Fin d)) :
    Measurable (mvParzenRosenblattKDE K h x) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ ↦
    (ProbabilityTheory.measurable_rescaledMvKernel hK h).comp (measurable_id.sub measurable_const))

/-- Sample-space measurability of `ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z`. -/
theorem measurable_mvParzenRosenblattKDE_sample {Ω : Type*} [MeasurableSpace Ω]
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K) (h : ℝ)
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    (z : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (ProbabilityTheory.measurable_rescaledMvKernel hK h).comp (measurable_const.sub (hX i)))

/-- Joint measurability of `(z, ω) ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z`. -/
theorem measurable_mvParzenRosenblattKDE_prod {Ω : Type*} [MeasurableSpace Ω]
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K) (h : ℝ)
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦
      mvParzenRosenblattKDE K h (fun i ↦ X i p.2) p.1) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    (ProbabilityTheory.measurable_rescaledMvKernel hK h).comp
      (measurable_fst.sub ((hX i).comp measurable_snd)))

/-- Nonnegativity of `mvParzenRosenblattKDE` for nonnegative kernels and `0 ≤ h`. -/
theorem mvParzenRosenblattKDE_nonneg {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ ν, 0 ≤ K ν) {h : ℝ} (hh : 0 ≤ h) (x : κ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mvParzenRosenblattKDE K h x z := by
  rw [mvParzenRosenblattKDE_eq_inv_card_mul_pow]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh d)))
    (Finset.sum_nonneg fun _ _ ↦ hK _)

/-- Lebesgue integrability of `z ↦ mvParzenRosenblattKDE K h x z` for integrable `K` and `h ≠ 0`. -/
theorem integrable_mvParzenRosenblattKDE {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Integrable K volume) {h : ℝ} (hh : h ≠ 0) (x : κ → EuclideanSpace ℝ (Fin d)) :
    Integrable (mvParzenRosenblattKDE K h x) volume :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    (ProbabilityTheory.integrable_rescaledMvKernel hK hh).comp_sub_right (x i)).const_mul _

/-- Total integral of `mvParzenRosenblattKDE` over `ℝ^d` equals `∫ K` for nonempty sample and
`h > 0`. -/
theorem integral_mvParzenRosenblattKDE [Nonempty κ] {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Integrable K volume) {h : ℝ} (hh : 0 < h) (x : κ → EuclideanSpace ℝ (Fin d)) :
    ∫ z, mvParzenRosenblattKDE K h x z = ∫ ν, K ν := by
  simp only [mvParzenRosenblattKDE_apply, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (ProbabilityTheory.integrable_rescaledMvKernel hK hh.ne').comp_sub_right (x i)]
  have hterm : ∀ i ∈ (Finset.univ : Finset κ),
      ∫ z, ProbabilityTheory.rescaledMvKernel h K (z - x i) = ∫ ν, K ν := fun i _ ↦ by
    rw [integral_sub_right_eq_self (ProbabilityTheory.rescaledMvKernel h K) (x i),
      ProbabilityTheory.integral_rescaledMvKernel K hh]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- A multivariate smoothing kernel yields a Parzen–Rosenblatt KDE integrating to $1$. -/
theorem integral_mvParzenRosenblattKDE_eq_one [Nonempty κ] {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ProbabilityTheory.IsMultivariateKernel K) {h : ℝ} (hh : 0 < h)
    (x : κ → EuclideanSpace ℝ (Fin d)) :
    ∫ z, mvParzenRosenblattKDE K h x z = 1 :=
  (integral_mvParzenRosenblattKDE hK.integrable hh x).trans hK.integral_eq_one

/-- For a multivariate smoothing kernel `K` and `h > 0`, `mvParzenRosenblattKDE K h x` is itself a
multivariate smoothing kernel. -/
theorem isMultivariateKernel_mvParzenRosenblattKDE [Nonempty κ] {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ProbabilityTheory.IsMultivariateKernel K) {h : ℝ} (hh : 0 < h)
    (x : κ → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsMultivariateKernel (mvParzenRosenblattKDE K h x) :=
  ProbabilityTheory.isMultivariateKernel_iff.mpr
    ⟨measurable_mvParzenRosenblattKDE hK.measurable h x,
      integrable_mvParzenRosenblattKDE hK.integrable hh.ne' x,
      integral_mvParzenRosenblattKDE_eq_one hK hh x⟩

/-- One-dimensional bridge (forward): lifting a 1D kernel `K : ℝ → ℝ` to
`EuclideanSpace ℝ (Fin 1)` recovers `ProbabilityTheory.parzenRosenblattKDE`. -/
theorem mvParzenRosenblattKDE_fin_one_eq
    (K : ℝ → ℝ) (h : ℝ) (x : κ → ℝ) (t : ℝ) :
    mvParzenRosenblattKDE (fun u : EuclideanSpace ℝ (Fin 1) ↦ K (u 0)) h
        (fun i ↦ EuclideanSpace.single (0 : Fin 1) (x i))
        (EuclideanSpace.single (0 : Fin 1) t) =
      ProbabilityTheory.parzenRosenblattKDE K h x t := by
  simp only [mvParzenRosenblattKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply,
    ProbabilityTheory.rescaledMvKernel_apply, ProbabilityTheory.scaledKernel_apply, pow_one]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, div_eq_inv_mul])

/-- One-dimensional bridge (reverse): any `d = 1` multivariate KDE agrees with
`ProbabilityTheory.parzenRosenblattKDE` on the zeroth coordinate. -/
theorem mvParzenRosenblattKDE_fin_one_eq'
    (K : EuclideanSpace ℝ (Fin 1) → ℝ) (h : ℝ)
    (x : κ → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)) :
    mvParzenRosenblattKDE K h x z =
      ProbabilityTheory.parzenRosenblattKDE
        (fun u : ℝ ↦ K (EuclideanSpace.single (0 : Fin 1) u)) h
        (fun i ↦ x i 0) (z 0) := by
  simp only [mvParzenRosenblattKDE_apply, ProbabilityTheory.parzenRosenblattKDE_apply,
    ProbabilityTheory.rescaledMvKernel_apply, ProbabilityTheory.scaledKernel_apply, pow_one]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 2; ext j; fin_cases j; simp [smul_eq_mul, div_eq_inv_mul]

/-- Lebesgue integration on `EuclideanSpace ℝ (Fin 1)` reduces to integration on `ℝ`. -/
theorem integral_euclideanSpace_fin_one (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin 1), g u = ∫ t : ℝ, g (EuclideanSpace.single (0 : Fin 1) t) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have he_symm : ∀ t : ℝ, e.symm t = EuclideanSpace.single (0 : Fin 1) t := fun t ↦ by
    ext j; fin_cases j; simp [e]
  have h1 : ∫ t : ℝ, g (e.symm t) = ∫ u : EuclideanSpace ℝ (Fin 1), g u := by
    simpa only [MeasurableEquiv.symm_apply_apply] using
      (he.integral_comp' (fun t : ℝ ↦ g (e.symm t))).symm
  rw [← h1]
  exact congrArg (integral volume) (funext fun t ↦ congrArg g (he_symm t))

end ParzenRosenblattKDE

/-! ### 2. Exact Pointwise MSE and Global $L^2$-MISE Bias–Variance Decompositions -/

section BiasVarianceDecomposition

variable {d : ℕ} {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]

private lemma integrable_rescaledMvKernel_sub_single
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : μ.map X = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K) (hK_int : Integrable K volume)
    {h : ℝ} (hh : 0 < h) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X ω)) μ := by
  have hg_meas : Measurable fun y ↦ ProbabilityTheory.rescaledMvKernel h K (z - y) :=
    (ProbabilityTheory.measurable_rescaledMvKernel hK_meas h).comp
      (measurable_const.sub measurable_id)
  change Integrable ((fun y ↦ ProbabilityTheory.rescaledMvKernel h K (z - y)) ∘ X) μ
  rw [← integrable_map_measure hg_meas.aestronglyMeasurable hX.aemeasurable, hQ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg)]
  refine (((ProbabilityTheory.integrable_rescaledMvKernel hK_int hh.ne').comp_sub_left
    z).norm.const_mul M).mono' (hf_meas.smul hg_meas).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
  rw [smul_eq_mul, norm_mul, Real.norm_eq_abs (f y), abs_of_nonneg (hf_nonneg y)]
  exact mul_le_mul_of_nonneg_right (hf_le y) (norm_nonneg _)

private lemma memLp_rescaledMvKernel_sub_two
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : μ.map X = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X ω)) 2 μ := by
  have hg_meas : Measurable fun y ↦ ProbabilityTheory.rescaledMvKernel h K (z - y) :=
    (ProbabilityTheory.measurable_rescaledMvKernel hK_meas h).comp
      (measurable_const.sub measurable_id)
  have hWX : Measurable fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X ω) :=
    (ProbabilityTheory.measurable_rescaledMvKernel hK_meas h).comp (measurable_const.sub hX)
  rw [memLp_two_iff_integrable_sq hWX.aestronglyMeasurable]
  have hsq_meas : Measurable fun y ↦ ProbabilityTheory.rescaledMvKernel h K (z - y) ^ 2 :=
    hg_meas.pow_const 2
  change Integrable ((fun y ↦ ProbabilityTheory.rescaledMvKernel h K (z - y) ^ 2) ∘ X) μ
  rw [← integrable_map_measure hsq_meas.aestronglyMeasurable hX.aemeasurable, hQ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg)]
  have hK_sq_scaled : Integrable (fun y ↦ K (h⁻¹ • (z - y)) ^ 2) volume := by
    have h1 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ K (h⁻¹ • u) ^ 2) volume := by
      simpa only [Function.comp_def] using
        (hK_sq.comp_smul (inv_ne_zero hh.ne') :
          Integrable (fun u ↦ (fun ν ↦ K ν ^ 2) (h⁻¹ • u)) volume)
    simpa only [Function.comp_def] using h1.comp_sub_left z
  refine ((hK_sq_scaled.const_mul ((h ^ d)⁻¹ ^ 2)).const_mul M).mono'
    (hf_meas.smul hsq_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [ProbabilityTheory.rescaledMvKernel_apply, smul_eq_mul, Real.norm_eq_abs, mul_pow]
  rw [abs_of_nonneg (mul_nonneg (hf_nonneg y) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact mul_le_mul_of_nonneg_right (hf_le y) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Sample $L^2(\mu)$ membership of `ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z` under bounded
marginal density `0 ≤ f ≤ M` and square-integrable `K`. -/
theorem memLp_mvParzenRosenblattKDE {X : κ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, Measurable (X i)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z) 2 μ :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    memLp_rescaledMvKernel_sub_two (hX i) hf_meas hf_nonneg hf_le (hQ i) hK_meas hK_sq hh
      z).const_mul ((Fintype.card κ : ℕ) : ℝ)⁻¹

/-- **Pointwise bias–variance MSE decomposition** for any $L^2(\mu)$ random variable `Z`:
$\mathbb{E}[(Z - c)^2] = (\mathbb{E}[Z] - c)^2 + \mathrm{Var}(Z)$. -/
theorem mse_eq_bias_sq_add_variance_of_memLp [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (c : ℝ) :
    ∫ ω, (Z ω - c) ^ 2 ∂μ = (∫ ω, Z ω ∂μ - c) ^ 2 + Var[Z; μ] := by
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ := hZ.integrable_sq
  have hexp : (fun ω ↦ (Z ω - c) ^ 2) = fun ω ↦ (Z ω ^ 2 - 2 * c * Z ω) + c ^ 2 :=
    funext fun ω ↦ by ring
  have hZsub : Integrable (fun ω ↦ Z ω ^ 2 - 2 * c * Z ω) μ := hZ2.sub (hZ1.const_mul (2 * c))
  rw [hexp, integral_add hZsub (integrable_const (c ^ 2)),
    integral_sub hZ2 (hZ1.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ,
    one_smul, variance_eq_sub hZ]
  change (∫ ω, Z ω ^ 2 ∂μ) - 2 * c * (∫ ω, Z ω ∂μ) + c ^ 2 =
    (∫ ω, Z ω ∂μ - c) ^ 2 + ((∫ ω, Z ω ^ 2 ∂μ) - (∫ ω, Z ω ∂μ) ^ 2)
  ring

/-- **Pointwise bias–variance MSE decomposition** for multivariate `mvParzenRosenblattKDE`:
$\mathbb{E}[(\hat{f}_{K, h}(X; z) - f(z))^2] =
(\mathbb{E}[\hat{f}_{K, h}(X; z)] - f(z))^2 + \mathrm{Var}(\hat{f}_{K, h}(X; z))$. -/
theorem kde_pointwiseMSE_eq_bias_sq_add_variance [IsProbabilityMeasure μ]
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (mvParzenRosenblattKDE K h (fun i ↦ X i ω) z - f z) ^ 2 ∂μ =
      (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2 +
        Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] :=
  mse_eq_bias_sq_add_variance_of_memLp
    (memLp_mvParzenRosenblattKDE hX hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh z) (f z)

/-- **Global $L^2$-MISE bias–variance decomposition**:
$\mathrm{MISE}(\hat{f}_{K, h}) = \int_{\mathbb{R}^d} (\mathbb{E}[\hat{f}_{K, h}(X; z)] - f(z))^2
\, dz + \int_{\mathbb{R}^d} \mathrm{Var}(\hat{f}_{K, h}(X; z))\, dz$. -/
theorem kde_mise_eq_integratedBias_sq_add_integratedVariance [IsProbabilityMeasure μ]
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (hBias_int : Integrable (fun z ↦
      (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2) volume)
    (hVar_int : Integrable (fun z ↦
      Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ]) volume) :
    ∫ z, ∫ ω, (mvParzenRosenblattKDE K h (fun i ↦ X i ω) z - f z) ^ 2 ∂μ =
      (∫ z, (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2) +
        ∫ z, Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] := by
  have hpt : (fun z ↦ ∫ ω, (mvParzenRosenblattKDE K h (fun i ↦ X i ω) z - f z) ^ 2 ∂μ) =
      fun z ↦ (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2 +
        Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] :=
    funext fun z ↦ kde_pointwiseMSE_eq_bias_sq_add_variance hX hf_meas hf_nonneg hf_le hQ hK_meas
      hK_sq hh z
  rw [hpt, integral_add hBias_int hVar_int]

/-- Fubini-interchanged global $L^2$-MISE bias–variance decomposition:
$\mathbb{E}\bigl[\int_{\mathbb{R}^d} (\hat{f}_{K, h}(X; z) - f(z))^2\, dz\bigr] =
\int_{\mathbb{R}^d} \mathrm{Bias}^2(z)\, dz + \int_{\mathbb{R}^d} \mathrm{Var}(z)\, dz$. -/
theorem kde_expectedL2Error_eq_integratedBias_sq_add_integratedVariance [IsProbabilityMeasure μ]
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (hBias_int : Integrable (fun z ↦
      (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2) volume)
    (hVar_int : Integrable (fun z ↦
      Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ]) volume) :
    ∫ ω, (∫ z : EuclideanSpace ℝ (Fin d),
        (mvParzenRosenblattKDE K h (fun i ↦ X i ω) z - f z) ^ 2) ∂μ =
      (∫ z, (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2) +
        ∫ z, Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] := by
  let err : EuclideanSpace ℝ (Fin d) × Ω → ℝ := fun p ↦
    (mvParzenRosenblattKDE K h (fun i ↦ X i p.2) p.1 - f p.1) ^ 2
  have herr_meas : AEStronglyMeasurable err (volume.prod μ) :=
    (((measurable_mvParzenRosenblattKDE_prod hK_meas h hX).sub
      (hf_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable
  have herr_slice : ∀ z : EuclideanSpace ℝ (Fin d), Integrable (fun ω ↦ err (z, ω)) μ := fun z ↦
    ((memLp_mvParzenRosenblattKDE hX hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh z).sub
      (memLp_const (f z))).integrable_sq
  have herr_norm_int : Integrable (fun z ↦ ∫ ω, ‖err (z, ω)‖ ∂μ) volume := by
    have h_eq : (fun z ↦ ∫ ω, ‖err (z, ω)‖ ∂μ) = fun z ↦
        (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2 +
          Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] := funext fun z ↦ by
      have hnorm : (fun ω ↦ ‖err (z, ω)‖) =
          fun ω ↦ (mvParzenRosenblattKDE K h (fun i ↦ X i ω) z - f z) ^ 2 := funext fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hnorm]
      exact kde_pointwiseMSE_eq_bias_sq_add_variance hX hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh
        z
    exact h_eq ▸ hBias_int.add hVar_int
  have herr_prod : Integrable err (volume.prod μ) :=
    (integrable_prod_iff herr_meas).mpr ⟨ae_of_all _ herr_slice, herr_norm_int⟩
  have hfub : ∫ ω, (∫ z : EuclideanSpace ℝ (Fin d), err (z, ω)) ∂μ =
      ∫ z, ∫ ω, err (z, ω) ∂μ := by
    rw [← integral_prod_symm err herr_prod, ← integral_prod err herr_prod]
  change ∫ ω, (∫ z : EuclideanSpace ℝ (Fin d), err (z, ω)) ∂μ = _
  rw [hfub]
  exact kde_mise_eq_integratedBias_sq_add_integratedVariance hX hf_meas hf_nonneg hf_le hQ hK_meas
    hK_sq hh hBias_int hVar_int

end BiasVarianceDecomposition

/-! ### 3. Order-Kernel Reflection and Higher-Order $(\beta, L)$-Hölder Bias Bounds -/

section HolderBiasBounds

variable {d : ℕ}

private lemma monomial_neg_eq {x : Fin d → ℝ} {α : MultiIndex d} :
    MultiIndex.monomial (-x) α = (-1 : ℝ) ^ α.degree * MultiIndex.monomial x α := by
  simpa only [neg_one_smul] using MultiIndex.monomial_smul (-1 : ℝ) x α

/-- Reflection $\nu \mapsto K(-\nu)$ preserves `ProbabilityTheory.IsHigherOrderKernel ℓ`. -/
theorem isHigherOrderKernel_comp_neg {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ProbabilityTheory.IsHigherOrderKernel ℓ K) :
    ProbabilityTheory.IsHigherOrderKernel ℓ (fun ν ↦ K (-ν)) := by
  rw [ProbabilityTheory.isHigherOrderKernel_iff]
  refine ⟨ProbabilityTheory.isMultivariateKernel_iff.mp hK.isMultivariateKernel.comp_neg,
    fun α h1 hle ↦ ?_⟩
  have hint0 := hK.integrable_mul_monomial h1 hle
  have heq : (fun ν : EuclideanSpace ℝ (Fin d) ↦ K (-ν) * MultiIndex.monomial ν.ofLp α) =
      fun ν ↦ (-1 : ℝ) ^ α.degree * (K (-ν) * MultiIndex.monomial (-ν).ofLp α) :=
    funext fun ν ↦ by
      have h := monomial_neg_eq (x := (-ν).ofLp) (α := α)
      simp only [WithLp.ofLp_neg, neg_neg] at h
      rw [h, WithLp.ofLp_neg]; ring
  rw [heq]
  refine ⟨(hint0.comp_neg).const_mul _, ?_⟩
  rw [integral_const_mul, integral_neg_eq_self (fun ν ↦ K ν * MultiIndex.monomial ν.ofLp α) volume,
    hK.integral_mul_monomial_eq_zero h1 hle, mul_zero]

/-- Reflection $\nu \mapsto K(-\nu)$ preserves `ProbabilityTheory.mvKernelAbsMoment t`. -/
theorem mvKernelAbsMoment_comp_neg (t : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.mvKernelAbsMoment t (fun ν ↦ K (-ν)) =
      ProbabilityTheory.mvKernelAbsMoment t K := by
  simp only [ProbabilityTheory.mvKernelAbsMoment_apply]
  exact integral_neg_eq_self (fun ν ↦ |K ν| ^ t) volume

/-- Reflection $\nu \mapsto K(-\nu)$ preserves `ProbabilityTheory.mvKernelSqNorm`. -/
theorem mvKernelSqNorm_comp_neg (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.mvKernelSqNorm (fun ν ↦ K (-ν)) = ProbabilityTheory.mvKernelSqNorm K := by
  simp only [ProbabilityTheory.mvKernelSqNorm_apply]
  exact integral_neg_eq_self (fun ν ↦ K ν ^ 2) volume

private lemma integral_comp_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hQ : μ.map X = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG_meas : Measurable G)
    (c h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, c * G (h⁻¹ • (z - X ω)) ∂μ = c * ∫ y, G (h⁻¹ • (z - y)) * f y := by
  have hg_meas : Measurable fun y ↦ c * G (h⁻¹ • (z - y)) :=
    measurable_const.mul (hG_meas.comp ((measurable_const.sub measurable_id).const_smul h⁻¹))
  change ∫ ω, ((fun y ↦ c * G (h⁻¹ • (z - y))) ∘ X) ω ∂μ = _
  rw [Function.comp_def, ← integral_map hX.aemeasurable hg_meas.aestronglyMeasurable, hQ,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nonneg),
    ← integral_const_mul]
  exact congrArg (integral volume) (funext fun y ↦ by simp only [smul_eq_mul]; ring)

private lemma integral_sub_smul_eq (G f : EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : 0 < h) (z : EuclideanSpace ℝ (Fin d)) :
    h ^ (-(d : ℤ)) * ∫ y, G (h⁻¹ • (z - y)) * f y = ∫ ν, G ν * f (z - h • ν) := by
  have h1 : ∫ y, G (h⁻¹ • (z - y)) * f y = ∫ v, G (h⁻¹ • v) * f (z - v) := by
    have hsub : (fun v : EuclideanSpace ℝ (Fin d) ↦ G (h⁻¹ • v) * f (z - v)) =
        fun v ↦ (fun y ↦ G (h⁻¹ • (z - y)) * f y) (z - v) :=
      funext fun v ↦ by simp only [sub_sub_cancel]
    rw [hsub, integral_sub_left_eq_self (fun y ↦ G (h⁻¹ • (z - y)) * f y) volume z]
  have h2 : (fun v : EuclideanSpace ℝ (Fin d) ↦ G (h⁻¹ • v) * f (z - v)) =
      fun v ↦ (fun ν ↦ G ν * f (z - h • ν)) (h⁻¹ • v) :=
    funext fun v ↦ by dsimp only; rw [smul_inv_smul₀ hh.ne']
  rw [h1, h2, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun ν ↦ G ν * f (z - h • ν)) hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero d hh.ne'), one_mul]

/-- Expectation of multivariate `mvParzenRosenblattKDE` written in convolution form:
$\mathbb{E}[\hat{f}_{K, h}(X; z)] = \int_{\mathbb{R}^d} K(\nu) f(z - h\nu)\, d\nu$. -/
theorem expectation_mvParzenRosenblattKDE_eq_integral_mul
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ] [Nonempty κ]
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K) (hK_int : Integrable K volume)
    {h : ℝ} (hh : 0 < h) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ = ∫ ν, K ν * f (z - h • ν) := by
  have h_eq : (fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z) =
      fun ω ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ i, ProbabilityTheory.rescaledMvKernel h K (z - X i ω) :=
    funext fun ω ↦ mvParzenRosenblattKDE_apply K h (fun i ↦ X i ω) z
  rw [h_eq, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_rescaledMvKernel_sub_single (hX i) hf_meas hf_nonneg hf_le (hQ i) hK_meas
      hK_int hh z]
  have hval : ∀ i ∈ (Finset.univ : Finset κ),
      ∫ ω, ProbabilityTheory.rescaledMvKernel h K (z - X i ω) ∂μ =
        ∫ ν, K ν * f (z - h • ν) := fun i _ ↦ by
    simp only [ProbabilityTheory.rescaledMvKernel_eq_zpow]
    exact (integral_comp_withDensity_eq (hX i) hf_meas hf_nonneg (hQ i) hK_meas
      (h ^ (-(d : ℤ))) h z).trans (integral_sub_smul_eq K f hh z)
  rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Deterministic higher-order $(\beta, L)$-Hölder convolution bias bound for order-$\ell$ kernels
($\ell \ge \lceil \beta \rceil$) supported in the unit $\ell_q$-ball:
$\bigl|\int_{\mathbb{R}^d} K(\nu) f(z - h\nu)\, d\nu - f(z)\bigr| \le
\frac{L d^k R_1(K)}{k!} h^\beta$, where $k = \lceil \beta \rceil - 1$. -/
theorem abs_integral_mul_sub_le_of_isHigherOrderKernel_sub
    {ℓ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {h β L : ℝ} {q : ℝ≥0∞}
    (hβ : 0 < β) (hL : 0 ≤ L) (hh : 0 < h) (hq : 1 ≤ q)
    (hkℓ : Real.holderOrder β + 1 ≤ ℓ) (hK_ord : ProbabilityTheory.IsHigherOrderKernel ℓ K)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - z) ≤ h → ContDiffAt ℝ (Real.holderOrder β : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = Real.holderOrder β →
      ∀ x, Convex.lpNorm q (x - z) ≤ h →
        |ProbabilityTheory.iteratedCoordDeriv α f x -
            ProbabilityTheory.iteratedCoordDeriv α f z| ≤
          L * Convex.lpNorm q (x - z) ^ (β - (Real.holderOrder β : ℝ))) :
    |(∫ ν, K ν * f (z - h • ν)) - f z| ≤
      (L * (d : ℝ) ^ Real.holderOrder β * ProbabilityTheory.mvKernelAbsMoment 1 K /
        ((Real.holderOrder β).factorial : ℝ)) * h ^ β := by
  let Kneg : EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ K (-ν)
  have hKneg_ord : ProbabilityTheory.IsHigherOrderKernel ℓ Kneg :=
    isHigherOrderKernel_comp_neg hK_ord
  have hKneg_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → Kneg ν = 0 := fun ν hν ↦
    hK_supp (-ν) (by rwa [Convex.lpNorm_neg])
  have h_bridge := ProbabilityTheory.abs_integral_mul_sub_le_of_isHigherOrderKernel
    hβ hL hh hq hkℓ hKneg_ord hKneg_supp hf_cd hf_hol
  have hint_eq : ∫ ν, Kneg ν * (f (z + h • ν) - f z) =
      (∫ ν, K ν * f (z - h • ν)) - f z := by
    have hneg_int : ∫ ν, Kneg ν * (f (z + h • ν) - f z) =
        ∫ ν, K ν * (f (z - h • ν) - f z) := by
      have h_eq : (fun ν : EuclideanSpace ℝ (Fin d) ↦ K ν * (f (z - h • ν) - f z)) =
          fun ν ↦ (fun u ↦ Kneg u * (f (z + h • u) - f z)) (-ν) :=
        funext fun ν ↦ by simp only [Kneg, neg_neg, smul_neg, sub_eq_add_neg]
      rw [h_eq, integral_neg_eq_self (fun u ↦ Kneg u * (f (z + h • u) - f z)) volume]
    rw [hneg_int]
    have hK_int : Integrable K volume := hK_ord.isMultivariateKernel.integrable
    have hfz_int : Integrable (fun ν ↦ K ν * f z) volume := hK_int.mul_const (f z)
    have h_diff_int : Integrable (fun ν ↦ K ν * (f (z - h • ν) - f z)) volume := by
      let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {ν | Convex.lpNorm q ν ≤ 1}
      have hB₁ : MeasurableSet B₁ := have : Fact (1 ≤ q) := ⟨hq⟩; (isClosed_Iic.preimage
        (continuous_norm.comp ((PiLp.continuous_toLp q _).comp (PiLp.continuous_ofLp 2 _)))
        ).measurableSet
      have hf_cont : ContinuousOn (fun ν ↦ f (z - h • ν) - f z) B₁ := fun ν₀ hν₀ ↦ by
        have hmem : Convex.lpNorm q ((z - h • ν₀) - z) ≤ h := by
          rw [sub_sub_cancel_left, Convex.lpNorm_neg, Convex.lpNorm_smul hq, abs_of_pos hh]
          exact mul_le_of_le_one_right hh.le hν₀
        have hcd0 : ContDiffAt ℝ (0 : ℕ) f (z - h • ν₀) :=
          (hf_cd _ hmem).of_le (Nat.cast_le.mpr (Nat.zero_le _))
        exact ((hcd0.continuousAt.comp
          (f := fun ν : EuclideanSpace ℝ (Fin d) ↦ z - h • ν) (by fun_prop)).sub
            continuousAt_const).continuousWithinAt
      have h_eq : (fun ν ↦ K ν * (f (z - h • ν) - f z)) =
          fun ν ↦ K ν * B₁.indicator (fun u ↦ f (z - h • u) - f z) ν := funext fun ν ↦ by
        by_cases hν : ν ∈ B₁
        · rw [Set.indicator_of_mem hν]
        · rw [Set.indicator_of_notMem hν, hK_supp ν hν, zero_mul, zero_mul]
      have hB_sub : B₁ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (d : ℝ) := fun ν hν ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, ← Convex.lpNorm_two_eq]
        have h1 : Convex.lpNorm 2 ν ≤ Convex.lpNorm 1 ν :=
          Convex.lpNorm_le_of_le (by norm_num) (by norm_num) ν
        have htop : Convex.lpNorm ⊤ ν ≤ Convex.lpNorm q ν :=
          Convex.lpNorm_le_of_le hq le_top ν
        have h1_top : Convex.lpNorm (ENNReal.ofReal 1) ν ≤
            (d : ℝ) ^ (1 / (1 : ℝ)) * Convex.lpNorm ⊤ ν :=
          Convex.lpNorm_le_card_rpow_mul_top (by norm_num) ν
        rw [ENNReal.ofReal_one, div_one, Real.rpow_one] at h1_top
        exact h1.trans (h1_top.trans (mul_le_of_le_one_right (Nat.cast_nonneg d) (htop.trans hν)))
      have hB_compact : IsCompact B₁ := by
        refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (d : ℝ)).of_isClosed_subset ?_
          hB_sub
        have : Fact (1 ≤ q) := ⟨hq⟩
        exact isClosed_Iic.preimage
          (continuous_norm.comp ((PiLp.continuous_toLp q _).comp (PiLp.continuous_ofLp 2 _)))
      obtain ⟨C, hC⟩ := hB_compact.exists_bound_of_continuousOn hf_cont
      refine (hK_int.abs.const_mul (max C 0)).mono' (h_eq ▸ hK_int.aestronglyMeasurable.mul
        ((aestronglyMeasurable_indicator_iff hB₁).mpr (hf_cont.aestronglyMeasurable hB₁)))
        (ae_of_all _ fun ν ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hν : ν ∈ B₁
      · exact (mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _ ▸ hC ν hν).trans (le_max_left C 0))
          (abs_nonneg _)).trans_eq (mul_comm _ _)
      · have hk0 : K ν = 0 := hK_supp ν hν
        rw [hk0, abs_zero, zero_mul, mul_zero]
    have h_prod_int : Integrable (fun ν ↦ K ν * f (z - h • ν)) volume :=
      (show (fun ν ↦ K ν * f (z - h • ν)) = fun ν ↦ K ν * (f (z - h • ν) - f z) + K ν * f z from
        funext fun ν ↦ by ring) ▸ h_diff_int.add hfz_int
    have h_sub_eq : (fun ν ↦ K ν * (f (z - h • ν) - f z)) =
        fun ν ↦ K ν * f (z - h • ν) - K ν * f z := funext fun ν ↦ by ring
    rw [h_sub_eq, integral_sub h_prod_int hfz_int, integral_mul_const,
      hK_ord.isMultivariateKernel.integral_eq_one, one_mul]
  rw [hint_eq, mvKernelAbsMoment_comp_neg, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hh (-β))] at h_bridge
  have hhβ_pos : 0 < h ^ β := Real.rpow_pos_of_pos hh β
  calc |(∫ ν, K ν * f (z - h • ν)) - f z|
      = (h ^ (-β) * |(∫ ν, K ν * f (z - h • ν)) - f z|) * h ^ β := by
        rw [Real.rpow_neg hh.le]; field_simp [hhβ_pos.ne']
    _ ≤ (L * (d : ℝ) ^ Real.holderOrder β * ProbabilityTheory.mvKernelAbsMoment 1 K /
          ((Real.holderOrder β).factorial : ℝ)) * h ^ β :=
        mul_le_mul_of_nonneg_right h_bridge hhβ_pos.le

/-- **Pointwise $(\beta, L)$-Hölder bias bound for multivariate `mvParzenRosenblattKDE`**:
for a kernel $K$ of order $\ell \ge \lceil \beta \rceil$ supported in the unit $\ell_q$-ball and a
density $f$ of class $C^{\lceil \beta \rceil - 1}$ with $\beta$-Hölder top partial derivatives on
the $h$-ball around $z$,
$\bigl|\mathbb{E}[\hat{f}_{K, h}(X; z)] - f(z)\bigr| \le
\frac{L d^k R_1(K)}{k!} h^\beta$ ($k = \lceil \beta \rceil - 1$). -/
theorem kde_holderBias_bound
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ] [Nonempty κ]
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} {h β L : ℝ} {q : ℝ≥0∞}
    (z : EuclideanSpace ℝ (Fin d))
    (hβ : 0 < β) (hL : 0 ≤ L) (hh : 0 < h) (hq : 1 ≤ q)
    (hkℓ : Real.holderOrder β + 1 ≤ ℓ) (hK_ord : ProbabilityTheory.IsHigherOrderKernel ℓ K)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (hf_cd : ∀ x, Convex.lpNorm q (x - z) ≤ h → ContDiffAt ℝ (Real.holderOrder β : ℕ) f x)
    (hf_hol : ∀ α : MultiIndex d, α.degree = Real.holderOrder β →
      ∀ x, Convex.lpNorm q (x - z) ≤ h →
        |ProbabilityTheory.iteratedCoordDeriv α f x -
            ProbabilityTheory.iteratedCoordDeriv α f z| ≤
          L * Convex.lpNorm q (x - z) ^ (β - (Real.holderOrder β : ℝ))) :
    |∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z| ≤
      (L * (d : ℝ) ^ Real.holderOrder β * ProbabilityTheory.mvKernelAbsMoment 1 K /
        ((Real.holderOrder β).factorial : ℝ)) * h ^ β := by
  rw [expectation_mvParzenRosenblattKDE_eq_integral_mul hX hf_meas hf_nonneg hf_le hQ
    hK_ord.isMultivariateKernel.measurable hK_ord.isMultivariateKernel.integrable hh z]
  exact abs_integral_mul_sub_le_of_isHigherOrderKernel_sub hβ hL hh hq hkℓ hK_ord hK_supp hf_cd
    hf_hol

/-- **Global $L^2$-MISE $(\beta, L)$-Hölder integrated bias bound** on a finite-volume measurable
domain `S` (with vanishing bias outside `S`):
$\int_{\mathbb{R}^d} (\mathbb{E}[\hat{f}_{K, h}(X; z)] - f(z))^2\, dz \le
\mathrm{vol}(S) C_1^2 h^{2\beta}$. -/
theorem kde_integratedHolderBias_sq_bound
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype κ] [Nonempty κ]
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} {h β L : ℝ} {q : ℝ≥0∞}
    (hβ : 0 < β) (hL : 0 ≤ L) (hh : 0 < h) (hq : 1 ≤ q)
    (hkℓ : Real.holderOrder β + 1 ≤ ℓ) (hK_ord : ProbabilityTheory.IsHigherOrderKernel ℓ K)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    (hf_cd : ∀ z ∈ S, ∀ x, Convex.lpNorm q (x - z) ≤ h →
      ContDiffAt ℝ (Real.holderOrder β : ℕ) f x)
    (hf_hol : ∀ z ∈ S, ∀ α : MultiIndex d, α.degree = Real.holderOrder β →
      ∀ x, Convex.lpNorm q (x - z) ≤ h →
        |ProbabilityTheory.iteratedCoordDeriv α f x -
            ProbabilityTheory.iteratedCoordDeriv α f z| ≤
          L * Convex.lpNorm q (x - z) ^ (β - (Real.holderOrder β : ℝ)))
    (hOut : ∀ z ∉ S, ∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z = 0) :
    let C₁ : ℝ := L * (d : ℝ) ^ Real.holderOrder β *
      ProbabilityTheory.mvKernelAbsMoment 1 K / ((Real.holderOrder β).factorial : ℝ)
    ∫ z, (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2 ≤
      volume.real S * (C₁ ^ 2 * h ^ (2 * β)) := by
  intro C₁
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z
  have hB_meas : Measurable B :=
    ((measurable_mvParzenRosenblattKDE_prod hK_ord.isMultivariateKernel.measurable h
      hX).stronglyMeasurable.integral_prod_right'.measurable).sub hf_meas
  have hB_bound : ∀ z ∈ S, B z ^ 2 ≤ C₁ ^ 2 * h ^ (2 * β) := fun z hz ↦ by
    have h1 := kde_holderBias_bound hX hf_meas hf_nonneg hf_le hQ z hβ hL hh hq hkℓ hK_ord hK_supp
      (hf_cd z hz) (hf_hol z hz)
    have hC₁_nn : 0 ≤ C₁ :=
      div_nonneg (mul_nonneg (mul_nonneg hL (pow_nonneg (Nat.cast_nonneg d) _))
      (ProbabilityTheory.mvKernelAbsMoment_nonneg 1 K)) (Nat.cast_nonneg _)
    have h_sq : B z ^ 2 ≤ (C₁ * h ^ β) ^ 2 :=
      sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (mul_nonneg hC₁_nn (Real.rpow_nonneg hh.le β))).symm)
    refine h_sq.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (h ^ β) 2, ← Real.rpow_mul hh.le]; ring_nf
  have h_eq_ind : (fun z ↦ B z ^ 2) = S.indicator (fun z ↦ B z ^ 2) := funext fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, show B z = 0 from hOut z hz, zero_pow (by decide : 2 ≠ 0)]
  have h_int_on : IntegrableOn (fun z ↦ B z ^ 2) S volume :=
    (integrableOn_const (C := C₁ ^ 2 * h ^ (2 * β)) hS_fin).mono'
      (hB_meas.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hB_bound z hz)
  rw [h_eq_ind, integral_indicator hS]
  exact (setIntegral_mono_on h_int_on (integrableOn_const hS_fin) hS hB_bound).trans_eq
    (by rw [setIntegral_const, smul_eq_mul])

end HolderBiasBounds

/-! ### 4. Finite-Sample Variance Bounds and Stone–Tsybakov Optimal Bandwidth MISE Rate -/

section VarianceAndMinimaxMISE

variable {d : ℕ} {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype κ] [Nonempty κ]

/-- **Exact finite-sample pointwise variance** of multivariate `mvParzenRosenblattKDE`:
$\mathrm{Var}(\hat{f}_{K, h}(X; z)) = |\kappa|^{-1} \bigl(h^{-d} \int K(\nu)^2 f(z - h\nu)\, d\nu
- \bigl(\int K(\nu) f(z - h\nu)\, d\nu\bigr)^2\bigr)$. -/
theorem kde_variance_eq
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        (h ^ (-(d : ℤ)) * (∫ ν, K ν ^ 2 * f (z - h • ν)) -
          (∫ ν, K ν * f (z - h • ν)) ^ 2) := by
  have hg_meas : Measurable fun y ↦ ProbabilityTheory.rescaledMvKernel h K (z - y) :=
    (ProbabilityTheory.measurable_rescaledMvKernel hK_meas h).comp
      (measurable_const.sub measurable_id)
  have hW_lp : ∀ i : κ, MemLp (fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X i ω)) 2 μ :=
    fun i ↦ memLp_rescaledMvKernel_sub_two (hX i) hf_meas hf_nonneg hf_le (hQ i) hK_meas hK_sq hh z
  have hW_indep : ((Finset.univ : Finset κ) : Set κ).Pairwise fun i j ↦
      IndepFun (fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X i ω))
        (fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X j ω)) μ :=
    fun i _ j _ hij ↦ (hindep hij).comp hg_meas hg_meas
  have h_eq : (fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ •
        ∑ i : κ, fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X i ω) :=
    funext fun ω ↦ by simp [mvParzenRosenblattKDE_apply]
  rw [h_eq, variance_smul, IndepFun.variance_sum (fun i _ ↦ hW_lp i) hW_indep]
  have hvar_each : ∀ i ∈ (Finset.univ : Finset κ),
      Var[fun ω ↦ ProbabilityTheory.rescaledMvKernel h K (z - X i ω); μ] =
        h ^ (-(d : ℤ)) * (∫ ν, K ν ^ 2 * f (z - h • ν)) -
          (∫ ν, K ν * f (z - h • ν)) ^ 2 := fun i _ ↦ by
    rw [variance_eq_sub (hW_lp i)]
    refine congrArg₂ HSub.hSub ?_ (congrArg (fun u : ℝ ↦ u ^ 2) ?_)
    · have hsq_eq :
          (fun ω ↦ ((fun ω' ↦ ProbabilityTheory.rescaledMvKernel h K (z - X i ω')) ^ 2) ω) =
            fun ω ↦ (h ^ (-(d : ℤ))) ^ 2 * (fun ν ↦ K ν ^ 2) (h⁻¹ • (z - X i ω)) :=
        funext fun ω ↦ by simp [mul_pow]
      rw [integral_congr_ae (ae_of_all _ (congrFun hsq_eq)),
        integral_comp_withDensity_eq (hX i) hf_meas hf_nonneg (hQ i) (hK_meas.pow_const 2)
          ((h ^ (-(d : ℤ))) ^ 2) h z,
        sq, mul_assoc, integral_sub_smul_eq (fun ν ↦ K ν ^ 2) f hh z]
    · simp only [ProbabilityTheory.rescaledMvKernel_eq_zpow]
      exact (integral_comp_withDensity_eq (hX i) hf_meas hf_nonneg (hQ i) hK_meas
        (h ^ (-(d : ℤ))) h z).trans (integral_sub_smul_eq K f hh z)
  rw [Finset.sum_congr rfl hvar_each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := κ))]

/-- **Pointwise $C_2 (n h^d)^{-1}$ variance bound** for multivariate `mvParzenRosenblattKDE`:
$\mathrm{Var}(\hat{f}_{K, h}(X; z)) \le \frac{M \|K\|_2^2}{|\kappa| h^d}$ for all $h > 0$. -/
theorem kde_variance_invNh_bound
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) :
    Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] ≤
      (M * ProbabilityTheory.mvKernelSqNorm K) / ((Fintype.card κ : ℝ) * h ^ d) := by
  rw [kde_variance_eq hX hindep hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh z,
    ProbabilityTheory.mvKernelSqNorm_apply]
  have hsq_f_int : Integrable (fun ν ↦ K ν ^ 2 * f (z - h • ν)) volume := by
    refine (hK_sq.const_mul M).mono' (hK_sq.1.mul (hf_meas.comp (measurable_const.sub
      (measurable_id.const_smul h))).aestronglyMeasurable) (ae_of_all _ fun ν ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_le _) (sq_nonneg _)
  have hint_le : ∫ ν, K ν ^ 2 * f (z - h • ν) ≤ M * ∫ ν, K ν ^ 2 :=
    (integral_mono hsq_f_int (hK_sq.const_mul M) fun ν ↦ by
      rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hf_le _) (sq_nonneg _)).trans_eq
      (integral_const_mul _ _)
  have hsub_le :
      h ^ (-(d : ℤ)) * (∫ ν, K ν ^ 2 * f (z - h • ν)) - (∫ ν, K ν * f (z - h • ν)) ^ 2 ≤
        h ^ (-(d : ℤ)) * (M * ∫ ν, K ν ^ 2) :=
    (sub_le_self _ (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hint_le (zpow_nonneg hh.le _))
  refine (mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring

/-- **Global integrated variance bound**:
$\int_{\mathbb{R}^d} \mathrm{Var}(\hat{f}_{K, h}(X; z))\, dz \le \frac{\|K\|_2^2}{|\kappa| h^d}$. -/
theorem kde_integratedVariance_invNh_bound
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M) (hf_int : Integrable f volume) (hf_one : ∫ y, f y = 1)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {h : ℝ} (hh : 0 < h)
    (hVar_int : Integrable (fun z ↦
      Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ]) volume) :
    ∫ z, Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] ≤
      ProbabilityTheory.mvKernelSqNorm K / ((Fintype.card κ : ℝ) * h ^ d) := by
  let V_ub : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (h ^ (-(d : ℤ)) * ∫ ν, K ν ^ 2 * f (z - h • ν))
  have hV_pt : ∀ z, Var[fun ω ↦ mvParzenRosenblattKDE K h (fun i ↦ X i ω) z; μ] ≤ V_ub z :=
    fun z ↦ by
      rw [kde_variance_eq hX hindep hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh z]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    K p.2 ^ 2 * f (p.1 - h • p.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((hK_meas.comp measurable_snd).pow_const 2 |>.mul
      (hf_meas.comp (measurable_fst.sub (measurable_snd.const_smul h)))).aestronglyMeasurable
  have hF_slice : ∀ ν : EuclideanSpace ℝ (Fin d), Integrable (fun z ↦ F (z, ν)) volume :=
    fun ν ↦ (hf_int.comp_sub_right (h • ν)).const_mul (K ν ^ 2)
  have hF_norm : Integrable (fun ν : EuclideanSpace ℝ (Fin d) ↦ ∫ z, ‖F (z, ν)‖) volume := by
    have h_eq : (fun ν : EuclideanSpace ℝ (Fin d) ↦ ∫ z, ‖F (z, ν)‖) =
        fun ν ↦ K ν ^ 2 := funext fun ν ↦ by
      have hnorm : (fun z ↦ ‖F (z, ν)‖) = fun z ↦ K ν ^ 2 * f (z - h • ν) :=
        funext fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nonneg _))]
      rw [hnorm, integral_const_mul, integral_sub_right_eq_self f (h • ν), hf_one, mul_one]
    exact h_eq ▸ hK_sq
  have hF_prod : Integrable F (volume.prod volume) :=
    (integrable_prod_iff' hF_meas).mpr ⟨ae_of_all _ hF_slice, hF_norm⟩
  have hV_int : Integrable V_ub volume := (hF_prod.integral_prod_left.const_mul _).const_mul _
  have hV_val : ∫ z, V_ub z =
      ProbabilityTheory.mvKernelSqNorm K / ((Fintype.card κ : ℝ) * h ^ d) := by
    simp only [V_ub, integral_const_mul]
    have h_swap : (∫ z, ∫ ν, K ν ^ 2 * f (z - h • ν)) = ∫ ν, K ν ^ 2 := by
      have h1 : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), F p) =
          ∫ z, ∫ ν, F (z, ν) := integral_prod F hF_prod
      have h2 : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), F p) =
          ∫ ν, ∫ z, F (z, ν) := integral_prod_symm F hF_prod
      rw [← h1, h2]
      refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
      dsimp only [F]; rw [integral_const_mul, integral_sub_right_eq_self f (h • ν), hf_one, mul_one]
    rw [h_swap, ← ProbabilityTheory.mvKernelSqNorm_apply, zpow_neg, zpow_natCast,
      div_eq_mul_inv, mul_inv]; ring
  exact (integral_mono hVar_int hV_int hV_pt).trans_eq hV_val

private lemma rpow_bandwidth_identities {β c N : ℝ} {d : ℕ}
    (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N) :
    let h := c * N ^ (-1 / (2 * β + d))
    (h ^ β) ^ 2 = c ^ (2 * β) * N ^ (-2 * β / (2 * β + d)) ∧
      h ^ (2 * β) = c ^ (2 * β) * N ^ (-2 * β / (2 * β + d)) ∧
      (N * h ^ d)⁻¹ = (c ^ d)⁻¹ * N ^ (-2 * β / (2 * β + d)) := by
  intro h
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hN _)
  have h2βd : 2 * β + d ≠ 0 := by positivity
  have hpow : h ^ (2 * β) = c ^ (2 * β) * N ^ (-2 * β / (2 * β + d)) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]; congr 2; ring
  have hsq : (h ^ β) ^ 2 = c ^ (2 * β) * N ^ (-2 * β / (2 * β + d)) := by
    calc (h ^ β) ^ (2 : ℕ) = h ^ (2 * β) := by
          rw [← Real.rpow_mul_natCast hh.le β 2]; push_cast; ring_nf
      _ = c ^ (2 * β) * N ^ (-2 * β / (2 * β + d)) := hpow
  have hexp : -(1 + -(d : ℝ) / (2 * β + d)) = -2 * β / (2 * β + d) := by
    field_simp [h2βd]; ring
  have hhd : h ^ d = c ^ d * N ^ (-(d : ℝ) / (2 * β + d)) := by
    calc h ^ d = (c * N ^ (-1 / (2 * β + d))) ^ (d : ℝ) := (Real.rpow_natCast h d).symm
      _ = c ^ (d : ℝ) * (N ^ (-1 / (2 * β + d))) ^ (d : ℝ) :=
          Real.mul_rpow hc.le (Real.rpow_nonneg hN.le _)
      _ = c ^ d * N ^ (-(d : ℝ) / (2 * β + d)) := by
          rw [Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 2; ring
  have hinv : (N * h ^ d)⁻¹ = (c ^ d)⁻¹ * N ^ (-2 * β / (2 * β + d)) := by
    calc (N * h ^ d)⁻¹ = (c ^ d)⁻¹ * (N ^ (1 : ℝ) * N ^ (-(d : ℝ) / (2 * β + d)))⁻¹ := by
          rw [hhd, Real.rpow_one, mul_left_comm N (c ^ d), mul_inv]
      _ = (c ^ d)⁻¹ * N ^ (-2 * β / (2 * β + d)) := by
          rw [← Real.rpow_add hN, ← Real.rpow_neg hN.le, hexp]
  exact ⟨hsq, hpow, hinv⟩

/-- **Pointwise Stone–Tsybakov optimal-bandwidth MSE rate**:
at $h^* = c\, |\kappa|^{-1 / (2\beta + d)}$ ($\beta > 0$, $c > 0$), a pointwise bias bound
$|\mathbb{E}[\hat{f}_{K, h^*}(X; z)] - f(z)| \le C_1 (h^*)^\beta$ yields pointwise MSE
$O(|\kappa|^{-2\beta / (2\beta + d)})$. -/
theorem kde_optimalBandwidth_pointwiseMSE_rate
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume)
    (z : EuclideanSpace ℝ (Fin d)) {C₁ β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hbias : |∫ ω, mvParzenRosenblattKDE K (c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d)))
        (fun i ↦ X i ω) z ∂μ - f z| ≤
      C₁ * (c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d))) ^ β) :
    let h := c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d))
    ∫ ω, (mvParzenRosenblattKDE K h (fun i ↦ X i ω) z - f z) ^ 2 ∂μ ≤
      (C₁ ^ 2 * c ^ (2 * β) + M * ProbabilityTheory.mvKernelSqNorm K / c ^ d) *
        (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + d)) := by
  intro h
  set N : ℝ := (Fintype.card κ : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hN _)
  have hbias_sq :
      (∫ ω, mvParzenRosenblattKDE K h (fun i ↦ X i ω) z ∂μ - f z) ^ 2 ≤ (C₁ * h ^ β) ^ 2 :=
    sq_le_sq.mpr (hbias.trans_eq (abs_of_nonneg ((abs_nonneg _).trans hbias)).symm)
  have hvar_le :=
    kde_variance_invNh_bound hX hindep hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh z
  obtain ⟨h1, _, h2⟩ := rpow_bandwidth_identities (d := d) hβ hc hN
  rw [kde_pointwiseMSE_eq_bias_sq_add_variance hX hf_meas hf_nonneg hf_le hQ hK_meas hK_sq hh z]
  exact (add_le_add hbias_sq hvar_le).trans_eq <| by
    rw [mul_pow, div_eq_mul_inv, h1, h2, div_eq_mul_inv]; ring

/-- **Stone–Tsybakov minimax $L^2$-MISE rate** for higher-order multivariate KDE:
under $(\beta, L)$-Hölder smoothness on a finite-volume domain $S$ (with vanishing bias outside
$S$), a kernel $K$ of order $\ell \ge \lceil \beta \rceil$ supported in the unit $\ell_q$-ball, and
bandwidth $h^* = c\, |\kappa|^{-1 / (2\beta + d)}$,
$\mathrm{MISE}(\hat{f}_{K, h^*}) \le
\bigl(\mathrm{vol}(S) C_1^2 c^{2\beta} + \|K\|_2^2 / c^d\bigr)
|\kappa|^{-2\beta / (2\beta + d)}$. -/
theorem kde_optimalBandwidth_miseRate
    {X : κ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    {M : ℝ} (hf_le : ∀ y, f y ≤ M) (hf_int : Integrable f volume) (hf_one : ∫ y, f y = 1)
    (hQ : ∀ i, μ.map (X i) = volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    {ℓ : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_sq : Integrable (fun ν ↦ K ν ^ 2) volume) {β L c : ℝ} {q : ℝ≥0∞}
    (hβ : 0 < β) (hL : 0 ≤ L) (hc : 0 < c) (hq : 1 ≤ q)
    (hkℓ : Real.holderOrder β + 1 ≤ ℓ) (hK_ord : ProbabilityTheory.IsHigherOrderKernel ℓ K)
    (hK_supp : ∀ ν, ¬ Convex.lpNorm q ν ≤ 1 → K ν = 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    (hf_cd : ∀ z ∈ S, ∀ x, Convex.lpNorm q (x - z) ≤
        c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d)) →
      ContDiffAt ℝ (Real.holderOrder β : ℕ) f x)
    (hf_hol : ∀ z ∈ S, ∀ α : MultiIndex d, α.degree = Real.holderOrder β →
      ∀ x, Convex.lpNorm q (x - z) ≤ c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d)) →
        |ProbabilityTheory.iteratedCoordDeriv α f x -
            ProbabilityTheory.iteratedCoordDeriv α f z| ≤
          L * Convex.lpNorm q (x - z) ^ (β - (Real.holderOrder β : ℝ)))
    (hOut : ∀ z ∉ S, ∫ ω, mvParzenRosenblattKDE K
        (c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d))) (fun i ↦ X i ω) z ∂μ - f z = 0)
    (hBias_int : Integrable (fun z ↦ (∫ ω, mvParzenRosenblattKDE K
        (c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d))) (fun i ↦ X i ω) z ∂μ - f z) ^ 2)
      volume)
    (hVar_int : Integrable (fun z ↦ Var[fun ω ↦ mvParzenRosenblattKDE K
        (c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d))) (fun i ↦ X i ω) z; μ]) volume) :
    let h := c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d))
    let C₁ : ℝ := L * (d : ℝ) ^ Real.holderOrder β *
      ProbabilityTheory.mvKernelAbsMoment 1 K / ((Real.holderOrder β).factorial : ℝ)
    ∫ z, ∫ ω, (mvParzenRosenblattKDE K h (fun i ↦ X i ω) z - f z) ^ 2 ∂μ ≤
      (volume.real S * C₁ ^ 2 * c ^ (2 * β) + ProbabilityTheory.mvKernelSqNorm K / c ^ d) *
        (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + d)) := by
  intro h C₁
  set N : ℝ := (Fintype.card κ : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hN _)
  have hbias_le := kde_integratedHolderBias_sq_bound hX hf_meas hf_nonneg hf_le hQ hβ hL hh hq hkℓ
    hK_ord hK_supp S hS hS_fin hf_cd hf_hol hOut
  have hvar_le := kde_integratedVariance_invNh_bound hX hindep hf_meas hf_nonneg hf_le hf_int
    hf_one hQ hK_ord.isMultivariateKernel.measurable hK_sq hh hVar_int
  obtain ⟨_, h1, h2⟩ := rpow_bandwidth_identities (d := d) hβ hc hN
  rw [kde_mise_eq_integratedBias_sq_add_integratedVariance hX hf_meas hf_nonneg hf_le hQ
    hK_ord.isMultivariateKernel.measurable hK_sq hh hBias_int hVar_int]
  refine (add_le_add hbias_le hvar_le).trans_eq ?_
  calc volume.real S * (C₁ ^ 2 * h ^ (2 * β)) +
        ProbabilityTheory.mvKernelSqNorm K / ((Fintype.card κ : ℝ) * h ^ d)
      = volume.real S * (C₁ ^ 2 * (c ^ (2 * β) * N ^ (-2 * β / (2 * β + d)))) +
          ProbabilityTheory.mvKernelSqNorm K * (N * h ^ d)⁻¹ := by rw [h1]; rfl
    _ = (volume.real S * C₁ ^ 2 * c ^ (2 * β) + ProbabilityTheory.mvKernelSqNorm K / c ^ d) *
          N ^ (-2 * β / (2 * β + d)) := by rw [h2, div_eq_mul_inv]; ring

/-- **Algebraic optimality of the Stone–Tsybakov bandwidth exponent**
$h^* = (d V / (2\beta B))^{1/(2\beta + d)} n^{-1/(2\beta + d)}$: for $B > 0$, $V > 0$, $\beta > 0$,
and $d \ge 1$, the asymptotic MISE trade-off $B h^{2\beta} + V (n h^d)^{-1}$ attains its exact
rate $n^{-2\beta / (2\beta + d)}$. -/
theorem miseTradeoff_optimalBandwidth_eq
    {B V β : ℝ} {d n : ℕ} (hB : 0 < B) (hV : 0 < V) (hβ : 0 < β) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    let hstar : ℝ := ((d : ℝ) * V / (2 * β * B)) ^ (1 / (2 * β + d)) *
      (n : ℝ) ^ (-1 / (2 * β + d))
    0 < hstar ∧
      B * hstar ^ (2 * β) + V / ((n : ℝ) * hstar ^ d) =
        (B * ((d : ℝ) * V / (2 * β * B)) ^ (2 * β / (2 * β + d)) +
          V * ((d : ℝ) * V / (2 * β * B)) ^ (-(d : ℝ) / (2 * β + d))) *
          (n : ℝ) ^ (-2 * β / (2 * β + d)) := by
  intro hstar
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set r : ℝ := (d : ℝ) * V / (2 * β * B)
  have hr_pos : 0 < r := div_pos (mul_pos hd_pos hV) (by positivity)
  set c : ℝ := r ^ (1 / (2 * β + d))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hr_pos _
  refine ⟨mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _), ?_⟩
  obtain ⟨_, h1c, h2c⟩ := rpow_bandwidth_identities (d := d) hβ hc_pos hn_pos
  have hc2β : c ^ (2 * β) = r ^ (2 * β / (2 * β + d)) := by
    rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
  have hcd_inv : (c ^ d)⁻¹ = r ^ (-(d : ℝ) / (2 * β + d)) := by
    rw [← Real.rpow_natCast c d, ← Real.rpow_mul hr_pos.le, ← Real.rpow_neg hr_pos.le]
    congr 1; ring
  have h1 : hstar ^ (2 * β) = r ^ (2 * β / (2 * β + d)) * (n : ℝ) ^ (-2 * β / (2 * β + d)) :=
    h1c.trans (by rw [hc2β])
  have h2 : ((n : ℝ) * hstar ^ d)⁻¹ =
      r ^ (-(d : ℝ) / (2 * β + d)) * (n : ℝ) ^ (-2 * β / (2 * β + d)) :=
    h2c.trans (by rw [hcd_inv])
  calc B * hstar ^ (2 * β) + V / ((n : ℝ) * hstar ^ d)
      = B * hstar ^ (2 * β) + V * ((n : ℝ) * hstar ^ d)⁻¹ :=
          congrArg (B * hstar ^ (2 * β) + ·) (div_eq_mul_inv V _)
    _ = (B * r ^ (2 * β / (2 * β + d)) + V * r ^ (-(d : ℝ) / (2 * β + d))) *
          (n : ℝ) ^ (-2 * β / (2 * β + d)) := by rw [h1, h2]; ring

end VarianceAndMinimaxMISE

/-! ### 5. Multivariate Nadaraya–Watson Estimator and Lower-Bounded Density MSE Bounds -/

section NadarayaWatson

variable {d : ℕ} {κ : Type*} [Fintype κ]

/-- Relation between `ProbabilityTheory.nadarayaWatsonDenom` and radial `mvParzenRosenblattKDE`:
$S_{K, h}(x; z) = |\kappa| h^d \, \hat{f}_{K(\|\cdot\|), h}(x; z)$ for $h > 0$. -/
theorem nadarayaWatsonDenom_eq_card_mul_pow_mul_mvParzenRosenblattKDE
    (K : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : κ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    nadarayaWatsonDenom K h x z =
      ((Fintype.card κ : ℝ) * h ^ d) *
        mvParzenRosenblattKDE (fun ν : EuclideanSpace ℝ (Fin d) ↦ K ‖ν‖) h x z := by
  rw [nadarayaWatsonDenom_apply, mvParzenRosenblattKDE_eq_inv_card_mul_pow]
  have hnorm : ∀ i : κ, K (‖h⁻¹ • (z - x i)‖) = K (dist z (x i) / h) := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, dist_eq_norm, inv_mul_eq_div]
  simp_rw [hnorm]
  by_cases hcard : Fintype.card κ = 0
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard; simp
  · have hcard' : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    have hpow : h ^ d ≠ 0 := pow_ne_zero d hh.ne'
    field_simp [hcard', hpow]

/-- Closed-ball probability lower bound from a lower-bounded Lebesgue probability density
$f_X \ge f_{\min} > 0$ on `Metric.closedBall z (r * h)`:
$(P_X)_{\mathbb{R}}(\overline{B}(z, r h)) \ge f_{\min} \omega_d r^d h^d$. -/
theorem measureReal_closedBall_ge_of_lowerBoundedDensity
    {f_X : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ f_X y) (hf_int : Integrable f_X volume)
    {z : EuclideanSpace ℝ (Fin d)} {r h f_min : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hf_min : 0 < f_min) (hlow : ∀ y ∈ Metric.closedBall z (r * h), f_min ≤ f_X y) :
    let P_X : Measure (EuclideanSpace ℝ (Fin d)) :=
      volume.withDensity fun y ↦ ENNReal.ofReal (f_X y)
    0 < f_min * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ d * h ^ d ∧
      f_min * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ d * h ^ d ≤
        P_X.real (Metric.closedBall z (r * h)) := by
  intro P_X
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall z (r * h)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B ≠ ⊤ := (isCompact_closedBall z (r * h)).measure_lt_top.ne
  have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
  refine ⟨mul_pos (mul_pos (mul_pos hf_min hball_pos) (pow_pos hr d)) (pow_pos hh d), ?_⟩
  rw [TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nonneg) hB_meas
    hf_int.integrableOn.aemeasurable]
  have h_set_mono : f_min * volume.real B ≤ ∫ y in B, f_X y := by
    rw [show f_min * volume.real B =
      ∫ _ in B, f_min by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const hB_fin) hf_int.integrableOn hB_meas hlow
  refine le_trans ?_ h_set_mono
  rw [MeasureTheory.Measure.addHaar_real_closedBall volume z (mul_pos hr hh).le,
    finrank_euclideanSpace_fin, mul_pow]
  ring_nf; exact le_rfl

/-- **Finite-sample MSE bound for multivariate Nadaraya–Watson regression** under a
lower-bounded marginal Lebesgue probability density $f_X \ge f_{\min} > 0$ on
`Metric.closedBall z (r * h)`. -/
theorem nadarayaWatson_mse_le_of_lowerBoundedDensity
    [Nonempty κ]
    {f_X : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ f_X y) (hf_int : Integrable f_X volume) (hf_one : ∫ y, f_X y = 1)
    (μ_ε : Measure (κ → ℝ)) [IsProbabilityMeasure μ_ε]
    {K : ℝ → ℝ} {r c₁ c₂ h L β v f_min : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hr : 0 < r) (hK_meas : Measurable K)
    (hK : ∀ u ≥ 0, c₁ * (Set.Icc 0 r).indicator 1 u ≤ K u ∧
      K u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hβ : 0 < β)
    (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β) (hh : 0 < h)
    (hf_min : 0 < f_min) (hlow : ∀ y ∈ Metric.closedBall z (r * h), f_min ≤ f_X y)
    (hε_indep : Pairwise fun i j ↦ (fun ε : κ → ℝ ↦ ε i) ⟂ᵢ[μ_ε] fun ε ↦ ε j)
    (hε_lp : ∀ i, MemLp (fun ε : κ → ℝ ↦ ε i) 2 μ_ε)
    (hε_mean : ∀ i, ∫ ε : κ → ℝ, ε i ∂μ_ε = 0)
    (hε_var : ∀ i, Var[fun ε : κ → ℝ ↦ ε i; μ_ε] ≤ v) :
    let P_X : Measure (EuclideanSpace ℝ (Fin d)) :=
      volume.withDensity fun y ↦ ENNReal.ofReal (f_X y)
    let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    ∫ p : (κ → EuclideanSpace ℝ (Fin d)) × (κ → ℝ),
        (nadarayaWatsonEstimator K h p.1 (fun i ↦ m (p.1 i) + p.2 i) z - m z) ^ 2
        ∂(Measure.pi fun _ ↦ P_X).prod μ_ε ≤
      L ^ 2 * h ^ (2 * β) +
        (2 * c₂ * v / c₁ + v + m z ^ 2) /
          (((Fintype.card κ : ℝ) + 1) * (f_min * ω_d * r ^ d * h ^ d)) := by
  intro P_X ω_d
  have hPX_univ : P_X Set.univ = 1 := by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg),
      hf_one, ENNReal.ofReal_one]
  have : IsProbabilityMeasure P_X := MeasureTheory.isProbabilityMeasure_iff.mpr hPX_univ
  obtain ⟨hlow_pos, hball_ge⟩ :=
    measureReal_closedBall_ge_of_lowerBoundedDensity hf_nonneg hf_int hr hh hf_min hlow
  have hmse := ProbabilityTheory.mse_nadarayaWatsonEstimator_prod_le P_X μ_ε hc₁ hc₁₂ hK_meas hK
    hm_meas hL hβ hm hh (lt_of_lt_of_le hlow_pos hball_ge) hε_indep hε_lp hε_mean hε_var
  have hnum_nn : 0 ≤ 2 * c₂ * v / c₁ + v + m z ^ 2 := by
    have hv_nn : 0 ≤ v := le_trans (variance_nonneg _ _) (hε_var (Classical.arbitrary κ))
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    positivity
  have hden_le : ((Fintype.card κ : ℝ) + 1) * (f_min * ω_d * r ^ d * h ^ d) ≤
      ((Fintype.card κ : ℝ) + 1) * P_X.real (Metric.closedBall z (r * h)) :=
    mul_le_mul_of_nonneg_left hball_ge (by positivity)
  exact hmse.trans (add_le_add_right
    (div_le_div_of_nonneg_left hnum_nn (mul_pos (by positivity) hlow_pos) hden_le) _)

/-- **Minimax $O(|\kappa|^{-2\beta / (2\beta + d)})$ pointwise MSE rate for multivariate
Nadaraya–Watson regression** under a lower-bounded marginal Lebesgue probability density
$f_X \ge f_{\min} > 0$ on `Metric.closedBall z (r * h)` with $d \ge 1$ and
$h = c\, |\kappa|^{-1/(2\beta + d)}$. -/
theorem nadarayaWatson_optimalBandwidth_mseRate
    [Nonempty κ] (hd : 0 < d)
    {f_X : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ f_X y) (hf_int : Integrable f_X volume) (hf_one : ∫ y, f_X y = 1)
    (μ_ε : Measure (κ → ℝ)) [IsProbabilityMeasure μ_ε]
    {K : ℝ → ℝ} {r c₁ c₂ c h L β v f_min : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hr : 0 < r) (hK_meas : Measurable K)
    (hK : ∀ u ≥ 0, c₁ * (Set.Icc 0 r).indicator 1 u ≤ K u ∧
      K u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hβ : 0 < β)
    (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β)
    (hc : 0 < c) (hh : h = c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d)))
    (hf_min : 0 < f_min) (hlow : ∀ y ∈ Metric.closedBall z (r * h), f_min ≤ f_X y)
    (hε_indep : Pairwise fun i j ↦ (fun ε : κ → ℝ ↦ ε i) ⟂ᵢ[μ_ε] fun ε ↦ ε j)
    (hε_lp : ∀ i, MemLp (fun ε : κ → ℝ ↦ ε i) 2 μ_ε)
    (hε_mean : ∀ i, ∫ ε : κ → ℝ, ε i ∂μ_ε = 0)
    (hε_var : ∀ i, Var[fun ε : κ → ℝ ↦ ε i; μ_ε] ≤ v) :
    let P_X : Measure (EuclideanSpace ℝ (Fin d)) :=
      volume.withDensity fun y ↦ ENNReal.ofReal (f_X y)
    let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let c₀ : ℝ := f_min * ω_d * r ^ d
    ∫ p : (κ → EuclideanSpace ℝ (Fin d)) × (κ → ℝ),
        (nadarayaWatsonEstimator K h p.1 (fun i ↦ m (p.1 i) + p.2 i) z - m z) ^ 2
        ∂(Measure.pi fun _ ↦ P_X).prod μ_ε ≤
      (L ^ 2 * c ^ (2 * β) + (2 * c₂ * v / c₁ + v + m z ^ 2) / (c₀ * c ^ d)) *
        (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + d)) := by
  intro P_X ω_d c₀
  have hPX_univ : P_X Set.univ = 1 := by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg),
      hf_one, ENNReal.ofReal_one]
  have : IsProbabilityMeasure P_X := MeasureTheory.isProbabilityMeasure_iff.mpr hPX_univ
  have hh_pos : 0 < h :=
    hh ▸ mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  obtain ⟨_, hball_ge⟩ :=
    measureReal_closedBall_ge_of_lowerBoundedDensity hf_nonneg hf_int hr hh_pos hf_min hlow
  have hball_pos : 0 < ω_d :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
  have hc₀_pos : 0 < c₀ := mul_pos (mul_pos hf_min hball_pos) (pow_pos hr d)
  have hball_ge' : c₀ * h ^ (d : ℝ) ≤ P_X.real (Metric.closedBall z (r * h)) :=
    hball_ge.trans_eq' (by simp only [c₀, Real.rpow_natCast]; ring)
  exact (ProbabilityTheory.mse_nadarayaWatsonEstimator_prod_le_minimax P_X μ_ε hc₁ hc₁₂ hK_meas hK
    hm_meas hL hβ hm hc₀_pos (Nat.cast_pos.mpr hd) hc hh hball_ge' hε_indep hε_lp hε_mean
    hε_var).trans_eq (by rw [Real.rpow_natCast])

end NadarayaWatson

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive non-vacuity witness**: the 2D product Epanechnikov kernel
`ProbabilityTheory.epanechnikovProd2D` is a genuine order-$2$ multivariate smoothing kernel
supported in the unit $\ell_\infty$-ball with finite positive $L^2$ norm $(3/5)^2$. -/
theorem witness_epanechnikovProd2D_minimaxKernel :
    ProbabilityTheory.IsHigherOrderKernel 2 ProbabilityTheory.epanechnikovProd2D ∧
      (∀ ν : EuclideanSpace ℝ (Fin 2),
        ¬ Convex.lpNorm ∞ ν ≤ 1 → ProbabilityTheory.epanechnikovProd2D ν = 0) ∧
      Integrable (fun ν ↦ ProbabilityTheory.epanechnikovProd2D ν ^ 2) volume ∧
      ProbabilityTheory.mvKernelSqNorm ProbabilityTheory.epanechnikovProd2D = (3 / 5) ^ 2 := by
  refine ⟨ProbabilityTheory.isHigherOrderKernel_epanechnikovProd2D,
    fun ν hν ↦ ProbabilityTheory.epanechnikovProd2D_eq_zero_of_lpNorm_top_gt hν,
    ?_, ProbabilityTheory.mvKernelSqNorm_epanechnikovProd2D⟩
  have h1 : Continuous (fun t : ℝ ↦ if |t| ≤ 1 then (3 / 4 : ℝ) * (1 - t ^ 2) else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const fun t ht ↦ by
      rcases abs_eq zero_le_one |>.mp ht with rfl | rfl <;> ring
  have hcont : Continuous ProbabilityTheory.epanechnikovProd2D := by
    rw [show ProbabilityTheory.epanechnikovProd2D = fun ν : EuclideanSpace ℝ (Fin 2) ↦
        (if |ν.ofLp 0| ≤ 1 then (3 / 4 : ℝ) * (1 - ν.ofLp 0 ^ 2) else 0) *
          (if |ν.ofLp 1| ≤ 1 then (3 / 4 : ℝ) * (1 - ν.ofLp 1 ^ 2) else 0) from
      funext ProbabilityTheory.epanechnikovProd2D_apply]
    exact (h1.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))).mul
      (h1.comp ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))))
  have hfac : ∀ u : ℝ, |if |u| ≤ 1 then (3 / 4 : ℝ) * (1 - u ^ 2) else 0| ≤ 1 := fun u ↦ by
    split_ifs with hu
    · have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
      rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg u]
    · simp
  have hbdd : ∀ ν, |ProbabilityTheory.epanechnikovProd2D ν| ≤ 1 := fun ν ↦ by
    rw [ProbabilityTheory.epanechnikovProd2D_apply, abs_mul]
    exact (mul_le_mul (hfac _) (hfac _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (ProbabilityTheory.isHigherOrderKernel_epanechnikovProd2D.isMultivariateKernel.integrable
      ).abs.mono'
    (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun ν ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
      exact (mul_le_mul_of_nonneg_right (hbdd ν) (abs_nonneg _)).trans_eq (one_mul _))

/-- **Sharpness witness for the order-2 vanishing-moment requirement**: lifting the asymmetric
1D unit boxcar density kernel `ProbabilityTheory.unitBoxcarKernel` ($K_1 = \mathbf{1}_{[0, 1]}$)
to `EuclideanSpace ℝ (Fin 1)` yields a valid order-$1$ multivariate smoothing kernel that fails
`IsHigherOrderKernel 2`. -/
theorem witness_unitBoxcar_isHigherOrder1_not_isHigherOrder2 :
    let K : EuclideanSpace ℝ (Fin 1) → ℝ := fun ν ↦ ProbabilityTheory.unitBoxcarKernel (ν 0)
    ProbabilityTheory.IsMultivariateKernel K ∧
      ProbabilityTheory.IsHigherOrderKernel 1 K ∧
      ¬ ProbabilityTheory.IsHigherOrderKernel 2 K := by
  intro K
  have hK1 := ProbabilityTheory.isDensityKernel_unitBoxcarKernel
  have hbox : Measurable ProbabilityTheory.unitBoxcarKernel := by
    rw [show ProbabilityTheory.unitBoxcarKernel =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) from
        funext ProbabilityTheory.unitBoxcarKernel_apply]
    exact measurable_const.indicator measurableSet_Icc
  have hK_meas : Measurable K :=
    hbox.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).measurable
  have hK_int_one : ∫ ν : EuclideanSpace ℝ (Fin 1), K ν = 1 := by
    rw [integral_euclideanSpace_fin_one]
    exact (congrArg (integral volume) (funext fun t ↦ by
      have hof : (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by simp
      simp only [K, hof])).trans hK1.2.2
  have hK_int : Integrable K volume := MeasureTheory.integrable_of_integral_eq_one hK_int_one
  refine ⟨ProbabilityTheory.isMultivariateKernel_iff.mpr ⟨hK_meas, hK_int, hK_int_one⟩,
    ProbabilityTheory.isHigherOrderKernel_iff.mpr
      ⟨⟨hK_meas, hK_int, hK_int_one⟩, fun α h1 h2 ↦ by omega⟩,
    fun hord2 ↦ ?_⟩
  have hmom := (ProbabilityTheory.isHigherOrderKernel_iff.mp hord2).2 (Pi.single (0 : Fin 1) 1)
    (by simp [MultiIndex.degree_single]) (by simp [MultiIndex.degree_single])
  have hint_val :
      (∫ ν : EuclideanSpace ℝ (Fin 1), K ν * MultiIndex.monomial ν.ofLp (Pi.single 0 1)) =
        (1 / 2 : ℝ) := by
    rw [integral_euclideanSpace_fin_one]
    have hfun : (fun t : ℝ ↦ K (EuclideanSpace.single (0 : Fin 1) t) *
        MultiIndex.monomial (EuclideanSpace.single (0 : Fin 1) t).ofLp (Pi.single 0 1)) =
        (Set.Icc (0 : ℝ) 1).indicator (fun t : ℝ ↦ t) := funext fun t ↦ by
      have hof0 : (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by simp
      have hof : (EuclideanSpace.single (0 : Fin 1) t).ofLp 0 = t := by simp
      simp only [K, hof0, ProbabilityTheory.unitBoxcarKernel_apply]
      rw [MultiIndex.monomial_single, pow_one, hof]
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
    rw [hfun, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hzero := hmom.2; rw [hint_val] at hzero; norm_num at hzero

end Witnesses

end ProbabilityTheory

