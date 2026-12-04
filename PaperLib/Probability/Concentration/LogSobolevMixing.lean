module

public import PaperLib.Probability.LogSobolev.Gaussian
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.Density

/-!
# Cutoff Approximation, Density Limits, and Markov Kernel Mixing for Log-Sobolev Inequalities

This module establishes cutoff approximation, density-limit stability, and Markov kernel mixing
bounds for `MeasureTheory.Measure.LogSobolevInequality` on finite-dimensional real Borel spaces:

1. **Smooth positive bounded-gradient cutoff reduction**: `μ.LogSobolevInequality C` (`0 ≤ C`)
   reduces to `C^∞` functions uniformly bounded away from zero and above with bounded gradient.
2. **$L^1$ and Scheffé density-limit stability**: `LogSobolevInequality` is stable under $L^1(R)$
   (and hence `R`-a.e. probability) convergence of Radon–Nikodym densities along `η i → η₀`.
3. **Markov kernel LSI mixing on `WithLp 2 (E₁ × E₂)`**: combining Pythagorean `L²`-product
   gradient splitting, Haar-mollifier `C¹` extension, and the Markov kernel entropy chain rule
   yields `π.LogSobolevInequality (max (2 * C_μ) (2 * C_μ * C_0 ^ 2 + C_loc))`, instantiated for
   dominated `C¹` transition densities via Leibniz differentiation under the integral sign.
4. **Gaussian diffusion coupling sharpness**: for `X₀ ~ N(0, 1)` and
   `X₁ = e X₀ + √((e² - 1)/2) Z`, `expGaussianCoupling` satisfies the squared-`C_0` bound and
   refutes the unsquared constants `max 2 (2 e + (e - 1))` and `max 2 (2 e + (e² - 1)/2)`.

## Main declarations

- `PaperLib.Probability.LogSobolevInequality.of_contDiff_bdd_pos_norm_fderiv_le`,
  `PaperLib.Probability.logSobolevInequality_iff_contDiff_bdd_pos_norm_fderiv_le`.
- `PaperLib.Probability.nonneg_of_logSobolevInequality_of_isFiniteMeasure`,
  `PaperLib.Probability.LogSobolevInequality.of_tendsto_integral_abs_sub_withDensity`,
  `PaperLib.Probability.LogSobolevInequality.of_ae_tendsto_withDensity`.
- `PaperLib.Probability.norm_sq_strongDual_prod_eq_add`,
  `PaperLib.Probability.norm_fderiv_sq_prod_eq_add`.
- `PaperLib.Probability.LogSobolevInequality.entropy_sq_le_of_differentiable_bdd_norm_fderiv_le`,
  `PaperLib.Probability.entropy_eq_integral_entropy_add_entropy`,
  `PaperLib.Probability.LogSobolevInequality.of_markov_kernel_mixing`,
  `PaperLib.Probability.hasFDerivAt_integral_withDensity_of_dominated`,
  `PaperLib.Probability.LogSobolevInequality.of_markov_kernel_withDensity`.
- `PaperLib.Probability.expCouplingVar`, `PaperLib.Probability.expGaussianKernel`,
  `PaperLib.Probability.expGaussianCoupling`,
  `PaperLib.Probability.map_sndL_expGaussianCoupling`,
  `PaperLib.Probability.logSobolevInequality_expGaussianCoupling`,
  `PaperLib.Probability.logSobolevInequality_expGaussianCoupling_and_not_unsquared`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Probability

/-! ### Part 1: Smooth positive bounded-gradient reduction and $L^1$ density limit stability -/

section CutoffAndDensityLimit

private lemma integrable_of_cont_bdd {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

private lemma memLp_two_of_cont_bdd {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

private lemma entropy_sq_le_of_bdd_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {C M L : ℝ}
    (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hM : ∀ x, |f x| ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) :
    μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  exact hLSI.apply f hf
    (memLp_two_of_cont_bdd (hf.continuous_fderiv (by simp)).norm fun x ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hL x)
    (integrable_of_cont_bdd (hf.continuous.pow 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
    (integrable_of_cont_bdd (Real.continuous_mul_log.comp (hf.continuous.pow 2)) fun x ↦ by
      simpa [Real.norm_eq_abs] using hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)

private lemma tendsto_entropy_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} {f b₁ b₂ : α → ℝ} (hm : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb₁ : Integrable b₁ μ) (hb₂ : Integrable b₂ μ) (h1 : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b₁ x)
    (h2 : ∀ n, ∀ᵐ x ∂μ, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ μ.entropy (g n)) atTop (𝓝 (μ.entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ Real.continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ Real.continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (Real.continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

private lemma tendsto_entropy_sq_of_bdd {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : ℕ → α → ℝ} {f : α → ℝ}
    (hg : ∀ n, Continuous (g n)) {M : ℝ} (hM : ∀ n x, |g n x| ≤ M)
    (ht : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ μ.entropy (fun x ↦ g n x ^ 2)) atTop (𝓝 (μ.entropy (fun x ↦ f x ^ 2))) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  exact tendsto_entropy_of_dominated (fun n ↦ ((hg n).pow 2).aestronglyMeasurable)
    (integrable_const (M ^ 2)) (integrable_const K)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM n x) 2)
    (fun n ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _, by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n x) 2⟩)
    (.of_forall fun x ↦ (ht x).pow 2)

private lemma abs_mul_log_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.self_sub_one_le_mul_log ha],
        (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    linarith [mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)]

private lemma entropy_sq_le_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hpos_test : ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      (∃ m M L : ℝ, 0 < m ∧ (∀ x, m ≤ g x ∧ g x ≤ M) ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ L) →
      μ.entropy (fun x ↦ g x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.continuous
  obtain ⟨B, hB⟩ := (huc.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let g : ℕ → E → ℝ := fun n x ↦ √(u x ^ 2 + ε n ^ 2)
  have hrad_pos (n : ℕ) (x : E) : 0 < u x ^ 2 + ε n ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    ((hu.pow 2).add contDiff_const).sqrt fun x ↦ (hrad_pos n x).ne'
  have hsq_le (n : ℕ) (x : E) : u x ^ 2 + ε n ^ 2 ≤ A ^ 2 + 1 := by
    have hu2 : u x ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hA x) 2
    have hε1 : ε n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [pow_le_pow_left₀ (hε_pos n).le hε1 2]
  have hg_low (n : ℕ) (x : E) : ε n ≤ g n x :=
    (Real.sqrt_sq (hε_pos n).le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have hg_up (n : ℕ) (x : E) : g n x ≤ √(A ^ 2 + 1) := Real.sqrt_le_sqrt (hsq_le n x)
  have hg_fderiv_le (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ u x‖ := by
    have hrad_hd : HasFDerivAt (fun y ↦ u y ^ 2 + ε n ^ 2) ((2 * u x) • fderiv ℝ u x) x :=
      (((hu.differentiable (by simp) x).hasFDerivAt.pow 2).add_const (ε n ^ 2)).congr_fderiv
        (congrArg (· • _) (by simp [nsmul_eq_mul]))
    rw [(hrad_hd.sqrt (hrad_pos n x).ne').fderiv]
    simp only [smul_smul, norm_smul, Real.norm_eq_abs]
    have hden : 0 < 2 * √(u x ^ 2 + ε n ^ 2) := mul_pos two_pos (Real.sqrt_pos.mpr (hrad_pos n x))
    have hcoef : |1 / (2 * √(u x ^ 2 + ε n ^ 2)) * (2 * u x)| ≤ 1 := by
      rw [one_div_mul_eq_div, abs_div, abs_of_pos hden, abs_mul, abs_two, div_le_one hden]
      gcongr
      exact (Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (one_mul _)
  have hdu_int : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    integrable_of_cont_bdd ((hu.continuous_fderiv (by simp)).norm.pow 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ u x ^ 2 + ε n ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
    have hdg_int : Integrable (fun x ↦ ‖fderiv ℝ (g n) x‖ ^ 2) μ :=
      hdu_int.mono' (((hg_smooth n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hg_fderiv_le n x) 2)
    have h1 := hpos_test (g n) (hg_smooth n)
      ⟨ε n, √(A ^ 2 + 1), B, hε_pos n, fun x ↦ ⟨hg_low n x, hg_up n x⟩,
        fun x ↦ (hg_fderiv_le n x).trans (hB x)⟩
    simp_rw [show ∀ x, g n x ^ 2 = u x ^ 2 + ε n ^ 2 from
      fun x ↦ Real.sq_sqrt (hrad_pos n x).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (integral_mono hdg_int hdu_int fun x ↦
        pow_le_pow_left₀ (norm_nonneg _) (hg_fderiv_le n x) 2) (by linarith))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A ^ 2 + 1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  exact le_of_tendsto (tendsto_entropy_of_dominated
    (fun _ ↦ ((hu.continuous.pow 2).add continuous_const).aestronglyMeasurable)
    (integrable_const (A ^ 2 + 1)) (integrable_const K)
    (fun n ↦ .of_forall fun x ↦ by
      change ‖u x ^ 2 + ε n ^ 2‖ ≤ A ^ 2 + 1
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hsq_le n x)
    (fun n ↦ .of_forall fun x ↦ hK _ ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), hsq_le n x⟩)
    (.of_forall fun x ↦ by
      have ht0 : Tendsto (fun n : ℕ ↦ ε n ^ 2) atTop (𝓝 0) := by
        simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa using tendsto_const_nhds.add ht0)) (.of_forall hstep)

private lemma entropy_sq_le_of_bdd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hpos_test : ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      (∃ m M L : ℝ, 0 < m ∧ (∀ x, m ≤ g x ∧ g x ≤ M) ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ L) →
      μ.entropy (fun x ↦ g x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
    μ.entropy (fun x ↦ g x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχc : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  obtain ⟨D, hD⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχc.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hs_pos (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hs_le_one (n : ℕ) : s n ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let u : ℕ → E → ℝ := fun n x ↦ χ (s n • x) * g x
  have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (hχc.comp (contDiff_const_smul (s n))).mul hg
  have hu_cs (n : ℕ) : HasCompactSupport (u n) :=
    (χ.hasCompactSupport.comp_smul (hs_pos n).ne').mul_right
  have hu_bdd (n : ℕ) (x : E) : |u n x| ≤ M := by
    dsimp [u]; rw [abs_mul, abs_of_nonneg (χ.nonneg' _)]
    exact (mul_le_mul χ.le_one (hM x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hu_tend (x : E) : Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ ↦ s n • x) atTop (𝓝 (0 : E)) := by
      simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds (0 : E) zero_lt_one)] with n hn
    simp [u, χ.one_of_mem_closedBall hn]
  have hlim_ent := tendsto_entropy_sq_of_bdd (μ := μ) (fun n ↦ (hu_smooth n).continuous)
    hu_bdd hu_tend
  have hdu_le (n : ℕ) (x : E) :
      ‖fderiv ℝ (u n) x‖ ^ 2 ≤ 2 * (D * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := by
    let φn : E → ℝ := fun z ↦ χ (s n • z)
    have hφn_hd : HasFDerivAt φn (s n • fderiv ℝ (χ : E → ℝ) (s n • x)) x :=
      (((hχc.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (s n)))).congr_fderiv (by ext; simp)
    have hud := hφn_hd.mul (hg.differentiable (by simp) x).hasFDerivAt
    rw [show u n = φn * g from rfl, hud.fderiv]
    have ha : ‖φn x • fderiv ℝ g x‖ ≤ ‖fderiv ℝ g x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (χ.nonneg' _)]
      exact (mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)).trans_eq (one_mul _)
    have hb : ‖g x • (s n • fderiv ℝ (χ : E → ℝ) (s n • x))‖ ≤ D * M := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hs_pos n).le]
      exact (mul_le_mul (hM x)
        (mul_le_mul (hs_le_one n) (hD _) (norm_nonneg _) zero_le_one) (by positivity) hM0).trans_eq
        (by ring)
    have hsum : ‖φn x • fderiv ℝ g x + g x • (s n • fderiv ℝ (χ : E → ℝ) (s n • x))‖ ≤
        D * M + ‖fderiv ℝ g x‖ := by
      linarith [norm_add_le (φn x • fderiv ℝ g x) (g x • (s n • fderiv ℝ (χ : E → ℝ) (s n • x)))]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsum 2, sq_nonneg (D * M - ‖fderiv ℝ g x‖)]
  have hdu_tend (x : E) :
      Tendsto (fun n ↦ ‖fderiv ℝ (u n) x‖ ^ 2) atTop (𝓝 (‖fderiv ℝ g x‖ ^ 2)) := by
    refine Tendsto.pow (Tendsto.norm (tendsto_const_nhds.congr' ?_)) 2
    have ht : Tendsto (fun n : ℕ ↦ s n • x) atTop (𝓝 (0 : E)) := by
      simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) zero_lt_one)] with n hn
    have hev : u n =ᶠ[𝓝 x] g := by
      have hsc : Continuous fun z : E ↦ s n • z := continuous_const_smul (s n)
      filter_upwards [hsc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hn)] with z hz
      simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    exact hev.fderiv_eq.symm
  have hlim_en : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ 2 * (D * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2)
      (fun n ↦ (((hu_smooth n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
      ((integrable_const _).add (hdg.integrable_sq.const_mul 2))
      (fun n ↦ .of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdu_le n x)
      (.of_forall hdu_tend)
  exact le_of_tendsto_of_tendsto' hlim_ent (hlim_en.const_mul (2 * C))
    fun n ↦ entropy_sq_le_of_hasCompactSupport hC hpos_test (hu_smooth n) (hu_cs n)

/-- **Smooth bounded-gradient positive test-function reduction for `LogSobolevInequality`**:
on any finite-dimensional real Borel normed space `E`, a probability measure `μ` satisfies
`μ.LogSobolevInequality C` (`0 ≤ C`) as soon as the logarithmic Sobolev inequality holds for
smooth functions `f : E → ℝ` that are uniformly bounded away from zero and above and have uniformly
bounded Fréchet derivative. -/
theorem LogSobolevInequality.of_contDiff_bdd_pos_norm_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 ≤ C)
    (hpos_test : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∃ m M L : ℝ, 0 < m ∧ (∀ x, m ≤ f x ∧ f x ≤ M) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ L) →
      μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) :
    μ.LogSobolevInequality C := by
  rw [Measure.LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  let g : ℕ → E → ℝ := fun n x ↦ ((n : ℝ) + 1) * Real.arctan (f x / ((n : ℝ) + 1))
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (hf.div_const _))
  have hg_bdd (n : ℕ) (x : E) : |g n x| ≤ ((n : ℝ) + 1) * (Real.pi / 2) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) hn.le
  have hg_abs_le (n : ℕ) (x : E) : |g n x| ≤ |f x| := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs hn.le).trans_eq
      (by rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne'])
  have hg_deriv_le (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfd : HasFDerivAt (fun y ↦ f y / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹ • fderiv ℝ f x) x := by
      simp_rw [div_eq_mul_inv]
      exact ((hf.differentiable (by simp) x).hasFDerivAt.mul_const ((n : ℝ) + 1)⁻¹).congr_fderiv
        (by ext; simp)
    have hsd := ((Real.hasDerivAt_arctan' _).comp_hasFDerivAt x hfd).const_mul ((n : ℝ) + 1)
    rw [show g n = fun y ↦ ((n : ℝ) + 1) * (Real.arctan ∘ fun z ↦ f z / ((n : ℝ) + 1)) y from rfl,
      hsd.fderiv]
    simp only [smul_smul, norm_smul, Real.norm_eq_abs]
    have hcancel : ((n : ℝ) + 1) * ((1 + (f x / ((n : ℝ) + 1)) ^ 2)⁻¹ * ((n : ℝ) + 1)⁻¹) =
        (1 + (f x / ((n : ℝ) + 1)) ^ 2)⁻¹ := by field_simp [hn.ne']
    rw [hcancel, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have hgn_tend (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    by_cases hfx : f x = 0
    · simp [g, hfx]
    · have hslope : Tendsto (fun t : ℝ ↦ Real.arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
        have h0 : Tendsto (slope Real.arctan 0) (𝓝[≠] 0) (𝓝 1) := by
          simpa using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)
        exact h0.congr fun t ↦ by simp [slope_def_field]
      have harg : Tendsto (fun n : ℕ ↦ f x / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa [div_eq_mul_inv] using
              tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
            .of_forall fun n ↦ div_ne_zero hfx (by positivity)⟩
      have hmul : Tendsto (fun n : ℕ ↦ f x *
          (Real.arctan (f x / ((n : ℝ) + 1)) / (f x / ((n : ℝ) + 1)))) atTop (𝓝 (f x)) := by
        simpa using (hslope.comp harg).const_mul (f x)
      exact hmul.congr fun n ↦ by
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        dsimp [g]; field_simp [hfx, hn]
  have hstep (n : ℕ) : μ.entropy (fun x ↦ g n x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    have hdg_n : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 μ :=
      hdf.mono' ((hg_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable
        (.of_forall fun x ↦ by
          simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hg_deriv_le n x)
    exact (entropy_sq_le_of_bdd hC hpos_test (hg_smooth n) (hg_bdd n) hdg_n).trans
      (mul_le_mul_of_nonneg_left
        (integral_mono hdg_n.integrable_sq hdf.integrable_sq fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hg_deriv_le n x) 2) (by linarith))
  refine le_of_tendsto (tendsto_entropy_of_dominated (g := fun n x ↦ g n x ^ 2)
    (fun n ↦ ((hg_smooth n).continuous.pow 2).aestronglyMeasurable)
    hf2 (hf2log.abs.add (integrable_const 1))
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g n x), ← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mul_log_le_of_le (sq_nonneg (g n x)) (by
        rw [← sq_abs (g n x), ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2))
    (.of_forall fun x ↦ (hgn_tend x).pow 2)) (.of_forall hstep)

/-- **Equivalence between `LogSobolevInequality` and the bounded-positive bounded-gradient smooth
test-function inequality**: on any finite-dimensional real Borel normed space `E`, for `0 ≤ C` and a
probability measure `μ`, `μ.LogSobolevInequality C` holds if and only if
`μ.entropy (f²) ≤ 2 C ∫ ‖Df‖² dμ` holds for all `f ∈ C^∞(E, ℝ)` uniformly bounded away from zero and
above with uniformly bounded Fréchet derivative. -/
theorem logSobolevInequality_iff_contDiff_bdd_pos_norm_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 ≤ C) :
    μ.LogSobolevInequality C ↔
      ∀ f : E → ℝ, ContDiff ℝ ∞ f →
        (∃ m M L : ℝ, 0 < m ∧ (∀ x, m ≤ f x ∧ f x ≤ M) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ L) →
        μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ :=
  ⟨fun hLSI _ hf ⟨_, M, L, hm, hfmM, hfL⟩ ↦ entropy_sq_le_of_bdd_smooth hLSI hf
    (fun x ↦ by rw [abs_of_pos (hm.trans_le (hfmM x).1)]; exact (hfmM x).2) hfL,
    LogSobolevInequality.of_contDiff_bdd_pos_norm_fderiv_le hC⟩

private lemma tendsto_integral_withDensity_of_tendsto_l1 {α : Type*} [MeasurableSpace α]
    {R : Measure α} {ι : Type*} {l : Filter ι} {p : ι → α → ℝ} {p₀ : α → ℝ}
    (hp : ∀ i, Integrable (p i) R) (hp₀ : Integrable p₀ R)
    (hp_nn : ∀ i, 0 ≤ᵐ[R] p i) (hp₀_nn : 0 ≤ᵐ[R] p₀)
    (hl1 : Tendsto (fun i ↦ ∫ z, |p i z - p₀ z| ∂R) l (𝓝 0))
    {φ : α → ℝ} (hφm : AEStronglyMeasurable φ R) {B : ℝ} (hφB : ∀ z, |φ z| ≤ B) :
    Tendsto (fun i ↦ ∫ z, φ z ∂(R.withDensity fun z ↦ ENNReal.ofReal (p i z))) l
      (𝓝 (∫ z, φ z ∂(R.withDensity fun z ↦ ENNReal.ofReal (p₀ z)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hφb : ∀ᵐ z ∂R, ‖φ z‖ ≤ B := .of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hφB z
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa [mul_zero] using hl1.mul_const B)
  rw [TauCeti.Probability.integral_withDensity_ofReal (hp i).aemeasurable (hp_nn i),
    TauCeti.Probability.integral_withDensity_ofReal hp₀.aemeasurable hp₀_nn]
  simp only [smul_eq_mul]
  rw [← integral_sub ((hp i).mul_bdd hφm hφb) (hp₀.mul_bdd hφm hφb), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) (((hp i).sub hp₀).norm.mul_const B) (.of_forall fun z ↦ ?_))
  dsimp only
  rw [← sub_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hφB z) (abs_nonneg _)

/-- Any nonzero finite measure satisfying `LogSobolevInequality` on a nontrivial Borel normed space
has `0 ≤ C`, witnessed by summing the logarithmic Sobolev inequalities for `sin ((k + 1) * L z)`
and `cos ((k + 1) * L z)` (`‖L‖ = 1`). -/
theorem nonneg_of_logSobolevInequality_of_isFiniteMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {ν : Measure E} [IsFiniteMeasure ν] (hν : ν ≠ 0) {C : ℝ}
    (hLSI : ν.LogSobolevInequality C) : 0 ≤ C := by
  by_contra hC_neg
  push Not at hC_neg
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨L, hL_norm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  set M := (ν Set.univ).toReal
  have hν_pos : 0 < M := ENNReal.toReal_pos (by simpa using hν) (measure_ne_top ν Set.univ)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  set B : ℝ := K * M + M * |Real.log M| + 1
  have htrig_bound {θ θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ1 : ∀ t, |θ t| ≤ 1)
      (hθ'1 : ∀ t, |θ' t| ≤ 1) (hdθ : ∀ t, HasDerivAt θ (θ' t) t)
      {a : ℝ} (ha : 0 < a) :
      (∀ z, ‖fderiv ℝ (fun w ↦ θ (a * L w)) z‖ = a * |θ' (a * L z)|) ∧
        Integrable (fun z ↦ ‖fderiv ℝ (fun w ↦ θ (a * L w)) z‖ ^ 2) ν ∧
        -B ≤ 2 * C * ∫ z, ‖fderiv ℝ (fun w ↦ θ (a * L w)) z‖ ^ 2 ∂ν := by
    let f : E → ℝ := fun w ↦ θ (a * L w)
    have hf_sm : ContDiff ℝ ∞ f := hθ.comp (contDiff_const.mul L.contDiff)
    have hfd (z : E) : ‖fderiv ℝ f z‖ = a * |θ' (a * L z)| := by
      have hd := (hdθ (a * L z)).comp_hasFDerivAt z (L.hasFDerivAt.const_mul a)
      rw [show f = θ ∘ fun w ↦ a * L w from rfl, hd.fderiv, smul_smul, norm_smul, hL_norm,
        mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos ha, mul_comm]
    have hf2_le (z : E) : f z ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hθ1 _) 2).trans_eq (one_pow 2)
    have hfd_le (z : E) : ‖fderiv ℝ f z‖ ≤ a := by
      rw [hfd z]; exact (mul_le_mul_of_nonneg_left (hθ'1 _) ha.le).trans_eq (mul_one a)
    have hent_low : -B ≤ ν.entropy (fun z ↦ f z ^ 2) := by
      rw [Measure.entropy_def]
      have hi_low : -(K * M) ≤ ∫ z, f z ^ 2 * Real.log (f z ^ 2) ∂ν := by
        have hnorm : ‖∫ z, f z ^ 2 * Real.log (f z ^ 2) ∂ν‖ ≤ K * M :=
          (norm_integral_le_of_norm_le_const (C := K)
            (.of_forall fun z ↦ hK _ ⟨sq_nonneg _, hf2_le z⟩)).trans_eq
            (by rw [Measure.real, mul_comm])
        linarith [neg_abs_le (∫ z, f z ^ 2 * Real.log (f z ^ 2) ∂ν),
          Real.norm_eq_abs (∫ z, f z ^ 2 * Real.log (f z ^ 2) ∂ν)]
      set I := ∫ z, f z ^ 2 ∂ν
      have hIM : I ≤ M := by
        simpa [I, Measure.real, M] using integral_mono
          (integrable_of_cont_bdd (hf_sm.continuous.pow 2) fun z ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]; exact hf2_le z)
          (integrable_const 1) hf2_le
      have hIlog : I * Real.log I ≤ M * |Real.log M| + 1 :=
        (le_abs_self _).trans ((abs_mul_log_le_of_le (integral_nonneg fun _ ↦ sq_nonneg _)
          hIM).trans_eq (by rw [abs_mul, abs_of_pos hν_pos]))
      dsimp [B]; linarith
    exact ⟨hfd, (memLp_two_of_cont_bdd (hf_sm.continuous_fderiv (by simp)).norm fun z ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]; exact hfd_le z).integrable_sq,
      hent_low.trans (entropy_sq_le_of_bdd_smooth hLSI hf_sm (fun z ↦ hθ1 _) hfd_le)⟩
  have hstep (k : ℕ) : (k + 1 : ℝ) ^ 2 * ((-2 * C) * M) ≤ 2 * B := by
    let a : ℝ := (k : ℝ) + 1
    have ha : 0 < a := by dsimp [a]; positivity
    obtain ⟨hsd, hs_int, hs_le⟩ := htrig_bound Real.contDiff_sin Real.abs_sin_le_one
      Real.abs_cos_le_one Real.hasDerivAt_sin ha
    obtain ⟨hcd, hc_int, hc_le⟩ := htrig_bound Real.contDiff_cos Real.abs_cos_le_one
      (fun t ↦ by simpa using Real.abs_sin_le_one t) (fun t ↦ Real.hasDerivAt_cos t) ha
    have hsum : (∫ z, ‖fderiv ℝ (fun w ↦ Real.sin (a * L w)) z‖ ^ 2 ∂ν) +
        ∫ z, ‖fderiv ℝ (fun w ↦ Real.cos (a * L w)) z‖ ^ 2 ∂ν = a ^ 2 * M := by
      rw [← integral_add hs_int hc_int]
      have hpt (z : E) : ‖fderiv ℝ (fun w ↦ Real.sin (a * L w)) z‖ ^ 2 +
          ‖fderiv ℝ (fun w ↦ Real.cos (a * L w)) z‖ ^ 2 = a ^ 2 := by
        rw [hsd z, hcd z, abs_neg, mul_pow, mul_pow, sq_abs, sq_abs, ← mul_add,
          Real.cos_sq_add_sin_sq, mul_one]
      simp_rw [hpt]; simp [Measure.real, M, mul_comm]
    dsimp [a] at hsum; nlinarith
  have hpos_coeff : 0 < (-2 * C) * M := mul_pos (by linarith) hν_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / ((-2 * C) * M))
  have hk_ge : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt := ((div_lt_iff₀ hpos_coeff).mp hk).trans_le
    (mul_le_mul_of_nonneg_right hk_ge hpos_coeff.le)
  linarith [hstep k]

/-- **$L^1$ / total-variation density limit stability for `LogSobolevInequality`**:
let `E` be a finite-dimensional real Borel normed space, `R` a reference measure on `E`, and
`π i = R.withDensity (ofReal ∘ p i)` a family of measures along a nontrivial filter `l` with
`R`-almost-everywhere nonnegative `R`-integrable densities `p i` converging in `L¹(R)` to an
`R`-almost-everywhere nonnegative `R`-integrable density `p₀` presenting a probability measure
`π₀ = R.withDensity (ofReal ∘ p₀)`. If `(π i).LogSobolevInequality (η i)` eventually along `l` and
`Tendsto η l (𝓝 η₀)`, then `π₀.LogSobolevInequality η₀`. -/
theorem LogSobolevInequality.of_tendsto_integral_abs_sub_withDensity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Measure E}
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : ι → E → ℝ} {p₀ : E → ℝ} {π : ι → Measure E} {π₀ : Measure E} [IsProbabilityMeasure π₀]
    {η : ι → ℝ} {η₀ : ℝ}
    (hp : ∀ i, Integrable (p i) R) (hp₀ : Integrable p₀ R)
    (hp_nn : ∀ i, 0 ≤ᵐ[R] p i) (hp₀_nn : 0 ≤ᵐ[R] p₀)
    (hπ : ∀ i, π i = R.withDensity fun z ↦ ENNReal.ofReal (p i z))
    (hπ₀ : π₀ = R.withDensity fun z ↦ ENNReal.ofReal (p₀ z))
    (hl1 : Tendsto (fun i ↦ ∫ z, |p i z - p₀ z| ∂R) l (𝓝 0))
    (hLSI : ∀ᶠ i in l, (π i).LogSobolevInequality (η i))
    (hη : Tendsto η l (𝓝 η₀)) :
    π₀.LogSobolevInequality η₀ := by
  by_cases hsub : Subsingleton E
  · exact Measure.logSobolevInequality_of_subsingleton π₀ η₀
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hπ_fin (i : ι) : IsFiniteMeasure (π i) := ⟨by
    rw [hπ i, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hp i) (hp_nn i)]
    exact ENNReal.ofReal_lt_top⟩
  have hlim_obs {φ : E → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ z, |φ z| ≤ B) :
      Tendsto (fun i ↦ ∫ z, φ z ∂π i) l (𝓝 (∫ z, φ z ∂π₀)) := by
    simpa only [← hπ, ← hπ₀] using tendsto_integral_withDensity_of_tendsto_l1 hp hp₀ hp_nn hp₀_nn
      hl1 hφ.aestronglyMeasurable hB
  have hmass_lim : Tendsto (fun i ↦ (π i Set.univ).toReal) l (𝓝 1) := by
    simpa [Measure.real] using
      hlim_obs (φ := fun _ : E ↦ (1 : ℝ)) continuous_const (B := 1) (fun _ ↦ by norm_num)
  have hη₀ : 0 ≤ η₀ := by
    refine ge_of_tendsto hη ?_
    filter_upwards [hLSI, hmass_lim.eventually (lt_mem_nhds zero_lt_one)] with i hi hmi
    exact nonneg_of_logSobolevInequality_of_isFiniteMeasure (fun h0 ↦ by simp [h0] at hmi) hi
  refine LogSobolevInequality.of_contDiff_bdd_pos_norm_fderiv_le hη₀
    fun f hf ⟨m, M, L, hm, hfmM, hfL⟩ ↦ ?_
  have hf_abs (z : E) : |f z| ≤ M := by rw [abs_of_pos (hm.trans_le (hfmM z).1)]; exact (hfmM z).2
  have hf2_bdd (z : E) : |f z ^ 2| ≤ M ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_abs z) 2
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have ht_ent : Tendsto (fun i ↦ (π i).entropy (fun z ↦ f z ^ 2)) l
      (𝓝 (π₀.entropy (fun z ↦ f z ^ 2))) := by
    simp_rw [Measure.entropy_def]
    exact (hlim_obs (Real.continuous_mul_log.comp (hf.continuous.pow 2)) fun z ↦ by
      simpa [Real.norm_eq_abs] using hK _ ⟨sq_nonneg _, by simpa using hf2_bdd z⟩).sub
      (Real.continuous_mul_log.continuousAt.tendsto.comp (hlim_obs (hf.continuous.pow 2) hf2_bdd))
  have ht_rhs : Tendsto (fun i ↦ 2 * η i * ∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂π i) l
      (𝓝 (2 * η₀ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂π₀)) :=
    (hη.const_mul 2).mul (hlim_obs ((hf.continuous_fderiv (by simp)).norm.pow 2) fun z ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hfL z) 2)
  exact le_of_tendsto_of_tendsto ht_ent ht_rhs
    (hLSI.mono fun i hi ↦ entropy_sq_le_of_bdd_smooth hi hf hf_abs hfL)

/-- **Scheffé almost-everywhere density limit stability for `LogSobolevInequality`**:
if probability measures `π n = R.withDensity (ofReal ∘ p n)` have `R`-almost-everywhere nonnegative
densities `p n` converging `R`-almost-everywhere to the density `p₀` of a probability measure
`π₀ = R.withDensity (ofReal ∘ p₀)`, and `(π n).LogSobolevInequality (η n)` with `η n → η₀`, then
`π₀.LogSobolevInequality η₀`. -/
theorem LogSobolevInequality.of_ae_tendsto_withDensity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Measure E}
    {p : ℕ → E → ℝ} {p₀ : E → ℝ} {π : ℕ → Measure E} [∀ n, IsProbabilityMeasure (π n)]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] {η : ℕ → ℝ} {η₀ : ℝ}
    (hp : ∀ n, AEMeasurable (p n) R) (hp₀ : AEMeasurable p₀ R)
    (hp_nn : ∀ n, 0 ≤ᵐ[R] p n) (hp₀_nn : 0 ≤ᵐ[R] p₀)
    (hπ : ∀ n, π n = R.withDensity fun z ↦ ENNReal.ofReal (p n z))
    (hπ₀ : π₀ = R.withDensity fun z ↦ ENNReal.ofReal (p₀ z))
    (hlim : ∀ᵐ z ∂R, Tendsto (fun n ↦ p n z) atTop (𝓝 (p₀ z)))
    (hLSI : ∀ᶠ n in atTop, (π n).LogSobolevInequality (η n))
    (hη : Tendsto η atTop (𝓝 η₀)) :
    π₀.LogSobolevInequality η₀ := by
  have hp_int (n : ℕ) : Integrable (p n) R :=
    TauCeti.Probability.integrable_of_eq_withDensity (hπ n) (hp n) (hp_nn n)
  have hp₀_int : Integrable p₀ R :=
    TauCeti.Probability.integrable_of_eq_withDensity hπ₀ hp₀ hp₀_nn
  have hmass {q : E → ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
      (hν : ν = R.withDensity fun z ↦ ENNReal.ofReal (q z))
      (hq_int : Integrable q R) (hq_nn : 0 ≤ᵐ[R] q) : ∫ z, q z ∂R = 1 := by
    have h1 : ν.real Set.univ = ∫ z in Set.univ, q z ∂R := by
      rw [hν]
      exact TauCeti.Probability.measureReal_withDensity_ofReal
        ((ae_restrict_iff' MeasurableSet.univ).mpr (hq_nn.mono fun _ h _ ↦ h))
        MeasurableSet.univ hq_int.aemeasurable.restrict
    simpa [probReal_univ] using h1.symm
  have hl1 : Tendsto (fun n ↦ ∫ z, |p n z - p₀ z| ∂R) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      tendsto_integral_norm_sub_of_tendsto_integral hp_int hp₀_int hp_nn hlim
        (by simp_rw [fun n ↦ hmass (hπ n) (hp_int n) (hp_nn n), hmass hπ₀ hp₀_int hp₀_nn]
            exact tendsto_const_nhds)
  exact LogSobolevInequality.of_tendsto_integral_abs_sub_withDensity hp_int hp₀_int hp_nn hp₀_nn
    hπ hπ₀ hl1 hLSI hη

end CutoffAndDensityLimit

/-! ### Part 2: Pythagorean gradient identity on `WithLp 2` products and Markov kernel mixing -/

section PythagorasProd

open scoped RealInnerProductSpace

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- **Pythagorean dual-norm identity on `WithLp 2 (E₁ × E₂)`**: for any continuous linear
functional `L : StrongDual ℝ (WithLp 2 (E₁ × E₂))`, its squared operator norm decomposes as the sum
of the squared norms of its coordinate restrictions along `v₁ ↦ toLp 2 (v₁, 0)` and
`v₂ ↦ toLp 2 (0, v₂)`. -/
theorem norm_sq_strongDual_prod_eq_add (L : StrongDual ℝ (WithLp 2 (E₁ × E₂))) :
    ‖L‖ ^ 2 =
      ‖L.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ E₁ E₂))‖ ^ 2 +
        ‖L.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ E₁ E₂))‖ ^ 2 := by
  let w : WithLp 2 (E₁ × E₂) := (InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))).symm L
  have hLw : ‖L‖ = ‖w‖ := ((InnerProductSpace.toDual ℝ (WithLp 2 (E₁ × E₂))).symm.norm_map L).symm
  have hfst : L.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E₁ E₂)) = InnerProductSpace.toDual ℝ E₁ w.fst := by
    ext v₁
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.inl_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := WithLp 2 (E₁ × E₂))
      (x := WithLp.toLp 2 (v₁, 0)) (y := L)]
    change ⟪w.fst, v₁⟫ + ⟪w.snd, (0 : E₂)⟫ = ⟪w.fst, v₁⟫; simp
  have hsnd : L.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E₁ E₂)) = InnerProductSpace.toDual ℝ E₂ w.snd := by
    ext v₂
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.inr_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := WithLp 2 (E₁ × E₂))
      (x := WithLp.toLp 2 (0, v₂)) (y := L)]
    change ⟪w.fst, (0 : E₁)⟫ + ⟪w.snd, v₂⟫ = ⟪w.snd, v₂⟫; simp
  rw [hLw, WithLp.prod_norm_sq_eq_of_L2 w, hfst, hsnd, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

/-- **Pythagorean gradient norm identity on `WithLp 2 (E₁ × E₂)`**: at any point `(x, y)` where
`f : WithLp 2 (E₁ × E₂) → ℝ` is Fréchet differentiable, its squared gradient norm splits into the
sum of the squared slice derivative norms along `E₁` and `E₂`. -/
theorem norm_fderiv_sq_prod_eq_add {f : WithLp 2 (E₁ × E₂) → ℝ} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y))) :
    ‖fderiv ℝ f (WithLp.toLp 2 (x, y))‖ ^ 2 =
      ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x‖ ^ 2 +
        ‖fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y‖ ^ 2 := by
  have hx : HasFDerivAt (fun x' : E₁ ↦ WithLp.toLp 2 (x', y))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)) x :=
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt).comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).congr_fderiv (by ext; simp)
  have hy : HasFDerivAt (fun y' : E₂ ↦ WithLp.toLp 2 (x, y'))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) y :=
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt).comp y
      ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).congr_fderiv (by ext; simp)
  rw [show fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x = _ from by
      simpa [Function.comp_def] using (hf.hasFDerivAt.comp x hx).fderiv,
    show fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y = _ from by
      simpa [Function.comp_def] using (hf.hasFDerivAt.comp y hy).fderiv]
  exact norm_sq_strongDual_prod_eq_add (fderiv ℝ f (WithLp.toLp 2 (x, y)))

end PythagorasProd

section KernelMixing

open scoped Convolution

/-- **Bounded differentiable test-function extension for `LogSobolevInequality`**:
if a finite measure `μ` on a finite-dimensional real Borel normed space `E` satisfies
`μ.LogSobolevInequality C` (`0 ≤ C`), `G : E → ℝ` is bounded and Fréchet differentiable everywhere,
and `ψ : E → ℝ` is continuous and bounded with `‖fderiv ℝ G x‖ ≤ ψ x` for all `x`, then
`μ.entropy (fun x ↦ G x ^ 2) ≤ 2 * C * ∫ x, ψ x ^ 2 ∂μ`. -/
theorem LogSobolevInequality.entropy_sq_le_of_differentiable_bdd_norm_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {C M L : ℝ} {G ψ : E → ℝ} (hLSI : μ.LogSobolevInequality C) (hC : 0 ≤ C)
    (hG : Differentiable ℝ G) (hGM : ∀ x, |G x| ≤ M)
    (hψ_cont : Continuous ψ) (hψ_bdd : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ L)
    (hdG : ∀ x, ‖fderiv ℝ G x‖ ≤ ψ x) :
    μ.entropy (fun x ↦ G x ^ 2) ≤ 2 * C * ∫ x, ψ x ^ 2 ∂μ := by
  let mHaar : Measure E := Measure.addHaar
  have : mHaar.IsAddHaarMeasure := inferInstance
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)⟩
  have hρ_tendsto : Tendsto (fun n : ℕ ↦ (ρ n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Lmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let Gn : ℕ → E → ℝ := fun n ↦ (ρ n).normed mHaar ⋆[Lmul, mHaar] G
  let ψn : ℕ → E → ℝ := fun n ↦ (ρ n).normed mHaar ⋆[Lmul, mHaar] ψ
  have hGn_smooth (n : ℕ) : ContDiff ℝ ∞ (Gn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left Lmul (ρ n).contDiff_normed
      hG.continuous.locallyIntegrable
  have hψn_cont (n : ℕ) : Continuous (ψn n) :=
    ((ρ n).hasCompactSupport_normed.contDiff_convolution_left (n := (⊤ : ℕ∞)) Lmul
      (ρ n).contDiff_normed hψ_cont.locallyIntegrable).continuous
  have hconv_Icc {u : E → ℝ} (hu : Continuous u) {a b : ℝ} (hab : ∀ y, a ≤ u y ∧ u y ≤ b)
      (n : ℕ) (x : E) : a ≤ ((ρ n).normed mHaar ⋆[Lmul, mHaar] u) x ∧
        ((ρ n).normed mHaar ⋆[Lmul, mHaar] u) x ≤ b := by
    have hex : ConvolutionExists ((ρ n).normed mHaar) u Lmul mHaar :=
      (ρ n).hasCompactSupport_normed.convolutionExists_left_of_continuous_right
        Lmul ((ρ n).integrable_normed (μ := mHaar)).locallyIntegrable hu
    exact ⟨le_convolution_lsmul_of_forall_le (ρ n).support_normed_eq.subset (ρ n).nonneg_normed
        (ρ n).integral_normed (hex x) fun y _ ↦ (hab y).1,
      convolution_lsmul_le_of_forall_le (ρ n).support_normed_eq.subset (ρ n).nonneg_normed
        (ρ n).integral_normed (hex x) fun y _ ↦ (hab y).2⟩
  have hGn_bdd (n : ℕ) (x : E) : |Gn n x| ≤ M :=
    abs_le.mpr (hconv_Icc hG.continuous (fun y ↦ abs_le.mp (hGM y)) n x)
  have hψn_mem (n : ℕ) (x : E) : 0 ≤ ψn n x ∧ ψn n x ≤ L := hconv_Icc hψ_cont hψ_bdd n x
  have hdGn_le (n : ℕ) (x : E) : ‖fderiv ℝ (Gn n) x‖ ≤ ψn n x := by
    let F : E → E → ℝ := fun z w ↦ (ρ n).normed mHaar w * G (z - w)
    let F' : E → E → E →L[ℝ] ℝ := fun z w ↦ (ρ n).normed mHaar w • fderiv ℝ G (z - w)
    have hρ_cont : Continuous ((ρ n).normed mHaar) := (ρ n).continuous_normed
    have hmeas_F (z : E) : AEStronglyMeasurable (F z) mHaar :=
      (hρ_cont.mul (hG.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hd_int : HasFDerivAt (Gn n) (∫ w, F' x w ∂mHaar) x := by
      rw [show Gn n = fun z ↦ ∫ w, F z w ∂mHaar from funext fun z ↦ by
        simp [Gn, F, Lmul, MeasureTheory.convolution_def]]
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
        (.of_forall hmeas_F)
        ((((ρ n).integrable_normed (μ := mHaar)).mul_const M).mono' (hmeas_F x)
          (.of_forall fun w ↦ by
            simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg ((ρ n).nonneg_normed w)]
            exact mul_le_mul_of_nonneg_left (hGM (x - w)) ((ρ n).nonneg_normed w)))
        (hρ_cont.aestronglyMeasurable.smul
          ((measurable_fderiv ℝ G).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (.of_forall fun w z _ ↦ by
          simp only [F', norm_smul, Real.norm_of_nonneg ((ρ n).nonneg_normed w)]
          exact mul_le_mul_of_nonneg_left ((hdG (z - w)).trans (hψ_bdd (z - w)).2)
            ((ρ n).nonneg_normed w))
        (((ρ n).integrable_normed (μ := mHaar)).mul_const L)
        (.of_forall fun w z _ ↦ by
          have hg : HasFDerivAt (fun z' ↦ G (z' - w)) (fderiv ℝ G (z - w)) z := by
            simpa [Function.comp_def] using
              (hG (z - w)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const w)
          exact hg.const_mul ((ρ n).normed mHaar w))
    rw [hd_int.fderiv]
    have hψ_int : Integrable (fun w ↦ (ρ n).normed mHaar w * ψ (x - w)) mHaar :=
      (((ρ n).integrable_normed (μ := mHaar)).mul_const L).mono'
        ((hρ_cont.mul (hψ_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg ((ρ n).nonneg_normed w) (hψ_bdd (x - w)).1)]
          exact mul_le_mul_of_nonneg_left (hψ_bdd (x - w)).2 ((ρ n).nonneg_normed w))
    refine (norm_integral_le_of_norm_le hψ_int (.of_forall fun w ↦ ?_)).trans_eq
      (by simp [ψn, Lmul, MeasureTheory.convolution_def])
    simp only [F', norm_smul, Real.norm_of_nonneg ((ρ n).nonneg_normed w)]
    exact mul_le_mul_of_nonneg_left (hdG (x - w)) ((ρ n).nonneg_normed w)
  have hstep (n : ℕ) : μ.entropy (fun x ↦ Gn n x ^ 2) ≤ 2 * C * ∫ x, ψn n x ^ 2 ∂μ := by
    have hdf := memLp_two_of_cont_bdd (μ := μ) ((hGn_smooth n).continuous_fderiv (by simp)).norm
      fun x ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact (hdGn_le n x).trans (hψn_mem n x).2
    have hψn_int := integrable_of_cont_bdd (μ := μ) ((hψn_cont n).pow 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hψn_mem n x).1 (hψn_mem n x).2 2
    exact (entropy_sq_le_of_bdd_smooth hLSI (hGn_smooth n) (hGn_bdd n)
      fun x ↦ (hdGn_le n x).trans (hψn_mem n x).2).trans
      (mul_le_mul_of_nonneg_left
        (integral_mono hdf.integrable_sq hψn_int fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hdGn_le n x) 2) (by linarith))
  have hent_lim := tendsto_entropy_sq_of_bdd (μ := μ) (fun n ↦ (hGn_smooth n).continuous) hGn_bdd
    fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous hρ_tendsto hG.continuous x
  have hrhs_lim : Tendsto (fun n ↦ 2 * C * ∫ x, ψn n x ^ 2 ∂μ) atTop
      (𝓝 (2 * C * ∫ x, ψ x ^ 2 ∂μ)) :=
    (tendsto_integral_of_dominated_convergence (fun _ ↦ L ^ 2)
      (fun n ↦ ((hψn_cont n).pow 2).aestronglyMeasurable) (integrable_const (L ^ 2))
      (fun n ↦ .of_forall fun x ↦ by
        change ‖ψn n x ^ 2‖ ≤ L ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hψn_mem n x).1 (hψn_mem n x).2 2)
      (.of_forall fun x ↦
        (ContDiffBump.convolution_tendsto_right_of_continuous hρ_tendsto hψ_cont x).pow 2)
      ).const_mul (2 * C)
  exact le_of_tendsto_of_tendsto hent_lim hrhs_lim (.of_forall hstep)

/-- **Markov kernel functional entropy decomposition**: if `π` disintegrates along `μ` and `K`
via `φ : X → Y → Z` on `g` and `g * log g`, then `π.entropy g` equals the `μ`-averaged fiber
entropy `(∫ x, (K x).entropy (fun y ↦ g (φ x y)) ∂μ)` plus the base entropy
`μ.entropy (fun x ↦ ∫ y, g (φ x y) ∂(K x))`. -/
theorem entropy_eq_integral_entropy_add_entropy {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {K : X → Measure Y} {π : Measure Z} {φ : X → Y → Z} {g : Z → ℝ}
    (hg_dis : ∫ z, g z ∂π = ∫ x, (∫ y, g (φ x y) ∂K x) ∂μ)
    (hglog_dis : ∫ z, g z * Real.log (g z) ∂π =
      ∫ x, (∫ y, g (φ x y) * Real.log (g (φ x y)) ∂K x) ∂μ)
    (hint₁ : Integrable (fun x ↦ ∫ y, g (φ x y) * Real.log (g (φ x y)) ∂K x) μ)
    (hint₂ : Integrable (fun x ↦ (∫ y, g (φ x y) ∂K x) * Real.log (∫ y, g (φ x y) ∂K x)) μ) :
    π.entropy g = (∫ x, (K x).entropy (fun y ↦ g (φ x y)) ∂μ) +
      μ.entropy (fun x ↦ ∫ y, g (φ x y) ∂K x) := by
  simp_rw [Measure.entropy_def]
  rw [hg_dis, hglog_dis, integral_sub hint₁ hint₂]
  ring

/-- **General Markov kernel logarithmic Sobolev mixing theorem**:
let `E₁` and `E₂` be finite-dimensional real Borel inner product spaces, `μ : Measure E₁` a
probability measure satisfying `μ.LogSobolevInequality C_μ`, `K : E₁ → Measure E₂` a family of
probability measures satisfying `(K x).LogSobolevInequality C_loc` for all `x`, and
`π : Measure (WithLp 2 (E₁ × E₂))` a joint measure disintegrating against `μ` and `K` on bounded
continuous observables (`∫ z, g z ∂π = ∫ x, (∫ y, g (toLp 2 (x, y)) ∂(K x)) ∂μ`). Under weak
continuity on bounded continuous observables, the uniform kernel gradient bound
`‖fderiv ℝ (fun z ↦ ∫ y, h y ∂K z) x‖ ≤ C_0 * ∫ y, ‖fderiv ℝ h y‖ ∂K x`, and Leibniz
differentiation under `K`, one has
`π.LogSobolevInequality (max (2 * C_μ) (2 * C_μ * C_0 ^ 2 + C_loc))`. -/
theorem LogSobolevInequality.of_markov_kernel_mixing
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {μ : Measure E₁} [IsProbabilityMeasure μ] {K : E₁ → Measure E₂}
    [∀ x, IsProbabilityMeasure (K x)] {π : Measure (WithLp 2 (E₁ × E₂))}
    {C_μ C_loc C_0 : ℝ}
    (hC_μ : 0 ≤ C_μ) (hC_0 : 0 ≤ C_0)
    (hμ_LSI : μ.LogSobolevInequality C_μ)
    (hK_LSI : ∀ x, (K x).LogSobolevInequality C_loc)
    (hdis : ∀ g : WithLp 2 (E₁ × E₂) → ℝ, Continuous g → (∃ B, ∀ z, |g z| ≤ B) →
      ∫ z, g z ∂π = ∫ x, (∫ y, g (WithLp.toLp 2 (x, y)) ∂K x) ∂μ)
    (hK_cont : ∀ Φ : E₁ × E₂ → ℝ, Continuous Φ → (∃ B, ∀ p, |Φ p| ≤ B) →
      Continuous (fun x ↦ ∫ y, Φ (x, y) ∂K x))
    (hK_grad : ∀ h : E₂ → ℝ, ContDiff ℝ ∞ h →
      (∃ m M L, 0 < m ∧ (∀ y, m ≤ h y ∧ h y ≤ M) ∧ (∀ y, ‖fderiv ℝ h y‖ ≤ L)) →
      ∀ x, DifferentiableAt ℝ (fun z ↦ ∫ y, h y ∂K z) x ∧
        ‖fderiv ℝ (fun z ↦ ∫ y, h y ∂K z) x‖ ≤ C_0 * ∫ y, ‖fderiv ℝ h y‖ ∂K x)
    (hLeibniz : ∀ g : E₁ × E₂ → ℝ, ContDiff ℝ ∞ g →
      (∃ m M L, 0 < m ∧ (∀ p, m ≤ g p ∧ g p ≤ M) ∧ (∀ p, ‖fderiv ℝ g p‖ ≤ L)) →
      ∀ x, HasFDerivAt (fun z ↦ ∫ y, g (z, y) ∂K z)
        ((∫ y, fderiv ℝ (fun x' ↦ g (x', y)) x ∂K x) +
          fderiv ℝ (fun z ↦ ∫ y, g (x, y) ∂K z) x) x) :
    π.LogSobolevInequality (max (2 * C_μ) (2 * C_μ * C_0 ^ 2 + C_loc)) := by
  have hπ_univ_one : (π Set.univ).toReal = 1 := by
    simpa [Measure.real] using hdis (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by simp⟩
  have hπ_fin : IsFiniteMeasure π := ⟨by
    by_contra htop
    rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.toReal_top] at hπ_univ_one
    norm_num at hπ_univ_one⟩
  have hπ_prob : IsProbabilityMeasure π := ⟨(ENNReal.toReal_eq_one_iff _).mp hπ_univ_one⟩
  set C_mix : ℝ := max (2 * C_μ) (2 * C_μ * C_0 ^ 2 + C_loc)
  refine LogSobolevInequality.of_contDiff_bdd_pos_norm_fderiv_le
    (le_trans (by positivity) (le_max_left _ _)) fun f hf ⟨m, M, L, hm, hfmM, hfL⟩ ↦ ?_
  have hM0 : 0 ≤ M := (hm.le.trans (hfmM 0).1).trans (hfmM 0).2
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hfL 0)
  obtain ⟨Kg, hKg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  let g : E₁ × E₂ → ℝ := fun p ↦ f (WithLp.toLp 2 p) ^ 2
  have hg_smooth : ContDiff ℝ ∞ g := (hf.comp eqv.symm.contDiff).pow 2
  have hg_bounds (z : WithLp 2 (E₁ × E₂)) : m ^ 2 ≤ f z ^ 2 ∧ f z ^ 2 ≤ M ^ 2 :=
    ⟨pow_le_pow_left₀ hm.le (hfmM z).1 2, pow_le_pow_left₀ (hm.le.trans (hfmM z).1) (hfmM z).2 2⟩
  have hslice_norm (x : E₁) (y : E₂) :
      ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x‖ ≤ L ∧
        ‖fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y‖ ≤ L := by
    have hpyth := norm_fderiv_sq_prod_eq_add
      ((hf.differentiable (by simp)) (WithLp.toLp 2 (x, y)))
    have htot := pow_le_pow_left₀ (norm_nonneg _) (hfL (WithLp.toLp 2 (x, y))) 2
    exact ⟨by nlinarith [norm_nonneg (fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x),
        sq_nonneg ‖fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y‖],
      by nlinarith [norm_nonneg (fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y),
        sq_nonneg ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x‖]⟩
  have hg_adm : ∃ m' M' L', 0 < m' ∧ (∀ p, m' ≤ g p ∧ g p ≤ M') ∧ (∀ p, ‖fderiv ℝ g p‖ ≤ L') := by
    refine ⟨m ^ 2, M ^ 2, 2 * M * L * ‖eqv.symm.toContinuousLinearMap‖, sq_pos_of_pos hm,
      fun p ↦ hg_bounds (WithLp.toLp 2 p), fun p ↦ ?_⟩
    have hd_sq : HasFDerivAt g
        ((2 * f (WithLp.toLp 2 p)) •
          ((fderiv ℝ f (WithLp.toLp 2 p)).comp eqv.symm.toContinuousLinearMap)) p :=
      ((((hf.differentiable (by simp)) (WithLp.toLp 2 p)).hasFDerivAt.comp p
        eqv.symm.hasFDerivAt).pow 2).congr_fderiv
        (congrArg (· • _) (by simp [nsmul_eq_mul]))
    rw [hd_sq.fderiv, norm_smul,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (hm.le.trans (hfmM _).1))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hfmM _).2 zero_le_two)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hfL _) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let F : E₁ → ℝ := fun x ↦ ∫ y, g (x, y) ∂K x
  let G : E₁ → ℝ := fun x ↦ Real.sqrt (F x)
  have hF_bounds (x : E₁) : m ^ 2 ≤ F x ∧ F x ≤ M ^ 2 := by
    have hg_int := integrable_of_cont_bdd (μ := K x)
      (hg_smooth.continuous.comp (Continuous.prodMk_right x)) fun y ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact (hg_bounds _).2
    exact ⟨(by simp : m ^ 2 = ∫ _, m ^ 2 ∂K x).trans_le
        (integral_mono (integrable_const _) hg_int fun y ↦ (hg_bounds _).1),
      (integral_mono hg_int (integrable_const _) fun y ↦ (hg_bounds _).2).trans_eq (by simp)⟩
  have hF_pos (x : E₁) : 0 < F x := (sq_pos_of_pos hm).trans_le (hF_bounds x).1
  have hG_abs (x : E₁) : |G x| ≤ M := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (hF_bounds x).2).trans_eq (Real.sqrt_sq hM0)
  have hG_diff : Differentiable ℝ G := fun x ↦
    ((Real.hasDerivAt_sqrt (hF_pos x).ne').comp_hasFDerivAt x
      (hLeibniz g hg_smooth hg_adm x)).differentiableAt
  let Dx_sq : E₁ × E₂ → ℝ := fun p ↦ ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', p.2))) p.1‖ ^ 2
  let Dy_sq : E₁ × E₂ → ℝ := fun p ↦ ‖fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (p.1, y'))) p.2‖ ^ 2
  have hDx_cont : Continuous Dx_sq := by
    let ιx : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
      eqv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E₁ E₂)
    have heq : Dx_sq = fun p ↦ ‖(fderiv ℝ f (WithLp.toLp 2 p)).comp ιx‖ ^ 2 := by
      ext ⟨x, y⟩
      have hx : HasFDerivAt (fun x' : E₁ ↦ WithLp.toLp 2 (x', y)) ιx x :=
        (eqv.symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
          ).congr_fderiv (by ext; simp [eqv, ιx])
      simp [Dx_sq, show fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x = _ from by
        simpa [Function.comp_def] using
          (((hf.differentiable (by simp)) (WithLp.toLp 2 (x, y))).hasFDerivAt.comp x hx).fderiv]
    rw [heq]
    exact (((ιx.precomp ℝ).continuous.comp
      ((hf.continuous_fderiv (by simp)).comp eqv.symm.continuous)).norm).pow 2
  have hDy_cont : Continuous Dy_sq := by
    let ιy : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
      eqv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E₁ E₂)
    have heq : Dy_sq = fun p ↦ ‖(fderiv ℝ f (WithLp.toLp 2 p)).comp ιy‖ ^ 2 := by
      ext ⟨x, y⟩
      have hy : HasFDerivAt (fun y' : E₂ ↦ WithLp.toLp 2 (x, y')) ιy y :=
        (eqv.symm.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
          ).congr_fderiv (by ext; simp [eqv, ιy])
      simp [Dy_sq, show fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y = _ from by
        simpa [Function.comp_def] using
          (((hf.differentiable (by simp)) (WithLp.toLp 2 (x, y))).hasFDerivAt.comp y hy).fderiv]
    rw [heq]
    exact (((ιy.precomp ℝ).continuous.comp
      ((hf.continuous_fderiv (by simp)).comp eqv.symm.continuous)).norm).pow 2
  let Ix : E₁ → ℝ := fun x ↦ ∫ y, Dx_sq (x, y) ∂K x
  let Iy : E₁ → ℝ := fun x ↦ ∫ y, Dy_sq (x, y) ∂K x
  have hDx_le (x : E₁) (y : E₂) : Dx_sq (x, y) ≤ L ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hslice_norm x y).1 2
  have hDy_le (x : E₁) (y : E₂) : Dy_sq (x, y) ≤ L ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hslice_norm x y).2 2
  have hIx_cont : Continuous Ix := hK_cont Dx_sq hDx_cont ⟨L ^ 2, fun ⟨x, y⟩ ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact hDx_le x y⟩
  have hIy_cont : Continuous Iy := hK_cont Dy_sq hDy_cont ⟨L ^ 2, fun ⟨x, y⟩ ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact hDy_le x y⟩
  have hDx_int_y (x : E₁) : Integrable (fun y ↦ Dx_sq (x, y)) (K x) :=
    integrable_of_cont_bdd (hDx_cont.comp (Continuous.prodMk_right x)) fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hDx_le x y
  have hDy_int_y (x : E₁) : Integrable (fun y ↦ Dy_sq (x, y)) (K x) :=
    integrable_of_cont_bdd (hDy_cont.comp (Continuous.prodMk_right x)) fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hDy_le x y
  have hIx_bounds (x : E₁) : 0 ≤ Ix x ∧ Ix x ≤ L ^ 2 :=
    ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      (integral_mono (hDx_int_y x) (integrable_const (L ^ 2)) (hDx_le x)).trans_eq (by simp)⟩
  have hIy_bounds (x : E₁) : 0 ≤ Iy x ∧ Iy x ≤ L ^ 2 :=
    ⟨integral_nonneg fun _ ↦ sq_nonneg _,
      (integral_mono (hDy_int_y x) (integrable_const (L ^ 2)) (hDy_le x)).trans_eq (by simp)⟩
  let ψ : E₁ → ℝ := fun x ↦ Real.sqrt (Ix x) + C_0 * Real.sqrt (Iy x)
  have hψ_cont : Continuous ψ :=
    (Real.continuous_sqrt.comp hIx_cont).add
      (continuous_const.mul (Real.continuous_sqrt.comp hIy_cont))
  have hψ_bdd (x : E₁) : 0 ≤ ψ x ∧ ψ x ≤ L + C_0 * L :=
    ⟨add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC_0 (Real.sqrt_nonneg _)),
      add_le_add ((Real.sqrt_le_sqrt (hIx_bounds x).2).trans_eq (Real.sqrt_sq hL0))
        (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt (hIy_bounds x).2).trans_eq (Real.sqrt_sq hL0)) hC_0)⟩
  have hdG_le (x : E₁) : ‖fderiv ℝ G x‖ ≤ ψ x := by
    have hdG : HasFDerivAt G ((1 / (2 * Real.sqrt (F x))) •
        ((∫ y, fderiv ℝ (fun x' ↦ g (x', y)) x ∂K x) +
          fderiv ℝ (fun z ↦ ∫ y, g (x, y) ∂K z) x)) x :=
      (Real.hasDerivAt_sqrt (hF_pos x).ne').comp_hasFDerivAt x (hLeibniz g hg_smooth hg_adm x)
    rw [hdG.fderiv, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hgx_norm (y : E₂) : ‖fderiv ℝ (fun x' ↦ g (x', y)) x‖ =
        2 * f (WithLp.toLp 2 (x, y)) * ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x‖ := by
      have hdfx : DifferentiableAt ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x :=
        ((hf.differentiable (by simp)) (WithLp.toLp 2 (x, y))).comp x
          (eqv.symm.differentiableAt.comp x (differentiableAt_id.prodMk (differentiableAt_const y)))
      have hdsq : HasFDerivAt (fun x' ↦ g (x', y))
          ((2 * f (WithLp.toLp 2 (x, y))) • fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x) x :=
        (hdfx.hasFDerivAt.pow 2).congr_fderiv (congrArg (· • _) (by simp [nsmul_eq_mul]))
      rw [hdsq.fderiv, norm_smul,
        Real.norm_of_nonneg (mul_nonneg zero_le_two (hm.le.trans (hfmM _).1))]
    have hgy_norm (y : E₂) : ‖fderiv ℝ (fun y' ↦ g (x, y')) y‖ =
        2 * f (WithLp.toLp 2 (x, y)) * ‖fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y‖ := by
      have hdfy : DifferentiableAt ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y :=
        ((hf.differentiable (by simp)) (WithLp.toLp 2 (x, y))).comp y
          (eqv.symm.differentiableAt.comp y ((differentiableAt_const x).prodMk differentiableAt_id))
      have hdsq : HasFDerivAt (fun y' ↦ g (x, y'))
          ((2 * f (WithLp.toLp 2 (x, y))) • fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y) y :=
        (hdfy.hasFDerivAt.pow 2).congr_fderiv (congrArg (· • _) (by simp [nsmul_eq_mul]))
      rw [hdsq.fderiv, norm_smul,
        Real.norm_of_nonneg (mul_nonneg zero_le_two (hm.le.trans (hfmM _).1))]
    have hf_slice_mem : MemLp (fun y ↦ f (WithLp.toLp 2 (x, y))) 2 (K x) :=
      memLp_two_of_cont_bdd
        (hf.continuous.comp (eqv.symm.continuous.comp (Continuous.prodMk_right x))) fun y ↦ by
          rw [abs_of_nonneg (hm.le.trans (hfmM _).1)]; exact (hfmM _).2
    have hcs_slice {H : E₂ → ℝ} (hH_nn : ∀ y, 0 ≤ H y) (hH_mem : MemLp H 2 (K x)) :
        ∫ y, f (WithLp.toLp 2 (x, y)) * H y ∂K x ≤
          Real.sqrt (F x) * Real.sqrt (∫ y, H y ^ 2 ∂K x) := by
      rw [← Real.sqrt_sq (integral_nonneg fun y ↦ mul_nonneg (hm.le.trans (hfmM _).1) (hH_nn y)),
        ← Real.sqrt_mul (hF_pos x).le]
      exact Real.sqrt_le_sqrt
        (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_slice_mem hH_mem)
    have hDx_mem : MemLp (fun y ↦ ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x‖) 2 (K x) := by
      rw [show (fun y ↦ ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x‖) =
        fun y ↦ Real.sqrt (Dx_sq (x, y)) from funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
      exact memLp_two_of_cont_bdd
        (Real.continuous_sqrt.comp (hDx_cont.comp (Continuous.prodMk_right x))) fun y ↦ by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          exact (hslice_norm x y).1
    have hDy_mem : MemLp (fun y ↦ ‖fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y‖) 2 (K x) := by
      rw [show (fun y ↦ ‖fderiv ℝ (fun y' ↦ f (WithLp.toLp 2 (x, y'))) y‖) =
        fun y ↦ Real.sqrt (Dy_sq (x, y)) from funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
      exact memLp_two_of_cont_bdd
        (Real.continuous_sqrt.comp (hDy_cont.comp (Continuous.prodMk_right x))) fun y ↦ by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          exact (hslice_norm x y).2
    have hterm1 : ‖∫ y, fderiv ℝ (fun x' ↦ g (x', y)) x ∂K x‖ ≤
        2 * Real.sqrt (F x) * Real.sqrt (Ix x) := by
      have hint_prod : Integrable (fun y ↦ 2 * f (WithLp.toLp 2 (x, y)) *
          ‖fderiv ℝ (fun x' ↦ f (WithLp.toLp 2 (x', y))) x‖) (K x) := by
        simpa [mul_assoc] using (hf_slice_mem.integrable_mul hDx_mem).const_mul 2
      have h1 := (norm_integral_le_of_norm_le hint_prod (.of_forall fun y ↦ (hgx_norm y).le)
        ).trans_eq (by simp_rw [mul_assoc]; exact integral_const_mul 2 _)
      linarith [hcs_slice (fun _ ↦ norm_nonneg _) hDx_mem]
    have hterm2 : ‖fderiv ℝ (fun z ↦ ∫ y, g (x, y) ∂K z) x‖ ≤
        2 * Real.sqrt (F x) * (C_0 * Real.sqrt (Iy x)) := by
      have hkg := (hK_grad (fun y ↦ g (x, y))
        (hg_smooth.comp (contDiff_const.prodMk contDiff_id))
        ⟨m ^ 2, M ^ 2, 2 * M * L, sq_pos_of_pos hm, fun y ↦ hg_bounds _, fun y ↦ by
          rw [hgy_norm y]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hfmM _).2 zero_le_two)
            (hslice_norm x y).2 (norm_nonneg _) (by positivity)⟩ x).2
      simp_rw [hgy_norm, mul_assoc] at hkg
      rw [integral_const_mul] at hkg
      exact hkg.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcs_slice (fun _ ↦ norm_nonneg _) hDy_mem) zero_le_two)
        hC_0).trans_eq (by ring))
    have hsum_norm : ‖(∫ y, fderiv ℝ (fun x' ↦ g (x', y)) x ∂K x) +
        fderiv ℝ (fun z ↦ ∫ y, g (x, y) ∂K z) x‖ ≤ 2 * Real.sqrt (F x) * ψ x :=
      ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by simp [ψ, mul_add])
    have hsqrt_ne : Real.sqrt (F x) ≠ 0 := (Real.sqrt_pos.mpr (hF_pos x)).ne'
    exact (mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans_eq (by field_simp [hsqrt_ne])
  have hIx_int : Integrable Ix μ :=
    integrable_of_cont_bdd hIx_cont fun x ↦ by
      rw [abs_of_nonneg (hIx_bounds x).1]; exact (hIx_bounds x).2
  have hIy_int : Integrable Iy μ :=
    integrable_of_cont_bdd hIy_cont fun x ↦ by
      rw [abs_of_nonneg (hIy_bounds x).1]; exact (hIy_bounds x).2
  have hent_base : μ.entropy F ≤
      2 * C_μ * (2 * (∫ x, Ix x ∂μ) + 2 * C_0 ^ 2 * (∫ x, Iy x ∂μ)) := by
    have hbase :=
      LogSobolevInequality.entropy_sq_le_of_differentiable_bdd_norm_fderiv_le hμ_LSI hC_μ hG_diff
        hG_abs hψ_cont hψ_bdd hdG_le
    simp_rw [show ∀ x, G x ^ 2 = F x from fun x ↦ Real.sq_sqrt (hF_pos x).le] at hbase
    have hψ_int := integrable_of_cont_bdd (μ := μ) (hψ_cont.pow 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hψ_bdd x).1 (hψ_bdd x).2 2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hIx_int.const_mul 2) (hIy_int.const_mul (2 * C_0 ^ 2))]
    refine hbase.trans (mul_le_mul_of_nonneg_left
      (integral_mono hψ_int ((hIx_int.const_mul 2).add (hIy_int.const_mul (2 * C_0 ^ 2)))
        fun x ↦ ?_) (by linarith))
    have hsq_young : ψ x ^ 2 ≤ 2 * Real.sqrt (Ix x) ^ 2 + 2 * (C_0 * Real.sqrt (Iy x)) ^ 2 := by
      dsimp [ψ]; nlinarith [sq_nonneg (Real.sqrt (Ix x) - C_0 * Real.sqrt (Iy x))]
    simpa [Real.sq_sqrt (hIx_bounds x).1, Real.sq_sqrt (hIy_bounds x).1, mul_pow, mul_assoc]
      using hsq_young
  have hent_fib (x : E₁) : (K x).entropy (fun y ↦ f (WithLp.toLp 2 (x, y)) ^ 2) ≤
      2 * C_loc * Iy x :=
    entropy_sq_le_of_bdd_smooth (hK_LSI x)
      (hf.comp (eqv.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)))
      (fun y ↦ by rw [abs_of_pos (hm.trans_le (hfmM _).1)]; exact (hfmM _).2)
      (fun y ↦ (hslice_norm x y).2)
  have hint_glog : Integrable (fun x ↦ ∫ y, g (x, y) * Real.log (g (x, y)) ∂K x) μ :=
    integrable_of_cont_bdd
      (hK_cont _ (Real.continuous_mul_log.comp hg_smooth.continuous)
        ⟨Kg, fun p ↦ by simpa [Real.norm_eq_abs] using hKg (g p) ⟨sq_nonneg _, (hg_bounds _).2⟩⟩)
      fun x ↦ by
        simpa [probReal_univ, Real.norm_eq_abs] using
          norm_integral_le_of_norm_le_const (μ := K x) (C := Kg)
            (.of_forall fun y ↦ hKg (g (x, y)) ⟨sq_nonneg _, (hg_bounds _).2⟩)
  have hint_Flog : Integrable (fun x ↦ F x * Real.log (F x)) μ :=
    integrable_of_cont_bdd
      (Real.continuous_mul_log.comp (hK_cont g hg_smooth.continuous ⟨M ^ 2, fun _ ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact (hg_bounds _).2⟩))
      fun x ↦ by simpa [Real.norm_eq_abs] using hKg _ ⟨(hF_pos x).le, (hF_bounds x).2⟩
  have hent_split : π.entropy (fun z ↦ f z ^ 2) =
      (∫ x, (K x).entropy (fun y ↦ f (WithLp.toLp 2 (x, y)) ^ 2) ∂μ) + μ.entropy F :=
    entropy_eq_integral_entropy_add_entropy (φ := fun x y ↦ WithLp.toLp 2 (x, y))
      (hdis (fun z ↦ f z ^ 2) (hf.continuous.pow 2) ⟨M ^ 2, fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact (hg_bounds z).2⟩)
      (hdis (fun z ↦ f z ^ 2 * Real.log (f z ^ 2))
        (Real.continuous_mul_log.comp (hf.continuous.pow 2)) ⟨Kg, fun z ↦ by
          simpa [Real.norm_eq_abs] using hKg (f z ^ 2) ⟨sq_nonneg _, (hg_bounds z).2⟩⟩)
      hint_glog hint_Flog
  have hfib_int_le :
      (∫ x, (K x).entropy (fun y ↦ f (WithLp.toLp 2 (x, y)) ^ 2) ∂μ) ≤
        2 * C_loc * ∫ x, Iy x ∂μ := by
    have hent_fib_int :
        Integrable (fun x ↦ (K x).entropy (fun y ↦ f (WithLp.toLp 2 (x, y)) ^ 2)) μ := by
      simp_rw [Measure.entropy_def]; exact hint_glog.sub hint_Flog
    exact (integral_mono hent_fib_int (hIy_int.const_mul (2 * C_loc)) hent_fib).trans_eq
      (integral_const_mul _ _)
  have henergy_dis : ∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂π = (∫ x, Ix x ∂μ) + ∫ x, Iy x ∂μ := by
    rw [hdis (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) ((hf.continuous_fderiv (by simp)).norm.pow 2)
      ⟨L ^ 2, fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hfL z) 2⟩]
    have hinner_eq (x : E₁) :
        (∫ y, ‖fderiv ℝ f (WithLp.toLp 2 (x, y))‖ ^ 2 ∂K x) = Ix x + Iy x := by
      simp_rw [show ∀ y, ‖fderiv ℝ f (WithLp.toLp 2 (x, y))‖ ^ 2 = Dx_sq (x, y) + Dy_sq (x, y) from
        fun _ ↦ norm_fderiv_sq_prod_eq_add ((hf.differentiable (by simp)) _)]
      exact integral_add (hDx_int_y x) (hDy_int_y x)
    simp_rw [hinner_eq]; exact integral_add hIx_int hIy_int
  have hIx_nn : 0 ≤ ∫ x, Ix x ∂μ := integral_nonneg fun x ↦ (hIx_bounds x).1
  have hIy_nn : 0 ≤ ∫ x, Iy x ∂μ := integral_nonneg fun x ↦ (hIy_bounds x).1
  have hc1 : 2 * C_μ ≤ C_mix := le_max_left _ _
  have hc2 : 2 * C_μ * C_0 ^ 2 + C_loc ≤ C_mix := le_max_right _ _
  rw [hent_split, henergy_dis]; nlinarith

/-- **Leibniz differentiation under a dominated `C¹` transition density**:
for `K x = R.withDensity (ofReal ∘ k x)` with locally dominated `k` and `fderiv ℝ (k · y)`,
`x ↦ ∫ y, g (x, y) ∂(K x)` is Fréchet differentiable at `x₀` with derivative
`(∫ y, fderiv ℝ (g (·, y)) x₀ ∂K x₀) + fderiv ℝ (fun z ↦ ∫ y, g (x₀, y) ∂K z) x₀`. -/
theorem hasFDerivAt_integral_withDensity_of_dominated
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₂]
    {R : Measure E₂} {k : E₁ → E₂ → ℝ} {K : E₁ → Measure E₂} {x₀ : E₁} {s : Set E₁} {b : E₂ → ℝ}
    (hK : ∀ x, K x = R.withDensity fun y ↦ ENNReal.ofReal (k x y))
    (hk_nn : ∀ x y, 0 ≤ k x y) (hk_meas : ∀ x, AEMeasurable (k x) R)
    (hk_diff : ∀ y, Differentiable ℝ fun x ↦ k x y)
    (hdk_meas : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ k z y) x₀) R)
    (hs : s ∈ 𝓝 x₀) (hb : Integrable b R)
    (hk_dom : ∀ x ∈ s, ∀ y, k x y ≤ b y ∧ ‖fderiv ℝ (fun z ↦ k z y) x‖ ≤ b y)
    {g : E₁ × E₂ → ℝ} {M L : ℝ}
    (hg_meas : ∀ x, AEStronglyMeasurable (fun y ↦ g (x, y)) R)
    (hg_bdd : ∀ x ∈ s, ∀ y, |g (x, y)| ≤ M)
    (hg_diff : ∀ y, ∀ x ∈ s, DifferentiableAt ℝ (fun x' ↦ g (x', y)) x)
    (hdg_meas : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun x' ↦ g (x', y)) x₀) R)
    (hdg_bdd : ∀ x ∈ s, ∀ y, ‖fderiv ℝ (fun x' ↦ g (x', y)) x‖ ≤ L) :
    HasFDerivAt (fun z ↦ ∫ y, g (z, y) ∂K z)
      ((∫ y, fderiv ℝ (fun x' ↦ g (x', y)) x₀ ∂K x₀) +
        fderiv ℝ (fun z ↦ ∫ y, g (x₀, y) ∂K z) x₀) x₀ := by
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have hb_nn (y : E₂) : 0 ≤ b y := (hk_nn x₀ y).trans (hk_dom x₀ hx₀ y).1
  set M' : ℝ := max M 0
  set L' : ℝ := max L 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hgb {x : E₁} (hx : x ∈ s) (y : E₂) : |g (x, y)| ≤ M' :=
    (hg_bdd x hx y).trans (le_max_left M 0)
  have hdgb {x : E₁} (hx : x ∈ s) (y : E₂) : ‖fderiv ℝ (fun x' ↦ g (x', y)) x‖ ≤ L' :=
    (hdg_bdd x hx y).trans (le_max_left L 0)
  have hk_int {x : E₁} (hx : x ∈ s) : Integrable (k x) R :=
    hb.mono' (hk_meas x).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hk_nn x y)]; exact (hk_dom x hx y).1)
  have hslice_eq (x : E₁) (h : E₂ → ℝ) : ∫ y, h y ∂K x = ∫ y, k x y * h y ∂R := by
    rw [hK x, TauCeti.Probability.integral_withDensity_ofReal (hk_meas x) (.of_forall (hk_nn x))]
    rfl
  have hd_frozen : HasFDerivAt (fun z ↦ ∫ y, g (x₀, y) ∂K z)
      (∫ y, g (x₀, y) • fderiv ℝ (fun z ↦ k z y) x₀ ∂R) x₀ := by
    simp_rw [fun z ↦ hslice_eq z (fun y ↦ g (x₀, y))]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z y ↦ k z y * g (x₀, y))
      (F' := fun z y ↦ g (x₀, y) • fderiv ℝ (fun z' ↦ k z' y) z)
      (bound := fun y ↦ M' * b y) hs
      (by filter_upwards [hs] with z _ using (hk_meas z).aestronglyMeasurable.mul (hg_meas x₀))
      ((hk_int hx₀).mul_bdd (hg_meas x₀)
        (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hgb hx₀ y))
      ((hg_meas x₀).smul hdk_meas)
      (.of_forall fun y z hz ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hgb hx₀ y) (hk_dom z hz y).2 (norm_nonneg _) hM')
      (hb.const_mul M')
      (.of_forall fun y z _ ↦
        ((hk_diff y z).hasFDerivAt.mul_const (g (x₀, y))).congr_fderiv (by ext; simp))
  have hd_joint : HasFDerivAt (fun z ↦ ∫ y, g (z, y) ∂K z)
      (∫ y, (k x₀ y • fderiv ℝ (fun x' ↦ g (x', y)) x₀ +
        g (x₀, y) • fderiv ℝ (fun z ↦ k z y) x₀) ∂R) x₀ := by
    simp_rw [fun z ↦ hslice_eq z (fun y ↦ g (z, y))]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z y ↦ k z y * g (z, y))
      (F' := fun z y ↦ k z y • fderiv ℝ (fun x' ↦ g (x', y)) z +
        g (z, y) • fderiv ℝ (fun z' ↦ k z' y) z)
      (bound := fun y ↦ (L' + M') * b y) hs
      (by filter_upwards [hs] with z _ using (hk_meas z).aestronglyMeasurable.mul (hg_meas z))
      ((hk_int hx₀).mul_bdd (hg_meas x₀)
        (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hgb hx₀ y))
      (((hk_meas x₀).aestronglyMeasurable.smul hdg_meas).add ((hg_meas x₀).smul hdk_meas))
      (.of_forall fun y z hz ↦ by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hk_nn z y), Real.norm_eq_abs, add_mul,
          mul_comm L']
        exact add_le_add (mul_le_mul (hk_dom z hz y).1 (hdgb hz y) (norm_nonneg _) (hb_nn y))
          (mul_le_mul (hgb hz y) (hk_dom z hz y).2 (norm_nonneg _) hM'))
      (hb.const_mul (L' + M'))
      (.of_forall fun y z hz ↦ (hk_diff y z).hasFDerivAt.mul (hg_diff y z hz).hasFDerivAt)
  have hint1 : Integrable (fun y ↦ k x₀ y • fderiv ℝ (fun x' ↦ g (x', y)) x₀) R :=
    (hb.const_mul L').mono' ((hk_meas x₀).aestronglyMeasurable.smul hdg_meas)
      (.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hk_nn x₀ y), mul_comm L']
        exact mul_le_mul (hk_dom x₀ hx₀ y).1 (hdgb hx₀ y) (norm_nonneg _) (hb_nn y))
  have hint2 : Integrable (fun y ↦ g (x₀, y) • fderiv ℝ (fun z ↦ k z y) x₀) R :=
    (hb.const_mul M').mono' ((hg_meas x₀).smul hdk_meas)
      (.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hgb hx₀ y) (hk_dom x₀ hx₀ y).2 (norm_nonneg _) hM')
  refine hd_joint.congr_fderiv ?_
  rw [integral_add hint1 hint2, hd_frozen.fderiv, hK x₀,
    TauCeti.Probability.integral_withDensity_ofReal (hk_meas x₀) (.of_forall (hk_nn x₀))]

/-- **Concrete Markov kernel mixing theorem for dominated `C¹` transition densities**:
instantiates `LogSobolevInequality.of_markov_kernel_mixing` when `K x` is given by
`R.withDensity (ofReal ∘ k x)` for a continuous, `x`-differentiable, locally dominated density. -/
theorem LogSobolevInequality.of_markov_kernel_withDensity
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {μ : Measure E₁} [IsProbabilityMeasure μ] {R : Measure E₂}
    {k : E₁ → E₂ → ℝ} {K : E₁ → Measure E₂} [∀ x, IsProbabilityMeasure (K x)]
    {π : Measure (WithLp 2 (E₁ × E₂))} {C_μ C_loc C_0 : ℝ}
    (hC_μ : 0 ≤ C_μ) (hC_0 : 0 ≤ C_0)
    (hμ_LSI : μ.LogSobolevInequality C_μ) (hK_LSI : ∀ x, (K x).LogSobolevInequality C_loc)
    (hK : ∀ x, K x = R.withDensity fun y ↦ ENNReal.ofReal (k x y))
    (hk_nn : ∀ x y, 0 ≤ k x y) (hk_cont : Continuous fun p : E₁ × E₂ ↦ k p.1 p.2)
    (hk_diff : ∀ y, Differentiable ℝ fun x ↦ k x y)
    (hdk_meas : ∀ x, AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun z ↦ k z y) x) R)
    (hk_dom : ∀ x₀ : E₁, ∃ s ∈ 𝓝 x₀, ∃ b : E₂ → ℝ, Integrable b R ∧
      ∀ x ∈ s, ∀ y, k x y ≤ b y ∧ ‖fderiv ℝ (fun z ↦ k z y) x‖ ≤ b y)
    (hdis : ∀ g : WithLp 2 (E₁ × E₂) → ℝ, Continuous g → (∃ B, ∀ z, |g z| ≤ B) →
      ∫ z, g z ∂π = ∫ x, (∫ y, g (WithLp.toLp 2 (x, y)) ∂K x) ∂μ)
    (hK_grad : ∀ h : E₂ → ℝ, ContDiff ℝ ∞ h →
      (∃ m M L, 0 < m ∧ (∀ y, m ≤ h y ∧ h y ≤ M) ∧ (∀ y, ‖fderiv ℝ h y‖ ≤ L)) →
      ∀ x, ‖fderiv ℝ (fun z ↦ ∫ y, h y ∂K z) x‖ ≤ C_0 * ∫ y, ‖fderiv ℝ h y‖ ∂K x) :
    π.LogSobolevInequality (max (2 * C_μ) (2 * C_μ * C_0 ^ 2 + C_loc)) := by
  have hk_meas (x : E₁) : AEMeasurable (k x) R :=
    (hk_cont.comp (Continuous.prodMk_right x)).measurable.aemeasurable
  have hK_cont : ∀ Φ : E₁ × E₂ → ℝ, Continuous Φ → (∃ B, ∀ p, |Φ p| ≤ B) →
      Continuous (fun x ↦ ∫ y, Φ (x, y) ∂K x) := by
    intro Φ hΦ ⟨B, hB⟩
    rw [continuous_iff_continuousAt]; intro x₀
    obtain ⟨s, hs, b, hb, hdom⟩ := hk_dom x₀
    rw [show (fun x ↦ ∫ y, Φ (x, y) ∂K x) = fun x ↦ ∫ y, k x y * Φ (x, y) ∂R from funext fun x ↦ by
      rw [hK x, TauCeti.Probability.integral_withDensity_ofReal (hk_meas x) (.of_forall (hk_nn x))]
      rfl]
    refine MeasureTheory.continuousAt_of_dominated
      (.of_forall fun x ↦ ((hk_cont.comp (Continuous.prodMk_right x)).mul
        (hΦ.comp (Continuous.prodMk_right x))).aestronglyMeasurable) ?_ (hb.mul_const B)
      (.of_forall fun y ↦ ((hk_cont.comp (continuous_id.prodMk continuous_const)).mul
        (hΦ.comp (continuous_id.prodMk continuous_const))).continuousAt)
    filter_upwards [hs] with x hx
    exact .of_forall fun y ↦ by
      change ‖k x y * Φ (x, y)‖ ≤ b y * B
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn x y)]
      exact mul_le_mul (hdom x hx y).1 (hB (x, y)) (abs_nonneg _)
        ((hk_nn x y).trans (hdom x hx y).1)
  have hLeibniz : ∀ g : E₁ × E₂ → ℝ, ContDiff ℝ ∞ g →
      (∃ m M L, 0 < m ∧ (∀ p, m ≤ g p ∧ g p ≤ M) ∧ (∀ p, ‖fderiv ℝ g p‖ ≤ L)) →
      ∀ x, HasFDerivAt (fun z ↦ ∫ y, g (z, y) ∂K z)
        ((∫ y, fderiv ℝ (fun x' ↦ g (x', y)) x ∂K x) +
          fderiv ℝ (fun z ↦ ∫ y, g (x, y) ∂K z) x) x := by
    intro g hg ⟨m, M, L, hm, hgmM, hgL⟩ x₀
    obtain ⟨s, hs, b, hb, hdom⟩ := hk_dom x₀
    have hfx_eq (x : E₁) (y : E₂) : fderiv ℝ (fun x' ↦ g (x', y)) x =
        (fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) := by
      simpa [Function.comp_def] using
        (((hg.differentiable (by simp) (x, y)).hasFDerivAt.comp x
          (((ContinuousLinearMap.inl ℝ E₁ E₂).hasFDerivAt.add_const (0, y)).congr_of_eventuallyEq
            (.of_forall fun x' ↦ by simp)))).fderiv
    have hdg_cont : Continuous (fun y ↦ fderiv ℝ (fun x' ↦ g (x', y)) x₀) := by
      simp_rw [hfx_eq x₀]
      exact ((ContinuousLinearMap.inl ℝ E₁ E₂).precomp ℝ).continuous.comp
        ((hg.continuous_fderiv (by simp)).comp (Continuous.prodMk_right x₀))
    exact hasFDerivAt_integral_withDensity_of_dominated hK hk_nn hk_meas hk_diff (hdk_meas x₀)
      hs hb hdom (fun x ↦ (hg.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
      (fun x _ y ↦ by rw [abs_of_pos (hm.trans_le (hgmM (x, y)).1)]; exact (hgmM (x, y)).2)
      (fun y x _ ↦ (hg.differentiable (by simp) (x, y)).comp x
        (differentiableAt_id.prodMk (differentiableAt_const y)))
      hdg_cont.aestronglyMeasurable (fun x _ y ↦ by
        rw [hfx_eq x y]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ E₁ E₂)
            (norm_nonneg _)).trans ((mul_one _).trans_le (hgL (x, y)))))
  refine LogSobolevInequality.of_markov_kernel_mixing hC_μ hC_0 hμ_LSI hK_LSI hdis hK_cont
    (fun h hh hadm x ↦ ⟨?_, hK_grad h hh hadm x⟩) hLeibniz
  obtain ⟨m, M, L, hm, hhmM, hhL⟩ := hadm
  refine (hLeibniz (fun p : E₁ × E₂ ↦ h p.2) (hh.comp contDiff_snd)
    ⟨m, M, L, hm, fun p ↦ hhmM p.2, fun p ↦ ?_⟩ x).differentiableAt
  have hsnd_le : ‖ContinuousLinearMap.snd ℝ E₁ E₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simp [one_mul, Prod.norm_def]
  have hcomp : HasFDerivAt (fun q : E₁ × E₂ ↦ h q.2)
      ((fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) p :=
    (hh.differentiable (by simp) p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt
  rw [hcomp.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left hsnd_le (norm_nonneg _)).trans ((mul_one _).trans_le (hhL p.2)))

end KernelMixing

/-! ### Part 3: 1D Gaussian diffusion coupling sharpness and unsquared-constant counterexample -/

section GaussianCouplingSharpness

/-- Variance parameter `(e² - 1) / 2` of the 1D linear expansion transition `dX_t = X_t dt + dB_t`
at time `t = 1`. -/
def expCouplingVar : ℝ≥0 :=
  ⟨(Real.exp 1 ^ 2 - 1) / 2, by nlinarith [Real.one_le_exp zero_le_one]⟩

@[simp, grind =]
theorem coe_expCouplingVar : (expCouplingVar : ℝ) = (Real.exp 1 ^ 2 - 1) / 2 := (rfl)

/-- The 1D Gaussian Markov kernel `K(x) = N(e x, (e² - 1)/2)`. -/
def expGaussianKernel (x : ℝ) : Measure ℝ :=
  gaussianReal (Real.exp 1 * x) expCouplingVar

theorem expGaussianKernel_def (x : ℝ) :
    expGaussianKernel x = gaussianReal (Real.exp 1 * x) expCouplingVar := (rfl)

instance instIsProbabilityMeasureExpGaussianKernel (x : ℝ) :
    IsProbabilityMeasure (expGaussianKernel x) := by
  rw [expGaussianKernel_def]; infer_instance

/-- Joint Gaussian coupling `π` on `WithLp 2 (ℝ × ℝ)` of `(X₀, X₁)` where `X₀ ~ N(0, 1)` and
`X₁ = e X₀ + √((e² - 1)/2) Z` for an independent `Z ~ N(0, 1)`. -/
def expGaussianCoupling : Measure (WithLp 2 (ℝ × ℝ)) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    fun p : ℝ × ℝ ↦ WithLp.toLp 2 (p.1, Real.exp 1 * p.1 + Real.sqrt expCouplingVar * p.2)

theorem expGaussianCoupling_def :
    expGaussianCoupling =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        fun p : ℝ × ℝ ↦ WithLp.toLp 2 (p.1, Real.exp 1 * p.1 + Real.sqrt expCouplingVar * p.2) :=
  (rfl)

instance instIsProbabilityMeasureExpGaussianCoupling :
    IsProbabilityMeasure expGaussianCoupling := by
  rw [expGaussianCoupling_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Second-coordinate marginal identification: under `expGaussianCoupling`, the second coordinate
`X₁ = e X₀ + √((e² - 1)/2) Z` has law `gaussianReal 0 ((3 e² - 1) / 2)`. -/
theorem map_sndL_expGaussianCoupling :
    expGaussianCoupling.map (WithLp.sndL 2 ℝ ℝ ℝ) =
      gaussianReal 0 ⟨(3 * Real.exp 1 ^ 2 - 1) / 2, by
        nlinarith [Real.one_le_exp zero_le_one]⟩ := by
  let σ : ℝ := Real.sqrt ((3 * Real.exp 1 ^ 2 - 1) / 2)
  have hvar_pos : 0 < (3 * Real.exp 1 ^ 2 - 1) / 2 := by
    nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_sq : σ ^ 2 = (3 * Real.exp 1 ^ 2 - 1) / 2 := Real.sq_sqrt hvar_pos.le
  have hunit : (Real.exp 1 / σ) ^ 2 + (Real.sqrt expCouplingVar / σ) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt expCouplingVar.coe_nonneg, coe_expCouplingVar,
      ← add_div, hσ_sq, div_eq_one_iff_eq hvar_pos.ne']
    ring
  have horth := TauCeti.Probability.gaussianReal_map_linear_combination
    (Real.exp 1 / σ) (Real.sqrt expCouplingVar / σ) hunit
  have hcomp : expGaussianCoupling.map (WithLp.sndL 2 ℝ ℝ ℝ) =
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (Real.exp 1 / σ) * p.1 + (Real.sqrt expCouplingVar / σ) * p.2)).map
        (fun u : ℝ ↦ 0 + σ * u) := by
    rw [expGaussianCoupling_def, Measure.map_map (WithLp.sndL 2 ℝ ℝ ℝ).continuous.measurable
      (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (((gaussianReal 0 1).prod (gaussianReal 0 1)).map) (funext fun p ↦ ?_)
    simp only [Function.comp_apply, WithLp.sndL_apply, WithLp.toLp_snd, zero_add]
    field_simp [hσ_pos.ne']
  rw [hcomp, horth, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · apply NNReal.eq
    simp only [mul_one]
    exact hσ_sq

/-- Squared-sensitivity Markov kernel mixing bound on `expGaussianCoupling`, proved directly via
the linear pushforward `(p₁, p₂) ↦ (p₁, e p₁ + √((e² - 1)/2) p₂)` from `(N(0, 1))^{\otimes 2}`. -/
theorem logSobolevInequality_expGaussianCoupling :
    expGaussianCoupling.LogSobolevInequality
      (max (2 * 1) (2 * 1 * Real.exp 1 ^ 2 + (Real.exp 1 ^ 2 - 1) / 2)) := by
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := fun v ↦ WithLp.toLp 2 (v 0, v 1)
          invFun := fun z ↦ !₂[z.fst, z.snd]
          left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun z ↦ (WithLp.ofLp_injective 2) (Prod.ext rfl rfl)
          map_add' := fun u v ↦ rfl
          map_smul' := fun c v ↦ rfl }
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; rfl }
  let γ₂ : Measure (WithLp 2 (ℝ × ℝ)) :=
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (WithLp.toLp 2)
  have hγ₂_eq :
      γ₂ = ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map e2 := by
    have hfin2 : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map
        (fun v : Fin 2 → ℝ ↦ (v 0, v 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
      (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq
    dsimp [γ₂]
    rw [← hfin2, Measure.map_map (WithLp.measurable_toLp _ _) (by fun_prop),
      Measure.map_map e2.continuous.measurable (WithLp.measurable_toLp _ _)]
    rfl
  have hγ₂_LSI : γ₂.LogSobolevInequality 1 := by
    rw [hγ₂_eq]
    exact (Measure.LogSobolevInequality.piLp (fun _ : Fin 2 ↦ gaussianReal 0 1) 1
      fun _ ↦ logSobolevInequality_gaussianReal_zero_one).map_linearIsometryEquiv e2
  have hγ₂_prob : IsProbabilityMeasure γ₂ :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp _ _).aemeasurable).mpr
      inferInstance
  let T : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      ((WithLp.fstL 2 ℝ ℝ ℝ).prod
        (Real.exp 1 • WithLp.fstL 2 ℝ ℝ ℝ + Real.sqrt expCouplingVar • WithLp.sndL 2 ℝ ℝ ℝ))
  have hmap_T : expGaussianCoupling = γ₂.map T := by
    dsimp [expGaussianCoupling, γ₂]
    rw [Measure.map_map T.continuous.measurable (WithLp.measurable_toLp _ _)]
    rfl
  set C_mix : ℝ := max (2 * 1) (2 * 1 * Real.exp 1 ^ 2 + (Real.exp 1 ^ 2 - 1) / 2)
  have hC_nn : 0 ≤ C_mix := le_trans (by positivity) (le_max_left _ _)
  have hT_norm : ‖T‖ ^ 2 ≤ C_mix := by
    have hle : ‖T‖ ≤ Real.sqrt C_mix := by
      refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun z ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt hC_nn, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      have hTz2 : (T z).snd = Real.exp 1 * z.fst + Real.sqrt expCouplingVar * z.snd := by
        simp [T, smul_eq_mul]
      rw [show (T z).fst = z.fst from rfl, hTz2]
      simp only [Real.norm_eq_abs, sq_abs]
      have h1 : (Real.exp 1 * z.fst + Real.sqrt expCouplingVar * z.snd) ^ 2 ≤
          2 * (Real.exp 1 * z.fst) ^ 2 + 2 * (Real.sqrt expCouplingVar * z.snd) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp 1 * z.fst - Real.sqrt expCouplingVar * z.snd)]
      rw [mul_pow, mul_pow, Real.sq_sqrt expCouplingVar.coe_nonneg] at h1
      rw [coe_expCouplingVar] at h1 ⊢
      have he1 : 1 ≤ (Real.exp 1 ^ 2 - 1) / 2 := by
        have hgt : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        nlinarith
      have hfst_c : 1 + 2 * Real.exp 1 ^ 2 ≤ C_mix :=
        (by linarith : 1 + 2 * Real.exp 1 ^ 2 ≤ 2 * 1 * Real.exp 1 ^ 2 + (Real.exp 1 ^ 2 - 1) / 2
          ).trans (le_max_right _ _)
      have hsnd_c : Real.exp 1 ^ 2 - 1 ≤ C_mix :=
        (by nlinarith [Real.one_le_exp zero_le_one] :
          Real.exp 1 ^ 2 - 1 ≤ 2 * 1 * Real.exp 1 ^ 2 + (Real.exp 1 ^ 2 - 1) / 2).trans
          (le_max_right _ _)
      nlinarith [sq_nonneg z.fst, sq_nonneg z.snd]
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hC_nn)
  rw [hmap_T]
  exact (hγ₂_LSI.map_continuousLinearMap zero_le_one T).mono (by simpa using hT_norm)

/-- **Sharpness / counterexample to the unsquared `C_0` mixing formula**:
for the 1D Gaussian Markov coupling `(X₀, X₁)` with `X₀ ~ gaussianReal 0 1` (`C_μ = 1`) and
`K(x) = gaussianReal (e x) ((e² - 1)/2)` (`C_0 = e`, `C_loc = (e² - 1)/2`), `expGaussianCoupling`
satisfies `LogSobolevInequality` with the squared-sensitivity constant
`max (2 * 1) (2 * 1 * e² + (e² - 1)/2)`, and **fails** `LogSobolevInequality` both for the
unsquared local-constant expression `max (2 * 1) (2 * 1 * e + (e - 1))` and for the unsquared
`C_0` expression `max (2 * 1) (2 * 1 * e + (e² - 1)/2)`. -/
theorem logSobolevInequality_expGaussianCoupling_and_not_unsquared :
    expGaussianCoupling.LogSobolevInequality
        (max (2 * 1) (2 * 1 * Real.exp 1 ^ 2 + (Real.exp 1 ^ 2 - 1) / 2)) ∧
      ¬ expGaussianCoupling.LogSobolevInequality
        (max (2 * 1) (2 * 1 * Real.exp 1 + (Real.exp 1 - 1))) ∧
      ¬ expGaussianCoupling.LogSobolevInequality
        (max (2 * 1) (2 * 1 * Real.exp 1 + (Real.exp 1 ^ 2 - 1) / 2)) := by
  have he_gt_two : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlower {C : ℝ} (hC : 0 ≤ C) (hLSI : expGaussianCoupling.LogSobolevInequality C) :
      (3 * Real.exp 1 ^ 2 - 1) / 2 ≤ C := by
    have hsnd_norm : ‖WithLp.sndL 2 ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa [one_mul] using WithLp.norm_snd_le (α := ℝ) (β := ℝ) (p := 2) z
    have hmap := hLSI.map_continuousLinearMap hC (WithLp.sndL 2 ℝ ℝ ℝ)
    rw [map_sndL_expGaussianCoupling] at hmap
    let v : ℝ≥0 := ⟨(3 * Real.exp 1 ^ 2 - 1) / 2, by nlinarith [Real.one_le_exp zero_le_one]⟩
    have h1 : (v : ℝ) ≤ ‖WithLp.sndL 2 ℝ ℝ ℝ‖ ^ 2 * C :=
      (logSobolevInequality_gaussianReal_iff 0 v).mp hmap
    have hsq_le : ‖WithLp.sndL 2 ℝ ℝ ℝ‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hsnd_norm 2
    exact h1.trans ((mul_le_mul_of_nonneg_right hsq_le hC).trans_eq (one_mul C))
  refine ⟨logSobolevInequality_expGaussianCoupling, fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · have hle := hlower (le_trans (by positivity) (le_max_left _ _)) hbad
    rw [max_eq_right (by linarith)] at hle
    nlinarith [sq_nonneg (Real.exp 1 - 1)]
  · have hle := hlower (le_trans (by positivity) (le_max_left _ _)) hbad
    rw [max_eq_right (by nlinarith)] at hle
    nlinarith

end GaussianCouplingSharpness

end PaperLib.Probability

end
