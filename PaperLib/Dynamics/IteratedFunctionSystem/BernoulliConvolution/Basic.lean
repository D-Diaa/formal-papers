module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Infinite Bernoulli Convolutions: Self-Similarity, Fourier Products, and Cylinder Geometry

This module develops the symbolic, geometric, and harmonic-analytic foundations of unbiased
infinite Bernoulli convolutions $\mu_r$ under standard Lean axioms, building on
`PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation` and
`PaperLib.MeasureTheory.Geometric.MeasureDimension`:

1. **Rademacher signs, fair Bernoulli sequence measure, and similarity branches**:
   `PaperLib.Dynamics.bernoulliSign`, `PaperLib.Dynamics.fairCoinWeights`,
   `PaperLib.Dynamics.fairBernoulliSeqMeasure`, coordinate independence
   `PaperLib.Dynamics.iIndepFun_bernoulliSign_coord`, centered moments, exact word cylinder mass
   $(2 : \mathbb{R}_{\ge 0}^\infty)^{-|w|}$, and `PaperLib.Dynamics.bernoulliIFS`.
2. **Coding series and parameter derivatives**: `PaperLib.Dynamics.bernoulliCodingMap`,
   `PaperLib.Dynamics.bernoulliCodingDeriv1`, and `PaperLib.Dynamics.bernoulliCodingDeriv2`, joint
   Borel measurability on $\mathbb{R} \times (\mathbb{N} \to \mathrm{Bool})$, joint continuity on
   $(-1, 1) \times (\mathbb{N} \to \mathrm{Bool})$, parameter differentiability (`HasDerivAt`) on
   $(-1, 1)$, and sharp uniform bounds $(1 - r)^{-1}$, $(1 - r)^{-2}$, and $2(1 - r)^{-3}$.
3. **Unbiased infinite Bernoulli convolution**: `PaperLib.Dynamics.bernoulliConvolution`,
   probability measure instance, affine self-similarity for $r \in (0, 1)$, compact support in
   $[-(1 - r)^{-1}, (1 - r)^{-1}]$, integration change of variables, and weak-$*$ continuity on
   $(-1, 1)$.
4. **Characteristic function, infinite cosine product, factorization, and parameter derivative**:
   joint Borel measurability of $(r, \xi) \mapsto \widehat{\mu}_r(\xi)$, unconditional infinite
   cosine product $\widehat{\mu}_r(\xi) = \prod_{n=0}^{\infty} \cos(r^n \xi)$ for $|r| < 1$,
   modulo-$m$ convolution factorization, the cubic omitted-factor cosine bound, parameter
   differentiation $\partial_r \widehat{\mu}_r(\xi)$, and exact evaluation
   $\widehat{\mu}_{1/2}(\xi) = \sin(2\xi)/(2\xi)$ (with uniform law $\frac{1}{4}\lambda|_{[-2, 2]}$)
   at $r = 1/2$.
5. **Level-$m$ cylinders, subcritical separation, dimension drop, and iterated-branch mass**:
   `PaperLib.Dynamics.bernoulliCylinder`, closed-interval and Lebesgue-measure formulas, subcritical
   pairwise gap $\ge \frac{2 r^{m-1}(1 - 2r)}{1 - r}$ and cylinder mass $2^{-|w|}$ for
   $0 < r < 1/2$, subcritical upper Hausdorff dimension bound
   $\overline{\dim}_{\mathrm{H}}(\mu_r) \le \frac{-\log 2}{\log r} < 1$, and full-measure iterated
   branch lower bound $\mu_r(f_b^{[m]}(A)) \ge 2^{-m}$ when $\mu_r(A^c) = 0$ for all $0 < r < 1$.

## Main declarations

- `PaperLib.Dynamics.bernoulliSign`, `PaperLib.Dynamics.fairCoinWeights`,
  `PaperLib.Dynamics.fairBernoulliSeqMeasure`, `PaperLib.Dynamics.iIndepFun_bernoulliSign_coord`,
  `PaperLib.Dynamics.fairBernoulliSeqMeasure_wordCylinder`, `PaperLib.Dynamics.bernoulliIFS`.
- `PaperLib.Dynamics.bernoulliCodingMap`, `PaperLib.Dynamics.bernoulliCodingDeriv1`,
  `PaperLib.Dynamics.bernoulliCodingDeriv2`,
  `PaperLib.Dynamics.continuous_bernoulliCodingMap_uncurry`,
  `PaperLib.Dynamics.hasDerivAt_bernoulliCodingMap`,
  `PaperLib.Dynamics.hasDerivAt_bernoulliCodingDeriv1`,
  `PaperLib.Dynamics.abs_bernoulliCodingMap_le`, `PaperLib.Dynamics.abs_bernoulliCodingDeriv1_le`,
  `PaperLib.Dynamics.abs_bernoulliCodingDeriv2_le`.
- `PaperLib.Dynamics.bernoulliConvolution`,
  `PaperLib.Dynamics.instIsProbabilityMeasureBernoulliConvolution`,
  `PaperLib.Dynamics.isAffineSelfSimilarMeasure_bernoulliConvolution`,
  `PaperLib.Dynamics.bernoulliConvolution_eq_selfSimilar`,
  `PaperLib.Dynamics.bernoulliConvolution_compl_Icc_eq_zero`,
  `PaperLib.Dynamics.continuousOn_integral_bernoulliConvolution`.
- `PaperLib.Dynamics.hasProd_charFun_bernoulliConvolution`,
  `PaperLib.Dynamics.charFun_bernoulliConvolution`,
  `PaperLib.Dynamics.measurable_uncurry_charFun_bernoulliConvolution`,
  `PaperLib.Dynamics.charFun_bernoulliConvolution_pow_prod`,
  `PaperLib.Dynamics.prod_abs_cos_ne_le_sum_sq_charFun_pow_three`,
  `PaperLib.Dynamics.hasDerivAt_charFun_bernoulliConvolution`,
  `PaperLib.Dynamics.charFun_bernoulliConvolution_half`,
  `PaperLib.Dynamics.bernoulliConvolution_half_eq_restrict_volume`.
- `PaperLib.Dynamics.bernoulliCylinder`, `PaperLib.Dynamics.bernoulliCylinder_eq_Icc`,
  `PaperLib.Dynamics.volume_bernoulliCylinder`,
  `PaperLib.Dynamics.dist_ge_of_mem_bernoulliCylinder_of_lt_half`,
  `PaperLib.Dynamics.bernoulliConvolution_bernoulliCylinder_of_lt_half`,
  `PaperLib.Dynamics.le_bernoulliConvolution_image_iterate_bernoulliIFS`,
  `PaperLib.Dynamics.upperMeasureHausdorffDim_bernoulliConvolution_le`,
  `PaperLib.Dynamics.upperMeasureHausdorffDim_bernoulliConvolution_lt_one`.
-/

public section

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Rademacher Signs, Fair Product Measure, and Similarity Branches -/

/-- The Rademacher sign map sending `true` to $1$ and `false` to $-1$. -/
def bernoulliSign (b : Bool) : ℝ := if b then 1 else -1

lemma bernoulliSign_def (b : Bool) : bernoulliSign b = if b then 1 else -1 := by rfl
@[simp, grind =] lemma bernoulliSign_true : bernoulliSign true = 1 := by rfl
@[simp, grind =] lemma bernoulliSign_false : bernoulliSign false = -1 := by rfl
@[simp, grind =] lemma abs_bernoulliSign (b : Bool) : |bernoulliSign b| = 1 := by cases b <;> simp
@[grind =] lemma norm_bernoulliSign (b : Bool) : ‖bernoulliSign b‖ = 1 := by
  rw [Real.norm_eq_abs, abs_bernoulliSign]
@[simp, grind =] lemma sq_bernoulliSign (b : Bool) : bernoulliSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Unbiased fair coin weights assigning probability $1/2$ to each `Bool`. -/
noncomputable def fairCoinWeights : Bool → ℝ := fun _ ↦ (2 : ℝ)⁻¹

lemma fairCoinWeights_def : fairCoinWeights = fun _ ↦ (2 : ℝ)⁻¹ := by rfl
@[simp, grind =] lemma fairCoinWeights_apply (b : Bool) : fairCoinWeights b = (2 : ℝ)⁻¹ := by rfl
lemma fairCoinWeights_pos (b : Bool) : 0 < fairCoinWeights b := by norm_num
lemma sum_fairCoinWeights : ∑ b : Bool, fairCoinWeights b = 1 := by norm_num

private noncomputable def fairCoinSingleMeasure : Measure Bool :=
  ∑ b : Bool, ENNReal.ofReal (fairCoinWeights b) • Measure.dirac b

private lemma fairCoinSingleMeasure_eq_add :
    fairCoinSingleMeasure = ENNReal.ofReal (2 : ℝ)⁻¹ • Measure.dirac false +
      ENNReal.ofReal (2 : ℝ)⁻¹ • Measure.dirac true := by
  rw [fairCoinSingleMeasure, Fintype.sum_bool, add_comm, fairCoinWeights_apply,
    fairCoinWeights_apply]

private instance instIsProbabilityMeasureFairCoinSingle :
    IsProbabilityMeasure fairCoinSingleMeasure := by
  refine ⟨?_⟩; rw [fairCoinSingleMeasure_eq_add]
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one, ← two_mul]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]; norm_num

private lemma fairCoinSingleMeasure_singleton (b : Bool) :
    fairCoinSingleMeasure ({b} : Set Bool) = ENNReal.ofReal (2 : ℝ)⁻¹ := by
  rw [fairCoinSingleMeasure_eq_add]
  cases b <;> simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]

/-- The fair i.i.d. Bernoulli sequence measure $\bigotimes_{n \in \mathbb{N}}
(\frac{1}{2}\delta_{\mathrm{false}} + \frac{1}{2}\delta_{\mathrm{true}})$ on
$\mathbb{N} \to \mathrm{Bool}$. -/
noncomputable def fairBernoulliSeqMeasure : Measure (ℕ → Bool) :=
  bernoulliSymMeasure fairCoinWeights

lemma fairBernoulliSeqMeasure_def :
    fairBernoulliSeqMeasure = bernoulliSymMeasure fairCoinWeights := by rfl

instance instIsProbabilityMeasureFairBernoulliSeqMeasure :
    IsProbabilityMeasure fairBernoulliSeqMeasure := by
  rw [fairBernoulliSeqMeasure_def, bernoulliSymMeasure_def]
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ fairCoinSingleMeasure); infer_instance

private lemma map_eval_fairBernoulliSeqMeasure (n : ℕ) :
    fairBernoulliSeqMeasure.map (fun ω : ℕ → Bool ↦ ω n) = fairCoinSingleMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairCoinSingleMeasure) n

private lemma integral_fairCoinSingleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂fairCoinSingleMeasure = (2 : ℝ)⁻¹ • g false + (2 : ℝ)⁻¹ • g true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]
  simp [measureReal_def, fairCoinSingleMeasure_singleton]

private lemma integral_coord_fairBernoulliSeqMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ) (g : Bool → E) :
    ∫ ω, g (ω n) ∂fairBernoulliSeqMeasure = (2 : ℝ)⁻¹ • g false + (2 : ℝ)⁻¹ • g true := by
  rw [← integral_map (measurable_pi_apply n).aemeasurable
    continuous_of_discreteTopology.aestronglyMeasurable, map_eval_fairBernoulliSeqMeasure,
    integral_fairCoinSingleMeasure]

/-- Under `PaperLib.Dynamics.fairBernoulliSeqMeasure`, the Rademacher coordinate variables
$\omega \mapsto \varepsilon(\omega_n)$ are mutually independent. -/
theorem iIndepFun_bernoulliSign_coord :
    ProbabilityTheory.iIndepFun (fun n (ω : ℕ → Bool) ↦ bernoulliSign (ω n))
      fairBernoulliSeqMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinSingleMeasure) (fun _ ↦ Measurable.of_discrete)

/-- Each Rademacher coordinate has mean $0$ under `PaperLib.Dynamics.fairBernoulliSeqMeasure`. -/
theorem integral_bernoulliSign_coord (n : ℕ) :
    ∫ ω, bernoulliSign (ω n) ∂fairBernoulliSeqMeasure = 0 := by
  rw [integral_coord_fairBernoulliSeqMeasure]; norm_num

/-- Every finite word cylinder $[w] \subseteq (\mathbb{N} \to \mathrm{Bool})$ has exact fair
Bernoulli measure $2^{-|w|}$. -/
theorem fairBernoulliSeqMeasure_wordCylinder (w : Word Bool) :
    fairBernoulliSeqMeasure (PiNat.wordCylinder w) = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  rw [fairBernoulliSeqMeasure_def,
    bernoulliSymMeasure_wordCylinder (fun b ↦ (fairCoinWeights_pos b).le) sum_fairCoinWeights,
    fairCoinWeights_def, wordProd_const, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- The two-branch Bernoulli similarity IFS $f_b(x) = r x + \varepsilon(b)$ on $\mathbb{R}$. -/
def bernoulliIFS (r : ℝ) : Bool → ℝ → ℝ := affineSimIFS (fun _ ↦ r) bernoulliSign

lemma bernoulliIFS_def (r : ℝ) : bernoulliIFS r = affineSimIFS (fun _ ↦ r) bernoulliSign := by rfl
@[simp, grind =] lemma bernoulliIFS_apply (r : ℝ) (b : Bool) (x : ℝ) :
    bernoulliIFS r b x = r * x + bernoulliSign b := by rfl
@[grind =] lemma bernoulliIFS_true (r x : ℝ) : bernoulliIFS r true x = r * x + 1 := by rfl
@[grind =] lemma bernoulliIFS_false (r x : ℝ) : bernoulliIFS r false x = r * x - 1 := by
  simp [sub_eq_add_neg]

/-! ### Section 2: Coding Series and Parameter Derivatives -/

/-- The Bernoulli coding series $X(r, \omega) = \sum_{n=0}^{\infty} \varepsilon(\omega_n) r^n$. -/
noncomputable def bernoulliCodingMap (r : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, bernoulliSign (ω n) * r ^ n

lemma bernoulliCodingMap_def (r : ℝ) (ω : ℕ → Bool) :
    bernoulliCodingMap r ω = ∑' n : ℕ, bernoulliSign (ω n) * r ^ n := by rfl

/-- `PaperLib.Dynamics.bernoulliCodingMap r` agrees with `Dynamics.affineSimCodingMap` for
homogeneous
contraction $r$ and translations `PaperLib.Dynamics.bernoulliSign`. -/
theorem bernoulliCodingMap_eq_affineSimCodingMap (r : ℝ) :
    bernoulliCodingMap r = affineSimCodingMap (fun _ : Bool ↦ r) bernoulliSign := by
  ext ω; simp [bernoulliCodingMap_def, affineSimCodingMap_def]

/-- For $|r| < 1$ and every $\omega : \mathbb{N} \to \mathrm{Bool}$, the coding series
$\sum_{n=0}^{\infty} \varepsilon(\omega_n) r^n$ is summable. -/
theorem summable_bernoulliCoding {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    Summable (fun n : ℕ ↦ bernoulliSign (ω n) * r ^ n) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg r) hr) fun n ↦ by simp

private lemma not_summable_of_one_le_norm {f : ℕ → ℝ} (hf : ∀ n, 1 ≤ ‖f n‖) : ¬ Summable f := by
  intro hs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.norm.tendsto_atTop_zero (1 / 2) (by norm_num)
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1; linarith [hf N]

private lemma measurable_tsum_bernoulli (c : ℕ → ℝ) (k : ℕ → ℕ) (hc : ∀ n, 1 ≤ c n)
    (hsum : ∀ {r : ℝ}, |r| < 1 → ∀ ω : ℕ → Bool,
      Summable (fun n ↦ c n * bernoulliSign (ω (k n)) * r ^ n)) :
    Measurable (fun p : ℝ × (ℕ → Bool) ↦ ∑' n : ℕ, c n * bernoulliSign (p.2 (k n)) * p.1 ^ n) := by
  let S : Set (ℝ × (ℕ → Bool)) := {p | |p.1| < 1}
  have hS : MeasurableSet S := (measurable_norm.comp measurable_fst) measurableSet_Iio
  let g : ℕ → ℝ × (ℕ → Bool) → ℝ := fun N p ↦ S.indicator
    (fun q ↦ ∑ n ∈ Finset.range N, c n * bernoulliSign (q.2 (k n)) * q.1 ^ n) p
  have hg_meas : ∀ N, Measurable (g N) := fun N ↦
    Measurable.indicator (Finset.measurable_sum _ fun n _ ↦ (measurable_const.mul
      ((Measurable.of_discrete (f := bernoulliSign)).comp ((measurable_pi_apply (k n)).comp
        measurable_snd))).mul (measurable_fst.pow_const n)) hS
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : |p.1| < 1
  · simp only [g, Set.indicator_of_mem (show p ∈ S from hp)]
    exact (hsum hp p.2).hasSum.tendsto_sum_nat
  · simp only [g, Set.indicator_of_notMem (show p ∉ S from hp)]
    have hzero : (∑' n : ℕ, c n * bernoulliSign (p.2 (k n)) * p.1 ^ n) = 0 :=
      tsum_eq_zero_of_not_summable <| not_summable_of_one_le_norm fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans (hc n)),
          abs_bernoulliSign, mul_one, abs_pow]
        exact one_le_mul_of_one_le_of_one_le (hc n) (one_le_pow₀ (not_lt.mp hp))
    rw [hzero]; exact tendsto_const_nhds

/-- Joint Borel measurability of `(r, ω) ↦ bernoulliCodingMap r ω` on all of
$\mathbb{R} \times (\mathbb{N} \to \mathrm{Bool})$. -/
theorem measurable_uncurry_bernoulliCodingMap :
    Measurable (fun p : ℝ × (ℕ → Bool) ↦ bernoulliCodingMap p.1 p.2) := by
  simpa [bernoulliCodingMap_def] using measurable_tsum_bernoulli (fun _ ↦ 1) id
    (fun _ ↦ le_rfl) fun hr ω ↦ by simpa using summable_bernoulliCoding hr ω

/-- For every $r \in \mathbb{R}$ (including $|r| \ge 1$), `PaperLib.Dynamics.bernoulliCodingMap r`
is Borel
measurable. -/
theorem measurable_bernoulliCodingMap (r : ℝ) : Measurable (bernoulliCodingMap r) :=
  measurable_uncurry_bernoulliCodingMap.comp (measurable_const.prodMk measurable_id)

/-- Joint continuity of `(r, ω) ↦ bernoulliCodingMap r ω` on
$(-1, 1) \times (\mathbb{N} \to \mathrm{Bool})$. -/
theorem continuous_bernoulliCodingMap_uncurry :
    Continuous (fun p : Set.Ioo (-1 : ℝ) 1 × (ℕ → Bool) ↦ bernoulliCodingMap p.1.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨⟨r₀, hr₀⟩, ω₀⟩
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between (abs_lt.mpr hr₀)
  have hρ0 : 0 ≤ ρ := (abs_nonneg r₀).trans hρ_gt.le
  let U : Set (Set.Ioo (-1 : ℝ) 1 × (ℕ → Bool)) := {p | |p.1.1| < ρ}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  have hcont_U : Continuous (U.domRestrict fun p : Set.Ioo (-1 : ℝ) 1 × (ℕ → Bool) ↦
      bernoulliCodingMap p.1.1 p.2) := by
    refine continuous_tsum (fun n ↦ ?_) (summable_geometric_of_lt_one hρ0 hρ_lt) (fun n q ↦ ?_)
    · exact ((continuous_of_discreteTopology (f := bernoulliSign)).comp ((continuous_apply n).comp
        (continuous_snd.comp continuous_subtype_val))).mul
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).pow n)
    · rw [Real.norm_eq_abs, abs_mul, abs_bernoulliSign, one_mul, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) q.2.le n
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_U).continuousAt (hU_open.mem_nhds hρ_gt)

/-- Continuity of $r \mapsto X(r, \omega)$ on $(-1, 1)$ for each fixed $\omega$. -/
theorem continuousOn_bernoulliCodingMap_param (ω : ℕ → Bool) :
    ContinuousOn (fun r : ℝ ↦ bernoulliCodingMap r ω) (Set.Ioo (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_bernoulliCodingMap_uncurry.comp (continuous_id.prodMk continuous_const)

/-- Uniform bound $|X(r, \omega)| \le (1 - |r|)^{-1}$ for $|r| < 1$. -/
theorem abs_bernoulliCodingMap_le_inv_one_sub_abs {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    |bernoulliCodingMap r ω| ≤ (1 - |r|)⁻¹ := by
  rw [bernoulliCodingMap_def, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, bernoulliSign (ω n) * r ^ n‖
      ≤ ∑' n : ℕ, ‖bernoulliSign (ω n) * r ^ n‖ :=
        norm_tsum_le_tsum_norm (summable_bernoulliCoding hr ω).norm
    _ = ∑' n : ℕ, |r| ^ n := by simp
    _ = (1 - |r|)⁻¹ := tsum_geometric_of_lt_one (abs_nonneg r) hr

/-- Uniform bound $|X(r, \omega)| \le (1 - r)^{-1}$ for $0 \le r < 1$. -/
theorem abs_bernoulliCodingMap_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ω : ℕ → Bool) :
    |bernoulliCodingMap r ω| ≤ (1 - r)⁻¹ := by
  have h := abs_bernoulliCodingMap_le_inv_one_sub_abs (r := r) (by rwa [abs_of_nonneg hr0]) ω
  rwa [abs_of_nonneg hr0] at h

/-- Every coded point $X(r, \omega)$ for $0 \le r < 1$ lies in $[-(1 - r)^{-1}, (1 - r)^{-1}]$. -/
theorem bernoulliCodingMap_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ω : ℕ → Bool) :
    bernoulliCodingMap r ω ∈ Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹ :=
  abs_le.mp (abs_bernoulliCodingMap_le hr0 hr1 ω)

/-- First formal parameter derivative
$X^{(1)}(r, \omega) = \sum_{m=0}^{\infty} (m + 1) \varepsilon(\omega_{m+1}) r^m$. -/
noncomputable def bernoulliCodingDeriv1 (r : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * r ^ m

lemma bernoulliCodingDeriv1_def (r : ℝ) (ω : ℕ → Bool) :
    bernoulliCodingDeriv1 r ω =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * r ^ m := by rfl

/-- Second formal parameter derivative
$X^{(2)}(r, \omega) = \sum_{m=0}^{\infty} (m + 2)(m + 1) \varepsilon(\omega_{m+2}) r^m$. -/
noncomputable def bernoulliCodingDeriv2 (r : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * r ^ m

lemma bernoulliCodingDeriv2_def (r : ℝ) (ω : ℕ → Bool) :
    bernoulliCodingDeriv2 r ω =
      ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * r ^ m := by rfl

private lemma hasSum_succ_mul_geometric {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ρ ^ m) ((1 - ρ)⁻¹ ^ 2) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  simpa [Nat.choose_one_right, one_div, inv_pow] using h

private lemma hasSum_succ_succ_mul_geometric {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ρ ^ m)
      (2 * (1 - ρ)⁻¹ ^ 3) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).mul_left 2
  convert h using 1
  · ext m
    have hc : ((m + 2).choose 2 : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
      rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
      have heven : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      rw [Nat.cast_div heven (by norm_num)]; push_cast; ring
    rw [← mul_assoc, hc]; ring
  · rw [one_div, inv_pow]

theorem summable_bernoulliCodingDeriv1 {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * r ^ m) :=
  Summable.of_norm_bounded (hasSum_succ_mul_geometric (abs_nonneg r) hr).summable fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_bernoulliSign, mul_one, abs_pow]

theorem summable_bernoulliCodingDeriv2 {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    Summable (fun m : ℕ ↦
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * r ^ m) :=
  Summable.of_norm_bounded (hasSum_succ_succ_mul_geometric (abs_nonneg r) hr).summable fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_bernoulliSign, mul_one, abs_pow]

/-- Joint Borel measurability of `(r, ω) ↦ bernoulliCodingDeriv1 r ω`. -/
theorem measurable_uncurry_bernoulliCodingDeriv1 :
    Measurable (fun p : ℝ × (ℕ → Bool) ↦ bernoulliCodingDeriv1 p.1 p.2) :=
  measurable_tsum_bernoulli (fun m ↦ ((m + 1 : ℕ) : ℝ)) (· + 1)
    (fun m ↦ by exact_mod_cast Nat.succ_pos m) fun hr ω ↦ summable_bernoulliCodingDeriv1 hr ω

/-- Borel measurability of `PaperLib.Dynamics.bernoulliCodingDeriv1 r` for all $r \in \mathbb{R}$.
-/
theorem measurable_bernoulliCodingDeriv1 (r : ℝ) : Measurable (bernoulliCodingDeriv1 r) :=
  measurable_uncurry_bernoulliCodingDeriv1.comp (measurable_const.prodMk measurable_id)

/-- Joint Borel measurability of `(r, ω) ↦ bernoulliCodingDeriv2 r ω`. -/
theorem measurable_uncurry_bernoulliCodingDeriv2 :
    Measurable (fun p : ℝ × (ℕ → Bool) ↦ bernoulliCodingDeriv2 p.1 p.2) :=
  measurable_tsum_bernoulli (fun m ↦ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) (· + 2)
    (fun m ↦ one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos (m + 1))
      (by exact_mod_cast Nat.succ_pos m))
    fun hr ω ↦ summable_bernoulliCodingDeriv2 hr ω

/-- Borel measurability of `PaperLib.Dynamics.bernoulliCodingDeriv2 r` for all $r \in \mathbb{R}$.
-/
theorem measurable_bernoulliCodingDeriv2 (r : ℝ) : Measurable (bernoulliCodingDeriv2 r) :=
  measurable_uncurry_bernoulliCodingDeriv2.comp (measurable_const.prodMk measurable_id)

/-- Parameter derivative $\partial_t X(t, \omega)|_{t = r} = X^{(1)}(r, \omega)$ for $|r| < 1$. -/
theorem hasDerivAt_bernoulliCodingMap {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    HasDerivAt (fun t : ℝ ↦ bernoulliCodingMap t ω) (bernoulliCodingDeriv1 r ω) r := by
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hr
  have hρ0 : 0 ≤ ρ := (abs_nonneg r).trans hρ_gt.le
  have hρ_pos : 0 < ρ := (abs_nonneg r).trans_lt hρ_gt
  have hsplit : (fun t : ℝ ↦ bernoulliCodingMap t ω) =ᶠ[𝓝 r]
      fun t : ℝ ↦ bernoulliSign (ω 0) + ∑' m : ℕ, bernoulliSign (ω (m + 1)) * t ^ (m + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hr)] with t ht
    rw [bernoulliCodingMap_def, (summable_bernoulliCoding (abs_lt.mpr ht) ω).tsum_eq_zero_add]
    simp
  have hd_tail : HasDerivAt (fun t : ℝ ↦ ∑' m : ℕ, bernoulliSign (ω (m + 1)) * t ^ (m + 1))
      (bernoulliCodingDeriv1 r ω) r := by
    rw [bernoulliCodingDeriv1_def]
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun m t ↦ bernoulliSign (ω (m + 1)) * t ^ (m + 1))
      (g' := fun m t ↦ ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * t ^ m)
      (t := Set.Ioo (-ρ) ρ) (y₀ := (0 : ℝ))
      (hasSum_succ_mul_geometric hρ0 hρ_lt).summable isOpen_Ioo isPreconnected_Ioo
      (fun m y _ ↦ ?_) (fun m y hy ↦ ?_) ⟨neg_lt_zero.mpr hρ_pos, hρ_pos⟩ ?_ (abs_lt.mp hρ_gt)
    · convert (hasDerivAt_pow (m + 1) y).const_mul (bernoulliSign (ω (m + 1))) using 1
      push_cast; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_bernoulliSign, mul_one, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le m)
        (Nat.cast_nonneg _)
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
  exact (hd_tail.const_add (bernoulliSign (ω 0))).congr_of_eventuallyEq hsplit

/-- Parameter derivative $\partial_t X^{(1)}(t, \omega)|_{t = r} = X^{(2)}(r, \omega)$ for
$|r| < 1$. -/
theorem hasDerivAt_bernoulliCodingDeriv1 {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    HasDerivAt (fun t : ℝ ↦ bernoulliCodingDeriv1 t ω) (bernoulliCodingDeriv2 r ω) r := by
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hr
  have hρ0 : 0 ≤ ρ := (abs_nonneg r).trans hρ_gt.le
  have hρ_pos : 0 < ρ := (abs_nonneg r).trans_lt hρ_gt
  have hsplit : (fun t : ℝ ↦ bernoulliCodingDeriv1 t ω) =ᶠ[𝓝 r] fun t : ℝ ↦
      bernoulliSign (ω 1) +
        ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * t ^ (m + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hr)] with t ht
    rw [bernoulliCodingDeriv1_def,
      (summable_bernoulliCodingDeriv1 (abs_lt.mpr ht) ω).tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]
  have hd_tail : HasDerivAt
      (fun t : ℝ ↦ ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * t ^ (m + 1))
      (bernoulliCodingDeriv2 r ω) r := by
    rw [bernoulliCodingDeriv2_def]
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun m t ↦ ((m + 2 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * t ^ (m + 1))
      (g' := fun m t ↦ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * t ^ m)
      (t := Set.Ioo (-ρ) ρ) (y₀ := (0 : ℝ))
      (hasSum_succ_succ_mul_geometric hρ0 hρ_lt).summable isOpen_Ioo isPreconnected_Ioo
      (fun m y _ ↦ ?_) (fun m y hy ↦ ?_) ⟨neg_lt_zero.mpr hρ_pos, hρ_pos⟩ ?_ (abs_lt.mp hρ_gt)
    · convert (hasDerivAt_pow (m + 1) y).const_mul
        (((m + 2 : ℕ) : ℝ) * bernoulliSign (ω (m + 2))) using 1
      push_cast; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _), abs_bernoulliSign, mul_one, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le m)
        (by positivity)
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
  exact (hd_tail.const_add (bernoulliSign (ω 1))).congr_of_eventuallyEq hsplit

/-- Uniform bound $|X^{(1)}(r, \omega)| \le (1 - |r|)^{-2}$ for $|r| < 1$. -/
theorem abs_bernoulliCodingDeriv1_le_inv_one_sub_abs {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    |bernoulliCodingDeriv1 r ω| ≤ (1 - |r|)⁻¹ ^ 2 := by
  rw [bernoulliCodingDeriv1_def, ← Real.norm_eq_abs]
  calc ‖∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * r ^ m‖
      ≤ ∑' m : ℕ, ‖((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * r ^ m‖ :=
        norm_tsum_le_tsum_norm (summable_bernoulliCodingDeriv1 hr ω).norm
    _ = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * |r| ^ m := by
        congr 1; ext m; rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_bernoulliSign, mul_one, abs_pow]
    _ = (1 - |r|)⁻¹ ^ 2 := (hasSum_succ_mul_geometric (abs_nonneg r) hr).tsum_eq

/-- Uniform bound $|X^{(1)}(r, \omega)| \le (1 - r)^{-2}$ for $0 \le r < 1$. -/
theorem abs_bernoulliCodingDeriv1_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ω : ℕ → Bool) :
    |bernoulliCodingDeriv1 r ω| ≤ (1 - r)⁻¹ ^ 2 := by
  have h := abs_bernoulliCodingDeriv1_le_inv_one_sub_abs (r := r) (by rwa [abs_of_nonneg hr0]) ω
  rwa [abs_of_nonneg hr0] at h

/-- Uniform bound $|X^{(2)}(r, \omega)| \le 2(1 - |r|)^{-3}$ for $|r| < 1$. -/
theorem abs_bernoulliCodingDeriv2_le_inv_one_sub_abs {r : ℝ} (hr : |r| < 1) (ω : ℕ → Bool) :
    |bernoulliCodingDeriv2 r ω| ≤ 2 * (1 - |r|)⁻¹ ^ 3 := by
  rw [bernoulliCodingDeriv2_def, ← Real.norm_eq_abs]
  calc ‖∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * r ^ m‖
      ≤ ∑' m : ℕ, ‖((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 2)) * r ^ m‖ :=
        norm_tsum_le_tsum_norm (summable_bernoulliCodingDeriv2 hr ω).norm
    _ = ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * |r| ^ m := by
        congr 1; ext m; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          abs_bernoulliSign, mul_one, abs_pow]
    _ = 2 * (1 - |r|)⁻¹ ^ 3 := (hasSum_succ_succ_mul_geometric (abs_nonneg r) hr).tsum_eq

/-- Uniform bound $|X^{(2)}(r, \omega)| \le 2(1 - r)^{-3}$ for $0 \le r < 1$. -/
theorem abs_bernoulliCodingDeriv2_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ω : ℕ → Bool) :
    |bernoulliCodingDeriv2 r ω| ≤ 2 * (1 - r)⁻¹ ^ 3 := by
  have h := abs_bernoulliCodingDeriv2_le_inv_one_sub_abs (r := r) (by rwa [abs_of_nonneg hr0]) ω
  rwa [abs_of_nonneg hr0] at h

/-! ### Section 3: Unbiased Infinite Bernoulli Convolution Measure -/

/-- The unbiased infinite Bernoulli convolution $\mu_r = X(r, \cdot)_{*} \mathbb{P}$ on
$\mathbb{R}$. -/
noncomputable def bernoulliConvolution (r : ℝ) : Measure ℝ :=
  fairBernoulliSeqMeasure.map (bernoulliCodingMap r)

lemma bernoulliConvolution_def (r : ℝ) :
    bernoulliConvolution r = fairBernoulliSeqMeasure.map (bernoulliCodingMap r) := by rfl

/-- `PaperLib.Dynamics.bernoulliConvolution r` coincides with `Dynamics.bernoulliSelfSimilarMeasure`
for
homogeneous contraction $r$, translations `bernoulliSign`, and weights `fairCoinWeights`. -/
theorem bernoulliConvolution_eq_bernoulliSelfSimilarMeasure (r : ℝ) :
    bernoulliConvolution r =
      bernoulliSelfSimilarMeasure (fun _ : Bool ↦ r) bernoulliSign fairCoinWeights := by
  rw [bernoulliConvolution_def, bernoulliSelfSimilarMeasure_def, fairBernoulliSeqMeasure_def,
    bernoulliCodingMap_eq_affineSimCodingMap]

/-- `PaperLib.Dynamics.bernoulliConvolution r` is unconditionally a Borel probability measure for
every
$r \in \mathbb{R}$. -/
instance instIsProbabilityMeasureBernoulliConvolution (r : ℝ) :
    IsProbabilityMeasure (bernoulliConvolution r) := by
  rw [bernoulliConvolution_def,
    Measure.isProbabilityMeasure_map_iff (measurable_bernoulliCodingMap r).aemeasurable]
  infer_instance

/-- For $0 < r < 1$, `PaperLib.Dynamics.bernoulliConvolution r` is an affine self-similar
probability
measure for `(fun _ ↦ r, bernoulliSign, fairCoinWeights)`. -/
theorem isAffineSelfSimilarMeasure_bernoulliConvolution {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsAffineSelfSimilarMeasure (fun _ : Bool ↦ r) bernoulliSign fairCoinWeights
      (bernoulliConvolution r) := by
  rw [bernoulliConvolution_eq_bernoulliSelfSimilarMeasure]
  exact isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure (fun _ ↦ hr0) (fun _ ↦ hr1)
    fairCoinWeights_pos sum_fairCoinWeights

/-- Self-similarity equation
$\mu_r = \frac{1}{2}(f_{\mathrm{false}})_{*}\mu_r + \frac{1}{2}(f_{\mathrm{true}})_{*}\mu_r$ for
$0 < r < 1$. -/
theorem bernoulliConvolution_eq_selfSimilar {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    bernoulliConvolution r =
      ENNReal.ofReal (2⁻¹ : ℝ) • (bernoulliConvolution r).map (bernoulliIFS r false) +
        ENNReal.ofReal (2⁻¹ : ℝ) • (bernoulliConvolution r).map (bernoulliIFS r true) := by
  have hss := (isAffineSelfSimilarMeasure_bernoulliConvolution hr0 hr1).eq_sum_map
  rw [Fintype.sum_bool, add_comm] at hss; simpa [bernoulliIFS_def, fairCoinWeights_apply] using hss

/-- For $0 \le r < 1$, `PaperLib.Dynamics.bernoulliConvolution r` assigns zero mass to the
complement of
$[-(1 - r)^{-1}, (1 - r)^{-1}]$. -/
theorem bernoulliConvolution_compl_Icc_eq_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bernoulliConvolution r (Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹)ᶜ = 0 := by
  rw [bernoulliConvolution_def,
    Measure.map_apply (measurable_bernoulliCodingMap r) measurableSet_Icc.compl,
    show bernoulliCodingMap r ⁻¹' (Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹)ᶜ = ∅ by
      ext ω; simp [bernoulliCodingMap_mem_Icc hr0 hr1 ω],
    measure_empty]

/-- Change-of-variables formula for integrating against `PaperLib.Dynamics.bernoulliConvolution r`.
-/
theorem integral_bernoulliConvolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) {φ : ℝ → E} (hφ : AEStronglyMeasurable φ (bernoulliConvolution r)) :
    ∫ x, φ x ∂bernoulliConvolution r =
      ∫ ω, φ (bernoulliCodingMap r ω) ∂fairBernoulliSeqMeasure :=
  integral_map (measurable_bernoulliCodingMap r).aemeasurable hφ

/-- Weak-$*$ continuity: for every continuous $\varphi : \mathbb{R} \to \mathbb{R}$, the map
$r \mapsto \int \varphi \, d\mu_r$ is continuous on $(-1, 1)$. -/
theorem continuousOn_integral_bernoulliConvolution {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ContinuousOn (fun r : ℝ ↦ ∫ x, φ x ∂bernoulliConvolution r) (Set.Ioo (-1 : ℝ) 1) := by
  rw [show (fun r : ℝ ↦ ∫ x, φ x ∂bernoulliConvolution r) =
      fun r : ℝ ↦ ∫ ω, φ (bernoulliCodingMap r ω) ∂fairBernoulliSeqMeasure from
    funext fun r ↦ integral_bernoulliConvolution r hφ.aestronglyMeasurable]
  intro r₀ hr₀; refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between (abs_lt.mpr hr₀)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-(1 - ρ)⁻¹) (1 - ρ)⁻¹) hφ.continuousOn
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (Eventually.of_forall fun r ↦
      (hφ.measurable.comp (measurable_bernoulliCodingMap r)).aestronglyMeasurable) ?_
    (integrable_const M) (Eventually.of_forall fun ω ↦ (hφ.tendsto _).comp <|
      (continuousOn_bernoulliCodingMap_param ω).continuousAt (isOpen_Ioo.mem_nhds hr₀))
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hρ_gt)] with r hr
  refine Eventually.of_forall fun ω ↦ hM (bernoulliCodingMap r ω) (abs_le.mp ?_)
  exact (abs_bernoulliCodingMap_le_inv_one_sub_abs ((abs_lt.mpr hr).trans hρ_lt) ω).trans
    (inv_anti₀ (by linarith) (by linarith [abs_lt.mpr hr]))

/-! ### Section 4: Characteristic Function, Infinite Cosine Product, Factorization & Derivative -/

private lemma charFun_bernoulliConvolution_eq_integral (r ξ : ℝ) :
    charFun (bernoulliConvolution r) ξ =
      ∫ ω, Complex.exp (((bernoulliCodingMap r ω * ξ : ℝ) : ℂ) * Complex.I)
        ∂fairBernoulliSeqMeasure := by
  rw [charFun_apply_real, integral_bernoulliConvolution r (by fun_prop)]; congr 1; ext ω; push_cast
  ring_nf

/-- Joint Borel measurability of `(r, ξ) ↦ charFun (bernoulliConvolution r) ξ` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_uncurry_charFun_bernoulliConvolution :
    Measurable (fun p : ℝ × ℝ ↦ charFun (bernoulliConvolution p.1) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ charFun (bernoulliConvolution p.1) p.2) = fun p : ℝ × ℝ ↦ ∫ ω,
      Complex.exp (((bernoulliCodingMap p.1 ω * p.2 : ℝ) : ℂ) * Complex.I)
        ∂fairBernoulliSeqMeasure from
    funext fun ⟨r, ξ⟩ ↦ charFun_bernoulliConvolution_eq_integral r ξ]
  have hm : Measurable (fun q : (ℝ × ℝ) × (ℕ → Bool) ↦
      Complex.exp (((bernoulliCodingMap q.1.1 q.2 * q.1.2 : ℝ) : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((measurable_uncurry_bernoulliCodingMap.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (measurable_snd.comp measurable_fst))).mul measurable_const)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma one_sub_cos_le_sq (u : ℝ) : 0 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u ^ 2 := by
  refine ⟨by linarith [Real.cos_le_one u], ?_⟩
  have hc := Real.cos_two_mul_eq_one_sub (u / 2); rw [show 2 * (u / 2) = u by ring] at hc
  nlinarith [sq_le_sq.mpr (Real.abs_sin_le_abs (x := u / 2))]

/-- For $|r| < 1$ and $\xi \in \mathbb{R}$, the infinite product $\prod_{n=0}^{\infty}
\cos(r^n \xi)$ is unconditionally multipliable in $\mathbb{R}$. -/
theorem multipliable_cos_bernoulli {r : ℝ} (hr : |r| < 1) (ξ : ℝ) :
    Multipliable (fun n : ℕ ↦ Real.cos (r ^ n * ξ)) := by
  have hr2 : r ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
  have hsum : Summable (fun n : ℕ ↦ ‖1 - Real.cos (r ^ n * ξ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (ξ ^ 2))
    obtain ⟨h0, hle⟩ := one_sub_cos_le_sq (r ^ n * ξ)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle.trans_eq (by ring)
  simpa using multipliable_one_sub_of_summable (R := ℝ) hsum

private lemma integral_bernoulliSign_cexp (n : ℕ) (u : ℝ) :
    ∫ ω, Complex.exp (((bernoulliSign (ω n) * u : ℝ) : ℂ) * Complex.I)
      ∂fairBernoulliSeqMeasure = (Real.cos u : ℂ) := by
  rw [integral_coord_fairBernoulliSeqMeasure n
    (fun b ↦ Complex.exp (((bernoulliSign b * u : ℝ) : ℂ) * Complex.I))]
  simp only [bernoulliSign_false, bernoulliSign_true, one_mul, Complex.ofReal_neg,
    neg_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_cos]
  rw [show -((u : ℂ) * Complex.I) = ((-u : ℂ) * Complex.I) by ring,
    show -(u : ℂ) * Complex.I = ((-u : ℂ) * Complex.I) by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma integral_bernoulliSign_mul_cexp (n : ℕ) (u : ℝ) :
    ∫ ω, (bernoulliSign (ω n) : ℂ) *
        Complex.exp (((bernoulliSign (ω n) * u : ℝ) : ℂ) * Complex.I)
      ∂fairBernoulliSeqMeasure = Complex.I * (Real.sin u : ℂ) := by
  rw [integral_coord_fairBernoulliSeqMeasure n
    (fun b ↦ (bernoulliSign b : ℂ) * Complex.exp (((bernoulliSign b * u : ℝ) : ℂ) * Complex.I))]
  simp only [bernoulliSign_false, bernoulliSign_true, one_mul, Complex.ofReal_neg,
    Complex.ofReal_one, neg_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    Complex.ofReal_sin]
  rw [show -((u : ℂ) * Complex.I) = ((-u : ℂ) * Complex.I) by ring,
    show -(u : ℂ) * Complex.I = ((-u : ℂ) * Complex.I) by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma integral_prod_coord_fairBernoulliSeqMeasure {s : Finset ℕ} (g : ℕ → ℝ → ℂ)
    (hg : ∀ k, Measurable (g k)) :
    ∫ ω, (∏ k ∈ s, g k (bernoulliSign (ω k))) ∂fairBernoulliSeqMeasure =
      ∏ k ∈ s, ∫ ω, g k (bernoulliSign (ω k)) ∂fairBernoulliSeqMeasure := by
  have hind : ProbabilityTheory.iIndepFun
      (fun (k : s) (ω : ℕ → Bool) ↦ g k.1 (bernoulliSign (ω k.1))) fairBernoulliSeqMeasure :=
    (iIndepFun_bernoulliSign_coord.precomp Subtype.coe_injective).comp (fun k ↦ g k.1)
      (fun k ↦ hg k.1)
  have hm : ∀ k : s, AEStronglyMeasurable (fun ω : ℕ → Bool ↦ g k.1 (bernoulliSign (ω k.1)))
      fairBernoulliSeqMeasure := fun k ↦ ((hg k.1).comp ((Measurable.of_discrete
        (f := bernoulliSign)).comp (measurable_pi_apply k.1))).aestronglyMeasurable
  have hprod := hind.integral_fun_prod_eq_prod_integral hm
  have hlhs : (fun ω : ℕ → Bool ↦ ∏ k : s, g k.1 (bernoulliSign (ω k.1))) =
      fun ω ↦ ∏ k ∈ s, g k (bernoulliSign (ω k)) := by
    ext ω; rw [Finset.univ_eq_attach, Finset.prod_attach s (fun k ↦ g k (bernoulliSign (ω k)))]
  have hrhs : (∏ k : s, ∫ ω, g k.1 (bernoulliSign (ω k.1)) ∂fairBernoulliSeqMeasure) =
      ∏ k ∈ s, ∫ ω, g k (bernoulliSign (ω k)) ∂fairBernoulliSeqMeasure := by
    rw [Finset.univ_eq_attach,
      Finset.prod_attach s (fun k ↦ ∫ ω, g k (bernoulliSign (ω k)) ∂fairBernoulliSeqMeasure)]
  rwa [hlhs, hrhs] at hprod

/-- Real infinite-product representation of the characteristic function of
`PaperLib.Dynamics.bernoulliConvolution r` for $|r| < 1$. -/
theorem hasProd_real_cos_bernoulli {r : ℝ} (hr : |r| < 1) (ξ : ℝ) :
    HasProd (fun n : ℕ ↦ Real.cos (r ^ n * ξ)) (∏' n : ℕ, Real.cos (r ^ n * ξ)) :=
  (multipliable_cos_bernoulli hr ξ).hasProd

/-- Unconditional infinite cosine product for `charFun (bernoulliConvolution r) ξ` when
$|r| < 1$: $\widehat{\mu}_r(\xi) = \prod_{n=0}^{\infty} \cos(r^n \xi)$. -/
theorem hasProd_charFun_bernoulliConvolution {r : ℝ} (hr : |r| < 1) (ξ : ℝ) :
    HasProd (fun n : ℕ ↦ (Real.cos (r ^ n * ξ) : ℂ)) (charFun (bernoulliConvolution r) ξ) := by
  have hc_hasProd : HasProd (fun n : ℕ ↦ (Real.cos (r ^ n * ξ) : ℂ))
      ((∏' n : ℕ, Real.cos (r ^ n * ξ) : ℝ) : ℂ) :=
    (multipliable_cos_bernoulli hr ξ).hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  suffices hlim : charFun (bernoulliConvolution r) ξ =
      ((∏' n : ℕ, Real.cos (r ^ n * ξ) : ℝ) : ℂ) by rwa [hlim]
  let F : ℕ → (ℕ → Bool) → ℂ := fun N ω ↦
    Complex.exp ((((∑ n ∈ Finset.range N, bernoulliSign (ω n) * r ^ n) * ξ : ℝ) : ℂ) * Complex.I)
  have hF_int : ∀ N, ∫ ω, F N ω ∂fairBernoulliSeqMeasure =
      ∏ n ∈ Finset.range N, (Real.cos (r ^ n * ξ) : ℂ) := fun N ↦ by
    have hF_prod : ∀ ω, F N ω = ∏ n ∈ Finset.range N,
        Complex.exp (((bernoulliSign (ω n) * (r ^ n * ξ) : ℝ) : ℂ) * Complex.I) := fun ω ↦ by
      dsimp [F]; rw [Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun n _ ↦ ?_; push_cast; ring_nf
    simp_rw [hF_prod]
    rw [integral_prod_coord_fairBernoulliSeqMeasure
      (g := fun n x ↦ Complex.exp (((x * (r ^ n * ξ) : ℝ) : ℂ) * Complex.I))
      (fun _ ↦ by fun_prop)]
    exact Finset.prod_congr rfl fun n _ ↦ integral_bernoulliSign_cexp n (r ^ n * ξ)
  have htend_int : Tendsto (fun N ↦ ∫ ω, F N ω ∂fairBernoulliSeqMeasure) atTop
      (𝓝 (charFun (bernoulliConvolution r) ξ)) := by
    rw [charFun_bernoulliConvolution_eq_integral]
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun N ↦ ?_)
      ⟨1, Eventually.of_forall fun N ↦ Eventually.of_forall fun ω ↦ ?_⟩
      (Eventually.of_forall fun ω ↦ ?_)
    · dsimp [F]
      have hm2 : Measurable (fun ω : ℕ → Bool ↦ ∑ n ∈ Finset.range N,
          bernoulliSign (ω n) * r ^ n) :=
        Finset.measurable_sum _ fun n _ ↦
          ((Measurable.of_discrete (f := bernoulliSign)).comp (measurable_pi_apply n)).mul
            measurable_const
      exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (hm2.mul measurable_const)).mul measurable_const)).aestronglyMeasurable
    · dsimp [F]; rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal]
    · dsimp [F]
      exact (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp
        (((summable_bernoulliCoding hr ω).hasSum.tendsto_sum_nat).mul_const ξ)).mul_const
        Complex.I)
  exact tendsto_nhds_unique htend_int (by simpa only [hF_int] using hc_hasProd.tendsto_prod_nat)

/-- Closed-form infinite cosine product $\widehat{\mu}_r(\xi) = \prod_{n=0}^{\infty}
\cos(r^n \xi)$ for $|r| < 1$. -/
theorem charFun_bernoulliConvolution {r : ℝ} (hr : |r| < 1) (ξ : ℝ) :
    charFun (bernoulliConvolution r) ξ = ((∏' n : ℕ, Real.cos (r ^ n * ξ) : ℝ) : ℂ) :=
  (hasProd_charFun_bernoulliConvolution hr ξ).unique
    ((multipliable_cos_bernoulli hr ξ).hasProd.map Complex.ofRealHom Complex.continuous_ofReal)

private lemma prod_range_mul_mod {M : Type*} [CommMonoid M] (f : ℕ → M) (N m : ℕ) :
    ∏ n ∈ Finset.range (N * m), f n =
      ∏ j ∈ Finset.range m, ∏ q ∈ Finset.range N, f (q * m + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih]
    simp_rw [Finset.prod_range_succ, Finset.prod_mul_distrib]

/-- Modulo-$m$ convolution factorization: for $0 \le r < 1$ and $m > 0$,
$\widehat{\mu}_r(\xi) = \prod_{j=0}^{m-1} \widehat{\mu}_{r^m}(r^j \xi)$. -/
theorem charFun_bernoulliConvolution_pow_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {m : ℕ} (hm : 0 < m) (ξ : ℝ) :
    charFun (bernoulliConvolution r) ξ =
      ∏ j ∈ Finset.range m, charFun (bernoulliConvolution (r ^ m)) (r ^ j * ξ) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hrm_abs : |r ^ m| < 1 := by
    rw [abs_of_nonneg (pow_nonneg hr0 m)]; exact pow_lt_one₀ hr0 hr1 hm.ne'
  have hsub : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range (N * m), (Real.cos (r ^ n * ξ) : ℂ))
      atTop (𝓝 (charFun (bernoulliConvolution r) ξ)) :=
    (hasProd_charFun_bernoulliConvolution hr_abs ξ).tendsto_prod_nat.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by nlinarith⟩)
  have hrhs : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range m,
        ∏ q ∈ Finset.range N, (Real.cos ((r ^ m) ^ q * (r ^ j * ξ)) : ℂ)) atTop
      (𝓝 (∏ j ∈ Finset.range m, charFun (bernoulliConvolution (r ^ m)) (r ^ j * ξ))) :=
    tendsto_finsetProd _ fun j _ ↦
      (hasProd_charFun_bernoulliConvolution hrm_abs (r ^ j * ξ)).tendsto_prod_nat
  have heq : ∀ N : ℕ, (∏ n ∈ Finset.range (N * m), (Real.cos (r ^ n * ξ) : ℂ)) =
      ∏ j ∈ Finset.range m, ∏ q ∈ Finset.range N, (Real.cos ((r ^ m) ^ q * (r ^ j * ξ)) : ℂ) := by
    intro N; rw [prod_range_mul_mod]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul, mul_comm m q, ← mul_assoc, ← pow_add]
  exact tendsto_nhds_unique hsub (by simpa only [← heq] using hrhs)

private lemma multipliable_abs_cos_subseq {r : ℝ} (hr : |r| < 1) (ξ : ℝ)
    (ι : ℕ → ℕ) (hinj : Function.Injective ι) :
    Multipliable (fun q : ℕ ↦ |Real.cos (r ^ ι q * ξ)|) := by
  have hr2 : r ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
  have hsum : Summable (fun q : ℕ ↦ ‖1 - |Real.cos (r ^ ι q * ξ)|‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (ξ ^ 2)).comp_injective hinj)
    obtain ⟨_, hle⟩ := one_sub_cos_le_sq (r ^ ι q * ξ)
    have hcos_le1 : |Real.cos (r ^ ι q * ξ)| ≤ 1 := Real.abs_cos_le_one _
    have h1_sub : 1 - |Real.cos (r ^ ι q * ξ)| ≤ 1 - Real.cos (r ^ ι q * ξ) := by
      linarith [le_abs_self (Real.cos (r ^ ι q * ξ))]
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact h1_sub.trans (hle.trans_eq (by dsimp [Function.comp_def]; ring))
  simpa using multipliable_one_sub_of_summable (R := ℝ) hsum

private lemma tprod_abs_cos_mod_three {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ξ : ℝ) (j : ℕ) :
    (∏' q : ℕ, |Real.cos (r ^ (3 * q + j) * ξ)|) =
      ‖charFun (bernoulliConvolution (r ^ 3)) (r ^ j * ξ)‖ := by
  have hr3_abs : |r ^ 3| < 1 := by
    rw [abs_of_nonneg (pow_nonneg hr0 3)]; exact pow_lt_one₀ hr0 hr1 (by norm_num)
  have hcongr : (fun q : ℕ ↦ |Real.cos (r ^ (3 * q + j) * ξ)|) =
      fun q : ℕ ↦ ‖Real.cos ((r ^ 3) ^ q * (r ^ j * ξ))‖ := by
    ext q; rw [Real.norm_eq_abs, pow_add, pow_mul, mul_assoc]
  rw [hcongr, ← (multipliable_cos_bernoulli hr3_abs (r ^ j * ξ)).norm_tprod,
    charFun_bernoulliConvolution hr3_abs (r ^ j * ξ), Complex.norm_real]

private def skipNat (n k : ℕ) : ℕ := if k < n then k else k + 1

private lemma skipNat_injective (n : ℕ) : Function.Injective (skipNat n) := fun a b hab ↦ by
  dsimp [skipNat] at hab; split_ifs at hab <;> omega

private def skipNatEquiv (n : ℕ) : ℕ ≃ {k : ℕ // k ≠ n} where
  toFun k := ⟨skipNat n k, by dsimp [skipNat]; split_ifs <;> omega⟩
  invFun k := if k.1 < n then k.1 else k.1 - 1
  left_inv k := by dsimp [skipNat]; split_ifs <;> omega
  right_inv k := Subtype.ext (by dsimp [skipNat]; split_ifs <;> omega)

private lemma prod_image_skipNat {α : Type*} [CommMonoid α] (g : ℕ → α) {N n : ℕ} (hnN : n < N) :
    ∏ k ∈ Finset.range (N - 1), g (skipNat n k) = ∏ x ∈ (Finset.range N).erase n, g x := by
  have hinj : Set.InjOn (skipNat n) (Finset.range (N - 1) : Set ℕ) :=
    fun _ _ _ _ h ↦ skipNat_injective n h
  rw [← Finset.prod_image hinj]
  refine Finset.prod_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase]
  constructor
  · rintro ⟨k, hk, rfl⟩; dsimp [skipNat]; split_ifs <;> omega
  · rintro ⟨hxn, hxN⟩
    refine ⟨if x < n then x else x - 1, by split_ifs <;> omega, ?_⟩
    dsimp [skipNat]; split_ifs <;> omega

/-- Cubic omitted-factor cosine bound: for $0 \le r < 1$, $\xi \in \mathbb{R}$, and
$n \in \mathbb{N}$,
$\prod_{k \ne n} |\cos(r^k \xi)| \le |\widehat{\mu}_{r^3}(\xi)|^2 + |\widehat{\mu}_{r^3}(r\xi)|^2
+ |\widehat{\mu}_{r^3}(r^2\xi)|^2$. -/
theorem prod_abs_cos_ne_le_sum_sq_charFun_pow_three {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ξ : ℝ) (n : ℕ) :
    (∏' k : {k : ℕ // k ≠ n}, |Real.cos (r ^ k.1 * ξ)|) ≤
      ‖charFun (bernoulliConvolution (r ^ 3)) ξ‖ ^ 2 +
        ‖charFun (bernoulliConvolution (r ^ 3)) (r * ξ)‖ ^ 2 +
        ‖charFun (bernoulliConvolution (r ^ 3)) (r ^ 2 * ξ)‖ ^ 2 := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  let f : ℕ → ℝ := fun k ↦ |Real.cos (r ^ k * ξ)|
  have hS_mult := multipliable_abs_cos_subseq hr_abs ξ (skipNat n) (skipNat_injective n)
  have hS_eq : (∏' k : {k : ℕ // k ≠ n}, f k.1) = ∏' k : ℕ, f (skipNat n k) := by
    rw [← (skipNatEquiv n).tprod_eq]; rfl
  have hmod_le : ∀ j₁ j₂ : ℕ, j₁ < 3 → j₂ < 3 → j₁ ≠ j₂ → n % 3 ≠ j₁ → n % 3 ≠ j₂ →
      (∏' k : {k : ℕ // k ≠ n}, f k.1) ≤
        ‖charFun (bernoulliConvolution (r ^ 3)) (r ^ j₁ * ξ)‖ *
          ‖charFun (bernoulliConvolution (r ^ 3)) (r ^ j₂ * ξ)‖ := by
    intro j₁ j₂ hj₁ hj₂ hne₁₂ hnj₁ hnj₂
    have h1_mult := multipliable_abs_cos_subseq hr_abs ξ (fun q ↦ 3 * q + j₁)
      fun a b h ↦ by dsimp at h; omega
    have h2_mult := multipliable_abs_cos_subseq hr_abs ξ (fun q ↦ 3 * q + j₂)
      fun a b h ↦ by dsimp at h; omega
    have hS_t : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range (3 * N + n), f (skipNat n k)) atTop
        (𝓝 (∏' k : ℕ, f (skipNat n k))) :=
      hS_mult.hasProd.tendsto_prod_nat.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩)
    rw [hS_eq, ← tprod_abs_cos_mod_three hr0 hr1 ξ j₁, ← tprod_abs_cos_mod_three hr0 hr1 ξ j₂]
    refine le_of_tendsto_of_tendsto' hS_t
      (h1_mult.hasProd.tendsto_prod_nat.mul h2_mult.hasProd.tendsto_prod_nat) fun N ↦ ?_
    have h1_inj : Set.InjOn (fun q ↦ 3 * q + j₁) (Finset.range N : Set ℕ) :=
      fun _ _ _ _ h ↦ by dsimp at h; omega
    have h2_inj : Set.InjOn (fun q ↦ 3 * q + j₂) (Finset.range N : Set ℕ) :=
      fun _ _ _ _ h ↦ by dsimp at h; omega
    have hS_inj : Set.InjOn (skipNat n) (Finset.range (3 * N + n) : Set ℕ) :=
      fun _ _ _ _ h ↦ skipNat_injective n h
    change ∏ k ∈ Finset.range (3 * N + n), f (skipNat n k) ≤
      (∏ q ∈ Finset.range N, f (3 * q + j₁)) * ∏ q ∈ Finset.range N, f (3 * q + j₂)
    rw [← Finset.prod_image h1_inj, ← Finset.prod_image h2_inj, ← Finset.prod_image hS_inj]
    let I₁ := (Finset.range N).image (fun q ↦ 3 * q + j₁)
    let I₂ := (Finset.range N).image (fun q ↦ 3 * q + j₂)
    let IS := (Finset.range (3 * N + n)).image (skipNat n)
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rcases Finset.mem_image.mp hk1 with ⟨q1, _, rfl⟩
      rcases Finset.mem_image.mp hk2 with ⟨q2, _, hq⟩; omega
    have hmem_IS : ∀ {j q : ℕ}, j < 3 → n % 3 ≠ j → q < N → 3 * q + j ∈ IS := by
      intro j q hj hnj hqN
      have hne_k : 3 * q + j ≠ n := fun heq ↦ hnj (by omega)
      rcases lt_or_gt_of_ne hne_k with hlt_n | hgt_n
      · refine Finset.mem_image.mpr ⟨3 * q + j, Finset.mem_range.mpr (by omega), ?_⟩
        simp [skipNat, hlt_n]
      · refine Finset.mem_image.mpr ⟨3 * q + j - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hnot : ¬ (3 * q + j - 1 < n) := by omega
        simp [skipNat, hnot]; omega
    have hsub : I₁ ∪ I₂ ⊆ IS := by
      intro k hk; rw [Finset.mem_union] at hk
      rcases hk with hk1 | hk2
      · rcases Finset.mem_image.mp hk1 with ⟨q, hq, rfl⟩
        exact hmem_IS hj₁ hnj₁ (Finset.mem_range.mp hq)
      · rcases Finset.mem_image.mp hk2 with ⟨q, hq, rfl⟩
        exact hmem_IS hj₂ hnj₂ (Finset.mem_range.mp hq)
    rw [← Finset.prod_union hdisj]
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun k _ ↦ abs_nonneg _) (fun k _ _ ↦ Real.abs_cos_le_one _)
  set A₀ := ‖charFun (bernoulliConvolution (r ^ 3)) ξ‖
  set A₁ := ‖charFun (bernoulliConvolution (r ^ 3)) (r * ξ)‖
  set A₂ := ‖charFun (bernoulliConvolution (r ^ 3)) (r ^ 2 * ξ)‖
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · have hb := hmod_le 1 2 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rw [pow_one] at hb; nlinarith [sq_nonneg (A₁ - A₂), sq_nonneg A₀]
  · have hb := hmod_le 0 2 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rw [pow_zero, one_mul] at hb; nlinarith [sq_nonneg (A₀ - A₂), sq_nonneg A₁]
  · have hb := hmod_le 0 1 (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    rw [pow_zero, one_mul, pow_one] at hb; nlinarith [sq_nonneg (A₀ - A₁), sq_nonneg A₂]

private lemma integral_bernoulliSign_mul_cexp_codingMap {r : ℝ} (hr : |r| < 1) (ξ : ℝ)
    (m : ℕ) :
    ∫ ω, (bernoulliSign (ω m) : ℂ) *
        Complex.exp (((bernoulliCodingMap r ω * ξ : ℝ) : ℂ) * Complex.I)
      ∂fairBernoulliSeqMeasure =
      Complex.I * (Real.sin (r ^ m * ξ) : ℂ) *
        ((∏' k : {k : ℕ // k ≠ m}, Real.cos (r ^ k.1 * ξ) : ℝ) : ℂ) := by
  let G : ℕ → (ℕ → Bool) → ℂ := fun N ω ↦ (bernoulliSign (ω m) : ℂ) *
    Complex.exp ((((∑ k ∈ Finset.range N, bernoulliSign (ω k) * r ^ k) * ξ : ℝ) : ℂ) * Complex.I)
  have htend_int : Tendsto (fun N ↦ ∫ ω, G N ω ∂fairBernoulliSeqMeasure) atTop
      (𝓝 (∫ ω, (bernoulliSign (ω m) : ℂ) *
        Complex.exp (((bernoulliCodingMap r ω * ξ : ℝ) : ℂ) * Complex.I)
          ∂fairBernoulliSeqMeasure)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun N ↦ ?_)
      ⟨1, Eventually.of_forall fun N ↦ Eventually.of_forall fun ω ↦ ?_⟩
      (Eventually.of_forall fun ω ↦ ?_)
    · dsimp [G]
      have hm1 : Measurable (fun ω : ℕ → Bool ↦ (bernoulliSign (ω m) : ℂ)) :=
        Complex.measurable_ofReal.comp
          ((Measurable.of_discrete (f := bernoulliSign)).comp (measurable_pi_apply m))
      have hm2 : Measurable (fun ω : ℕ → Bool ↦ ∑ k ∈ Finset.range N,
          bernoulliSign (ω k) * r ^ k) :=
        Finset.measurable_sum _ fun k _ ↦
          ((Measurable.of_discrete (f := bernoulliSign)).comp (measurable_pi_apply k)).mul
            measurable_const
      exact (hm1.mul (Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp (hm2.mul measurable_const)).mul
          measurable_const))).aestronglyMeasurable
    · dsimp [G]
      rw [norm_mul, Complex.norm_real, norm_bernoulliSign, one_mul, mul_comm _ Complex.I,
        Complex.norm_exp_I_mul_ofReal]
    · dsimp [G]
      exact tendsto_const_nhds.mul ((Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp (((summable_bernoulliCoding hr ω).hasSum
          ).tendsto_sum_nat.mul_const ξ)).mul_const Complex.I))
  have hG_eval : ∀ N : ℕ, m < N → ∫ ω, G N ω ∂fairBernoulliSeqMeasure =
      Complex.I * (Real.sin (r ^ m * ξ) : ℂ) *
        ∏ k ∈ (Finset.range N).erase m, (Real.cos (r ^ k * ξ) : ℂ) := by
    intro N hmN
    let h : ℕ → ℝ → ℂ := fun k x ↦ (if k = m then (x : ℂ) else 1) *
      Complex.exp (((x * (r ^ k * ξ) : ℝ) : ℂ) * Complex.I)
    have hG_eq : ∀ ω, G N ω = ∏ k ∈ Finset.range N, h k (bernoulliSign (ω k)) := fun ω ↦ by
      dsimp [G, h]
      have hm_mem : m ∈ Finset.range N := Finset.mem_range.mpr hmN
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' (Finset.range N) m
        (fun k ↦ (bernoulliSign (ω k) : ℂ))]
      simp only [hm_mem, ↓reduceIte]
      rw [Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; push_cast; ring_nf
    simp_rw [hG_eq]
    rw [integral_prod_coord_fairBernoulliSeqMeasure h (fun k ↦ by dsimp [h]; fun_prop),
      ← Finset.mul_prod_erase (Finset.range N) _ (Finset.mem_range.mpr hmN)]
    congr 1
    · dsimp [h]; simp only [↓reduceIte]; exact integral_bernoulliSign_mul_cexp m (r ^ m * ξ)
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      dsimp [h]; simp only [hkm, ↓reduceIte, one_mul]
      exact integral_bernoulliSign_cexp k (r ^ k * ξ)
  have hskip_mult : Multipliable (fun k : ℕ ↦ Real.cos (r ^ skipNat m k * ξ)) := by
    have hr2 : r ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
    have hsum : Summable (fun k : ℕ ↦ ‖1 - Real.cos (r ^ skipNat m k * ξ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (ξ ^ 2)).comp_injective
          (skipNat_injective m))
      obtain ⟨h0, hle⟩ := one_sub_cos_le_sq (r ^ skipNat m k * ξ)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle.trans_eq (by dsimp [Function.comp_def]; ring)
    simpa using multipliable_one_sub_of_summable (R := ℝ) hsum
  have heM_has : HasProd (fun k : ℕ ↦ (Real.cos (r ^ skipNat m k * ξ) : ℂ))
      ((∏' k : {k : ℕ // k ≠ m}, Real.cos (r ^ k.1 * ξ) : ℝ) : ℂ) := by
    rw [show (∏' k : {k : ℕ // k ≠ m}, Real.cos (r ^ k.1 * ξ)) =
        ∏' k : ℕ, Real.cos (r ^ skipNat m k * ξ) from by rw [← (skipNatEquiv m).tprod_eq]; rfl]
    exact hskip_mult.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  have htend_erase : Tendsto (fun N : ℕ ↦
        ∏ k ∈ (Finset.range N).erase m, (Real.cos (r ^ k * ξ) : ℂ)) atTop
      (𝓝 ((∏' k : {k : ℕ // k ≠ m}, Real.cos (r ^ k.1 * ξ) : ℝ) : ℂ)) := by
    refine (heM_has.tendsto_prod_nat.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun N hN ↦ Nat.le_sub_of_add_le hN⟩)).congr' ?_
    filter_upwards [eventually_gt_atTop m] with N hmN
    exact prod_image_skipNat (fun x ↦ (Real.cos (r ^ x * ξ) : ℂ)) hmN
  have htend_rhs : Tendsto (fun N ↦ ∫ ω, G N ω ∂fairBernoulliSeqMeasure) atTop
      (𝓝 (Complex.I * (Real.sin (r ^ m * ξ) : ℂ) *
        ((∏' k : {k : ℕ // k ≠ m}, Real.cos (r ^ k.1 * ξ) : ℝ) : ℂ))) :=
    (tendsto_const_nhds.mul htend_erase).congr'
      (by filter_upwards [eventually_gt_atTop m] with N hmN; exact (hG_eval N hmN).symm)
  exact tendsto_nhds_unique htend_int htend_rhs

/-- Parameter derivative of the characteristic function for $|r| < 1$:
$\frac{\partial}{\partial r}\widehat{\mu}_r(\xi) = -\xi \sum_{n=0}^{\infty} (n + 1) r^n
\sin(r^{n+1}\xi) \prod_{k \ne n + 1} \cos(r^k \xi)$. -/
theorem hasDerivAt_charFun_bernoulliConvolution {r : ℝ} (hr : |r| < 1) (ξ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ charFun (bernoulliConvolution t) ξ)
      (((-ξ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n * Real.sin (r ^ (n + 1) * ξ) *
        ∏' k : {k : ℕ // k ≠ n + 1}, Real.cos (r ^ k.1 * ξ)) : ℝ) : ℂ) r := by
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hr
  let F : ℝ → (ℕ → Bool) → ℂ := fun t ω ↦
    Complex.exp (((bernoulliCodingMap t ω * ξ : ℝ) : ℂ) * Complex.I)
  let F' : ℝ → (ℕ → Bool) → ℂ := fun t ω ↦
    (((bernoulliCodingDeriv1 t ω * ξ : ℝ) : ℂ) * Complex.I) * F t ω
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) fairBernoulliSeqMeasure := fun t ↦
    (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((measurable_bernoulliCodingMap t).mul measurable_const)).mul
        measurable_const)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' r) fairBernoulliSeqMeasure :=
    ((Complex.measurable_ofReal.comp ((measurable_bernoulliCodingDeriv1 r).mul
      measurable_const)).mul measurable_const).aestronglyMeasurable.mul (hF_meas r)
  have hF_int : Integrable (F r) fairBernoulliSeqMeasure :=
    (integrable_const (1 : ℝ)).mono' (hF_meas r) (Eventually.of_forall fun ω ↦ by
      dsimp [F]; rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal])
  let B : ℝ := |ξ| * (1 - ρ)⁻¹ ^ 2
  have h_diff : ∀ ω : ℕ → Bool, ∀ t ∈ Set.Ioo (-ρ) ρ, HasDerivAt (F · ω) (F' t ω) t := by
    intro ω t ht
    have ht_abs : |t| < 1 := (abs_lt.mpr ht).trans hρ_lt
    simpa only [F, F', mul_comm (Complex.exp _)] using
      ((((hasDerivAt_bernoulliCodingMap ht_abs ω).mul_const ξ).ofReal_comp).mul_const
        Complex.I).cexp
  have h_bound : ∀ ω : ℕ → Bool, ∀ t ∈ Set.Ioo (-ρ) ρ, ‖F' t ω‖ ≤ B := by
    intro ω t ht
    have ht_abs : |t| < 1 := (abs_lt.mpr ht).trans hρ_lt
    dsimp [F', F, B]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal, mul_one, mul_comm _ |ξ|]
    exact mul_le_mul_of_nonneg_left
      ((abs_bernoulliCodingDeriv1_le_inv_one_sub_abs ht_abs ω).trans
        (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
          (inv_anti₀ (by linarith) (by linarith [abs_lt.mpr ht])) 2))
      (abs_nonneg ξ)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (-ρ) ρ) (isOpen_Ioo.mem_nhds (abs_lt.mp hρ_gt))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (Eventually.of_forall h_bound) (integrable_const B) (Eventually.of_forall h_diff)).2
  rw [show (fun t : ℝ ↦ charFun (bernoulliConvolution t) ξ) =
      fun t : ℝ ↦ ∫ ω, F t ω ∂fairBernoulliSeqMeasure from
    funext fun t ↦ charFun_bernoulliConvolution_eq_integral t ξ]
  suffices hint_eq : ∫ ω, F' r ω ∂fairBernoulliSeqMeasure =
      (((-ξ * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n * Real.sin (r ^ (n + 1) * ξ) *
        ∏' k : {k : ℕ // k ≠ n + 1}, Real.cos (r ^ k.1 * ξ)) : ℝ) : ℂ) by
    rwa [← hint_eq]
  let H : ℕ → (ℕ → Bool) → ℂ := fun n ω ↦
    (((((n + 1 : ℕ) : ℝ) * r ^ n * ξ : ℝ) : ℂ) * Complex.I) *
      ((bernoulliSign (ω (n + 1)) : ℂ) * F r ω)
  have hF'_sum : ∀ ω, F' r ω = ∑' n : ℕ, H n ω := fun ω ↦ by
    have h1 := (((summable_bernoulliCodingDeriv1 hr ω).hasSum.mul_right ξ).map
      Complex.ofRealHom Complex.continuous_ofReal).mul_right (Complex.I * F r ω)
    have heq_fn : (fun n : ℕ ↦ ((Complex.ofRealHom ∘ fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * r ^ m * ξ) n) *
        (Complex.I * F r ω)) = fun n ↦ H n ω := by
      ext n; dsimp [H, Function.comp_def]; push_cast; ring
    have heq_val : Complex.ofRealHom ((∑' m : ℕ,
        ((m + 1 : ℕ) : ℝ) * bernoulliSign (ω (m + 1)) * r ^ m) * ξ) *
        (Complex.I * F r ω) = F' r ω := by
      dsimp [F']; rw [bernoulliCodingDeriv1_def]; push_cast; ring
    rw [heq_fn, heq_val] at h1
    exact h1.tsum_eq.symm
  have hH_norm : ∀ n ω, ‖H n ω‖ = ((n + 1 : ℕ) : ℝ) * |r| ^ n * |ξ| := fun n ω ↦ by
    dsimp [H, F]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, Complex.norm_real, norm_bernoulliSign, one_mul, mul_comm _ Complex.I,
      Complex.norm_exp_I_mul_ofReal, mul_one, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  have hH_int : ∀ n, Integrable (H n) fairBernoulliSeqMeasure := fun n ↦
    (integrable_const (((n + 1 : ℕ) : ℝ) * |r| ^ n * |ξ|)).mono'
      (aestronglyMeasurable_const.mul ((Complex.measurable_ofReal.comp
        ((Measurable.of_discrete (f := bernoulliSign)).comp
          (measurable_pi_apply (n + 1)))).aestronglyMeasurable.mul (hF_meas r)))
      (Eventually.of_forall fun ω ↦ (hH_norm n ω).le)
  have hH_sum_int : Summable (fun n : ℕ ↦ ∫ ω, ‖H n ω‖ ∂fairBernoulliSeqMeasure) := by
    simp_rw [hH_norm, integral_const, probReal_univ, one_smul]
    exact ((hasSum_succ_mul_geometric (abs_nonneg r) hr).summable).mul_right |ξ|
  simp_rw [hF'_sum]
  rw [← integral_tsum_of_summable_integral_norm hH_int hH_sum_int]
  have hterm : ∀ n : ℕ, ∫ ω, H n ω ∂fairBernoulliSeqMeasure =
      (((-ξ * (((n + 1 : ℕ) : ℝ) * r ^ n * Real.sin (r ^ (n + 1) * ξ) *
        ∏' k : {k : ℕ // k ≠ n + 1}, Real.cos (r ^ k.1 * ξ))) : ℝ) : ℂ) := by
    intro n; dsimp [H]
    rw [integral_const_mul, integral_bernoulliSign_mul_cexp_codingMap hr ξ (n + 1)]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (((n + 1 : ℕ) : ℝ) : ℂ) * ((r ^ n : ℝ) : ℂ) * (ξ : ℂ) *
      (Real.sin (r ^ (n + 1) * ξ) : ℂ) *
      ((∏' k : {k : ℕ // k ≠ n + 1}, Real.cos (r ^ k.1 * ξ) : ℝ) : ℂ) * hI2
  simp_rw [hterm]
  rw [show (fun n : ℕ ↦ ((-ξ * (((n + 1 : ℕ) : ℝ) * r ^ n * Real.sin (r ^ (n + 1) * ξ) *
      ∏' k : {k : ℕ // k ≠ n + 1}, Real.cos (r ^ k.1 * ξ)) : ℝ) : ℂ)) =
    fun n : ℕ ↦ ((-ξ : ℝ) : ℂ) * ((((n + 1 : ℕ) : ℝ) * r ^ n * Real.sin (r ^ (n + 1) * ξ) *
      ∏' k : {k : ℕ // k ≠ n + 1}, Real.cos (r ^ k.1 * ξ) : ℝ) : ℂ) by
    ext n; simp only [Complex.ofReal_mul, Complex.ofReal_neg]]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, ← Complex.ofReal_mul]

private lemma sin_mul_prod_cos_half (ξ : ℝ) (N : ℕ) :
    Real.sin (2 * ξ * (2 : ℝ)⁻¹ ^ N) * (∏ n ∈ Finset.range N, Real.cos ((1 / 2 : ℝ) ^ n * ξ)) =
      Real.sin (2 * ξ) * (2 : ℝ)⁻¹ ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ,
      show (1 / 2 : ℝ) ^ N * ξ = 2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1) by rw [one_div, pow_succ]; ring]
    have h2 : Real.sin (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1)) * Real.cos (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1)) =
        (2 : ℝ)⁻¹ * Real.sin (2 * ξ * (2 : ℝ)⁻¹ ^ N) := by
      have hs := Real.sin_two_mul (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1))
      rw [show 2 * (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1)) = 2 * ξ * (2 : ℝ)⁻¹ ^ N by
        rw [pow_succ]; ring] at hs
      linarith
    calc Real.sin (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1)) *
          ((∏ n ∈ Finset.range N, Real.cos ((1 / 2 : ℝ) ^ n * ξ)) *
            Real.cos (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1)))
        = (Real.sin (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1)) * Real.cos (2 * ξ * (2 : ℝ)⁻¹ ^ (N + 1))) *
            ∏ n ∈ Finset.range N, Real.cos ((1 / 2 : ℝ) ^ n * ξ) := by ring
      _ = (2 : ℝ)⁻¹ * (Real.sin (2 * ξ * (2 : ℝ)⁻¹ ^ N) *
            ∏ n ∈ Finset.range N, Real.cos ((1 / 2 : ℝ) ^ n * ξ)) := by rw [h2]; ring
      _ = Real.sin (2 * ξ) * (2 : ℝ)⁻¹ ^ (N + 1) := by rw [ih, pow_succ]; ring

/-- Exact characteristic function at the critical parameter $r = 1/2$:
$\widehat{\mu}_{1/2}(\xi) = \frac{\sin(2\xi)}{2\xi}$ for $\xi \ne 0$ (and $1$ at $\xi = 0$). -/
theorem charFun_bernoulliConvolution_half (ξ : ℝ) :
    charFun (bernoulliConvolution (1 / 2)) ξ =
      if ξ = 0 then 1 else ((Real.sin (2 * ξ) / (2 * ξ) : ℝ) : ℂ) := by
  split_ifs with hξ
  · subst hξ; simp
  · rw [charFun_bernoulliConvolution (by norm_num : |(1 / 2 : ℝ)| < 1) ξ]
    congr 1
    have htend_prod := (multipliable_cos_bernoulli (by norm_num : |(1 / 2 : ℝ)| < 1)
      ξ).hasProd.tendsto_prod_nat
    let u : ℕ → ℝ := fun N ↦ 2 * ξ * (2 : ℝ)⁻¹ ^ N
    have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (2 * ξ),
       Eventually.of_forall fun N ↦
         mul_ne_zero (mul_ne_zero two_ne_zero hξ) (pow_ne_zero N (by norm_num))⟩
    have hmul := (Real.tendsto_sin_div_nhdsNE_zero.comp hu_tend).mul htend_prod
    rw [one_mul] at hmul
    have heq : ∀ N, Real.sin (u N) / u N *
        (∏ n ∈ Finset.range N, Real.cos ((1 / 2 : ℝ) ^ n * ξ)) =
        Real.sin (2 * ξ) / (2 * ξ) := fun N ↦ by
      have hpow_ne : ((2 : ℝ)⁻¹ ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
      have h2ξ : 2 * ξ ≠ 0 := mul_ne_zero two_ne_zero hξ
      rw [div_mul_eq_mul_div, sin_mul_prod_cos_half]; dsimp [u]; field_simp [hpow_ne, h2ξ]
    exact tendsto_nhds_unique hmul (tendsto_const_nhds.congr fun N ↦ (heq N).symm)

/-- Exact uniform law at the critical parameter $r = 1/2$:
$\mu_{1/2} = \frac{1}{4}\lambda|_{[-2, 2]}$. -/
theorem bernoulliConvolution_half_eq_restrict_volume :
    bernoulliConvolution (1 / 2) =
      ENNReal.ofReal (4⁻¹ : ℝ) • Measure.restrict volume (Set.Icc (-2 : ℝ) 2) := by
  set ν : Measure ℝ := ENNReal.ofReal (4⁻¹ : ℝ) • Measure.restrict volume (Set.Icc (-2 : ℝ) 2)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by positivity)]; norm_num⟩
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_); rw [charFun_bernoulliConvolution_half ξ]
  split_ifs with hξ
  · subst hξ; simp
  · rw [charFun_apply_real]
    simp only [ν, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4⁻¹)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hc : (ξ : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ) Complex.I_ne_zero
    have hint : ∫ x in (-2 : ℝ)..2, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) =
        (Complex.exp ((ξ : ℂ) * Complex.I * 2) - Complex.exp ((ξ : ℂ) * Complex.I * (-2))) /
          ((ξ : ℂ) * Complex.I) := by
      simpa only [show ∀ x : ℝ, (ξ : ℂ) * (x : ℂ) * Complex.I = ((ξ : ℂ) * Complex.I) * (x : ℂ)
        from fun x ↦ by ring, Complex.ofReal_neg, Complex.ofReal_ofNat] using
        integral_exp_mul_complex (a := (-2 : ℝ)) (b := (2 : ℝ)) hc
    rw [hint, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_inv, Complex.ofReal_ofNat,
      show (ξ : ℂ) * Complex.I * 2 = 2 * (ξ : ℂ) * Complex.I by ring,
      show (ξ : ℂ) * Complex.I * (-2) = -(2 * (ξ : ℂ) * Complex.I) by ring]
    have hdiff : Complex.exp (2 * (ξ : ℂ) * Complex.I) - Complex.exp (-(2 * (ξ : ℂ) * Complex.I)) =
        2 * Complex.I * (Real.sin (2 * ξ) : ℂ) := by
      rw [show -(2 * (ξ : ℂ) * Complex.I) = ((-(2 * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show 2 * (ξ : ℂ) * Complex.I = ((2 * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_sin]; push_cast; ring
    rw [hdiff]; have h2ξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    field_simp [h2ξC, Complex.I_ne_zero]; norm_num

/-! ### Section 5: Level-`m` Cylinders, Subcritical Dimension Drop & Iterated Branch Mass -/

/-- The level-$|w|$ Bernoulli cylinder $C_w(r) = f_w([-(1 - r)^{-1}, (1 - r)^{-1}])$. -/
noncomputable def bernoulliCylinder (r : ℝ) (w : Word Bool) : Set ℝ :=
  wordMap (bernoulliIFS r) w '' Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹

lemma bernoulliCylinder_def (r : ℝ) (w : Word Bool) :
    bernoulliCylinder r w = wordMap (bernoulliIFS r) w '' Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹ := by rfl

@[simp, grind =] lemma bernoulliCylinder_nil (r : ℝ) :
    bernoulliCylinder r [] = Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹ := by simp [bernoulliCylinder_def]

lemma bernoulliCylinder_cons (r : ℝ) (b : Bool) (w : Word Bool) :
    bernoulliCylinder r (b :: w) = bernoulliIFS r b '' bernoulliCylinder r w := by
  simp [bernoulliCylinder_def, Set.image_comp]

private lemma wordMap_bernoulliIFS_apply (r : ℝ) (w : Word Bool) (x : ℝ) :
    wordMap (bernoulliIFS r) w x = r ^ w.length * x + wordMap (bernoulliIFS r) w 0 := by
  simpa [bernoulliIFS_def, wordProd_const] using
    wordMap_affineSimIFS (fun _ : Bool ↦ r) bernoulliSign w x

/-- Closed-interval formula for `PaperLib.Dynamics.bernoulliCylinder r w` when $0 \le r < 1$. -/
theorem bernoulliCylinder_eq_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (w : Word Bool) :
    bernoulliCylinder r w =
      Set.Icc (wordMap (bernoulliIFS r) w 0 - r ^ w.length / (1 - r))
        (wordMap (bernoulliIFS r) w 0 + r ^ w.length / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  ext y; rw [bernoulliCylinder_def, Set.mem_image, Set.mem_Icc]
  have hmem : (∃ x ∈ Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹, wordMap (bernoulliIFS r) w x = y) ↔
      (∃ x ∈ Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹,
        r ^ w.length * x + wordMap (bernoulliIFS r) w 0 = y) :=
    exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [wordMap_bernoulliIFS_apply]
  rw [hmem]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · cases w with
    | nil =>
      rw [wordMap_nil, id_eq, List.length_nil, pow_zero]
      exact ⟨fun ⟨x, hx, hx_eq⟩ ↦ by simpa [one_div, sub_zero, inv_one, ← hx_eq] using hx,
        fun hy ↦ ⟨y, by simpa [one_div, sub_zero, inv_one] using hy, by ring⟩⟩
    | cons b u =>
      simp only [List.length_cons, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_add, zero_div,
        sub_zero, add_zero]
      exact ⟨fun ⟨_, _, hxy⟩ ↦ ⟨hxy ▸ le_rfl, hxy ▸ le_rfl⟩,
        fun ⟨h1, h2⟩ ↦ ⟨0, ⟨by norm_num, by norm_num⟩, le_antisymm h1 h2⟩⟩
  · have hrw : 0 < r ^ w.length := pow_pos hr_pos w.length
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [Set.mem_Icc] at hx
      have hb1 : -(r ^ w.length / (1 - r)) ≤ r ^ w.length * x := by
        rw [div_eq_mul_inv, ← mul_neg]; exact mul_le_mul_of_nonneg_left hx.1 hrw.le
      have hb2 : r ^ w.length * x ≤ r ^ w.length / (1 - r) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hx.2 hrw.le
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y - wordMap (bernoulliIFS r) w 0) / r ^ w.length, Set.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hrw, show -(1 - r)⁻¹ * r ^ w.length = -(r ^ w.length / (1 - r)) by ring]
        linarith
      · rw [div_le_iff₀ hrw, show (1 - r)⁻¹ * r ^ w.length = r ^ w.length / (1 - r) by ring]
        linarith
      · field_simp [hrw.ne']; ring

/-- Exact Lebesgue measure of a level-$|w|$ Bernoulli cylinder for $0 \le r < 1$:
$\mathrm{volume}(C_w(r)) = 2 r^{|w|} / (1 - r)$. -/
theorem volume_bernoulliCylinder {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (w : Word Bool) :
    volume (bernoulliCylinder r w) = ENNReal.ofReal (2 * r ^ w.length / (1 - r)) := by
  rw [bernoulliCylinder_eq_Icc hr0 hr1 w, Real.volume_Icc]; congr 1; ring

lemma bernoulliCylinder_subset_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (w : Word Bool) :
    bernoulliCylinder r w ⊆ Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹ := by
  have hmaps : ∀ b : Bool,
      bernoulliIFS r b '' Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹ ⊆ Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹ := by
    rintro b _ ⟨x, hx, rfl⟩
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hax : |x| ≤ (1 - r)⁻¹ := abs_le.mpr hx
    refine abs_le.mp ?_
    calc |r * x + bernoulliSign b|
        ≤ |r * x| + |bernoulliSign b| := abs_add_le _ _
      _ = r * |x| + 1 := by rw [abs_mul, abs_of_nonneg hr0, abs_bernoulliSign]
      _ ≤ r * (1 - r)⁻¹ + 1 := by gcongr
      _ = (1 - r)⁻¹ := by field_simp [h1r.ne']; ring
  exact ifsCell_subset_of_mapsTo hmaps w

/-- Coding-prefix membership: for $0 < r < 1$, $X(r, \omega) \in C_{[\omega]_m}(r)$. -/
theorem bernoulliCodingMap_mem_bernoulliCylinder_seqRestrict {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ω : ℕ → Bool) (m : ℕ) :
    bernoulliCodingMap r ω ∈ bernoulliCylinder r (seqRestrict ω m) := by
  refine ⟨bernoulliCodingMap r (seqShift^[m] ω), bernoulliCodingMap_mem_Icc hr0.le hr1 _, ?_⟩
  conv_rhs => rw [← seqAppendWord_seqRestrict_seqShift ω m]
  rw [bernoulliCodingMap_eq_affineSimCodingMap, bernoulliIFS_def,
    affineSimCodingMap_seqAppendWord (fun _ ↦ hr0) (fun _ ↦ hr1)]

/-- Subcritical cylinder separation: for $0 < r < 1/2$ and $m \ge 1$, distinct length-$m$ words
have cylinder distance at least $2 r^{m-1}(1 - 2r)/(1 - r)$. -/
theorem dist_ge_of_mem_bernoulliCylinder_of_lt_half {r : ℝ} (hr0 : 0 < r) (hr2 : r < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) {w₁ w₂ : Word Bool} (hw₁ : w₁.length = m) (hw₂ : w₂.length = m)
    (hne : w₁ ≠ w₂) {x y : ℝ} (hx : x ∈ bernoulliCylinder r w₁)
    (hy : y ∈ bernoulliCylinder r w₂) :
    2 * r ^ (m - 1) * (1 - 2 * r) / (1 - r) ≤ dist x y := by
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  induction m generalizing w₁ w₂ x y with
  | zero => omega
  | succ k ih =>
    cases w₁ with
    | nil => simp at hw₁
    | cons b₁ u₁ =>
      cases w₂ with
      | nil => simp at hw₂
      | cons b₂ u₂ =>
        rw [bernoulliCylinder_cons] at hx hy
        rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
        by_cases hb : b₁ = b₂
        · subst hb
          have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg (b₁ :: ·) h)
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            exact hu_ne ((List.length_eq_zero_iff.mp (Nat.succ.inj hw₁)).trans
              (List.length_eq_zero_iff.mp (Nat.succ.inj hw₂)).symm)
          have hih := ih hk1 (Nat.succ.inj hw₁) (Nat.succ.inj hw₂) hu_ne hx' hy'
          rw [bernoulliIFS_apply, bernoulliIFS_apply, Real.dist_eq,
            show r * x' + bernoulliSign b₁ - (r * y' + bernoulliSign b₁) = r * (x' - y') by ring,
            abs_mul, abs_of_pos hr0, ← Real.dist_eq]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hih hr0.le)
          rw [Nat.succ_sub_one, show r * (2 * r ^ (k - 1) * (1 - 2 * r) / (1 - r)) =
            2 * (r * r ^ (k - 1)) * (1 - 2 * r) / (1 - r) by ring,
            ← pow_succ', show k - 1 + 1 = k by omega]
        · have hx'_Icc := bernoulliCylinder_subset_Icc hr0.le hr1 u₁ hx'
          have hy'_Icc := bernoulliCylinder_subset_Icc hr0.le hr1 u₂ hy'
          have hpow_le : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
          have hgap : 2 * r ^ k * (1 - 2 * r) / (1 - r) ≤ 2 * (1 - 2 * r) / (1 - r) :=
            div_le_div_of_nonneg_right (by nlinarith) h1r.le
          have hlo_true : ∀ z ∈ Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹,
              (1 - 2 * r) / (1 - r) ≤ bernoulliIFS r true z := fun z hz ↦ by
            rw [bernoulliIFS_true]
            calc (1 - 2 * r) / (1 - r) = r * (-(1 - r)⁻¹) + 1 := by field_simp [h1r.ne']; ring
              _ ≤ r * z + 1 := by linarith [mul_le_mul_of_nonneg_left hz.1 hr0.le]
          have hhi_false : ∀ z ∈ Set.Icc (-(1 - r)⁻¹) (1 - r)⁻¹,
              bernoulliIFS r false z ≤ (2 * r - 1) / (1 - r) := fun z hz ↦ by
            rw [bernoulliIFS_false]
            calc r * z - 1 ≤ r * (1 - r)⁻¹ - 1 := by
                  linarith [mul_le_mul_of_nonneg_left hz.2 hr0.le]
              _ = (2 * r - 1) / (1 - r) := by field_simp [h1r.ne']; ring
          have hlt : (2 * r - 1) / (1 - r) < (1 - 2 * r) / (1 - r) :=
            div_lt_div_of_pos_right (by linarith) h1r
          have hdiff : (1 - 2 * r) / (1 - r) - (2 * r - 1) / (1 - r) =
              2 * (1 - 2 * r) / (1 - r) := by ring
          rw [Nat.succ_sub_one]; refine hgap.trans ?_
          cases b₁ <;> cases b₂
          · exact (hb rfl).elim
          · have hhi := hhi_false x' hx'_Icc; have hlo := hlo_true y' hy'_Icc
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
          · have hlo := hlo_true x' hx'_Icc; have hhi := hhi_false y' hy'_Icc
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
          · exact (hb rfl).elim

/-- Subcritical pairwise disjointness of level-$m$ Bernoulli cylinders ($0 < r < 1/2$). -/
theorem disjoint_bernoulliCylinder_of_lt_half {r : ℝ} (hr0 : 0 < r) (hr2 : r < 1 / 2)
    {w₁ w₂ : Word Bool} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (bernoulliCylinder r w₁) (bernoulliCylinder r w₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hm : 1 ≤ w₁.length := by
    by_contra h0; have hl1 : w₁.length = 0 := by omega
    exact hne ((List.length_eq_zero_iff.mp hl1).trans
      (List.length_eq_zero_iff.mp (hlen.symm.trans hl1)).symm)
  have hgap := dist_ge_of_mem_bernoulliCylinder_of_lt_half hr0 hr2 hm rfl hlen.symm hne hx₁ hx₂
  rw [dist_self] at hgap
  have hpos : 0 < 2 * r ^ (w₁.length - 1) * (1 - 2 * r) / (1 - r) :=
    div_pos (mul_pos (mul_pos zero_lt_two (pow_pos hr0 _)) (by linarith)) (by linarith)
  linarith

private lemma seqRestrict_eq_of_mem_wordCylinder {w : Word Bool} {ω : ℕ → Bool} :
    ω ∈ PiNat.wordCylinder w ↔ seqRestrict ω w.length = w := by
  rw [PiNat.mem_wordCylinder_iff]
  induction w generalizing ω with
  | nil => simp
  | cons b u ih =>
    simp only [List.length_cons, seqRestrict_succ, List.cons.injEq]
    exact ⟨fun h ↦ ⟨h 0 (Nat.zero_lt_succ _), ih.mp fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)⟩,
      fun ⟨h0, hu⟩ i hi ↦ by cases i with
        | zero => exact h0
        | succ k => exact (ih.mpr hu) k (Nat.lt_of_succ_lt_succ hi)⟩

/-- Exact cylinder mass in the subcritical regime $0 < r < 1/2$:
$\mu_r(C_w(r)) = 2^{-|w|}$ for every finite word $w$. -/
theorem bernoulliConvolution_bernoulliCylinder_of_lt_half {r : ℝ} (hr0 : 0 < r)
    (hr2 : r < 1 / 2) (w : Word Bool) :
    bernoulliConvolution r (bernoulliCylinder r w) = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  have hr1 : r < 1 := by linarith
  have hmeas_cyl : MeasurableSet (bernoulliCylinder r w) := by
    rw [bernoulliCylinder_eq_Icc hr0.le hr1 w]; exact measurableSet_Icc
  rw [bernoulliConvolution_def, Measure.map_apply (measurable_bernoulliCodingMap r) hmeas_cyl]
  have hpre : bernoulliCodingMap r ⁻¹' bernoulliCylinder r w = PiNat.wordCylinder w := by
    ext ω; rw [Set.mem_preimage, seqRestrict_eq_of_mem_wordCylinder]
    exact ⟨fun hmem ↦ by
        by_contra hne
        exact Set.disjoint_left.mp
          (disjoint_bernoulliCylinder_of_lt_half hr0 hr2 (length_seqRestrict ω w.length) hne)
          (bernoulliCodingMap_mem_bernoulliCylinder_seqRestrict hr0 hr1 ω w.length) hmem,
      fun heq ↦ by simpa only [heq] using
        bernoulliCodingMap_mem_bernoulliCylinder_seqRestrict hr0 hr1 ω w.length⟩
  rw [hpre, fairBernoulliSeqMeasure_wordCylinder]

/-- Full-measure iterated-branch lower bound: for every $0 < r < 1$ and any set $A \subseteq
\mathbb{R}$ with $\mu_r(A^c) = 0$, the $m$-fold iterate of each branch $b \in \mathrm{Bool}$
satisfies $\mu_r(f_b^{[m]}(A)) \ge 2^{-m}$. -/
theorem le_bernoulliConvolution_image_iterate_bernoulliIFS {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {A : Set ℝ} (hAc : bernoulliConvolution r Aᶜ = 0) (b : Bool) (m : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ m ≤ bernoulliConvolution r ((bernoulliIFS r b)^[m] '' A) := by
  let B : Set ℝ := (toMeasurable (bernoulliConvolution r) Aᶜ)ᶜ
  have hB_meas : MeasurableSet B := (measurableSet_toMeasurable _ _).compl
  have hBA : B ⊆ A := compl_subset_comm.mp (subset_toMeasurable _ _)
  have hB1 : bernoulliConvolution r B = 1 :=
    (prob_compl_eq_zero_iff hB_meas).mp (by dsimp [B]; rw [compl_compl, measure_toMeasurable, hAc])
  let φ : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ r hr0.ne').trans (Homeomorph.addRight (bernoulliSign b))
  have hφ_eq : (φ : ℝ → ℝ) = bernoulliIFS r b := by ext x; simp [φ]
  have hm_b : Measurable (bernoulliIFS r b) := hφ_eq ▸ φ.continuous.measurable
  have hinj : Function.Injective (bernoulliIFS r b) := hφ_eq ▸ φ.injective
  have hstep : ∀ E : Set ℝ, MeasurableSet E →
      (2 : ℝ≥0∞)⁻¹ * bernoulliConvolution r E ≤ bernoulliConvolution r (bernoulliIFS r b '' E) := by
    intro E hE
    have himg_meas : MeasurableSet (bernoulliIFS r b '' E) := by
      rw [← hφ_eq]; exact φ.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hE
    have h2_eq : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    conv_rhs => rw [bernoulliConvolution_eq_selfSimilar hr0 hr1]
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, h2_eq]
    cases b
    · rw [Measure.map_apply hm_b himg_meas, hinj.preimage_image]; exact le_self_add
    · rw [Measure.map_apply hm_b himg_meas, hinj.preimage_image]; exact le_add_self
  have hiter : ∀ k : ℕ, MeasurableSet ((bernoulliIFS r b)^[k] '' B) ∧
      (2 : ℝ≥0∞)⁻¹ ^ k ≤ bernoulliConvolution r ((bernoulliIFS r b)^[k] '' B) := fun k ↦ by
    induction k with
    | zero => simp [hB_meas, hB1]
    | succ k ih =>
      rw [show (bernoulliIFS r b)^[k + 1] '' B = bernoulliIFS r b '' ((bernoulliIFS r b)^[k] '' B)
        by rw [Function.iterate_succ', Function.comp_def, Set.image_image]]
      refine ⟨by rw [← hφ_eq]
                 exact φ.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr ih.1,
        (pow_succ' _ _).trans_le ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans
          (hstep _ ih.1))⟩
  exact (hiter m).2.trans (measure_mono (Set.image_mono hBA))

/-- Upper bound on the Hausdorff dimension of the coded Bernoulli attractor: for $0 < r < 1$,
$\dim_{\mathrm{H}}(\mathrm{range}(X(r, \cdot))) \le -\log 2 / \log r$. -/
theorem dimH_range_bernoulliCodingMap_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    dimH (Set.range (bernoulliCodingMap r)) ≤ ENNReal.ofReal (-Real.log 2 / Real.log r) := by
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  set s : ℝ := -Real.log 2 / Real.log r
  have hs_pos : 0 < s :=
    div_pos_of_neg_of_neg (neg_neg_of_pos (Real.log_pos one_lt_two)) hlogr_neg
  have h2rs : 2 * r ^ s = 1 := by
    rw [Real.rpow_def_of_pos hr0,
      show Real.log r * s = -Real.log 2 by dsimp [s]; field_simp [hlogr_neg.ne],
      Real.exp_neg, Real.exp_log zero_lt_two, mul_inv_cancel₀ two_ne_zero]
  let d : ℝ≥0 := ⟨s, hs_pos.le⟩
  suffices hH : μH[(d : ℝ)] (Set.range (bernoulliCodingMap r)) ≠ ⊤ by
    rw [ENNReal.ofReal_eq_coe_nnreal hs_pos.le]; exact dimH_le_of_hausdorffMeasure_ne_top hH
  let δ : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (2 * r ^ m / (1 - r))
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (by
      simpa [zero_div, mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul 2).div_const (1 - r))
  let cover : ∀ m : ℕ, {w : Word Bool // w ∈ wordsOfLengthFinset Bool m} → Set ℝ :=
    fun m w ↦ bernoulliCylinder r w.1
  have hdiam : ∀ᶠ m : ℕ in atTop,
      ∀ w : {w : Word Bool // w ∈ wordsOfLengthFinset Bool m}, ediam (cover m w) ≤ δ m :=
    Eventually.of_forall fun m w ↦ by
      have hw : w.1.length = m := mem_wordsOfLengthFinset_iff.mp w.2
      dsimp [cover, δ]; rw [bernoulliCylinder_eq_Icc hr0.le hr1 w.1, Real.ediam_Icc, hw]
      exact le_of_eq (by congr 1; ring)
  have hcov : ∀ᶠ m : ℕ in atTop, Set.range (bernoulliCodingMap r) ⊆ ⋃ w, cover m w :=
    Eventually.of_forall fun m _ hx ↦ by
      rcases hx with ⟨ω, rfl⟩
      exact Set.mem_iUnion.mpr
        ⟨⟨seqRestrict ω m, mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω m)⟩,
          bernoulliCodingMap_mem_bernoulliCylinder_seqRestrict hr0 hr1 ω m⟩
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d : ℝ)
    (Set.range (bernoulliCodingMap r)) δ hδ_tend cover hdiam hcov
  have hsum_bound : ∀ m : ℕ,
      (∑ w : {w : Word Bool // w ∈ wordsOfLengthFinset Bool m}, ediam (cover m w) ^ (d : ℝ)) ≤
        ENNReal.ofReal ((2 / (1 - r)) ^ s) := fun m ↦ by
    have hterm : ∀ w : {w : Word Bool // w ∈ wordsOfLengthFinset Bool m},
        ediam (cover m w) ^ (d : ℝ) = ENNReal.ofReal ((2 / (1 - r)) ^ s * (r ^ s) ^ m) := fun w ↦ by
      have hw : w.1.length = m := mem_wordsOfLengthFinset_iff.mp w.2; dsimp [cover]
      rw [bernoulliCylinder_eq_Icc hr0.le hr1 w.1, Real.ediam_Icc, hw,
        show wordMap (bernoulliIFS r) w.1 0 + r ^ m / (1 - r) -
            (wordMap (bernoulliIFS r) w.1 0 - r ^ m / (1 - r)) = (2 / (1 - r)) * r ^ m by ring,
        show (d : ℝ) = s by rfl,
        ENNReal.ofReal_rpow_of_pos (mul_pos (div_pos zero_lt_two h1r) (pow_pos hr0 m)),
        Real.mul_rpow (div_nonneg zero_le_two h1r.le) (pow_nonneg hr0.le m),
        ← Real.rpow_natCast r m, ← Real.rpow_mul hr0.le, mul_comm (m : ℝ) s,
        Real.rpow_mul hr0.le, Real.rpow_natCast]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_wordsOfLengthFinset,
      Fintype.card_bool, nsmul_eq_mul,
      show ((2 ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ m) by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat],
      ← ENNReal.ofReal_mul (pow_nonneg zero_le_two m),
      show (2 : ℝ) ^ m * ((2 / (1 - r)) ^ s * (r ^ s) ^ m) =
        (2 / (1 - r)) ^ s * (2 * r ^ s) ^ m by rw [mul_pow]; ring,
      h2rs, one_pow, mul_one]
  exact ((hle.trans (liminf_le_of_frequently_le'
    ((Eventually.of_forall hsum_bound).frequently))).trans_lt ENNReal.ofReal_lt_top).ne

/-- For $0 < r < 1$, the upper Hausdorff dimension of `PaperLib.Dynamics.bernoulliConvolution r` is
at most
$-\log 2 / \log r$. -/
theorem upperMeasureHausdorffDim_bernoulliConvolution_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    upperMeasureHausdorffDim (bernoulliConvolution r) ≤
      ENNReal.ofReal (-Real.log 2 / Real.log r) := by
  have hsupp : bernoulliConvolution r (Set.range (bernoulliCodingMap r))ᶜ = 0 := by
    rw [bernoulliConvolution_eq_bernoulliSelfSimilarMeasure,
      bernoulliCodingMap_eq_affineSimCodingMap]
    exact bernoulliSelfSimilarMeasure_support (fun _ ↦ hr0) (fun _ ↦ hr1)
  exact (upperMeasureHausdorffDim_le_of_compl_eq_zero hsupp).trans
    (dimH_range_bernoulliCodingMap_le hr0 hr1)

/-- Subcritical Hausdorff dimension drop: for $0 < r < 1/2$,
$\overline{\dim}_{\mathrm{H}}(\mu_r) < 1$. -/
theorem upperMeasureHausdorffDim_bernoulliConvolution_lt_one {r : ℝ} (hr0 : 0 < r)
    (hr2 : r < 1 / 2) :
    upperMeasureHausdorffDim (bernoulliConvolution r) < 1 := by
  have hr1 : r < 1 := by linarith
  refine (upperMeasureHausdorffDim_bernoulliConvolution_le hr0 hr1).trans_lt ?_
  rw [← ENNReal.ofReal_one]; refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
  have hlogr_lt : Real.log r < -Real.log 2 := by
    have hlt := Real.log_lt_log hr0 hr2; rwa [one_div, Real.log_inv] at hlt
  rw [div_lt_one_of_neg (hlogr_lt.trans (neg_neg_of_pos (Real.log_pos one_lt_two)))]
  exact hlogr_lt

end PaperLib.Dynamics
