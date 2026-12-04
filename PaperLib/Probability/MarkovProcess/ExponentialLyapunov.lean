module

public import PaperLib.Probability.Coupling.MarkovianCoupling
public import PaperLib.Probability.Coupling.StickyCouplingKernel
public import PaperLib.Probability.Diffusion.SchwartzPolynomialGrowth
public import TauCeti.Probability.Distributions.Gaussian.Basic

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Exponential-Quadratic Lyapunov Weights, Product Weights, and Synchronous Gaussian Couplings

This module develops exponential-quadratic Lyapunov weights $V_c(x) = \exp(c\,\|x\|^2)$ on normed
additive commutative groups, additive product Lyapunov weights on product spaces, synchronous
coupling kernels for discrete-time multivariate Gaussian steps, and Gaussian integrability
witnesses:

1. **Exponential-quadratic Lyapunov weights** (`ProbabilityTheory.expSqLyapunovWeight`):
   positivity, monotonicity, half-rate squaring $V_{c/2}(x)^2 = V_c(x)$, polynomial weight
   domination $W_n(x) \le C\,V_c(x)$ for $c > 0$, weighted supremum space embeddings from
   $B_{W_n}^\infty$ and smooth polynomial-growth observables $\mathscr{S}(\mathbb{R}^d)$,
   $L^2(\mu)$ membership under half-rate weighted bounds, and domination of unweighted total
   variation by $V_c$-weighted total variation.
2. **Additive product Lyapunov weights** (`ProbabilityTheory.prodAddWeight`,
   `ProbabilityTheory.prodExpSqLyapunovWeight`): measurability, lower bounds, sublevel ball
   containment, integrability and expectation additivity under arbitrary couplings
   (`TauCeti.IsCoupling`), and indicator-sharpened two-point oscillation bounds.
3. **Synchronous Gaussian step coupling kernel** (`ProbabilityTheory.syncCouplingKernel`):
   Markov kernel property and marginal preservation for all noise scales $\sigma \in \mathbb{R}$.
4. **Gaussian integrability and sharpness witnesses**
   (`ProbabilityTheory.exists_expSqLyapunovWeight_integrable_stdGaussian`,
   `ProbabilityTheory.not_integrable_expSqLyapunovWeight_stdGaussian`): integrability of $V_{1/4}$
   and non-integrability of $V_1$ under the one-dimensional standard Gaussian measure.

## Main declarations

* `ProbabilityTheory.expSqLyapunovWeight`, `ProbabilityTheory.expSqLyapunovWeight_half_sq`,
  `ProbabilityTheory.polyLyapunovWeight_le_mul_expSqLyapunovWeight`,
  `ProbabilityTheory.InWeightedSupSpace.to_expSqLyapunovWeight`,
  `ProbabilityTheory.IsPolyGrowthSmooth.inWeightedSupSpace_expSqLyapunovWeight`,
  `ProbabilityTheory.memLp_two_of_inWeightedSupSpace_expSqLyapunovWeight_half`,
  `ProbabilityTheory.measureWeightedTVDist_one_le_expSqLyapunovWeight`: exponential-quadratic
  Lyapunov weight API.
* `ProbabilityTheory.prodAddWeight`, `ProbabilityTheory.prodExpSqLyapunovWeight`,
  `ProbabilityTheory.prodExpSqLyapunovWeight_le_norm_sq`,
  `ProbabilityTheory.integrable_prodAddWeight_of_isCoupling`,
  `ProbabilityTheory.integral_prodAddWeight_of_isCoupling`,
  `ProbabilityTheory.abs_sub_le_ite_weightedSupNorm_prodAddWeight`: product Lyapunov weights and
  coupling expectation identities.
* `ProbabilityTheory.syncCouplingKernel`, `ProbabilityTheory.isMarkovKernel_syncCouplingKernel`,
  `ProbabilityTheory.syncCouplingKernel_map_fst`, `ProbabilityTheory.syncCouplingKernel_map_snd`,
  `ProbabilityTheory.isCoupling_syncCouplingKernel`: synchronous Gaussian coupling kernel API.
* `ProbabilityTheory.exists_expSqLyapunovWeight_integrable_stdGaussian`,
  `ProbabilityTheory.not_integrable_expSqLyapunovWeight_stdGaussian`: one-dimensional Gaussian
  integrability and sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Exponential-Quadratic Lyapunov Weights -/

section ExpSqLyapunovWeight

variable {E : Type*} [NormedAddCommGroup E]

/-- Exponential-quadratic Lyapunov weight $V_c(x) = \exp(c\,\|x\|^2)$ on a normed additive
commutative group $E$. -/
def expSqLyapunovWeight (c : ℝ) (x : E) : ℝ := Real.exp (c * ‖x‖ ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.expSqLyapunovWeight`. -/
theorem expSqLyapunovWeight_def (c : ℝ) :
    expSqLyapunovWeight c = fun x : E ↦ Real.exp (c * ‖x‖ ^ 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.expSqLyapunovWeight`. -/
@[simp, grind =]
theorem expSqLyapunovWeight_apply (c : ℝ) (x : E) :
    expSqLyapunovWeight c x = Real.exp (c * ‖x‖ ^ 2) := by rfl

/-- Strict positivity of `ProbabilityTheory.expSqLyapunovWeight`. -/
theorem expSqLyapunovWeight_pos (c : ℝ) (x : E) : 0 < expSqLyapunovWeight c x :=
  Real.exp_pos _

/-- Nonnegativity of `ProbabilityTheory.expSqLyapunovWeight`. -/
theorem expSqLyapunovWeight_nonneg (c : ℝ) (x : E) : 0 ≤ expSqLyapunovWeight c x :=
  (expSqLyapunovWeight_pos c x).le

/-- Lower bound `1 ≤ expSqLyapunovWeight c x` for `0 ≤ c`. -/
theorem one_le_expSqLyapunovWeight {c : ℝ} (hc : 0 ≤ c) (x : E) :
    1 ≤ expSqLyapunovWeight c x := by
  rw [expSqLyapunovWeight_apply]
  exact Real.one_le_exp (mul_nonneg hc (sq_nonneg ‖x‖))

/-- Zero-rate evaluation: `expSqLyapunovWeight 0 x = 1`. -/
theorem expSqLyapunovWeight_zero (x : E) : expSqLyapunovWeight (0 : ℝ) x = 1 := by
  simp [expSqLyapunovWeight_apply]

/-- Origin evaluation: `expSqLyapunovWeight c 0 = 1`. -/
theorem expSqLyapunovWeight_apply_zero (c : ℝ) : expSqLyapunovWeight c (0 : E) = 1 := by
  simp [expSqLyapunovWeight_apply]

/-- Symmetry under negation: `expSqLyapunovWeight c (-x) = expSqLyapunovWeight c x`. -/
theorem expSqLyapunovWeight_neg (c : ℝ) (x : E) :
    expSqLyapunovWeight c (-x) = expSqLyapunovWeight c x := by
  simp [expSqLyapunovWeight_apply]

/-- Rate monotonicity: `c₁ ≤ c₂` implies `expSqLyapunovWeight c₁ x ≤ expSqLyapunovWeight c₂ x`. -/
theorem expSqLyapunovWeight_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (x : E) :
    expSqLyapunovWeight c₁ x ≤ expSqLyapunovWeight c₂ x := by
  rw [expSqLyapunovWeight_apply, expSqLyapunovWeight_apply]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖))

/-- Half-rate squaring identity `expSqLyapunovWeight (c / 2) x ^ 2 = expSqLyapunovWeight c x`. -/
theorem expSqLyapunovWeight_half_sq (c : ℝ) (x : E) :
    expSqLyapunovWeight (c / 2) x ^ 2 = expSqLyapunovWeight c x := by
  rw [expSqLyapunovWeight_apply, expSqLyapunovWeight_apply, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- Continuity of `expSqLyapunovWeight c`. -/
@[fun_prop]
theorem continuous_expSqLyapunovWeight (c : ℝ) : Continuous (expSqLyapunovWeight c : E → ℝ) := by
  rw [expSqLyapunovWeight_def]
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))

/-- Measurability of `expSqLyapunovWeight c` with respect to any $\sigma$-algebra containing open
sets. -/
@[fun_prop]
theorem measurable_expSqLyapunovWeight [MeasurableSpace E] [OpensMeasurableSpace E] (c : ℝ) :
    Measurable (expSqLyapunovWeight c : E → ℝ) :=
  (continuous_expSqLyapunovWeight c).measurable

/-- Exponential domination of polynomial Lyapunov weights: for every degree `n` and rate `c > 0`,
there exists `C > 0` such that `polyLyapunovWeight n x ≤ C * expSqLyapunovWeight c x` for all
`x : E`. -/
theorem polyLyapunovWeight_le_mul_expSqLyapunovWeight (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, polyLyapunovWeight n x ≤ C * expSqLyapunovWeight c x :=
  polyLyapunovWeight_le_exp_sq n hc

/-- Continuous embedding $B_{W_n}^\infty(E) \subseteq B_{V_c}^\infty(E)$ for every `n : ℕ` and
`c > 0`. -/
theorem InWeightedSupSpace.to_expSqLyapunovWeight [MeasurableSpace E] {n : ℕ} {c : ℝ} (hc : 0 < c)
    {f : E → ℝ} (hf : InWeightedSupSpace (polyLyapunovWeight n) f) :
    InWeightedSupSpace (expSqLyapunovWeight c) f := by
  obtain ⟨C, hC, hle⟩ := polyLyapunovWeight_le_mul_expSqLyapunovWeight (E := E) n hc
  exact hf.mono_weight_mul hC.le hle

/-- Every smooth polynomial-growth observable $f \in \mathscr{S}(\mathbb{R}^d)$ belongs to
$B_{V_c}^\infty(\mathbb{R}^d)$ for every `c > 0`. -/
theorem IsPolyGrowthSmooth.inWeightedSupSpace_expSqLyapunovWeight {d : ℕ} {c : ℝ} (hc : 0 < c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPolyGrowthSmooth f) :
    InWeightedSupSpace (expSqLyapunovWeight c) f := by
  obtain ⟨n, hn⟩ := ((isPolyGrowthSmooth_iff f).mp hf).2 0
  rw [eucMultiPartial_zero_eq] at hn
  exact hn.to_expSqLyapunovWeight hc

/-- Half-rate exponential-quadratic domination implies $L^2(\mu)$ membership whenever
$V_c \in L^1(\mu)$. -/
theorem memLp_two_of_inWeightedSupSpace_expSqLyapunovWeight_half [MeasurableSpace E]
    {μ : Measure E} {c : ℝ} (hc : 0 ≤ c) (hμ : Integrable (expSqLyapunovWeight c) μ)
    {f : E → ℝ} (hf : InWeightedSupSpace (expSqLyapunovWeight (c / 2)) f) :
    MemLp f 2 μ := by
  obtain ⟨C, hC, hb⟩ := hf.bdd
  rw [memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable]
  refine (hμ.const_mul (C ^ 2)).mono' (hf.measurable.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ C * expSqLyapunovWeight (c / 2) x :=
    mul_nonneg hC (zero_le_one.trans (one_le_expSqLyapunovWeight (div_nonneg hc zero_le_two) x))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))]
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs (f x)).symm
    _ ≤ (C * expSqLyapunovWeight (c / 2) x) ^ 2 := by nlinarith [abs_nonneg (f x), hb x, hnn]
    _ = C ^ 2 * expSqLyapunovWeight c x := by rw [mul_pow, expSqLyapunovWeight_half_sq]

/-- Comparison between unweighted normalized total variation and `expSqLyapunovWeight c`-weighted
total variation for `0 ≤ c`. -/
theorem measureWeightedTVDist_one_le_expSqLyapunovWeight [MeasurableSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (hμ : Integrable (expSqLyapunovWeight c) μ) (hν : Integrable (expSqLyapunovWeight c) ν) :
    measureWeightedTVDist (fun _ : E ↦ (1 : ℝ)) μ ν ≤
      measureWeightedTVDist (expSqLyapunovWeight c) μ ν :=
  measureWeightedTVDist_one_le_measureWeightedTVDist (one_le_expSqLyapunovWeight hc) hμ hν

end ExpSqLyapunovWeight

/-! ### 2. Additive Product Lyapunov Weights -/

section ProdWeights

/-- Additive product Lyapunov weight $(V_1 \oplus V_2)(x, y) = V_1(x) + V_2(y)$ on `E₁ × E₂`. -/
def prodAddWeight {E₁ E₂ : Type*} (V₁ : E₁ → ℝ) (V₂ : E₂ → ℝ) (p : E₁ × E₂) : ℝ :=
  V₁ p.1 + V₂ p.2

/-- Definitional unfolding of `ProbabilityTheory.prodAddWeight`. -/
theorem prodAddWeight_def {E₁ E₂ : Type*} (V₁ : E₁ → ℝ) (V₂ : E₂ → ℝ) :
    prodAddWeight V₁ V₂ = fun p : E₁ × E₂ ↦ V₁ p.1 + V₂ p.2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.prodAddWeight`. -/
@[simp, grind =]
theorem prodAddWeight_apply {E₁ E₂ : Type*} (V₁ : E₁ → ℝ) (V₂ : E₂ → ℝ) (p : E₁ × E₂) :
    prodAddWeight V₁ V₂ p = V₁ p.1 + V₂ p.2 := by rfl

/-- Strict positivity of `prodAddWeight` from strict positivity of its components. -/
theorem prodAddWeight_pos {E₁ E₂ : Type*} {V₁ : E₁ → ℝ} {V₂ : E₂ → ℝ} {p : E₁ × E₂}
    (h₁ : 0 < V₁ p.1) (h₂ : 0 < V₂ p.2) : 0 < prodAddWeight V₁ V₂ p :=
  add_pos h₁ h₂

/-- Nonnegativity of `prodAddWeight` from nonnegativity of its components. -/
theorem prodAddWeight_nonneg {E₁ E₂ : Type*} {V₁ : E₁ → ℝ} {V₂ : E₂ → ℝ} {p : E₁ × E₂}
    (h₁ : 0 ≤ V₁ p.1) (h₂ : 0 ≤ V₂ p.2) : 0 ≤ prodAddWeight V₁ V₂ p :=
  add_nonneg h₁ h₂

/-- Joint measurability of `prodAddWeight V₁ V₂` from measurability of `V₁` and `V₂`. -/
@[fun_prop]
theorem measurable_prodAddWeight {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {V₁ : E₁ → ℝ} {V₂ : E₂ → ℝ} (hV₁ : Measurable V₁) (hV₂ : Measurable V₂) :
    Measurable (prodAddWeight V₁ V₂) :=
  (hV₁.comp measurable_fst).add (hV₂.comp measurable_snd)

/-- Additive exponential-quadratic product Lyapunov weight
$V_c^{\oplus}(x, y) = \exp(c\,\|x\|^2) + \exp(c\,\|y\|^2)$ on `E₁ × E₂`. -/
def prodExpSqLyapunovWeight {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (c : ℝ) (p : E₁ × E₂) : ℝ :=
  expSqLyapunovWeight c p.1 + expSqLyapunovWeight c p.2

/-- Definitional unfolding of `ProbabilityTheory.prodExpSqLyapunovWeight`. -/
theorem prodExpSqLyapunovWeight_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (c : ℝ) :
    prodExpSqLyapunovWeight c =
      fun p : E₁ × E₂ ↦ expSqLyapunovWeight c p.1 + expSqLyapunovWeight c p.2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.prodExpSqLyapunovWeight`. -/
@[simp, grind =]
theorem prodExpSqLyapunovWeight_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (c : ℝ) (p : E₁ × E₂) :
    prodExpSqLyapunovWeight c p = expSqLyapunovWeight c p.1 + expSqLyapunovWeight c p.2 := by rfl

/-- Strict positivity of `ProbabilityTheory.prodExpSqLyapunovWeight`. -/
theorem prodExpSqLyapunovWeight_pos {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (c : ℝ) (p : E₁ × E₂) : 0 < prodExpSqLyapunovWeight c p :=
  add_pos (expSqLyapunovWeight_pos c p.1) (expSqLyapunovWeight_pos c p.2)

/-- Nonnegativity of `ProbabilityTheory.prodExpSqLyapunovWeight`. -/
theorem prodExpSqLyapunovWeight_nonneg {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (c : ℝ) (p : E₁ × E₂) : 0 ≤ prodExpSqLyapunovWeight c p :=
  (prodExpSqLyapunovWeight_pos c p).le

/-- Lower bound `2 ≤ prodExpSqLyapunovWeight c p` for `0 ≤ c`. -/
theorem two_le_prodExpSqLyapunovWeight {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {c : ℝ} (hc : 0 ≤ c) (p : E₁ × E₂) :
    2 ≤ prodExpSqLyapunovWeight c p := by
  rw [prodExpSqLyapunovWeight_apply]
  linarith [one_le_expSqLyapunovWeight hc p.1, one_le_expSqLyapunovWeight hc p.2]

/-- Lower bound `1 ≤ prodExpSqLyapunovWeight c p` for `0 ≤ c`. -/
theorem one_le_prodExpSqLyapunovWeight {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {c : ℝ} (hc : 0 ≤ c) (p : E₁ × E₂) :
    1 ≤ prodExpSqLyapunovWeight c p :=
  one_le_two.trans (two_le_prodExpSqLyapunovWeight hc p)

/-- Joint measurability of `prodExpSqLyapunovWeight c`. -/
@[fun_prop]
theorem measurable_prodExpSqLyapunovWeight {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [OpensMeasurableSpace E₁] [OpensMeasurableSpace E₂] (c : ℝ) :
    Measurable (prodExpSqLyapunovWeight c : E₁ × E₂ → ℝ) :=
  ((measurable_expSqLyapunovWeight c).comp measurable_fst).add
    ((measurable_expSqLyapunovWeight c).comp measurable_snd)

/-- Sublevel ball containment: `prodExpSqLyapunovWeight c p ≤ K` with `0 < c` confines both
coordinates to balls of squared radius `max 0 (Real.log K) / c`. -/
theorem prodExpSqLyapunovWeight_le_norm_sq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {c : ℝ} (hc : 0 < c) {K : ℝ} {p : E₁ × E₂}
    (hp : prodExpSqLyapunovWeight c p ≤ K) :
    ‖p.1‖ ^ 2 ≤ max 0 (Real.log K) / c ∧ ‖p.2‖ ^ 2 ≤ max 0 (Real.log K) / c := by
  have hK : 0 < K := lt_of_lt_of_le (prodExpSqLyapunovWeight_pos c p) hp
  simp only [prodExpSqLyapunovWeight_apply, expSqLyapunovWeight_apply] at hp
  have hlog : ∀ y : ℝ, Real.exp (c * y) ≤ K → y ≤ max 0 (Real.log K) / c := fun y hy ↦
    (le_div_iff₀' hc).mpr (((Real.le_log_iff_exp_le hK).mpr hy).trans (le_max_right 0 _))
  exact ⟨hlog (‖p.1‖ ^ 2) (by linarith [Real.exp_pos (c * ‖p.2‖ ^ 2)]),
    hlog (‖p.2‖ ^ 2) (by linarith [Real.exp_pos (c * ‖p.1‖ ^ 2)])⟩

/-- Integrability of `prodAddWeight V₁ V₂` under any coupling `π` of `μ` and `ν`. -/
theorem integrable_prodAddWeight_of_isCoupling {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] {π : Measure (E₁ × E₂)} {μ : Measure E₁} {ν : Measure E₂}
    (hπ : IsCoupling π μ ν) {V₁ : E₁ → ℝ} {V₂ : E₂ → ℝ}
    (hV₁ : Integrable V₁ μ) (hV₂ : Integrable V₂ ν) :
    Integrable (prodAddWeight V₁ V₂) π :=
  hπ.integrable_add_split hV₁ hV₂

/-- Expectation additivity of `prodAddWeight V₁ V₂` under any coupling `π` of `μ` and `ν`. -/
theorem integral_prodAddWeight_of_isCoupling {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] {π : Measure (E₁ × E₂)} {μ : Measure E₁} {ν : Measure E₂}
    (hπ : IsCoupling π μ ν) {V₁ : E₁ → ℝ} {V₂ : E₂ → ℝ}
    (hV₁ : Integrable V₁ μ) (hV₂ : Integrable V₂ ν) :
    ∫ p, prodAddWeight V₁ V₂ p ∂π = ∫ x, V₁ x ∂μ + ∫ y, V₂ y ∂ν := by
  simp only [prodAddWeight_apply]
  rw [integral_add (hπ.integrable_comp_fst hV₁) (hπ.integrable_comp_snd hV₂),
    hπ.integral_comp_fst hV₁.aestronglyMeasurable,
    hπ.integral_comp_snd hV₂.aestronglyMeasurable]

/-- Indicator-sharpened two-point oscillation bound written with `prodAddWeight V V`. -/
theorem abs_sub_le_ite_weightedSupNorm_prodAddWeight {E : Type*} [MeasurableSpace E]
    [DecidableEq E] {V f : E → ℝ} (hV : ∀ x, 0 < V x) (hf : InWeightedSupSpace V f) (x y : E) :
    |f x - f y| ≤ if x = y then 0 else weightedSupNorm V f * prodAddWeight V V (x, y) :=
  abs_sub_le_ite_weightedSupNorm_mul_add hV hf.bdd x y

end ProdWeights

/-! ### 3. Synchronous Gaussian Step Coupling Kernel -/

section SyncCouplingKernel

private lemma measurable_map_prod_param {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure β) [SFinite μ] (f : α → β → γ)
    (hf : Measurable (fun p : α × β ↦ f p.1 p.2)) : Measurable (fun a ↦ μ.map (f a)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hpair : Measurable (fun p : α × β ↦ s.indicator (1 : γ → ℝ≥0∞) (f p.1 p.2)) :=
    (measurable_const.indicator hs).comp hf
  have hmap : (fun a ↦ (μ.map (f a)) s) =
      fun a ↦ ∫⁻ b, s.indicator (1 : γ → ℝ≥0∞) (f a b) ∂μ := by
    ext a
    have hfa : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfa hs, ← lintegral_indicator_one (hfa hs)]; rfl
  rw [hmap]
  exact hpair.lintegral_prod_right'

/-- Synchronous coupling Markov kernel driving both discrete-time Gaussian steps with the same
standard Gaussian innovation `g`. -/
def syncCouplingKernel (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun z := (stdGaussian (EuclideanSpace ℝ (Fin d))).map
    (fun g ↦ (driftX z.1 + σ • g, driftY z.2 + σ • g))
  measurable' := measurable_map_prod_param _ _
    (((hx.comp (measurable_fst.comp measurable_fst)).add (measurable_snd.const_smul σ)).prodMk
      ((hy.comp (measurable_snd.comp measurable_fst)).add (measurable_snd.const_smul σ)))

/-- Definitional unfolding of `ProbabilityTheory.syncCouplingKernel`. -/
theorem syncCouplingKernel_def (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    (syncCouplingKernel d driftX driftY hx hy σ :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      fun z ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun g ↦ (driftX z.1 + σ • g, driftY z.2 + σ • g)) := by
  ext z : 1; rw [syncCouplingKernel]; rfl

/-- Pointwise evaluation of `ProbabilityTheory.syncCouplingKernel`. -/
@[simp, grind =]
theorem syncCouplingKernel_apply (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    syncCouplingKernel d driftX driftY hx hy σ z =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun g ↦ (driftX z.1 + σ • g, driftY z.2 + σ • g)) := by
  rw [syncCouplingKernel]; rfl

/-- `syncCouplingKernel` is a Markov kernel for any measurable drifts and any `σ : ℝ`. -/
instance isMarkovKernel_syncCouplingKernel (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ) :
    IsMarkovKernel (syncCouplingKernel d driftX driftY hx hy σ) :=
  ⟨fun z ↦ by
    rw [syncCouplingKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- The first marginal of `syncCouplingKernel` is `gaussianStepKernel d driftX hx σ`. -/
theorem syncCouplingKernel_map_fst (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (syncCouplingKernel d driftX driftY hx hy σ z).map Prod.fst =
      gaussianStepKernel d driftX hx σ z.1 := by
  rw [syncCouplingKernel_apply, Measure.map_map measurable_fst (by fun_prop),
    gaussianStepKernel_apply]
  rfl

/-- The second marginal of `syncCouplingKernel` is `gaussianStepKernel d driftY hy σ`. -/
theorem syncCouplingKernel_map_snd (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (syncCouplingKernel d driftX driftY hx hy σ z).map Prod.snd =
      gaussianStepKernel d driftY hy σ z.2 := by
  rw [syncCouplingKernel_apply, Measure.map_map measurable_snd (by fun_prop),
    gaussianStepKernel_apply]
  rfl

/-- For every `σ : ℝ`, `syncCouplingKernel` is a genuine coupling of the two Gaussian step
kernels. -/
theorem isCoupling_syncCouplingKernel (d : ℕ)
    (driftX driftY : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable driftX) (hy : Measurable driftY) (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    IsCoupling (syncCouplingKernel d driftX driftY hx hy σ (x, y))
      (gaussianStepKernel d driftX hx σ x) (gaussianStepKernel d driftY hy σ y) :=
  ⟨syncCouplingKernel_map_fst d driftX driftY hx hy σ (x, y),
    syncCouplingKernel_map_snd d driftX driftY hx hy σ (x, y)⟩

end SyncCouplingKernel

/-! ### 4. One-Dimensional Gaussian Integrability and Sharpness Witnesses -/

section GaussianWitnesses

private def equivOneD : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma norm_sq_equivOneD (r : ℝ) : ‖equivOneD r‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [equivOneD]

private lemma measurePreserving_equivOneD :
    MeasurePreserving equivOneD (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (volume_preserving_funUnique (Fin 1) ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 1))

private lemma integrable_expSqLyapunovWeight_stdGaussian_oneD_iff (c : ℝ) :
    Integrable (expSqLyapunovWeight c) (stdGaussian (EuclideanSpace ℝ (Fin 1))) ↔
      Integrable (fun r : ℝ ↦
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp ((c - 1 / 2) * r ^ 2)) volume := by
  let dens : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hdens_meas : Measurable dens := by dsimp only [dens]; fun_prop
  have hdens_nn : ∀ x, 0 ≤ dens x := fun _ ↦ by dsimp only [dens]; positivity
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin 1)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (dens x) := stdGaussian_eq_withDensity
  rw [hstd, integrable_withDensity_iff hdens_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← measurePreserving_equivOneD.integrable_comp_emb equivOneD.measurableEmbedding]
  refine integrable_congr (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mul_comm, ENNReal.toReal_ofReal (hdens_nn _)]
  dsimp only [dens]
  rw [expSqLyapunovWeight_apply, norm_sq_equivOneD, Fintype.card_fin, Nat.cast_one, mul_assoc,
    ← Real.exp_add]
  congr 2; ring

/-- Non-vacuity witness: in dimension `1`, `expSqLyapunovWeight (1 / 4)` is integrable with
respect to `stdGaussian (EuclideanSpace ℝ (Fin 1))`. -/
theorem exists_expSqLyapunovWeight_integrable_stdGaussian :
    Integrable (expSqLyapunovWeight (1 / 4 : ℝ)) (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  rw [integrable_expSqLyapunovWeight_stdGaussian_oneD_iff]
  have hneg : (fun r : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
      Real.exp (((1 / 4 : ℝ) - 1 / 2) * r ^ 2)) =
      fun r : ℝ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by
    ext r; congr 2; ring
  rw [hneg]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

/-- Sharpness witness: in dimension `1`, `expSqLyapunovWeight 1` fails to be integrable with
respect to `stdGaussian (EuclideanSpace ℝ (Fin 1))`. -/
theorem not_integrable_expSqLyapunovWeight_stdGaussian :
    ¬ Integrable (expSqLyapunovWeight (1 : ℝ)) (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  rw [integrable_expSqLyapunovWeight_stdGaussian_oneD_iff]
  intro hint
  let C : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hconst_int : Integrable (fun _ : ℝ ↦ C) (volume : Measure ℝ) := by
    refine hint.mono' measurable_const.aestronglyMeasurable (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos hC_pos]
    have hexp1 : 1 ≤ Real.exp (((1 : ℝ) - 1 / 2) * r ^ 2) :=
      Real.one_le_exp (by nlinarith [sq_nonneg r])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp1 hC_pos.le
  rw [integrable_const_iff] at hconst_int
  rcases hconst_int with h0 | hfin
  · exact hC_pos.ne' h0
  · exact not_isFiniteMeasure_iff.mpr (by simp) hfin

end GaussianWitnesses

end ProbabilityTheory
