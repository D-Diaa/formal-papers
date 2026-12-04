module

public import PaperLib.Probability.Gaussian.Extreme.GaussianWalkMGF

import PaperLib.Probability.Gaussian.Extreme.GaussianWalkAsymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# General Drifted Gaussian Random Walk Supremum MGF and Siegmund Asymptotics

This file establishes the general $(\mu, \sigma, \theta)$ closed-form all-time supremum moment
generating function `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF` and the
Siegmund–Janssen–van Leeuwaarden $\sqrt{\delta}$ boundary-layer asymptotic expansion for negatively
drifted Gaussian random walks with step law $\mathcal{N}(-\mu \delta, \sigma^2 \delta)$, under
standard Lean axioms, by unit-variance rescaling ($\sigma = 1$) to
`PaperLib.ProbabilityTheory.gaussianWalkMGF` in
`PaperLib.Probability.Gaussian.Extreme.GaussianWalkMGF` and
`PaperLib.Probability.Gaussian.Extreme.GaussianWalkAsymptotics`.

## Main definitions

- `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF`: closed-form moment generating function for
  the all-time supremum of an i.i.d. $\mathcal{N}(-\mu \delta, \sigma^2 \delta)$ random walk,
  defined as `PaperLib.ProbabilityTheory.gaussianWalkMGF (θ * σ) (μ / σ) δ`.

## Main results

- `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF_def`,
  `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF_zero_theta`,
  `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF_pos`,
  `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF_sigma_one`: unit-variance rescaling identity,
  evaluation at $\theta = 0$, strict positivity, and compatibility with
  `PaperLib.ProbabilityTheory.gaussianWalkMGF` at unit volatility $\sigma = 1$.
- `PaperLib.ProbabilityTheory.integral_exp_mul_walkAllTimeMax_driftedGaussian_eq`: almost-sure
  boundedness of running maxima, exponential integrability, and exact Spitzer-series MGF identity
  $\mathbb{E}[e^{\theta M_\infty^\delta}] = \mathrm{driftedGaussianWalkMGF}(\mu, \sigma, \theta,
  \delta)$ for all $\mu > 0$, $\sigma > 0$, $\delta > 0$, and $\theta < 2\mu / \sigma^2$.
- `PaperLib.ProbabilityTheory.tendsto_driftedGaussianWalkMGF_sub_div_sqrt`,
  `PaperLib.ProbabilityTheory.isLittleO_driftedGaussianWalkMGF_sub`,
  `PaperLib.ProbabilityTheory.isLittleO_integral_exp_mul_walkAllTimeMax_driftedGaussian`,
  `PaperLib.ProbabilityTheory.exists_driftedGaussianWalk_family`: general $(\mu, \sigma, \theta)$
  Siegmund $\sqrt{\delta}$ MGF asymptotic (difference-quotient limit, `=o[𝓝[>] 0]`, and
  process-indexed forms) together with a canonical infinite-product realization on `ℕ → ℝ`.
- `PaperLib.ProbabilityTheory.gaussianWalkMGF_sub_isEquivalent`: small-step asymptotic equivalence
  $\frac{2\mu}{2\mu - \theta} - \mathrm{gaussianWalkMGF}(\theta, \mu, \delta) \sim
  -\frac{\theta\,\mathrm{Re}\,\zeta(1 / 2)}{\sqrt{2\pi}} \sqrt{\delta}\,
  \mathrm{gaussianWalkMGF}(\theta, \mu, \delta)$ as $\delta \to 0^+$ for $\mu > 0$,
  $\theta < 2\mu$, and $\theta \ne 0$.

## References

- F. Spitzer, *A combinatorial lemma and its application to probability theory*, Trans. Amer. Math.
  Soc. 82 (1956), 323–339, `doi:10.1090/s0002-9947-1956-0079851-x`.
- D. Siegmund, *Corrected diffusion approximations in certain random walk problems*, Adv. in Appl.
  Probab. 11 (1979), no. 4, 701–719, `doi:10.1017/s0001867800032997`.
- A. J. E. M. Janssen and J. S. H. van Leeuwaarden, *On Lerch's transcendent and the Gaussian
  random walk*, Ann. Appl. Probab. 17 (2007), no. 2, 421–439, `doi:10.1214/105051606000000781`.
- M. R. Leadbetter, G. Lindgren, and H. Rootzén, *Extremes and Related Properties of Random
  Sequences and Processes*, Springer-Verlag, New York, 1983, `doi:10.1007/978-1-4612-5449-2`.
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. 1, John Wiley &
  Sons, New York, 1968.

## Tags

Gaussian random walk, all-time supremum, moment generating function, Spitzer identity, Siegmund
asymptotic
-/

public section

open Asymptotics Filter MeasureTheory PaperLib.Probability ProbabilityTheory Real Set
open scoped Asymptotics MeasureTheory Pointwise Topology

namespace PaperLib.ProbabilityTheory

section DriftedGaussianWalk

/-- Closed-form moment generating function for the all-time supremum of an i.i.d. drifted Gaussian
random walk with step law $\mathcal{N}(-\mu \delta, \sigma^2 \delta)$, defined by rescaling
to unit variance ($\sigma = 1$) in `PaperLib.ProbabilityTheory.gaussianWalkMGF` at parameters
$\theta' = \theta \sigma$ and $\mu' = \mu / \sigma$. -/
noncomputable def driftedGaussianWalkMGF (μ σ θ δ : ℝ) : ℝ :=
  gaussianWalkMGF (θ * σ) (μ / σ) δ

/-- Unit-variance rescaling identity expressing
`PaperLib.ProbabilityTheory.driftedGaussianWalkMGF` in terms of
`PaperLib.ProbabilityTheory.gaussianWalkMGF`. -/
theorem driftedGaussianWalkMGF_def (μ σ θ δ : ℝ) :
    driftedGaussianWalkMGF μ σ θ δ = gaussianWalkMGF (θ * σ) (μ / σ) δ := by
  rw [driftedGaussianWalkMGF]

/-- Evaluating `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF` at $\theta = 0$ gives `1`. -/
@[simp, grind =]
theorem driftedGaussianWalkMGF_zero_theta (μ σ δ : ℝ) :
    driftedGaussianWalkMGF μ σ 0 δ = 1 := by
  rw [driftedGaussianWalkMGF_def, zero_mul, gaussianWalkMGF_zero_left]

/-- `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF` is strictly positive for all real
parameters. -/
theorem driftedGaussianWalkMGF_pos (μ σ θ δ : ℝ) :
    0 < driftedGaussianWalkMGF μ σ θ δ := by
  rw [driftedGaussianWalkMGF_def, gaussianWalkMGF_def]
  exact Real.exp_pos _

/-- Compatibility between `PaperLib.ProbabilityTheory.driftedGaussianWalkMGF` and
`PaperLib.ProbabilityTheory.gaussianWalkMGF` at unit volatility $\sigma = 1$. -/
@[simp, grind =]
theorem driftedGaussianWalkMGF_sigma_one (μ θ δ : ℝ) :
    driftedGaussianWalkMGF μ 1 θ δ = gaussianWalkMGF θ μ δ := by
  rw [driftedGaussianWalkMGF_def, mul_one, div_one]

private lemma rescaled_theta_lt_two_mul_div {μ σ θ : ℝ} (hσ : 0 < σ)
    (hθ : θ < 2 * μ / σ ^ 2) : θ * σ < 2 * (μ / σ) := by
  have hmul : (θ * σ) * σ < 2 * μ := by
    calc (θ * σ) * σ = θ * σ ^ 2 := by ring
      _ < 2 * μ := (lt_div_iff₀ (sq_pos_of_pos hσ)).mp hθ
  have hdiv : θ * σ < (2 * μ) / σ := (lt_div_iff₀ hσ).mpr hmul
  rwa [mul_div_assoc] at hdiv

private lemma hasLaw_rescaled_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hY : HasLaw Y (gaussianReal (-μ * δ) ((σ ^ 2 * δ).toNNReal)) P) :
    HasLaw (fun ω ↦ (1 / σ) * Y ω)
      (gaussianReal (-(μ / σ) * δ) δ.toNNReal) P := by
  have hmeas : Measurable (fun x : ℝ ↦ (1 / σ) * x) := measurable_const_mul (1 / σ)
  refine ⟨hmeas.comp_aemeasurable hY.aemeasurable, ?_⟩
  change P.map ((fun x : ℝ ↦ (1 / σ) * x) ∘ Y) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hY.aemeasurable,
    hY.map_eq, gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hδ.le]
    field_simp [hσ.ne']

private lemma walkSum_const_mul {Ω : Type*} (c : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkSum (fun j ω' ↦ c * X j ω') n ω = c * walkSum X n ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [walkSum_succ, walkSum_succ, ih, mul_add]

private lemma walkMax_const_mul {Ω : Type*} {c : ℝ} (hc : 0 ≤ c) (X : ℕ → Ω → ℝ) (m : ℕ)
    (ω : Ω) :
    walkMax (fun j ω' ↦ c * X j ω') m ω = c * walkMax X m ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [walkMax_succ, walkMax_succ, ih, walkSum_const_mul, mul_max_of_nonneg _ _ hc]

private lemma walkAllTimeMax_const_mul {Ω : Type*} {c : ℝ} (hc : 0 ≤ c) (X : ℕ → Ω → ℝ)
    (ω : Ω) :
    walkAllTimeMax (fun j ω' ↦ c * X j ω') ω = c * walkAllTimeMax X ω := by
  rw [walkAllTimeMax_def, walkAllTimeMax_def]
  have hrange : (Set.range fun m : ℕ ↦ walkMax (fun j ω' ↦ c * X j ω') m ω) =
      c • Set.range fun m : ℕ ↦ walkMax X m ω := by
    ext y
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨walkMax X m ω, ⟨m, rfl⟩, (walkMax_const_mul hc X m ω).symm⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, walkMax_const_mul hc X m ω⟩
  rw [hrange, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- **Closed-form all-time supremum MGF for general drifted Gaussian walks**: for $\mu > 0$,
$\sigma > 0$, $\delta > 0$, and $\theta < 2\mu / \sigma^2$, if `X : ℕ → Ω → ℝ` is an i.i.d.
random walk under `P` with step law $\mathcal{N}(-\mu \delta, \sigma^2 \delta)$, then its running
maxima are almost surely bounded above, $e^{\theta M_\infty}$ is integrable, and
$\mathbb{E}[e^{\theta M_\infty}] = \mathrm{driftedGaussianWalkMGF}(\mu, \sigma, \theta, \delta)$. -/
theorem integral_exp_mul_walkAllTimeMax_driftedGaussian_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    {μ σ δ θ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hδ : 0 < δ) (hθ : θ < 2 * μ / σ ^ 2)
    (hX : ∀ j, HasLaw (X j) (gaussianReal (-μ * δ) ((σ ^ 2 * δ).toNNReal)) P) :
    (∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)) ∧
      Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) P ∧
      ∫ ω, Real.exp (θ * walkAllTimeMax X ω) ∂P = driftedGaussianWalkMGF μ σ θ δ := by
  -- Step 1: Rescale steps by `c = 1 / σ` to the unit-variance Gaussian walk family.
  let c : ℝ := 1 / σ
  have hc : 0 < c := one_div_pos.mpr hσ
  let μ' : ℝ := μ / σ
  have hμ' : 0 < μ' := div_pos hμ hσ
  let θ' : ℝ := θ * σ
  have hθ' : θ' < 2 * μ' := rescaled_theta_lt_two_mul_div hσ hθ
  let Y : ℕ → Ω → ℝ := fun j ω ↦ c * X j ω
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ ↦ fun x : ℝ ↦ c * x) (fun _ ↦ measurable_const_mul c)
  have hY : ∀ j, HasLaw (Y j) (gaussianReal (-μ' * δ) δ.toNNReal) P :=
    fun j ↦ hasLaw_rescaled_gaussianReal hσ hδ (hX j)
  -- Step 2: Apply the unit-variance Spitzer-series MGF theorem to the rescaled walk `Y`.
  obtain ⟨hbddY, hintY, heqY⟩ :=
    integral_exp_mul_walkAllTimeMax_gaussian_eq hindY hμ' hδ hθ' hY
  -- Step 3: Transport almost-sure boundedness, integrability, and MGF value back to `X`.
  have hprod_eq : ∀ ω, θ' * walkAllTimeMax Y ω = θ * walkAllTimeMax X ω := fun ω ↦ by
    dsimp only [Y]
    rw [walkAllTimeMax_const_mul hc.le]
    dsimp only [θ', c]
    field_simp [hσ.ne']
  have hbddX : ∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω) := by
    filter_upwards [hbddY] with ω ⟨B, hB⟩
    refine ⟨B / c, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm : c * walkMax X m ω ≤ B := by
      rw [← walkMax_const_mul hc.le X m ω]
      exact hB ⟨m, rfl⟩
    exact (le_div_iff₀' hc).mpr hm
  have hfun : (fun ω ↦ Real.exp (θ' * walkAllTimeMax Y ω)) =
      fun ω ↦ Real.exp (θ * walkAllTimeMax X ω) := by
    ext ω
    rw [hprod_eq ω]
  rw [hfun] at hintY heqY
  exact ⟨hbddX, hintY, heqY⟩

/-- **Siegmund–Janssen–van Leeuwaarden Gaussian walk MGF square-root asymptotic** (difference
quotient form): for $\mu > 0$, $\sigma > 0$, and $\theta < 2\mu / \sigma^2$, as $\delta \to 0^+$,
$\frac{\frac{2\mu}{2\mu - \sigma^2 \theta} -
\mathrm{driftedGaussianWalkMGF}(\mu, \sigma, \theta, \delta)}{\sqrt{\delta}} \to
-\frac{\theta\,\sigma\,\mathrm{Re}\,\zeta(1 / 2)}{\sqrt{2\pi}}\,
\frac{2\mu}{2\mu - \sigma^2 \theta}$. -/
theorem tendsto_driftedGaussianWalkMGF_sub_div_sqrt {μ σ θ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hθ : θ < 2 * μ / σ ^ 2) :
    Tendsto
      (fun δ : ℝ ↦
        (2 * μ / (2 * μ - σ ^ 2 * θ) - driftedGaussianWalkMGF μ σ θ δ) / √δ)
      (𝓝[>] 0)
      (𝓝 (-(θ * σ * (riemannZeta (1 / 2)).re / √(2 * Real.pi)) *
        (2 * μ / (2 * μ - σ ^ 2 * θ)))) := by
  -- Step 1: Apply the unit-variance Siegmund limit at `μ' = μ / σ` and `θ' = θ * σ`.
  let μ' : ℝ := μ / σ
  have hμ' : 0 < μ' := div_pos hμ hσ
  let θ' : ℝ := θ * σ
  have hθ' : θ' < 2 * μ' := rescaled_theta_lt_two_mul_div hσ hθ
  have hbase := tendsto_gaussianWalkMGF_sub_div_sqrt hμ' hθ'
  -- Step 2: Rewrite the limiting mean and constant in terms of `(μ, σ, θ)`.
  have hden : 2 * μ - σ ^ 2 * θ ≠ 0 := by
    have hmul : θ * σ ^ 2 < 2 * μ := (lt_div_iff₀ (sq_pos_of_pos hσ)).mp hθ
    linarith
  have hden' : 2 * (μ / σ) - θ * σ ≠ 0 := sub_ne_zero.mpr hθ'.ne'
  have hL_eq : 2 * μ' / (2 * μ' - θ') = 2 * μ / (2 * μ - σ ^ 2 * θ) := by
    dsimp only [μ', θ']
    field_simp [hσ.ne', hden, hden']
  have hconst : θ' * (siegmundZetaConst / √2) * (2 * μ' / (2 * μ' - θ')) =
      -(θ * σ * (riemannZeta (1 / 2)).re / √(2 * Real.pi)) *
        (2 * μ / (2 * μ - σ ^ 2 * θ)) := by
    rw [hL_eq, siegmundZetaConst_def, Real.sqrt_mul zero_le_two]
    dsimp only [θ']
    field_simp [(Real.sqrt_pos.mpr two_pos).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne', hden]
  rw [hconst] at hbase
  refine hbase.congr fun δ ↦ ?_
  rw [hL_eq, ← driftedGaussianWalkMGF_def]

/-- **Siegmund–Janssen–van Leeuwaarden Gaussian walk MGF asymptotic** (multiplicative `=o[𝓝[>] 0]`
form): for $\mu > 0$, $\sigma > 0$, and $\theta < 2\mu / \sigma^2$,
$\mathrm{driftedGaussianWalkMGF}(\mu, \sigma, \theta, \delta) -
\frac{2\mu}{2\mu - \sigma^2 \theta}\bigl(1 + \frac{\theta\,\sigma\,\mathrm{Re}\,\zeta(1 / 2)}
{\sqrt{2\pi}}\sqrt{\delta}\bigr) = o(\sqrt{\delta})$ as $\delta \to 0^+$. -/
theorem isLittleO_driftedGaussianWalkMGF_sub {μ σ θ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hθ : θ < 2 * μ / σ ^ 2) :
    (fun δ : ℝ ↦ driftedGaussianWalkMGF μ σ θ δ -
        2 * μ / (2 * μ - σ ^ 2 * θ) *
          (1 + θ * σ * (riemannZeta (1 / 2)).re / √(2 * Real.pi) * √δ)) =o[𝓝[>] (0 : ℝ)]
      Real.sqrt := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · let L : ℝ := 2 * μ / (2 * μ - σ ^ 2 * θ)
    let c : ℝ := θ * σ * (riemannZeta (1 / 2)).re / √(2 * Real.pi)
    have htend :=
      ((tendsto_driftedGaussianWalkMGF_sub_div_sqrt hμ hσ hθ).sub_const (-c * L)).neg
    rw [sub_self, neg_zero] at htend
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hsq : √δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    dsimp only [L, c]
    field_simp [hsq]
    ring
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) h0
    exact False.elim ((Real.sqrt_pos.mpr hδ).ne' h0)

/-- **Process-indexed Siegmund–Janssen–van Leeuwaarden Gaussian walk MGF asymptotic**: for
$\mu > 0$, $\sigma > 0$, $\theta < 2\mu / \sigma^2$, and any grid-indexed family of i.i.d.
Gaussian random walks `X δ : ℕ → Ω δ → ℝ` under `P δ` with step law
$\mathcal{N}(-\mu \delta, \sigma^2 \delta)$ for every $\delta > 0$, the all-time supremum MGF
satisfies
$\mathbb{E}_{\delta}[e^{\theta M_\infty^\delta}] = \frac{2\mu}{2\mu - \sigma^2 \theta}
\bigl(1 + \frac{\theta\,\sigma\,\mathrm{Re}\,\zeta(1 / 2)}{\sqrt{2\pi}}\sqrt{\delta}\bigr) +
o(\sqrt{\delta})$ as $\delta \to 0^+$. -/
theorem isLittleO_integral_exp_mul_walkAllTimeMax_driftedGaussian
    {Ω : ℝ → Type*} [∀ δ, MeasurableSpace (Ω δ)] {P : ∀ δ, Measure (Ω δ)}
    {X : ∀ δ, ℕ → Ω δ → ℝ} {μ σ θ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hθ : θ < 2 * μ / σ ^ 2)
    (hX : ∀ δ > 0, iIndepFun (X δ) (P δ) ∧
      ∀ j, HasLaw (X δ j) (gaussianReal (-μ * δ) ((σ ^ 2 * δ).toNNReal)) (P δ)) :
    (fun δ : ℝ ↦ (∫ ω, Real.exp (θ * walkAllTimeMax (X δ) ω) ∂(P δ)) -
        2 * μ / (2 * μ - σ ^ 2 * θ) *
          (1 + θ * σ * (riemannZeta (1 / 2)).re / √(2 * Real.pi) * √δ)) =o[𝓝[>] (0 : ℝ)]
      Real.sqrt := by
  refine (isLittleO_driftedGaussianWalkMGF_sub hμ hσ hθ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  obtain ⟨hind, hlaw⟩ := hX δ hδ
  rw [(integral_exp_mul_walkAllTimeMax_driftedGaussian_eq hind hμ hσ hδ hθ hlaw).2.2]

/-- Canonical infinite-product realization on `ℕ → ℝ` (`Measure.infinitePi`) of a grid-indexed
family of i.i.d. negatively drifted Gaussian random walks satisfying both
`PaperLib.ProbabilityTheory.integral_exp_mul_walkAllTimeMax_driftedGaussian_eq` and
`PaperLib.ProbabilityTheory.isLittleO_integral_exp_mul_walkAllTimeMax_driftedGaussian`. -/
theorem exists_driftedGaussianWalk_family {μ σ θ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hθ : θ < 2 * μ / σ ^ 2) :
    ∃ (P : ℝ → Measure (ℕ → ℝ)) (X : ℝ → ℕ → (ℕ → ℝ) → ℝ),
      (∀ δ > 0, IsProbabilityMeasure (P δ) ∧ iIndepFun (X δ) (P δ) ∧
        (∀ j, HasLaw (X δ j) (gaussianReal (-μ * δ) ((σ ^ 2 * δ).toNNReal)) (P δ)) ∧
        (∀ᵐ ω ∂(P δ), BddAbove (Set.range fun m : ℕ ↦ walkMax (X δ) m ω)) ∧
        Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax (X δ) ω)) (P δ) ∧
        ∫ ω, Real.exp (θ * walkAllTimeMax (X δ) ω) ∂(P δ) =
          driftedGaussianWalkMGF μ σ θ δ) ∧
      ((fun δ : ℝ ↦ (∫ ω, Real.exp (θ * walkAllTimeMax (X δ) ω) ∂(P δ)) -
          2 * μ / (2 * μ - σ ^ 2 * θ) *
            (1 + θ * σ * (riemannZeta (1 / 2)).re / √(2 * Real.pi) * √δ)) =o[𝓝[>] (0 : ℝ)]
        Real.sqrt) := by
  let P : ℝ → Measure (ℕ → ℝ) := fun δ ↦
    Measure.infinitePi fun _ : ℕ ↦ gaussianReal (-μ * δ) ((σ ^ 2 * δ).toNNReal)
  let X : ℝ → ℕ → (ℕ → ℝ) → ℝ := fun _ j ω ↦ ω j
  have hind : ∀ δ, iIndepFun (X δ) (P δ) := fun δ ↦
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hlaw : ∀ δ j, HasLaw (X δ j) (gaussianReal (-μ * δ) ((σ ^ 2 * δ).toNNReal)) (P δ) :=
    fun δ j ↦ ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  refine ⟨P, X, fun δ hδ ↦ ⟨inferInstance, hind δ, hlaw δ,
      integral_exp_mul_walkAllTimeMax_driftedGaussian_eq (hind δ) hμ hσ hδ hθ (hlaw δ)⟩,
    isLittleO_integral_exp_mul_walkAllTimeMax_driftedGaussian hμ hσ hθ
      fun δ _ ↦ ⟨hind δ, hlaw δ⟩⟩

/-- Small-step asymptotic equivalence for unit-variance ($\sigma = 1$) drifted Gaussian walks:
for $\mu > 0$, $\theta < 2\mu$, and $\theta \ne 0$, as $\delta \to 0^+$,
$\frac{2\mu}{2\mu - \theta} - \mathrm{gaussianWalkMGF}(\theta, \mu, \delta) \sim
-\frac{\theta\,\mathrm{Re}\,\zeta(1 / 2)}{\sqrt{2\pi}} \sqrt{\delta}\,
\mathrm{gaussianWalkMGF}(\theta, \mu, \delta)$. -/
theorem gaussianWalkMGF_sub_isEquivalent {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ)
    (hθ0 : θ ≠ 0) :
    (fun δ : ℝ ↦ 2 * μ / (2 * μ - θ) - gaussianWalkMGF θ μ δ) ~[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦
        -(θ * (riemannZeta (1 / 2)).re / √(2 * Real.pi)) * √δ *
          gaussianWalkMGF θ μ δ) := by
  -- Step 1: Deduce `gaussianWalkMGF θ μ δ → 2 * μ / (2 * μ - θ)` from the Siegmund limit.
  have hbase := tendsto_gaussianWalkMGF_sub_div_sqrt hμ hθ
  have hsqrt_0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  let L : ℝ := 2 * μ / (2 * μ - θ)
  have hL_pos : 0 < L := div_pos (by linarith) (sub_pos.mpr hθ)
  have hmgf_lim : Tendsto (fun δ : ℝ ↦ gaussianWalkMGF θ μ δ) (𝓝[>] 0) (𝓝 L) := by
    have hmul := (tendsto_const_nhds (x := L)).sub (hbase.mul hsqrt_0)
    rw [mul_zero, sub_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    dsimp only [L]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hδ).ne', sub_sub_cancel]
  -- Step 2: Divide the difference-quotient limit by `c * gaussianWalkMGF θ μ δ`.
  let c : ℝ := θ * (siegmundZetaConst / √2)
  have hc_ne : c ≠ 0 := mul_ne_zero hθ0
    (div_ne_zero siegmundZetaConst_pos.ne' (Real.sqrt_pos.mpr two_pos).ne')
  have hden_lim : Tendsto (fun δ : ℝ ↦ c * gaussianWalkMGF θ μ δ) (𝓝[>] 0) (𝓝 (c * L)) :=
    hmgf_lim.const_mul c
  have hden_ne : c * L ≠ 0 := mul_ne_zero hc_ne hL_pos.ne'
  have hquot := hbase.div hden_lim hden_ne
  rw [div_self hden_ne] at hquot
  have hc' : -(θ * (riemannZeta (1 / 2)).re / √(2 * Real.pi)) = c := by
    dsimp only [c]
    rw [siegmundZetaConst_def, Real.sqrt_mul zero_le_two]
    ring
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr (hquot.congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [hc', gaussianWalkMGF_def]
    exact mul_ne_zero (mul_ne_zero hc_ne (Real.sqrt_pos.mpr hδ).ne') (Real.exp_pos _).ne'
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    dsimp only [Pi.div_apply]
    rw [hc']
    have hsq : √δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    have hmgf_ne : gaussianWalkMGF θ μ δ ≠ 0 := by
      rw [gaussianWalkMGF_def]
      exact (Real.exp_pos _).ne'
    field_simp [hsq, hc_ne, hmgf_ne]

end DriftedGaussianWalk

end PaperLib.ProbabilityTheory
