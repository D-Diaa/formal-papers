/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Structure-Agnostic Partial Linear Models and Black-Box Learner Minimax Risk

This module develops the covariate space, identifiability theory, localized Rademacher
complexity admissibility classes, and structure-agnostic minimax risk functionals for partial
linear models $(X, T, Y) \in [0, 1]^d \times \mathbb{R} \times \mathbb{R}$ with uniform covariate
design $\nu_d$ and black-box nuisance learners.

## Main definitions

- `PaperLib.Statistics.PartialLinear.nuUniform`, `PaperLib.Statistics.PartialLinear.l2NormSq`,
  `PaperLib.Statistics.PartialLinear.l2Norm`,
  `PaperLib.Statistics.PartialLinear.boundedMeasurableFuncs`: uniform product measure $\nu_d$ on
  `Fin d → unitInterval`, $L^2(\nu_d)$ norm, and uniformly bounded measurable function class
  $\mathcal{T}_{c_0}$.
- `PaperLib.Statistics.PartialLinear.sigmaX`, `PaperLib.Statistics.PartialLinear.sigmaXT`,
  `PaperLib.Statistics.PartialLinear.IsPartialLinearLaw`,
  `PaperLib.Statistics.PartialLinear.betaFunctional`,
  `PaperLib.Statistics.PartialLinear.plmParamSet`: covariate and treatment-covariate
  sub-$\sigma$-algebras, $(c_0, \sigma)$-bounded partial linear model laws, Robinson's
  identifiability ratio $\beta(\mathbb{P})$, and the resulting model family.
- `PaperLib.Statistics.PartialLinear.diffClass`,
  `PaperLib.Statistics.PartialLinear.locRademacher`,
  `PaperLib.Statistics.PartialLinear.IsWitnessingClass`,
  `PaperLib.Statistics.PartialLinear.admissibleTargetClasses`: symmetrized difference classes,
  localized Rademacher complexity, and admissible target-class budgets.
- `PaperLib.Statistics.PartialLinear.minimaxPLMRiskENN`,
  `PaperLib.Statistics.PartialLinear.minimaxPLMRisk`,
  `PaperLib.Statistics.PartialLinear.minimaxPLMRiskL1ENN`,
  `PaperLib.Statistics.PartialLinear.minimaxPLMRiskL1`,
  `PaperLib.Statistics.PartialLinear.rhoFloor`, `PaperLib.Statistics.PartialLinear.barGamma`:
  structure-agnostic MSE and $L^1$ minimax risks, critical-radius logarithmic floor, and
  remainder envelope.

## Main results

- `PaperLib.Statistics.PartialLinear.betaFunctional_eq_of_isPartialLinearLaw`: Robinson coefficient
  identifiability $\beta(\mathbb{P}) = \beta$ and residual treatment variance bound $\ge \sigma$.
- `PaperLib.Statistics.PartialLinear.zero_mem_admissibleTargetClasses`,
  `PaperLib.Statistics.PartialLinear.isPartialLinearLaw_zero_rademacher`: non-vacuity of the
  admissible target classes and $(c_0, \sigma)$-bounded partial linear model laws.
- `PaperLib.Statistics.PartialLinear.minimaxPLMRisk_le_sq`,
  `PaperLib.Statistics.PartialLinear.minimaxPLMRiskL1_le`,
  `PaperLib.Statistics.PartialLinear.minimaxPLMRiskL1_sq_le_minimaxPLMRisk`: finite upper bounds
  on minimax MSE and $L^1$ risk and the Cauchy–Schwarz comparison
  $\mathcal{E}_{n, L^1}^2 \le \mathcal{E}_n$.

## References

- P. M. Robinson (1988), *Root-N-Consistent Semiparametric Regression*, Econometrica **56**(4),
  931–954, `doi:10.2307/1912705`.
- A. B. Tsybakov (2008), *Introduction to Nonparametric Estimation*, Springer,
  `doi:10.1007/b13794`.
- A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press,
  `doi:10.1017/cbo9780511802256`.

## Tags

partial linear model, semiparametric estimation, localized Rademacher complexity, minimax risk,
identifiability
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Statistics.PartialLinear

section Spaces

/-- Uniform product probability measure $\nu_d = \mathrm{vol}_{[0, 1]}^{\otimes d}$ on
`Fin d → unitInterval`. -/
@[expose] def nuUniform (d : ℕ) : Measure (Fin d → unitInterval) :=
  Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval)

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.nuUniform`. -/
theorem nuUniform_def (d : ℕ) :
    nuUniform d = Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval) :=
  rfl

/-- `nuUniform d` is a probability measure on `Fin d → unitInterval`. -/
@[expose] instance instIsProbabilityMeasureNuUniform (d : ℕ) :
    IsProbabilityMeasure (nuUniform d) := by
  rw [nuUniform_def]
  infer_instance

/-- Squared $L^2(\nu_d)$ norm $\int_{[0, 1]^d} f(x)^2\,d\nu_d(x)$. -/
@[expose] def l2NormSq (d : ℕ) (f : (Fin d → unitInterval) → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂nuUniform d

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.l2NormSq`. -/
theorem l2NormSq_def (d : ℕ) (f : (Fin d → unitInterval) → ℝ) :
    l2NormSq d f = ∫ x, f x ^ 2 ∂nuUniform d :=
  rfl

/-- $L^2(\nu_d)$ norm $\sqrt{\int_{[0, 1]^d} f(x)^2\,d\nu_d(x)}$. -/
@[expose] def l2Norm (d : ℕ) (f : (Fin d → unitInterval) → ℝ) : ℝ :=
  √(l2NormSq d f)

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.l2Norm`. -/
theorem l2Norm_def (d : ℕ) (f : (Fin d → unitInterval) → ℝ) :
    l2Norm d f = √(∫ x, f x ^ 2 ∂nuUniform d) :=
  rfl

/-- Squared $L^2(\nu_d)$ norm of the zero function vanishes. -/
@[simp, grind =]
theorem l2NormSq_zero (d : ℕ) : l2NormSq d 0 = 0 := by
  simp [l2NormSq_def]

/-- $L^2(\nu_d)$ norm of the zero function vanishes. -/
@[simp, grind =]
theorem l2Norm_zero (d : ℕ) : l2Norm d 0 = 0 := by
  simp [l2Norm_def]

/-- Squared $L^2(\nu_d)$ norm is nonnegative. -/
theorem l2NormSq_nonneg (d : ℕ) (f : (Fin d → unitInterval) → ℝ) : 0 ≤ l2NormSq d f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- $L^2(\nu_d)$ norm is nonnegative. -/
theorem l2Norm_nonneg (d : ℕ) (f : (Fin d → unitInterval) → ℝ) : 0 ≤ l2Norm d f :=
  Real.sqrt_nonneg _

/-- Squaring `l2Norm d f` recovers `l2NormSq d f`. -/
theorem l2Norm_sq (d : ℕ) (f : (Fin d → unitInterval) → ℝ) :
    l2Norm d f ^ 2 = l2NormSq d f :=
  Real.sq_sqrt (l2NormSq_nonneg d f)

/-- Negation invariance of `l2Norm`. -/
theorem l2Norm_neg (d : ℕ) (f : (Fin d → unitInterval) → ℝ) :
    l2Norm d (-f) = l2Norm d f := by
  simp [l2Norm_def]

/-- Symmetry of the $L^2(\nu_d)$ distance `l2Norm d (f - g)`. -/
theorem l2Norm_sub_comm (d : ℕ) (f g : (Fin d → unitInterval) → ℝ) :
    l2Norm d (f - g) = l2Norm d (g - f) := by
  have h : f - g = -(g - f) := by ext x; simp
  rw [h, l2Norm_neg]

/-- Positive homogeneity of `l2Norm` under scalar multiplication. -/
theorem l2Norm_const_mul (d : ℕ) (c : ℝ) (f : (Fin d → unitInterval) → ℝ) :
    l2Norm d (fun x ↦ c * f x) = |c| * l2Norm d f := by
  rw [l2Norm_def, l2Norm_def]
  have h1 : (fun x ↦ (c * f x) ^ 2) = fun x ↦ c ^ 2 * f x ^ 2 := by
    ext x
    ring
  rw [h1, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Uniform pointwise bound $|f(x)| \le C$ implies $\|f\|_{2, \nu_d} \le C$. -/
theorem l2Norm_le_of_abs_le {d : ℕ} {f : (Fin d → unitInterval) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x, |f x| ≤ C) :
    l2Norm d f ≤ C := by
  rw [l2Norm_def]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hC)
  have hsq_le : ∀ x, f x ^ 2 ≤ C ^ 2 := fun x ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbdd x) 2
  have hint : Integrable (fun x ↦ f x ^ 2) (nuUniform d) :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq_le x)
  calc
    ∫ x, f x ^ 2 ∂nuUniform d
        ≤ ∫ _ : Fin d → unitInterval, C ^ 2 ∂nuUniform d :=
          integral_mono hint (integrable_const _) hsq_le
    _ = C ^ 2 := by simp

/-- The space $\mathcal{T}_{c_0}$ of measurable functions $f : [0, 1]^d \to \mathbb{R}$ satisfying
$|f(x)| \le c_0$ everywhere. -/
@[expose] def boundedMeasurableFuncs (d : ℕ) (c0 : ℝ) : Set ((Fin d → unitInterval) → ℝ) :=
  {f | Measurable f ∧ ∀ x, |f x| ≤ c0}

/-- Definitional characterization of membership in `boundedMeasurableFuncs`. -/
theorem mem_boundedMeasurableFuncs_iff {d : ℕ} {c0 : ℝ}
    {f : (Fin d → unitInterval) → ℝ} :
    f ∈ boundedMeasurableFuncs d c0 ↔ Measurable f ∧ ∀ x, |f x| ≤ c0 :=
  Iff.rfl

/-- The zero function belongs to `boundedMeasurableFuncs d c0` whenever `0 ≤ c0`. -/
theorem zero_mem_boundedMeasurableFuncs {d : ℕ} {c0 : ℝ} (hc0 : 0 ≤ c0) :
    (0 : (Fin d → unitInterval) → ℝ) ∈ boundedMeasurableFuncs d c0 :=
  ⟨measurable_zero, fun _ ↦ by simpa using hc0⟩

/-- Monotonicity of `boundedMeasurableFuncs d` in the uniform bound `c0`. -/
theorem boundedMeasurableFuncs_mono {d : ℕ} {c1 c2 : ℝ} (hc : c1 ≤ c2) :
    boundedMeasurableFuncs d c1 ⊆ boundedMeasurableFuncs d c2 := fun _ hf ↦
  ⟨hf.1, fun x ↦ (hf.2 x).trans hc⟩

/-- Every function in `boundedMeasurableFuncs d c0` is `nuUniform d`-integrable. -/
theorem integrable_of_mem_boundedMeasurableFuncs {d : ℕ} {c0 : ℝ}
    {f : (Fin d → unitInterval) → ℝ} (hf : f ∈ boundedMeasurableFuncs d c0) :
    Integrable f (nuUniform d) :=
  Integrable.of_bound hf.1.aestronglyMeasurable c0 (ae_of_all _ fun x ↦ hf.2 x)

/-- Every function in `boundedMeasurableFuncs d c0` satisfies `l2Norm d f ≤ c0` for `0 ≤ c0`. -/
theorem l2Norm_le_of_mem_boundedMeasurableFuncs {d : ℕ} {c0 : ℝ} (hc0 : 0 ≤ c0)
    {f : (Fin d → unitInterval) → ℝ} (hf : f ∈ boundedMeasurableFuncs d c0) :
    l2Norm d f ≤ c0 :=
  l2Norm_le_of_abs_le hf.1 hc0 hf.2

end Spaces

section PartialLinearModel

/-- Sub-$\sigma$-algebra $\sigma(X)$ on $[0, 1]^d \times \mathbb{R} \times \mathbb{R}$ generated by
the covariate coordinate `Prod.fst`. -/
@[expose, instance_reducible]
def sigmaX (d : ℕ) : MeasurableSpace ((Fin d → unitInterval) × ℝ × ℝ) :=
  MeasurableSpace.comap Prod.fst inferInstance

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.sigmaX`. -/
theorem sigmaX_def (d : ℕ) :
    sigmaX d = MeasurableSpace.comap Prod.fst inferInstance :=
  rfl

/-- Sub-$\sigma$-algebra $\sigma(X, T)$ on $[0, 1]^d \times \mathbb{R} \times \mathbb{R}$
generated by the covariate and treatment coordinates `(z.1, z.2.1)`. -/
@[expose, instance_reducible]
def sigmaXT (d : ℕ) : MeasurableSpace ((Fin d → unitInterval) × ℝ × ℝ) :=
  MeasurableSpace.comap (fun z ↦ (z.1, z.2.1)) inferInstance

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.sigmaXT`. -/
theorem sigmaXT_def (d : ℕ) :
    sigmaXT d = MeasurableSpace.comap (fun z ↦ (z.1, z.2.1)) inferInstance :=
  rfl

/-- `sigmaX d` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on
`((Fin d → unitInterval) × ℝ × ℝ)`. -/
theorem sigmaX_le (d : ℕ) : sigmaX d ≤ (inferInstance : MeasurableSpace _) :=
  measurable_fst.comap_le

/-- `sigmaXT d` is a sub-$\sigma$-algebra of the product $\sigma$-algebra on
`((Fin d → unitInterval) × ℝ × ℝ)`. -/
theorem sigmaXT_le (d : ℕ) : sigmaXT d ≤ (inferInstance : MeasurableSpace _) :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le

/-- Monotonicity $\sigma(X) \le \sigma(X, T)$. -/
theorem sigmaX_le_sigmaXT (d : ℕ) : sigmaX d ≤ sigmaXT d := by
  rw [sigmaX_def, sigmaXT_def]
  have h : (Prod.fst : (Fin d → unitInterval) × ℝ × ℝ → _) =
      Prod.fst ∘ (fun z ↦ (z.1, z.2.1)) := rfl
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- A probability measure $P$ on $[0, 1]^d \times \mathbb{R} \times \mathbb{R}$ satisfies the
$(c_0, \sigma)$-bounded partial linear model with parameters $(\mu, \beta, \pi)$ if $X \sim \nu_d$,
$\mu, \pi \in \mathcal{T}_{c_0}$, $|\beta| \le c_0$, both residuals
$|\varepsilon_T|, |\varepsilon_Y| \le c_0$ $P$-a.s., $\mathbb{E}_P[\varepsilon_T \mid X] = 0$,
$\mathbb{E}_P[\varepsilon_T^2 \mid X] \ge \sigma$, and $\mathbb{E}_P[\varepsilon_Y \mid X, T] = 0$
$P$-a.s. -/
structure IsPartialLinearLaw (d : ℕ) (c0 σ : ℝ)
    (P : Measure ((Fin d → unitInterval) × ℝ × ℝ))
    (μ : (Fin d → unitInterval) → ℝ) (β : ℝ)
    (piFn : (Fin d → unitInterval) → ℝ) : Prop where
  /-- `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- The covariate marginal `P.map Prod.fst` equals `nuUniform d`. -/
  map_fst : P.map Prod.fst = nuUniform d
  /-- The outcome baseline nuisance `μ` lies in `boundedMeasurableFuncs d c0`. -/
  mu_mem : μ ∈ boundedMeasurableFuncs d c0
  /-- The treatment propensity nuisance `piFn` lies in `boundedMeasurableFuncs d c0`. -/
  pi_mem : piFn ∈ boundedMeasurableFuncs d c0
  /-- The treatment effect `β` satisfies `|β| ≤ c0`. -/
  abs_beta_le : |β| ≤ c0
  /-- Both residuals $\varepsilon_T = T - \pi(X)$ and $\varepsilon_Y = Y - \beta T - \mu(X)$
  are bounded in magnitude by `c0` $P$-almost surely. -/
  ae_abs_noise_le :
    ∀ᵐ z ∂P, |z.2.1 - piFn z.1| ≤ c0 ∧ |z.2.2 - β * z.2.1 - μ z.1| ≤ c0
  /-- Conditional mean-zero condition $\mathbb{E}_P[\varepsilon_T \mid X] = 0$ $P$-a.s. -/
  condExp_epsT : P[fun z ↦ z.2.1 - piFn z.1 | sigmaX d] =ᵐ[P] 0
  /-- Conditional second-moment overlap $\mathbb{E}_P[\varepsilon_T^2 \mid X] \ge \sigma$
  $P$-a.s. -/
  ae_condExp_epsT_sq_ge :
    ∀ᵐ z ∂P, σ ≤ P[fun w ↦ (w.2.1 - piFn w.1) ^ 2 | sigmaX d] z
  /-- Conditional mean-zero condition $\mathbb{E}_P[\varepsilon_Y \mid X, T] = 0$ $P$-a.s. -/
  condExp_epsY : P[fun z ↦ z.2.2 - β * z.2.1 - μ z.1 | sigmaXT d] =ᵐ[P] 0

/-- The identifiability functional
$\beta(\mathbb{P}) = \mathbb{E}_{\mathbb{P}}[(T - \mathbb{E}_{\mathbb{P}}[T \mid X]) Y] /
\mathbb{E}_{\mathbb{P}}[(T - \mathbb{E}_{\mathbb{P}}[T \mid X]) T]$. -/
@[expose] def betaFunctional (d : ℕ) (P : Measure ((Fin d → unitInterval) × ℝ × ℝ)) : ℝ :=
  (∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.2 ∂P) /
    (∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.1 ∂P)

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.betaFunctional`. -/
theorem betaFunctional_def (d : ℕ) (P : Measure ((Fin d → unitInterval) × ℝ × ℝ)) :
    betaFunctional d P =
      (∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.2 ∂P) /
        (∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.1 ∂P) :=
  rfl

/-- The parameter class $\mathcal{P}_{c_0, \sigma}(\mathcal{F}_\mu, \mathcal{F}_\pi)$ of all
partial linear model laws whose nuisance functions lie in $\mathcal{F}_\mu$ and $\mathcal{F}_\pi$.
-/
@[expose] def plmParamSet (d : ℕ) (c0 σ : ℝ)
    (Fμ Fπ : Set ((Fin d → unitInterval) → ℝ)) :
    Set (Measure ((Fin d → unitInterval) × ℝ × ℝ)) :=
  {P | ∃ μ ∈ Fμ, ∃ piFn ∈ Fπ, ∃ β : ℝ, IsPartialLinearLaw d c0 σ P μ β piFn}

/-- Definitional characterization of membership in `plmParamSet`. -/
theorem mem_plmParamSet_iff {d : ℕ} {c0 σ : ℝ}
    {Fμ Fπ : Set ((Fin d → unitInterval) → ℝ)}
    {P : Measure ((Fin d → unitInterval) × ℝ × ℝ)} :
    P ∈ plmParamSet d c0 σ Fμ Fπ ↔
      ∃ μ ∈ Fμ, ∃ piFn ∈ Fπ, ∃ β : ℝ, IsPartialLinearLaw d c0 σ P μ β piFn :=
  Iff.rfl

private lemma integrable_of_measurable_of_ae_bound {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ᵐ x ∂P, |f x| ≤ C) : Integrable f P := by
  refine Integrable.of_bound hf.aestronglyMeasurable (max C 0) ?_
  filter_upwards [hbdd] with x hx
  exact (Real.norm_eq_abs _).trans_le (hx.trans (le_max_left C 0))

private lemma stronglyMeasurable_comp_fst {d : ℕ} {f : (Fin d → unitInterval) → ℝ}
    (hf : Measurable f) :
    StronglyMeasurable[sigmaX d] (fun z : (Fin d → unitInterval) × ℝ × ℝ ↦ f z.1) :=
  (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

private lemma stronglyMeasurable_comp_xt {d : ℕ} {f : (Fin d → unitInterval) × ℝ → ℝ}
    (hf : Measurable f) :
    StronglyMeasurable[sigmaXT d]
      (fun z : (Fin d → unitInterval) × ℝ × ℝ ↦ f (z.1, z.2.1)) :=
  (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

private lemma integral_mul_eq_zero_of_condExp_eq_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {P : @Measure Ω m0} [SigmaFinite (P.trim hm)]
    {g h : Ω → ℝ} (hg : StronglyMeasurable[m] g) (hh : Integrable h P)
    (hgh : Integrable (g * h) P) (hce : P[h | m] =ᵐ[P] 0) :
    ∫ z, g z * h z ∂P = 0 := by
  change ∫ z, (g * h) z ∂P = 0
  rw [← integral_condExp hm]
  have hpull := condExp_mul_of_stronglyMeasurable_left hg hgh hh
  have hzero : P[g * h | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hce] with z hz1 hz2
    rw [hz1, Pi.mul_apply, hz2, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae hzero]
  simp

/-- Under $\sigma > 0$, any law satisfying `IsPartialLinearLaw d c0 σ P μ β piFn` uniquely
identifies the treatment coefficient via `betaFunctional d P = β` and has residual treatment
variance at least $\sigma$. -/
theorem betaFunctional_eq_of_isPartialLinearLaw {d : ℕ} {c0 σ : ℝ} (hσ : 0 < σ)
    {P : Measure ((Fin d → unitInterval) × ℝ × ℝ)}
    {μ piFn : (Fin d → unitInterval) → ℝ} {β : ℝ}
    (hP : IsPartialLinearLaw d c0 σ P μ β piFn) :
    σ ≤ (∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.1 ∂P) ∧
      betaFunctional d P = β := by
  -- Step 1: Establish measurability and integrability of residuals and cross products.
  have : IsProbabilityMeasure P := hP.isProb
  have : SigmaFinite (P.trim (sigmaX_le d)) := inferInstance
  have : SigmaFinite (P.trim (sigmaXT_le d)) := inferInstance
  have hc0 : 0 ≤ c0 := le_trans (abs_nonneg β) hP.abs_beta_le
  let epsT : (Fin d → unitInterval) × ℝ × ℝ → ℝ := fun z ↦ z.2.1 - piFn z.1
  let epsY : (Fin d → unitInterval) × ℝ × ℝ → ℝ := fun z ↦ z.2.2 - β * z.2.1 - μ z.1
  let piZ : (Fin d → unitInterval) × ℝ × ℝ → ℝ := fun z ↦ piFn z.1
  let muZ : (Fin d → unitInterval) × ℝ × ℝ → ℝ := fun z ↦ μ z.1
  let tZ : (Fin d → unitInterval) × ℝ × ℝ → ℝ := fun z ↦ z.2.1
  let yZ : (Fin d → unitInterval) × ℝ × ℝ → ℝ := fun z ↦ z.2.2
  have hpi_meas : Measurable piZ := hP.pi_mem.1.comp measurable_fst
  have hmu_meas : Measurable muZ := hP.mu_mem.1.comp measurable_fst
  have ht_meas : Measurable tZ := measurable_fst.comp measurable_snd
  have hy_meas : Measurable yZ := measurable_snd.comp measurable_snd
  have hepsT_meas : Measurable epsT := ht_meas.sub hpi_meas
  have hepsY_meas : Measurable epsY := (hy_meas.sub (measurable_const.mul ht_meas)).sub hmu_meas
  have haeT : ∀ᵐ z ∂P, |tZ z| ≤ 2 * c0 := by
    filter_upwards [hP.ae_abs_noise_le] with z hz
    have h1 : |tZ z| ≤ |epsT z| + |piZ z| := by
      simpa [epsT, piZ, tZ] using abs_add_le (z.2.1 - piFn z.1) (piFn z.1)
    linarith [hz.1, hP.pi_mem.2 z.1]
  have hint_pi : Integrable piZ P :=
    integrable_of_measurable_of_ae_bound hpi_meas (ae_of_all _ fun z ↦ hP.pi_mem.2 z.1)
  have hint_epsT : Integrable epsT P :=
    integrable_of_measurable_of_ae_bound hepsT_meas (hP.ae_abs_noise_le.mono fun _ h ↦ h.1)
  have hint_epsY : Integrable epsY P :=
    integrable_of_measurable_of_ae_bound hepsY_meas (hP.ae_abs_noise_le.mono fun _ h ↦ h.2)
  have hint_epsT_sq : Integrable (fun z ↦ epsT z ^ 2) P :=
    integrable_of_measurable_of_ae_bound (hepsT_meas.pow_const 2)
      (hP.ae_abs_noise_le.mono fun _ h ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h.1 2)
  have hint_epsT_pi : Integrable (piZ * epsT) P :=
    integrable_of_measurable_of_ae_bound (hpi_meas.mul hepsT_meas)
      (hP.ae_abs_noise_le.mono fun z h ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hP.pi_mem.2 z.1) h.1 (abs_nonneg _) hc0)
  have hint_epsT_mu : Integrable (muZ * epsT) P :=
    integrable_of_measurable_of_ae_bound (hmu_meas.mul hepsT_meas)
      (hP.ae_abs_noise_le.mono fun z h ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hP.mu_mem.2 z.1) h.1 (abs_nonneg _) hc0)
  have hint_epsT_epsY : Integrable (epsT * epsY) P :=
    integrable_of_measurable_of_ae_bound (hepsT_meas.mul hepsY_meas)
      (hP.ae_abs_noise_le.mono fun z h ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul h.1 h.2 (abs_nonneg _) hc0)
  have hint_epsT_t : Integrable (fun z ↦ epsT z * tZ z) P :=
    integrable_of_measurable_of_ae_bound (hepsT_meas.mul ht_meas)
      (by
        filter_upwards [hP.ae_abs_noise_le, haeT] with z hz htz
        rw [abs_mul]
        exact mul_le_mul hz.1 htz (abs_nonneg _) hc0)
  -- Step 2: Identify `E[T | X] = piFn(X)` a.s. and prove nuisance/noise orthogonality.
  have hcondT : P[tZ | sigmaX d] =ᵐ[P] piZ := by
    have hsum : tZ = piZ + epsT := by ext z; simp [tZ, piZ, epsT]
    rw [hsum]
    have hadd := condExp_add hint_pi hint_epsT (sigmaX d)
    have hpi_ce : P[piZ | sigmaX d] = piZ :=
      condExp_of_stronglyMeasurable (sigmaX_le d) (stronglyMeasurable_comp_fst hP.pi_mem.1) hint_pi
    filter_upwards [hadd, hP.condExp_epsT] with z hz1 hz2
    rw [hz1, Pi.add_apply, hpi_ce, hz2, Pi.zero_apply, add_zero]
  have hdiff_ae : (fun z ↦ z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) =ᵐ[P] epsT := by
    filter_upwards [hcondT] with z hz
    simp only [tZ] at hz
    simp [epsT, piZ, hz]
  have h_epsT_pi_zero : ∫ z, piZ z * epsT z ∂P = 0 :=
    integral_mul_eq_zero_of_condExp_eq_zero (sigmaX_le d)
      (stronglyMeasurable_comp_fst hP.pi_mem.1) hint_epsT hint_epsT_pi hP.condExp_epsT
  have h_epsT_mu_zero : ∫ z, muZ z * epsT z ∂P = 0 :=
    integral_mul_eq_zero_of_condExp_eq_zero (sigmaX_le d)
      (stronglyMeasurable_comp_fst hP.mu_mem.1) hint_epsT hint_epsT_mu hP.condExp_epsT
  have h_epsT_epsY_zero : ∫ z, epsT z * epsY z ∂P = 0 :=
    integral_mul_eq_zero_of_condExp_eq_zero (sigmaXT_le d)
      (stronglyMeasurable_comp_xt (measurable_snd.sub (hP.pi_mem.1.comp measurable_fst)))
      hint_epsY hint_epsT_epsY hP.condExp_epsY
  -- Step 3: Verify the residual variance lower bound `≥ σ` and simplify `betaFunctional d P = β`.
  have hden_eq_epsT_t :
      ∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.1 ∂P = ∫ z, epsT z * tZ z ∂P :=
    integral_congr_ae (hdiff_ae.mono fun z hz ↦ by simp [hz, tZ])
  have hnum_eq_epsT_y :
      ∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.2 ∂P = ∫ z, epsT z * yZ z ∂P :=
    integral_congr_ae (hdiff_ae.mono fun z hz ↦ by simp [hz, yZ])
  have h_epsT_t_eq_sq : ∫ z, epsT z * tZ z ∂P = ∫ z, epsT z ^ 2 ∂P := by
    have hsplit : (fun z ↦ epsT z * tZ z) = fun z ↦ epsT z ^ 2 + (piZ * epsT) z := by
      ext z; simp only [tZ, piZ, epsT, Pi.mul_apply]; ring
    rw [hsplit, integral_add hint_epsT_sq hint_epsT_pi]
    change ∫ z, epsT z ^ 2 ∂P + ∫ z, piZ z * epsT z ∂P = ∫ z, epsT z ^ 2 ∂P
    rw [h_epsT_pi_zero, add_zero]
  have hden_ge : σ ≤ ∫ z, epsT z ^ 2 ∂P := by
    rw [← integral_condExp (sigmaX_le d)]
    calc σ = ∫ _, σ ∂P := by simp
      _ ≤ ∫ z, P[fun w ↦ (w.2.1 - piFn w.1) ^ 2 | sigmaX d] z ∂P :=
        integral_mono_ae (integrable_const σ) integrable_condExp hP.ae_condExp_epsT_sq_ge
  have h_epsT_y_eq : ∫ z, epsT z * yZ z ∂P = β * ∫ z, epsT z * tZ z ∂P := by
    have hsplit : (fun z ↦ epsT z * yZ z) =
        fun z ↦ β * (epsT z * tZ z) + ((muZ * epsT) z + (epsT * epsY) z) := by
      ext z; simp only [yZ, tZ, muZ, epsT, epsY, Pi.mul_apply]; ring
    have hint_sum : Integrable (fun z ↦ (muZ * epsT) z + (epsT * epsY) z) P :=
      hint_epsT_mu.add hint_epsT_epsY
    rw [hsplit, integral_add (hint_epsT_t.const_mul β) hint_sum,
      integral_const_mul, integral_add hint_epsT_mu hint_epsT_epsY]
    change β * ∫ z, epsT z * tZ z ∂P +
        ((∫ z, muZ z * epsT z ∂P) + (∫ z, epsT z * epsY z ∂P)) = β * ∫ z, epsT z * tZ z ∂P
    rw [h_epsT_mu_zero, h_epsT_epsY_zero, add_zero, add_zero]
  have hden_ge' : σ ≤ ∫ z, (z.2.1 - P[fun w ↦ w.2.1 | sigmaX d] z) * z.2.1 ∂P := by
    rw [hden_eq_epsT_t, h_epsT_t_eq_sq]
    exact hden_ge
  have hden_pos : 0 < ∫ z, epsT z * tZ z ∂P := by
    rw [h_epsT_t_eq_sq]
    exact lt_of_lt_of_le hσ hden_ge
  refine ⟨hden_ge', ?_⟩
  rw [betaFunctional_def, hnum_eq_epsT_y, hden_eq_epsT_t, h_epsT_y_eq,
    mul_div_cancel_right₀ _ hden_pos.ne']

end PartialLinearModel

section ComplexityAndRisk

/-- Difference class $\partial \mathcal{G} := \{g_1 - g_2 \mid g_1, g_2 \in \mathcal{G}\}$. -/
@[expose] def diffClass {α : Type*} (G : Set (α → ℝ)) : Set (α → ℝ) :=
  {w | ∃ g1 ∈ G, ∃ g2 ∈ G, w = g1 - g2}

/-- Definitional characterization of membership in `diffClass`. -/
theorem mem_diffClass_iff {α : Type*} {G : Set (α → ℝ)} {w : α → ℝ} :
    w ∈ diffClass G ↔ ∃ g1 ∈ G, ∃ g2 ∈ G, w = g1 - g2 :=
  Iff.rfl

/-- The zero function belongs to `diffClass G` whenever `G` is nonempty. -/
theorem zero_mem_diffClass {α : Type*} {G : Set (α → ℝ)} (hG : G.Nonempty) :
    (0 : α → ℝ) ∈ diffClass G :=
  let ⟨g, hg⟩ := hG
  ⟨g, hg, g, hg, (sub_self g).symm⟩

/-- Localized Rademacher complexity
$\mathcal{R}_n(\delta; \mathcal{W}) := \mathbb{E}_{X_{1:n}, \xi_{1:n}} [
\sup_{w \in \mathcal{W}, \|w\|_2 \le \delta} \frac{1}{n} \sum_{i=1}^n \xi_i w(X_i) ]_+$,
defined via extended Lebesgue integration over $X_{1:n} \sim \nu_d^{\otimes n}$ and
independent $\xi_{1:n} \sim \mathrm{Rad}^{\otimes n}$ so uncountable suprema remain well-defined.
-/
@[expose] def locRademacher (d n : ℕ) (δ : ℝ) (W : Set ((Fin d → unitInterval) → ℝ)) : ℝ :=
  (∫⁻ p : (Fin n → Fin d → unitInterval) × (Fin n → ℝ),
    ENNReal.ofReal (sSup ((fun w : (Fin d → unitInterval) → ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i * w (p.1 i)) '' {w ∈ W | l2Norm d w ≤ δ}))
    ∂((Measure.pi fun _ : Fin n ↦ nuUniform d).prod
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure))).toReal

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.locRademacher`. -/
theorem locRademacher_def (d n : ℕ) (δ : ℝ) (W : Set ((Fin d → unitInterval) → ℝ)) :
    locRademacher d n δ W =
      (∫⁻ p : (Fin n → Fin d → unitInterval) × (Fin n → ℝ),
        ENNReal.ofReal (sSup ((fun w : (Fin d → unitInterval) → ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i * w (p.1 i)) '' {w ∈ W | l2Norm d w ≤ δ}))
        ∂((Measure.pi fun _ : Fin n ↦ nuUniform d).prod
          (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure))).toReal :=
  rfl

/-- Localized Rademacher complexity is nonnegative. -/
theorem locRademacher_nonneg (d n : ℕ) (δ : ℝ) (W : Set ((Fin d → unitInterval) → ℝ)) :
    0 ≤ locRademacher d n δ W :=
  ENNReal.toReal_nonneg

/-- Localized Rademacher complexity of the singleton zero class vanishes for every radius `δ`. -/
@[simp, grind =]
theorem locRademacher_singleton_zero (d n : ℕ) (δ : ℝ) :
    locRademacher d n δ ({(0 : (Fin d → unitInterval) → ℝ)} : Set _) = 0 := by
  rw [locRademacher_def]
  by_cases hδ : 0 ≤ δ
  · have hset : {(0 : (Fin d → unitInterval) → ℝ)} ∩ {w | l2Norm d w ≤ δ} =
        {(0 : (Fin d → unitInterval) → ℝ)} := by
      ext w
      simp [hδ]
    have hs : ∀ p : (Fin n → Fin d → unitInterval) × (Fin n → ℝ),
        sSup ((fun w : (Fin d → unitInterval) → ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i * w (p.1 i)) ''
          {w ∈ ({(0 : (Fin d → unitInterval) → ℝ)} : Set _) | l2Norm d w ≤ δ}) = 0 := fun p ↦ by
      have hsub : {w ∈ ({(0 : (Fin d → unitInterval) → ℝ)} : Set _) | l2Norm d w ≤ δ} =
          {(0 : (Fin d → unitInterval) → ℝ)} := hset
      rw [hsub]
      simp
    simp_rw [hs]
    simp
  · have hset : {w ∈ ({(0 : (Fin d → unitInterval) → ℝ)} : Set _) | l2Norm d w ≤ δ} = ∅ := by
      ext w
      simp only [mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hw⟩
      exact hδ (by simpa using hw)
    simp_rw [hset]
    simp

/-- A learner class $\mathcal{G}$ witnesses admissibility of a target class $\mathcal{F}$ at
approximation budget $a$ and stochastic budget $s$ if $\mathcal{G}$ is nonempty,
$\mathcal{G} \subseteq \mathcal{T}_{c_0}$, $\sup_{f \in \mathcal{F}} \inf_{g \in \mathcal{G}}
\|f - g\|_2 \le a$, and $\mathcal{R}_n(\delta; \partial \mathcal{G}) \le \delta s$ for all
$\delta \ge s$. -/
@[expose] def IsWitnessingClass (d n : ℕ) (c0 a s : ℝ)
    (F G : Set ((Fin d → unitInterval) → ℝ)) : Prop :=
  G.Nonempty ∧ G ⊆ boundedMeasurableFuncs d c0 ∧
    (∀ f ∈ F, sInf ((fun g ↦ l2Norm d (f - g)) '' G) ≤ a) ∧
    (∀ δ : ℝ, s ≤ δ → locRademacher d n δ (diffClass G) ≤ δ * s)

/-- Definitional characterization of `PaperLib.Statistics.PartialLinear.IsWitnessingClass`. -/
theorem isWitnessingClass_iff {d n : ℕ} {c0 a s : ℝ}
    {F G : Set ((Fin d → unitInterval) → ℝ)} :
    IsWitnessingClass d n c0 a s F G ↔
      G.Nonempty ∧ G ⊆ boundedMeasurableFuncs d c0 ∧
        (∀ f ∈ F, sInf ((fun g ↦ l2Norm d (f - g)) '' G) ≤ a) ∧
        (∀ δ : ℝ, s ≤ δ → locRademacher d n δ (diffClass G) ≤ δ * s) :=
  Iff.rfl

/-- Admissible target classes $\mathcal{H}_{n, c_0}(a, s)$ admitting a witnessing learner class
with approximation budget $a$ and localized Rademacher budget $s$. -/
@[expose] def admissibleTargetClasses (d n : ℕ) (c0 a s : ℝ) :
    Set (Set ((Fin d → unitInterval) → ℝ)) :=
  {F | F ⊆ boundedMeasurableFuncs d c0 ∧ ∃ G, IsWitnessingClass d n c0 a s F G}

/-- Definitional characterization of membership in `admissibleTargetClasses`. -/
theorem mem_admissibleTargetClasses_iff {d n : ℕ} {c0 a s : ℝ}
    {F : Set ((Fin d → unitInterval) → ℝ)} :
    F ∈ admissibleTargetClasses d n c0 a s ↔
      F ⊆ boundedMeasurableFuncs d c0 ∧ ∃ G, IsWitnessingClass d n c0 a s F G :=
  Iff.rfl

/-- Extended-nonnegative structure-agnostic minimax mean-squared error
$\mathcal{E}_n(c_0, \sigma; a_\mu, s_\mu, a_\pi, s_\pi) \in [0, \infty]$ over measurable
estimators on $2n$ i.i.d. observations. -/
@[expose] def minimaxPLMRiskENN (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) : ℝ≥0∞ :=
  ⨆ Fμ : admissibleTargetClasses d n c0 aμ sμ,
    ⨆ Fπ : admissibleTargetClasses d n c0 aπ sπ,
      ⨅ βhat : {f : (Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ) → ℝ // Measurable f},
        ⨆ P : plmParamSet d c0 σ Fμ.1 Fπ.1,
          ∫⁻ z, ENNReal.ofReal ((βhat.1 z - betaFunctional d P.1) ^ 2)
            ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)

/-- Real-valued structure-agnostic minimax mean-squared error
$\mathcal{E}_n(c_0, \sigma; a_\mu, s_\mu, a_\pi, s_\pi)$. -/
@[expose] def minimaxPLMRisk (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) : ℝ :=
  (minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ).toReal

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.minimaxPLMRisk`. -/
theorem minimaxPLMRisk_def (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) :
    minimaxPLMRisk d n c0 σ aμ sμ aπ sπ =
      (minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ).toReal :=
  rfl

/-- The structure-agnostic minimax mean-squared error is nonnegative. -/
theorem minimaxPLMRisk_nonneg (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) :
    0 ≤ minimaxPLMRisk d n c0 σ aμ sμ aπ sπ :=
  ENNReal.toReal_nonneg

/-- Extended-nonnegative structure-agnostic minimax $L^1$ risk over measurable estimators on $2n$
i.i.d. observations. -/
@[expose] def minimaxPLMRiskL1ENN (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) : ℝ≥0∞ :=
  ⨆ Fμ : admissibleTargetClasses d n c0 aμ sμ,
    ⨆ Fπ : admissibleTargetClasses d n c0 aπ sπ,
      ⨅ βhat : {f : (Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ) → ℝ // Measurable f},
        ⨆ P : plmParamSet d c0 σ Fμ.1 Fπ.1,
          ∫⁻ z, ENNReal.ofReal |βhat.1 z - betaFunctional d P.1|
            ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)

/-- Real-valued structure-agnostic minimax $L^1$ risk. -/
@[expose] def minimaxPLMRiskL1 (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) : ℝ :=
  (minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ).toReal

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.minimaxPLMRiskL1`. -/
theorem minimaxPLMRiskL1_def (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) :
    minimaxPLMRiskL1 d n c0 σ aμ sμ aπ sπ =
      (minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ).toReal :=
  rfl

/-- The structure-agnostic minimax $L^1$ risk is nonnegative. -/
theorem minimaxPLMRiskL1_nonneg (d n : ℕ) (c0 σ aμ sμ aπ sπ : ℝ) :
    0 ≤ minimaxPLMRiskL1 d n c0 σ aμ sμ aπ sπ :=
  ENNReal.toReal_nonneg

/-- Critical-radius logarithmic floor $\rho_n = \sqrt{(\log n) / n}$. -/
@[expose] def rhoFloor (n : ℕ) : ℝ :=
  √(Real.log n / n)

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.rhoFloor`. -/
theorem rhoFloor_def (n : ℕ) : rhoFloor n = √(Real.log n / n) := rfl

/-- `rhoFloor n` is nonnegative. -/
theorem rhoFloor_nonneg (n : ℕ) : 0 ≤ rhoFloor n := Real.sqrt_nonneg _

/-- Inflated upper-bound deterministic remainder
$\bar{\Gamma} = \min\{a_\mu(a_\pi + \bar{s}_\pi) + (a_\mu + \bar{s}_\mu)^2,
a_\pi(a_\mu + \bar{s}_\mu) + (a_\pi + \bar{s}_\pi)^2\}$ with $\bar{s}_q = \max\{s_q, \rho\}$. -/
@[expose] def barGamma (aμ sμ aπ sπ ρ : ℝ) : ℝ :=
  min (aμ * (aπ + max sπ ρ) + (aμ + max sμ ρ) ^ 2)
    (aπ * (aμ + max sμ ρ) + (aπ + max sπ ρ) ^ 2)

/-- Definitional expansion of `PaperLib.Statistics.PartialLinear.barGamma`. -/
theorem barGamma_def (aμ sμ aπ sπ ρ : ℝ) :
    barGamma aμ sμ aπ sπ ρ =
      min (aμ * (aπ + max sπ ρ) + (aμ + max sμ ρ) ^ 2)
        (aπ * (aμ + max sμ ρ) + (aπ + max sπ ρ) ^ 2) :=
  rfl

end ComplexityAndRisk

section NonVacuityAndBounds

/-- The singleton zero class `{0}` belongs to `admissibleTargetClasses d n c0 a s` for every
$c_0, a, s \ge 0$. -/
theorem zero_mem_admissibleTargetClasses {d n : ℕ} {c0 a s : ℝ}
    (hc0 : 0 ≤ c0) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ({(0 : (Fin d → unitInterval) → ℝ)} : Set _) ∈ admissibleTargetClasses d n c0 a s := by
  have hsub : ({(0 : (Fin d → unitInterval) → ℝ)} : Set _) ⊆ boundedMeasurableFuncs d c0 := by
    intro f hf
    rw [mem_singleton_iff] at hf
    rw [hf]
    exact zero_mem_boundedMeasurableFuncs hc0
  refine ⟨hsub, {0}, ⟨0, rfl⟩, hsub, fun f hf ↦ ?_, fun δ hδ ↦ ?_⟩
  · rw [mem_singleton_iff] at hf
    simp [hf, ha]
  · have hdiff : diffClass ({(0 : (Fin d → unitInterval) → ℝ)} : Set _) = {0} := by
      ext w
      simp [diffClass]
    rw [hdiff, locRademacher_singleton_zero]
    exact mul_nonneg (hs.trans hδ) hs

private lemma condExp_sigmaX_prod_const {d : ℕ} {f : ℝ × ℝ → ℝ} {c : ℝ}
    (hf_int : Integrable (fun z : (Fin d → unitInterval) × ℝ × ℝ ↦ f z.2)
      ((nuUniform d).prod (TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure)))
    (hf_eq : ∫ p : ℝ × ℝ, f p
      ∂(TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) = c) :
    ((nuUniform d).prod (TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure))[fun z ↦ f z.2 | sigmaX d] =ᵐ[
      (nuUniform d).prod (TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure)] fun _ ↦ c := by
  let rad := TauCeti.Probability.rademacherMeasure
  let Q : Measure ((Fin d → unitInterval) × ℝ × ℝ) := (nuUniform d).prod (rad.prod rad)
  have hm : sigmaX d ≤ (inferInstance : MeasurableSpace _) := sigmaX_le d
  have : SigmaFinite (Q.trim hm) := inferInstance
  have hQ_fst : Q.map Prod.fst = nuUniform d := by simp [Q]
  have hce : (fun _ : (Fin d → unitInterval) × ℝ × ℝ ↦ c) =ᵐ[Q] Q[fun z ↦ f z.2 | sigmaX d] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
      (fun _ _ _ ↦ integrableOn_const) ?_ stronglyMeasurable_const.aestronglyMeasurable
    intro s hs _
    obtain ⟨A, hA, rfl⟩ := hs
    have hset :
        (Prod.fst ⁻¹' A : Set ((Fin d → unitInterval) × ℝ × ℝ)) = A ×ˢ (univ : Set (ℝ × ℝ)) := by
      ext z; simp
    have hsetInt : ∫ z in Prod.fst ⁻¹' A, f z.2 ∂Q =
        (nuUniform d).real A * ∫ p : ℝ × ℝ, f p ∂(rad.prod rad) := by
      rw [hset]
      simpa using setIntegral_prod_mul (μ := nuUniform d) (ν := rad.prod rad)
        (fun _ ↦ (1 : ℝ)) f A univ
    rw [setIntegral_const, hsetInt, hf_eq, ← hQ_fst, smul_eq_mul, Measure.real_def,
      Measure.real_def, Measure.map_apply measurable_fst hA]
  exact hce.symm

/-- Non-vacuity witness: the independent product measure $\nu_d \otimes \mathrm{Rad} \otimes
\mathrm{Rad}$ satisfies `IsPartialLinearLaw d c0 σ _ 0 0 0` whenever $c_0 \ge 1$ and
$\sigma \le 1$. -/
theorem isPartialLinearLaw_zero_rademacher {d : ℕ} {c0 σ : ℝ} (hc0 : 1 ≤ c0) (hσ : σ ≤ 1) :
    IsPartialLinearLaw d c0 σ
      ((nuUniform d).prod (TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure)) 0 0 0 := by
  -- Step 1: Establish almost-everywhere `±1` support and integrability for `T`, `T²`, and `Y`.
  let rad := TauCeti.Probability.rademacherMeasure
  let Q : Measure ((Fin d → unitInterval) × ℝ × ℝ) := (nuUniform d).prod (rad.prod rad)
  have hrad_ae : ∀ᵐ t ∂rad, t = 1 ∨ t = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hQ_aeT : ∀ᵐ z ∂Q, z.2.1 = 1 ∨ z.2.1 = -1 :=
    (Measure.quasiMeasurePreserving_snd (μ := nuUniform d) (ν := rad.prod rad)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := rad) (ν := rad)).ae hrad_ae)
  have hQ_aeY : ∀ᵐ z ∂Q, z.2.2 = 1 ∨ z.2.2 = -1 :=
    (Measure.quasiMeasurePreserving_snd (μ := nuUniform d) (ν := rad.prod rad)).ae
      ((Measure.quasiMeasurePreserving_snd (μ := rad) (ν := rad)).ae hrad_ae)
  have hQ_T_int : Integrable (fun z : (Fin d → unitInterval) × ℝ × ℝ ↦ z.2.1) Q := by
    refine integrable_of_measurable_of_ae_bound (measurable_fst.comp measurable_snd) (C := 1) ?_
    filter_upwards [hQ_aeT] with z hT
    rcases hT with hT | hT <;> simp [hT]
  have hQ_Tsq_int : Integrable (fun z : (Fin d → unitInterval) × ℝ × ℝ ↦ z.2.1 ^ 2) Q := by
    refine integrable_of_measurable_of_ae_bound
      ((measurable_fst.comp measurable_snd).pow_const 2) (C := 1) ?_
    filter_upwards [hQ_aeT] with z hT
    rcases hT with hT | hT <;> simp [hT]
  have hQ_Y_int : Integrable (fun z : (Fin d → unitInterval) × ℝ × ℝ ↦ z.2.2) Q := by
    refine integrable_of_measurable_of_ae_bound (measurable_snd.comp measurable_snd) (C := 1) ?_
    filter_upwards [hQ_aeY] with z hY
    rcases hY with hY | hY <;> simp [hY]
  -- Step 2: Compute the marginal Rademacher moments `𝔼[T] = 0` and `𝔼[T²] = 1`.
  have hrT0 : ∫ p : ℝ × ℝ, p.1 ∂(rad.prod rad) = 0 := by
    rw [integral_fun_fst (f := fun x : ℝ ↦ x), probReal_univ, one_smul]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have hrTsq1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(rad.prod rad) = 1 := by
    rw [integral_fun_fst (f := fun x : ℝ ↦ x ^ 2), probReal_univ, one_smul]
    calc ∫ x : ℝ, x ^ 2 ∂rad = ∫ _ : ℝ, (1 : ℝ) ∂rad := by
          refine integral_congr_ae (hrad_ae.mono fun x hx ↦ ?_)
          rcases hx with rfl | rfl <;> norm_num
      _ = 1 := by simp
  -- Step 3: Verify structural fields, `σ(X)` conditional moments, and `σ(X, T)` orthogonality.
  refine
    { isProb := inferInstance
      map_fst := by simp
      mu_mem := zero_mem_boundedMeasurableFuncs (by linarith)
      pi_mem := zero_mem_boundedMeasurableFuncs (by linarith)
      abs_beta_le := by simp; linarith
      ae_abs_noise_le := by
        filter_upwards [hQ_aeT, hQ_aeY] with z hT hY
        rcases hT with hT | hT <;> rcases hY with hY | hY <;>
          simp [hT, hY] <;> linarith
      condExp_epsT := ?_
      ae_condExp_epsT_sq_ge := ?_
      condExp_epsY := ?_ }
  · have hce0 := condExp_sigmaX_prod_const (d := d) (f := Prod.fst) (c := 0) hQ_T_int hrT0
    simp only [Pi.zero_apply, sub_zero]
    filter_upwards [hce0] with z hz
    exact hz
  · have hce1 :=
      condExp_sigmaX_prod_const (d := d) (f := fun p : ℝ × ℝ ↦ p.1 ^ 2) (c := 1)
        hQ_Tsq_int hrTsq1
    simp only [Pi.zero_apply, sub_zero]
    filter_upwards [hce1] with z hz
    rw [hz]
    exact hσ
  · have hm : sigmaXT d ≤ (inferInstance : MeasurableSpace _) := sigmaXT_le d
    have : SigmaFinite (Q.trim hm) := inferInstance
    simp only [Pi.zero_apply, zero_mul, sub_zero]
    have hce : (0 : ((Fin d → unitInterval) × ℝ × ℝ) → ℝ) =ᵐ[Q] Q[fun z ↦ z.2.2 | sigmaXT d] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hm hQ_Y_int
        (fun _ _ _ ↦ integrableOn_zero) ?_ stronglyMeasurable_zero.aestronglyMeasurable
      intro s hs _
      obtain ⟨B, -, rfl⟩ := hs
      let e : (Fin d → unitInterval) × ℝ × ℝ ≃ᵐ ((Fin d → unitInterval) × ℝ) × ℝ :=
        MeasurableEquiv.prodAssoc.symm
      have hmp : MeasurePreserving e Q (((nuUniform d).prod rad).prod rad) :=
        (measurePreserving_prodAssoc (nuUniform d) rad rad).symm
      have hpre : ((fun z : (Fin d → unitInterval) × ℝ × ℝ ↦ (z.1, z.2.1)) ⁻¹' B) =
          e ⁻¹' (B ×ˢ (univ : Set ℝ)) := by
        ext z
        simp only [mem_preimage, mem_prod, mem_univ, and_true]
        rfl
      rw [hpre]
      have hset : ∫ z in e ⁻¹' (B ×ˢ (univ : Set ℝ)), z.2.2 ∂Q =
          ∫ q in B ×ˢ (univ : Set ℝ), q.2 ∂((nuUniform d).prod rad).prod rad :=
        hmp.setIntegral_preimage_emb e.measurableEmbedding
          (fun q : ((Fin d → unitInterval) × ℝ) × ℝ ↦ q.2) (B ×ˢ (univ : Set ℝ))
      rw [hset]
      have hprod := setIntegral_prod_mul (μ := (nuUniform d).prod rad) (ν := rad)
        (fun _ ↦ (1 : ℝ)) (fun y : ℝ ↦ y) B univ
      have hy0 : ∫ y in (univ : Set ℝ), y ∂rad = 0 := by
        rw [setIntegral_univ]
        exact TauCeti.Probability.integral_id_rademacherMeasure
      have hprod0 : ∫ q in B ×ˢ (univ : Set ℝ), q.2 ∂((nuUniform d).prod rad).prod rad = 0 := by
        have h' : (∫ _ : (Fin d → unitInterval) × ℝ in B, (1 : ℝ) ∂(nuUniform d).prod rad) *
            (∫ y in (univ : Set ℝ), y ∂rad) = 0 := by rw [hy0, mul_zero]
        simpa using hprod.trans h'
      simp [hprod0]
    exact hce.symm

private lemma minimaxPLMRiskENN_le_ofReal_sq {d n : ℕ} {c0 σ aμ sμ aπ sπ : ℝ} (hσ : 0 < σ) :
    minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ ≤ ENNReal.ofReal (c0 ^ 2) := by
  refine iSup_le fun _Fμ ↦ iSup_le fun _Fπ ↦ ?_
  refine iInf_le_of_le ⟨fun _ ↦ 0, measurable_const⟩ ?_
  refine iSup_le fun P ↦ ?_
  rcases P.2 with ⟨μ, _, piFn, _, β, hP⟩
  have : IsProbabilityMeasure P.1 := hP.isProb
  have hβ : betaFunctional d P.1 = β := (betaFunctional_eq_of_isPartialLinearLaw hσ hP).2
  have hpt : ∀ _ : Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ,
      ENNReal.ofReal ((0 - betaFunctional d P.1) ^ 2) ≤ ENNReal.ofReal (c0 ^ 2) := fun _ ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [zero_sub, neg_sq, hβ, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hP.abs_beta_le 2
  calc ∫⁻ z, ENNReal.ofReal ((0 - betaFunctional d P.1) ^ 2)
          ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)
      ≤ ∫⁻ _, ENNReal.ofReal (c0 ^ 2) ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (c0 ^ 2) := by simp

/-- The minimax MSE risk is bounded above by $c_0^2$ whenever $c_0 \ge 0$ and $\sigma > 0$
(achieved by the zero estimator). -/
theorem minimaxPLMRisk_le_sq {d n : ℕ} {c0 σ aμ sμ aπ sπ : ℝ}
    (_hc0 : 0 ≤ c0) (hσ : 0 < σ) :
    minimaxPLMRisk d n c0 σ aμ sμ aπ sπ ≤ c0 ^ 2 := by
  rw [minimaxPLMRisk_def]
  calc (minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ).toReal
      ≤ (ENNReal.ofReal (c0 ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (minimaxPLMRiskENN_le_ofReal_sq hσ)
    _ = c0 ^ 2 := ENNReal.toReal_ofReal (sq_nonneg c0)

/-- The minimax $L^1$ risk is bounded above by $c_0$ whenever $c_0 \ge 0$ and $\sigma > 0$. -/
theorem minimaxPLMRiskL1_le {d n : ℕ} {c0 σ aμ sμ aπ sπ : ℝ}
    (hc0 : 0 ≤ c0) (hσ : 0 < σ) :
    minimaxPLMRiskL1 d n c0 σ aμ sμ aπ sπ ≤ c0 := by
  rw [minimaxPLMRiskL1_def]
  have hle : minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ ≤ ENNReal.ofReal c0 := by
    refine iSup_le fun _Fμ ↦ iSup_le fun _Fπ ↦ ?_
    refine iInf_le_of_le ⟨fun _ ↦ 0, measurable_const⟩ ?_
    refine iSup_le fun P ↦ ?_
    rcases P.2 with ⟨μ, _, piFn, _, β, hP⟩
    have : IsProbabilityMeasure P.1 := hP.isProb
    have hβ : betaFunctional d P.1 = β := (betaFunctional_eq_of_isPartialLinearLaw hσ hP).2
    have hpt : ∀ _ : Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ,
        ENNReal.ofReal |0 - betaFunctional d P.1| ≤ ENNReal.ofReal c0 := fun _ ↦
      ENNReal.ofReal_le_ofReal (by simpa [hβ] using hP.abs_beta_le)
    calc ∫⁻ z, ENNReal.ofReal |0 - betaFunctional d P.1|
            ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)
        ≤ ∫⁻ _, ENNReal.ofReal c0 ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal c0 := by simp
  calc (minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ).toReal
      ≤ (ENNReal.ofReal c0).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = c0 := ENNReal.toReal_ofReal hc0

private lemma lintegral_abs_sq_le_lintegral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) :
    (∫⁻ z, ENNReal.ofReal |g z| ∂μ) ^ 2 ≤ ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ := by
  by_cases htop : ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ = ⊤
  · rw [htop]; exact le_top
  · have hmeas_abs : Measurable (fun z ↦ |g z|) := continuous_abs.measurable.comp hg
    have hmem2 : MemLp (fun z ↦ |g z|) 2 μ := by
      refine (memLp_two_iff_integrable_sq hmeas_abs.aestronglyMeasurable).mpr ?_
      refine (lintegral_ofReal_ne_top_iff_integrable
        (hmeas_abs.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ sq_nonneg _)).mp ?_
      simpa [sq_abs] using htop
    have hint1 : Integrable (fun z ↦ |g z|) μ := hmem2.integrable one_le_two
    have hint2 : Integrable (fun z ↦ g z ^ 2) μ := by
      simpa [sq_abs] using hmem2.integrable_sq
    have hcs : (∫ z, |g z| ∂μ) ^ 2 ≤ ∫ z, g z ^ 2 ∂μ := by
      have hvar : 0 ≤ variance (fun z ↦ |g z|) μ := variance_nonneg _ μ
      rw [variance_eq_sub hmem2] at hvar
      have hsqeq : ∫ x, ((fun z ↦ |g z|) ^ 2) x ∂μ = ∫ z, g z ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ fun z ↦ by simp [sq_abs])
      rw [hsqeq] at hvar
      linarith
    have h1 : ∫⁻ z, ENNReal.ofReal |g z| ∂μ = ENNReal.ofReal (∫ z, |g z| ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    have h2 : ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ = ENNReal.ofReal (∫ z, g z ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    rw [h1, h2, sq, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _), ← sq]
    exact ENNReal.ofReal_le_ofReal hcs

private lemma minimaxPLMRiskL1_inner_le_sqrt_mse {d n : ℕ} {c0 σ : ℝ}
    (Fμ Fπ : Set ((Fin d → unitInterval) → ℝ)) :
    (⨅ βhat : {f : (Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ) → ℝ // Measurable f},
      ⨆ P : plmParamSet d c0 σ Fμ Fπ,
        ∫⁻ z, ENNReal.ofReal |βhat.1 z - betaFunctional d P.1|
          ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)) ≤
    (⨅ βhat : {f : (Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ) → ℝ // Measurable f},
      ⨆ P : plmParamSet d c0 σ Fμ Fπ,
        ∫⁻ z, ENNReal.ofReal ((βhat.1 z - betaFunctional d P.1) ^ 2)
          ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)) ^ (1 / 2 : ℝ) := by
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)]
  have hstep :
      ((⨅ βhat : {f : (Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ) → ℝ // Measurable f},
        ⨆ P : plmParamSet d c0 σ Fμ Fπ,
          ∫⁻ z, ENNReal.ofReal |βhat.1 z - betaFunctional d P.1|
            ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)) ^ (2 : ℝ)) ≤
      ⨅ βhat : {f : (Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ) → ℝ // Measurable f},
        ⨆ P : plmParamSet d c0 σ Fμ Fπ,
          ∫⁻ z, ENNReal.ofReal ((βhat.1 z - betaFunctional d P.1) ^ 2)
            ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1) := by
    refine le_iInf fun βhat ↦ ?_
    have hinf : (⨅ βhat' : {f : (Fin (2 * n) → (Fin d → unitInterval) × ℝ × ℝ) → ℝ //
          Measurable f}, ⨆ P : plmParamSet d c0 σ Fμ Fπ,
          ∫⁻ z, ENNReal.ofReal |βhat'.1 z - betaFunctional d P.1|
            ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1)) ≤
        ⨆ P : plmParamSet d c0 σ Fμ Fπ,
          ∫⁻ z, ENNReal.ofReal |βhat.1 z - betaFunctional d P.1|
            ∂(Measure.pi fun _ : Fin (2 * n) ↦ P.1) :=
      iInf_le _ βhat
    refine (ENNReal.rpow_le_rpow hinf (by positivity)).trans ?_
    rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 1 / 2 by norm_num),
      ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    refine iSup_le fun P ↦ ?_
    rcases P.2 with ⟨μ, _, piFn, _, β, hP⟩
    have : IsProbabilityMeasure P.1 := hP.isProb
    have hcs := lintegral_abs_sq_le_lintegral_sq
      (Measure.pi fun _ : Fin (2 * n) ↦ P.1)
      (g := fun z ↦ βhat.1 z - betaFunctional d P.1)
      (βhat.2.sub measurable_const)
    rw [← ENNReal.rpow_two] at hcs
    have hcs' := ENNReal.rpow_le_rpow hcs (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one] at hcs'
    exact hcs'.trans (ENNReal.rpow_le_rpow (le_iSup_of_le P le_rfl) (by positivity))
  refine hstep.trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]

/-- By Cauchy–Schwarz ($\mathbb{E}[|Z|]^2 \le \mathbb{E}[Z^2]$), the squared minimax $L^1$ risk
is bounded above by the minimax mean-squared error whenever $c_0 \ge 0$ and $\sigma > 0$. -/
theorem minimaxPLMRiskL1_sq_le_minimaxPLMRisk {d n : ℕ} {c0 σ aμ sμ aπ sπ : ℝ}
    (_hc0 : 0 ≤ c0) (hσ : 0 < σ) :
    minimaxPLMRiskL1 d n c0 σ aμ sμ aπ sπ ^ 2 ≤ minimaxPLMRisk d n c0 σ aμ sμ aπ sπ := by
  -- Step 1: Establish finiteness of the minimax MSE `ENNReal` value.
  have hmse_fin : minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c0 ^ 2))
      (minimaxPLMRiskENN_le_ofReal_sq hσ)
  -- Step 2: Compare `minimaxPLMRiskL1ENN^2 ≤ minimaxPLMRiskENN` via Cauchy–Schwarz.
  have hsq_root : minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ ≤
      (minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ) ^ (1 / 2 : ℝ) :=
    iSup_le fun Fμ ↦ iSup_le fun Fπ ↦
      (minimaxPLMRiskL1_inner_le_sqrt_mse Fμ.1 Fπ.1).trans
        (ENNReal.rpow_le_rpow (le_iSup₂_of_le Fμ Fπ le_rfl) (by positivity))
  have hl1_le : minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ ^ 2 ≤
      minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ := by
    calc minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ ^ 2
        = (minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ) ^ (2 : ℝ) := by rw [ENNReal.rpow_two]
      _ ≤ ((minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq_root (by positivity)
      _ = minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  -- Step 3: Project the `ℝ≥0∞` inequality back to `ℝ` via `.toReal`.
  calc minimaxPLMRiskL1 d n c0 σ aμ sμ aπ sπ ^ 2
      = ((minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ).toReal) ^ 2 := rfl
    _ = ((minimaxPLMRiskL1ENN d n c0 σ aμ sμ aπ sπ ^ 2)).toReal := by
        rw [sq, sq, ← ENNReal.toReal_mul]
    _ ≤ (minimaxPLMRiskENN d n c0 σ aμ sμ aπ sπ).toReal :=
        ENNReal.toReal_mono hmse_fin hl1_le
    _ = minimaxPLMRisk d n c0 σ aμ sμ aπ sπ := rfl

end NonVacuityAndBounds

end PaperLib.Statistics.PartialLinear

end

