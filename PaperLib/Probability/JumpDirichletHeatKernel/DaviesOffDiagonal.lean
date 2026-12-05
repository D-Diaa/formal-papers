module

public import PaperLib.Probability.JumpDirichletHeatKernel.DirichletForm
public import PaperLib.Probability.MarkovProcess.LocalPoincare

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Davies' Exponential Perturbation Method and Off-Diagonal Jump Decay

Davies' exponential perturbation method for reversible pure-jump Markov semigroups and
bounded-range Poisson off-diagonal transition estimates: hyperbolic jump gauges $\Upsilon(s) =
(e^{|s|} - 1)^2$ and Poisson tails $\Theta(u) = (1 + u)\log(1 + u) - u$, Carlen–Kusuoka–Stroock
algebraic and Dirichlet tilt bounds, Grönwall $L^2(\mu)$ growth of the tilted Poisson semigroup
$\mathcal{P}_t^\psi$, set-to-set transition estimates, Legendre slope optimization, and Poisson
off-diagonal jump decay for bounded-range reversible Markov kernels.

## Main declarations

* `ProbabilityTheory.daviesJumpGauge`, `ProbabilityTheory.poissonJumpTail`,
  `ProbabilityTheory.daviesGaugeEnergy`, `ProbabilityTheory.daviesTiltedOp`,
  `ProbabilityTheory.IsSymmetricJumpMeasure.daviesGaugeEnergy_eq`,
  `ProbabilityTheory.daviesGaugeEnergy_compProd_eq`.
* `ProbabilityTheory.cks_tilt_sub_sq_eq`, `ProbabilityTheory.exp_sub_add_exp_sub_sub_two_eq`,
  `ProbabilityTheory.neg_cks_tilt_le_neg_sub_sq_add`,
  `ProbabilityTheory.neg_jumpDirichletForm_tilted_le_neg_add_daviesGaugeEnergy`,
  `ProbabilityTheory.integral_sq_daviesTiltedOp_poissonSemigroup_le`,
  `ProbabilityTheory.setIntegral_poissonSemigroup_indicator_le`.
* `ProbabilityTheory.hasDerivAt_poissonJumpTail`, `ProbabilityTheory.strictMonoOn_poissonJumpTail`,
  `ProbabilityTheory.div_sq_le_poissonJumpTail`, `ProbabilityTheory.daviesOptSlope`,
  `ProbabilityTheory.davies_exponent_opt_le`, `ProbabilityTheory.HasBoundedJumpRange`,
  `ProbabilityTheory.setIntegral_poissonSemigroup_indicator_le_poissonTail`,
  `ProbabilityTheory.setIntegral_poissonSemigroup_indicator_le_poissonTail_borel`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section DaviesGaugeAndTiltedOp

/-- Scalar Davies hyperbolic jump gauge $\Upsilon(s) = (e^{|s|} - 1)^2$ on $\mathbb{R}$. -/
noncomputable def daviesJumpGauge (s : ℝ) : ℝ := (exp |s| - 1) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.daviesJumpGauge`. -/
lemma daviesJumpGauge_def : daviesJumpGauge = fun s : ℝ ↦ (exp |s| - 1) ^ 2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.daviesJumpGauge`. -/
@[grind =] lemma daviesJumpGauge_apply (s : ℝ) : daviesJumpGauge s = (exp |s| - 1) ^ 2 := rfl

/-- Value of `ProbabilityTheory.daviesJumpGauge` at $0$. -/
@[simp] lemma daviesJumpGauge_zero : daviesJumpGauge 0 = 0 := by simp [daviesJumpGauge_apply]

/-- Symmetry $\Upsilon(-s) = \Upsilon(s)$ of the scalar Davies jump gauge. -/
lemma daviesJumpGauge_neg (s : ℝ) : daviesJumpGauge (-s) = daviesJumpGauge s := by
  simp [daviesJumpGauge_apply]

/-- Nonnegativity $\Upsilon(s) \ge 0$ of the scalar Davies jump gauge. -/
lemma daviesJumpGauge_nonneg (s : ℝ) : 0 ≤ daviesJumpGauge s := sq_nonneg _

/-- Strict positivity $\Upsilon(s) > 0$ for every nonzero jump increment $s \ne 0$. -/
lemma daviesJumpGauge_pos_of_ne_zero {s : ℝ} (hs : s ≠ 0) : 0 < daviesJumpGauge s := by
  rw [daviesJumpGauge_apply]
  exact sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr (abs_pos.mpr hs)))

/-- Monotonicity of `ProbabilityTheory.daviesJumpGauge` with respect to $|s|$:
if $|s_1| \le |s_2|$, then $\Upsilon(s_1) \le \Upsilon(s_2)$. -/
lemma daviesJumpGauge_mono_abs {s₁ s₂ : ℝ} (h : |s₁| ≤ |s₂|) :
    daviesJumpGauge s₁ ≤ daviesJumpGauge s₂ := by
  rw [daviesJumpGauge_apply, daviesJumpGauge_apply]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp (abs_nonneg _)))
    (sub_le_sub_right (exp_le_exp.mpr h) 1) 2

/-- Continuity of the scalar Davies jump gauge $\Upsilon : \mathbb{R} \to \mathbb{R}$. -/
lemma continuous_daviesJumpGauge : Continuous daviesJumpGauge :=
  ((continuous_exp.comp continuous_abs).sub continuous_const).pow 2

/-- Borel measurability of the scalar Davies jump gauge $\Upsilon : \mathbb{R} \to \mathbb{R}$. -/
lemma measurable_daviesJumpGauge : Measurable daviesJumpGauge :=
  continuous_daviesJumpGauge.measurable

/-- The Poisson jump tail function $\Theta(u) = (1 + u)\log(1 + u) - u$ on $\mathbb{R}$
(meaningful for $u \ge 0$, or more generally $1 + u > 0$). -/
noncomputable def poissonJumpTail (u : ℝ) : ℝ := (1 + u) * log (1 + u) - u

/-- Definitional unfolding of `ProbabilityTheory.poissonJumpTail`. -/
lemma poissonJumpTail_def : poissonJumpTail = fun u : ℝ ↦ (1 + u) * log (1 + u) - u := rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonJumpTail`. -/
@[grind =] lemma poissonJumpTail_apply (u : ℝ) : poissonJumpTail u = (1 + u) * log (1 + u) - u :=
  rfl

/-- Value of `ProbabilityTheory.poissonJumpTail` at $0$. -/
@[simp] lemma poissonJumpTail_zero : poissonJumpTail 0 = 0 := by simp [poissonJumpTail_apply]

/-- For a measure $J$ on $E \times E$ and real functions $\psi, f : E \to \mathbb{R}$, the Davies
jump gauge energy is $\mathcal{G}_J(\psi, f) = \frac{1}{2}\int_{E \times E} (f(x)^2 + f(y)^2)\,
\Upsilon(\psi(x) - \psi(y))\,J(\mathrm{d}x, \mathrm{d}y)$. -/
noncomputable def daviesGaugeEnergy {E : Type*} [MeasurableSpace E] (J : Measure (E × E))
    (ψ f : E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z : E × E, (f z.1 ^ 2 + f z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2) ∂J

/-- Evaluation formula for `ProbabilityTheory.daviesGaugeEnergy`. -/
@[simp, grind =] lemma daviesGaugeEnergy_apply {E : Type*} [MeasurableSpace E] (J : Measure (E × E))
    (ψ f : E → ℝ) :
    daviesGaugeEnergy J ψ f =
      (1 / 2 : ℝ) * ∫ z : E × E, (f z.1 ^ 2 + f z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2) ∂J :=
  rfl

/-- Nonnegativity $\mathcal{G}_J(\psi, f) \ge 0$ of the Davies jump gauge energy. -/
lemma daviesGaugeEnergy_nonneg {E : Type*} [MeasurableSpace E] (J : Measure (E × E))
    (ψ f : E → ℝ) : 0 ≤ daviesGaugeEnergy J ψ f :=
  mul_nonneg (by positivity) <|
    integral_nonneg fun _ ↦ mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (daviesJumpGauge_nonneg _)

/-- A constant weight $\psi \equiv c$ has zero Davies jump gauge energy. -/
lemma daviesGaugeEnergy_const_left {E : Type*} [MeasurableSpace E] (J : Measure (E × E)) (c : ℝ)
    (f : E → ℝ) : daviesGaugeEnergy J (fun _ ↦ c) f = 0 := by simp [daviesGaugeEnergy_apply]

/-- Evaluating `ProbabilityTheory.daviesGaugeEnergy` at $f = 0$ yields $0$. -/
lemma daviesGaugeEnergy_zero_right {E : Type*} [MeasurableSpace E] (J : Measure (E × E))
    (ψ : E → ℝ) : daviesGaugeEnergy J ψ 0 = 0 := by simp [daviesGaugeEnergy_apply]

/-- Under a symmetric jump measure $\mathrm{swap}_\# J = J$, the Davies jump gauge energy
simplifies to $\mathcal{G}_J(\psi, f) = \int_{E \times E} f(x)^2 \Upsilon(\psi(x) - \psi(y))\,
J(\mathrm{d}x, \mathrm{d}y)$ whenever the single-coordinate integrand is $J$-integrable. -/
theorem IsSymmetricJumpMeasure.daviesGaugeEnergy_eq {E : Type*} [MeasurableSpace E]
    {J : Measure (E × E)} (hJ : IsSymmetricJumpMeasure J) {ψ f : E → ℝ}
    (hint : Integrable (fun z : E × E ↦ f z.1 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2)) J) :
    daviesGaugeEnergy J ψ f =
      ∫ z : E × E, f z.1 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2) ∂J := by
  let F : E × E → ℝ := fun z ↦ f z.1 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2)
  have hsw_fn : (fun z : E × E ↦ f z.2 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2)) =
      fun z : E × E ↦ F (Prod.swap z) := by
    ext ⟨x, y⟩; dsimp only [F, Prod.swap_prod_mk]
    rw [show ψ y - ψ x = -(ψ x - ψ y) by ring, daviesJumpGauge_neg]
  have hint2 : Integrable (fun z : E × E ↦ f z.2 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2)) J := by
    rw [hsw_fn]; exact hJ.integrable_swap hint
  have hsw_int :
      (∫ z : E × E, f z.2 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2) ∂J) = ∫ z, F z ∂J := by
    rw [hsw_fn]; exact hJ.integral_swap F
  have hpt : (fun z : E × E ↦ (f z.1 ^ 2 + f z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2)) =
      fun z : E × E ↦ F z + f z.2 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2) := by
    ext z; dsimp only [F]; ring
  rw [daviesGaugeEnergy_apply, hpt, integral_add hint hint2, hsw_int]; dsimp only [F]; ring

private lemma isBoundedMeasurable_exp_comp {E : Type*} [MeasurableSpace E] {ψ : E → ℝ}
    (hψ : IsBoundedMeasurable ψ) : IsBoundedMeasurable (fun x ↦ exp (ψ x)) := by
  obtain ⟨M, hM⟩ := hψ.exists_abs_le
  refine ⟨continuous_exp.measurable.comp hψ.measurable, exp M, fun x ↦ ?_⟩
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (hM x))

private lemma isBoundedMeasurable_pair_daviesJumpGauge {E : Type*} [MeasurableSpace E]
    {ψ : E → ℝ} (hψ : IsBoundedMeasurable ψ) :
    IsBoundedMeasurable (fun z : E × E ↦ daviesJumpGauge (ψ z.1 - ψ z.2)) := by
  obtain ⟨Mψ, hMψ⟩ := hψ.exists_abs_le
  refine ⟨measurable_daviesJumpGauge.comp ((hψ.measurable.comp measurable_fst).sub
    (hψ.measurable.comp measurable_snd)), daviesJumpGauge (2 * max Mψ 0), fun z ↦ ?_⟩
  rw [abs_of_nonneg (daviesJumpGauge_nonneg _)]
  refine daviesJumpGauge_mono_abs ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * max Mψ 0)]
  exact (abs_sub _ _).trans
    (by linarith [(hMψ z.1).trans (le_max_left Mψ 0), (hMψ z.2).trans (le_max_left Mψ 0)])

private lemma isBoundedMeasurable_sq_fst {E : Type*} [MeasurableSpace E] {f : E → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun z : E × E ↦ f z.1 ^ 2) := by
  obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
  refine ⟨(hf.measurable.comp measurable_fst).pow_const 2, max Mf 0 ^ 2, fun z ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (abs_nonneg (f z.1)) ((hMf z.1).trans (le_max_left Mf 0)) 2
  rwa [sq_abs] at hsq

private lemma isBoundedMeasurable_sq_snd {E : Type*} [MeasurableSpace E] {f : E → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun z : E × E ↦ f z.2 ^ 2) := by
  obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
  refine ⟨(hf.measurable.comp measurable_snd).pow_const 2, max Mf 0 ^ 2, fun z ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (abs_nonneg (f z.2)) ((hMf z.2).trans (le_max_left Mf 0)) 2
  rwa [sq_abs] at hsq

/-- Fiber disintegration of the Davies jump gauge energy for $J_{\mu, \kappa} = \mu \otimes_s
\kappa$ when $\mu$ is a finite measure, $\kappa$ is a $\mu$-reversible Markov kernel, and $\psi, f$
are bounded measurable. -/
theorem daviesGaugeEnergy_compProd_eq {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {ψ f : E → ℝ}
    (hψ : IsBoundedMeasurable ψ) (hf : IsBoundedMeasurable f) :
    daviesGaugeEnergy (μ.compProd κ) ψ f =
      ∫ x, f x ^ 2 * (∫ y, daviesJumpGauge (ψ x - ψ y) ∂(κ x)) ∂μ := by
  have hsymm := (isSymmetricJumpMeasure_compProd_iff_isReversible μ κ).mpr hrev
  have hint : Integrable (fun z : E × E ↦ f z.1 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2))
      (μ.compProd κ) :=
    ((isBoundedMeasurable_sq_fst hf).mul
      (isBoundedMeasurable_pair_daviesJumpGauge hψ)).integrable_finite
  rw [hsymm.daviesGaugeEnergy_eq hint, Measure.integral_compProd hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; exact integral_const_mul _ _

/-- For an operator $P : (E \to \mathbb{R}) \to E \to \mathbb{R}$ and a weight
$\psi : E \to \mathbb{R}$, the Davies exponentially tilted operator is
$(P^\psi f)(x) = e^{\psi(x)} P(e^{-\psi} f)(x)$. -/
noncomputable def daviesTiltedOp {E : Type*} (P : (E → ℝ) → E → ℝ) (ψ f : E → ℝ) (x : E) : ℝ :=
  exp (ψ x) * P (fun y ↦ exp (-ψ y) * f y) x

/-- Definitional unfolding of `ProbabilityTheory.daviesTiltedOp`. -/
lemma daviesTiltedOp_def {E : Type*} (P : (E → ℝ) → E → ℝ) (ψ f : E → ℝ) :
    daviesTiltedOp P ψ f = fun x ↦ exp (ψ x) * P (fun y ↦ exp (-ψ y) * f y) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.daviesTiltedOp`. -/
@[simp, grind =] lemma daviesTiltedOp_apply {E : Type*} (P : (E → ℝ) → E → ℝ) (ψ f : E → ℝ)
    (x : E) : daviesTiltedOp P ψ f x = exp (ψ x) * P (fun y ↦ exp (-ψ y) * f y) x := rfl

/-- Tilting by the zero weight $\psi = 0$ recovers $P f(x)$. -/
lemma daviesTiltedOp_zero_weight {E : Type*} (P : (E → ℝ) → E → ℝ) (f : E → ℝ) (x : E) :
    daviesTiltedOp P 0 f x = P f x := by
  have hfun : (fun y : E ↦ exp (-(0 : E → ℝ) y) * f y) = f := by ext y; simp
  rw [daviesTiltedOp_apply, Pi.zero_apply, exp_zero, one_mul, hfun]

/-- Conjugation identity $(P \circ Q)^\psi = P^\psi \circ Q^\psi$ for Davies tilted operators. -/
lemma daviesTiltedOp_comp {E : Type*} (P Q : (E → ℝ) → E → ℝ) (ψ f : E → ℝ) (x : E) :
    daviesTiltedOp (fun h ↦ P (Q h)) ψ f x = daviesTiltedOp P ψ (daviesTiltedOp Q ψ f) x := by
  have hinner : (fun y : E ↦ exp (-ψ y) * daviesTiltedOp Q ψ f y) =
      Q (fun z ↦ exp (-ψ z) * f z) := by
    ext y; rw [daviesTiltedOp_apply, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [daviesTiltedOp_apply, daviesTiltedOp_apply, hinner]

/-- For a Markov transition kernel $\kappa$, bounded measurable weight $\psi$, and bounded
measurable observable $f$, the Davies tilted Poisson semigroup $\mathcal{P}_t^\psi f$ is bounded and
measurable for every $t \in \mathbb{R}$. -/
lemma isBoundedMeasurable_daviesTiltedOp_poissonSemigroup {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ) {ψ f : E → ℝ}
    (hψ : IsBoundedMeasurable ψ) (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (daviesTiltedOp (poissonSemigroup κ t) ψ f) :=
  (isBoundedMeasurable_exp_comp hψ).mul
    (isBoundedMeasurable_poissonSemigroup κ t ((isBoundedMeasurable_exp_comp hψ.neg).mul hf))

end DaviesGaugeAndTiltedOp

section CKSAlgebraicTiltAndSemigroupBound

/-- Exact Carlen–Kusuoka–Stroock scalar jump-tilt identity: for all $a, b, \alpha, \beta \in
\mathbb{R}$,
$(a - b)^2 - (e^{-\alpha} a - e^{-\beta} b)(e^{\alpha} a - e^{\beta} b) =
a b (e^{\alpha - \beta} + e^{\beta - \alpha} - 2)$. -/
theorem cks_tilt_sub_sq_eq (a b α β : ℝ) :
    (a - b) ^ 2 - (exp (-α) * a - exp (-β) * b) * (exp α * a - exp β * b) =
      a * b * (exp (α - β) + exp (β - α) - 2) := by
  have h1 : exp (-α) * exp α = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : exp (-β) * exp β = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h3 : exp (-α) * exp β = exp (β - α) := by rw [← exp_add]; exact congrArg exp (by ring)
  have h4 : exp (-β) * exp α = exp (α - β) := by rw [← exp_add]; exact congrArg exp (by ring)
  calc
    (a - b) ^ 2 - (exp (-α) * a - exp (-β) * b) * (exp α * a - exp β * b)
        = (a - b) ^ 2 - ((exp (-α) * exp α) * a ^ 2 + (exp (-β) * exp β) * b ^ 2 -
            a * b * (exp (-β) * exp α + exp (-α) * exp β)) := by ring
    _ = a * b * (exp (α - β) + exp (β - α) - 2) := by rw [h1, h2, h3, h4]; ring

/-- Hyperbolic gauge factorization $e^{\alpha - \beta} + e^{\beta - \alpha} - 2 =
e^{-|\alpha - \beta|}\,\Upsilon(\alpha - \beta)$ for all $\alpha, \beta \in \mathbb{R}$. -/
theorem exp_sub_add_exp_sub_sub_two_eq (α β : ℝ) :
    exp (α - β) + exp (β - α) - 2 = exp (-|α - β|) * daviesJumpGauge (α - β) := by
  rw [daviesJumpGauge_apply]
  rcases le_total 0 (α - β) with h | h
  · rw [abs_of_nonneg h]
    have hexp : exp (-(α - β)) * (exp (α - β) * exp (α - β)) = exp (α - β) := by
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    have h1 : exp (-(α - β)) * exp (α - β) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [congrArg exp (by ring : β - α = -(α - β))]; nlinarith
  · rw [abs_of_nonpos h, neg_neg]
    have hexp : exp (α - β) * (exp (-(α - β)) * exp (-(α - β))) = exp (-(α - β)) := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have h1 : exp (α - β) * exp (-(α - β)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [congrArg exp (by ring : β - α = -(α - β))]; nlinarith

/-- Pointwise Carlen–Kusuoka–Stroock dissipation bound retaining full quadratic Dirichlet
dissipation:
$-(e^{-\alpha} a - e^{-\beta} b)(e^{\alpha} a - e^{\beta} b) \le
-(a - b)^2 + \frac{a^2 + b^2}{2}\,\Upsilon(\alpha - \beta)$. -/
theorem neg_cks_tilt_le_neg_sub_sq_add (a b α β : ℝ) :
    -(exp (-α) * a - exp (-β) * b) * (exp α * a - exp β * b) ≤
      -(a - b) ^ 2 + (a ^ 2 + b ^ 2) / 2 * daviesJumpGauge (α - β) := by
  have hid := cks_tilt_sub_sq_eq a b α β
  rw [exp_sub_add_exp_sub_sub_two_eq] at hid
  have hexp_le : exp (-|α - β|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have hprod : a * b * (exp (-|α - β|) * daviesJumpGauge (α - β)) ≤
      (a ^ 2 + b ^ 2) / 2 * daviesJumpGauge (α - β) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (daviesJumpGauge_nonneg _)
    exact (mul_le_mul_of_nonneg_right hab (exp_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _))
  linarith

/-- Unconditional pointwise Davies dissipation bound $-(e^{-\alpha} a - e^{-\beta} b)
(e^{\alpha} a - e^{\beta} b) \le \frac{a^2 + b^2}{2}\,\Upsilon(\alpha - \beta)$. -/
theorem neg_cks_tilt_le_daviesJumpGauge (a b α β : ℝ) :
    -(exp (-α) * a - exp (-β) * b) * (exp α * a - exp β * b) ≤
      (a ^ 2 + b ^ 2) / 2 * daviesJumpGauge (α - β) := by
  linarith [neg_cks_tilt_le_neg_sub_sq_add a b α β, sq_nonneg (a - b)]

/-- Coercive half-Dirichlet lower bound $\frac{1}{2}(a - b)^2 - \frac{a^2 + b^2}{2}\,
\Upsilon(\alpha - \beta) \le (e^{-\alpha} a - e^{-\beta} b)(e^{\alpha} a - e^{\beta} b)$. -/
theorem half_sub_sq_sub_le_cks_tilt (a b α β : ℝ) :
    (1 / 2 : ℝ) * (a - b) ^ 2 - (a ^ 2 + b ^ 2) / 2 * daviesJumpGauge (α - β) ≤
      (exp (-α) * a - exp (-β) * b) * (exp α * a - exp β * b) := by
  linarith [neg_cks_tilt_le_neg_sub_sq_add a b α β, sq_nonneg (a - b)]

/-- Integrated Davies Dirichlet form bound retaining $-\mathcal{E}_J(f, f)$:
$-\mathcal{E}_J(e^{-\psi} f, e^{\psi} f) \le -\mathcal{E}_J(f, f) + \mathcal{G}_J(\psi, f)$
whenever $f$, $e^{-\psi} f$, and $e^{\psi} f$ are measurable with finite jump energy and
$(x, y) \mapsto (f(x)^2 + f(y)^2)\Upsilon(\psi(x) - \psi(y))$ is $J$-integrable. -/
theorem neg_jumpDirichletForm_tilted_le_neg_add_daviesGaugeEnergy {E : Type*} [MeasurableSpace E]
    {J : Measure (E × E)} {ψ f : E → ℝ} (hf_meas : Measurable f)
    (h_neg_meas : Measurable (fun x ↦ exp (-ψ x) * f x))
    (h_pos_meas : Measurable (fun x ↦ exp (ψ x) * f x)) (hf_fin : HasFiniteJumpEnergy J f)
    (h_neg_fin : HasFiniteJumpEnergy J (fun x ↦ exp (-ψ x) * f x))
    (h_pos_fin : HasFiniteJumpEnergy J (fun x ↦ exp (ψ x) * f x))
    (hg_int : Integrable (fun z : E × E ↦
      (f z.1 ^ 2 + f z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2)) J) :
    -jumpDirichletForm J (fun x ↦ exp (-ψ x) * f x) (fun x ↦ exp (ψ x) * f x) ≤
      -jumpDirichletForm J f f + daviesGaugeEnergy J ψ f := by
  have htilt_int := h_neg_fin.integrable_mul_sub_of_measurable h_neg_meas h_pos_meas h_pos_fin
  have hf_int : Integrable (fun z : E × E ↦ (f z.1 - f z.2) ^ 2) J :=
    ((hasFiniteJumpEnergy_iff_jumpExtEnergy_lt_top hf_meas).mp hf_fin |>
      (hasFiniteJumpEnergy_iff_jumpExtEnergy_lt_top hf_meas).mpr |>
      (hasFiniteJumpEnergy_iff J f).mp)
  let A : E × E → ℝ := fun z ↦ -((f z.1 - f z.2) ^ 2)
  have hA : Integrable A J := hf_int.neg
  have h1 : Integrable (fun z : E × E ↦ -((exp (-ψ z.1) * f z.1 - exp (-ψ z.2) * f z.2) *
      (exp (ψ z.1) * f z.1 - exp (ψ z.2) * f z.2))) J := htilt_int.neg
  have hmono := integral_mono h1 (hA.add hg_int) fun z ↦ by
    dsimp only [Pi.add_apply, A]
    have hg_nn : 0 ≤ (f z.1 ^ 2 + f z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2) :=
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (daviesJumpGauge_nonneg _)
    linarith [neg_cks_tilt_le_neg_sub_sq_add (f z.1) (f z.2) (ψ z.1) (ψ z.2)]
  rw [integral_neg, integral_add' hA hg_int] at hmono
  dsimp only [A] at hmono; rw [integral_neg] at hmono
  have hhalf := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [jumpDirichletForm_apply, jumpDirichletForm_self_eq_integral_sq, daviesGaugeEnergy_apply]
  linarith

/-- Integrated Davies Dirichlet form bound
$-\mathcal{E}_J(e^{-\psi} f, e^{\psi} f) \le \mathcal{G}_J(\psi, f)$. -/
theorem neg_jumpDirichletForm_tilted_le_daviesGaugeEnergy {E : Type*} [MeasurableSpace E]
    {J : Measure (E × E)} {ψ f : E → ℝ} (hf_meas : Measurable f)
    (h_neg_meas : Measurable (fun x ↦ exp (-ψ x) * f x))
    (h_pos_meas : Measurable (fun x ↦ exp (ψ x) * f x)) (hf_fin : HasFiniteJumpEnergy J f)
    (h_neg_fin : HasFiniteJumpEnergy J (fun x ↦ exp (-ψ x) * f x))
    (h_pos_fin : HasFiniteJumpEnergy J (fun x ↦ exp (ψ x) * f x))
    (hg_int : Integrable (fun z : E × E ↦
      (f z.1 ^ 2 + f z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2)) J) :
    -jumpDirichletForm J (fun x ↦ exp (-ψ x) * f x) (fun x ↦ exp (ψ x) * f x) ≤
      daviesGaugeEnergy J ψ f := by
  linarith [neg_jumpDirichletForm_tilted_le_neg_add_daviesGaugeEnergy
    hf_meas h_neg_meas h_pos_meas hf_fin h_neg_fin h_pos_fin hg_int,
    jumpDirichletForm_self_nonneg J f]

/-- Coercive half-Dirichlet lower bound for the tilted jump Dirichlet form:
$\frac{1}{2}\mathcal{E}_J(f, f) - \mathcal{G}_J(\psi, f) \le
\mathcal{E}_J(e^{-\psi} f, e^{\psi} f)$. -/
theorem half_jumpDirichletForm_sub_daviesGaugeEnergy_le {E : Type*} [MeasurableSpace E]
    {J : Measure (E × E)} {ψ f : E → ℝ} (hf_meas : Measurable f)
    (h_neg_meas : Measurable (fun x ↦ exp (-ψ x) * f x))
    (h_pos_meas : Measurable (fun x ↦ exp (ψ x) * f x)) (hf_fin : HasFiniteJumpEnergy J f)
    (h_neg_fin : HasFiniteJumpEnergy J (fun x ↦ exp (-ψ x) * f x))
    (h_pos_fin : HasFiniteJumpEnergy J (fun x ↦ exp (ψ x) * f x))
    (hg_int : Integrable (fun z : E × E ↦
      (f z.1 ^ 2 + f z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2)) J) :
    (1 / 2 : ℝ) * jumpDirichletForm J f f - daviesGaugeEnergy J ψ f ≤
      jumpDirichletForm J (fun x ↦ exp (-ψ x) * f x) (fun x ↦ exp (ψ x) * f x) := by
  linarith [neg_jumpDirichletForm_tilted_le_neg_add_daviesGaugeEnergy
    hf_meas h_neg_meas h_pos_meas hf_fin h_neg_fin h_pos_fin hg_int,
    jumpDirichletForm_self_nonneg J f]

private lemma hasDerivAt_integral_sq_daviesTiltedOp {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {ψ g : E → ℝ}
    (hψ : IsBoundedMeasurable ψ) (hg : IsBoundedMeasurable g) (s : ℝ) :
    HasDerivAt (fun r ↦ ∫ x, daviesTiltedOp (poissonSemigroup κ r) ψ g x ^ 2 ∂μ)
      (-2 * jumpDirichletForm (μ.compProd κ)
        (fun x ↦ exp (-ψ x) * daviesTiltedOp (poissonSemigroup κ s) ψ g x)
        (fun x ↦ exp (ψ x) * daviesTiltedOp (poissonSemigroup κ s) ψ g x)) s := by
  let h : E → ℝ := fun y ↦ exp (-ψ y) * g y
  have hh_bm : IsBoundedMeasurable h := (isBoundedMeasurable_exp_comp hψ.neg).mul hg
  let u : ℝ → E → ℝ := fun r ↦ poissonSemigroup κ r h
  let f : ℝ → E → ℝ := fun r ↦ daviesTiltedOp (poissonSemigroup κ r) ψ g
  have hu_bm : ∀ r, IsBoundedMeasurable (u r) :=
    fun r ↦ isBoundedMeasurable_poissonSemigroup κ r hh_bm
  have hf_bm : ∀ r, IsBoundedMeasurable (f r) :=
    fun r ↦ isBoundedMeasurable_daviesTiltedOp_poissonSemigroup κ r hψ hg
  obtain ⟨Mh, hMh⟩ := hh_bm.exists_abs_le; obtain ⟨Mψ, hMψ⟩ := hψ.exists_abs_le
  let Mh' := max Mh 0
  have hMh0 : 0 ≤ Mh' := le_max_right Mh 0
  have hhM : ∀ y, |h y| ≤ Mh' := fun y ↦ (hMh y).trans (le_max_left Mh 0)
  let B : ℝ := Mh' * exp (2 * (|s| + 1))
  have hu_loc : ∀ r : ℝ, |r - s| < 1 → ∀ x : E, |u r x| ≤ B := fun r hr x ↦ by
    have htr : |r| ≤ |r - s| + |s| := by simpa using abs_add_le (r - s) s
    exact (abs_poissonSemigroup_le_exp κ r hhM x).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [neg_le_abs r])) hMh0)
  have hLu_loc : ∀ r : ℝ, |r - s| < 1 → ∀ x : E, |markovDiffGenerator κ (u r) x| ≤ 2 * B :=
    fun r hr x ↦ by
      rw [markovDiffGenerator_apply]
      exact (abs_sub _ _).trans
        (by linarith [abs_markovStepOp_le κ (hu_loc r hr) x, hu_loc r hr x])
  let F : ℝ → E → ℝ := fun r x ↦ f r x ^ 2
  let F' : ℝ → E → ℝ := fun r x ↦ 2 * exp (2 * ψ x) * u r x * markovDiffGenerator κ (u r) x
  have hF_eq : ∀ r x, F r x = exp (2 * ψ x) * u r x ^ 2 := fun r x ↦ by
    dsimp only [F, f]; rw [daviesTiltedOp_apply]
    change (exp (ψ x) * u r x) ^ 2 = exp (2 * ψ x) * u r x ^ 2
    rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat]
  have hU : Metric.ball s 1 ∈ 𝓝 s :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
  have hmem : ∀ r : ℝ, r ∈ Metric.ball s 1 ↔ |r - s| < 1 := fun r ↦ by
    rw [Metric.mem_ball, Real.dist_eq]
  have hF'_bm : IsBoundedMeasurable (F' s) := by
    have hm := (((isBoundedMeasurable_exp_comp (hψ.const_mul 2)).const_mul 2).mul (hu_bm s)).mul
      (isBoundedMeasurable_markovDiffGenerator κ (hu_bm s))
    have heq : ((fun x ↦ 2 * exp (2 * ψ x)) * u s * markovDiffGenerator κ (u s)) = F' s := rfl
    exact heq ▸ hm
  let C_bound : ℝ := 4 * exp (2 * max Mψ 0) * B ^ 2
  have hF'_bdd : ∀ x : E, ∀ r ∈ Metric.ball s 1, ‖F' r x‖ ≤ C_bound := fun x r hr ↦ by
    have hr' := (hmem r).mp hr
    rw [Real.norm_eq_abs]; dsimp only [F', C_bound]
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (exp_pos _)]
    have hexp_le : exp (2 * ψ x) ≤ exp (2 * max Mψ 0) :=
      exp_le_exp.mpr (by linarith [(le_abs_self (ψ x)).trans (hMψ x), le_max_left Mψ 0])
    have h1 : 2 * exp (2 * ψ x) * |u r x| ≤ 2 * exp (2 * max Mψ 0) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        (hu_loc r hr' x) (abs_nonneg _) (by positivity)
    exact (mul_le_mul h1 (hLu_loc r hr' x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hF_pt_deriv : ∀ x : E, ∀ r ∈ Metric.ball s 1, HasDerivAt (fun τ ↦ F τ x) (F' r x) r :=
    fun x r _ ↦ by
      have hdu := hasDerivAt_poissonSemigroup_comm κ hh_bm r x
      have hdu2 : HasDerivAt (fun τ ↦ u τ x ^ 2)
          (2 * u r x * markovDiffGenerator κ (u r) x) r := by
        have hp := hdu.mul hdu
        have hsq : ((fun τ ↦ u τ x) * fun τ ↦ u τ x) = fun τ ↦ u τ x ^ 2 := by
          ext τ; rw [Pi.mul_apply, sq]
        rw [hsq] at hp; exact hp.congr_deriv (by ring)
      have hd_scaled := hdu2.const_mul (exp (2 * ψ x))
      have hfn : (fun τ ↦ exp (2 * ψ x) * u τ x ^ 2) = fun τ ↦ F τ x :=
        funext fun τ ↦ (hF_eq τ x).symm
      rw [hfn] at hd_scaled; exact hd_scaled.congr_deriv (by dsimp only [F']; ring)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hU
    (Eventually.of_forall fun r ↦ ((hf_bm r).pow 2).measurable.aestronglyMeasurable)
    ((hf_bm s).pow 2).integrable_finite hF'_bm.measurable.aestronglyMeasurable
    (ae_of_all μ hF'_bdd) (integrable_const C_bound) (ae_of_all μ hF_pt_deriv)).2
  have hexp_f_pos : (fun x ↦ exp (ψ x) * f s x) = fun x ↦ exp (2 * ψ x) * u s x := by
    ext x; dsimp only [f]; rw [daviesTiltedOp_apply]
    change exp (ψ x) * (exp (ψ x) * u s x) = exp (2 * ψ x) * u s x
    rw [← mul_assoc, ← exp_add, show ψ x + ψ x = 2 * ψ x by ring]
  have hexp_f_neg : (fun x ↦ exp (-ψ x) * f s x) = u s := by
    ext x; dsimp only [f]; rw [daviesTiltedOp_apply]
    change exp (-ψ x) * (exp (ψ x) * u s x) = u s x
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hpos_bm_s : IsBoundedMeasurable (fun x ↦ exp (ψ x) * f s x) :=
    (isBoundedMeasurable_exp_comp hψ).mul (hf_bm s)
  have hneg_bm_s : IsBoundedMeasurable (fun x ↦ exp (-ψ x) * f s x) :=
    (isBoundedMeasurable_exp_comp hψ.neg).mul (hf_bm s)
  have hgreen := jumpDirichletForm_compProd_eq_neg_integral_diffGenerator μ κ hrev
    hpos_bm_s hneg_bm_s
  rw [jumpDirichletForm_comm] at hgreen
  refine hd_int.congr_deriv ?_
  rw [hgreen]
  have hpt : F' s = fun x ↦ 2 * ((exp (ψ x) * f s x) *
      markovDiffGenerator κ (fun y ↦ exp (-ψ y) * f s y) x) := by
    ext x; have hx1 := congrFun hexp_f_pos x; rw [hexp_f_neg]; dsimp only [F'] at hx1 ⊢
    rw [hx1]; ring
  rw [hpt, integral_const_mul]; ring

/-- Davies $L^2(\mu)$ semigroup growth bound: for a finite measure $\mu$, a $\mu$-reversible Markov
kernel $\kappa$, and a bounded measurable weight $\psi : E \to \mathbb{R}$ satisfying the uniform
fiber gauge bound $\int_E \Upsilon(\psi(x) - \psi(y))\,\kappa(x, \mathrm{d}y) \le \gamma$, every
bounded measurable $g : E \to \mathbb{R}$ and $t \ge 0$ satisfy
$\int_E (\mathcal{P}_t^\psi g(x))^2\,\mu(\mathrm{d}x) \le
e^{2\gamma t} \int_E g(x)^2\,\mu(\mathrm{d}x)$. -/
theorem integral_sq_daviesTiltedOp_poissonSemigroup_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {ψ : E → ℝ} (hψ : IsBoundedMeasurable ψ) {γ : ℝ}
    (hγ : ∀ x, (∫ y, daviesJumpGauge (ψ x - ψ y) ∂(κ x)) ≤ γ)
    {g : E → ℝ} (hg : IsBoundedMeasurable g) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, daviesTiltedOp (poissonSemigroup κ t) ψ g x ^ 2 ∂μ ≤
      exp (2 * γ * t) * ∫ x, g x ^ 2 ∂μ := by
  let h : E → ℝ := fun y ↦ exp (-ψ y) * g y
  have hh_bm : IsBoundedMeasurable h := (isBoundedMeasurable_exp_comp hψ.neg).mul hg
  let f : ℝ → E → ℝ := fun s ↦ daviesTiltedOp (poissonSemigroup κ s) ψ g
  have hf_bm : ∀ s, IsBoundedMeasurable (f s) :=
    fun s ↦ isBoundedMeasurable_daviesTiltedOp_poissonSemigroup κ s hψ hg
  let En : ℝ → ℝ := fun s ↦ ∫ x, f s x ^ 2 ∂μ
  have hEn_deriv : ∀ s : ℝ,
      HasDerivAt En (-2 * jumpDirichletForm (μ.compProd κ)
        (fun x ↦ exp (-ψ x) * f s x) (fun x ↦ exp (ψ x) * f s x)) s :=
    hasDerivAt_integral_sq_daviesTiltedOp μ κ hrev hψ hg
  let Φ : ℝ → ℝ := fun s ↦ exp (-2 * γ * s) * En s
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
      (exp (-2 * γ * s) * (-2 * jumpDirichletForm (μ.compProd κ)
        (fun x ↦ exp (-ψ x) * f s x) (fun x ↦ exp (ψ x) * f s x) - 2 * γ * En s)) s := fun s ↦ by
    have hd_lin : HasDerivAt (fun r : ℝ ↦ -2 * γ * r) (-2 * γ) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * γ)
    exact (hd_lin.exp.mul (hEn_deriv s)).congr_deriv (by ring)
  have hΦ_nonpos : ∀ s : ℝ, deriv Φ s ≤ 0 := fun s ↦ by
    rw [(hΦ_deriv s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) ?_
    have hf_s := hf_bm s
    have h_neg_bm : IsBoundedMeasurable (fun x ↦ exp (-ψ x) * f s x) :=
      (isBoundedMeasurable_exp_comp hψ.neg).mul hf_s
    have h_pos_bm : IsBoundedMeasurable (fun x ↦ exp (ψ x) * f s x) :=
      (isBoundedMeasurable_exp_comp hψ).mul hf_s
    have hf_sum_bm : IsBoundedMeasurable (fun z : E × E ↦ f s z.1 ^ 2 + f s z.2 ^ 2) :=
      (isBoundedMeasurable_sq_fst hf_s).add (isBoundedMeasurable_sq_snd hf_s)
    have hg_int : Integrable (fun z : E × E ↦
        (f s z.1 ^ 2 + f s z.2 ^ 2) * daviesJumpGauge (ψ z.1 - ψ z.2)) (μ.compProd κ) :=
      (hf_sum_bm.mul (isBoundedMeasurable_pair_daviesJumpGauge hψ)).integrable_finite
    have hcks := neg_jumpDirichletForm_tilted_le_daviesGaugeEnergy
      hf_s.measurable h_neg_bm.measurable h_pos_bm.measurable
      (hasFiniteJumpEnergy_compProd_of_isBoundedMeasurable μ κ hf_s)
      (hasFiniteJumpEnergy_compProd_of_isBoundedMeasurable μ κ h_neg_bm)
      (hasFiniteJumpEnergy_compProd_of_isBoundedMeasurable μ κ h_pos_bm) hg_int
    have hgauge_le : daviesGaugeEnergy (μ.compProd κ) ψ (f s) ≤ γ * En s := by
      rw [daviesGaugeEnergy_compProd_eq μ κ hrev hψ hf_s]
      have hpair_int : Integrable
          (fun z : E × E ↦ f s z.1 ^ 2 * daviesJumpGauge (ψ z.1 - ψ z.2)) (μ.compProd κ) :=
        ((isBoundedMeasurable_sq_fst hf_s).mul
          (isBoundedMeasurable_pair_daviesJumpGauge hψ)).integrable_finite
      have hfib_int : Integrable
          (fun x ↦ f s x ^ 2 * ∫ y, daviesJumpGauge (ψ x - ψ y) ∂(κ x)) μ :=
        hpair_int.integral_compProd.congr (ae_of_all μ fun x ↦ by
          dsimp only; exact integral_const_mul _ _)
      have hf2_int : Integrable (fun x ↦ f s x ^ 2) μ := (hf_s.pow 2).integrable_finite
      have hmono := integral_mono hfib_int (hf2_int.const_mul γ) fun x ↦ by
        dsimp only
        exact (mul_le_mul_of_nonneg_left (hγ x) (sq_nonneg _)).trans_eq (mul_comm _ _)
      rwa [integral_const_mul] at hmono
    linarith
  have hanti : AntitoneOn Φ (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hΦ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hΦ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ hΦ_nonpos s)
  have hle : Φ t ≤ Φ 0 := hanti (le_refl 0) ht ht
  have hΦ0 : Φ 0 = ∫ x, g x ^ 2 ∂μ := by
    dsimp only [Φ, En, f]; rw [mul_zero, exp_zero, one_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [daviesTiltedOp_apply, poissonSemigroup_zero_time κ hh_bm.measurable x,
      ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [hΦ0] at hle; dsimp only [Φ, En, f] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (exp_nonneg (2 * γ * t))
  rwa [← mul_assoc, ← exp_add, show 2 * γ * t + -2 * γ * t = 0 by ring, exp_zero, one_mul] at hmul

private lemma isBoundedMeasurable_indicator_const {E : Type*} [MeasurableSpace E] {s : Set E}
    (hs : MeasurableSet s) (c : ℝ) : IsBoundedMeasurable (s.indicator fun _ ↦ c) := by
  refine ⟨measurable_const.indicator hs, |c|, fun x ↦ ?_⟩
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, abs_zero]; exact abs_nonneg c

/-- Set-to-set off-diagonal transition estimate for the rate-$1$ Poisson-continuized semigroup:
if $\psi : E \to \mathbb{R}$ is bounded measurable with uniform fiber gauge bound $\le \gamma$,
$\psi \ge a$ on $A$, and $\psi \le b$ on $B$ for measurable sets $A, B \subseteq E$, then for
every $t \ge 0$, $\int_A (\mathcal{P}_t \mathbf{1}_B)(x)\,\mu(\mathrm{d}x) \le
e^{-(a - b) + \gamma t}\sqrt{\mu(A)\,\mu(B)}$. -/
theorem setIntegral_poissonSemigroup_indicator_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {ψ : E → ℝ} (hψ : IsBoundedMeasurable ψ) {γ : ℝ}
    (hγ : ∀ x, (∫ y, daviesJumpGauge (ψ x - ψ y) ∂(κ x)) ≤ γ)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (ha : ∀ x ∈ A, a ≤ ψ x) (hb : ∀ y ∈ B, ψ y ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in A, poissonSemigroup κ t (B.indicator (fun _ ↦ (1 : ℝ))) x ∂μ ≤
      exp (-(a - b) + γ * t) * sqrt (μ.real A * μ.real B) := by
  let indA : E → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let indB : E → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hindA_bm : IsBoundedMeasurable indA := isBoundedMeasurable_indicator_const hA 1
  have hindB_bm : IsBoundedMeasurable indB := isBoundedMeasurable_indicator_const hB 1
  let g : E → ℝ := fun y ↦ exp (ψ y) * indB y
  have hg_bm : IsBoundedMeasurable g := (isBoundedMeasurable_exp_comp hψ).mul hindB_bm
  have hexp_neg_g : (fun y ↦ exp (-ψ y) * g y) = indB := by
    ext y; dsimp only [g]; rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  let Ft : E → ℝ := daviesTiltedOp (poissonSemigroup κ t) ψ g
  have hFt_bm : IsBoundedMeasurable Ft :=
    isBoundedMeasurable_daviesTiltedOp_poissonSemigroup κ t hψ hg_bm
  have hP_nonneg : ∀ x, 0 ≤ poissonSemigroup κ t indB x :=
    poissonSemigroup_nonneg κ ht (fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hFt_eq : ∀ x, poissonSemigroup κ t indB x = exp (-ψ x) * Ft x := fun x ↦ by
    dsimp only [Ft]
    rw [daviesTiltedOp_apply, hexp_neg_g, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hpt_A : ∀ x, indA x * poissonSemigroup κ t indB x ≤ exp (-a) * (indA x * Ft x) := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [show indA x = 1 from indicator_of_mem hx _, one_mul, one_mul, hFt_eq x]
      have hnn := hP_nonneg x; rw [hFt_eq x] at hnn
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (ha x hx)))
        (nonneg_of_mul_nonneg_right hnn (exp_pos (-ψ x)))
    · rw [show indA x = 0 from indicator_of_notMem hx _, zero_mul, zero_mul, mul_zero]
  have hint_lhs : ∫ x in A, poissonSemigroup κ t indB x ∂μ =
      ∫ x, indA x * poissonSemigroup κ t indB x ∂μ := by
    rw [← integral_indicator hA]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [indA, hx])
  have hint_indA_P : Integrable (fun x ↦ indA x * poissonSemigroup κ t indB x) μ :=
    (hindA_bm.mul (isBoundedMeasurable_poissonSemigroup κ t hindB_bm)).integrable_finite
  have hint_indA_Ft : Integrable (fun x ↦ indA x * Ft x) μ :=
    (hindA_bm.mul hFt_bm).integrable_finite
  have hmono_A : ∫ x in A, poissonSemigroup κ t indB x ∂μ ≤
      exp (-a) * ∫ x, indA x * Ft x ∂μ := by
    rw [hint_lhs, ← integral_const_mul]
    exact integral_mono hint_indA_P (hint_indA_Ft.const_mul (exp (-a))) hpt_A
  have hindA2_int : Integrable (fun x ↦ indA x ^ 2) μ := (hindA_bm.pow 2).integrable_finite
  have hFt2_int : Integrable (fun x ↦ Ft x ^ 2) μ := (hFt_bm.pow 2).integrable_finite
  have hcs_sq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (f := indA) (g := Ft)
    ((memLp_two_iff_integrable_sq hindA_bm.measurable.aestronglyMeasurable).mpr hindA2_int)
    ((memLp_two_iff_integrable_sq hFt_bm.measurable.aestronglyMeasurable).mpr hFt2_int)
  have hindA_sq : ∫ x, indA x ^ 2 ∂μ = μ.real A := by
    rw [show (fun x ↦ indA x ^ 2) = A.indicator 1 by
      ext x; by_cases hx : x ∈ A <;> simp [indA, hx]]
    exact MeasureTheory.integral_indicator_one hA
  have hg_sq_le : ∫ y, g y ^ 2 ∂μ ≤ exp (2 * b) * μ.real B := by
    have hpt : ∀ y, g y ^ 2 ≤ exp (2 * b) * indB y := fun y ↦ by
      dsimp only [g]
      by_cases hy : y ∈ B
      · rw [show indB y = 1 from indicator_of_mem hy _, mul_one, mul_one, ← exp_nat_mul,
          Nat.cast_ofNat]
        exact exp_le_exp.mpr (by linarith [hb y hy])
      · rw [show indB y = 0 from indicator_of_notMem hy _, mul_zero, zero_pow two_ne_zero, mul_zero]
    have hg2_int : Integrable (fun y ↦ g y ^ 2) μ := (hg_bm.pow 2).integrable_finite
    have hindB_int_fn : Integrable indB μ := hindB_bm.integrable_finite
    have hm := integral_mono hg2_int (hindB_int_fn.const_mul (exp (2 * b))) hpt
    rwa [integral_const_mul, show indB = B.indicator 1 from rfl,
      MeasureTheory.integral_indicator_one hB] at hm
  have hFt_sq_le : ∫ x, Ft x ^ 2 ∂μ ≤ exp (2 * γ * t) * (exp (2 * b) * μ.real B) :=
    (integral_sq_daviesTiltedOp_poissonSemigroup_le μ κ hrev hψ hγ hg_bm ht).trans
      (mul_le_mul_of_nonneg_left hg_sq_le (exp_nonneg _))
  rw [hindA_sq] at hcs_sq
  have hcs : ∫ x, indA x * Ft x ∂μ ≤ sqrt (μ.real A) * sqrt (∫ x, Ft x ^ 2 ∂μ) :=
    (le_abs_self _).trans <| (sqrt_sq_eq_abs _).symm.trans_le <|
      (sqrt_le_sqrt hcs_sq).trans_eq (sqrt_mul measureReal_nonneg _)
  have hsqrt_Ft : sqrt (∫ x, Ft x ^ 2 ∂μ) ≤ exp (γ * t) * exp b * sqrt (μ.real B) := by
    calc
      sqrt (∫ x, Ft x ^ 2 ∂μ)
          ≤ sqrt (exp (2 * γ * t) * (exp (2 * b) * μ.real B)) := sqrt_le_sqrt hFt_sq_le
      _ = sqrt ((exp (γ * t) * exp b) ^ 2 * μ.real B) := by
        congr 1; rw [mul_pow, ← exp_nat_mul, ← exp_nat_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (γ * t) = 2 * γ * t by ring]; ring
      _ = sqrt ((exp (γ * t) * exp b) ^ 2) * sqrt (μ.real B) := sqrt_mul (sq_nonneg _) _
      _ = exp (γ * t) * exp b * sqrt (μ.real B) := by
        rw [sqrt_sq (mul_nonneg (exp_nonneg _) (exp_nonneg _))]
  calc
    ∫ x in A, poissonSemigroup κ t indB x ∂μ
        ≤ exp (-a) * ∫ x, indA x * Ft x ∂μ := hmono_A
    _ ≤ exp (-a) * (sqrt (μ.real A) * (exp (γ * t) * exp b * sqrt (μ.real B))) :=
      mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_Ft (sqrt_nonneg _))) (exp_nonneg _)
    _ = (exp (-a) * exp b * exp (γ * t)) * (sqrt (μ.real A) * sqrt (μ.real B)) := by ring
    _ = exp (-(a - b) + γ * t) * sqrt (μ.real A * μ.real B) := by
      rw [← exp_add, ← exp_add, ← sqrt_mul measureReal_nonneg,
        show -a + b + γ * t = -(a - b) + γ * t by ring]

end CKSAlgebraicTiltAndSemigroupBound

section PoissonLegendreAndBoundedRange

/-- Derivative $\Theta'(u) = \log(1 + u)$ of `poissonJumpTail` on $(-1, \infty)$. -/
theorem hasDerivAt_poissonJumpTail {u : ℝ} (hu : -1 < u) :
    HasDerivAt poissonJumpTail (log (1 + u)) u := by
  rw [poissonJumpTail_def]
  have hpos : (1 : ℝ) + u ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
  have hd_log : HasDerivAt (fun x : ℝ ↦ log (1 + x)) ((1 + u)⁻¹ * 1) u :=
    (hasDerivAt_log hpos).comp u hd1
  exact ((hd1.mul hd_log).sub (hasDerivAt_id u)).congr_deriv (by field_simp [hpos]; ring)

/-- Strict monotonicity of `ProbabilityTheory.poissonJumpTail` on $[0, \infty)$. -/
theorem strictMonoOn_poissonJumpTail : StrictMonoOn poissonJumpTail (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun u hu ↦
      (hasDerivAt_poissonJumpTail (by linarith [mem_Ici.mp hu])).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ici] at hu
  rw [(hasDerivAt_poissonJumpTail (by linarith [mem_Ioi.mp hu])).deriv]
  exact log_pos (by linarith [mem_Ioi.mp hu])

/-- Strict positivity $\Theta(u) > 0$ of the Poisson jump tail function for $u > 0$. -/
theorem poissonJumpTail_pos {u : ℝ} (hu : 0 < u) : 0 < poissonJumpTail u := by
  simpa only [poissonJumpTail_zero] using strictMonoOn_poissonJumpTail (le_refl 0) hu.le hu

/-- Nonnegativity $\Theta(u) \ge 0$ of the Poisson jump tail function for $u \ge 0$. -/
theorem poissonJumpTail_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ poissonJumpTail u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · exact (poissonJumpTail_pos hpos).le

/-- Concrete strict-positivity evaluation witness $\Theta(1) = 2\log 2 - 1 > 0$. -/
theorem poissonJumpTail_one_pos : 0 < poissonJumpTail 1 := poissonJumpTail_pos zero_lt_one

/-- Quadratic small-argument lower bound $\frac{u^2}{2(1 + u)} \le \Theta(u)$ for all $u \ge 0$. -/
theorem div_sq_le_poissonJumpTail {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u)) ≤ poissonJumpTail u := by
  let q : ℝ → ℝ := fun x ↦ poissonJumpTail x - x ^ 2 / (2 * (1 + x))
  let q' : ℝ → ℝ := fun x ↦ log (1 + x) - (2 * x + x ^ 2) / (2 * (1 + x) ^ 2)
  have hq_deriv : ∀ x : ℝ, -1 < x → HasDerivAt q (q' x) x := fun x hx ↦ by
    have hpos : 2 * (1 + x) ≠ 0 := by linarith
    have hd_num : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd_den : HasDerivAt (fun r : ℝ ↦ 2 * (1 + r)) 2 x := by
      simpa using ((hasDerivAt_id x).const_add 1).const_mul 2
    exact ((hasDerivAt_poissonJumpTail hx).sub (hd_num.div hd_den hpos)).congr_deriv (by
      dsimp only [q']; have h1 : 1 + x ≠ 0 := by linarith
      field_simp [h1]; ring)
  have hq'_deriv : ∀ x : ℝ, -1 < x → HasDerivAt q' (x * (2 + x) / (1 + x) ^ 3) x := fun x hx ↦ by
    have h1 : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have hd_log : HasDerivAt (fun r : ℝ ↦ log (1 + r)) ((1 + x)⁻¹ * 1) x :=
      (hasDerivAt_log h1).comp x hd1
    have hd_num : HasDerivAt (fun r : ℝ ↦ 2 * r + r ^ 2) (2 + 2 * x) x := by
      have ha : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have hb : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact ha.add hb
    have hd_den : HasDerivAt (fun r : ℝ ↦ 2 * (1 + r) ^ 2) (4 * (1 + x)) x := by
      have hp := hd1.mul hd1
      have hfn : ((fun r : ℝ ↦ 1 + r) * fun r : ℝ ↦ 1 + r) = fun r ↦ (1 + r) ^ 2 := by
        ext r; rw [Pi.mul_apply, sq]
      rw [hfn] at hp; exact (hp.const_mul 2).congr_deriv (by ring)
    exact (hd_log.sub (hd_num.div hd_den (by positivity))).congr_deriv (by field_simp [h1]; ring)
  have hq'_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ q' x := fun x hx ↦ by
    have hmono : MonotoneOn q' (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y hy ↦ (hq'_deriv y (by linarith [mem_Ici.mp hy])).continuousAt.continuousWithinAt)
        (fun y hy ↦ by
          rw [interior_Ici] at hy
          exact (hq'_deriv y (by linarith [mem_Ioi.mp hy])).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [interior_Ici] at hy; have hy0 : 0 < y := mem_Ioi.mp hy
          rw [(hq'_deriv y (by linarith)).deriv]; positivity)
    have h0 : q' 0 = 0 := by simp [q']
    exact h0 ▸ hmono (le_refl 0) hx hx
  have hq_mono : MonotoneOn q (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy ↦ (hq_deriv y (by linarith [mem_Ici.mp hy])).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [interior_Ici] at hy
        exact (hq_deriv y (by linarith [mem_Ioi.mp hy])).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [interior_Ici] at hy
        rw [(hq_deriv y (by linarith [mem_Ioi.mp hy])).deriv]; exact hq'_nn y (mem_Ioi.mp hy).le)
  have hq0 : q 0 = 0 := by simp [q]
  have hle := hq_mono (le_refl 0) hu hu
  rw [hq0] at hle; dsimp only [q] at hle; linarith

/-- Logarithmic Legendre optimization slope
$\lambda_{\mathrm{opt}}(R, K, t, d) = \frac{1}{2 R}\log\bigl(1 + \frac{d}{2 K R t}\bigr)$
for the Davies off-diagonal exponent $-\lambda d + K t (e^{\lambda R} - 1)^2$. -/
noncomputable def daviesOptSlope (R K t d : ℝ) : ℝ :=
  (1 / (2 * R)) * log (1 + d / (2 * K * R * t))

/-- Evaluation formula for `ProbabilityTheory.daviesOptSlope`. -/
@[simp, grind =] lemma daviesOptSlope_apply (R K t d : ℝ) :
    daviesOptSlope R K t d = (1 / (2 * R)) * log (1 + d / (2 * K * R * t)) := rfl

/-- Nonnegativity $\lambda_{\mathrm{opt}}(R, K, t, d) \ge 0$ for $R, K, t > 0$ and $d \ge 0$. -/
lemma daviesOptSlope_nonneg {R K t d : ℝ} (hR : 0 < R) (hK : 0 < K) (ht : 0 < t) (hd : 0 ≤ d) :
    0 ≤ daviesOptSlope R K t d := by
  rw [daviesOptSlope_apply]
  have hdiv : 0 ≤ d / (2 * K * R * t) := div_nonneg hd (by positivity)
  exact mul_nonneg (by positivity) (log_nonneg (by linarith))

/-- Universal Legendre upper bound for the Davies off-diagonal exponent: for all $R, K, t > 0$ and
$d \ge 0$, $-\lambda_{\mathrm{opt}} d + K t (e^{\lambda_{\mathrm{opt}} R} - 1)^2 \le
-K t\,\Theta\bigl(\frac{d}{2 K R t}\bigr)$. -/
theorem davies_exponent_opt_le {R K t d : ℝ} (hR : 0 < R) (hK : 0 < K) (ht : 0 < t)
    (hd : 0 ≤ d) :
    -daviesOptSlope R K t d * d + K * t * (exp (daviesOptSlope R K t d * R) - 1) ^ 2 ≤
      -K * t * poissonJumpTail (d / (2 * K * R * t)) := by
  let u : ℝ := d / (2 * K * R * t)
  have hden_pos : 0 < 2 * K * R * t := by positivity
  have hu_nn : 0 ≤ u := div_nonneg hd hden_pos.le
  let s : ℝ := daviesOptSlope R K t d * R
  have hs_eq : 2 * s = log (1 + u) := by
    dsimp only [s, u]; rw [daviesOptSlope_apply]; field_simp [hR.ne']
  have hexp_2s : exp (2 * s) = 1 + u := by rw [hs_eq, exp_log (by linarith)]
  have hsq_le : (exp s - 1) ^ 2 ≤ exp (2 * s) - 2 * s - 1 := by
    have h2 : exp s * exp s = exp (2 * s) := by rw [← exp_add]; exact congrArg exp (by ring)
    nlinarith [add_one_le_exp s]
  have hd_eq : d = 2 * K * R * t * u := by dsimp only [u]; field_simp [hden_pos.ne']
  calc
    -daviesOptSlope R K t d * d + K * t * (exp s - 1) ^ 2
        ≤ -daviesOptSlope R K t d * d + K * t * (exp (2 * s) - 2 * s - 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsq_le (by positivity)) _
    _ = -daviesOptSlope R K t d * (2 * K * R * t * u) + K * t * ((1 + u) - log (1 + u) - 1) := by
      rw [hd_eq, hexp_2s, hs_eq]
    _ = -(2 * s) * (K * t * u) + K * t * (u - log (1 + u)) := by dsimp only [s]; ring
    _ = -K * t * poissonJumpTail u := by rw [hs_eq, poissonJumpTail_apply]; ring

/-- Nonpositivity $-\lambda_{\mathrm{opt}} d + K t (e^{\lambda_{\mathrm{opt}} R} - 1)^2 \le 0$ for
$R, K, t > 0$ and $d \ge 0$. -/
theorem davies_exponent_opt_nonpos {R K t d : ℝ} (hR : 0 < R) (hK : 0 < K) (ht : 0 < t)
    (hd : 0 ≤ d) :
    -daviesOptSlope R K t d * d + K * t * (exp (daviesOptSlope R K t d * R) - 1) ^ 2 ≤ 0 :=
  (davies_exponent_opt_le hR hK ht hd).trans <|
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK.le) ht.le)
      (poissonJumpTail_nonneg (div_nonneg hd (by positivity)))

/-- Predicate asserting that a transition kernel $\kappa$ on a pseudo-metric measurable space $E$
has jump range bounded by $R$: $\kappa(x, \{y \in E : \mathrm{dist}(x, y) > R\}) = 0$ for all
$x \in E$. -/
def HasBoundedJumpRange {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (κ : Kernel E E) (R : ℝ) : Prop :=
  ∀ x : E, κ x {y : E | R < dist x y} = 0

/-- Definitional unfolding of `ProbabilityTheory.HasBoundedJumpRange`. -/
lemma hasBoundedJumpRange_def {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (κ : Kernel E E) (R : ℝ) :
    HasBoundedJumpRange κ R = (∀ x : E, κ x {y : E | R < dist x y} = 0) := rfl

/-- Equivalence characterization of `ProbabilityTheory.HasBoundedJumpRange`. -/
@[simp, grind =] lemma hasBoundedJumpRange_iff {E : Type*} [MeasurableSpace E]
    [PseudoMetricSpace E] (κ : Kernel E E) (R : ℝ) :
    HasBoundedJumpRange κ R ↔ ∀ x : E, κ x {y : E | R < dist x y} = 0 := Iff.rfl

/-- Monotonicity of `HasBoundedJumpRange` in the jump range bound $R_1 \le R_2$. -/
theorem HasBoundedJumpRange.mono {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    {κ : Kernel E E} {R₁ R₂ : ℝ} (h : HasBoundedJumpRange κ R₁) (hR : R₁ ≤ R₂) :
    HasBoundedJumpRange κ R₂ := by
  rw [hasBoundedJumpRange_iff] at h ⊢
  exact fun x ↦ measure_mono_null (fun _ hy ↦ hR.trans_lt hy) (h x)

/-- Positive witness on $\mathbb{R}$: the identity Markov kernel `Kernel.id` has jump range bounded
by $1$. -/
theorem hasBoundedJumpRange_id_real : HasBoundedJumpRange (Kernel.id : Kernel ℝ ℝ) 1 := by
  rw [hasBoundedJumpRange_iff]; intro x
  have hmeas : MeasurableSet {y : ℝ | 1 < dist x y} :=
    (isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet
  rw [Kernel.id_apply, Measure.dirac_apply' x hmeas, indicator_of_notMem]; simp

/-- Negative witness on $\mathbb{R}$: the constant Dirac kernel at $2 \in \mathbb{R}$ fails
`HasBoundedJumpRange` at radius $1$ (since $\mathrm{dist}(0, 2) = 2 > 1$). -/
theorem not_hasBoundedJumpRange_const_dirac_real :
    ¬ HasBoundedJumpRange (Kernel.const ℝ (Measure.dirac (2 : ℝ))) 1 := by
  rw [hasBoundedJumpRange_iff]; intro h; have h0 := h 0
  rw [Kernel.const_apply, Measure.dirac_apply_of_mem] at h0
  · exact one_ne_zero h0
  · simp [Real.dist_eq]

private lemma integral_daviesJumpGauge_le_of_hasBoundedJumpRange
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] {R : ℝ} (hR : 0 ≤ R)
    (hrange : HasBoundedJumpRange κ R) {lam : ℝ} (hlam : 0 ≤ lam) (y₀ : E) (L : ℝ) (x : E) :
    let ψ : E → ℝ := fun z ↦ lam * min (dist y₀ z) L
    (∫ y, daviesJumpGauge (ψ x - ψ y) ∂(κ x)) ≤ (exp (lam * R) - 1) ^ 2 := by
  intro ψ
  have hmin_lip : ∀ a b : ℝ, |min a L - min b L| ≤ |a - b| := fun a b ↦ by
    rcases le_total a L with ha | ha <;> rcases le_total b L with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hψ_lip : ∀ y : E, |ψ x - ψ y| ≤ lam * dist x y := fun y ↦ by
    dsimp only [ψ]; rw [← mul_sub, abs_mul, abs_of_nonneg hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    have htri : |dist y₀ x - dist y₀ y| ≤ dist x y := by
      simpa only [dist_comm y₀ x, dist_comm y₀ y] using abs_dist_sub_le x y y₀
    exact (hmin_lip _ _).trans htri
  have hae : ∀ᵐ y ∂(κ x), y ∉ {y : E | R < dist x y} :=
    compl_mem_ae_iff.mpr ((hasBoundedJumpRange_iff κ R).mp hrange x)
  have hae_le : ∀ᵐ y ∂(κ x), daviesJumpGauge (ψ x - ψ y) ≤ (exp (lam * R) - 1) ^ 2 := by
    filter_upwards [hae] with y hy
    have habs_le : |ψ x - ψ y| ≤ |lam * R| := by
      rw [abs_of_nonneg (mul_nonneg hlam hR)]
      exact (hψ_lip y).trans (mul_le_mul_of_nonneg_left (not_lt.mp hy) hlam)
    simpa only [daviesJumpGauge_apply, abs_of_nonneg (mul_nonneg hlam hR)] using
      daviesJumpGauge_mono_abs habs_le
  by_cases hint : Integrable (fun y ↦ daviesJumpGauge (ψ x - ψ y)) (κ x)
  · exact (integral_mono_ae hint (integrable_const _) hae_le).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  · rw [integral_undef hint]; exact sq_nonneg _

/-- Poisson off-diagonal jump decay for bounded-range $\mu$-reversible Markov kernels on a
pseudo-metric measurable space where distance from each point is measurable: if $\kappa$ has jump
range bounded by $R > 0$, $B \subseteq \{y : \mathrm{dist}(y_0, y) \le r\}$, and
$A \subseteq \{x : \mathrm{dist}(y_0, x) \ge r + d\}$ ($r, d \ge 0$, $t > 0$), then
$\int_A (\mathcal{P}_t \mathbf{1}_B)(x)\,\mu(\mathrm{d}x) \le
\exp\bigl(-t\,\Theta\bigl(\frac{d}{2 R t}\bigr)\bigr)\sqrt{\mu(A)\,\mu(B)}$. -/
theorem setIntegral_poissonSemigroup_indicator_le_poissonTail
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (hdist : ∀ z : E, Measurable (dist z))
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {R : ℝ} (hR_pos : 0 < R) (hrange : HasBoundedJumpRange κ R)
    (y₀ : E) {r d t : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (ht : 0 < t)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hB_sub : B ⊆ {y : E | dist y₀ y ≤ r})
    (hA_sub : A ⊆ {x : E | r + d ≤ dist y₀ x}) :
    ∫ x in A, poissonSemigroup κ t (B.indicator (fun _ ↦ (1 : ℝ))) x ∂μ ≤
      exp (-t * poissonJumpTail (d / (2 * R * t))) * sqrt (μ.real A * μ.real B) := by
  let lam : ℝ := daviesOptSlope R 1 t d
  have hlam_nn : 0 ≤ lam := daviesOptSlope_nonneg hR_pos zero_lt_one ht hd
  let ψ : E → ℝ := fun z ↦ lam * min (dist y₀ z) (r + d)
  have hψ_bm : IsBoundedMeasurable ψ := by
    refine ⟨measurable_const.mul ((hdist y₀).min measurable_const), lam * (r + d), fun z ↦ ?_⟩
    rw [abs_of_nonneg (mul_nonneg hlam_nn (le_min dist_nonneg (add_nonneg hr hd)))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hlam_nn
  let γ : ℝ := (exp (lam * R) - 1) ^ 2
  have hγ : ∀ x : E, (∫ y, daviesJumpGauge (ψ x - ψ y) ∂(κ x)) ≤ γ :=
    fun x ↦ integral_daviesJumpGauge_le_of_hasBoundedJumpRange κ hR_pos.le hrange hlam_nn y₀
      (r + d) x
  have ha_A : ∀ x ∈ A, lam * (r + d) ≤ ψ x := fun x hx ↦ by
    dsimp only [ψ]; rw [min_eq_right (hA_sub hx)]
  have hb_B : ∀ y ∈ B, ψ y ≤ lam * r := fun y hy ↦ by
    dsimp only [ψ]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hB_sub hy)) hlam_nn
  have hset := setIntegral_poissonSemigroup_indicator_le μ κ hrev hψ_bm hγ hA hB ha_A hb_B ht.le
  have hexp_opt : -(lam * (r + d) - lam * r) + γ * t ≤
      -t * poissonJumpTail (d / (2 * R * t)) := by
    have h1 := davies_exponent_opt_le hR_pos zero_lt_one ht hd
    dsimp only [lam, γ]
    rw [show -(daviesOptSlope R 1 t d * (r + d) - daviesOptSlope R 1 t d * r) +
        (exp (daviesOptSlope R 1 t d * R) - 1) ^ 2 * t =
        -daviesOptSlope R 1 t d * d + 1 * t * (exp (daviesOptSlope R 1 t d * R) - 1) ^ 2 by ring,
      show d / (2 * R * t) = d / (2 * 1 * R * t) by ring,
      show -t * poissonJumpTail (d / (2 * 1 * R * t)) =
        -1 * t * poissonJumpTail (d / (2 * 1 * R * t)) by ring]
    exact h1
  exact hset.trans <| mul_le_mul_of_nonneg_right (exp_le_exp.mpr hexp_opt) (sqrt_nonneg _)

/-- Convenience specialization of `setIntegral_poissonSemigroup_indicator_le_poissonTail` on any
pseudo-metric space equipped with `[OpensMeasurableSpace E]` (including all Borel pseudo-metric
spaces). -/
theorem setIntegral_poissonSemigroup_indicator_le_poissonTail_borel
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {R : ℝ} (hR_pos : 0 < R) (hrange : HasBoundedJumpRange κ R)
    (y₀ : E) {r d t : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (ht : 0 < t)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hB_sub : B ⊆ {y : E | dist y₀ y ≤ r})
    (hA_sub : A ⊆ {x : E | r + d ≤ dist y₀ x}) :
    ∫ x in A, poissonSemigroup κ t (B.indicator (fun _ ↦ (1 : ℝ))) x ∂μ ≤
      exp (-t * poissonJumpTail (d / (2 * R * t))) * sqrt (μ.real A * μ.real B) :=
  setIntegral_poissonSemigroup_indicator_le_poissonTail
    (fun _ ↦ (continuous_const.dist continuous_id).measurable)
    μ κ hrev hR_pos hrange y₀ hr hd ht hA hB hB_sub hA_sub

end PoissonLegendreAndBoundedRange

end ProbabilityTheory
