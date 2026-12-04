module

public import PaperLib.Probability.Diffusion.FellerDiffusion
public import PaperLib.Probability.Diffusion.FellerOperator
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import PaperLib.Probability.FunctionalLimit.BrownianGluing
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Brox Diffusion in a Brownian Environment

This module develops the canonical one-dimensional Brox diffusion formalism in the Feller
scale-and-speed framework, together with scaled two-sided Brownian environments, the associated
weighted Dirichlet energy functional, and the scaled one-dimensional Gaussian heat kernel and
semigroup bridged directly to `TauCeti.heatKernel`.

## Main definitions

* `ProbabilityTheory.IsTwoSidedBrownianWithVar`: two-sided Brownian motion with variance
  parameter $\tau^2 > 0$.
* `ProbabilityTheory.broxScaleDensity`, `ProbabilityTheory.broxSpeedDensity`: the exponential
  scale density $x \mapsto \exp(W(x)/\sigma^2)$ and speed density
  $x \mapsto (2/\sigma^2)\exp(-W(x)/\sigma^2)$ for diffusivity $\sigma$ and potential $W$.
* `ProbabilityTheory.broxScaleFunction`, `ProbabilityTheory.broxSpeedFunction`: the Stieltjes
  scale and speed functions obtained by integrating the Brox densities from $0$.
* `ProbabilityTheory.IsBroxDiffusion`: characterization of a Brox diffusion path-law family via
  `ProbabilityTheory.IsFellerDiffusion`.
* `ProbabilityTheory.broxDirichletEnergy`: the weighted Dirichlet energy functional
  $\sigma^2 \int_{\mathbb{R}} \exp(-W(x)/\sigma^2) (f'(x))^2\,\mathrm{d}x$.
* `ProbabilityTheory.broxHeatKernel`, `ProbabilityTheory.broxHeatSemigroup`: the scaled
  one-dimensional heat kernel with variance $\sigma^2 t$ and its convolution semigroup.

## Main results

* `ProbabilityTheory.exists_isTwoSidedBrownianWithVar` and
  `ProbabilityTheory.IsTwoSidedBrownianWithVar.ae_continuous`: existence and almost-sure path
  continuity of scaled two-sided Brownian motions.
* `ProbabilityTheory.isBroxDiffusion_zero_env_wienerPathLaw`: under zero potential $W = 0$ and
  unit diffusivity $\sigma = 1$, the standard Wiener path-law family is a Brox diffusion.
* `ProbabilityTheory.broxHeatKernel_eq_tauCeti_heatKernel`: exact identification of the scaled
  heat kernel with `TauCeti.heatKernel (σ ^ 2 * t / 2)`, yielding positivity, integrability,
  unit mass, smoothness, and preservation of constants by the heat semigroup.

All proofs use only standard Lean axioms.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution

namespace ProbabilityTheory

public section

/-! ### Scaled two-sided Brownian motion -/

section ScaledTwoSidedBrownian

/-- Predicate characterizing a two-sided Brownian motion $W : \mathbb{R} \to \Omega \to \mathbb{R}$
with variance parameter $\tau^2 > 0$, realized as
$W(x, \omega) = \sqrt{\tau^2}(B^+(x, \omega)\mathbf{1}_{x \ge 0} +
B^-(-x, \omega)\mathbf{1}_{x < 0})$ for independent standard one-sided Brownian motions
$B^+, B^-$ on $[0, \infty)$. -/
def IsTwoSidedBrownianWithVar {Ω : Type*} [MeasurableSpace Ω] (τsq : ℝ) (μ : Measure Ω)
    (W : ℝ → Ω → ℝ) : Prop :=
  0 < τsq ∧ ∃ (Bpos Bneg : ℝ≥0 → Ω → ℝ), IsBrownianReal Bpos μ ∧ IsBrownianReal Bneg μ ∧
    IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) μ ∧
    ∀ x ω, W x ω =
      Real.sqrt τsq * (if 0 ≤ x then Bpos x.toNNReal ω else Bneg (-x).toNNReal ω)

/-- Unfolding identity for `ProbabilityTheory.IsTwoSidedBrownianWithVar`. -/
lemma isTwoSidedBrownianWithVar_def {Ω : Type*} [MeasurableSpace Ω] (τsq : ℝ) (μ : Measure Ω)
    (W : ℝ → Ω → ℝ) :
    IsTwoSidedBrownianWithVar τsq μ W ↔
      0 < τsq ∧ ∃ (Bpos Bneg : ℝ≥0 → Ω → ℝ), IsBrownianReal Bpos μ ∧ IsBrownianReal Bneg μ ∧
        IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) μ ∧
        ∀ x ω, W x ω =
          Real.sqrt τsq * (if 0 ≤ x then Bpos x.toNNReal ω else Bneg (-x).toNNReal ω) :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsTwoSidedBrownianWithVar`. -/
@[simp] lemma isTwoSidedBrownianWithVar_iff {Ω : Type*} [MeasurableSpace Ω] (τsq : ℝ)
    (μ : Measure Ω) (W : ℝ → Ω → ℝ) :
    IsTwoSidedBrownianWithVar τsq μ W ↔
      0 < τsq ∧ ∃ (Bpos Bneg : ℝ≥0 → Ω → ℝ), IsBrownianReal Bpos μ ∧ IsBrownianReal Bneg μ ∧
        IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) μ ∧
        ∀ x ω, W x ω =
          Real.sqrt τsq * (if 0 ≤ x then Bpos x.toNNReal ω else Bneg (-x).toNNReal ω) :=
  Iff.rfl

/-- Variance parameter positivity for a scaled two-sided Brownian motion. -/
lemma IsTwoSidedBrownianWithVar.pos {Ω : Type*} [MeasurableSpace Ω] {τsq : ℝ} {μ : Measure Ω}
    {W : ℝ → Ω → ℝ} (hW : IsTwoSidedBrownianWithVar τsq μ W) : 0 < τsq :=
  hW.1

/-- A two-sided Brownian motion with variance parameter $1$ is equivalent to a standard two-sided
Brownian motion glued from two independent one-sided standard Brownian motions. -/
theorem isTwoSidedBrownianWithVar_one_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℝ → Ω → ℝ) :
    IsTwoSidedBrownianWithVar 1 μ W ↔
      ∃ (Bpos Bneg : ℝ≥0 → Ω → ℝ), IsBrownianReal Bpos μ ∧ IsBrownianReal Bneg μ ∧
        IndepFun (fun ω t ↦ Bpos t ω) (fun ω t ↦ Bneg t ω) μ ∧
        ∀ x ω, W x ω = if 0 ≤ x then Bpos x.toNNReal ω else Bneg (-x).toNNReal ω := by
  simp [isTwoSidedBrownianWithVar_iff]

/-- Unconditional existence of a scaled two-sided Brownian motion for any variance parameter
$\tau^2 > 0$. -/
theorem exists_isTwoSidedBrownianWithVar {τsq : ℝ} (hτ : 0 < τsq) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (W : ℝ → Ω → ℝ),
      @IsTwoSidedBrownianWithVar Ω mΩ τsq μ W := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let P : Measure (Ω₀ × Ω₀) := P₀.prod P₀
  have hmp1 : MeasurePreserving Prod.fst P P₀ := MeasureTheory.measurePreserving_fst
  have hmp2 : MeasurePreserving Prod.snd P P₀ := MeasureTheory.measurePreserving_snd
  have hm_glued : Measurable (fun ω : Ω₀ ↦ fun t : ℝ≥0 ↦ gluedWienerProcess t ω) :=
    Measurable.of_eval fun t ↦ by
      let K : ℕ := ⌊(t : ℝ)⌋₊
      have ht : t ∈ Icc (K : ℝ≥0) ((K : ℝ≥0) + 1) :=
        ⟨NNReal.coe_le_coe.mp (Nat.floor_le t.coe_nonneg),
          NNReal.coe_le_coe.mp (by push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le)⟩
      rw [show gluedWienerProcess t = _ from funext (gluedWienerProcess_eq_on_Icc K ht)]
      have hev (k : ℕ) (u : unitInterval) : Measurable (fun ω : Ω₀ ↦ ω k u) :=
        (continuous_eval_const u).measurable.comp (measurable_pi_apply k)
      exact (Finset.measurable_sum _ fun k _ ↦ (hev k 1).sub (hev k 0)).add
        ((hev K _).sub (hev K 0))
  have hind : IndepFun (Prod.fst : Ω₀ × Ω₀ → Ω₀) (Prod.snd : Ω₀ × Ω₀ → Ω₀) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmp1.map_eq, hmp2.map_eq]
    exact Measure.map_id
  refine ⟨Ω₀ × Ω₀, inferInstance, P,
    fun x ω ↦ Real.sqrt τsq *
      (if 0 ≤ x then gluedWienerProcess x.toNNReal ω.1 else gluedWienerProcess (-x).toNNReal ω.2),
    hτ, fun t ω ↦ gluedWienerProcess t ω.1, fun t ω ↦ gluedWienerProcess t ω.2,
    ⟨⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp1.hasLaw⟩,
      hmp1.quasiMeasurePreserving.ae isBrownianReal_gluedWienerProcess.cont⟩,
    ⟨⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp2.hasLaw⟩,
      hmp2.quasiMeasurePreserving.ae isBrownianReal_gluedWienerProcess.cont⟩,
    hind.comp hm_glued hm_glued, fun _ _ ↦ rfl⟩

/-- A scaled two-sided Brownian motion vanishes at the origin almost surely. -/
theorem IsTwoSidedBrownianWithVar.ae_eval_zero {Ω : Type*} [MeasurableSpace Ω] {τsq : ℝ}
    {μ : Measure Ω} {W : ℝ → Ω → ℝ} (hW : IsTwoSidedBrownianWithVar τsq μ W) :
    ∀ᵐ ω ∂μ, W 0 ω = 0 := by
  rcases hW with ⟨_, Bpos, _, hBpos, _, _, hW_eq⟩
  filter_upwards [hBpos.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
  rw [hW_eq 0 ω]
  simp [h0]

/-- A scaled two-sided Brownian motion has almost surely continuous sample paths on $\mathbb{R}$. -/
theorem IsTwoSidedBrownianWithVar.ae_continuous {Ω : Type*} [MeasurableSpace Ω] {τsq : ℝ}
    {μ : Measure Ω} {W : ℝ → Ω → ℝ} (hW : IsTwoSidedBrownianWithVar τsq μ W) :
    ∀ᵐ ω ∂μ, Continuous (fun x ↦ W x ω) := by
  rcases hW with ⟨_, Bpos, Bneg, hBpos, hBneg, _, hW_eq⟩
  filter_upwards [hBpos.cont, hBneg.cont, hBpos.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    hBneg.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcpos hcneg h0pos h0neg
  have hB_cont :
      Continuous (fun x : ℝ ↦ if 0 ≤ x then Bpos x.toNNReal ω else Bneg (-x).toNNReal ω) := by
    have h1 : Continuous (fun x : ℝ ↦ Bpos x.toNNReal ω) := hcpos.comp continuous_real_toNNReal
    have h2 : Continuous (fun x : ℝ ↦ Bneg (-x).toNNReal ω) :=
      hcneg.comp (continuous_real_toNNReal.comp continuous_neg)
    refine Continuous.if_le h1 h2 continuous_const continuous_id fun x hx ↦ ?_
    have hx0 : x = 0 := hx.symm
    subst hx0
    simp [h0pos, h0neg]
  have hW_fun :
      (fun x : ℝ ↦ W x ω) =
        fun x ↦ Real.sqrt τsq * (if 0 ≤ x then Bpos x.toNNReal ω else Bneg (-x).toNNReal ω) :=
    funext fun x ↦ hW_eq x ω
  rw [hW_fun]
  exact continuous_const.mul hB_cont

/-- No deterministic constant process satisfies `ProbabilityTheory.IsTwoSidedBrownianWithVar`. -/
theorem not_isTwoSidedBrownianWithVar_const {Ω : Type*} [MeasurableSpace Ω] (τsq : ℝ)
    (μ : Measure Ω) (c : ℝ) : ¬ IsTwoSidedBrownianWithVar τsq μ (fun _ _ ↦ c) := by
  rintro ⟨hτ, Bpos, _, hpos, _, _, hEq⟩
  have hsqrt : Real.sqrt τsq ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have h1 : Bpos 1 = fun _ : Ω ↦ c / Real.sqrt τsq := funext fun ω ↦ by
    have h := hEq 1 ω
    simp only [zero_le_one, ↓reduceIte, Real.toNNReal_one] at h
    field_simp [hsqrt]
    linarith
  have hlaw : HasLaw (fun _ : Ω ↦ c / Real.sqrt τsq) (gaussianReal 0 1) μ :=
    h1 ▸ hpos.hasLaw_eval 1
  have _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have huniv : μ Set.univ = 1 := by
    simpa [Set.preimage] using hlaw.measure_eq MeasurableSet.univ
  have hsing : μ Set.univ = gaussianReal 0 1 {c / Real.sqrt τsq} := by
    simpa [Set.preimage] using hlaw.measure_eq (measurableSet_singleton (c / Real.sqrt τsq))
  rw [huniv, measure_singleton] at hsing
  exact one_ne_zero hsing

end ScaledTwoSidedBrownian

/-! ### Brox diffusion scale function, speed measure, Feller law, and Dirichlet energy -/

section BroxScaleSpeed

/-- Scale density $s'(x) = \exp(W(x) / \sigma^2)$ of the one-dimensional Brox diffusion with
diffusivity $\sigma$ and potential $W$. -/
noncomputable def broxScaleDensity (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (W x / σ ^ 2)

/-- Unapplied definitional identity for `ProbabilityTheory.broxScaleDensity`. -/
lemma broxScaleDensity_def (σ : ℝ) (W : ℝ → ℝ) :
    broxScaleDensity σ W = fun x ↦ Real.exp (W x / σ ^ 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.broxScaleDensity`. -/
@[simp] lemma broxScaleDensity_apply (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    broxScaleDensity σ W x = Real.exp (W x / σ ^ 2) := by rfl

/-- The Brox scale density is strictly positive everywhere. -/
theorem broxScaleDensity_pos (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) : 0 < broxScaleDensity σ W x :=
  Real.exp_pos _

/-- The Brox scale density is nonnegative everywhere. -/
theorem broxScaleDensity_nonneg (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) : 0 ≤ broxScaleDensity σ W x :=
  (broxScaleDensity_pos σ W x).le

/-- Continuity of the Brox scale density for a continuous potential $W$. -/
theorem continuous_broxScaleDensity (σ : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (broxScaleDensity σ W) :=
  Real.continuous_exp.comp (hW.div_const _)

/-- Under the zero potential, the Brox scale density is identically $1$. -/
theorem broxScaleDensity_zero_env (σ x : ℝ) :
    broxScaleDensity σ (fun _ ↦ 0) x = 1 := by
  simp

/-- Speed density $m'(x) = (2 / \sigma^2) \exp(-W(x) / \sigma^2)$ of the one-dimensional Brox
diffusion with diffusivity $\sigma$ and potential $W$. -/
noncomputable def broxSpeedDensity (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 / σ ^ 2) * Real.exp (-W x / σ ^ 2)

/-- Unapplied definitional identity for `ProbabilityTheory.broxSpeedDensity`. -/
lemma broxSpeedDensity_def (σ : ℝ) (W : ℝ → ℝ) :
    broxSpeedDensity σ W = fun x ↦ (2 / σ ^ 2) * Real.exp (-W x / σ ^ 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.broxSpeedDensity`. -/
@[simp] lemma broxSpeedDensity_apply (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    broxSpeedDensity σ W x = 2 / σ ^ 2 * Real.exp (-(W x / σ ^ 2)) := by
  rw [broxSpeedDensity, neg_div]

/-- The Brox speed density is strictly positive everywhere when $\sigma \neq 0$. -/
theorem broxSpeedDensity_pos {σ : ℝ} (hσ : σ ≠ 0) (W : ℝ → ℝ) (x : ℝ) :
    0 < broxSpeedDensity σ W x :=
  mul_pos (div_pos two_pos (sq_pos_of_ne_zero hσ)) (Real.exp_pos _)

/-- The Brox speed density is nonnegative everywhere. -/
theorem broxSpeedDensity_nonneg (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) : 0 ≤ broxSpeedDensity σ W x :=
  mul_nonneg (div_nonneg zero_le_two (sq_nonneg σ)) (Real.exp_pos _).le

/-- Continuity of the Brox speed density for a continuous potential $W$. -/
theorem continuous_broxSpeedDensity (σ : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (broxSpeedDensity σ W) :=
  continuous_const.mul (Real.continuous_exp.comp (hW.neg.div_const _))

/-- Under the zero potential, the Brox speed density is identically $2 / \sigma^2$. -/
theorem broxSpeedDensity_zero_env (σ x : ℝ) :
    broxSpeedDensity σ (fun _ ↦ 0) x = 2 / σ ^ 2 := by
  simp

/-- The product of the Brox scale and speed densities equals the constant $2 / \sigma^2$. -/
theorem broxScaleDensity_mul_broxSpeedDensity (σ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    broxScaleDensity σ W x * broxSpeedDensity σ W x = 2 / σ ^ 2 := by
  rw [broxScaleDensity_apply, broxSpeedDensity_apply]
  calc
    Real.exp (W x / σ ^ 2) * (2 / σ ^ 2 * Real.exp (-(W x / σ ^ 2)))
        = 2 / σ ^ 2 * (Real.exp (W x / σ ^ 2) * Real.exp (-(W x / σ ^ 2))) := by ring
    _ = 2 / σ ^ 2 * Real.exp (W x / σ ^ 2 + -(W x / σ ^ 2)) := by rw [Real.exp_add]
    _ = 2 / σ ^ 2 := by simp

/-- Stieltjes scale function $s(x) = \int_0^x \exp(W(y)/\sigma^2)\,\mathrm{d}y$ of the Brox
diffusion with diffusivity $\sigma$ and continuous potential $W$. -/
noncomputable def broxScaleFunction (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    StieltjesFunction ℝ :=
  stieltjesOfContinuousNonneg (broxScaleDensity σ W) (continuous_broxScaleDensity σ hW)
    (broxScaleDensity_nonneg σ W)

/-- Definitional identity for `ProbabilityTheory.broxScaleFunction`. -/
lemma broxScaleFunction_def (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    broxScaleFunction σ W hW =
      stieltjesOfContinuousNonneg (broxScaleDensity σ W) (continuous_broxScaleDensity σ hW)
        (broxScaleDensity_nonneg σ W) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.broxScaleFunction`. -/
@[simp] lemma broxScaleFunction_apply (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) :
    broxScaleFunction σ W hW x = ∫ y in (0 : ℝ)..x, Real.exp (W y / σ ^ 2) := by
  rw [broxScaleFunction_def, stieltjesOfContinuousNonneg_apply]
  rfl

/-- The Brox scale function vanishes at $0$. -/
theorem broxScaleFunction_zero (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    broxScaleFunction σ W hW 0 = 0 := by
  simp

/-- Continuity of the Brox scale function. -/
theorem continuous_broxScaleFunction (σ : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (broxScaleFunction σ W hW) :=
  continuous_stieltjesOfContinuousNonneg _ _ _

/-- Strict monotonicity of the Brox scale function. -/
theorem strictMono_broxScaleFunction (σ : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    StrictMono (broxScaleFunction σ W hW) :=
  strictMono_stieltjesOfContinuousNonneg (broxScaleDensity σ W) (continuous_broxScaleDensity σ hW)
    (broxScaleDensity_pos σ W)

/-- The Stieltjes measure of the Brox scale function is Lebesgue measure with density
$x \mapsto \exp(W(x)/\sigma^2)$. -/
theorem broxScaleFunction_measure (σ : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    (broxScaleFunction σ W hW).measure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (broxScaleDensity σ W x)) :=
  stieltjesOfContinuousNonneg_measure_eq_withDensity _ _ _

/-- Under the zero potential, the Brox scale function equals the identity Stieltjes function. -/
theorem broxScaleFunction_zero_env (σ : ℝ) :
    broxScaleFunction σ (fun _ ↦ 0) continuous_const = StieltjesFunction.id := by
  ext x
  change broxScaleFunction σ (fun _ ↦ 0) continuous_const x = x
  simp

/-- Stieltjes speed function $m(x) = \int_0^x (2/\sigma^2)\exp(-W(y)/\sigma^2)\,\mathrm{d}y$ of
the Brox diffusion with diffusivity $\sigma$ and continuous potential $W$. -/
noncomputable def broxSpeedFunction (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    StieltjesFunction ℝ :=
  stieltjesOfContinuousNonneg (broxSpeedDensity σ W) (continuous_broxSpeedDensity σ hW)
    (broxSpeedDensity_nonneg σ W)

/-- Definitional identity for `ProbabilityTheory.broxSpeedFunction`. -/
lemma broxSpeedFunction_def (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    broxSpeedFunction σ W hW =
      stieltjesOfContinuousNonneg (broxSpeedDensity σ W) (continuous_broxSpeedDensity σ hW)
        (broxSpeedDensity_nonneg σ W) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.broxSpeedFunction`. -/
@[simp] lemma broxSpeedFunction_apply (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) (x : ℝ) :
    broxSpeedFunction σ W hW x = ∫ y in (0 : ℝ)..x, 2 / σ ^ 2 * Real.exp (-(W y / σ ^ 2)) := by
  rw [broxSpeedFunction_def, stieltjesOfContinuousNonneg_apply]
  exact intervalIntegral.integral_congr fun y _ ↦ broxSpeedDensity_apply σ W y

/-- The Brox speed function vanishes at $0$. -/
theorem broxSpeedFunction_zero (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W) :
    broxSpeedFunction σ W hW 0 = 0 := by
  simp

/-- Continuity of the Brox speed function. -/
theorem continuous_broxSpeedFunction (σ : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (broxSpeedFunction σ W hW) :=
  continuous_stieltjesOfContinuousNonneg _ _ _

/-- Strict monotonicity of the Brox speed function when $\sigma \neq 0$. -/
theorem strictMono_broxSpeedFunction {σ : ℝ} (hσ : σ ≠ 0) {W : ℝ → ℝ} (hW : Continuous W) :
    StrictMono (broxSpeedFunction σ W hW) :=
  strictMono_stieltjesOfContinuousNonneg (broxSpeedDensity σ W) (continuous_broxSpeedDensity σ hW)
    (broxSpeedDensity_pos hσ W)

/-- The Stieltjes measure of the Brox speed function is Lebesgue measure with density
$x \mapsto (2/\sigma^2)\exp(-W(x)/\sigma^2)$. -/
theorem broxSpeedFunction_measure (σ : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    (broxSpeedFunction σ W hW).measure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (broxSpeedDensity σ W x)) :=
  stieltjesOfContinuousNonneg_measure_eq_withDensity _ _ _

/-- Under the zero potential and unit diffusivity $\sigma = 1$, the Brox speed function equals
$2 \cdot \mathrm{id}$. -/
theorem broxSpeedFunction_zero_env :
    broxSpeedFunction 1 (fun _ ↦ 0) continuous_const = (2 : ℝ≥0) • StieltjesFunction.id := by
  ext x
  change broxSpeedFunction 1 (fun _ ↦ 0) continuous_const x = (2 : ℝ) * x
  simp [mul_comm]

/-- Predicate characterizing a Brox diffusion path-law family $P$ with diffusivity $\sigma$ and
continuous potential $W$ as the Feller diffusion associated with the Brox scale and speed
functions. -/
def IsBroxDiffusion (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W)
    (P : ℝ → Measure C(ℝ≥0, ℝ)) : Prop :=
  IsFellerDiffusion (broxScaleFunction σ W hW) (broxSpeedFunction σ W hW) P

/-- Definitional identity for `ProbabilityTheory.IsBroxDiffusion`. -/
lemma isBroxDiffusion_def (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W)
    (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    IsBroxDiffusion σ W hW P ↔
      IsFellerDiffusion (broxScaleFunction σ W hW) (broxSpeedFunction σ W hW) P :=
  Iff.rfl

/-- Characterization of `ProbabilityTheory.IsBroxDiffusion` in terms of
`ProbabilityTheory.IsFellerDiffusion`. -/
@[simp] lemma isBroxDiffusion_iff (σ : ℝ) (W : ℝ → ℝ) (hW : Continuous W)
    (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    IsBroxDiffusion σ W hW P ↔
      IsFellerDiffusion (broxScaleFunction σ W hW) (broxSpeedFunction σ W hW) P :=
  Iff.rfl

/-- Base-case witness: under zero potential $W = 0$ and unit diffusivity $\sigma = 1$, the
translated standard Wiener path-law family is a Brox diffusion. -/
theorem isBroxDiffusion_zero_env_wienerPathLaw :
    IsBroxDiffusion 1 (fun _ ↦ 0) continuous_const wienerPathLaw := by
  rw [isBroxDiffusion_def, broxScaleFunction_zero_env, broxSpeedFunction_zero_env]
  exact isFellerDiffusion_wienerPathLaw

/-- Non-degeneracy witness: under zero potential and unit diffusivity, the degenerate constant
path-law family is not a Brox diffusion. -/
theorem not_isBroxDiffusion_zero_env_constPathLaw :
    ¬ IsBroxDiffusion 1 (fun _ ↦ 0) continuous_const (constPathLaw (S := ℝ)) := by
  rw [isBroxDiffusion_def, broxScaleFunction_zero_env, broxSpeedFunction_zero_env]
  exact not_isFellerDiffusion_constPathLaw

/-- Weighted Dirichlet energy functional
$\mathcal{E}_{\sigma, W}(f)
  = \sigma^2 \int_{\mathbb{R}} \exp(-W(x)/\sigma^2) (f'(x))^2\,\mathrm{d}x$
associated with the Brox diffusion. -/
noncomputable def broxDirichletEnergy (σ : ℝ) (W : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  σ ^ 2 * ∫ x : ℝ, Real.exp (-W x / σ ^ 2) * (deriv f x) ^ 2

/-- Unapplied definitional identity for `ProbabilityTheory.broxDirichletEnergy`. -/
lemma broxDirichletEnergy_def (σ : ℝ) (W : ℝ → ℝ) :
    broxDirichletEnergy σ W =
      fun f ↦ σ ^ 2 * ∫ x : ℝ, Real.exp (-W x / σ ^ 2) * (deriv f x) ^ 2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.broxDirichletEnergy`. -/
@[simp] lemma broxDirichletEnergy_apply (σ : ℝ) (W : ℝ → ℝ) (f : ℝ → ℝ) :
    broxDirichletEnergy σ W f =
      σ ^ 2 * ∫ x : ℝ, Real.exp (-(W x / σ ^ 2)) * (deriv f x) ^ 2 := by
  rw [broxDirichletEnergy]
  simp_rw [neg_div]

/-- The Brox Dirichlet energy is always nonnegative. -/
theorem broxDirichletEnergy_nonneg (σ : ℝ) (W : ℝ → ℝ) (f : ℝ → ℝ) :
    0 ≤ broxDirichletEnergy σ W f := by
  rw [broxDirichletEnergy_apply]
  exact mul_nonneg (sq_nonneg σ)
    (integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-- Every constant function has zero Brox Dirichlet energy. -/
theorem broxDirichletEnergy_const (σ : ℝ) (W : ℝ → ℝ) (c : ℝ) :
    broxDirichletEnergy σ W (fun _ ↦ c) = 0 := by
  simp

/-- Quadratic scaling of the Brox Dirichlet energy under scalar multiplication. -/
theorem broxDirichletEnergy_smul (σ : ℝ) (W f : ℝ → ℝ) (c : ℝ) :
    broxDirichletEnergy σ W (fun x ↦ c * f x) = c ^ 2 * broxDirichletEnergy σ W f := by
  rw [broxDirichletEnergy_apply, broxDirichletEnergy_apply]
  have hderiv : ∀ x, deriv (fun y ↦ c * f y) x = c * deriv f x := fun x ↦
    deriv_const_mul_field c
  simp_rw [hderiv, mul_pow, ← mul_assoc, mul_comm (Real.exp _) (c ^ 2), mul_assoc,
    integral_const_mul]
  ring

end BroxScaleSpeed

/-! ### Scaled one-dimensional heat kernel and heat semigroup -/

section BroxHeatKernel

/-- Scaled one-dimensional Gaussian heat kernel with diffusivity $\sigma$ and time $t$:
$$p_{\sigma, t}(x)
  = \frac{1}{\sqrt{2 \pi \sigma^2 t}} \exp\!\left(-\frac{x^2}{2 \sigma^2 t}\right).$$
-/
noncomputable def broxHeatKernel (σ t x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * t)) * Real.exp (-x ^ 2 / (2 * σ ^ 2 * t))

/-- Unapplied definitional identity for `ProbabilityTheory.broxHeatKernel`. -/
lemma broxHeatKernel_def (σ t : ℝ) :
    broxHeatKernel σ t =
      fun x ↦ (1 / Real.sqrt (2 * Real.pi * σ ^ 2 * t)) *
        Real.exp (-x ^ 2 / (2 * σ ^ 2 * t)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.broxHeatKernel`. -/
@[simp] lemma broxHeatKernel_apply (σ t x : ℝ) :
    broxHeatKernel σ t x =
      (Real.sqrt (2 * Real.pi * σ ^ 2 * t))⁻¹ * Real.exp (-(x ^ 2 / (2 * σ ^ 2 * t))) := by
  rw [broxHeatKernel, one_div, neg_div]

/-- Scaled one-dimensional Gaussian heat semigroup acting on $f : \mathbb{R} \to \mathbb{R}$ by
convolution with `ProbabilityTheory.broxHeatKernel`. -/
noncomputable def broxHeatSemigroup (σ t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, broxHeatKernel σ t (x - y) * f y

/-- Unapplied definitional identity for `ProbabilityTheory.broxHeatSemigroup`. -/
lemma broxHeatSemigroup_def (σ t : ℝ) (f : ℝ → ℝ) :
    broxHeatSemigroup σ t f = fun x ↦ ∫ y : ℝ, broxHeatKernel σ t (x - y) * f y := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.broxHeatSemigroup` as an integral against
`ProbabilityTheory.broxHeatKernel`. -/
@[simp] lemma broxHeatSemigroup_apply (σ t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    broxHeatSemigroup σ t f x = ∫ y : ℝ, broxHeatKernel σ t (x - y) * f y := by rfl

/-- Exact bridge identifying `ProbabilityTheory.broxHeatKernel` with `TauCeti.heatKernel` on
$\mathbb{R}$ at rescaled time $\sigma^2 t / 2$. -/
theorem broxHeatKernel_eq_tauCeti_heatKernel {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) (x : ℝ) :
    broxHeatKernel σ t x = TauCeti.heatKernel (σ ^ 2 * t / 2) x := by
  have hpos : 0 < 2 * Real.pi * σ ^ 2 * t := by
    positivity
  rw [broxHeatKernel_apply, TauCeti.heatKernel_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have h4pi : 4 * Real.pi * (σ ^ 2 * t / 2) = 2 * Real.pi * σ ^ 2 * t := by ring
  have h4t : 4 * (σ ^ 2 * t / 2) = 2 * σ ^ 2 * t := by ring
  have hnorm : ‖x‖ ^ 2 = x ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  rw [hfin, h4pi, h4t, hnorm]
  congr 1
  · rw [neg_div, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  · rw [neg_div]

/-- The scaled heat kernel is strictly positive for $\sigma \neq 0$ and $t > 0$. -/
theorem broxHeatKernel_pos {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) (x : ℝ) :
    0 < broxHeatKernel σ t x := by
  rw [broxHeatKernel_eq_tauCeti_heatKernel hσ ht]
  exact TauCeti.heatKernel_pos (by positivity) x

/-- The scaled heat kernel is nonnegative everywhere. -/
theorem broxHeatKernel_nonneg (σ t x : ℝ) : 0 ≤ broxHeatKernel σ t x := by
  rw [broxHeatKernel_apply]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

/-- The scaled heat kernel is an even function of the spatial variable. -/
theorem broxHeatKernel_neg (σ t x : ℝ) :
    broxHeatKernel σ t (-x) = broxHeatKernel σ t x := by
  simp

/-- Integrability of the scaled heat kernel for $\sigma \neq 0$ and $t > 0$. -/
theorem integrable_broxHeatKernel {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) :
    Integrable (broxHeatKernel σ t) := by
  have hEq : broxHeatKernel σ t = TauCeti.heatKernel (σ ^ 2 * t / 2) :=
    funext (broxHeatKernel_eq_tauCeti_heatKernel hσ ht)
  rw [hEq]
  exact TauCeti.integrable_heatKernel (by positivity)

/-- The scaled heat kernel integrates to $1$ over $\mathbb{R}$ for $\sigma \neq 0$ and $t > 0$. -/
theorem integral_broxHeatKernel {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) :
    ∫ x : ℝ, broxHeatKernel σ t x = 1 := by
  have hEq : broxHeatKernel σ t = TauCeti.heatKernel (σ ^ 2 * t / 2) :=
    funext (broxHeatKernel_eq_tauCeti_heatKernel hσ ht)
  rw [hEq]
  exact TauCeti.integral_heatKernel (by positivity)

/-- Smoothness of arbitrary order for the scaled heat kernel when $\sigma \neq 0$ and $t > 0$. -/
theorem contDiff_broxHeatKernel {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) {k : WithTop ℕ∞} :
    ContDiff ℝ k (broxHeatKernel σ t) := by
  have hEq : broxHeatKernel σ t = TauCeti.heatKernel (σ ^ 2 * t / 2) :=
    funext (broxHeatKernel_eq_tauCeti_heatKernel hσ ht)
  rw [hEq]
  exact TauCeti.contDiff_heatKernel (σ ^ 2 * t / 2)

/-- Chapman–Kolmogorov convolution identity for the scaled heat kernel. -/
theorem broxHeatKernel_convolution_broxHeatKernel {σ t s : ℝ} (hσ : σ ≠ 0) (ht : 0 < t)
    (hs : 0 < s) :
    broxHeatKernel σ t ⋆ broxHeatKernel σ s = broxHeatKernel σ (t + s) := by
  have h1 : broxHeatKernel σ t = TauCeti.heatKernel (σ ^ 2 * t / 2) :=
    funext (broxHeatKernel_eq_tauCeti_heatKernel hσ ht)
  have h2 : broxHeatKernel σ s = TauCeti.heatKernel (σ ^ 2 * s / 2) :=
    funext (broxHeatKernel_eq_tauCeti_heatKernel hσ hs)
  have h3 : broxHeatKernel σ (t + s) = TauCeti.heatKernel (σ ^ 2 * (t + s) / 2) :=
    funext (broxHeatKernel_eq_tauCeti_heatKernel hσ (add_pos ht hs))
  rw [h1, h2, h3, show σ ^ 2 * (t + s) / 2 = σ ^ 2 * t / 2 + σ ^ 2 * s / 2 by ring]
  exact TauCeti.heatKernel_convolution_heatKernel (by positivity) (by positivity)

/-- The scaled heat semigroup preserves constant functions for $\sigma \neq 0$ and $t > 0$. -/
theorem broxHeatSemigroup_const {σ t : ℝ} (hσ : σ ≠ 0) (ht : 0 < t) (c x : ℝ) :
    broxHeatSemigroup σ t (fun _ ↦ c) x = c := by
  rw [broxHeatSemigroup_apply, integral_mul_const,
    MeasureTheory.integral_sub_left_eq_self (broxHeatKernel σ t) volume x,
    integral_broxHeatKernel hσ ht, one_mul]

/-- The scaled heat semigroup preserves nonnegativity. -/
theorem broxHeatSemigroup_nonneg (σ t : ℝ) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ broxHeatSemigroup σ t f x := by
  rw [broxHeatSemigroup_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (broxHeatKernel_nonneg σ t (x - y)) (hf y)

/-- Scalar homogeneity of the scaled heat semigroup. -/
theorem broxHeatSemigroup_smul (σ t : ℝ) (f : ℝ → ℝ) (c x : ℝ) :
    broxHeatSemigroup σ t (fun y ↦ c * f y) x = c * broxHeatSemigroup σ t f x := by
  rw [broxHeatSemigroup_apply, broxHeatSemigroup_apply, ← integral_const_mul]
  congr 1
  ext y
  ring

end BroxHeatKernel

end

end ProbabilityTheory
