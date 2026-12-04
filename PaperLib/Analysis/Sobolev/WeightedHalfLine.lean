module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exponentially Weighted Spaces on the Half-Line

For a real weight exponent `θ : ℝ` and a normed space `E`, we define the exponentially weighted
supremum space $L^\infty_\theta(\mathbb{R}_+; E)$ and the exponentially weighted Sobolev space
$W^{s,\infty}_\theta(\mathbb{R}_+; E)$ on the closed half-line $[0, \infty)$.

A function `f : ℝ → E` belongs to $L^\infty_\theta(\mathbb{R}_+; E)$ (`MemExpWeightedLinfty θ f`)
if $\sup_{Y \ge 0} e^{\theta Y} \|f(Y)\| < \infty$, with associated seminorm
`expWeightedLinftyNorm θ f`. For an integer order `s : ℕ`, `f` belongs to
$W^{s,\infty}_\theta(\mathbb{R}_+; E)$ (`MemExpWeightedWkpInfty s θ f`) if `f` is `C^s` on
`[0, ∞)` and `iteratedDeriv k f` lies in $L^\infty_\theta(\mathbb{R}_+; E)$ for every `0 ≤ k ≤ s`,
with norm `expWeightedWkpInftyNorm s θ f`.

All results are proved under standard Lean axioms.

## Main declarations

* `ExpWeightedHalfLine.MemExpWeightedLinfty`, `ExpWeightedHalfLine.expWeightedLinftyNorm`:
  membership predicate and weighted supremum norm on `[0, ∞)`.
* `ExpWeightedHalfLine.expWeightedLinftyNorm_nonneg`,
  `ExpWeightedHalfLine.mul_norm_le_expWeightedLinftyNorm`,
  `ExpWeightedHalfLine.norm_le_exp_neg_mul_expWeightedLinftyNorm`,
  `ExpWeightedHalfLine.expWeightedLinftyNorm_le`: fundamental norm bounds.
* `ExpWeightedHalfLine.memExpWeightedLinfty_zero`, `ExpWeightedHalfLine.memExpWeightedLinfty_neg`,
  `ExpWeightedHalfLine.memExpWeightedLinfty_add`, `ExpWeightedHalfLine.memExpWeightedLinfty_sub`,
  `ExpWeightedHalfLine.memExpWeightedLinfty_smul`, `ExpWeightedHalfLine.memExpWeightedLinfty_mul`,
  `ExpWeightedHalfLine.memExpWeightedLinfty_mono`: vector-space, algebra, and monotonicity API.
* `ExpWeightedHalfLine.tendsto_zero_of_memExpWeightedLinfty`,
  `ExpWeightedHalfLine.memExpWeightedLinfty_exp_neg_real`,
  `ExpWeightedHalfLine.expWeightedLinftyNorm_exp_neg_real`,
  `ExpWeightedHalfLine.memExpWeightedLinfty_cexp_neg`,
  `ExpWeightedHalfLine.expWeightedLinftyNorm_cexp_neg`: decay at infinity and exponential
  witnesses.
* `ExpWeightedHalfLine.integrableOn_Ioi_of_memExpWeightedLinfty`,
  `ExpWeightedHalfLine.norm_integral_Ioi_le_of_memExpWeightedLinfty`,
  `ExpWeightedHalfLine.memExpWeightedLinfty_tailIntegral`,
  `ExpWeightedHalfLine.expWeightedLinftyNorm_tailIntegral_le`: improper tail-integral estimates
  and mapping property on $L^\infty_\theta(\mathbb{R}_+; E)$ for `θ > 0`.
* `ExpWeightedHalfLine.MemExpWeightedWkpInfty`, `ExpWeightedHalfLine.expWeightedWkpInftyNorm`:
  exponentially weighted Sobolev membership and norm on `[0, ∞)` with vector-space, monotonicity,
  and complex exponential witness lemmas.
-/

namespace ExpWeightedHalfLine

open MeasureTheory
open scoped Pointwise

public section

/-! ### Exponentially weighted $L^\infty_\theta(\mathbb{R}_+)$ space -/

/-- A function `f : ℝ → E` lies in the exponentially weighted space
$L^\infty_\theta(\mathbb{R}_+)$ if `Real.exp (θ * Y) * ‖f Y‖` is uniformly bounded for all
`Y ≥ 0`. -/
def MemExpWeightedLinfty {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 0 ≤ Y → Real.exp (θ * Y) * ‖f Y‖ ≤ C

theorem memExpWeightedLinfty_def {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) :
    MemExpWeightedLinfty θ f =
      (∃ C : ℝ, ∀ Y : ℝ, 0 ≤ Y → Real.exp (θ * Y) * ‖f Y‖ ≤ C) := by
  rfl

@[simp]
theorem memExpWeightedLinfty_iff {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) :
    MemExpWeightedLinfty θ f ↔
      ∃ C : ℝ, ∀ Y : ℝ, 0 ≤ Y → Real.exp (θ * Y) * ‖f Y‖ ≤ C :=
  Iff.rfl

/-- The exponentially weighted supremum norm
`sup_{Y ≥ 0} Real.exp (θ * Y) * ‖f Y‖` on the closed half-line `[0, ∞)`. -/
noncomputable def expWeightedLinftyNorm {E : Type*} [NormedAddCommGroup E]
    (θ : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun Y : ℝ ↦ Real.exp (θ * Y) * ‖f Y‖) '' Set.Ici (0 : ℝ))

theorem expWeightedLinftyNorm_def {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) :
    expWeightedLinftyNorm θ f =
      sSup ((fun Y : ℝ ↦ Real.exp (θ * Y) * ‖f Y‖) '' Set.Ici (0 : ℝ)) := by
  rfl

/-- Membership in $L^\infty_\theta(\mathbb{R}_+)$ implies that the image of `[0, ∞)` under
`Y ↦ exp (θ * Y) * ‖f Y‖` is bounded above. -/
theorem bddAbove_expWeight_image_of_mem {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) :
    BddAbove ((fun Y : ℝ ↦ Real.exp (θ * Y) * ‖f Y‖) '' Set.Ici (0 : ℝ)) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact hC Y hY

/-- The image of `[0, ∞)` under `Y ↦ exp (θ * Y) * ‖f Y‖` is nonempty. -/
theorem nonempty_expWeight_image {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) :
    ((fun Y : ℝ ↦ Real.exp (θ * Y) * ‖f Y‖) '' Set.Ici (0 : ℝ)).Nonempty :=
  ⟨Real.exp (θ * 0) * ‖f 0‖, 0, Set.self_mem_Ici, rfl⟩

/-- The exponentially weighted $L^\infty_\theta$ norm is always nonnegative. -/
theorem expWeightedLinftyNorm_nonneg {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) :
    0 ≤ expWeightedLinftyNorm θ f := by
  rw [expWeightedLinftyNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨Y, -, rfl⟩
  exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

/-- Pointwise weighted bound in terms of `expWeightedLinftyNorm`. -/
theorem mul_norm_le_expWeightedLinftyNorm {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) {Y : ℝ} (hY : 0 ≤ Y) :
    Real.exp (θ * Y) * ‖f Y‖ ≤ expWeightedLinftyNorm θ f := by
  rw [expWeightedLinftyNorm_def]
  exact le_csSup (bddAbove_expWeight_image_of_mem hf) ⟨Y, hY, rfl⟩

/-- Pointwise exponential decay bound for a function in $L^\infty_\theta(\mathbb{R}_+)$. -/
theorem norm_le_exp_neg_mul_expWeightedLinftyNorm {E : Type*} [NormedAddCommGroup E]
    {θ : ℝ} {f : ℝ → E} (hf : MemExpWeightedLinfty θ f) {Y : ℝ} (hY : 0 ≤ Y) :
    ‖f Y‖ ≤ Real.exp (-(θ * Y)) * expWeightedLinftyNorm θ f := by
  have h := mul_norm_le_expWeightedLinftyNorm hf hY
  have hpos : 0 < Real.exp (-(θ * Y)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left h hpos.le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul

/-- Upper bound for `expWeightedLinftyNorm` from a uniform weighted estimate on `[0, ∞)`. -/
theorem expWeightedLinftyNorm_le {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f : ℝ → E}
    {C : ℝ} (hC : ∀ Y : ℝ, 0 ≤ Y → Real.exp (θ * Y) * ‖f Y‖ ≤ C) :
    expWeightedLinftyNorm θ f ≤ C := by
  rw [expWeightedLinftyNorm_def]
  refine csSup_le (nonempty_expWeight_image θ f) ?_
  rintro _ ⟨Y, hY, rfl⟩
  exact hC Y hY

/-- The zero function belongs to $L^\infty_\theta(\mathbb{R}_+)$. -/
theorem memExpWeightedLinfty_zero {E : Type*} [NormedAddCommGroup E] (θ : ℝ) :
    MemExpWeightedLinfty θ (0 : ℝ → E) :=
  ⟨0, fun Y _ ↦ by simp⟩

@[simp]
theorem expWeightedLinftyNorm_zero {E : Type*} [NormedAddCommGroup E] (θ : ℝ) :
    expWeightedLinftyNorm θ (0 : ℝ → E) = 0 :=
  le_antisymm (expWeightedLinftyNorm_le fun _ _ ↦ by simp) (expWeightedLinftyNorm_nonneg θ 0)

/-- Negation preserves $L^\infty_\theta(\mathbb{R}_+)$. -/
theorem memExpWeightedLinfty_neg {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) : MemExpWeightedLinfty θ (-f) := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun Y hY ↦ by simpa using hC Y hY⟩

@[simp]
theorem expWeightedLinftyNorm_neg {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) :
    expWeightedLinftyNorm θ (-f) = expWeightedLinftyNorm θ f := by
  simp only [expWeightedLinftyNorm_def, Pi.neg_apply, norm_neg]

/-- Addition preserves $L^\infty_\theta(\mathbb{R}_+)$. -/
theorem memExpWeightedLinfty_add {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) (hg : MemExpWeightedLinfty θ g) :
    MemExpWeightedLinfty θ (f + g) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  refine ⟨Cf + Cg, fun Y hY ↦ ?_⟩
  calc
    Real.exp (θ * Y) * ‖(f + g) Y‖
        ≤ Real.exp (θ * Y) * (‖f Y‖ + ‖g Y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
    _ = Real.exp (θ * Y) * ‖f Y‖ + Real.exp (θ * Y) * ‖g Y‖ := mul_add _ _ _
    _ ≤ Cf + Cg := add_le_add (hCf Y hY) (hCg Y hY)

/-- Triangle inequality for `expWeightedLinftyNorm`. -/
theorem expWeightedLinftyNorm_add_le {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) (hg : MemExpWeightedLinfty θ g) :
    expWeightedLinftyNorm θ (f + g) ≤
      expWeightedLinftyNorm θ f + expWeightedLinftyNorm θ g := by
  refine expWeightedLinftyNorm_le fun Y hY ↦ ?_
  calc
    Real.exp (θ * Y) * ‖(f + g) Y‖
        ≤ Real.exp (θ * Y) * (‖f Y‖ + ‖g Y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
    _ = Real.exp (θ * Y) * ‖f Y‖ + Real.exp (θ * Y) * ‖g Y‖ := mul_add _ _ _
    _ ≤ expWeightedLinftyNorm θ f + expWeightedLinftyNorm θ g :=
      add_le_add (mul_norm_le_expWeightedLinftyNorm hf hY)
        (mul_norm_le_expWeightedLinftyNorm hg hY)

/-- Subtraction preserves $L^\infty_\theta(\mathbb{R}_+)$. -/
theorem memExpWeightedLinfty_sub {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) (hg : MemExpWeightedLinfty θ g) :
    MemExpWeightedLinfty θ (f - g) := by
  rw [sub_eq_add_neg]
  exact memExpWeightedLinfty_add hf (memExpWeightedLinfty_neg hg)

/-- Triangle inequality for subtraction in `expWeightedLinftyNorm`. -/
theorem expWeightedLinftyNorm_sub_le {E : Type*} [NormedAddCommGroup E] {θ : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) (hg : MemExpWeightedLinfty θ g) :
    expWeightedLinftyNorm θ (f - g) ≤
      expWeightedLinftyNorm θ f + expWeightedLinftyNorm θ g := by
  rw [sub_eq_add_neg]
  simpa [expWeightedLinftyNorm_neg] using
    expWeightedLinftyNorm_add_le hf (memExpWeightedLinfty_neg hg)

/-- Scalar multiplication preserves $L^\infty_\theta(\mathbb{R}_+)$. -/
theorem memExpWeightedLinfty_smul {𝕜 : Type*} {E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {θ : ℝ} (c : 𝕜) {f : ℝ → E}
    (hf : MemExpWeightedLinfty θ f) : MemExpWeightedLinfty θ (c • f) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨‖c‖ * C, fun Y hY ↦ ?_⟩
  have h : Real.exp (θ * Y) * ‖(c • f) Y‖ = ‖c‖ * (Real.exp (θ * Y) * ‖f Y‖) := by
    simp [norm_smul, mul_left_comm]
  rw [h]
  exact mul_le_mul_of_nonneg_left (hC Y hY) (norm_nonneg c)

/-- Homogeneity of `expWeightedLinftyNorm` under scalar multiplication. -/
theorem expWeightedLinftyNorm_smul {𝕜 : Type*} {E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (θ : ℝ) (c : 𝕜) (f : ℝ → E) :
    expWeightedLinftyNorm θ (c • f) = ‖c‖ * expWeightedLinftyNorm θ f := by
  rw [expWeightedLinftyNorm_def, expWeightedLinftyNorm_def]
  have hset :
      (fun Y : ℝ ↦ Real.exp (θ * Y) * ‖(c • f) Y‖) '' Set.Ici (0 : ℝ) =
        ‖c‖ • ((fun Y : ℝ ↦ Real.exp (θ * Y) * ‖f Y‖) '' Set.Ici (0 : ℝ)) := by
    ext x
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, Pi.smul_apply, norm_smul]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Real.exp (θ * Y) * ‖f Y‖, ⟨Y, hY, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
      exact ⟨Y, hY, by ring⟩
  rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

/-- Monotonicity of $L^\infty_\theta(\mathbb{R}_+)$ in the weight exponent `θ`. -/
theorem memExpWeightedLinfty_mono {E : Type*} [NormedAddCommGroup E] {θ₁ θ₂ : ℝ} {f : ℝ → E}
    (hθ : θ₁ ≤ θ₂) (hf : MemExpWeightedLinfty θ₂ f) : MemExpWeightedLinfty θ₁ f := by
  rcases hf with ⟨C, hC⟩
  refine ⟨C, fun Y hY ↦ ?_⟩
  have hexp : Real.exp (θ₁ * Y) ≤ Real.exp (θ₂ * Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ hY)
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans (hC Y hY)

/-- Monotonicity of `expWeightedLinftyNorm` in the weight exponent `θ`. -/
theorem expWeightedLinftyNorm_mono {E : Type*} [NormedAddCommGroup E] {θ₁ θ₂ : ℝ} {f : ℝ → E}
    (hθ : θ₁ ≤ θ₂) (hf : MemExpWeightedLinfty θ₂ f) :
    expWeightedLinftyNorm θ₁ f ≤ expWeightedLinftyNorm θ₂ f := by
  refine expWeightedLinftyNorm_le fun Y hY ↦ ?_
  have hexp : Real.exp (θ₁ * Y) ≤ Real.exp (θ₂ * Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ hY)
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans
    (mul_norm_le_expWeightedLinftyNorm hf hY)

/-- Pointwise multiplication maps $L^\infty_{\theta_1} \times L^\infty_{\theta_2}$ into
$L^\infty_{\theta_1 + \theta_2}$ for any normed ring `R`. -/
theorem memExpWeightedLinfty_mul {R : Type*} [NormedRing R] {θ₁ θ₂ : ℝ} {f g : ℝ → R}
    (hf : MemExpWeightedLinfty θ₁ f) (hg : MemExpWeightedLinfty θ₂ g) :
    MemExpWeightedLinfty (θ₁ + θ₂) (fun Y ↦ f Y * g Y) := by
  refine ⟨expWeightedLinftyNorm θ₁ f * expWeightedLinftyNorm θ₂ g, fun Y hY ↦ ?_⟩
  have h1 := mul_norm_le_expWeightedLinftyNorm hf hY
  have h2 := mul_norm_le_expWeightedLinftyNorm hg hY
  calc
    Real.exp ((θ₁ + θ₂) * Y) * ‖f Y * g Y‖
        ≤ Real.exp ((θ₁ + θ₂) * Y) * (‖f Y‖ * ‖g Y‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Real.exp_nonneg _)
    _ = (Real.exp (θ₁ * Y) * ‖f Y‖) * (Real.exp (θ₂ * Y) * ‖g Y‖) := by
      rw [add_mul, Real.exp_add]; ring
    _ ≤ expWeightedLinftyNorm θ₁ f * expWeightedLinftyNorm θ₂ g :=
      mul_le_mul h1 h2 (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (expWeightedLinftyNorm_nonneg θ₁ f)

/-- Submultiplicativity of `expWeightedLinftyNorm` across weights in a normed ring `R`. -/
theorem expWeightedLinftyNorm_mul_le {R : Type*} [NormedRing R] {θ₁ θ₂ : ℝ} {f g : ℝ → R}
    (hf : MemExpWeightedLinfty θ₁ f) (hg : MemExpWeightedLinfty θ₂ g) :
    expWeightedLinftyNorm (θ₁ + θ₂) (fun Y ↦ f Y * g Y) ≤
      expWeightedLinftyNorm θ₁ f * expWeightedLinftyNorm θ₂ g := by
  refine expWeightedLinftyNorm_le fun Y hY ↦ ?_
  have h1 := mul_norm_le_expWeightedLinftyNorm hf hY
  have h2 := mul_norm_le_expWeightedLinftyNorm hg hY
  calc
    Real.exp ((θ₁ + θ₂) * Y) * ‖f Y * g Y‖
        ≤ Real.exp ((θ₁ + θ₂) * Y) * (‖f Y‖ * ‖g Y‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Real.exp_nonneg _)
    _ = (Real.exp (θ₁ * Y) * ‖f Y‖) * (Real.exp (θ₂ * Y) * ‖g Y‖) := by
      rw [add_mul, Real.exp_add]; ring
    _ ≤ expWeightedLinftyNorm θ₁ f * expWeightedLinftyNorm θ₂ g :=
      mul_le_mul h1 h2 (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        (expWeightedLinftyNorm_nonneg θ₁ f)

/-- Every function in $L^\infty_\theta(\mathbb{R}_+)$ with `θ > 0` decays to `0` at `+∞`. -/
theorem tendsto_zero_of_memExpWeightedLinfty {E : Type*} [NormedAddCommGroup E] {θ : ℝ}
    {f : ℝ → E} (hθ : 0 < θ) (hf : MemExpWeightedLinfty θ f) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun Y : ℝ ↦ -(θ * Y)) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun Y : ℝ ↦ θ * Y) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hθ Filter.tendsto_id
    exact Filter.tendsto_neg_atTop_atBot.comp h1
  have hexp :
      Filter.Tendsto (fun Y : ℝ ↦ Real.exp (-(θ * Y)) * expWeightedLinftyNorm θ f)
        Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hmul).mul_const (expWeightedLinftyNorm θ f)
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with Y hY
  exact norm_le_exp_neg_mul_expWeightedLinftyNorm hf hY

/-- Real decaying exponentials `Y ↦ exp (-a * Y)` lie in $L^\infty_\theta(\mathbb{R}_+)$
whenever `θ ≤ a`. -/
theorem memExpWeightedLinfty_exp_neg_real {θ a : ℝ} (h : θ ≤ a) :
    MemExpWeightedLinfty θ (fun Y : ℝ ↦ Real.exp (-a * Y)) := by
  refine ⟨1, fun Y hY ↦ ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  have hle : θ * Y + -a * Y ≤ 0 := by nlinarith
  exact Real.exp_le_one_iff.mpr hle

/-- The $L^\infty_\theta(\mathbb{R}_+)$ norm of `Y ↦ exp (-a * Y)` equals `1` when `θ ≤ a`. -/
theorem expWeightedLinftyNorm_exp_neg_real {θ a : ℝ} (h : θ ≤ a) :
    expWeightedLinftyNorm θ (fun Y : ℝ ↦ Real.exp (-a * Y)) = 1 := by
  apply le_antisymm
  · refine expWeightedLinftyNorm_le fun Y hY ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h0 := mul_norm_le_expWeightedLinftyNorm (memExpWeightedLinfty_exp_neg_real h)
      (le_refl (0 : ℝ))
    simpa using h0

/-- Complex decaying exponentials `Y ↦ Complex.exp (-α * Y)` lie in
$L^\infty_\theta(\mathbb{R}_+; \mathbb{C})$ whenever `θ ≤ α.re`. -/
theorem memExpWeightedLinfty_cexp_neg {θ : ℝ} {α : ℂ} (h : θ ≤ α.re) :
    MemExpWeightedLinfty θ (fun Y : ℝ ↦ Complex.exp (-α * (Y : ℂ))) := by
  refine ⟨1, fun Y hY ↦ ?_⟩
  rw [Complex.norm_exp]
  have hre : (-α * (Y : ℂ)).re = -α.re * Y := by simp
  rw [hre, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- The $L^\infty_\theta(\mathbb{R}_+; \mathbb{C})$ norm of `Y ↦ Complex.exp (-α * Y)`
equals `1` whenever `θ ≤ α.re`. -/
theorem expWeightedLinftyNorm_cexp_neg {θ : ℝ} {α : ℂ} (h : θ ≤ α.re) :
    expWeightedLinftyNorm θ (fun Y : ℝ ↦ Complex.exp (-α * (Y : ℂ))) = 1 := by
  apply le_antisymm
  · refine expWeightedLinftyNorm_le fun Y hY ↦ ?_
    rw [Complex.norm_exp]
    have hre : (-α * (Y : ℂ)).re = -α.re * Y := by simp
    rw [hre, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h0 := mul_norm_le_expWeightedLinftyNorm (memExpWeightedLinfty_cexp_neg h)
      (le_refl (0 : ℝ))
    simpa using h0

/-! ### Tail integrals on `(Y, ∞)` -/

/-- Any measurable function in $L^\infty_\theta(\mathbb{R}_+; E)$ with `θ > 0` is Bochner
integrable on `(Y, ∞)` for every `Y ≥ 0`. -/
theorem integrableOn_Ioi_of_memExpWeightedLinfty {E : Type*} [NormedAddCommGroup E]
    {θ Y : ℝ} {f : ℝ → E} (hθ : 0 < θ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi Y)))
    (hf : MemExpWeightedLinfty θ f) (hY : 0 ≤ Y) :
    IntegrableOn f (Set.Ioi Y) volume := by
  have hdom :
      IntegrableOn (fun Z : ℝ ↦ Real.exp (-θ * Z) * expWeightedLinftyNorm θ f)
        (Set.Ioi Y) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) Y).mul_const (expWeightedLinftyNorm θ f)
  refine hdom.mono' hf_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z hZ
  have hZ0 : 0 ≤ Z := hY.trans (le_of_lt hZ)
  simpa [neg_mul] using norm_le_exp_neg_mul_expWeightedLinftyNorm hf hZ0

/-- Norm bound for the improper tail integral `∫ Z in Set.Ioi Y, f Z` when `θ > 0` and `Y ≥ 0`. -/
theorem norm_integral_Ioi_le_of_memExpWeightedLinfty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ Y : ℝ} {f : ℝ → E} (hθ : 0 < θ)
    (hf : MemExpWeightedLinfty θ f) (hY : 0 ≤ Y) :
    ‖∫ Z in Set.Ioi Y, f Z‖ ≤
      Real.exp (-(θ * Y)) / θ * expWeightedLinftyNorm θ f := by
  by_cases hint : IntegrableOn f (Set.Ioi Y) volume
  · have hdom :
        IntegrableOn (fun Z : ℝ ↦ Real.exp (-θ * Z) * expWeightedLinftyNorm θ f)
          (Set.Ioi Y) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) Y).mul_const (expWeightedLinftyNorm θ f)
    have hle :
        (∫ Z in Set.Ioi Y, ‖f Z‖) ≤
          ∫ Z in Set.Ioi Y, Real.exp (-θ * Z) * expWeightedLinftyNorm θ f := by
      refine integral_mono_ae hint.norm hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with Z hZ
      have hZ0 : 0 ≤ Z := hY.trans (le_of_lt hZ)
      simpa [neg_mul] using norm_le_exp_neg_mul_expWeightedLinftyNorm hf hZ0
    have heval :
        (∫ Z in Set.Ioi Y, Real.exp (-θ * Z) * expWeightedLinftyNorm θ f) =
          Real.exp (-(θ * Y)) / θ * expWeightedLinftyNorm θ f := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) Y, neg_mul]
      ring
    exact (norm_integral_le_integral_norm _).trans (hle.trans_eq heval)
  · rw [integral_undef hint, norm_zero]
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hθ.le) (expWeightedLinftyNorm_nonneg θ f)

/-- The tail-integral operator `Y ↦ ∫ Z in Set.Ioi Y, f Z` maps $L^\infty_\theta(\mathbb{R}_+; E)$
into itself for `θ > 0`. -/
theorem memExpWeightedLinfty_tailIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {f : ℝ → E} (hθ : 0 < θ) (hf : MemExpWeightedLinfty θ f) :
    MemExpWeightedLinfty θ (fun Y : ℝ ↦ ∫ Z in Set.Ioi Y, f Z) := by
  refine ⟨expWeightedLinftyNorm θ f / θ, fun Y hY ↦ ?_⟩
  have h := norm_integral_Ioi_le_of_memExpWeightedLinfty hθ hf hY
  calc
    Real.exp (θ * Y) * ‖∫ Z in Set.Ioi Y, f Z‖
        ≤ Real.exp (θ * Y) * (Real.exp (-(θ * Y)) / θ * expWeightedLinftyNorm θ f) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = (Real.exp (θ * Y) * Real.exp (-(θ * Y))) * (expWeightedLinftyNorm θ f / θ) := by ring
    _ = expWeightedLinftyNorm θ f / θ := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Operator-norm bound `‖Y ↦ ∫_{Z > Y} f(Z) dZ‖_{L^\infty_\theta} ≤ θ⁻¹ ‖f‖_{L^\infty_\theta}`
for `θ > 0`. -/
theorem expWeightedLinftyNorm_tailIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {f : ℝ → E} (hθ : 0 < θ) (hf : MemExpWeightedLinfty θ f) :
    expWeightedLinftyNorm θ (fun Y : ℝ ↦ ∫ Z in Set.Ioi Y, f Z) ≤
      expWeightedLinftyNorm θ f / θ := by
  refine expWeightedLinftyNorm_le fun Y hY ↦ ?_
  have h := norm_integral_Ioi_le_of_memExpWeightedLinfty hθ hf hY
  calc
    Real.exp (θ * Y) * ‖∫ Z in Set.Ioi Y, f Z‖
        ≤ Real.exp (θ * Y) * (Real.exp (-(θ * Y)) / θ * expWeightedLinftyNorm θ f) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = (Real.exp (θ * Y) * Real.exp (-(θ * Y))) * (expWeightedLinftyNorm θ f / θ) := by ring
    _ = expWeightedLinftyNorm θ f / θ := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ### Exponentially weighted Sobolev space $W^{s,\infty}_\theta(\mathbb{R}_+)$ -/

/-- A function `f : ℝ → E` lies in the exponentially weighted Sobolev space
$W^{s,\infty}_\theta(\mathbb{R}_+; E)$ if it is `C^s` on `[0, ∞)` and all derivatives of order
`k ≤ s` belong to $L^\infty_\theta(\mathbb{R}_+; E)$. -/
def MemExpWeightedWkpInfty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) (f : ℝ → E) : Prop :=
  (∀ k : ℕ, k ≤ s → MemExpWeightedLinfty θ (iteratedDeriv k f)) ∧
    ContDiffOn ℝ s f (Set.Ici (0 : ℝ))

theorem memExpWeightedWkpInfty_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) (f : ℝ → E) :
    MemExpWeightedWkpInfty s θ f =
      ((∀ k : ℕ, k ≤ s → MemExpWeightedLinfty θ (iteratedDeriv k f)) ∧
        ContDiffOn ℝ s f (Set.Ici (0 : ℝ))) := by
  rfl

@[simp]
theorem memExpWeightedWkpInfty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) (f : ℝ → E) :
    MemExpWeightedWkpInfty s θ f ↔
      (∀ k : ℕ, k ≤ s → MemExpWeightedLinfty θ (iteratedDeriv k f)) ∧
        ContDiffOn ℝ s f (Set.Ici (0 : ℝ)) :=
  Iff.rfl

/-- The exponentially weighted Sobolev norm
`∑_{k = 0}^{s} ‖iteratedDeriv k f‖_{L^\infty_\theta}` on `[0, ∞)`. -/
noncomputable def expWeightedWkpInftyNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) (f : ℝ → E) : ℝ :=
  ∑ k ∈ Finset.range (s + 1), expWeightedLinftyNorm θ (iteratedDeriv k f)

theorem expWeightedWkpInftyNorm_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) (f : ℝ → E) :
    expWeightedWkpInftyNorm s θ f =
      ∑ k ∈ Finset.range (s + 1), expWeightedLinftyNorm θ (iteratedDeriv k f) := by
  rfl

/-- The exponentially weighted Sobolev norm is nonnegative. -/
theorem expWeightedWkpInftyNorm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) (f : ℝ → E) : 0 ≤ expWeightedWkpInftyNorm s θ f := by
  rw [expWeightedWkpInftyNorm_def]
  exact Finset.sum_nonneg fun k _ ↦ expWeightedLinftyNorm_nonneg θ (iteratedDeriv k f)

/-- Each derivative norm of order `k ≤ s` is bounded by `expWeightedWkpInftyNorm s θ f`. -/
theorem expWeightedLinftyNorm_iteratedDeriv_le_wkpNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s k : ℕ} (hk : k ≤ s) (θ : ℝ) (f : ℝ → E) :
    expWeightedLinftyNorm θ (iteratedDeriv k f) ≤ expWeightedWkpInftyNorm s θ f := by
  rw [expWeightedWkpInftyNorm_def]
  exact Finset.single_le_sum (f := fun j ↦ expWeightedLinftyNorm θ (iteratedDeriv j f))
    (fun j _ ↦ expWeightedLinftyNorm_nonneg θ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The zero function belongs to $W^{s,\infty}_\theta(\mathbb{R}_+; E)$. -/
theorem memExpWeightedWkpInfty_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) : MemExpWeightedWkpInfty s θ (0 : ℝ → E) := by
  refine ⟨fun k _ ↦ ?_, contDiffOn_const⟩
  have h0 : iteratedDeriv k (0 : ℝ → E) = 0 := by
    ext x
    exact iteratedDeriv_const_zero
  rw [h0]
  exact memExpWeightedLinfty_zero θ

@[simp]
theorem expWeightedWkpInftyNorm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (θ : ℝ) : expWeightedWkpInftyNorm s θ (0 : ℝ → E) = 0 := by
  rw [expWeightedWkpInftyNorm_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h0 : iteratedDeriv k (0 : ℝ → E) = 0 := by
    ext x
    exact iteratedDeriv_const_zero
  rw [h0, expWeightedLinftyNorm_zero]

private theorem iteratedDeriv_eq_iteratedDerivWithin_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s k : ℕ} {h : ℝ → E} (hh : ContDiffOn ℝ s h (Set.Ici (0 : ℝ)))
    (hk : k ≤ s) {Y : ℝ} (hY : 0 < Y) :
    iteratedDeriv k h Y = iteratedDerivWithin k h (Set.Ici (0 : ℝ)) Y := by
  have hmem : Set.Ici (0 : ℝ) ∈ nhds Y := Ici_mem_nhds hY
  have hcd : ContDiffAt ℝ k h Y :=
    (hh.contDiffAt hmem).of_le (by exact_mod_cast hk)
  exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (0 : ℝ)) hcd hY.le).symm

private theorem iteratedDeriv_zero_eq_zero_or_within {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} {h : ℝ → E} (hh : ContDiffOn ℝ s h (Set.Ici (0 : ℝ))) :
    ∀ k : ℕ, k ≤ s →
      iteratedDeriv k h 0 = 0 ∨
        iteratedDeriv k h 0 = iteratedDerivWithin k h (Set.Ici (0 : ℝ)) 0 := by
  intro k hk
  cases k with
  | zero =>
    right
    simp [iteratedDeriv_zero, iteratedDerivWithin_zero]
  | succ m =>
    rw [iteratedDeriv_succ]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv m h) 0
    · right
      have hm : m ≤ s := Nat.le_of_succ_le hk
      have hcont : ContinuousOn (iteratedDerivWithin m h (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) :=
        hh.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) (uniqueDiffOn_Ici (0 : ℝ))
      have hlim1 :
          Filter.Tendsto (iteratedDeriv m h) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (iteratedDeriv m h 0)) :=
        hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 :
          Filter.Tendsto (iteratedDerivWithin m h (Set.Ici (0 : ℝ))) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (iteratedDerivWithin m h (Set.Ici (0 : ℝ)) 0)) :=
        (hcont 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have heq_on_Ioi :
          Set.EqOn (iteratedDeriv m h) (iteratedDerivWithin m h (Set.Ici (0 : ℝ))) (Set.Ioi 0) :=
        fun Y hY ↦ iteratedDeriv_eq_iteratedDerivWithin_of_pos hh hm hY
      have hlim1' :
          Filter.Tendsto (iteratedDerivWithin m h (Set.Ici (0 : ℝ))) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (iteratedDeriv m h 0)) :=
        hlim1.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Ioi 0, self_mem_nhdsWithin, heq_on_Ioi⟩)
      have h0eq : iteratedDeriv m h 0 = iteratedDerivWithin m h (Set.Ici (0 : ℝ)) 0 :=
        tendsto_nhds_unique hlim1' hlim2
      have heq_on_Ici :
          Set.EqOn (iteratedDeriv m h) (iteratedDerivWithin m h (Set.Ici (0 : ℝ)))
            (Set.Ici 0) := by
        intro Y hY
        rcases eq_or_lt_of_le hY with rfl | hpos
        · exact h0eq
        · exact heq_on_Ioi hpos
      have hdwithin :
          deriv (iteratedDeriv m h) 0 =
            derivWithin (iteratedDeriv m h) (Set.Ici (0 : ℝ)) 0 :=
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici)).symm
      rw [hdwithin, derivWithin_congr heq_on_Ici h0eq, iteratedDerivWithin_succ]
    · left
      exact deriv_zero_of_not_differentiableAt hd

private theorem weighted_iteratedDeriv_add_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s k : ℕ} {θ : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedWkpInfty s θ f) (hg : MemExpWeightedWkpInfty s θ g) (hk : k ≤ s)
    {Y : ℝ} (hY : 0 ≤ Y) :
    Real.exp (θ * Y) * ‖iteratedDeriv k (f + g) Y‖ ≤
      expWeightedLinftyNorm θ (iteratedDeriv k f) +
        expWeightedLinftyNorm θ (iteratedDeriv k g) := by
  have hadd_bound_pos :
      ∀ Z : ℝ, 0 < Z →
        Real.exp (θ * Z) * ‖iteratedDeriv k (f + g) Z‖ ≤
          expWeightedLinftyNorm θ (iteratedDeriv k f) +
            expWeightedLinftyNorm θ (iteratedDeriv k g) := by
    intro Z hZ
    have hmem : Set.Ici (0 : ℝ) ∈ nhds Z := Ici_mem_nhds hZ
    have hcdf : ContDiffAt ℝ k f Z := (hf.2.contDiffAt hmem).of_le (by exact_mod_cast hk)
    have hcdg : ContDiffAt ℝ k g Z := (hg.2.contDiffAt hmem).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_add hcdf hcdg]
    calc
      Real.exp (θ * Z) * ‖iteratedDeriv k f Z + iteratedDeriv k g Z‖
          ≤ Real.exp (θ * Z) * (‖iteratedDeriv k f Z‖ + ‖iteratedDeriv k g Z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
      _ = Real.exp (θ * Z) * ‖iteratedDeriv k f Z‖ +
            Real.exp (θ * Z) * ‖iteratedDeriv k g Z‖ := mul_add _ _ _
      _ ≤ expWeightedLinftyNorm θ (iteratedDeriv k f) +
            expWeightedLinftyNorm θ (iteratedDeriv k g) :=
        add_le_add (mul_norm_le_expWeightedLinftyNorm (hf.1 k hk) hZ.le)
          (mul_norm_le_expWeightedLinftyNorm (hg.1 k hk) hZ.le)
  rcases eq_or_lt_of_le hY with rfl | hpos
  · have hfg_cd : ContDiffOn ℝ s (f + g) (Set.Ici (0 : ℝ)) := hf.2.add hg.2
    rcases iteratedDeriv_zero_eq_zero_or_within hfg_cd k hk with hzero | hwithin
    · rw [hzero, norm_zero, mul_zero]
      exact add_nonneg (expWeightedLinftyNorm_nonneg θ _) (expWeightedLinftyNorm_nonneg θ _)
    · rw [hwithin]
      have hcont_within :
          ContinuousOn (iteratedDerivWithin k (f + g) (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) :=
        hfg_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Ici (0 : ℝ))
      have hcont_prod :
          ContinuousOn
            (fun Z : ℝ ↦ Real.exp (θ * Z) * ‖iteratedDerivWithin k (f + g) (Set.Ici (0 : ℝ)) Z‖)
            (Set.Ici (0 : ℝ)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hcont_within.norm
      have hlim :
          Filter.Tendsto
            (fun Z : ℝ ↦ Real.exp (θ * Z) * ‖iteratedDerivWithin k (f + g) (Set.Ici (0 : ℝ)) Z‖)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (Real.exp (θ * 0) * ‖iteratedDerivWithin k (f + g) (Set.Ici (0 : ℝ)) 0‖)) :=
        (hcont_prod 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with Z hZ
      rw [← iteratedDeriv_eq_iteratedDerivWithin_of_pos hfg_cd hk hZ]
      exact hadd_bound_pos Z hZ
  · exact hadd_bound_pos Y hpos

/-- Addition preserves $W^{s,\infty}_\theta(\mathbb{R}_+; E)$. -/
theorem memExpWeightedWkpInfty_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {θ : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedWkpInfty s θ f) (hg : MemExpWeightedWkpInfty s θ g) :
    MemExpWeightedWkpInfty s θ (f + g) := by
  refine ⟨fun k hk ↦ ?_, hf.2.add hg.2⟩
  exact ⟨expWeightedLinftyNorm θ (iteratedDeriv k f) +
    expWeightedLinftyNorm θ (iteratedDeriv k g),
    fun Y hY ↦ weighted_iteratedDeriv_add_bound hf hg hk hY⟩

/-- Triangle inequality for `expWeightedWkpInftyNorm`. -/
theorem expWeightedWkpInftyNorm_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {θ : ℝ} {f g : ℝ → E}
    (hf : MemExpWeightedWkpInfty s θ f) (hg : MemExpWeightedWkpInfty s θ g) :
    expWeightedWkpInftyNorm s θ (f + g) ≤
      expWeightedWkpInftyNorm s θ f + expWeightedWkpInftyNorm s θ g := by
  rw [expWeightedWkpInftyNorm_def, expWeightedWkpInftyNorm_def, expWeightedWkpInftyNorm_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hks : k ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact expWeightedLinftyNorm_le fun Y hY ↦ weighted_iteratedDeriv_add_bound hf hg hks hY

/-- Monotonicity of $W^{s,\infty}_\theta(\mathbb{R}_+; E)$ in the weight exponent `θ`. -/
theorem memExpWeightedWkpInfty_mono_theta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {θ₁ θ₂ : ℝ} {f : ℝ → E} (hθ : θ₁ ≤ θ₂)
    (hf : MemExpWeightedWkpInfty s θ₂ f) : MemExpWeightedWkpInfty s θ₁ f :=
  ⟨fun k hk ↦ memExpWeightedLinfty_mono hθ (hf.1 k hk), hf.2⟩

/-- Monotonicity of $W^{s,\infty}_\theta(\mathbb{R}_+; E)$ in the Sobolev order `s`. -/
theorem memExpWeightedWkpInfty_mono_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s₁ s₂ : ℕ} {θ : ℝ} {f : ℝ → E} (hs : s₁ ≤ s₂)
    (hf : MemExpWeightedWkpInfty s₂ θ f) : MemExpWeightedWkpInfty s₁ θ f :=
  ⟨fun k hk ↦ hf.1 k (hk.trans hs), hf.2.of_le (by exact_mod_cast hs)⟩

private theorem iteratedDeriv_cexp_neg (α : ℂ) :
    ∀ k : ℕ,
      iteratedDeriv k (fun Y : ℝ ↦ Complex.exp (-α * (Y : ℂ))) =
        fun Y : ℝ ↦ (-α) ^ k * Complex.exp (-α * (Y : ℂ))
  | 0 => by
    ext Y
    simp [iteratedDeriv_zero]
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_cexp_neg α k]
    ext Y
    have hinner : HasDerivAt (fun t : ℝ ↦ -α * (t : ℂ)) (-α) Y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := Y)).const_mul (-α)
    have hexp :
        HasDerivAt (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ)))
          (Complex.exp (-α * (Y : ℂ)) * (-α)) Y :=
      hinner.cexp
    have hprod :
        HasDerivAt (fun t : ℝ ↦ (-α) ^ k * Complex.exp (-α * (t : ℂ)))
          ((-α) ^ k * (Complex.exp (-α * (Y : ℂ)) * (-α))) Y :=
      hexp.const_mul ((-α) ^ k)
    rw [hprod.deriv, pow_succ]
    ring

/-- Complex decaying exponentials `Y ↦ Complex.exp (-α * Y)` belong to
$W^{s,\infty}_\theta(\mathbb{R}_+; \mathbb{C})$ for every order `s : ℕ` whenever `θ ≤ α.re`. -/
theorem memExpWeightedWkpInfty_cexp_neg {s : ℕ} {θ : ℝ} {α : ℂ} (h : θ ≤ α.re) :
    MemExpWeightedWkpInfty s θ (fun Y : ℝ ↦ Complex.exp (-α * (Y : ℂ))) := by
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · rw [iteratedDeriv_cexp_neg α k]
    have hsmul :
        (fun Y : ℝ ↦ (-α) ^ k * Complex.exp (-α * (Y : ℂ))) =
          ((-α) ^ k) • (fun Y : ℝ ↦ Complex.exp (-α * (Y : ℂ))) := by
      ext Y
      simp [smul_eq_mul]
    rw [hsmul]
    exact memExpWeightedLinfty_smul ((-α) ^ k) (memExpWeightedLinfty_cexp_neg h)
  · have hlin : ContDiff ℝ s (fun Y : ℝ ↦ -α * (Y : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact (Complex.contDiff_exp.comp hlin).contDiffOn

end

end ExpWeightedHalfLine
