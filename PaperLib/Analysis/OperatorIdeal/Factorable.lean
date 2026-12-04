module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.Analysis.OperatorIdeal.Carrier
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

/-!
# Pietsch Banach Operator Ideals and $p$-Factorable Operators

Develops Pietsch's axiomatic framework of Banach operator ideals over $\mathbb{R}$ or $\mathbb{C}$
and the operator ideal of $p$-factorable operators ($\Gamma_p$, Pietsch §19.4), together with
canonical probability-measure $L^\infty \to L^q \to L^p$ inclusions and the
Kwapień–Lindenstrauss–Pełczyński quadratic domination characterization of $2$-factorable operators.

## Main declarations

- `NormedSpace.BanachOperatorIdeal`: Pietsch's Banach operator ideal with extended ideal gauge,
  rank-one cross-norm identity, two-sided ideal bound, and componentwise completeness, plus
  `gauge`, `Component`, `ofLowerSemicontinuous`, `absolutelySumming`, and `factorableTwo`.
- `MeasureTheory.Lp.lpToLp`, `MeasureTheory.Lp.inftyToLp`: canonical contractive inclusions
  $L^\infty(\mu) \to L^q(\mu) \to L^p(\mu)$ on probability spaces.
- `ContinuousLinearMap.factorableENorm`: extended $p$-factorable gauge $\gamma_p(T)$, Hilbert
  factorization bound `factorableENorm_two_le_of_hilbert`, Kwapień's quadratic domination theorem
  `factorableENorm_two_le_ofReal_iff_quadratic`, subadditivity `factorableENorm_two_add_le`, and
  lower semicontinuity `lowerSemicontinuous_factorableENorm_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

universe u v w

/-! ### 1. Pietsch's Banach Operator Ideals -/

namespace NormedSpace

/-- Pietsch's Banach operator ideal over a scalar field `𝕜` (`ℝ` or `ℂ`): an assignment of an
extended gauge `enorm : (E →L[𝕜] F) → ℝ≥0∞` across all pairs of Banach spaces in `Type v` that is
subadditive, absolutely homogeneous, dominates the operator norm, normalizes rank-one operators,
satisfies the two-sided ideal inequality, and yields complete normed components. -/
structure BanachOperatorIdeal (𝕜 : Type u) [RCLike 𝕜] : Type (max u (v + 1)) where
  /-- Extended ideal gauge `‖T‖_𝒜 ∈ [0, ∞]` on bounded linear operators between Banach spaces. -/
  enorm : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F], (E →L[𝕜] F) → ℝ≥0∞
  /-- Subadditivity of the extended ideal gauge. -/
  eNorm_add_le : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (S T : E →L[𝕜] F),
    enorm (S + T) ≤ enorm S + enorm T
  /-- Absolute homogeneity under scalar multiplication. -/
  eNorm_smul : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (c : 𝕜) (T : E →L[𝕜] F),
    enorm (c • T) = ‖c‖ₑ * enorm T
  /-- Domination of the extended operator norm. -/
  op_enorm_le : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F),
    ‖T‖ₑ ≤ enorm T
  /-- Cross-norm normalization on rank-one operators `x ↦ φ x • y`. -/
  enorm_smulRight : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (φ : StrongDual 𝕜 E) (y : F), enorm (φ.smulRight y) = ‖φ‖ₑ * ‖y‖ₑ
  /-- Two-sided operator-ideal inequality under bounded pre- and post-composition. -/
  enorm_comp_le : ∀ {E₀ E F F₀ : Type v}
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [CompleteSpace F₀]
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E),
    enorm (A.comp (T.comp B)) ≤ ‖A‖ₑ * enorm T * ‖B‖ₑ
  /-- Completeness of each component space under the finite-gauge norm. -/
  complete : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    CompleteSpace
      (TauCeti.OperatorGauge.mk (𝕜 := 𝕜) (E := E) (F := F)
        enorm eNorm_add_le eNorm_smul op_enorm_le).Carrier

namespace BanachOperatorIdeal

section Basic

variable {𝕜 : Type u} [RCLike 𝕜]

@[ext]
theorem ext {𝒜 ℬ : BanachOperatorIdeal.{u, v} 𝕜}
    (h : ∀ {G H : Type v} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
      [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H] (T : G →L[𝕜] H),
      𝒜.enorm T = ℬ.enorm T) : 𝒜 = ℬ := by
  cases 𝒜; cases ℬ
  congr
  funext G H _ _ _ _ _ _ T
  exact h T

/-- The `TauCeti.OperatorGauge` on `E →L[𝕜] F` induced by a Banach operator ideal `𝒜`. -/
def gauge (𝒜 : BanachOperatorIdeal.{u, v} 𝕜) (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    TauCeti.OperatorGauge 𝕜 E F :=
  ⟨𝒜.enorm, 𝒜.eNorm_add_le, 𝒜.eNorm_smul, 𝒜.op_enorm_le⟩

@[simp]
theorem gauge_apply (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    𝒜.gauge E F T = 𝒜.enorm T := by rfl

/-- The Banach space component `𝒜(E, F)` of operators with `𝒜.enorm T < ∞`, normed by
`(𝒜.enorm T).toReal`. -/
abbrev Component (𝒜 : BanachOperatorIdeal.{u, v} 𝕜) (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] : Type v :=
  (𝒜.gauge E F).Carrier

/-- Every component `𝒜.Component E F` of a Banach operator ideal is complete. -/
instance instCompleteSpaceComponent (𝒜 : BanachOperatorIdeal.{u, v} 𝕜) (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    CompleteSpace (𝒜.Component E F) :=
  𝒜.complete E F

@[simp]
theorem eNorm_zero (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    𝒜.enorm (0 : E →L[𝕜] F) = 0 :=
  (𝒜.gauge E F).map_zero

@[simp]
theorem enorm_neg (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    𝒜.enorm (-T) = 𝒜.enorm T :=
  (𝒜.gauge E F).map_neg T

@[simp]
theorem enorm_eq_zero_iff (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {T : E →L[𝕜] F} :
    𝒜.enorm T = 0 ↔ T = 0 :=
  (𝒜.gauge E F).map_eq_zero_iff

/-- Left operator-ideal inequality `‖A ∘ T‖_𝒜 ≤ ‖A‖ ‖T‖_𝒜`. -/
theorem enorm_comp_left_le (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {E F F₀ : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [CompleteSpace F₀]
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) :
    𝒜.enorm (A.comp T) ≤ ‖A‖ₑ * 𝒜.enorm T := by
  have hid : ‖ContinuousLinearMap.id 𝕜 E‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
  calc
    𝒜.enorm (A.comp T) = 𝒜.enorm (A.comp (T.comp (ContinuousLinearMap.id 𝕜 E))) := by
      rw [ContinuousLinearMap.comp_id]
    _ ≤ ‖A‖ₑ * 𝒜.enorm T * ‖ContinuousLinearMap.id 𝕜 E‖ₑ :=
      𝒜.enorm_comp_le A T (ContinuousLinearMap.id 𝕜 E)
    _ ≤ ‖A‖ₑ * 𝒜.enorm T * 1 := by gcongr
    _ = ‖A‖ₑ * 𝒜.enorm T := mul_one _

/-- Right operator-ideal inequality `‖T ∘ B‖_𝒜 ≤ ‖T‖_𝒜 ‖B‖`. -/
theorem enorm_comp_right_le (𝒜 : BanachOperatorIdeal.{u, v} 𝕜)
    {E₀ E F : Type v} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    𝒜.enorm (T.comp B) ≤ 𝒜.enorm T * ‖B‖ₑ := by
  have hid : ‖ContinuousLinearMap.id 𝕜 F‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
  calc
    𝒜.enorm (T.comp B) = 𝒜.enorm ((ContinuousLinearMap.id 𝕜 F).comp (T.comp B)) := by
      rw [ContinuousLinearMap.id_comp]
    _ ≤ ‖ContinuousLinearMap.id 𝕜 F‖ₑ * 𝒜.enorm T * ‖B‖ₑ :=
      𝒜.enorm_comp_le (ContinuousLinearMap.id 𝕜 F) T B
    _ ≤ 1 * 𝒜.enorm T * ‖B‖ₑ := by gcongr
    _ = 𝒜.enorm T * ‖B‖ₑ := by rw [one_mul]

end Basic

/-- Construct a `BanachOperatorIdeal` from an extended gauge that is lower semicontinuous with
respect to the operator-norm topology on each `E →L[𝕜] F`. -/
def ofLowerSemicontinuous {𝕜 : Type u} [RCLike 𝕜]
    (enorm : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F], (E →L[𝕜] F) → ℝ≥0∞)
    (eNorm_add_le : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (S T : E →L[𝕜] F),
      enorm (S + T) ≤ enorm S + enorm T)
    (eNorm_smul : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (c : 𝕜) (T : E →L[𝕜] F),
      enorm (c • T) = ‖c‖ₑ * enorm T)
    (op_enorm_le : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F),
      ‖T‖ₑ ≤ enorm T)
    (enorm_smulRight : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      (φ : StrongDual 𝕜 E) (y : F), enorm (φ.smulRight y) = ‖φ‖ₑ * ‖y‖ₑ)
    (enorm_comp_le : ∀ {E₀ E F F₀ : Type v}
      [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [CompleteSpace E₀]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [CompleteSpace F₀]
      (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E),
      enorm (A.comp (T.comp B)) ≤ ‖A‖ₑ * enorm T * ‖B‖ₑ)
    (lsc : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
      LowerSemicontinuous (enorm : (E →L[𝕜] F) → ℝ≥0∞)) :
    BanachOperatorIdeal.{u, v} 𝕜 where
  enorm := enorm
  eNorm_add_le := eNorm_add_le
  eNorm_smul := eNorm_smul
  op_enorm_le := op_enorm_le
  enorm_smulRight := enorm_smulRight
  enorm_comp_le := enorm_comp_le
  complete E F _ _ _ _ _ _ :=
    TauCeti.OperatorGauge.completeSpace_carrier_of_lowerSemicontinuous
      (g := ⟨enorm, eNorm_add_le, eNorm_smul, op_enorm_le⟩) (lsc E F)

@[simp]
theorem ofLowerSemicontinuous_enorm {𝕜 : Type u} [RCLike 𝕜]
    (enorm : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F], (E →L[𝕜] F) → ℝ≥0∞)
    (hadd hsmul hop hrank hcomp hlsc)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    (ofLowerSemicontinuous enorm hadd hsmul hop hrank hcomp hlsc).enorm T = enorm T := by rfl

/-- Pietsch's Banach operator ideal $\Pi_p$ of absolutely $p$-summing operators
($1 \le p \le \infty$). -/
def absolutelySumming (𝕜 : Type u) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BanachOperatorIdeal.{u, v} 𝕜 :=
  ofLowerSemicontinuous
    (fun T ↦ T.summingENorm p)
    (fun S T ↦ ContinuousLinearMap.summingENorm_add_le S T)
    (fun c T ↦ ContinuousLinearMap.summingENorm_smul c T)
    (fun T ↦ ContinuousLinearMap.enorm_le_summingENorm T)
    (fun φ y ↦ ContinuousLinearMap.summingENorm_smulRight φ y)
    (fun A T B ↦ ContinuousLinearMap.summingENorm_comp_comp_le A T B)
    (fun _ _ _ _ _ _ _ _ ↦ ContinuousLinearMap.lowerSemicontinuous_summingENorm)

@[simp]
theorem absolutelySumming_enorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    (absolutelySumming.{u, v} 𝕜 p).enorm T = T.summingENorm p := by rfl

end BanachOperatorIdeal

end NormedSpace

/-! ### 2. Canonical Probability-Measure $L^\infty \to L^q \to L^p$ Inclusions -/

namespace MeasureTheory.Lp

section ProbabilityInclusions

variable (𝕜 : Type*) [RCLike 𝕜]

private def lpToLpLinear {p q : ℝ≥0∞} (hpq : p ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Lp 𝕜 q μ →ₗ[𝕜] Lp 𝕜 p μ where
  toFun f := ((Lp.memLp f).mono_exponent hpq).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent hpq),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq),
      MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent hpq), Lp.coeFn_add f g,
      Lp.coeFn_add (((Lp.memLp f).mono_exponent hpq).toLp f)
        (((Lp.memLp g).mono_exponent hpq).toLp g)] with ω h0 hf hg hfg hsum
    simp only [Pi.add_apply] at hfg hsum
    rw [h0, hfg, hsum, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent hpq),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq), Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hpq).toLp f)] with ω h0 hf hcf hsm
    simp only [Pi.smul_apply, RingHom.id_apply] at hcf hsm ⊢
    rw [h0, hcf, hsm, hf]

private lemma enorm_lpToLpLinear_le {p q : ℝ≥0∞} (hpq : p ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Lp 𝕜 q μ) :
    ‖lpToLpLinear 𝕜 hpq μ f‖ₑ ≤ ‖f‖ₑ := by
  rw [lpToLpLinear, LinearMap.coe_mk, AddHom.coe_mk, MeasureTheory.Lp.eNorm_toLp,
    MeasureTheory.Lp.eNorm_def]
  calc
    eLpNorm f p μ ≤ eLpNorm f q μ * μ Set.univ ^ (1 / p.toReal - 1 / q.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f)
    _ = eLpNorm f q μ := by simp

/-- Canonical contractive inclusion $L^q(\mu) \to L^p(\mu)$ for $1 \le p \le q \le \infty$ on a
probability space $(\Omega, \mu)$. -/
def lpToLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Lp 𝕜 q μ →L[𝕜] Lp 𝕜 p μ :=
  (lpToLpLinear 𝕜 hpq μ).mkContinuous 1 fun f ↦ by
    rw [one_mul, ← toReal_eNorm, ← toReal_eNorm]
    exact ENNReal.toReal_mono eNorm_ne_top (enorm_lpToLpLinear_le 𝕜 hpq μ f)

/-- Canonical contractive inclusion $L^\infty(\mu) \to L^p(\mu)$ for $1 \le p \le \infty$ on a
probability space $(\Omega, \mu)$. -/
def inftyToLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 p μ :=
  lpToLp 𝕜 (le_top : p ≤ ∞) μ

variable {𝕜}

theorem coeFn_lpToLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Lp 𝕜 q μ) :
    lpToLp 𝕜 hpq μ f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hpq)

theorem coeFn_inftyToLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Lp 𝕜 ∞ μ) :
    inftyToLp 𝕜 p μ f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top)

theorem norm_lpToLp_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ‖lpToLp 𝕜 hpq μ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem enorm_lpToLp_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ‖lpToLp 𝕜 hpq μ‖ₑ ≤ 1 := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (norm_lpToLp_le hpq μ)

theorem norm_inftyToLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ‖inftyToLp 𝕜 p μ‖ ≤ 1 :=
  norm_lpToLp_le le_top μ

theorem enorm_inftyToLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ‖inftyToLp 𝕜 p μ‖ₑ ≤ 1 :=
  enorm_lpToLp_le le_top μ

@[simp]
theorem lpToLp_rfl {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    lpToLp 𝕜 (le_rfl : p ≤ p) μ = ContinuousLinearMap.id 𝕜 (Lp 𝕜 p μ) := by
  ext1 f; exact Lp.ext (coeFn_lpToLp le_rfl μ f)

@[simp]
theorem inftyToLp_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    inftyToLp 𝕜 ∞ μ = ContinuousLinearMap.id 𝕜 (Lp 𝕜 ∞ μ) :=
  lpToLp_rfl μ

theorem lpToLp_comp_lpToLp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hqr : q ≤ r)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (lpToLp 𝕜 hpq μ).comp (lpToLp 𝕜 hqr μ) = lpToLp 𝕜 (hpq.trans hqr) μ := by
  ext1 f; apply Lp.ext
  exact (coeFn_lpToLp hpq μ (lpToLp 𝕜 hqr μ f)).trans
    ((coeFn_lpToLp hqr μ f).trans (coeFn_lpToLp (hpq.trans hqr) μ f).symm)

@[simp]
theorem lpToLp_comp_inftyToLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (lpToLp 𝕜 hpq μ).comp (inftyToLp 𝕜 q μ) = inftyToLp 𝕜 p μ :=
  lpToLp_comp_lpToLp hpq le_top μ

end ProbabilityInclusions

end MeasureTheory.Lp

/-! ### 3. $p$-Factorable Linear Operators and Kwapień's Characterization for $p = 2$ -/

namespace ContinuousLinearMap

section FactorableGeneral

private lemma le_mul_sInf_of_forall_le {X c : ℝ≥0∞} {M : Set ℝ≥0∞}
    (h0 : c = 0 → X = 0) (htop : c ≠ ∞) (h : ∀ m ∈ M, X ≤ c * m) :
    X ≤ c * sInf M := by
  by_cases hc : c = 0
  · simp [h0 hc, hc]
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have hlt : sInf M < c⁻¹ * r := by
      by_contra! hge
      have hmul : r ≤ c * sInf M := by
        calc
          r = (c * c⁻¹) * r := by rw [ENNReal.mul_inv_cancel hc htop, one_mul]
          _ = c * (c⁻¹ * r) := mul_assoc _ _ _
          _ ≤ c * sInf M := by gcongr
      exact hr.not_ge hmul
    obtain ⟨m, hmM, hmr⟩ := sInf_lt_iff.mp hlt
    calc
      X ≤ c * m := h m hmM
      _ ≤ c * (c⁻¹ * r) := by gcongr
      _ = (c * c⁻¹) * r := (mul_assoc _ _ _).symm
      _ = r := by rw [ENNReal.mul_inv_cancel hc htop, one_mul]

private def bidualMap {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) :
    StrongDual 𝕜 (StrongDual 𝕜 F) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F₀) :=
  let preA : StrongDual 𝕜 F₀ →L[𝕜] StrongDual 𝕜 F :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ.comp A
        map_add' := fun ψ₁ ψ₂ ↦ by ext x; simp
        map_smul' := fun c ψ ↦ by ext x; simp }
      ‖A‖
      (fun ψ ↦ by rw [mul_comm]; exact ψ.opNorm_comp_le A)
  let hpre : ‖preA‖ ≤ ‖A‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ Φ.comp preA
      map_add' := fun Φ₁ Φ₂ ↦ by ext ψ; simp
      map_smul' := fun c Φ ↦ by ext ψ; simp }
    ‖A‖
    (fun Φ ↦ by
      calc
        ‖Φ.comp preA‖ ≤ ‖Φ‖ * ‖preA‖ := Φ.opNorm_comp_le preA
        _ ≤ ‖Φ‖ * ‖A‖ := by gcongr
        _ = ‖A‖ * ‖Φ‖ := mul_comm _ _)

private lemma enorm_bidualMap_le {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) : ‖bidualMap A‖ₑ ≤ ‖A‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((bidualMap A).opNorm_le_bound (norm_nonneg A) fun Φ ↦ ?_)
  let preA : StrongDual 𝕜 F₀ →L[𝕜] StrongDual 𝕜 F :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ.comp A
        map_add' := fun ψ₁ ψ₂ ↦ by ext x; simp
        map_smul' := fun c ψ ↦ by ext x; simp }
      ‖A‖
      (fun ψ ↦ by rw [mul_comm]; exact ψ.opNorm_comp_le A)
  have hpre : ‖preA‖ ≤ ‖A‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  change ‖Φ.comp preA‖ ≤ ‖A‖ * ‖Φ‖
  calc
    ‖Φ.comp preA‖ ≤ ‖Φ‖ * ‖preA‖ := Φ.opNorm_comp_le preA
    _ ≤ ‖Φ‖ * ‖A‖ := by gcongr
    _ = ‖A‖ * ‖Φ‖ := mul_comm _ _

private lemma bidualMap_comp_inclusion {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) :
    (bidualMap A).comp (NormedSpace.inclusionInDoubleDual 𝕜 F) =
      (NormedSpace.inclusionInDoubleDual 𝕜 F₀).comp A := by
  ext x ψ; rfl

/-- Extended $p$-factorable gauge $\gamma_p(T) \in [0, \infty]$ (Pietsch §19.4): the infimum of
$\|S\|_e \|R\|_e$ over all measure spaces $(\Omega, \mu)$ and bounded factorizations
$\kappa_F \circ T = R \circ S$ through $L^p(\mu)$. -/
def factorableENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (S : E →L[𝕜] Lp 𝕜 p μ) (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)),
    (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T = R.comp S ∧ c = ‖S‖ₑ * ‖R‖ₑ}

theorem factorableENorm_def {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    T.factorableENorm p =
      sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (S : E →L[𝕜] Lp 𝕜 p μ) (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)),
        (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T = R.comp S ∧ c = ‖S‖ₑ * ‖R‖ₑ} := by
  rfl

/-- Any concrete factorization $\kappa_F \circ T = R \circ S$ through $L^p(\mu)$ on
$\Omega : \mathrm{Type}(\max u\, v\, w)$ bounds `T.factorableENorm p` by `‖S‖ₑ * ‖R‖ₑ`. -/
theorem factorableENorm_le_of_factorization {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    {Ω : Type (max u v w)} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : E →L[𝕜] Lp 𝕜 p μ) (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F))
    (hfac : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T = R.comp S) :
    T.factorableENorm p ≤ ‖S‖ₑ * ‖R‖ₑ :=
  sInf_le ⟨Ω, inferInstance, μ, S, R, hfac, rfl⟩

/-- The extended $p$-factorable gauge dominates the operator norm. -/
theorem enorm_le_factorableENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    ‖T‖ₑ ≤ T.factorableENorm p := by
  refine le_sInf ?_
  rintro _ ⟨Ω, ms, μ, S, R, hfac, rfl⟩
  have hbound : ‖T‖ ≤ ‖S‖ * ‖R‖ := by
    refine T.opNorm_le_bound (mul_nonneg (norm_nonneg S) (norm_nonneg R)) fun x ↦ ?_
    calc
      ‖T x‖ = ‖NormedSpace.inclusionInDoubleDualLi 𝕜 (T x)‖ :=
        ((NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map (T x)).symm
      _ = ‖R (S x)‖ := congrArg norm (DFunLike.congr_fun hfac x)
      _ ≤ ‖R‖ * ‖S x‖ := R.le_opNorm (S x)
      _ ≤ ‖R‖ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
      _ = ‖S‖ * ‖R‖ * ‖x‖ := by ring
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg S)]
  exact ENNReal.ofReal_le_ofReal hbound

@[simp]
theorem factorableENorm_zero {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    (0 : E →L[𝕜] F).factorableENorm p = 0 := by
  let Ω : Type (max u v w) := ULift.{max u v w} PUnit
  let _ : MeasurableSpace Ω := ⊤
  refine le_antisymm ?_ bot_le
  simpa using factorableENorm_le_of_factorization p (0 : E →L[𝕜] F) (0 : Measure Ω) 0 0
    (by ext; simp)

private lemma factorableENorm_smul_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).factorableENorm p ≤ ‖c‖ₑ * T.factorableENorm p := by
  refine le_mul_sInf_of_forall_le
    (fun hc ↦ by rw [eNorm_eq_zero.mp hc, zero_smul, factorableENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, S, R, hfac, rfl⟩
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp (c • T) = (c • R).comp S := by
    ext x ψ; simpa using congrArg (c • ·) (DFunLike.congr_fun (DFunLike.congr_fun hfac x) ψ)
  calc
    (c • T).factorableENorm p ≤ ‖S‖ₑ * ‖c • R‖ₑ :=
      factorableENorm_le_of_factorization p (c • T) μ S (c • R) hfac'
    _ = ‖c‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := by rw [eNorm_smul, mul_left_comm]

@[simp]
theorem factorableENorm_smul {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).factorableENorm p = ‖c‖ₑ * T.factorableENorm p := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm (factorableENorm_smul_le p c T) ?_
    calc
      ‖c‖ₑ * T.factorableENorm p = ‖c‖ₑ * (c⁻¹ • (c • T)).factorableENorm p := by
        rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * (c • T).factorableENorm p) := by
        gcongr; exact factorableENorm_smul_le p c⁻¹ (c • T)
      _ = (‖c‖ₑ * ‖c⁻¹‖ₑ) * (c • T).factorableENorm p := (mul_assoc _ _ _).symm
      _ = (c • T).factorableENorm p := by
        rw [← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

@[simp]
theorem factorableENorm_neg {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    (-T).factorableENorm p = T.factorableENorm p := by
  simpa using factorableENorm_smul p (-1 : 𝕜) T

@[simp]
theorem factorableENorm_eq_zero_iff {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : E →L[𝕜] F} :
    T.factorableENorm p = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ factorableENorm_zero p⟩
  exact eNorm_eq_zero.mp (le_antisymm (h ▸ enorm_le_factorableENorm p T) bot_le)

/-- Left composition bound for the $p$-factorable gauge. -/
theorem factorableENorm_comp_left_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F F₀ : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) :
    (A.comp T).factorableENorm p ≤ ‖A‖ₑ * T.factorableENorm p := by
  refine le_mul_sInf_of_forall_le
    (fun hA ↦ by rw [eNorm_eq_zero.mp hA, zero_comp, factorableENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, S, R, hfac, rfl⟩
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F₀).comp (A.comp T) =
      ((bidualMap A).comp R).comp S := by
    rw [← comp_assoc, ← bidualMap_comp_inclusion A, comp_assoc, hfac, comp_assoc]
  have hR : ‖(bidualMap A).comp R‖ₑ ≤ ‖A‖ₑ * ‖R‖ₑ :=
    (opENorm_comp_le (bidualMap A) R).trans (by gcongr; exact enorm_bidualMap_le A)
  calc
    (A.comp T).factorableENorm p ≤ ‖S‖ₑ * ‖(bidualMap A).comp R‖ₑ :=
      factorableENorm_le_of_factorization p (A.comp T) μ S ((bidualMap A).comp R) hfac'
    _ ≤ ‖S‖ₑ * (‖A‖ₑ * ‖R‖ₑ) := by gcongr
    _ = ‖A‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := mul_left_comm _ _ _

/-- Right composition bound for the $p$-factorable gauge. -/
theorem factorableENorm_comp_right_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E₀ E : Type v} {F : Type w} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (T.comp B).factorableENorm p ≤ T.factorableENorm p * ‖B‖ₑ := by
  rw [mul_comm]
  refine le_mul_sInf_of_forall_le
    (fun hB ↦ by rw [eNorm_eq_zero.mp hB, comp_zero, factorableENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, S, R, hfac, rfl⟩
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp (T.comp B) = R.comp (S.comp B) := by
    rw [← comp_assoc, hfac, comp_assoc]
  calc
    (T.comp B).factorableENorm p ≤ ‖S.comp B‖ₑ * ‖R‖ₑ :=
      factorableENorm_le_of_factorization p (T.comp B) μ (S.comp B) R hfac'
    _ ≤ (‖S‖ₑ * ‖B‖ₑ) * ‖R‖ₑ := by gcongr; exact opENorm_comp_le S B
    _ = ‖B‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := by ring

/-- Two-sided composition bound for the $p$-factorable gauge. -/
theorem factorableENorm_comp_comp_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E₀ E : Type v} {F F₀ : Type w}
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) (T : E →L[𝕜] F) (B : E₀ →L[𝕜] E) :
    (A.comp (T.comp B)).factorableENorm p ≤ ‖A‖ₑ * T.factorableENorm p * ‖B‖ₑ :=
  (factorableENorm_comp_left_le p A (T.comp B)).trans <| by
    calc
      ‖A‖ₑ * (T.comp B).factorableENorm p
          ≤ ‖A‖ₑ * (T.factorableENorm p * ‖B‖ₑ) := by
            gcongr; exact factorableENorm_comp_right_le p T B
      _ = ‖A‖ₑ * T.factorableENorm p * ‖B‖ₑ := (mul_assoc _ _ _).symm

/-- Exact cross-norm identity $\gamma_p(\varphi \otimes y) = \|\varphi\|_e \|y\|_e$ on rank-one
operators. -/
@[simp]
theorem factorableENorm_smulRight {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (φ : StrongDual 𝕜 E) (y : F) :
    (φ.smulRight y).factorableENorm p = ‖φ‖ₑ * ‖y‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine le_antisymm ?_ ?_
  · let Ω : Type (max u v w) := ULift.{max u v w} PUnit
    let _ : MeasurableSpace Ω := ⊤
    have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
    let pt : Ω := ⟨PUnit.unit⟩
    let μ : Measure Ω := Measure.dirac pt
    have ae_dirac {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) : P pt := by
      rw [ae_iff, Measure.dirac_apply' _ (MeasurableSet.of_discrete)] at hP
      by_contra h
      have hmem : pt ∈ ({ω | ¬P ω} : Set Ω) := h
      rw [Set.indicator_of_mem hmem] at hP; simp at hP
    let S : E →L[𝕜] Lp 𝕜 p μ :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ (memLp_const (μ := μ) (φ x)).toLp (fun _ ↦ φ x)
          map_add' := fun x₁ x₂ ↦ by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (φ (x₁ + x₂))),
              MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x₁)),
              MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x₂)),
              Lp.coeFn_add ((memLp_const (μ := μ) (φ x₁)).toLp (fun _ ↦ φ x₁))
                ((memLp_const (μ := μ) (φ x₂)).toLp (fun _ ↦ φ x₂))] with ω h0 h1 h2 hsum
            simp only [Pi.add_apply] at hsum; rw [h0, hsum, h1, h2, map_add]
          map_smul' := fun c x ↦ by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (φ (c • x))),
              MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x)),
              Lp.coeFn_smul c ((memLp_const (μ := μ) (φ x)).toLp (fun _ ↦ φ x))] with ω h0 h1 hsm
            simp only [Pi.smul_apply, RingHom.id_apply] at hsm ⊢; rw [h0, hsm, h1, map_smul] }
        ‖φ‖
        (fun x ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          have he : ‖((memLp_const (μ := μ) (φ x)).toLp (fun _ : Ω ↦ φ x) : Lp 𝕜 p μ)‖ₑ =
              ‖φ x‖ₑ := by rw [MeasureTheory.Lp.eNorm_toLp, eLpNorm_dirac _ pt hp0]
          have hn : ‖((memLp_const (μ := μ) (φ x)).toLp (fun _ : Ω ↦ φ x) : Lp 𝕜 p μ)‖ =
              ‖φ x‖ := by simpa [← toReal_eNorm] using congrArg ENNReal.toReal he
          exact hn.trans_le (φ.le_opNorm x))
    let R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ (f pt) • NormedSpace.inclusionInDoubleDual 𝕜 F y
          map_add' := fun f₁ f₂ ↦ by
            have hadd : (f₁ + f₂ : Lp 𝕜 p μ) pt = f₁ pt + f₂ pt := ae_dirac (Lp.coeFn_add f₁ f₂)
            rw [hadd, add_smul]
          map_smul' := fun c f ↦ by
            have hsm : (c • f : Lp 𝕜 p μ) pt = c • f pt := ae_dirac (Lp.coeFn_smul c f)
            simp [hsm, mul_smul] }
        ‖y‖
        (fun f ↦ by
          have he : ‖f pt‖ₑ = ‖f‖ₑ := by
            rw [MeasureTheory.Lp.eNorm_def, ← eLpNorm_dirac (f : Ω → 𝕜) pt hp0]
          have hn : ‖f pt‖ = ‖f‖ := by simpa [← toReal_eNorm] using congrArg ENNReal.toReal he
          calc
            ‖(f pt) • NormedSpace.inclusionInDoubleDual 𝕜 F y‖
                = ‖f pt‖ * ‖NormedSpace.inclusionInDoubleDual 𝕜 F y‖ := norm_smul _ _
            _ ≤ ‖f pt‖ * ‖y‖ := by gcongr; exact NormedSpace.double_dual_bound 𝕜 F y
            _ = ‖y‖ * ‖f‖ := by rw [hn, mul_comm])
    have hfac : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp (φ.smulRight y) = R.comp S := by
      ext x ψ
      have hS : (S x : Lp 𝕜 p μ) pt = φ x :=
        ae_dirac (MemLp.coeFn_toLp (memLp_const (μ := μ) (φ x)))
      simp [R, hS]
    have hS_le : ‖S‖ₑ ≤ ‖φ‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _)
    have hR_le : ‖R‖ₑ ≤ ‖y‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _)
    exact (factorableENorm_le_of_factorization p (φ.smulRight y) μ S R hfac).trans
      (mul_le_mul' hS_le hR_le)
  · calc
      ‖φ‖ₑ * ‖y‖ₑ = ‖φ.smulRight y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg φ), norm_smulRight_apply]
      _ ≤ (φ.smulRight y).factorableENorm p := enorm_le_factorableENorm p (φ.smulRight y)

end FactorableGeneral

section FactorableTwo

/-! #### Hilbert-space factorization and quadratic pre-inner-product completion -/

@[ext]
private structure QuadPreHilbert {𝕜 : Type u} [RCLike 𝕜] (E : Type v)
    [AddCommGroup E] [Module 𝕜 E] (_q : E → ℝ) : Type v where
  val : E

private instance instAddCommGroupQuadPreHilbert {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] (q : E → ℝ) :
    AddCommGroup (QuadPreHilbert (𝕜 := 𝕜) E q) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_smul ℤ _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

private instance instModuleQuadPreHilbert {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] (q : E → ℝ) :
    Module 𝕜 (QuadPreHilbert (𝕜 := 𝕜) E q) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := by ext; exact one_smul 𝕜 _
  mul_smul a b _ := by ext; exact mul_smul a b _
  smul_zero a := by ext; exact smul_zero a
  smul_add a _ _ := by ext; exact smul_add a _ _
  add_smul a b _ := by ext; exact add_smul a b _
  zero_smul _ := by ext; exact zero_smul 𝕜 _

private lemma quad_cauchy_schwarz {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {q : E → ℝ}
    (hq_nonneg : ∀ z, 0 ≤ q z)
    (hq_smul : ∀ (c : 𝕜) (z : E), q (c • z) = ‖c‖ ^ 2 * q z)
    (hq_para : ∀ u v : E, q (u + v) + q (u - v) = 2 * (q u + q v)) (x y : E) :
    ((q (x + y) - q (x - y)) / 4) ^ 2 ≤ q x * q y := by
  let b : E → E → ℝ := fun u v ↦ (q (u + v) - q (u - v)) / 4
  have hb_add (u₁ u₂ v : E) : b (u₁ + u₂) v = b u₁ v + b u₂ v := by
    have h1 := hq_para (u₁ + u₂ + v) (u₁ - v)
    have h2 := hq_para (u₁ + u₂ - v) (u₁ + v)
    have h3 := hq_para (u₂ + v) v
    have h4 := hq_para (u₂ - v) v
    rw [show (u₁ + u₂ + v) + (u₁ - v) = (2 : 𝕜) • u₁ + u₂ by module,
      show (u₁ + u₂ + v) - (u₁ - v) = u₂ + (2 : 𝕜) • v by module] at h1
    rw [show (u₁ + u₂ - v) + (u₁ + v) = (2 : 𝕜) • u₁ + u₂ by module,
      show (u₁ + u₂ - v) - (u₁ + v) = u₂ - (2 : 𝕜) • v by module] at h2
    rw [show (u₂ + v) + v = u₂ + (2 : 𝕜) • v by module, show (u₂ + v) - v = u₂ by module] at h3
    rw [show (u₂ - v) + v = u₂ by module, show (u₂ - v) - v = u₂ - (2 : 𝕜) • v by module] at h4
    dsimp only [b]; linarith
  have hb_zero : b 0 y = 0 := by
    have hneg : q (-y) = q y := by
      rw [← neg_one_smul 𝕜 y, hq_smul, norm_neg, norm_one, one_pow, one_mul]
    simp [b, hneg]
  let g : ℚ →+ ℝ :=
    { toFun := fun s ↦ b ((s : 𝕜) • x) y
      map_zero' := by simp [hb_zero]
      map_add' := fun s₁ s₂ ↦ by rw [Rat.cast_add, add_smul, hb_add] }
  have hrat_smul (s : ℚ) : b ((s : 𝕜) • x) y = (s : ℝ) * b x y := by
    have hden : (s.den : ℕ) • s = s.num • (1 : ℚ) := by
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm, Rat.mul_den_eq_num]
    have hmap := congrArg g hden
    rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul] at hmap
    have hd_pos : (s.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_ne_zero
    have hs : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
    have h1 : g 1 = b x y := by simp [g]
    dsimp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hmap h1
    rw [hs, div_mul_eq_mul_div, eq_div_iff hd_pos, mul_comm]
    calc
      (s.den : ℝ) * b ((s : 𝕜) • x) y = (s.num : ℝ) * b (((1 : ℚ) : 𝕜) • x) y := hmap
      _ = (s.num : ℝ) * b x y := by rw [Rat.cast_one, one_smul]
  have hq_quad_rat (s : ℚ) : 0 ≤ q x * ((s : ℝ) * (s : ℝ)) + 2 * b x y * (s : ℝ) + q y := by
    have hnn := hq_nonneg ((s : 𝕜) • x + y)
    have hp := hq_para ((s : 𝕜) • x) y
    have hs_norm : q ((s : 𝕜) • x) = (s : ℝ) ^ 2 * q x := by
      have hs_eq : (s : 𝕜) = RCLike.ofReal (s : ℝ) := by simp
      rw [hq_smul, hs_eq, RCLike.norm_ofReal, sq_abs]
    have hb_eq : q ((s : 𝕜) • x + y) - q ((s : 𝕜) • x - y) = 4 * ((s : ℝ) * b x y) := by
      have hsr := hrat_smul s
      dsimp only [b] at hsr ⊢
      linarith
    rw [sq] at hs_norm
    linarith
  have hreal_quad (t : ℝ) : 0 ≤ q x * (t * t) + 2 * b x y * t + q y := by
    let f : ℝ → ℝ := fun r ↦ q x * (r * r) + 2 * b x y * r + q y
    have hf : Continuous f := by fun_prop
    by_contra! hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (-(f t)) (by linarith)
    obtain ⟨s, hs⟩ := Rat.denseRange_cast.exists_dist_lt t hδ
    have hs_mem := hball (by simpa [dist_comm] using hs)
    rw [Real.dist_eq, abs_lt] at hs_mem
    have hs_nn := hq_quad_rat s
    change 0 ≤ f s at hs_nn
    linarith
  have hdisc := discrim_le_zero hreal_quad
  dsimp only [discrim] at hdisc
  change b x y ^ 2 ≤ q x * q y
  linarith

private lemma quad_tri_ineq {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] {q : E → ℝ}
    (hq_nonneg : ∀ z, 0 ≤ q z)
    (hq_smul : ∀ (c : 𝕜) (z : E), q (c • z) = ‖c‖ ^ 2 * q z)
    (hq_para : ∀ u v : E, q (u + v) + q (u - v) = 2 * (q u + q v)) (x y : E) :
    Real.sqrt (q (x + y)) ≤ Real.sqrt (q x) + Real.sqrt (q y) := by
  have hcs := quad_cauchy_schwarz hq_nonneg hq_smul hq_para x y
  have hle : (q (x + y) - q (x - y)) / 4 ≤ Real.sqrt (q x * q y) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  have h2 : q (x + y) ≤ (Real.sqrt (q x) + Real.sqrt (q y)) ^ 2 := by
    have hp := hq_para x y
    have hsqx := Real.sq_sqrt (hq_nonneg x)
    have hsqy := Real.sq_sqrt (hq_nonneg y)
    have hmul := Real.sqrt_mul (hq_nonneg x) (q y)
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩

/-- Any bounded factorization $\kappa_F \circ T = R \circ S$ through a complete Hilbert space $H$
(in an arbitrary universe) bounds `T.factorableENorm 2` by `‖S‖ₑ * ‖R‖ₑ`. -/
theorem factorableENorm_two_le_of_hilbert {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (T : E →L[𝕜] F) (S : E →L[𝕜] H)
    (R : H →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F))
    (hfac : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T = R.comp S) :
    T.factorableENorm 2 ≤ ‖S‖ₑ * ‖R‖ₑ := by
  -- Step 1: Pull back the Hilbert inner product to `Type v` and complete to `H₀ : Type v`.
  let qS : E → ℝ := fun x ↦ ‖S x‖ ^ 2
  let cS : PreInnerProductSpace.Core 𝕜 (QuadPreHilbert (𝕜 := 𝕜) E qS) :=
    { inner := fun x y ↦ ⟪S x.val, S y.val⟫_𝕜
      conj_inner_symm := fun _ _ ↦ inner_conj_symm _ _
      re_inner_nonneg := fun x ↦ inner_self_nonneg (𝕜 := 𝕜) (x := S x.val)
      add_left := fun x y z ↦ by
        change ⟪S (x.val + y.val), S z.val⟫_𝕜 = ⟪S x.val, S z.val⟫_𝕜 + ⟪S y.val, S z.val⟫_𝕜
        rw [map_add, inner_add_left]
      smul_left := fun x y r ↦ by
        change ⟪S (r • x.val), S y.val⟫_𝕜 = (starRingEnd 𝕜) r * ⟪S x.val, S y.val⟫_𝕜
        rw [map_smul, inner_smul_left] }
  let _ : SeminormedAddCommGroup (QuadPreHilbert (𝕜 := 𝕜) E qS) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup 𝕜 _ _ _ _ cS
  let _ : InnerProductSpace 𝕜 (QuadPreHilbert (𝕜 := 𝕜) E qS) := InnerProductSpace.ofCore cS
  have hnorm_qS (x : QuadPreHilbert (𝕜 := 𝕜) E qS) : ‖x‖ = ‖S x.val‖ := by
    have hre : RCLike.re (cS.inner x x) = ‖S x.val‖ ^ 2 := by
      change RCLike.re ⟪S x.val, S x.val⟫_𝕜 = ‖S x.val‖ ^ 2
      exact (norm_sq_eq_re_inner (𝕜 := 𝕜) (S x.val)).symm
    change Real.sqrt (RCLike.re (cS.inner x x)) = ‖S x.val‖
    rw [hre, Real.sqrt_sq (norm_nonneg _)]
  let H₀ : Type v := UniformSpace.Completion (QuadPreHilbert (𝕜 := 𝕜) E qS)
  let toPre : E →L[𝕜] QuadPreHilbert (𝕜 := 𝕜) E qS :=
    LinearMap.mkContinuous
      { toFun := fun e ↦ ⟨e⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      ‖S‖ (fun e ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, hnorm_qS]; exact S.le_opNorm e)
  let S₀ : E →L[𝕜] H₀ :=
    (UniformSpace.Completion.toComplL (α := QuadPreHilbert (𝕜 := 𝕜) E qS) (S := 𝕜)).comp toPre
  have hS₀_le : ‖S₀‖ₑ ≤ ‖S‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (S₀.opNorm_le_bound (norm_nonneg S) fun e ↦ ?_)
    have hS₀_norm : ‖S₀ e‖ = ‖S e‖ := by
      change ‖((⟨e⟩ : QuadPreHilbert (𝕜 := 𝕜) E qS) : H₀)‖ = ‖S e‖
      rw [UniformSpace.Completion.norm_coe, hnorm_qS]
    exact hS₀_norm.trans_le (S.le_opNorm e)
  let j₀ : QuadPreHilbert (𝕜 := 𝕜) E qS →ₗᵢ[𝕜] H :=
    { toFun := fun x ↦ S x.val
      map_add' := fun x y ↦ map_add S x.val y.val
      map_smul' := fun c x ↦ map_smul S c x.val
      norm_map' := fun x ↦ (hnorm_qS x).symm }
  let j : H₀ →ₗᵢ[𝕜] H := j₀.fromCompletion
  let R₀ : H₀ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) := R.comp j.toContinuousLinearMap
  have hR₀_le : ‖R₀‖ₑ ≤ ‖R‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (R₀.opNorm_le_bound (norm_nonneg R) fun h ↦ ?_)
    calc ‖R (j h)‖ ≤ ‖R‖ * ‖j h‖ := R.le_opNorm (j h)
      _ = ‖R‖ * ‖h‖ := by rw [j.norm_map]
  have hfac₀ : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T = R₀.comp S₀ := by
    ext e ψ
    have hj : j (S₀ e) = S e := by
      change j₀.fromCompletion (((⟨e⟩ : QuadPreHilbert (𝕜 := 𝕜) E qS) : H₀)) = S e
      exact j₀.fromCompletion_apply_coe ⟨e⟩
    simpa [R₀, hj] using DFunLike.congr_fun (DFunLike.congr_fun hfac e) ψ
  -- Step 2: Embed `H₀ : Type v` into `Lp 𝕜 2 (Measure.count : Measure Ω)` in `Type (max u v w)`.
  obtain ⟨w₀, b, -⟩ := exists_hilbertBasis 𝕜 H₀
  let Ω : Type (max u v w) := ULift.{max u v w} w₀
  let _ : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let μ : Measure Ω := Measure.count
  have ae_count {p : Ω → Prop} (hp : ∀ᵐ ω ∂μ, p ω) : ∀ ω, p ω := by
    rw [ae_iff, Measure.count_apply (MeasurableSet.of_discrete), ENat.toENNReal_eq_zero,
      Set.encard_eq_zero] at hp
    intro ω; by_contra hω
    have hmem : ω ∈ ({ω | ¬p ω} : Set Ω) := hω
    rw [hp] at hmem; exact hmem
  have hmemLp (f : lp (fun _ : w₀ ↦ 𝕜) 2) : MemLp (fun ω : Ω ↦ f ω.down) 2 μ ∧
      eLpNorm (fun ω : Ω ↦ f ω.down) 2 μ = ‖f‖ₑ := by
    have hmeas : AEStronglyMeasurable (fun ω : Ω ↦ f ω.down) μ :=
      (Measurable.of_discrete (f := fun ω : Ω ↦ f ω.down)).aestronglyMeasurable
    have hsum : Summable (fun i : w₀ ↦ ‖f i‖ ^ (2 : ℝ)) :=
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp f)
    have htsum_eq : ∑' ω : Ω, ‖f ω.down‖ₑ ^ (2 : ℝ) = ‖f‖ₑ ^ (2 : ℝ) := by
      let g₀ : w₀ → ℝ≥0∞ := fun i ↦ ‖f i‖ₑ ^ (2 : ℝ)
      have h_ul : ∑' ω : Ω, g₀ ω.down = ∑' i : w₀, g₀ i :=
        Equiv.ulift.tsum_eq g₀
      change ∑' ω : Ω, g₀ ω.down = ‖f‖ₑ ^ (2 : ℝ)
      rw [h_ul]
      have hterm (i : w₀) : g₀ i = ENNReal.ofReal (‖f i‖ ^ (2 : ℝ)) := by
        dsimp [g₀]
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum]
      have hlp := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      rw [ENNReal.toReal_ofNat] at hlp
      rw [← hlp, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) zero_le_two, ofReal_norm]
    have heLp : eLpNorm (fun ω : Ω ↦ f ω.down) 2 μ = ‖f‖ₑ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
        ENNReal.toReal_ofNat, lintegral_count, htsum_eq, ← ENNReal.rpow_mul]
      norm_num
    have hfin : MemLp (fun ω : Ω ↦ f ω.down) 2 μ := by rw [MemLp, heLp]; exact eNorm_lt_top
    exact ⟨hfin, heLp⟩
  let toLpCount : lp (fun _ : w₀ ↦ 𝕜) 2 →L[𝕜] Lp 𝕜 2 μ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hmemLp f).1.toLp (fun ω ↦ f ω.down)
        map_add' := fun f₁ f₂ ↦ by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmemLp (f₁ + f₂)).1,
            MemLp.coeFn_toLp (hmemLp f₁).1, MemLp.coeFn_toLp (hmemLp f₂).1,
            Lp.coeFn_add ((hmemLp f₁).1.toLp (fun ω ↦ f₁ ω.down))
              ((hmemLp f₂).1.toLp (fun ω ↦ f₂ ω.down))] with ω h0 h1 h2 hsum
          simp only [Pi.add_apply] at hsum; rw [h0, hsum, h1, h2]; rfl
        map_smul' := fun c f ↦ by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hmemLp (c • f)).1,
            MemLp.coeFn_toLp (hmemLp f).1,
            Lp.coeFn_smul c ((hmemLp f).1.toLp (fun ω ↦ f ω.down))] with ω h0 h1 hsm
          simp only [Pi.smul_apply, RingHom.id_apply] at hsm ⊢; rw [h0, hsm, h1]; rfl }
      1
      (fun f ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, ← toReal_eNorm, MeasureTheory.Lp.eNorm_toLp,
          (hmemLp f).2, toReal_eNorm])
  have hmemℓp (h : Lp 𝕜 2 μ) :
      ∀ s : Finset w₀, ∑ i ∈ s, ‖(h : Ω → 𝕜) ⟨i⟩‖ ^ (2 : ℝ) ≤ ‖h‖ ^ (2 : ℝ) := by
    intro s
    have heLp : ∫⁻ ω : Ω, ‖(h : Ω → 𝕜) ω‖ₑ ^ (2 : ℝ) ∂μ = ‖h‖ₑ ^ (2 : ℝ) := by
      have hnorm := MeasureTheory.Lp.eNorm_def h
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable h), ENNReal.toReal_ofNat] at hnorm
      calc
        ∫⁻ ω : Ω, ‖(h : Ω → 𝕜) ω‖ₑ ^ (2 : ℝ) ∂μ
            = ((∫⁻ ω : Ω, ‖(h : Ω → 𝕜) ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_mul]; norm_num
        _ = ‖h‖ₑ ^ (2 : ℝ) := by rw [← hnorm]
    have hle : ENNReal.ofReal (∑ i ∈ s, ‖(h : Ω → 𝕜) ⟨i⟩‖ ^ (2 : ℝ)) ≤ ‖h‖ₑ ^ (2 : ℝ) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      have hterm (i : w₀) :
          ENNReal.ofReal (‖(h : Ω → 𝕜) ⟨i⟩‖ ^ (2 : ℝ)) = ‖(h : Ω → 𝕜) ⟨i⟩‖ₑ ^ (2 : ℝ) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
      simp_rw [hterm]
      let emb : w₀ ↪ Ω := ⟨ULift.up, ULift.up_injective⟩
      calc
        ∑ i ∈ s, ‖(h : Ω → 𝕜) ⟨i⟩‖ₑ ^ (2 : ℝ)
            = ∑ ω ∈ s.map emb, ‖(h : Ω → 𝕜) ω‖ₑ ^ (2 : ℝ) :=
              (Finset.sum_map s emb (fun ω : Ω ↦ ‖(h : Ω → 𝕜) ω‖ₑ ^ (2 : ℝ))).symm
        _ ≤ ∑' ω : Ω, ‖(h : Ω → 𝕜) ω‖ₑ ^ (2 : ℝ) := sum_le_tsum (s.map emb)
        _ = ‖h‖ₑ ^ (2 : ℝ) := by rw [← lintegral_count, heLp]
    have hres := ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top) hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.toReal_rpow, toReal_eNorm] at hres
  let ofLpCount : Lp 𝕜 2 μ →L[𝕜] lp (fun _ : w₀ ↦ 𝕜) 2 :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ ⟨fun i ↦ (h : Ω → 𝕜) ⟨i⟩, memℓp_gen' (hmemℓp h)⟩
        map_add' := fun h₁ h₂ ↦ by ext i; exact ae_count (Lp.coeFn_add h₁ h₂) ⟨i⟩
        map_smul' := fun c h ↦ by ext i; exact ae_count (Lp.coeFn_smul c h) ⟨i⟩ }
      1
      (fun h ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
        set g : lp (fun _ : w₀ ↦ 𝕜) 2 := ⟨fun i ↦ (h : Ω → 𝕜) ⟨i⟩, memℓp_gen' (hmemℓp h)⟩
        have hsum : Summable (fun i : w₀ ↦ ‖g i‖ ^ (2 : ℝ)) :=
          (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp g)
        have htsum : ‖g‖ ^ (2 : ℝ) ≤ ‖h‖ ^ (2 : ℝ) := by
          have hlp := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
          rw [ENNReal.toReal_ofNat] at hlp
          rw [hlp]; exact hsum.tsum_le_of_sum_le (hmemℓp h)
        exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg h)
          (by simpa [Real.rpow_two, sq] using htsum))
  have hcomp_id : ofLpCount.comp toLpCount = ContinuousLinearMap.id 𝕜 _ := by
    ext f i; exact ae_count (MemLp.coeFn_toLp (hmemLp f).1) ⟨i⟩
  let bFwd : H₀ →L[𝕜] lp (fun _ : w₀ ↦ 𝕜) 2 := b.repr.toLinearIsometry.toContinuousLinearMap
  let bBwd : lp (fun _ : w₀ ↦ 𝕜) 2 →L[𝕜] H₀ := b.repr.symm.toLinearIsometry.toContinuousLinearMap
  let S' : E →L[𝕜] Lp 𝕜 2 μ := toLpCount.comp (bFwd.comp S₀)
  let R' : Lp 𝕜 2 μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) := R₀.comp (bBwd.comp ofLpCount)
  have hfac' : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T = R'.comp S' := by
    ext e ψ
    have hmid : ofLpCount (toLpCount (b.repr (S₀ e))) = b.repr (S₀ e) :=
      DFunLike.congr_fun hcomp_id (b.repr (S₀ e))
    simpa [S', R', bFwd, bBwd, hmid] using DFunLike.congr_fun (DFunLike.congr_fun hfac₀ e) ψ
  have hS'_le : ‖S'‖ₑ ≤ ‖S‖ₑ := by
    have htoLp : ‖toLpCount‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    have hbFwd : ‖bFwd‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr <|
        bFwd.opNorm_le_bound zero_le_one fun x ↦ by
          change ‖b.repr x‖ ≤ 1 * ‖x‖
          rw [one_mul, b.repr.norm_map]
    calc ‖S'‖ₑ ≤ ‖toLpCount‖ₑ * ‖bFwd.comp S₀‖ₑ := opENorm_comp_le _ _
      _ ≤ 1 * (‖bFwd‖ₑ * ‖S₀‖ₑ) := by gcongr; exact opENorm_comp_le _ _
      _ ≤ 1 * (1 * ‖S‖ₑ) := by gcongr
      _ = ‖S‖ₑ := by simp
  have hR'_le : ‖R'‖ₑ ≤ ‖R‖ₑ := by
    have h1 : ‖ofLpCount‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    have hbBwd : ‖bBwd‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr <|
        bBwd.opNorm_le_bound zero_le_one fun x ↦ by
          change ‖b.repr.symm x‖ ≤ 1 * ‖x‖
          rw [one_mul, b.repr.symm.norm_map]
    calc ‖R'‖ₑ ≤ ‖R₀‖ₑ * ‖bBwd.comp ofLpCount‖ₑ := opENorm_comp_le _ _
      _ ≤ ‖R‖ₑ * (‖bBwd‖ₑ * ‖ofLpCount‖ₑ) := by gcongr; exact opENorm_comp_le _ _
      _ ≤ ‖R‖ₑ * (1 * 1) := by gcongr
      _ = ‖R‖ₑ := by simp
  exact (factorableENorm_le_of_factorization 2 T μ S' R' hfac').trans (mul_le_mul' hS'_le hR'_le)

/-- **Kwapień–Lindenstrauss–Pełczyński quadratic domination theorem** (Pietsch §19.4): for a
complete target Banach space $F$ and $M \ge 0$, a bounded operator $T : E \to F$ satisfies
$\gamma_2(T) \le M$ if and only if for all finite families $x_1, \dots, x_n \in E$ and
$y_1, \dots, y_m \in E$ with $\sum_j |\varphi(y_j)|^2 \le \sum_i |\varphi(x_i)|^2$ for every
$\varphi \in E^*$, one has $\sum_j \|T y_j\|^2 \le M^2 \sum_i \|x_i\|^2$. -/
theorem factorableENorm_two_le_ofReal_iff_quadratic {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) {M : ℝ} (hM : 0 ≤ M) :
    T.factorableENorm 2 ≤ ENNReal.ofReal M ↔
      ∀ (n m : ℕ) (x : Fin n → E) (y : Fin m → E),
        (∀ φ : StrongDual 𝕜 E, ∑ j : Fin m, ‖φ (y j)‖ ^ 2 ≤ ∑ i : Fin n, ‖φ (x i)‖ ^ 2) →
        ∑ j : Fin m, ‖T (y j)‖ ^ 2 ≤ M ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  constructor
  · intro hle n m x y hφ
    have heps : ∀ ε : ℝ, 0 < ε →
        ∑ j : Fin m, ‖T (y j)‖ ^ 2 ≤ (M + ε) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by
      intro ε hε
      have hlt : T.factorableENorm 2 < ENNReal.ofReal (M + ε) :=
        hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      obtain ⟨_, ⟨Ω, ms, μ, S, R, hfac, rfl⟩, hSR⟩ := sInf_lt_iff.mp hlt
      have hSR_real : ‖S‖ * ‖R‖ ≤ M + ε := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg S)] at hSR
        exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hSR).le
      let V : Submodule 𝕜 (Lp 𝕜 2 μ) := Submodule.span 𝕜 (Set.range fun j : Fin m ↦ S (y j))
      have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
      let r := Module.finrank 𝕜 V
      let e : OrthonormalBasis (Fin r) 𝕜 V := stdOrthonormalBasis 𝕜 V
      have he_orth : Orthonormal 𝕜 (fun s : Fin r ↦ (e s : Lp 𝕜 2 μ)) :=
        e.orthonormal.comp_linearIsometry V.subtypeₗᵢ
      have hparseval : ∑ j : Fin m, ‖S (y j)‖ ^ 2 =
          ∑ s : Fin r, ∑ j : Fin m, ‖⟪(e s : Lp 𝕜 2 μ), S (y j)⟫_𝕜‖ ^ 2 := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simpa using (e.sum_sq_norm_inner_right ⟨S (y j), Submodule.subset_span ⟨j, rfl⟩⟩).symm
      have hdom : ∑ s : Fin r, ∑ j : Fin m, ‖⟪(e s : Lp 𝕜 2 μ), S (y j)⟫_𝕜‖ ^ 2 ≤
          ∑ s : Fin r, ∑ i : Fin n, ‖⟪(e s : Lp 𝕜 2 μ), S (x i)⟫_𝕜‖ ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ hφ ((innerSL 𝕜 (e s : Lp 𝕜 2 μ)).comp S)
      have hbessel : ∑ s : Fin r, ∑ i : Fin n, ‖⟪(e s : Lp 𝕜 2 μ), S (x i)⟫_𝕜‖ ^ 2 ≤
          ‖S‖ ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hSi : ‖S (x i)‖ ≤ ‖S‖ * ‖x i‖ := S.le_opNorm (x i)
        calc
          ∑ s : Fin r, ‖⟪(e s : Lp 𝕜 2 μ), S (x i)⟫_𝕜‖ ^ 2
              ≤ ‖S (x i)‖ ^ 2 := he_orth.sum_inner_products_le (S (x i))
          _ ≤ (‖S‖ * ‖x i‖) ^ 2 := by
            rw [sq, sq]; exact mul_le_mul hSi hSi (norm_nonneg _) (by positivity)
          _ = ‖S‖ ^ 2 * ‖x i‖ ^ 2 := mul_pow _ _ _
      calc
        ∑ j : Fin m, ‖T (y j)‖ ^ 2 ≤ ‖R‖ ^ 2 * ∑ j : Fin m, ‖S (y j)‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj : ‖T (y j)‖ ≤ ‖R‖ * ‖S (y j)‖ := by
            calc
              ‖T (y j)‖ = ‖NormedSpace.inclusionInDoubleDualLi 𝕜 (T (y j))‖ :=
                ((NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map (T (y j))).symm
              _ = ‖R (S (y j))‖ := congrArg norm (DFunLike.congr_fun hfac (y j))
              _ ≤ ‖R‖ * ‖S (y j)‖ := R.le_opNorm (S (y j))
          calc ‖T (y j)‖ ^ 2 ≤ (‖R‖ * ‖S (y j)‖) ^ 2 := by
                rw [sq, sq]; exact mul_le_mul hj hj (norm_nonneg _) (by positivity)
            _ = ‖R‖ ^ 2 * ‖S (y j)‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖R‖ ^ 2 * (‖S‖ ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2) := by
          gcongr; exact hparseval.le.trans (hdom.trans hbessel)
        _ = (‖S‖ * ‖R‖) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by ring
        _ ≤ (M + ε) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          rw [sq, sq]; exact mul_le_mul hSR_real hSR_real (by positivity) (by linarith)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set Sx := ∑ i : Fin n, ‖x i‖ ^ 2
    have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let ε : ℝ := min 1 (δ / ((2 * M + 1) * (Sx + 1)))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε_bound : (2 * M + ε) * ε * Sx ≤ δ := by
      have hmul : ε * ((2 * M + 1) * (Sx + 1)) ≤ δ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * M + 1) * (Sx + 1))).mp (min_le_right _ _)
      calc (2 * M + ε) * ε * Sx ≤ (2 * M + 1) * ε * (Sx + 1) := by gcongr; linarith
        _ = ε * ((2 * M + 1) * (Sx + 1)) := by ring
        _ ≤ δ := hmul
    calc ∑ j : Fin m, ‖T (y j)‖ ^ 2 ≤ (M + ε) ^ 2 * Sx := heps ε hε
      _ = M ^ 2 * Sx + (2 * M + ε) * ε * Sx := by ring
      _ ≤ M ^ 2 * Sx + δ := by linarith
  · intro hquad
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hT0 : T = 0 := by
        ext z
        have hz := hquad 1 1 (fun _ ↦ z) (fun _ ↦ z) (fun _ ↦ le_rfl)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hz
        exact norm_le_zero_iff.mp (nonneg_le_nonneg_of_sq_le_sq le_rfl (by simpa [sq] using hz))
      simp [hT0]
    · let qHat : E → (StrongDual 𝕜 E → ℝ) := fun z φ ↦ ‖φ z‖ ^ 2
      have hqHat_smul (c : 𝕜) (z : E) : qHat (c • z) = (‖c‖ ^ 2) • qHat z := by
        ext φ; simp [qHat, map_smul, mul_pow]
      have hqHat_para (u v : E) :
          qHat (u + v) + qHat (u - v) = (2 : ℝ) • qHat u + (2 : ℝ) • qHat v := by
        ext φ
        simp only [qHat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub]
        have hpara := parallelogram_law_with_norm 𝕜 (φ u) (φ v); linarith
      let 𝒲 : Submodule ℝ (StrongDual 𝕜 E → ℝ) :=
        { carrier := {f | ∃ (n m : ℕ) (x : Fin n → E) (y : Fin m → E),
            f = (∑ i : Fin n, qHat (x i)) - (∑ j : Fin m, qHat (y j))}
          zero_mem' := ⟨0, 0, Fin.elim0, Fin.elim0, by simp⟩
          add_mem' := by
            rintro _ _ ⟨n₁, m₁, x₁, y₁, rfl⟩ ⟨n₂, m₂, x₂, y₂, rfl⟩
            refine ⟨n₁ + n₂, m₁ + m₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
            ext φ; simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]; ring
          smul_mem' := by
            rintro c _ ⟨n, m, x, y, rfl⟩
            rcases le_or_gt 0 c with hc | hc
            · let s : 𝕜 := RCLike.ofReal (Real.sqrt c)
              have hs : ‖s‖ ^ 2 = c := by rw [RCLike.norm_ofReal, sq_abs, Real.sq_sqrt hc]
              refine ⟨n, m, fun i ↦ s • x i, fun j ↦ s • y j, ?_⟩
              ext φ; simp [hqHat_smul, hs, Finset.mul_sum, mul_sub]
            · let s : 𝕜 := RCLike.ofReal (Real.sqrt (-c))
              have hs : ‖s‖ ^ 2 = -c := by
                rw [RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (by linarith)]
              refine ⟨m, n, fun j ↦ s • y j, fun i ↦ s • x i, ?_⟩
              ext φ; simp only [hqHat_smul, hs, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
                smul_eq_mul, ← Finset.mul_sum]; ring }
      let U : 𝒲 → Set ℝ := fun w ↦
        {r : ℝ | ∃ (n m : ℕ) (x : Fin n → E) (y : Fin m → E),
          (∀ φ : StrongDual 𝕜 E,
            w.1 φ ≤ (∑ i : Fin n, ‖φ (x i)‖ ^ 2) - (∑ j : Fin m, ‖φ (y j)‖ ^ 2)) ∧
          r = M ^ 2 * (∑ i : Fin n, ‖x i‖ ^ 2) - (∑ j : Fin m, ‖T (y j)‖ ^ 2)}
      have hU_nonempty (w : 𝒲) : (U w).Nonempty := by
        obtain ⟨n, m, x, y, hw⟩ := w.2
        exact ⟨_, n, m, x, y, fun φ ↦ by simp [hw, qHat], rfl⟩
      have hU_bdd (w : 𝒲) : BddBelow (U w) := by
        obtain ⟨n₀, m₀, x₀, y₀, hw⟩ := w.2
        refine ⟨(∑ i : Fin n₀, ‖T (x₀ i)‖ ^ 2) - M ^ 2 * (∑ j : Fin m₀, ‖y₀ j‖ ^ 2), ?_⟩
        rintro r ⟨n, m, x, y, hle, rfl⟩
        have hdom : ∀ φ : StrongDual 𝕜 E,
            ∑ k : Fin (n₀ + m), ‖φ (Fin.append x₀ y k)‖ ^ 2 ≤
              ∑ l : Fin (n + m₀), ‖φ (Fin.append x y₀ l)‖ ^ 2 := by
          intro φ; have hφ := hle φ
          have hwφ : w.1 φ = (∑ i, ‖φ (x₀ i)‖ ^ 2) - (∑ j, ‖φ (y₀ j)‖ ^ 2) := by
            simp [hw, qHat]
          simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]; linarith
        have hq := hquad (n + m₀) (n₀ + m) (Fin.append x y₀) (Fin.append x₀ y) hdom
        simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hq; linarith
      let N : 𝒲 → ℝ := fun w ↦ sInf (U w)
      have hN_hom_le (c : ℝ) (hc : 0 < c) (w : 𝒲) : N (c • w) ≤ c * N w := by
        have h_all : ∀ r ∈ U w, N (c • w) ≤ c * r := by
          rintro r ⟨n, m, x, y, hle, rfl⟩
          let s : 𝕜 := RCLike.ofReal (Real.sqrt c)
          have hs : ‖s‖ ^ 2 = c := by rw [RCLike.norm_ofReal, sq_abs, Real.sq_sqrt hc.le]
          refine csInf_le (hU_bdd (c • w))
            ⟨n, m, fun i ↦ s • x i, fun j ↦ s • y j, fun φ ↦ ?_, ?_⟩
          · have hφ := mul_le_mul_of_nonneg_left (hle φ) hc.le
            have hterm (z : E) : ‖φ (s • z)‖ ^ 2 = c * ‖φ z‖ ^ 2 := by
              rw [map_smul, norm_smul, mul_pow, hs]
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, hterm,
              ← Finset.mul_sum]; linarith
          · simp only [map_smul, norm_smul, mul_pow, hs, ← Finset.mul_sum]; ring
        have hdiv : c⁻¹ * N (c • w) ≤ N w :=
          le_csInf (hU_nonempty w) fun r hr ↦ by
            have hcr := mul_le_mul_of_nonneg_left (h_all r hr) (inv_nonneg.mpr hc.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hcr
        calc N (c • w) = c * (c⁻¹ * N (c • w)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
          _ ≤ c * N w := mul_le_mul_of_nonneg_left hdiv hc.le
      have hN_hom (c : ℝ) (hc : 0 < c) (w : 𝒲) : N (c • w) = c * N w := by
        refine le_antisymm (hN_hom_le c hc w) ?_
        have hinv := mul_le_mul_of_nonneg_left (hN_hom_le c⁻¹ (inv_pos.mpr hc) (c • w)) hc.le
        rwa [inv_smul_smul₀ hc.ne', ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hinv
      have hN_add (w₁ w₂ : 𝒲) : N (w₁ + w₂) ≤ N w₁ + N w₂ := by
        have h_pair : ∀ r₁ ∈ U w₁, ∀ r₂ ∈ U w₂, N (w₁ + w₂) ≤ r₁ + r₂ := by
          rintro r₁ ⟨n₁, m₁, x₁, y₁, h₁, rfl⟩ r₂ ⟨n₂, m₂, x₂, y₂, h₂, rfl⟩
          refine csInf_le (hU_bdd (w₁ + w₂))
            ⟨n₁ + n₂, m₁ + m₂, Fin.append x₁ x₂, Fin.append y₁ y₂, fun φ ↦ ?_, ?_⟩
          · have hadd := add_le_add (h₁ φ) (h₂ φ)
            simp only [Submodule.coe_add, Pi.add_apply, Fin.sum_univ_add,
              Fin.append_left, Fin.append_right]; linarith
          · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]; ring
        have h_step : ∀ r₁ ∈ U w₁, N (w₁ + w₂) - r₁ ≤ N w₂ := fun r₁ hr₁ ↦
          le_csInf (hU_nonempty w₂) fun r₂ hr₂ ↦ sub_le_iff_le_add'.mpr (h_pair r₁ hr₁ r₂ hr₂)
        have h_final : N (w₁ + w₂) - N w₂ ≤ N w₁ :=
          le_csInf (hU_nonempty w₁) fun r₁ hr₁ ↦ sub_le_comm.mp (h_step r₁ hr₁)
        linarith
      have hN_zero : 0 ≤ N 0 := by
        refine le_csInf (hU_nonempty 0) ?_
        rintro r ⟨n, m, x, y, hle, rfl⟩
        have hdom : ∀ φ : StrongDual 𝕜 E, ∑ j : Fin m, ‖φ (y j)‖ ^ 2 ≤ ∑ i : Fin n, ‖φ (x i)‖ ^ 2 :=
          fun φ ↦ by have hleφ := hle φ; simp at hleφ; linarith
        linarith [hquad n m x y hdom]
      obtain ⟨L₀, -, hL₀_le⟩ := exists_extension_of_le_sublinear (⟨⊥, 0⟩ : 𝒲 →ₗ.[ℝ] ℝ)
        N hN_hom hN_add (fun x ↦ by
          have hx : (x : 𝒲) = 0 := (Submodule.mem_bot ℝ).mp x.2
          simp [hx, hN_zero])
      let wOf : E → 𝒲 := fun z ↦ ⟨qHat z, ⟨1, 0, fun _ ↦ z, Fin.elim0, by ext φ; simp⟩⟩
      let q : E → ℝ := fun z ↦ M⁻¹ ^ 2 * L₀ (wOf z)
      have hTz_le (z : E) : ‖T z‖ ^ 2 ≤ M ^ 2 * q z := by
        have hmem : -(‖T z‖ ^ 2) ∈ U (-wOf z) :=
          ⟨0, 1, Fin.elim0, fun _ ↦ z, fun φ ↦ by simp [wOf, qHat], by simp⟩
        have h1 : -L₀ (wOf z) ≤ -(‖T z‖ ^ 2) :=
          (map_neg L₀ (wOf z)).symm ▸ (hL₀_le (-wOf z)).trans (csInf_le (hU_bdd (-wOf z)) hmem)
        have h2 : M ^ 2 * q z = L₀ (wOf z) := by
          dsimp [q]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hM_pos.ne', one_pow, one_mul]
        linarith
      have hq_nonneg (z : E) : 0 ≤ q z :=
        nonneg_of_mul_nonneg_right ((sq_nonneg ‖T z‖).trans (hTz_le z)) (pow_pos hM_pos 2)
      have hq_le (z : E) : q z ≤ ‖z‖ ^ 2 := by
        have h1 : L₀ (wOf z) ≤ M ^ 2 * ‖z‖ ^ 2 := (hL₀_le (wOf z)).trans <|
          csInf_le (hU_bdd (wOf z))
            ⟨1, 0, fun _ ↦ z, Fin.elim0, fun φ ↦ by simp [wOf, qHat], by simp⟩
        calc q z = M⁻¹ ^ 2 * L₀ (wOf z) := rfl
          _ ≤ M⁻¹ ^ 2 * (M ^ 2 * ‖z‖ ^ 2) := by gcongr
          _ = (M⁻¹ * M) ^ 2 * ‖z‖ ^ 2 := by ring
          _ = ‖z‖ ^ 2 := by rw [inv_mul_cancel₀ hM_pos.ne', one_pow, one_mul]
      have hq_smul (c : 𝕜) (z : E) : q (c • z) = ‖c‖ ^ 2 * q z := by
        have hw : wOf (c • z) = (‖c‖ ^ 2) • wOf z := by ext1; exact hqHat_smul c z
        dsimp [q]; rw [hw, map_smul, smul_eq_mul]; ring
      have hq_para (u v : E) : q (u + v) + q (u - v) = 2 * (q u + q v) := by
        have hw : wOf (u + v) + wOf (u - v) = (2 : ℝ) • wOf u + (2 : ℝ) • wOf v := by
          ext1; exact hqHat_para u v
        have hL := congrArg L₀ hw
        simp only [map_add, map_smul, smul_eq_mul] at hL
        calc q (u + v) + q (u - v) = M⁻¹ ^ 2 * (L₀ (wOf (u + v)) + L₀ (wOf (u - v))) := by
              dsimp [q]; ring
          _ = M⁻¹ ^ 2 * (2 * L₀ (wOf u) + 2 * L₀ (wOf v)) := by rw [hL]
          _ = 2 * (q u + q v) := by dsimp [q]; ring
      let _ : Norm (QuadPreHilbert (𝕜 := 𝕜) E q) := ⟨fun x ↦ Real.sqrt (q x.val)⟩
      let scCore : SeminormedSpace.Core 𝕜 (QuadPreHilbert (𝕜 := 𝕜) E q) :=
        { norm_nonneg := fun _ ↦ Real.sqrt_nonneg _
          norm_smul := fun c x ↦ by
            change Real.sqrt (q (c • x.val)) = ‖c‖ * Real.sqrt (q x.val)
            rw [hq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
          norm_triangle := fun x y ↦ quad_tri_ineq hq_nonneg hq_smul hq_para x.val y.val }
      let _ : SeminormedAddCommGroup (QuadPreHilbert (𝕜 := 𝕜) E q) :=
        SeminormedAddCommGroup.ofCore scCore
      let _ : NormedSpace 𝕜 (QuadPreHilbert (𝕜 := 𝕜) E q) :=
        { norm_smul_le := fun c x ↦ le_of_eq (scCore.norm_smul c x) }
      let Q := SeparationQuotient (QuadPreHilbert (𝕜 := 𝕜) E q)
      have hQ_para (u v : Q) :
          ‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ = 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖) := by
        rcases SeparationQuotient.surjective_mk u with ⟨u₀, rfl⟩
        rcases SeparationQuotient.surjective_mk v with ⟨v₀, rfl⟩
        rw [← SeparationQuotient.mk_add, ← SeparationQuotient.mk_sub,
          SeparationQuotient.norm_mk, SeparationQuotient.norm_mk,
          SeparationQuotient.norm_mk, SeparationQuotient.norm_mk]
        change Real.sqrt (q (u₀.val + v₀.val)) * Real.sqrt (q (u₀.val + v₀.val)) +
            Real.sqrt (q (u₀.val - v₀.val)) * Real.sqrt (q (u₀.val - v₀.val)) =
          2 * (Real.sqrt (q u₀.val) * Real.sqrt (q u₀.val) +
            Real.sqrt (q v₀.val) * Real.sqrt (q v₀.val))
        rw [Real.mul_self_sqrt (hq_nonneg _), Real.mul_self_sqrt (hq_nonneg _),
          Real.mul_self_sqrt (hq_nonneg _), Real.mul_self_sqrt (hq_nonneg _)]
        exact hq_para u₀.val v₀.val
      let _ : InnerProductSpace 𝕜 Q := InnerProductSpace.ofNorm 𝕜 hQ_para
      let H₀ : Type v := UniformSpace.Completion Q
      let toPre : E →L[𝕜] QuadPreHilbert (𝕜 := 𝕜) E q :=
        LinearMap.mkContinuous
          { toFun := fun z ↦ ⟨z⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          1 (fun z ↦ by
            rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
            exact Real.sqrt_le_iff.mpr ⟨norm_nonneg z, hq_le z⟩)
      let S : E →L[𝕜] H₀ := (UniformSpace.Completion.toComplL (α := Q) (S := 𝕜)).comp
        ((SeparationQuotient.mkCLM 𝕜 (QuadPreHilbert (𝕜 := 𝕜) E q)).comp toPre)
      have hS_le : ‖S‖ₑ ≤ 1 := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_one.mpr (S.opNorm_le_bound zero_le_one fun z ↦ ?_)
        rw [one_mul]
        have hSz : ‖S z‖ = Real.sqrt (q z) := by
          change ‖((SeparationQuotient.mk (⟨z⟩ : QuadPreHilbert (𝕜 := 𝕜) E q) : Q) : H₀)‖ =
            Real.sqrt (q z)
          rw [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk]; rfl
        rw [hSz]; exact Real.sqrt_le_iff.mpr ⟨norm_nonneg z, hq_le z⟩
      have hT_sep : ∀ x y : QuadPreHilbert (𝕜 := 𝕜) E q, Inseparable x y → T x.val = T y.val := by
        intro x y hxy
        have hdist : ‖x - y‖ = 0 := by rw [← dist_eq_norm_sub]; exact hxy.dist_eq_zero
        have hq0 : q (x.val - y.val) = 0 := by
          have hsq := congrArg (· ^ 2) hdist
          change Real.sqrt (q (x.val - y.val)) ^ 2 = 0 ^ 2 at hsq
          rwa [Real.sq_sqrt (hq_nonneg _), zero_pow (by decide)] at hsq
        have hTsub : ‖T (x.val - y.val)‖ = 0 := by
          have hle0 : ‖T (x.val - y.val)‖ ^ 2 ≤ 0 := by simpa [hq0] using hTz_le (x.val - y.val)
          exact norm_le_zero_iff.mp (nonneg_le_nonneg_of_sq_le_sq le_rfl (by simpa [sq] using hle0))
        rw [map_sub, norm_eq_zero, sub_eq_zero] at hTsub; exact hTsub
      let R_pre : Q →L[𝕜] F :=
        LinearMap.mkContinuous
          { toFun := SeparationQuotient.lift (fun x : QuadPreHilbert (𝕜 := 𝕜) E q ↦ T x.val) hT_sep
            map_add' := fun u v ↦ by
              rcases SeparationQuotient.surjective_mk u with ⟨x, rfl⟩
              rcases SeparationQuotient.surjective_mk v with ⟨y, rfl⟩
              rw [← SeparationQuotient.mk_add, SeparationQuotient.lift_mk,
                SeparationQuotient.lift_mk, SeparationQuotient.lift_mk]
              exact map_add T x.val y.val
            map_smul' := fun c u ↦ by
              rcases SeparationQuotient.surjective_mk u with ⟨x, rfl⟩
              rw [← SeparationQuotient.mk_smul, SeparationQuotient.lift_mk,
                SeparationQuotient.lift_mk]
              exact map_smul T c x.val }
          M
          (fun u ↦ by
            rcases SeparationQuotient.surjective_mk u with ⟨x, rfl⟩
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [SeparationQuotient.lift_mk, SeparationQuotient.norm_mk]
            change ‖T x.val‖ ≤ M * Real.sqrt (q x.val)
            calc ‖T x.val‖ = Real.sqrt (‖T x.val‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (M ^ 2 * q x.val) := Real.sqrt_le_sqrt (hTz_le x.val)
              _ = M * Real.sqrt (q x.val) := by
                rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_pos.le])
      let R_ext : H₀ →L[𝕜] F := R_pre.fromCompletion
      have hR_pre_le : ‖R_pre‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM_pos.le _
      have hR_ext_norm : ‖R_ext‖ ≤ M := by
        refine R_ext.opNorm_le_bound hM_pos.le fun h ↦ ?_
        refine UniformSpace.Completion.induction_on h
          (isClosed_le (by fun_prop) (by fun_prop)) fun u ↦ ?_
        rw [R_pre.fromCompletion_apply_coe u, UniformSpace.Completion.norm_coe]
        exact (R_pre.le_opNorm u).trans (mul_le_mul_of_nonneg_right hR_pre_le (norm_nonneg u))
      let R : H₀ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) :=
        (NormedSpace.inclusionInDoubleDual 𝕜 F).comp R_ext
      have hR_le : ‖R‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (R.opNorm_le_bound hM_pos.le fun h ↦ ?_)
        calc ‖NormedSpace.inclusionInDoubleDual 𝕜 F (R_ext h)‖ ≤ ‖R_ext h‖ :=
              NormedSpace.double_dual_bound 𝕜 F (R_ext h)
          _ ≤ ‖R_ext‖ * ‖h‖ := R_ext.le_opNorm h
          _ ≤ M * ‖h‖ := by gcongr
      have hfac : (NormedSpace.inclusionInDoubleDual 𝕜 F).comp T = R.comp S := by
        ext z ψ
        have hRz : R_ext (S z) = T z := by
          change R_pre.fromCompletion
            ((SeparationQuotient.mk (⟨z⟩ : QuadPreHilbert (𝕜 := 𝕜) E q) : Q) : H₀) = T z
          rw [R_pre.fromCompletion_apply_coe]; exact SeparationQuotient.lift_mk hT_sep ⟨z⟩
        simp [R, hRz]
      calc T.factorableENorm 2 ≤ ‖S‖ₑ * ‖R‖ₑ := factorableENorm_two_le_of_hilbert T S R hfac
        _ ≤ 1 * ENNReal.ofReal M := mul_le_mul' hS_le hR_le
        _ = ENNReal.ofReal M := one_mul _

/-- Subadditivity of the $2$-factorable gauge into any complete Banach space $F$. -/
theorem factorableENorm_two_add_le {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (S T : E →L[𝕜] F) :
    (S + T).factorableENorm 2 ≤ S.factorableENorm 2 + T.factorableENorm 2 := by
  by_cases hS : S.factorableENorm 2 = ∞; · simp [hS]
  by_cases hT : T.factorableENorm 2 = ∞; · simp [hT]
  set a := (S.factorableENorm 2).toReal; set b := (T.factorableENorm 2).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg; have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hSa : S.factorableENorm 2 ≤ ENNReal.ofReal a := by rw [ENNReal.ofReal_toReal hS]
  have hTb : T.factorableENorm 2 ≤ ENNReal.ofReal b := by rw [ENNReal.ofReal_toReal hT]
  rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_add ha hb]
  refine (factorableENorm_two_le_ofReal_iff_quadratic (S + T) (add_nonneg ha hb)).mpr ?_
  intro n m x y hφ
  have hqS := (factorableENorm_two_le_ofReal_iff_quadratic S ha).mp hSa n m x y hφ
  have hqT := (factorableENorm_two_le_ofReal_iff_quadratic T hb).mp hTb n m x y hφ
  have hsq (w : Fin m → F) : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ j : Fin m, ‖w j‖ ^ 2 := by
    have hw := congrArg (· ^ (2 : ℝ)) (PiLp.norm_eq_sum (p := 2) (by norm_num) (WithLp.toLp 2 w))
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hw
    simpa [Real.rpow_two] using hw
  let u : PiLp 2 (fun _ : Fin m ↦ F) := WithLp.toLp 2 (fun j ↦ S (y j))
  let v : PiLp 2 (fun _ : Fin m ↦ F) := WithLp.toLp 2 (fun j ↦ T (y j))
  set K := Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
  have hK_sq : K ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hu : ‖u‖ ≤ a * K := nonneg_le_nonneg_of_sq_le_sq (mul_nonneg ha (Real.sqrt_nonneg _))
    (by rw [← sq, ← sq, mul_pow, hK_sq, hsq]; exact hqS)
  have hv : ‖v‖ ≤ b * K := nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hb (Real.sqrt_nonneg _))
    (by rw [← sq, ← sq, mul_pow, hK_sq, hsq]; exact hqT)
  have huv : ‖u + v‖ ≤ (a + b) * K :=
    (norm_add_le u v).trans ((add_le_add hu hv).trans_eq (add_mul a b K).symm)
  have huv_eq : u + v = WithLp.toLp 2 (fun j ↦ (S + T) (y j)) := rfl
  calc
    ∑ j : Fin m, ‖(S + T) (y j)‖ ^ 2 = ‖u + v‖ ^ 2 := by
      rw [huv_eq, hsq]
    _ ≤ ((a + b) * K) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul huv huv (norm_nonneg _) (by positivity)
    _ = (a + b) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by rw [mul_pow, hK_sq]

/-- Lower semicontinuity of `factorableENorm 2` on `E →L[𝕜] F` for complete `F`. -/
theorem lowerSemicontinuous_factorableENorm_two {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    LowerSemicontinuous (factorableENorm 2 : (E →L[𝕜] F) → ℝ≥0∞) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c = ∞
  · subst hc; convert isClosed_univ; ext T; simp
  · have hpre : (factorableENorm 2 : (E →L[𝕜] F) → ℝ≥0∞) ⁻¹' Set.Iic c =
        ⋂ (n : ℕ) (m : ℕ) (x : Fin n → E) (y : Fin m → E)
          (_ : ∀ φ : StrongDual 𝕜 E, ∑ j : Fin m, ‖φ (y j)‖ ^ 2 ≤ ∑ i : Fin n, ‖φ (x i)‖ ^ 2),
          {T : E →L[𝕜] F | ∑ j : Fin m, ‖T (y j)‖ ^ 2 ≤ c.toReal ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2} := by
      ext T
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
      conv_lhs => rw [← ENNReal.ofReal_toReal hc]
      exact factorableENorm_two_le_ofReal_iff_quadratic T ENNReal.toReal_nonneg
    rw [hpre]
    refine isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const

end FactorableTwo

end ContinuousLinearMap

namespace NormedSpace.BanachOperatorIdeal

/-- Pietsch's Banach operator ideal $\Gamma_2$ of $2$-factorable (Hilbert-factorable) operators. -/
def factorableTwo (𝕜 : Type u) [RCLike 𝕜] : NormedSpace.BanachOperatorIdeal.{u, v} 𝕜 :=
  ofLowerSemicontinuous
    (fun T ↦ T.factorableENorm 2)
    (fun S T ↦ ContinuousLinearMap.factorableENorm_two_add_le S T)
    (fun c T ↦ ContinuousLinearMap.factorableENorm_smul 2 c T)
    (fun T ↦ ContinuousLinearMap.enorm_le_factorableENorm 2 T)
    (fun φ y ↦ ContinuousLinearMap.factorableENorm_smulRight 2 φ y)
    (fun A T B ↦ ContinuousLinearMap.factorableENorm_comp_comp_le 2 A T B)
    (fun _ _ _ _ _ _ _ _ ↦ ContinuousLinearMap.lowerSemicontinuous_factorableENorm_two)

@[simp]
theorem factorableTwo_enorm {𝕜 : Type u} [RCLike 𝕜]
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    (factorableTwo.{u, v} 𝕜).enorm T = T.factorableENorm 2 := by rfl

end NormedSpace.BanachOperatorIdeal
