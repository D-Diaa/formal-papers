module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Analysis.Harmonic.Muckenhoupt.Hierarchy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Quasisymmetric Embeddings, Real-Line Welding Classes, and Planar Curves

Foundational analytic and geometric predicates for quasisymmetric and asymptotically symmetric
mappings between metric spaces, Muckenhoupt $A_\infty$ weights, the real-line homeomorphism
hierarchy $\mathrm{SS}(\mathbb{R}) \subseteq \mathrm{SQS}(\mathbb{R}) \cap \mathrm{S}(\mathbb{R})
\subseteq \mathrm{QS}(\mathbb{R})$, and unbounded planar curve classes.

## Main declarations

- **Metric-space embeddings**: `Metric.IsDistortionFun`, `Metric.IsQuasisymmetricWith`,
  `Metric.isQuasisymmetricWith_iff_div`, `Metric.IsQuasisymmetric`,
  `Metric.IsWeaklyQuasisymmetricWith`, `Metric.IsWeaklyQuasisymmetric`,
  `Metric.IsQuasisymmetric.isWeaklyQuasisymmetric`, `Metric.IsAsymptoticallySymmetric`,
  `Metric.IsWeaklyAsymptoticallySymmetric`,
  `Metric.IsAsymptoticallySymmetric.isWeaklyAsymptoticallySymmetric`,
  `Metric.isAsymptoticallySymmetric_id`, `Metric.not_isWeaklyQuasisymmetric_exp`.
- **Muckenhoupt $A_\infty$ weights**: `MeasureTheory.IsMuckenhouptAInfty`,
  `MeasureTheory.IsMuckenhouptAp.isMuckenhouptAInfty`, `MeasureTheory.isMuckenhouptAInfty_const`,
  `MeasureTheory.not_isMuckenhouptAInfty_zero`.
- **Real-line classes `QS(ℝ)`, `S(ℝ)`, `SQS(ℝ)`, `SS(ℝ)`**: `Real.IsIncreasingHomeo`,
  `Real.IsQuasisymmetricHomeoWith`, `Real.isQuasisymmetricHomeoWith_iff_div`,
  `Real.IsQuasisymmetricHomeo`, `Real.IsSymmetricHomeo`, `Real.IsLocallyACWithDeriv`,
  `Real.IsStronglyQuasisymmetricHomeo`, `Real.IsStronglySymmetricHomeo`,
  `Real.IsStronglySymmetricHomeo.isStronglyQuasisymmetricHomeo`,
  `Real.IsStronglySymmetricHomeo.isSymmetricHomeo`, `Real.isStronglySymmetricHomeo_id`,
  `Real.not_isQuasisymmetricHomeo_exp`.
- **Planar curve geometry**: `Complex.IsUnboundedJordanParam`, `Complex.IsQuasicircleUnbounded`,
  `Complex.IsAsymptoticallyConformalParam`, `Complex.IsLocallyRectifiableParam`,
  `Complex.IsChordArcParam`, `Complex.IsAsymptoticallySmoothParam`,
  `Complex.IsAsymptoticallySmoothParam.isAsymptoticallyConformalParam`,
  `Complex.isQuasicircleUnbounded_realAxis`, `Complex.isAsymptoticallySmoothParam_ofReal`,
  `Complex.isChordArcParam_ofReal`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Metric-Space Quasisymmetric and Asymptotically Symmetric Embeddings -/

namespace Metric

section Quasisymmetric

/-- A *distortion function* `η : ℝ → ℝ` is continuous and strictly increasing on `[0, ∞)`, with
`η 0 = 0` and `η t → ∞` as `t → ∞`. -/
def IsDistortionFun (η : ℝ → ℝ) : Prop :=
  ContinuousOn η (Set.Ici 0) ∧ StrictMonoOn η (Set.Ici 0) ∧ η 0 = 0 ∧
    Filter.Tendsto η Filter.atTop Filter.atTop

lemma isDistortionFun_def (η : ℝ → ℝ) :
    IsDistortionFun η = (ContinuousOn η (Set.Ici 0) ∧ StrictMonoOn η (Set.Ici 0) ∧ η 0 = 0 ∧
      Filter.Tendsto η Filter.atTop Filter.atTop) := rfl

@[simp, grind =]
lemma isDistortionFun_iff {η : ℝ → ℝ} :
    IsDistortionFun η ↔ ContinuousOn η (Set.Ici 0) ∧ StrictMonoOn η (Set.Ici 0) ∧ η 0 = 0 ∧
      Filter.Tendsto η Filter.atTop Filter.atTop := Iff.rfl

/-- A distortion function is strictly positive on `(0, ∞)`. -/
theorem IsDistortionFun.pos {η : ℝ → ℝ} (hη : IsDistortionFun η) {t : ℝ} (ht : 0 < t) :
    0 < η t := by
  rw [← hη.2.2.1]; exact hη.2.1 Set.self_mem_Ici ht.le ht

/-- A distortion function is nonnegative on `[0, ∞)`. -/
theorem IsDistortionFun.nonneg {η : ℝ → ℝ} (hη : IsDistortionFun η) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ η t := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact hη.2.2.1.ge
  · exact (hη.pos hpos).le

/-- Positive witness: `id : ℝ → ℝ` is a distortion function. -/
theorem isDistortionFun_id : IsDistortionFun id :=
  ⟨continuousOn_id, strictMono_id.strictMonoOn _, rfl, tendsto_id⟩

/-- Negative witness: the zero map is not a distortion function. -/
theorem not_isDistortionFun_zero : ¬ IsDistortionFun (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.pos zero_lt_one)

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A map `f : X → Y` between metric spaces is *`η`-quasisymmetric* if `η` is a distortion
function, `f` is a topological embedding, and `dist x a ≤ t * dist x b` implies
`dist (f x) (f a) ≤ η t * dist (f x) (f b)` for all `x, a, b ∈ X` and `t > 0` with `x ≠ b`. -/
def IsQuasisymmetricWith (η : ℝ → ℝ) (f : X → Y) : Prop :=
  IsDistortionFun η ∧ Topology.IsEmbedding f ∧
    ∀ x a b : X, ∀ t : ℝ, 0 < t → x ≠ b → dist x a ≤ t * dist x b →
      dist (f x) (f a) ≤ η t * dist (f x) (f b)

lemma isQuasisymmetricWith_def (η : ℝ → ℝ) (f : X → Y) :
    IsQuasisymmetricWith η f = (IsDistortionFun η ∧ Topology.IsEmbedding f ∧
      ∀ x a b : X, ∀ t : ℝ, 0 < t → x ≠ b → dist x a ≤ t * dist x b →
        dist (f x) (f a) ≤ η t * dist (f x) (f b)) := rfl

@[simp, grind =]
lemma isQuasisymmetricWith_iff {η : ℝ → ℝ} {f : X → Y} :
    IsQuasisymmetricWith η f ↔ IsDistortionFun η ∧ Topology.IsEmbedding f ∧
      ∀ x a b : X, ∀ t : ℝ, 0 < t → x ≠ b → dist x a ≤ t * dist x b →
        dist (f x) (f a) ≤ η t * dist (f x) (f b) := Iff.rfl

/-- Exact ratio characterization of `Metric.IsQuasisymmetricWith` (guarded by `x ≠ b`). -/
theorem isQuasisymmetricWith_iff_div {η : ℝ → ℝ} {f : X → Y} :
    IsQuasisymmetricWith η f ↔ IsDistortionFun η ∧ Topology.IsEmbedding f ∧
      ∀ x a b : X, ∀ t : ℝ, 0 < t → x ≠ b →
        dist x a / dist x b ≤ t → dist (f x) (f a) / dist (f x) (f b) ≤ η t := by
  refine and_congr_right fun _ ↦ and_congr_right fun hemb ↦ ?_
  refine forall₅_congr fun x a b t _ ↦ imp_congr_right fun hxb ↦ ?_
  rw [div_le_iff₀ (dist_pos.mpr hxb), div_le_iff₀ (dist_pos.mpr (hemb.injective.ne hxb))]

/-- A map `f : X → Y` between metric spaces is *quasisymmetric* if it is `η`-quasisymmetric for
some distortion function `η`. -/
def IsQuasisymmetric (f : X → Y) : Prop := ∃ η, IsQuasisymmetricWith η f

lemma isQuasisymmetric_def (f : X → Y) : IsQuasisymmetric f = ∃ η, IsQuasisymmetricWith η f := rfl

@[simp, grind =]
lemma isQuasisymmetric_iff {f : X → Y} : IsQuasisymmetric f ↔ ∃ η, IsQuasisymmetricWith η f :=
  Iff.rfl

/-- Any `η`-quasisymmetric map is quasisymmetric. -/
theorem IsQuasisymmetricWith.isQuasisymmetric {η : ℝ → ℝ} {f : X → Y}
    (h : IsQuasisymmetricWith η f) : IsQuasisymmetric f := ⟨η, h⟩

/-- Every quasisymmetric map is a topological embedding. -/
theorem IsQuasisymmetric.isEmbedding {f : X → Y} (h : IsQuasisymmetric f) :
    Topology.IsEmbedding f := h.elim fun _ hη ↦ hη.2.1

/-- A map `f : X → Y` between metric spaces is *weakly `H`-quasisymmetric* if `1 ≤ H`, `f` is a
topological embedding, and `dist x a ≤ dist x b` implies `dist (f x) (f a) ≤ H * dist (f x) (f b)`
for all `x, a, b ∈ X`. -/
def IsWeaklyQuasisymmetricWith (H : ℝ) (f : X → Y) : Prop :=
  1 ≤ H ∧ Topology.IsEmbedding f ∧
    ∀ x a b : X, dist x a ≤ dist x b → dist (f x) (f a) ≤ H * dist (f x) (f b)

lemma isWeaklyQuasisymmetricWith_def (H : ℝ) (f : X → Y) :
    IsWeaklyQuasisymmetricWith H f = (1 ≤ H ∧ Topology.IsEmbedding f ∧
      ∀ x a b : X, dist x a ≤ dist x b → dist (f x) (f a) ≤ H * dist (f x) (f b)) := rfl

@[simp, grind =]
lemma isWeaklyQuasisymmetricWith_iff {H : ℝ} {f : X → Y} :
    IsWeaklyQuasisymmetricWith H f ↔ 1 ≤ H ∧ Topology.IsEmbedding f ∧
      ∀ x a b : X, dist x a ≤ dist x b → dist (f x) (f a) ≤ H * dist (f x) (f b) := Iff.rfl

/-- A map `f : X → Y` between metric spaces is *weakly quasisymmetric* if it is weakly
`H`-quasisymmetric for some `H ≥ 1`. -/
def IsWeaklyQuasisymmetric (f : X → Y) : Prop := ∃ H, IsWeaklyQuasisymmetricWith H f

lemma isWeaklyQuasisymmetric_def (f : X → Y) :
    IsWeaklyQuasisymmetric f = ∃ H, IsWeaklyQuasisymmetricWith H f := rfl

@[simp, grind =]
lemma isWeaklyQuasisymmetric_iff {f : X → Y} :
    IsWeaklyQuasisymmetric f ↔ ∃ H, IsWeaklyQuasisymmetricWith H f := Iff.rfl

/-- Any weakly `H`-quasisymmetric map is weakly quasisymmetric. -/
theorem IsWeaklyQuasisymmetricWith.isWeaklyQuasisymmetric {H : ℝ} {f : X → Y}
    (h : IsWeaklyQuasisymmetricWith H f) : IsWeaklyQuasisymmetric f := ⟨H, h⟩

/-- Every quasisymmetric embedding is weakly quasisymmetric. -/
theorem IsQuasisymmetric.isWeaklyQuasisymmetric {f : X → Y} (h : IsQuasisymmetric f) :
    IsWeaklyQuasisymmetric f := by
  obtain ⟨η, _, hemb, hqs⟩ := h
  refine ⟨max 1 (η 1), le_max_left _ _, hemb, fun x a b hab ↦ ?_⟩
  by_cases hxb : x = b
  · subst hxb; have hxa : x = a := dist_le_zero.mp (by simpa using hab); subst hxa; simp
  · exact (hqs x a b 1 zero_lt_one hxb (by simpa using hab)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- A map `f : X → Y` between metric spaces is *asymptotically symmetric* if it is quasisymmetric
and for every `ε > 0` and `t > 0` there exists `δ > 0` such that whenever `x, a, b ∈ ball c δ`
with `x ≠ b` and `dist x a ≤ t * dist x b`, then
`dist (f x) (f a) ≤ (1 + ε) * t * dist (f x) (f b)`. -/
def IsAsymptoticallySymmetric (f : X → Y) : Prop :=
  IsQuasisymmetric f ∧
    ∀ ε > 0, ∀ t > 0, ∃ δ > 0, ∀ c : X, ∀ x ∈ Metric.ball c δ, ∀ a ∈ Metric.ball c δ,
      ∀ b ∈ Metric.ball c δ, x ≠ b → dist x a ≤ t * dist x b →
        dist (f x) (f a) ≤ (1 + ε) * t * dist (f x) (f b)

lemma isAsymptoticallySymmetric_def (f : X → Y) :
    IsAsymptoticallySymmetric f = (IsQuasisymmetric f ∧
      ∀ ε > 0, ∀ t > 0, ∃ δ > 0, ∀ c : X, ∀ x ∈ Metric.ball c δ, ∀ a ∈ Metric.ball c δ,
        ∀ b ∈ Metric.ball c δ, x ≠ b → dist x a ≤ t * dist x b →
          dist (f x) (f a) ≤ (1 + ε) * t * dist (f x) (f b)) := rfl

@[simp, grind =]
lemma isAsymptoticallySymmetric_iff {f : X → Y} :
    IsAsymptoticallySymmetric f ↔ IsQuasisymmetric f ∧
      ∀ ε > 0, ∀ t > 0, ∃ δ > 0, ∀ c : X, ∀ x ∈ Metric.ball c δ, ∀ a ∈ Metric.ball c δ,
        ∀ b ∈ Metric.ball c δ, x ≠ b → dist x a ≤ t * dist x b →
          dist (f x) (f a) ≤ (1 + ε) * t * dist (f x) (f b) := Iff.rfl

/-- Every asymptotically symmetric map is quasisymmetric. -/
theorem IsAsymptoticallySymmetric.isQuasisymmetric {f : X → Y} (h : IsAsymptoticallySymmetric f) :
    IsQuasisymmetric f := h.1

/-- A map `f : X → Y` between metric spaces is *weakly asymptotically symmetric* if it is
quasisymmetric and for every `ε > 0` there exists `δ > 0` such that whenever `x, a, b ∈ ball c δ`
with `dist x a ≤ dist x b`, then `dist (f x) (f a) ≤ (1 + ε) * dist (f x) (f b)`. -/
def IsWeaklyAsymptoticallySymmetric (f : X → Y) : Prop :=
  IsQuasisymmetric f ∧
    ∀ ε > 0, ∃ δ > 0, ∀ c : X, ∀ x ∈ Metric.ball c δ, ∀ a ∈ Metric.ball c δ,
      ∀ b ∈ Metric.ball c δ, dist x a ≤ dist x b → dist (f x) (f a) ≤ (1 + ε) * dist (f x) (f b)

lemma isWeaklyAsymptoticallySymmetric_def (f : X → Y) :
    IsWeaklyAsymptoticallySymmetric f = (IsQuasisymmetric f ∧
      ∀ ε > 0, ∃ δ > 0, ∀ c : X, ∀ x ∈ Metric.ball c δ, ∀ a ∈ Metric.ball c δ,
        ∀ b ∈ Metric.ball c δ, dist x a ≤ dist x b →
          dist (f x) (f a) ≤ (1 + ε) * dist (f x) (f b)) := rfl

@[simp, grind =]
lemma isWeaklyAsymptoticallySymmetric_iff {f : X → Y} :
    IsWeaklyAsymptoticallySymmetric f ↔ IsQuasisymmetric f ∧
      ∀ ε > 0, ∃ δ > 0, ∀ c : X, ∀ x ∈ Metric.ball c δ, ∀ a ∈ Metric.ball c δ,
        ∀ b ∈ Metric.ball c δ, dist x a ≤ dist x b →
          dist (f x) (f a) ≤ (1 + ε) * dist (f x) (f b) := Iff.rfl

/-- Every weakly asymptotically symmetric map is quasisymmetric. -/
theorem IsWeaklyAsymptoticallySymmetric.isQuasisymmetric {f : X → Y}
    (h : IsWeaklyAsymptoticallySymmetric f) : IsQuasisymmetric f := h.1

/-- Every asymptotically symmetric map is weakly asymptotically symmetric. -/
theorem IsAsymptoticallySymmetric.isWeaklyAsymptoticallySymmetric {f : X → Y}
    (h : IsAsymptoticallySymmetric f) : IsWeaklyAsymptoticallySymmetric f := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsym⟩ := h.2 ε hε 1 zero_lt_one
  refine ⟨δ, hδ, fun c x hx a ha b hb hab ↦ ?_⟩
  by_cases hxb : x = b
  · subst hxb; have hxa : x = a := dist_le_zero.mp (by simpa using hab); subst hxa; simp
  · simpa only [mul_one] using hsym c x hx a ha b hb hxb (by simpa using hab)

/-- Positive witness: the identity map on any metric space is asymptotically symmetric. -/
theorem isAsymptoticallySymmetric_id : IsAsymptoticallySymmetric (id : X → X) := by
  refine ⟨⟨id, isDistortionFun_id, Topology.IsEmbedding.id, fun _ _ _ _ _ _ h ↦ h⟩,
    fun ε hε t ht ↦ ⟨1, zero_lt_one, fun _ x _ a _ b _ _ h ↦ ?_⟩⟩
  simp only [id_eq]
  nlinarith [mul_nonneg ht.le (dist_nonneg (x := x) (y := b))]

/-- Negative `[Nontrivial]` witness: `Real.exp : ℝ → ℝ` is not weakly quasisymmetric. -/
theorem not_isWeaklyQuasisymmetric_exp : ¬ IsWeaklyQuasisymmetric Real.exp := by
  rintro ⟨H, hH, _, hqs⟩
  set t : ℝ := H + 2
  have ht : 0 < t := by linarith
  have hbound := hqs 0 t (-t) (by simp [Real.dist_eq, abs_of_pos ht])
  rw [Real.dist_eq, Real.dist_eq, Real.exp_zero] at hbound
  have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  rw [abs_of_neg (by linarith : 1 - Real.exp t < 0),
    abs_of_pos (by linarith : 0 < 1 - Real.exp (-t))] at hbound
  nlinarith [Real.exp_pos (-t), Real.add_one_le_exp t]

end Quasisymmetric

end Metric

/-! ### 2. Muckenhoupt $A_\infty$ Weights -/

namespace MeasureTheory

section MuckenhouptAInfty

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A weight `w : X → ℝ≥0∞` belongs to the Muckenhoupt class $A_\infty(\mu)$ if it belongs to
$A_p(\mu)$ for some finite exponent `p > 1`. -/
def IsMuckenhouptAInfty (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  ∃ p : ℝ, 1 < p ∧ IsMuckenhouptAp μ p w

lemma isMuckenhouptAInfty_def (μ : Measure X) (w : X → ℝ≥0∞) :
    IsMuckenhouptAInfty μ w = ∃ p : ℝ, 1 < p ∧ IsMuckenhouptAp μ p w := rfl

@[simp, grind =]
lemma isMuckenhouptAInfty_iff {μ : Measure X} {w : X → ℝ≥0∞} :
    IsMuckenhouptAInfty μ w ↔ ∃ p : ℝ, 1 < p ∧ IsMuckenhouptAp μ p w := Iff.rfl

/-- Every Muckenhoupt $A_p$ weight (`1 < p`) belongs to $A_\infty$. -/
theorem IsMuckenhouptAp.isMuckenhouptAInfty {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptAp μ p w) (hp : 1 < p) : IsMuckenhouptAInfty μ w := ⟨p, hp, hw⟩

/-- Transfer of `IsMuckenhouptAInfty` along `μ`-almost-everywhere equality. -/
theorem IsMuckenhouptAInfty.congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (h₁ : IsMuckenhouptAInfty μ w₁) (hw : w₁ =ᵐ[μ] w₂) : IsMuckenhouptAInfty μ w₂ := by
  obtain ⟨p, hp, hAp⟩ := h₁; exact ⟨p, hp, hAp.congr_ae hw⟩

/-- Almost-everywhere congruence equivalence for `IsMuckenhouptAInfty`. -/
theorem isMuckenhouptAInfty_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (hw : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptAInfty μ w₁ ↔ IsMuckenhouptAInfty μ w₂ :=
  ⟨fun h ↦ h.congr_ae hw, fun h ↦ h.congr_ae hw.symm⟩

/-- Positive witness: every positive finite constant weight belongs to $A_\infty(\mu)$. -/
theorem isMuckenhouptAInfty_const (μ : Measure X) {c : ℝ≥0} (hc : c ≠ 0) :
    IsMuckenhouptAInfty μ (fun _ ↦ (c : ℝ≥0∞)) :=
  (isMuckenhouptAp_const μ one_lt_two hc).isMuckenhouptAInfty one_lt_two

/-- Negative `[Nontrivial]` witness: the zero weight on `ℝ` does not belong to $A_\infty$. -/
theorem not_isMuckenhouptAInfty_zero :
    ¬ IsMuckenhouptAInfty (volume : Measure ℝ) (fun _ ↦ (0 : ℝ≥0∞)) := by
  rintro ⟨_, _, hpos, _⟩
  have hfalse : ∀ᵐ _ : ℝ ∂volume, False := hpos.mono fun _ h ↦ (lt_irrefl (0 : ℝ≥0∞)) h.1
  have hvol : (volume : Measure ℝ) Set.univ = 0 :=
    measure_mono_null (subset_univ _) (by simpa using ae_iff.mp hfalse)
  exact (Metric.measure_ball_pos (volume : Measure ℝ) 0 one_pos).ne'
    (measure_mono_null (subset_univ _) hvol)

end MuckenhouptAInfty

end MeasureTheory

/-! ### 3. Real-Line Homeomorphism Classes `QS(ℝ)`, `S(ℝ)`, `SQS(ℝ)`, `SS(ℝ)` -/

namespace Real

section RealHomeoClasses

/-- An *increasing homeomorphism* of `ℝ` is a strictly increasing, continuous, surjective map. -/
def IsIncreasingHomeo (h : ℝ → ℝ) : Prop := StrictMono h ∧ Continuous h ∧ Function.Surjective h

lemma isIncreasingHomeo_def (h : ℝ → ℝ) :
    IsIncreasingHomeo h = (StrictMono h ∧ Continuous h ∧ Function.Surjective h) := rfl

@[simp, grind =]
lemma isIncreasingHomeo_iff {h : ℝ → ℝ} :
    IsIncreasingHomeo h ↔ StrictMono h ∧ Continuous h ∧ Function.Surjective h := Iff.rfl

/-- Positive witness: `id : ℝ → ℝ` is an increasing homeomorphism. -/
theorem isIncreasingHomeo_id : IsIncreasingHomeo id :=
  ⟨strictMono_id, continuous_id, Function.surjective_id⟩

/-- Negative witness: `Real.exp : ℝ → ℝ` is not an increasing homeomorphism. -/
theorem not_isIncreasingHomeo_exp : ¬ IsIncreasingHomeo Real.exp := by
  rintro ⟨_, _, hsurj⟩; obtain ⟨x, hx⟩ := hsurj 0; exact (Real.exp_pos x).ne' hx

/-- An increasing homeomorphism `h : ℝ → ℝ` is *`M`-quasisymmetric* if `1 ≤ M` and
`(1 / M) * (h x - h (x - t)) ≤ h (x + t) - h x ≤ M * (h x - h (x - t))` for all `x ∈ ℝ, t > 0`. -/
def IsQuasisymmetricHomeoWith (M : ℝ) (h : ℝ → ℝ) : Prop :=
  IsIncreasingHomeo h ∧ 1 ≤ M ∧
    ∀ x t : ℝ, 0 < t → (1 / M) * (h x - h (x - t)) ≤ h (x + t) - h x ∧
      h (x + t) - h x ≤ M * (h x - h (x - t))

lemma isQuasisymmetricHomeoWith_def (M : ℝ) (h : ℝ → ℝ) :
    IsQuasisymmetricHomeoWith M h = (IsIncreasingHomeo h ∧ 1 ≤ M ∧
      ∀ x t : ℝ, 0 < t → (1 / M) * (h x - h (x - t)) ≤ h (x + t) - h x ∧
        h (x + t) - h x ≤ M * (h x - h (x - t))) := rfl

@[simp, grind =]
lemma isQuasisymmetricHomeoWith_iff {M : ℝ} {h : ℝ → ℝ} :
    IsQuasisymmetricHomeoWith M h ↔ IsIncreasingHomeo h ∧ 1 ≤ M ∧
      ∀ x t : ℝ, 0 < t → (1 / M) * (h x - h (x - t)) ≤ h (x + t) - h x ∧
        h (x + t) - h x ≤ M * (h x - h (x - t)) := Iff.rfl

/-- Ratio characterization of `Real.IsQuasisymmetricHomeoWith`. -/
theorem isQuasisymmetricHomeoWith_iff_div {M : ℝ} {h : ℝ → ℝ} :
    IsQuasisymmetricHomeoWith M h ↔ IsIncreasingHomeo h ∧ 1 ≤ M ∧
      ∀ x t : ℝ, 0 < t → 1 / M ≤ (h (x + t) - h x) / (h x - h (x - t)) ∧
        (h (x + t) - h x) / (h x - h (x - t)) ≤ M := by
  refine and_congr_right fun hinc ↦ and_congr_right fun _ ↦ forall₂_congr fun x t ↦
    imp_congr_right fun ht ↦ ?_
  have hden : 0 < h x - h (x - t) := sub_pos.mpr (hinc.1 (by linarith))
  rw [le_div_iff₀ hden, div_le_iff₀ hden]

/-- The Beurling–Ahlfors class `QS(ℝ)` of quasisymmetric homeomorphisms of `ℝ`. -/
def IsQuasisymmetricHomeo (h : ℝ → ℝ) : Prop := ∃ M, IsQuasisymmetricHomeoWith M h

lemma isQuasisymmetricHomeo_def (h : ℝ → ℝ) :
    IsQuasisymmetricHomeo h = ∃ M, IsQuasisymmetricHomeoWith M h := rfl

@[simp, grind =]
lemma isQuasisymmetricHomeo_iff {h : ℝ → ℝ} :
    IsQuasisymmetricHomeo h ↔ ∃ M, IsQuasisymmetricHomeoWith M h := Iff.rfl

/-- Every `M`-quasisymmetric homeomorphism belongs to `QS(ℝ)`. -/
theorem IsQuasisymmetricHomeoWith.isQuasisymmetricHomeo {M : ℝ} {h : ℝ → ℝ}
    (hh : IsQuasisymmetricHomeoWith M h) : IsQuasisymmetricHomeo h := ⟨M, hh⟩

/-- Every quasisymmetric homeomorphism of `ℝ` is an increasing homeomorphism. -/
theorem IsQuasisymmetricHomeo.isIncreasingHomeo {h : ℝ → ℝ} (hh : IsQuasisymmetricHomeo h) :
    IsIncreasingHomeo h := hh.elim fun _ hM ↦ hM.1

/-- The Gardiner–Sullivan class `S(ℝ)` of symmetric homeomorphisms of `ℝ`: quasisymmetric
homeomorphisms for which `(h (x + t) - h x) / (h x - h (x - t)) → 1` as `t → 0⁺`, uniformly in
`x ∈ ℝ`. -/
def IsSymmetricHomeo (h : ℝ → ℝ) : Prop :=
  IsQuasisymmetricHomeo h ∧ ∀ ε > 0, ∃ δ > 0, ∀ x t : ℝ, 0 < t → t < δ →
    |(h (x + t) - h x) / (h x - h (x - t)) - 1| < ε

lemma isSymmetricHomeo_def (h : ℝ → ℝ) :
    IsSymmetricHomeo h = (IsQuasisymmetricHomeo h ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x t : ℝ, 0 < t → t < δ →
        |(h (x + t) - h x) / (h x - h (x - t)) - 1| < ε) := rfl

@[simp, grind =]
lemma isSymmetricHomeo_iff {h : ℝ → ℝ} :
    IsSymmetricHomeo h ↔ IsQuasisymmetricHomeo h ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x t : ℝ, 0 < t → t < δ →
        |(h (x + t) - h x) / (h x - h (x - t)) - 1| < ε := Iff.rfl

/-- Every symmetric homeomorphism belongs to `QS(ℝ)`. -/
theorem IsSymmetricHomeo.isQuasisymmetricHomeo {h : ℝ → ℝ} (hh : IsSymmetricHomeo h) :
    IsQuasisymmetricHomeo h := hh.1

/-- `h : ℝ → ℝ` is locally absolutely continuous with locally integrable Lebesgue derivative `w`
if `w ∈ L¹_loc(ℝ)` and `h b - h a = ∫ t in a..b, w t` for all `a, b ∈ ℝ`. -/
def IsLocallyACWithDeriv (h w : ℝ → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable w MeasureTheory.volume ∧ ∀ a b : ℝ, h b - h a = ∫ t in a..b, w t

lemma isLocallyACWithDeriv_def (h w : ℝ → ℝ) :
    IsLocallyACWithDeriv h w = (MeasureTheory.LocallyIntegrable w MeasureTheory.volume ∧
      ∀ a b : ℝ, h b - h a = ∫ t in a..b, w t) := rfl

@[simp, grind =]
lemma isLocallyACWithDeriv_iff {h w : ℝ → ℝ} :
    IsLocallyACWithDeriv h w ↔ MeasureTheory.LocallyIntegrable w MeasureTheory.volume ∧
      ∀ a b : ℝ, h b - h a = ∫ t in a..b, w t := Iff.rfl

/-- Positive witness: `id : ℝ → ℝ` is locally absolutely continuous with derivative `1`. -/
theorem isLocallyACWithDeriv_id_one : IsLocallyACWithDeriv id (fun _ ↦ 1) :=
  ⟨locallyIntegrable_const 1, fun _ _ ↦ by simp⟩

/-- The class `SQS(ℝ)` of strongly quasisymmetric homeomorphisms of `ℝ`: quasisymmetric
homeomorphisms that are locally absolutely continuous with a.e. positive $A_\infty$ derivative. -/
def IsStronglyQuasisymmetricHomeo (h : ℝ → ℝ) : Prop :=
  IsQuasisymmetricHomeo h ∧
    ∃ w : ℝ → ℝ, IsLocallyACWithDeriv h w ∧ (∀ᵐ t ∂MeasureTheory.volume, 0 < w t) ∧
      MeasureTheory.IsMuckenhouptAInfty MeasureTheory.volume (fun t ↦ ENNReal.ofReal (w t))

lemma isStronglyQuasisymmetricHomeo_def (h : ℝ → ℝ) :
    IsStronglyQuasisymmetricHomeo h = (IsQuasisymmetricHomeo h ∧
      ∃ w : ℝ → ℝ, IsLocallyACWithDeriv h w ∧ (∀ᵐ t ∂MeasureTheory.volume, 0 < w t) ∧
        MeasureTheory.IsMuckenhouptAInfty MeasureTheory.volume (fun t ↦ ENNReal.ofReal (w t))) :=
  rfl

@[simp, grind =]
lemma isStronglyQuasisymmetricHomeo_iff {h : ℝ → ℝ} :
    IsStronglyQuasisymmetricHomeo h ↔ IsQuasisymmetricHomeo h ∧
      ∃ w : ℝ → ℝ, IsLocallyACWithDeriv h w ∧ (∀ᵐ t ∂MeasureTheory.volume, 0 < w t) ∧
        MeasureTheory.IsMuckenhouptAInfty MeasureTheory.volume (fun t ↦ ENNReal.ofReal (w t)) :=
  Iff.rfl

/-- Every strongly quasisymmetric homeomorphism belongs to `QS(ℝ)`. -/
theorem IsStronglyQuasisymmetricHomeo.isQuasisymmetricHomeo {h : ℝ → ℝ}
    (hh : IsStronglyQuasisymmetricHomeo h) : IsQuasisymmetricHomeo h := hh.1

/-- The class `SS(ℝ)` of strongly symmetric homeomorphisms of `ℝ`: strongly quasisymmetric
homeomorphisms whose log-derivative `t ↦ Real.log (w t)` lies in `VMO(ℝ)`. -/
def IsStronglySymmetricHomeo (h : ℝ → ℝ) : Prop :=
  IsQuasisymmetricHomeo h ∧
    ∃ w : ℝ → ℝ, IsLocallyACWithDeriv h w ∧ (∀ᵐ t ∂MeasureTheory.volume, 0 < w t) ∧
      MeasureTheory.IsMuckenhouptAInfty MeasureTheory.volume (fun t ↦ ENNReal.ofReal (w t)) ∧
      TauCeti.MemVMO (fun t ↦ Real.log (w t)) MeasureTheory.volume

lemma isStronglySymmetricHomeo_def (h : ℝ → ℝ) :
    IsStronglySymmetricHomeo h = (IsQuasisymmetricHomeo h ∧
      ∃ w : ℝ → ℝ, IsLocallyACWithDeriv h w ∧ (∀ᵐ t ∂MeasureTheory.volume, 0 < w t) ∧
        MeasureTheory.IsMuckenhouptAInfty MeasureTheory.volume (fun t ↦ ENNReal.ofReal (w t)) ∧
        TauCeti.MemVMO (fun t ↦ Real.log (w t)) MeasureTheory.volume) := rfl

@[simp, grind =]
lemma isStronglySymmetricHomeo_iff {h : ℝ → ℝ} :
    IsStronglySymmetricHomeo h ↔ IsQuasisymmetricHomeo h ∧
      ∃ w : ℝ → ℝ, IsLocallyACWithDeriv h w ∧ (∀ᵐ t ∂MeasureTheory.volume, 0 < w t) ∧
        MeasureTheory.IsMuckenhouptAInfty MeasureTheory.volume (fun t ↦ ENNReal.ofReal (w t)) ∧
        TauCeti.MemVMO (fun t ↦ Real.log (w t)) MeasureTheory.volume := Iff.rfl

/-- Inclusion `SS(ℝ) ⊆ SQS(ℝ)`: every strongly symmetric homeomorphism is strongly
quasisymmetric. -/
theorem IsStronglySymmetricHomeo.isStronglyQuasisymmetricHomeo {h : ℝ → ℝ}
    (hh : IsStronglySymmetricHomeo h) : IsStronglyQuasisymmetricHomeo h := by
  obtain ⟨hqs, w, hac, hpos, hA, _⟩ := hh; exact ⟨hqs, w, hac, hpos, hA⟩

/-! #### Proof of `SS(ℝ) ⊆ S(ℝ)` via 1D John–Nirenberg exponential integrability -/

private lemma abs_exp_sub_one_le_linear_add_exp {R : ℝ} (z : ℝ) :
    |Real.exp z - 1| ≤ Real.exp R * |z| + 2 * Real.exp (-R / 2) * Real.exp (2 * |z|) := by
  set a : ℝ := |z|
  have hbase : |Real.exp z - 1| ≤ a * Real.exp a := by
    rcases le_total 0 z with hz | hz
    · rw [show a = z from abs_of_nonneg hz, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hz))]
      have h1 : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
      linarith [(mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg z)).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])]
    · rw [show a = -z from abs_of_nonpos hz,
        abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hz))]
      linarith [Real.add_one_le_exp z,
        le_mul_of_one_le_right (neg_nonneg.mpr hz) (Real.one_le_exp (neg_nonneg.mpr hz))]
  refine hbase.trans ?_
  by_cases hR : a ≤ R
  · have hlin : a * Real.exp a ≤ Real.exp R * a := by
      rw [mul_comm (Real.exp R) a]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) (abs_nonneg z)
    linarith [show 0 ≤ 2 * Real.exp (-R / 2) * Real.exp (2 * a) by positivity]
  · push Not at hR
    have hmul : a * Real.exp (R / 2) ≤ 2 * Real.exp a := by
      calc a * Real.exp (R / 2)
          ≤ (2 * Real.exp (a / 2)) * Real.exp (a / 2) :=
            mul_le_mul (by linarith [Real.add_one_le_exp (a / 2)])
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
        _ = 2 * Real.exp a := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hprod := mul_le_mul_of_nonneg_right hmul
      (mul_nonneg (Real.exp_nonneg (-R / 2)) (Real.exp_nonneg a))
    rw [show a * Real.exp (R / 2) * (Real.exp (-R / 2) * Real.exp a) = a * Real.exp a by
          rw [show a * Real.exp (R / 2) * (Real.exp (-R / 2) * Real.exp a) =
            a * (Real.exp (R / 2) * Real.exp (-R / 2)) * Real.exp a by ring,
            ← Real.exp_add, show R / 2 + -R / 2 = 0 by ring, Real.exp_zero, mul_one],
        show 2 * Real.exp a * (Real.exp (-R / 2) * Real.exp a) =
            2 * Real.exp (-R / 2) * Real.exp (2 * a) by
          rw [show 2 * Real.exp a * (Real.exp (-R / 2) * Real.exp a) =
            2 * Real.exp (-R / 2) * (Real.exp a * Real.exp a) by ring,
            ← Real.exp_add, ← two_mul]] at hprod
    linarith [show 0 ≤ Real.exp R * a by positivity]

private lemma setLIntegral_exp_two_mul_norm_sub_setAverage_real_le
    {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) {M : ℝ≥0} (hM32 : (M : ℝ) ≤ 1 / 32)
    {δ : ℝ} (hvmo : TauCeti.vmoModulus u volume δ ≤ M) {x t : ℝ} (htδ : t ≤ δ) :
    ∫⁻ y in Metric.closedBall x t,
        ENNReal.ofReal (Real.exp (2 * |u y - ⨍ z in Metric.closedBall x t, u z ∂volume|))
        ∂volume ≤ 5 * volume (Metric.closedBall x t) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have he_cb : ∀ (y : Fin 1 → ℝ) (ρ : ℝ),
      Metric.closedBall y ρ = e ⁻¹' Metric.closedBall (y 0) ρ := fun y ρ ↦ by
    ext v
    simp only [Metric.mem_closedBall, mem_preimage, e, MeasurableEquiv.funUnique_apply,
      Fin.default_eq_zero]
    rcases lt_or_ge ρ 0 with hρ | hρ
    · constructor <;> intro h <;>
        linarith [dist_nonneg (x := v) (y := y), dist_nonneg (x := v 0) (y := y 0)]
    · rw [dist_pi_le_iff hρ, Fin.forall_fin_one]
  have hvol_pre : ∀ S : Set ℝ, volume (e ⁻¹' S) = volume S := fun S ↦
    hmp.measure_preimage_emb e.measurableEmbedding S
  have havg_pre : ∀ S : Set ℝ,
      (⨍ v in e ⁻¹' S, (u ∘ e) v ∂volume) = ⨍ z in S, u z ∂volume := fun S ↦ by
    simp only [setAverage_eq, Function.comp_apply, Measure.real_def,
      hmp.setIntegral_preimage_emb e.measurableEmbedding u S, hvol_pre S]
  have hf_int : IntegrableOn (u ∘ e) (Metric.closedBall (fun _ : Fin 1 ↦ x) t) volume := by
    rw [he_cb]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (hu.integrableOn_isCompact (isCompact_closedBall x t))
  have hM_sub : ∀ (y : Fin 1 → ℝ) (ρ : ℝ),
      Metric.closedBall y ρ ⊆ Metric.closedBall (fun _ : Fin 1 ↦ x) t →
      ⨍⁻ v in Metric.closedBall y ρ,
        ‖(u ∘ e) v - ⨍ w in Metric.closedBall y ρ, (u ∘ e) w ∂volume‖ₑ ∂volume ≤ M := by
    intro y ρ hsub
    rw [he_cb y ρ, havg_pre]
    have hlavg_eq :
        ⨍⁻ v in e ⁻¹' Metric.closedBall (y 0) ρ,
          ‖(u ∘ e) v - ⨍ w in Metric.closedBall (y 0) ρ, u w ∂volume‖ₑ ∂volume =
        ⨍⁻ z in Metric.closedBall (y 0) ρ,
          ‖u z - ⨍ w in Metric.closedBall (y 0) ρ, u w ∂volume‖ₑ ∂volume := by
      simp only [setLAverage_eq, Function.comp_apply, hvol_pre]
      congr 1
      exact hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun z ↦ ‖u z - ⨍ w in Metric.closedBall (y 0) ρ, u w ∂volume‖ₑ) _
    rw [hlavg_eq]
    rcases le_or_gt ρ 0 with hρ | hρ
    · simp [Measure.restrict_eq_zero.mpr
        ((Metric.subsingleton_closedBall (y 0) hρ).measure_zero volume)]
    · have hρt : ρ ≤ t := by
        have h1 : (fun _ : Fin 1 ↦ y 0 + ρ) ∈ Metric.closedBall (fun _ : Fin 1 ↦ x) t :=
          hsub (by rw [he_cb]; simp [Metric.mem_closedBall, abs_of_pos hρ, e])
        have h2 : (fun _ : Fin 1 ↦ y 0 - ρ) ∈ Metric.closedBall (fun _ : Fin 1 ↦ x) t :=
          hsub (by rw [he_cb]; simp [Metric.mem_closedBall, abs_of_pos hρ, e])
        rw [he_cb] at h1 h2
        simp only [mem_preimage, Metric.mem_closedBall, Real.dist_eq, e,
          MeasurableEquiv.funUnique_apply] at h1 h2
        linarith [abs_le.mp h1, abs_le.mp h2]
      have hae : Metric.closedBall (y 0) ρ =ᵐ[volume] Metric.ball (y 0) ρ := by
        rw [Real.closedBall_eq_Icc, Real.ball_eq_Ioo]; exact Ioo_ae_eq_Icc.symm
      rw [setAverage_congr hae, setLAverage_congr hae]
      exact (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus u volume (y 0)
        (hρt.trans htδ)).trans hvmo
  set s : ℝ := 2 * (2 ^ (Fintype.card (Fin 1) + 1) * (M : ℝ))
  have hs_le : s ≤ 1 / 4 := by dsimp [s]; simp only [Fintype.card_unique]; linarith
  have hρ_le : Real.exp s ≤ 4 / 3 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have h2 : (3 / 4 : ℝ) * Real.exp s ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg s)).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  have hJN := TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_closedBall_le
    (μ := (volume : Measure (Fin 1 → ℝ))) hf_int hM_sub (by linarith : Real.exp s < 2)
  rw [he_cb, havg_pre, hvol_pre] at hJN
  have hlint : ∫⁻ v in e ⁻¹' Metric.closedBall x t,
        ENNReal.ofReal (Real.exp (2 * ‖(u ∘ e) v - ⨍ y in Metric.closedBall x t, u y ∂volume‖))
        ∂volume =
      ∫⁻ y in Metric.closedBall x t,
        ENNReal.ofReal (Real.exp (2 * |u y - ⨍ z in Metric.closedBall x t, u z ∂volume|))
        ∂volume := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun y ↦ ENNReal.ofReal (Real.exp (2 * |u y - ⨍ z in Metric.closedBall x t, u z ∂volume|)))
        (Metric.closedBall x t)
  rw [hlint] at hJN
  have hconst_le : 1 + 2 * Real.exp s / (2 - Real.exp s) ≤ 5 := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]; linarith
  exact hJN.trans (mul_le_mul_left ((ENNReal.ofReal_le_ofReal hconst_le).trans_eq (by norm_num)) _)

private lemma setLIntegral_abs_exp_sub_one_le_of_memVMO
    {u : ℝ → ℝ} (hu_vmo : TauCeti.MemVMO u volume) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x t : ℝ, 0 < t → t < δ →
      ∫⁻ y in Metric.closedBall x t,
          ENNReal.ofReal |Real.exp (u y - ⨍ z in Metric.closedBall x t, u z ∂volume) - 1|
          ∂volume ≤ ENNReal.ofReal η * volume (Metric.closedBall x t) := by
  set R : ℝ := 40 / η
  have hR_exp : 10 * Real.exp (-R / 2) ≤ η / 2 := by
    have h1 : 1 + R / 2 ≤ Real.exp (R / 2) := by linarith [Real.add_one_le_exp (R / 2)]
    have h2 : (1 + R / 2) * Real.exp (-R / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, show R / 2 + -R / 2 = 0 by ring, Real.exp_zero])
    have hR2 : R / 2 = 20 / η := by dsimp [R]; ring
    have h4 : (20 / η) * Real.exp (-R / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)).trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hη, one_mul] at h4; linarith
  set Mreal : ℝ := min (1 / 32) ((η / 2) / Real.exp R)
  have hMreal_pos : 0 < Mreal := lt_min (by norm_num) (by positivity)
  set M : ℝ≥0 := ⟨Mreal, hMreal_pos.le⟩
  obtain ⟨δ, hδ, hvmo⟩ := (TauCeti.memVMO_iff.mp hu_vmo).2 M (ENNReal.coe_pos.mpr hMreal_pos)
  refine ⟨δ, hδ, fun x t ht htδ ↦ ?_⟩
  set I : Set ℝ := Metric.closedBall x t
  set c : ℝ := ⨍ z in I, u z ∂volume
  have hvolI : volume I = ENNReal.ofReal (2 * t) := by
    simp only [I, Real.closedBall_eq_Icc, Real.volume_Icc]; congr 1; ring
  have hosc : ∫⁻ y in I, ENNReal.ofReal |u y - c| ∂volume ≤ (M : ℝ≥0∞) * volume I := by
    have haeI : I =ᵐ[volume] Metric.ball x t := by
      simp only [I, Real.closedBall_eq_Icc, Real.ball_eq_Ioo]; exact Ioo_ae_eq_Icc.symm
    have hlavg : ⨍⁻ y in I, ENNReal.ofReal |u y - c| ∂volume ≤ M := by
      rw [show (fun y ↦ ENNReal.ofReal |u y - c|) = fun y ↦ ‖u y - c‖ₑ by
        ext y; rw [← Real.norm_eq_abs, ofReal_norm]]
      change ⨍⁻ y in I, ‖u y - ⨍ z in I, u z ∂volume‖ₑ ∂volume ≤ M
      rw [setAverage_congr haeI, setLAverage_congr haeI]
      exact (TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus u volume x htδ.le).trans hvmo
    rw [setLAverage_eq,
      ENNReal.div_le_iff (by rw [hvolI]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')
        (by rw [hvolI]; exact ENNReal.ofReal_ne_top)] at hlavg
    exact hlavg
  have hJN : ∫⁻ y in I, ENNReal.ofReal (Real.exp (2 * |u y - c|)) ∂volume ≤ 5 * volume I :=
    setLIntegral_exp_two_mul_norm_sub_setAverage_real_le hu_vmo.memBMO.locallyIntegrable
      (min_le_left _ _) hvmo htδ.le
  have hmeas : AEMeasurable
      (fun y ↦ ENNReal.ofReal (Real.exp R) * ENNReal.ofReal |u y - c|) (volume.restrict I) := by
    have h1 : AEMeasurable (fun y ↦ ENNReal.ofReal |u y - c|) (volume.restrict I) := by
      have hu_m : AEStronglyMeasurable (fun y ↦ u y - c) (volume.restrict I) :=
        hu_vmo.memBMO.locallyIntegrable.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const
      simpa only [Real.norm_eq_abs] using hu_m.norm.aemeasurable.ennreal_ofReal
    exact h1.const_mul _
  have hpw : ∀ y : ℝ, ENNReal.ofReal |Real.exp (u y - c) - 1| ≤
      ENNReal.ofReal (Real.exp R) * ENNReal.ofReal |u y - c| +
        ENNReal.ofReal (2 * Real.exp (-R / 2)) * ENNReal.ofReal (Real.exp (2 * |u y - c|)) :=
    fun y ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg R), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (abs_exp_sub_one_le_linear_add_exp (u y - c))
  calc ∫⁻ y in I, ENNReal.ofReal |Real.exp (u y - c) - 1| ∂volume
      ≤ ∫⁻ y in I, (ENNReal.ofReal (Real.exp R) * ENNReal.ofReal |u y - c| +
          ENNReal.ofReal (2 * Real.exp (-R / 2)) *
            ENNReal.ofReal (Real.exp (2 * |u y - c|))) ∂volume := lintegral_mono hpw
    _ = ENNReal.ofReal (Real.exp R) * (∫⁻ y in I, ENNReal.ofReal |u y - c| ∂volume) +
          ENNReal.ofReal (2 * Real.exp (-R / 2)) *
            (∫⁻ y in I, ENNReal.ofReal (Real.exp (2 * |u y - c|)) ∂volume) := by
        rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Real.exp R) * ((M : ℝ≥0∞) * volume I) +
          ENNReal.ofReal (2 * Real.exp (-R / 2)) * (5 * volume I) :=
        add_le_add (mul_le_mul_right hosc _) (mul_le_mul_right hJN _)
    _ = (ENNReal.ofReal (Real.exp R) * (M : ℝ≥0∞) +
          ENNReal.ofReal (2 * Real.exp (-R / 2)) * 5) * volume I := by ring
    _ ≤ ENNReal.ofReal η * volume I := by
        refine mul_le_mul_left ?_ _
        have h1 : ENNReal.ofReal (Real.exp R) * (M : ℝ≥0∞) ≤ ENNReal.ofReal (η / 2) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.exp_nonneg R)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (min_le_right (1 / 32) ((η / 2) / Real.exp R))
            (Real.exp_nonneg R)
          rwa [mul_div_cancel₀ _ (Real.exp_pos R).ne'] at this
        have h2 : ENNReal.ofReal (2 * Real.exp (-R / 2)) * 5 ≤ ENNReal.ofReal (η / 2) := by
          rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        exact (add_le_add h1 h2).trans (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

/-- Inclusion `SS(ℝ) ⊆ S(ℝ)`: every strongly symmetric homeomorphism of `ℝ` is symmetric. -/
theorem IsStronglySymmetricHomeo.isSymmetricHomeo {h : ℝ → ℝ}
    (hh : IsStronglySymmetricHomeo h) : IsSymmetricHomeo h := by
  obtain ⟨hqs, w, ⟨hw_loc, hhw⟩, hw_pos, _, hu_vmo⟩ := hh
  refine ⟨hqs, fun ε hε ↦ ?_⟩
  set u : ℝ → ℝ := fun t ↦ Real.log (w t)
  set η : ℝ := min (1 / 4) (ε / 10)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨δ, hδ, hlint_exp⟩ := setLIntegral_abs_exp_sub_one_le_of_memVMO hu_vmo hη
  refine ⟨δ, hδ, fun x t ht htδ ↦ ?_⟩
  set I : Set ℝ := Metric.closedBall x t
  set c : ℝ := ⨍ z in I, u z ∂volume
  set A : ℝ := Real.exp c
  have hA : 0 < A := Real.exp_pos c
  have hvolI : volume I = ENNReal.ofReal (2 * t) := by
    simp only [I, Real.closedBall_eq_Icc, Real.volume_Icc]; congr 1; ring
  have hlint_err :
      ∫⁻ y in I, ENNReal.ofReal |w y / A - 1| ∂volume ≤ ENNReal.ofReal η * volume I := by
    have hae_w : ∀ᵐ y ∂volume, w y / A - 1 = Real.exp (u y - c) - 1 := by
      filter_upwards [hw_pos] with y hy; simp only [u, A, Real.exp_sub, Real.exp_log hy]
    have hcongr : ∫⁻ y in I, ENNReal.ofReal |w y / A - 1| ∂volume =
        ∫⁻ y in I, ENNReal.ofReal |Real.exp (u y - c) - 1| ∂volume :=
      lintegral_congr_ae (ae_restrict_of_ae (hae_w.mono fun y hy ↦ by dsimp only; rw [hy]))
    exact hcongr ▸ hlint_exp x t ht htδ
  have hhalf : ∀ a : ℝ, x - t ≤ a → a + t ≤ x + t →
      |(h (a + t) - h a) / (A * t) - 1| ≤ 2 * η := fun a ha hb ↦ by
    set J : Set ℝ := Icc a (a + t)
    have hsub : J ⊆ I := by
      rw [show I = Icc (x - t) (x + t) from Real.closedBall_eq_Icc]; exact Icc_subset_Icc ha hb
    have hint_w : IntegrableOn w J volume := hw_loc.integrableOn_isCompact isCompact_Icc
    have hint_1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) J volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hdiff : (h (a + t) - h a) / A - t = ∫ y in J, (w y / A - 1) ∂volume := by
      rw [hhw a (a + t), intervalIntegral.integral_of_le (by linarith),
        ← integral_Icc_eq_integral_Ioc, ← integral_div,
        integral_sub (hint_w.div_const A) hint_1, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal ht.le]
    have habs : |(h (a + t) - h a) / A - t| ≤ 2 * t * η := by
      rw [hdiff]
      have h1 : |∫ y in J, (w y / A - 1) ∂volume| ≤ ∫ y in J, |w y / A - 1| ∂volume := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := fun y ↦ w y / A - 1)
      have h2 : ∫ y in J, |w y / A - 1| ∂volume =
          (∫⁻ y in J, ENNReal.ofReal |w y / A - 1| ∂volume).toReal :=
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
          ((hint_w.div_const A).sub hint_1).aestronglyMeasurable.norm
      have h3 : ∫⁻ y in J, ENNReal.ofReal |w y / A - 1| ∂volume ≤ ENNReal.ofReal (2 * t * η) :=
        (lintegral_mono_set hsub).trans (hlint_err.trans_eq (by
          rw [hvolI, ← ENNReal.ofReal_mul hη.le, mul_comm η (2 * t)]))
      exact h1.trans (h2 ▸ ENNReal.toReal_le_of_le_ofReal (by positivity) h3)
    rw [show (h (a + t) - h a) / (A * t) - 1 = ((h (a + t) - h a) / A - t) / t by
      field_simp [hA.ne', ht.ne'], abs_div, abs_of_pos ht, div_le_iff₀ ht]
    linarith
  set R₁ : ℝ := (h (x + t) - h x) / (A * t)
  set R₂ : ℝ := (h x - h (x - t)) / (A * t)
  have hR₁ : |R₁ - 1| ≤ 2 * η := hhalf x (by linarith) le_rfl
  have hR₂ : |R₂ - 1| ≤ 2 * η := by
    simpa [R₂, sub_add_cancel] using hhalf (x - t) le_rfl (by linarith)
  have hR₂_ge : 1 / 2 ≤ R₂ := by linarith [(abs_le.mp hR₂).1, min_le_left (1 / 4) (ε / 10)]
  have hR₂_pos : 0 < R₂ := by linarith
  rw [show (h (x + t) - h x) / (h x - h (x - t)) = R₁ / R₂ by
      dsimp [R₁, R₂]; rw [div_div_div_cancel_right₀ (mul_pos hA ht).ne'],
    show R₁ / R₂ - 1 = (R₁ - R₂) / R₂ by field_simp [hR₂_pos.ne'],
    abs_div, abs_of_pos hR₂_pos, div_lt_iff₀ hR₂_pos]
  have hdiff_R : |R₁ - R₂| ≤ 4 * η :=
    (show |R₁ - R₂| = |(R₁ - 1) - (R₂ - 1)| by ring_nf).trans_le ((abs_sub _ _).trans (by linarith))
  nlinarith [min_le_right (1 / 4) (ε / 10)]

/-- Positive witness: `id : ℝ → ℝ` is strongly symmetric (`id ∈ SS(ℝ)`). -/
theorem isStronglySymmetricHomeo_id : IsStronglySymmetricHomeo id := by
  refine ⟨⟨1, isIncreasingHomeo_id, le_rfl, fun _ _ _ ↦ by simp⟩,
    fun _ ↦ 1, isLocallyACWithDeriv_id_one, .of_forall fun _ ↦ zero_lt_one, ?_, ?_⟩
  · simpa using isMuckenhouptAInfty_const (volume : Measure ℝ) (c := (1 : ℝ≥0)) one_ne_zero
  · simpa [Real.log_one] using TauCeti.memVMO_const (μ := (volume : Measure ℝ)) (0 : ℝ)

/-- Negative `[Nontrivial]` witness: `Real.exp : ℝ → ℝ` is not a quasisymmetric homeomorphism
of `ℝ`. -/
theorem not_isQuasisymmetricHomeo_exp : ¬ IsQuasisymmetricHomeo Real.exp :=
  fun h ↦ not_isIncreasingHomeo_exp h.isIncreasingHomeo

end RealHomeoClasses

end Real

/-! ### 4. Unbounded Planar Curve Geometry -/

namespace Complex

section PlanarCurves

/-- An *unbounded Jordan parameterization* is a topological embedding `γ : ℝ → ℂ` with
`‖γ t‖ → ∞` as `t → +∞` and as `t → -∞`. -/
def IsUnboundedJordanParam (γ : ℝ → ℂ) : Prop :=
  Topology.IsEmbedding γ ∧ Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atBot Filter.atTop

lemma isUnboundedJordanParam_def (γ : ℝ → ℂ) :
    IsUnboundedJordanParam γ = (Topology.IsEmbedding γ ∧
      Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atBot Filter.atTop) := rfl

@[simp, grind =]
lemma isUnboundedJordanParam_iff {γ : ℝ → ℂ} :
    IsUnboundedJordanParam γ ↔ Topology.IsEmbedding γ ∧
      Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atBot Filter.atTop := Iff.rfl

/-- Positive witness: `Complex.ofReal : ℝ → ℂ` is an unbounded Jordan parameterization. -/
theorem isUnboundedJordanParam_ofReal : IsUnboundedJordanParam Complex.ofReal := by
  refine ⟨Complex.isometry_ofReal.isEmbedding, Filter.tendsto_atTop.mpr fun b ↦ ?_,
    Filter.tendsto_atTop.mpr fun b ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop b] with t ht
    rw [Complex.norm_real, Real.norm_eq_abs]; exact ht.trans (le_abs_self t)
  · filter_upwards [Filter.eventually_le_atBot (-b)] with t ht
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (le_neg.mp ht).trans (neg_le_abs t)

/-- Negative witness: the constant zero curve is not an unbounded Jordan parameterization. -/
theorem not_isUnboundedJordanParam_zero : ¬ IsUnboundedJordanParam (fun _ : ℝ ↦ (0 : ℂ)) :=
  fun ⟨hemb, _⟩ ↦ zero_ne_one (hemb.injective (rfl : (0 : ℂ) = 0))

/-- An unbounded planar subset `Γ ⊆ ℂ` is a *quasicircle through `∞`* if it is the image of the
real axis `{z : ℂ | z.im = 0}` under an analytic global `K`-quasiconformal homeomorphism of `ℂ`
for some `K ≥ 1`. -/
def IsQuasicircleUnbounded (Γ : Set ℂ) : Prop :=
  ∃ (K : ℝ) (Ψ : ℂ → ℂ),
    Complex.IsQuasiconformalHomeomorphOn K Ψ Set.univ Set.univ ∧ Ψ '' {z : ℂ | z.im = 0} = Γ

lemma isQuasicircleUnbounded_def (Γ : Set ℂ) :
    IsQuasicircleUnbounded Γ = (∃ (K : ℝ) (Ψ : ℂ → ℂ),
      Complex.IsQuasiconformalHomeomorphOn K Ψ Set.univ Set.univ ∧ Ψ '' {z : ℂ | z.im = 0} = Γ) :=
  rfl

@[simp, grind =]
lemma isQuasicircleUnbounded_iff {Γ : Set ℂ} :
    IsQuasicircleUnbounded Γ ↔ ∃ (K : ℝ) (Ψ : ℂ → ℂ),
      Complex.IsQuasiconformalHomeomorphOn K Ψ Set.univ Set.univ ∧ Ψ '' {z : ℂ | z.im = 0} = Γ :=
  Iff.rfl

/-- Positive witness: the real axis `{z : ℂ | z.im = 0}` is an unbounded quasicircle. -/
theorem isQuasicircleUnbounded_realAxis : IsQuasicircleUnbounded {z : ℂ | z.im = 0} :=
  ⟨1, fun z ↦ z, isQuasiconformalHomeomorphOn_id le_rfl Set.univ, Set.image_id _⟩

/-- Negative witness: the empty set is not an unbounded quasicircle. -/
theorem not_isQuasicircleUnbounded_empty : ¬ IsQuasicircleUnbounded (∅ : Set ℂ) := by
  rintro ⟨_, Ψ, _, hΨ⟩; have hmem : Ψ 0 ∈ (∅ : Set ℂ) := hΨ ▸ ⟨0, Complex.zero_im, rfl⟩; exact hmem

/-- An unbounded Jordan parameterization `γ : ℝ → ℂ` is *asymptotically conformal* if for every
`ε > 0` there exists `δ > 0` such that whenever `s < t`, `u ∈ [s, t]`, and `‖γ t - γ s‖ ≤ δ`,
then `‖γ u - γ s‖ + ‖γ t - γ u‖ ≤ (1 + ε) * ‖γ t - γ s‖`. -/
def IsAsymptoticallyConformalParam (γ : ℝ → ℂ) : Prop :=
  IsUnboundedJordanParam γ ∧ ∀ ε > 0, ∃ δ > 0, ∀ s t u : ℝ, s < t → u ∈ Set.Icc s t →
    ‖γ t - γ s‖ ≤ δ → ‖γ u - γ s‖ + ‖γ t - γ u‖ ≤ (1 + ε) * ‖γ t - γ s‖

lemma isAsymptoticallyConformalParam_def (γ : ℝ → ℂ) :
    IsAsymptoticallyConformalParam γ = (IsUnboundedJordanParam γ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s t u : ℝ, s < t → u ∈ Set.Icc s t → ‖γ t - γ s‖ ≤ δ →
        ‖γ u - γ s‖ + ‖γ t - γ u‖ ≤ (1 + ε) * ‖γ t - γ s‖) := rfl

@[simp, grind =]
lemma isAsymptoticallyConformalParam_iff {γ : ℝ → ℂ} :
    IsAsymptoticallyConformalParam γ ↔ IsUnboundedJordanParam γ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s t u : ℝ, s < t → u ∈ Set.Icc s t → ‖γ t - γ s‖ ≤ δ →
        ‖γ u - γ s‖ + ‖γ t - γ u‖ ≤ (1 + ε) * ‖γ t - γ s‖ := Iff.rfl

/-- A curve `γ : ℝ → ℂ` is *locally rectifiable* if its extended variation on every compact
interval `[s, t]` (`s ≤ t`) is finite. -/
def IsLocallyRectifiableParam (γ : ℝ → ℂ) : Prop :=
  ∀ s t : ℝ, s ≤ t → eVariationOn γ (Set.Icc s t) < ∞

lemma isLocallyRectifiableParam_def (γ : ℝ → ℂ) :
    IsLocallyRectifiableParam γ = (∀ s t : ℝ, s ≤ t → eVariationOn γ (Set.Icc s t) < ∞) := rfl

@[simp, grind =]
lemma isLocallyRectifiableParam_iff {γ : ℝ → ℂ} :
    IsLocallyRectifiableParam γ ↔ ∀ s t : ℝ, s ≤ t → eVariationOn γ (Set.Icc s t) < ∞ := Iff.rfl

/-- An unbounded Jordan parameterization `γ : ℝ → ℂ` is *chord-arc* if it is locally rectifiable
and there exists `C ≥ 1` such that `(eVariationOn γ (Icc s t)).toReal ≤ C * ‖γ t - γ s‖` for all
`s ≤ t`. -/
def IsChordArcParam (γ : ℝ → ℂ) : Prop :=
  IsUnboundedJordanParam γ ∧ IsLocallyRectifiableParam γ ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s t : ℝ, s ≤ t → (eVariationOn γ (Set.Icc s t)).toReal ≤ C * ‖γ t - γ s‖

lemma isChordArcParam_def (γ : ℝ → ℂ) :
    IsChordArcParam γ = (IsUnboundedJordanParam γ ∧ IsLocallyRectifiableParam γ ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ s t : ℝ, s ≤ t →
        (eVariationOn γ (Set.Icc s t)).toReal ≤ C * ‖γ t - γ s‖) := rfl

@[simp, grind =]
lemma isChordArcParam_iff {γ : ℝ → ℂ} :
    IsChordArcParam γ ↔ IsUnboundedJordanParam γ ∧ IsLocallyRectifiableParam γ ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ s t : ℝ, s ≤ t →
        (eVariationOn γ (Set.Icc s t)).toReal ≤ C * ‖γ t - γ s‖ := Iff.rfl

/-- An unbounded Jordan parameterization `γ : ℝ → ℂ` is *asymptotically smooth* if it is locally
rectifiable and for every `ε > 0` there exists `δ > 0` such that whenever `s < t` and
`‖γ t - γ s‖ ≤ δ`, then `(eVariationOn γ (Icc s t)).toReal ≤ (1 + ε) * ‖γ t - γ s‖`. -/
def IsAsymptoticallySmoothParam (γ : ℝ → ℂ) : Prop :=
  IsUnboundedJordanParam γ ∧ IsLocallyRectifiableParam γ ∧
    ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ, s < t → ‖γ t - γ s‖ ≤ δ →
      (eVariationOn γ (Set.Icc s t)).toReal ≤ (1 + ε) * ‖γ t - γ s‖

lemma isAsymptoticallySmoothParam_def (γ : ℝ → ℂ) :
    IsAsymptoticallySmoothParam γ = (IsUnboundedJordanParam γ ∧ IsLocallyRectifiableParam γ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ, s < t → ‖γ t - γ s‖ ≤ δ →
        (eVariationOn γ (Set.Icc s t)).toReal ≤ (1 + ε) * ‖γ t - γ s‖) := rfl

@[simp, grind =]
lemma isAsymptoticallySmoothParam_iff {γ : ℝ → ℂ} :
    IsAsymptoticallySmoothParam γ ↔ IsUnboundedJordanParam γ ∧ IsLocallyRectifiableParam γ ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ, s < t → ‖γ t - γ s‖ ≤ δ →
        (eVariationOn γ (Set.Icc s t)).toReal ≤ (1 + ε) * ‖γ t - γ s‖ := Iff.rfl

/-- Every asymptotically smooth curve parameterization is asymptotically conformal. -/
theorem IsAsymptoticallySmoothParam.isAsymptoticallyConformalParam {γ : ℝ → ℂ}
    (hγ : IsAsymptoticallySmoothParam γ) : IsAsymptoticallyConformalParam γ := by
  refine ⟨hγ.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsmooth⟩ := hγ.2.2 ε hε
  refine ⟨δ, hδ, fun s t u hst hu hdist ↦ ?_⟩
  have hsplit : eVariationOn γ (Set.Icc s u) + eVariationOn γ (Set.Icc u t) =
      eVariationOn γ (Set.Icc s t) := by
    simpa [Set.univ_inter] using
      eVariationOn.Icc_add_Icc γ (s := Set.univ) hu.1 hu.2 (Set.mem_univ u)
  have hle := ENNReal.toReal_mono (hγ.2.1 s t hst.le).ne <|
    (add_le_add (eVariationOn.edist_le γ (s := Set.Icc s u) ⟨hu.1, le_rfl⟩ ⟨le_rfl, hu.1⟩)
      (eVariationOn.edist_le γ (s := Set.Icc u t) ⟨hu.2, le_rfl⟩ ⟨le_rfl, hu.2⟩)).trans_eq hsplit
  rw [ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _), edist_dist, edist_dist,
    dist_eq_norm, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  exact hle.trans (hsmooth s t hst hdist)

private lemma eVariationOn_ofReal_Icc (s t : ℝ) :
    eVariationOn Complex.ofReal (Set.Icc s t) = ENNReal.ofReal (t - s) := by
  have heq : eVariationOn Complex.ofReal (Set.Icc s t) = eVariationOn id (Set.Icc s t) := by
    simp only [eVariationOn, id_eq]
    exact iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.isometry_ofReal.edist_eq _ _
  rw [heq, eVariationOn_id_Icc]

/-- Positive witness: `Complex.ofReal : ℝ → ℂ` is an asymptotically smooth parameterization. -/
theorem isAsymptoticallySmoothParam_ofReal : IsAsymptoticallySmoothParam Complex.ofReal := by
  refine ⟨isUnboundedJordanParam_ofReal, fun s t _ ↦ by
      rw [eVariationOn_ofReal_Icc]; exact ENNReal.ofReal_lt_top,
    fun ε hε ↦ ⟨1, zero_lt_one, fun s t hst _ ↦ ?_⟩⟩
  rw [eVariationOn_ofReal_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hst)]
  nlinarith

/-- Positive witness: `Complex.ofReal : ℝ → ℂ` is a chord-arc parameterization. -/
theorem isChordArcParam_ofReal : IsChordArcParam Complex.ofReal := by
  refine ⟨isUnboundedJordanParam_ofReal, fun s t _ ↦ by
      rw [eVariationOn_ofReal_Icc]; exact ENNReal.ofReal_lt_top,
    1, le_rfl, fun s t hst ↦ ?_⟩
  rw [eVariationOn_ofReal_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst), one_mul]

/-- Negative witness: `t ↦ if ⌊1 / t⌋₊ % 2 = 1 then 1 else 0` fails `IsLocallyRectifiableParam`
because its total variation on `[0, 1]` is infinite. -/
theorem not_isLocallyRectifiableParam_oscillating :
    ¬ IsLocallyRectifiableParam
      (fun t : ℝ ↦ if Nat.floor (1 / t) % 2 = 1 then (1 : ℂ) else 0) := by
  set γ : ℝ → ℂ := fun t ↦ if Nat.floor (1 / t) % 2 = 1 then 1 else 0
  intro hloc
  have hfin : eVariationOn γ (Set.Icc (0 : ℝ) 1) < ∞ := hloc 0 1 zero_le_one
  obtain ⟨N, hN⟩ := exists_nat_gt (eVariationOn γ (Set.Icc (0 : ℝ) 1)).toReal
  let u : ℕ → ℝ := fun i ↦ if i ≤ 2 * N then 1 / ((2 * N + 1 - i : ℕ) : ℝ) else 1
  have hpos_den : ∀ i ≤ 2 * N, (0 : ℝ) < ((2 * N + 1 - i : ℕ) : ℝ) := fun i hi ↦ by
    exact_mod_cast (by omega : 0 < 2 * N + 1 - i)
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun i ↦ by
    dsimp [u]; split_ifs with h1 h2 h2
    · exact one_div_le_one_div_of_le (hpos_den (i + 1) h2)
        (by exact_mod_cast Nat.sub_le_sub_left i.le_succ _)
    · exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * N + 1 - i)) (hpos_den i h1).le
    · omega
    · exact le_rfl
  have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp [u]; split_ifs with hi
    · exact ⟨by positivity, div_le_one_of_le₀
        (by exact_mod_cast (by omega : 1 ≤ 2 * N + 1 - i)) (hpos_den i hi).le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hval : ∀ m : ℕ, γ (1 / (m : ℝ)) = if m % 2 = 1 then 1 else 0 := fun m ↦ by
    simp only [γ, one_div_one_div, Nat.floor_natCast]
  have hstep : ∀ i ∈ Finset.range (2 * N), edist (γ (u (i + 1))) (γ (u i)) = 1 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hi1 : i ≤ 2 * N := hi.le; have hi2 : i + 1 ≤ 2 * N := hi
    simp only [u, hi1, hi2, ↓reduceIte, hval]
    set k : ℕ := 2 * N + 1 - (i + 1)
    rw [show 2 * N + 1 - i = k + 1 by dsimp [k]; omega]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
  have hge : ((2 * N : ℕ) : ℝ≥0∞) ≤ eVariationOn γ (Set.Icc (0 : ℝ) 1) := by
    calc ((2 * N : ℕ) : ℝ≥0∞)
        = ∑ _i ∈ Finset.range (2 * N), (1 : ℝ≥0∞) := by simp
      _ = ∑ i ∈ Finset.range (2 * N), edist (γ (u (i + 1))) (γ (u i)) :=
          Finset.sum_congr rfl fun i hi ↦ (hstep i hi).symm
      _ ≤ eVariationOn γ (Set.Icc (0 : ℝ) 1) := eVariationOn.sum_le hu_mono hu_mem
  linarith [show (2 * N : ℝ) ≤ (eVariationOn γ (Set.Icc (0 : ℝ) 1)).toReal by
    simpa [ENNReal.toReal_natCast] using ENNReal.toReal_mono hfin.ne hge]

end PlanarCurves

end Complex
