module

public import PaperLib.Geometry.WeakFinsler.Basic

/-!
# Interval Paths, Path Groupoids, and Weak Length Structures

This module formalizes interval paths (`Metric.IntervalPath`) with concatenation, reversal,
restriction, and reparametrization; path groupoids (`Metric.IsPathGroupoid`); weak length
structures (`Metric.IsWeakLengthStructure`) with reversibility and separation properties; and the
induced extended weak metric (`Metric.weakLengthDist`), together with concrete discrete and linear
witnesses.

## Main declarations

- `Metric.IntervalPath`: interval paths $\gamma : [a, b] \to X$ with `startPt`, `endPt`, `const`,
  `IsConstant`, `concat`, `reverse`, `restrict`, and `reparam`.
- `Metric.IsPathGroupoid`, `Metric.isPathGroupoid_univ`: path groupoids closed under constants,
  concatenation, subinterval restriction, and agreement on $[a, b]$.
- `Metric.IsWeakLengthStructure`, `Metric.IsWeakLengthStructure.IsReversible`,
  `Metric.IsWeakLengthStructure.IsSeparating`, `Metric.IsWeakLengthStructure.restrict_add`: weak
  length structures on $(X, \Gamma)$ and subinterval additivity.
- `Metric.weakLengthDist`, `Metric.weakLengthDist_le_of_mem`,
  `Metric.isWeakEMetric_weakLengthDist`, `Metric.isSymmetric_weakLengthDist_of_isReversible`,
  `Metric.isWeakGeodesicSegment_of_eq_weakLengthDist`: the associated extended weak metric
  $\delta_\ell(x, y) = \inf \{\ell(\gamma) : \gamma \in \Gamma_{x, y}\}$ and geodesic minimality.
- `Metric.monotonePaths`, `Metric.monotoneForwardLength`,
  `Metric.isPathGroupoid_monotonePaths`, `Metric.isWeakLengthStructure_monotoneForwardLength`:
  concrete asymmetric path groupoid and weak length structure witness on $\mathbb{R}$.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace Metric

section IntervalPaths

variable {X : Type*}

/-- An interval path in $X$, represented by endpoints $a \le b$ in $\mathbb{R}$ and an underlying
map $\gamma : \mathbb{R} \to X$ evaluated on $[a, b]$. -/
@[ext]
structure IntervalPath (X : Type*) where
  /-- Left endpoint of the parameter interval $[a, b]$. -/
  a : ℝ
  /-- Right endpoint of the parameter interval $[a, b]$. -/
  b : ℝ
  /-- Ordering of endpoints $a \le b$. -/
  le : a ≤ b
  /-- Underlying curve $\mathbb{R} \to X$ representing the path on $[a, b]$. -/
  toFun : ℝ → X

namespace IntervalPath

/-- Initial point $\gamma(a)$ of an interval path $\gamma : [a, b] \to X$. -/
def startPt (γ : IntervalPath X) : X := γ.toFun γ.a

@[simp, grind =] lemma startPt_eq (γ : IntervalPath X) : γ.startPt = γ.toFun γ.a := rfl

/-- Terminal point $\gamma(b)$ of an interval path $\gamma : [a, b] \to X$. -/
def endPt (γ : IntervalPath X) : X := γ.toFun γ.b

@[simp, grind =] lemma endPt_eq (γ : IntervalPath X) : γ.endPt = γ.toFun γ.b := rfl

/-- The constant point path $c_x : [0, 0] \to X$ at $x \in X$. -/
def const (x : X) : IntervalPath X := ⟨0, 0, le_rfl, fun _ ↦ x⟩

lemma const_def (x : X) : const x = ⟨0, 0, le_rfl, fun _ ↦ x⟩ := rfl

@[simp, grind =] lemma const_a (x : X) : (const x).a = 0 := rfl

@[simp, grind =] lemma const_b (x : X) : (const x).b = 0 := rfl

@[simp, grind =] lemma const_toFun (x : X) : (const x).toFun = fun _ ↦ x := rfl

/-- An interval path $\gamma : [a, b] \to X$ is *constant* if $\gamma(t) = \gamma(a)$ for every
$t \in [a, b]$. -/
def IsConstant (γ : IntervalPath X) : Prop :=
  ∀ t ∈ Set.Icc γ.a γ.b, γ.toFun t = γ.toFun γ.a

lemma isConstant_def (γ : IntervalPath X) :
    γ.IsConstant = (∀ t ∈ Set.Icc γ.a γ.b, γ.toFun t = γ.toFun γ.a) := rfl

@[simp, grind =]
lemma isConstant_iff {γ : IntervalPath X} :
    γ.IsConstant ↔ ∀ t ∈ Set.Icc γ.a γ.b, γ.toFun t = γ.toFun γ.a := Iff.rfl

/-- Every degenerate interval path ($a = b$) is constant on $[a, b]$. -/
theorem isConstant_of_eq {γ : IntervalPath X} (hab : γ.a = γ.b) : γ.IsConstant :=
  fun _ ht ↦ congrArg γ.toFun (le_antisymm (ht.2.trans_eq hab.symm) ht.1)

/-- The point path `IntervalPath.const x` is constant. -/
theorem isConstant_const (x : X) : (const x).IsConstant := fun _ _ ↦ rfl

/-- Concatenation $\gamma_1 * \gamma_2 : [a_1, b_1 + b_2 - a_2] \to X$ of two interval paths,
evaluating $\gamma_1(t)$ for $t \le b_1$ and $\gamma_2(t - b_1 + a_2)$ for $t > b_1$. -/
noncomputable def concat (γ₁ γ₂ : IntervalPath X) : IntervalPath X where
  a := γ₁.a
  b := γ₁.b + γ₂.b - γ₂.a
  le := by linarith [γ₁.le, γ₂.le]
  toFun t := if t ≤ γ₁.b then γ₁.toFun t else γ₂.toFun (t - γ₁.b + γ₂.a)

@[simp, grind =] lemma concat_a (γ₁ γ₂ : IntervalPath X) : (γ₁.concat γ₂).a = γ₁.a := rfl

@[simp, grind =] lemma concat_b (γ₁ γ₂ : IntervalPath X) :
    (γ₁.concat γ₂).b = γ₁.b + γ₂.b - γ₂.a := rfl

lemma concat_toFun (γ₁ γ₂ : IntervalPath X) (t : ℝ) :
    (γ₁.concat γ₂).toFun t = if t ≤ γ₁.b then γ₁.toFun t else γ₂.toFun (t - γ₁.b + γ₂.a) := rfl

/-- Evaluation of `γ₁.concat γ₂` on $t \le b_1$. -/
theorem concat_apply_left (γ₁ γ₂ : IntervalPath X) {t : ℝ} (ht : t ≤ γ₁.b) :
    (γ₁.concat γ₂).toFun t = γ₁.toFun t := by simp [concat_toFun, ht]

/-- Evaluation of `γ₁.concat γ₂` on $t > b_1$. -/
theorem concat_apply_of_gt (γ₁ γ₂ : IntervalPath X) {t : ℝ} (ht : γ₁.b < t) :
    (γ₁.concat γ₂).toFun t = γ₂.toFun (t - γ₁.b + γ₂.a) := by simp [concat_toFun, ht.not_ge]

/-- Evaluation of `γ₁.concat γ₂` on $t \ge b_1$ when $\gamma_1(b_1) = \gamma_2(a_2)$. -/
theorem concat_apply_right {γ₁ γ₂ : IntervalPath X} (hjoin : γ₁.toFun γ₁.b = γ₂.toFun γ₂.a)
    {t : ℝ} (ht : γ₁.b ≤ t) :
    (γ₁.concat γ₂).toFun t = γ₂.toFun (t - γ₁.b + γ₂.a) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [concat_toFun, hjoin]
  · exact concat_apply_of_gt γ₁ γ₂ hlt

@[simp, grind =]
theorem concat_apply_a (γ₁ γ₂ : IntervalPath X) :
    (γ₁.concat γ₂).toFun γ₁.a = γ₁.toFun γ₁.a := concat_apply_left γ₁ γ₂ γ₁.le

/-- Terminal point of `γ₁.concat γ₂` is $\gamma_2(b_2)$ when $\gamma_1(b_1) = \gamma_2(a_2)$. -/
theorem concat_apply_b {γ₁ γ₂ : IntervalPath X} (hjoin : γ₁.toFun γ₁.b = γ₂.toFun γ₂.a) :
    (γ₁.concat γ₂).toFun (γ₁.b + γ₂.b - γ₂.a) = γ₂.toFun γ₂.b := by
  rw [concat_apply_right hjoin (by linarith [γ₂.le])]; congr 1; ring

/-- Reversal $\gamma^{-1} : [a, b] \to X$ of an interval path, given by
$\gamma^{-1}(t) = \gamma(a + b - t)$. -/
def reverse (γ : IntervalPath X) : IntervalPath X :=
  ⟨γ.a, γ.b, γ.le, fun t ↦ γ.toFun (γ.a + γ.b - t)⟩

lemma reverse_def (γ : IntervalPath X) :
    γ.reverse = ⟨γ.a, γ.b, γ.le, fun t ↦ γ.toFun (γ.a + γ.b - t)⟩ := rfl

@[simp, grind =] lemma reverse_a (γ : IntervalPath X) : γ.reverse.a = γ.a := rfl

@[simp, grind =] lemma reverse_b (γ : IntervalPath X) : γ.reverse.b = γ.b := rfl

@[simp, grind =] lemma reverse_toFun (γ : IntervalPath X) :
    γ.reverse.toFun = fun t ↦ γ.toFun (γ.a + γ.b - t) := rfl

@[simp, grind =] theorem reverse_reverse (γ : IntervalPath X) : γ.reverse.reverse = γ := by
  ext <;> simp

/-- Restriction $\gamma|_{[c, d]}$ of an interval path $\gamma : [a, b] \to X$ to $[c, d]$. -/
def restrict (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) : IntervalPath X :=
  ⟨c, d, hcd, γ.toFun⟩

lemma restrict_def (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) :
    γ.restrict hcd = ⟨c, d, hcd, γ.toFun⟩ := rfl

@[simp, grind =] lemma restrict_a (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) :
    (γ.restrict hcd).a = c := rfl

@[simp, grind =] lemma restrict_b (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) :
    (γ.restrict hcd).b = d := rfl

@[simp, grind =] lemma restrict_toFun (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) :
    (γ.restrict hcd).toFun = γ.toFun := rfl

/-- Reparametrization $\gamma \circ \varphi : [c, d] \to X$ along
$\varphi : \mathbb{R} \to \mathbb{R}$. -/
def reparam (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) (φ : ℝ → ℝ) : IntervalPath X :=
  ⟨c, d, hcd, γ.toFun ∘ φ⟩

lemma reparam_def (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) (φ : ℝ → ℝ) :
    γ.reparam hcd φ = ⟨c, d, hcd, γ.toFun ∘ φ⟩ := rfl

@[simp, grind =] lemma reparam_a (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) (φ : ℝ → ℝ) :
    (γ.reparam hcd φ).a = c := rfl

@[simp, grind =] lemma reparam_b (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) (φ : ℝ → ℝ) :
    (γ.reparam hcd φ).b = d := rfl

@[simp, grind =] lemma reparam_toFun (γ : IntervalPath X) {c d : ℝ} (hcd : c ≤ d) (φ : ℝ → ℝ) :
    (γ.reparam hcd φ).toFun = γ.toFun ∘ φ := rfl

end IntervalPath

/-- A collection $\Gamma$ of interval paths in $X$ is a *path groupoid* if it contains all constant
point paths $c_x : [0, 0] \to X$, is closed under concatenation of endpoint-compatible paths, is
closed under restriction to compact subintervals $[c, d] \subseteq [a, b]$, and respects equality
of maps on $[a, b]$. -/
def IsPathGroupoid (Γ : Set (IntervalPath X)) : Prop :=
  (∀ x : X, IntervalPath.const x ∈ Γ) ∧
  (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂ ∈ Γ → γ₁.toFun γ₁.b = γ₂.toFun γ₂.a →
    γ₁.concat γ₂ ∈ Γ) ∧
  (∀ ⦃γ : IntervalPath X⦄ ⦃c d : ℝ⦄ (hcd : c ≤ d),
    γ.a ≤ c → d ≤ γ.b → γ ∈ Γ → γ.restrict hcd ∈ Γ) ∧
  (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂.a = γ₁.a → γ₂.b = γ₁.b →
    Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b) → γ₂ ∈ Γ)

lemma isPathGroupoid_def (Γ : Set (IntervalPath X)) :
    IsPathGroupoid Γ =
      ((∀ x : X, IntervalPath.const x ∈ Γ) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂ ∈ Γ → γ₁.toFun γ₁.b = γ₂.toFun γ₂.a →
        γ₁.concat γ₂ ∈ Γ) ∧
      (∀ ⦃γ : IntervalPath X⦄ ⦃c d : ℝ⦄ (hcd : c ≤ d),
        γ.a ≤ c → d ≤ γ.b → γ ∈ Γ → γ.restrict hcd ∈ Γ) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂.a = γ₁.a → γ₂.b = γ₁.b →
        Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b) → γ₂ ∈ Γ)) := rfl

@[simp, grind =]
lemma isPathGroupoid_iff {Γ : Set (IntervalPath X)} :
    IsPathGroupoid Γ ↔
      (∀ x : X, IntervalPath.const x ∈ Γ) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂ ∈ Γ → γ₁.toFun γ₁.b = γ₂.toFun γ₂.a →
        γ₁.concat γ₂ ∈ Γ) ∧
      (∀ ⦃γ : IntervalPath X⦄ ⦃c d : ℝ⦄ (hcd : c ≤ d),
        γ.a ≤ c → d ≤ γ.b → γ ∈ Γ → γ.restrict hcd ∈ Γ) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂.a = γ₁.a → γ₂.b = γ₁.b →
        Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b) → γ₂ ∈ Γ) := Iff.rfl

lemma IsPathGroupoid.const_mem {Γ : Set (IntervalPath X)} (hΓ : IsPathGroupoid Γ) (x : X) :
    IntervalPath.const x ∈ Γ := hΓ.1 x

lemma IsPathGroupoid.concat_mem {Γ : Set (IntervalPath X)} (hΓ : IsPathGroupoid Γ)
    {γ₁ γ₂ : IntervalPath X} (h₁ : γ₁ ∈ Γ) (h₂ : γ₂ ∈ Γ) (hjoin : γ₁.toFun γ₁.b = γ₂.toFun γ₂.a) :
    γ₁.concat γ₂ ∈ Γ := hΓ.2.1 h₁ h₂ hjoin

lemma IsPathGroupoid.restrict_mem {Γ : Set (IntervalPath X)} (hΓ : IsPathGroupoid Γ)
    {γ : IntervalPath X} {c d : ℝ} (hac : γ.a ≤ c) (hcd : c ≤ d) (hdb : d ≤ γ.b) (hγ : γ ∈ Γ) :
    γ.restrict hcd ∈ Γ := hΓ.2.2.1 hcd hac hdb hγ

lemma IsPathGroupoid.congr_mem {Γ : Set (IntervalPath X)} (hΓ : IsPathGroupoid Γ)
    {γ₁ γ₂ : IntervalPath X} (h₁ : γ₁ ∈ Γ) (ha : γ₂.a = γ₁.a) (hb : γ₂.b = γ₁.b)
    (heq : Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b)) : γ₂ ∈ Γ :=
  hΓ.2.2.2 h₁ ha hb heq

/-- The full collection `Set.univ` of all interval paths in $X$ is a path groupoid. -/
theorem isPathGroupoid_univ : IsPathGroupoid (Set.univ : Set (IntervalPath X)) :=
  ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ ↦ trivial⟩

/-- A *weak length structure* on $(X, \Gamma)$ is a functional
$\ell : \text{IntervalPath } X \to \mathbb{R}_{\ge 0}^\infty$ that vanishes on constant paths in
$\Gamma$, is invariant under increasing homeomorphic reparametrizations $[c, d] \to [a, b]$ keeping
the path in $\Gamma$, is additive under concatenation in $\Gamma$, and depends only on the path's
interval and values on $[a, b]$. -/
def IsWeakLengthStructure (Γ : Set (IntervalPath X)) (ℓ : IntervalPath X → ℝ≥0∞) : Prop :=
  (∀ ⦃γ : IntervalPath X⦄, γ ∈ Γ → γ.IsConstant → ℓ γ = 0) ∧
  (∀ ⦃γ : IntervalPath X⦄ ⦃c d : ℝ⦄ ⦃φ : ℝ → ℝ⦄ (hcd : c ≤ d),
    γ ∈ Γ → γ.reparam hcd φ ∈ Γ →
    ContinuousOn φ (Set.Icc c d) → StrictMonoOn φ (Set.Icc c d) →
    φ c = γ.a → φ d = γ.b → ℓ (γ.reparam hcd φ) = ℓ γ) ∧
  (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂ ∈ Γ → γ₁.toFun γ₁.b = γ₂.toFun γ₂.a →
    ℓ (γ₁.concat γ₂) = ℓ γ₁ + ℓ γ₂) ∧
  (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂.a = γ₁.a → γ₂.b = γ₁.b →
    Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b) → ℓ γ₂ = ℓ γ₁)

lemma isWeakLengthStructure_def (Γ : Set (IntervalPath X)) (ℓ : IntervalPath X → ℝ≥0∞) :
    IsWeakLengthStructure Γ ℓ =
      ((∀ ⦃γ : IntervalPath X⦄, γ ∈ Γ → γ.IsConstant → ℓ γ = 0) ∧
      (∀ ⦃γ : IntervalPath X⦄ ⦃c d : ℝ⦄ ⦃φ : ℝ → ℝ⦄ (hcd : c ≤ d),
        γ ∈ Γ → γ.reparam hcd φ ∈ Γ →
        ContinuousOn φ (Set.Icc c d) → StrictMonoOn φ (Set.Icc c d) →
        φ c = γ.a → φ d = γ.b → ℓ (γ.reparam hcd φ) = ℓ γ) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂ ∈ Γ → γ₁.toFun γ₁.b = γ₂.toFun γ₂.a →
        ℓ (γ₁.concat γ₂) = ℓ γ₁ + ℓ γ₂) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂.a = γ₁.a → γ₂.b = γ₁.b →
        Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b) → ℓ γ₂ = ℓ γ₁)) := rfl

@[simp, grind =]
lemma isWeakLengthStructure_iff {Γ : Set (IntervalPath X)} {ℓ : IntervalPath X → ℝ≥0∞} :
    IsWeakLengthStructure Γ ℓ ↔
      (∀ ⦃γ : IntervalPath X⦄, γ ∈ Γ → γ.IsConstant → ℓ γ = 0) ∧
      (∀ ⦃γ : IntervalPath X⦄ ⦃c d : ℝ⦄ ⦃φ : ℝ → ℝ⦄ (hcd : c ≤ d),
        γ ∈ Γ → γ.reparam hcd φ ∈ Γ →
        ContinuousOn φ (Set.Icc c d) → StrictMonoOn φ (Set.Icc c d) →
        φ c = γ.a → φ d = γ.b → ℓ (γ.reparam hcd φ) = ℓ γ) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂ ∈ Γ → γ₁.toFun γ₁.b = γ₂.toFun γ₂.a →
        ℓ (γ₁.concat γ₂) = ℓ γ₁ + ℓ γ₂) ∧
      (∀ ⦃γ₁ γ₂ : IntervalPath X⦄, γ₁ ∈ Γ → γ₂.a = γ₁.a → γ₂.b = γ₁.b →
        Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b) → ℓ γ₂ = ℓ γ₁) := Iff.rfl

lemma IsWeakLengthStructure.map_isConstant {Γ : Set (IntervalPath X)} {ℓ : IntervalPath X → ℝ≥0∞}
    (hℓ : IsWeakLengthStructure Γ ℓ) {γ : IntervalPath X} (hγ : γ ∈ Γ) (hc : γ.IsConstant) :
    ℓ γ = 0 := hℓ.1 hγ hc

lemma IsWeakLengthStructure.map_reparam {Γ : Set (IntervalPath X)} {ℓ : IntervalPath X → ℝ≥0∞}
    (hℓ : IsWeakLengthStructure Γ ℓ) {γ : IntervalPath X} {c d : ℝ} {φ : ℝ → ℝ} (hcd : c ≤ d)
    (hγ : γ ∈ Γ) (hφγ : γ.reparam hcd φ ∈ Γ) (hcont : ContinuousOn φ (Set.Icc c d))
    (hmono : StrictMonoOn φ (Set.Icc c d)) (hφc : φ c = γ.a) (hφd : φ d = γ.b) :
    ℓ (γ.reparam hcd φ) = ℓ γ :=
  hℓ.2.1 hcd hγ hφγ hcont hmono hφc hφd

lemma IsWeakLengthStructure.map_concat {Γ : Set (IntervalPath X)} {ℓ : IntervalPath X → ℝ≥0∞}
    (hℓ : IsWeakLengthStructure Γ ℓ) {γ₁ γ₂ : IntervalPath X} (h₁ : γ₁ ∈ Γ) (h₂ : γ₂ ∈ Γ)
    (hjoin : γ₁.toFun γ₁.b = γ₂.toFun γ₂.a) :
    ℓ (γ₁.concat γ₂) = ℓ γ₁ + ℓ γ₂ :=
  hℓ.2.2.1 h₁ h₂ hjoin

lemma IsWeakLengthStructure.congr {Γ : Set (IntervalPath X)} {ℓ : IntervalPath X → ℝ≥0∞}
    (hℓ : IsWeakLengthStructure Γ ℓ) {γ₁ γ₂ : IntervalPath X} (h₁ : γ₁ ∈ Γ)
    (ha : γ₂.a = γ₁.a) (hb : γ₂.b = γ₁.b)
    (heq : Set.EqOn γ₂.toFun γ₁.toFun (Set.Icc γ₁.a γ₁.b)) : ℓ γ₂ = ℓ γ₁ :=
  hℓ.2.2.2 h₁ ha hb heq

/-- Subinterval additivity of a weak length structure: for $a \le c \le d \le e \le b$,
$\ell(\gamma|_{[c, e]}) = \ell(\gamma|_{[c, d]}) + \ell(\gamma|_{[d, e]})$. -/
theorem IsWeakLengthStructure.restrict_add {Γ : Set (IntervalPath X)} {ℓ : IntervalPath X → ℝ≥0∞}
    (hΓ : IsPathGroupoid Γ) (hℓ : IsWeakLengthStructure Γ ℓ) {γ : IntervalPath X} (hγ : γ ∈ Γ)
    {c d e : ℝ} (hac : γ.a ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (heb : e ≤ γ.b) :
    ℓ (γ.restrict (hcd.trans hde)) = ℓ (γ.restrict hcd) + ℓ (γ.restrict hde) := by
  let γ₁ := γ.restrict hcd
  let γ₂ := γ.restrict hde
  have h₁ : γ₁ ∈ Γ := hΓ.restrict_mem hac hcd (hde.trans heb) hγ
  have h₂ : γ₂ ∈ Γ := hΓ.restrict_mem (hac.trans hcd) hde heb hγ
  have h₁₂ : γ₁.concat γ₂ ∈ Γ := hΓ.concat_mem h₁ h₂ rfl
  rw [← hℓ.map_concat h₁ h₂ rfl]
  have hfun : (γ.restrict (hcd.trans hde)).toFun = (γ₁.concat γ₂).toFun := by
    ext t
    rcases le_or_gt t d with htd | hdt
    · simp [γ₁, γ₂, IntervalPath.concat_toFun, htd]
    · simp only [γ₁, γ₂, IntervalPath.concat_toFun, hdt.not_ge, ↓reduceIte,
        IntervalPath.restrict_a, IntervalPath.restrict_b, IntervalPath.restrict_toFun]
      congr 1; ring
  exact hℓ.congr h₁₂ rfl (by simp [γ₁, γ₂]) (hfun ▸ Set.eqOn_refl _ _)

/-- A weak length structure $\ell$ on $(X, \Gamma)$ is *reversible* if $\gamma^{-1} \in \Gamma$ and
$\ell(\gamma^{-1}) = \ell(\gamma)$ for every $\gamma \in \Gamma$. -/
def IsWeakLengthStructure.IsReversible (Γ : Set (IntervalPath X))
    (ℓ : IntervalPath X → ℝ≥0∞) : Prop :=
  ∀ ⦃γ : IntervalPath X⦄, γ ∈ Γ → γ.reverse ∈ Γ ∧ ℓ γ.reverse = ℓ γ

@[simp, grind =]
lemma IsWeakLengthStructure.isReversible_iff {Γ : Set (IntervalPath X)}
    {ℓ : IntervalPath X → ℝ≥0∞} :
    IsWeakLengthStructure.IsReversible Γ ℓ ↔
      ∀ ⦃γ : IntervalPath X⦄, γ ∈ Γ → γ.reverse ∈ Γ ∧ ℓ γ.reverse = ℓ γ := Iff.rfl

/-- A weak length structure $\ell$ on $(X, \Gamma)$ is *separating* if for every
$\gamma \in \Gamma$, $\ell(\gamma) = 0$ holds if and only if $\gamma$ is constant. -/
def IsWeakLengthStructure.IsSeparating (Γ : Set (IntervalPath X))
    (ℓ : IntervalPath X → ℝ≥0∞) : Prop :=
  ∀ ⦃γ : IntervalPath X⦄, γ ∈ Γ → (ℓ γ = 0 ↔ γ.IsConstant)

@[simp, grind =]
lemma IsWeakLengthStructure.isSeparating_iff {Γ : Set (IntervalPath X)}
    {ℓ : IntervalPath X → ℝ≥0∞} :
    IsWeakLengthStructure.IsSeparating Γ ℓ ↔
      ∀ ⦃γ : IntervalPath X⦄, γ ∈ Γ → (ℓ γ = 0 ↔ γ.IsConstant) := Iff.rfl

/-- Associated extended weak metric $\delta_\ell(x, y) = \inf \{\ell(\gamma) : \gamma \in \Gamma,
\gamma(a) = x, \gamma(b) = y\}$ of a weak length structure $(X, \Gamma, \ell)$. -/
noncomputable def weakLengthDist (Γ : Set (IntervalPath X)) (ℓ : IntervalPath X → ℝ≥0∞)
    (x y : X) : ℝ≥0∞ :=
  sInf (ℓ '' {γ ∈ Γ | γ.toFun γ.a = x ∧ γ.toFun γ.b = y})

lemma weakLengthDist_def (Γ : Set (IntervalPath X)) (ℓ : IntervalPath X → ℝ≥0∞) (x y : X) :
    weakLengthDist Γ ℓ x y = sInf (ℓ '' {γ ∈ Γ | γ.toFun γ.a = x ∧ γ.toFun γ.b = y}) := rfl

/-- For every path $\gamma \in \Gamma$ joining $x$ to $y$, $\delta_\ell(x, y) \le \ell(\gamma)$. -/
theorem weakLengthDist_le_of_mem {Γ : Set (IntervalPath X)} (ℓ : IntervalPath X → ℝ≥0∞)
    {γ : IntervalPath X} {x y : X} (hγ : γ ∈ Γ) (hx : γ.toFun γ.a = x) (hy : γ.toFun γ.b = y) :
    weakLengthDist Γ ℓ x y ≤ ℓ γ :=
  sInf_le ⟨γ, ⟨hγ, hx, hy⟩, rfl⟩

/-- For every path $\gamma \in \Gamma$, $\delta_\ell(\gamma(a), \gamma(b)) \le \ell(\gamma)$. -/
theorem weakLengthDist_le {Γ : Set (IntervalPath X)} (ℓ : IntervalPath X → ℝ≥0∞)
    {γ : IntervalPath X} (hγ : γ ∈ Γ) :
    weakLengthDist Γ ℓ (γ.toFun γ.a) (γ.toFun γ.b) ≤ ℓ γ :=
  weakLengthDist_le_of_mem ℓ hγ rfl rfl

/-- The associated distance $\delta_\ell$ of any weak length structure on a path groupoid is an
extended weak metric on $X$. -/
theorem isWeakEMetric_weakLengthDist {Γ : Set (IntervalPath X)} {ℓ : IntervalPath X → ℝ≥0∞}
    (hΓ : IsPathGroupoid Γ) (hℓ : IsWeakLengthStructure Γ ℓ) :
    IsWeakEMetric (weakLengthDist Γ ℓ) := by
  refine ⟨fun x ↦ le_antisymm ((weakLengthDist_le_of_mem ℓ (hΓ.const_mem x) rfl rfl).trans_eq
    (hℓ.map_isConstant (hΓ.const_mem x) (IntervalPath.isConstant_const x))) zero_le,
    fun x y z ↦ ?_⟩
  rw [weakLengthDist_def Γ ℓ x y, weakLengthDist_def Γ ℓ y z]
  simp only [sInf_image, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun γ₂ hγ₂ ↦ le_iInf₂ fun γ₁ hγ₁ ↦ ?_
  have hjoin : γ₁.toFun γ₁.b = γ₂.toFun γ₂.a := hγ₁.2.2.trans hγ₂.2.1.symm
  have hcat : γ₁.concat γ₂ ∈ Γ := hΓ.concat_mem hγ₁.1 hγ₂.1 hjoin
  have ha : (γ₁.concat γ₂).toFun (γ₁.concat γ₂).a = x := by
    simp [IntervalPath.concat_apply_a, hγ₁.2.1]
  have hb : (γ₁.concat γ₂).toFun (γ₁.concat γ₂).b = z := by
    simp [IntervalPath.concat_apply_b hjoin, hγ₂.2.2]
  exact (weakLengthDist_le_of_mem ℓ hcat ha hb).trans_eq (hℓ.map_concat hγ₁.1 hγ₂.1 hjoin)

/-- If a weak length structure $(X, \Gamma, \ell)$ is reversible, then its associated weak metric
$\delta_\ell$ is symmetric. -/
theorem isSymmetric_weakLengthDist_of_isReversible {Γ : Set (IntervalPath X)}
    {ℓ : IntervalPath X → ℝ≥0∞} (hrev : IsWeakLengthStructure.IsReversible Γ ℓ) :
    IsWeakEMetric.IsSymmetric (weakLengthDist Γ ℓ) := by
  have hle : ∀ u v : X, weakLengthDist Γ ℓ v u ≤ weakLengthDist Γ ℓ u v := fun u v ↦ by
    rw [weakLengthDist_def Γ ℓ u v]
    refine le_sInf ?_
    rintro _ ⟨γ, ⟨hγ, hu, hv⟩, rfl⟩
    obtain ⟨hγrev, hlen⟩ := hrev hγ
    exact (weakLengthDist_le_of_mem ℓ hγrev (by simp [hv]) (by simp [hu])).trans_eq hlen
  exact fun x y ↦ le_antisymm (hle y x) (hle x y)

private lemma eq_of_le_of_add3_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ≥0∞}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (hfin : b₁ + b₂ + b₃ < ⊤) (hsum : b₁ + b₂ + b₃ ≤ a₁ + a₂ + a₃) : a₂ = b₂ := by
  have hb₁₂ : b₁ + b₂ < ⊤ := lt_of_le_of_lt le_self_add hfin
  have hb₁ : b₁ < ⊤ := lt_of_le_of_lt le_self_add hb₁₂
  have hb₂ : b₂ < ⊤ := lt_of_le_of_lt le_add_self hb₁₂
  have hb₃ : b₃ < ⊤ := lt_of_le_of_lt le_add_self hfin
  have ha₁ : a₁ ≠ ⊤ := (lt_of_le_of_lt h₁ hb₁).ne
  have ha₂ : a₂ ≠ ⊤ := (lt_of_le_of_lt h₂ hb₂).ne
  have ha₃ : a₃ ≠ ⊤ := (lt_of_le_of_lt h₃ hb₃).ne
  have ha₁₂ : a₁ + a₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha₁, ha₂⟩
  rw [← ENNReal.ofReal_toReal ha₂, ← ENNReal.ofReal_toReal hb₂.ne]
  congr 1
  have hr₁ := ENNReal.toReal_mono hb₁.ne h₁
  have hr₂ := ENNReal.toReal_mono hb₂.ne h₂
  have hr₃ := ENNReal.toReal_mono hb₃.ne h₃
  have hrs := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha₁₂, ha₃⟩) hsum
  rw [ENNReal.toReal_add hb₁₂.ne hb₃.ne, ENNReal.toReal_add hb₁.ne hb₂.ne,
    ENNReal.toReal_add ha₁₂ ha₃, ENNReal.toReal_add ha₁ ha₂] at hrs
  linarith

/-- Any path $\gamma \in \Gamma$ realizing the finite weak length distance
$\ell(\gamma) = \delta_\ell(\gamma(a), \gamma(b)) < \top$ is a weak geodesic segment for
$\delta_\ell$. -/
theorem isWeakGeodesicSegment_of_eq_weakLengthDist {Γ : Set (IntervalPath X)}
    {ℓ : IntervalPath X → ℝ≥0∞} (hΓ : IsPathGroupoid Γ) (hℓ : IsWeakLengthStructure Γ ℓ)
    {γ : IntervalPath X} (hγ : γ ∈ Γ)
    (heq : ℓ γ = weakLengthDist Γ ℓ (γ.toFun γ.a) (γ.toFun γ.b)) (hfin : ℓ γ < ⊤) :
    IsWeakGeodesicSegment (weakLengthDist Γ ℓ) γ.toFun γ.a γ.b (γ.toFun γ.a) (γ.toFun γ.b) := by
  have hδ : IsWeakEMetric (weakLengthDist Γ ℓ) := isWeakEMetric_weakLengthDist hΓ hℓ
  refine ⟨γ.le, rfl, rfl, fun t₁ t₂ t₃ ht₁ ht₂ ht₃ h₁₂ h₂₃ ↦ ?_⟩
  let γ₁ := γ.restrict ht₁.1
  let γ₂ := γ.restrict h₁₂
  let γ₃ := γ.restrict h₂₃
  let γ₄ := γ.restrict ht₃.2
  let γ₂₃ := γ.restrict (h₁₂.trans h₂₃)
  have hsum₂₃ : ℓ γ₂₃ = ℓ γ₂ + ℓ γ₃ := hℓ.restrict_add hΓ hγ ht₁.1 h₁₂ h₂₃ ht₃.2
  have hsum_all : ℓ γ = ℓ γ₁ + ℓ γ₂₃ + ℓ γ₄ := by
    calc
      ℓ γ = ℓ (γ.restrict γ.le) := rfl
      _ = ℓ (γ.restrict ht₃.1) + ℓ γ₄ := hℓ.restrict_add hΓ hγ le_rfl ht₃.1 ht₃.2 le_rfl
      _ = ℓ γ₁ + ℓ γ₂₃ + ℓ γ₄ := by
        rw [hℓ.restrict_add hΓ hγ le_rfl ht₁.1 (h₁₂.trans h₂₃) ht₃.2]
  have hd₁ := weakLengthDist_le ℓ (hΓ.restrict_mem le_rfl ht₁.1 ht₁.2 hγ)
  have hd₂ := weakLengthDist_le ℓ (hΓ.restrict_mem ht₁.1 h₁₂ ht₂.2 hγ)
  have hd₃ := weakLengthDist_le ℓ (hΓ.restrict_mem ht₂.1 h₂₃ ht₃.2 hγ)
  have hd₄ := weakLengthDist_le ℓ (hΓ.restrict_mem ht₃.1 ht₃.2 le_rfl hγ)
  have hd₂₃ := weakLengthDist_le ℓ (hΓ.restrict_mem ht₁.1 (h₁₂.trans h₂₃) ht₃.2 hγ)
  have htri₃ : ℓ γ₁ + ℓ γ₂₃ + ℓ γ₄ ≤
      weakLengthDist Γ ℓ (γ.toFun γ.a) (γ.toFun t₁) +
        weakLengthDist Γ ℓ (γ.toFun t₁) (γ.toFun t₃) +
        weakLengthDist Γ ℓ (γ.toFun t₃) (γ.toFun γ.b) := by
    rw [← hsum_all, heq]; exact hδ.triangle4 _ _ _ _
  have hfin_sum : ℓ γ₁ + ℓ γ₂₃ + ℓ γ₄ < ⊤ := hsum_all ▸ hfin
  have hd₂₃_eq : weakLengthDist Γ ℓ (γ.toFun t₁) (γ.toFun t₃) = ℓ γ₂₃ :=
    eq_of_le_of_add3_le hd₁ hd₂₃ hd₄ hfin_sum htri₃
  have hmid : weakLengthDist Γ ℓ (γ.toFun t₁) (γ.toFun t₂) +
      weakLengthDist Γ ℓ (γ.toFun t₂) (γ.toFun t₃) = ℓ γ₂₃ := by
    refine eq_of_le_of_add3_le hd₁ (hsum₂₃ ▸ add_le_add hd₂ hd₃) hd₄ hfin_sum (htri₃.trans ?_)
    exact add_le_add (add_le_add_right (hδ.triangle _ (γ.toFun t₂) _) _) le_rfl
  rw [hd₂₃_eq, hmid]

end IntervalPaths

section Witnesses

/-- Asymmetric monotone forward-increment length functional on monotone interval paths in
$\mathbb{R}$, given by $\ell_+(\gamma) = \mathrm{ofReal}(\gamma(b) - \gamma(a))$. -/
noncomputable def monotoneForwardLength (γ : IntervalPath ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (γ.toFun γ.b - γ.toFun γ.a)

/-- The set of monotone-nondecreasing interval paths in $\mathbb{R}$. -/
def monotonePaths : Set (IntervalPath ℝ) :=
  {γ : IntervalPath ℝ | MonotoneOn γ.toFun (Set.Icc γ.a γ.b)}

@[simp, grind =]
lemma mem_monotonePaths {γ : IntervalPath ℝ} :
    γ ∈ monotonePaths ↔ MonotoneOn γ.toFun (Set.Icc γ.a γ.b) := Iff.rfl

/-- Positive witness: `monotonePaths` is a path groupoid on $\mathbb{R}$. -/
theorem isPathGroupoid_monotonePaths : IsPathGroupoid monotonePaths := by
  refine ⟨fun _ _ _ _ _ _ ↦ le_rfl, fun γ₁ γ₂ h₁ h₂ hjoin s hs t ht hst ↦ ?_,
    fun γ c d hcd hac hdb hγ s hs t ht hst ↦
      hγ ⟨hac.trans hs.1, hs.2.trans hdb⟩ ⟨hac.trans ht.1, ht.2.trans hdb⟩ hst,
    fun γ₁ γ₂ h₁ ha hb heq s hs t ht hst ↦ ?_⟩
  · simp only [IntervalPath.concat_a, IntervalPath.concat_b, Set.mem_Icc] at hs ht
    rcases le_or_gt s γ₁.b with hs1 | hs1 <;> rcases le_or_gt t γ₁.b with ht1 | ht1
    · rw [IntervalPath.concat_apply_left γ₁ γ₂ hs1, IntervalPath.concat_apply_left γ₁ γ₂ ht1]
      exact h₁ ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hst
    · rw [IntervalPath.concat_apply_left γ₁ γ₂ hs1,
        IntervalPath.concat_apply_right hjoin (le_of_lt ht1)]
      have hmid₁ : γ₁.toFun s ≤ γ₁.toFun γ₁.b := h₁ ⟨hs.1, hs1⟩ ⟨γ₁.le, le_rfl⟩ hs1
      have hmid₂ : γ₂.toFun γ₂.a ≤ γ₂.toFun (t - γ₁.b + γ₂.a) :=
        h₂ ⟨le_rfl, γ₂.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    · exact absurd (lt_of_lt_of_le hs1 (hst.trans ht1)) (lt_irrefl _)
    · rw [IntervalPath.concat_apply_right hjoin (le_of_lt hs1),
        IntervalPath.concat_apply_right hjoin (le_of_lt ht1)]
      exact h₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · rw [ha, hb] at hs ht
    rw [heq hs, heq ht]
    exact h₁ hs ht hst

/-- Positive witness: `monotoneForwardLength` is a weak length structure on
$(\mathbb{R}, \mathrm{monotonePaths})$ whose associated distance equals `lawvereEDist` on ordered
pairs $x \le y$. -/
theorem isWeakLengthStructure_monotoneForwardLength :
    IsWeakLengthStructure monotonePaths monotoneForwardLength := by
  refine ⟨fun γ _ hc ↦ ?_, fun γ c d φ hcd _ _ _ _ hφc hφd ↦ ?_,
    fun γ₁ γ₂ h₁ h₂ hjoin ↦ ?_, fun γ₁ γ₂ h₁ ha hb heq ↦ ?_⟩
  · simp only [monotoneForwardLength, ENNReal.ofReal_eq_zero, sub_nonpos]
    exact le_of_eq (hc γ.b ⟨γ.le, le_rfl⟩)
  · simp [monotoneForwardLength, hφc, hφd]
  · have hnonneg₁ : 0 ≤ γ₁.toFun γ₁.b - γ₁.toFun γ₁.a :=
      sub_nonneg.mpr (h₁ ⟨le_rfl, γ₁.le⟩ ⟨γ₁.le, le_rfl⟩ γ₁.le)
    have hnonneg₂ : 0 ≤ γ₂.toFun γ₂.b - γ₂.toFun γ₂.a :=
      sub_nonneg.mpr (h₂ ⟨le_rfl, γ₂.le⟩ ⟨γ₂.le, le_rfl⟩ γ₂.le)
    simp only [monotoneForwardLength, IntervalPath.concat_apply_a, IntervalPath.concat_a,
      IntervalPath.concat_b, IntervalPath.concat_apply_b hjoin]
    rw [← ENNReal.ofReal_add hnonneg₁ hnonneg₂]
    congr 1; linarith
  · simp only [monotoneForwardLength, ha, hb]
    rw [heq ⟨le_rfl, γ₁.le⟩, heq ⟨γ₁.le, le_rfl⟩]

end Witnesses

end Metric

end
