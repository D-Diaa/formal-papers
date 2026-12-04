module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanDomains
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Sphere.Connected

/-!
# Immersed Constant-Mean-Curvature Hypersurfaces and the Planar Counterexample

Coupled `C^2` oriented hypersurface immersions `(ι, N) : M → ℝ^{n+1}`, shape-operator curvatures
`H = \mathrm{tr}(S)` and `|A|^2 = \mathrm{tr}(S^2)`, induced Riemannian area measures, Barbosa–do
Carmo volume-preserving stability, enclosing-sphere nonvanishing of mean curvature on compact
nonempty immersions (`n ≥ 1`), and the standard Lean axioms planar double-circle refutation of
Hopf's question
in dimension `n = 1`.

## Main declarations

* `HypersurfaceRigidity.IsC2ImmersionChart`, `HypersurfaceRigidity.IsC2OrientedImmersion`,
  `HypersurfaceRigidity.HasImmersionCurvature`, `HypersurfaceRigidity.HasImmersionMeanCurvature`,
  `HypersurfaceRigidity.HasImmersionGradSq`, `HypersurfaceRigidity.chartGramMatrix`,
  `HypersurfaceRigidity.chartAreaDensity`, `HypersurfaceRigidity.IsImmersionAreaMeasure`,
  `HypersurfaceRigidity.IsVolumePreservingStableImmersion`, `HypersurfaceRigidity.HopfQuestionFor`:
  coupled `C^2` oriented immersions, shape-operator curvatures, intrinsic squared gradient, area
  measure, volume-preserving Jacobi stability, and Hopf's question in dimension `n`.
* `HypersurfaceRigidity.hasImmersionCurvature_unique`,
  `HypersurfaceRigidity.hasImmersionMeanCurvature_unique`,
  `HypersurfaceRigidity.hasImmersionGradSq_unique`,
  `HypersurfaceRigidity.hasImmersionGradSq_nonneg`,
  `HypersurfaceRigidity.isC2OrientedImmersion_sphere`,
  `HypersurfaceRigidity.hasImmersionCurvature_sphere`,
  `HypersurfaceRigidity.hasImmersionMeanCurvature_sphere`,
  `HypersurfaceRigidity.isVolumePreservingStableImmersion_hyperplane`,
  `HypersurfaceRigidity.not_isC2OrientedImmersion_unit`:
  intrinsic uniqueness, nonnegativity, and sphere, hyperplane, and one-point witnesses.
* `HypersurfaceRigidity.exists_immersionMeanCurvature_ne_zero_of_compact`,
  `HypersurfaceRigidity.exists_ne_zero_const_immersionMeanCurvature_iff`,
  `HypersurfaceRigidity.hopfQuestionFor_iff_forall_const`:
  enclosing-sphere proof that every compact nonempty `C^2` oriented immersion (`n ≥ 1`) has a point
  of nonzero mean curvature, eliminating the `c ≠ 0` side condition for constant `H`.
* `HypersurfaceRigidity.planarDoubleCircle`, `HypersurfaceRigidity.connectedSpace_unitCircle`,
  `HypersurfaceRigidity.isC2OrientedImmersion_planarDoubleCircle`,
  `HypersurfaceRigidity.hasImmersionCurvature_planarDoubleCircle`,
  `HypersurfaceRigidity.hasImmersionMeanCurvature_planarDoubleCircle`,
  `HypersurfaceRigidity.not_injective_planarDoubleCircle`,
  `HypersurfaceRigidity.not_isEmbeddedSphereImage_planarDoubleCircle`,
  `HypersurfaceRigidity.not_hopfQuestionFor_one`:
  the planar double-covering immersion `S^1 → ℝ^2` with `H ≡ 1` and `|A|^2 ≡ 1` refuting
  `HopfQuestionFor 1` under standard Lean axioms.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Section 1: Coupled `C^2` oriented immersions, curvature, stability, and Hopf's question -/

section CoupledImmersions
variable (n : ℕ) {M : Type*} [TopologicalSpace M] (ι N : M → Euc[n + 1])

/-- Local `C^2` immersion chart `(U, V, φ, ψ)` for `(ι, N)` from `M` into `ℝ^{n+1}`: `φ : U ↔ V : ψ`
is a local homeomorphism with `C^2` map `ι ∘ φ`, `C^1` normal `N ∘ φ`, injective differential
`d(ι ∘ φ)(u)`, and `N(φ u)` orthogonal to the tangent image. -/
def IsC2ImmersionChart (U : Set Euc[n]) (V : Set M) (φ : Euc[n] → M) (ψ : M → Euc[n]) : Prop :=
  IsOpen U ∧ IsOpen V ∧ MapsTo φ U V ∧ MapsTo ψ V U ∧ LeftInvOn ψ φ U ∧ RightInvOn ψ φ V ∧
    ContinuousOn φ U ∧ ContinuousOn ψ V ∧ ContDiffOn ℝ 2 (ι ∘ φ) U ∧ ContDiffOn ℝ 1 (N ∘ φ) U ∧
    (∀ u ∈ U, Function.Injective (fderiv ℝ (ι ∘ φ) u)) ∧
    (∀ u ∈ U, ∀ v, inner ℝ (N (φ u)) (fderiv ℝ (ι ∘ φ) u v) = 0)

@[simp] lemma isC2ImmersionChart_iff (U : Set Euc[n]) (V : Set M)
    (φ : Euc[n] → M) (ψ : M → Euc[n]) :
    IsC2ImmersionChart n ι N U V φ ψ ↔
      IsOpen U ∧ IsOpen V ∧ MapsTo φ U V ∧ MapsTo ψ V U ∧ LeftInvOn ψ φ U ∧ RightInvOn ψ φ V ∧
        ContinuousOn φ U ∧ ContinuousOn ψ V ∧ ContDiffOn ℝ 2 (ι ∘ φ) U ∧
        ContDiffOn ℝ 1 (N ∘ φ) U ∧ (∀ u ∈ U, Function.Injective (fderiv ℝ (ι ∘ φ) u)) ∧
        (∀ u ∈ U, ∀ v, inner ℝ (N (φ u)) (fderiv ℝ (ι ∘ φ) u v) = 0) := Iff.rfl

/-- A `C^2` oriented hypersurface immersion `(ι, N)` from `M` into `ℝ^{n+1}`: continuous `ι, N`
with `‖N p‖ = 1` everywhere and a `C^2` immersion chart covering every point. -/
def IsC2OrientedImmersion : Prop :=
  Continuous ι ∧ Continuous N ∧ (∀ p, ‖N p‖ = 1) ∧
    ∀ p : M, ∃ U V φ ψ, p ∈ V ∧ IsC2ImmersionChart n ι N U V φ ψ

@[simp] lemma isC2OrientedImmersion_iff :
    IsC2OrientedImmersion n ι N ↔
      Continuous ι ∧ Continuous N ∧ (∀ p, ‖N p‖ = 1) ∧
        ∀ p : M, ∃ U V φ ψ, p ∈ V ∧ IsC2ImmersionChart n ι N U V φ ψ := Iff.rfl

/-- Oriented `C^2` immersion `(ι, N)` with unnormalized mean curvature `H = \mathrm{tr}(S)` and
squared second fundamental form `A2 = |A|^2 = \mathrm{tr}(S^2)` via the chart shape operator `S`. -/
def HasImmersionCurvature (H A2 : M → ℝ) : Prop :=
  IsC2OrientedImmersion n ι N ∧
    ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ → ∀ u ∈ U,
      ∃ S : Euc[n] →L[ℝ] Euc[n],
        (∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ (ι ∘ φ) u (S v)) ∧
        H (φ u) = LinearMap.trace ℝ _ S.toLinearMap ∧
        A2 (φ u) = LinearMap.trace ℝ _ (S.toLinearMap.comp S.toLinearMap)

@[simp] lemma hasImmersionCurvature_iff (H A2 : M → ℝ) :
    HasImmersionCurvature n ι N H A2 ↔
      IsC2OrientedImmersion n ι N ∧
        ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ → ∀ u ∈ U,
          ∃ S : Euc[n] →L[ℝ] Euc[n],
            (∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ (ι ∘ φ) u (S v)) ∧
            H (φ u) = LinearMap.trace ℝ _ S.toLinearMap ∧
            A2 (φ u) = LinearMap.trace ℝ _ (S.toLinearMap.comp S.toLinearMap) := Iff.rfl

/-- Oriented `C^2` immersion `(ι, N)` having unnormalized mean curvature `H`. -/
def HasImmersionMeanCurvature (H : M → ℝ) : Prop :=
  ∃ A2 : M → ℝ, HasImmersionCurvature n ι N H A2

@[simp] lemma hasImmersionMeanCurvature_iff (H : M → ℝ) :
    HasImmersionMeanCurvature n ι N H ↔ ∃ A2 : M → ℝ, HasImmersionCurvature n ι N H A2 := Iff.rfl

/-- A `C^1` function `f : M → ℝ` on `(ι, N)` has intrinsic squared gradient `g2 = |∇_M f|^2` when
in every `C^2` chart `f ∘ φ` is `C^1` and the metric gradient vector has squared norm `g2 (φ u)`. -/
def HasImmersionGradSq (f g2 : M → ℝ) : Prop :=
  ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ →
    ContDiffOn ℝ 1 (f ∘ φ) U ∧
    ∀ u ∈ U, ∃ g : Euc[n],
      (∀ v, inner ℝ (fderiv ℝ (ι ∘ φ) u g) (fderiv ℝ (ι ∘ φ) u v) = fderiv ℝ (f ∘ φ) u v) ∧
      g2 (φ u) = ‖fderiv ℝ (ι ∘ φ) u g‖ ^ 2

@[simp] lemma hasImmersionGradSq_iff (f g2 : M → ℝ) :
    HasImmersionGradSq n ι N f g2 ↔
      ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ →
        ContDiffOn ℝ 1 (f ∘ φ) U ∧
        ∀ u ∈ U, ∃ g : Euc[n],
          (∀ v, inner ℝ (fderiv ℝ (ι ∘ φ) u g) (fderiv ℝ (ι ∘ φ) u v) = fderiv ℝ (f ∘ φ) u v) ∧
          g2 (φ u) = ‖fderiv ℝ (ι ∘ φ) u g‖ ^ 2 := Iff.rfl

/-- Any constant function on an oriented immersion has intrinsic squared gradient `0`. -/
theorem hasImmersionGradSq_const (c : ℝ) :
    HasImmersionGradSq n ι N (fun _ ↦ c) (fun _ ↦ 0) := fun _ _ _ _ _ ↦
  ⟨contDiffOn_const, fun _ _ ↦ ⟨0, fun _ ↦ by simp [Function.comp_def], by simp⟩⟩

end CoupledImmersions

/-- Every `HasImmersionCurvature` witness carries a `C^2` oriented immersion `(ι, N)`. -/
theorem HasImmersionCurvature.isC2OrientedImmersion {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} (h : HasImmersionCurvature n ι N H A2) :
    IsC2OrientedImmersion n ι N := h.1

/-- Every `HasImmersionMeanCurvature` witness carries a `C^2` oriented immersion `(ι, N)`. -/
theorem HasImmersionMeanCurvature.isC2OrientedImmersion {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H : M → ℝ} (h : HasImmersionMeanCurvature n ι N H) :
    IsC2OrientedImmersion n ι N := by
  rcases h with ⟨_, h⟩; exact h.1

/-- The mean curvature `H` and squared second fundamental form `A2` of a `C^2` oriented immersion
are uniquely determined by `(ι, N)`. -/
theorem hasImmersionCurvature_unique {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H₁ A2₁ H₂ A2₂ : M → ℝ}
    (h₁ : HasImmersionCurvature n ι N H₁ A2₁) (h₂ : HasImmersionCurvature n ι N H₂ A2₂) :
    H₁ = H₂ ∧ A2₁ = A2₂ := by
  have hpt : ∀ p : M, H₁ p = H₂ p ∧ A2₁ p = A2₂ p := fun p ↦ by
    rcases h₁.1.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
    rcases h₁.2 U V φ ψ hchart (ψ p) (hchart.2.2.2.1 hpV) with ⟨S₁, hS₁, hH₁, hA₁⟩
    rcases h₂.2 U V φ ψ hchart (ψ p) (hchart.2.2.2.1 hpV) with ⟨S₂, hS₂, hH₂, hA₂⟩
    have hS : S₁ = S₂ := ContinuousLinearMap.ext fun v ↦
      hchart.2.2.2.2.2.2.2.2.2.2.1 (ψ p) (hchart.2.2.2.1 hpV) ((hS₁ v).symm.trans (hS₂ v))
    rw [← hchart.2.2.2.2.2.1 hpV, hH₁, hH₂, hA₁, hA₂, hS]; exact ⟨rfl, rfl⟩
  exact ⟨funext fun p ↦ (hpt p).1, funext fun p ↦ (hpt p).2⟩

/-- The mean curvature `H` of a `C^2` oriented immersion is uniquely determined by `(ι, N)`. -/
theorem hasImmersionMeanCurvature_unique {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H₁ H₂ : M → ℝ}
    (h₁ : HasImmersionMeanCurvature n ι N H₁) (h₂ : HasImmersionMeanCurvature n ι N H₂) :
    H₁ = H₂ := by
  rcases h₁ with ⟨_, h₁⟩; rcases h₂ with ⟨_, h₂⟩; exact (hasImmersionCurvature_unique h₁ h₂).1

/-- The intrinsic squared gradient `g2 = |∇_M f|^2` of a `C^1` function on a `C^2` oriented
immersion is uniquely determined by `(ι, N, f)`. -/
theorem hasImmersionGradSq_unique {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {f g2₁ g2₂ : M → ℝ}
    (himm : IsC2OrientedImmersion n ι N)
    (h₁ : HasImmersionGradSq n ι N f g2₁) (h₂ : HasImmersionGradSq n ι N f g2₂) :
    g2₁ = g2₂ := by
  ext p; rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  rcases (h₁ U V φ ψ hchart).2 (ψ p) (hchart.2.2.2.1 hpV) with ⟨g₁, hg₁, hsq₁⟩
  rcases (h₂ U V φ ψ hchart).2 (ψ p) (hchart.2.2.2.1 hpV) with ⟨g₂, hg₂, hsq₂⟩
  set L := fderiv ℝ (ι ∘ φ) (ψ p)
  have hdiff : L g₁ - L g₂ = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
    rw [inner_sub_left, ← map_sub, hg₁ (g₁ - g₂), hg₂ (g₁ - g₂), sub_self])
  rw [← hchart.2.2.2.2.2.1 hpV, hsq₁, hsq₂, sub_eq_zero.mp hdiff]

/-- Every intrinsic squared gradient on a `C^2` oriented immersion is everywhere nonnegative. -/
theorem hasImmersionGradSq_nonneg {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {f g2 : M → ℝ}
    (himm : IsC2OrientedImmersion n ι N) (hg : HasImmersionGradSq n ι N f g2) (p : M) :
    0 ≤ g2 p := by
  rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  rcases (hg U V φ ψ hchart).2 (ψ p) (hchart.2.2.2.1 hpV) with ⟨_, -, hsq⟩
  rw [← hchart.2.2.2.2.2.1 hpV, hsq]; exact sq_nonneg _

section ChartAreaAndStability

/-- First fundamental form Gram matrix `G_{ij}(u) = ⟨∂_i f(u), ∂_j f(u)⟩` of `f : ℝ^n → ℝ^{n+1}`. -/
noncomputable def chartGramMatrix {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ inner ℝ (fderiv ℝ f u e[i]) (fderiv ℝ f u e[j])

lemma chartGramMatrix_def {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) :
    chartGramMatrix f u = fun i j ↦ inner ℝ (fderiv ℝ f u e[i]) (fderiv ℝ f u e[j]) := rfl

@[simp] lemma chartGramMatrix_apply {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n])
    (i j : Fin n) :
    chartGramMatrix f u i j = inner ℝ (fderiv ℝ f u e[i]) (fderiv ℝ f u e[j]) := rfl

/-- Local Riemannian area element `√(\det G(u))` of a chart parametrization `f : ℝ^n → ℝ^{n+1}`. -/
noncomputable def chartAreaDensity {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) : ℝ :=
  Real.sqrt (chartGramMatrix f u).det

lemma chartAreaDensity_def {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) :
    chartAreaDensity f u = Real.sqrt (chartGramMatrix f u).det := rfl

/-- The local area density `√(\det G(u))` is always nonnegative. -/
theorem chartAreaDensity_nonneg {n : ℕ} (f : Euc[n] → Euc[n + 1]) (u : Euc[n]) :
    0 ≤ chartAreaDensity f u := Real.sqrt_nonneg _

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [MeasurableSpace M] (ι N : M → Euc[n + 1])

/-- Induced Riemannian surface area measure `μ` of `(ι, N)`: a Borel measure satisfying the chart
area formula `∫_V h ∂μ = ∫_U (h ∘ φ) √(\det G)` for all `h ∈ C_c(V)`. -/
def IsImmersionAreaMeasure (μ : Measure M) : Prop :=
  BorelSpace M ∧
    ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ →
      ∀ h : M → ℝ, Continuous h → HasCompactSupport h → tsupport h ⊆ V →
        IntegrableOn h V μ ∧
          ∫ p in V, h p ∂μ = ∫ u in U, h (φ u) * chartAreaDensity (ι ∘ φ) u

@[simp] lemma isImmersionAreaMeasure_iff (μ : Measure M) :
    IsImmersionAreaMeasure n ι N μ ↔
      BorelSpace M ∧
        ∀ U V φ ψ, IsC2ImmersionChart n ι N U V φ ψ →
          ∀ h : M → ℝ, Continuous h → HasCompactSupport h → tsupport h ⊆ V →
            IntegrableOn h V μ ∧
              ∫ p in V, h p ∂μ = ∫ u in U, h (φ u) * chartAreaDensity (ι ∘ φ) u := Iff.rfl

/-- Barbosa–do Carmo volume-preserving stability of `(ι, N)` with curvatures `(H, A2)` and induced
area measure `μ`: `∫ (|∇_M f|^2 - |A|^2 f^2) ∂μ ≥ 0` for all `C^1` variations with `∫ f ∂μ = 0`. -/
def IsVolumePreservingStableImmersion (H A2 : M → ℝ) (μ : Measure M) : Prop :=
  HasImmersionCurvature n ι N H A2 ∧ IsImmersionAreaMeasure n ι N μ ∧
    ∀ (f g2 : M → ℝ), HasImmersionGradSq n ι N f g2 →
      Integrable f μ → Integrable g2 μ → Integrable (fun p ↦ A2 p * (f p) ^ 2) μ →
      (∫ p, f p ∂μ = 0) → 0 ≤ ∫ p, (g2 p - A2 p * (f p) ^ 2) ∂μ

@[simp] lemma isVolumePreservingStableImmersion_iff (H A2 : M → ℝ) (μ : Measure M) :
    IsVolumePreservingStableImmersion n ι N H A2 μ ↔
      HasImmersionCurvature n ι N H A2 ∧ IsImmersionAreaMeasure n ι N μ ∧
        ∀ (f g2 : M → ℝ), HasImmersionGradSq n ι N f g2 →
          Integrable f μ → Integrable g2 μ → Integrable (fun p ↦ A2 p * (f p) ^ 2) μ →
          (∫ p, f p ∂μ = 0) → 0 ≤ ∫ p, (g2 p - A2 p * (f p) ^ 2) ∂μ := Iff.rfl

end ChartAreaAndStability

/-- Hopf's question in dimension `n`: whether every compact connected Hausdorff `C^2` oriented
immersed hypersurface `ι : M → ℝ^{n+1}` with constant nonzero mean curvature is an embedded
Euclidean sphere. -/
def HopfQuestionFor (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (ι N : M → Euc[n + 1]) (H : M → ℝ),
    HasImmersionMeanCurvature n ι N H →
    (∃ c : ℝ, c ≠ 0 ∧ ∀ p : M, H p = c) → IsEmbeddedSphereImage ι

lemma hopfQuestionFor_iff (n : ℕ) :
    HopfQuestionFor n ↔
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (ι N : M → Euc[n + 1]) (H : M → ℝ),
        HasImmersionMeanCurvature n ι N H →
        (∃ c : ℝ, c ≠ 0 ∧ ∀ p : M, H p = c) → IsEmbeddedSphereImage ι := Iff.rfl

/-! ### Section 2: Standard sphere, hyperplane, and non-immersion witnesses -/

private lemma norm_sq_insertNth_eq {n : ℕ} (k : Fin (n + 1)) (a : ℝ) (u : Euc[n]) :
    ‖(WithLp.toLp 2 (k.insertNth a u.ofLp) : Euc[n + 1])‖ ^ 2 = a ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_removeNth_eq {n : ℕ} (k : Fin (n + 1)) (x : Euc[n + 1]) :
    ‖(WithLp.toLp 2 (k.removeNth x.ofLp) : Euc[n])‖ ^ 2 + (x k) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k, add_comm]
  simp [Fin.removeNth, Real.norm_eq_abs, sq_abs]

/-- The standard Euclidean `n`-sphere `Metric.sphere 0 r` (`r > 0`) with inclusion `Subtype.val`
and outward unit normal `x ↦ r⁻¹ • x.1` is a `C^2` oriented hypersurface immersion. -/
theorem isC2OrientedImmersion_sphere (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsC2OrientedImmersion n
      (Subtype.val : sphere (0 : Euc[n + 1]) r → Euc[n + 1]) (fun x ↦ r⁻¹ • x.1) := by
  classical
  let S := sphere (0 : Euc[n + 1]) r
  let ι : S → Euc[n + 1] := Subtype.val
  let N : S → Euc[n + 1] := fun x ↦ r⁻¹ • x.1
  refine ⟨continuous_subtype_val, continuous_subtype_val.const_smul r⁻¹, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      mem_sphere_zero_iff_norm.mp p.2, inv_mul_cancel₀ hr.ne']
  · have hpk : ∃ k : Fin (n + 1), p.1 k ≠ 0 := by
      by_contra hall; push Not at hall
      have hnorm : ‖p.1‖ = r := mem_sphere_zero_iff_norm.mp p.2
      rw [show p.1 = 0 by ext i; exact hall i, norm_zero] at hnorm; linarith
    rcases hpk with ⟨k, hpk⟩
    let s : ℝ := if 0 < p.1 k then 1 else -1
    have hs2 : s ^ 2 = 1 := by by_cases h : 0 < p.1 k <;> simp [s, h]
    have hsp : 0 < s * p.1 k := by
      by_cases h : 0 < p.1 k
      · simp [s, h]
      · have hneg : p.1 k < 0 := lt_of_le_of_ne (le_of_not_gt h) hpk; simp [s, h]; linarith
    let U : Set Euc[n] := ball 0 r
    let V : Set S := {q : S | 0 < s * q.1 k}
    let Φ : Euc[n] → Euc[n + 1] :=
      fun u ↦ WithLp.toLp 2 (k.insertNth (s * Real.sqrt (r ^ 2 - ‖u‖ ^ 2)) u.ofLp)
    have hΦ_mem : ∀ u ∈ U, Φ u ∈ S := fun u hu ↦ by
      rw [mem_ball, dist_zero_right] at hu
      have hsq : ‖Φ u‖ ^ 2 = r ^ 2 := by
        rw [norm_sq_insertNth_eq, mul_pow, hs2, one_mul,
          Real.sq_sqrt (by nlinarith [norm_nonneg u])]; ring
      rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (Φ u)]
    let φ : Euc[n] → S := fun u ↦ if hu : u ∈ U then ⟨Φ u, hΦ_mem u hu⟩ else p
    let ψ : S → Euc[n] := fun q ↦ WithLp.toLp 2 (k.removeNth q.1.ofLp)
    have hΦ_cd : ContDiffOn ℝ 2 Φ U := by
      refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun i ↦ ?_)
      by_cases hik : i = k
      · subst hik
        rw [show (fun u ↦ (Φ u).ofLp i) = fun u ↦ s * Real.sqrt (r ^ 2 - ‖u‖ ^ 2) by
          ext u; simp [Φ]]
        refine contDiffOn_const.mul fun u hu ↦ ?_
        have hu' : ‖u‖ < r := by simpa [U, mem_ball, dist_zero_right] using hu
        exact ((Real.contDiffAt_sqrt (by dsimp; nlinarith [norm_nonneg u])).comp u
          (contDiff_const.sub (contDiff_id.norm_sq ℝ)).contDiffAt).contDiffWithinAt
      · rcases Fin.exists_succAbove_eq hik with ⟨j, rfl⟩
        rw [show (fun u ↦ (Φ u).ofLp (k.succAbove j)) = fun u ↦ u j by ext u; simp [Φ]]
        exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
    have hιφ_cd : ContDiffOn ℝ 2 (ι ∘ φ) U := hΦ_cd.congr fun u hu ↦ by simp [ι, φ, hu]
    have hmaps_φ : MapsTo φ U V := fun u hu ↦ by
      have hu' : ‖u‖ < r := by simpa [U, mem_ball, dist_zero_right] using hu
      have hval : (φ u).1 k = s * Real.sqrt (r ^ 2 - ‖u‖ ^ 2) := by simp [φ, hu, Φ]
      change 0 < s * (φ u).1 k
      rw [hval, ← mul_assoc, ← sq, hs2, one_mul]
      exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg u])
    have hmaps_ψ : MapsTo ψ V U := fun q hq ↦ by
      have hqk_ne : q.1 k ≠ 0 := fun h0 ↦ by simp [V, h0] at hq
      have hsum := norm_sq_removeNth_eq k q.1
      rw [mem_sphere_zero_iff_norm.mp q.2] at hsum
      rw [mem_ball, dist_zero_right]; nlinarith [norm_nonneg (ψ q), sq_pos_of_ne_zero hqk_ne]
    have hright : RightInvOn ψ φ V := fun q hq ↦ by
      have hψq : ψ q ∈ U := hmaps_ψ hq
      apply Subtype.ext; ext i
      have hsum := norm_sq_removeNth_eq k q.1
      rw [mem_sphere_zero_iff_norm.mp q.2] at hsum
      have hdiff : r ^ 2 - ‖ψ q‖ ^ 2 = (q.1 k) ^ 2 := by linarith
      by_cases hik : i = k
      · subst hik
        simp only [φ, hψq, ↓reduceDIte, Φ, Fin.insertNth_apply_same, hdiff]
        have habs : Real.sqrt ((q.1 i) ^ 2) = s * q.1 i := by
          rw [Real.sqrt_sq_eq_abs]; have hpos : 0 < s * q.1 i := hq
          by_cases h : 0 < p.1 i
          · simp only [s, h, ↓reduceIte, one_mul] at hpos ⊢; exact abs_of_pos hpos
          · simp only [s, h, ↓reduceIte, neg_one_mul] at hpos ⊢; rw [abs_of_neg (by linarith)]
        rw [habs, ← mul_assoc, ← sq, hs2, one_mul]
      · rcases Fin.exists_succAbove_eq hik with ⟨j, rfl⟩; simp [φ, hψq, Φ, ψ]
    let P : Euc[n + 1] →L[ℝ] Euc[n] :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin n ↦ EuclideanSpace.proj (k.succAbove j))
    refine ⟨U, V, φ, ψ, hsp, isOpen_ball,
      isOpen_lt continuous_const
        (continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val)),
      hmaps_φ, hmaps_ψ, fun u hu ↦ by ext j; simp [ψ, φ, hu, Φ, Fin.removeNth], hright,
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hιφ_cd.continuousOn,
      (P.continuous.comp continuous_subtype_val).continuousOn,
      hιφ_cd, (hιφ_cd.const_smul r⁻¹).of_le one_le_two, fun u hu ↦ ?_, fun u hu v ↦ ?_⟩
    · have hPcomp : (P ∘ (ι ∘ φ)) =ᶠ[𝓝 u] id := by
        filter_upwards [isOpen_ball.mem_nhds hu] with w hw
        have hwU : w ∈ U := hw; ext j; simp [P, ι, φ, hwU, Φ]
      have hdiff : DifferentiableAt ℝ (ι ∘ φ) u :=
        (hιφ_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by norm_num)
      have hchain : P.comp (fderiv ℝ (ι ∘ φ) u) = ContinuousLinearMap.id ℝ _ := by
        rw [← (P.hasFDerivAt.comp u hdiff.hasFDerivAt).fderiv, hPcomp.fderiv_eq, fderiv_id]
      intro v₁ v₂ hv
      simpa [ContinuousLinearMap.comp_apply] using
        (congrArg (fun L : Euc[n] →L[ℝ] _ ↦ L v₁) hchain).symm.trans
          ((congrArg P hv).trans (congrArg (fun L : Euc[n] →L[ℝ] _ ↦ L v₂) hchain))
    · have hnorm_ev : (fun w ↦ ‖(ι ∘ φ) w‖ ^ 2) =ᶠ[𝓝 u] (fun _ ↦ r ^ 2) := by
        filter_upwards [isOpen_ball.mem_nhds hu] with w _
        rw [Function.comp_apply, mem_sphere_zero_iff_norm.mp (φ w).2]
      have hdiff : DifferentiableAt ℝ (ι ∘ φ) u :=
        (hιφ_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by norm_num)
      have h0 : fderiv ℝ (fun w ↦ ‖(ι ∘ φ) w‖ ^ 2) u v = 0 := by
        rw [hnorm_ev.fderiv_eq, fderiv_const_apply]; rfl
      rw [(HasFDerivAt.norm_sq hdiff.hasFDerivAt).fderiv] at h0
      have h0' : inner ℝ ((ι ∘ φ) u) (fderiv ℝ (ι ∘ φ) u v) = 0 := by
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h0
        rw [two_smul] at h0; linarith
      change inner ℝ (r⁻¹ • (ι ∘ φ) u) (fderiv ℝ (ι ∘ φ) u v) = 0
      rw [real_inner_smul_left, h0', mul_zero]

/-- The standard Euclidean `n`-sphere `Metric.sphere 0 r` (`r > 0`) with inclusion `Subtype.val`
and outward unit normal `x ↦ r⁻¹ • x.1` has mean curvature `H ≡ n / r` and `|A|^2 ≡ n / r^2`. -/
theorem hasImmersionCurvature_sphere (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasImmersionCurvature n
      (Subtype.val : sphere (0 : Euc[n + 1]) r → Euc[n + 1])
      (fun x ↦ r⁻¹ • x.1) (fun _ ↦ (n : ℝ) / r) (fun _ ↦ (n : ℝ) / r ^ 2) := by
  let S := sphere (0 : Euc[n + 1]) r
  refine ⟨isC2OrientedImmersion_sphere n hr, fun U V φ ψ hchart u hu ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ ((Subtype.val : S → _) ∘ φ) u :=
    (hchart.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds hu)).differentiableAt (by norm_num)
  have hNf : fderiv ℝ ((fun x : S ↦ r⁻¹ • x.1) ∘ φ) u =
      r⁻¹ • fderiv ℝ ((Subtype.val : S → _) ∘ φ) u := (hdiff.hasFDerivAt.const_smul r⁻¹).fderiv
  refine ⟨r⁻¹ • ContinuousLinearMap.id ℝ _, fun v ↦ ?_, ?_, ?_⟩
  · rw [hNf, smul_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  · change (n : ℝ) / r = LinearMap.trace ℝ _ (r⁻¹ • LinearMap.id)
    rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, mul_comm,
      div_eq_mul_inv]
  · change (n : ℝ) / r ^ 2 =
      LinearMap.trace ℝ _ ((r⁻¹ • LinearMap.id).comp (r⁻¹ • LinearMap.id))
    rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.id_comp, map_smul, map_smul,
      LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, smul_eq_mul]
    field_simp [hr.ne']

/-- The standard Euclidean `n`-sphere `Metric.sphere 0 r` (`r > 0`) satisfies
`HasImmersionMeanCurvature` with constant mean curvature `n / r`. -/
theorem hasImmersionMeanCurvature_sphere (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasImmersionMeanCurvature n
      (Subtype.val : sphere (0 : Euc[n + 1]) r → Euc[n + 1])
      (fun x ↦ r⁻¹ • x.1) (fun _ ↦ (n : ℝ) / r) :=
  ⟨fun _ ↦ (n : ℝ) / r ^ 2, hasImmersionCurvature_sphere n hr⟩

/-- On `Metric.sphere 0 r` (`r > 0`), no constant `c ≠ n / r` can satisfy
`HasImmersionMeanCurvature`. -/
theorem not_hasImmersionMeanCurvature_sphere_of_ne (n : ℕ) {r c : ℝ} (hr : 0 < r)
    (hc : c ≠ (n : ℝ) / r) :
    ¬ HasImmersionMeanCurvature n
      (Subtype.val : sphere (0 : Euc[n + 1]) r → Euc[n + 1])
      (fun x ↦ r⁻¹ • x.1) (fun _ ↦ c) := fun h ↦
  hc (congrFun (hasImmersionMeanCurvature_unique h (hasImmersionMeanCurvature_sphere n hr))
    ⟨r • e[0], by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr]; simp⟩)

/-- For `n ≥ 1`, a one-point space `Unit` cannot satisfy `IsC2OrientedImmersion n` into `ℝ^{n+1}`,
because every chart differential vanishes identically and hence fails injectivity on `ℝ^n`. -/
theorem not_isC2OrientedImmersion_unit {n : ℕ} (hn : 1 ≤ n) (ι N : Unit → Euc[n + 1]) :
    ¬ IsC2OrientedImmersion n ι N := by
  rintro ⟨-, -, -, hcov⟩; rcases hcov () with ⟨U, V, φ, ψ, hV, hchart⟩
  have hfd : fderiv ℝ (ι ∘ φ) (ψ ()) = 0 := by
    rw [show (ι ∘ φ) = fun _ ↦ ι () from funext fun _ ↦ rfl, fderiv_const_apply]
  have he0 : (e[⟨0, hn⟩] : Euc[n]) ≠ 0 := fun h ↦ by
    have hval := congrArg (fun x : Euc[n] ↦ x ⟨0, hn⟩) h; simp at hval
  exact he0 (hchart.2.2.2.2.2.2.2.2.2.2.1 (ψ ()) (hchart.2.2.2.1 hV) (by simp [hfd]))

/-- The flat hyperplane `x ↦ (0, x)` from `ℝ^n` into `ℝ^{n+1}` with unit normal `e₀`, curvatures
`H = 0` and `|A|^2 = 0`, and Lebesgue measure `volume` is a volume-preserving stable `C^2`
oriented immersion. -/
theorem isVolumePreservingStableImmersion_hyperplane (n : ℕ) :
    IsVolumePreservingStableImmersion n
      (fun x : Euc[n] ↦ (WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp) : Euc[n + 1]))
      (fun _ ↦ e[0]) (fun _ ↦ 0) (fun _ ↦ 0) volume := by
  let ιLin : Euc[n] →ₗᵢ[ℝ] Euc[n + 1] :=
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp)
      map_add' := fun x y ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ by simp) i; simp
      map_smul' := fun c x ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ by simp) i; simp
      norm_map' := fun x ↦ by
        change ‖(WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp) : Euc[n + 1])‖ = ‖x‖
        have hsq : ‖(WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp) : Euc[n + 1])‖ ^ 2 = ‖x‖ ^ 2 := by
          simpa using norm_sq_insertNth_eq (0 : Fin (n + 1)) (0 : ℝ) x
        nlinarith [norm_nonneg x,
          norm_nonneg (WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp) : Euc[n + 1])] }
  let πLin : Euc[n + 1] →L[ℝ] Euc[n] :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin n ↦ EuclideanSpace.proj j.succ)
  let N : Euc[n] → Euc[n + 1] := fun _ ↦ e[0]
  have hfd_ι : ∀ u, fderiv ℝ (ιLin : Euc[n] → _) u = ιLin.toContinuousLinearMap :=
    fun _ ↦ ιLin.toContinuousLinearMap.hasFDerivAt.fderiv
  have himm : IsC2OrientedImmersion n ιLin N := by
    refine ⟨ιLin.continuous, continuous_const, fun _ ↦ by simp [N, PiLp.norm_single], fun p ↦ ?_⟩
    refine ⟨univ, univ, id, id, mem_univ p, isOpen_univ, isOpen_univ, mapsTo_id _,
      mapsTo_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_id, continuousOn_id,
      ιLin.toContinuousLinearMap.contDiff.contDiffOn, contDiffOn_const, fun u _ ↦ ?_,
      fun u _ v ↦ ?_⟩
    · rw [Function.comp_id, hfd_ι u]; exact ιLin.injective
    · rw [Function.comp_id, hfd_ι u]; simp [N, ιLin, EuclideanSpace.inner_single_left]
  have hcurv : HasImmersionCurvature n ιLin N (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨himm, fun _ _ φ _ _ _ _ ↦ ⟨0, fun _ ↦ by
      rw [show (N ∘ φ) = fun _ ↦ e[0] from rfl, fderiv_const_apply]; simp,
      by simp, by simp⟩⟩
  have harea : IsImmersionAreaMeasure n ιLin N volume := by
    refine ⟨inferInstance, fun U V φ ψ hchart h hcont hsupp _ ↦
      ⟨(hcont.integrable_of_hasCompactSupport hsupp).integrableOn, ?_⟩⟩
    have hφ_cd : ContDiffOn ℝ 2 φ U := by
      rw [show φ = πLin ∘ (ιLin ∘ φ) by ext u j; simp [πLin, ιLin]]
      exact πLin.contDiff.comp_contDiffOn hchart.2.2.2.2.2.2.2.2.1
    have hφ_im : φ '' U = V := by
      ext p; exact ⟨fun ⟨u, hu, hp⟩ ↦ hp ▸ hchart.2.2.1 hu,
        fun hp ↦ ⟨ψ p, hchart.2.2.2.1 hp, hchart.2.2.2.2.2.1 hp⟩⟩
    have hφ_fd : ∀ u ∈ U, HasFDerivWithinAt φ (fderiv ℝ φ u) U u := fun u hu ↦
      ((hφ_cd.contDiffAt (hchart.1.mem_nhds hu)).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    rw [← hφ_im, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hchart.1.measurableSet hφ_fd hchart.2.2.2.2.1.injOn h]
    refine setIntegral_congr_fun hchart.1.measurableSet fun u hu ↦ ?_
    have hdiff_φ : DifferentiableAt ℝ φ u :=
      (hφ_cd.contDiffAt (hchart.1.mem_nhds hu)).differentiableAt (by norm_num)
    have hfd_comp : fderiv ℝ (ιLin ∘ φ) u = ιLin.toContinuousLinearMap.comp (fderiv ℝ φ u) :=
      (ιLin.toContinuousLinearMap.hasFDerivAt.comp u hdiff_φ.hasFDerivAt).fderiv
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let A : Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ φ u).toLinearMap
    have hgram : chartGramMatrix (ιLin ∘ φ) u = A.transpose * A := by
      ext i j; rw [chartGramMatrix_apply, hfd_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        ιLin.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
      simp only [dotProduct, star_trivial, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hA : ∀ m : Fin n, A k m = (fderiv ℝ φ u e[m]) k := fun m ↦ by
        simp [A, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      rw [hA i, hA j, mul_comm]
    have hdet : chartAreaDensity (ιLin ∘ φ) u = |(fderiv ℝ φ u).det| := by
      rw [chartAreaDensity_def, hgram, Matrix.det_mul, Matrix.det_transpose, ← sq,
        Real.sqrt_sq_eq_abs, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    rw [hdet, smul_eq_mul, mul_comm]
  refine ⟨hcurv, harea, fun f g2 hg _ _ _ _ ↦ ?_⟩
  simp only [zero_mul, sub_zero]
  exact integral_nonneg fun p ↦ hasImmersionGradSq_nonneg himm hg p

/-! ### Section 3: Enclosing-sphere nonvanishing of mean curvature on compact immersions -/

private lemma second_deriv_nonpos_of_forall_le {g g' : ℝ → ℝ} {d₂ : ℝ}
    (hmax : ∀ t : ℝ, g t ≤ g 0) (hg'0 : g' 0 = 0)
    (hgd : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (hg'd : HasDerivAt g' d₂ 0) :
    d₂ ≤ 0 := by
  by_contra hpos; push Not at hpos
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hg'd.hasDerivWithinAt
  have hev_pos : ∀ᶠ t in 𝓝[>] 0, 0 < g' t := by
    filter_upwards [htend.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t hsl htpos
    rwa [slope_def_field, hg'0, sub_zero, sub_zero, lt_div_iff₀ htpos, zero_mul] at hsl
  rcases Metric.mem_nhds_iff.mp hgd with ⟨δ₀, hδ₀, hδ₀_prop⟩
  rcases Metric.mem_nhdsWithin_iff.mp hev_pos with ⟨δ, hδ, hδ_prop⟩
  let t₁ := min δ₀ δ / 2
  have ht₁_pos : 0 < t₁ := half_pos (lt_min hδ₀ hδ)
  have ht₁_gd : ∀ s ∈ Icc (0 : ℝ) t₁, HasDerivAt g (g' s) s := fun s hs ↦
    hδ₀_prop (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_lt_of_le (half_lt_self (lt_min hδ₀ hδ)) (min_le_left _ _)))
  rcases exists_hasDerivAt_eq_slope g g' ht₁_pos
      (fun s hs ↦ (ht₁_gd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ ht₁_gd s ⟨hs.1.le, hs.2.le⟩) with ⟨ξ, hξ, hslope⟩
  have hξ_pos : 0 < g' ξ := hδ_prop ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    exact lt_trans hξ.2 (lt_of_lt_of_le (half_lt_self (lt_min hδ₀ hδ)) (min_le_right _ _)),
    hξ.1⟩
  rw [sub_zero, eq_div_iff ht₁_pos.ne'] at hslope
  linarith [hmax t₁, mul_pos hξ_pos ht₁_pos]

/-- Enclosing-sphere nonzero mean curvature: every compact nonempty `C^2` oriented hypersurface
immersion `(ι, N) : M → ℝ^{n+1}` with `n ≥ 1` and mean curvature `H` admits a point `p₀ : M` where
`H p₀ ≠ 0`. -/
theorem exists_immersionMeanCurvature_ne_zero_of_compact {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {ι N : M → Euc[n + 1]} {H : M → ℝ} (hH : HasImmersionMeanCurvature n ι N H) :
    ∃ p₀ : M, H p₀ ≠ 0 := by
  rcases hH with ⟨A2, himm, hcurv⟩
  rcases isCompact_univ.exists_isMaxOn univ_nonempty
      (himm.1.norm.pow 2).continuousOn with ⟨p₀, -, hp₀_max⟩
  have hmax : ∀ p : M, ‖ι p‖ ^ 2 ≤ ‖ι p₀‖ ^ 2 := fun p ↦ hp₀_max (mem_univ p)
  rcases himm.2.2.2 p₀ with ⟨U, V, φ, ψ, hp₀V, hchart⟩
  let u₀ : Euc[n] := ψ p₀
  have hu₀ : u₀ ∈ U := hchart.2.2.2.1 hp₀V
  have hφu₀ : φ u₀ = p₀ := hchart.2.2.2.2.2.1 hp₀V
  rcases hcurv U V φ ψ hchart u₀ hu₀ with ⟨S, hS, hHp₀, -⟩
  let f : Euc[n] → Euc[n + 1] := ι ∘ φ
  have hfu₀ : f u₀ = ι p₀ := congrArg ι hφu₀
  have hU : IsOpen U := hchart.1
  have hf_cd : ContDiffOn ℝ 2 f U := hchart.2.2.2.2.2.2.2.2.1
  have hN_cd : ContDiffOn ℝ 1 (N ∘ φ) U := hchart.2.2.2.2.2.2.2.2.2.1
  let L : Euc[n] →L[ℝ] Euc[n + 1] := fderiv ℝ f u₀
  have hinj : Function.Injective L := hchart.2.2.2.2.2.2.2.2.2.2.1 u₀ hu₀
  have hN_orth : ∀ v, inner ℝ (N p₀) (L v) = 0 := by
    intro v; simpa [L, f, hφu₀] using hchart.2.2.2.2.2.2.2.2.2.2.2 u₀ hu₀ v
  have hf_diff : DifferentiableAt ℝ f u₀ :=
    (hf_cd.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by norm_num)
  have hN_diff : DifferentiableAt ℝ (N ∘ φ) u₀ :=
    (hN_cd.contDiffAt (hU.mem_nhds hu₀)).differentiableAt one_ne_zero
  have hι_orth : ∀ v : Euc[n], inner ℝ (ι p₀) (L v) = 0 := fun v ↦ by
    let γ : ℝ → Euc[n] := fun t ↦ u₀ + t • v
    have hγ0_eq : γ 0 = u₀ := by simp [γ]
    have hγ0 : HasDerivAt γ v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u₀).congr_deriv (one_smul ℝ v)
    have hf_fd : HasFDerivAt f L (γ 0) := hγ0_eq.symm ▸ hf_diff.hasFDerivAt
    have hfγ0 : HasDerivAt (f ∘ γ) (L v) 0 := hf_fd.comp_hasDerivAt 0 hγ0
    have hg0 : HasDerivAt (fun t ↦ ‖(f ∘ γ) t‖ ^ 2) (2 * inner ℝ (ι p₀) (L v)) 0 := by
      have hsq : (fun t ↦ ‖(f ∘ γ) t‖ ^ 2) = fun t ↦ inner ℝ ((f ∘ γ) t) ((f ∘ γ) t) := by
        ext t; exact (real_inner_self_eq_norm_sq _).symm
      rw [hsq]
      refine (hfγ0.inner ℝ hfγ0).congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [hγ0_eq, hfu₀, real_inner_comm (L v)]; ring
    have hloc : IsLocalMax (fun t ↦ ‖(f ∘ γ) t‖ ^ 2) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply]
        rw [hγ0_eq, hfu₀]; exact hmax (φ (γ t))
    linarith [hloc.hasDerivAt_eq_zero hg0]
  let K : Submodule ℝ Euc[n + 1] := LinearMap.range L.toLinearMap
  let e : Euc[n] ≃ₗ[ℝ] K := LinearEquiv.ofInjective L.toLinearMap hinj
  have hfinK : Module.finrank ℝ K = n :=
    e.finrank_eq.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hfinKorth : Module.finrank ℝ Kᗮ = 1 := by
    have h := K.finrank_add_finrank_orthogonal
    rw [hfinK, finrank_euclideanSpace_fin] at h; omega
  let nK : Kᗮ := ⟨N p₀, (K.mem_orthogonal' (N p₀)).mpr fun _ ⟨v, hv⟩ ↦ hv ▸ hN_orth v⟩
  have hnK_ne : nK ≠ 0 := fun h0 ↦ by
    have h1 : ‖(nK : Euc[n + 1])‖ = 0 := by rw [h0]; simp
    linarith [himm.2.2.1 p₀]
  have htop : (ℝ ∙ nK) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hnK_ne).trans hfinKorth.symm)
  have hι_mem : (⟨ι p₀, (K.mem_orthogonal' (ι p₀)).mpr fun _ ⟨v, hv⟩ ↦
      hv ▸ hι_orth v⟩ : Kᗮ) ∈ (ℝ ∙ nK) := by
    rw [htop]; trivial
  rcases Submodule.mem_span_singleton.mp hι_mem with ⟨c₀, hc₀⟩
  have hι_eq : ι p₀ = c₀ • N p₀ := (congrArg Subtype.val hc₀).symm
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf_cd.fderiv_of_isOpen hU (by norm_num)
  have hsec : ∀ v : Euc[n], ‖L v‖ ^ 2 ≤ c₀ * inner ℝ (L (S v)) (L v) := fun v ↦ by
    let dv : Euc[n] → Euc[n + 1] := fun u ↦ fderiv ℝ f u v
    have hdv_cd : ContDiffOn ℝ 1 dv U :=
      (ContinuousLinearMap.apply ℝ Euc[n + 1] v).contDiff.comp_contDiffOn hfd_cd
    have hdv_diff : DifferentiableAt ℝ dv u₀ :=
      (hdv_cd.contDiffAt (hU.mem_nhds hu₀)).differentiableAt one_ne_zero
    let w : Euc[n + 1] := fderiv ℝ dv u₀ v
    let γ : ℝ → Euc[n] := fun t ↦ u₀ + t • v
    have hγ_d : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦
      (((hasDerivAt_id t).smul_const v).const_add u₀).congr_deriv (one_smul ℝ v)
    have hγ0_eq : γ 0 = u₀ := by simp [γ]
    have hdv_fd : HasFDerivAt dv (fderiv ℝ dv u₀) (γ 0) := hγ0_eq.symm ▸ hdv_diff.hasFDerivAt
    have hdvγ0 : HasDerivAt (dv ∘ γ) w 0 := hdv_fd.comp_hasDerivAt 0 (hγ_d 0)
    have hN_fd : HasFDerivAt (N ∘ φ) (fderiv ℝ (N ∘ φ) u₀) (γ 0) :=
      hγ0_eq.symm ▸ hN_diff.hasFDerivAt
    have hNγ0 : HasDerivAt ((N ∘ φ) ∘ γ) (L (S v)) 0 :=
      (hN_fd.comp_hasDerivAt 0 (hγ_d 0)).congr_deriv (hS v)
    have hk_d : HasDerivAt (fun t ↦ inner ℝ (((N ∘ φ) ∘ γ) t) ((dv ∘ γ) t))
        (inner ℝ (L (S v)) (L v) + inner ℝ (N p₀) w) 0 := by
      refine (hNγ0.inner ℝ hdvγ0).congr_deriv ?_
      dsimp only [Function.comp_apply, dv]
      rw [hγ0_eq, hφu₀, add_comm]
    have hk_ev : (fun t ↦ inner ℝ (((N ∘ φ) ∘ γ) t) ((dv ∘ γ) t)) =ᶠ[𝓝 0] 0 := by
      filter_upwards [(hγ_d 0).continuousAt.preimage_mem_nhds
        (hγ0_eq.symm ▸ hU.mem_nhds hu₀)] with t htU
      exact hchart.2.2.2.2.2.2.2.2.2.2.2 (γ t) htU v
    have horth_w : inner ℝ (N p₀) w = -inner ℝ (L (S v)) (L v) := by
      linarith [hk_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hk_ev)]
    let g : ℝ → ℝ := fun t ↦ ‖f (γ t)‖ ^ 2
    let g' : ℝ → ℝ := fun t ↦ 2 * inner ℝ (f (γ t)) (dv (γ t))
    have hg_d : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t := by
      filter_upwards [(hγ_d 0).continuousAt.preimage_mem_nhds
        (hγ0_eq.symm ▸ hU.mem_nhds hu₀)] with t htU
      have hft : HasDerivAt (f ∘ γ) (dv (γ t)) t :=
        (((hf_cd.contDiffAt (hU.mem_nhds htU)).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_d t))
      have hsq : g = fun s ↦ inner ℝ ((f ∘ γ) s) ((f ∘ γ) s) := by
        ext s; exact (real_inner_self_eq_norm_sq _).symm
      rw [hsq]
      refine (hft.inner ℝ hft).congr_deriv ?_
      simp only [g', Function.comp_apply, real_inner_comm (dv (γ t))]; ring
    have hf_fd : HasFDerivAt f L (γ 0) := hγ0_eq.symm ▸ hf_diff.hasFDerivAt
    have hfγ0 : HasDerivAt (f ∘ γ) (L v) 0 := hf_fd.comp_hasDerivAt 0 (hγ_d 0)
    have hg'_d0 : HasDerivAt g' (2 * (‖L v‖ ^ 2 - c₀ * inner ℝ (L (S v)) (L v))) 0 := by
      refine ((hfγ0.inner ℝ hdvγ0).const_mul 2).congr_deriv ?_
      dsimp only [Function.comp_apply, dv]
      rw [hγ0_eq, hfu₀, show fderiv ℝ f u₀ v = L v from rfl, real_inner_self_eq_norm_sq, hι_eq,
        real_inner_smul_left, horth_w]
      ring
    have hg'0 : g' 0 = 0 := by simp [g', hγ0_eq, hfu₀, dv, L, hι_orth v]
    have hd2 := second_deriv_nonpos_of_forall_le
      (fun t ↦ by dsimp only [g, f, Function.comp_apply]; rw [hγ0_eq, hφu₀]; exact hmax (φ (γ t)))
      hg'0 hg_d hg'_d0
    linarith
  let bK := stdOrthonormalBasis ℝ K
  let b : Module.Basis (Fin (Module.finrank ℝ K)) ℝ Euc[n] := bK.toBasis.map e.symm
  have hLb : ∀ i, L (b i) = (bK i : Euc[n + 1]) := fun i ↦ by
    change (e (bK.toBasis.map e.symm i) : Euc[n + 1]) = (bK i : Euc[n + 1]); simp
  have htr : LinearMap.trace ℝ Euc[n] S.toLinearMap =
      ∑ i, inner ℝ (L (S (b i))) (L (b i)) := by
    classical
    rw [LinearMap.trace_eq_matrix_trace ℝ b S.toLinearMap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm, bK.coe_toBasis_repr_apply,
      bK.repr_apply_apply, Submodule.coe_inner, real_inner_comm]
    change inner ℝ (L (S (b i))) (bK i : Euc[n + 1]) = inner ℝ (L (S (b i))) (L (b i))
    rw [hLb]
  have hpos : (n : ℝ) ≤ c₀ * H p₀ := by
    rw [← hφu₀, hHp₀, htr, Finset.mul_sum]
    calc (n : ℝ) = ∑ _i : Fin (Module.finrank ℝ K), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfinK, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i, c₀ * inner ℝ (L (S (b i))) (L (b i)) := Finset.sum_le_sum fun i _ ↦ by
          have hnorm1 : ‖L (b i)‖ ^ 2 = 1 := by
            rw [hLb, Submodule.norm_coe, bK.orthonormal.1 i, one_pow]
          rw [← hnorm1]; exact hsec (b i)
  refine ⟨p₀, fun h0 ↦ ?_⟩
  rw [h0, mul_zero] at hpos
  linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

/-- On any compact nonempty `C^2` oriented immersion (`n ≥ 1`), having a nonzero constant mean
curvature is equivalent to having a constant mean curvature with no sign/nonvanishing assumption. -/
theorem exists_ne_zero_const_immersionMeanCurvature_iff {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {ι N : M → Euc[n + 1]} {H : M → ℝ} (hH : HasImmersionMeanCurvature n ι N H) :
    (∃ c : ℝ, c ≠ 0 ∧ ∀ p : M, H p = c) ↔ ∃ c : ℝ, ∀ p : M, H p = c :=
  ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ by
    rcases exists_immersionMeanCurvature_ne_zero_of_compact hn hH with ⟨p₀, hp₀⟩
    exact ⟨c, hc p₀ ▸ hp₀, hc⟩⟩

/-- For `n ≥ 1`, `HopfQuestionFor n` is equivalent to the formulation requiring only constant mean
curvature `(∃ c : ℝ, ∀ p : M, H p = c)` with no a priori `c ≠ 0` hypothesis. -/
theorem hopfQuestionFor_iff_forall_const {n : ℕ} (hn : 1 ≤ n) :
    HopfQuestionFor n ↔
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (ι N : M → Euc[n + 1]) (H : M → ℝ),
        HasImmersionMeanCurvature n ι N H →
        (∃ c : ℝ, ∀ p : M, H p = c) → IsEmbeddedSphereImage ι := by
  rw [hopfQuestionFor_iff]
  exact ⟨fun h M _ _ _ _ ι N H hH hc ↦
      h M ι N H hH ((exists_ne_zero_const_immersionMeanCurvature_iff hn hH).mpr hc),
    fun h M _ _ _ _ ι N H hH ⟨c, _, hc⟩ ↦ h M ι N H hH ⟨c, hc⟩⟩

/-! ### Section 4: Standard Lean axioms planar double-circle refutation of `HopfQuestionFor 1` -/

/-- The unit circle `Metric.sphere (0 : ℝ^2) 1` is a connected topological space. -/
theorem connectedSpace_unitCircle : ConnectedSpace (sphere (0 : Euc[2]) 1) :=
  TauCeti.connectedSpace_euclideanSphere one_lt_two

private def sqMap (x : Euc[2]) : Euc[2] :=
  WithLp.toLp 2 ![x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1]

private lemma norm_sq_euc_two (x : Euc[2]) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euc_two (x y : Euc[2]) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma sqMap_eq_smul (x : Euc[2]) :
    sqMap x = (x 0 ^ 2 - x 1 ^ 2) • e[0] + (2 * x 0 * x 1) • e[1] := by
  ext i; fin_cases i <;> simp [sqMap]

private lemma contDiff_sqMap : ContDiff ℝ 2 sqMap := by
  rw [funext sqMap_eq_smul]
  let p₀ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact (((p₀.contDiff.pow 2).sub (p₁.contDiff.pow 2)).smul contDiff_const).add
    (((contDiff_const.mul p₀.contDiff).mul p₁.contDiff).smul contDiff_const)

private lemma fderiv_sqMap_apply (x w : Euc[2]) :
    (fderiv ℝ sqMap x w) 0 = 2 * x 0 * w 0 - 2 * x 1 * w 1 ∧
      (fderiv ℝ sqMap x w) 1 = 2 * x 1 * w 0 + 2 * x 0 * w 1 := by
  let p₀ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd0 : HasFDerivAt (fun y : Euc[2] ↦ y 0 ^ 2 - y 1 ^ 2)
      ((2 • x 0 ^ 1) • p₀ - (2 • x 1 ^ 1) • p₁) x :=
    (p₀.hasFDerivAt.pow 2).sub (p₁.hasFDerivAt.pow 2)
  have hd1 : HasFDerivAt (fun y : Euc[2] ↦ 2 * y 0 * y 1)
      ((2 * p₀ x) • p₁ + p₁ x • ((2 : ℝ) • p₀)) x :=
    (p₀.hasFDerivAt.const_mul 2).fun_mul p₁.hasFDerivAt
  have hd : HasFDerivAt sqMap
      ((((2 • x 0 ^ 1) • p₀ - (2 • x 1 ^ 1) • p₁).smulRight e[0]) +
        (((2 * p₀ x) • p₁ + p₁ x • ((2 : ℝ) • p₀)).smulRight e[1])) x := by
    rw [funext sqMap_eq_smul]
    exact (hd0.smul_const e[0]).add (hd1.smul_const e[1])
  rw [hd.fderiv]
  constructor
  · simp [p₀, p₁]
  · simp [p₀, p₁]; ring

/-- The planar double-covering immersion `ι(x₀, x₁) = (x₀² - x₁², 2 x₀ x₁)` from the unit circle
`S¹ = Metric.sphere (0 : ℝ^2) 1` into `ℝ^2`. -/
def planarDoubleCircle (p : sphere (0 : Euc[2]) 1) : Euc[2] :=
  WithLp.toLp 2 ![p.1 0 ^ 2 - p.1 1 ^ 2, 2 * p.1 0 * p.1 1]

lemma planarDoubleCircle_def (p : sphere (0 : Euc[2]) 1) :
    planarDoubleCircle p = WithLp.toLp 2 ![p.1 0 ^ 2 - p.1 1 ^ 2, 2 * p.1 0 * p.1 1] := rfl

@[simp] lemma planarDoubleCircle_apply_zero (p : sphere (0 : Euc[2]) 1) :
    planarDoubleCircle p 0 = p.1 0 ^ 2 - p.1 1 ^ 2 := rfl

@[simp] lemma planarDoubleCircle_apply_one (p : sphere (0 : Euc[2]) 1) :
    planarDoubleCircle p 1 = 2 * p.1 0 * p.1 1 := rfl

/-- The planar double-covering map `planarDoubleCircle` takes values in the unit circle `S¹`. -/
@[simp] theorem norm_planarDoubleCircle (p : sphere (0 : Euc[2]) 1) :
    ‖planarDoubleCircle p‖ = 1 := by
  have hp : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euc_two, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  have hsq : ‖planarDoubleCircle p‖ ^ 2 = 1 := by
    rw [norm_sq_euc_two, planarDoubleCircle_apply_zero, planarDoubleCircle_apply_one]
    linear_combination (p.1 0 ^ 2 + p.1 1 ^ 2 + 1) * hp
  nlinarith [norm_nonneg (planarDoubleCircle p)]

/-- The planar double-covering map `(planarDoubleCircle, planarDoubleCircle)` is a `C^2` oriented
immersion of `S¹` into `ℝ^2`. -/
theorem isC2OrientedImmersion_planarDoubleCircle :
    IsC2OrientedImmersion 1 planarDoubleCircle planarDoubleCircle := by
  have hsph := isC2OrientedImmersion_sphere 1 zero_lt_one
  have hcont : Continuous planarDoubleCircle :=
    contDiff_sqMap.continuous.comp continuous_subtype_val
  refine ⟨hcont, hcont, norm_planarDoubleCircle, fun p ↦ ?_⟩
  rcases hsph.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
  let φ₀ : Euc[1] → Euc[2] := Subtype.val ∘ φ
  have hφ₀_cd : ContDiffOn ℝ 2 φ₀ U := hchart.2.2.2.2.2.2.2.2.1
  have hcomp_cd : ContDiffOn ℝ 2 (planarDoubleCircle ∘ φ) U :=
    contDiff_sqMap.comp_contDiffOn hφ₀_cd
  refine ⟨U, V, φ, ψ, hpV, hchart.1, hchart.2.1, hchart.2.2.1, hchart.2.2.2.1,
    hchart.2.2.2.2.1, hchart.2.2.2.2.2.1, hchart.2.2.2.2.2.2.1, hchart.2.2.2.2.2.2.2.1,
    hcomp_cd, hcomp_cd.of_le one_le_two, fun u hu ↦ ?_, fun u hu v ↦ ?_⟩
  · have hφ₀_diff : DifferentiableAt ℝ φ₀ u :=
      (hφ₀_cd.contDiffAt (hchart.1.mem_nhds hu)).differentiableAt (by norm_num)
    have hchain : fderiv ℝ (planarDoubleCircle ∘ φ) u =
        (fderiv ℝ sqMap (φ₀ u)).comp (fderiv ℝ φ₀ u) :=
      ((contDiff_sqMap.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp u
        hφ₀_diff.hasFDerivAt).fderiv
    have hnorm1 : ‖φ₀ u‖ ^ 2 = 1 := by
      change ‖(φ u).1‖ ^ 2 = 1
      rw [mem_sphere_zero_iff_norm.mp (φ u).2, one_pow]
    intro v₁ v₂ hv
    have h0 : fderiv ℝ sqMap (φ₀ u) (fderiv ℝ φ₀ u (v₁ - v₂)) = 0 := by
      rw [map_sub, map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ← hchain, hv, sub_self]
    let w := fderiv ℝ φ₀ u (v₁ - v₂)
    rcases fderiv_sqMap_apply (φ₀ u) w with ⟨hw0, hw1⟩
    have hsq0 : ‖fderiv ℝ sqMap (φ₀ u) w‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, zero_mul]
    rw [norm_sq_euc_two, hw0, hw1] at hsq0
    have h4 : 4 * (φ₀ u 0 ^ 2 + φ₀ u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linarith
    rw [← norm_sq_euc_two (φ₀ u), hnorm1, mul_one, ← norm_sq_euc_two w] at h4
    have hw_zero : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
    exact sub_eq_zero.mp (hchart.2.2.2.2.2.2.2.2.2.2.1 u hu (by simpa [w] using hw_zero))
  · have hφ₀_diff : DifferentiableAt ℝ φ₀ u :=
      (hφ₀_cd.contDiffAt (hchart.1.mem_nhds hu)).differentiableAt (by norm_num)
    have hchain : fderiv ℝ (planarDoubleCircle ∘ φ) u =
        (fderiv ℝ sqMap (φ₀ u)).comp (fderiv ℝ φ₀ u) :=
      ((contDiff_sqMap.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp u
        hφ₀_diff.hasFDerivAt).fderiv
    let w := fderiv ℝ φ₀ u v
    have horth0 : inner ℝ (φ₀ u) w = 0 := by
      have h := hchart.2.2.2.2.2.2.2.2.2.2.2 u hu v
      simpa [φ₀, w] using h
    rcases fderiv_sqMap_apply (φ₀ u) w with ⟨hw0, hw1⟩
    rw [hchain, ContinuousLinearMap.comp_apply, inner_euc_two, planarDoubleCircle_apply_zero,
      planarDoubleCircle_apply_one, hw0, hw1]
    have hexp : φ₀ u 0 * w 0 + φ₀ u 1 * w 1 = 0 := by rwa [inner_euc_two] at horth0
    change ((φ u).1 0 ^ 2 - (φ u).1 1 ^ 2) * (2 * φ₀ u 0 * w 0 - 2 * φ₀ u 1 * w 1) +
      2 * (φ u).1 0 * (φ u).1 1 * (2 * φ₀ u 1 * w 0 + 2 * φ₀ u 0 * w 1) = 0
    dsimp [φ₀] at hexp ⊢
    linear_combination 2 * ((φ u).1 0 ^ 2 + (φ u).1 1 ^ 2) * hexp

/-- The planar double-covering immersion `(planarDoubleCircle, planarDoubleCircle)` has constant
mean curvature `H ≡ 1` and constant squared second fundamental form `|A|^2 ≡ 1`. -/
theorem hasImmersionCurvature_planarDoubleCircle :
    HasImmersionCurvature 1 planarDoubleCircle planarDoubleCircle (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨isC2OrientedImmersion_planarDoubleCircle, fun _ _ _ _ _ _ _ ↦
    ⟨ContinuousLinearMap.id ℝ _, fun _ ↦ rfl, ?_, ?_⟩⟩
  · change (1 : ℝ) = LinearMap.trace ℝ _ LinearMap.id
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_one]
  · change (1 : ℝ) = LinearMap.trace ℝ _ (LinearMap.id.comp LinearMap.id)
    rw [LinearMap.id_comp, LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_one]

/-- The planar double-covering immersion `(planarDoubleCircle, planarDoubleCircle)` has constant
mean curvature `1`. -/
theorem hasImmersionMeanCurvature_planarDoubleCircle :
    HasImmersionMeanCurvature 1 planarDoubleCircle planarDoubleCircle (fun _ ↦ 1) :=
  ⟨fun _ ↦ 1, hasImmersionCurvature_planarDoubleCircle⟩

/-- The planar double-covering map `planarDoubleCircle` is not injective on `S¹`, since `(1, 0)`
and `(-1, 0)` both map to `(1, 0)`. -/
theorem not_injective_planarDoubleCircle : ¬ Function.Injective planarDoubleCircle := by
  let pPos : sphere (0 : Euc[2]) 1 :=
    ⟨e[0], by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]⟩
  let pNeg : sphere (0 : Euc[2]) 1 :=
    ⟨-e[0], by rw [mem_sphere_zero_iff_norm, norm_neg]; simp [PiLp.norm_single]⟩
  have heq : planarDoubleCircle pPos = planarDoubleCircle pNeg := by
    ext i; fin_cases i <;> simp [planarDoubleCircle, pPos, pNeg]
  have hne : pPos ≠ pNeg := fun h ↦ by
    have h0 := congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 0) h
    simp [pPos, pNeg] at h0; norm_num at h0
  exact fun hinj ↦ hne (hinj heq)

/-- The planar double-covering map `planarDoubleCircle` is not an embedded sphere image. -/
theorem not_isEmbeddedSphereImage_planarDoubleCircle :
    ¬ IsEmbeddedSphereImage planarDoubleCircle :=
  not_isEmbeddedSphereImage_of_not_injective not_injective_planarDoubleCircle

/-- Standard Lean axioms refutation of Hopf's question in dimension `n = 1`: `planarDoubleCircle :
  S¹ → ℝ^2`
is a compact connected Hausdorff `C^2` oriented immersion of constant nonzero mean curvature `1`,
yet fails to be an injective sphere embedding. -/
theorem not_hopfQuestionFor_one : ¬ HopfQuestionFor 1 := by
  intro hHopf
  let _ : CompactSpace (sphere (0 : Euc[2]) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let _ : ConnectedSpace (sphere (0 : Euc[2]) 1) := connectedSpace_unitCircle
  exact not_isEmbeddedSphereImage_planarDoubleCircle
    (hHopf (sphere (0 : Euc[2]) 1) planarDoubleCircle planarDoubleCircle (fun _ ↦ 1)
      hasImmersionMeanCurvature_planarDoubleCircle ⟨1, one_ne_zero, fun _ ↦ rfl⟩)

end HypersurfaceRigidity
