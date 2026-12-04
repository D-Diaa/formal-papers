module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Vector-Valued Holomorphic Functions in Locally Convex Spaces

This module develops complex differentiability and holomorphy for functions $f : \mathbb{C} \to E$
taking values in a complex topological vector space $E$, and proves the equivalence of weak and
strong holomorphy (Dunford–Pettis / Grothendieck) in Hausdorff quasi-complete locally convex spaces
via Mackey's boundedness theorem and double difference quotients.

## Main declarations

- `LocallyConvex.HasComplexDerivAt`: complex differentiability of $f : \mathbb{C} \to E$ at
  $z_0 \in \mathbb{C}$ with derivative $f' \in E$ as the limit of the difference quotient
  $(z - z_0)^{-1} \cdot (f(z) - f(z_0))$ along $\mathcal{N}_{\neq}(z_0)$.
- `LocallyConvex.ComplexDifferentiableAt`: existence of a complex derivative at $z_0$.
- `LocallyConvex.VectorHolomorphicAt`: complex differentiability on a neighborhood of $z_0$.
- `LocallyConvex.VectorHolomorphicOn`: complex differentiability at every point of a set $\Omega$.
- `LocallyConvex.complexDeriv` and `LocallyConvex.iteratedComplexDeriv`: first and iterated complex
  derivatives of $f : \mathbb{C} \to E$.
- `LocallyConvex.IsWeaklyHolomorphicOn`: weak holomorphy on $\Omega$, requiring $\varphi \circ f$
  to be complex differentiable on $\Omega$ for every continuous linear functional $\varphi \in E'$.
- `LocallyConvex.hasComplexDerivAt_iff_hasDerivAt`, `LocallyConvex.complexDeriv_eq_deriv`,
  `LocallyConvex.iteratedComplexDeriv_eq_iteratedDeriv`,
  `LocallyConvex.vectorHolomorphicOn_iff_differentiableOn`,
  `LocallyConvex.vectorHolomorphicAt_iff_analyticAt`: compatibility with standard Mathlib
  differentiability and analyticity in complex normed and Banach spaces.
- `LocallyConvex.vectorHolomorphicOn_of_isWeaklyHolomorphicOn` and
  `LocallyConvex.vectorHolomorphicOn_iff_isWeaklyHolomorphicOn`: weak holomorphy is equivalent to
  strong holomorphy on open subsets of $\mathbb{C}$ for functions into a Hausdorff quasi-complete
  locally convex complex topological vector space.
- `LocallyConvex.VectorHolomorphicOn.complexDeriv`,
  `LocallyConvex.VectorHolomorphicOn.iteratedComplexDeriv`,
  `LocallyConvex.apply_iteratedComplexDeriv`,
  `LocallyConvex.VectorHolomorphicAt.iteratedComplexDeriv`,
  `LocallyConvex.apply_iteratedComplexDeriv_of_vectorHolomorphicAt`: infinite complex
  differentiability of vector-valued holomorphic functions and commutation of iterated complex
  derivatives with continuous linear functionals.

## Source correspondence

- Helper module for vector-valued complex analysis in Hausdorff quasi-complete locally convex
  spaces.
-/

@[expose] public section

open Bornology Filter Metric Set Topology

namespace LocallyConvex

/-! ### Core definitions -/

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A function $f : \mathbb{C} \to E$ into a complex topological vector space has complex
derivative $f' \in E$ at $z_0 \in \mathbb{C}$ if the difference quotient
$(z - z_0)^{-1} \cdot (f(z) - f(z_0))$ converges to $f'$ as $z \to z_0$ with $z \neq z_0$. -/
def HasComplexDerivAt (f : ℂ → E) (f' : E) (z₀ : ℂ) : Prop :=
  Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀)) (𝓝[≠] z₀) (𝓝 f')

/-- A function $f : \mathbb{C} \to E$ is complex differentiable at $z_0 \in \mathbb{C}$ if it has
some complex derivative at $z_0$. -/
def ComplexDifferentiableAt (f : ℂ → E) (z₀ : ℂ) : Prop :=
  ∃ f' : E, HasComplexDerivAt f f' z₀

/-- A function $f : \mathbb{C} \to E$ is vector-valued holomorphic at $z_0 \in \mathbb{C}$ if it
is complex differentiable at every point of some neighborhood of $z_0$. -/
def VectorHolomorphicAt (f : ℂ → E) (z₀ : ℂ) : Prop :=
  ∃ U ∈ 𝓝 z₀, ∀ z ∈ U, ComplexDifferentiableAt f z

/-- A function $f : \mathbb{C} \to E$ is vector-valued holomorphic on $\Omega \subseteq \mathbb{C}$
if it is complex differentiable at every point $z \in \Omega$. -/
def VectorHolomorphicOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, ComplexDifferentiableAt f z

/-- The complex derivative of $f : \mathbb{C} \to E$ at $z_0 \in \mathbb{C}$, returning a chosen
derivative when $f$ is complex differentiable at $z_0$ and `0` otherwise. -/
noncomputable def complexDeriv (f : ℂ → E) (z₀ : ℂ) : E :=
  @dite _ (ComplexDifferentiableAt f z₀) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- The $k$-th iterated complex derivative of $f : \mathbb{C} \to E$. -/
noncomputable def iteratedComplexDeriv : ℕ → (ℂ → E) → ℂ → E
  | 0, f => f
  | k + 1, f => complexDeriv (iteratedComplexDeriv k f)

/-- A function $f : \mathbb{C} \to E$ is weakly holomorphic on $\Omega \subseteq \mathbb{C}$ if
$\varphi \circ f : \mathbb{C} \to \mathbb{C}$ is complex differentiable on $\Omega$ for every
continuous linear functional $\varphi \in E'$. -/
def IsWeaklyHolomorphicOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ φ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω

/-- Characterization of `HasComplexDerivAt`. -/
theorem hasComplexDerivAt_iff {f : ℂ → E} {f' : E} {z₀ : ℂ} :
    HasComplexDerivAt f f' z₀ ↔
      Tendsto (fun z ↦ (z - z₀)⁻¹ • (f z - f z₀)) (𝓝[≠] z₀) (𝓝 f') :=
  Iff.rfl

/-- Characterization of `HasComplexDerivAt` via centered increments $h = z - z_0 \to 0$. -/
theorem hasComplexDerivAt_iff_tendsto_zero {f : ℂ → E} {f' : E} {z₀ : ℂ} :
    HasComplexDerivAt f f' z₀ ↔
      Tendsto (fun h ↦ h⁻¹ • (f (z₀ + h) - f z₀)) (𝓝[≠] (0 : ℂ)) (𝓝 f') := by
  have hmap : 𝓝[≠] z₀ = Filter.map (fun h : ℂ ↦ z₀ + h) (𝓝[≠] (0 : ℂ)) := by
    simp
  rw [hasComplexDerivAt_iff, hmap, tendsto_map'_iff]
  simp only [Function.comp_def, add_sub_cancel_left]

/-- Characterization of `ComplexDifferentiableAt`. -/
theorem complexDifferentiableAt_iff {f : ℂ → E} {z₀ : ℂ} :
    ComplexDifferentiableAt f z₀ ↔ ∃ f' : E, HasComplexDerivAt f f' z₀ :=
  Iff.rfl

/-- Characterization of `VectorHolomorphicAt`. -/
theorem vectorHolomorphicAt_iff {f : ℂ → E} {z₀ : ℂ} :
    VectorHolomorphicAt f z₀ ↔ ∃ U ∈ 𝓝 z₀, ∀ z ∈ U, ComplexDifferentiableAt f z :=
  Iff.rfl

/-- Characterization of `VectorHolomorphicAt` in terms of `Filter.Eventually`. -/
theorem vectorHolomorphicAt_iff_eventually {f : ℂ → E} {z₀ : ℂ} :
    VectorHolomorphicAt f z₀ ↔ ∀ᶠ z in 𝓝 z₀, ComplexDifferentiableAt f z :=
  Filter.eventually_iff_exists_mem.symm

/-- Characterization of `VectorHolomorphicOn`. -/
theorem vectorHolomorphicOn_iff {f : ℂ → E} {Ω : Set ℂ} :
    VectorHolomorphicOn f Ω ↔ ∀ z ∈ Ω, ComplexDifferentiableAt f z :=
  Iff.rfl

/-- Characterization of `IsWeaklyHolomorphicOn`. -/
theorem isWeaklyHolomorphicOn_iff {f : ℂ → E} {Ω : Set ℂ} :
    IsWeaklyHolomorphicOn f Ω ↔ ∀ φ : StrongDual ℂ E, DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω :=
  Iff.rfl

/-- The zeroth iterated complex derivative is the function itself. -/
@[simp]
theorem iteratedComplexDeriv_zero (f : ℂ → E) : iteratedComplexDeriv 0 f = f :=
  rfl

/-- The $(k + 1)$-st iterated complex derivative is the complex derivative of the $k$-th. -/
@[simp]
theorem iteratedComplexDeriv_succ (k : ℕ) (f : ℂ → E) :
    iteratedComplexDeriv (k + 1) f = complexDeriv (iteratedComplexDeriv k f) :=
  rfl

end Definitions

/-! ### Calculus API for `HasComplexDerivAt` and `complexDeriv` -/

section BasicCalculus

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Having a complex derivative at $z_0$ implies being complex differentiable at $z_0$. -/
theorem HasComplexDerivAt.complexDifferentiableAt {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) : ComplexDifferentiableAt f z₀ :=
  ⟨f', hf⟩

/-- If $f$ is complex differentiable at $z_0$, then `complexDeriv f z₀` is a complex derivative of
$f$ at $z_0$. -/
theorem hasComplexDerivAt_complexDeriv {f : ℂ → E} {z₀ : ℂ}
    (hf : ComplexDifferentiableAt f z₀) : HasComplexDerivAt f (complexDeriv f z₀) z₀ := by
  simp only [complexDeriv, hf, dite_true]
  exact hf.choose_spec

/-- If $f$ is not complex differentiable at $z_0$, then `complexDeriv f z₀ = 0`. -/
theorem complexDeriv_zero_of_not_complexDifferentiableAt {f : ℂ → E} {z₀ : ℂ}
    (hf : ¬ ComplexDifferentiableAt f z₀) : complexDeriv f z₀ = 0 := by
  simp only [complexDeriv, hf, dite_false]

/-- In a Hausdorff complex topological vector space, the complex derivative at a point is
unique. -/
theorem HasComplexDerivAt.unique [T2Space E] {f : ℂ → E} {f₁' f₂' : E} {z₀ : ℂ}
    (hf₁ : HasComplexDerivAt f f₁' z₀) (hf₂ : HasComplexDerivAt f f₂' z₀) : f₁' = f₂' :=
  tendsto_nhds_unique hf₁ hf₂

/-- In a Hausdorff complex topological vector space, `HasComplexDerivAt f f' z₀` determines
`complexDeriv f z₀ = f'`. -/
theorem HasComplexDerivAt.complexDeriv_eq [T2Space E] {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) : complexDeriv f z₀ = f' :=
  (hasComplexDerivAt_complexDeriv hf.complexDifferentiableAt).unique hf

/-- Postcomposing a complex differentiable function with a continuous linear functional yields a
scalar complex differentiable function with derivative $\varphi(f')$. -/
theorem HasComplexDerivAt.comp_strongDual {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) (φ : StrongDual ℂ E) :
    HasDerivAt (fun z ↦ φ (f z)) (φ f') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcomp :
      Tendsto (fun z ↦ φ ((z - z₀)⁻¹ • (f z - f z₀))) (𝓝[≠] z₀) (𝓝 (φ f')) :=
    (φ.continuous.tendsto f').comp hf
  refine hcomp.congr fun z ↦ ?_
  simp only [slope_def_module, map_smul, map_sub]

/-- Applying a continuous linear functional commutes with `complexDeriv` at a point of complex
differentiability. -/
theorem apply_complexDeriv {f : ℂ → E} {z₀ : ℂ} (φ : StrongDual ℂ E)
    (hf : ComplexDifferentiableAt f z₀) :
    φ (complexDeriv f z₀) = deriv (fun z ↦ φ (f z)) z₀ :=
  ((hasComplexDerivAt_complexDeriv hf).comp_strongDual φ).deriv.symm

/-- Every constant function has complex derivative `0`. -/
theorem HasComplexDerivAt.const (c : E) (z₀ : ℂ) :
    HasComplexDerivAt (fun _ ↦ c) 0 z₀ := by
  rw [hasComplexDerivAt_iff]
  simpa only [sub_self, smul_zero] using (tendsto_const_nhds (x := (0 : E)) (f := 𝓝[≠] z₀))

/-- Complex differentiability at $z_0$ is preserved under local equality near $z_0$. -/
theorem HasComplexDerivAt.congr_of_eventuallyEq {f g : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) (h : f =ᶠ[𝓝 z₀] g) :
    HasComplexDerivAt g f' z₀ := by
  rw [hasComplexDerivAt_iff] at hf ⊢
  have h0 : f z₀ = g z₀ := h.eq_of_nhds
  refine hf.congr' ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz
  rw [hz, h0]

/-- `ComplexDifferentiableAt` is preserved under local equality near $z_0$. -/
theorem ComplexDifferentiableAt.congr_of_eventuallyEq {f g : ℂ → E} {z₀ : ℂ}
    (hf : ComplexDifferentiableAt f z₀) (h : f =ᶠ[𝓝 z₀] g) :
    ComplexDifferentiableAt g z₀ :=
  let ⟨f', hf'⟩ := hf
  ⟨f', hf'.congr_of_eventuallyEq h⟩

/-- `complexDeriv` depends only on the germ of the function at $z_0$. -/
theorem complexDeriv_congr_of_eventuallyEq {f g : ℂ → E} {z₀ : ℂ} (h : f =ᶠ[𝓝 z₀] g) :
    complexDeriv f z₀ = complexDeriv g z₀ := by
  have hpred : (fun f' ↦ HasComplexDerivAt f f' z₀) = (fun f' ↦ HasComplexDerivAt g f' z₀) := by
    funext f'
    exact propext ⟨fun hf ↦ hf.congr_of_eventuallyEq h, fun hg ↦ hg.congr_of_eventuallyEq h.symm⟩
  have hdiff : ComplexDifferentiableAt f z₀ = ComplexDifferentiableAt g z₀ :=
    congrArg Exists hpred
  by_cases hf : ComplexDifferentiableAt f z₀
  · have hg : ComplexDifferentiableAt g z₀ := hdiff ▸ hf
    simp only [complexDeriv, hf, hg, dite_true]
    congr 1
  · have hg : ¬ ComplexDifferentiableAt g z₀ := fun hg' ↦ hf (hdiff.symm ▸ hg')
    simp only [complexDeriv, hf, hg, dite_false]

/-- Local equality near $z_0$ is preserved by `iteratedComplexDeriv`. -/
theorem eventuallyEq_iteratedComplexDeriv {f g : ℂ → E} {z₀ : ℂ} (h : f =ᶠ[𝓝 z₀] g) (k : ℕ) :
    iteratedComplexDeriv k f =ᶠ[𝓝 z₀] iteratedComplexDeriv k g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with z hz
    exact complexDeriv_congr_of_eventuallyEq hz

/-- `iteratedComplexDeriv` at $z_0$ depends only on the germ of the function at $z_0$. -/
theorem iteratedComplexDeriv_congr_of_eventuallyEq (k : ℕ) {f g : ℂ → E} {z₀ : ℂ}
    (h : f =ᶠ[𝓝 z₀] g) :
    iteratedComplexDeriv k f z₀ = iteratedComplexDeriv k g z₀ :=
  (eventuallyEq_iteratedComplexDeriv h k).eq_of_nhds

/-- The complex derivative of a constant function is `0`. -/
@[simp]
theorem complexDeriv_const [T2Space E] (c : E) (z₀ : ℂ) :
    complexDeriv (fun _ ↦ c) z₀ = 0 :=
  (HasComplexDerivAt.const c z₀).complexDeriv_eq

/-- The complex derivative of the zero function is `0`. -/
@[simp]
theorem complexDeriv_zero [T2Space E] (z₀ : ℂ) :
    complexDeriv (0 : ℂ → E) z₀ = 0 :=
  complexDeriv_const (0 : E) z₀

/-- Every iterated complex derivative of the zero function is `0`. -/
@[simp]
theorem iteratedComplexDeriv_zero_fun [T2Space E] (k : ℕ) :
    iteratedComplexDeriv k (0 : ℂ → E) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z
    rw [iteratedComplexDeriv_succ, ih]
    exact complexDeriv_zero z

/-- Sum rule for `HasComplexDerivAt`. -/
theorem HasComplexDerivAt.add [ContinuousAdd E] {f g : ℂ → E} {f' g' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) (hg : HasComplexDerivAt g g' z₀) :
    HasComplexDerivAt (fun z ↦ f z + g z) (f' + g') z₀ := by
  rw [hasComplexDerivAt_iff] at hf hg ⊢
  refine (hf.add hg).congr fun z ↦ ?_
  rw [← smul_add, add_sub_add_comm]

/-- Negation rule for `HasComplexDerivAt`. -/
theorem HasComplexDerivAt.neg [ContinuousNeg E] {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) :
    HasComplexDerivAt (fun z ↦ -f z) (-f') z₀ := by
  rw [hasComplexDerivAt_iff] at hf ⊢
  refine hf.neg.congr fun z ↦ ?_
  rw [← smul_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Difference rule for `HasComplexDerivAt`. -/
theorem HasComplexDerivAt.sub [ContinuousSub E] {f g : ℂ → E} {f' g' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) (hg : HasComplexDerivAt g g' z₀) :
    HasComplexDerivAt (fun z ↦ f z - g z) (f' - g') z₀ := by
  rw [hasComplexDerivAt_iff] at hf hg ⊢
  refine (hf.sub hg).congr fun z ↦ ?_
  rw [← smul_sub, sub_sub_sub_comm]

/-- Constant scalar multiplication rule for `HasComplexDerivAt`. -/
theorem HasComplexDerivAt.const_smul [ContinuousConstSMul ℂ E] {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hf : HasComplexDerivAt f f' z₀) (a : ℂ) :
    HasComplexDerivAt (fun z ↦ a • f z) (a • f') z₀ := by
  rw [hasComplexDerivAt_iff] at hf ⊢
  refine (hf.const_smul a).congr fun z ↦ ?_
  rw [smul_comm, ← smul_sub]

/-- A function with a complex derivative at $z_0$ is continuous at $z_0$. -/
theorem HasComplexDerivAt.continuousAt [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {f : ℂ → E} {f' : E} {z₀ : ℂ} (hf : HasComplexDerivAt f f' z₀) :
    ContinuousAt f z₀ := by
  rw [continuousAt_iff_punctured_nhds]
  have hsub : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝 0) :=
    ((continuous_id.sub continuous_const).tendsto' z₀ 0 (sub_self z₀)).mono_left
      nhdsWithin_le_nhds
  have hsmul :
      Tendsto (fun z : ℂ ↦ (z - z₀) • ((z - z₀)⁻¹ • (f z - f z₀))) (𝓝[≠] z₀) (𝓝 ((0 : ℂ) • f')) :=
    hsub.smul hf
  rw [zero_smul] at hsmul
  have hadd :
      Tendsto (fun z : ℂ ↦ f z₀ + (z - z₀) • ((z - z₀)⁻¹ • (f z - f z₀)))
        (𝓝[≠] z₀) (𝓝 (f z₀ + 0)) :=
    tendsto_const_nhds.add hsmul
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  rw [smul_inv_smul₀ hne, add_sub_cancel]

/-- Product rule for scalar multiplication of a vector-valued function by a complex scalar
function. -/
theorem HasComplexDerivAt.smul [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {c : ℂ → ℂ} {c' : ℂ} {f : ℂ → E} {f' : E} {z₀ : ℂ}
    (hc : HasDerivAt c c' z₀) (hf : HasComplexDerivAt f f' z₀) :
    HasComplexDerivAt (fun z ↦ c z • f z) (c' • f z₀ + c z₀ • f') z₀ := by
  rw [hasComplexDerivAt_iff] at hf ⊢
  have hc_slope : Tendsto (fun z ↦ (z - z₀)⁻¹ * (c z - c z₀)) (𝓝[≠] z₀) (𝓝 c') :=
    hc.tendsto_slope.congr fun z ↦ by
      simp only [slope_def_field, div_eq_inv_mul]
  have hc_cont : Tendsto c (𝓝[≠] z₀) (𝓝 (c z₀)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z ↦ ((z - z₀)⁻¹ * (c z - c z₀)) • f z₀) (𝓝[≠] z₀) (𝓝 (c' • f z₀)) :=
    hc_slope.smul tendsto_const_nhds
  have h2 :
      Tendsto (fun z ↦ c z • ((z - z₀)⁻¹ • (f z - f z₀))) (𝓝[≠] z₀) (𝓝 (c z₀ • f')) :=
    hc_cont.smul hf
  refine (h1.add h2).congr fun z ↦ ?_
  rw [mul_smul, smul_comm (c z) (z - z₀)⁻¹, ← smul_add, sub_smul, smul_sub,
    sub_add_sub_cancel']

/-- Derivative of a scalar complex differentiable function multiplying a constant vector. -/
theorem HasComplexDerivAt.smul_const [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {c : ℂ → ℂ} {c' : ℂ} {z₀ : ℂ} (hc : HasDerivAt c c' z₀) (v : E) :
    HasComplexDerivAt (fun z ↦ c z • v) (c' • v) z₀ := by
  simpa only [smul_zero, add_zero] using HasComplexDerivAt.smul hc (HasComplexDerivAt.const v z₀)

/-- Sum rule for `complexDeriv`. -/
theorem complexDeriv_add [ContinuousAdd E] [T2Space E] {f g : ℂ → E} {z₀ : ℂ}
    (hf : ComplexDifferentiableAt f z₀) (hg : ComplexDifferentiableAt g z₀) :
    complexDeriv (fun z ↦ f z + g z) z₀ = complexDeriv f z₀ + complexDeriv g z₀ :=
  ((hasComplexDerivAt_complexDeriv hf).add (hasComplexDerivAt_complexDeriv hg)).complexDeriv_eq

/-- Difference rule for `complexDeriv`. -/
theorem complexDeriv_sub [ContinuousSub E] [T2Space E] {f g : ℂ → E} {z₀ : ℂ}
    (hf : ComplexDifferentiableAt f z₀) (hg : ComplexDifferentiableAt g z₀) :
    complexDeriv (fun z ↦ f z - g z) z₀ = complexDeriv f z₀ - complexDeriv g z₀ :=
  ((hasComplexDerivAt_complexDeriv hf).sub (hasComplexDerivAt_complexDeriv hg)).complexDeriv_eq

/-- Negation rule for `complexDeriv`. -/
theorem complexDeriv_neg [ContinuousNeg E] [T2Space E] {f : ℂ → E} {z₀ : ℂ} :
    complexDeriv (fun z ↦ -f z) z₀ = -complexDeriv f z₀ := by
  by_cases hf : ComplexDifferentiableAt f z₀
  · exact (hasComplexDerivAt_complexDeriv hf).neg.complexDeriv_eq
  · have hnf : ¬ ComplexDifferentiableAt (fun z ↦ -f z) z₀ := by
      rintro ⟨f', hf'⟩
      refine hf ⟨-f', ?_⟩
      simpa only [neg_neg] using hf'.neg
    rw [complexDeriv_zero_of_not_complexDifferentiableAt hf,
      complexDeriv_zero_of_not_complexDifferentiableAt hnf, neg_zero]

/-- Constant scalar multiplication rule for `complexDeriv`. -/
theorem complexDeriv_const_smul [ContinuousConstSMul ℂ E] [T2Space E] (a : ℂ) (f : ℂ → E)
    (z₀ : ℂ) : complexDeriv (fun z ↦ a • f z) z₀ = a • complexDeriv f z₀ := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_smul, complexDeriv_const]
  · by_cases hf : ComplexDifferentiableAt f z₀
    · exact ((hasComplexDerivAt_complexDeriv hf).const_smul a).complexDeriv_eq
    · have haf : ¬ ComplexDifferentiableAt (fun z ↦ a • f z) z₀ := by
        rintro ⟨f', hf'⟩
        refine hf ⟨a⁻¹ • f', ?_⟩
        simpa only [inv_smul_smul₀ ha] using hf'.const_smul a⁻¹
      rw [complexDeriv_zero_of_not_complexDifferentiableAt hf,
        complexDeriv_zero_of_not_complexDifferentiableAt haf, smul_zero]

/-- Product rule for `complexDeriv` with a complex scalar factor. -/
theorem complexDeriv_smul [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    {c : ℂ → ℂ} {f : ℂ → E} {z₀ : ℂ} (hc : DifferentiableAt ℂ c z₀)
    (hf : ComplexDifferentiableAt f z₀) :
    complexDeriv (fun z ↦ c z • f z) z₀ =
      deriv c z₀ • f z₀ + c z₀ • complexDeriv f z₀ :=
  (HasComplexDerivAt.smul hc.hasDerivAt (hasComplexDerivAt_complexDeriv hf)).complexDeriv_eq

end BasicCalculus

/-! ### `VectorHolomorphicAt` and `VectorHolomorphicOn` API -/

section HolomorphicAPI

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A function holomorphic at $z_0$ is complex differentiable at $z_0$. -/
theorem VectorHolomorphicAt.complexDifferentiableAt {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) : ComplexDifferentiableAt f z₀ :=
  let ⟨_, hU, hdiff⟩ := hf
  hdiff z₀ (mem_of_mem_nhds hU)

/-- A function holomorphic at $z_0$ is holomorphic on some open neighborhood of $z_0$. -/
theorem VectorHolomorphicAt.exists_isOpen_vectorHolomorphicOn {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) :
    ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ VectorHolomorphicOn f U := by
  obtain ⟨V, hV, hdiff⟩ := hf
  obtain ⟨U, hUV, hUopen, hz₀U⟩ := _root_.mem_nhds_iff.mp hV
  exact ⟨U, hUopen, hz₀U, fun z hz ↦ hdiff z (hUV hz)⟩

/-- A function holomorphic at $z_0$ is continuous at $z_0$. -/
theorem VectorHolomorphicAt.continuousAt [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {f : ℂ → E} {z₀ : ℂ} (hf : VectorHolomorphicAt f z₀) : ContinuousAt f z₀ :=
  let ⟨_, hf'⟩ := hf.complexDifferentiableAt
  hf'.continuousAt

/-- Every constant function is holomorphic at every point. -/
theorem VectorHolomorphicAt.const (c : E) (z₀ : ℂ) :
    VectorHolomorphicAt (fun _ ↦ c) z₀ :=
  ⟨univ, univ_mem, fun z _ ↦ (HasComplexDerivAt.const c z).complexDifferentiableAt⟩

/-- Sum of functions holomorphic at $z_0$ is holomorphic at $z_0$. -/
theorem VectorHolomorphicAt.add [ContinuousAdd E] {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) (hg : VectorHolomorphicAt g z₀) :
    VectorHolomorphicAt (fun z ↦ f z + g z) z₀ := by
  rw [vectorHolomorphicAt_iff_eventually] at hf hg ⊢
  filter_upwards [hf, hg] with z hfz hgz
  obtain ⟨f', hf'⟩ := hfz
  obtain ⟨g', hg'⟩ := hgz
  exact (hf'.add hg').complexDifferentiableAt

/-- Difference of functions holomorphic at $z_0$ is holomorphic at $z_0$. -/
theorem VectorHolomorphicAt.sub [ContinuousSub E] {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) (hg : VectorHolomorphicAt g z₀) :
    VectorHolomorphicAt (fun z ↦ f z - g z) z₀ := by
  rw [vectorHolomorphicAt_iff_eventually] at hf hg ⊢
  filter_upwards [hf, hg] with z hfz hgz
  obtain ⟨f', hf'⟩ := hfz
  obtain ⟨g', hg'⟩ := hgz
  exact (hf'.sub hg').complexDifferentiableAt

/-- Negation of a function holomorphic at $z_0$ is holomorphic at $z_0$. -/
theorem VectorHolomorphicAt.neg [ContinuousNeg E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) :
    VectorHolomorphicAt (fun z ↦ -f z) z₀ := by
  rw [vectorHolomorphicAt_iff_eventually] at hf ⊢
  filter_upwards [hf] with z hfz
  obtain ⟨f', hf'⟩ := hfz
  exact hf'.neg.complexDifferentiableAt

/-- Constant scalar multiple of a function holomorphic at $z_0$ is holomorphic at $z_0$. -/
theorem VectorHolomorphicAt.const_smul [ContinuousConstSMul ℂ E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) (a : ℂ) :
    VectorHolomorphicAt (fun z ↦ a • f z) z₀ := by
  rw [vectorHolomorphicAt_iff_eventually] at hf ⊢
  filter_upwards [hf] with z hfz
  obtain ⟨f', hf'⟩ := hfz
  exact (hf'.const_smul a).complexDifferentiableAt

/-- Product of a locally complex differentiable scalar function and a function holomorphic at $z_0$
is holomorphic at $z_0$. -/
theorem VectorHolomorphicAt.smul [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {c : ℂ → ℂ} {f : ℂ → E} {z₀ : ℂ} (hc : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ c z)
    (hf : VectorHolomorphicAt f z₀) :
    VectorHolomorphicAt (fun z ↦ c z • f z) z₀ := by
  rw [vectorHolomorphicAt_iff_eventually] at hf ⊢
  filter_upwards [hc, hf] with z hcz hfz
  obtain ⟨f', hf'⟩ := hfz
  exact (HasComplexDerivAt.smul hcz.hasDerivAt hf').complexDifferentiableAt

/-- Product of a scalar function analytic at $z_0$ and a function holomorphic at $z_0$ is
holomorphic at $z_0$. -/
theorem VectorHolomorphicAt.smul_of_analyticAt [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {c : ℂ → ℂ} {f : ℂ → E} {z₀ : ℂ} (hc : AnalyticAt ℂ c z₀)
    (hf : VectorHolomorphicAt f z₀) :
    VectorHolomorphicAt (fun z ↦ c z • f z) z₀ :=
  hf.smul (Complex.analyticAt_iff_eventually_differentiableAt.mp hc)

/-- Holomorphy at $z_0$ is preserved under local equality near $z_0$. -/
theorem VectorHolomorphicAt.congr_of_eventuallyEq {f g : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) (h : f =ᶠ[𝓝 z₀] g) :
    VectorHolomorphicAt g z₀ := by
  rw [vectorHolomorphicAt_iff_eventually] at hf ⊢
  filter_upwards [hf, h.eventuallyEq_nhds] with z hfz hz
  exact hfz.congr_of_eventuallyEq hz

/-- On an open set $\Omega \subseteq \mathbb{C}$, `VectorHolomorphicOn f Ω` holds if and only if
$f$ is `VectorHolomorphicAt` every point of $\Omega$. -/
theorem vectorHolomorphicOn_iff_forall_vectorHolomorphicAt {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    VectorHolomorphicOn f Ω ↔ ∀ z ∈ Ω, VectorHolomorphicAt f z :=
  ⟨fun hf _ hz ↦ ⟨Ω, hΩ.mem_nhds hz, hf⟩,
    fun hf z hz ↦ (hf z hz).complexDifferentiableAt⟩

/-- A function holomorphic on $\Omega$ is continuous on $\Omega$. -/
theorem VectorHolomorphicOn.continuousOn [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} (hf : VectorHolomorphicOn f Ω) :
    ContinuousOn f Ω := fun z hz ↦
  let ⟨_, hf'⟩ := hf z hz
  hf'.continuousAt.continuousWithinAt

/-- Monotonicity of `VectorHolomorphicOn` under subset inclusion. -/
theorem VectorHolomorphicOn.mono {f : ℂ → E} {Ω Ω' : Set ℂ}
    (hf : VectorHolomorphicOn f Ω) (h : Ω' ⊆ Ω) :
    VectorHolomorphicOn f Ω' := fun z hz ↦ hf z (h hz)

/-- Every constant function is holomorphic on any set $\Omega$. -/
theorem VectorHolomorphicOn.const (c : E) (Ω : Set ℂ) :
    VectorHolomorphicOn (fun _ ↦ c) Ω := fun z _ ↦
  (HasComplexDerivAt.const c z).complexDifferentiableAt

/-- Sum of functions holomorphic on $\Omega$ is holomorphic on $\Omega$. -/
theorem VectorHolomorphicOn.add [ContinuousAdd E] {f g : ℂ → E} {Ω : Set ℂ}
    (hf : VectorHolomorphicOn f Ω) (hg : VectorHolomorphicOn g Ω) :
    VectorHolomorphicOn (fun z ↦ f z + g z) Ω := fun z hz ↦
  let ⟨_, hf'⟩ := hf z hz
  let ⟨_, hg'⟩ := hg z hz
  (hf'.add hg').complexDifferentiableAt

/-- Difference of functions holomorphic on $\Omega$ is holomorphic on $\Omega$. -/
theorem VectorHolomorphicOn.sub [ContinuousSub E] {f g : ℂ → E} {Ω : Set ℂ}
    (hf : VectorHolomorphicOn f Ω) (hg : VectorHolomorphicOn g Ω) :
    VectorHolomorphicOn (fun z ↦ f z - g z) Ω := fun z hz ↦
  let ⟨_, hf'⟩ := hf z hz
  let ⟨_, hg'⟩ := hg z hz
  (hf'.sub hg').complexDifferentiableAt

/-- Negation of a function holomorphic on $\Omega$ is holomorphic on $\Omega$. -/
theorem VectorHolomorphicOn.neg [ContinuousNeg E] {f : ℂ → E} {Ω : Set ℂ}
    (hf : VectorHolomorphicOn f Ω) :
    VectorHolomorphicOn (fun z ↦ -f z) Ω := fun z hz ↦
  let ⟨_, hf'⟩ := hf z hz
  hf'.neg.complexDifferentiableAt

/-- Constant scalar multiple of a function holomorphic on $\Omega$ is holomorphic on $\Omega$. -/
theorem VectorHolomorphicOn.const_smul [ContinuousConstSMul ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hf : VectorHolomorphicOn f Ω) (a : ℂ) :
    VectorHolomorphicOn (fun z ↦ a • f z) Ω := fun z hz ↦
  let ⟨_, hf'⟩ := hf z hz
  (hf'.const_smul a).complexDifferentiableAt

/-- Product of a scalar function differentiable on an open set $\Omega$ and a function holomorphic
on $\Omega$ is holomorphic on $\Omega$. -/
theorem VectorHolomorphicOn.smul [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {c : ℂ → ℂ} {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hc : DifferentiableOn ℂ c Ω) (hf : VectorHolomorphicOn f Ω) :
    VectorHolomorphicOn (fun z ↦ c z • f z) Ω := fun z hz ↦
  let ⟨_, hf'⟩ := hf z hz
  (HasComplexDerivAt.smul (hc.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
    hf').complexDifferentiableAt

/-- On an open set $\Omega$, `VectorHolomorphicOn` is preserved under pointwise equality on
$\Omega$. -/
theorem VectorHolomorphicOn.congr {f g : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : VectorHolomorphicOn f Ω) (h : EqOn g f Ω) :
    VectorHolomorphicOn g Ω := fun z hz ↦
  (hf z hz).congr_of_eventuallyEq (eventuallyEq_of_mem (hΩ.mem_nhds hz) h.symm)

/-- Every strongly holomorphic function on $\Omega$ is weakly holomorphic on $\Omega$. -/
theorem VectorHolomorphicOn.isWeaklyHolomorphicOn {f : ℂ → E} {Ω : Set ℂ}
    (hf : VectorHolomorphicOn f Ω) : IsWeaklyHolomorphicOn f Ω := fun φ z hz ↦
  let ⟨_, hf'⟩ := hf z hz
  (hf'.comp_strongDual φ).differentiableAt.differentiableWithinAt

end HolomorphicAPI

/-! ### Compatibility with complex normed and Banach spaces -/

section NormedCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In a complex normed space, `HasComplexDerivAt` agrees with Mathlib's `HasDerivAt`. -/
theorem hasComplexDerivAt_iff_hasDerivAt {f : ℂ → E} {f' : E} {z₀ : ℂ} :
    HasComplexDerivAt f f' z₀ ↔ HasDerivAt f f' z₀ := by
  rw [hasDerivAt_iff_tendsto_slope, hasComplexDerivAt_iff]
  exact tendsto_congr fun z ↦ (slope_def_module f z₀ z).symm

/-- In a complex normed space, `ComplexDifferentiableAt` agrees with `DifferentiableAt ℂ`. -/
theorem complexDifferentiableAt_iff_differentiableAt {f : ℂ → E} {z₀ : ℂ} :
    ComplexDifferentiableAt f z₀ ↔ DifferentiableAt ℂ f z₀ := by
  constructor
  · rintro ⟨f', hf'⟩
    exact (hasComplexDerivAt_iff_hasDerivAt.mp hf').differentiableAt
  · intro hf
    exact ⟨deriv f z₀, hasComplexDerivAt_iff_hasDerivAt.mpr hf.hasDerivAt⟩

/-- In a complex normed space, `complexDeriv` agrees with Mathlib's `deriv`. -/
theorem complexDeriv_eq_deriv (f : ℂ → E) (z₀ : ℂ) :
    complexDeriv f z₀ = deriv f z₀ := by
  by_cases hf : ComplexDifferentiableAt f z₀
  · exact (hasComplexDerivAt_iff_hasDerivAt.mp (hasComplexDerivAt_complexDeriv hf)).deriv.symm
  · have hnd : ¬ DifferentiableAt ℂ f z₀ :=
      fun h ↦ hf (complexDifferentiableAt_iff_differentiableAt.mpr h)
    rw [complexDeriv_zero_of_not_complexDifferentiableAt hf, deriv_zero_of_not_differentiableAt hnd]

/-- In a complex normed space, `iteratedComplexDeriv` agrees with Mathlib's `iteratedDeriv`. -/
theorem iteratedComplexDeriv_eq_iteratedDeriv (k : ℕ) (f : ℂ → E) :
    iteratedComplexDeriv k f = iteratedDeriv k f := by
  induction k with
  | zero =>
    rw [iteratedComplexDeriv_zero, iteratedDeriv_zero]
  | succ k ih =>
    funext z
    rw [iteratedComplexDeriv_succ, iteratedDeriv_succ, ih, complexDeriv_eq_deriv]

/-- In a complex normed space, `VectorHolomorphicOn` on an open set agrees with
`DifferentiableOn ℂ`. -/
theorem vectorHolomorphicOn_iff_differentiableOn {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    VectorHolomorphicOn f Ω ↔ DifferentiableOn ℂ f Ω := by
  constructor
  · intro hf z hz
    exact (complexDifferentiableAt_iff_differentiableAt.mp (hf z hz)).differentiableWithinAt
  · intro hf z hz
    exact complexDifferentiableAt_iff_differentiableAt.mpr (hf.differentiableAt (hΩ.mem_nhds hz))

/-- In a complex Banach space, `VectorHolomorphicAt` agrees with `AnalyticAt ℂ`. -/
theorem vectorHolomorphicAt_iff_analyticAt [CompleteSpace E] {f : ℂ → E} {z₀ : ℂ} :
    VectorHolomorphicAt f z₀ ↔ AnalyticAt ℂ f z₀ := by
  rw [vectorHolomorphicAt_iff_eventually, Complex.analyticAt_iff_eventually_differentiableAt]
  simp_rw [complexDifferentiableAt_iff_differentiableAt]

end NormedCompatibility

/-! ### Weak holomorphy implies strong holomorphy in quasi-complete Hausdorff LCS -/

section ScalarCauchyBounds

private lemma norm_sub_sub_ge_half {z₀ ξ h : ℂ} {R : ℝ}
    (hξ : ξ ∈ sphere z₀ R) (hh : ‖h‖ ≤ R / 2) : R / 2 ≤ ‖ξ - z₀ - h‖ := by
  have hξ_norm : ‖ξ - z₀‖ = R := mem_sphere_iff_norm.mp hξ
  have htri : ‖ξ - z₀‖ - ‖h‖ ≤ ‖ξ - z₀ - h‖ := norm_sub_norm_le (ξ - z₀) h
  linarith

private lemma scalar_slope_eq_circleIntegral {g : ℂ → ℂ} {z₀ h : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall z₀ R))
    (hh0 : h ≠ 0) (hh : ‖h‖ ≤ R / 2) :
    h⁻¹ * (g (z₀ + h) - g z₀) =
      (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ξ in C(z₀, R), ((ξ - z₀ - h) * (ξ - z₀))⁻¹ * g ξ := by
  have hcl : DiffContOnCl ℂ g (ball z₀ R) :=
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
  have hz₀_mem : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hz₀h_mem : z₀ + h ∈ ball z₀ R := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    linarith
  have hg₀ := hcl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz₀_mem
  have hgh := hcl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz₀h_mem
  have hg_cont : ContinuousOn g (sphere z₀ R) :=
    hg.continuousOn.mono sphere_subset_closedBall
  have hint₀ : CircleIntegrable (fun ξ ↦ (ξ - z₀)⁻¹ * g ξ) z₀ R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.mul ?_ hg_cont
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun ξ hξ ↦ ?_
    change ξ - z₀ ≠ 0
    rw [← norm_ne_zero_iff, mem_sphere_iff_norm.mp hξ]
    exact hR.ne'
  have hinth : CircleIntegrable (fun ξ ↦ (ξ - (z₀ + h))⁻¹ * g ξ) z₀ R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.mul ?_ hg_cont
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun ξ hξ ↦ ?_
    change ξ - (z₀ + h) ≠ 0
    rw [← norm_ne_zero_iff, sub_add_eq_sub_sub]
    linarith [norm_sub_sub_ge_half hξ hh]
  simp only [smul_eq_mul] at hg₀ hgh
  rw [← hgh, ← hg₀, ← mul_sub, mul_left_comm, ← circleIntegral.integral_sub hinth hint₀,
    ← smul_eq_mul h⁻¹, ← circleIntegral.integral_smul]
  congr 1
  refine circleIntegral.integral_congr hR.le fun ξ hξ ↦ ?_
  have hA : ξ - z₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, mem_sphere_iff_norm.mp hξ]
    exact hR.ne'
  have hAh : ξ - z₀ - h ≠ 0 := by
    rw [← norm_ne_zero_iff]
    linarith [norm_sub_sub_ge_half hξ hh]
  rw [smul_eq_mul, sub_add_eq_sub_sub]
  field_simp [hh0, hA, hAh]
  ring

private lemma scalar_cauchy_slope_bound {g : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall z₀ R)) :
    ∃ C : ℝ, ∀ h : ℂ, h ≠ 0 → ‖h‖ ≤ R / 2 →
      ‖h⁻¹ * (g (z₀ + h) - g z₀)‖ ≤ C := by
  have hg_cont : ContinuousOn g (sphere z₀ R) :=
    hg.continuousOn.mono sphere_subset_closedBall
  obtain ⟨M, hM⟩ := (isCompact_sphere z₀ R).exists_bound_of_continuousOn hg_cont
  let M' : ℝ := max M 0
  have hM'_bound : ∀ ξ ∈ sphere z₀ R, ‖g ξ‖ ≤ M' := fun ξ hξ ↦
    (hM ξ hξ).trans (le_max_left M 0)
  refine ⟨‖(2 * ↑Real.pi * Complex.I : ℂ)⁻¹‖ *
    (2 * Real.pi * R * (((R / 2) * R)⁻¹ * M')), fun h hh0 hh ↦ ?_⟩
  rw [scalar_slope_eq_circleIntegral hR hg hh0 hh, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ξ hξ ↦ ?_
  have hξ_norm : ‖ξ - z₀‖ = R := mem_sphere_iff_norm.mp hξ
  have hAh_ge : R / 2 ≤ ‖ξ - z₀ - h‖ := norm_sub_sub_ge_half hξ hh
  have hprod_pos : 0 < (R / 2) * R := mul_pos (half_pos hR) hR
  have hprod_le : (R / 2) * R ≤ ‖ξ - z₀ - h‖ * ‖ξ - z₀‖ := by
    rw [hξ_norm]
    exact mul_le_mul_of_nonneg_right hAh_ge hR.le
  rw [norm_mul, norm_inv, norm_mul]
  exact mul_le_mul (inv_anti₀ hprod_pos hprod_le) (hM'_bound ξ hξ)
    (norm_nonneg _) (inv_nonneg.mpr hprod_pos.le)

private lemma scalar_cauchy_double_slope_bound {g : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall z₀ R)) :
    ∃ C : ℝ, ∀ h k : ℂ, h ≠ 0 → ‖h‖ ≤ R / 2 → k ≠ 0 → ‖k‖ ≤ R / 2 → h ≠ k →
      ‖(h - k)⁻¹ * (h⁻¹ * (g (z₀ + h) - g z₀) - k⁻¹ * (g (z₀ + k) - g z₀))‖ ≤ C := by
  have hg_cont : ContinuousOn g (sphere z₀ R) :=
    hg.continuousOn.mono sphere_subset_closedBall
  obtain ⟨M, hM⟩ := (isCompact_sphere z₀ R).exists_bound_of_continuousOn hg_cont
  let M' : ℝ := max M 0
  have hM'_bound : ∀ ξ ∈ sphere z₀ R, ‖g ξ‖ ≤ M' := fun ξ hξ ↦
    (hM ξ hξ).trans (le_max_left M 0)
  refine ⟨‖(2 * ↑Real.pi * Complex.I : ℂ)⁻¹‖ *
    (2 * Real.pi * R * (((R / 2) * (R / 2) * R)⁻¹ * M')),
    fun h k hh0 hh hk0 hk hhk ↦ ?_⟩
  have hint : ∀ w : ℂ, ‖w‖ ≤ R / 2 →
      CircleIntegrable (fun ξ ↦ ((ξ - z₀ - w) * (ξ - z₀))⁻¹ * g ξ) z₀ R := by
    intro w hw
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.mul ?_ hg_cont
    refine (((continuousOn_id.sub continuousOn_const).sub continuousOn_const).mul
      (continuousOn_id.sub continuousOn_const)).inv₀ fun ξ hξ ↦ ?_
    change (ξ - z₀ - w) * (ξ - z₀) ≠ 0
    refine mul_ne_zero ?_ ?_
    · rw [← norm_ne_zero_iff]
      linarith [norm_sub_sub_ge_half hξ hw]
    · rw [← norm_ne_zero_iff, mem_sphere_iff_norm.mp hξ]
      exact hR.ne'
  rw [scalar_slope_eq_circleIntegral hR hg hh0 hh,
    scalar_slope_eq_circleIntegral hR hg hk0 hk,
    ← mul_sub, mul_left_comm, ← circleIntegral.integral_sub (hint h hh) (hint k hk),
    ← smul_eq_mul (h - k)⁻¹, ← circleIntegral.integral_smul]
  have hrew :
      (∮ ξ in C(z₀, R), (h - k)⁻¹ •
        (((ξ - z₀ - h) * (ξ - z₀))⁻¹ * g ξ - ((ξ - z₀ - k) * (ξ - z₀))⁻¹ * g ξ)) =
      ∮ ξ in C(z₀, R), ((ξ - z₀ - h) * (ξ - z₀ - k) * (ξ - z₀))⁻¹ * g ξ := by
    refine circleIntegral.integral_congr hR.le fun ξ hξ ↦ ?_
    have hA : ξ - z₀ ≠ 0 := by
      rw [← norm_ne_zero_iff, mem_sphere_iff_norm.mp hξ]
      exact hR.ne'
    have hAh : ξ - z₀ - h ≠ 0 := by
      rw [← norm_ne_zero_iff]
      linarith [norm_sub_sub_ge_half hξ hh]
    have hAk : ξ - z₀ - k ≠ 0 := by
      rw [← norm_ne_zero_iff]
      linarith [norm_sub_sub_ge_half hξ hk]
    have hsub : h - k ≠ 0 := sub_ne_zero.mpr hhk
    rw [smul_eq_mul]
    field_simp [hsub, hA, hAh, hAk]
    ring
  rw [hrew, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ξ hξ ↦ ?_
  have hξ_norm : ‖ξ - z₀‖ = R := mem_sphere_iff_norm.mp hξ
  have hAh_ge : R / 2 ≤ ‖ξ - z₀ - h‖ := norm_sub_sub_ge_half hξ hh
  have hAk_ge : R / 2 ≤ ‖ξ - z₀ - k‖ := norm_sub_sub_ge_half hξ hk
  have hR2 : 0 < R / 2 := half_pos hR
  have hprod_pos : 0 < (R / 2) * (R / 2) * R := mul_pos (mul_pos hR2 hR2) hR
  have hprod_le : (R / 2) * (R / 2) * R ≤ ‖ξ - z₀ - h‖ * ‖ξ - z₀ - k‖ * ‖ξ - z₀‖ := by
    rw [hξ_norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hAh_ge hAk_ge hR2.le (hR2.le.trans hAh_ge)) hR.le
  rw [norm_mul, norm_inv, norm_mul, norm_mul]
  exact mul_le_mul (inv_anti₀ hprod_pos hprod_le) (hM'_bound ξ hξ)
    (norm_nonneg _) (inv_nonneg.mpr hprod_pos.le)

end ScalarCauchyBounds

section WeakImpliesStrong

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Weak holomorphy implies strong holomorphy** (Dunford–Pettis / Grothendieck): in a Hausdorff
quasi-complete locally convex complex topological vector space $E$, every weakly holomorphic
function on an open subset $\Omega \subseteq \mathbb{C}$ is strongly holomorphic on $\Omega$. -/
theorem vectorHolomorphicOn_of_isWeaklyHolomorphicOn [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : IsWeaklyHolomorphicOn f Ω) :
    VectorHolomorphicOn f Ω := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let R : ℝ := ε / 2
  have hR : 0 < R := half_pos hε
  have hclosed_sub : closedBall z₀ R ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  let q : ℂ → E := fun h ↦ h⁻¹ • (f (z₀ + h) - f z₀)
  let S : Set ℂ := {h : ℂ | h ≠ 0 ∧ ‖h‖ ≤ R / 2}
  let B₁ : Set E := q '' S
  let B₂ : Set E :=
    {v : E | ∃ h ∈ S, ∃ k ∈ S, h ≠ k ∧ v = (h - k)⁻¹ • (q h - q k)}
  have hB₁_bdd : IsVonNBounded ℂ B₁ := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro φ
    obtain ⟨C, hC⟩ := scalar_cauchy_slope_bound hR ((hf φ).mono hclosed_sub)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨h, ⟨hh0, hh⟩, rfl⟩, rfl⟩
    have heq : φ (q h) = h⁻¹ * (φ (f (z₀ + h)) - φ (f z₀)) := by
      simp only [q, map_smul, map_sub, smul_eq_mul]
    rw [heq]
    exact hC h hh0 hh
  have hB₂_bdd : IsVonNBounded ℂ B₂ := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded]
    intro φ
    obtain ⟨C, hC⟩ := scalar_cauchy_double_slope_bound hR ((hf φ).mono hclosed_sub)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨h, ⟨hh0, hh⟩, k, ⟨hk0, hk⟩, hhk, rfl⟩, rfl⟩
    have heq :
        φ ((h - k)⁻¹ • (q h - q k)) =
          (h - k)⁻¹ * (h⁻¹ * (φ (f (z₀ + h)) - φ (f z₀)) -
            k⁻¹ * (φ (f (z₀ + k)) - φ (f z₀))) := by
      simp only [q, map_smul, map_sub, smul_eq_mul]
    rw [heq]
    exact hC h k hh0 hh hk0 hk hhk
  have hS_mem : S ∈ 𝓝[≠] (0 : ℂ) := by
    have h1 : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := self_mem_nhdsWithin
    have h2 : closedBall (0 : ℂ) (R / 2) ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) (half_pos hR))
    filter_upwards [h1, h2] with h hh0 hh
    exact ⟨hh0, by simpa only [mem_closedBall_zero_iff] using hh⟩
  have hcomp : IsComplete (closure B₁) :=
    QuasiCompleteSpace.quasiComplete hB₁_bdd.closure isClosed_closure
  have hcauchy : Cauchy (Filter.map q (𝓝[≠] (0 : ℂ))) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance, ?_⟩
    classical
    let D' : ℂ × ℂ → E := fun p ↦ if p.1 = p.2 then 0 else (p.1 - p.2)⁻¹ • (q p.1 - q p.2)
    have hD'_eq : (fun p : ℂ × ℂ ↦ q p.1 - q p.2) = (fun p : ℂ × ℂ ↦ p.1 - p.2) • D' := by
      funext p
      change q p.1 - q p.2 = (p.1 - p.2) • D' p
      simp only [D']
      split_ifs with hp
      · rw [hp, sub_self, smul_zero]
      · exact (smul_inv_smul₀ (sub_ne_zero.mpr hp) (q p.1 - q p.2)).symm
    have hD'_mem : ∀ᶠ p : ℂ × ℂ in 𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ), D' p ∈ insert 0 B₂ := by
      filter_upwards [prod_mem_prod hS_mem hS_mem] with p hp
      simp only [D']
      split_ifs with hpeq
      · exact mem_insert 0 B₂
      · exact mem_insert_of_mem 0 ⟨p.1, hp.1, p.2, hp.2, hpeq, rfl⟩
    have hsub_tendsto :
        Tendsto (fun p : ℂ × ℂ ↦ p.1 - p.2) (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      have h1 : Tendsto (fun p : ℂ × ℂ ↦ p.1) (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have h2 : Tendsto (fun p : ℂ × ℂ ↦ p.2) (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa only [sub_self] using h1.sub h2
    rw [hD'_eq]
    exact (hB₂_bdd.insert 0).smul_tendsto_zero hD'_mem hsub_tendsto
  have hle : Filter.map q (𝓝[≠] (0 : ℂ)) ≤ 𝓟 (closure B₁) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [hS_mem] with h hh
    exact subset_closure ⟨h, hh, rfl⟩
  obtain ⟨f', _, hf'⟩ := hcomp _ hcauchy hle
  exact ⟨f', hasComplexDerivAt_iff_tendsto_zero.mpr hf'⟩

/-- In a Hausdorff quasi-complete locally convex complex topological vector space, a function on an
open subset $\Omega \subseteq \mathbb{C}$ is strongly holomorphic if and only if it is weakly
holomorphic. -/
theorem vectorHolomorphicOn_iff_isWeaklyHolomorphicOn [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    VectorHolomorphicOn f Ω ↔ IsWeaklyHolomorphicOn f Ω :=
  ⟨VectorHolomorphicOn.isWeaklyHolomorphicOn, vectorHolomorphicOn_of_isWeaklyHolomorphicOn hΩ⟩

/-! ### Higher derivatives of vector-valued holomorphic functions -/

/-- The complex derivative of a vector-valued holomorphic function on an open set is again
holomorphic on that open set. -/
theorem VectorHolomorphicOn.complexDeriv [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : VectorHolomorphicOn f Ω) :
    VectorHolomorphicOn (complexDeriv f) Ω := by
  refine vectorHolomorphicOn_of_isWeaklyHolomorphicOn hΩ fun φ ↦ ?_
  have hφ : DifferentiableOn ℂ (fun z ↦ φ (f z)) Ω := hf.isWeaklyHolomorphicOn φ
  exact (hφ.deriv hΩ).congr fun z hz ↦ apply_complexDeriv φ (hf z hz)

/-- Every vector-valued holomorphic function on an open set $\Omega$ is infinitely complex
differentiable: all iterated complex derivatives are holomorphic on $\Omega$. -/
theorem VectorHolomorphicOn.iteratedComplexDeriv [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : VectorHolomorphicOn f Ω) (k : ℕ) :
    VectorHolomorphicOn (iteratedComplexDeriv k f) Ω := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.complexDeriv hΩ

/-- Applying a continuous linear functional commutes with all iterated complex derivatives of a
vector-valued holomorphic function on an open set. -/
theorem apply_iteratedComplexDeriv [QuasiCompleteSpace ℂ E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : VectorHolomorphicOn f Ω) (k : ℕ) (φ : StrongDual ℂ E)
    {z : ℂ} (hz : z ∈ Ω) :
    φ (iteratedComplexDeriv k f z) = iteratedDeriv k (fun w ↦ φ (f w)) z := by
  induction k generalizing z with
  | zero =>
    simp only [iteratedComplexDeriv_zero, iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedComplexDeriv_succ,
      apply_complexDeriv φ ((hf.iteratedComplexDeriv hΩ k) z hz),
      iteratedDeriv_succ]
    refine Filter.EventuallyEq.deriv_eq ?_
    exact eventuallyEq_of_mem (hΩ.mem_nhds hz) fun w hw ↦ ih hw

/-- The complex derivative of a function holomorphic at $z_0$ is holomorphic at $z_0$. -/
theorem VectorHolomorphicAt.complexDeriv [QuasiCompleteSpace ℂ E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) :
    VectorHolomorphicAt (complexDeriv f) z₀ := by
  obtain ⟨U, hUopen, hz₀U, hU⟩ := hf.exists_isOpen_vectorHolomorphicOn
  exact ⟨U, hUopen.mem_nhds hz₀U, hU.complexDeriv hUopen⟩

/-- All iterated complex derivatives of a function holomorphic at $z_0$ are holomorphic at
$z_0$. -/
theorem VectorHolomorphicAt.iteratedComplexDeriv [QuasiCompleteSpace ℂ E] {f : ℂ → E} {z₀ : ℂ}
    (hf : VectorHolomorphicAt f z₀) (k : ℕ) :
    VectorHolomorphicAt (iteratedComplexDeriv k f) z₀ := by
  obtain ⟨U, hUopen, hz₀U, hU⟩ := hf.exists_isOpen_vectorHolomorphicOn
  exact ⟨U, hUopen.mem_nhds hz₀U, hU.iteratedComplexDeriv hUopen k⟩

/-- Applying a continuous linear functional commutes with all iterated complex derivatives of a
function holomorphic at $z_0$. -/
theorem apply_iteratedComplexDeriv_of_vectorHolomorphicAt [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {z₀ : ℂ} (hf : VectorHolomorphicAt f z₀) (k : ℕ) (φ : StrongDual ℂ E) :
    φ (iteratedComplexDeriv k f z₀) = iteratedDeriv k (fun w ↦ φ (f w)) z₀ := by
  obtain ⟨U, hUopen, hz₀U, hU⟩ := hf.exists_isOpen_vectorHolomorphicOn
  exact apply_iteratedComplexDeriv hUopen hU k φ hz₀U

end WeakImpliesStrong

end LocallyConvex
