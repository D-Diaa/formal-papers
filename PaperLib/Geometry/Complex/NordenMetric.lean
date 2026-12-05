module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Geometry.Symplectic.Finrank

/-!
# Almost Complex Manifolds with Norden Metric and Ganchev–Borisov Classes

Domain-agnostic algebraic and smooth differential-geometric theory of almost complex manifolds
with Norden metric `(M, J, g)` (Ganchev–Borisov 1986), built directly on
`TauCeti.AlmostComplexStructure`, `TauCeti.SmoothAlmostComplexStructure`, and
`TauCeti.Manifold.ContMDiffNondegenerateMetric`.

## Main declarations

- **Pointwise Norden metric algebra (`Norden`)**:
  `IsNordenMetric`, `associatedNordenMetric`, `IsNordenMetric.apply_left`,
  `IsNordenMetric.isNordenMetric_associatedNordenMetric`,
  `IsNordenMetric.metricSharp_associatedNordenMetric`,
  `IsNordenMetric.metricOp_associatedNordenMetric`,
  `IsNordenMetric.metricOp_associatedNordenMetric_self`,
  `IsNordenMetric.metricTrace_comp_J`, `IsNordenMetric.metricTrace_associatedNordenMetric`,
  `IsNordenMetric.eq_zero_of_linear_comb`, `IsNordenMetric.linearIndependent_pair`,
  `IsNordenMetric.sigPos_eq_sigNeg`, `IsNordenMetric.sigPos_eq`, `IsNordenMetric.sigNeg_eq`.
- **Smooth Norden manifolds and fundamental tensor `F` (`Norden.AlmostComplexNordenStructure`)**:
  `AlmostComplexNordenStructure`, `halfDim`, `two_mul_halfDim`, `associatedMetric`,
  `associatedStructure`, `signature_metric`, `signature_associatedMetric`, `cov`, `covDerivJ`,
  `covDerivJ_apply_J`, `tensorF`, `tensorF_comm_right`, `tensorF_apply_J_J`.
- **Basis-free Lee forms and vector (`Norden.AlmostComplexNordenStructure`)**:
  `leeFormTheta`, `leeFormThetaStar`, `leeFormTheta_eq_trace`, `leeFormThetaCLM`,
  `leeFormThetaStarCLM`, `leeFormThetaForm`, `leeFormThetaStarForm`, `leeVector`.
- **Covariant derivative of 1-forms and Ganchev–Borisov classes**:
  `covDerivForm`, `isClosed_smoothOneForm_iff_covDerivForm`, `covDerivTheta`,
  `covDerivThetaStar_eq`, `IsKahlerNorden`, `IsW1`, `IsW2`, `IsW3`, `IsConformalKahlerNorden`,
  `IsW1.nijenhuis_eq_zero`, `isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero`,
  `isConformalKahlerNorden_iff_covDeriv`.
- **Left-invariant Lie group constructor**:
  `leftInvariantSmoothAlmostComplexStructure`, `leftInvariantAlmostComplexNorden` with evaluation
  theorems on left-invariant vector fields.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Norden

/-! ### 1. Pointwise Norden Metric Algebra -/

section Pointwise
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A bilinear form `g` on `(V, J)` is a **Norden metric** (or **B-metric**) if it is
symmetric, nondegenerate, and satisfies the anti-isometry `g(J u, J v) = -g(u, v)`. -/
def IsNordenMetric (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v

theorem isNordenMetric_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    IsNordenMetric J g = (g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v) := by
  rfl

@[simp, grind =] theorem isNordenMetric_iff (J : AlmostComplexStructure V)
    (g : LinearMap.BilinForm ℝ V) :
    IsNordenMetric J g ↔ g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v := Iff.rfl

/-- The **associated (twin) Norden metric** `g̃(u, v) = g(u, J v)`. -/
def associatedNordenMetric (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm ℝ V :=
  g.compRight J.toLinearMap

theorem associatedNordenMetric_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    associatedNordenMetric J g = g.compRight J.toLinearMap := by rfl

@[simp, grind =] theorem associatedNordenMetric_apply (J : AlmostComplexStructure V)
    (g : LinearMap.BilinForm ℝ V) (u v : V) :
    associatedNordenMetric J g u v = g u (J v) := by
  rw [associatedNordenMetric_def]; rfl

namespace IsNordenMetric
variable {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}

theorem isSymm (hg : IsNordenMetric J g) : g.IsSymm := hg.1

theorem nondegenerate (hg : IsNordenMetric J g) : g.Nondegenerate := hg.2.1

theorem apply_comm (hg : IsNordenMetric J g) (u v : V) : g u v = g v u := hg.1.eq u v

@[grind =] theorem apply_J_J (hg : IsNordenMetric J g) (u v : V) :
    g (J u) (J v) = -g u v := hg.2.2 u v

/-- Self-adjointness of `J` with respect to a Norden metric `g`: `g(J u, v) = g(u, J v)`. -/
theorem apply_left (hg : IsNordenMetric J g) (u v : V) : g (J u) v = g u (J v) := by
  have h := hg.apply_J_J (J u) v
  rw [J.apply_apply, map_neg, LinearMap.neg_apply] at h; linarith

theorem apply_left_apply (hg : IsNordenMetric J g) (u v : V) : g (J u) v = g (J v) u := by
  rw [hg.apply_left, hg.apply_comm]

theorem associatedNordenMetric_eq_compLeft (hg : IsNordenMetric J g) :
    associatedNordenMetric J g = g.compLeft J.toLinearMap := by
  ext u v; exact (hg.apply_left u v).symm

theorem isSymm_associatedNordenMetric (hg : IsNordenMetric J g) :
    (associatedNordenMetric J g).IsSymm :=
  ⟨fun u v ↦ by rw [associatedNordenMetric_apply, associatedNordenMetric_apply, ← hg.apply_left,
    hg.apply_comm]⟩

theorem nondegenerate_associatedNordenMetric (hg : IsNordenMetric J g) :
    (associatedNordenMetric J g).Nondegenerate := by
  refine ⟨fun u hu ↦ hg.nondegenerate.1 u fun w ↦ ?_,
    fun v hv ↦ hg.nondegenerate.2 v fun w ↦ ?_⟩
  · simpa [associatedNordenMetric_apply, J.apply_apply] using neg_eq_zero.mpr (hu (J w))
  · have h1 := hv (J w)
    rw [associatedNordenMetric_apply, hg.apply_left, J.apply_apply, map_neg] at h1
    exact neg_eq_zero.mp h1

/-- The twin metric `g̃(u, v) = g(u, J v)` is itself a Norden metric. -/
theorem isNordenMetric_associatedNordenMetric (hg : IsNordenMetric J g) :
    IsNordenMetric J (associatedNordenMetric J g) :=
  ⟨hg.isSymm_associatedNordenMetric, hg.nondegenerate_associatedNordenMetric, fun u v ↦ by
    simp only [associatedNordenMetric_apply, hg.apply_J_J]⟩

/-- Linear independence of `g` and `g̃`: `a • g + b • g̃ = 0` implies `a = 0 ∧ b = 0`. -/
theorem eq_zero_of_linear_comb [Nontrivial V] (hg : IsNordenMetric J g) {a b : ℝ}
    (h : a • g + b • associatedNordenMetric J g = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvec : a • v + b • J v = 0 := by
    refine hg.nondegenerate.2 (a • v + b • J v) fun u ↦ ?_
    have hev := congrArg (fun (B : LinearMap.BilinForm ℝ V) ↦ B u v) h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      associatedNordenMetric_apply, LinearMap.zero_apply] at hev
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
      hev
  exact (LinearIndependent.pair_iff.mp (J.linearIndependent_pair hv)) a b hvec

private theorem linearIndependent_pair_of_eq_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (x y : W) (h : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]; exact h

/-- On any nontrivial real vector space, `{g, g̃}` is linearly independent. -/
theorem linearIndependent_pair [Nontrivial V] (hg : IsNordenMetric J g) :
    LinearIndependent ℝ ![g, associatedNordenMetric J g] :=
  linearIndependent_pair_of_eq_zero g (associatedNordenMetric J g) fun _ _ h ↦
    hg.eq_zero_of_linear_comb h

/-- Every Norden metric has neutral signature `(n, n)`. -/
theorem sigPos_eq_sigNeg (hg : IsNordenMetric J g) :
    _root_.sigPos g.toQuadraticMap = _root_.sigNeg g.toQuadraticMap :=
  (QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg g.toQuadraticMap J.linearEquiv fun v ↦ by
    change g (J v) (J v) = -g v v; exact hg.apply_J_J v v).symm

theorem two_mul_sigPos (hg : IsNordenMetric J g) :
    2 * _root_.sigPos g.toQuadraticMap = Module.finrank ℝ V := by
  have hnd : g.toQuadraticMap.Nondegenerate :=
    hg.nondegenerate.toQuadraticMap (by ext u v; exact hg.apply_comm v u)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate g.toQuadraticMap hnd
  rw [← hg.sigPos_eq_sigNeg] at hsum; omega

theorem sigPos_eq (hg : IsNordenMetric J g) :
    _root_.sigPos g.toQuadraticMap = Module.finrank ℝ V / 2 := by
  have h := hg.two_mul_sigPos; omega

theorem sigNeg_eq (hg : IsNordenMetric J g) :
    _root_.sigNeg g.toQuadraticMap = Module.finrank ℝ V / 2 := by
  rw [← hg.sigPos_eq_sigNeg, hg.sigPos_eq]

section FiniteDim
variable [FiniteDimensional ℝ V]

/-- Raising an index with `g̃` negates and applies `J` relative to raising with `g`. -/
theorem metricSharp_associatedNordenMetric (hg : IsNordenMetric J g) (α : Module.Dual ℝ V) :
    (associatedNordenMetric J g).metricSharp hg.nondegenerate_associatedNordenMetric α =
      -J (g.metricSharp hg.nondegenerate α) := by
  symm; rw [LinearMap.BilinForm.eq_metricSharp_iff]
  intro w
  rw [associatedNordenMetric_apply, map_neg, LinearMap.neg_apply, ← hg.apply_left,
    J.apply_apply, map_neg, LinearMap.neg_apply, neg_neg,
    LinearMap.BilinForm.apply_metricSharp_apply]

/-- Raising an index of `B` via `g̃` yields `-J ∘ g.metricOp B`. -/
theorem metricOp_associatedNordenMetric (hg : IsNordenMetric J g) (B : LinearMap.BilinForm ℝ V) :
    (associatedNordenMetric J g).metricOp hg.nondegenerate_associatedNordenMetric B =
      -J.toLinearMap.comp (g.metricOp hg.nondegenerate B) := by
  ext u
  rw [LinearMap.BilinForm.metricOp_def, LinearMap.BilinForm.metricOp_def]
  exact hg.metricSharp_associatedNordenMetric (B u)

/-- Raising an index of `g̃` via `g` equals `J`. -/
theorem metricOp_associatedNordenMetric_self (hg : IsNordenMetric J g) :
    g.metricOp hg.nondegenerate (associatedNordenMetric J g) = J.toLinearMap := by
  symm; rw [LinearMap.BilinForm.eq_metricOp_iff hg.nondegenerate]
  intro u v; change g (J u) v = associatedNordenMetric J g u v
  rw [hg.apply_left, associatedNordenMetric_apply]

/-- Conjugating a bilinear form by `J` negates its `g`-trace: `tr_g(B(J·, J·)) = -tr_g(B)`. -/
theorem metricTrace_comp_J (hg : IsNordenMetric J g) (B : LinearMap.BilinForm ℝ V) :
    g.metricTrace hg.nondegenerate (LinearMap.BilinForm.comp B J.toLinearMap J.toLinearMap) =
      -g.metricTrace hg.nondegenerate B := by
  let L := g.metricOp hg.nondegenerate B
  have hcomp : g.metricOp hg.nondegenerate
      (LinearMap.BilinForm.comp B J.toLinearMap J.toLinearMap) =
      J.toLinearMap * L * J.toLinearMap := by
    symm; rw [LinearMap.BilinForm.eq_metricOp_iff hg.nondegenerate]
    intro u v; change g (J (L (J u))) v = B (J u) (J v)
    rw [hg.apply_left, LinearMap.BilinForm.apply_metricOp_apply]
  rw [LinearMap.BilinForm.metricTrace_def, hcomp, LinearMap.trace_mul_cycle,
    J.toLinearMap_mul_self, neg_one_mul, map_neg, LinearMap.BilinForm.metricTrace_def]

/-- Trace with respect to `g̃` equals `-tr_g(B(·, J·))`. -/
theorem metricTrace_associatedNordenMetric (hg : IsNordenMetric J g)
    (B : LinearMap.BilinForm ℝ V) :
    (associatedNordenMetric J g).metricTrace hg.nondegenerate_associatedNordenMetric B =
      -g.metricTrace hg.nondegenerate (B.compRight J.toLinearMap) := by
  have hcomp : g.metricOp hg.nondegenerate (B.compRight J.toLinearMap) =
      J.toLinearMap.comp (g.metricOp hg.nondegenerate B) := by
    symm; rw [LinearMap.BilinForm.eq_metricOp_iff hg.nondegenerate]
    intro u v; change g (J (g.metricOp hg.nondegenerate B u)) v = B u (J v)
    rw [hg.apply_left, LinearMap.BilinForm.apply_metricOp_apply]
  rw [LinearMap.BilinForm.metricTrace_def, hg.metricOp_associatedNordenMetric B, map_neg,
    LinearMap.BilinForm.metricTrace_def, ← hcomp]

private theorem trace_J_eq_zero (J : AlmostComplexStructure V) :
    LinearMap.trace ℝ V J.toLinearMap = 0 := by
  obtain ⟨n, b, hb⟩ := J.exists_basis_apply_one_eq
  rw [LinearMap.trace_eq_matrix_trace ℝ b J.toLinearMap, Matrix.trace]
  refine Finset.sum_eq_zero fun ⟨i, k⟩ _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  fin_cases k <;> dsimp
  · rw [← hb i, b.repr_self, Finsupp.single_apply]; simp
  · rw [hb i, J.apply_apply, map_neg, Finsupp.neg_apply, b.repr_self, Finsupp.single_apply]
    simp

theorem metricTrace_associatedNordenMetric_g (hg : IsNordenMetric J g) :
    g.metricTrace hg.nondegenerate (associatedNordenMetric J g) = 0 := by
  rw [LinearMap.BilinForm.metricTrace_def, hg.metricOp_associatedNordenMetric_self]
  exact trace_J_eq_zero J

theorem metricTrace_associatedNordenMetric_self (hg : IsNordenMetric J g) :
    (associatedNordenMetric J g).metricTrace hg.nondegenerate_associatedNordenMetric
      (associatedNordenMetric J g) = (Module.finrank ℝ V : ℝ) := by
  rw [hg.metricTrace_associatedNordenMetric]
  have hcomp : (associatedNordenMetric J g).compRight J.toLinearMap = -g := by
    ext u v; change g u (J (J v)) = -g u v; rw [J.apply_apply, map_neg]
  simp [hcomp]

end FiniteDim
end IsNordenMetric
end Pointwise

/-! ### 2. Smooth Almost Complex Manifolds with Norden Metric -/

/-- A smooth **almost complex manifold with Norden metric** `(M, J, g)` consists of a smooth
almost complex structure `J` and a smooth nondegenerate symmetric metric `g` satisfying
`g(J u, J v) = -g(u, v)` at every point. -/
structure AlmostComplexNordenStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth almost complex structure `J`. -/
  toAlmostComplex : SmoothAlmostComplexStructure I M
  /-- The smooth symmetric nondegenerate Norden metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Anti-isometry `g(J u, J v) = -g(u, v)` at every point. -/
  norden : ∀ (x : M) (u v : TangentSpace I x),
    metric x (toAlmostComplex x u) (toAlmostComplex x v) = -metric x u v

section SmoothStructure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostComplexNordenStructure

/-- The complex dimension `n = dim(M) / 2`. -/
def halfDim : AlmostComplexNordenStructure I M → ℕ := fun _ ↦ Module.finrank ℝ E / 2

variable (S : AlmostComplexNordenStructure I M)

theorem halfDim_def : S.halfDim = Module.finrank ℝ E / 2 := by rfl

/-- On any nonempty almost complex Norden manifold, `dim M = 2 * halfDim`. -/
theorem two_mul_halfDim [Nonempty M] : 2 * S.halfDim = Module.finrank ℝ E := by
  rw [halfDim_def]
  obtain ⟨x⟩ := ‹Nonempty M›
  have heven : Even (Module.finrank ℝ E) :=
    (S.toAlmostComplex.almostComplexStructureAt x).even_finrank_real
  rw [even_iff_two_dvd] at heven
  exact Nat.mul_div_cancel' heven

/-- The smooth endomorphism `J` as a continuous linear map on `T_x M`. -/
def JCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.toAlmostComplex.toEndomorphism x

/-- The linear map `J` on `T_x M`. -/
def J (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.JCLM x).toLinearMap

theorem JCLM_def (x : M) : S.JCLM x = S.toAlmostComplex.toEndomorphism x := by rfl

theorem J_def (x : M) : S.J x = (S.toAlmostComplex.toEndomorphism x).toLinearMap := by rfl

@[simp, grind =] theorem JCLM_apply (x : M) (u : TangentSpace I x) :
    S.JCLM x u = S.toAlmostComplex x u := by rfl

@[simp, grind =] theorem J_apply (x : M) (u : TangentSpace I x) :
    S.J x u = S.toAlmostComplex x u := by rfl

@[grind =] theorem J_apply_J (x : M) (u : TangentSpace I x) :
    S.J x (S.J x u) = -u :=
  S.toAlmostComplex.apply_apply x u

/-- Two almost complex Norden structures with the same `J` and `g` are equal. -/
@[ext] theorem ext {S₁ S₂ : AlmostComplexNordenStructure I M}
    (hJ : ∀ x u, S₁.toAlmostComplex x u = S₂.toAlmostComplex x u)
    (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  refine ⟨SmoothAlmostComplexStructure.toEndomorphism_injective ?_,
    ContMDiffNondegenerateMetric.ext hg⟩
  ext1 x; exact ContinuousLinearMap.ext (hJ x)

theorem isNordenMetric (x : M) :
    IsNordenMetric (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm :=
  ⟨S.metric.symm x, S.metric.nondegenerate x, fun u v ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using S.norden x u v⟩

theorem metric_J_J (x : M) (u v : TangentSpace I x) :
    S.metric x (S.J x u) (S.J x v) = -S.metric x u v := S.norden x u v

theorem metric_J_apply (x : M) (u v : TangentSpace I x) :
    S.metric x (S.J x u) v = S.metric x u (S.J x v) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, J_apply] using
    (S.isNordenMetric x).apply_left u v

theorem metric_J_comm (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.J x v) = S.metric x v (S.J x u) := by
  rw [← S.metric_J_apply, S.metric.apply_comm]

/-- At every point `x : M`, `S.metric` has neutral signature `(halfDim, halfDim)`. -/
theorem signature_metric (x : M) : S.metric.signature x = (S.halfDim, S.halfDim) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, (S.isNordenMetric x).sigPos_eq,
          halfDim_def]; rfl)
    (by rw [ContMDiffNondegenerateMetric.signature_snd, (S.isNordenMetric x).sigNeg_eq,
          halfDim_def]; rfl)

private theorem associatedMetric_bilin_eq (x : M) :
    ((S.metric x).comp (S.JCLM x)).toBilinForm =
      associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm := by
  ext u v
  change S.metric x (S.J x u) v =
    S.metric x u ((S.toAlmostComplex.almostComplexStructureAt x) v)
  rw [S.metric_J_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]; rfl

/-- The **associated (twin) Norden metric** `g̃(u, v) = g(u, J v)`. -/
def associatedMetric : ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨fun x ↦ (S.metric x).comp (S.JCLM x),
      S.metric.contMDiff.clm_bundle_comp S.toAlmostComplex.toEndomorphism.contMDiff⟩
  symm x := by
    change ((S.metric x).comp (S.JCLM x)).toBilinForm.IsSymm
    rw [S.associatedMetric_bilin_eq]; exact (S.isNordenMetric x).isSymm_associatedNordenMetric
  nondegenerate x := by
    change ((S.metric x).comp (S.JCLM x)).toBilinForm.Nondegenerate
    rw [S.associatedMetric_bilin_eq]
    exact (S.isNordenMetric x).nondegenerate_associatedNordenMetric

theorem associatedMetric_def (x : M) : S.associatedMetric x = (S.metric x).comp (S.JCLM x) := by
  rfl

@[simp, grind =] theorem associatedMetric_apply (x : M) (u v : TangentSpace I x) :
    S.associatedMetric x u v = S.metric x u (S.J x v) := by
  rw [S.associatedMetric_def]
  change S.metric x (S.J x u) v = S.metric x u (S.J x v)
  exact S.metric_J_apply x u v

theorem associatedMetric_toBilinForm (x : M) :
    (S.associatedMetric x).toBilinForm =
      associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm := S.associatedMetric_bilin_eq x

theorem associatedMetric_isNordenMetric (x : M) :
    IsNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
      (S.associatedMetric x).toBilinForm := by
  rw [S.associatedMetric_toBilinForm]
  exact (S.isNordenMetric x).isNordenMetric_associatedNordenMetric

/-- Replacing `g` with `g̃` yields a smooth almost complex Norden structure `(M, J, g̃)`. -/
def associatedStructure : AlmostComplexNordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := S.associatedMetric
  norden x u v := by
    simpa only [ContinuousLinearMap.toBilinForm_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
      (S.associatedMetric_isNordenMetric x).apply_J_J u v

/-- At every point `x : M`, the twin metric `g̃` also has signature `(halfDim, halfDim)`. -/
theorem signature_associatedMetric (x : M) :
    S.associatedMetric.signature x = (S.halfDim, S.halfDim) :=
  S.associatedStructure.signature_metric x

theorem contMDiff_J :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.JCLM x)) :=
  S.toAlmostComplex.toEndomorphism.contMDiff

theorem contMDiff_J_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.J x (X x)) := S.toAlmostComplex.contMDiff_apply hX

theorem mdifferentiableAt_J (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.JCLM y)) x :=
  (S.contMDiff_J x).mdifferentiableAt (by simp)

theorem mdifferentiableAt_J_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.J y (Y y)) x :=
  S.toAlmostComplex.mdifferentiableAt_apply hY

/-! ### 3. Levi-Civita Connection and Fundamental `(0, 3)`-Tensor `F` -/

/-- The Levi-Civita connection `∇` of the Norden metric `S.metric`. -/
def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) := S.metric.leviCivitaConnection

theorem cov_def : S.cov = S.metric.leviCivitaConnection := by rfl

theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.metric.isLeviCivitaConnection_leviCivitaConnection

theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.isLeviCivitaConnection.isMetricCompatible

theorem isTorsionFree : S.cov.IsTorsionFree :=
  (isTorsionFree_iff_torsion_eq_zero S.cov).mpr S.isLeviCivitaConnection.torsion

instance instContMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.isLeviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- The covariant derivative `∇J` as a continuous bilinear map at `x : M`. -/
def covDerivJCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.cov.hom S.cov S.toAlmostComplex.toEndomorphism x

/-- The covariant derivative `∇J` at `x : M`, viewed as `u ↦ v ↦ (∇_u J)(v)`. -/
def covDerivJ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.covDerivJCLM x).toLinearMap₁₂

theorem covDerivJCLM_def (x : M) :
    S.covDerivJCLM x = S.cov.hom S.cov S.toAlmostComplex.toEndomorphism x := by rfl

theorem covDerivJ_def (x : M) : S.covDerivJ x = (S.covDerivJCLM x).toLinearMap₁₂ := by rfl

@[simp, grind =] theorem covDerivJCLM_apply (x : M) (u v : TangentSpace I x) :
    S.covDerivJCLM x u v = S.covDerivJ x u v := by rfl

theorem covDerivJ_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivJ x u (Y x) = S.cov (fun y ↦ S.J y (Y y)) x u - S.J x (S.cov Y x u) :=
  S.cov.hom_apply S.cov (S.mdifferentiableAt_J x) hY u

theorem covDerivJ_apply_extend (x : M) (u v : TangentSpace I x) :
    S.covDerivJ x u v =
      S.cov (fun y ↦ S.J y (extend E v y)) x u - S.J x (S.cov (extend E v) x u) :=
  S.cov.hom_apply_eq_extend S.cov (S.mdifferentiableAt_J x) u v

/-- Smoothness of `∇J` as a section of `Hom(TM, End(TM))`. -/
theorem contMDiff_covDerivJCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
        x (S.covDerivJCLM x)) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt (E →L[ℝ] E)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x₀
  let b := Module.finBasis ℝ E
  let s := e.baseSet ∩ e'.baseSet
  have hs : IsOpen s := e.open_baseSet.inter e'.open_baseSet
  have hx₀ : x₀ ∈ s := ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
    mem_baseSet_trivializationAt (E →L[ℝ] E) _ x₀⟩
  have hL (j : Fin (Module.finrank ℝ E)) :
      CMDiff[e.baseSet] ∞ (T% (e.localFrame b j)) := e.contMDiffOn_localFrame_baseSet ∞ b j
  have hcovL (j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z)
          y (S.cov (e.localFrame b j) y)) e.baseSet :=
    S.isLeviCivitaConnection.contMDiffOn le_rfl e.open_baseSet (hL j)
  have hJL (j : Fin (Module.finrank ℝ E)) :
      CMDiff[e.baseSet] ∞ (T% fun y ↦ S.J y (e.localFrame b j y)) :=
    S.contMDiff_J.contMDiffOn.clm_bundle_apply (hL j)
  have hcovJL (j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z)
          y (S.cov (fun z ↦ S.J z (e.localFrame b j z)) y)) e.baseSet :=
    S.isLeviCivitaConnection.contMDiffOn le_rfl e.open_baseSet (hJL j)
  have hfirst (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z)
          y (S.covDerivJCLM y (e.localFrame b i y))) e.baseSet := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e) b contMDiffOn_id
      (fun y hy ↦ ⟨hy, hy⟩) (A := fun y ↦ S.covDerivJCLM y (e.localFrame b i y)) fun j ↦ ?_
    have hdiff : CMDiff[e.baseSet] ∞ (T% fun y ↦
        S.cov (fun z ↦ S.J z (e.localFrame b j z)) y (e.localFrame b i y) -
          S.J y (S.cov (e.localFrame b j) y (e.localFrame b i y))) :=
      ((hcovJL j).clm_bundle_apply (hL i)).sub_section
        (S.contMDiff_J.contMDiffOn.clm_bundle_apply ((hcovL j).clm_bundle_apply (hL i)))
    refine hdiff.congr fun y hy ↦ congrArg (TotalSpace.mk' E y) ?_
    have hLj : MDiffAt (T% (e.localFrame b j)) y :=
      ((hL j y hy).contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
    dsimp only [_root_.id]; rw [S.covDerivJCLM_apply]
    exact S.covDerivJ_apply hLj (e.localFrame b i y)
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (S.covDerivJCLM y)) s :=
    contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b contMDiffOn_id
      (fun y hy ↦ hy) (A := S.covDerivJCLM) fun i ↦ (hfirst i).mono inter_subset_left
  exact (hhom.contMDiffAt (hs.mem_nhds hx₀)).contMDiffWithinAt

/-- Differentiating `J² = -id` along `u`: `(∇_u J)(J v) = -J ((∇_u J) v)`. -/
theorem covDerivJ_apply_J (x : M) (u v : TangentSpace I x) :
    S.covDerivJ x u (S.J x v) = -S.J x (S.covDerivJ x u v) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hJY : MDiffAt (T% fun y ↦ S.J y (Y y)) x := S.mdifferentiableAt_J_apply hY
  have hneg_eq : (-Y) = (fun _ : M ↦ (-1 : ℝ)) • Y := by ext y; simp
  have hcov := S.cov.isCovariantDerivativeOnUniv
  have hcov_neg : S.cov (-Y) x u = -S.cov Y x u := by
    rw [hneg_eq, hcov.leibniz hY (mdifferentiableAt_const (c := (-1 : ℝ))) (Set.mem_univ x)]
    simp [mvfderiv_const]
  have hderiv : S.cov (fun y ↦ S.J y (S.J y (Y y))) x u = -S.cov Y x u := by
    rw [show (fun y ↦ S.J y (S.J y (Y y))) = -Y from funext fun y ↦ S.J_apply_J y (Y y),
      hcov_neg]
  have h1 := S.covDerivJ_apply hJY u
  have h2 := S.covDerivJ_apply hY u
  have hv : Y x = v := extend_apply_self ..
  rw [hv] at h1 h2
  rw [h1, h2, map_sub, S.J_apply_J, hderiv]; abel

/-- The fundamental `(0, 3)`-tensor `F(x, y, z) = g((∇_x J) y, z)`. -/
def tensorF (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (S.covDerivJ x).compr₂ (S.metric x).toBilinForm

theorem tensorF_def (x : M) :
    S.tensorF x = (S.covDerivJ x).compr₂ (S.metric x).toBilinForm := by rfl

theorem tensorF_apply_eq (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.metric x (S.covDerivJ x u v) w := by rfl

theorem tensorF_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u w : TangentSpace I x) :
    S.tensorF x u (Y x) w =
      S.metric x (S.cov (fun y ↦ S.J y (Y y)) x u - S.J x (S.cov Y x u)) w := by
  rw [tensorF_apply_eq, S.covDerivJ_apply hY u]

/-- Symmetry of `F` in its last two arguments: `F(x, y, z) = F(x, z, y)`. -/
theorem tensorF_comm_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.tensorF x u w v := by
  let Y := extend E v; let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hm1 := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_J_apply hY) hZ u
  have hm2 := S.isMetricCompatible.mvfderiv_eq hY (S.mdifferentiableAt_J_apply hZ) u
  rw [show (fun y ↦ S.metric y (S.J y (Y y)) (Z y)) =
      fun y ↦ S.metric y (Y y) (S.J y (Z y)) from funext fun y ↦ S.metric_J_apply y _ _] at hm1
  have heq := hm1.symm.trans hm2
  have hv : Y x = v := extend_apply_self ..; have hw : Z x = w := extend_apply_self ..
  rw [hv, hw] at heq
  rw [← hv, ← hw, S.tensorF_apply hY u (Z x), S.tensorF_apply hZ u (Y x), hv, hw]
  simp only [map_sub, sub_apply]
  have h1 := S.metric_J_apply x (S.cov Y x u) w
  have h2 : S.metric x (S.J x v) (S.cov Z x u) = S.metric x (S.J x (S.cov Z x u)) v := by
    rw [S.metric.apply_comm, S.metric_J_apply x _ v]
  have h3 := S.metric.apply_comm x v (S.cov (fun y ↦ S.J y (Z y)) x u)
  linarith

/-- Anti-symmetry with `J`: `F(x, J y, z) = -F(x, y, J z)`. -/
theorem tensorF_apply_J_left (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.J x v) w = -S.tensorF x u v (S.J x w) := by
  rw [S.tensorF_apply_eq, S.covDerivJ_apply_J, map_neg, neg_apply, S.metric_J_apply,
    ← S.tensorF_apply_eq]

/-- `F(x, y, J z) = -F(x, J y, z)`. -/
theorem tensorF_apply_J_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v (S.J x w) = -S.tensorF x u (S.J x v) w := by
  linarith [S.tensorF_apply_J_left x u v w]

/-- Purity in the last two slots: `F(x, J y, J z) = F(x, y, z)`. -/
theorem tensorF_apply_J_J (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.J x v) (S.J x w) = S.tensorF x u v w := by
  rw [S.tensorF_apply_J_left, S.J_apply_J, map_neg, neg_neg]

/-! ### 4. Basis-Free Lee Forms and Lee Vector -/

private def tensorFSlice (x : M) (z : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The **Lee `1`-form** `θ(z) = tr_g((u, v) ↦ F(u, v, z))`. -/
def leeFormTheta (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun z := (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorFSlice x z)
  map_add' z₁ z₂ := by
    have h : S.tensorFSlice x (z₁ + z₂) = S.tensorFSlice x z₁ + S.tensorFSlice x z₂ := by
      ext u v; exact map_add (S.tensorF x u v) z₁ z₂
    rw [h, LinearMap.BilinForm.metricTrace_add]
  map_smul' c z := by
    have h : S.tensorFSlice x (c • z) = c • S.tensorFSlice x z := by
      ext u v; exact map_smul (S.tensorF x u v) c z
    rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl

theorem leeFormTheta_def (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by rfl

/-- The **associated Lee `1`-form** `θ*(z) = θ(J z)`. -/
def leeFormThetaStar (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.leeFormTheta x ∘ₗ S.J x

theorem leeFormThetaStar_def (x : M) : S.leeFormThetaStar x = S.leeFormTheta x ∘ₗ S.J x := by rfl

@[simp, grind =] theorem leeFormThetaStar_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = S.leeFormTheta x (S.J x z) := by rfl

/-- **Endomorphism-trace formula for `θ`**: `θ(z) = tr(u ↦ (∇_u J) z)`. -/
theorem leeFormTheta_eq_trace (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = LinearMap.trace ℝ (TangentSpace I x) ((S.covDerivJ x).flip z) := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.covDerivJ x).flip z
  have hop :
      (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x) (S.tensorFSlice x z) = L := by
    symm
    rw [LinearMap.BilinForm.eq_metricOp_iff (S.metric.nondegenerate x)]
    intro u v
    change S.metric x (S.covDerivJ x u z) v = S.tensorF x u v z
    rw [← S.tensorF_apply_eq, S.tensorF_comm_right]
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorFSlice x z) = _
  rw [LinearMap.BilinForm.metricTrace_def, hop]

/-- Pseudo-orthonormal basis formula for `θ`: `θ(z) = ∑ i, ε i * F(b i, b i, z)`. -/
theorem leeFormTheta_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    S.leeFormTheta x z = ∑ i, ε i * S.tensorF x (b i) (b i) z := by
  rw [S.leeFormTheta_def]
  exact LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.tensorFSlice x z) b ε hε hb

/-- Pseudo-orthonormal basis formula for `θ*`: `θ*(z) = ∑ i, ε i * F(b i, b i, J z)`. -/
theorem leeFormThetaStar_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = ∑ i, ε i * S.tensorF x (b i) (b i) (S.J x z) :=
  S.leeFormTheta_eq_sum_pseudoOrthonormal x b ε hε hb (S.J x z)

/-- Continuous-linear-map view of `θ` at `x : M`. -/
def leeFormThetaCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (S.leeFormTheta x).toContinuousLinearMap

/-- Continuous-linear-map view of `θ*` at `x : M`. -/
def leeFormThetaStarCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (S.leeFormThetaCLM x).comp (S.JCLM x)

@[simp, grind =] theorem leeFormThetaCLM_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaCLM x z = S.leeFormTheta x z := by rfl

@[simp, grind =] theorem leeFormThetaStarCLM_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStarCLM x z = S.leeFormThetaStar x z := by rfl

/-- Smoothness of the Lee `1`-form `θ` as a section of the cotangent bundle. -/
theorem contMDiff_leeFormThetaCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.leeFormThetaCLM x)) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt ℝ (Trivial M ℝ) x₀
  let b := Module.finBasis ℝ E
  let s := e.baseSet ∩ e'.baseSet
  have hs : IsOpen s := e.open_baseSet.inter e'.open_baseSet
  have hx₀ : x₀ ∈ s := ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
    mem_baseSet_trivializationAt ℝ (Trivial M ℝ) x₀⟩
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (S.leeFormThetaCLM y)) s := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b contMDiffOn_id
      (fun y hy ↦ hy) (A := S.leeFormThetaCLM) fun j ↦ ?_
    have hL (k : Fin (Module.finrank ℝ E)) :
        CMDiff[e.baseSet] ∞ (T% (e.localFrame b k)) := e.contMDiffOn_localFrame_baseSet ∞ b k
    have hterm (i : Fin (Module.finrank ℝ E)) :
        ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦
          e.localFrameCoeff I b i y (S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y)))
          e.baseSet := by
      have hsec : CMDiff[e.baseSet] ∞ (T% fun y ↦
          S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y)) :=
        ((S.contMDiff_covDerivJCLM.contMDiffOn.clm_bundle_apply (hL i)).clm_bundle_apply (hL j))
      have hcoord : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y ↦
          (e ⟨y, S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y)⟩).2) e.baseSet :=
        ((e.contMDiffOn_iff (fun y hy ↦ e.mem_source.mpr hy)).1 hsec).2
      have hlin := (b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn hcoord
      refine hlin.congr fun y hy ↦ ?_
      rw [Function.comp_apply, e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hy
        (fun z ↦ S.covDerivJCLM z (e.localFrame b i z) (e.localFrame b j z)) i]
      set w := S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y)
      have hw : w = ∑ k, b.coord k (e ⟨y, w⟩).2 • e.basisAt b hy k := by
        have hlin_eq : e.linearEquivAt ℝ y hy w = (e ⟨y, w⟩).2 :=
          e.linearEquivAt_apply (R := ℝ) y hy w
        have hsymm : (e.linearEquivAt ℝ y hy).symm (e ⟨y, w⟩).2 = w := by
          rw [← hlin_eq, LinearEquiv.symm_apply_apply]
        conv_lhs => rw [← hsymm, ← b.sum_repr (e ⟨y, w⟩).2]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul]; rfl
      conv_lhs => rw [hw]
      simp [map_sum, map_smul, (e.basisAt b hy).repr_self, smul_eq_mul]
    have hsum : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ ∑ i, e.localFrameCoeff I b i y
          (S.covDerivJCLM y (e.localFrame b i y) (e.localFrame b j y))) e.baseSet :=
      contMDiffOn_finsetSum fun i _ ↦ hterm i
    have hcongr : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ S.leeFormThetaCLM y (e.localFrame b j y)) s := by
      refine (hsum.mono inter_subset_left).congr fun y hy ↦ ?_
      rw [S.leeFormThetaCLM_apply, S.leeFormTheta_eq_trace,
        trace_eq_sum_localFrameCoeff I b hy.1 ((S.covDerivJ y).flip (e.localFrame b j y))]
      rfl
    intro y hy; rw [contMDiffWithinAt_totalSpace_iff]
    exact ⟨contMDiffWithinAt_id, hcongr y hy⟩
  exact (hhom.contMDiffAt (hs.mem_nhds hx₀)).contMDiffWithinAt

/-- Smoothness of the associated Lee `1`-form `θ*` as a section of the cotangent bundle. -/
theorem contMDiff_leeFormThetaStarCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.leeFormThetaStarCLM x)) :=
  S.contMDiff_leeFormThetaCLM.clm_bundle_comp S.contMDiff_J

/-- The smooth differential `1`-form `θ`. -/
def leeFormThetaForm : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨S.leeFormThetaCLM, S.contMDiff_leeFormThetaCLM⟩

/-- The smooth differential `1`-form `θ*`. -/
def leeFormThetaStarForm : SmoothForm I M ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨S.leeFormThetaStarCLM, S.contMDiff_leeFormThetaStarCLM⟩

@[simp, grind =] theorem leeFormThetaForm_apply (x : M) (v : Fin 1 → TangentSpace I x) :
    S.leeFormThetaForm.1 x v = S.leeFormTheta x (v 0) :=
  SmoothForm.degreeOneEquiv_symm_apply_apply ⟨S.leeFormThetaCLM, S.contMDiff_leeFormThetaCLM⟩ x v

@[simp, grind =] theorem leeFormThetaStarForm_apply (x : M) (v : Fin 1 → TangentSpace I x) :
    S.leeFormThetaStarForm.1 x v = S.leeFormThetaStar x (v 0) :=
  SmoothForm.degreeOneEquiv_symm_apply_apply
    ⟨S.leeFormThetaStarCLM, S.contMDiff_leeFormThetaStarCLM⟩ x v

/-- The **Lee vector field** `Ω` metrically dual to `θ`, characterized by `g(z, Ω) = θ(z)`. -/
def leeVector (x : M) : TangentSpace I x :=
  S.metric.sharp x (S.leeFormThetaCLM x)

theorem leeVector_def (x : M) : S.leeVector x = S.metric.sharp x (S.leeFormThetaCLM x) := by rfl

@[simp, grind =] theorem metric_leeVector_apply (x : M) (z : TangentSpace I x) :
    S.metric x (S.leeVector x) z = S.leeFormTheta x z := by
  rw [leeVector_def, S.metric.apply_sharp_apply]; rfl

@[simp, grind =] theorem metric_apply_leeVector (x : M) (z : TangentSpace I x) :
    S.metric x z (S.leeVector x) = S.leeFormTheta x z := by
  rw [S.metric.apply_comm, S.metric_leeVector_apply]

theorem contMDiff_leeVector : CMDiff ∞ (T% S.leeVector) :=
  S.metric.contMDiff_sharp le_rfl S.contMDiff_leeFormThetaCLM

/-! ### 5. Covariant Derivative of `1`-Forms and Ganchev–Borisov Classes -/

end AlmostComplexNordenStructure

section CovDerivOneForm

private def covDerivFormAux (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) (u : TangentSpace I x)
    (Y : Π y : M, TangentSpace I y) : ℝ :=
  mvfderiv I (fun y ↦ SmoothForm.degreeOneEquiv φ y (Y y)) x u -
    SmoothForm.degreeOneEquiv φ x (cov Y x u)

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_smoothOneForm_apply (φ : SmoothForm I M ℝ 1)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ SmoothForm.degreeOneEquiv φ y (Y y)) x := by
  have hα : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv φ y)) x :=
    ((SmoothForm.degreeOneEquiv φ).contMDiff x).mdifferentiableAt (by simp)
  have hclm := hα.clm_bundle_apply hY
  rw [mdifferentiableAt_totalSpace] at hclm
  simpa using hclm.2

omit [FiniteDimensional ℝ E] in
private theorem tensorialAt_covDerivFormAux
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) (u : TangentSpace I x) :
    TensorialAt I E (covDerivFormAux cov φ x u) x where
  add {Y Y'} hY hY' := by
    have hsum : (fun y ↦ SmoothForm.degreeOneEquiv φ y ((Y + Y') y)) =
        fun y ↦ SmoothForm.degreeOneEquiv φ y (Y y) + SmoothForm.degreeOneEquiv φ y (Y' y) := by
      funext y; exact map_add (SmoothForm.degreeOneEquiv φ y) (Y y) (Y' y)
    simp only [covDerivFormAux, hsum,
      mvfderiv_fun_add (mdifferentiableAt_smoothOneForm_apply φ hY)
        (mdifferentiableAt_smoothOneForm_apply φ hY'),
      cov.isCovariantDerivativeOnUniv.add hY hY' (Set.mem_univ x), add_apply, map_add]
    ring
  smul {f Y} hf hY := by
    have hsmul : (fun y ↦ SmoothForm.degreeOneEquiv φ y ((f • Y) y)) =
        fun y ↦ f y * SmoothForm.degreeOneEquiv φ y (Y y) := by
      funext y; exact map_smul (SmoothForm.degreeOneEquiv φ y) (f y) (Y y)
    simp only [covDerivFormAux, hsmul,
      mvfderiv_fun_mul hf (mdifferentiableAt_smoothOneForm_apply φ hY),
      cov.isCovariantDerivativeOnUniv.leibniz hY hf (Set.mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    ring

private def covDerivFormAt (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) (u : TangentSpace I x) :
    TangentSpace I x →L[ℝ] ℝ :=
  TensorialAt.mkHom (covDerivFormAux cov φ x u) x (tensorialAt_covDerivFormAux cov φ x u)

/-- The covariant derivative `(∇_u φ)(v)` of a smooth `1`-form `φ` with respect to a covariant
derivative `cov` on `TM`, taking the differentiation direction `u` first and vector `v` second. -/
def covDerivForm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := covDerivFormAt cov φ x
    map_add' := fun u₁ u₂ ↦ by
      ext v
      simp only [covDerivFormAt, TensorialAt.mkHom_apply_eq_extend, covDerivFormAux,
        add_apply, map_add]
      ring
    map_smul' := fun c u ↦ by
      ext v
      simp only [covDerivFormAt, TensorialAt.mkHom_apply_eq_extend, covDerivFormAux,
        smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
      ring
  }

theorem covDerivForm_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    covDerivForm cov φ x u (Y x) =
      mvfderiv I (fun y ↦ SmoothForm.degreeOneEquiv φ y (Y y)) x u -
        SmoothForm.degreeOneEquiv φ x (cov Y x u) :=
  TensorialAt.mkHom_apply (tensorialAt_covDerivFormAux cov φ x u) hY

theorem covDerivForm_apply_extend (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    covDerivForm cov φ x u v =
      mvfderiv I (fun y ↦ SmoothForm.degreeOneEquiv φ y (extend E v y)) x u -
        SmoothForm.degreeOneEquiv φ x (cov (extend E v) x u) := by
  simpa using covDerivForm_apply cov φ (mdifferentiableAt_extend I E v) u

/-- For any torsion-free connection `∇`, the exterior derivative of a smooth `1`-form `φ` is the
skew-symmetrization of `∇φ`: `dφ(u, v) = (∇_u φ)(v) - (∇_v φ)(u)`. -/
theorem mextDeriv_one_apply_eq_covDerivForm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.IsTorsionFree)
    (φ : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    mextDeriv φ.1 x ![u, v] = covDerivForm cov φ x u v - covDerivForm cov φ x v u := by
  let U := extend E u; let V := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hu : U x = u := extend_apply_self ..; have hv : V x = v := extend_apply_self ..
  have hd := SmoothForm.mextDeriv_apply_one (φ := φ) hU hV
  rw [hu, hv] at hd
  have htor := (isTorsionFree_iff cov).mp ht hU hV
  rw [hu, hv] at htor
  have hfun (W : Π y : M, TangentSpace I y) :
      (fun y ↦ φ.1 y ![W y]) = fun y ↦ SmoothForm.degreeOneEquiv φ y (W y) :=
    funext fun y ↦ (SmoothForm.degreeOneEquiv_apply_apply_vec φ y (W y)).symm
  have hφ : φ.1 x ![mlieBracket I U V x] =
      SmoothForm.degreeOneEquiv φ x (cov V x u) - SmoothForm.degreeOneEquiv φ x (cov U x v) := by
    rw [← htor, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub]
  rw [hd, hφ, hfun U, hfun V, covDerivForm_apply_extend, covDerivForm_apply_extend]; ring

/-- A smooth `1`-form `φ` is closed (`dφ = 0`) if and only if its covariant derivative with respect
to any torsion-free connection `∇` is symmetric: `(∇_u φ)(v) = (∇_v φ)(u)`. -/
theorem isClosed_smoothOneForm_iff_covDerivForm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.IsTorsionFree)
    (φ : SmoothForm I M ℝ 1) :
    φ.IsClosed ↔ ∀ (x : M) (u v : TangentSpace I x),
      covDerivForm cov φ x u v = covDerivForm cov φ x v u := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  refine ⟨fun h x u v ↦ ?_, fun h x ↦ ?_⟩
  · have hm : mextDeriv φ.1 x ![u, v] = 0 := by simp [h x]
    rw [mextDeriv_one_apply_eq_covDerivForm ht φ x u v] at hm; linarith
  · ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    change (mextDeriv φ.1 x w : ℝ) = 0
    rw [hw, mextDeriv_one_apply_eq_covDerivForm ht φ x (w 0) (w 1), h x (w 0) (w 1), sub_self]

end CovDerivOneForm

namespace AlmostComplexNordenStructure
variable (S : AlmostComplexNordenStructure I M)

/-- Covariant derivative `∇θ` of the Lee `1`-form `θ`. -/
def covDerivTheta (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  covDerivForm S.cov S.leeFormThetaForm x

/-- Covariant derivative `∇θ*` of the associated Lee `1`-form `θ*`. -/
def covDerivThetaStar (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  covDerivForm S.cov S.leeFormThetaStarForm x

theorem covDerivTheta_def (x : M) : S.covDerivTheta x = covDerivForm S.cov S.leeFormThetaForm x :=
  by rfl

theorem covDerivThetaStar_def (x : M) :
    S.covDerivThetaStar x = covDerivForm S.cov S.leeFormThetaStarForm x := by rfl

private lemma degreeOneEquiv_leeFormTheta (x : M) (v : TangentSpace I x) :
    SmoothForm.degreeOneEquiv S.leeFormThetaForm x v = S.leeFormTheta x v := by
  change (SmoothForm.degreeOneEquiv (SmoothForm.degreeOneEquiv.symm
    ⟨S.leeFormThetaCLM, S.contMDiff_leeFormThetaCLM⟩) x) v = _
  rw [SmoothForm.degreeOneEquiv.apply_symm_apply]; rfl

private lemma degreeOneEquiv_leeFormThetaStar (x : M) (v : TangentSpace I x) :
    SmoothForm.degreeOneEquiv S.leeFormThetaStarForm x v = S.leeFormTheta x (S.J x v) := by
  change (SmoothForm.degreeOneEquiv (SmoothForm.degreeOneEquiv.symm
    ⟨S.leeFormThetaStarCLM, S.contMDiff_leeFormThetaStarCLM⟩) x) v = _
  rw [SmoothForm.degreeOneEquiv.apply_symm_apply]; rfl

theorem covDerivTheta_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivTheta x u (Y x) =
      mvfderiv I (fun y ↦ S.leeFormTheta y (Y y)) x u - S.leeFormTheta x (S.cov Y x u) := by
  rw [covDerivTheta_def, covDerivForm_apply S.cov S.leeFormThetaForm hY u,
    show (fun y ↦ SmoothForm.degreeOneEquiv S.leeFormThetaForm y (Y y)) =
      fun y ↦ S.leeFormTheta y (Y y) from funext fun y ↦ S.degreeOneEquiv_leeFormTheta y (Y y),
    S.degreeOneEquiv_leeFormTheta]

theorem covDerivThetaStar_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivThetaStar x u (Y x) =
      mvfderiv I (fun y ↦ S.leeFormTheta y (S.J y (Y y))) x u -
        S.leeFormTheta x (S.J x (S.cov Y x u)) := by
  rw [covDerivThetaStar_def, covDerivForm_apply S.cov S.leeFormThetaStarForm hY u,
    show (fun y ↦ SmoothForm.degreeOneEquiv S.leeFormThetaStarForm y (Y y)) =
      fun y ↦ S.leeFormTheta y (S.J y (Y y)) from
        funext fun y ↦ S.degreeOneEquiv_leeFormThetaStar y (Y y),
    S.degreeOneEquiv_leeFormThetaStar]

/-- Unconditional identity relating `∇θ*` and `∇θ`:
`(∇_x θ*)(y) = (∇_x θ)(J y) + F(x, y, Ω)`. -/
theorem covDerivThetaStar_eq (x : M) (u v : TangentSpace I x) :
    S.covDerivThetaStar x u v =
      S.covDerivTheta x u (S.J x v) + S.tensorF x u v (S.leeVector x) := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hJY : MDiffAt (T% fun y ↦ S.J y (Y y)) x := S.mdifferentiableAt_J_apply hY
  have h1 := S.covDerivThetaStar_apply hY u
  have h2 := S.covDerivTheta_apply hJY u
  have hF := S.tensorF_apply hY u (S.leeVector x)
  have hv : Y x = v := extend_apply_self ..
  rw [hv] at h1 h2 hF
  rw [h1, h2, hF, S.metric_apply_leeVector, map_sub]; ring

/-- Class `𝒲₀` (**Kähler Norden**): `F = 0` everywhere (`∇J = 0`). -/
def IsKahlerNorden : Prop := ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0

/-- Class `𝒲₁`:
`2n F(x, y, z) = g(x, y) θ(z) + g(x, J y) θ(J z) + g(x, z) θ(y) + g(x, J z) θ(J y)`. -/
def IsW1 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    (2 * (S.halfDim : ℝ)) * S.tensorF x u v w =
      S.metric x u v * S.leeFormTheta x w + S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
        S.metric x u w * S.leeFormTheta x v + S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v)

/-- Class `𝒲₂` (**special complex Norden**): `F(x, y, J z) + F(y, z, J x) + F(z, x, J y) = 0` and
`θ = 0`. -/
def IsW2 : Prop :=
  (∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v) = 0) ∧
    (∀ (x : M) (z : TangentSpace I x), S.leeFormTheta x z = 0)

/-- Class `𝒲₃` (**quasi-Kähler Norden**): `F(x, y, z) + F(y, z, x) + F(z, x, y) = 0`. -/
def IsW3 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0

/-- Class `𝒲₁⁰` (**conformal Kähler Norden**): `(M, J, g) ∈ 𝒲₁` with closed Lee forms
`dθ = 0` and `dθ* = 0`. -/
def IsConformalKahlerNorden : Prop :=
  S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed

theorem isKahlerNorden_def :
    S.IsKahlerNorden = ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := by rfl

@[simp, grind =] theorem isKahlerNorden_iff :
    S.IsKahlerNorden ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := Iff.rfl

theorem isW1_def : S.IsW1 = ∀ (x : M) (u v w : TangentSpace I x),
    (2 * (S.halfDim : ℝ)) * S.tensorF x u v w =
      S.metric x u v * S.leeFormTheta x w + S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
        S.metric x u w * S.leeFormTheta x v + S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v) :=
  by rfl

@[simp, grind =] theorem isW1_iff : S.IsW1 ↔ ∀ (x : M) (u v w : TangentSpace I x),
    (2 * (S.halfDim : ℝ)) * S.tensorF x u v w =
      S.metric x u v * S.leeFormTheta x w + S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
        S.metric x u w * S.leeFormTheta x v + S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v) :=
  Iff.rfl

theorem isW2_def : S.IsW2 = ((∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v) = 0) ∧
    (∀ (x : M) (z : TangentSpace I x), S.leeFormTheta x z = 0)) := by rfl

@[simp, grind =] theorem isW2_iff : S.IsW2 ↔ (∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v) = 0) ∧
    (∀ (x : M) (z : TangentSpace I x), S.leeFormTheta x z = 0) := Iff.rfl

theorem isW3_def : S.IsW3 = ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0 := by rfl

@[simp, grind =] theorem isW3_iff : S.IsW3 ↔ ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0 := Iff.rfl

theorem isConformalKahlerNorden_def :
    S.IsConformalKahlerNorden =
      (S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed) := by rfl

@[simp, grind =] theorem isConformalKahlerNorden_iff :
    S.IsConformalKahlerNorden ↔
      S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed := Iff.rfl

theorem isKahlerNorden_iff_covDerivJ_eq_zero :
    S.IsKahlerNorden ↔ ∀ (x : M) (u v : TangentSpace I x), S.covDerivJ x u v = 0 :=
  ⟨fun h x u v ↦ (S.metric.nondegenerate x).1 _ fun w ↦ h x u v w,
   fun h x u v w ↦ by rw [tensorF_apply_eq, h x u v, map_zero, zero_apply]⟩

theorem IsKahlerNorden.leeFormTheta_eq_zero {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) (x : M) : S.leeFormTheta x = 0 := by
  ext z
  have h0 : S.tensorFSlice x z = 0 := by ext u v; exact h x u v z
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.tensorFSlice x z) = 0
  rw [h0, LinearMap.BilinForm.metricTrace_zero]

theorem IsKahlerNorden.leeFormThetaStar_eq_zero {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) (x : M) : S.leeFormThetaStar x = 0 := by
  ext z; simp [leeFormThetaStar_apply, h.leeFormTheta_eq_zero x]

theorem IsKahlerNorden.isW1 {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsW1 := fun x u v w ↦ by simp [h x u v w, h.leeFormTheta_eq_zero x]

theorem IsKahlerNorden.isW2 {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsW2 :=
  ⟨fun x u v w ↦ by simp [h x], fun x z ↦ by simp [h.leeFormTheta_eq_zero x]⟩

theorem IsKahlerNorden.isW3 {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsW3 := fun x u v w ↦ by simp [h x]

theorem IsKahlerNorden.isConformalKahlerNorden {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsConformalKahlerNorden := by
  refine ⟨h.isW1, ?_, ?_⟩
  · rw [isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree]; intro x u v
    have h0 (w : Π y : M, TangentSpace I y) :
        (fun y ↦ SmoothForm.degreeOneEquiv S.leeFormThetaForm y (w y)) = 0 :=
      funext fun y ↦ by simp [leeFormThetaForm, h.leeFormTheta_eq_zero y]
    rw [covDerivForm_apply_extend, covDerivForm_apply_extend, h0, h0]
    simp [leeFormThetaForm, h.leeFormTheta_eq_zero x]
  · rw [isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree]; intro x u v
    have h0 (w : Π y : M, TangentSpace I y) :
        (fun y ↦ SmoothForm.degreeOneEquiv S.leeFormThetaStarForm y (w y)) = 0 :=
      funext fun y ↦ by simp [leeFormThetaStarForm, h.leeFormThetaStar_eq_zero y]
    rw [covDerivForm_apply_extend, covDerivForm_apply_extend, h0, h0]
    simp [leeFormThetaStarForm, h.leeFormThetaStar_eq_zero x]

theorem IsConformalKahlerNorden.isW1 {S : AlmostComplexNordenStructure I M}
    (h : S.IsConformalKahlerNorden) : S.IsW1 := h.1

theorem IsConformalKahlerNorden.isClosed_theta {S : AlmostComplexNordenStructure I M}
    (h : S.IsConformalKahlerNorden) : S.leeFormThetaForm.IsClosed := h.2.1

theorem IsConformalKahlerNorden.isClosed_thetaStar {S : AlmostComplexNordenStructure I M}
    (h : S.IsConformalKahlerNorden) : S.leeFormThetaStarForm.IsClosed := h.2.2

/-- Expressing the Nijenhuis tensor `N_J` via `∇J` using torsion-freeness of `∇`. -/
theorem nijenhuis_eq_via_covDerivJ (x : M) (u v : TangentSpace I x) :
    S.toAlmostComplex.nijenhuis x u v =
      S.covDerivJ x (S.J x u) v - S.covDerivJ x (S.J x v) u -
        S.J x (S.covDerivJ x u v) + S.J x (S.covDerivJ x v u) := by
  let X := extend E u; let Y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hJX : MDiffAt (T% fun y ↦ S.J y (X y)) x := S.mdifferentiableAt_J_apply hX
  have hJY : MDiffAt (T% fun y ↦ S.J y (Y y)) x := S.mdifferentiableAt_J_apply hY
  have hx : X x = u := extend_apply_self ..; have hy : Y x = v := extend_apply_self ..
  have hN := S.toAlmostComplex.nijenhuis_apply hX hY
  rw [hx, hy] at hN
  have hb1 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hJX hJY).symm
  have hb2 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hX hY).symm
  have hb3 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hJX hY).symm
  have hb4 := ((isTorsionFree_iff S.cov).mp S.isTorsionFree hX hJY).symm
  have hJ1 := S.covDerivJ_apply hY (S.J x u)
  have hJ2 := S.covDerivJ_apply hX (S.J x v)
  have hJ3 := S.covDerivJ_apply hY u
  have hJ4 := S.covDerivJ_apply hX v
  rw [hx] at hb1 hb2 hb3 hb4 hJ2 hJ4
  rw [hy] at hb1 hb2 hb3 hb4 hJ1 hJ3
  change S.toAlmostComplex.nijenhuis x u v =
      mlieBracket I (fun y ↦ S.J y (X y)) (fun y ↦ S.J y (Y y)) x - mlieBracket I X Y x -
        S.J x (mlieBracket I (fun y ↦ S.J y (X y)) Y x) -
        S.J x (mlieBracket I X (fun y ↦ S.J y (Y y)) x) at hN
  rw [hN, hb1, hb2, hb3, hb4, hJ1, hJ2, hJ3, hJ4]
  simp only [map_sub, S.J_apply_J]; abel

/-- Pairing `g(N(x, y), z)` in terms of `F`. -/
theorem metric_nijenhuis_apply (x : M) (u v w : TangentSpace I x) :
    S.metric x (S.toAlmostComplex.nijenhuis x u v) w =
      S.tensorF x (S.J x u) v w - S.tensorF x (S.J x v) u w -
        S.tensorF x u v (S.J x w) + S.tensorF x v u (S.J x w) := by
  rw [S.nijenhuis_eq_via_covDerivJ]
  simp only [map_add, map_sub, add_apply, sub_apply, S.metric_J_apply]; rfl

private def assocC (x : M) (u v w : TangentSpace I x) : ℝ :=
  S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v)

private theorem metric_nijenhuis_cycle_eq (x : M) (u v w : TangentSpace I x) :
    S.metric x (S.toAlmostComplex.nijenhuis x u v) w +
      S.metric x (S.toAlmostComplex.nijenhuis x v w) u +
      S.metric x (S.toAlmostComplex.nijenhuis x w u) v = -2 * S.assocC x u v w := by
  rw [S.metric_nijenhuis_apply x u v w, S.metric_nijenhuis_apply x v w u,
    S.metric_nijenhuis_apply x w u v]
  have hs1 := S.tensorF_comm_right x (S.J x u) v w
  have hs2 := S.tensorF_comm_right x (S.J x v) w u
  have hs3 := S.tensorF_comm_right x (S.J x w) u v
  have hyx : S.tensorF x v u (S.J x w) = -S.tensorF x v w (S.J x u) := by
    rw [S.tensorF_apply_J_right, S.tensorF_comm_right]
  have hzy : S.tensorF x w v (S.J x u) = -S.tensorF x w u (S.J x v) := by
    rw [S.tensorF_apply_J_right, S.tensorF_comm_right]
  have hxz : S.tensorF x u w (S.J x v) = -S.tensorF x u v (S.J x w) := by
    rw [S.tensorF_apply_J_right, S.tensorF_comm_right]
  simp only [assocC]; linarith

private theorem metric_nijenhuis_eq_assocC (x : M) (u v w : TangentSpace I x) :
    S.metric x (S.toAlmostComplex.nijenhuis x u v) w =
      S.assocC x (S.J x u) (S.J x v) w - S.assocC x u v w := by
  rw [S.metric_nijenhuis_apply x u v w]
  have ha : S.tensorF x (S.J x u) (S.J x v) (S.J x w) = S.tensorF x (S.J x u) v w :=
    S.tensorF_apply_J_J x (S.J x u) v w
  have hb : S.tensorF x (S.J x v) w (S.J x (S.J x u)) = -S.tensorF x (S.J x v) u w := by
    rw [S.J_apply_J, map_neg, S.tensorF_comm_right x (S.J x v) w u]
  have hc : S.tensorF x w (S.J x u) (S.J x (S.J x v)) = S.tensorF x w u (S.J x v) := by
    rw [S.J_apply_J, map_neg, S.tensorF_apply_J_left, neg_neg]
  have hd : S.tensorF x v u (S.J x w) = -S.tensorF x v w (S.J x u) := by
    rw [S.tensorF_apply_J_right, S.tensorF_comm_right]
  simp only [assocC, ha, hb, hc, hd]; ring

/-- Characterization of `𝒲₂`: a Norden manifold lies in `𝒲₂` iff its Nijenhuis tensor and Lee
`1`-form both vanish. -/
theorem isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero :
    S.IsW2 ↔ S.toAlmostComplex.nijenhuis = 0 ∧ ∀ (x : M), S.leeFormTheta x = 0 := by
  refine ⟨fun ⟨hC, hθ⟩ ↦ ⟨?_, fun x ↦ LinearMap.ext (hθ x)⟩, fun ⟨hN, hθ⟩ ↦ ⟨?_, fun x z ↦ by
      rw [hθ x, LinearMap.zero_apply]⟩⟩
  · ext x u v; apply (S.metric.nondegenerate x).1; intro w
    change (S.metric x) (S.toAlmostComplex.nijenhuis x u v) w = 0
    rw [S.metric_nijenhuis_eq_assocC x u v w]
    rw [assocC, assocC, hC x (S.J x u) (S.J x v) w, hC x u v w, sub_self]
  · intro x u v w
    have h1 : S.metric x (S.toAlmostComplex.nijenhuis x u v) w = 0 := by simp [hN]
    have h2 : S.metric x (S.toAlmostComplex.nijenhuis x v w) u = 0 := by simp [hN]
    have h3 : S.metric x (S.toAlmostComplex.nijenhuis x w u) v = 0 := by simp [hN]
    have hc := S.metric_nijenhuis_cycle_eq x u v w
    rw [h1, h2, h3] at hc; simp only [assocC] at hc; linarith

/-- Every `𝒲₁`-manifold has vanishing Nijenhuis tensor (hence `J` is integrable). -/
theorem IsW1.nijenhuis_eq_zero {S : AlmostComplexNordenStructure I M} (h : S.IsW1) :
    S.toAlmostComplex.nijenhuis = 0 := by
  ext x u v
  by_cases hn : S.halfDim = 0
  · have : Nonempty M := ⟨x⟩
    have hmul := S.two_mul_halfDim
    have hfr : Module.finrank ℝ E = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp hfr
    exact Subsingleton.elim (α := E) _ _
  · have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
    have hC : ∀ a b c : TangentSpace I x, S.assocC x a b c = 0 := by
      intro a b c; apply mul_left_cancel₀ hn0; rw [mul_zero]; simp only [assocC, mul_add]
      rw [h x a b (S.J x c), h x b c (S.J x a), h x c a (S.J x b)]
      simp only [S.J_apply_J, map_neg, mul_neg]
      rw [S.metric.apply_comm x b a, S.metric.apply_comm x c a, S.metric.apply_comm x c b,
        S.metric_J_comm x b a, S.metric_J_comm x c b, S.metric_J_comm x a c]; ring
    apply (S.metric.nondegenerate x).1; intro w
    change (S.metric x) (S.toAlmostComplex.nijenhuis x u v) w = 0
    rw [S.metric_nijenhuis_eq_assocC x u v w, hC, hC, sub_self]

/-- On any `𝒲₁`-manifold, `F(x, y, Ω) = F(y, x, Ω)`. -/
theorem IsW1.tensorF_symm_leeVector {S : AlmostComplexNordenStructure I M} (h : S.IsW1) (x : M)
    (u v : TangentSpace I x) :
    S.tensorF x u v (S.leeVector x) = S.tensorF x v u (S.leeVector x) := by
  by_cases hn : S.halfDim = 0
  · have : Nonempty M := ⟨x⟩
    have hmul := S.two_mul_halfDim
    have hfr : Module.finrank ℝ E = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp hfr
    rw [Subsingleton.elim (α := E) u v]
  · have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn0
    rw [h x u v (S.leeVector x), h x v u (S.leeVector x), S.metric.apply_comm x v u,
      S.metric_J_comm x v u, S.metric_apply_leeVector x u, S.metric_apply_leeVector x v,
      ← S.metric_J_apply x u (S.leeVector x), S.metric_apply_leeVector x (S.J x u),
      ← S.metric_J_apply x v (S.leeVector x), S.metric_apply_leeVector x (S.J x v)]; ring

/-- **Conformal Kähler characterization**: a Norden manifold belongs to `𝒲₁⁰` iff it lies in
`𝒲₁` and both `(∇_x θ)(y)` and `(∇_x θ)(J y)` are symmetric in `(x, y)`. -/
theorem isConformalKahlerNorden_iff_covDeriv :
    S.IsConformalKahlerNorden ↔
      S.IsW1 ∧
        (∀ (x : M) (u v : TangentSpace I x), S.covDerivTheta x u v = S.covDerivTheta x v u) ∧
        (∀ (x : M) (u v : TangentSpace I x),
          S.covDerivTheta x u (S.J x v) = S.covDerivTheta x v (S.J x u)) := by
  rw [isConformalKahlerNorden_iff,
    isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree S.leeFormThetaForm,
    isClosed_smoothOneForm_iff_covDerivForm S.isTorsionFree S.leeFormThetaStarForm]
  refine ⟨fun ⟨hW1, h1, h2⟩ ↦ ⟨hW1, h1, fun x u v ↦ ?_⟩,
    fun ⟨hW1, h1, h2⟩ ↦ ⟨hW1, h1, fun x u v ↦ ?_⟩⟩
  · have heq := h2 x u v
    change S.covDerivThetaStar x u v = S.covDerivThetaStar x v u at heq
    rw [S.covDerivThetaStar_eq x u v, S.covDerivThetaStar_eq x v u,
      hW1.tensorF_symm_leeVector x u v] at heq
    exact add_right_cancel heq
  · change S.covDerivThetaStar x u v = S.covDerivThetaStar x v u
    rw [S.covDerivThetaStar_eq x u v, S.covDerivThetaStar_eq x v u, h2 x u v,
      hW1.tensorF_symm_leeVector x u v]

end AlmostComplexNordenStructure
end SmoothStructure

/-! ### 6. Left-Invariant Almost Complex and Norden Structures on Lie Groups -/

section LeftInvariant
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

private def leftTransEquiv (x : G) : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I x :=
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  { toFun := fun a ↦ mulInvariantVectorField a x, invFun := mfderiv I I (x⁻¹ * ·) x
    left_inv := fun a ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField a x
    right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
    map_add' := fun a a' ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
    map_smul' := fun r a ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

private def leftTransCLM (J₀ : AlmostComplexStructure (GroupLieAlgebra I G)) (x : G) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  ((leftTransEquiv (I := I) x).toLinearMap.comp
    (J₀.toLinearMap.comp (leftTransEquiv (I := I) x).symm.toLinearMap)).toContinuousLinearMap

omit [FiniteDimensional ℝ E] [T2Space G] in
private theorem contMDiff_finset_sum_section {ι : Type*} (s : Finset ι)
    (F : ι → Π x : G, TangentSpace I x) (hF : ∀ i ∈ s, CMDiff ∞ (T% (F i))) :
    CMDiff ∞ (T% fun x : G ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : CMDiff ∞ (T% (0 : Π x : G, TangentSpace I x)) := contMDiff_zeroSection _ _
    exact h0.congr fun x ↦ by simp
  | @insert a t ha ih =>
    have h1 := hF a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (h1.add_section h2).congr fun x ↦ congrArg (TotalSpace.mk' E x) (Finset.sum_insert ha)

/-- Left-invariant smooth almost complex structure on a finite-dimensional Lie group `G`
induced by a pointwise almost complex structure `J₀` on `GroupLieAlgebra I G`. -/
def leftInvariantSmoothAlmostComplexStructure
    (J₀ : AlmostComplexStructure (GroupLieAlgebra I G)) : SmoothAlmostComplexStructure I G where
  toEndomorphism := {
    toFun := leftTransCLM (I := I) J₀
    contMDiff_toFun := by
      have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
      let bas := Module.finBasis ℝ (GroupLieAlgebra I G)
      let b₀ : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
        ∑ i, ((bas.coord i).toContinuousLinearMap).smulRight
          ((bas.coord i).toContinuousLinearMap)
      have hb₀_apply (u v : GroupLieAlgebra I G) :
          b₀ u v = ∑ i, bas.repr u i * bas.repr v i := by
        simp [b₀, sum_apply]
      have hb₀_symm : b₀.toBilinForm.IsSymm := ⟨fun u v ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply, hb₀_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
      have hb₀_nondeg : b₀.toBilinForm.Nondegenerate := by
        have hleft : ∀ u : GroupLieAlgebra I G, (∀ v, b₀.toBilinForm u v = 0) → u = 0 := by
          intro u hu; refine bas.ext_elem fun j ↦ ?_
          have hj := hu (bas j)
          simp only [ContinuousLinearMap.toBilinForm_apply, hb₀_apply, bas.repr_self,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
          simpa using hj
        exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ by rw [← hb₀_symm.eq u v]; exact hv u⟩
      let g₀ := leftInvariantNondegenerateMetric b₀ hb₀_symm hb₀_nondeg
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (M := G)
        (leftTransCLM (I := I) J₀)).2 fun X hX ↦ ?_
      have hrepr (x : G) (v : TangentSpace I x) :
          leftTransCLM (I := I) J₀ x v =
            ∑ i, g₀ x (mulInvariantVectorField (bas i) x) v •
              mulInvariantVectorField (J₀ (bas i)) x := by
        let a := (leftTransEquiv (I := I) x).symm v
        have hv : v = mulInvariantVectorField a x :=
          ((leftTransEquiv (I := I) x).apply_symm_apply v).symm
        have ha : a = ∑ i, b₀ (bas i) a • bas i := by
          conv_lhs => rw [← bas.sum_repr a]
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • bas i) ?_
          simp only [hb₀_apply, bas.repr_self, Finsupp.single_apply,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        change leftTransEquiv (I := I) x (J₀ a) = _
        conv_lhs => rw [ha, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, hv, leftInvariantNondegenerateMetric_mulInvariantVectorField]; rfl
      refine (contMDiff_finset_sum_section Finset.univ
        (fun i x ↦ g₀ x (mulInvariantVectorField (bas i) x) (X x) •
          mulInvariantVectorField (J₀ (bas i)) x) fun i _ ↦ ?_).congr fun x ↦
        congrArg (TotalSpace.mk' E x) (hrepr x (X x))
      have hsc : ContMDiff I 𝓘(ℝ) ∞
          (fun x ↦ g₀ x (mulInvariantVectorField (bas i) x) (X x)) := fun x ↦ by
        simpa using (contMDiffAt_totalSpace_iff.mp (((g₀.contMDiff.clm_bundle_apply
          (contMDiff_mulInvariantVectorField_infty (bas i))).clm_bundle_apply hX) x)).2
      exact hsc.smul_section (contMDiff_mulInvariantVectorField_infty (J₀ (bas i)))
  }
  square_neg x := by
    ext v
    change leftTransEquiv (I := I) x (J₀ ((leftTransEquiv (I := I) x).symm
        (leftTransEquiv (I := I) x (J₀ ((leftTransEquiv (I := I) x).symm v))))) = -v
    rw [LinearEquiv.symm_apply_apply, J₀.apply_apply, map_neg, LinearEquiv.apply_symm_apply]

/-- Left-invariant smooth almost complex Norden structure on a finite-dimensional Lie group `G`
determined by `(J₀, b)` on the Lie algebra `GroupLieAlgebra I G`. -/
def leftInvariantAlmostComplexNorden
    (J₀ : AlmostComplexStructure (GroupLieAlgebra I G))
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hbm : IsNordenMetric J₀ b.toBilinForm) : AlmostComplexNordenStructure I G where
  toAlmostComplex := leftInvariantSmoothAlmostComplexStructure (I := I) J₀
  metric := leftInvariantNondegenerateMetric b hbm.isSymm hbm.nondegenerate
  norden x u v := by
    rw [leftInvariantNondegenerateMetric_apply, leftInvariantNondegenerateMetric_apply]
    have hmap (w : TangentSpace I x) :
        mfderiv I I (x⁻¹ * ·) x (leftInvariantSmoothAlmostComplexStructure (I := I) J₀ x w) =
          J₀ (mfderiv I I (x⁻¹ * ·) x w) :=
      LinearEquiv.symm_apply_apply (leftTransEquiv (I := I) x) _
    rw [hmap u, hmap v]; exact hbm.apply_J_J _ _

section LeftInvariantEval
variable (J₀ : AlmostComplexStructure (GroupLieAlgebra I G))
  (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
  (hbm : IsNordenMetric J₀ b.toBilinForm)

@[simp] theorem leftInvariantSmoothAlmostComplexStructure_apply_mulInvariant
    (a : GroupLieAlgebra I G) (x : G) :
    leftInvariantSmoothAlmostComplexStructure (I := I) J₀ x (mulInvariantVectorField a x) =
      mulInvariantVectorField (J₀ a) x := by
  change leftTransEquiv (I := I) x (J₀ ((leftTransEquiv (I := I) x).symm
    (leftTransEquiv (I := I) x a))) = leftTransEquiv (I := I) x (J₀ a)
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem leftInvariantAlmostComplexNorden_toAlmostComplex :
    (leftInvariantAlmostComplexNorden J₀ b hbm).toAlmostComplex =
      leftInvariantSmoothAlmostComplexStructure (I := I) J₀ := by rfl

theorem leftInvariantAlmostComplexNorden_J_mulInvariant
    (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).J x (mulInvariantVectorField a x) =
      mulInvariantVectorField (J₀ a) x :=
  leftInvariantSmoothAlmostComplexStructure_apply_mulInvariant J₀ a x

@[simp] theorem leftInvariantAlmostComplexNorden_metric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).metric x
      (mulInvariantVectorField a x) (mulInvariantVectorField c x) = b a c :=
  leftInvariantNondegenerateMetric_mulInvariantVectorField b hbm.isSymm hbm.nondegenerate x a c

theorem leftInvariantAlmostComplexNorden_associatedMetric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).associatedMetric x
      (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      associatedNordenMetric J₀ b.toBilinForm a c := by
  rw [AlmostComplexNordenStructure.associatedMetric_apply,
    leftInvariantAlmostComplexNorden_J_mulInvariant,
    leftInvariantAlmostComplexNorden_metric_mulInvariant]; rfl

private theorem leftInvariant_metric_isom (x : G) (u v : GroupLieAlgebra I G) :
    ((leftInvariantAlmostComplexNorden J₀ b hbm).metric x).toBilinForm
        (leftTransEquiv (I := I) x u) (leftTransEquiv (I := I) x v) =
      ((leftInvariantAlmostComplexNorden J₀ b hbm).metric 1).toBilinForm u v := by
  change (leftInvariantAlmostComplexNorden J₀ b hbm).metric x
      (mulInvariantVectorField u x) (mulInvariantVectorField v x) =
    (leftInvariantAlmostComplexNorden J₀ b hbm).metric 1 u v
  rw [leftInvariantAlmostComplexNorden_metric_mulInvariant]
  have h1 := leftInvariantAlmostComplexNorden_metric_mulInvariant J₀ b hbm u v 1
  simp only [mulInvariantVectorField_one] at h1; exact h1.symm

section NablaAlg
variable (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)
  (hnabla : ∀ (a c : GroupLieAlgebra I G) (y : G),
    (leftInvariantAlmostComplexNorden J₀ b hbm).cov (mulInvariantVectorField c) y
      (mulInvariantVectorField a y) = mulInvariantVectorField (nablaAlg a c) y)
include nablaAlg hnabla

theorem leftInvariantAlmostComplexNorden_covDerivJ_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).covDerivJ x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      mulInvariantVectorField (nablaAlg a (J₀ c) - J₀ (nablaAlg a c)) x :=
  hom_mulInvariantVectorField nablaAlg
    (leftInvariantAlmostComplexNorden J₀ b hbm).JCLM J₀.toLinearMap x
    ((leftInvariantAlmostComplexNorden J₀ b hbm).mdifferentiableAt_J x)
    (fun y d ↦ leftInvariantAlmostComplexNorden_J_mulInvariant J₀ b hbm d y) hnabla a c

theorem leftInvariantAlmostComplexNorden_tensorF_mulInvariant
    (a c d : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).tensorF x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x) (mulInvariantVectorField d x) =
      b (nablaAlg a (J₀ c) - J₀ (nablaAlg a c)) d := by
  rw [AlmostComplexNordenStructure.tensorF_apply_eq,
    leftInvariantAlmostComplexNorden_covDerivJ_mulInvariant J₀ b hbm nablaAlg hnabla a c x,
    leftInvariantAlmostComplexNorden_metric_mulInvariant]

private theorem leftInvariant_tensorF_eq_one (a c d : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).tensorF x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x) (mulInvariantVectorField d x) =
      (leftInvariantAlmostComplexNorden J₀ b hbm).tensorF 1 a c d := by
  have h1 := leftInvariantAlmostComplexNorden_tensorF_mulInvariant J₀ b hbm nablaAlg hnabla a c d 1
  simp only [mulInvariantVectorField_one] at h1
  rw [leftInvariantAlmostComplexNorden_tensorF_mulInvariant J₀ b hbm nablaAlg hnabla a c d x, h1]

theorem leftInvariantAlmostComplexNorden_leeFormTheta (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormTheta x (mulInvariantVectorField a x) =
      (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormTheta 1 a := by
  let S := leftInvariantAlmostComplexNorden J₀ b hbm
  rw [S.leeFormTheta_def, S.leeFormTheta_def,
    LinearMap.BilinForm.metricTrace_isometry (S.metric.nondegenerate 1)
      (S.metric.nondegenerate x) _ (leftTransEquiv x) (leftInvariant_metric_isom J₀ b hbm x)]
  congr 1; ext u v
  exact leftInvariant_tensorF_eq_one J₀ b hbm nablaAlg hnabla u v a x

theorem leftInvariantAlmostComplexNorden_leeFormThetaStar (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormThetaStar x
        (mulInvariantVectorField a x) =
      (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormThetaStar 1 a := by
  rw [AlmostComplexNordenStructure.leeFormThetaStar_apply,
    AlmostComplexNordenStructure.leeFormThetaStar_apply,
    leftInvariantAlmostComplexNorden_J_mulInvariant,
    leftInvariantAlmostComplexNorden_leeFormTheta J₀ b hbm nablaAlg hnabla (J₀ a) x]
  have h1 : (leftInvariantAlmostComplexNorden J₀ b hbm).J 1 a = J₀ a := by
    simpa only [mulInvariantVectorField_one] using
      leftInvariantAlmostComplexNorden_J_mulInvariant J₀ b hbm a 1
  rw [h1]

end NablaAlg
end LeftInvariantEval
end LeftInvariant

end Norden
