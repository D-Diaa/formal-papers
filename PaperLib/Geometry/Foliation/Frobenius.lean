module

public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Algebra.Superalgebra.Supercommutator
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Involutive
import TauCeti.Geometry.Manifold.Distribution.Levi
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Integrable Distributions, the Frobenius Theorem, and Superderivation Involutivity

In Lean with standard axioms, reusable differential-geometric and superalgebraic infrastructure for
integrable tangent distributions, local Frobenius flat-slice embeddings, and graded involutivity of
superderivation distributions:

1. **Integrable distributions and the Frobenius theorem (`Foliation`)**:
   - `Foliation.IsIntegrableDistribution`: existence of a packaged `k`-dimensional `C^m` integral
     manifold passing through every point of `M`.
   - `Foliation.IsLocallyEmbeddedIntegralDistribution`: existence around every point of `M` of a
     `C^m` partial diffeomorphism flattening a locally embedded `C^m` integral submanifold onto an
     affine subspace slice.
   - `TauCeti.IsInvolutiveDistribution.exists_integralManifold`: packages the flat-chart plaque
     through any point of a finite-dimensional boundaryless `C^r` manifold into a
     `TauCeti.IntegralManifold` modelled on `EuclideanSpace ℝ (Fin k)`.
   - `Foliation.isIntegrableDistribution_iff_isInvolutiveDistribution`: the Frobenius integrability
     theorem equating `C^m`-integrability (`2 ≤ m`, `m + 1 ≤ r`) with involutivity.
   - `Foliation.isLocallyEmbeddedIntegralDistribution_iff_isInvolutiveDistribution`: the embedded
     flat-slice Frobenius theorem.
   - `Foliation.isInvolutiveDistribution_iff_sections_closed` and
     `Foliation.isIntegrableDistribution_iff_sections_closed`: Lie-subalgebra characterization on
     local `C^m` sections via the Levi form.
   - Concrete witnesses: `Foliation.isIntegrableDistribution_top`,
     `Foliation.isIntegrableDistribution_const`, and
     `Foliation.not_isIntegrableDistribution_standardContactDistribution` (showing that
     `TauCeti.standardContactDistribution ℝ` on `ℝ³` is `C^∞` of rank `2` yet non-integrable).
2. **Superalgebraic Frobenius involutivity (`Superalgebra`)**:
   - `Superalgebra.IsInvolutiveSuperderivationDistribution`: closure of a graded `R`-submodule
     `𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)` of homogeneous superderivations under the Koszul
     supercommutator `Superalgebra.supercommutator i j`.
   - `Superalgebra.not_isInvolutiveSuperderivationDistribution_of_bracket_not_mem` and
     `Superalgebra.not_isInvolutiveSuperderivationDistribution_of_odd_sq_not_mem`: non-involutivity
     criteria, including the odd self-bracket criterion `2 • D.comp D ∉ 𝒟 0`.
   - Positive and negative witnesses on `R[x] ⊗[R] ExteriorAlgebra R R`, including the odd contact
     superderivation `D = ∂_ξ + ξ ∂_x` satisfying `[D, D]_s = 2 D² = 2 ∂_x ∉ span(D)` and the
     `(1|2)`-dimensional involutive super-Heisenberg distribution.
-/

@[expose] public section

open Filter Function Manifold Module Set TauCeti VectorField
open scoped ContDiff Manifold TensorProduct Topology

noncomputable section

namespace Foliation

section Definitions

/-- A tangent distribution `D` on a manifold `M` is `C^m`-integrable of rank `k` (with integral
manifolds in universe `v`) if every point `x : M` lies in the image of a packaged `k`-dimensional
`C^m` integral manifold of `D`. -/
def IsIntegrableDistribution.{v} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (m : ℕ∞ω) (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (k : ℕ) : Prop :=
  ∀ x : M, ∃ N : IntegralManifold.{_, v, _, _} (I := I) m D k, x ∈ Set.range N.map

/-- Definitional unfolding of `IsIntegrableDistribution`. -/
theorem isIntegrableDistribution_def.{v} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (m : ℕ∞ω) (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (k : ℕ) :
    IsIntegrableDistribution.{v} I m D k =
      (∀ x : M, ∃ N : IntegralManifold.{_, v, _, _} (I := I) m D k, x ∈ Set.range N.map) := rfl

/-- Characterization of `IsIntegrableDistribution` via existence of a packaged integral manifold
through every point. -/
@[simp, grind =]
theorem isIntegrableDistribution_iff.{v} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞ω} {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {k : ℕ} :
    IsIntegrableDistribution.{v} I m D k ↔
      ∀ x : M, ∃ N : IntegralManifold.{_, v, _, _} (I := I) m D k, x ∈ Set.range N.map :=
  Iff.rfl

/-- A tangent distribution `D` on `M` admits locally embedded `C^m` integral submanifolds of rank
`k` if around every point `x : M` there exist a `k`-dimensional subspace `W ≤ E`, a `C^m` partial
diffeomorphism `Φ` into `E`, an open subset `U` of `EuclideanSpace ℝ (Fin k)`, and a topological
embedding `f : U → M` passing through `x` that is a `C^m` integral manifold of `D` flattened onto
the affine slice `Φ x + W` by `Φ`. -/
def IsLocallyEmbeddedIntegralDistribution {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (m : ℕ∞ω)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (k : ℕ) : Prop :=
  ∀ x : M, ∃ (W : Submodule ℝ E) (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E m)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) (u : U) (f : U → M),
    Module.finrank ℝ W = k ∧ x ∈ Φ.source ∧ f u = x ∧ Set.range f ⊆ Φ.source ∧
      Topology.IsEmbedding f ∧
      IsSliceChart Φ.toOpenPartialHomeomorph
        (Set.range fun w : W ↦ Φ x + (w : E)) (Set.range f) ∧
      IsIntegralManifold (𝓡 k) m D f

/-- Definitional unfolding of `IsLocallyEmbeddedIntegralDistribution`. -/
theorem isLocallyEmbeddedIntegralDistribution_def {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (m : ℕ∞ω)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I x)) (k : ℕ) :
    IsLocallyEmbeddedIntegralDistribution I m D k =
      (∀ x : M, ∃ (W : Submodule ℝ E) (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E m)
        (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) (u : U) (f : U → M),
        Module.finrank ℝ W = k ∧ x ∈ Φ.source ∧ f u = x ∧ Set.range f ⊆ Φ.source ∧
          Topology.IsEmbedding f ∧
          IsSliceChart Φ.toOpenPartialHomeomorph
            (Set.range fun w : W ↦ Φ x + (w : E)) (Set.range f) ∧
          IsIntegralManifold (𝓡 k) m D f) := rfl

/-- Characterization of `IsLocallyEmbeddedIntegralDistribution` via local flat-slice integral
embeddings. -/
@[simp, grind =]
theorem isLocallyEmbeddedIntegralDistribution_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] {m : ℕ∞ω}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {k : ℕ} :
    IsLocallyEmbeddedIntegralDistribution I m D k ↔
      ∀ x : M, ∃ (W : Submodule ℝ E) (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E m)
        (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) (u : U) (f : U → M),
        Module.finrank ℝ W = k ∧ x ∈ Φ.source ∧ f u = x ∧ Set.range f ⊆ Φ.source ∧
          Topology.IsEmbedding f ∧
          IsSliceChart Φ.toOpenPartialHomeomorph
            (Set.range fun w : W ↦ Φ x + (w : E)) (Set.range f) ∧
          IsIntegralManifold (𝓡 k) m D f := Iff.rfl

end Definitions

section FrobeniusTheorem

universe uE uH uM v

private theorem exists_integralManifold_of_opens {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞ω} {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) (u : U) {f : U → M} {x : M}
    (hfu : f u = x) (hf : IsIntegralManifold (𝓡 k) m D f) :
    ∃ N : IntegralManifold.{uM, v, uE, uH} (I := I) m D k, x ∈ Set.range N.map := by
  let e : ULift.{v, 0} U ≃ₜ U := Homeomorph.ulift
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) (ULift.{v, 0} U) := e.pullbackChartedSpace
  have _ : IsManifold (𝓡 k) m (ULift.{v, 0} U) := e.pullback_isManifold (𝓡 k) m
  have _ : IsManifold (𝓡 k) ω (ULift.{v, 0} U) := e.pullback_isManifold (𝓡 k) ω
  let ψω : ULift.{v, 0} U ≃ₘ^ω⟮𝓡 k, 𝓡 k⟯ U := e.pullbackDiffeomorph (𝓡 k) ω
  let ψm : ULift.{v, 0} U ≃ₘ^m⟮𝓡 k, 𝓡 k⟯ U :=
    { ψω.toEquiv with
      contMDiff_toFun := ψω.contMDiff.of_le le_top
      contMDiff_invFun := ψω.symm.contMDiff.of_le le_top }
  refine ⟨{
    carrier := ULift.{v, 0} U
    nonempty := ⟨ULift.up u⟩
    map := f ∘ ψm
    isImmersion := TauCeti.isImmersion_comp_diffeomorph ψm hf.isImmersion
    range_mfderiv := fun y ↦ by
      change LinearMap.range (mfderiv (𝓡 k) I (f ∘ ψω) y).toLinearMap = D ((f ∘ ψω) y)
      dsimp only [Function.comp_apply]
      rw [← hf.range_mfderiv (ψω y)]
      by_cases hmd : MDifferentiableAt (𝓡 k) I f (ψω y)
      · have hψ : MDifferentiableAt (𝓡 k) (𝓡 k) ψω y := ψω.mdifferentiable (by simp) y
        rw [mfderiv_comp y hmd hψ, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
          ← ψω.mfderivToContinuousLinearEquiv_coe (by simp)]
        have htop : LinearMap.range
            ((ψω.mfderivToContinuousLinearEquiv (by simp) y :
              TangentSpace (𝓡 k) y →L[ℝ] TangentSpace (𝓡 k) (ψω y)) :
              TangentSpace (𝓡 k) y →ₗ[ℝ] TangentSpace (𝓡 k) (ψω y)) = ⊤ :=
          LinearMap.range_eq_top.mpr (ψω.mfderivToContinuousLinearEquiv (by simp) y).surjective
        rw [htop, Submodule.map_top]
      · have hmd' : ¬ MDifferentiableAt (𝓡 k) I (f ∘ ψω) y := by
          intro hcomp
          rw [← ψω.symm_apply_apply y] at hcomp
          have hsymm : MDifferentiableAt (𝓡 k) (𝓡 k) ψω.symm (ψω y) :=
            ψω.symm.mdifferentiable (by simp) (ψω y)
          have hback : MDifferentiableAt (𝓡 k) I ((f ∘ ψω) ∘ ψω.symm) (ψω y) :=
            hcomp.comp (ψω y) hsymm
          exact hmd (hback.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp))
        rw [mfderiv_zero_of_not_mdifferentiableAt hmd', mfderiv_zero_of_not_mdifferentiableAt hmd]
        simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero] },
    ULift.up u, ?_⟩
  have hpu : ψm (ULift.up u) = u :=
    congrArg (fun g : ULift.{v, 0} U → U ↦ g (ULift.up u))
      (Homeomorph.coe_pullbackDiffeomorph (𝓡 k) ω e)
  change f (ψm (ULift.up u)) = x
  rw [hpu]
  exact hfu

/-- A distribution admitting locally embedded `C^m` integral submanifolds of rank `k` is
`C^m`-integrable of rank `k`. -/
theorem IsLocallyEmbeddedIntegralDistribution.isIntegrableDistribution
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ∞ω}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (h : IsLocallyEmbeddedIntegralDistribution I m D k) :
    IsIntegrableDistribution I m D k := fun x ↦ by
  obtain ⟨_, _, U, u, f, _, _, hfu, _, _, _, hf⟩ := h x
  exact exists_integralManifold_of_opens U u hfu hf

private theorem exists_euclidean_isIntegralManifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 1 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hinv : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsInvolutiveDistribution I D)
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D)
    (x : M) :
    ∃ (W : Submodule ℝ E) (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E m)
      (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k))) (u : U) (f : U → M),
      Module.finrank ℝ W = k ∧ x ∈ Φ.source ∧ f u = x ∧ Set.range f ⊆ Φ.source ∧
        Topology.IsEmbedding f ∧
        IsSliceChart Φ.toOpenPartialHomeomorph
          (Set.range fun w : W ↦ Φ x + (w : E)) (Set.range f) ∧
        IsIntegralManifold (𝓡 k) m D f := by
  let _ : IsManifold I 1 M :=
    .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
  have hmr' : (m : ℕ∞ω) ≤ r := le_self_add.trans hmr
  let _ : IsManifold I m M := .of_le hmr'
  obtain ⟨W, Φ, U, u, f, hW, hxΦ, _, hfu, hsrc, hemb, hslice, hf⟩ :=
    hinv.exists_isIntegralManifold hm hmr hD x
  let eCle : EuclideanSpace ℝ (Fin k) ≃L[ℝ] W :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hW])
  let U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k)) :=
    ⟨eCle ⁻¹' (U : Set W), U.isOpen.preimage eCle.continuous⟩
  let φ : U' ≃ₘ^((m : ℕ∞ω))⟮𝓡 k, 𝓘(ℝ, W)⟯ U :=
    { toFun := fun v ↦ ⟨eCle v.1, v.2⟩
      invFun := fun w ↦ ⟨eCle.symm w.1, by simp [U']⟩
      left_inv := fun v ↦ Subtype.ext (eCle.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (eCle.apply_symm_apply w.1)
      contMDiff_toFun := ((ContMDiff.subtypeVal_comp_iff U _).mp
        (eCle.contDiff.contMDiff.comp contMDiff_subtype_val)).of_le
          (by simp : (m : ℕ∞ω) ≤ ∞)
      contMDiff_invFun := ((ContMDiff.subtypeVal_comp_iff U' _).mp
        (eCle.symm.contDiff.contMDiff.comp contMDiff_subtype_val)).of_le
          (by simp : (m : ℕ∞ω) ≤ ∞) }
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := WithTop.coe_le_coe.mpr hm
  have hm0 : (m : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le hm1).ne'
  have hrange : Set.range (f ∘ φ) = Set.range f := φ.surjective.range_comp f
  refine ⟨W, Φ, U', φ.symm u, f ∘ φ, hW, hxΦ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, φ.apply_symm_apply] using hfu
  · rwa [hrange]
  · exact hemb.comp φ.toHomeomorph.isEmbedding
  · rwa [hrange]
  · rw [isIntegralManifold_iff]
    refine ⟨⟨φ.symm u⟩, ?_, fun v ↦ ?_⟩
    · refine (hf.contMDiff.comp φ.contMDiff).isImmersion_of_injective_mfderiv hm1 fun v ↦ ?_
      have hf' : MDifferentiableAt 𝓘(ℝ, W) I f (φ v) :=
        hf.contMDiff.mdifferentiable hm0 (φ v)
      have hφ' : MDifferentiableAt (𝓡 k) 𝓘(ℝ, W) φ v :=
        φ.contMDiff.mdifferentiable hm0 v
      rw [mfderiv_comp v hf' hφ', ContinuousLinearMap.coe_comp,
        ← φ.mfderivToContinuousLinearEquiv_coe hm0]
      exact (hf.isImmersion.mfderiv_injective hm0 (φ v)).comp
        (φ.mfderivToContinuousLinearEquiv hm0 v).injective
    · have hf' : MDifferentiableAt 𝓘(ℝ, W) I f (φ v) :=
        hf.contMDiff.mdifferentiable hm0 (φ v)
      have hφ' : MDifferentiableAt (𝓡 k) 𝓘(ℝ, W) φ v :=
        φ.contMDiff.mdifferentiable hm0 v
      rw [mfderiv_comp v hf' hφ', ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
        ← φ.mfderivToContinuousLinearEquiv_coe hm0]
      have htop : LinearMap.range
          ((φ.mfderivToContinuousLinearEquiv hm0 v :
            TangentSpace (𝓡 k) v →L[ℝ] TangentSpace 𝓘(ℝ, W) (φ v)) :
            TangentSpace (𝓡 k) v →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (φ v)) = ⊤ :=
        LinearMap.range_eq_top.mpr (φ.mfderivToContinuousLinearEquiv hm0 v).surjective
      rw [htop, Submodule.map_top, hf.range_mfderiv (φ v)]
      rfl

end FrobeniusTheorem

end Foliation

namespace TauCeti.IsInvolutiveDistribution

/-- Every point of a finite-dimensional real `C^r` manifold with boundaryless model lies in the
image of a packaged `k`-dimensional `C^m` integral manifold of an involutive `C^m` distribution of
constant rank `k`, for `1 ≤ m` and `m + 1 ≤ r`. -/
theorem exists_integralManifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 1 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hinv : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsInvolutiveDistribution I D)
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D)
    (x : M) :
    ∃ N : IntegralManifold (I := I) m D k, x ∈ Set.range N.map := by
  obtain ⟨_, _, U, u, f, _, _, hfu, _, _, _, hf⟩ :=
    Foliation.exists_euclidean_isIntegralManifold hm hmr hinv hD x
  exact Foliation.exists_integralManifold_of_opens U u hfu hf

/-- Every involutive `C^m` distribution of rank `k` (`1 ≤ m`, `m + 1 ≤ r`) on a finite-dimensional
boundaryless `C^r` manifold admits locally embedded `C^m` integral submanifolds of rank `k`. -/
theorem isLocallyEmbeddedIntegralDistribution
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 1 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hinv : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsInvolutiveDistribution I D)
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D) :
    Foliation.IsLocallyEmbeddedIntegralDistribution I m D k :=
  Foliation.exists_euclidean_isIntegralManifold hm hmr hinv hD

/-- Every involutive `C^m` distribution of rank `k` (`1 ≤ m`, `m + 1 ≤ r`) on a finite-dimensional
boundaryless `C^r` manifold is `C^m`-integrable of rank `k`. -/
theorem isIntegrableDistribution
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 1 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hinv : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsInvolutiveDistribution I D)
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D) :
    Foliation.IsIntegrableDistribution I m D k :=
  Foliation.IsLocallyEmbeddedIntegralDistribution.isIntegrableDistribution
    (Foliation.exists_euclidean_isIntegralManifold hm hmr hinv hD)

end TauCeti.IsInvolutiveDistribution

namespace Foliation

section FrobeniusTheorem

private theorem two_le_of_add_one_le {m : ℕ∞} (hm : 2 ≤ m) {r : ℕ∞ω}
    (hmr : (m : ℕ∞ω) + 1 ≤ r) : (2 : ℕ∞ω) ≤ r :=
  (WithTop.coe_le_coe.mpr hm).trans (le_self_add.trans hmr)

/-- **The Frobenius Integrability Theorem**: on a finite-dimensional boundaryless `C^r` manifold,
a `C^m` tangent distribution of rank `k` (with `2 ≤ m` and `m + 1 ≤ r`) is `C^m`-integrable if
and only if it is involutive. -/
theorem isIntegrableDistribution_iff_isInvolutiveDistribution
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 2 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D) :
    let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
    IsIntegrableDistribution I m D k ↔ IsInvolutiveDistribution I D := by
  have hm1 : 1 ≤ m := le_trans (by decide : (1 : ℕ∞) ≤ 2) hm
  have hr2 : (2 : ℕ∞ω) ≤ r := two_le_of_add_one_le hm hmr
  let _ : IsManifold I 2 M := .of_le hr2
  let _ : IsManifold I 1 M := .of_le ((show (1 : ℕ∞ω) ≤ 2 from by norm_num).trans hr2)
  refine ⟨fun hint ↦ ?_, fun hinv ↦ hinv.isIntegrableDistribution hm1 hmr hD⟩
  exact hD.isInvolutiveDistribution_of_forall_exists_integralManifold
    (WithTop.coe_le_coe.mpr hm1) (WithTop.coe_le_coe.mpr hm) hint

/-- **The Embedded Slice Frobenius Theorem**: on a finite-dimensional boundaryless `C^r` manifold,
a `C^m` tangent distribution of rank `k` (with `2 ≤ m` and `m + 1 ≤ r`) admits locally embedded
`C^m` integral submanifolds with flat slice charts if and only if it is involutive. -/
theorem isLocallyEmbeddedIntegralDistribution_iff_isInvolutiveDistribution
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 2 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D) :
    let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
    IsLocallyEmbeddedIntegralDistribution I m D k ↔ IsInvolutiveDistribution I D := by
  have hm1 : 1 ≤ m := le_trans (by decide : (1 : ℕ∞) ≤ 2) hm
  let _ : IsManifold I 1 M :=
    .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
  refine ⟨fun hemb ↦ ?_, fun hinv ↦ hinv.isLocallyEmbeddedIntegralDistribution hm1 hmr hD⟩
  exact (isIntegrableDistribution_iff_isInvolutiveDistribution.{_, _, _, 0} hm hmr hD).mp
    (hemb.isIntegrableDistribution.{_, _, _, 0})

/-- **Section-Bracket Lie Subalgebra Criterion for Involutivity**: a `C^m` distribution `D`
(`1 ≤ m`) on a complete `C^2` manifold is involutive if and only if the Lie bracket of every pair of
`C^m` local sections of `D` on an open set `U` remains tangent to `D` on `U`. -/
theorem isInvolutiveDistribution_iff_sections_closed
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {m : ℕ∞ω} (hm : 1 ≤ m) {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : let _ : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
      IsContMDiffDistribution I m k D) :
    let _ : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
    (IsInvolutiveDistribution I D ↔
      ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : ∀ x : M, TangentSpace I x⦄,
        CMDiff[U] m (T% V) → CMDiff[U] m (T% W) →
        (∀ x ∈ U, V x ∈ D x) → (∀ x ∈ U, W x ∈ D x) →
        ∀ x ∈ U, mlieBracket I V W x ∈ D x) := by
  let _ : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  refine ⟨fun hinv U hU V W hV hW hVD hWD ↦
      (isInvolutiveDistribution_iff.mp hinv) hU (hV.mdifferentiableOn hm0)
        (hW.mdifferentiableOn hm0) hVD hWD,
    fun hsec ↦ (isInvolutiveDistribution_iff_distributionLeviForm_eq_zero hD hm).mpr fun x ↦
      (distributionLeviForm_eq_zero_iff hD hm).mpr
        fun U hU hxU V W hV hW hVD hWD ↦ hsec hU hV hW hVD hWD x hxU⟩

/-- **Section-Bracket Lie Subalgebra Criterion for Frobenius Integrability**: under the Frobenius
hypotheses (`2 ≤ m`, `m + 1 ≤ r`), a `C^m` distribution `D` of rank `k` is `C^m`-integrable if and
only if its `C^m` local sections on every open set are closed under the manifold Lie bracket. -/
theorem isIntegrableDistribution_iff_sections_closed
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 2 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D) :
    let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
    (IsIntegrableDistribution I m D k ↔
      ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃V W : ∀ x : M, TangentSpace I x⦄,
        CMDiff[U] m (T% V) → CMDiff[U] m (T% W) →
        (∀ x ∈ U, V x ∈ D x) → (∀ x ∈ U, W x ∈ D x) →
        ∀ x ∈ U, mlieBracket I V W x ∈ D x) := by
  have hm1ω : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) :=
    WithTop.coe_le_coe.mpr (le_trans (by decide : (1 : ℕ∞) ≤ 2) hm)
  have hr2 : (2 : ℕ∞ω) ≤ r := two_le_of_add_one_le hm hmr
  let _ : IsManifold I 2 M := .of_le hr2
  let _ : IsManifold I 1 M := .of_le ((show (1 : ℕ∞ω) ≤ 2 from by norm_num).trans hr2)
  exact (isIntegrableDistribution_iff_isInvolutiveDistribution hm hmr hD).trans
    (isInvolutiveDistribution_iff_sections_closed hm1ω hD)

/-- Any family of `C^m` integral manifolds through every point of `M` (in any carrier universe)
yields `IsIntegrableDistribution I m D k` under the Frobenius hypotheses. -/
theorem isIntegrableDistribution_of_forall_exists_integralManifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 2 ≤ m) {r : ℕ∞ω} (hmr : (m : ℕ∞ω) + 1 ≤ r)
    [IsManifold I r M] {k : ℕ}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : let _ : IsManifold I 1 M :=
      .of_le ((show (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 from le_add_self).trans hmr)
      IsContMDiffDistribution I m k D)
    (h : ∀ x : M, ∃ N : IntegralManifold (I := I) m D k, x ∈ Set.range N.map) :
    IsIntegrableDistribution I m D k := by
  have hm1ω : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) :=
    WithTop.coe_le_coe.mpr (le_trans (by decide : (1 : ℕ∞) ≤ 2) hm)
  have hr2 : (2 : ℕ∞ω) ≤ r := two_le_of_add_one_le hm hmr
  let _ : IsManifold I 2 M := .of_le hr2
  let _ : IsManifold I 1 M := .of_le ((show (1 : ℕ∞ω) ≤ 2 from by norm_num).trans hr2)
  exact (isIntegrableDistribution_iff_isInvolutiveDistribution hm hmr hD).mpr
    (hD.isInvolutiveDistribution_of_forall_exists_integralManifold
      hm1ω (WithTop.coe_le_coe.mpr hm) h)

end FrobeniusTheorem

section Witnesses

/-- The full tangent bundle `x ↦ ⊤` on a finite-dimensional boundaryless `C^(m+1)` manifold
(`1 ≤ m`) is `C^m`-integrable of rank `Module.finrank ℝ E`. -/
theorem isIntegrableDistribution_top
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ∞} (hm : 1 ≤ m) [IsManifold I ((m : ℕ∞ω) + 1) M] :
    IsIntegrableDistribution I m (fun _ : M ↦ ⊤) (Module.finrank ℝ E) := by
  let _ : IsManifold I 1 M := .of_le (n := (m : ℕ∞ω) + 1) le_add_self
  exact (isInvolutiveDistribution_top (I := I)).isIntegrableDistribution hm le_rfl
    (isContMDiffDistribution_top (I := I) (n := m))

/-- Every linear subspace `S` of a finite-dimensional real normed space `E` defines a
`C^m`-integrable constant distribution on `E` of rank `Module.finrank ℝ S` (`1 ≤ m`). -/
theorem isIntegrableDistribution_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) {m : ℕ∞} (hm : 1 ≤ m) :
    IsIntegrableDistribution 𝓘(ℝ, E) m (fun _ : E ↦ S) (Module.finrank ℝ S) :=
  (isInvolutiveDistribution_const S.isClosed_of_finiteDimensional).isIntegrableDistribution
    hm le_top (isContMDiffDistribution_const S)

/-- The standard contact distribution `ker (dz - x dy)` on `ℝ³` is not `C^m`-integrable for any
regularity `2 ≤ m` (including `m = ∞`). -/
theorem not_isIntegrableDistribution_standardContactDistribution
    (m : ℕ∞ω) (hm : 2 ≤ m) :
    ¬ IsIntegrableDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) m (standardContactDistribution ℝ) 2 := by
  intro hint
  exact not_isInvolutiveDistribution_standardContactDistribution
    ((isContMDiffDistribution_standardContactDistribution
      1).isInvolutiveDistribution_of_forall_exists_integralManifold le_rfl hm hint)

/-- The standard contact distribution `ker (dz - x dy)` on `ℝ³` is not locally embedded as `C^m`
integral submanifolds for any regularity `2 ≤ m`. -/
theorem not_isLocallyEmbeddedIntegralDistribution_standardContactDistribution
    (m : ℕ∞ω) (hm : 2 ≤ m) :
    ¬ IsLocallyEmbeddedIntegralDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) m
      (standardContactDistribution ℝ) 2 :=
  fun h ↦ not_isIntegrableDistribution_standardContactDistribution.{0} m hm
    (h.isIntegrableDistribution.{_, _, _, 0})

/-- Witness that `standardContactDistribution ℝ` on `ℝ³` is a smooth (`C^∞`) distribution of rank
`2` that fails to be `C^∞`-integrable. -/
theorem smooth_rank_two_not_isIntegrableDistribution_witness :
    IsContMDiffDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) ⊤ 2 (standardContactDistribution ℝ) ∧
      ¬ IsIntegrableDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) ⊤ (standardContactDistribution ℝ) 2 :=
  ⟨isContMDiffDistribution_standardContactDistribution ⊤,
    not_isIntegrableDistribution_standardContactDistribution ⊤ le_top⟩

end Witnesses

end Foliation

/-! ### Superalgebraic Frobenius Involutivity for Superderivations -/

namespace Superalgebra

section SuperderivationDistribution

/-- A graded `R`-submodule `𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)` of homogeneous superderivations
on `(A, 𝒜)` is **involutive** if each piece `𝒟 d` consists of parity-`d` superderivations and
`𝒟` is closed under the Koszul supercommutator: `supercommutator i j D₁ D₂ ∈ 𝒟 (i + j)` for all
`D₁ ∈ 𝒟 i` and `D₂ ∈ 𝒟 j`. -/
def IsInvolutiveSuperderivationDistribution {R A : Type*} [CommSemiring R] [Ring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ZMod 2 → Submodule R A)
    (𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)) : Prop :=
  (∀ d : ZMod 2, 𝒟 d ≤ superderivationSubmodule 𝒜 d) ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃D₁ D₂ : A →ₗ[R] A⦄,
      D₁ ∈ 𝒟 i → D₂ ∈ 𝒟 j → supercommutator i j D₁ D₂ ∈ 𝒟 (i + j)

/-- Definitional unfolding of `IsInvolutiveSuperderivationDistribution`. -/
theorem isInvolutiveSuperderivationDistribution_def {R A : Type*} [CommSemiring R] [Ring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ZMod 2 → Submodule R A)
    (𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)) :
    IsInvolutiveSuperderivationDistribution 𝒜 𝒟 =
      ((∀ d : ZMod 2, 𝒟 d ≤ superderivationSubmodule 𝒜 d) ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃D₁ D₂ : A →ₗ[R] A⦄,
          D₁ ∈ 𝒟 i → D₂ ∈ 𝒟 j → supercommutator i j D₁ D₂ ∈ 𝒟 (i + j)) := rfl

/-- Characterization of `IsInvolutiveSuperderivationDistribution` via superderivation containment
and closure under `supercommutator`. -/
@[simp, grind =]
theorem isInvolutiveSuperderivationDistribution_iff {R A : Type*} [CommSemiring R] [Ring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] {𝒜 : ZMod 2 → Submodule R A}
    {𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)} :
    IsInvolutiveSuperderivationDistribution 𝒜 𝒟 ↔
      (∀ d : ZMod 2, 𝒟 d ≤ superderivationSubmodule 𝒜 d) ∧
        ∀ (i j : ZMod 2) (D₁ D₂ : A →ₗ[R] A),
          D₁ ∈ 𝒟 i → D₂ ∈ 𝒟 j → supercommutator i j D₁ D₂ ∈ 𝒟 (i + j) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hD₁ hD₂ ↦ h₂ hD₁ hD₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hD₁ hD₂ ↦ h₂ _ _ _ _ hD₁ hD₂⟩⟩

/-- Every element of `𝒟 d` in an involutive superderivation distribution is a parity-`d`
superderivation. -/
theorem IsInvolutiveSuperderivationDistribution.isSuperderivation {R A : Type*} [CommSemiring R]
    [Ring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {𝒜 : ZMod 2 → Submodule R A} {𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)}
    (h𝒟 : IsInvolutiveSuperderivationDistribution 𝒜 𝒟) {d : ZMod 2} {D : A →ₗ[R] A}
    (hD : D ∈ 𝒟 d) : IsSuperderivation 𝒜 d D :=
  (mem_superderivationSubmodule_iff).mp (h𝒟.1 d hD)

/-- Closure of an involutive superderivation distribution under `supercommutator`. -/
theorem IsInvolutiveSuperderivationDistribution.supercommutator_mem {R A : Type*} [CommSemiring R]
    [Ring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {𝒜 : ZMod 2 → Submodule R A} {𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)}
    (h𝒟 : IsInvolutiveSuperderivationDistribution 𝒜 𝒟) {i j : ZMod 2} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : D₁ ∈ 𝒟 i) (hD₂ : D₂ ∈ 𝒟 j) : supercommutator i j D₁ D₂ ∈ 𝒟 (i + j) :=
  h𝒟.2 hD₁ hD₂

/-- Pointwise intersection of two involutive superderivation distributions is involutive. -/
theorem IsInvolutiveSuperderivationDistribution.inf {R A : Type*} [CommSemiring R]
    [Ring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {𝒜 : ZMod 2 → Submodule R A} {𝒟₁ 𝒟₂ : ZMod 2 → Submodule R (A →ₗ[R] A)}
    (h₁ : IsInvolutiveSuperderivationDistribution 𝒜 𝒟₁)
    (h₂ : IsInvolutiveSuperderivationDistribution 𝒜 𝒟₂) :
    IsInvolutiveSuperderivationDistribution 𝒜 (fun d ↦ 𝒟₁ d ⊓ 𝒟₂ d) :=
  ⟨fun d ↦ inf_le_left.trans (h₁.1 d),
    fun _ _ _ _ hD₁ hD₂ ↦ ⟨h₁.2 hD₁.1 hD₂.1, h₂.2 hD₁.2 hD₂.2⟩⟩

/-- The full graded submodule `superderivationSubmodule 𝒜` of all homogeneous superderivations
on `(A, 𝒜)` is involutive. -/
theorem isInvolutiveSuperderivationDistribution_superderivationSubmodule
    {R A : Type*} [CommRing R] [Ring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ZMod 2 → Submodule R A) :
    IsInvolutiveSuperderivationDistribution 𝒜 (superderivationSubmodule 𝒜) :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ _ hD₁ hD₂ ↦
    (mem_superderivationSubmodule_iff).mpr
      (((mem_superderivationSubmodule_iff).mp hD₁).supercommutator
        ((mem_superderivationSubmodule_iff).mp hD₂))⟩

/-- The zero graded submodule `fun _ ↦ ⊥` is an involutive superderivation distribution. -/
theorem isInvolutiveSuperderivationDistribution_bot {R A : Type*} [CommSemiring R] [Ring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (𝒜 : ZMod 2 → Submodule R A) :
    IsInvolutiveSuperderivationDistribution 𝒜 (fun _ ↦ ⊥) :=
  ⟨fun _ ↦ bot_le, fun _ _ D₁ D₂ hD₁ hD₂ ↦ by
    rw [Submodule.mem_bot] at hD₁ hD₂
    simp [hD₁, hD₂]⟩

/-- A graded superderivation distribution fails involutivity whenever the supercommutator
`supercommutator i j D₁ D₂` of two homogeneous sections `D₁ ∈ 𝒟 i`, `D₂ ∈ 𝒟 j` escapes
`𝒟 (i + j)`. -/
theorem not_isInvolutiveSuperderivationDistribution_of_bracket_not_mem
    {R A : Type*} [CommSemiring R] [Ring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {𝒜 : ZMod 2 → Submodule R A}
    {𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)} {i j : ZMod 2} {D₁ D₂ : A →ₗ[R] A}
    (hD₁ : D₁ ∈ 𝒟 i) (hD₂ : D₂ ∈ 𝒟 j) (hnot : supercommutator i j D₁ D₂ ∉ 𝒟 (i + j)) :
    ¬ IsInvolutiveSuperderivationDistribution 𝒜 𝒟 :=
  fun h𝒟 ↦ hnot (h𝒟.supercommutator_mem hD₁ hD₂)

/-- An odd superderivation `D ∈ 𝒟 1` whose doubled square `2 • D.comp D` fails to belong to `𝒟 0`
obstructs involutivity of `𝒟`. -/
theorem not_isInvolutiveSuperderivationDistribution_of_odd_sq_not_mem
    {R A : Type*} [CommSemiring R] [Ring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {𝒜 : ZMod 2 → Submodule R A}
    {𝒟 : ZMod 2 → Submodule R (A →ₗ[R] A)} {D : A →ₗ[R] A} (hD : D ∈ 𝒟 1)
    (hnot : 2 • D.comp D ∉ 𝒟 0) :
    ¬ IsInvolutiveSuperderivationDistribution 𝒜 𝒟 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [← supercommutator_one_self_linearMap, ← h11] at hnot
  exact not_isInvolutiveSuperderivationDistribution_of_bracket_not_mem hD hD hnot

end SuperderivationDistribution

section SuperContactWitness

/-- The polynomial-exterior superalgebra `R[x] ⊗[R] ExteriorAlgebra R R` with one even generator
`x` and one odd generator `ξ`. -/
abbrev PolyExtAlgebra (R : Type*) [CommRing R] : Type _ :=
  Polynomial R ⊗[R] ExteriorAlgebra R R

/-- Canonical `ZMod 2`-grading on `PolyExtAlgebra R = R[x] ⊗[R] ExteriorAlgebra R R`. -/
def polyExtGrading (R : Type*) [CommRing R] (i : ZMod 2) : Submodule R (PolyExtAlgebra R) :=
  ((CliffordAlgebra.evenOdd (0 : QuadraticForm R R) i).baseChange
    (Polynomial R)).restrictScalars R

/-- Definitional unfolding of `polyExtGrading R i`. -/
theorem polyExtGrading_def (R : Type*) [CommRing R] (i : ZMod 2) :
    polyExtGrading R i =
      ((CliffordAlgebra.evenOdd (0 : QuadraticForm R R) i).baseChange
        (Polynomial R)).restrictScalars R := rfl

/-- Pure tensors `p ⊗ₜ w` with `w` homogeneous of parity `i` belong to `polyExtGrading R i`. -/
theorem tmul_mem_polyExtGrading {R : Type*} [CommRing R] {i : ZMod 2} (p : Polynomial R)
    {w : ExteriorAlgebra R R} (hw : w ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R R) i) :
    (p ⊗ₜ[R] w : PolyExtAlgebra R) ∈ polyExtGrading R i :=
  Submodule.tmul_mem_baseChange_of_mem p hw

variable (R : Type*) [CommRing R]

/-- `GradedAlgebra` instance for `polyExtGrading R`. -/
instance instGradedAlgebraPolyExtGrading : GradedAlgebra (polyExtGrading R) :=
  inferInstanceAs (GradedAlgebra
    (fun i ↦ ((CliffordAlgebra.evenOdd (0 : QuadraticForm R R) i).baseChange
      (Polynomial R)).restrictScalars R))

private theorem polyExtGrading_induction {i : ZMod 2} (P : PolyExtAlgebra R → Prop)
    (htmul : ∀ (p : Polynomial R) (w : ExteriorAlgebra R R),
      w ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R R) i → P (p ⊗ₜ[R] w))
    (hadd : ∀ a b, P a → P b → P (a + b))
    {x : PolyExtAlgebra R} (hx : x ∈ polyExtGrading R i) : P x := by
  obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx; clear hx
  induction t using TensorProduct.inductionOn with
  | tmul p w => rw [Submodule.coe_toBaseChange_tmul]; exact htmul p w.1 w.2
  | add _ _ hx hy => rw [map_add, Submodule.coe_add]; exact hadd _ _ hx hy

/-- Supercommutativity of `polyExtGrading R`. -/
instance instIsSuperCommutativePolyExtGrading : IsSuperCommutative (polyExtGrading R) where
  mul_comm_koszul i j _ b ha hb :=
    polyExtGrading_induction R (fun x ↦ x * b = koszulSign i j • (b * x))
      (fun p₁ w₁ hw₁ ↦ polyExtGrading_induction R
        (fun y ↦ (p₁ ⊗ₜ[R] w₁) * y = koszulSign i j • (y * (p₁ ⊗ₜ[R] w₁)))
        (fun p₂ w₂ hw₂ ↦ by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_comm p₁ p₂, IsSuperCommutative.mul_comm_koszul hw₁ hw₂]
          rcases Int.units_eq_one_or (koszulSign i j) with h | h <;>
            simp [h, TensorProduct.tmul_neg])
        (fun _ _ hy₁ hy₂ ↦ by rw [mul_add, add_mul, smul_add, hy₁, hy₂]) hb)
      (fun _ _ hx₁ hx₂ ↦ by rw [add_mul, mul_add, smul_add, hx₁, hx₂]) ha

/-- The even coordinate generator `x = Polynomial.X ⊗ₜ 1` of `PolyExtAlgebra R`. -/
def polyExtEvenGen : PolyExtAlgebra R :=
  Polynomial.X ⊗ₜ[R] (1 : ExteriorAlgebra R R)

/-- Definitional unfolding of `polyExtEvenGen R`. -/
theorem polyExtEvenGen_def :
    polyExtEvenGen R = Polynomial.X ⊗ₜ[R] (1 : ExteriorAlgebra R R) := rfl

/-- The odd coordinate generator `ξ = 1 ⊗ₜ ExteriorAlgebra.ι R 1` of `PolyExtAlgebra R`. -/
def polyExtOddGen : PolyExtAlgebra R :=
  (1 : Polynomial R) ⊗ₜ[R] ExteriorAlgebra.ι R (1 : R)

/-- Definitional unfolding of `polyExtOddGen R`. -/
theorem polyExtOddGen_def :
    polyExtOddGen R = (1 : Polynomial R) ⊗ₜ[R] ExteriorAlgebra.ι R (1 : R) := rfl

/-- `polyExtEvenGen R` has even parity `0`. -/
theorem polyExtEvenGen_mem_zero : polyExtEvenGen R ∈ polyExtGrading R 0 :=
  tmul_mem_polyExtGrading Polynomial.X (SetLike.one_mem_graded _)

/-- `polyExtOddGen R` has odd parity `1`. -/
theorem polyExtOddGen_mem_one : polyExtOddGen R ∈ polyExtGrading R 1 :=
  tmul_mem_polyExtGrading (1 : Polynomial R) (CliffordAlgebra.ι_mem_evenOdd_one _ _)

/-- The odd coordinate generator `ξ` squares to zero. -/
@[simp, grind =]
theorem polyExtOddGen_sq : polyExtOddGen R ^ 2 = 0 := by
  rw [sq, polyExtOddGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]

/-- Canonical augmentation `R`-algebra homomorphism `PolyExtAlgebra R →ₐ[R] R` sending `x ↦ 0`
and `ξ ↦ 0`. -/
def polyExtAugmentation : PolyExtAlgebra R →ₐ[R] R :=
  Algebra.TensorProduct.lift (Polynomial.aeval (0 : R)) (exteriorAugmentation R R)
    fun _ _ ↦ Commute.all _ _

/-- Definitional unfolding of `polyExtAugmentation R`. -/
theorem polyExtAugmentation_def :
    polyExtAugmentation R =
      Algebra.TensorProduct.lift (Polynomial.aeval (0 : R)) (exteriorAugmentation R R)
        fun _ _ ↦ Commute.all _ _ := rfl

@[simp, grind =]
theorem polyExtAugmentation_tmul (p : Polynomial R) (w : ExteriorAlgebra R R) :
    polyExtAugmentation R (p ⊗ₜ[R] w) =
      Polynomial.aeval (0 : R) p * exteriorAugmentation R R w := by
  simp [polyExtAugmentation]

/-- The even partial derivative `∂_x = ∂/∂x ⊗ id` on `PolyExtAlgebra R`. -/
def polyExtEvenDeriv : PolyExtAlgebra R →ₗ[R] PolyExtAlgebra R :=
  TensorProduct.map Polynomial.derivative LinearMap.id

/-- Definitional unfolding of `polyExtEvenDeriv R`. -/
theorem polyExtEvenDeriv_def :
    polyExtEvenDeriv R = TensorProduct.map Polynomial.derivative LinearMap.id := rfl

@[simp, grind =]
theorem polyExtEvenDeriv_tmul (p : Polynomial R) (w : ExteriorAlgebra R R) :
    polyExtEvenDeriv R (p ⊗ₜ[R] w) = Polynomial.derivative p ⊗ₜ[R] w := rfl

/-- `polyExtEvenDeriv R` is an even superderivation of parity `0` on `PolyExtAlgebra R`. -/
theorem isSuperderivation_polyExtEvenDeriv :
    IsSuperderivation (polyExtGrading R) 0 (polyExtEvenDeriv R) := by
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_, fun i a ha b ↦ ?_⟩
  · refine polyExtGrading_induction R (fun y ↦ polyExtEvenDeriv R y ∈ polyExtGrading R (i + 0))
      (fun p w hw ↦ ?_) (fun _ _ hy₁ hy₂ ↦ by rw [map_add]; exact add_mem hy₁ hy₂) hx
    rw [polyExtEvenDeriv_tmul, add_zero]
    exact tmul_mem_polyExtGrading (Polynomial.derivative p) hw
  · induction b using TensorProduct.inductionOn with
    | tmul p₂ w₂ =>
      refine polyExtGrading_induction R
        (fun y ↦ polyExtEvenDeriv R (y * (p₂ ⊗ₜ[R] w₂)) =
          polyExtEvenDeriv R y * (p₂ ⊗ₜ[R] w₂) +
            koszulSign 0 i • (y * polyExtEvenDeriv R (p₂ ⊗ₜ[R] w₂)))
        (fun p₁ w₁ _ ↦ ?_)
        (fun _ _ hy₁ hy₂ ↦ by
          simp only [add_mul, map_add, hy₁, hy₂, smul_add]; abel) ha
      simp only [Algebra.TensorProduct.tmul_mul_tmul, polyExtEvenDeriv_tmul,
        Polynomial.derivative_mul, TensorProduct.add_tmul, koszulSign_zero_left, one_smul]
    | add _ _ hb₁ hb₂ =>
      simp only [mul_add, map_add, hb₁, hb₂, smul_add]; abel

/-- The odd Grassmann derivative `∂_ξ = id ⊗ ι₁` on `PolyExtAlgebra R`. -/
def polyExtOddDeriv : PolyExtAlgebra R →ₗ[R] PolyExtAlgebra R :=
  TensorProduct.map LinearMap.id
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R)) (LinearMap.id : R →ₗ[R] R))

/-- Definitional unfolding of `polyExtOddDeriv R`. -/
theorem polyExtOddDeriv_def :
    polyExtOddDeriv R =
      TensorProduct.map LinearMap.id
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R))
          (LinearMap.id : R →ₗ[R] R)) := rfl

@[simp, grind =]
theorem polyExtOddDeriv_tmul (p : Polynomial R) (w : ExteriorAlgebra R R) :
    polyExtOddDeriv R (p ⊗ₜ[R] w) =
      p ⊗ₜ[R] CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R))
        (LinearMap.id : R →ₗ[R] R) w := rfl

/-- `polyExtOddDeriv R` is an odd superderivation of parity `1` on `PolyExtAlgebra R`. -/
theorem isSuperderivation_polyExtOddDeriv :
    IsSuperderivation (polyExtGrading R) 1 (polyExtOddDeriv R) := by
  have hcon := isSuperderivation_contractLeft (R := R) (M := R) (LinearMap.id : R →ₗ[R] R)
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_, fun i a ha b ↦ ?_⟩
  · refine polyExtGrading_induction R (fun y ↦ polyExtOddDeriv R y ∈ polyExtGrading R (i + 1))
      (fun p w hw ↦ ?_) (fun _ _ hy₁ hy₂ ↦ by rw [map_add]; exact add_mem hy₁ hy₂) hx
    rw [polyExtOddDeriv_tmul]
    exact tmul_mem_polyExtGrading p (hcon.map_mem hw)
  · induction b using TensorProduct.inductionOn with
    | tmul p₂ w₂ =>
      refine polyExtGrading_induction R
        (fun y ↦ polyExtOddDeriv R (y * (p₂ ⊗ₜ[R] w₂)) =
          polyExtOddDeriv R y * (p₂ ⊗ₜ[R] w₂) +
            koszulSign 1 i • (y * polyExtOddDeriv R (p₂ ⊗ₜ[R] w₂)))
        (fun p₁ w₁ hw₁ ↦ ?_)
        (fun _ _ hy₁ hy₂ ↦ by
          simp only [add_mul, map_add, hy₁, hy₂, smul_add]; abel) ha
      rw [Algebra.TensorProduct.tmul_mul_tmul, polyExtOddDeriv_tmul, hcon.leibniz hw₁ w₂,
        TensorProduct.tmul_add, polyExtOddDeriv_tmul, polyExtOddDeriv_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rcases Int.units_eq_one_or (koszulSign 1 i) with h | h <;>
        simp [h, TensorProduct.tmul_neg]
    | add _ _ hb₁ hb₂ =>
      simp only [mul_add, map_add, hb₁, hb₂, smul_add]; abel

/-- The odd supercontact vector field `D = ∂_ξ + ξ ∂_x` on `PolyExtAlgebra R`. -/
def polyExtContactDeriv : PolyExtAlgebra R →ₗ[R] PolyExtAlgebra R :=
  polyExtOddDeriv R + (LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R)

/-- Definitional unfolding of `polyExtContactDeriv R`. -/
theorem polyExtContactDeriv_def :
    polyExtContactDeriv R =
      polyExtOddDeriv R +
        (LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R) := rfl

@[simp, grind =]
theorem polyExtContactDeriv_tmul (p : Polynomial R) (w : ExteriorAlgebra R R) :
    polyExtContactDeriv R (p ⊗ₜ[R] w) =
      p ⊗ₜ[R] CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R))
        (LinearMap.id : R →ₗ[R] R) w +
      Polynomial.derivative p ⊗ₜ[R] (ExteriorAlgebra.ι R (1 : R) * w) := by
  simp [polyExtContactDeriv, polyExtOddGen, Algebra.TensorProduct.tmul_mul_tmul]

/-- `polyExtContactDeriv R = ∂_ξ + ξ ∂_x` is an odd superderivation of parity `1`. -/
theorem isSuperderivation_polyExtContactDeriv :
    IsSuperderivation (polyExtGrading R) 1 (polyExtContactDeriv R) := by
  refine (isSuperderivation_polyExtOddDeriv R).add ?_
  rw [isSuperderivation_iff]
  have hev := isSuperderivation_polyExtEvenDeriv R
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_, fun i a ha b ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, add_comm i 1]
    exact SetLike.mul_mem_graded (polyExtOddGen_mem_one R)
      (by simpa only [add_zero] using hev.map_mem hx)
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hev.leibniz ha b, koszulSign_zero_left, one_smul, mul_add, ← mul_assoc, ← mul_assoc,
      IsSuperCommutative.mul_comm_koszul (polyExtOddGen_mem_one R) ha]
    rcases Int.units_eq_one_or (koszulSign 1 i) with h | h <;>
      simp [h, mul_assoc]

/-- The square of the odd supercontact vector field `D = ∂_ξ + ξ ∂_x` equals `∂_x`:
`D ∘ₗ D = polyExtEvenDeriv R`. -/
@[simp, grind =]
theorem polyExtContactDeriv_comp_self :
    (polyExtContactDeriv R).comp (polyExtContactDeriv R) = polyExtEvenDeriv R := by
  refine TensorProduct.ext (LinearMap.ext fun p ↦ LinearMap.ext fun w ↦ ?_)
  change polyExtContactDeriv R (polyExtContactDeriv R (p ⊗ₜ[R] w)) =
    polyExtEvenDeriv R (p ⊗ₜ[R] w)
  rw [polyExtContactDeriv_tmul, map_add, polyExtContactDeriv_tmul, polyExtContactDeriv_tmul]
  have hcc : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R))
      (LinearMap.id : R →ₗ[R] R)
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R))
        (LinearMap.id : R →ₗ[R] R) w) = 0 :=
    CliffordAlgebra.contractLeft_contractLeft _ w
  have hii : ExteriorAlgebra.ι R (1 : R) * (ExteriorAlgebra.ι R (1 : R) * w) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have hanticomm : ExteriorAlgebra.ι R (1 : R) *
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R)) (LinearMap.id : R →ₗ[R] R) w +
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R)) (LinearMap.id : R →ₗ[R] R)
        (ExteriorAlgebra.ι R (1 : R) * w) = w := by
    rw [CliffordAlgebra.contractLeft_ι_mul, LinearMap.id_apply, one_smul]
    abel
  rw [hcc, hii, TensorProduct.tmul_zero, TensorProduct.tmul_zero, zero_add, add_zero,
    ← TensorProduct.tmul_add, hanticomm, polyExtEvenDeriv_tmul]

/-- The odd self-supercommutator of `D = ∂_ξ + ξ ∂_x` is `[D, D]_s = 2 • ∂_x`. -/
theorem supercommutator_polyExtContactDeriv_self :
    supercommutator 1 1 (polyExtContactDeriv R) (polyExtContactDeriv R) =
      2 • polyExtEvenDeriv R := by
  rw [supercommutator_one_self_linearMap, polyExtContactDeriv_comp_self]

/-- The rank-`(0|1)` odd superderivation distribution spanned by `D = ∂_ξ + ξ ∂_x` on
`PolyExtAlgebra R`. -/
def polyExtContactDistribution :
    ZMod 2 → Submodule R (PolyExtAlgebra R →ₗ[R] PolyExtAlgebra R)
  | 0 => ⊥
  | 1 => Submodule.span R {polyExtContactDeriv R}

/-- Even component of `polyExtContactDistribution R`. -/
@[simp, grind =]
theorem polyExtContactDistribution_zero : polyExtContactDistribution R 0 = ⊥ := rfl

/-- Odd component of `polyExtContactDistribution R`. -/
@[simp, grind =]
theorem polyExtContactDistribution_one :
    polyExtContactDistribution R 1 = Submodule.span R {polyExtContactDeriv R} := rfl

/-- Every piece of `polyExtContactDistribution R` consists of homogeneous superderivations. -/
theorem polyExtContactDistribution_le_superderivationSubmodule (d : ZMod 2) :
    polyExtContactDistribution R d ≤ superderivationSubmodule (polyExtGrading R) d := by
  rcases eq_zero_or_eq_one d with rfl | rfl
  · exact bot_le
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((mem_superderivationSubmodule_iff).mpr (isSuperderivation_polyExtContactDeriv R)))

/-- When `(2 : R) ≠ 0`, `2 • polyExtEvenDeriv R` is nonzero. -/
theorem two_nsmul_polyExtEvenDeriv_ne_zero (h2 : (2 : R) ≠ 0) :
    2 • polyExtEvenDeriv R ≠ 0 := fun h ↦ by
  have h1 : (2 • polyExtEvenDeriv R) (polyExtEvenGen R) =
      algebraMap R (PolyExtAlgebra R) 2 := by
    rw [LinearMap.smul_apply, polyExtEvenGen, polyExtEvenDeriv_tmul, Polynomial.derivative_X,
      ← Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one, two_smul, two_smul]
  have hev := congrArg (polyExtAugmentation R)
    ((LinearMap.congr_fun h (polyExtEvenGen R)).symm.trans h1)
  rw [LinearMap.zero_apply, map_zero, AlgHom.commutes] at hev
  exact h2 hev.symm

/-- When `(2 : R) ≠ 0`, `2 • polyExtEvenDeriv R` does not lie in `Submodule.span R {D}`. -/
theorem two_nsmul_polyExtEvenDeriv_notMem_span (h2 : (2 : R) ≠ 0) :
    2 • polyExtEvenDeriv R ∉ Submodule.span R {polyExtContactDeriv R} := by
  rintro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hodd : polyExtContactDeriv R (polyExtOddGen R) = 1 := by
    rw [polyExtOddGen, polyExtContactDeriv_tmul, CliffordAlgebra.contractLeft_ι,
      LinearMap.id_apply, map_one, Polynomial.derivative_one, TensorProduct.zero_tmul, add_zero]
    rfl
  have hev_odd : (2 • polyExtEvenDeriv R) (polyExtOddGen R) = 0 := by
    rw [LinearMap.smul_apply, polyExtOddGen, polyExtEvenDeriv_tmul, Polynomial.derivative_one,
      TensorProduct.zero_tmul, smul_zero]
  have heval := congrArg (polyExtAugmentation R) (LinearMap.congr_fun hc (polyExtOddGen R))
  rw [LinearMap.smul_apply, hodd, hev_odd, map_zero, ← Algebra.algebraMap_eq_smul_one,
    AlgHom.commutes] at heval
  subst heval
  rw [zero_smul] at hc
  exact two_nsmul_polyExtEvenDeriv_ne_zero R h2 hc.symm

/-- **Non-Involutive Odd Superderivation Distribution Witness**: on `R[x] ⊗[R] ExteriorAlgebra R R`
with `(2 : R) ≠ 0` (in particular over `ℝ`), the odd superderivation `D = ∂_ξ + ξ ∂_x` generates a
`(0|1)`-dimensional superderivation distribution `polyExtContactDistribution R` that is not
involutive, because `[D, D]_s = 2 D² = 2 ∂_x ∉ 𝒟 0`. -/
theorem not_isInvolutiveSuperderivationDistribution_polyExtContact (h2 : (2 : R) ≠ 0) :
    ¬ IsInvolutiveSuperderivationDistribution (polyExtGrading R) (polyExtContactDistribution R) :=
  not_isInvolutiveSuperderivationDistribution_of_odd_sq_not_mem
    (Submodule.subset_span rfl)
    (by
      rw [polyExtContactDeriv_comp_self]
      change 2 • polyExtEvenDeriv R ∉ (⊥ : Submodule R (PolyExtAlgebra R →ₗ[R] PolyExtAlgebra R))
      rw [Submodule.mem_bot]
      exact two_nsmul_polyExtEvenDeriv_ne_zero R h2)

/-- Over `ℝ`, `D = ∂_ξ + ξ ∂_x` on `ℝ[x] ⊗[ℝ] ExteriorAlgebra ℝ ℝ` is an odd superderivation whose
odd self-supercommutator `2 D² = 2 ∂_x` lies outside `span ℝ {D}` and whose `(0|1)`-distribution
is non-involutive. -/
theorem real_polyExtContact_witness :
    IsSuperderivation (polyExtGrading ℝ) 1 (polyExtContactDeriv ℝ) ∧
      supercommutator 1 1 (polyExtContactDeriv ℝ) (polyExtContactDeriv ℝ) ∉
        Submodule.span ℝ {polyExtContactDeriv ℝ} ∧
      ¬ IsInvolutiveSuperderivationDistribution (polyExtGrading ℝ)
        (polyExtContactDistribution ℝ) :=
  ⟨isSuperderivation_polyExtContactDeriv ℝ,
    by
      rw [supercommutator_polyExtContactDeriv_self]
      exact two_nsmul_polyExtEvenDeriv_notMem_span ℝ two_ne_zero,
    not_isInvolutiveSuperderivationDistribution_polyExtContact ℝ two_ne_zero⟩

/-- The `(1|2)`-dimensional super-Heisenberg distribution on `PolyExtAlgebra R`, spanned by `∂_x`
in degree `0` and `{∂_ξ, ξ ∂_x}` in degree `1`. -/
def polyExtHeisenbergDistribution :
    ZMod 2 → Submodule R (PolyExtAlgebra R →ₗ[R] PolyExtAlgebra R)
  | 0 => Submodule.span R {polyExtEvenDeriv R}
  | 1 => Submodule.span R {polyExtOddDeriv R,
      (LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R)}

/-- Even component of `polyExtHeisenbergDistribution R`. -/
@[simp, grind =]
theorem polyExtHeisenbergDistribution_zero :
    polyExtHeisenbergDistribution R 0 = Submodule.span R {polyExtEvenDeriv R} := rfl

/-- Odd component of `polyExtHeisenbergDistribution R`. -/
@[simp, grind =]
theorem polyExtHeisenbergDistribution_one :
    polyExtHeisenbergDistribution R 1 = Submodule.span R {polyExtOddDeriv R,
      (LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R)} := rfl

/-- Positive nontrivial witness: the `(1|2)`-dimensional super-Heisenberg distribution
`polyExtHeisenbergDistribution R` is an involutive superderivation distribution on
`R[x] ⊗[R] ExteriorAlgebra R R`. -/
theorem isInvolutiveSuperderivationDistribution_polyExtHeisenberg :
    IsInvolutiveSuperderivationDistribution (polyExtGrading R)
      (polyExtHeisenbergDistribution R) := by
  have hQ₂ : IsSuperderivation (polyExtGrading R) 1
      ((LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R)) := by
    have hD := isSuperderivation_polyExtContactDeriv R
    have hQ₁ := isSuperderivation_polyExtOddDeriv R
    simpa [polyExtContactDeriv] using hD.sub hQ₁
  have hX₀Q₁ : supercommutator 0 1 (polyExtEvenDeriv R) (polyExtOddDeriv R) = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul p w => simp
    | add _ _ hz₁ hz₂ =>
      simp only [supercommutator_linearMap_apply, koszulSign_zero_left, one_smul, map_add,
        LinearMap.zero_apply, sub_eq_zero] at hz₁ hz₂ ⊢
      simp only [hz₁, hz₂, sub_self]
  have hX₀Q₂ : supercommutator 0 1 (polyExtEvenDeriv R)
      ((LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R)) = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul p w =>
      simp [polyExtOddGen, Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ hz₁ hz₂ =>
      simp only [supercommutator_linearMap_apply, koszulSign_zero_left, one_smul, map_add,
        LinearMap.zero_apply, sub_eq_zero] at hz₁ hz₂ ⊢
      simp only [hz₁, hz₂, sub_self]
  have hQ₁Q₁ : supercommutator 1 1 (polyExtOddDeriv R) (polyExtOddDeriv R) = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul p w =>
      simp [CliffordAlgebra.contractLeft_contractLeft]
    | add _ _ hz₁ hz₂ =>
      simp only [supercommutator_linearMap_apply, koszulSign_one_one, Units.neg_smul, one_smul,
        sub_neg_eq_add, map_add, LinearMap.zero_apply] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂, add_zero]
  have hQ₂Q₂ : supercommutator 1 1
      ((LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R))
      ((LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R)) = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul p w =>
      have hii : ExteriorAlgebra.ι R (1 : R) * (ExteriorAlgebra.ι R (1 : R) * w) = 0 := by
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      simp [polyExtOddGen, Algebra.TensorProduct.tmul_mul_tmul, hii]
    | add _ _ hz₁ hz₂ =>
      simp only [supercommutator_linearMap_apply, koszulSign_one_one, Units.neg_smul, one_smul,
        sub_neg_eq_add, map_add, LinearMap.zero_apply] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂, add_zero]
  have hQ₁Q₂ : supercommutator 1 1 (polyExtOddDeriv R)
      ((LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R)) =
      polyExtEvenDeriv R := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul p w =>
      have hanticomm : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R R))
          (LinearMap.id : R →ₗ[R] R) (ExteriorAlgebra.ι R (1 : R) * w) +
          ExteriorAlgebra.ι R (1 : R) * CliffordAlgebra.contractLeft
            (Q := (0 : QuadraticForm R R)) (LinearMap.id : R →ₗ[R] R) w = w := by
        rw [CliffordAlgebra.contractLeft_ι_mul, LinearMap.id_apply, one_smul]
        abel
      simp [polyExtOddGen, Algebra.TensorProduct.tmul_mul_tmul,
        ← TensorProduct.tmul_add, hanticomm]
    | add _ _ hz₁ hz₂ =>
      simp only [supercommutator_linearMap_apply, koszulSign_one_one, Units.neg_smul, one_smul,
        sub_neg_eq_add, map_add] at hz₁ hz₂ ⊢
      rw [← hz₁, ← hz₂]
  have hQ₂Q₁ : supercommutator 1 1
      ((LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R))
      (polyExtOddDeriv R) = polyExtEvenDeriv R := by
    rw [supercommutator_skew 1 1 _ (polyExtOddDeriv R), hQ₁Q₂, koszulSign_one_one,
      Units.neg_smul, one_smul, neg_neg]
  have hX₀X₀ : supercommutator 0 0 (polyExtEvenDeriv R) (polyExtEvenDeriv R) = 0 := by
    ext z; simp
  refine ⟨fun d ↦ ?_, fun i j D₁ D₂ hD₁ hD₂ ↦ ?_⟩
  · rcases eq_zero_or_eq_one d with rfl | rfl
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((mem_superderivationSubmodule_iff).mpr (isSuperderivation_polyExtEvenDeriv R)))
    · refine Submodule.span_le.mpr ?_
      rintro _ (rfl | rfl)
      · exact (mem_superderivationSubmodule_iff).mpr (isSuperderivation_polyExtOddDeriv R)
      · exact (mem_superderivationSubmodule_iff).mpr hQ₂
  · have hmem1 : ∀ A ∈ polyExtHeisenbergDistribution R 1, ∀ B ∈ polyExtHeisenbergDistribution R 1,
        supercommutator 1 1 A B ∈ polyExtHeisenbergDistribution R 0 := by
      intro A hA B hB
      obtain ⟨a₁, a₂, rfl⟩ := Submodule.mem_span_pair.mp hA
      obtain ⟨b₁, b₂, rfl⟩ := Submodule.mem_span_pair.mp hB
      rw [supercommutator_add_left, supercommutator_add_right, supercommutator_add_right,
        supercommutator_smul_left, supercommutator_smul_left, supercommutator_smul_left,
        supercommutator_smul_left, supercommutator_smul_right, supercommutator_smul_right,
        supercommutator_smul_right, supercommutator_smul_right,
        hQ₁Q₁, hQ₁Q₂, hQ₂Q₁, hQ₂Q₂]
      simp only [smul_zero, zero_add, add_zero]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a₁
          (Submodule.smul_mem (polyExtHeisenbergDistribution R 0) b₂ (Submodule.subset_span rfl)))
        (Submodule.smul_mem _ a₂
          (Submodule.smul_mem (polyExtHeisenbergDistribution R 0) b₁ (Submodule.subset_span rfl)))
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hD₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hD₂
      rw [supercommutator_smul_left, supercommutator_smul_right, hX₀X₀, smul_zero, smul_zero]
      exact zero_mem _
    · obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hD₁
      obtain ⟨b₁, b₂, rfl⟩ := Submodule.mem_span_pair.mp hD₂
      rw [supercommutator_add_right, supercommutator_smul_left, supercommutator_smul_left,
        supercommutator_smul_right, supercommutator_smul_right, hX₀Q₁, hX₀Q₂]
      simp only [smul_zero, add_zero]
      exact zero_mem _
    · obtain ⟨a₁, a₂, rfl⟩ := Submodule.mem_span_pair.mp hD₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hD₂
      have hQ₁X₀ : supercommutator 1 0 (polyExtOddDeriv R) (polyExtEvenDeriv R) = 0 := by
        rw [supercommutator_skew 1 0 _ (polyExtEvenDeriv R), hX₀Q₁, smul_zero, neg_zero]
      have hQ₂X₀ : supercommutator 1 0
          ((LinearMap.mulLeft R (polyExtOddGen R)).comp (polyExtEvenDeriv R))
          (polyExtEvenDeriv R) = 0 := by
        rw [supercommutator_skew 1 0 _ (polyExtEvenDeriv R), hX₀Q₂, smul_zero, neg_zero]
      rw [supercommutator_add_left, supercommutator_smul_left, supercommutator_smul_left,
        supercommutator_smul_right, supercommutator_smul_right,
        hQ₁X₀, hQ₂X₀, smul_zero, smul_zero, add_zero, smul_zero]
      exact zero_mem _
    · exact hmem1 D₁ hD₁ D₂ hD₂

end SuperContactWitness

end Superalgebra
