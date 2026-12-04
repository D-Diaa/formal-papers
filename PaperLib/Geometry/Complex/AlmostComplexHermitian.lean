module

public import PaperLib.Topology.Maps.ProperFiber
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Coordinates
public import TauCeti.Geometry.Symplectic.Complex.Complexification
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Complexified Projections, `J`-Hermitian Metrics, and Almost Complex Regularity

This module develops the linear-algebraic and differential-geometric foundations of almost complex
structures and parametric families `{J_t}_{t ∈ T}` on smooth manifolds:

1. **Complexified `(1,0)` and `(0,1)` projections (`proj10`, `proj01`)**: complementary `ℂ`-linear
   idempotents on `ℂ ⊗[ℝ] V` projecting onto the `+i` and `-i` eigenspaces of the complexified
   almost complex structure, intertwined by complex conjugation `TauCeti.tmulConj`.
2. **`J`-Hermitian inner products (`complexifiedMetric`, `jHermitianInner`, `jHermitianNormSq`)**:
   the canonical Hermitian inner product on `ℂ ⊗[ℝ] V` induced by an arbitrary real inner product
   `g` on `V`, its eigenspace orthogonality, Pythagorean real-coordinate norm formula,
   parallelogram identity, positive definiteness, and uniform norm comparability over compact
   parameter sets.
3. **Almost complex fields and parametric regularity (`AlmostComplexField`, `IsCrOn`, `IsHolderOn`,
   `IsFamilyCrOn`, `IsFamilyMapCrOn`)**: unified manifold carrier for almost complex structures at
   arbitrary spatial, Hölder, and parametric `C^{0,r}` regularity, together with `J`-holomorphic
   maps, `J`-biholomorphisms, pullback structures `F^* J`, formal integrability, and integrable
   complex manifold structures.
-/

@[expose] public section

namespace AlmostComplexGeometry

open Bundle Filter Function Metric Set Topology
open scoped Bundle ContDiff Manifold NNReal TensorProduct

section ComplexifiedProjections

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma complex_I_smul_I_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (w : M) :
    Complex.I • (Complex.I • w) = -w := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma baseChange_apply_apply (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    J.toLinearMap.baseChange ℂ (J.toLinearMap.baseChange ℂ u) = -u := by
  simpa using LinearMap.congr_fun J.baseChange_comp_self u

/-- The `(1,0)`-projection `π_{1,0}(u) = (u - i J_ℂ u) / 2` onto the `+i`-eigenspace of the
complexified almost complex structure `J` on `ℂ ⊗[ℝ] V`. -/
noncomputable def proj10 (J : TauCeti.AlmostComplexStructure V) :
    (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
  (2 : ℂ)⁻¹ • (LinearMap.id - Complex.I • J.toLinearMap.baseChange ℂ)

/-- Definitional unfolding of `proj10`. -/
theorem proj10_def (J : TauCeti.AlmostComplexStructure V) :
    proj10 J = (2 : ℂ)⁻¹ • (LinearMap.id - Complex.I • J.toLinearMap.baseChange ℂ) :=
  rfl

/-- Pointwise formula for `proj10`. -/
theorem proj10_apply (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    proj10 J u = (2 : ℂ)⁻¹ • (u - Complex.I • J.toLinearMap.baseChange ℂ u) :=
  rfl

/-- The `(0,1)`-projection `π_{0,1}(u) = (u + i J_ℂ u) / 2` onto the `-i`-eigenspace of the
complexified almost complex structure `J` on `ℂ ⊗[ℝ] V`. -/
noncomputable def proj01 (J : TauCeti.AlmostComplexStructure V) :
    (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
  (2 : ℂ)⁻¹ • (LinearMap.id + Complex.I • J.toLinearMap.baseChange ℂ)

/-- Definitional unfolding of `proj01`. -/
theorem proj01_def (J : TauCeti.AlmostComplexStructure V) :
    proj01 J = (2 : ℂ)⁻¹ • (LinearMap.id + Complex.I • J.toLinearMap.baseChange ℂ) :=
  rfl

/-- Pointwise formula for `proj01`. -/
theorem proj01_apply (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    proj01 J u = (2 : ℂ)⁻¹ • (u + Complex.I • J.toLinearMap.baseChange ℂ u) :=
  rfl

/-- `π_{1,0} + π_{0,1} = id` on `ℂ ⊗[ℝ] V`. -/
@[simp]
theorem proj10_add_proj01 (J : TauCeti.AlmostComplexStructure V) :
    proj10 J + proj01 J = LinearMap.id := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.id_apply, proj10_apply, proj01_apply]
  module

/-- Pointwise decomposition `u = π_{1,0}(u) + π_{0,1}(u)`. -/
@[simp]
theorem proj10_apply_add_proj01_apply (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    proj10 J u + proj01 J u = u :=
  LinearMap.congr_fun (proj10_add_proj01 J) u

/-- Action of `J_ℂ` on `π_{1,0}(u)`: `J_ℂ (π_{1,0} u) = i • π_{1,0} u`. -/
@[simp]
theorem baseChange_proj10 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    J.toLinearMap.baseChange ℂ (proj10 J u) = Complex.I • proj10 J u := by
  rw [proj10_apply, map_smul, map_sub, map_smul, baseChange_apply_apply]
  linear_combination (norm := module) Complex.I_mul_I • ((2 : ℂ)⁻¹ • J.toLinearMap.baseChange ℂ u)

/-- Action of `J_ℂ` on `π_{0,1}(u)`: `J_ℂ (π_{0,1} u) = -i • π_{0,1} u`. -/
@[simp]
theorem baseChange_proj01 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    J.toLinearMap.baseChange ℂ (proj01 J u) = -Complex.I • proj01 J u := by
  rw [proj01_apply, map_smul, map_add, map_smul, baseChange_apply_apply]
  linear_combination (norm := module) Complex.I_mul_I • ((2 : ℂ)⁻¹ • J.toLinearMap.baseChange ℂ u)

/-- Every `π_{1,0}(u)` belongs to the `+i`-eigenspace of `J_ℂ`. -/
theorem proj10_mem_eigenspace_I (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    proj10 J u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I := by
  rw [Module.End.mem_eigenspace_iff, baseChange_proj10]

/-- Every `π_{0,1}(u)` belongs to the `-i`-eigenspace of `J_ℂ`. -/
theorem proj01_mem_eigenspace_neg_I (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    proj01 J u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I) := by
  rw [Module.End.mem_eigenspace_iff, baseChange_proj01]

/-- `π_{1,0}` fixes `+i`-eigenvectors of `J_ℂ`. -/
theorem proj10_eq_self_of_mem_eigenspace_I {J : TauCeti.AlmostComplexStructure V} {u : ℂ ⊗[ℝ] V}
    (hu : u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I) :
    proj10 J u = u := by
  rw [Module.End.mem_eigenspace_iff] at hu
  rw [proj10_apply, hu, complex_I_smul_I_smul]
  module

/-- `π_{0,1}` annihilates `+i`-eigenvectors of `J_ℂ`. -/
theorem proj01_eq_zero_of_mem_eigenspace_I {J : TauCeti.AlmostComplexStructure V} {u : ℂ ⊗[ℝ] V}
    (hu : u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I) :
    proj01 J u = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hu
  rw [proj01_apply, hu, complex_I_smul_I_smul]
  module

/-- `π_{0,1}` fixes `-i`-eigenvectors of `J_ℂ`. -/
theorem proj01_eq_self_of_mem_eigenspace_neg_I {J : TauCeti.AlmostComplexStructure V}
    {u : ℂ ⊗[ℝ] V}
    (hu : u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I)) :
    proj01 J u = u := by
  rw [Module.End.mem_eigenspace_iff] at hu
  rw [proj01_apply, hu, neg_smul, smul_neg, complex_I_smul_I_smul, neg_neg]
  module

/-- `π_{1,0}` annihilates `-i`-eigenvectors of `J_ℂ`. -/
theorem proj10_eq_zero_of_mem_eigenspace_neg_I {J : TauCeti.AlmostComplexStructure V}
    {u : ℂ ⊗[ℝ] V}
    (hu : u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I)) :
    proj10 J u = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hu
  rw [proj10_apply, hu, neg_smul, smul_neg, complex_I_smul_I_smul, neg_neg]
  module

/-- Idempotence `π_{1,0} ∘ π_{1,0} = π_{1,0}`. -/
@[simp]
theorem proj10_comp_proj10 (J : TauCeti.AlmostComplexStructure V) :
    (proj10 J).comp (proj10 J) = proj10 J :=
  LinearMap.ext fun u ↦ proj10_eq_self_of_mem_eigenspace_I (proj10_mem_eigenspace_I J u)

/-- Idempotence `π_{0,1} ∘ π_{0,1} = π_{0,1}`. -/
@[simp]
theorem proj01_comp_proj01 (J : TauCeti.AlmostComplexStructure V) :
    (proj01 J).comp (proj01 J) = proj01 J :=
  LinearMap.ext fun u ↦ proj01_eq_self_of_mem_eigenspace_neg_I (proj01_mem_eigenspace_neg_I J u)

/-- Mutual annihilation `π_{1,0} ∘ π_{0,1} = 0`. -/
@[simp]
theorem proj10_comp_proj01 (J : TauCeti.AlmostComplexStructure V) :
    (proj10 J).comp (proj01 J) = 0 :=
  LinearMap.ext fun u ↦ proj10_eq_zero_of_mem_eigenspace_neg_I (proj01_mem_eigenspace_neg_I J u)

/-- Mutual annihilation `π_{0,1} ∘ π_{1,0} = 0`. -/
@[simp]
theorem proj01_comp_proj10 (J : TauCeti.AlmostComplexStructure V) :
    (proj01 J).comp (proj10 J) = 0 :=
  LinearMap.ext fun u ↦ proj01_eq_zero_of_mem_eigenspace_I (proj10_mem_eigenspace_I J u)

/-- Agreement of `proj10` on real vectors `1 ⊗ v` with `J.holomorphicPart`. -/
@[simp]
theorem proj10_one_tmul (J : TauCeti.AlmostComplexStructure V) (v : V) :
    proj10 J ((1 : ℂ) ⊗ₜ[ℝ] v) = J.holomorphicPart v := by
  simp [proj10_apply, TauCeti.AlmostComplexStructure.holomorphicPart_apply]

/-- Agreement of `proj01` on real vectors `1 ⊗ v` with `J.antiholomorphicPart`. -/
@[simp]
theorem proj01_one_tmul (J : TauCeti.AlmostComplexStructure V) (v : V) :
    proj01 J ((1 : ℂ) ⊗ₜ[ℝ] v) = J.antiholomorphicPart v := by
  simp [proj01_apply, TauCeti.AlmostComplexStructure.antiholomorphicPart_apply]

/-- Conjugation exchanges `π_{1,0}` and `π_{0,1}`: `conj (π_{1,0} u) = π_{0,1} (conj u)`. -/
@[simp]
theorem tmulConj_proj10 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    TauCeti.tmulConj V (proj10 J u) = proj01 J (TauCeti.tmulConj V u) := by
  rw [proj10_apply, proj01_apply, map_smulₛₗ, map_sub, map_smulₛₗ,
    TauCeti.tmulConj_baseChange, Complex.conj_I, map_inv₀, map_ofNat]
  module

/-- Conjugation exchanges `π_{0,1}` and `π_{1,0}`: `conj (π_{0,1} u) = π_{1,0} (conj u)`. -/
@[simp]
theorem tmulConj_proj01 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    TauCeti.tmulConj V (proj01 J u) = proj10 J (TauCeti.tmulConj V u) := by
  rw [proj01_apply, proj10_apply, map_smulₛₗ, map_add, map_smulₛₗ,
    TauCeti.tmulConj_baseChange, Complex.conj_I, map_inv₀, map_ofNat]
  module

/-- Real part of `π_{1,0}(u)` in terms of `realPart` and `imaginaryPart`. -/
theorem realPart_proj10 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    TauCeti.realPart V (proj10 J u) =
      (2⁻¹ : ℝ) • (TauCeti.realPart V u + J (TauCeti.imaginaryPart V u)) := by
  simp [proj10_apply, smul_add, sub_eq_add_neg]

/-- Imaginary part of `π_{1,0}(u)` in terms of `realPart` and `imaginaryPart`. -/
theorem imaginaryPart_proj10 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    TauCeti.imaginaryPart V (proj10 J u) =
      (2⁻¹ : ℝ) • (TauCeti.imaginaryPart V u - J (TauCeti.realPart V u)) := by
  simp [proj10_apply, sub_eq_add_neg]

/-- Real part of `π_{0,1}(u)` in terms of `realPart` and `imaginaryPart`. -/
theorem realPart_proj01 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    TauCeti.realPart V (proj01 J u) =
      (2⁻¹ : ℝ) • (TauCeti.realPart V u - J (TauCeti.imaginaryPart V u)) := by
  simp [proj01_apply, sub_eq_add_neg]

/-- Imaginary part of `π_{0,1}(u)` in terms of `realPart` and `imaginaryPart`. -/
theorem imaginaryPart_proj01 (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    TauCeti.imaginaryPart V (proj01 J u) =
      (2⁻¹ : ℝ) • (TauCeti.imaginaryPart V u + J (TauCeti.realPart V u)) := by
  simp [proj01_apply, smul_add]

end ComplexifiedProjections

section HermitianInnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Complex-bilinear extension `g_ℂ : (ℂ ⊗[ℝ] V) × (ℂ ⊗[ℝ] V) → ℂ` of the real inner product on
`V`. -/
noncomputable def complexifiedMetric (u w : ℂ ⊗[ℝ] V) : ℂ :=
  ((inner ℝ (TauCeti.realPart V u) (TauCeti.realPart V w) -
      inner ℝ (TauCeti.imaginaryPart V u) (TauCeti.imaginaryPart V w) : ℝ) : ℂ) +
    Complex.I *
      ((inner ℝ (TauCeti.realPart V u) (TauCeti.imaginaryPart V w) +
          inner ℝ (TauCeti.imaginaryPart V u) (TauCeti.realPart V w) : ℝ) : ℂ)

/-- Definitional unfolding of `complexifiedMetric`. -/
theorem complexifiedMetric_def (u w : ℂ ⊗[ℝ] V) :
    complexifiedMetric u w =
      ((inner ℝ (TauCeti.realPart V u) (TauCeti.realPart V w) -
          inner ℝ (TauCeti.imaginaryPart V u) (TauCeti.imaginaryPart V w) : ℝ) : ℂ) +
        Complex.I *
          ((inner ℝ (TauCeti.realPart V u) (TauCeti.imaginaryPart V w) +
              inner ℝ (TauCeti.imaginaryPart V u) (TauCeti.realPart V w) : ℝ) : ℂ) :=
  rfl

/-- Diagonal identity `g_ℂ(u, conj u) = ‖Re u‖² + ‖Im u‖²`. -/
theorem complexifiedMetric_tmulConj_self (u : ℂ ⊗[ℝ] V) :
    complexifiedMetric u (TauCeti.tmulConj V u) =
      ((‖TauCeti.realPart V u‖ ^ 2 + ‖TauCeti.imaginaryPart V u‖ ^ 2 : ℝ) : ℂ) := by
  simp [complexifiedMetric, sub_eq_add_neg, real_inner_comm]

/-- The `J`-Hermitian inner product `⟨u, v⟩_J = g_ℂ(u_{1,0}, v̄_{1,0}) + g_ℂ(u_{0,1}, v̄_{0,1})` on
`ℂ ⊗[ℝ] V` determined by the real inner product on `V` and an almost complex structure `J`. -/
noncomputable def jHermitianInner (J : TauCeti.AlmostComplexStructure V)
    (u v : ℂ ⊗[ℝ] V) : ℂ :=
  complexifiedMetric (proj10 J u) (TauCeti.tmulConj V (proj10 J v)) +
    complexifiedMetric (proj01 J u) (TauCeti.tmulConj V (proj01 J v))

/-- Definitional unfolding of `jHermitianInner`. -/
theorem jHermitianInner_def (J : TauCeti.AlmostComplexStructure V) (u v : ℂ ⊗[ℝ] V) :
    jHermitianInner J u v =
      complexifiedMetric (proj10 J u) (TauCeti.tmulConj V (proj10 J v)) +
        complexifiedMetric (proj01 J u) (TauCeti.tmulConj V (proj01 J v)) :=
  rfl

/-- Squared `J`-norm `‖u‖_J² = Re ⟨u, u⟩_J` on `ℂ ⊗[ℝ] V`. -/
noncomputable def jHermitianNormSq (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) : ℝ :=
  (jHermitianInner J u u).re

/-- Definitional unfolding of `jHermitianNormSq`. -/
theorem jHermitianNormSq_def (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    jHermitianNormSq J u = (jHermitianInner J u u).re :=
  rfl

private lemma complexifiedMetric_tmulConj_add_left (x₁ x₂ y : ℂ ⊗[ℝ] V) :
    complexifiedMetric (x₁ + x₂) (TauCeti.tmulConj V y) =
      complexifiedMetric x₁ (TauCeti.tmulConj V y) +
        complexifiedMetric x₂ (TauCeti.tmulConj V y) := by
  simp only [complexifiedMetric, map_add, inner_add_left, TauCeti.realPart_tmulConj,
    TauCeti.imaginaryPart_tmulConj, inner_neg_right]
  push_cast
  ring

private lemma complexifiedMetric_tmulConj_smul_left (c : ℂ) (x y : ℂ ⊗[ℝ] V) :
    complexifiedMetric (c • x) (TauCeti.tmulConj V y) =
      c * complexifiedMetric x (TauCeti.tmulConj V y) := by
  apply Complex.ext <;>
    simp [complexifiedMetric, inner_sub_left, inner_add_left, inner_smul_left, inner_neg_right] <;>
    ring

private lemma conj_complexifiedMetric_tmulConj (x y : ℂ ⊗[ℝ] V) :
    starRingEnd ℂ (complexifiedMetric x (TauCeti.tmulConj V y)) =
      complexifiedMetric y (TauCeti.tmulConj V x) := by
  apply Complex.ext <;>
    simp [complexifiedMetric, inner_neg_right, real_inner_comm]

private lemma complexifiedMetric_tmulConj_smul_right (c : ℂ) (x y : ℂ ⊗[ℝ] V) :
    complexifiedMetric x (TauCeti.tmulConj V (c • y)) =
      starRingEnd ℂ c * complexifiedMetric x (TauCeti.tmulConj V y) := by
  rw [← conj_complexifiedMetric_tmulConj, complexifiedMetric_tmulConj_smul_left, map_mul,
    conj_complexifiedMetric_tmulConj]

/-- Complex linearity of `jHermitianInner` in its first argument (addition). -/
theorem jHermitianInner_add_left (J : TauCeti.AlmostComplexStructure V) (u₁ u₂ v : ℂ ⊗[ℝ] V) :
    jHermitianInner J (u₁ + u₂) v = jHermitianInner J u₁ v + jHermitianInner J u₂ v := by
  simp only [jHermitianInner, map_add, complexifiedMetric_tmulConj_add_left]
  ring

/-- Complex linearity of `jHermitianInner` in its first argument (scalar multiplication). -/
theorem jHermitianInner_smul_left (J : TauCeti.AlmostComplexStructure V) (c : ℂ)
    (u v : ℂ ⊗[ℝ] V) :
    jHermitianInner J (c • u) v = c * jHermitianInner J u v := by
  simp only [jHermitianInner, map_smul, complexifiedMetric_tmulConj_smul_left]
  ring

/-- Hermitian conjugate-symmetry `conj ⟨u, v⟩_J = ⟨v, u⟩_J`. -/
theorem conj_jHermitianInner (J : TauCeti.AlmostComplexStructure V) (u v : ℂ ⊗[ℝ] V) :
    starRingEnd ℂ (jHermitianInner J u v) = jHermitianInner J v u := by
  simp only [jHermitianInner, map_add, conj_complexifiedMetric_tmulConj]

/-- Conjugate-linearity of `jHermitianInner` in its second argument (addition). -/
theorem jHermitianInner_add_right (J : TauCeti.AlmostComplexStructure V) (u v₁ v₂ : ℂ ⊗[ℝ] V) :
    jHermitianInner J u (v₁ + v₂) = jHermitianInner J u v₁ + jHermitianInner J u v₂ := by
  rw [← conj_jHermitianInner, jHermitianInner_add_left, map_add, conj_jHermitianInner,
    conj_jHermitianInner]

/-- Conjugate-linearity of `jHermitianInner` in its second argument (scalar multiplication). -/
theorem jHermitianInner_smul_right (J : TauCeti.AlmostComplexStructure V) (c : ℂ)
    (u v : ℂ ⊗[ℝ] V) :
    jHermitianInner J u (c • v) = starRingEnd ℂ c * jHermitianInner J u v := by
  rw [← conj_jHermitianInner, jHermitianInner_smul_left, map_mul, conj_jHermitianInner]

/-- Orthogonality of the `+i` and `-i` eigenspaces `H` and `H̄` under `⟨·, ·⟩_J`. -/
theorem jHermitianInner_orthogonal_eigenspaces {J : TauCeti.AlmostComplexStructure V}
    {u v : ℂ ⊗[ℝ] V}
    (hu : u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I)
    (hv : v ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I)) :
    jHermitianInner J u v = 0 := by
  have hu01 : proj01 J u = 0 := proj01_eq_zero_of_mem_eigenspace_I hu
  have hv10 : proj10 J v = 0 := proj10_eq_zero_of_mem_eigenspace_neg_I hv
  simp [jHermitianInner, hu01, hv10, complexifiedMetric]

/-- On the `+i`-eigenspace `H`, `⟨J_ℂ u, v⟩_J = i ⟨u, v⟩_J`. -/
theorem jHermitianInner_baseChange_left_of_mem_I {J : TauCeti.AlmostComplexStructure V}
    {u : ℂ ⊗[ℝ] V} (hu : u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) Complex.I)
    (v : ℂ ⊗[ℝ] V) :
    jHermitianInner J (J.toLinearMap.baseChange ℂ u) v = Complex.I * jHermitianInner J u v := by
  rw [Module.End.mem_eigenspace_iff.mp hu, jHermitianInner_smul_left]

/-- On the `-i`-eigenspace `H̄`, `⟨J_ℂ u, v⟩_J = -i ⟨u, v⟩_J`. -/
theorem jHermitianInner_baseChange_left_of_mem_neg_I {J : TauCeti.AlmostComplexStructure V}
    {u : ℂ ⊗[ℝ] V} (hu : u ∈ Module.End.eigenspace (J.toLinearMap.baseChange ℂ) (-Complex.I))
    (v : ℂ ⊗[ℝ] V) :
    jHermitianInner J (J.toLinearMap.baseChange ℂ u) v = -Complex.I * jHermitianInner J u v := by
  rw [Module.End.mem_eigenspace_iff.mp hu, jHermitianInner_smul_left, neg_mul]

/-- The complexified almost complex structure `J_ℂ` is unitary for `⟨·, ·⟩_J`. -/
theorem jHermitianInner_baseChange_isometry (J : TauCeti.AlmostComplexStructure V)
    (u v : ℂ ⊗[ℝ] V) :
    jHermitianInner J (J.toLinearMap.baseChange ℂ u) (J.toLinearMap.baseChange ℂ v) =
      jHermitianInner J u v := by
  have h10 : ∀ w, proj10 J (J.toLinearMap.baseChange ℂ w) = Complex.I • proj10 J w := fun w ↦ by
    conv_lhs => rw [← proj10_apply_add_proj01_apply J w]
    rw [map_add, baseChange_proj10, baseChange_proj01, map_add, map_smul, neg_smul, map_neg,
      map_smul, proj10_eq_self_of_mem_eigenspace_I (proj10_mem_eigenspace_I J w),
      proj10_eq_zero_of_mem_eigenspace_neg_I (proj01_mem_eigenspace_neg_I J w)]
    simp
  have h01 : ∀ w, proj01 J (J.toLinearMap.baseChange ℂ w) = -Complex.I • proj01 J w := fun w ↦ by
    conv_lhs => rw [← proj10_apply_add_proj01_apply J w]
    rw [map_add, baseChange_proj10, baseChange_proj01, map_add, map_smul, neg_smul, map_neg,
      map_smul, proj01_eq_zero_of_mem_eigenspace_I (proj10_mem_eigenspace_I J w),
      proj01_eq_self_of_mem_eigenspace_neg_I (proj01_mem_eigenspace_neg_I J w)]
    simp
  rw [jHermitianInner, jHermitianInner, h10, h10, h01, h01,
    complexifiedMetric_tmulConj_smul_left, complexifiedMetric_tmulConj_smul_right,
    complexifiedMetric_tmulConj_smul_left, complexifiedMetric_tmulConj_smul_right,
    map_neg, Complex.conj_I, neg_neg]
  linear_combination -Complex.I_mul_I *
    (complexifiedMetric (proj10 J u) (TauCeti.tmulConj V (proj10 J v)) +
      complexifiedMetric (proj01 J u) (TauCeti.tmulConj V (proj01 J v)))

/-- Pythagorean decomposition `⟨u, u⟩_J = ‖Re u_{1,0}‖² + ‖Im u_{1,0}‖² + ‖Re u_{0,1}‖² +
‖Im u_{0,1}‖²`. -/
theorem jHermitianInner_self_eq_norm_sq (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    jHermitianInner J u u =
      ((‖TauCeti.realPart V (proj10 J u)‖ ^ 2 + ‖TauCeti.imaginaryPart V (proj10 J u)‖ ^ 2 +
          ‖TauCeti.realPart V (proj01 J u)‖ ^ 2 +
          ‖TauCeti.imaginaryPart V (proj01 J u)‖ ^ 2 : ℝ) : ℂ) := by
  rw [jHermitianInner, complexifiedMetric_tmulConj_self, complexifiedMetric_tmulConj_self]
  push_cast
  ring

/-- Formula for `jHermitianNormSq` as the four-term sum of squared real/imaginary parts. -/
theorem jHermitianNormSq_eq_four_squares (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    jHermitianNormSq J u =
      ‖TauCeti.realPart V (proj10 J u)‖ ^ 2 + ‖TauCeti.imaginaryPart V (proj10 J u)‖ ^ 2 +
        ‖TauCeti.realPart V (proj01 J u)‖ ^ 2 + ‖TauCeti.imaginaryPart V (proj01 J u)‖ ^ 2 := by
  rw [jHermitianNormSq, jHermitianInner_self_eq_norm_sq, Complex.ofReal_re]

/-- Parallelogram identity expressing `‖u‖_J²` directly in terms of `Re u`, `Im u`, `J (Re u)`, and
`J (Im u)`: `‖u‖_J² = (‖Re u‖² + ‖J (Re u)‖² + ‖Im u‖² + ‖J (Im u)‖²) / 2`. -/
theorem jHermitianNormSq_eq_parallelogram (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    jHermitianNormSq J u =
      (‖TauCeti.realPart V u‖ ^ 2 + ‖J (TauCeti.realPart V u)‖ ^ 2 +
          ‖TauCeti.imaginaryPart V u‖ ^ 2 + ‖J (TauCeti.imaginaryPart V u)‖ ^ 2) / 2 := by
  rw [jHermitianNormSq_eq_four_squares, realPart_proj10, imaginaryPart_proj10, realPart_proj01,
    imaginaryPart_proj01]
  have hpar : ∀ a b : V,
      ‖(2⁻¹ : ℝ) • (a + b)‖ ^ 2 + ‖(2⁻¹ : ℝ) • (a - b)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    intro a b
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, ← mul_add]
    have hp := parallelogram_law_with_norm ℝ a b
    have hp' : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      simpa [sq] using hp
    rw [hp']
    ring
  have h1 := hpar (TauCeti.realPart V u) (J (TauCeti.imaginaryPart V u))
  have h2 := hpar (TauCeti.imaginaryPart V u) (J (TauCeti.realPart V u))
  linarith

/-- Nonnegativity `0 ≤ ‖u‖_J²`. -/
theorem jHermitianNormSq_nonneg (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    0 ≤ jHermitianNormSq J u := by
  rw [jHermitianNormSq_eq_four_squares]
  positivity

/-- Positive definiteness: `⟨u, u⟩_J = 0 ↔ u = 0`. -/
@[simp]
theorem jHermitianInner_self_eq_zero_iff (J : TauCeti.AlmostComplexStructure V) (u : ℂ ⊗[ℝ] V) :
    jHermitianInner J u u = 0 ↔ u = 0 := by
  rw [jHermitianInner_self_eq_norm_sq, Complex.ofReal_eq_zero]
  constructor
  · intro h
    have hr1 : ‖TauCeti.realPart V (proj10 J u)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖TauCeti.realPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.realPart V (proj01 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj01 J u)‖]
    have hi1 : ‖TauCeti.imaginaryPart V (proj10 J u)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖TauCeti.realPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.realPart V (proj01 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj01 J u)‖]
    have hr2 : ‖TauCeti.realPart V (proj01 J u)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖TauCeti.realPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.realPart V (proj01 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj01 J u)‖]
    have hi2 : ‖TauCeti.imaginaryPart V (proj01 J u)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖TauCeti.realPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj10 J u)‖,
        sq_nonneg ‖TauCeti.realPart V (proj01 J u)‖,
        sq_nonneg ‖TauCeti.imaginaryPart V (proj01 J u)‖]
    have hp10 : proj10 J u = 0 := TauCeti.complexification_ext
      (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hr1))
      (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hi1))
    have hp01 : proj01 J u = 0 := TauCeti.complexification_ext
      (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hr2))
      (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hi2))
    rw [← proj10_apply_add_proj01_apply J u, hp10, hp01, add_zero]
  · rintro rfl
    simp

/-- Algebraic `TauCeti.AlmostComplexStructure` induced by a continuous `ℝ`-linear operator
`A : V →L[ℝ] V` satisfying `A ∘ A = -id`. -/
def almostComplexOfCLM {A : V →L[ℝ] V}
    (hA : A.comp A = -ContinuousLinearMap.id ℝ V) :
    TauCeti.AlmostComplexStructure V where
  toLinearMap := A.toLinearMap
  square_neg := LinearMap.ext fun v ↦ DFunLike.congr_fun hA v

@[simp]
theorem almostComplexOfCLM_apply {A : V →L[ℝ] V}
    (hA : A.comp A = -ContinuousLinearMap.id ℝ V) (v : V) :
    almostComplexOfCLM hA v = A v :=
  rfl

/-- Two-sided operator-norm bounds for `jHermitianNormSq` associated with `A : V →L[ℝ] V`
satisfying `A ∘ A = -id`. -/
theorem jHermitianNormSq_bounds_of_clm {A : V →L[ℝ] V}
    (hA : A.comp A = -ContinuousLinearMap.id ℝ V) (u : ℂ ⊗[ℝ] V) :
    (‖TauCeti.realPart V u‖ ^ 2 + ‖TauCeti.imaginaryPart V u‖ ^ 2) / 2 ≤
        jHermitianNormSq (almostComplexOfCLM hA) u ∧
      jHermitianNormSq (almostComplexOfCLM hA) u ≤
        ((1 + ‖A‖ ^ 2) / 2) *
          (‖TauCeti.realPart V u‖ ^ 2 + ‖TauCeti.imaginaryPart V u‖ ^ 2) := by
  rw [jHermitianNormSq_eq_parallelogram, almostComplexOfCLM_apply, almostComplexOfCLM_apply]
  have hJr : ‖A (TauCeti.realPart V u)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖TauCeti.realPart V u‖ ^ 2 := by
    have hle : ‖A (TauCeti.realPart V u)‖ ≤ ‖A‖ * ‖TauCeti.realPart V u‖ := A.le_opNorm _
    nlinarith [norm_nonneg (A (TauCeti.realPart V u)), norm_nonneg A,
      norm_nonneg (TauCeti.realPart V u)]
  have hJi : ‖A (TauCeti.imaginaryPart V u)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖TauCeti.imaginaryPart V u‖ ^ 2 := by
    have hle : ‖A (TauCeti.imaginaryPart V u)‖ ≤ ‖A‖ * ‖TauCeti.imaginaryPart V u‖ :=
      A.le_opNorm _
    nlinarith [norm_nonneg (A (TauCeti.imaginaryPart V u)), norm_nonneg A,
      norm_nonneg (TauCeti.imaginaryPart V u)]
  constructor
  · nlinarith [sq_nonneg ‖A (TauCeti.realPart V u)‖, sq_nonneg ‖A (TauCeti.imaginaryPart V u)‖]
  · nlinarith

/-- Uniform comparability of `J_t`-norms on `ℂ ⊗[ℝ] V` over any compact subset `C ⊆ T` for a
continuous family `A : T → (V →L[ℝ] V)` of almost complex endomorphisms. -/
theorem exists_uniform_comparability_jHermitianNormSq {T : Type*} [TopologicalSpace T]
    {A : T → (V →L[ℝ] V)} (hA_cont : Continuous A)
    (hA_sq : ∀ t : T, (A t).comp (A t) = -ContinuousLinearMap.id ℝ V)
    {C : Set T} (hC : IsCompact C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t₁ ∈ C, ∀ t₂ ∈ C, ∀ u : ℂ ⊗[ℝ] V,
      jHermitianNormSq (almostComplexOfCLM (hA_sq t₁)) u ≤
        M * jHermitianNormSq (almostComplexOfCLM (hA_sq t₂)) u := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, le_rfl, fun _ ht ↦ False.elim ht⟩
  · have hnorm_cont : Continuous (fun t : T ↦ ‖A t‖) := continuous_norm.comp hA_cont
    rcases hC.exists_isMaxOn hne hnorm_cont.continuousOn with ⟨t₀, _, hmax⟩
    refine ⟨1 + ‖A t₀‖ ^ 2, by nlinarith [sq_nonneg ‖A t₀‖], fun t₁ ht₁ t₂ _ u ↦ ?_⟩
    have hb₁ := (jHermitianNormSq_bounds_of_clm (hA_sq t₁) u).2
    have hb₂ := (jHermitianNormSq_bounds_of_clm (hA_sq t₂) u).1
    have hnorm_le : ‖A t₁‖ ^ 2 ≤ ‖A t₀‖ ^ 2 := by
      have hle : ‖A t₁‖ ≤ ‖A t₀‖ := hmax ht₁
      nlinarith [norm_nonneg (A t₁), norm_nonneg (A t₀)]
    have hsum_nonneg : 0 ≤ ‖TauCeti.realPart V u‖ ^ 2 + ‖TauCeti.imaginaryPart V u‖ ^ 2 := by
      positivity
    nlinarith

end HermitianInnerProduct

section AlmostComplexManifoldFields

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Canonical carrier for an almost complex structure on a manifold `X` modelled on `(E, H, I)`,
assigning to every `x : X` a continuous real-linear endomorphism `J_x : T_x X →L[ℝ] T_x X` with
`J_x² = -id`. Separating regularity predicates from this carrier allows `C^r`, `C^{(k,α)}`,
`C^{0,r}`, and `C^{l,r}` families to share a single underlying type. -/
structure AlmostComplexField (I : ModelWithCorners ℝ E H) (X : Type*)
    [TopologicalSpace X] [ChartedSpace H X] where
  /-- Pointwise continuous `ℝ`-linear endomorphism on each tangent fiber. -/
  toEnd : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Pointwise almost complex identity `J_x ∘ J_x = -id`. -/
  sq_eq_neg_id :
    ∀ x : X, (toEnd x).comp (toEnd x) = -ContinuousLinearMap.id ℝ (TangentSpace I x)

variable {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

instance : CoeFun (AlmostComplexField I X)
    (fun _ ↦ ∀ x : X, TangentSpace I x → TangentSpace I x) :=
  ⟨fun J x ↦ J.toEnd x⟩

theorem coe_toEnd (J : AlmostComplexField I X) (x : X) (v : TangentSpace I x) :
    J.toEnd x v = J x v :=
  rfl

@[ext]
theorem AlmostComplexField.ext {J₁ J₂ : AlmostComplexField I X}
    (h : ∀ (x : X) (v : TangentSpace I x), J₁ x v = J₂ x v) :
    J₁ = J₂ := by
  cases J₁
  cases J₂
  congr
  ext x v
  exact h x v

/-- Applying `J x` twice negates any tangent vector `v : TangentSpace I x`. -/
@[simp]
theorem AlmostComplexField.apply_apply (J : AlmostComplexField I X) (x : X)
    (v : TangentSpace I x) :
    J x (J x v) = -v :=
  DFunLike.congr_fun (J.sq_eq_neg_id x) v

/-- Pointwise algebraic `TauCeti.AlmostComplexStructure` on `TangentSpace I x`. -/
def AlmostComplexField.atPoint (J : AlmostComplexField I X) (x : X) :
    TauCeti.AlmostComplexStructure (TangentSpace I x) where
  toLinearMap := (J.toEnd x).toLinearMap
  square_neg := LinearMap.ext fun v ↦ J.apply_apply x v

@[simp]
theorem AlmostComplexField.atPoint_apply (J : AlmostComplexField I X) (x : X)
    (v : TangentSpace I x) :
    J.atPoint x v = J x v :=
  rfl

/-- Bridge from `TauCeti.ContMDiffAlmostComplexStructure` to `AlmostComplexField`. -/
def AlmostComplexField.ofContMDiff [IsManifold I ∞ X] {r : ℕ∞}
    (J : TauCeti.ContMDiffAlmostComplexStructure I r X) :
    AlmostComplexField I X where
  toEnd x := J.toEndomorphism x
  sq_eq_neg_id := J.square_neg

@[simp]
theorem AlmostComplexField.ofContMDiff_apply [IsManifold I ∞ X] {r : ℕ∞}
    (J : TauCeti.ContMDiffAlmostComplexStructure I r X) (x : X) (v : TangentSpace I x) :
    AlmostComplexField.ofContMDiff J x v = J x v :=
  rfl

/-- Bridge from `TauCeti.SmoothAlmostComplexStructure` to `AlmostComplexField`. -/
def AlmostComplexField.ofSmooth [IsManifold I ∞ X]
    (J : TauCeti.SmoothAlmostComplexStructure I X) :
    AlmostComplexField I X where
  toEnd x := J.toEndomorphism x
  sq_eq_neg_id := J.square_neg

@[simp]
theorem AlmostComplexField.ofSmooth_apply [IsManifold I ∞ X]
    (J : TauCeti.SmoothAlmostComplexStructure I X) (x : X) (v : TangentSpace I x) :
    AlmostComplexField.ofSmooth J x v = J x v :=
  rfl

/-- Canonical almost complex field of a complex manifold `M` modelled on `𝓘(ℂ, F)`, acting as
multiplication by `Complex.I` on every tangent space. -/
noncomputable def AlmostComplexField.ofComplexManifold (F M : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) ∞ M] :
    AlmostComplexField 𝓘(ℝ, F) M :=
  have _ : IsManifold 𝓘(ℝ, F) ∞ M := TauCeti.ComplexManifold.isManifold_real
  AlmostComplexField.ofSmooth (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold F M)

@[simp]
theorem AlmostComplexField.ofComplexManifold_apply (F M : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) ∞ M]
    (x : M) (v : F) :
    AlmostComplexField.ofComplexManifold F M x v = Complex.I • v :=
  TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x v

/-- Coordinate representation of `J : AlmostComplexField I X` in the extended chart centered at
`x₀ : X`. -/
noncomputable def AlmostComplexField.inChart [IsManifold I ∞ X] (J : AlmostComplexField I X)
    (x₀ : X) (z : E) : E →L[ℝ] E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
    x₀ ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
    (J.toEnd ((extChartAt I x₀).symm z))

/-- Definitional unfolding of `AlmostComplexField.inChart`. -/
theorem AlmostComplexField.inChart_def [IsManifold I ∞ X] (J : AlmostComplexField I X) (x₀ : X)
    (z : E) :
    J.inChart x₀ z =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        x₀ ((extChartAt I x₀).symm z) x₀ ((extChartAt I x₀).symm z)
        (J.toEnd ((extChartAt I x₀).symm z)) :=
  rfl

/-- On `(extChartAt I x₀).target`, `J.inChart x₀ z` conjugates `J` by the chart differentials. -/
theorem AlmostComplexField.inChart_apply_eq_mfderiv [IsManifold I ∞ X]
    (J : AlmostComplexField I X) (x₀ : X) {z : E} (hz : z ∈ (extChartAt I x₀).target) (w : E) :
    J.inChart x₀ z w =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm z)
        (J ((extChartAt I x₀).symm z)
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (Set.range I) z w)) := by
  have hz' : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target hz
  rw [inChart_def, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_trivializationAt hz',
    TangentBundle.symmL_trivializationAt hz', (extChartAt I x₀).right_inv hz]
  rfl

/-- On `(extChartAt I x₀).target`, `J.inChart x₀ z` squares to `-id`. -/
theorem AlmostComplexField.inChart_inChart [IsManifold I ∞ X] (J : AlmostComplexField I X)
    (x₀ : X) {z : E} (hz : z ∈ (extChartAt I x₀).target) (w : E) :
    J.inChart x₀ z (J.inChart x₀ z w) = -w := by
  set e := trivializationAt E (TangentSpace I) x₀
  set y : X := (extChartAt I x₀).symm z
  have hy : y ∈ e.baseSet := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  have hin : ∀ u : E, J.inChart x₀ z u = e.continuousLinearMapAt ℝ y (J y (e.symmL ℝ y u)) := by
    intro u
    rw [inChart_def, ContinuousLinearMap.inCoordinates]
    rfl
  rw [hin (J.inChart x₀ z w), hin w, e.symmL_continuousLinearMapAt hy, J.apply_apply, map_neg,
    e.continuousLinearMapAt_symmL hy]

/-- Boundaryless specialization of `AlmostComplexField.inChart_inChart`. -/
theorem AlmostComplexField.inChart_inChart_boundaryless {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (J : AlmostComplexField 𝓘(ℝ, E) M) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (w : E) :
    J.inChart x₀ z (J.inChart x₀ z w) = -w :=
  J.inChart_inChart x₀ hz w

/-- Bundle total-space section associated with `J : AlmostComplexField I X`. -/
abbrev AlmostComplexField.totalSection (J : AlmostComplexField I X) (x : X) :
    Bundle.TotalSpace (E →L[ℝ] E) (fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y) :=
  ⟨x, J.toEnd x⟩

/-- Spatial `C^r` regularity (`r : ℕ∞`) of `J : AlmostComplexField I X` on a subset `S ⊆ X`, as a
section of the endomorphism bundle `Hom(TX, TX)`. -/
def IsCrOn (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (r : ℕ∞) (S : Set X)
    (J : AlmostComplexField I X) : Prop :=
  ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (r : ℕ∞ω) J.totalSection S

/-- Definitional unfolding of `IsCrOn`. -/
theorem isCrOn_def (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (r : ℕ∞) (S : Set X)
    (J : AlmostComplexField I X) :
    IsCrOn I r S J ↔
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (r : ℕ∞ω) J.totalSection S :=
  Iff.rfl

/-- Global `C^r` regularity of `J : AlmostComplexField I X` on `X`. -/
def IsCr (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (r : ℕ∞)
    (J : AlmostComplexField I X) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (r : ℕ∞ω) J.totalSection

/-- Definitional unfolding of `IsCr`. -/
theorem isCr_def (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (r : ℕ∞)
    (J : AlmostComplexField I X) :
    IsCr I r J ↔ ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (r : ℕ∞ω) J.totalSection :=
  Iff.rfl

theorem isCr_iff_isCrOn_univ (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (r : ℕ∞)
    (J : AlmostComplexField I X) :
    IsCr I r J ↔ IsCrOn I r Set.univ J :=
  contMDiffOn_univ.symm

theorem IsCrOn.mono [IsManifold I ∞ X] {r : ℕ∞} {S₁ S₂ : Set X} {J : AlmostComplexField I X}
    (hJ : IsCrOn I r S₂ J) (hS : S₁ ⊆ S₂) :
    IsCrOn I r S₁ J :=
  ContMDiffOn.mono hJ hS

theorem IsCrOn.of_le [IsManifold I ∞ X] {m r : ℕ∞} {S : Set X} {J : AlmostComplexField I X}
    (hJ : IsCrOn I r S J) (hm : m ≤ r) :
    IsCrOn I m S J :=
  ContMDiffOn.of_le hJ (by exact_mod_cast hm)

theorem IsCr.of_le [IsManifold I ∞ X] {m r : ℕ∞} {J : AlmostComplexField I X}
    (hJ : IsCr I r J) (hm : m ≤ r) :
    IsCr I m J :=
  ContMDiff.of_le hJ (by exact_mod_cast hm)

/-- Upgrading an `AlmostComplexField I X` satisfying `IsCr I r J` to
`TauCeti.ContMDiffAlmostComplexStructure I r X`. -/
def AlmostComplexField.toContMDiff [IsManifold I ∞ X] {r : ℕ∞} {J : AlmostComplexField I X}
    (hJ : IsCr I r J) :
    TauCeti.ContMDiffAlmostComplexStructure I r X where
  toEndomorphism := ⟨J.toEnd, hJ⟩
  square_neg := J.sq_eq_neg_id

/-- Every `AlmostComplexField.ofContMDiff J` satisfies `IsCr I r`. -/
theorem isCr_ofContMDiff [IsManifold I ∞ X] {r : ℕ∞}
    (J : TauCeti.ContMDiffAlmostComplexStructure I r X) :
    IsCr I r (AlmostComplexField.ofContMDiff J) :=
  J.toEndomorphism.contMDiff

/-- Every `AlmostComplexField.ofSmooth J` satisfies `IsCr I ⊤`. -/
theorem isCr_ofSmooth [IsManifold I ∞ X] (J : TauCeti.SmoothAlmostComplexStructure I X) :
    IsCr I ⊤ (AlmostComplexField.ofSmooth J) :=
  J.toEndomorphism.contMDiff

/-- Local Hölder regularity `C^{(k,α)}` (`k : ℕ`, `α : ℝ≥0`, `0 < α < 1` supplied at call sites) of
`J : AlmostComplexField I X` on a subset `S ⊆ X`: around every `x₀ ∈ S`, the chart representation
`J.inChart x₀` is `C^k` with `α`-Hölder `k`-th derivative on a neighborhood in `S`. -/
def IsHolderOn (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (k : ℕ) (α : ℝ≥0) (S : Set X)
    (J : AlmostComplexField I X) : Prop :=
  ∀ x₀ ∈ S, ∃ W : Set E, IsOpen W ∧ extChartAt I x₀ x₀ ∈ W ∧
    W ⊆ (extChartAt I x₀).target ∧
    let WS : Set E := W ∩ (extChartAt I x₀).symm ⁻¹' S
    ContDiffOn ℝ k (J.inChart x₀) WS ∧
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k (J.inChart x₀) WS) WS

/-- Definitional unfolding of `IsHolderOn`. -/
theorem isHolderOn_def (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (k : ℕ) (α : ℝ≥0)
    (S : Set X) (J : AlmostComplexField I X) :
    IsHolderOn I k α S J ↔
      ∀ x₀ ∈ S, ∃ W : Set E, IsOpen W ∧ extChartAt I x₀ x₀ ∈ W ∧
        W ⊆ (extChartAt I x₀).target ∧
        let WS : Set E := W ∩ (extChartAt I x₀).symm ⁻¹' S
        ContDiffOn ℝ k (J.inChart x₀) WS ∧
          ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k (J.inChart x₀) WS) WS :=
  Iff.rfl

/-- Global local-Hölder regularity `C^{(k,α)}` on `X`. -/
def IsHolder (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (k : ℕ) (α : ℝ≥0)
    (J : AlmostComplexField I X) : Prop :=
  IsHolderOn I k α Set.univ J

/-- Definitional unfolding of `IsHolder`. -/
theorem isHolder_def (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X] (k : ℕ) (α : ℝ≥0)
    (J : AlmostComplexField I X) :
    IsHolder I k α J ↔ IsHolderOn I k α Set.univ J :=
  Iff.rfl

/-- Parametric `C^{0,r}` regularity of a family `J : T → AlmostComplexField I X` on `Q ⊆ T × X`:
each fiber `J t` is `C^r` on `ProperFiber.fiberSlice Q t`, and in every extended chart on `X` all
spatial derivatives up to order `r` vary continuously in `(t, z)`. -/
def IsFamilyCrOn {T : Type*} [TopologicalSpace T] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (r : ℕ∞) (Q : Set (T × X)) (J : T → AlmostComplexField I X) : Prop :=
  (∀ t : T, IsCrOn I r (ProperFiber.fiberSlice Q t) (J t)) ∧
    ∀ (x₀ : X) (j : ℕ), (j : ℕ∞) ≤ r →
      ContinuousOn
        (fun p : T × E ↦
          iteratedFDerivWithin ℝ j ((J p.1).inChart x₀)
            {z ∈ (extChartAt I x₀).target | (p.1, (extChartAt I x₀).symm z) ∈ Q} p.2)
        {p : T × E | p.2 ∈ (extChartAt I x₀).target ∧ (p.1, (extChartAt I x₀).symm p.2) ∈ Q}

/-- Definitional unfolding of `IsFamilyCrOn`. -/
theorem isFamilyCrOn_def {T : Type*} [TopologicalSpace T] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ X] (r : ℕ∞) (Q : Set (T × X)) (J : T → AlmostComplexField I X) :
    IsFamilyCrOn I r Q J ↔
      (∀ t : T, IsCrOn I r (ProperFiber.fiberSlice Q t) (J t)) ∧
        ∀ (x₀ : X) (j : ℕ), (j : ℕ∞) ≤ r →
          ContinuousOn
            (fun p : T × E ↦
              iteratedFDerivWithin ℝ j ((J p.1).inChart x₀)
                {z ∈ (extChartAt I x₀).target | (p.1, (extChartAt I x₀).symm z) ∈ Q} p.2)
            {p : T × E |
              p.2 ∈ (extChartAt I x₀).target ∧ (p.1, (extChartAt I x₀).symm p.2) ∈ Q} :=
  Iff.rfl

/-- Global parametric `C^{0,r}` regularity of `J : T → AlmostComplexField I X` on `T × X`. -/
def IsFamilyCr {T : Type*} [TopologicalSpace T] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    (r : ℕ∞) (J : T → AlmostComplexField I X) : Prop :=
  IsFamilyCrOn I r Set.univ J

/-- Definitional unfolding of `IsFamilyCr`. -/
theorem isFamilyCr_def {T : Type*} [TopologicalSpace T] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ X] (r : ℕ∞) (J : T → AlmostComplexField I X) :
    IsFamilyCr I r J ↔ IsFamilyCrOn I r Set.univ J :=
  Iff.rfl

theorem IsFamilyCrOn.of_le {T : Type*} [TopologicalSpace T] [IsManifold I ∞ X] {m r : ℕ∞}
    {Q : Set (T × X)} {J : T → AlmostComplexField I X}
    (hJ : IsFamilyCrOn I r Q J) (hm : m ≤ r) :
    IsFamilyCrOn I m Q J :=
  ⟨fun t ↦ (hJ.1 t).of_le hm, fun x₀ j hj ↦ hJ.2 x₀ j (hj.trans hm)⟩

/-- Parametric `C^{0,(k,α)}` local Hölder regularity of a family `J : T → AlmostComplexField I X`
on `Q ⊆ T × X`. -/
def IsFamilyHolderOn {T : Type*} [TopologicalSpace T] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ X] (k : ℕ) (α : ℝ≥0) (Q : Set (T × X))
    (J : T → AlmostComplexField I X) : Prop :=
  IsFamilyCrOn I k Q J ∧ ∀ t : T, IsHolderOn I k α (ProperFiber.fiberSlice Q t) (J t)

/-- Definitional unfolding of `IsFamilyHolderOn`. -/
theorem isFamilyHolderOn_def {T : Type*} [TopologicalSpace T] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ X] (k : ℕ) (α : ℝ≥0) (Q : Set (T × X))
    (J : T → AlmostComplexField I X) :
    IsFamilyHolderOn I k α Q J ↔
      IsFamilyCrOn I k Q J ∧ ∀ t : T, IsHolderOn I k α (ProperFiber.fiberSlice Q t) (J t) :=
  Iff.rfl

/-- Parametric `C^{0,k}` regularity of a map `F : T × X → Y` between manifolds on `Q ⊆ T × X`:
`F` is continuous on `Q`, each slice `x ↦ F (t, x)` is `C^k` on `ProperFiber.fiberSlice Q t`, and in
local charts all spatial derivatives up to order `k` vary continuously in `(t, z)`. -/
def IsFamilyMapCrOn {T E' H' Y : Type*} [TopologicalSpace T] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (I : ModelWithCorners ℝ E H)
    (I' : ModelWithCorners ℝ E' H') [TopologicalSpace Y] [ChartedSpace H' Y]
    (r : ℕ∞) (Q : Set (T × X)) (F : T × X → Y) : Prop :=
  ContinuousOn F Q ∧
    (∀ t : T, ContMDiffOn I I' (r : ℕ∞ω) (fun x ↦ F (t, x)) (ProperFiber.fiberSlice Q t)) ∧
    ∀ (x₀ : X) (y₀ : Y) (j : ℕ), (j : ℕ∞) ≤ r →
      ContinuousOn
        (fun p : T × E ↦
          iteratedFDerivWithin ℝ j
            (fun z ↦ extChartAt I' y₀ (F (p.1, (extChartAt I x₀).symm z)))
            {z ∈ (extChartAt I x₀).target | (p.1, (extChartAt I x₀).symm z) ∈ Q ∧
              F (p.1, (extChartAt I x₀).symm z) ∈ (extChartAt I' y₀).source} p.2)
        {p : T × E | p.2 ∈ (extChartAt I x₀).target ∧ (p.1, (extChartAt I x₀).symm p.2) ∈ Q ∧
          F (p.1, (extChartAt I x₀).symm p.2) ∈ (extChartAt I' y₀).source}

/-- Definitional unfolding of `IsFamilyMapCrOn`. -/
theorem isFamilyMapCrOn_def {T E' H' Y : Type*} [TopologicalSpace T] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (I : ModelWithCorners ℝ E H)
    (I' : ModelWithCorners ℝ E' H') [TopologicalSpace Y] [ChartedSpace H' Y]
    (r : ℕ∞) (Q : Set (T × X)) (F : T × X → Y) :
    IsFamilyMapCrOn I I' r Q F ↔
      ContinuousOn F Q ∧
        (∀ t : T, ContMDiffOn I I' (r : ℕ∞ω) (fun x ↦ F (t, x)) (ProperFiber.fiberSlice Q t)) ∧
        ∀ (x₀ : X) (y₀ : Y) (j : ℕ), (j : ℕ∞) ≤ r →
          ContinuousOn
            (fun p : T × E ↦
              iteratedFDerivWithin ℝ j
                (fun z ↦ extChartAt I' y₀ (F (p.1, (extChartAt I x₀).symm z)))
                {z ∈ (extChartAt I x₀).target | (p.1, (extChartAt I x₀).symm z) ∈ Q ∧
                  F (p.1, (extChartAt I x₀).symm z) ∈ (extChartAt I' y₀).source} p.2)
            {p : T × E | p.2 ∈ (extChartAt I x₀).target ∧ (p.1, (extChartAt I x₀).symm p.2) ∈ Q ∧
              F (p.1, (extChartAt I x₀).symm p.2) ∈ (extChartAt I' y₀).source} :=
  Iff.rfl

end AlmostComplexManifoldFields

section JHolomorphicMapsAndIntegrability

variable {E H X E' H' Y E'' H'' Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]

/-- Pointwise `(J, J')`-holomorphicity of `f : X → Y` within a subset `S ⊆ X` at `x : X`: `f` has a
manifold derivative `f'` within `S` at `x` intertwining `J x` and `J' (f x)`. -/
def IsJHolomorphicWithinAt (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (S : Set X) (x : X) : Prop :=
  ∃ f' : TangentSpace I x →L[ℝ] TangentSpace I' (f x),
    HasMFDerivWithinAt I I' f S x f' ∧ ∀ v : TangentSpace I x, f' (J x v) = J' (f x) (f' v)

/-- Definitional unfolding of `IsJHolomorphicWithinAt`. -/
theorem isJHolomorphicWithinAt_def (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (S : Set X) (x : X) :
    IsJHolomorphicWithinAt J J' f S x ↔
      ∃ f' : TangentSpace I x →L[ℝ] TangentSpace I' (f x),
        HasMFDerivWithinAt I I' f S x f' ∧ ∀ v : TangentSpace I x, f' (J x v) = J' (f x) (f' v) :=
  Iff.rfl

/-- Pointwise `(J, J')`-holomorphicity of `f : X → Y` at `x : X`. -/
def IsJHolomorphicAt (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (x : X) : Prop :=
  ∃ f' : TangentSpace I x →L[ℝ] TangentSpace I' (f x),
    HasMFDerivAt I I' f x f' ∧ ∀ v : TangentSpace I x, f' (J x v) = J' (f x) (f' v)

/-- Definitional unfolding of `IsJHolomorphicAt`. -/
theorem isJHolomorphicAt_def (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (x : X) :
    IsJHolomorphicAt J J' f x ↔
      ∃ f' : TangentSpace I x →L[ℝ] TangentSpace I' (f x),
        HasMFDerivAt I I' f x f' ∧ ∀ v : TangentSpace I x, f' (J x v) = J' (f x) (f' v) :=
  Iff.rfl

/-- Setwise `(J, J')`-holomorphicity on `S ⊆ X`. -/
def IsJHolomorphicOn (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (S : Set X) : Prop :=
  ∀ x ∈ S, IsJHolomorphicWithinAt J J' f S x

/-- Definitional unfolding of `IsJHolomorphicOn`. -/
theorem isJHolomorphicOn_def (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (S : Set X) :
    IsJHolomorphicOn J J' f S ↔ ∀ x ∈ S, IsJHolomorphicWithinAt J J' f S x :=
  Iff.rfl

/-- Global `(J, J')`-holomorphicity on `X`. -/
def IsJHolomorphic (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) : Prop :=
  ∀ x : X, IsJHolomorphicAt J J' f x

/-- Definitional unfolding of `IsJHolomorphic`. -/
theorem isJHolomorphic_def (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) :
    IsJHolomorphic J J' f ↔ ∀ x : X, IsJHolomorphicAt J J' f x :=
  Iff.rfl

/-- Exact bridge between `IsJHolomorphic` and `TauCeti.IsPseudoholomorphic` for smooth
structures. -/
@[simp]
theorem isJHolomorphic_ofSmooth_iff [IsManifold I ∞ X] [IsManifold I' ∞ Y]
    (J : TauCeti.SmoothAlmostComplexStructure I X)
    (J' : TauCeti.SmoothAlmostComplexStructure I' Y) (f : X → Y) :
    IsJHolomorphic (AlmostComplexField.ofSmooth J) (AlmostComplexField.ofSmooth J') f ↔
      TauCeti.IsPseudoholomorphic J J' f := by
  rw [isJHolomorphic_def, TauCeti.isPseudoholomorphic_iff]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨f', hf', hcomm⟩
    exact TauCeti.isPseudoholomorphicAt_of_hasMFDerivAt hf' hcomm
  · intro h
    rcases TauCeti.isPseudoholomorphicAt_iff_mfderiv.mp h with ⟨hdf, hcomm⟩
    exact ⟨mfderiv I I' f x, hdf.hasMFDerivAt, hcomm⟩

/-- Exact bridge between `IsJHolomorphic` on complex manifolds and `MDifferentiable`. -/
@[simp]
theorem isJHolomorphic_ofComplexManifold_iff {F₁ M₁ F₂ M₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [TopologicalSpace M₁] [ChartedSpace F₁ M₁]
    [IsManifold 𝓘(ℂ, F₁) ∞ M₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [TopologicalSpace M₂] [ChartedSpace F₂ M₂]
    [IsManifold 𝓘(ℂ, F₂) ∞ M₂] (f : M₁ → M₂) :
    IsJHolomorphic (AlmostComplexField.ofComplexManifold F₁ M₁)
        (AlmostComplexField.ofComplexManifold F₂ M₂) f ↔
      MDifferentiable 𝓘(ℂ, F₁) 𝓘(ℂ, F₂) f := by
  have _ : IsManifold 𝓘(ℝ, F₁) ∞ M₁ := TauCeti.ComplexManifold.isManifold_real
  have _ : IsManifold 𝓘(ℝ, F₂) ∞ M₂ := TauCeti.ComplexManifold.isManifold_real
  exact (isJHolomorphic_ofSmooth_iff
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold F₁ M₁)
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold F₂ M₂) f).trans
    (TauCeti.isPseudoholomorphic_ofComplexManifold_iff (E := F₁) (M := M₁) (E' := F₂) (N := M₂))

/-- Identity maps are `J`-holomorphic. -/
theorem isJHolomorphic_id (J : AlmostComplexField I X) :
    IsJHolomorphic J J (id : X → X) :=
  fun x ↦ ⟨ContinuousLinearMap.id ℝ _, hasMFDerivAt_id x, fun _ ↦ rfl⟩

/-- Identity maps are `J`-holomorphic on any subset `S ⊆ X`. -/
theorem isJHolomorphicOn_id (J : AlmostComplexField I X) (S : Set X) :
    IsJHolomorphicOn J J (id : X → X) S :=
  fun x _ ↦ ⟨ContinuousLinearMap.id ℝ _, (hasMFDerivAt_id x).hasMFDerivWithinAt, fun _ ↦ rfl⟩

/-- Composition of `J`-holomorphic maps at a point. -/
theorem IsJHolomorphicAt.comp {J : AlmostComplexField I X} {J' : AlmostComplexField I' Y}
    {J'' : AlmostComplexField I'' Z} {f : X → Y} {g : Y → Z} {x : X}
    (hg : IsJHolomorphicAt J' J'' g (f x)) (hf : IsJHolomorphicAt J J' f x) :
    IsJHolomorphicAt J J'' (g ∘ f) x := by
  rcases hf with ⟨f', hf', hfJ⟩
  rcases hg with ⟨g', hg', hgJ⟩
  refine ⟨g'.comp f', hg'.comp x hf', fun v ↦ ?_⟩
  simp [hfJ v, hgJ (f' v)]

/-- Composition of globally `J`-holomorphic maps. -/
theorem IsJHolomorphic.comp {J : AlmostComplexField I X} {J' : AlmostComplexField I' Y}
    {J'' : AlmostComplexField I'' Z} {f : X → Y} {g : Y → Z}
    (hg : IsJHolomorphic J' J'' g) (hf : IsJHolomorphic J J' f) :
    IsJHolomorphic J J'' (g ∘ f) :=
  fun x ↦ (hg (f x)).comp (hf x)

/-- Composition of setwise `J`-holomorphic maps. -/
theorem IsJHolomorphicOn.comp {J : AlmostComplexField I X} {J' : AlmostComplexField I' Y}
    {J'' : AlmostComplexField I'' Z} {f : X → Y} {g : Y → Z} {S : Set X} {U : Set Y}
    (hg : IsJHolomorphicOn J' J'' g U) (hf : IsJHolomorphicOn J J' f S) (hSU : MapsTo f S U) :
    IsJHolomorphicOn J J'' (g ∘ f) S := by
  intro x hx
  rcases hf x hx with ⟨f', hf', hfJ⟩
  rcases hg (f x) (hSU hx) with ⟨g', hg', hgJ⟩
  refine ⟨g'.comp f', hg'.comp x hf' hSU, fun v ↦ ?_⟩
  simp [hfJ v, hgJ (f' v)]

/-- Every map `IsJHolomorphic` on `X` is continuous. -/
theorem IsJHolomorphic.continuous {J : AlmostComplexField I X} {J' : AlmostComplexField I' Y}
    {f : X → Y} (hf : IsJHolomorphic J J' f) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦
    let ⟨_, hdf, _⟩ := hf x
    hdf.continuousAt

/-- On an open set `U ⊆ X`, `IsJHolomorphicOn J J' f U` is equivalent to `IsJHolomorphicAt` at every
point of `U`. -/
theorem isJHolomorphicOn_iff_at_of_isOpen {J : AlmostComplexField I X}
    {J' : AlmostComplexField I' Y} {f : X → Y} {U : Set X} (hU : IsOpen U) :
    IsJHolomorphicOn J J' f U ↔ ∀ x ∈ U, IsJHolomorphicAt J J' f x :=
  forall₂_congr fun _ hx ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ h.hasMFDerivAt (hU.mem_nhds hx), fun h ↦ h.hasMFDerivWithinAt⟩

/-- A `(J, J')`-biholomorphism between open subsets `U ⊆ X` and `V ⊆ Y`, witnessed by a pair of
mutually inverse `(J, J')`- and `(J', J)`-holomorphic maps `f` and `g`. -/
def IsJBiholomorphOn (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (U : Set X) (V : Set Y) : Prop :=
  IsOpen U ∧ IsOpen V ∧ MapsTo f U V ∧ IsJHolomorphicOn J J' f U ∧
    ∃ g : Y → X, MapsTo g V U ∧ IsJHolomorphicOn J' J g V ∧
      (∀ x ∈ U, g (f x) = x) ∧ (∀ y ∈ V, f (g y) = y)

/-- Definitional unfolding of `IsJBiholomorphOn`. -/
theorem isJBiholomorphOn_def (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) (U : Set X) (V : Set Y) :
    IsJBiholomorphOn J J' f U V ↔
      IsOpen U ∧ IsOpen V ∧ MapsTo f U V ∧ IsJHolomorphicOn J J' f U ∧
        ∃ g : Y → X, MapsTo g V U ∧ IsJHolomorphicOn J' J g V ∧
          (∀ x ∈ U, g (f x) = x) ∧ (∀ y ∈ V, f (g y) = y) :=
  Iff.rfl

/-- Global `(J, J')`-biholomorphism between `X` and `Y`. -/
def IsJBiholomorphic (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) : Prop :=
  IsJHolomorphic J J' f ∧
    ∃ g : Y → X, IsJHolomorphic J' J g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f

/-- Definitional unfolding of `IsJBiholomorphic`. -/
theorem isJBiholomorphic_def (J : AlmostComplexField I X) (J' : AlmostComplexField I' Y)
    (f : X → Y) :
    IsJBiholomorphic J J' f ↔
      IsJHolomorphic J J' f ∧
        ∃ g : Y → X, IsJHolomorphic J' J g ∧
          Function.LeftInverse g f ∧ Function.RightInverse g f :=
  Iff.rfl

/-- Pullback almost complex structure `F^* J'` along a map `f : X → Y` equipped with a tangent
isomorphism field `df : ∀ x, TangentSpace I x ≃L[ℝ] TangentSpace I' (f x)`. -/
noncomputable def pullbackAlmostComplex (J' : AlmostComplexField I' Y) (f : X → Y)
    (df : ∀ x : X, TangentSpace I x ≃L[ℝ] TangentSpace I' (f x)) :
    AlmostComplexField I X where
  toEnd x := (df x).symm.toContinuousLinearMap.comp
    ((J'.toEnd (f x)).comp (df x).toContinuousLinearMap)
  sq_eq_neg_id x := by
    ext v
    change (df x).symm (J' (f x) ((df x) ((df x).symm (J' (f x) (df x v))))) = -v
    rw [(df x).apply_symm_apply, J'.apply_apply, map_neg, (df x).symm_apply_apply]

/-- Pointwise evaluation of `pullbackAlmostComplex`. -/
@[simp]
theorem pullbackAlmostComplex_apply (J' : AlmostComplexField I' Y) (f : X → Y)
    (df : ∀ x : X, TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (x : X) (v : TangentSpace I x) :
    pullbackAlmostComplex J' f df x v = (df x).symm (J' (f x) (df x v)) :=
  rfl

/-- If `HasMFDerivAt I I' f x (df x)` holds for all `x`, then `f` is `(pullbackAlmostComplex J' f
df, J')`-holomorphic. -/
theorem isJHolomorphic_pullbackAlmostComplex (J' : AlmostComplexField I' Y) (f : X → Y)
    (df : ∀ x : X, TangentSpace I x ≃L[ℝ] TangentSpace I' (f x))
    (hdf : ∀ x : X, HasMFDerivAt I I' f x (df x).toContinuousLinearMap) :
    IsJHolomorphic (pullbackAlmostComplex J' f df) J' f := by
  intro x
  refine ⟨(df x).toContinuousLinearMap, hdf x, fun v ↦ ?_⟩
  simp [pullbackAlmostComplex_apply]

/-- The set `𝒪(X, J)` of global `J`-holomorphic complex-valued functions `f : X → ℂ`. -/
def holomorphicFunctions (J : AlmostComplexField I X) : Set (X → ℂ) :=
  {f : X → ℂ | IsJHolomorphic J (AlmostComplexField.ofComplexManifold ℂ ℂ) f}

/-- Definitional unfolding of `holomorphicFunctions`. -/
theorem holomorphicFunctions_def (J : AlmostComplexField I X) :
    holomorphicFunctions J =
      {f : X → ℂ | IsJHolomorphic J (AlmostComplexField.ofComplexManifold ℂ ℂ) f} :=
  rfl

@[simp]
theorem mem_holomorphicFunctions_iff {J : AlmostComplexField I X} {f : X → ℂ} :
    f ∈ holomorphicFunctions J ↔
      IsJHolomorphic J (AlmostComplexField.ofComplexManifold ℂ ℂ) f :=
  Iff.rfl

/-- Constant functions `fun _ ↦ c` are `J`-holomorphic for every `J`. -/
theorem const_mem_holomorphicFunctions (J : AlmostComplexField I X) (c : ℂ) :
    (fun _ : X ↦ c) ∈ holomorphicFunctions J := by
  intro x
  refine ⟨0, hasMFDerivAt_const c x, fun _ ↦ ?_⟩
  simp

/-- Every `J`-holomorphic function `f : X → ℂ` is continuous. -/
theorem continuous_of_mem_holomorphicFunctions {J : AlmostComplexField I X} {f : X → ℂ}
    (hf : f ∈ holomorphicFunctions J) :
    Continuous f :=
  IsJHolomorphic.continuous hf

/-- Exact identification of `holomorphicFunctions (ofComplexManifold F M)` with
`MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ)` on any smooth complex manifold `M`. -/
@[simp]
theorem holomorphicFunctions_ofComplexManifold_eq (F M : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) ∞ M] :
    holomorphicFunctions (AlmostComplexField.ofComplexManifold F M) =
      {f : M → ℂ | MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ) f} := by
  ext f
  exact isJHolomorphic_ofComplexManifold_iff f

/-- Precomposition with a `(J, J')`-holomorphic map pulls back `J'`-holomorphic functions to
`J`-holomorphic functions. -/
theorem comp_mem_holomorphicFunctions {J : AlmostComplexField I X} {J' : AlmostComplexField I' Y}
    {Φ : X → Y} (hΦ : IsJHolomorphic J J' Φ) {g : Y → ℂ} (hg : g ∈ holomorphicFunctions J') :
    g ∘ Φ ∈ holomorphicFunctions J :=
  IsJHolomorphic.comp hg hΦ

/-- Formal integrability (`[H, H] ⊆ H`, equivalently vanishing of the Nijenhuis bracket expression
on differentiable vector fields) of `J : AlmostComplexField I X` on an open subset `U ⊆ X`. -/
def IsFormallyIntegrableOn [IsManifold I ∞ X] (J : AlmostComplexField I X) (U : Set X) : Prop :=
  ∀ (V W : ∀ x : X, TangentSpace I x), ∀ x ∈ U,
    MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% V) x →
    MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% W) x →
    VectorField.mlieBracket I (fun y ↦ J y (V y)) (fun y ↦ J y (W y)) x =
      VectorField.mlieBracket I V W x +
        J x (VectorField.mlieBracket I (fun y ↦ J y (V y)) W x) +
        J x (VectorField.mlieBracket I V (fun y ↦ J y (W y)) x)

/-- Definitional unfolding of `IsFormallyIntegrableOn`. -/
theorem isFormallyIntegrableOn_def [IsManifold I ∞ X] (J : AlmostComplexField I X) (U : Set X) :
    IsFormallyIntegrableOn J U ↔
      ∀ (V W : ∀ x : X, TangentSpace I x), ∀ x ∈ U,
        MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% V) x →
        MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% W) x →
        VectorField.mlieBracket I (fun y ↦ J y (V y)) (fun y ↦ J y (W y)) x =
          VectorField.mlieBracket I V W x +
            J x (VectorField.mlieBracket I (fun y ↦ J y (V y)) W x) +
            J x (VectorField.mlieBracket I V (fun y ↦ J y (W y)) x) :=
  Iff.rfl

/-- Global formal integrability of `J` on `X`. -/
def IsFormallyIntegrable [IsManifold I ∞ X] (J : AlmostComplexField I X) : Prop :=
  IsFormallyIntegrableOn J Set.univ

/-- Definitional unfolding of `IsFormallyIntegrable`. -/
theorem isFormallyIntegrable_def [IsManifold I ∞ X] (J : AlmostComplexField I X) :
    IsFormallyIntegrable J ↔ IsFormallyIntegrableOn J Set.univ :=
  Iff.rfl

/-- For a smooth almost complex structure on a finite-dimensional smooth manifold,
`IsFormallyIntegrable` is equivalent to `J.nijenhuis = 0`. -/
theorem isFormallyIntegrable_ofSmooth_iff [IsManifold I ∞ X] [FiniteDimensional ℝ E]
    (J : TauCeti.SmoothAlmostComplexStructure I X) :
    IsFormallyIntegrable (AlmostComplexField.ofSmooth J) ↔ J.nijenhuis = 0 := by
  rw [J.nijenhuis_eq_zero_iff, isFormallyIntegrable_def, isFormallyIntegrableOn_def]
  constructor
  · intro h V W x hV hW
    exact h V W x (mem_univ x) hV hW
  · intro h V W x _ hV hW
    exact h hV hW

/-- `J : AlmostComplexField I X` is an *integrable complex structure of complex dimension `n`* on
`X` if every point `x₀ : X` admits an open neighborhood `U ⊆ X` and an open set `V ⊆ Fin n → ℂ`
with a `(J, J_{ℂ^n})`-biholomorphism `z : U → V`. -/
def IsComplexStructure (n : ℕ) (J : AlmostComplexField I X) : Prop :=
  ∀ x₀ : X, ∃ (U : Set X) (V : Set (Fin n → ℂ)) (z : X → (Fin n → ℂ)),
    x₀ ∈ U ∧
      IsJBiholomorphOn J (AlmostComplexField.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) z U V

/-- Definitional unfolding of `IsComplexStructure`. -/
theorem isComplexStructure_def (n : ℕ) (J : AlmostComplexField I X) :
    IsComplexStructure n J ↔
      ∀ x₀ : X, ∃ (U : Set X) (V : Set (Fin n → ℂ)) (z : X → (Fin n → ℂ)),
        x₀ ∈ U ∧
          IsJBiholomorphOn J
            (AlmostComplexField.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) z U V :=
  Iff.rfl

/-- Standard `ℂ^n` (`Fin n → ℂ`) carries an integrable complex structure of complex dimension
`n`. -/
theorem isComplexStructure_pi_complex (n : ℕ) :
    IsComplexStructure n (AlmostComplexField.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) := by
  intro z₀
  refine ⟨Set.univ, Set.univ, id, mem_univ z₀, isOpen_univ, isOpen_univ, mapsTo_id _,
    isJHolomorphicOn_id _ _, id, mapsTo_id _, isJHolomorphicOn_id _ _, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩

end JHolomorphicMapsAndIntegrability

end AlmostComplexGeometry
