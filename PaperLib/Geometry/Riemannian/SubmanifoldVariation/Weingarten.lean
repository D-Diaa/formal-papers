module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Weingarten Equations, Codimension-Two Normal Gauge, and Tubular Normal Extensions

First-order variation formulas for normal vector fields along immersions `i : V → E` into a
real inner product space, codimension-two orthonormal normal frames and their `SO(2)` gauge
geometry, and tubular normal coordinates with ambient divergence of normal extensions, proved in
standard Lean axioms:

1. **Normal vector fields and normal connection**:
   `PaperLib.SubmanifoldVariation.IsNormalFieldOn`, the normal connection
   `PaperLib.SubmanifoldVariation.normalDeriv`,
   `PaperLib.SubmanifoldVariation.inner_fderiv_normalField_eq`,
   `PaperLib.SubmanifoldVariation.weingarten_eq`, and
   `PaperLib.SubmanifoldVariation.inner_sum_fderiv_normalField_eq_neg_meanCurvature`.
2. **Codimension-two normal gauge, Ricci obstruction, and normal rotation**:
   `PaperLib.SubmanifoldVariation.IsOrthonormalNormalPairOn`,
   `PaperLib.SubmanifoldVariation.rotNormal₁`, `PaperLib.SubmanifoldVariation.rotNormal₂`,
   `PaperLib.SubmanifoldVariation.exists_normalDeriv_eq_zero_at`,
   `PaperLib.SubmanifoldVariation.normalCurvature_eq_commutator_shapeOperator`,
   `PaperLib.SubmanifoldVariation.commutator_shapeOperator_eq_zero_of_normalDeriv_eq_zero`, and
   `PaperLib.SubmanifoldVariation.normalRot90` with
   `PaperLib.SubmanifoldVariation.normalRot90_so2_invariant`.
3. **Tubular normal coordinates and ambient divergence**:
   `PaperLib.SubmanifoldVariation.tubularMap`,
   `PaperLib.SubmanifoldVariation.tubularFDerivEquiv`,
   `PaperLib.SubmanifoldVariation.tubularLocalHomeomorph`,
   `PaperLib.SubmanifoldVariation.normalExtension`,
   `PaperLib.SubmanifoldVariation.fderiv_normalExtension_apply_normal`,
   `PaperLib.SubmanifoldVariation.fderiv_normalExtension_apply_tangent`,
   `PaperLib.SubmanifoldVariation.trace_fderiv_normalExtension`, and
   `PaperLib.SubmanifoldVariation.meanCurvatureVector_eq_neg_sum_trace_fderiv_normalExtension`.

## Main declarations
- `PaperLib.SubmanifoldVariation.IsNormalFieldOn`, `PaperLib.SubmanifoldVariation.normalDeriv`,
  `PaperLib.SubmanifoldVariation.inner_fderiv_normalField_eq`,
  `PaperLib.SubmanifoldVariation.weingarten_eq`,
  `PaperLib.SubmanifoldVariation.inner_sum_fderiv_normalField_eq_neg_meanCurvature`.
- `PaperLib.SubmanifoldVariation.IsOrthonormalNormalPairOn`,
  `PaperLib.SubmanifoldVariation.rotNormal₁`, `PaperLib.SubmanifoldVariation.rotNormal₂`,
  `PaperLib.SubmanifoldVariation.normalDeriv_rotNormal₁`,
  `PaperLib.SubmanifoldVariation.normalDeriv_rotNormal₂`,
  `PaperLib.SubmanifoldVariation.exists_normalDeriv_eq_zero_at`,
  `PaperLib.SubmanifoldVariation.normalCurvature_eq_commutator_shapeOperator`,
  `PaperLib.SubmanifoldVariation.commutator_shapeOperator_eq_zero_of_normalDeriv_eq_zero`,
  `PaperLib.SubmanifoldVariation.normalRot90`,
  `PaperLib.SubmanifoldVariation.normalRot90_so2_invariant`.
- `PaperLib.SubmanifoldVariation.tubularMap`,
  `PaperLib.SubmanifoldVariation.hasFDerivAt_tubularMap_zero`,
  `PaperLib.SubmanifoldVariation.contDiffAt_tubularMap`,
  `PaperLib.SubmanifoldVariation.tubularFDerivEquiv`,
  `PaperLib.SubmanifoldVariation.hasFDerivAt_tubularMap_zero_equiv`,
  `PaperLib.SubmanifoldVariation.tubularLocalHomeomorph`,
  `PaperLib.SubmanifoldVariation.normalExtension`,
  `PaperLib.SubmanifoldVariation.fderiv_normalExtension_apply_normal`,
  `PaperLib.SubmanifoldVariation.fderiv_normalExtension_apply_tangent`,
  `PaperLib.SubmanifoldVariation.trace_fderiv_normalExtension`,
  `PaperLib.SubmanifoldVariation.meanCurvatureVector_eq_neg_sum_trace_fderiv_normalExtension`.

## References
- M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, DOI `10.1007/978-1-4757-2201-7`.
- G. Huisken, *Flow by mean curvature of convex surfaces into spheres*,
  *Journal of Differential Geometry*, 1984, DOI `10.4310/jdg/1214438998`.
- J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018,
  DOI `10.1007/978-3-319-91755-9`.
- P. Petersen, *Riemannian Geometry*, Springer, 1998, DOI `10.1007/978-1-4757-6434-5`.
- T. Sakai, *Riemannian Geometry*, Translations of Mathematical Monographs 149, AMS, 1996,
  DOI `10.1090/mmono/149`.
-/

public section

open Filter Function Module TauCeti
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.SubmanifoldVariation

/-! ### 1. Normal vector fields and normal connection -/

section NormalField

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector field `ν : V → E` is a **normal vector field** along `i : V → E` on `s : Set V` if
`ν x ∈ (fderiv ℝ i x).rangeᗮ` for every `x ∈ s`. -/
def IsNormalFieldOn (i : V → E) (ν : V → E) (s : Set V) : Prop :=
  ∀ x ∈ s, ν x ∈ (fderiv ℝ i x).rangeᗮ

/-- Definitional characterization of `PaperLib.SubmanifoldVariation.IsNormalFieldOn`. -/
theorem isNormalFieldOn_def (i : V → E) (ν : V → E) (s : Set V) :
    IsNormalFieldOn i ν s ↔ ∀ x ∈ s, ν x ∈ (fderiv ℝ i x).rangeᗮ :=
  Iff.rfl

/-- Unfolding equivalence for `PaperLib.SubmanifoldVariation.IsNormalFieldOn`. -/
@[grind =]
theorem isNormalFieldOn_iff (i : V → E) (ν : V → E) (s : Set V) :
    IsNormalFieldOn i ν s ↔ ∀ x ∈ s, ν x ∈ (fderiv ℝ i x).rangeᗮ :=
  Iff.rfl

/-- The zero vector field is normal along any map on any set. -/
theorem isNormalFieldOn_zero (i : V → E) (s : Set V) : IsNormalFieldOn i 0 s :=
  fun _ _ ↦ Submodule.zero_mem _

/-- Pointwise sum of normal vector fields is normal. -/
theorem IsNormalFieldOn.add {i : V → E} {ν₁ ν₂ : V → E} {s : Set V}
    (h₁ : IsNormalFieldOn i ν₁ s) (h₂ : IsNormalFieldOn i ν₂ s) :
    IsNormalFieldOn i (ν₁ + ν₂) s :=
  fun x hx ↦ Submodule.add_mem _ (h₁ x hx) (h₂ x hx)

/-- Pointwise scalar-function multiple of a normal vector field is normal. -/
theorem IsNormalFieldOn.smul {i : V → E} (f : V → ℝ) {ν : V → E} {s : Set V}
    (h : IsNormalFieldOn i ν s) : IsNormalFieldOn i (f • ν) s :=
  fun x hx ↦ Submodule.smul_mem _ (f x) (h x hx)

/-- Constant scalar multiple of a normal vector field is normal. -/
theorem IsNormalFieldOn.const_smul {i : V → E} (c : ℝ) {ν : V → E} {s : Set V}
    (h : IsNormalFieldOn i ν s) : IsNormalFieldOn i (c • ν) s :=
  fun x hx ↦ Submodule.smul_mem _ c (h x hx)

/-- Restriction of a normal vector field to a subset remains normal. -/
theorem IsNormalFieldOn.mono {i : V → E} {ν : V → E} {s t : Set V}
    (h : IsNormalFieldOn i ν t) (hst : s ⊆ t) : IsNormalFieldOn i ν s :=
  fun x hx ↦ h x (hst hx)

/-- On an open set, a normal vector field belongs to `(fderiv ℝ i ·).rangeᗮ` near each point. -/
theorem IsNormalFieldOn.eventually_mem_orthogonal {i : V → E} {ν : V → E} {s : Set V}
    (hs : IsOpen s) {x : V} (hx : x ∈ s) (h : IsNormalFieldOn i ν s) :
    ∀ᶠ y in 𝓝 x, ν y ∈ (fderiv ℝ i y).rangeᗮ :=
  eventually_of_mem (hs.mem_nhds hx) h

end NormalField

section Weingarten

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **normal connection** (normal directional derivative) `∇^⊥_v ν (x)` of `ν : V → E` along
`i : V → E` at `x : V` in direction `v : V`: the orthogonal projection of `Dν(x) v` onto the
normal space `(Di(x)).rangeᗮ`. -/
def normalDeriv (i : V → E) (ν : V → E) (x : V) (v : V) : E :=
  (fderiv ℝ i x).rangeᗮ.starProjection (fderiv ℝ ν x v)

/-- Definitional formula for `PaperLib.SubmanifoldVariation.normalDeriv`. -/
theorem normalDeriv_def (i : V → E) (ν : V → E) (x : V) (v : V) :
    normalDeriv i ν x v = (fderiv ℝ i x).rangeᗮ.starProjection (fderiv ℝ ν x v) :=
  (rfl)

/-- The normal derivative takes values in the normal space `(Di(x)).rangeᗮ`. -/
@[simp]
theorem normalDeriv_apply_mem_orthogonal (i : V → E) (ν : V → E) (x : V) (v : V) :
    normalDeriv i ν x v ∈ (fderiv ℝ i x).rangeᗮ :=
  Submodule.starProjection_apply_mem _ _

/-- The normal derivative of the zero field vanishes. -/
@[simp]
theorem normalDeriv_zero (i : V → E) (x : V) (v : V) : normalDeriv i 0 x v = 0 := by
  simp [normalDeriv_def]

/-- **Tangential inner product of a normal field's derivative.** Differentiating `⟪ν, Di w⟫ = 0`
along a `C²` map `i` gives `⟪Dν(x) v, Di(x) w⟫ = -⟪ν x, B(v, w)⟫`. -/
theorem inner_fderiv_normalField_eq {i : V → E} {ν : V → E} {x : V}
    (hi : ContDiffAt ℝ 2 i x) (hν : ∀ᶠ y in 𝓝 x, ν y ∈ (fderiv ℝ i y).rangeᗮ)
    (hνd : DifferentiableAt ℝ ν x) (v w : V) :
    ⟪fderiv ℝ ν x v, fderiv ℝ i x w⟫ = -⟪ν x, secondFundamentalForm ℝ i x v w⟫ := by
  have horth : (fun y ↦ ⟪ν y, fderiv ℝ i y w⟫) =ᶠ[𝓝 x] 0 := by
    refine hν.mono fun y hy ↦ ?_
    change ⟪ν y, fderiv ℝ i y w⟫ = 0
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w) hy
  have hderiv := hνd.hasFDerivAt.inner ℝ (hi.hasFDerivAt_fderiv_apply le_rfl w)
  have hzero : HasFDerivAt (fun y ↦ ⟪ν y, fderiv ℝ i y w⟫) (0 : V →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq horth
  have heq := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) (hderiv.unique hzero)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at heq
  simp only [ContinuousLinearMap.flip_apply, zero_apply] at heq
  rw [inner_secondFundamentalForm_apply_of_mem_orthogonal hν.self_of_nhds v w]
  linarith

/-- **The Weingarten equation.** For an immersion `i` that is `C²` at `x` and a differentiable
field `ν` normal near `x`, `Dν(x) v = -Di(x)(S_{ν(x)} v) + ∇^⊥_v ν(x)`. -/
theorem weingarten_eq {i : V → E} {ν : V → E} {x : V}
    (hinj : Function.Injective (fderiv ℝ i x)) (hi : ContDiffAt ℝ 2 i x)
    (hν : ∀ᶠ y in 𝓝 x, ν y ∈ (fderiv ℝ i y).rangeᗮ)
    (hνd : DifferentiableAt ℝ ν x) (v : V) :
    fderiv ℝ ν x v = -fderiv ℝ i x (shapeOperator i x (ν x) v) + normalDeriv i ν x v := by
  set K := (fderiv ℝ i x).range
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal (fderiv ℝ ν x v) (K := K)
  have htan : K.starProjection (fderiv ℝ ν x v) = -fderiv ℝ i x (shapeOperator i x (ν x) v) := by
    set d := K.starProjection (fderiv ℝ ν x v) - -fderiv ℝ i x (shapeOperator i x (ν x) v)
    have hdK : d ∈ K :=
      Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
        (Submodule.neg_mem _ (LinearMap.mem_range_self _ _))
    have hdK_orth : d ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨w, rfl⟩
      have hk :
          ⟪K.starProjection (fderiv ℝ ν x v), (fderiv ℝ i x : V →ₗ[ℝ] E) w⟫ =
            ⟪(fderiv ℝ i x : V →ₗ[ℝ] E) w, K.starProjection (fderiv ℝ ν x v)⟫ :=
        real_inner_comm _ _
      have hk2 :
          ⟪(fderiv ℝ i x : V →ₗ[ℝ] E) w, fderiv ℝ ν x v⟫ =
            ⟪fderiv ℝ ν x v, (fderiv ℝ i x : V →ₗ[ℝ] E) w⟫ :=
        real_inner_comm _ _
      have hin :
          ⟪fderiv ℝ ν x v, (fderiv ℝ i x : V →ₗ[ℝ] E) w⟫ =
            -⟪ν x, secondFundamentalForm ℝ i x v w⟫ :=
        inner_fderiv_normalField_eq hi hν hνd v w
      have hsh :
          ⟪fderiv ℝ i x (shapeOperator i x (ν x) v), (fderiv ℝ i x : V →ₗ[ℝ] E) w⟫ =
            ⟪ν x, secondFundamentalForm ℝ i x v w⟫ :=
        inner_fderiv_shapeOperator_apply hinj (ν x) v w
      rw [inner_sub_left, inner_neg_left, hk,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ w),
        hk2, hin, hsh, sub_self]
    exact sub_eq_zero.mp
      (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hdK hdK_orth))
  rw [← hsplit, htan, normalDeriv_def]

/-- **Mean curvature pairing via tangential trace of `Dν`.** Along any orthonormal tangent frame
`e_k`, `∑ k, ⟪Di(x) e_k, Dν(x) e_k⟫ = -⟪ν x, H(x)⟫`. -/
theorem inner_sum_fderiv_normalField_eq_neg_meanCurvature {i : V → E} {ν : V → E} {x : V}
    (hinj : Function.Injective (fderiv ℝ i x)) (hi : ContDiffAt ℝ 2 i x)
    (hν : ∀ᶠ y in 𝓝 x, ν y ∈ (fderiv ℝ i y).rangeᗮ)
    (hνd : DifferentiableAt ℝ ν x) {ι : Type*} [Fintype ι] {e : ι → V}
    (b : OrthonormalBasis ι ℝ (fderiv ℝ i x).range)
    (he : ∀ k, fderiv ℝ i x (e k) = b k) :
    ∑ k, ⟪fderiv ℝ i x (e k), fderiv ℝ ν x (e k)⟫ = -⟪ν x, meanCurvatureVector i x⟫ := by
  have hterm (k : ι) :
      ⟪fderiv ℝ i x (e k), fderiv ℝ ν x (e k)⟫ =
        -⟪ν x, secondFundamentalForm ℝ i x (e k) (e k)⟫ := by
    rw [real_inner_comm]
    exact inner_fderiv_normalField_eq hi hν hνd (e k) (e k)
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_neg_distrib, ← inner_sum,
    ← meanCurvatureVector_eq_sum hinj b he]

end Weingarten

/-! ### 2. Codimension-two normal frames, gauge rotation, Ricci equation, and `J^⊥` -/

section RotNormal

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First leg of an `SO(2)` gauge-rotated normal frame:
`rotNormal₁ N₁ N₂ θ x = cos (θ x) • N₁ x + sin (θ x) • N₂ x`. -/
def rotNormal₁ (N₁ N₂ : V → E) (θ : V → ℝ) (x : V) : E :=
  Real.cos (θ x) • N₁ x + Real.sin (θ x) • N₂ x

/-- Second leg of an `SO(2)` gauge-rotated normal frame:
`rotNormal₂ N₁ N₂ θ x = -sin (θ x) • N₁ x + cos (θ x) • N₂ x`. -/
def rotNormal₂ (N₁ N₂ : V → E) (θ : V → ℝ) (x : V) : E :=
  -Real.sin (θ x) • N₁ x + Real.cos (θ x) • N₂ x

/-- Pointwise formula for `PaperLib.SubmanifoldVariation.rotNormal₁`. -/
theorem rotNormal₁_apply (N₁ N₂ : V → E) (θ : V → ℝ) (x : V) :
    rotNormal₁ N₁ N₂ θ x = Real.cos (θ x) • N₁ x + Real.sin (θ x) • N₂ x :=
  (rfl)

/-- Pointwise formula for `PaperLib.SubmanifoldVariation.rotNormal₂`. -/
theorem rotNormal₂_apply (N₁ N₂ : V → E) (θ : V → ℝ) (x : V) :
    rotNormal₂ N₁ N₂ θ x = -Real.sin (θ x) • N₁ x + Real.cos (θ x) • N₂ x :=
  (rfl)

end RotNormal

section CodimTwoFrame

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(N₁, N₂)` of vector fields is an **orthonormal normal pair** along `i : V → E` on
`s : Set V` if at every `x ∈ s`, both lie in `(Di(x)).rangeᗮ`, have unit norm, and are orthogonal.
-/
def IsOrthonormalNormalPairOn (i : V → E) (N₁ N₂ : V → E) (s : Set V) : Prop :=
  ∀ x ∈ s, N₁ x ∈ (fderiv ℝ i x).rangeᗮ ∧ N₂ x ∈ (fderiv ℝ i x).rangeᗮ ∧
    ‖N₁ x‖ = 1 ∧ ‖N₂ x‖ = 1 ∧ ⟪N₁ x, N₂ x⟫ = 0

/-- Definitional characterization of `PaperLib.SubmanifoldVariation.IsOrthonormalNormalPairOn`. -/
theorem isOrthonormalNormalPairOn_def (i : V → E) (N₁ N₂ : V → E) (s : Set V) :
    IsOrthonormalNormalPairOn i N₁ N₂ s ↔
      ∀ x ∈ s, N₁ x ∈ (fderiv ℝ i x).rangeᗮ ∧ N₂ x ∈ (fderiv ℝ i x).rangeᗮ ∧
        ‖N₁ x‖ = 1 ∧ ‖N₂ x‖ = 1 ∧ ⟪N₁ x, N₂ x⟫ = 0 :=
  Iff.rfl

/-- Unfolding equivalence for `PaperLib.SubmanifoldVariation.IsOrthonormalNormalPairOn`. -/
@[grind =]
theorem isOrthonormalNormalPairOn_iff (i : V → E) (N₁ N₂ : V → E) (s : Set V) :
    IsOrthonormalNormalPairOn i N₁ N₂ s ↔
      ∀ x ∈ s, N₁ x ∈ (fderiv ℝ i x).rangeᗮ ∧ N₂ x ∈ (fderiv ℝ i x).rangeᗮ ∧
        ‖N₁ x‖ = 1 ∧ ‖N₂ x‖ = 1 ∧ ⟪N₁ x, N₂ x⟫ = 0 :=
  Iff.rfl

/-- The first leg of an orthonormal normal pair is a normal vector field. -/
theorem IsOrthonormalNormalPairOn.isNormalFieldOn_left {i : V → E} {N₁ N₂ : V → E} {s : Set V}
    (h : IsOrthonormalNormalPairOn i N₁ N₂ s) : IsNormalFieldOn i N₁ s :=
  fun x hx ↦ (h x hx).1

/-- The second leg of an orthonormal normal pair is a normal vector field. -/
theorem IsOrthonormalNormalPairOn.isNormalFieldOn_right {i : V → E} {N₁ N₂ : V → E} {s : Set V}
    (h : IsOrthonormalNormalPairOn i N₁ N₂ s) : IsNormalFieldOn i N₂ s :=
  fun x hx ↦ (h x hx).2.1

/-- An `SO(2)` gauge rotation preserves orthonormal normal pairs on `s`. -/
theorem isOrthonormalNormalPairOn_rotNormal {i : V → E} {N₁ N₂ : V → E} {s : Set V}
    (hN : IsOrthonormalNormalPairOn i N₁ N₂ s) (θ : V → ℝ) :
    IsOrthonormalNormalPairOn i (rotNormal₁ N₁ N₂ θ) (rotNormal₂ N₁ N₂ θ) s := by
  intro x hx
  obtain ⟨hN₁, hN₂, hn₁, hn₂, h12⟩ := hN x hx
  have h21 : ⟪N₂ x, N₁ x⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hn₁sq : ⟪N₁ x, N₁ x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have hn₂sq : ⟪N₂ x, N₂ x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ hN₁) (Submodule.smul_mem _ _ hN₂),
    Submodule.add_mem _ (Submodule.smul_mem _ _ hN₁) (Submodule.smul_mem _ _ hN₂), ?_, ?_, ?_⟩
  · have hsq : ‖rotNormal₁ N₁ N₂ θ x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [rotNormal₁_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hn₁sq, hn₂sq, h12, h21, mul_one, mul_zero, add_zero, zero_add]
      simpa [sq] using Real.cos_sq_add_sin_sq (θ x)
    nlinarith [norm_nonneg (rotNormal₁ N₁ N₂ θ x)]
  · have hsq : ‖rotNormal₂ N₁ N₂ θ x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [rotNormal₂_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hn₁sq, hn₂sq, h12, h21, mul_one, mul_zero, add_zero, zero_add]
      simpa [sq] using Real.sin_sq_add_cos_sq (θ x)
    nlinarith [norm_nonneg (rotNormal₂ N₁ N₂ θ x)]
  · simp only [rotNormal₁_apply, rotNormal₂_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hn₁sq, hn₂sq, h12, h21]
    ring

end CodimTwoFrame

section CodimTwoGaugeAndRicci

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gauge transformation law for the normal connection on the first leg `rotNormal₁`:
`∇^⊥_v Ñ₁ = cos θ • ∇^⊥_v N₁ + sin θ • ∇^⊥_v N₂ + (Dθ v) • Ñ₂`. -/
theorem normalDeriv_rotNormal₁ {i : V → E} {N₁ N₂ : V → E} (θ : V → ℝ) {x : V}
    (hN₁ : N₁ x ∈ (fderiv ℝ i x).rangeᗮ) (hN₂ : N₂ x ∈ (fderiv ℝ i x).rangeᗮ)
    (hd₁ : DifferentiableAt ℝ N₁ x) (hd₂ : DifferentiableAt ℝ N₂ x)
    (hdθ : DifferentiableAt ℝ θ x) (v : V) :
    normalDeriv i (rotNormal₁ N₁ N₂ θ) x v =
      Real.cos (θ x) • normalDeriv i N₁ x v + Real.sin (θ x) • normalDeriv i N₂ x v +
        fderiv ℝ θ x v • rotNormal₂ N₁ N₂ θ x := by
  have hcos : HasFDerivAt (fun y ↦ Real.cos (θ y)) ((-Real.sin (θ x)) • fderiv ℝ θ x) x :=
    (Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x hdθ.hasFDerivAt
  have hsin : HasFDerivAt (fun y ↦ Real.sin (θ y)) (Real.cos (θ x) • fderiv ℝ θ x) x :=
    (Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x hdθ.hasFDerivAt
  have hd_rot :
      HasFDerivAt (fun y ↦ Real.cos (θ y) • N₁ y + Real.sin (θ y) • N₂ y)
        (Real.cos (θ x) • fderiv ℝ N₁ x + (-Real.sin (θ x) • fderiv ℝ θ x).smulRight (N₁ x) +
          (Real.sin (θ x) • fderiv ℝ N₂ x + (Real.cos (θ x) • fderiv ℝ θ x).smulRight (N₂ x))) x :=
    (hcos.smul hd₁.hasFDerivAt).add (hsin.smul hd₂.hasFDerivAt)
  rw [normalDeriv_def]
  change (fderiv ℝ i x).rangeᗮ.starProjection
      (fderiv ℝ (fun y ↦ Real.cos (θ y) • N₁ y + Real.sin (θ y) • N₂ y) x v) = _
  rw [hd_rot.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    ← normalDeriv_def]
  have hproj₁ : (fderiv ℝ i x).rangeᗮ.starProjection (N₁ x) = N₁ x :=
    Submodule.starProjection_eq_self_iff.mpr hN₁
  have hproj₂ : (fderiv ℝ i x).rangeᗮ.starProjection (N₂ x) = N₂ x :=
    Submodule.starProjection_eq_self_iff.mpr hN₂
  rw [hproj₁, hproj₂, rotNormal₂_apply]
  module

/-- Gauge transformation law for the normal connection on the second leg `rotNormal₂`:
`∇^⊥_v Ñ₂ = -sin θ • ∇^⊥_v N₁ + cos θ • ∇^⊥_v N₂ - (Dθ v) • Ñ₁`. -/
theorem normalDeriv_rotNormal₂ {i : V → E} {N₁ N₂ : V → E} (θ : V → ℝ) {x : V}
    (hN₁ : N₁ x ∈ (fderiv ℝ i x).rangeᗮ) (hN₂ : N₂ x ∈ (fderiv ℝ i x).rangeᗮ)
    (hd₁ : DifferentiableAt ℝ N₁ x) (hd₂ : DifferentiableAt ℝ N₂ x)
    (hdθ : DifferentiableAt ℝ θ x) (v : V) :
    normalDeriv i (rotNormal₂ N₁ N₂ θ) x v =
      -Real.sin (θ x) • normalDeriv i N₁ x v + Real.cos (θ x) • normalDeriv i N₂ x v -
        fderiv ℝ θ x v • rotNormal₁ N₁ N₂ θ x := by
  have hcos : HasFDerivAt (fun y ↦ Real.cos (θ y)) ((-Real.sin (θ x)) • fderiv ℝ θ x) x :=
    (Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x hdθ.hasFDerivAt
  have hsin : HasFDerivAt (fun y ↦ Real.sin (θ y)) (Real.cos (θ x) • fderiv ℝ θ x) x :=
    (Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x hdθ.hasFDerivAt
  have hd_rot :
      HasFDerivAt (fun y ↦ (-Real.sin (θ y)) • N₁ y + Real.cos (θ y) • N₂ y)
        ((-Real.sin (θ x)) • fderiv ℝ N₁ x + (-(Real.cos (θ x) • fderiv ℝ θ x)).smulRight (N₁ x) +
          (Real.cos (θ x) • fderiv ℝ N₂ x + (-Real.sin (θ x) • fderiv ℝ θ x).smulRight (N₂ x))) x :=
    (hsin.neg.smul hd₁.hasFDerivAt).add (hcos.smul hd₂.hasFDerivAt)
  rw [normalDeriv_def]
  change (fderiv ℝ i x).rangeᗮ.starProjection
      (fderiv ℝ (fun y ↦ (-Real.sin (θ y)) • N₁ y + Real.cos (θ y) • N₂ y) x v) = _
  rw [hd_rot.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply, map_add,
    map_smul, ← normalDeriv_def]
  have hproj₁ : (fderiv ℝ i x).rangeᗮ.starProjection (N₁ x) = N₁ x :=
    Submodule.starProjection_eq_self_iff.mpr hN₁
  have hproj₂ : (fderiv ℝ i x).rangeᗮ.starProjection (N₂ x) = N₂ x :=
    Submodule.starProjection_eq_self_iff.mpr hN₂
  rw [hproj₁, hproj₂, rotNormal₁_apply]
  module

omit [FiniteDimensional ℝ V] in
private theorem inner_fderiv_self_eq_zero_of_eventually_norm_eq_one {f : V → E} {x : V}
    (hf : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) (hfd : DifferentiableAt ℝ f x) (v : V) :
    ⟪fderiv ℝ f x v, f x⟫ = 0 := by
  have hsq : (fun y ↦ ⟪f y, f y⟫) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    hf.mono fun y hy ↦ by change ⟪f y, f y⟫ = 1; rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hd := hfd.hasFDerivAt.inner ℝ hfd.hasFDerivAt
  have hz : HasFDerivAt (fun y ↦ ⟪f y, f y⟫) (0 : V →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hsq
  have heq := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) (hd.unique hz)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at heq
  simp only [zero_apply] at heq
  rw [real_inner_comm (fderiv ℝ f x v)] at heq
  linarith

omit [FiniteDimensional ℝ V] in
private theorem inner_fderiv_swap_of_eventually_inner_eq_zero {f g : V → E} {x : V}
    (hfg : ∀ᶠ y in 𝓝 x, ⟪f y, g y⟫ = 0)
    (hfd : DifferentiableAt ℝ f x) (hgd : DifferentiableAt ℝ g x) (v : V) :
    ⟪fderiv ℝ g x v, f x⟫ = -⟪fderiv ℝ f x v, g x⟫ := by
  have hd := hfd.hasFDerivAt.inner ℝ hgd.hasFDerivAt
  have hz : HasFDerivAt (fun y ↦ ⟪f y, g y⟫) (0 : V →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hfg
  have heq := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) (hd.unique hz)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at heq
  simp only [zero_apply] at heq
  rw [real_inner_comm]
  linarith

private theorem starProjection_orthogonal_eq_of_finrank_eq_two {i : V → E} {N₁ N₂ : V → E}
    {s : Set V} {x : V} (hx : x ∈ s) (hN : IsOrthonormalNormalPairOn i N₁ N₂ s)
    (hdim : Module.finrank ℝ (fderiv ℝ i x).rangeᗮ = 2) (z : E) :
    ((fderiv ℝ i x).rangeᗮ.starProjection z : E) = ⟪N₁ x, z⟫ • N₁ x + ⟪N₂ x, z⟫ • N₂ x := by
  obtain ⟨hN₁, hN₂, hn₁, hn₂, h12⟩ := hN x hx
  set K := (fderiv ℝ i x).rangeᗮ
  let _ : FiniteDimensional ℝ K := Module.finite_of_finrank_pos (by omega)
  let u : Fin 2 → K := ![⟨N₁ x, hN₁⟩, ⟨N₂ x, hN₂⟩]
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j k
    fin_cases j <;> fin_cases k <;> simp [u, hn₁, hn₂, h12, real_inner_comm]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ K := by simp [K, hdim]
  let b := (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent
    hcard).toOrthonormalBasis (by simpa using hu)
  have hb0 : (b 0 : E) = N₁ x := by
    simp [b, u, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hb1 : (b 1 : E) = N₂ x := by
    simp [b, u, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hrepr := congrArg (Subtype.val : K → E)
    (b.sum_repr ⟨K.starProjection z, Submodule.starProjection_apply_mem K z⟩)
  rw [Submodule.coe_sum, Fin.sum_univ_two] at hrepr
  simp only [SetLike.val_smul, b.repr_apply_apply, Submodule.coe_inner, hb0, hb1] at hrepr
  rw [← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hN₁,
    Submodule.starProjection_eq_self_iff.mpr hN₂] at hrepr
  exact hrepr.symm

private theorem normalDeriv_codim2_legs {i : V → E} {N₁ N₂ : V → E} {s : Set V}
    (hs : IsOpen s) {x : V} (hx : x ∈ s) (hN : IsOrthonormalNormalPairOn i N₁ N₂ s)
    (hdim : Module.finrank ℝ (fderiv ℝ i x).rangeᗮ = 2)
    (hd₁ : DifferentiableAt ℝ N₁ x) (hd₂ : DifferentiableAt ℝ N₂ x) (v : V) :
    normalDeriv i N₁ x v = ⟪fderiv ℝ N₁ x v, N₂ x⟫ • N₂ x ∧
      normalDeriv i N₂ x v = -⟪fderiv ℝ N₁ x v, N₂ x⟫ • N₁ x := by
  have hs_nhds : s ∈ 𝓝 x := hs.mem_nhds hx
  have hn₁ : ⟪fderiv ℝ N₁ x v, N₁ x⟫ = 0 :=
    inner_fderiv_self_eq_zero_of_eventually_norm_eq_one
      (eventually_of_mem hs_nhds fun y hy ↦ (hN y hy).2.2.1) hd₁ v
  have hn₂ : ⟪fderiv ℝ N₂ x v, N₂ x⟫ = 0 :=
    inner_fderiv_self_eq_zero_of_eventually_norm_eq_one
      (eventually_of_mem hs_nhds fun y hy ↦ (hN y hy).2.2.2.1) hd₂ v
  have hswap : ⟪fderiv ℝ N₂ x v, N₁ x⟫ = -⟪fderiv ℝ N₁ x v, N₂ x⟫ :=
    inner_fderiv_swap_of_eventually_inner_eq_zero
      (eventually_of_mem hs_nhds fun y hy ↦ (hN y hy).2.2.2.2) hd₁ hd₂ v
  refine ⟨?_, ?_⟩
  · rw [normalDeriv_def, starProjection_orthogonal_eq_of_finrank_eq_two hx hN hdim,
      real_inner_comm _ (N₁ x), hn₁, zero_smul, zero_add, real_inner_comm _ (N₂ x)]
  · rw [normalDeriv_def, starProjection_orthogonal_eq_of_finrank_eq_two hx hN hdim,
      real_inner_comm _ (N₁ x), hswap, real_inner_comm _ (N₂ x), hn₂, zero_smul, add_zero]

/-- In codimension `2`, the normal connection on `rotNormal₁ N₁ N₂ θ` simplifies to
`(⟪D N₁(x) v, N₂ x⟫ + Dθ(x) v) • rotNormal₂ N₁ N₂ θ x`. -/
theorem normalDeriv_rotNormal₁_of_finrank_eq_two {i : V → E} {N₁ N₂ : V → E} {s : Set V}
    (hs : IsOpen s) {x : V} (hx : x ∈ s) (hN : IsOrthonormalNormalPairOn i N₁ N₂ s)
    (hdim : Module.finrank ℝ (fderiv ℝ i x).rangeᗮ = 2)
    (hd₁ : DifferentiableAt ℝ N₁ x) (hd₂ : DifferentiableAt ℝ N₂ x)
    (θ : V → ℝ) (hdθ : DifferentiableAt ℝ θ x) (v : V) :
    normalDeriv i (rotNormal₁ N₁ N₂ θ) x v =
      (⟪fderiv ℝ N₁ x v, N₂ x⟫ + fderiv ℝ θ x v) • rotNormal₂ N₁ N₂ θ x := by
  obtain ⟨h1, h2⟩ := normalDeriv_codim2_legs hs hx hN hdim hd₁ hd₂ v
  rw [normalDeriv_rotNormal₁ θ (hN x hx).1 (hN x hx).2.1 hd₁ hd₂ hdθ v, h1, h2, rotNormal₂_apply]
  module

/-- In codimension `2`, the normal connection on `rotNormal₂ N₁ N₂ θ` simplifies to
`-(⟪D N₁(x) v, N₂ x⟫ + Dθ(x) v) • rotNormal₁ N₁ N₂ θ x`. -/
theorem normalDeriv_rotNormal₂_of_finrank_eq_two {i : V → E} {N₁ N₂ : V → E} {s : Set V}
    (hs : IsOpen s) {x : V} (hx : x ∈ s) (hN : IsOrthonormalNormalPairOn i N₁ N₂ s)
    (hdim : Module.finrank ℝ (fderiv ℝ i x).rangeᗮ = 2)
    (hd₁ : DifferentiableAt ℝ N₁ x) (hd₂ : DifferentiableAt ℝ N₂ x)
    (θ : V → ℝ) (hdθ : DifferentiableAt ℝ θ x) (v : V) :
    normalDeriv i (rotNormal₂ N₁ N₂ θ) x v =
      -(⟪fderiv ℝ N₁ x v, N₂ x⟫ + fderiv ℝ θ x v) • rotNormal₁ N₁ N₂ θ x := by
  obtain ⟨h1, h2⟩ := normalDeriv_codim2_legs hs hx hN hdim hd₁ hd₂ v
  rw [normalDeriv_rotNormal₂ θ (hN x hx).1 (hN x hx).2.1 hd₁ hd₂ hdθ v, h1, h2, rotNormal₁_apply]
  module

/-- **Existence of a pointwise parallel codimension-two normal frame.** Given a differentiable
orthonormal normal pair `(N₁, N₂)` on an open neighborhood `s` of `x` in codimension `2`, there
exists a smooth `SO(2)` gauge angle `θ : V → ℝ` whose rotated frame is orthonormal on `s` and has
vanishing normal connection at `x`. -/
theorem exists_normalDeriv_eq_zero_at {i : V → E} {N₁ N₂ : V → E} {s : Set V}
    (hs : IsOpen s) {x : V} (hx : x ∈ s)
    (hN : IsOrthonormalNormalPairOn i N₁ N₂ s)
    (hdim : Module.finrank ℝ (fderiv ℝ i x).rangeᗮ = 2)
    (hd₁ : DifferentiableAt ℝ N₁ x) (hd₂ : DifferentiableAt ℝ N₂ x) :
    ∃ θ : V → ℝ, ContDiff ℝ ∞ θ ∧
      IsOrthonormalNormalPairOn i (rotNormal₁ N₁ N₂ θ) (rotNormal₂ N₁ N₂ θ) s ∧
      (∀ v : V, normalDeriv i (rotNormal₁ N₁ N₂ θ) x v = 0) ∧
      (∀ v : V, normalDeriv i (rotNormal₂ N₁ N₂ θ) x v = 0) := by
  let L : V →L[ℝ] ℝ := -(innerSL ℝ (N₂ x)).comp (fderiv ℝ N₁ x)
  let θ : V → ℝ := fun y ↦ L (y - x)
  have hθ_smooth : ContDiff ℝ ∞ θ := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hθ_deriv : HasFDerivAt θ (L.comp (ContinuousLinearMap.id ℝ V)) x :=
    L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  refine ⟨θ, hθ_smooth, isOrthonormalNormalPairOn_rotNormal hN θ, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [normalDeriv_rotNormal₁_of_finrank_eq_two hs hx hN hdim hd₁ hd₂ θ
      hθ_deriv.differentiableAt v, hθ_deriv.fderiv]
    simp [L, real_inner_comm _ (N₂ x)]
  · rw [normalDeriv_rotNormal₂_of_finrank_eq_two hs hx hN hdim hd₁ hd₂ θ
      hθ_deriv.differentiableAt v, hθ_deriv.fderiv]
    simp [L, real_inner_comm _ (N₂ x)]

/-- **The Ricci equation in codimension two.** For a `C²` immersion `i` with two-dimensional
normal space at `x` and a `C²` orthonormal normal pair `(N₁, N₂)` on an open neighborhood `s` of
`x`, the exterior derivative of the normal connection 1-form `v ↦ ⟪D N₁ v, N₂⟫` equals the
induced metric pairing with the commutator `[S_{N₁}, S_{N₂}]`. -/
theorem normalCurvature_eq_commutator_shapeOperator {i : V → E} {N₁ N₂ : V → E}
    {s : Set V} (hs : IsOpen s) {x : V} (hx : x ∈ s)
    (hi : ContDiffAt ℝ 2 i x) (hinj : Function.Injective (fderiv ℝ i x))
    (hdim : Module.finrank ℝ (fderiv ℝ i x).rangeᗮ = 2)
    (hN : IsOrthonormalNormalPairOn i N₁ N₂ s)
    (hN₁ : ContDiffOn ℝ 2 N₁ s) (hN₂ : ContDiffOn ℝ 2 N₂ s) (v w : V) :
    fderiv ℝ (fun y ↦ ⟪fderiv ℝ N₁ y w, N₂ y⟫) x v -
        fderiv ℝ (fun y ↦ ⟪fderiv ℝ N₁ y v, N₂ y⟫) x w =
      ⟪fderiv ℝ i x
          ((shapeOperator i x (N₁ x) * shapeOperator i x (N₂ x) -
            shapeOperator i x (N₂ x) * shapeOperator i x (N₁ x)) v),
        fderiv ℝ i x w⟫ := by
  have hN₁x : ContDiffAt ℝ 2 N₁ x := hN₁.contDiffAt (hs.mem_nhds hx)
  have hN₂x : ContDiffAt ℝ 2 N₂ x := hN₂.contDiffAt (hs.mem_nhds hx)
  have hd₁ : DifferentiableAt ℝ N₁ x := hN₁x.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ N₂ x := hN₂x.differentiableAt (by norm_num)
  have hdw := ((hN₁x.hasFDerivAt_fderiv_apply le_rfl w).inner ℝ hd₂.hasFDerivAt).fderiv
  have hdv := ((hN₁x.hasFDerivAt_fderiv_apply le_rfl v).inner ℝ hd₂.hasFDerivAt).fderiv
  have hvw := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) hdw
  have hwv := congrArg (fun L : V →L[ℝ] ℝ ↦ L w) hdv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hvw hwv
  simp only [ContinuousLinearMap.flip_apply] at hvw hwv
  have hsymm : fderiv ℝ (fderiv ℝ N₁) x v w = fderiv ℝ (fderiv ℝ N₁) x w v :=
    (hN₁x.isSymmSndFDerivAt (by simp)).eq v w
  have hν₁ : ∀ᶠ y in 𝓝 x, N₁ y ∈ (fderiv ℝ i y).rangeᗮ :=
    hN.isNormalFieldOn_left.eventually_mem_orthogonal hs hx
  have hν₂ : ∀ᶠ y in 𝓝 x, N₂ y ∈ (fderiv ℝ i y).rangeᗮ :=
    hN.isNormalFieldOn_right.eventually_mem_orthogonal hs hx
  have hcross : ∀ u z : V,
      ⟪fderiv ℝ N₁ x u, fderiv ℝ N₂ x z⟫ =
        ⟪fderiv ℝ i x (shapeOperator i x (N₁ x) u),
          fderiv ℝ i x (shapeOperator i x (N₂ x) z)⟫ := by
    intro u z
    rw [weingarten_eq hinj hi hν₁ hd₁ u, weingarten_eq hinj hi hν₂ hd₂ z]
    obtain ⟨hn₁u, _⟩ := normalDeriv_codim2_legs hs hx hN hdim hd₁ hd₂ u
    obtain ⟨_, hn₂z⟩ := normalDeriv_codim2_legs hs hx hN hdim hd₁ hd₂ z
    have h01 : ⟪-fderiv ℝ i x (shapeOperator i x (N₁ x) u), normalDeriv i N₂ x z⟫ = 0 := by
      rw [inner_neg_left]
      exact neg_eq_zero.mpr (Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self _ _) (normalDeriv_apply_mem_orthogonal _ _ _ _))
    have h02 : ⟪normalDeriv i N₁ x u, -fderiv ℝ i x (shapeOperator i x (N₂ x) z)⟫ = 0 := by
      rw [real_inner_comm, inner_neg_left]
      exact neg_eq_zero.mpr (Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self _ _) (normalDeriv_apply_mem_orthogonal _ _ _ _))
    have h12 : ⟪N₁ x, N₂ x⟫ = 0 := (hN x hx).2.2.2.2
    have h21 : ⟪N₂ x, N₁ x⟫ = 0 := by rw [real_inner_comm]; exact h12
    have h03 : ⟪normalDeriv i N₁ x u, normalDeriv i N₂ x z⟫ = 0 := by
      rw [hn₁u, hn₂z, real_inner_smul_left, real_inner_smul_right, h21, mul_zero, mul_zero]
    simp only [inner_add_left, inner_add_right, h01, h02, h03, add_zero, inner_neg_neg]
  have hterm1 : ⟪fderiv ℝ N₁ x w, fderiv ℝ N₂ x v⟫ =
      ⟪fderiv ℝ i x ((shapeOperator i x (N₁ x) * shapeOperator i x (N₂ x)) v),
        fderiv ℝ i x w⟫ := by
    rw [hcross w v, hi.inner_fderiv_shapeOperator_apply_comm (N₁ x) w (shapeOperator i x (N₂ x) v),
      real_inner_comm]
    rfl
  have hterm2 : ⟪fderiv ℝ N₁ x v, fderiv ℝ N₂ x w⟫ =
      ⟪fderiv ℝ i x ((shapeOperator i x (N₂ x) * shapeOperator i x (N₁ x)) v),
        fderiv ℝ i x w⟫ := by
    rw [hcross v w]
    exact (hi.inner_fderiv_shapeOperator_apply_comm (N₂ x) (shapeOperator i x (N₁ x) v) w).symm
  rw [hvw, hwv, hsymm]
  have hdiff :
      (⟪fderiv ℝ N₁ x w, fderiv ℝ N₂ x v⟫ + ⟪fderiv ℝ (fderiv ℝ N₁) x w v, N₂ x⟫) -
        (⟪fderiv ℝ N₁ x v, fderiv ℝ N₂ x w⟫ + ⟪fderiv ℝ (fderiv ℝ N₁) x w v, N₂ x⟫) =
      ⟪fderiv ℝ N₁ x w, fderiv ℝ N₂ x v⟫ - ⟪fderiv ℝ N₁ x v, fderiv ℝ N₂ x w⟫ := by ring
  rw [hdiff, hterm1, hterm2, ← inner_sub_left, ← map_sub, LinearMap.sub_apply]

/-- **Ricci obstruction to parallel normal frames.** If `N₁` has vanishing normal derivative on
an open neighborhood `s` of `x` in codimension `2`, then the shape operators `S_{N₁(x)}` and
`S_{N₂(x)}` commute. -/
theorem commutator_shapeOperator_eq_zero_of_normalDeriv_eq_zero {i : V → E} {N₁ N₂ : V → E}
    {s : Set V} (hs : IsOpen s) {x : V} (hx : x ∈ s)
    (hi : ContDiffAt ℝ 2 i x) (hinj : Function.Injective (fderiv ℝ i x))
    (hdim : Module.finrank ℝ (fderiv ℝ i x).rangeᗮ = 2)
    (hN : IsOrthonormalNormalPairOn i N₁ N₂ s)
    (hN₁ : ContDiffOn ℝ 2 N₁ s) (hN₂ : ContDiffOn ℝ 2 N₂ s)
    (hnd : ∀ y ∈ s, normalDeriv i N₁ y = 0) :
    shapeOperator i x (N₁ x) * shapeOperator i x (N₂ x) =
      shapeOperator i x (N₂ x) * shapeOperator i x (N₁ x) := by
  have hω : ∀ u : V, (fun y ↦ ⟪fderiv ℝ N₁ y u, N₂ y⟫) =ᶠ[𝓝 x] 0 := by
    intro u
    refine eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ ?_
    change ⟪fderiv ℝ N₁ y u, N₂ y⟫ = 0
    have hproj : (fderiv ℝ i y).rangeᗮ.starProjection (N₂ y) = N₂ y :=
      Submodule.starProjection_eq_self_iff.mpr (hN y hy).2.1
    rw [← hproj, ← Submodule.inner_starProjection_left_eq_right,
      ← normalDeriv_def, hnd y hy, Pi.zero_apply, inner_zero_left]
  ext v
  refine eq_of_forall_inner_comp (L := (fderiv ℝ i x : V →ₗ[ℝ] E)) hinj fun w ↦ ?_
  have hricci :=
    (normalCurvature_eq_commutator_shapeOperator hs hx hi hinj hdim hN hN₁ hN₂ v w).symm
  have hf0 : fderiv ℝ (0 : V → ℝ) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  rw [(hω w).fderiv_eq, (hω v).fderiv_eq, hf0] at hricci
  simp only [zero_apply, sub_self, LinearMap.sub_apply, map_sub, inner_sub_left,
    sub_eq_zero] at hricci
  exact hricci

end CodimTwoGaugeAndRicci

section NormalRot90

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `90°` normal rotation operator `J^⊥(w) = ⟪N₂, w⟫ • N₁ - ⟪N₁, w⟫ • N₂` associated with a
pair `(N₁, N₂)` in `E`. -/
def normalRot90 (N₁ N₂ : E) : E →ₗ[ℝ] E :=
  (innerₗ E N₂).smulRight N₁ - (innerₗ E N₁).smulRight N₂

/-- Definitional formula for `PaperLib.SubmanifoldVariation.normalRot90`. -/
theorem normalRot90_def (N₁ N₂ : E) :
    normalRot90 N₁ N₂ = (innerₗ E N₂).smulRight N₁ - (innerₗ E N₁).smulRight N₂ :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.SubmanifoldVariation.normalRot90`. -/
@[simp]
theorem normalRot90_apply (N₁ N₂ w : E) :
    normalRot90 N₁ N₂ w = ⟪N₂, w⟫ • N₁ - ⟪N₁, w⟫ • N₂ :=
  (rfl)

/-- `normalRot90 N₁ N₂ w` is always orthogonal to `w`. -/
theorem inner_normalRot90_self (N₁ N₂ w : E) :
    ⟪normalRot90 N₁ N₂ w, w⟫ = 0 := by
  simp only [normalRot90_apply, inner_sub_left, real_inner_smul_left]
  ring

/-- `normalRot90 N₁ N₂` preserves norms on `span {N₁, N₂}` when `(N₁, N₂)` is orthonormal. -/
theorem norm_sq_normalRot90 {N₁ N₂ w : E} (h₁ : ‖N₁‖ = 1) (h₂ : ‖N₂‖ = 1)
    (h₁₂ : ⟪N₁, N₂⟫ = 0) (hw : w ∈ Submodule.span ℝ ({N₁, N₂} : Set E)) :
    ‖normalRot90 N₁ N₂ w‖ ^ 2 = ‖w‖ ^ 2 := by
  obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hw
  have h21 : ⟪N₂, N₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  have hn₁ : ⟪N₁, N₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have hn₂ : ⟪N₂, N₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [normalRot90_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hn₁, hn₂, h₁₂, h21]
  ring

/-- Norm-squared identity for `a • w + b • normalRot90 N₁ N₂ w` when `w ∈ span {N₁, N₂}`. -/
theorem norm_sq_linear_comb_normalRot90 {N₁ N₂ w : E} (h₁ : ‖N₁‖ = 1) (h₂ : ‖N₂‖ = 1)
    (h₁₂ : ⟪N₁, N₂⟫ = 0) (hw : w ∈ Submodule.span ℝ ({N₁, N₂} : Set E)) (a b : ℝ) :
    ‖a • w + b • normalRot90 N₁ N₂ w‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖w‖ ^ 2 := by
  have h0 : ⟪w, normalRot90 N₁ N₂ w⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_normalRot90_self N₁ N₂ w
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    h0, mul_zero, mul_zero, mul_zero, add_zero, norm_sq_normalRot90 h₁ h₂ h₁₂ hw]
  ring

/-- Vanishing characterization for `a • w + b • normalRot90 N₁ N₂ w` when `w ∈ span {N₁, N₂}`. -/
theorem linear_comb_normalRot90_eq_zero_iff {N₁ N₂ w : E} (h₁ : ‖N₁‖ = 1)
    (h₂ : ‖N₂‖ = 1) (h₁₂ : ⟪N₁, N₂⟫ = 0) (hw : w ∈ Submodule.span ℝ ({N₁, N₂} : Set E))
    (a b : ℝ) :
    a • w + b • normalRot90 N₁ N₂ w = 0 ↔ (a = 0 ∧ b = 0) ∨ w = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff,
    norm_sq_linear_comb_normalRot90 h₁ h₂ h₁₂ hw a b, mul_eq_zero,
    add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b),
    sq_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero]

/-- **`SO(2)` invariance of `normalRot90`.** Rotating `(N₁, N₂)` by any angle `θ` leaves
`normalRot90 N₁ N₂` unchanged. -/
theorem normalRot90_so2_invariant (N₁ N₂ : E) (θ : ℝ) :
    normalRot90 (Real.cos θ • N₁ + Real.sin θ • N₂)
      (-Real.sin θ • N₁ + Real.cos θ • N₂) = normalRot90 N₁ N₂ := by
  ext w
  simp only [normalRot90_apply, inner_add_left, real_inner_smul_left]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    ((-Real.sin θ * ⟪N₁, w⟫ + Real.cos θ * ⟪N₂, w⟫) • (Real.cos θ • N₁ + Real.sin θ • N₂) -
        (Real.cos θ * ⟪N₁, w⟫ + Real.sin θ * ⟪N₂, w⟫) • (-Real.sin θ • N₁ + Real.cos θ • N₂))
      = ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * ⟪N₂, w⟫) • N₁ -
          ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * ⟪N₁, w⟫) • N₂ := by module
    _ = ⟪N₂, w⟫ • N₁ - ⟪N₁, w⟫ • N₂ := by rw [hcs, one_mul, one_mul]

end NormalRot90

/-! ### 3. Tubular normal coordinates and ambient divergence of normal extensions -/

section TubularBasic

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **tubular map** `tubularMap i N (x, t) = i x + ∑ k, t k • N k x` associated with a map
`i : V → E` and normal frame `N : Fin c → V → E`. -/
def tubularMap {c : ℕ} (i : V → E) (N : Fin c → V → E) (p : V × (Fin c → ℝ)) : E :=
  i p.1 + ∑ k, p.2 k • N k p.1

/-- Definitional formula for `PaperLib.SubmanifoldVariation.tubularMap`. -/
theorem tubularMap_def {c : ℕ} (i : V → E) (N : Fin c → V → E) (p : V × (Fin c → ℝ)) :
    tubularMap i N p = i p.1 + ∑ k, p.2 k • N k p.1 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.SubmanifoldVariation.tubularMap`. -/
theorem tubularMap_apply {c : ℕ} (i : V → E) (N : Fin c → V → E) (p : V × (Fin c → ℝ)) :
    tubularMap i N p = i p.1 + ∑ k, p.2 k • N k p.1 :=
  (rfl)

/-- On the zero section `(x, 0)`, `PaperLib.SubmanifoldVariation.tubularMap` agrees with `i`. -/
@[simp]
theorem tubularMap_zero {c : ℕ} (i : V → E) (N : Fin c → V → E) (x : V) :
    tubularMap i N (x, 0) = i x := by
  simp only [tubularMap_def, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

end TubularBasic

section TubularCoordinates

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **First-order jet of `tubularMap` along the zero section.** Differentiability of `i` and
continuity of `N k` at `x` suffice for `tubularMap i N` to be differentiable at `(x, 0)` with
derivative `(v, t) ↦ Di(x) v + ∑ k, t k • N k x`. -/
theorem hasFDerivAt_tubularMap_zero {c : ℕ} {i : V → E} {N : Fin c → V → E} {x : V}
    (hi : DifferentiableAt ℝ i x) (hN : ∀ k, ContinuousAt (N k) x) :
    HasFDerivAt (tubularMap i N)
      ((fderiv ℝ i x).coprod
        (∑ k : Fin c, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k).smulRight
          (N k x)))
      (x, 0) := by
  have hterm (k : Fin c) :
      HasFDerivAt (fun p : V × (Fin c → ℝ) ↦ p.2 k • N k p.1)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k).comp
          (ContinuousLinearMap.snd ℝ V (Fin c → ℝ))).smulRight (N k x))
        (x, 0) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    have htend :
        Tendsto (fun h : V × (Fin c → ℝ) ↦ ‖N k (x + h.1) - N k x‖) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun v : V ↦ N k (x + v)) 0 :=
        ContinuousAt.comp (by simpa using hN k) (continuousAt_const.add continuousAt_id)
      simpa using ((hcont.tendsto.comp continuousAt_fst.tendsto).sub_const (N k x)).norm
    filter_upwards [htend.eventually_le_const hε] with h hh
    have hk_le : ‖h.2 k‖ ≤ ‖h‖ := (norm_le_pi_norm h.2 k).trans (le_max_right _ _)
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, zero_add, zero_smul,
      sub_zero]
    change ‖h.2 k • N k (x + h.1) - h.2 k • N k x‖ ≤ ε * ‖h‖
    rw [← smul_sub, norm_smul]
    exact (mul_le_mul hk_le hh (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hsum :
      HasFDerivAt (fun p : V × (Fin c → ℝ) ↦ ∑ k, p.2 k • N k p.1)
        (∑ k : Fin c, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k).comp
          (ContinuousLinearMap.snd ℝ V (Fin c → ℝ))).smulRight (N k x))
        (x, 0) :=
    HasFDerivAt.fun_sum fun k _ ↦ hterm k
  have htot :
      HasFDerivAt (tubularMap i N)
        ((fderiv ℝ i x).comp (ContinuousLinearMap.fst ℝ V (Fin c → ℝ)) +
          ∑ k : Fin c, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k).comp
            (ContinuousLinearMap.snd ℝ V (Fin c → ℝ))).smulRight (N k x))
        (x, 0) :=
    (hi.hasFDerivAt.comp (x, 0) hasFDerivAt_fst).add hsum
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_)
  simp [ContinuousLinearMap.coprod_apply]

/-- Smoothness of `PaperLib.SubmanifoldVariation.tubularMap` at `(x, 0)` when `i` and each
`N k` are `C^n` at `x`. -/
theorem contDiffAt_tubularMap {c : ℕ} {n : WithTop ℕ∞} {i : V → E}
    {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) :
    ContDiffAt ℝ n (tubularMap i N) (x, 0) :=
  (hi.comp (x, 0) contDiffAt_fst).add
    (ContDiffAt.sum fun k _ ↦
      ((contDiffAt_apply ℝ (fun _ : Fin c ↦ ℝ) k 0).comp (x, 0) contDiffAt_snd).smul
        ((hN k).comp (x, 0) contDiffAt_fst))

end TubularCoordinates

section TubularInverseAndDivergence

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem coe_ofBijective_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f : A →L[ℝ] B) (h1 : f.ker = ⊥) (h2 : f.range = ⊤) (a : A) :
    ContinuousLinearEquiv.ofBijective f h1 h2 a = f a :=
  DFunLike.congr_fun (ContinuousLinearEquiv.coe_ofBijective f h1 h2) a

/-- The differential of `tubularMap i N` at `(x, 0)` as a continuous linear equivalence
`(V × (Fin c → ℝ)) ≃L[ℝ] E` when `i` is an immersion at `x` and `(N 0 x, ..., N (c-1) x)` is
an orthonormal normal frame spanning the normal space. -/
def tubularFDerivEquiv {c : ℕ} {i : V → E} {N : Fin c → V → E} {x : V}
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    (V × (Fin c → ℝ)) ≃L[ℝ] E := by
  let L : (V × (Fin c → ℝ)) →L[ℝ] E :=
    (fderiv ℝ i x).coprod
      (∑ k : Fin c, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) k).smulRight
        (N k x))
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, t⟩ hvt
    simp only [L, ContinuousLinearMap.coprod_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      at hvt
    have htan : fderiv ℝ i x v ∈ (fderiv ℝ i x).range := LinearMap.mem_range_self _ v
    have hnor : (∑ k : Fin c, t k • N k x) ∈ (fderiv ℝ i x).rangeᗮ :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hN_orth k)
    have hcross : ⟪fderiv ℝ i x v, ∑ k : Fin c, t k • N k x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal htan hnor
    have hv0 : fderiv ℝ i x v = 0 := by
      have hsq : ‖fderiv ℝ i x v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        calc
          ⟪fderiv ℝ i x v, fderiv ℝ i x v⟫
            = ⟪fderiv ℝ i x v, fderiv ℝ i x v + ∑ k : Fin c, t k • N k x⟫ := by
                rw [inner_add_right, hcross, add_zero]
          _ = 0 := by rw [hvt, inner_zero_right]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hv : v = 0 := hinj (hv0.trans (map_zero _).symm)
    have ht : t = 0 := by
      ext j
      have hj := congrArg (fun z : E ↦ ⟪z, N j x⟫) hvt
      rw [hv0, zero_add, sum_inner, inner_zero_left] at hj
      simp only [real_inner_smul_left, orthonormal_iff_ite.mp hN_on, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      exact hj
    exact Prod.ext hv ht
  have hfin : Module.finrank ℝ (V × (Fin c → ℝ)) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim]
  have hrange : LinearMap.range L.toLinearMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hLinj, hfin]
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLinj) hrange

/-- Definitional evaluation of `PaperLib.SubmanifoldVariation.tubularFDerivEquiv`. -/
theorem tubularFDerivEquiv_def {c : ℕ} {i : V → E} {N : Fin c → V → E} {x : V}
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) (p : V × (Fin c → ℝ)) :
    tubularFDerivEquiv hinj hN_orth hN_on hdim p =
      fderiv ℝ i x p.1 + ∑ k, p.2 k • N k x := by
  dsimp only [tubularFDerivEquiv]
  rw [coe_ofBijective_apply]
  simp only [ContinuousLinearMap.coprod_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

/-- Pointwise evaluation of `PaperLib.SubmanifoldVariation.tubularFDerivEquiv`. -/
@[simp]
theorem tubularFDerivEquiv_apply {c : ℕ} {i : V → E} {N : Fin c → V → E} {x : V}
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) (p : V × (Fin c → ℝ)) :
    tubularFDerivEquiv hinj hN_orth hN_on hdim p =
      fderiv ℝ i x p.1 + ∑ k, p.2 k • N k x :=
  tubularFDerivEquiv_def hinj hN_orth hN_on hdim p

/-- Inverse action of `tubularFDerivEquiv` on tangent vectors `Di(x) v`. -/
@[simp]
theorem tubularFDerivEquiv_symm_apply_tangent {c : ℕ} {i : V → E} {N : Fin c → V → E} {x : V}
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) (v : V) :
    (tubularFDerivEquiv hinj hN_orth hN_on hdim).symm (fderiv ℝ i x v) = (v, 0) := by
  apply (tubularFDerivEquiv hinj hN_orth hN_on hdim).injective
  simp

/-- Inverse action of `tubularFDerivEquiv` on normal frame vectors `N k x`. -/
@[simp]
theorem tubularFDerivEquiv_symm_apply_normal {c : ℕ} {i : V → E} {N : Fin c → V → E} {x : V}
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) (k : Fin c) :
    (tubularFDerivEquiv hinj hN_orth hN_on hdim).symm (N k x) = (0, Pi.single k 1) := by
  apply (tubularFDerivEquiv hinj hN_orth hN_on hdim).injective
  simp

private theorem tubularFDerivEquiv_symm_fst_of_mem_orthogonal {c : ℕ} {i : V → E}
    {N : Fin c → V → E} {x : V} (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c)
    {w : E} (hw : w ∈ (fderiv ℝ i x).rangeᗮ) :
    ((tubularFDerivEquiv hinj hN_orth hN_on hdim).symm w).1 = 0 := by
  set p := (tubularFDerivEquiv hinj hN_orth hN_on hdim).symm w
  have hp : fderiv ℝ i x p.1 + ∑ k, p.2 k • N k x = w := by
    rw [← tubularFDerivEquiv_apply hinj hN_orth hN_on hdim]
    exact (tubularFDerivEquiv hinj hN_orth hN_on hdim).apply_symm_apply w
  have htan : fderiv ℝ i x p.1 ∈ (fderiv ℝ i x).range := LinearMap.mem_range_self _ p.1
  have hnor : fderiv ℝ i x p.1 ∈ (fderiv ℝ i x).rangeᗮ := by
    have heq : fderiv ℝ i x p.1 = w - ∑ k, p.2 k • N k x := eq_sub_of_add_eq hp
    rw [heq]
    exact Submodule.sub_mem _ hw (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hN_orth k))
  have h0 : fderiv ℝ i x p.1 = 0 :=
    inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal htan hnor)
  exact hinj (h0.trans (map_zero _).symm)

/-- Fréchet derivative of `PaperLib.SubmanifoldVariation.tubularMap` at `(x, 0)` expressed via
`PaperLib.SubmanifoldVariation.tubularFDerivEquiv`. -/
theorem hasFDerivAt_tubularMap_zero_equiv {c : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    {i : V → E} {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    HasFDerivAt (tubularMap i N)
      (tubularFDerivEquiv hinj hN_orth hN_on hdim : (V × (Fin c → ℝ)) →L[ℝ] E) (x, 0) := by
  refine (hasFDerivAt_tubularMap_zero (hi.differentiableAt hn)
    fun k ↦ (hN k).continuousAt).congr_fderiv (ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_)
  simp [ContinuousLinearMap.coprod_apply]

/-- Local inverse chart `OpenPartialHomeomorph (V × (Fin c → ℝ)) E` for `tubularMap i N` near
`(x, 0)` constructed via the inverse function theorem. -/
def tubularLocalHomeomorph {c : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0) {i : V → E}
    {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    OpenPartialHomeomorph (V × (Fin c → ℝ)) E :=
  ContDiffAt.toOpenPartialHomeomorph (tubularMap i N) (contDiffAt_tubularMap hi hN)
    (hasFDerivAt_tubularMap_zero_equiv hn hi hN hinj hN_orth hN_on hdim) hn

/-- Definitional formula for `PaperLib.SubmanifoldVariation.tubularLocalHomeomorph`. -/
theorem tubularLocalHomeomorph_def {c : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0) {i : V → E}
    {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    tubularLocalHomeomorph hn hi hN hinj hN_orth hN_on hdim =
      ContDiffAt.toOpenPartialHomeomorph (tubularMap i N) (contDiffAt_tubularMap hi hN)
        (hasFDerivAt_tubularMap_zero_equiv hn hi hN hinj hN_orth hN_on hdim) hn :=
  (rfl)

/-- Underlying map of `PaperLib.SubmanifoldVariation.tubularLocalHomeomorph` is
`tubularMap i N`. -/
@[simp]
theorem coe_tubularLocalHomeomorph {c : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0) {i : V → E}
    {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    (tubularLocalHomeomorph hn hi hN hinj hN_orth hN_on hdim : V × (Fin c → ℝ) → E) =
      tubularMap i N :=
  ContDiffAt.toOpenPartialHomeomorph_coe (contDiffAt_tubularMap hi hN)
    (hasFDerivAt_tubularMap_zero_equiv hn hi hN hinj hN_orth hN_on hdim) hn

/-- The base point `(x, 0)` belongs to the source of
`PaperLib.SubmanifoldVariation.tubularLocalHomeomorph`. -/
theorem mem_tubularLocalHomeomorph_source {c : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0) {i : V → E}
    {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    (x, 0) ∈ (tubularLocalHomeomorph hn hi hN hinj hN_orth hN_on hdim).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source (contDiffAt_tubularMap hi hN)
    (hasFDerivAt_tubularMap_zero_equiv hn hi hN hinj hN_orth hN_on hdim) hn

/-- The image `i x` belongs to the target of
`PaperLib.SubmanifoldVariation.tubularLocalHomeomorph`. -/
theorem image_mem_tubularLocalHomeomorph_target {c : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    {i : V → E} {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    i x ∈ (tubularLocalHomeomorph hn hi hN hinj hN_orth hN_on hdim).target := by
  have h := ContDiffAt.image_mem_toOpenPartialHomeomorph_target (contDiffAt_tubularMap hi hN)
    (hasFDerivAt_tubularMap_zero_equiv hn hi hN hinj hN_orth hN_on hdim) hn
  rw [tubularMap_zero] at h
  exact h

/-- The inverse of `PaperLib.SubmanifoldVariation.tubularLocalHomeomorph` is `C^n` at `i x`. -/
theorem contDiffAt_tubularLocalHomeomorph_symm {c : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    {i : V → E} {N : Fin c → V → E} {x : V} (hi : ContDiffAt ℝ n i x)
    (hN : ∀ k, ContDiffAt ℝ n (N k) x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ k, N k x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun k ↦ N k x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    ContDiffAt ℝ n (tubularLocalHomeomorph hn hi hN hinj hN_orth hN_on hdim).symm (i x) := by
  have h := ContDiffAt.to_localInverse (contDiffAt_tubularMap hi hN)
    (hasFDerivAt_tubularMap_zero_equiv hn hi hN hinj hN_orth hN_on hdim) hn
  rw [tubularMap_zero] at h
  exact h

end TubularInverseAndDivergence

section NormalExtensionDef

variable {V E : Type*} [TopologicalSpace V] [TopologicalSpace E]

/-- Ambient **normal extension** `y ↦ N k (Φ.symm y).1` of the `k`-th normal frame vector via a
tubular chart `Φ`. -/
def normalExtension {c : ℕ} (Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E)
    (N : Fin c → V → E) (k : Fin c) (y : E) : E :=
  N k (Φ.symm y).1

/-- Definitional formula for `PaperLib.SubmanifoldVariation.normalExtension`. -/
theorem normalExtension_def {c : ℕ} (Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E)
    (N : Fin c → V → E) (k : Fin c) (y : E) :
    normalExtension Φ N k y = N k (Φ.symm y).1 :=
  (rfl)

end NormalExtensionDef

/-- Along the tubular image of `Φ.source`, `normalExtension Φ N k` is constant along normal
fibers: `normalExtension Φ N k (tubularMap i N p) = N k p.1`. -/
theorem normalExtension_tubularMap {V E : Type*} [TopologicalSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℕ}
    {Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E} {i : V → E} {N : Fin c → V → E}
    (hΦ : (Φ : V × (Fin c → ℝ) → E) = tubularMap i N) (k : Fin c)
    {p : V × (Fin c → ℝ)} (hp : p ∈ Φ.source) :
    normalExtension Φ N k (tubularMap i N p) = N k p.1 := by
  rw [normalExtension_def, ← hΦ, Φ.left_inv hp]

section NormalExtensionCalculus

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasFDerivAt_normalExtension {c : ℕ}
    {Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E} {i : V → E} {N : Fin c → V → E} {x : V}
    (hΦ : (Φ : V × (Fin c → ℝ) → E) = tubularMap i N) (hxΦ : (x, 0) ∈ Φ.source)
    (hi : DifferentiableAt ℝ i x) (hN : ∀ j, DifferentiableAt ℝ (N j) x)
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ j, N j x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun j ↦ N j x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) (k : Fin c) :
    HasFDerivAt (normalExtension Φ N k)
      ((fderiv ℝ (N k) x).comp
        ((ContinuousLinearMap.fst ℝ V (Fin c → ℝ)).comp
          ((tubularFDerivEquiv hinj hN_orth hN_on hdim).symm :
            E →L[ℝ] (V × (Fin c → ℝ)))))
      (i x) := by
  let E' := tubularFDerivEquiv hinj hN_orth hN_on hdim
  have hΦx : Φ (x, 0) = i x := by rw [hΦ, tubularMap_zero]
  have hiΦ : i x ∈ Φ.target := hΦx ▸ Φ.map_source hxΦ
  have hsymm_x : Φ.symm (i x) = (x, 0) := hΦx ▸ Φ.left_inv hxΦ
  have hd_tub : HasFDerivAt (tubularMap i N) (E' : (V × (Fin c → ℝ)) →L[ℝ] E) (x, 0) := by
    refine (hasFDerivAt_tubularMap_zero hi fun j ↦ (hN j).continuousAt).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_)
    simp [E', ContinuousLinearMap.coprod_apply]
  have hdΦ : HasFDerivAt Φ (E' : (V × (Fin c → ℝ)) →L[ℝ] E) (Φ.symm (i x)) := by
    rw [hsymm_x, hΦ]
    exact hd_tub
  have hd_symm : HasFDerivAt Φ.symm (E'.symm : E →L[ℝ] (V × (Fin c → ℝ))) (i x) :=
    Φ.hasFDerivAt_symm hiΦ hdΦ
  have hd_fst : HasFDerivAt (fun y ↦ (Φ.symm y).1)
      ((ContinuousLinearMap.fst ℝ V (Fin c → ℝ)).comp (E'.symm : E →L[ℝ] (V × (Fin c → ℝ))))
      (i x) :=
    (ContinuousLinearMap.fst ℝ V (Fin c → ℝ)).hasFDerivAt.comp (i x) hd_symm
  have hd_Nk : HasFDerivAt (N k) (fderiv ℝ (N k) x) (Φ.symm (i x)).1 := by
    simpa [hsymm_x] using (hN k).hasFDerivAt
  exact hd_Nk.comp (i x) hd_fst

/-- **Normal derivative of the normal extension vanishes at `i x`.** For any normal vector
`w ∈ (Di(x)).rangeᗮ`, `D(normalExtension Φ N k)(i x) w = 0`. -/
theorem fderiv_normalExtension_apply_normal {c : ℕ}
    {Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E} {i : V → E} {N : Fin c → V → E} {x : V}
    (hΦ : (Φ : V × (Fin c → ℝ) → E) = tubularMap i N) (hxΦ : (x, 0) ∈ Φ.source)
    (hi : DifferentiableAt ℝ i x) (hN : ∀ j, DifferentiableAt ℝ (N j) x)
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ j, N j x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun j ↦ N j x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c)
    (k : Fin c) {w : E} (hw : w ∈ (fderiv ℝ i x).rangeᗮ) :
    fderiv ℝ (normalExtension Φ N k) (i x) w = 0 := by
  have hd := hasFDerivAt_normalExtension hΦ hxΦ hi hN hinj hN_orth hN_on hdim k
  rw [hd.fderiv]
  simp [tubularFDerivEquiv_symm_fst_of_mem_orthogonal hinj hN_orth hN_on hdim hw]

/-- **Tangential derivative of the normal extension agrees with `D(N k)(x)` at `i x`.** For any
`v : V`, `D(normalExtension Φ N k)(i x) (Di(x) v) = D(N k)(x) v`. -/
theorem fderiv_normalExtension_apply_tangent {c : ℕ}
    {Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E} {i : V → E} {N : Fin c → V → E} {x : V}
    (hΦ : (Φ : V × (Fin c → ℝ) → E) = tubularMap i N) (hxΦ : (x, 0) ∈ Φ.source)
    (hi : DifferentiableAt ℝ i x) (hN : ∀ j, DifferentiableAt ℝ (N j) x)
    (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ j, N j x ∈ (fderiv ℝ i x).rangeᗮ)
    (hN_on : Orthonormal ℝ (fun j ↦ N j x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c)
    (k : Fin c) (v : V) :
    fderiv ℝ (normalExtension Φ N k) (i x) (fderiv ℝ i x v) = fderiv ℝ (N k) x v := by
  have hd := hasFDerivAt_normalExtension hΦ hxΦ hi hN hinj hN_orth hN_on hdim k
  rw [hd.fderiv]
  simp

/-- **Ambient divergence of a normal extension.** At `i x`, the ambient divergence
`tr D(normalExtension Φ N k)(i x)` equals `-⟪N k x, H(x)⟫`. -/
theorem trace_fderiv_normalExtension {c : ℕ}
    {Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E} {i : V → E} {N : Fin c → V → E} {x : V}
    (hΦ : (Φ : V × (Fin c → ℝ) → E) = tubularMap i N) (hxΦ : (x, 0) ∈ Φ.source)
    (hi : ContDiffAt ℝ 2 i x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ j, ∀ᶠ y in 𝓝 x, N j y ∈ (fderiv ℝ i y).rangeᗮ)
    (hN_diff : ∀ j, DifferentiableAt ℝ (N j) x)
    (hN_on : Orthonormal ℝ (fun j ↦ N j x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) (k : Fin c) :
    LinearMap.trace ℝ E (fderiv ℝ (normalExtension Φ N k) (i x)).toLinearMap =
      -⟪N k x, meanCurvatureVector i x⟫ := by
  have hN_x : ∀ j, N j x ∈ (fderiv ℝ i x).rangeᗮ := fun j ↦ (hN_orth j).self_of_nhds
  set bT := stdOrthonormalBasis ℝ (fderiv ℝ i x).range
  set bN := stdOrthonormalBasis ℝ (fderiv ℝ i x).rangeᗮ
  let u : Fin (Module.finrank ℝ (fderiv ℝ i x).range) ⊕
      Fin (Module.finrank ℝ (fderiv ℝ i x).rangeᗮ) → E :=
    Sum.elim (fun m ↦ (bT m : E)) (fun j ↦ (bN j : E))
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    rintro (m₁ | j₁) (m₂ | j₂)
    · simpa [u] using orthonormal_iff_ite.mp bT.orthonormal m₁ m₂
    · simp [u, Submodule.inner_right_of_mem_orthogonal (bT m₁).2 (bN j₂).2]
    · exact Submodule.inner_left_of_mem_orthogonal (bT m₂).2 (bN j₁).2
    · simpa [u] using orthonormal_iff_ite.mp bN.orthonormal j₁ j₂
  have hcard :
      Fintype.card (Fin (Module.finrank ℝ (fderiv ℝ i x).range) ⊕
        Fin (Module.finrank ℝ (fderiv ℝ i x).rangeᗮ)) = Module.finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Submodule.finrank_add_finrank_orthogonal]
  let b := (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent
    hcard).toOrthonormalBasis (by simpa using hu)
  have hb_coe : (b : _ → E) = u := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  rw [LinearMap.trace_eq_sum_inner _ b, Fintype.sum_sum_type]
  simp only [hb_coe, u, Sum.elim_inl, Sum.elim_inr, ContinuousLinearMap.coe_coe]
  have hnor_sum :
      (∑ j, ⟪(bN j : E), fderiv ℝ (normalExtension Φ N k) (i x) (bN j : E)⟫) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [fderiv_normalExtension_apply_normal hΦ hxΦ (hi.differentiableAt (by norm_num)) hN_diff
      hinj hN_x hN_on hdim k (bN j).2, inner_zero_right]
  rw [hnor_sum, add_zero]
  let e : Fin (Module.finrank ℝ (fderiv ℝ i x).range) → V := fun m ↦
    (LinearEquiv.ofInjective (fderiv ℝ i x : V →ₗ[ℝ] E) hinj).symm (bT m)
  have he (m : Fin (Module.finrank ℝ (fderiv ℝ i x).range)) : fderiv ℝ i x (e m) = bT m :=
    LinearEquiv.ofInjective_symm_apply (f := (fderiv ℝ i x : V →ₗ[ℝ] E)) (h := hinj) _
  have htan_term (m : Fin (Module.finrank ℝ (fderiv ℝ i x).range)) :
      ⟪(bT m : E), fderiv ℝ (normalExtension Φ N k) (i x) (bT m : E)⟫ =
        ⟪fderiv ℝ i x (e m), fderiv ℝ (N k) x (e m)⟫ := by
    rw [← he m, fderiv_normalExtension_apply_tangent hΦ hxΦ (hi.differentiableAt (by norm_num))
      hN_diff hinj hN_x hN_on hdim k (e m)]
  rw [Finset.sum_congr rfl fun m _ ↦ htan_term m]
  exact inner_sum_fderiv_normalField_eq_neg_meanCurvature hinj hi (hN_orth k) (hN_diff k) bT he

/-- **Mean curvature vector from ambient divergences of normal extensions.** For an orthonormal
normal frame `(N 0, ..., N (c-1))` spanning the normal space,
`H(x) = -∑ k, tr(D(normalExtension Φ N k)(i x)) • N k x`. -/
theorem meanCurvatureVector_eq_neg_sum_trace_fderiv_normalExtension {c : ℕ}
    {Φ : OpenPartialHomeomorph (V × (Fin c → ℝ)) E} {i : V → E} {N : Fin c → V → E} {x : V}
    (hΦ : (Φ : V × (Fin c → ℝ) → E) = tubularMap i N) (hxΦ : (x, 0) ∈ Φ.source)
    (hi : ContDiffAt ℝ 2 i x) (hinj : Function.Injective (fderiv ℝ i x))
    (hN_orth : ∀ j, ∀ᶠ y in 𝓝 x, N j y ∈ (fderiv ℝ i y).rangeᗮ)
    (hN_diff : ∀ j, DifferentiableAt ℝ (N j) x)
    (hN_on : Orthonormal ℝ (fun j ↦ N j x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V + c) :
    meanCurvatureVector i x =
      -∑ k : Fin c,
        (LinearMap.trace ℝ E (fderiv ℝ (normalExtension Φ N k) (i x)).toLinearMap) • N k x := by
  have hN_x : ∀ j, N j x ∈ (fderiv ℝ i x).rangeᗮ := fun j ↦ (hN_orth j).self_of_nhds
  have htr : ∀ k : Fin c,
      (LinearMap.trace ℝ E (fderiv ℝ (normalExtension Φ N k) (i x)).toLinearMap) • N k x =
        -(⟪N k x, meanCurvatureVector i x⟫ • N k x) := by
    intro k
    rw [trace_fderiv_normalExtension hΦ hxΦ hi hinj hN_orth hN_diff hN_on hdim k, neg_smul]
  simp_rw [htr, Finset.sum_neg_distrib, neg_neg]
  set K := (fderiv ℝ i x).rangeᗮ
  have hfin_K : Module.finrank ℝ K = c := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (fderiv ℝ i x).range
    have h2 : Module.finrank ℝ (fderiv ℝ i x).range = Module.finrank ℝ V :=
      LinearMap.finrank_range_of_inj hinj
    change Module.finrank ℝ (fderiv ℝ i x).range + Module.finrank ℝ K = Module.finrank ℝ E at h1
    omega
  let u : Fin c → K := fun k ↦ ⟨N k x, hN_x k⟩
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j k
    simpa [u] using orthonormal_iff_ite.mp hN_on j k
  have hcard : Fintype.card (Fin c) = Module.finrank ℝ K := by simp [K, hfin_K]
  let b := (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent
    hcard).toOrthonormalBasis (by simpa using hu)
  have hb_coe (k : Fin c) : (b k : E) = N k x := by
    simp [b, u, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hH_mem : meanCurvatureVector i x ∈ K := meanCurvatureVector_mem_orthogonal (i := i) (x := x)
  have hrepr := congrArg (Subtype.val : K → E) (b.sum_repr ⟨meanCurvatureVector i x, hH_mem⟩)
  rw [Submodule.coe_sum] at hrepr
  simp only [SetLike.val_smul, b.repr_apply_apply, Submodule.coe_inner, hb_coe] at hrepr
  exact hrepr.symm

end NormalExtensionCalculus

end PaperLib.SubmanifoldVariation

end
