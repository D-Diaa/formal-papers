module

public import PaperLib.Geometry.Complex.ProjectiveSpace
public import PaperLib.Geometry.Riemannian.SplitCurvature
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Geometry.Complex.ProjectiveSpaceCurvature
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Complex Space Forms, Kähler Curvature Polarization, and Subspace Curvatures

Intrinsic Riemannian–Kähler geometry of complex space forms `(M, g, J)` of constant holomorphic
sectional curvature `c`: the `IsComplexSpaceForm` predicate and numerator equivalence, Kähler
curvature polarization (`R = R_c^J`), explicit four-slot curvature, Kähler-angle sectional
curvatures and quarter-pinching bounds, Kähler–Einstein Ricci and scalar curvatures, `J₀`-adapted
orthonormal bases and totally real pairs on `J₀`-invariant subspaces, and flat / Fubini–Study
instances on `ℂ`, `EuclideanSpace ℂ (Fin d)`, and `ℙ ℂ (Fin (d + 1) → ℂ)`.

## Main definitions

* `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm`: complex space form predicate for
  Kähler manifolds of constant holomorphic sectional curvature `c`.
* `PaperLib.AlmostComplexStructure.euclidean`: coordinatewise `Complex.I`-action on
  `EuclideanSpace ℂ (Fin d)`.

## Main results

* `PaperLib.SmoothAlmostComplexStructure.isComplexSpaceForm_iff_unit`,
  `PaperLib.SmoothAlmostComplexStructure.isComplexSpaceForm_iff_inner_curvatureTensor`:
  unit-vector and denominator-free numerator characterizations of complex space forms.
* `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.curvatureTensor_eq_kahlerModel`,
  `PaperLib.SmoothAlmostComplexStructure.isComplexSpaceForm_iff_curvatureTensor_eq_kahlerModel`,
  `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.inner_curvatureTensor_eq`: Kähler
  curvature polarization and four-slot curvature formula.
* `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.
    sectionalCurvature_eq_of_linearIndependent`,
  `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.
    sectionalCurvature_eq_of_orthonormal`,
  `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.sectionalCurvature_holomorphic`,
  `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.sectionalCurvature_totallyReal`,
  `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.min_le_sectionalCurvature`,
  `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.sectionalCurvature_le_max`: sectional
  curvature and quarter-pinching.
* `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.ricciTensor_eq`,
  `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm.scalarCurvature_eq`: Kähler–Einstein
  Ricci and scalar curvature of a complex space form.
* `PaperLib.AlmostComplexStructure.exists_adapted_orthonormalBasis_submodule`,
  `PaperLib.AlmostComplexStructure.even_finrank_of_invariant`,
  `PaperLib.AlmostComplexStructure.exists_orthonormal_totallyReal_pair_of_four_le_finrank`,
  `PaperLib.AlmostComplexStructure.sq_inner_eq_one_of_finrank_eq_two`: `J₀`-invariant subspace
  linear algebra.
* `PaperLib.AlmostComplexStructure.isComplexSpaceForm_constSmooth`,
  `PaperLib.SmoothAlmostComplexStructure.isComplexSpaceForm_flat_complex`,
  `PaperLib.AlmostComplexStructure.isComplexSpaceForm_flat_euclideanSpace`,
  `PaperLib.SmoothAlmostComplexStructure.isComplexSpaceForm_fubiniStudy`: flat and Fubini–Study
  complex space forms.

## References

* K. Yano and M. Kon, *Structures on Manifolds*, World Scientific, Singapore, 1985,
  DOI: `10.1142/0067`.
* M. Kon, *Pseudo-Einstein real hypersurfaces in complex space forms*, J. Differential Geom.
  **14** (1979), 339–354, DOI: `10.4310/jdg/1214435100`.
* S. Kobayashi, *Differential Geometry of Complex Vector Bundles*, Princeton University Press,
  1987, DOI: `10.1515/9781400858682`.
* B.-Y. Chen, *Pseudo-Riemannian Geometry, δ-Invariants and Applications*, World Scientific,
  Singapore, 2011, DOI: `10.1142/8003`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle TauCeti
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization Manifold Matrix
open scoped TauCeti.ComplexManifold Topology

namespace PaperLib.SmoothAlmostComplexStructure

/-! ### 1. Complex space form predicate and numerator characterization -/

section ComplexSpaceFormDef

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth almost complex structure `J` on `(M, g)` makes `(M, g, J)` a **complex space form**
of constant holomorphic sectional curvature `c` if `J` is a Kähler structure (`∇ J = 0` and
Riemannian-Hermitian) and every nonzero tangent vector `v ≠ 0` has
`holomorphicSectionalCurvature J x v = c`. -/
@[expose] def IsComplexSpaceForm (J : SmoothAlmostComplexStructure I M) (c : ℝ) : Prop :=
  J.IsKahlerStructure ∧
    ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → holomorphicSectionalCurvature J x v = c

/-- Definitional unfolding of `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm`. -/
theorem isComplexSpaceForm_def (J : SmoothAlmostComplexStructure I M) (c : ℝ) :
    IsComplexSpaceForm J c =
      (J.IsKahlerStructure ∧
        ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → holomorphicSectionalCurvature J x v = c) := rfl

/-- Logical equivalence unfolding `PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm`. -/
@[grind =]
theorem isComplexSpaceForm_iff {J : SmoothAlmostComplexStructure I M} {c : ℝ} :
    IsComplexSpaceForm J c ↔
      J.IsKahlerStructure ∧
        ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → holomorphicSectionalCurvature J x v = c :=
  Iff.rfl

/-- Every complex space form is a Kähler manifold (`IsKahlerStructure`). -/
theorem IsComplexSpaceForm.isKahlerStructure {J : SmoothAlmostComplexStructure I M} {c : ℝ}
    (hJ : IsComplexSpaceForm J c) : J.IsKahlerStructure := hJ.1

/-- The almost complex structure of a complex space form is Riemannian-Hermitian. -/
theorem IsComplexSpaceForm.isRiemannianHermitian {J : SmoothAlmostComplexStructure I M} {c : ℝ}
    (hJ : IsComplexSpaceForm J c) : J.IsRiemannianHermitian := hJ.1.isRiemannianHermitian

/-- On a complex space form `(M, g, J)` of holomorphic sectional curvature `c`, every nonzero
tangent vector `v ≠ 0` satisfies `holomorphicSectionalCurvature J x v = c`. -/
theorem IsComplexSpaceForm.holomorphicSectionalCurvature_eq {J : SmoothAlmostComplexStructure I M}
    {c : ℝ} (hJ : IsComplexSpaceForm J c) (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    holomorphicSectionalCurvature J x v = c := hJ.2 x v hv

/-- By scale invariance of holomorphic sectional curvature, `IsComplexSpaceForm J c` is equivalent
to `J.IsKahlerStructure` together with `holomorphicSectionalCurvature J x v = c` on unit vectors. -/
theorem isComplexSpaceForm_iff_unit {J : SmoothAlmostComplexStructure I M} {c : ℝ} :
    IsComplexSpaceForm J c ↔
      J.IsKahlerStructure ∧
        ∀ (x : M) (v : TangentSpace I x), ‖v‖ = 1 → holomorphicSectionalCurvature J x v = c := by
  refine ⟨fun ⟨hK, hH⟩ ↦ ⟨hK, fun x v hv ↦ hH x v fun h0 ↦ by simp [h0] at hv⟩,
    fun ⟨hK, hH⟩ ↦ ⟨hK, fun x v hv ↦ ?_⟩⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  simpa only [holomorphicSectionalCurvature_smul J x (inv_ne_zero hpos.ne') v] using
    hH x (‖v‖⁻¹ • v) hnorm

/-- Denominator-free characterization of `IsComplexSpaceForm J c` via the holomorphic curvature
numerator `⟪R(v, J v)(J v), v⟫_ℝ = c * ‖v‖ ^ 4` for all tangent vectors `v`. -/
theorem isComplexSpaceForm_iff_inner_curvatureTensor {J : SmoothAlmostComplexStructure I M}
    {c : ℝ} :
    IsComplexSpaceForm J c ↔ J.IsKahlerStructure ∧ ∀ (x : M) (v : TangentSpace I x),
      ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫_ℝ = c * ‖v‖ ^ 4 := by
  refine ⟨fun ⟨hK, hH⟩ ↦ ⟨hK, fun x v ↦ ?_⟩, fun ⟨hK, hnum⟩ ↦ ⟨hK, fun x v hv ↦ ?_⟩⟩
  · by_cases hv : v = 0
    · subst hv; simp
    · have hv4 : ‖v‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hv)
      have h := hH x v hv; rwa [holomorphicSectionalCurvature_def, div_eq_iff hv4] at h
  · rw [holomorphicSectionalCurvature_def, hnum x v,
      mul_div_cancel_right₀ c (pow_ne_zero 4 (norm_ne_zero_iff.mpr hv))]

/-- On a complex space form of holomorphic sectional curvature `c`,
`⟪R(v, J v)(J v), v⟫_ℝ = c * ‖v‖ ^ 4` for every tangent vector `v`. -/
theorem IsComplexSpaceForm.inner_curvatureTensor_apply_self {J : SmoothAlmostComplexStructure I M}
    {c : ℝ} (hJ : IsComplexSpaceForm J c) (x : M) (v : TangentSpace I x) :
    ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫_ℝ = c * ‖v‖ ^ 4 :=
  (isComplexSpaceForm_iff_inner_curvatureTensor.mp hJ).2 x v

/-- Negating the complex structure of a complex space form preserves `IsComplexSpaceForm` with the
same constant holomorphic sectional curvature `c`. -/
theorem IsComplexSpaceForm.neg {J : SmoothAlmostComplexStructure I M} {c : ℝ}
    (hJ : IsComplexSpaceForm J c) : IsComplexSpaceForm (-J) c := by
  rw [isComplexSpaceForm_iff_inner_curvatureTensor]; refine ⟨hJ.isKahlerStructure.neg, fun x v ↦ ?_⟩
  have hneg : (-J) x v = -(J x v) := TauCeti.SmoothAlmostComplexStructure.neg_apply J x v
  simp only [hneg, map_neg, LinearMap.neg_apply, _root_.neg_neg]
  exact hJ.inner_curvatureTensor_apply_self x v

end ComplexSpaceFormDef

/-! ### 2. Kähler curvature polarization and sectional curvature formulas -/

section AlgebraicPolarization

private lemma quadrilinear_swap_pairs {V : Type*} {T : V → V → V → V → ℝ}
    (h₁ : ∀ X Y Z W, T X Y Z W = -T Y X Z W) (h₂ : ∀ X Y Z W, T X Y Z W = -T X Y W Z)
    (h₃ : ∀ X Y Z W, T X Y Z W + T Y Z X W + T Z X Y W = 0) (X Y Z W : V) :
    T X Y Z W = T Z W X Y := by
  have b₁ := h₃ X Y Z W; have b₂ := h₃ Y Z W X
  have b₃ := h₃ Z W X Y; have b₄ := h₃ W X Y Z
  rw [h₂ Y Z W X, h₂ Z W Y X, h₁ W Y Z X, h₂ Y W Z X] at b₂
  rw [h₁ X Z W Y, h₂ Z X W Y] at b₃
  rw [h₂ W X Y Z, h₂ X Y W Z] at b₄
  linarith

private lemma kahlerQuadrilinear_diagonal_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J₀ : AlmostComplexStructure V) {T : V → V → V → V → ℝ}
    (ha₁ : ∀ u₁ u₂ v w z, T (u₁ + u₂) v w z = T u₁ v w z + T u₂ v w z)
    (ha₂ : ∀ u v₁ v₂ w z, T u (v₁ + v₂) w z = T u v₁ w z + T u v₂ w z)
    (ha₃ : ∀ u v w₁ w₂ z, T u v (w₁ + w₂) z = T u v w₁ z + T u v w₂ z)
    (ha₄ : ∀ u v w z₁ z₂, T u v w (z₁ + z₂) = T u v w z₁ + T u v w z₂)
    (h₁ : ∀ X Y Z W, T X Y Z W = -T Y X Z W) (h₂ : ∀ X Y Z W, T X Y Z W = -T X Y W Z)
    (h₃ : ∀ X Y Z W, T X Y Z W + T Y Z X W + T Z X Y W = 0)
    (hJ : ∀ X Y Z W, T X Y (J₀ Z) (J₀ W) = T X Y Z W) (hH : ∀ v, T v (J₀ v) (J₀ v) v = 0)
    (u w : V) : T u w w u = 0 := by
  have hn₁ (a v w z : V) : T (-a) v w z = -T a v w z := by
    have h0 := ha₁ 0 0 v w z; rw [zero_add] at h0
    have h := ha₁ (-a) a v w z; rw [neg_add_cancel] at h; linarith
  have hn₂ (a v w z : V) : T a (-v) w z = -T a v w z := by rw [h₁, hn₁, h₁, _root_.neg_neg]
  have hn₄ (a v w z : V) : T a v w (-z) = -T a v w z := by
    have h0 := ha₄ a v w 0 0; rw [zero_add] at h0
    have h := ha₄ a v w (-z) z; rw [neg_add_cancel] at h; linarith
  have hn₃ (a v w z : V) : T a v (-w) z = -T a v w z := by rw [h₂, hn₄, h₂, _root_.neg_neg]
  have hs₁ (u₁ u₂ v w z : V) : T (u₁ - u₂) v w z = T u₁ v w z - T u₂ v w z := by
    rw [sub_eq_add_neg, ha₁, hn₁, sub_eq_add_neg]
  have hs₂ (a v₁ v₂ w z : V) : T a (v₁ - v₂) w z = T a v₁ w z - T a v₂ w z := by
    rw [sub_eq_add_neg, ha₂, hn₂, sub_eq_add_neg]
  have hs₃ (a v w₁ w₂ z : V) : T a v (w₁ - w₂) z = T a v w₁ z - T a v w₂ z := by
    rw [sub_eq_add_neg, ha₃, hn₃, sub_eq_add_neg]
  have hs₄ (a v w z₁ z₂ : V) : T a v w (z₁ - z₂) = T a v w z₁ - T a v w z₂ := by
    rw [sub_eq_add_neg, ha₄, hn₄, sub_eq_add_neg]
  have hp : ∀ X Y Z W, T X Y Z W = T Z W X Y := quadrilinear_swap_pairs h₁ h₂ h₃
  have hJ_first : ∀ X Y Z W, T (J₀ X) (J₀ Y) Z W = T X Y Z W := fun X Y Z W ↦ by rw [hp, hJ, hp]
  have hrel : ∀ a b : V, 2 * T a b b a + 6 * T a (J₀ b) (J₀ b) a = 0 := fun a b ↦ by
    have hsum : T (a + b) (J₀ (a + b)) (J₀ (a + b)) (a + b) +
        T (a - b) (J₀ (a - b)) (J₀ (a - b)) (a - b) -
        2 * T a (J₀ a) (J₀ a) a - 2 * T b (J₀ b) (J₀ b) b = 0 := by
      rw [hH (a + b), hH (a - b), hH a, hH b]; ring
    have hexp : T (a + b) (J₀ (a + b)) (J₀ (a + b)) (a + b) +
        T (a - b) (J₀ (a - b)) (J₀ (a - b)) (a - b) -
        2 * T a (J₀ a) (J₀ a) a - 2 * T b (J₀ b) (J₀ b) b =
        2 * (T a (J₀ a) (J₀ b) b + T a (J₀ b) (J₀ a) b + T a (J₀ b) (J₀ b) a +
          T b (J₀ a) (J₀ a) b + T b (J₀ a) (J₀ b) a + T b (J₀ b) (J₀ a) a) := by
      simp only [TauCeti.AlmostComplexStructure.apply_add,
        TauCeti.AlmostComplexStructure.apply_sub, ha₁, ha₂, ha₃, ha₄, hs₁, hs₂, hs₃, hs₄]; ring
    have ht₂ : T a (J₀ b) (J₀ a) b = T a (J₀ b) (J₀ b) a := by
      have hj := hJ a (J₀ b) (J₀ b) a
      rw [TauCeti.AlmostComplexStructure.apply_apply, hn₃, h₂ a (J₀ b) b (J₀ a), _root_.neg_neg]
        at hj
      exact hj
    have ht₄ : T b (J₀ a) (J₀ a) b = T a (J₀ b) (J₀ b) a := by
      have hj : T (J₀ a) (J₀ (J₀ b)) (J₀ (J₀ b)) (J₀ a) = T a (J₀ b) (J₀ b) a := by
        rw [hJ_first, hJ]
      rw [TauCeti.AlmostComplexStructure.apply_apply, hn₂, hn₃, _root_.neg_neg,
        h₁ (J₀ a) b b (J₀ a), h₂ b (J₀ a) b (J₀ a), _root_.neg_neg] at hj
      exact hj
    have ht₅ : T b (J₀ a) (J₀ b) a = T a (J₀ b) (J₀ b) a := by
      rw [hp b (J₀ a) (J₀ b) a, h₁ (J₀ b) a b (J₀ a), h₂ a (J₀ b) b (J₀ a), _root_.neg_neg, ht₂]
    have ht₆ : T b (J₀ b) (J₀ a) a = T a (J₀ a) (J₀ b) b := by
      rw [hp b (J₀ b) (J₀ a) a, h₁ (J₀ a) a b (J₀ b), h₂ a (J₀ a) b (J₀ b), _root_.neg_neg]
    have ht₁ : T a (J₀ a) (J₀ b) b = T a b b a + T a (J₀ b) (J₀ b) a := by
      have hb := h₃ a (J₀ a) (J₀ b) b
      rw [hJ_first a b a b, h₂ a b a b, h₁ (J₀ b) a (J₀ a) b, ht₂] at hb; linarith
    rw [hexp, ht₆, ht₁, ht₂, ht₄, ht₅] at hsum; linarith
  have h₁_uw := hrel u w
  have h₂_uw := hrel u (J₀ w)
  rw [TauCeti.AlmostComplexStructure.apply_apply, hn₂, hn₃, _root_.neg_neg] at h₂_uw
  linarith

section ModelRiemannTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def kahlerModelRiemannTensor (c : ℝ) (J₀ : AlmostComplexStructure V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ LinearMap.mk₂ ℝ (fun Z W ↦ ⟪kahlerModelCurvatureTensor c J₀ X Y Z, W⟫_ℝ)
      (fun Z₁ Z₂ W ↦ by
        simp only [kahlerModelCurvatureTensor_def, inner_add_right, inner_add_left, inner_sub_left,
          real_inner_smul_left, map_add]; ring)
      (fun r Z W ↦ by
        simp only [kahlerModelCurvatureTensor_def, real_inner_smul_right, inner_add_left,
          inner_sub_left, real_inner_smul_left, J₀.apply_smul]; ring)
      (fun Z W₁ W₂ ↦ inner_add_right _ _ _)
      (fun r Z W ↦ real_inner_smul_right _ _ _))
    (fun X₁ X₂ Y ↦ by
      ext Z W; simp only [LinearMap.mk₂_apply, LinearMap.add_apply, kahlerModelCurvatureTensor_def,
        map_add, inner_add_left, inner_sub_left, real_inner_smul_left]; ring)
    (fun r X Y ↦ by
      ext Z W; simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul,
        kahlerModelCurvatureTensor_def, J₀.apply_smul, inner_add_left, inner_sub_left,
        real_inner_smul_left]; ring)
    (fun X Y₁ Y₂ ↦ by
      ext Z W; simp only [LinearMap.mk₂_apply, LinearMap.add_apply, kahlerModelCurvatureTensor_def,
        map_add, inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left]; ring)
    (fun r X Y ↦ by
      ext Z W; simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul,
        kahlerModelCurvatureTensor_def, J₀.apply_smul, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_right]; ring)

private lemma kahlerModelRiemannTensor_apply (c : ℝ) (J₀ : AlmostComplexStructure V)
    (X Y Z W : V) :
    kahlerModelRiemannTensor c J₀ X Y Z W =
      (c / 4) * (⟪Y, Z⟫_ℝ * ⟪X, W⟫_ℝ - ⟪X, Z⟫_ℝ * ⟪Y, W⟫_ℝ +
        ⟪J₀ Y, Z⟫_ℝ * ⟪J₀ X, W⟫_ℝ - ⟪J₀ X, Z⟫_ℝ * ⟪J₀ Y, W⟫_ℝ -
        2 * ⟪J₀ X, Y⟫_ℝ * ⟪J₀ Z, W⟫_ℝ) := by
  change ⟪kahlerModelCurvatureTensor c J₀ X Y Z, W⟫_ℝ = _
  simp only [kahlerModelCurvatureTensor_def, inner_add_left, inner_sub_left, real_inner_smul_left]

private lemma almostComplex_inner_skew {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (u v : V) : ⟪J₀ u, v⟫_ℝ = -⟪u, J₀ v⟫_ℝ := by
  have h := hJ₀ u (J₀ v)
  rw [TauCeti.AlmostComplexStructure.apply_apply, inner_neg_right] at h; linarith

private lemma almostComplex_inner_self_eq_zero {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (u : V) : ⟪J₀ u, u⟫_ℝ = 0 := by
  linarith [almostComplex_inner_skew hJ₀ u u, real_inner_comm u (J₀ u)]

private lemma almostComplex_norm_eq {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (u : V) : ‖J₀ u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hJ₀ u u]

private lemma kahlerModelRiemannTensor_antisymm_first (c : ℝ) {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (X Y Z W : V) :
    kahlerModelRiemannTensor c J₀ X Y Z W = -kahlerModelRiemannTensor c J₀ Y X Z W := by
  have hs : ⟪J₀ Y, X⟫_ℝ = -⟪J₀ X, Y⟫_ℝ := by
    rw [almostComplex_inner_skew hJ₀ Y X, real_inner_comm]
  rw [kahlerModelRiemannTensor_apply, kahlerModelRiemannTensor_apply, hs]; ring

private lemma kahlerModelRiemannTensor_antisymm_last (c : ℝ) {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (X Y Z W : V) :
    kahlerModelRiemannTensor c J₀ X Y Z W = -kahlerModelRiemannTensor c J₀ X Y W Z := by
  have hs : ⟪J₀ W, Z⟫_ℝ = -⟪J₀ Z, W⟫_ℝ := by
    rw [almostComplex_inner_skew hJ₀ W Z, real_inner_comm]
  rw [kahlerModelRiemannTensor_apply, kahlerModelRiemannTensor_apply, hs]; ring

private lemma kahlerModelRiemannTensor_cyclic_eq_zero (c : ℝ) {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (X Y Z W : V) :
    kahlerModelRiemannTensor c J₀ X Y Z W + kahlerModelRiemannTensor c J₀ Y Z X W +
      kahlerModelRiemannTensor c J₀ Z X Y W = 0 := by
  have hsXY : ⟪J₀ Y, X⟫_ℝ = -⟪J₀ X, Y⟫_ℝ := by
    rw [almostComplex_inner_skew hJ₀ Y X, real_inner_comm]
  have hsYZ : ⟪J₀ Z, Y⟫_ℝ = -⟪J₀ Y, Z⟫_ℝ := by
    rw [almostComplex_inner_skew hJ₀ Z Y, real_inner_comm]
  have hsZX : ⟪J₀ X, Z⟫_ℝ = -⟪J₀ Z, X⟫_ℝ := by
    rw [almostComplex_inner_skew hJ₀ X Z, real_inner_comm]
  simp only [kahlerModelRiemannTensor_apply, hsXY, hsYZ, hsZX,
    real_inner_comm Y X, real_inner_comm Z Y, real_inner_comm Z X]; ring

private lemma kahlerModelRiemannTensor_apply_J_last (c : ℝ) {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (X Y Z W : V) :
    kahlerModelRiemannTensor c J₀ X Y (J₀ Z) (J₀ W) = kahlerModelRiemannTensor c J₀ X Y Z W := by
  have hs1 (a b : V) : ⟪a, J₀ b⟫_ℝ = -⟪J₀ a, b⟫_ℝ := by
    linarith [almostComplex_inner_skew hJ₀ a b]
  rw [kahlerModelRiemannTensor_apply, kahlerModelRiemannTensor_apply,
    hJ₀ Y Z, hJ₀ X W, hJ₀ X Z, hJ₀ Y W, hJ₀ (J₀ Z) W, hs1 Y Z, hs1 X W, hs1 X Z, hs1 Y W]; ring

private lemma kahlerModelRiemannTensor_holomorphic (c : ℝ) {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (v : V) :
    kahlerModelRiemannTensor c J₀ v (J₀ v) (J₀ v) v = c * ‖v‖ ^ 4 := by
  change ⟪kahlerModelCurvatureTensor c J₀ v (J₀ v) (J₀ v), v⟫_ℝ = c * ‖v‖ ^ 4
  by_cases hv : v = 0
  · subst hv; simp [kahlerModelCurvatureTensor_def]
  · have hv4 : ‖v‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hv)
    have h := kahlerModelCurvatureTensor_holomorphicSectional c hJ₀ hv
    rwa [div_eq_iff hv4] at h

private lemma sq_inner_almostComplex_le_det_gram {J₀ : AlmostComplexStructure V}
    (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) (X Y : V) :
    ⟪J₀ X, Y⟫_ℝ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2 := by
  by_cases hX : X = 0
  · subst hX; simp
  · have hX2 : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX)
    let a := ⟪X, Y⟫_ℝ; let b := ⟪J₀ X, Y⟫_ℝ
    let Z : V := ‖X‖ ^ 2 • Y - a • X - b • J₀ X
    have hnn : 0 ≤ ⟪Z, Z⟫_ℝ := real_inner_self_nonneg
    have hJJ : ⟪J₀ X, J₀ X⟫_ℝ = ‖X‖ ^ 2 := (hJ₀ X X).trans (real_inner_self_eq_norm_sq X)
    have hJX : ⟪J₀ X, X⟫_ℝ = 0 := almostComplex_inner_self_eq_zero hJ₀ X
    have hXJ : ⟪X, J₀ X⟫_ℝ = 0 := (real_inner_comm (J₀ X) X).trans hJX
    have hZZ : ⟪Z, Z⟫_ℝ = ‖X‖ ^ 2 * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - a ^ 2 - b ^ 2) := by
      simp only [Z, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq X, real_inner_self_eq_norm_sq Y, hJJ, hJX, hXJ,
        real_inner_comm Y X, real_inner_comm Y (J₀ X), a, b]; ring
    rw [hZZ] at hnn; nlinarith

end ModelRiemannTensor
end AlgebraicPolarization

private lemma inner_almostComplexStructureAt_eq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v : TangentSpace I x) :
    ⟪J.almostComplexStructureAt x u, J.almostComplexStructureAt x v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]; exact hJ x u v

section CurvaturePolarization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Kähler curvature polarization theorem**: on a complex space form `(M, g, J)` of constant
holomorphic sectional curvature `c`, the Levi-Civita Riemann curvature tensor agrees identically
with `kahlerModelCurvatureTensor c (J.almostComplexStructureAt x)`. -/
theorem IsComplexSpaceForm.curvatureTensor_eq_kahlerModel
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) (X Y Z : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x X Y Z =
      kahlerModelCurvatureTensor c (J.almostComplexStructureAt x) X Y Z := by
  let cov := leviCivitaConnection I M
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hcov := hLC.isMetricCompatible
  let J₀ := J.almostComplexStructureAt x
  have hJ₀ := inner_almostComplexStructureAt_eq hJ.isRiemannianHermitian x
  let M_quad := kahlerModelRiemannTensor c J₀
  let D (u v w z : TangentSpace I x) : ℝ := cov.riemannCurvatureTensor x u v w z - M_quad u v w z
  have ha₁ : ∀ u₁ u₂ v w z, D (u₁ + u₂) v w z = D u₁ v w z + D u₂ v w z := fun _ _ _ _ _ ↦ by
    simp only [D, map_add, LinearMap.add_apply]; ring
  have ha₂ : ∀ u v₁ v₂ w z, D u (v₁ + v₂) w z = D u v₁ w z + D u v₂ w z := fun _ _ _ _ _ ↦ by
    simp only [D, map_add, LinearMap.add_apply]; ring
  have ha₃ : ∀ u v w₁ w₂ z, D u v (w₁ + w₂) z = D u v w₁ z + D u v w₂ z := fun _ _ _ _ _ ↦ by
    simp only [D, map_add, LinearMap.add_apply]; ring
  have ha₄ : ∀ u v w z₁ z₂, D u v w (z₁ + z₂) = D u v w z₁ + D u v w z₂ := fun _ _ _ _ _ ↦ by
    simp only [D, map_add]; ring
  have hD₁ : ∀ u v w z, D u v w z = -D v u w z := fun u v w z ↦ by
    dsimp only [D, M_quad]; rw [cov.riemannCurvatureTensor_antisymm_first x u v w z,
      kahlerModelRiemannTensor_antisymm_first c hJ₀ u v w z]; ring
  have hD₂ : ∀ u v w z, D u v w z = -D u v z w := fun u v w z ↦ by
    dsimp only [D, M_quad]
    rw [IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hcov x u v,
      kahlerModelRiemannTensor_antisymm_last c hJ₀ u v w z]; ring
  have hD₃ : ∀ u v w z, D u v w z + D v w u z + D w u v z = 0 := fun u v w z ↦ by
    dsimp only [D, M_quad]
    linarith [cov.riemannCurvatureTensor_cyclic_eq_zero hLC.torsion x u v w z,
      kahlerModelRiemannTensor_cyclic_eq_zero c hJ₀ u v w z]
  have hDJ : ∀ u v w z, D u v (J₀ w) (J₀ z) = D u v w z := fun u v w z ↦ by
    have hRm : cov.riemannCurvatureTensor x u v (J₀ w) (J₀ z) =
        cov.riemannCurvatureTensor x u v w z := by
      rw [CovariantDerivative.riemannCurvatureTensor_apply,
        CovariantDerivative.riemannCurvatureTensor_apply,
        TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        hJ.isKahlerStructure.curvatureTensor_apply_right x u v w, hJ.isRiemannianHermitian x _ z]
    dsimp only [D, M_quad]; rw [hRm, kahlerModelRiemannTensor_apply_J_last c hJ₀ u v w z]
  have hDH : ∀ v, D v (J₀ v) (J₀ v) v = 0 := fun v ↦ by
    dsimp only [D, M_quad]
    rw [CovariantDerivative.riemannCurvatureTensor_apply,
      kahlerModelRiemannTensor_holomorphic c hJ₀ v]
    change ⟪(leviCivitaConnection I M).curvatureTensor x v (J₀ v) (J₀ v), v⟫_ℝ - c * ‖v‖ ^ 4 = 0
    rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      hJ.inner_curvatureTensor_apply_self x v, sub_self]
  have hRm_eq : cov.riemannCurvatureTensor x = M_quad :=
    hcov.riemannCurvatureTensor_eq_of_forall_linearIndependent hLC.torsion x
      (kahlerModelRiemannTensor_antisymm_first c hJ₀)
      (kahlerModelRiemannTensor_antisymm_last c hJ₀)
      (kahlerModelRiemannTensor_cyclic_eq_zero c hJ₀)
      fun u v _ ↦ sub_eq_zero.mp
        (kahlerQuadrilinear_diagonal_eq_zero J₀ ha₁ ha₂ ha₃ ha₄ hD₁ hD₂ hD₃ hDJ hDH u v)
  refine ext_inner_right ℝ fun W ↦ ?_
  have hW := congrArg (fun Q ↦ Q X Y Z W) hRm_eq
  rwa [CovariantDerivative.riemannCurvatureTensor_apply] at hW

/-- A Kähler manifold is a complex space form of constant holomorphic sectional curvature `c` if
and only if its Levi-Civita curvature tensor equals `kahlerModelCurvatureTensor c`. -/
theorem IsKahlerStructure.isComplexSpaceForm_iff
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure) {c : ℝ} :
    IsComplexSpaceForm J c ↔
      ∀ (x : M) (X Y Z : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x X Y Z =
          kahlerModelCurvatureTensor c (J.almostComplexStructureAt x) X Y Z := by
  refine ⟨fun hJ ↦ hJ.curvatureTensor_eq_kahlerModel,
    fun hR ↦ PaperLib.SmoothAlmostComplexStructure.isComplexSpaceForm_iff.mpr
      ⟨hK, fun x v hv ↦ ?_⟩⟩
  rw [holomorphicSectionalCurvature_def, hR x v (J x v) (J x v),
    ← TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  exact kahlerModelCurvatureTensor_holomorphicSectional c
    (inner_almostComplexStructureAt_eq hK.isRiemannianHermitian x) hv

/-- Full equivalence between `IsComplexSpaceForm J c` and `J.IsKahlerStructure` together with the
model curvature tensor equation `R_x = kahlerModelCurvatureTensor c (J.almostComplexStructureAt x)`.
-/
theorem isComplexSpaceForm_iff_curvatureTensor_eq_kahlerModel
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} :
    IsComplexSpaceForm J c ↔ J.IsKahlerStructure ∧ ∀ (x : M) (X Y Z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x X Y Z =
        kahlerModelCurvatureTensor c (J.almostComplexStructureAt x) X Y Z :=
  ⟨fun hJ ↦ ⟨hJ.isKahlerStructure, hJ.curvatureTensor_eq_kahlerModel⟩,
    fun ⟨hK, hR⟩ ↦ (IsKahlerStructure.isComplexSpaceForm_iff hK).mpr hR⟩

/-- Explicit four-slot Riemannian curvature formula on a complex space form of constant holomorphic
sectional curvature `c`:
`⟪R(X, Y) Z, W⟫_ℝ = (c / 4) * (⟪X, W⟫ ⟪Y, Z⟫ - ⟪X, Z⟫ ⟪Y, W⟫ + ⟪J X, W⟫ ⟪J Y, Z⟫ -
  ⟪J X, Z⟫ ⟪J Y, W⟫ + 2 ⟪X, J Y⟫ ⟪J Z, W⟫)`. -/
theorem IsComplexSpaceForm.inner_curvatureTensor_eq {J : SmoothAlmostComplexStructure I M}
    {c : ℝ} (hJ : IsComplexSpaceForm J c) (x : M) (X Y Z W : TangentSpace I x) :
    ⟪(leviCivitaConnection I M).curvatureTensor x X Y Z, W⟫_ℝ =
      (c / 4) * (⟪X, W⟫_ℝ * ⟪Y, Z⟫_ℝ - ⟪X, Z⟫_ℝ * ⟪Y, W⟫_ℝ +
        ⟪J x X, W⟫_ℝ * ⟪J x Y, Z⟫_ℝ - ⟪J x X, Z⟫_ℝ * ⟪J x Y, W⟫_ℝ +
        2 * ⟪X, J x Y⟫_ℝ * ⟪J x Z, W⟫_ℝ) := by
  rw [hJ.curvatureTensor_eq_kahlerModel x X Y Z, kahlerModelCurvatureTensor_def]
  simp only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left]
  rw [hJ.isRiemannianHermitian.inner_apply_left x X Y]; ring

/-- Two-vector curvature numerator on a complex space form:
`⟪R(X, Y) Y, X⟫_ℝ = (c / 4) * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2 + 3 * ⟪J x X, Y⟫_ℝ ^ 2)`. -/
theorem IsComplexSpaceForm.inner_curvatureTensor_pair_eq {J : SmoothAlmostComplexStructure I M}
    {c : ℝ} (hJ : IsComplexSpaceForm J c) (x : M) (X Y : TangentSpace I x) :
    ⟪(leviCivitaConnection I M).curvatureTensor x X Y Y, X⟫_ℝ =
      (c / 4) * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2 + 3 * ⟪J x X, Y⟫_ℝ ^ 2) := by
  have hJYX : ⟪J x Y, X⟫_ℝ = -⟪J x X, Y⟫_ℝ := by
    rw [hJ.isRiemannianHermitian.inner_apply_left x Y X, real_inner_comm]
  rw [hJ.inner_curvatureTensor_eq x X Y Y X, real_inner_self_eq_norm_sq X,
    real_inner_self_eq_norm_sq Y, hJ.isRiemannianHermitian.inner_apply_self x X,
    hJ.isRiemannianHermitian.inner_apply_self x Y, hJYX,
    hJ.isRiemannianHermitian.inner_apply_right x X Y, real_inner_comm Y X]; ring

/-- On an orthonormal pair `(X, Y)` in a complex space form,
`⟪R(X, Y) Y, X⟫_ℝ = (c / 4) * (1 + 3 * ⟪J x X, Y⟫_ℝ ^ 2)`. -/
theorem IsComplexSpaceForm.inner_curvatureTensor_of_orthonormal
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X Y : TangentSpace I x} (hXY : Orthonormal ℝ ![X, Y]) :
    ⟪(leviCivitaConnection I M).curvatureTensor x X Y Y, X⟫_ℝ =
      (c / 4) * (1 + 3 * ⟪J x X, Y⟫_ℝ ^ 2) := by
  have hX : ‖X‖ = 1 := hXY.1 0; have hY : ‖Y‖ = 1 := hXY.1 1
  rw [hJ.inner_curvatureTensor_pair_eq x X Y, hX, hY,
    (show ⟪X, Y⟫_ℝ = 0 from @hXY.2 0 1 (by decide))]; ring

/-- **Sectional curvature formula on a complex space form**: for any linearly independent pair
`X, Y ∈ T_x M`,
`K(X, Y) = (c / 4) * (1 + 3 * ⟪J x X, Y⟫_ℝ ^ 2 / (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2))`. -/
theorem IsComplexSpaceForm.sectionalCurvature_eq_of_linearIndependent
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X Y : TangentSpace I x} (hXY : LinearIndependent ℝ ![X, Y]) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x X Y =
      (c / 4) * (1 + 3 * ⟪J x X, Y⟫_ℝ ^ 2 / (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2)) := by
  have hdet_ne : (Matrix.gram ℝ ![X, Y]).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hXY
  have hdet_eq : (Matrix.gram ℝ ![X, Y]).det = ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [hdet_eq] at hdet_ne
  rw [CovariantDerivative.sectionalCurvature_apply, hdet_eq, hJ.inner_curvatureTensor_pair_eq x X Y]
  field_simp [hdet_ne]

/-- **Orthonormal sectional curvature formula** on a complex space form: for any orthonormal pair
`X, Y ∈ T_x M`, `K(X, Y) = (c / 4) * (1 + 3 * ⟪J x X, Y⟫_ℝ ^ 2)`. -/
theorem IsComplexSpaceForm.sectionalCurvature_eq_of_orthonormal
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X Y : TangentSpace I x} (hXY : Orthonormal ℝ ![X, Y]) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x X Y =
      (c / 4) * (1 + 3 * ⟪J x X, Y⟫_ℝ ^ 2) := by
  rw [CovariantDerivative.sectionalCurvature_eq_of_orthonormal _ _ x X Y hXY,
    hJ.inner_curvatureTensor_of_orthonormal x hXY]

/-- Every holomorphic 2-plane `span{X, J x X}` (`X ≠ 0`) in a complex space form has sectional
curvature `c`. -/
theorem IsComplexSpaceForm.sectionalCurvature_holomorphic
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X : TangentSpace I x} (hX : X ≠ 0) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x X (J x X) = c := by
  rw [← holomorphicSectionalCurvature_eq_sectionalCurvature hJ.isRiemannianHermitian x X,
    hJ.holomorphicSectionalCurvature_eq x hX]

/-- Every totally real 2-plane `span{X, Y}` (`LinearIndependent ℝ ![X, Y]` and `⟪J x X, Y⟫_ℝ = 0`)
in a complex space form has sectional curvature `c / 4`. -/
theorem IsComplexSpaceForm.sectionalCurvature_totallyReal
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X Y : TangentSpace I x} (hXY : LinearIndependent ℝ ![X, Y])
    (htot : ⟪J x X, Y⟫_ℝ = 0) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x X Y = c / 4 := by
  rw [hJ.sectionalCurvature_eq_of_linearIndependent x hXY, htot]; ring

private lemma IsComplexSpaceForm.exists_convex_comb_sectionalCurvature
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X Y : TangentSpace I x} (hXY : LinearIndependent ℝ ![X, Y]) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x X Y = (1 - s) * (c / 4) + s * c := by
  have hdet_pos : 0 < ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2 := by
    have hp := (Matrix.posDef_gram_of_linearIndependent hXY).det_pos
    rwa [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hp
  have hbessel : ⟪J x X, Y⟫_ℝ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2 := by
    rw [← TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact sq_inner_almostComplex_le_det_gram
      (inner_almostComplexStructureAt_eq hJ.isRiemannianHermitian x) X Y
  refine ⟨⟪J x X, Y⟫_ℝ ^ 2 / (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫_ℝ ^ 2),
    div_nonneg (sq_nonneg _) hdet_pos.le, (div_le_one hdet_pos).mpr hbessel, ?_⟩
  rw [hJ.sectionalCurvature_eq_of_linearIndependent x hXY]; ring

/-- **Quarter-pinching lower bound** on a complex space form: every tangent 2-plane `span{X, Y}`
satisfies `min (c / 4) c ≤ K(X, Y)`. -/
theorem IsComplexSpaceForm.min_le_sectionalCurvature
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X Y : TangentSpace I x} (hXY : LinearIndependent ℝ ![X, Y]) :
    min (c / 4) c ≤
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x X Y := by
  obtain ⟨s, hs0, hs1, hsec⟩ := hJ.exists_convex_comb_sectionalCurvature x hXY
  rw [hsec]; nlinarith [min_le_left (c / 4) c, min_le_right (c / 4) c]

/-- **Quarter-pinching upper bound** on a complex space form: every tangent 2-plane `span{X, Y}`
satisfies `K(X, Y) ≤ max (c / 4) c`. -/
theorem IsComplexSpaceForm.sectionalCurvature_le_max
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {X Y : TangentSpace I x} (hXY : LinearIndependent ℝ ![X, Y]) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x X Y ≤ max (c / 4) c := by
  obtain ⟨s, hs0, hs1, hsec⟩ := hJ.exists_convex_comb_sectionalCurvature x hXY
  rw [hsec]; nlinarith [le_max_left (c / 4) c, le_max_right (c / 4) c]

/-- **Kähler–Einstein Ricci identity** on a complex space form: at every `x : M`,
`Ric(u, v) = ((finrank ℝ (T_x M) + 2) / 4) * c * ⟪u, v⟫_ℝ`. -/
theorem IsComplexSpaceForm.ricciTensor_eq
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((Module.finrank ℝ (TangentSpace I x) + 2 : ℝ) / 4) * c * ⟪u, v⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b u v]
  have hterm (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (leviCivitaConnection I M).riemannCurvatureTensor x (b j) u v (b j) =
        (c / 4) * (⟪u, v⟫_ℝ - ⟪u, b j⟫_ℝ * ⟪b j, v⟫_ℝ +
          ⟪J x u, b j⟫_ℝ * ⟪b j, J x v⟫_ℝ + 2 * ⟪J x v, b j⟫_ℝ * ⟪b j, J x u⟫_ℝ) := by
    rw [CovariantDerivative.riemannCurvatureTensor_apply, hJ.inner_curvatureTensor_eq x (b j) u v,
      inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 j),
      hJ.isRiemannianHermitian.inner_apply_self x (b j),
      hJ.isRiemannianHermitian.inner_apply_left x (b j) v,
      real_inner_comm (J x v) (b j), real_inner_comm (b j) (J x u)]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ _j : Fin (Module.finrank ℝ (TangentSpace I x)), ⟪u, v⟫_ℝ =
      (Module.finrank ℝ (TangentSpace I x) : ℝ) * ⟪u, v⟫_ℝ := by simp
  have hs3 : ∑ j, ⟪J x u, b j⟫_ℝ * ⟪b j, J x v⟫_ℝ = ⟪u, v⟫_ℝ :=
    (b.sum_inner_mul_inner (J x u) (J x v)).trans (hJ.isRiemannianHermitian x u v)
  have hs4 : ∑ j, 2 * ⟪J x v, b j⟫_ℝ * ⟪b j, J x u⟫_ℝ = 2 * ⟪u, v⟫_ℝ := by
    have hmul : ∑ j, 2 * ⟪J x v, b j⟫_ℝ * ⟪b j, J x u⟫_ℝ =
        2 * ∑ j, ⟪J x v, b j⟫_ℝ * ⟪b j, J x u⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, b.sum_inner_mul_inner (J x v) (J x u), hJ.isRiemannianHermitian x v u,
      real_inner_comm v u]
  rw [hs1, b.sum_inner_mul_inner u v, hs3, hs4]; ring

/-- **Constant scalar curvature formula** on a complex space form: at every `x : M`,
`Scal(x) = (finrank ℝ (T_x M) * (finrank ℝ (T_x M) + 2) / 4) * c`. -/
theorem IsComplexSpaceForm.scalarCurvature_eq
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
        (Module.finrank ℝ (TangentSpace I x) + 2) / 4) * c := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum_riemannCurvatureTensor x b]
  have hric (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∑ k, (leviCivitaConnection I M).riemannCurvatureTensor x (b k) (b j) (b j) (b k) =
        ((Module.finrank ℝ (TangentSpace I x) + 2 : ℝ) / 4) * c := by
    rw [← (leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b (b j) (b j),
      hJ.ricciTensor_eq x (b j) (b j), inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 j),
      mul_one]
  simp_rw [hric, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end CurvaturePolarization

end PaperLib.SmoothAlmostComplexStructure

namespace PaperLib.AlmostComplexStructure

section InvariantSubspaces

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma orthonormal_pair {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {e₀ e₁ : U} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0) :
    Orthonormal ℝ ![e₀, e₁] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
  · exact inner_self_eq_one_of_norm_eq_one h0
  · exact h01
  · exact (real_inner_comm e₀ e₁).trans h01
  · exact inner_self_eq_one_of_norm_eq_one h1

private lemma orthonormal_fin_cons {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {m : ℕ} {e : U} (he : ‖e‖ = 1) {f : Fin m → U} (hf : Orthonormal ℝ f)
    (h : ∀ j, ⟪e, f j⟫_ℝ = 0) : Orthonormal ℝ (Fin.cons e f) := by
  rw [orthonormal_iff_ite]; intro i j; induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp only [Fin.cons_zero, ↓reduceIte]; exact inner_self_eq_one_of_norm_eq_one he
    | succ b => simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero b).symm, ↓reduceIte, h b]
  | succ a =>
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero a, ↓reduceIte]
      exact (real_inner_comm e (f a)).trans (h a)
    | succ b => simp only [Fin.cons_succ, Fin.succ_inj]; exact orthonormal_iff_ite.mp hf a b

/-- **Existence of a $J_0$-adapted orthonormal basis on a subspace**: every finite-dimensional
`J₀`-invariant subspace `V ≤ W` for an orthogonal almost complex structure `J₀` admits an
orthonormal basis `(e₀, J₀ e₀, e₂, J₀ e₂, …, e_{2k-2}, J₀ e_{2k-2})` of even real dimension `2 * k`.
-/
theorem exists_adapted_orthonormalBasis_submodule
    (J₀ : AlmostComplexStructure W) (hJ₀ : ∀ u v : W, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ)
    (V : Submodule ℝ W) [FiniteDimensional ℝ V] (hV : ∀ v ∈ V, J₀ v ∈ V) :
    ∃ (k : ℕ) (b : OrthonormalBasis (Fin (2 * k)) ℝ V),
      Module.finrank ℝ V = 2 * k ∧
        ∀ a : Fin k, (b ⟨2 * a.1 + 1, by omega⟩ : W) = J₀ (b ⟨2 * a.1, by omega⟩ : W) := by
  suffices h : ∀ n : ℕ, ∀ (U : Submodule ℝ W) [FiniteDimensional ℝ U],
      (∀ v ∈ U, J₀ v ∈ U) → Module.finrank ℝ U = n →
      ∃ (k : ℕ) (b : OrthonormalBasis (Fin (2 * k)) ℝ U),
        Module.finrank ℝ U = 2 * k ∧
          ∀ a : Fin k, (b ⟨2 * a.1 + 1, by omega⟩ : W) = J₀ (b ⟨2 * a.1, by omega⟩ : W) from
    h (Module.finrank ℝ V) V hV rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ hU hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, (stdOrthonormalBasis ℝ U).reindex (finCongr hn), hn, fun a ↦ Fin.elim0 a⟩
    · have _ : Nontrivial U := Module.nontrivial_of_finrank_pos (hn ▸ hn_pos)
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : U)
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
      let e₀ : U := ‖x₀‖⁻¹ • x₀
      have he₀_norm : ‖e₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx₀_pos, inv_mul_cancel₀ hx₀_pos.ne']
      let e₁ : U := ⟨J₀ (e₀ : W), hU e₀.1 e₀.2⟩
      have he₁_norm : ‖e₁‖ = 1 :=
        (PaperLib.SmoothAlmostComplexStructure.almostComplex_norm_eq hJ₀ (e₀ : W)).trans he₀_norm
      have he₀₁_orth : ⟪e₀, e₁⟫_ℝ = 0 :=
        (real_inner_comm (J₀ (e₀ : W)) (e₀ : W)).trans
          (PaperLib.SmoothAlmostComplexStructure.almostComplex_inner_self_eq_zero hJ₀ _)
      have horth_pair : Orthonormal ℝ ![e₀, e₁] := orthonormal_pair he₀_norm he₁_norm he₀₁_orth
      have h2_le_n : 2 ≤ n := by
        have hli := horth_pair.linearIndependent.fintype_card_le_finrank
        rwa [Fintype.card_fin, hn] at hli
      let K : Submodule ℝ U := Submodule.span ℝ (Set.range ![e₀, e₁])
      have hK_orth_dim : Module.finrank ℝ Kᗮ = n - 2 := by
        have hK_dim : Module.finrank ℝ K = 2 := by
          rw [finrank_span_eq_card horth_pair.linearIndependent, Fintype.card_fin]
        have hadd := K.finrank_add_finrank_orthogonal; omega
      let U' : Submodule ℝ W := Kᗮ.map U.subtype
      have hU'_le : U' ≤ U := Submodule.map_subtype_le U Kᗮ
      have hU'_dim : Module.finrank ℝ U' = n - 2 :=
        (Submodule.finrank_map_subtype_eq U Kᗮ).trans hK_orth_dim
      have hU'_inv : ∀ w ∈ U', J₀ w ∈ U' := by
        rintro w ⟨u, hu, rfl⟩
        let ju : U := ⟨J₀ (u : W), hU u.1 u.2⟩
        refine ⟨ju, (K.mem_orthogonal ju).mpr fun z hz ↦ ?_, rfl⟩
        have hu₀ : ⟪e₀, u⟫_ℝ = 0 := (K.mem_orthogonal u).mp hu e₀ (Submodule.subset_span ⟨0, rfl⟩)
        have hu₁ : ⟪e₁, u⟫_ℝ = 0 := (K.mem_orthogonal u).mp hu e₁ (Submodule.subset_span ⟨1, rfl⟩)
        have hje₀ : ⟪e₀, ju⟫_ℝ = 0 := by
          have hs :=
            PaperLib.SmoothAlmostComplexStructure.almostComplex_inner_skew hJ₀ (e₀ : W) (u : W)
          change ⟪e₁, u⟫_ℝ = -⟪e₀, ju⟫_ℝ at hs; linarith
        have hje₁ : ⟪e₁, ju⟫_ℝ = 0 := (hJ₀ (e₀ : W) (u : W)).trans hu₀
        have hrange : Set.range ![e₀, e₁] = ({e₀, e₁} : Set U) := by
          ext y; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [show K = Submodule.span ℝ ({e₀, e₁} : Set U) from
          congrArg (Submodule.span ℝ) hrange] at hz
        obtain ⟨c₀, z₁, hz₁, rfl⟩ := Submodule.mem_span_insert.mp hz
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
        rw [inner_add_left, real_inner_smul_left e₀ ju c₀, real_inner_smul_left e₁ ju c₁, hje₀,
          hje₁]; ring
      obtain ⟨k', b', hk', hb'J⟩ := ih (n - 2) (by omega) U' hU'_inv hU'_dim
      have hk_eq : n = 2 * (k' + 1) := by omega
      let g : Fin (2 * k') → U := fun j ↦ ⟨(b' j : W), hU'_le (b' j).2⟩
      have hg_mem_orth : ∀ j, g j ∈ Kᗮ := fun j ↦ by
        obtain ⟨u, hu, hu_eq⟩ := (b' j).2
        rwa [show g j = u from Subtype.ext hu_eq.symm]
      have hg_orth : Orthonormal ℝ g :=
        orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp b'.orthonormal i j
      have hg1 : Orthonormal ℝ (Fin.cons e₁ g) := orthonormal_fin_cons he₁_norm hg_orth
        fun j ↦ (K.mem_orthogonal _).mp (hg_mem_orth j) e₁ (Submodule.subset_span ⟨1, rfl⟩)
      let fam : Fin (2 * (k' + 1)) → U := Fin.cons e₀ (Fin.cons e₁ g)
      have horth_fam : Orthonormal ℝ fam := orthonormal_fin_cons he₀_norm hg1 fun j ↦ by
        induction j using Fin.cases with
        | zero => exact he₀₁_orth
        | succ i =>
          exact (K.mem_orthogonal _).mp (hg_mem_orth i) e₀ (Submodule.subset_span ⟨0, rfl⟩)
      have hcard : Fintype.card (Fin (2 * (k' + 1))) = Module.finrank ℝ U := by
        rw [Fintype.card_fin, hn, hk_eq]
      let b : OrthonormalBasis (Fin (2 * (k' + 1))) ℝ U :=
        (basisOfLinearIndependentOfCardEqFinrank' fam horth_fam.linearIndependent
          hcard).toOrthonormalBasis
          (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using horth_fam)
      have hb_apply (i : Fin (2 * (k' + 1))) : b i = fam i := by simp [b]
      refine ⟨k' + 1, b, hn.trans hk_eq, fun a ↦ ?_⟩
      rw [hb_apply, hb_apply]; induction a using Fin.cases with
      | zero =>
        have h1 : (⟨2 * (0 : Fin (k' + 1)).1 + 1, by omega⟩ : Fin (2 * (k' + 1))) =
            (0 : Fin (2 * k' + 1)).succ := rfl
        have h0 : (⟨2 * (0 : Fin (k' + 1)).1, by omega⟩ : Fin (2 * (k' + 1))) = 0 := rfl
        rw [h1, h0]; dsimp only [fam]; rw [Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]
      | succ c =>
        have h1 : (⟨2 * c.succ.1 + 1, by omega⟩ : Fin (2 * (k' + 1))) =
            (⟨2 * c.1 + 1, by omega⟩ : Fin (2 * k')).succ.succ := by ext; simp [Fin.val_succ]; omega
        have h0 : (⟨2 * c.succ.1, by omega⟩ : Fin (2 * (k' + 1))) =
            (⟨2 * c.1, by omega⟩ : Fin (2 * k')).succ.succ := by ext; simp [Fin.val_succ]; omega
        rw [h1, h0]; dsimp only [fam]; simp only [Fin.cons_succ]; exact hb'J c

/-- Every finite-dimensional `J₀`-invariant subspace for an orthogonal almost complex structure
`J₀` has even real dimension. -/
theorem even_finrank_of_invariant
    (J₀ : AlmostComplexStructure W) (hJ₀ : ∀ u v : W, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ)
    (V : Submodule ℝ W) [FiniteDimensional ℝ V] (hV : ∀ v ∈ V, J₀ v ∈ V) :
    Even (Module.finrank ℝ V) := by
  obtain ⟨k, _, hk, _⟩ := exists_adapted_orthonormalBasis_submodule J₀ hJ₀ V hV
  exact ⟨k, by omega⟩

/-- Every `J₀`-invariant subspace `V ≤ W` of real dimension at least `4` contains an orthonormal
totally real pair `u, v ∈ V` (`⟪J₀ u, v⟫_ℝ = 0`). -/
theorem exists_orthonormal_totallyReal_pair_of_four_le_finrank
    (J₀ : AlmostComplexStructure W) (hJ₀ : ∀ u v : W, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ)
    {V : Submodule ℝ W} (hdim : 4 ≤ Module.finrank ℝ V) (hV : ∀ v ∈ V, J₀ v ∈ V) :
    ∃ u ∈ V, ∃ v ∈ V, Orthonormal ℝ ![u, v] ∧ ⟪J₀ u, v⟫_ℝ = 0 := by
  have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨k, b, hk, hbJ⟩ := exists_adapted_orthonormalBasis_submodule J₀ hJ₀ V hV
  let i₀ : Fin (2 * k) := ⟨0, by omega⟩; let i₁ : Fin (2 * k) := ⟨1, by omega⟩
  let i₂ : Fin (2 * k) := ⟨2, by omega⟩
  refine ⟨(b i₀ : W), (b i₀).2, (b i₂ : W), (b i₂).2, orthonormal_pair (b.orthonormal.1 i₀)
    (b.orthonormal.1 i₂) (b.orthonormal.2 (by simp [i₀, i₂, Fin.ext_iff])), ?_⟩
  rw [show J₀ (b i₀ : W) = (b i₁ : W) from (hbJ ⟨0, by omega⟩).symm]
  exact b.orthonormal.2 (by simp [i₁, i₂, Fin.ext_iff])

/-- On any `2`-dimensional `J₀`-invariant subspace `V ≤ W`, every orthonormal pair `u, v ∈ V` has
unit squared Kähler angle `⟪J₀ u, v⟫_ℝ ^ 2 = 1`. -/
theorem sq_inner_eq_one_of_finrank_eq_two
    (J₀ : AlmostComplexStructure W) (hJ₀ : ∀ u v : W, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ)
    {V : Submodule ℝ W} (hdim : Module.finrank ℝ V = 2) (hV : ∀ v ∈ V, J₀ v ∈ V)
    {u v : W} (hu : u ∈ V) (hv : v ∈ V) (huv : Orthonormal ℝ ![u, v]) :
    ⟪J₀ u, v⟫_ℝ ^ 2 = 1 := by
  have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let fam : Fin 2 → V := ![⟨u, hu⟩, ⟨v, hv⟩]
  have horth : Orthonormal ℝ fam :=
    orthonormal_pair (huv.1 0) (huv.1 1) (@huv.2 0 1 (by decide))
  let b : OrthonormalBasis (Fin 2) ℝ V :=
    (basisOfLinearIndependentOfCardEqFinrank' fam horth.linearIndependent
      (Fintype.card_fin 2 ▸ hdim.symm)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using horth)
  let ju : V := ⟨J₀ u, hV u hu⟩
  have hparseval : ∑ i : Fin 2, ⟪b i, ju⟫_ℝ ^ 2 = ‖ju‖ ^ 2 := b.sum_sq_inner_right ju
  have hnorm_ju : ‖ju‖ = 1 :=
    (PaperLib.SmoothAlmostComplexStructure.almostComplex_norm_eq hJ₀ u).trans (huv.1 0)
  have hju0 : ⟪b 0, ju⟫_ℝ = 0 := by
    change ⟪(b 0 : W), J₀ u⟫_ℝ = 0
    rw [show (b 0 : W) = u by simp [b, fam], real_inner_comm]
    exact PaperLib.SmoothAlmostComplexStructure.almostComplex_inner_self_eq_zero hJ₀ u
  have hju1 : ⟪b 1, ju⟫_ℝ = ⟪J₀ u, v⟫_ℝ := by
    change ⟪(b 1 : W), J₀ u⟫_ℝ = ⟪J₀ u, v⟫_ℝ
    rw [show (b 1 : W) = v by simp [b, fam], real_inner_comm]
  rw [Fin.sum_univ_two, hju0, hju1, hnorm_ju] at hparseval; linarith

end InvariantSubspaces

end PaperLib.AlmostComplexStructure

namespace PaperLib.SmoothAlmostComplexStructure

section SubspaceCurvaturesOnSpaceForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every `2`-dimensional `J x`-invariant subspace `V ≤ T_x M` in a complex space form of constant
holomorphic sectional curvature `c` has sectional curvature `c` on every linearly independent pair
`u, v ∈ V`. -/
theorem IsComplexSpaceForm.sectionalCurvature_eq_of_finrank_eq_two
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {V : Submodule ℝ (TangentSpace I x)} (hdim : Module.finrank ℝ V = 2)
    (hV : ∀ v ∈ V, J x v ∈ V) {u v : TangentSpace I x} (hu : u ∈ V) (hv : v ∈ V)
    (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v = c := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simpa [h0] using huv.ne_zero (0 : Fin 2)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let e₀ : TangentSpace I x := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  let w : TangentSpace I x := v - ⟪e₀, v⟫_ℝ • e₀
  have hw_orth : ⟪e₀, w⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one he₀_norm, mul_one,
      sub_self]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hv1 : v = ⟪e₀, v⟫_ℝ • e₀ := sub_eq_zero.mp hw0
    exact ((LinearIndependent.pair_iff' hu_ne).mp huv (⟪e₀, v⟫_ℝ * ‖u‖⁻¹))
      (hv1.trans (smul_smul ⟪e₀, v⟫_ℝ ‖u‖⁻¹ u)).symm
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let e₁ : TangentSpace I x := ‖w‖⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
  have he₀₁_orth : ⟪e₀, e₁⟫_ℝ = 0 := by rw [real_inner_smul_right, hw_orth, mul_zero]
  have horth : Orthonormal ℝ ![e₀, e₁] :=
    PaperLib.AlmostComplexStructure.orthonormal_pair he₀_norm he₁_norm he₀₁_orth
  have he₀_mem : e₀ ∈ V := V.smul_mem ‖u‖⁻¹ hu
  have he₁_mem : e₁ ∈ V := V.smul_mem ‖w‖⁻¹ (V.sub_mem hv (V.smul_mem _ he₀_mem))
  have hV' : ∀ z ∈ V, J.almostComplexStructureAt x z ∈ V := fun z hz ↦ by
    rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]; exact hV z hz
  have hsq : ⟪J x e₀, e₁⟫_ℝ ^ 2 = 1 := by
    rw [← TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact PaperLib.AlmostComplexStructure.sq_inner_eq_one_of_finrank_eq_two
      (J.almostComplexStructureAt x)
      (inner_almostComplexStructureAt_eq hJ.isRiemannianHermitian x)
      hdim hV' he₀_mem he₁_mem horth
  have hsec_eq :
      (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v =
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x e₀ e₁ := by
    have h1 := (leviCivitaConnection I M).sectionalCurvature_smul_smul
      (isMetricCompatible_leviCivitaConnection I) x e₀ v ‖u‖ 1 hu_pos.ne' one_ne_zero
    have h2 := (leviCivitaConnection I M).sectionalCurvature_smul_smul
      (isMetricCompatible_leviCivitaConnection I) x e₀ e₁ 1 ‖w‖ one_ne_zero hw_pos.ne'
    have h3 := (leviCivitaConnection I M).sectionalCurvature_add_smul_right
      (isMetricCompatible_leviCivitaConnection I) x e₀ w ⟪e₀, v⟫_ℝ
    rw [one_smul, smul_inv_smul₀ hu_pos.ne' u] at h1
    rw [one_smul, smul_inv_smul₀ hw_pos.ne' w] at h2
    rw [sub_add_cancel v _] at h3
    exact h1.trans (h3.trans h2)
  rw [hsec_eq, hJ.sectionalCurvature_eq_of_orthonormal x horth, hsq]; ring

/-- Every `J x`-invariant subspace `V ≤ T_x M` of real dimension at least `4` in a complex space
form of constant holomorphic sectional curvature `c` contains an orthonormal totally real pair
`u, v ∈ V` with sectional curvature `c / 4`. -/
theorem IsComplexSpaceForm.exists_orthonormal_totallyReal_sectionalCurvature_eq
    {J : SmoothAlmostComplexStructure I M} {c : ℝ} (hJ : IsComplexSpaceForm J c)
    (x : M) {V : Submodule ℝ (TangentSpace I x)} (hdim : 4 ≤ Module.finrank ℝ V)
    (hV : ∀ v ∈ V, J x v ∈ V) :
    ∃ u ∈ V, ∃ v ∈ V, Orthonormal ℝ ![u, v] ∧ ⟪J x u, v⟫_ℝ = 0 ∧
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v = c / 4 := by
  have hV' : ∀ z ∈ V, J.almostComplexStructureAt x z ∈ V := fun z hz ↦ by
    rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]; exact hV z hz
  obtain ⟨u, hu, v, hv, horth, htot⟩ :=
    PaperLib.AlmostComplexStructure.exists_orthonormal_totallyReal_pair_of_four_le_finrank
      (J.almostComplexStructureAt x)
      (inner_almostComplexStructureAt_eq hJ.isRiemannianHermitian x) hdim hV'
  rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at htot
  exact ⟨u, hu, v, hv, horth, htot,
    hJ.sectionalCurvature_totallyReal x horth.linearIndependent htot⟩

end SubspaceCurvaturesOnSpaceForm

end PaperLib.SmoothAlmostComplexStructure

namespace PaperLib.AlmostComplexStructure

section ConcreteSpaceForms

private lemma complex_inner_I_mul (u v : ℂ) : ⟪Complex.I * u, Complex.I * v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [Complex.inner, map_mul, Complex.conj_I]; congr 1
  calc (Complex.I * v) * (-Complex.I * starRingEnd ℂ u)
      = -(Complex.I * Complex.I) * (v * starRingEnd ℂ u) := by ring
    _ = v * starRingEnd ℂ u := by simp

/-- Any finite-dimensional real inner product space `V` equipped with an orthogonal linear almost
complex structure `J₀` is a flat complex space form (`c = 0`) under `J₀.constSmooth`. -/
theorem isComplexSpaceForm_constSmooth {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J₀ : AlmostComplexStructure V} (hJ₀ : ∀ u v : V, ⟪J₀ u, J₀ v⟫_ℝ = ⟪u, v⟫_ℝ) :
    PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm J₀.constSmooth 0 := by
  have hHerm : J₀.constSmooth.IsRiemannianHermitian := fun x u v ↦ by
    change ⟪NormedSpace.fromTangentSpace x (J₀.constSmooth x u),
        NormedSpace.fromTangentSpace x (J₀.constSmooth x v)⟫_ℝ =
      ⟪NormedSpace.fromTangentSpace x u, NormedSpace.fromTangentSpace x v⟫_ℝ
    rw [J₀.fromTangentSpace_constSmooth_apply, J₀.fromTangentSpace_constSmooth_apply]
    exact hJ₀ _ _
  let B : V →L[ℝ] V →L[ℝ] ℝ :=
    (innerSL ℝ (E := V)).comp (LinearMap.toContinuousLinearMap J₀.toLinearMap)
  have hFormEq : J₀.constSmooth.fundamentalTwoForm = SmoothTwoForm.const B := by
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [hHerm.fundamentalTwoForm_eval₂_eq, SmoothTwoForm.const_apply B
      (fun w ↦ by simpa [B] using
        PaperLib.SmoothAlmostComplexStructure.almostComplex_inner_self_eq_zero hJ₀ w) x u v]
    have hinner : ⟪J₀.constSmooth x u, v⟫_ℝ =
        ⟪NormedSpace.fromTangentSpace x (J₀.constSmooth x u),
          NormedSpace.fromTangentSpace x v⟫_ℝ := rfl
    rw [hinner, J₀.fromTangentSpace_constSmooth_apply]; simp [B]
  have hKahler : J₀.constSmooth.IsKahlerStructure :=
    (TauCeti.SmoothAlmostComplexStructure.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero
      _).mpr
      ⟨hHerm, hFormEq ▸ SmoothTwoForm.isClosed_const B, funext J₀.nijenhuis_constSmooth_hyperkahler⟩
  refine PaperLib.SmoothAlmostComplexStructure.isComplexSpaceForm_iff_inner_curvatureTensor.mpr
    ⟨hKahler, fun x v ↦ ?_⟩
  rw [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]; simp

/-- Coordinatewise multiplication by `Complex.I` on `EuclideanSpace ℂ (Fin d)`. -/
@[expose] def euclidean (d : ℕ) :
    AlmostComplexStructure (EuclideanSpace ℂ (Fin d)) where
  toLinearMap :=
    { toFun := fun x ↦ Complex.I • x
      map_add' := fun x y ↦ smul_add Complex.I x y
      map_smul' := fun r x ↦ by ext i; simp [Complex.real_smul]; ring }
  square_neg := by ext x i; simp [← mul_smul]

/-- Defining coordinatewise `Complex.I`-action of `PaperLib.AlmostComplexStructure.euclidean`. -/
theorem euclidean_def (d : ℕ)
    (x : EuclideanSpace ℂ (Fin d)) :
    euclidean d x = Complex.I • x := rfl

/-- Coordinatewise `Complex.I`-action of `PaperLib.AlmostComplexStructure.euclidean`. -/
@[simp, grind =]
theorem euclidean_apply (d : ℕ)
    (x : EuclideanSpace ℂ (Fin d)) :
    euclidean d x = Complex.I • x := rfl

/-- Complex Euclidean space `EuclideanSpace ℂ (Fin d)` with its standard `L²` real inner product
and constant complex structure is a flat complex space form (`c = 0`). -/
theorem isComplexSpaceForm_flat_euclideanSpace (d : ℕ) :
    PaperLib.SmoothAlmostComplexStructure.IsComplexSpaceForm (euclidean d).constSmooth 0 :=
  isComplexSpaceForm_constSmooth fun u v ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ complex_inner_I_mul (u i) (v i)

end ConcreteSpaceForms

end PaperLib.AlmostComplexStructure

namespace PaperLib.SmoothAlmostComplexStructure

section ConcreteSpaceFormsComplexLineAndProjective

/-- The complex line `ℂ` with its standard Euclidean metric and canonical complex structure
`ofComplexManifold ℂ ℂ` is a flat complex space form (`c = 0`). -/
theorem isComplexSpaceForm_flat_complex :
    IsComplexSpaceForm (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) 0 := by
  let J₀ : AlmostComplexStructure ℂ :=
    { toLinearMap := { toFun := (Complex.I * ·), map_add' := mul_add Complex.I
                       map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring }
      square_neg := by ext z; simp [← mul_assoc] }
  have hJ_eq : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ = J₀.constSmooth := by
    ext z v; apply (NormedSpace.fromTangentSpace z).injective
    rw [TauCeti.SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold,
      J₀.fromTangentSpace_constSmooth_apply]; rfl
  rw [hJ_eq]
  exact PaperLib.AlmostComplexStructure.isComplexSpaceForm_constSmooth (J₀ := J₀)
    PaperLib.AlmostComplexStructure.complex_inner_I_mul

/-- Complex projective space `ℙ ℂ (Fin (d + 1) → ℂ)` with the Fubini–Study Kähler metric and
canonical complex structure is a complex space form of holomorphic sectional curvature `c = 2`. -/
theorem isComplexSpaceForm_fubiniStudy (d : ℕ) :
    IsComplexSpaceForm
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) (ℙ ℂ (Fin (d + 1) → ℂ)))
      2 :=
  isComplexSpaceForm_iff_inner_curvatureTensor.mpr
    ⟨isKahlerStructure_fubiniStudy d, inner_curvatureTensor_fubiniStudy_J (d := d)⟩

end ConcreteSpaceFormsComplexLineAndProjective

end PaperLib.SmoothAlmostComplexStructure

end
