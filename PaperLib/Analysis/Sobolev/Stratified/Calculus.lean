module

public import PaperLib.Geometry.SubRiemannian.CarnotGroup

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Horizontal Differential Calculus and Haar Integration by Parts on Carnot Groups

This module develops left-invariant horizontal differential calculus and Haar integration by parts
on arbitrary stratified Carnot groups (`CarnotGroup`), together with Euclidean and Heisenberg
model realizations.

## Main declarations

- `PaperLib.CarnotGroup.horBasisVec`, `PaperLib.CarnotGroup.horFlow`,
  `PaperLib.CarnotGroup.horDeriv`, `PaperLib.CarnotGroup.horGrad`, `PaperLib.CarnotGroup.horDiv`,
  `PaperLib.CarnotGroup.subLaplacian`, `PaperLib.CarnotGroup.pSubLaplacian`: horizontal basis,
  right-translation flows, directional derivatives, gradient, divergence, and `(p-)subLaplacian`.
- `PaperLib.CarnotGroup.IsC1OnCoords`, `PaperLib.CarnotGroup.IsC1CompactSupport`,
  `PaperLib.CarnotGroup.IsSmoothCompactSupport`,
  `PaperLib.CarnotGroup.continuous_horDeriv_of_contDiff_one`,
  `PaperLib.CarnotGroup.hasCompactSupport_horDeriv`,
  `PaperLib.CarnotGroup.exists_isSmoothCompactSupport_univ_pos_integral`,
  `PaperLib.CarnotGroup.contDiff_piOne_coords`, `PaperLib.CarnotGroup.haarMeasure_piOne_eq_zero`:
  coordinate regularity predicates, compact-support preservation, smooth bump existence,
  coordinate smoothness of `piOne`, and Haar nullity of `{piOne = 0}`.
- `PaperLib.CarnotGroup.differentiableAt_horFlow_zero`,
  `PaperLib.CarnotGroup.hasDerivAt_horFlow_zero`, `PaperLib.CarnotGroup.hasDerivAt_horFlow`,
  `PaperLib.CarnotGroup.horDeriv_mul_left`, `PaperLib.CarnotGroup.horGrad_mul_left`,
  `PaperLib.CarnotGroup.horDiv_mul_left`, `PaperLib.CarnotGroup.subLaplacian_mul_left`,
  `PaperLib.CarnotGroup.pSubLaplacian_mul_left`, `PaperLib.CarnotGroup.horDeriv_comp_dilation`,
  `PaperLib.CarnotGroup.horGrad_comp_dilation`, `PaperLib.CarnotGroup.hasDerivAt_abs_rpow`,
  `PaperLib.CarnotGroup.contDiff_one_abs_rpow`, `PaperLib.CarnotGroup.horDeriv_comp_piOne`,
  `PaperLib.CarnotGroup.horGrad_norm_piOne`, `PaperLib.CarnotGroup.horGrad_norm_piOne_rpow`,
  `PaperLib.CarnotGroup.horDiv_piOne_div_norm_rpow`: calculus rules, left-invariance, dilation
  homogeneity, first-stratum chain rules, and the Ruzhansky–Suragan horizontal divergence
  identity.
- `PaperLib.CarnotGroup.integral_horDeriv_eq_zero`,
  `PaperLib.CarnotGroup.integral_horDiv_eq_zero`,
  `PaperLib.CarnotGroup.setIntegral_mul_horDeriv_eq_neg`,
  `PaperLib.CarnotGroup.setIntegral_mul_horDiv_eq_neg`,
  `PaperLib.CarnotGroup.setIntegral_mul_pSubLaplacian_eq_neg`,
  `PaperLib.CarnotGroup.setIntegral_mul_subLaplacian_eq_neg`: skew-adjointness and Green's
  identities.
- `PaperLib.CarnotGroup.horDeriv_multiplicativeEuclideanSpace`,
  `PaperLib.CarnotGroup.horDim_eq_dim_multiplicativeEuclideanSpace`,
  `PaperLib.CarnotGroup.horDeriv_zero_heisenbergGroupNOne`,
  `PaperLib.CarnotGroup.horDeriv_one_heisenbergGroupNOne`,
  `PaperLib.CarnotGroup.subLaplacian_heisenbergGroupNOne`,
  `PaperLib.CarnotGroup.horDim_heisenbergGroupNOne`,
  `PaperLib.CarnotGroup.dim_heisenbergGroupNOne`: concrete Euclidean and Heisenberg realizations.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

/-! ### 1. Horizontal Flow, Differential Operators, and Coordinate Regularity -/

section HorizontalOperators

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- The `k`-th standard orthonormal basis vector of `EuclideanSpace ℝ (Fin (horDim G))`. -/
noncomputable def horBasisVec (k : Fin (horDim G)) : EuclideanSpace ℝ (Fin (horDim G)) :=
  EuclideanSpace.single k 1

/-- Definitional unfolding of `PaperLib.CarnotGroup.horBasisVec`. -/
theorem horBasisVec_def (k : Fin (horDim G)) :
    horBasisVec (G := G) k = EuclideanSpace.single k 1 := by rfl

@[simp, grind =]
theorem norm_horBasisVec (k : Fin (horDim G)) : ‖horBasisVec (G := G) k‖ = 1 := by
  rw [horBasisVec_def, PiLp.norm_single, Real.norm_eq_abs, abs_one]

/-- The `k`-th horizontal right-translation flow `Ψ_{k,τ}(x) = x * horizontalEmbed (τ • e_k)`. -/
noncomputable def horFlow (k : Fin (horDim G)) (τ : ℝ) (x : G) : G :=
  x * horizontalEmbed (τ • EuclideanSpace.single k 1)

/-- Definitional unfolding of `PaperLib.CarnotGroup.horFlow`. -/
theorem horFlow_def (k : Fin (horDim G)) (τ : ℝ) (x : G) :
    horFlow k τ x = x * horizontalEmbed (τ • EuclideanSpace.single k 1) := by rfl

@[simp, grind =]
theorem horFlow_zero (k : Fin (horDim G)) (x : G) : horFlow k 0 x = x := by
  rw [horFlow_def, zero_smul, horizontalEmbed_zero, mul_one]

/-- One-parameter flow law `horFlow k τ₁ (horFlow k τ₂ x) = horFlow k (τ₁ + τ₂) x`. -/
theorem horFlow_horFlow (k : Fin (horDim G)) (τ₁ τ₂ : ℝ) (x : G) :
    horFlow k τ₁ (horFlow k τ₂ x) = horFlow k (τ₁ + τ₂) x := by
  rw [horFlow_def, horFlow_def, horFlow_def, mul_assoc, ← horizontalEmbed_add_smul, add_comm]

@[simp, grind =]
theorem horFlow_neg_cancel_left (k : Fin (horDim G)) (τ : ℝ) (x : G) :
    horFlow k (-τ) (horFlow k τ x) = x := by
  rw [horFlow_horFlow, neg_add_cancel, horFlow_zero]

@[simp, grind =]
theorem horFlow_neg_cancel_right (k : Fin (horDim G)) (τ : ℝ) (x : G) :
    horFlow k τ (horFlow k (-τ) x) = x := by
  rw [horFlow_horFlow, add_neg_cancel, horFlow_zero]

@[simp, grind =]
theorem piOne_horFlow (k : Fin (horDim G)) (τ : ℝ) (x : G) :
    piOne (horFlow k τ x) = piOne x + τ • EuclideanSpace.single k 1 := by
  rw [horFlow_def, piOne_mul, piOne_horizontalEmbed]

/-- Left-translation equivariance of `horFlow`. -/
theorem horFlow_mul_left (k : Fin (horDim G)) (τ : ℝ) (g x : G) :
    horFlow k τ (g * x) = g * horFlow k τ x := by
  rw [horFlow_def, horFlow_def, mul_assoc]

/-- Isometric displacement `dist x (horFlow k τ x) = |τ|` along horizontal flow lines. -/
theorem dist_horFlow_self (k : Fin (horDim G)) (τ : ℝ) (x : G) :
    dist x (horFlow k τ x) = |τ| := by
  rw [horFlow_def, dist_eq_homNorm, inv_mul_cancel_left, homNorm_horizontalEmbed, norm_smul,
    PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]

/-- Intertwining of `horFlow` with nonnegative Carnot dilations. -/
theorem horFlow_dilation {r : ℝ} (hr : 0 ≤ r) (k : Fin (horDim G)) (τ : ℝ) (x : G) :
    HomogeneousGroup.dilation r (horFlow k τ x) =
      horFlow k (r * τ) (HomogeneousGroup.dilation r x) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [horFlow_def, horFlow_def, HomogeneousGroup.dilation_mul hr_pos,
      ← horizontalEmbed_smul hr_pos.le, smul_smul]

/-- Continuity of the horizontal flow map `x ↦ horFlow k τ x`. -/
theorem continuous_horFlow (k : Fin (horDim G)) (τ : ℝ) : Continuous (horFlow k τ : G → G) :=
  continuous_mul_const _

/-- Joint continuity of `(τ, x) ↦ horFlow k τ x`. -/
theorem continuous_uncurry_horFlow (k : Fin (horDim G)) :
    Continuous (fun p : ℝ × G ↦ horFlow k p.1 p.2) :=
  continuous_snd.mul (continuous_horizontalEmbed.comp (continuous_fst.smul continuous_const))

/-- Joint smoothness of `(τ, u) ↦ coords (horFlow k τ (coords.symm u))` in global coordinates. -/
theorem contDiff_coords_horFlow (k : Fin (horDim G)) :
    ContDiff ℝ ⊤ (fun p : ℝ × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
      HomogeneousGroup.coords (horFlow k p.1 ((HomogeneousGroup.coords (G := G)).symm p.2))) := by
  let fMul := fun q : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
    HomogeneousGroup.coords
      ((HomogeneousGroup.coords (G := G)).symm q.1 * (HomogeneousGroup.coords (G := G)).symm q.2)
  rw [show (fun p : ℝ × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
      HomogeneousGroup.coords (horFlow k p.1 ((HomogeneousGroup.coords (G := G)).symm p.2))) =
      fun p ↦ fMul (p.2, (HomogeneousGroup.coords ∘ horizontalEmbed)
        (p.1 • EuclideanSpace.single k (1 : ℝ))) by ext p i; simp [fMul, horFlow_def]]
  exact SmoothHomogeneousGroup.contDiff_mul_coords.comp
    (contDiff_snd.prodMk (contDiff_coords_horizontalEmbed.comp (contDiff_fst.smul contDiff_const)))

/-- `horFlow k τ` preserves the bi-invariant Haar measure `HomogeneousGroup.haarMeasure G`. -/
theorem measurePreserving_horFlow (k : Fin (horDim G)) (τ : ℝ) :
    MeasurePreserving (horFlow k τ) (HomogeneousGroup.haarMeasure G)
      (HomogeneousGroup.haarMeasure G) :=
  ⟨(continuous_horFlow k τ).measurable,
    Measure.IsMulRightInvariant.map_mul_right_eq_self
      (horizontalEmbed (τ • EuclideanSpace.single k 1))⟩

/-- The `k`-th left-invariant horizontal directional derivative
`(X_k f)(x) = deriv (fun τ ↦ f (horFlow k τ x)) 0`. -/
noncomputable def horDeriv (k : Fin (horDim G)) (f : G → ℝ) (x : G) : ℝ :=
  deriv (fun τ : ℝ ↦ f (horFlow k τ x)) 0

/-- Definitional unfolding of `PaperLib.CarnotGroup.horDeriv`. -/
theorem horDeriv_def (k : Fin (horDim G)) (f : G → ℝ) (x : G) :
    horDeriv k f x = deriv (fun τ : ℝ ↦ f (horFlow k τ x)) 0 := by rfl

/-- The horizontal gradient `∇_H f(x)` valued in `EuclideanSpace ℝ (Fin (horDim G))`. -/
noncomputable def horGrad (f : G → ℝ) (x : G) : EuclideanSpace ℝ (Fin (horDim G)) :=
  WithLp.toLp 2 (fun k ↦ horDeriv k f x)

/-- Definitional unfolding of `PaperLib.CarnotGroup.horGrad`. -/
theorem horGrad_def (f : G → ℝ) (x : G) :
    horGrad f x = WithLp.toLp 2 (fun k ↦ horDeriv k f x) := by rfl

@[simp, grind =]
theorem horGrad_apply (f : G → ℝ) (x : G) (k : Fin (horDim G)) :
    horGrad f x k = horDeriv k f x := by rfl

@[simp, grind =]
theorem norm_horGrad_sq (f : G → ℝ) (x : G) :
    ‖horGrad f x‖ ^ 2 = ∑ k : Fin (horDim G), (horDeriv k f x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Pointwise bound `|horDeriv k f x| ≤ ‖horGrad f x‖` for each horizontal direction `k`. -/
theorem abs_horDeriv_le_norm_horGrad (k : Fin (horDim G)) (f : G → ℝ) (x : G) :
    |horDeriv k f x| ≤ ‖horGrad f x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, norm_horGrad_sq]
  exact Finset.single_le_sum (f := fun j ↦ (horDeriv j f x) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

@[simp, grind =]
theorem inner_horGrad (f h : G → ℝ) (x : G) :
    inner ℝ (horGrad f x) (horGrad h x) =
      ∑ k : Fin (horDim G), horDeriv k f x * horDeriv k h x := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Euclidean inner product of a horizontal vector `v` with `horGrad f x`. -/
theorem inner_horGrad_right (v : EuclideanSpace ℝ (Fin (horDim G))) (f : G → ℝ) (x : G) :
    inner ℝ v (horGrad f x) = ∑ k : Fin (horDim G), v k * horDeriv k f x := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- The horizontal divergence `div_H V(x) = ∑ k, X_k (V_k)(x)` of a horizontal vector field. -/
noncomputable def horDiv (V : G → EuclideanSpace ℝ (Fin (horDim G))) (x : G) : ℝ :=
  ∑ k : Fin (horDim G), horDeriv k (fun y ↦ V y k) x

/-- Definitional unfolding of `PaperLib.CarnotGroup.horDiv`. -/
theorem horDiv_def (V : G → EuclideanSpace ℝ (Fin (horDim G))) (x : G) :
    horDiv V x = ∑ k : Fin (horDim G), horDeriv k (fun y ↦ V y k) x := by rfl

/-- The canonical sub-Laplacian `𝓛 f(x) = ∑ k, X_k (X_k f)(x)` on `G`. -/
noncomputable def subLaplacian (f : G → ℝ) (x : G) : ℝ :=
  ∑ k : Fin (horDim G), horDeriv k (horDeriv k f) x

/-- Definitional unfolding of `PaperLib.CarnotGroup.subLaplacian`. -/
theorem subLaplacian_def (f : G → ℝ) (x : G) :
    subLaplacian f x = ∑ k : Fin (horDim G), horDeriv k (horDeriv k f) x := by rfl

@[simp, grind =]
theorem horDiv_horGrad (f : G → ℝ) (x : G) : horDiv (horGrad f) x = subLaplacian f x := by rfl

/-- The `p`-sub-Laplacian `𝓛_p f(x) = div_H (‖∇_H f‖ ^ (p - 2) • ∇_H f)(x)` on `G`. -/
noncomputable def pSubLaplacian (p : ℝ) (f : G → ℝ) (x : G) : ℝ :=
  horDiv (fun y ↦ ‖horGrad f y‖ ^ (p - 2) • horGrad f y) x

/-- Definitional unfolding of `PaperLib.CarnotGroup.pSubLaplacian`. -/
theorem pSubLaplacian_def (p : ℝ) (f : G → ℝ) (x : G) :
    pSubLaplacian p f x = horDiv (fun y ↦ ‖horGrad f y‖ ^ (p - 2) • horGrad f y) x := by rfl

@[simp, grind =]
theorem pSubLaplacian_two (f : G → ℝ) (x : G) : pSubLaplacian 2 f x = subLaplacian f x := by
  rw [pSubLaplacian_def, show (fun y ↦ ‖horGrad f y‖ ^ ((2 : ℝ) - 2) • horGrad f y) = horGrad f by
    ext y k; simp, horDiv_horGrad]

/-- `f : G → ℝ` is `C^1` in global coordinates on `D ⊆ G`. -/
def IsC1OnCoords (D : Set G) (f : G → ℝ) : Prop :=
  ContDiffOn ℝ 1 (f ∘ (HomogeneousGroup.coords (G := G)).symm)
    ((HomogeneousGroup.coords (G := G)) '' D)

/-- Definitional unfolding of `PaperLib.CarnotGroup.IsC1OnCoords`. -/
theorem isC1OnCoords_def (D : Set G) (f : G → ℝ) :
    IsC1OnCoords D f = ContDiffOn ℝ 1 (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      ((HomogeneousGroup.coords (G := G)) '' D) := by rfl

@[simp, grind =]
theorem isC1OnCoords_iff {D : Set G} {f : G → ℝ} :
    IsC1OnCoords D f ↔ ContDiffOn ℝ 1 (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      ((HomogeneousGroup.coords (G := G)) '' D) := by rfl

/-- `φ : G → ℝ` is globally `C^1` in coordinates with compact topological support inside `D`. -/
def IsC1CompactSupport (D : Set G) (φ : G → ℝ) : Prop :=
  ContDiff ℝ 1 (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
    HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- Definitional unfolding of `PaperLib.CarnotGroup.IsC1CompactSupport`. -/
theorem isC1CompactSupport_def (D : Set G) (φ : G → ℝ) :
    IsC1CompactSupport D φ = (ContDiff ℝ 1 (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ D) := by rfl

@[grind =]
theorem isC1CompactSupport_iff {D : Set G} {φ : G → ℝ} :
    IsC1CompactSupport D φ ↔ ContDiff ℝ 1 (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ D := by rfl

/-- `φ : G → ℝ` is `C^∞` in coordinates with compact topological support inside `D`. -/
def IsSmoothCompactSupport (D : Set G) (φ : G → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
    HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- Definitional unfolding of `PaperLib.CarnotGroup.IsSmoothCompactSupport`. -/
theorem isSmoothCompactSupport_def (D : Set G) (φ : G → ℝ) :
    IsSmoothCompactSupport D φ =
      (ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
        HasCompactSupport φ ∧ tsupport φ ⊆ D) := by rfl

@[grind =]
theorem isSmoothCompactSupport_iff {D : Set G} {φ : G → ℝ} :
    IsSmoothCompactSupport D φ ↔
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
        HasCompactSupport φ ∧ tsupport φ ⊆ D := by rfl

/-- Every `IsSmoothCompactSupport D φ` function belongs to `IsC1CompactSupport D φ`. -/
theorem IsSmoothCompactSupport.isC1CompactSupport {D : Set G} {φ : G → ℝ}
    (hφ : IsSmoothCompactSupport D φ) : IsC1CompactSupport D φ :=
  ⟨hφ.1.of_le (by simp), hφ.2.1, hφ.2.2⟩

/-- Continuity of `φ` from `IsC1CompactSupport D φ`. -/
theorem IsC1CompactSupport.continuous {D : Set G} {φ : G → ℝ}
    (hφ : IsC1CompactSupport D φ) : Continuous φ := by
  rw [show φ = (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∘ HomogeneousGroup.coords by
    ext x; simp]
  exact hφ.1.continuous.comp HomogeneousGroup.coords.continuous

/-- Continuity of `φ` from `IsSmoothCompactSupport D φ`. -/
theorem IsSmoothCompactSupport.continuous {D : Set G} {φ : G → ℝ}
    (hφ : IsSmoothCompactSupport D φ) : Continuous φ :=
  hφ.isC1CompactSupport.continuous

/-- Every `IsC1CompactSupport D φ` function vanishes outside `D`. -/
theorem IsC1CompactSupport.eq_zero_of_notMem {D : Set G} {φ : G → ℝ}
    (hφ : IsC1CompactSupport D φ) {x : G} (hx : x ∉ D) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφ.2.2 hmem)

/-- Continuity on `D` from `IsC1OnCoords D f`. -/
theorem IsC1OnCoords.continuousOn {D : Set G} {f : G → ℝ} (hf : IsC1OnCoords D f) :
    ContinuousOn f D := by
  rw [show f = (f ∘ (HomogeneousGroup.coords (G := G)).symm) ∘ HomogeneousGroup.coords by
    ext x; simp]
  exact (ContDiffOn.continuousOn hf).comp HomogeneousGroup.coords.continuous.continuousOn
    (mapsTo_image HomogeneousGroup.coords D)

/-- Coordinate differentiability at points of an open set `D` under `IsC1OnCoords D f`. -/
theorem IsC1OnCoords.differentiableAt_coords {D : Set G} (hD : IsOpen D) {f : G → ℝ}
    (hf : IsC1OnCoords D f) {x : G} (hx : x ∈ D) :
    DifferentiableAt ℝ (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      (HomogeneousGroup.coords x) :=
  (hf.contDiffAt ((HomogeneousGroup.coords.isOpenMap D hD).mem_nhds
    (mem_image_of_mem HomogeneousGroup.coords hx))).differentiableAt one_ne_zero

/-- The zero function satisfies `IsC1OnCoords D 0`. -/
theorem isC1OnCoords_zero (D : Set G) : IsC1OnCoords D (0 : G → ℝ) := contDiffOn_const

/-- Contravariant monotonicity of `IsC1OnCoords` in the domain `D`. -/
theorem IsC1OnCoords.mono {D₁ D₂ : Set G} (hsub : D₁ ⊆ D₂) {f : G → ℝ}
    (hf : IsC1OnCoords D₂ f) : IsC1OnCoords D₁ f := ContDiffOn.mono hf (image_mono hsub)

/-- Closure of `IsC1OnCoords D` under addition. -/
theorem IsC1OnCoords.add {D : Set G} {f h : G → ℝ} (hf : IsC1OnCoords D f)
    (hh : IsC1OnCoords D h) : IsC1OnCoords D (fun x ↦ f x + h x) := ContDiffOn.add hf hh

/-- Closure of `IsC1OnCoords D` under scalar multiplication. -/
theorem IsC1OnCoords.smul {D : Set G} (c : ℝ) {f : G → ℝ} (hf : IsC1OnCoords D f) :
    IsC1OnCoords D (fun x ↦ c * f x) := contDiffOn_const.mul hf

/-- Closure of `IsC1OnCoords D` under negation. -/
theorem IsC1OnCoords.neg {D : Set G} {f : G → ℝ} (hf : IsC1OnCoords D f) :
    IsC1OnCoords D (fun x ↦ -f x) := ContDiffOn.neg hf

/-- Closure of `IsC1OnCoords D` under pointwise multiplication. -/
theorem IsC1OnCoords.mul {D : Set G} {f h : G → ℝ} (hf : IsC1OnCoords D f)
    (hh : IsC1OnCoords D h) : IsC1OnCoords D (fun x ↦ f x * h x) := ContDiffOn.mul hf hh

/-- The zero function satisfies `IsC1CompactSupport D 0`. -/
theorem isC1CompactSupport_zero (D : Set G) : IsC1CompactSupport D (0 : G → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

/-- Covariant monotonicity of `IsC1CompactSupport` in the ambient set `D`. -/
theorem IsC1CompactSupport.mono {D₁ D₂ : Set G} (hsub : D₁ ⊆ D₂) {φ : G → ℝ}
    (hφ : IsC1CompactSupport D₁ φ) : IsC1CompactSupport D₂ φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩

/-- Closure of `IsC1CompactSupport D` under addition. -/
theorem IsC1CompactSupport.add {D : Set G} {φ ψ : G → ℝ} (hφ : IsC1CompactSupport D φ)
    (hψ : IsC1CompactSupport D ψ) : IsC1CompactSupport D (fun x ↦ φ x + ψ x) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

/-- Closure of `IsC1CompactSupport D` under scalar multiplication. -/
theorem IsC1CompactSupport.smul {D : Set G} (c : ℝ) {φ : G → ℝ} (hφ : IsC1CompactSupport D φ) :
    IsC1CompactSupport D (fun x ↦ c * φ x) :=
  ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩

/-- Closure of `IsC1CompactSupport D` under negation. -/
theorem IsC1CompactSupport.neg {D : Set G} {φ : G → ℝ} (hφ : IsC1CompactSupport D φ) :
    IsC1CompactSupport D (fun x ↦ -φ x) :=
  ⟨hφ.1.neg, hφ.2.1.neg, (tsupport_neg φ).subset.trans hφ.2.2⟩

/-- Closure of `IsC1CompactSupport D` under pointwise multiplication. -/
theorem IsC1CompactSupport.mul {D : Set G} {φ ψ : G → ℝ} (hφ : IsC1CompactSupport D φ)
    (hψ : IsC1CompactSupport D ψ) : IsC1CompactSupport D (fun x ↦ φ x * ψ x) :=
  ⟨hφ.1.mul hψ.1, hφ.2.1.mul_right, tsupport_mul_subset_left.trans hφ.2.2⟩

/-- Product of an `IsC1OnCoords D u` function on an open set `D` with an `IsC1CompactSupport D φ`
test function belongs to `IsC1CompactSupport D`. -/
theorem IsC1OnCoords.mul_isC1CompactSupport {D : Set G} (hD : IsOpen D) {u φ : G → ℝ}
    (hu : IsC1OnCoords D u) (hφ : IsC1CompactSupport D φ) :
    IsC1CompactSupport D (fun x ↦ u x * φ x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun w ↦ ?_, hφ.2.1.mul_left,
    tsupport_mul_subset_right.trans hφ.2.2⟩
  by_cases hw : (HomogeneousGroup.coords (G := G)).symm w ∈ tsupport φ
  · exact (hu.contDiffAt ((HomogeneousGroup.coords.isOpenMap D hD).mem_nhds
      ⟨_, hφ.2.2 hw, by simp⟩)).mul hφ.1.contDiffAt
  · have hopen : IsOpen ((HomogeneousGroup.coords (G := G)).symm ⁻¹' (tsupport φ)ᶜ) :=
      (isClosed_tsupport φ).isOpen_compl.preimage HomogeneousGroup.coords.symm.continuous
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hw, fun v hv ↦ by
        simp [Function.comp_apply, image_eq_zero_of_notMem_tsupport hv]⟩)

/-- The zero function satisfies `IsSmoothCompactSupport D 0`. -/
theorem isSmoothCompactSupport_zero (D : Set G) : IsSmoothCompactSupport D (0 : G → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

/-- Covariant monotonicity of `IsSmoothCompactSupport` in the ambient set `D`. -/
theorem IsSmoothCompactSupport.mono {D₁ D₂ : Set G} (hsub : D₁ ⊆ D₂) {φ : G → ℝ}
    (hφ : IsSmoothCompactSupport D₁ φ) : IsSmoothCompactSupport D₂ φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩

/-- Closure of `IsSmoothCompactSupport D` under addition. -/
theorem IsSmoothCompactSupport.add {D : Set G} {φ ψ : G → ℝ} (hφ : IsSmoothCompactSupport D φ)
    (hψ : IsSmoothCompactSupport D ψ) : IsSmoothCompactSupport D (fun x ↦ φ x + ψ x) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

/-- Closure of `IsSmoothCompactSupport D` under scalar multiplication. -/
theorem IsSmoothCompactSupport.smul {D : Set G} (c : ℝ) {φ : G → ℝ}
    (hφ : IsSmoothCompactSupport D φ) : IsSmoothCompactSupport D (fun x ↦ c * φ x) :=
  ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩

/-- Closure of `IsSmoothCompactSupport D` under negation. -/
theorem IsSmoothCompactSupport.neg {D : Set G} {φ : G → ℝ} (hφ : IsSmoothCompactSupport D φ) :
    IsSmoothCompactSupport D (fun x ↦ -φ x) :=
  ⟨hφ.1.neg, hφ.2.1.neg, (tsupport_neg φ).subset.trans hφ.2.2⟩

/-- Closure of `IsSmoothCompactSupport D` under pointwise multiplication. -/
theorem IsSmoothCompactSupport.mul {D : Set G} {φ ψ : G → ℝ} (hφ : IsSmoothCompactSupport D φ)
    (hψ : IsSmoothCompactSupport D ψ) : IsSmoothCompactSupport D (fun x ↦ φ x * ψ x) :=
  ⟨hφ.1.mul hψ.1, hφ.2.1.mul_right, tsupport_mul_subset_left.trans hφ.2.2⟩

/-- For every `φ : G → ℝ`, `horDeriv k φ` vanishes outside `tsupport φ`. -/
theorem horDeriv_eq_zero_of_notMem_tsupport (k : Fin (horDim G)) {φ : G → ℝ} {x : G}
    (hx : x ∉ tsupport φ) : horDeriv k φ x = 0 := by
  have hcont : Continuous (fun τ : ℝ ↦ horFlow k τ x) :=
    (continuous_uncurry_horFlow k).comp (continuous_id.prodMk continuous_const)
  have hev : (fun τ : ℝ ↦ φ (horFlow k τ x)) =ᶠ[𝓝 0] (0 : ℝ → ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, ((isClosed_tsupport φ).isOpen_compl.preimage
      hcont).mem_nhds (by simpa [horFlow_zero] using hx),
      fun _ hτ ↦ image_eq_zero_of_notMem_tsupport hτ⟩
  rw [horDeriv_def, hev.deriv_eq]; simp

/-- Support monotonicity `tsupport (horDeriv k φ) ⊆ tsupport φ` for any `φ : G → ℝ`. -/
theorem tsupport_horDeriv_subset (k : Fin (horDim G)) (φ : G → ℝ) :
    tsupport (horDeriv k φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)
  by_contra hnot
  exact hx (horDeriv_eq_zero_of_notMem_tsupport k hnot)

private lemma hasDerivAt_fst_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : ℝ × E → F} {u : E}
    (hΦ : DifferentiableAt ℝ Φ (0, u)) :
    HasDerivAt (fun τ : ℝ ↦ Φ (τ, u)) (fderiv ℝ Φ (0, u) (1, 0)) 0 :=
  hΦ.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))

/-- If `φ ∘ coords.symm` is `C^1`, then `horDeriv k φ : G → ℝ` is continuous. -/
theorem continuous_horDeriv_of_contDiff_one (k : Fin (horDim G)) {φ : G → ℝ}
    (hφ : ContDiff ℝ 1 (φ ∘ (HomogeneousGroup.coords (G := G)).symm)) :
    Continuous (horDeriv k φ) := by
  let F : ℝ × (Fin (HomogeneousGroup.dim G) → ℝ) → ℝ :=
    (φ ∘ (HomogeneousGroup.coords (G := G)).symm) ∘
      fun p ↦ HomogeneousGroup.coords (horFlow k p.1 ((HomogeneousGroup.coords (G := G)).symm p.2))
  have hF : ContDiff ℝ 1 F := hφ.comp ((contDiff_coords_horFlow k).of_le le_top)
  rw [show horDeriv k φ = fun x : G ↦ fderiv ℝ F (0, HomogeneousGroup.coords x) (1, 0) by
    ext x
    rw [horDeriv_def, show (fun τ : ℝ ↦ φ (horFlow k τ x)) =
      fun τ : ℝ ↦ F (τ, HomogeneousGroup.coords x) by ext τ; simp [F],
      (hasDerivAt_fst_zero (hF.differentiable one_ne_zero _)).deriv]]
  exact ((hF.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk HomogeneousGroup.coords.continuous)).clm_apply continuous_const

/-- If `IsC1CompactSupport D φ`, then `horDeriv k φ` is continuous with compact support contained
in `tsupport φ`. -/
theorem hasCompactSupport_horDeriv (k : Fin (horDim G)) {D : Set G} {φ : G → ℝ}
    (hφ : IsC1CompactSupport D φ) :
    Continuous (horDeriv k φ) ∧ HasCompactSupport (horDeriv k φ) ∧
      tsupport (horDeriv k φ) ⊆ tsupport φ :=
  ⟨continuous_horDeriv_of_contDiff_one k hφ.1,
    HasCompactSupport.of_support_subset_isCompact hφ.2.1
      ((subset_tsupport (horDeriv k φ)).trans (tsupport_horDeriv_subset k φ)),
    tsupport_horDeriv_subset k φ⟩

end HorizontalOperators

/-! ### 2. Calculus Rules, Invariance, Homogeneity, and First-Stratum Chain Rule -/

section RealPowerHelpers

/-- Real-line derivative of `t ↦ |t| ^ p` for `1 < p`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |s| ^ (p - 2) * s) s :=
  _root_.hasDerivAt_abs_rpow s hp

/-- Global `C^1` regularity of `t ↦ |t| ^ p` on `ℝ` for `1 < p`. -/
theorem contDiff_one_abs_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) := by
  simpa only [Real.norm_eq_abs] using contDiff_norm_rpow (E := ℝ) hp

end RealPowerHelpers

section CalculusAndInvariance

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private lemma differentiableAt_coords_horFlow_zero (k : Fin (horDim G)) (x : G) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x)) 0 := by
  have hcd : ContDiff ℝ ⊤ (fun τ : ℝ ↦ HomogeneousGroup.coords
      (horFlow k τ ((HomogeneousGroup.coords (G := G)).symm (HomogeneousGroup.coords x)))) :=
    (contDiff_coords_horFlow k).comp (contDiff_id.prodMk contDiff_const)
  simpa only [Homeomorph.symm_apply_apply] using hcd.differentiable (by simp) 0

/-- Coordinate differentiability at `coords x` implies ray differentiability along `horFlow k` at
`τ = 0`. -/
theorem differentiableAt_horFlow_zero (k : Fin (horDim G)) {f : G → ℝ} {x : G}
    (hf : DifferentiableAt ℝ (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      (HomogeneousGroup.coords x)) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0 := by
  rw [show (fun τ : ℝ ↦ f (horFlow k τ x)) = (f ∘ (HomogeneousGroup.coords (G := G)).symm) ∘
      fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x) by ext τ; simp]
  exact DifferentiableAt.comp 0 (by simpa [horFlow_zero] using hf)
    (differentiableAt_coords_horFlow_zero k x)

/-- Coordinate differentiability at `coords x` yields `HasDerivAt` of `τ ↦ f (horFlow k τ x)` at
`0` with derivative `horDeriv k f x`. -/
theorem hasDerivAt_horFlow_zero (k : Fin (horDim G)) {f : G → ℝ} {x : G}
    (hf : DifferentiableAt ℝ (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      (HomogeneousGroup.coords x)) :
    HasDerivAt (fun τ : ℝ ↦ f (horFlow k τ x)) (horDeriv k f x) 0 :=
  (differentiableAt_horFlow_zero k hf).hasDerivAt

/-- Derivative of `s ↦ f (horFlow k s x)` at an arbitrary parameter `τ : ℝ`. -/
theorem hasDerivAt_horFlow (k : Fin (horDim G)) {f : G → ℝ} {x : G} {τ : ℝ}
    (hf : DifferentiableAt ℝ (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      (HomogeneousGroup.coords (horFlow k τ x))) :
    HasDerivAt (fun s : ℝ ↦ f (horFlow k s x)) (horDeriv k f (horFlow k τ x)) τ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ id s - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
  have h0 : HasDerivAt (fun h : ℝ ↦ f (horFlow k h (horFlow k τ x)))
      (horDeriv k f (horFlow k τ x)) ((fun s : ℝ ↦ id s - τ) τ) := by
    dsimp only [id]; rw [sub_self]; exact hasDerivAt_horFlow_zero k hf
  have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ id s - τ) τ h0 hsub
  have heq : (fun s : ℝ ↦ f (horFlow k (s - τ) (horFlow k τ x))) =
      fun s : ℝ ↦ f (horFlow k s x) := by ext s; rw [horFlow_horFlow, sub_add_cancel]
  simpa [Function.comp_def, heq, mul_one] using hcomp

/-- Coordinate chain-rule representation of `horDeriv k f x`. -/
theorem horDeriv_eq_fderiv_coords (k : Fin (horDim G)) {f : G → ℝ} {x : G}
    (hf : DifferentiableAt ℝ (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      (HomogeneousGroup.coords x)) :
    horDeriv k f x =
      fderiv ℝ (f ∘ (HomogeneousGroup.coords (G := G)).symm) (HomogeneousGroup.coords x)
        (deriv (fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x)) 0) := by
  have hflow : HasDerivAt (fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x))
      (deriv (fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x)) 0) 0 :=
    DifferentiableAt.hasDerivAt (differentiableAt_coords_horFlow_zero k x)
  have hf0 : HasFDerivAt (f ∘ (HomogeneousGroup.coords (G := G)).symm)
      (fderiv ℝ (f ∘ (HomogeneousGroup.coords (G := G)).symm) (HomogeneousGroup.coords x))
      (HomogeneousGroup.coords (horFlow k 0 x)) := by
    rw [horFlow_zero]; exact hf.hasFDerivAt
  simpa [horDeriv_def, Function.comp_def] using (hf0.comp_hasDerivAt 0 hflow).deriv

/-- Horizontal derivative of a constant function is `0`. -/
theorem horDeriv_const (k : Fin (horDim G)) (c : ℝ) (x : G) :
    horDeriv k (fun _ : G ↦ c) x = 0 := by rw [horDeriv_def, deriv_const]

/-- Horizontal gradient of a constant function is `0`. -/
theorem horGrad_const (c : ℝ) (x : G) : horGrad (fun _ : G ↦ c) x = 0 := by
  ext k; simp [horDeriv_const]

/-- Linearity of `horDeriv` under scalar multiplication. -/
theorem horDeriv_smul (k : Fin (horDim G)) (c : ℝ) (f : G → ℝ) (x : G) :
    horDeriv k (fun y ↦ c * f y) x = c * horDeriv k f x := by
  rw [horDeriv_def, horDeriv_def, deriv_const_mul_field]

/-- Linearity of `horGrad` under scalar multiplication. -/
theorem horGrad_smul (c : ℝ) (f : G → ℝ) (x : G) :
    horGrad (fun y ↦ c * f y) x = c • horGrad f x := by
  ext k; exact horDeriv_smul k c f x

/-- Negation rule for `horDeriv`. -/
theorem horDeriv_neg (k : Fin (horDim G)) (f : G → ℝ) (x : G) :
    horDeriv k (fun y ↦ -f y) x = -horDeriv k f x := by
  rw [horDeriv_def, horDeriv_def]
  exact deriv.neg (f := fun τ : ℝ ↦ f (horFlow k τ x))

/-- Negation rule for `horGrad`. -/
theorem horGrad_neg (f : G → ℝ) (x : G) : horGrad (fun y ↦ -f y) x = -horGrad f x := by
  ext k; exact horDeriv_neg k f x

/-- Additivity of `horDeriv` for functions differentiable along `horFlow k` at `0`. -/
theorem horDeriv_add (k : Fin (horDim G)) {f h : G → ℝ} {x : G}
    (hf : DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0)
    (hh : DifferentiableAt ℝ (fun τ : ℝ ↦ h (horFlow k τ x)) 0) :
    horDeriv k (fun y ↦ f y + h y) x = horDeriv k f x + horDeriv k h x := by
  rw [horDeriv_def, horDeriv_def, horDeriv_def]; exact deriv_add hf hh

/-- Additivity of `horGrad` for functions differentiable along all horizontal rays at `0`. -/
theorem horGrad_add {f h : G → ℝ} {x : G}
    (hf : ∀ k : Fin (horDim G), DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0)
    (hh : ∀ k : Fin (horDim G), DifferentiableAt ℝ (fun τ : ℝ ↦ h (horFlow k τ x)) 0) :
    horGrad (fun y ↦ f y + h y) x = horGrad f x + horGrad h x := by
  ext k; exact horDeriv_add k (hf k) (hh k)

/-- Leibniz product rule for `horDeriv` along `horFlow k` at `0`. -/
theorem horDeriv_mul (k : Fin (horDim G)) {f h : G → ℝ} {x : G}
    (hf : DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0)
    (hh : DifferentiableAt ℝ (fun τ : ℝ ↦ h (horFlow k τ x)) 0) :
    horDeriv k (fun y ↦ f y * h y) x = horDeriv k f x * h x + f x * horDeriv k h x := by
  rw [horDeriv_def, horDeriv_def, horDeriv_def]
  simpa [Pi.mul_def, horFlow_zero] using deriv_mul hf hh

/-- Leibniz product rule for `horGrad`. -/
theorem horGrad_mul {f h : G → ℝ} {x : G}
    (hf : ∀ k : Fin (horDim G), DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0)
    (hh : ∀ k : Fin (horDim G), DifferentiableAt ℝ (fun τ : ℝ ↦ h (horFlow k τ x)) 0) :
    horGrad (fun y ↦ f y * h y) x = h x • horGrad f x + f x • horGrad h x := by
  ext k; simp [horDeriv_mul k (hf k) (hh k), mul_comm]

/-- Scalar chain rule for `horDeriv`: `X_k (ψ ∘ f)(x) = ψ'(f x) * (X_k f)(x)`. -/
theorem horDeriv_comp_scalar (k : Fin (horDim G)) {ψ : ℝ → ℝ} {f : G → ℝ} {d : ℝ} {x : G}
    (hψ : HasDerivAt ψ d (f x))
    (hf : DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0) :
    horDeriv k (ψ ∘ f) x = d * horDeriv k f x := by
  have hψ0 : HasDerivAt ψ d (f (horFlow k 0 x)) := by rwa [horFlow_zero]
  exact (hψ0.comp 0 hf.hasDerivAt).deriv

/-- Scalar chain rule for `horGrad`: `∇_H (ψ ∘ f)(x) = ψ'(f x) • ∇_H f(x)`. -/
theorem horGrad_comp_scalar {ψ : ℝ → ℝ} {f : G → ℝ} {d : ℝ} {x : G}
    (hψ : HasDerivAt ψ d (f x))
    (hf : ∀ k : Fin (horDim G), DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0) :
    horGrad (ψ ∘ f) x = d • horGrad f x := by
  ext k; exact horDeriv_comp_scalar k hψ (hf k)

/-- Power chain rule `∇_H (f ^ m)(x) = (m * f(x) ^ (m - 1)) • ∇_H f(x)` when `0 < f x` or when
`f ≥ 0` everywhere with `1 ≤ m`. -/
theorem horGrad_rpow {f : G → ℝ} {m : ℝ} {x : G}
    (hf : ∀ k : Fin (horDim G), DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0)
    (hm : 0 < f x ∨ (∀ y, 0 ≤ f y) ∧ 1 ≤ m) :
    horGrad (fun y ↦ f y ^ m) x = (m * f x ^ (m - 1)) • horGrad f x :=
  horGrad_comp_scalar (ψ := fun t : ℝ ↦ t ^ m)
    (Real.hasDerivAt_rpow_const (hm.imp (fun hp ↦ hp.ne') And.right)) hf

/-- Gradient chain rule for `|f| ^ p` (`1 < p`) under `horGrad`. -/
theorem horGrad_abs_rpow {p : ℝ} (hp : 1 < p) {f : G → ℝ} {x : G}
    (hf : ∀ k : Fin (horDim G), DifferentiableAt ℝ (fun τ : ℝ ↦ f (horFlow k τ x)) 0) :
    horGrad (fun y ↦ |f y| ^ p) x = (p * |f x| ^ (p - 2) * f x) • horGrad f x :=
  horGrad_comp_scalar (ψ := fun t : ℝ ↦ |t| ^ p) (hasDerivAt_abs_rpow hp (f x)) hf

/-- Closure of `IsC1CompactSupport D` under `φ ↦ |φ| ^ p` for `1 < p`. -/
theorem IsC1CompactSupport.abs_rpow {D : Set G} {p : ℝ} (hp : 1 < p) {φ : G → ℝ}
    (hφ : IsC1CompactSupport D φ) : IsC1CompactSupport D (fun x ↦ |φ x| ^ p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have htsupp : tsupport (fun x ↦ |φ x| ^ p) ⊆ tsupport φ :=
    closure_minimal (fun _ hx ↦ subset_tsupport φ fun h0 ↦
      hx (by simp [h0, Real.zero_rpow hp0])) (isClosed_tsupport φ)
  exact ⟨(contDiff_one_abs_rpow hp).comp hφ.1,
    HasCompactSupport.of_support_subset_isCompact hφ.2.1 ((subset_tsupport _).trans htsupp),
    htsupp.trans hφ.2.2⟩

/-- Left-translation invariance of `horDeriv`. -/
theorem horDeriv_mul_left (k : Fin (horDim G)) (f : G → ℝ) (g x : G) :
    horDeriv k (fun y ↦ f (g * y)) x = horDeriv k f (g * x) := by
  simp only [horDeriv_def, horFlow_mul_left]

/-- Left-translation invariance of `horGrad`. -/
theorem horGrad_mul_left (f : G → ℝ) (g x : G) :
    horGrad (fun y ↦ f (g * y)) x = horGrad f (g * x) := by
  ext k; exact horDeriv_mul_left k f g x

/-- Left-translation invariance of `horDiv`. -/
theorem horDiv_mul_left (V : G → EuclideanSpace ℝ (Fin (horDim G))) (g x : G) :
    horDiv (fun y ↦ V (g * y)) x = horDiv V (g * x) := by
  rw [horDiv_def, horDiv_def]
  exact Finset.sum_congr rfl fun k _ ↦ horDeriv_mul_left k (fun z ↦ V z k) g x

/-- Left-translation invariance of `subLaplacian`. -/
theorem subLaplacian_mul_left (f : G → ℝ) (g x : G) :
    subLaplacian (fun y ↦ f (g * y)) x = subLaplacian f (g * x) := by
  simp only [subLaplacian_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show horDeriv k (fun y ↦ f (g * y)) = fun y ↦ horDeriv k f (g * y) from
    funext fun y ↦ horDeriv_mul_left k f g y, horDeriv_mul_left]

/-- Left-translation invariance of `pSubLaplacian`. -/
theorem pSubLaplacian_mul_left (p : ℝ) (f : G → ℝ) (g x : G) :
    pSubLaplacian p (fun y ↦ f (g * y)) x = pSubLaplacian p f (g * x) := by
  let W : G → EuclideanSpace ℝ (Fin (horDim G)) :=
    fun z ↦ ‖horGrad f z‖ ^ (p - 2) • horGrad f z
  rw [pSubLaplacian_def, pSubLaplacian_def,
    show (fun y ↦ ‖horGrad (fun z ↦ f (g * z)) y‖ ^ (p - 2) • horGrad (fun z ↦ f (g * z)) y) =
      fun y ↦ W (g * y) by ext y k; simp [W, horGrad_mul_left]]
  exact horDiv_mul_left W g x

/-- Degree-one homogeneity of `horDeriv` under positive Carnot dilations (`0 < r`). -/
theorem horDeriv_comp_dilation {r : ℝ} (hr : 0 < r) (k : Fin (horDim G)) (f : G → ℝ) (x : G) :
    horDeriv k (fun y ↦ f (HomogeneousGroup.dilation r y)) x =
      r * horDeriv k f (HomogeneousGroup.dilation r x) := by
  rw [horDeriv_def, horDeriv_def,
    show (fun τ : ℝ ↦ f (HomogeneousGroup.dilation r (horFlow k τ x))) =
      fun τ : ℝ ↦ (fun s : ℝ ↦ f (horFlow k s (HomogeneousGroup.dilation r x))) (r * τ) by
      ext τ; rw [horFlow_dilation hr.le]]
  simpa [smul_eq_mul] using
    deriv_comp_mul_left r (fun s : ℝ ↦ f (horFlow k s (HomogeneousGroup.dilation r x))) 0

/-- Degree-one homogeneity of `horGrad` under positive Carnot dilations (`0 < r`). -/
theorem horGrad_comp_dilation {r : ℝ} (hr : 0 < r) (f : G → ℝ) (x : G) :
    horGrad (fun y ↦ f (HomogeneousGroup.dilation r y)) x =
      r • horGrad f (HomogeneousGroup.dilation r x) := by
  ext k; exact horDeriv_comp_dilation hr k f x

/-- First-stratum chain rule: for `ψ : EuclideanSpace ℝ (Fin (horDim G)) → ℝ` with Fréchet
derivative `L` at `piOne x`, `horDeriv k (ψ ∘ piOne) x = L (EuclideanSpace.single k 1)`. -/
theorem horDeriv_comp_piOne (k : Fin (horDim G))
    {ψ : EuclideanSpace ℝ (Fin (horDim G)) → ℝ}
    {L : EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ] ℝ} {x : G}
    (hψ : HasFDerivAt ψ L (piOne x)) :
    horDeriv k (ψ ∘ piOne) x = L (EuclideanSpace.single k 1) := by
  have hline : HasDerivAt (fun τ : ℝ ↦ piOne x + τ • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add (piOne x)
  have hψ0 : HasFDerivAt ψ L (piOne x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using hψ
  have hc : HasDerivAt (fun τ : ℝ ↦ ψ (piOne x + τ • EuclideanSpace.single k (1 : ℝ)))
      (L (EuclideanSpace.single k 1)) 0 := hψ0.comp_hasDerivAt 0 hline
  rw [horDeriv_def, show (fun τ : ℝ ↦ (ψ ∘ piOne) (horFlow k τ x)) =
    fun τ ↦ ψ (piOne x + τ • EuclideanSpace.single k (1 : ℝ)) by ext τ; simp [piOne_horFlow]]
  exact hc.deriv

private lemma hasFDerivAt_euclidean_norm_rpow {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) (α : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ α)
      ((α * ‖w‖ ^ (α - 2)) • innerSL ℝ w) w := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hrpow := Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl (pow_ne_zero 2 hw_pos.ne'))
  have hcomp := hrpow.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ ^ 2) ^ (α / 2)) = fun z ↦ ‖z‖ ^ α := by
    ext z; rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; ring_nf
  have hlin : (((α / 2) * (‖w‖ ^ 2) ^ (α / 2 - 1)) • (2 • innerSL ℝ w)) =
      (α * ‖w‖ ^ (α - 2)) • innerSL ℝ w := by
    ext v
    have hpow : (‖w‖ ^ 2) ^ (α / 2 - 1) = ‖w‖ ^ (α - 2) := by
      rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hw_pos.le]; ring_nf
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hpow]; ring
  simpa only [Function.comp_def, hfun, hlin] using hcomp

/-- Horizontal gradient of `‖piOne ·‖ ^ α` away from `{piOne = 0}` for every `α : ℝ`. -/
theorem horGrad_norm_piOne_rpow {x : G} (hx : piOne x ≠ 0) (α : ℝ) :
    horGrad (fun y : G ↦ ‖piOne y‖ ^ α) x = (α * ‖piOne x‖ ^ (α - 2)) • piOne x := by
  ext k
  simpa [horGrad_apply, Function.comp_def, EuclideanSpace.inner_single_right] using
    horDeriv_comp_piOne k (x := x) (hasFDerivAt_euclidean_norm_rpow hx α)

/-- Horizontal gradient of `‖piOne ·‖` away from `{piOne = 0}` (`|∇_H ‖π_1‖| = 1`). -/
theorem horGrad_norm_piOne {x : G} (hx : piOne x ≠ 0) :
    horGrad (fun y : G ↦ ‖piOne y‖) x = ‖piOne x‖⁻¹ • piOne x := by
  simpa [Real.rpow_one, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using
    horGrad_norm_piOne_rpow hx 1

/-- **Ruzhansky–Suragan horizontal divergence identity**: for any `p : ℝ` and `x : G` with
`piOne x ≠ 0`,
`horDiv (fun y ↦ ‖piOne y‖ ^ (-p) • piOne y) x = (horDim G - p) * ‖piOne x‖ ^ (-p)`. -/
theorem horDiv_piOne_div_norm_rpow (p : ℝ) {x : G} (hx : piOne x ≠ 0) :
    horDiv (fun y : G ↦ ‖piOne y‖ ^ (-p) • piOne y) x =
      ((horDim G : ℝ) - p) * ‖piOne x‖ ^ (-p) := by
  let w : EuclideanSpace ℝ (Fin (horDim G)) := piOne x
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hx
  have hterm : ∀ k : Fin (horDim G),
      horDeriv k (fun y : G ↦ (‖piOne y‖ ^ (-p) • piOne y) k) x =
        ‖w‖ ^ (-p) - p * ‖w‖ ^ (-p - 2) * (w k) ^ 2 := fun k ↦ by
    have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (horDim G)) ↦ z k)
        (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) w := by
      rw [show (fun z : EuclideanSpace ℝ (Fin (horDim G)) ↦ z k) =
          innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) by
        ext z; simp [EuclideanSpace.inner_single_left]]
      exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt
    have hprod : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (horDim G)) ↦ ‖z‖ ^ (-p) * z k)
        _ w := (hasFDerivAt_euclidean_norm_rpow hx (-p)).mul hcoord
    have hd := horDeriv_comp_piOne k (x := x) hprod
    rw [show (fun y : G ↦ (‖piOne y‖ ^ (-p) • piOne y) k) =
        ((fun z : EuclideanSpace ℝ (Fin (horDim G)) ↦ ‖z‖ ^ (-p) * z k) ∘ piOne) by ext y; simp,
      hd]
    simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      PiLp.single_apply, ↓reduceIte, starRingEnd_apply, star_trivial, smul_eq_mul, one_mul,
      mul_one]
    ring
  rw [horDiv_def, Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    show ∑ k : Fin (horDim G), (w k) ^ 2 = ‖w‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs],
    mul_assoc, show ‖w‖ ^ (-p - 2) * ‖w‖ ^ 2 = ‖w‖ ^ (-p) by
      rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_add hw_pos]; congr 1; ring]
  ring

end CalculusAndInvariance

/-! ### 3. Skew-Adjointness and Haar Integration by Parts -/

section IntegrationByParts

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Skew-adjointness of `horDeriv` on `HomogeneousGroup.haarMeasure G`**: for every compactly
supported `C^1` function `f`, `∫ x, horDeriv k f x ∂haarMeasure G = 0`. -/
theorem integral_horDeriv_eq_zero (k : Fin (horDim G)) {f : G → ℝ}
    (hf_cd : ContDiff ℝ 1 (f ∘ (HomogeneousGroup.coords (G := G)).symm))
    (hf_supp : HasCompactSupport f) :
    ∫ x, horDeriv k f x ∂HomogeneousGroup.haarMeasure G = 0 := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hf_cont : Continuous f := by
    rw [show f = (f ∘ (HomogeneousGroup.coords (G := G)).symm) ∘ HomogeneousGroup.coords by
      ext x; simp]
    exact hf_cd.continuous.comp HomogeneousGroup.coords.continuous
  have hdf_cont : Continuous (horDeriv k f) := continuous_horDeriv_of_contDiff_one k hf_cd
  let I : Set ℝ := closedBall (0 : ℝ) 1
  let S : Set G := (fun p : G × ℝ ↦ horFlow k (-p.2) p.1) '' (tsupport f ×ˢ I)
  have hS_comp : IsCompact S := (hf_supp.prod (isCompact_closedBall 0 1)).image
    ((continuous_uncurry_horFlow k).comp (continuous_snd.neg.prodMk continuous_fst))
  obtain ⟨M₀, hM₀⟩ := (hS_comp.prod (isCompact_closedBall (0 : ℝ) 1)).bddAbove_image
    ((hdf_cont.comp ((continuous_uncurry_horFlow k).comp
      (continuous_snd.prodMk continuous_fst))).norm).continuousOn
  let bound : G → ℝ := S.indicator (fun _ ↦ max 0 M₀)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const (hs := hS_comp.measure_lt_top.ne)).integrable_indicator
      hS_comp.isClosed.measurableSet
  have hdom : ∀ x : G, ∀ τ ∈ I, ‖horDeriv k f (horFlow k τ x)‖ ≤ bound x := fun x τ hτ ↦ by
    dsimp only [bound]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]; exact (hM₀ ⟨(x, τ), ⟨hxS, hτ⟩, rfl⟩).trans (le_max_right 0 M₀)
    · rw [indicator_of_notMem hxS, horDeriv_eq_zero_of_notMem_tsupport k fun hmem ↦
        hxS ⟨(horFlow k τ x, τ), ⟨hmem, hτ⟩, horFlow_neg_cancel_left k τ x⟩, norm_zero]
  have hf_int : ∀ τ : ℝ, Integrable (fun x ↦ f (horFlow k τ x)) μ := fun τ ↦
    (hf_cont.comp (continuous_horFlow k τ)).integrable_of_hasCompactSupport
      (hf_supp.comp_homeomorph
        (Homeomorph.mulRight (horizontalEmbed (τ • EuclideanSpace.single k 1))))
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun τ x ↦ f (horFlow k τ x)) (F' := fun τ x ↦ horDeriv k f (horFlow k τ x))
    (bound := bound) (closedBall_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun τ ↦ (hf_int τ).aestronglyMeasurable)
    (hf_int 0) (by simpa [horFlow_zero] using hdf_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall hdom) hbound_int
    (Filter.Eventually.of_forall fun x τ _ ↦
      hasDerivAt_horFlow k (hf_cd.differentiable one_ne_zero _))).2
  rw [show (fun τ : ℝ ↦ ∫ x, f (horFlow k τ x) ∂μ) = fun _ ↦ ∫ x, f x ∂μ from funext fun τ ↦
    integral_mul_right_eq_self f (horizontalEmbed (τ • EuclideanSpace.single k 1))] at hparam
  simpa [horFlow_zero] using hparam.unique (hasDerivAt_const (0 : ℝ) (∫ x, f x ∂μ))

/-- **Horizontal divergence theorem on `G`**: for any compactly supported `C^1` horizontal vector
field `V`, `∫ x, horDiv V x ∂haarMeasure G = 0`. -/
theorem integral_horDiv_eq_zero {V : G → EuclideanSpace ℝ (Fin (horDim G))}
    (hV : ∀ k : Fin (horDim G),
      ContDiff ℝ 1 ((fun x ↦ V x k) ∘ (HomogeneousGroup.coords (G := G)).symm) ∧
        HasCompactSupport (fun x ↦ V x k)) :
    ∫ x, horDiv V x ∂HomogeneousGroup.haarMeasure G = 0 := by
  simp_rw [horDiv_def]
  rw [integral_finsetSum Finset.univ fun k _ ↦ ?_]
  · exact Finset.sum_eq_zero fun k _ ↦ integral_horDeriv_eq_zero k (hV k).1 (hV k).2
  · have hk := hasCompactSupport_horDeriv (D := Set.univ) k ⟨(hV k).1, (hV k).2, subset_univ _⟩
    exact hk.1.integrable_of_hasCompactSupport hk.2.1

/-- On an open set `D`, if `IsC1OnCoords D u`, then `horDeriv k u` is continuous on `D`. -/
theorem IsC1OnCoords.continuousOn_horDeriv (k : Fin (horDim G)) {D : Set G} (hD : IsOpen D)
    {u : G → ℝ} (hu : IsC1OnCoords D u) : ContinuousOn (horDeriv k u) D := by
  let Φ : ℝ × (Fin (HomogeneousGroup.dim G) → ℝ) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun p ↦ HomogeneousGroup.coords (horFlow k p.1 ((HomogeneousGroup.coords (G := G)).symm p.2))
  have hdir : Continuous (fun x : G ↦
      deriv (fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x)) 0) := by
    rw [show (fun x : G ↦ deriv (fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x)) 0) =
        fun x ↦ fderiv ℝ Φ (0, HomogeneousGroup.coords x) (1, 0) by
      ext x i
      rw [show (fun τ : ℝ ↦ HomogeneousGroup.coords (horFlow k τ x)) =
          fun τ ↦ Φ (τ, HomogeneousGroup.coords x) by ext τ j; simp [Φ],
        (hasDerivAt_fst_zero ((contDiff_coords_horFlow k).differentiable (by simp) _)).deriv]]
    exact (((contDiff_coords_horFlow k).continuous_fderiv (by simp)).comp
      (continuous_const.prodMk HomogeneousGroup.coords.continuous)).clm_apply continuous_const
  refine ContinuousOn.congr (((hu.continuousOn_fderiv_of_isOpen
    (HomogeneousGroup.coords.isOpenMap D hD) le_rfl).comp
      HomogeneousGroup.coords.continuous.continuousOn
      (mapsTo_image HomogeneousGroup.coords D)).clm_apply hdir.continuousOn)
    fun x hx ↦ horDeriv_eq_fderiv_coords k (hu.differentiableAt_coords hD hx)

private lemma integrableOn_mul_of_continuousOn_hasCompactSupport {D : Set G} (hD : IsOpen D)
    {g ψ : G → ℝ} (hg : ContinuousOn g D) (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ D) :
    IntegrableOn (fun x ↦ g x * ψ x) D (HomogeneousGroup.haarMeasure G) := by
  have hcont : Continuous (fun x ↦ g x * ψ x) := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · exact (hg.continuousAt (hD.mem_nhds (hψ_sub hx))).mul hψ_cont.continuousAt
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx,
          fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]⟩).symm
  exact (hcont.integrable_of_hasCompactSupport hψ_supp.mul_left).integrableOn

/-- **Horizontal integration by parts on an open domain `D ⊆ G`**: for `IsC1OnCoords D u` and
`IsC1CompactSupport D φ`,
`∫ x in D, u x * horDeriv k φ x ∂μ = - ∫ x in D, horDeriv k u x * φ x ∂μ`. -/
theorem setIntegral_mul_horDeriv_eq_neg (k : Fin (horDim G)) {D : Set G} (hD : IsOpen D)
    {u φ : G → ℝ} (hu : IsC1OnCoords D u) (hφ : IsC1CompactSupport D φ) :
    ∫ x in D, u x * horDeriv k φ x ∂HomogeneousGroup.haarMeasure G =
      - ∫ x in D, horDeriv k u x * φ x ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have huφ : IsC1CompactSupport D (fun x ↦ u x * φ x) := hu.mul_isC1CompactSupport hD hφ
  have hzero : ∫ x in D, horDeriv k (fun y ↦ u y * φ y) x ∂μ = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      horDeriv_eq_zero_of_notMem_tsupport k fun hm ↦ hx (huφ.2.2 hm)]
    exact integral_horDeriv_eq_zero k huφ.1 huφ.2.1
  have hleib : ∀ x ∈ D, horDeriv k (fun y ↦ u y * φ y) x =
      horDeriv k u x * φ x + u x * horDeriv k φ x := fun x hx ↦
    horDeriv_mul k (differentiableAt_horFlow_zero k (hu.differentiableAt_coords hD hx))
      (differentiableAt_horFlow_zero k (hφ.1.differentiable one_ne_zero _))
  have hdφ := hasCompactSupport_horDeriv k hφ
  have hint1 : IntegrableOn (fun x ↦ horDeriv k u x * φ x) D μ :=
    integrableOn_mul_of_continuousOn_hasCompactSupport hD
      (hu.continuousOn_horDeriv k hD) hφ.continuous hφ.2.1 hφ.2.2
  have hint2 : IntegrableOn (fun x ↦ u x * horDeriv k φ x) D μ :=
    integrableOn_mul_of_continuousOn_hasCompactSupport hD
      hu.continuousOn hdφ.1 hdφ.2.1 (hdφ.2.2.trans hφ.2.2)
  rw [setIntegral_congr_fun hD.measurableSet hleib, integral_add hint1 hint2] at hzero
  linarith

/-- **Horizontal divergence integration by parts on an open domain `D ⊆ G`**:
`∫ x in D, φ x * horDiv V x ∂μ = - ∫ x in D, inner ℝ (V x) (horGrad φ x) ∂μ`. -/
theorem setIntegral_mul_horDiv_eq_neg {D : Set G} (hD : IsOpen D)
    {V : G → EuclideanSpace ℝ (Fin (horDim G))} {φ : G → ℝ}
    (hV : ∀ k : Fin (horDim G), IsC1OnCoords D (fun x ↦ V x k))
    (hφ : IsC1CompactSupport D φ) :
    ∫ x in D, φ x * horDiv V x ∂HomogeneousGroup.haarMeasure G =
      - ∫ x in D, inner ℝ (V x) (horGrad φ x) ∂HomogeneousGroup.haarMeasure G := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  have hdφ := hasCompactSupport_horDeriv (G := G)
  have hint_lhs : ∀ k : Fin (horDim G),
      IntegrableOn (fun x ↦ horDeriv k (fun y ↦ V y k) x * φ x) D μ := fun k ↦
    integrableOn_mul_of_continuousOn_hasCompactSupport hD
      ((hV k).continuousOn_horDeriv k hD) hφ.continuous hφ.2.1 hφ.2.2
  have hint_rhs : ∀ k : Fin (horDim G),
      IntegrableOn (fun x ↦ V x k * horDeriv k φ x) D μ := fun k ↦
    integrableOn_mul_of_continuousOn_hasCompactSupport hD
      (hV k).continuousOn (hdφ k hφ).1 (hdφ k hφ).2.1 ((hdφ k hφ).2.2.trans hφ.2.2)
  rw [show (fun x ↦ φ x * horDiv V x) =
      fun x ↦ ∑ k : Fin (horDim G), horDeriv k (fun y ↦ V y k) x * φ x by
      ext x; rw [horDiv_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    show (fun x ↦ inner ℝ (V x) (horGrad φ x)) =
      fun x ↦ ∑ k : Fin (horDim G), V x k * horDeriv k φ x from
      funext fun x ↦ inner_horGrad_right (V x) φ x,
    integral_finsetSum Finset.univ (fun k _ ↦ hint_lhs k),
    integral_finsetSum Finset.univ (fun k _ ↦ hint_rhs k), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by linarith [setIntegral_mul_horDeriv_eq_neg k hD (hV k) hφ]

/-- **Green's identity for the `p`-sub-Laplacian on an open domain `D ⊆ G`**. -/
theorem setIntegral_mul_pSubLaplacian_eq_neg {D : Set G} (hD : IsOpen D) {p : ℝ}
    {u φ : G → ℝ}
    (hu : ∀ k : Fin (horDim G),
      IsC1OnCoords D (fun x ↦ ‖horGrad u x‖ ^ (p - 2) * horDeriv k u x))
    (hφ : IsC1CompactSupport D φ) :
    ∫ x in D, φ x * pSubLaplacian p u x ∂HomogeneousGroup.haarMeasure G =
      - ∫ x in D, ‖horGrad u x‖ ^ (p - 2) * inner ℝ (horGrad u x) (horGrad φ x)
          ∂HomogeneousGroup.haarMeasure G := by
  have hdiv := setIntegral_mul_horDiv_eq_neg hD
    (V := fun y ↦ ‖horGrad u y‖ ^ (p - 2) • horGrad u y) (fun k ↦ by simpa using hu k) hφ
  simpa only [pSubLaplacian_def, inner_smul_left, starRingEnd_apply, star_trivial] using hdiv

/-- **Green's first identity for the sub-Laplacian on an open domain `D ⊆ G`**. -/
theorem setIntegral_mul_subLaplacian_eq_neg {D : Set G} (hD : IsOpen D)
    {u φ : G → ℝ} (hu : ∀ k : Fin (horDim G), IsC1OnCoords D (horDeriv k u))
    (hφ : IsC1CompactSupport D φ) :
    ∫ x in D, φ x * subLaplacian u x ∂HomogeneousGroup.haarMeasure G =
      - ∫ x in D, inner ℝ (horGrad u x) (horGrad φ x) ∂HomogeneousGroup.haarMeasure G := by
  simpa only [horDiv_horGrad] using setIntegral_mul_horDiv_eq_neg hD (V := horGrad u) hu hφ

end IntegrationByParts

/-! ### 4. Smooth Bump Existence, Smoothness of `piOne`, Nullity of `{piOne = 0}`, and Models -/

section BumpAndPiOneRegularity

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Every Carnot group admits a nonnegative `C^∞` compactly supported bump function with strictly
positive Haar integral. -/
theorem exists_isSmoothCompactSupport_univ_pos_integral :
    ∃ φ : G → ℝ, IsSmoothCompactSupport Set.univ φ ∧ (∀ x, 0 ≤ φ x) ∧
      0 < ∫ x, φ x ∂HomogeneousGroup.haarMeasure G := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  let g : (Fin (HomogeneousGroup.dim G) → ℝ) → ℝ :=
    fun u ↦ ∏ i : Fin (HomogeneousGroup.dim G), b (u i)
  let φ : G → ℝ := fun x ↦ g (HomogeneousGroup.coords x)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hprod : ∀ s : Finset (Fin (HomogeneousGroup.dim G)),
        ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (HomogeneousGroup.dim G) → ℝ ↦ ∏ i ∈ s, b (u i)) :=
      fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using (contDiff_const (c := (1 : ℝ)))
        | insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (b.contDiff.comp
              ((contDiff_apply ℝ (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ) a).of_le le_top)).mul ih
    exact hprod Finset.univ
  have hsupp_g : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ : Fin (HomogeneousGroup.dim G) ↦ isCompact_closedBall (0 : ℝ) 2)
    fun u hu i _ ↦ ball_subset_closedBall <| by
      rw [← b.support_eq]; exact fun h0 ↦ hu (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hφ_smooth : IsSmoothCompactSupport Set.univ φ :=
    ⟨by rw [show φ ∘ (HomogeneousGroup.coords (G := G)).symm = g by ext u; simp [φ]]; exact hg_cd,
      hsupp_g.comp_homeomorph HomogeneousGroup.coords, subset_univ _⟩
  have hφ_nn : ∀ x : G, 0 ≤ φ x := fun x ↦
    Finset.prod_nonneg fun i _ ↦ b.nonneg' (HomogeneousGroup.coords x i)
  have hφ1 : φ 1 ≠ 0 := by
    simp [φ, g, b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]
  exact ⟨φ, hφ_smooth, hφ_nn,
    hφ_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hφ_smooth.2.1 hφ_nn hφ1⟩

/-- On every Carnot group, `piOne` is `C^∞` in global coordinates `HomogeneousGroup.coords`. -/
theorem contDiff_piOne_coords :
    ContDiff ℝ (⊤ : ℕ∞) (piOne ∘ (HomogeneousGroup.coords (G := G)).symm) := by
  let E := Fin (HomogeneousGroup.dim G) → ℝ
  let mC : E × E → E := fun p ↦ HomogeneousGroup.coords
    ((HomogeneousGroup.coords (G := G)).symm p.1 * (HomogeneousGroup.coords (G := G)).symm p.2)
  let iC : E → E := fun u ↦ HomogeneousGroup.coords ((HomogeneousGroup.coords (G := G)).symm u)⁻¹
  obtain ⟨ρ, hρ, _, hρ_pos⟩ := exists_isSmoothCompactSupport_univ_pos_integral (G := G)
  let c : ℝ := ∫ y, ρ y ∂HomogeneousGroup.haarMeasure G
  let ρc : E → ℝ := ρ ∘ (HomogeneousGroup.coords (G := G)).symm
  have hρc_supp : HasCompactSupport ρc :=
    hρ.2.1.comp_homeomorph (HomogeneousGroup.coords (G := G)).symm
  have hcomp_k : ∀ k : Fin (horDim G),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun u : E ↦ piOne ((HomogeneousGroup.coords (G := G)).symm u) k) := fun k ↦ by
    let πk : G → ℝ := fun z ↦ piOne z k
    have hπk_cont : Continuous πk := (PiLp.continuous_apply 2 _ k).comp continuous_piOne
    let dk : ℝ := ∫ y, ρ y * πk y ∂HomogeneousGroup.haarMeasure G
    have hident : ∀ u : E, πk ((HomogeneousGroup.coords (G := G)).symm u) =
        c⁻¹ * ((∫ a : E, ρc (mC (iC u, a)) *
          πk ((HomogeneousGroup.coords (G := G)).symm a) ∂volume) - dk) := fun u ↦ by
      let x : G := (HomogeneousGroup.coords (G := G)).symm u
      have hconv : ∫ z, ρ (x⁻¹ * z) * πk z ∂HomogeneousGroup.haarMeasure G = c * πk x + dk := by
        rw [← integral_mul_left_eq_self (fun z ↦ ρ (x⁻¹ * z) * πk z) x,
          show (fun y : G ↦ ρ (x⁻¹ * (x * y)) * πk (x * y)) =
            fun y ↦ ρ y * πk x + ρ y * πk y by ext y; simp [πk, piOne_mul, mul_add]]
        have hint1 : Integrable (fun y : G ↦ ρ y * πk x) (HomogeneousGroup.haarMeasure G) :=
          (hρ.continuous.integrable_of_hasCompactSupport hρ.2.1).mul_const (πk x)
        have hint2 : Integrable (fun y : G ↦ ρ y * πk y) (HomogeneousGroup.haarMeasure G) :=
          (hρ.continuous.mul hπk_cont).integrable_of_hasCompactSupport hρ.2.1.mul_right
        rw [integral_add hint1 hint2, integral_mul_const]
      have hmap : ∫ z, ρ (x⁻¹ * z) * πk z ∂HomogeneousGroup.haarMeasure G =
          ∫ a : E, ρc (mC (iC u, a)) *
            πk ((HomogeneousGroup.coords (G := G)).symm a) ∂volume := by
        let e : E ≃ᵐ G := ((HomogeneousGroup.coords (G := G)).symm).toMeasurableEquiv
        rw [HomogeneousGroup.haarMeasure_def, show (⇑(HomogeneousGroup.coords (G := G)).symm) =
            (e : E → G) from rfl, integral_map_equiv]
        congr 1; ext a; simp [e, ρc, x, mC, iC]
      rw [← hmap, hconv, add_sub_cancel_right, inv_mul_cancel_left₀ hρ_pos.ne']
    rw [funext hident]
    refine contDiff_const.mul ((contDiff_iff_contDiffAt.mpr fun u₀ ↦ ?_).sub contDiff_const)
    let Ka : Set E := mC '' (closedBall u₀ 1 ×ˢ tsupport ρc)
    have hKa : IsCompact Ka := ((isCompact_closedBall u₀ 1).prod hρc_supp).image
      SmoothHomogeneousGroup.contDiff_mul_coords.continuous
    let F : E → E → ℝ := fun u a ↦ ρc (mC (iC u, a))
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F.uncurry :=
      hρ.1.comp ((SmoothHomogeneousGroup.contDiff_mul_coords.comp
        ((SmoothHomogeneousGroup.contDiff_inv_coords.comp contDiff_fst).prodMk contDiff_snd)).of_le
        le_top)
    have hdens : ∀ g : E → ℝ≥0, Continuous g →
        ContDiff ℝ (⊤ : ℕ∞) (fun u : E ↦ ∫ a in Ka, F u a * (g a : ℝ) ∂volume) := fun g hg ↦ by
      let ν : Measure E := (volume : Measure E).withDensity (fun a ↦ (g a : ℝ≥0∞))
      obtain ⟨B₀, hB₀⟩ := hKa.bddAbove_image (NNReal.continuous_coe.comp hg).continuousOn
      have hν_lt : ν Ka < ⊤ := by
        rw [withDensity_apply _ hKa.isClosed.measurableSet]
        calc ∫⁻ a in Ka, (g a : ℝ≥0∞) ∂volume
          _ ≤ ∫⁻ _ in Ka, ENNReal.ofReal (max 0 B₀) ∂volume :=
              setLIntegral_mono' hKa.isClosed.measurableSet fun a ha ↦ by
                rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal ((hB₀ ⟨a, ha, rfl⟩).trans (le_max_right 0 B₀))
          _ = ENNReal.ofReal (max 0 B₀) * volume Ka := by rw [setLIntegral_const, mul_comm]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKa.measure_lt_top
      rw [show (fun u : E ↦ ∫ a in Ka, F u a * (g a : ℝ) ∂volume) =
          fun u : E ↦ ∫ a in Ka, F u a ∂ν by
        ext u
        rw [setIntegral_withDensity_eq_setIntegral_smul hg.measurable (F u)
          hKa.isClosed.measurableSet]
        exact setIntegral_congr_fun hKa.isClosed.measurableSet fun _ _ ↦ by
          simp [NNReal.smul_def, smul_eq_mul, mul_comm]]
      exact hF_cd.parametric_integral hKa Subset.rfl hν_lt.ne
    let gp : E → ℝ≥0 := fun a ↦ (πk ((HomogeneousGroup.coords (G := G)).symm a)).toNNReal
    let gm : E → ℝ≥0 := fun a ↦ (-πk ((HomogeneousGroup.coords (G := G)).symm a)).toNNReal
    have hgp : Continuous gp :=
      continuous_real_toNNReal.comp (hπk_cont.comp HomogeneousGroup.coords.symm.continuous)
    have hgm : Continuous gm :=
      continuous_real_toNNReal.comp (hπk_cont.comp HomogeneousGroup.coords.symm.continuous).neg
    refine ((hdens gp hgp).sub (hdens gm hgm)).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball u₀ 1, ball_mem_nhds u₀ zero_lt_one,
        fun u hu ↦ ?_⟩)
    have hsupp_Ka : ∀ a ∉ Ka,
        F u a * πk ((HomogeneousGroup.coords (G := G)).symm a) = 0 := fun a ha ↦ by
      have hF0 : ρc (mC (iC u, a)) = 0 := image_eq_zero_of_notMem_tsupport fun hw ↦ ha
        ⟨(u, mC (iC u, a)), ⟨ball_subset_closedBall hu, hw⟩, by simp [mC, iC]⟩
      dsimp only [F]; rw [hF0, zero_mul]
    have hint_p : IntegrableOn (fun a ↦ F u a * (gp a : ℝ)) Ka volume :=
      ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (NNReal.continuous_coe.comp hgp)).continuousOn.integrableOn_compact hKa
    have hint_m : IntegrableOn (fun a ↦ F u a * (gm a : ℝ)) Ka volume :=
      ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (NNReal.continuous_coe.comp hgm)).continuousOn.integrableOn_compact hKa
    change ∫ a : E, F u a * πk ((HomogeneousGroup.coords (G := G)).symm a) ∂volume =
      (∫ a in Ka, F u a * (gp a : ℝ) ∂volume) - ∫ a in Ka, F u a * (gm a : ℝ) ∂volume
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_Ka, ← integral_sub hint_p hint_m]
    exact setIntegral_congr_fun hKa.isClosed.measurableSet fun a _ ↦ by
      rw [← mul_sub]; congr 1; dsimp only [gp, gm]; rw [Real.coe_toNNReal', Real.coe_toNNReal']
      rcases le_total 0 (πk ((HomogeneousGroup.coords (G := G)).symm a)) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (horDim G) ↦ ℝ)).symm.contDiff.of_le le_top).comp (contDiff_pi.mpr hcomp_k)

/-- On every Carnot group, the kernel `{x : G | piOne x = 0}` has Haar measure zero. -/
theorem haarMeasure_piOne_eq_zero :
    HomogeneousGroup.haarMeasure G {x : G | piOne x = 0} = 0 := by
  let μ : Measure G := HomogeneousGroup.haarMeasure G
  let k₀ : Fin (horDim G) := ⟨0, horDim_pos (G := G)⟩
  have hEm : ∀ m : ℕ, μ (closedBall (1 : G) m ∩ {x : G | piOne x = 0}) = 0 := fun m ↦ by
    let E : Set G := closedBall (1 : G) m ∩ {x : G | piOne x = 0}
    have hE_meas : MeasurableSet E := isClosed_closedBall.measurableSet.inter
      (isClosed_eq continuous_piOne continuous_const).measurableSet
    let t : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
    let A : ℕ → Set G := fun j ↦ horFlow k₀ (-t j) ⁻¹' E
    have hdisj : Pairwise (Disjoint on A) := fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ by
      have hi : piOne z k₀ - t i = 0 := by
        simpa [piOne_horFlow, sub_eq_add_neg] using
          congrArg (fun v : EuclideanSpace ℝ (Fin (horDim G)) ↦ v k₀) hzi.2
      have hj : piOne z k₀ - t j = 0 := by
        simpa [piOne_horFlow, sub_eq_add_neg] using
          congrArg (fun v : EuclideanSpace ℝ (Fin (horDim G)) ↦ v k₀) hzj.2
      have ht_eq : ((i : ℝ) + 1)⁻¹ = ((j : ℝ) + 1)⁻¹ := by dsimp [t] at hi hj; linarith
      have hcast : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_injective ht_eq
      have hij_real : (i : ℝ) = (j : ℝ) := by linarith
      exact hij (Nat.cast_injective hij_real)
    have hsub : (⋃ j : ℕ, A j) ⊆ closedBall (1 : G) (m + 1) := by
      rintro z ⟨_, ⟨j, rfl⟩, hz⟩
      have hdist_x : dist (1 : G) (horFlow k₀ (-t j) z) ≤ m := by
        rw [dist_comm]; exact mem_closedBall.mp hz.1
      have hstep : dist (horFlow k₀ (-t j) z) z ≤ 1 := by
        have hd := dist_horFlow_self k₀ (t j) (horFlow k₀ (-t j) z)
        rw [horFlow_neg_cancel_right] at hd
        rw [hd, abs_of_pos (inv_pos.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      rw [mem_closedBall, dist_comm]; linarith [dist_triangle (1 : G) (horFlow k₀ (-t j) z) z]
    have hlt_top : (∑' j : ℕ, μ E) < ⊤ :=
      calc ∑' j : ℕ, μ E
        _ = ∑' j : ℕ, μ (A j) := tsum_congr fun j ↦
            ((measurePreserving_horFlow k₀ (-t j)).measure_preimage hE_meas.nullMeasurableSet).symm
        _ = μ (⋃ j : ℕ, A j) := (measure_iUnion hdisj fun j ↦
            hE_meas.preimage (continuous_horFlow k₀ (-t j)).measurable).symm
        _ ≤ μ (closedBall (1 : G) (m + 1)) := measure_mono hsub
        _ < ⊤ := (isCompact_closedBall (1 : G) (m + 1)).measure_lt_top
    by_contra hne; exact hlt_top.ne (ENNReal.tsum_const_eq_top_of_ne_zero hne)
  rw [show {x : G | piOne x = 0} = ⋃ m : ℕ, (closedBall (1 : G) m ∩ {x : G | piOne x = 0}) by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_closedBall]
    exact ⟨fun hx ↦ let ⟨m, hm⟩ := exists_nat_ge (dist x 1); ⟨m, hm, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩]
  exact measure_iUnion_null hEm

end BumpAndPiOneRegularity

section ConcreteModels

/-- On Euclidean space `Multiplicative (EuclideanSpace ℝ (Fin n))` (`1 ≤ n`), the horizontal
dimension equals the full topological dimension `HomogeneousGroup.dim`. -/
theorem horDim_eq_dim_multiplicativeEuclideanSpace (n : ℕ) [Fact (1 ≤ n)] :
    horDim (Multiplicative (EuclideanSpace ℝ (Fin n))) =
      HomogeneousGroup.dim (Multiplicative (EuclideanSpace ℝ (Fin n))) := by rfl

/-- On `Multiplicative (EuclideanSpace ℝ (Fin n))` (`1 ≤ n`), `horDeriv k f x` is the `k`-th
Euclidean directional derivative along `EuclideanSpace.single k 1`. -/
theorem horDeriv_multiplicativeEuclideanSpace (n : ℕ) [Fact (1 ≤ n)] (k : Fin n)
    (f : Multiplicative (EuclideanSpace ℝ (Fin n)) → ℝ)
    (x : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    horDeriv (G := Multiplicative (EuclideanSpace ℝ (Fin n))) k f x =
      deriv (fun τ : ℝ ↦
        f (Multiplicative.ofAdd (Multiplicative.toAdd x + τ • EuclideanSpace.single k 1))) 0 := by
  rfl

/-- Coordinate Fréchet-derivative formula for `horDeriv` on
`Multiplicative (EuclideanSpace ℝ (Fin n))`. -/
theorem horDeriv_multiplicativeEuclideanSpace_eq_fderiv (n : ℕ) [Fact (1 ≤ n)] (k : Fin n)
    {f : Multiplicative (EuclideanSpace ℝ (Fin n)) → ℝ}
    {x : Multiplicative (EuclideanSpace ℝ (Fin n))}
    (hf : DifferentiableAt ℝ (f ∘ Multiplicative.ofAdd) (Multiplicative.toAdd x)) :
    horDeriv (G := Multiplicative (EuclideanSpace ℝ (Fin n))) k f x =
      fderiv ℝ (f ∘ Multiplicative.ofAdd) (Multiplicative.toAdd x)
        (EuclideanSpace.single k 1) := by
  have hline : HasDerivAt
      (fun τ : ℝ ↦ Multiplicative.toAdd x + τ • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add (Multiplicative.toAdd x)
  have hf0 : HasFDerivAt (f ∘ Multiplicative.ofAdd)
      (fderiv ℝ (f ∘ Multiplicative.ofAdd) (Multiplicative.toAdd x))
      (Multiplicative.toAdd x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  simpa [horDeriv_multiplicativeEuclideanSpace, Function.comp_def] using
    (hf0.comp_hasDerivAt 0 hline).deriv

@[simp, grind =]
theorem horDim_heisenbergGroupNOne : horDim (HeisenbergGroupN 1) = 2 := by rfl

/-- Topological dimension of `HeisenbergGroupN 1` equals `3` (`horDim = 2 < 3`). -/
@[grind =]
theorem dim_heisenbergGroupNOne : HomogeneousGroup.dim (HeisenbergGroupN 1) = 3 := by rfl

/-- On `HeisenbergGroupN 1`, `horDeriv 0` coincides with `HeisenbergGroupN.leftFieldX 0`. -/
theorem horDeriv_zero_heisenbergGroupNOne (f : HeisenbergGroupN 1 → ℝ) (η : HeisenbergGroupN 1) :
    horDeriv (G := HeisenbergGroupN 1) 0 f η = HeisenbergGroupN.leftFieldX 0 f η := by
  rw [horDeriv_def, HeisenbergGroupN.leftFieldX_def]
  congr 1; ext τ; rw [horFlow_def]; congr 2; ext j
  · fin_cases j
    change (EuclideanSpace.single (0 : Fin 1)
      ((τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) 0 = _
    simp
  · fin_cases j
    change (EuclideanSpace.single (0 : Fin 1)
      ((τ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) 0 = _
    simp
  · rfl

/-- On `HeisenbergGroupN 1`, `horDeriv 1` coincides with `HeisenbergGroupN.leftFieldY 0`. -/
theorem horDeriv_one_heisenbergGroupNOne (f : HeisenbergGroupN 1 → ℝ) (η : HeisenbergGroupN 1) :
    horDeriv (G := HeisenbergGroupN 1) 1 f η = HeisenbergGroupN.leftFieldY 0 f η := by
  rw [horDeriv_def, HeisenbergGroupN.leftFieldY_def]
  congr 1; ext τ; rw [horFlow_def]; congr 2; ext j
  · fin_cases j
    change (EuclideanSpace.single (0 : Fin 1)
      ((τ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) 0 = _
    simp
  · fin_cases j
    change (EuclideanSpace.single (0 : Fin 1)
      ((τ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) 0 = _
    simp
  · rfl

/-- On `HeisenbergGroupN 1`, `PaperLib.CarnotGroup.subLaplacian` coincides with
`HeisenbergGroupN.subLaplacian`. -/
theorem subLaplacian_heisenbergGroupNOne (f : HeisenbergGroupN 1 → ℝ) (η : HeisenbergGroupN 1) :
    subLaplacian (G := HeisenbergGroupN 1) f η = HeisenbergGroupN.subLaplacian f η := by
  rw [subLaplacian_def, HeisenbergGroupN.subLaplacian_def]
  change (∑ k : Fin 2, horDeriv (G := HeisenbergGroupN 1) k (horDeriv k f) η) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one,
    show horDeriv (G := HeisenbergGroupN 1) 0 f = HeisenbergGroupN.leftFieldX 0 f from
      funext fun ξ ↦ horDeriv_zero_heisenbergGroupNOne f ξ,
    show horDeriv (G := HeisenbergGroupN 1) 1 f = HeisenbergGroupN.leftFieldY 0 f from
      funext fun ξ ↦ horDeriv_one_heisenbergGroupNOne f ξ,
    horDeriv_zero_heisenbergGroupNOne, horDeriv_one_heisenbergGroupNOne]

end ConcreteModels

end PaperLib.CarnotGroup
