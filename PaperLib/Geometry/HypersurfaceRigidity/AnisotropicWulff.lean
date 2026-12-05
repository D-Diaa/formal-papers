module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Pointwise

/-!
# Anisotropic Norms, Wulff Shapes, and Anisotropic Mean Curvature

Anisotropic surface tensions (positively `1`-homogeneous sublinear gauges), uniform convexity of
`1 / 2 * F ^ 2`, dual norms, Wulff shapes, anisotropic perimeter, and anisotropic mean curvature
via the tangential divergence of the Cahn–Hoffman field `∇F ∘ ν`, together with isotropic Euclidean
specializations and the genuinely non-isotropic two-dimensional ellipsoid Wulff model with constant
anisotropic mean curvature `1 / t`.

## Main declarations

* `HypersurfaceRigidity.IsAnisotropicNorm`, `HypersurfaceRigidity.isAnisotropicNorm_norm`,
  `HypersurfaceRigidity.IsAnisotropicNorm.convexOn`,
  `HypersurfaceRigidity.IsAnisotropicNorm.continuous`,
  `HypersurfaceRigidity.IsAnisotropicNorm.exists_bounds`,
  `HypersurfaceRigidity.not_isAnisotropicNorm_zero`:
  positively `1`-homogeneous, subadditive, positive-definite surface tensions `F : E → ℝ` and
  finite-dimensional continuity and norm equivalence.
* `HypersurfaceRigidity.IsUniformlyConvexSq`, `HypersurfaceRigidity.isUniformlyConvexSq_norm`,
  `HypersurfaceRigidity.not_isUniformlyConvexSq_zero`:
  `C^2`-regularity away from `0` and uniform Hessian positivity of `1 / 2 * F ^ 2`.
* `HypersurfaceRigidity.dualNorm`, `HypersurfaceRigidity.inner_le_dualNorm_mul`,
  `HypersurfaceRigidity.isAnisotropicNorm_dualNorm`, `HypersurfaceRigidity.dualNorm_norm`,
  `HypersurfaceRigidity.wulffShape`, `HypersurfaceRigidity.IsWulffShape`,
  `HypersurfaceRigidity.wulffShape_norm`, `HypersurfaceRigidity.isWulffShape_closedBall`,
  `HypersurfaceRigidity.convex_wulffShape`, `HypersurfaceRigidity.isClosed_wulffShape`,
  `HypersurfaceRigidity.isCompact_wulffShape`, `HypersurfaceRigidity.wulffShape_smul_add`,
  `HypersurfaceRigidity.not_isWulffShape_empty`:
  dual norms `F_*` and Wulff shapes `{x | F_*(x - x₀) ≤ t}`.
* `HypersurfaceRigidity.anisotropicPerimeter`, `HypersurfaceRigidity.anisotropicPerimeter_norm_eq`,
  `HypersurfaceRigidity.ofReal_anisotropicPerimeter_norm_eq`,
  `HypersurfaceRigidity.anisotropicPerimeter_nonneg`,
  `HypersurfaceRigidity.anisotropicPerimeter_const_mul`,
  `HypersurfaceRigidity.HasAnisotropicMeanCurvature`,
  `HypersurfaceRigidity.hasAnisotropicMeanCurvature_norm_iff`,
  `HypersurfaceRigidity.hasAnisotropicMeanCurvature_norm_of_hasMeanCurvature`,
  `HypersurfaceRigidity.hasAnisotropicMeanCurvature_norm_ball`,
  `HypersurfaceRigidity.not_hasAnisotropicMeanCurvature_zero_normal`:
  anisotropic perimeter `P_F(Ω)` and anisotropic mean curvature `H_F`, with exact isotropic
  reduction to `euclideanPerimeter` and `HasMeanCurvature`.
* `HypersurfaceRigidity.anisotropicEllipsoidNorm`,
  `HypersurfaceRigidity.isAnisotropicNorm_anisotropicEllipsoidNorm`,
  `HypersurfaceRigidity.isUniformlyConvexSq_anisotropicEllipsoidNorm`,
  `HypersurfaceRigidity.anisotropicEllipsoidNorm_ne_norm`,
  `HypersurfaceRigidity.dualNorm_anisotropicEllipsoidNorm`,
  `HypersurfaceRigidity.openEllipsoidWulff`,
  `HypersurfaceRigidity.isC2BoundedDomain_openEllipsoidWulff`,
  `HypersurfaceRigidity.closure_openEllipsoidWulff`,
  `HypersurfaceRigidity.isWulffShape_closure_openEllipsoidWulff`,
  `HypersurfaceRigidity.exists_hasAnisotropicMeanCurvature_openEllipsoidWulff`:
  explicit non-isotropic `2`D ellipsoid Wulff witness with constant `H_F = 1 / t`.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Anisotropic surface tensions (positively `1`-homogeneous sublinear gauges) -/

section AnisotropicNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positively `1`-homogeneous, subadditive, positive-definite anisotropic surface tension
(Finsler/crystalline gauge) on a real normed space. Symmetry `F (-x) = F x` is not required. -/
def IsAnisotropicNorm (F : E → ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧ (∀ x, F x = 0 → x = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t * F x) ∧ (∀ x y, F (x + y) ≤ F x + F y)

theorem isAnisotropicNorm_def (F : E → ℝ) :
    IsAnisotropicNorm F ↔
      (∀ x, 0 ≤ F x) ∧ (∀ x, F x = 0 → x = 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x, F (t • x) = t * F x) ∧ (∀ x y, F (x + y) ≤ F x + F y) := Iff.rfl

/-- Every anisotropic norm is nonnegative everywhere. -/
theorem IsAnisotropicNorm.nonneg {F : E → ℝ} (hF : IsAnisotropicNorm F) (x : E) : 0 ≤ F x := hF.1 x

/-- An anisotropic norm vanishes only at the origin. -/
theorem IsAnisotropicNorm.eq_zero_of_map_eq_zero {F : E → ℝ} (hF : IsAnisotropicNorm F) {x : E}
    (hx : F x = 0) : x = 0 := hF.2.1 x hx

/-- An anisotropic norm is positively `1`-homogeneous. -/
theorem IsAnisotropicNorm.map_smul_of_nonneg {F : E → ℝ} (hF : IsAnisotropicNorm F) {t : ℝ}
    (ht : 0 ≤ t) (x : E) : F (t • x) = t * F x := hF.2.2.1 t ht x

/-- An anisotropic norm is subadditive. -/
theorem IsAnisotropicNorm.map_add_le {F : E → ℝ} (hF : IsAnisotropicNorm F) (x y : E) :
    F (x + y) ≤ F x + F y := hF.2.2.2 x y

/-- Every anisotropic norm vanishes at the origin. -/
theorem IsAnisotropicNorm.map_zero {F : E → ℝ} (hF : IsAnisotropicNorm F) : F 0 = 0 := by
  simpa using hF.map_smul_of_nonneg le_rfl (0 : E)

/-- An anisotropic norm vanishes at `x` if and only if `x = 0`. -/
theorem IsAnisotropicNorm.map_eq_zero_iff {F : E → ℝ} (hF : IsAnisotropicNorm F) {x : E} :
    F x = 0 ↔ x = 0 := ⟨hF.eq_zero_of_map_eq_zero, fun hx ↦ hx ▸ hF.map_zero⟩

/-- An anisotropic norm is strictly positive away from the origin. -/
theorem IsAnisotropicNorm.pos_of_ne_zero {F : E → ℝ} (hF : IsAnisotropicNorm F) {x : E}
    (hx : x ≠ 0) : 0 < F x :=
  lt_of_le_of_ne (hF.nonneg x) fun h ↦ hx (hF.eq_zero_of_map_eq_zero h.symm)

/-- Every anisotropic norm is convex on the whole space. -/
theorem IsAnisotropicNorm.convexOn {F : E → ℝ} (hF : IsAnisotropicNorm F) :
    ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc F (a • x + b • y) ≤ F (a • x) + F (b • y) := hF.map_add_le (a • x) (b • y)
    _ = a * F x + b * F y := by rw [hF.map_smul_of_nonneg ha, hF.map_smul_of_nonneg hb]

/-- The ambient norm is an anisotropic norm. -/
theorem isAnisotropicNorm_norm : IsAnisotropicNorm (norm : E → ℝ) := by
  refine ⟨norm_nonneg, fun _ hx ↦ norm_eq_zero.mp hx, fun t ht x ↦ ?_, norm_add_le⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

/-- On a nontrivial space, the zero function is not an anisotropic norm. -/
theorem not_isAnisotropicNorm_zero [Nontrivial E] : ¬ IsAnisotropicNorm (fun _ : E ↦ (0 : ℝ)) := by
  intro hF; obtain ⟨x, hx⟩ := exists_ne (0 : E); exact hx (hF.eq_zero_of_map_eq_zero rfl)

private theorem IsAnisotropicNorm.map_sum_le {F : E → ℝ} (hF : IsAnisotropicNorm F)
    {ι : Type*} (s : Finset ι) (f : ι → E) : F (∑ i ∈ s, f i) ≤ ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hF.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hF.map_add_le _ _).trans (add_le_add le_rfl ih)

private theorem IsAnisotropicNorm.exists_upper_bound [FiniteDimensional ℝ E] {F : E → ℝ}
    (hF : IsAnisotropicNorm F) : ∃ C > 0, ∀ x : E, F x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let φ : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ⟨b.equivFun.toLinearMap, b.equivFun.toLinearMap.continuous_of_finiteDimensional⟩
  let K : ℝ := ∑ i : Fin (Module.finrank ℝ E), max (F (b i)) (F (-b i))
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ (hF.nonneg (b i)).trans (le_max_left _ _)
  refine ⟨K * ‖φ‖ + 1, by positivity, fun x ↦ ?_⟩
  have hterm : ∀ i, F (b.equivFun x i • b i) ≤ ‖φ x‖ * max (F (b i)) (F (-b i)) := fun i ↦ by
    have hcoord : |b.equivFun x i| ≤ ‖φ x‖ := by
      simpa [φ, Real.norm_eq_abs] using norm_le_pi_norm (φ x) i
    have hmax : 0 ≤ max (F (b i)) (F (-b i)) := (hF.nonneg (b i)).trans (le_max_left _ _)
    rcases le_total 0 (b.equivFun x i) with hpos | hneg
    · rw [hF.map_smul_of_nonneg hpos]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hpos).trans
        (by rw [← abs_of_nonneg hpos]; exact mul_le_mul_of_nonneg_right hcoord hmax)
    · have hneg' : 0 ≤ -b.equivFun x i := neg_nonneg.mpr hneg
      rw [show b.equivFun x i • b i = (-b.equivFun x i) • (-b i) by simp [neg_smul, smul_neg],
        hF.map_smul_of_nonneg hneg']
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hneg').trans
        (by rw [← abs_of_nonpos hneg]; exact mul_le_mul_of_nonneg_right hcoord hmax)
  calc F x = F (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun x]
    _ ≤ ∑ i, F (b.equivFun x i • b i) := hF.map_sum_le _ _
    _ ≤ ∑ i, ‖φ x‖ * max (F (b i)) (F (-b i)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ‖φ x‖ * K := by rw [← Finset.mul_sum]
    _ ≤ (‖φ‖ * ‖x‖) * K := mul_le_mul_of_nonneg_right (φ.le_opNorm x) hK
    _ ≤ (K * ‖φ‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg x]

/-- Every anisotropic norm on a finite-dimensional real normed space is continuous. -/
theorem IsAnisotropicNorm.continuous [FiniteDimensional ℝ E] {F : E → ℝ}
    (hF : IsAnisotropicNorm F) : Continuous F := by
  obtain ⟨C, hCpos, hC⟩ := hF.exists_upper_bound
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hCpos.le⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]; change |F x - F y| ≤ C * ‖x - y‖; rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [show F y ≤ F (y - x) + F x by simpa [sub_add_cancel] using hF.map_add_le (y - x) x,
      show F (y - x) ≤ C * ‖x - y‖ by simpa [norm_sub_rev] using hC (y - x)]
  · linarith [show F x ≤ F (x - y) + F y by simpa [sub_add_cancel] using hF.map_add_le (x - y) y,
      hC (x - y)]

/-- Every anisotropic norm on a finite-dimensional real normed space is equivalent to the ambient
norm: there exist `0 < c` and `0 < C` such that `c * ‖x‖ ≤ F x ≤ C * ‖x‖` for all `x`. -/
theorem IsAnisotropicNorm.exists_bounds [FiniteDimensional ℝ E] {F : E → ℝ}
    (hF : IsAnisotropicNorm F) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ F x ∧ F x ≤ C * ‖x‖ := by
  obtain ⟨C, hCpos, hC⟩ := hF.exists_upper_bound
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · exact ⟨1, C, one_pos, hCpos, fun x ↦ ⟨by simp [Subsingleton.elim x 0, hF.map_zero], hC x⟩⟩
  · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
    have hSne : (Metric.sphere (0 : E) 1).Nonempty := ⟨‖y₀‖⁻¹ • y₀, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]⟩
    obtain ⟨x₀, hx₀S, hx₀min⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn hSne hF.continuous.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀S
    refine ⟨F x₀, C, hF.pos_of_ne_zero hx₀_ne, hCpos, fun x ↦ ⟨?_, hC x⟩⟩
    by_cases hx : x = 0
    · simp [hx, hF.map_zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmin : F x₀ ≤ F (‖x‖⁻¹ • x) := hx₀min (by
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne'])
      rw [hF.map_smul_of_nonneg (inv_nonneg.mpr hnx.le)] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hnx.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hnx.ne'] at hmul

end AnisotropicNorm

/-! ### Uniform convexity of `1 / 2 * F ^ 2` -/

section UniformlyConvexSq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `C^2`-regularity of `F` on `E \ {0}` together with uniform positivity of the second Fréchet
derivative `D²(1 / 2 * F²)(x)(v, v) ≥ λ ‖v‖²` for some `λ > 0` and all `x ≠ 0` and `v : E`. -/
def IsUniformlyConvexSq (F : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 F ({(0 : E)}ᶜ) ∧
    ∃ lam > 0, ∀ x : E, x ≠ 0 → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * F y ^ 2)) x v v

theorem isUniformlyConvexSq_def (F : E → ℝ) :
    IsUniformlyConvexSq F ↔
      ContDiffOn ℝ 2 F ({(0 : E)}ᶜ) ∧
        ∃ lam > 0, ∀ x : E, x ≠ 0 → ∀ v : E,
          lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * F y ^ 2)) x v v := Iff.rfl

/-- Every function satisfying `IsUniformlyConvexSq` is `C^2` on `E \ {0}`. -/
theorem IsUniformlyConvexSq.contDiffOn {F : E → ℝ} (hF : IsUniformlyConvexSq F) :
    ContDiffOn ℝ 2 F ({(0 : E)}ᶜ) := hF.1

/-- Uniform Hessian coercivity bound extracted from `IsUniformlyConvexSq`. -/
theorem IsUniformlyConvexSq.exists_hessian_bound {F : E → ℝ} (hF : IsUniformlyConvexSq F) :
    ∃ lam > 0, ∀ x : E, x ≠ 0 → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * F y ^ 2)) x v v := hF.2

/-- On a nontrivial space, the zero function does not satisfy `IsUniformlyConvexSq`. -/
theorem not_isUniformlyConvexSq_zero [Nontrivial E] :
    ¬ IsUniformlyConvexSq (fun _ : E ↦ (0 : ℝ)) := by
  rintro ⟨_, lam, hlam, hbound⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h0 := hbound x hx x
  have hf0 : (fun _ : E ↦ (1 / 2 : ℝ) * (0 : ℝ) ^ 2) = fun _ ↦ 0 := by ext; ring
  have hf1 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext; simp
  have hf2 : fderiv ℝ (fun _ : E ↦ (0 : E →L[ℝ] ℝ)) x = 0 := by ext; simp
  rw [hf0, hf1, hf2, zero_apply, zero_apply] at h0
  exact not_lt_of_ge h0 (mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hx)))

end UniformlyConvexSq

section UniformlyConvexSqInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner product space, the Euclidean norm is `C^2` away from `0` and
`D²(1 / 2 * ‖·‖²)(x)(v, v) = ‖v‖²`, so `norm` satisfies `IsUniformlyConvexSq` with `λ = 1`. -/
theorem isUniformlyConvexSq_norm : IsUniformlyConvexSq (norm : E → ℝ) := by
  refine ⟨fun x hx ↦ (contDiffAt_norm ℝ (by simpa using hx)).contDiffWithinAt,
    1, one_pos, fun x _ v ↦ ?_⟩
  have hfd₁ : fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = fun y ↦ innerSL ℝ y := by
    ext y w
    have hd := ((hasFDerivAt_id y).norm_sq).const_mul (1 / 2 : ℝ)
    change HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) _ y at hd
    rw [hd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, id_eq]
    norm_num; ring
  have hfd₂ : fderiv ℝ (fun y : E ↦ innerSL ℝ y) x = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [hfd₁, hfd₂, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]

end UniformlyConvexSqInner

/-! ### Dual norm and Wulff shapes -/

section DualNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual norm `F_*(x) = sup { ⟪x, v⟫ : F v ≤ 1 }` associated to a surface tension `F`. -/
noncomputable def dualNorm (F : E → ℝ) (x : E) : ℝ :=
  sSup ((fun v ↦ inner ℝ x v) '' {v : E | F v ≤ 1})

theorem dualNorm_def (F : E → ℝ) (x : E) :
    dualNorm F x = sSup ((fun v ↦ inner ℝ x v) '' {v : E | F v ≤ 1}) := rfl

/-- The feasible set defining `dualNorm F x` is nonempty whenever `F` is an anisotropic norm. -/
theorem dualNorm_set_nonempty {F : E → ℝ} (hF : IsAnisotropicNorm F) (x : E) :
    ((fun v ↦ inner ℝ x v) '' {v : E | F v ≤ 1}).Nonempty :=
  ⟨0, 0, by simp [hF.map_zero], inner_zero_right x⟩

/-- In finite dimensions, the feasible set defining `dualNorm F x` is bounded above. -/
theorem dualNorm_set_bddAbove [FiniteDimensional ℝ E] {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x : E) : BddAbove ((fun v ↦ inner ℝ x v) '' {v : E | F v ≤ 1}) := by
  obtain ⟨c, _, hcpos, _, hbounds⟩ := hF.exists_bounds
  refine ⟨‖x‖ / c, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  have hvnorm : ‖v‖ ≤ 1 / c := (le_div_iff₀' hcpos).mpr ((hbounds v).1.trans hv)
  calc inner ℝ x v ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
    _ ≤ ‖x‖ * (1 / c) := mul_le_mul_of_nonneg_left hvnorm (norm_nonneg x)
    _ = ‖x‖ / c := by ring

/-- The dual norm is nonnegative for any anisotropic norm. -/
theorem dualNorm_nonneg {F : E → ℝ} (hF : IsAnisotropicNorm F) (x : E) : 0 ≤ dualNorm F x := by
  rw [dualNorm_def]
  by_cases hb : BddAbove ((fun v ↦ inner ℝ x v) '' {v : E | F v ≤ 1})
  · exact le_csSup hb ⟨0, by simp [hF.map_zero], inner_zero_right x⟩
  · rw [Real.sSup_of_not_bddAbove hb]

@[simp] theorem dualNorm_zero (F : E → ℝ) : dualNorm F 0 = 0 := by
  rw [dualNorm_def]
  by_cases hne : ({v : E | F v ≤ 1}).Nonempty
  · have himg : (fun v ↦ inner ℝ (0 : E) v) '' {v : E | F v ≤ 1} = {0} := by
      ext r; simp only [mem_image, inner_zero_left, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hr ↦ let ⟨v, hv⟩ := hne; ⟨v, hv, hr.symm⟩⟩
    rw [himg, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty]

/-- The dual norm is positively `1`-homogeneous. -/
theorem dualNorm_smul_of_nonneg (F : E → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    dualNorm F (t • x) = t * dualNorm F x := by
  rw [dualNorm_def, dualNorm_def]
  have himg : (fun v ↦ inner ℝ (t • x) v) '' {v : E | F v ≤ 1} =
      t • ((fun v ↦ inner ℝ x v) '' {v : E | F v ≤ 1}) := by
    ext r; simp only [mem_image, real_inner_smul_left, mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨v, hv, hr⟩ ↦ ⟨inner ℝ x v, ⟨v, hv, rfl⟩, hr⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hr⟩ ↦ ⟨v, hv, hr⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg ht, smul_eq_mul]

/-- The dual norm is subadditive on a finite-dimensional inner product space. -/
theorem dualNorm_add_le [FiniteDimensional ℝ E] {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x y : E) : dualNorm F (x + y) ≤ dualNorm F x + dualNorm F y := by
  rw [dualNorm_def]; refine csSup_le (dualNorm_set_nonempty hF (x + y)) ?_
  rintro _ ⟨v, hv, rfl⟩; dsimp only; rw [inner_add_left]
  exact add_le_add (le_csSup (dualNorm_set_bddAbove hF x) ⟨v, hv, rfl⟩)
    (le_csSup (dualNorm_set_bddAbove hF y) ⟨v, hv, rfl⟩)

/-- Sharp Cauchy–Schwarz-type duality inequality `⟪x, v⟫ ≤ dualNorm F x * F v`. -/
theorem inner_le_dualNorm_mul [FiniteDimensional ℝ E] {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x v : E) : inner ℝ x v ≤ dualNorm F x * F v := by
  by_cases hv : v = 0
  · simp [hv, hF.map_zero]
  · have hFv : 0 < F v := hF.pos_of_ne_zero hv
    have hw : (F v)⁻¹ • v ∈ {w : E | F w ≤ 1} := by
      change F ((F v)⁻¹ • v) ≤ 1
      rw [hF.map_smul_of_nonneg (inv_nonneg.mpr hFv.le), inv_mul_cancel₀ hFv.ne']
    have hle : inner ℝ x ((F v)⁻¹ • v) ≤ dualNorm F x :=
      le_csSup (dualNorm_set_bddAbove hF x) ⟨(F v)⁻¹ • v, hw, rfl⟩
    rw [real_inner_smul_right] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hFv.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hFv.ne'] at hmul

/-- In finite dimensions, the dual norm of an anisotropic norm is again an anisotropic norm. -/
theorem isAnisotropicNorm_dualNorm [FiniteDimensional ℝ E] {F : E → ℝ}
    (hF : IsAnisotropicNorm F) : IsAnisotropicNorm (dualNorm F) := by
  refine ⟨dualNorm_nonneg hF, fun x hx ↦ ?_, fun t ht x ↦ dualNorm_smul_of_nonneg F ht x,
    dualNorm_add_le hF⟩
  have hle : ‖x‖ ^ 2 ≤ 0 := calc
    ‖x‖ ^ 2 = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
    _ ≤ dualNorm F x * F x := inner_le_dualNorm_mul hF x x
    _ = 0 := by rw [hx, zero_mul]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg ‖x‖)))

/-- The dual norm of the Euclidean norm is the Euclidean norm itself. -/
@[simp] theorem dualNorm_norm (x : E) : dualNorm (norm : E → ℝ) x = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hbdd : BddAbove ((fun v ↦ inner ℝ x v) '' {v : E | ‖v‖ ≤ 1}) := ⟨‖x‖, by
      rintro _ ⟨v, hv, rfl⟩
      exact (real_inner_le_norm x v).trans
        (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg x))⟩
    refine le_antisymm ?_ ?_
    · rw [dualNorm_def]; refine csSup_le (dualNorm_set_nonempty isAnisotropicNorm_norm x) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (real_inner_le_norm x v).trans
        (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg x))
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ {v : E | ‖v‖ ≤ 1} := by
        change ‖‖x‖⁻¹ • x‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne']
      have hinner : inner ℝ x (‖x‖⁻¹ • x) = ‖x‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hnx.ne']
      rw [dualNorm_def, ← hinner]
      exact le_csSup hbdd ⟨‖x‖⁻¹ • x, hu, rfl⟩

/-- The Wulff shape of center `x₀` and radius `t` associated to `F`, defined as the sublevel set
`{x | dualNorm F (x - x₀) ≤ t}`. -/
def wulffShape (F : E → ℝ) (x₀ : E) (t : ℝ) : Set E := {x : E | dualNorm F (x - x₀) ≤ t}

theorem wulffShape_def (F : E → ℝ) (x₀ : E) (t : ℝ) :
    wulffShape F x₀ t = {x : E | dualNorm F (x - x₀) ≤ t} := rfl

@[simp, grind =] theorem mem_wulffShape {F : E → ℝ} {x₀ : E} {t : ℝ} {x : E} :
    x ∈ wulffShape F x₀ t ↔ dualNorm F (x - x₀) ≤ t := Iff.rfl

/-- A subset `S ⊆ E` is a Wulff shape of `F` if `S = wulffShape F x₀ t` for some center `x₀ : E`
and positive radius `t > 0`. -/
def IsWulffShape (F : E → ℝ) (S : Set E) : Prop := ∃ x₀ : E, ∃ t > 0, S = wulffShape F x₀ t

@[simp, grind =] theorem isWulffShape_iff (F : E → ℝ) (S : Set E) :
    IsWulffShape F S ↔ ∃ x₀ : E, ∃ t > 0, S = wulffShape F x₀ t := Iff.rfl

/-- The Wulff shape of the Euclidean norm is the closed Euclidean ball. -/
@[simp] theorem wulffShape_norm (x₀ : E) (t : ℝ) :
    wulffShape (norm : E → ℝ) x₀ t = Metric.closedBall x₀ t := by
  ext x; simp [Metric.mem_closedBall, dist_eq_norm]

/-- Every closed ball of positive radius is a Wulff shape for the Euclidean norm. -/
theorem isWulffShape_closedBall (x₀ : E) {t : ℝ} (ht : 0 < t) :
    IsWulffShape (norm : E → ℝ) (Metric.closedBall x₀ t) :=
  ⟨x₀, t, ht, (wulffShape_norm x₀ t).symm⟩

/-- The empty set is never a Wulff shape. -/
theorem not_isWulffShape_empty (F : E → ℝ) : ¬ IsWulffShape F (∅ : Set E) := by
  rintro ⟨x₀, t, ht, hEq⟩
  have hx₀ : x₀ ∈ wulffShape F x₀ t := by simp [ht.le]
  rw [← hEq] at hx₀; exact hx₀

/-- Every Wulff shape of an anisotropic norm in finite dimensions is convex. -/
theorem convex_wulffShape [FiniteDimensional ℝ E] {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x₀ : E) (t : ℝ) : Convex ℝ (wulffShape F x₀ t) := by
  have hF₀ : IsAnisotropicNorm (dualNorm F) := isAnisotropicNorm_dualNorm hF
  intro x hx y hy a b ha hb hab
  rw [mem_wulffShape] at hx hy ⊢
  have hsub : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]; conv_lhs => rw [← h1]
    abel
  rw [hsub]
  calc dualNorm F (a • (x - x₀) + b • (y - x₀))
      ≤ dualNorm F (a • (x - x₀)) + dualNorm F (b • (y - x₀)) := hF₀.map_add_le _ _
    _ = a * dualNorm F (x - x₀) + b * dualNorm F (y - x₀) := by
      rw [hF₀.map_smul_of_nonneg ha, hF₀.map_smul_of_nonneg hb]
    _ ≤ a * t + b * t := by gcongr
    _ = t := by rw [← add_mul, hab, one_mul]

/-- Every Wulff shape of an anisotropic norm in finite dimensions is closed. -/
theorem isClosed_wulffShape [FiniteDimensional ℝ E] {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x₀ : E) (t : ℝ) : IsClosed (wulffShape F x₀ t) :=
  isClosed_Iic.preimage
    ((isAnisotropicNorm_dualNorm hF).continuous.comp (continuous_id.sub continuous_const))

/-- Every Wulff shape of an anisotropic norm in finite dimensions is compact. -/
theorem isCompact_wulffShape [FiniteDimensional ℝ E] {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x₀ : E) (t : ℝ) : IsCompact (wulffShape F x₀ t) := by
  obtain ⟨c, _, hcpos, _, hbounds⟩ := (isAnisotropicNorm_dualNorm hF).exists_bounds
  refine (isCompact_closedBall x₀ (t / c)).of_isClosed_subset (isClosed_wulffShape hF x₀ t) ?_
  intro x hx; rw [Metric.mem_closedBall, dist_eq_norm]; rw [mem_wulffShape] at hx
  exact (le_div_iff₀' hcpos).mpr ((hbounds (x - x₀)).1.trans hx)

/-- Positive scaling and translation map a Wulff shape to the correspondingly scaled and
translated Wulff shape. -/
theorem wulffShape_smul_add (F : E → ℝ) {s : ℝ} (hs : 0 < s) (x₀ y₀ : E) (t : ℝ) :
    (fun x ↦ s • x + y₀) '' wulffShape F x₀ t = wulffShape F (s • x₀ + y₀) (s * t) := by
  ext y; simp only [mem_image, mem_wulffShape]
  refine ⟨?_, fun hy ↦ ⟨s⁻¹ • (y - y₀), ?_, by rw [smul_inv_smul₀ hs.ne', sub_add_cancel]⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [show (s • x + y₀) - (s • x₀ + y₀) = s • (x - x₀) by
      rw [add_sub_add_right_eq_sub, ← smul_sub], dualNorm_smul_of_nonneg F hs.le]
    exact mul_le_mul_of_nonneg_left hx hs.le
  · rw [show s⁻¹ • (y - y₀) - x₀ = s⁻¹ • (y - (s • x₀ + y₀)) by
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hs.ne']; abel,
      dualNorm_smul_of_nonneg F (inv_nonneg.mpr hs.le)]
    have hmul := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hs.le)
    rwa [inv_mul_cancel_left₀ hs.ne'] at hmul

end DualNorm

/-! ### Anisotropic perimeter and anisotropic mean curvature -/

section AnisotropicPerimeterAndMeanCurvature

private lemma gradient_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E} (hv : v ≠ 0) :
    gradient (norm : E → ℝ) v = ‖v‖⁻¹ • v := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • v)) v := by
    simpa [sub_zero] using hasFDerivAt_norm_sub_sq (0 : E) v
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm)).comp_hasFDerivAt v hsq
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ v at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = (norm : E → ℝ) from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcomp
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hcomp using 1; ext w
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  field_simp [hnorm]

private lemma tangential_div_smul_cancel {n : ℕ} (L : Euc[n + 1] →L[ℝ] ℝ)
    {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    (∑ i : Fin (n + 1), inner ℝ (L (EuclideanSpace.single i 1) • u)
        (EuclideanSpace.single i 1)) - inner ℝ (L u • u) u = 0 := by
  have hsum : ∑ i : Fin (n + 1),
      inner ℝ (L (EuclideanSpace.single i 1) • u) (EuclideanSpace.single i 1) = L u := by
    have h1 : ∀ i : Fin (n + 1),
        inner ℝ (L (EuclideanSpace.single i 1) • u) (EuclideanSpace.single i 1) =
          L (u i • EuclideanSpace.single i 1) := fun i ↦ by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
        star_trivial, map_smul, smul_eq_mul, mul_comm]
    simp_rw [h1, ← map_sum]; congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]

/-- The anisotropic perimeter `P_F(Ω) = ∫_{∂Ω} F(ν(x)) dμHE[n](x)` of a subset `Ω ⊆ ℝ^{n+1}`
with respect to a surface tension `F` and normal vector field `ν`. -/
noncomputable def anisotropicPerimeter (n : ℕ) (F : Euc[n + 1] → ℝ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) : ℝ := ∫ x in frontier Ω, F (ν x) ∂μHE[n]

theorem anisotropicPerimeter_def (n : ℕ) (F : Euc[n + 1] → ℝ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) :
    anisotropicPerimeter n F Ω ν = ∫ x in frontier Ω, F (ν x) ∂μHE[n] := rfl

/-- The anisotropic perimeter is nonnegative whenever the surface tension `F` is nonnegative. -/
theorem anisotropicPerimeter_nonneg (n : ℕ) {F : Euc[n + 1] → ℝ} (hF : ∀ v, 0 ≤ F v)
    (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1]) :
    0 ≤ anisotropicPerimeter n F Ω ν := integral_nonneg fun x ↦ hF (ν x)

/-- Scaling the surface tension by a constant scales the anisotropic perimeter by the same
constant. -/
theorem anisotropicPerimeter_const_mul (n : ℕ) (c : ℝ) (F : Euc[n + 1] → ℝ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) :
    anisotropicPerimeter n (fun v ↦ c * F v) Ω ν = c * anisotropicPerimeter n F Ω ν :=
  integral_const_mul c fun x ↦ F (ν x)

/-- On a frontier of finite `n`-dimensional Euclidean Hausdorff measure, any unit vector field has
integrable norm on `frontier Ω`. -/
theorem integrableOn_anisotropicPerimeter_norm (n : ℕ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) (hν : ∀ x ∈ frontier Ω, ‖ν x‖ = 1)
    (hfin : μHE[n] (frontier Ω) ≠ ⊤) :
    IntegrableOn (fun x ↦ ‖ν x‖) (frontier Ω) μHE[n] := by
  have h1 : IntegrableOn (fun _ : Euc[n + 1] ↦ (1 : ℝ)) (frontier Ω) μHE[n] :=
    integrableOn_const (hs := hfin)
  exact h1.congr_fun (fun x hx ↦ (hν x hx).symm) isClosed_frontier.measurableSet

/-- For the Euclidean norm and a unit normal field on a frontier of finite `μHE[n]`-measure,
`ENNReal.ofReal (anisotropicPerimeter n norm Ω ν)` coincides with `μHE[n] (frontier Ω)`. -/
theorem ofReal_anisotropicPerimeter_norm_eq (n : ℕ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) (hν : ∀ x ∈ frontier Ω, ‖ν x‖ = 1)
    (hfin : μHE[n] (frontier Ω) ≠ ⊤) :
    ENNReal.ofReal (anisotropicPerimeter n norm Ω ν) = μHE[n] (frontier Ω) := by
  rw [anisotropicPerimeter_def, setIntegral_congr_fun isClosed_frontier.measurableSet hν,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, ENNReal.ofReal_toReal hfin]

/-- For the Euclidean norm and any vector field of unit length on `frontier Ω`, the anisotropic
perimeter coincides with `euclideanPerimeter n Ω`. -/
theorem anisotropicPerimeter_norm_eq (n : ℕ) (Ω : Set Euc[n + 1]) (ν : Euc[n + 1] → Euc[n + 1])
    (hν : ∀ x ∈ frontier Ω, ‖ν x‖ = 1) :
    anisotropicPerimeter n norm Ω ν = euclideanPerimeter n Ω := by
  rw [anisotropicPerimeter_def, euclideanPerimeter_def,
    setIntegral_congr_fun isClosed_frontier.measurableSet hν,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]

/-- On any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with outward unit normal `ν`, the isotropic
anisotropic perimeter equals `euclideanPerimeter n Ω` and recovers `μHE[n] (frontier Ω)`. -/
theorem IsC2BoundedOpen.anisotropicPerimeter_norm_eq {n : ℕ} {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν) :
    anisotropicPerimeter n norm Ω ν = euclideanPerimeter n Ω ∧
      ENNReal.ofReal (anisotropicPerimeter n norm Ω ν) = μHE[n] (frontier Ω) := by
  have hunit : ∀ x ∈ frontier Ω, ‖ν x‖ = 1 :=
    fun x hx ↦ ((isOutwardUnitNormal_iff Ω ν).mp hν x hx).1
  exact ⟨HypersurfaceRigidity.anisotropicPerimeter_norm_eq n Ω ν hunit,
    ofReal_anisotropicPerimeter_norm_eq n Ω ν hunit hΩ.measure_frontier_lt_top.ne⟩

/-- A hypersurface `frontier Ω` in `ℝ^{n+1}` with outward unit normal `ν` has anisotropic mean
curvature `HF` with respect to a surface tension `F` if `ν` extends locally to a nonvanishing `C^1`
vector field `νExt` whose Cahn–Hoffman field `∇F ∘ νExt` has tangential divergence equal to `HF`
along `frontier Ω`. -/
def HasAnisotropicMeanCurvature (n : ℕ) (F : Euc[n + 1] → ℝ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) (HF : Euc[n + 1] → ℝ) : Prop :=
  IsOutwardUnitNormal Ω ν ∧
    ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ νExt : Euc[n + 1] → Euc[n + 1],
      ContDiffOn ℝ 1 νExt U ∧ (∀ y ∈ U ∩ frontier Ω, νExt y = ν y) ∧ (∀ y ∈ U, νExt y ≠ 0) ∧
      HF x = (∑ i : Fin (n + 1),
          inner ℝ (fderiv ℝ (fun y ↦ gradient F (νExt y)) x (EuclideanSpace.single i 1))
            (EuclideanSpace.single i 1)) -
        inner ℝ (fderiv ℝ (fun y ↦ gradient F (νExt y)) x (ν x)) (ν x)

theorem hasAnisotropicMeanCurvature_iff (n : ℕ) (F : Euc[n + 1] → ℝ) (Ω : Set Euc[n + 1])
    (ν : Euc[n + 1] → Euc[n + 1]) (HF : Euc[n + 1] → ℝ) :
    HasAnisotropicMeanCurvature n F Ω ν HF ↔
      IsOutwardUnitNormal Ω ν ∧
        ∀ x ∈ frontier Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ νExt : Euc[n + 1] → Euc[n + 1],
          ContDiffOn ℝ 1 νExt U ∧ (∀ y ∈ U ∩ frontier Ω, νExt y = ν y) ∧ (∀ y ∈ U, νExt y ≠ 0) ∧
          HF x = (∑ i : Fin (n + 1),
              inner ℝ (fderiv ℝ (fun y ↦ gradient F (νExt y)) x (EuclideanSpace.single i 1))
                (EuclideanSpace.single i 1)) -
            inner ℝ (fderiv ℝ (fun y ↦ gradient F (νExt y)) x (ν x)) (ν x) := Iff.rfl

/-- For the Euclidean norm `F = norm`, anisotropic mean curvature coincides identically with
Euclidean unnormalized mean curvature. -/
theorem hasAnisotropicMeanCurvature_norm_iff {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ} :
    HasAnisotropicMeanCurvature n norm Ω ν H ↔ HasMeanCurvature Ω ν H := by
  rw [hasAnisotropicMeanCurvature_iff, hasMeanCurvature_iff]
  constructor
  · rintro ⟨hν, hH⟩; refine ⟨hν, fun x hx ↦ ?_⟩
    rcases hH x hx with ⟨U, hU, hxU, νExt, hcd, hagree, hne0, hHx⟩
    let νUnit : Euc[n + 1] → Euc[n + 1] := fun y ↦ gradient (norm : Euc[n + 1] → ℝ) (νExt y)
    have hEqU : ∀ y ∈ U, νUnit y = ‖νExt y‖⁻¹ • νExt y :=
      fun y hy ↦ gradient_norm_of_ne_zero (hne0 y hy)
    have hcdUnit : ContDiffOn ℝ 1 νUnit U :=
      (((hcd.norm ℝ hne0).inv fun y hy ↦ norm_ne_zero_iff.mpr (hne0 y hy)).smul hcd).congr hEqU
    refine ⟨U, hU, hxU, νUnit, hcdUnit, fun y hy ↦ ?_, hHx⟩
    rw [hEqU y hy.1, hagree y hy, ((isOutwardUnitNormal_iff Ω ν).mp hν y hy.2).1, inv_one,
      one_smul]
  · rintro ⟨hν, hH⟩; refine ⟨hν, fun x hx ↦ ?_⟩
    rcases hH x hx with ⟨U, hU, hxU, νExt, hcd, hagree, hHx⟩
    have hνx1 : ‖ν x‖ = 1 := ((isOutwardUnitNormal_iff Ω ν).mp hν x hx).1
    have hνExt_x : νExt x = ν x := hagree x ⟨hxU, hx⟩
    have hne_x : νExt x ≠ 0 := by rw [hνExt_x]; intro h0; simp [h0] at hνx1
    let U' : Set Euc[n + 1] := U ∩ {y | νExt y ≠ 0}
    have hU'open : IsOpen U' := isOpen_iff_mem_nhds.mpr fun y hy ↦
      Filter.inter_mem (hU.mem_nhds hy.1)
        ((hcd.continuousOn.continuousAt (hU.mem_nhds hy.1)).eventually_ne hy.2)
    have hxU' : x ∈ U' := ⟨hxU, hne_x⟩
    have hcdU' : ContDiffOn ℝ 1 νExt U' := hcd.mono inter_subset_left
    have hEqU' : (fun y ↦ gradient (norm : Euc[n + 1] → ℝ) (νExt y))
        =ᶠ[𝓝 x] fun y ↦ ‖νExt y‖⁻¹ • νExt y :=
      Filter.mem_of_superset (hU'open.mem_nhds hxU') fun y hy ↦ gradient_norm_of_ne_zero hy.2
    have hdiff_νExt : DifferentiableAt ℝ νExt x :=
      (hcdU'.contDiffAt (hU'open.mem_nhds hxU')).differentiableAt one_ne_zero
    have hdiff_inv : DifferentiableAt ℝ (fun y ↦ ‖νExt y‖⁻¹) x :=
      (((hcdU'.norm ℝ fun _ hy ↦ hy.2).inv fun _ hy ↦ norm_ne_zero_iff.mpr hy.2).contDiffAt
        (hU'open.mem_nhds hxU')).differentiableAt one_ne_zero
    have hsmul := hdiff_inv.hasFDerivAt.smul hdiff_νExt.hasFDerivAt
    change HasFDerivAt (fun y ↦ ‖νExt y‖⁻¹ • νExt y) _ x at hsmul
    have hfd_eq : fderiv ℝ (fun y ↦ gradient (norm : Euc[n + 1] → ℝ) (νExt y)) x =
        fderiv ℝ νExt x + (fderiv ℝ (fun y ↦ ‖νExt y‖⁻¹) x).smulRight (ν x) := by
      rw [hEqU'.fderiv_eq, hsmul.fderiv, hνExt_x, hνx1, inv_one, one_smul]
    refine ⟨U', hU'open, hxU', νExt, hcdU', fun y hy ↦ hagree y ⟨hy.1.1, hy.2⟩,
      fun _ hy ↦ hy.2, ?_⟩
    rw [hHx, hfd_eq]
    have hterm : ∀ v : Euc[n + 1],
        inner ℝ ((fderiv ℝ νExt x +
            (fderiv ℝ (fun y ↦ ‖νExt y‖⁻¹) x).smulRight (ν x)) v) v =
          inner ℝ (fderiv ℝ νExt x v) v +
            inner ℝ (fderiv ℝ (fun y ↦ ‖νExt y‖⁻¹) x v • ν x) v := fun v ↦ by
      simp [inner_add_left]
    simp_rw [hterm, Finset.sum_add_distrib]
    linarith [tangential_div_smul_cancel (fderiv ℝ (fun y ↦ ‖νExt y‖⁻¹) x) hνx1]

/-- Euclidean mean curvature implies Euclidean-norm anisotropic mean curvature. -/
theorem hasAnisotropicMeanCurvature_norm_of_hasMeanCurvature {n : ℕ} {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ} (hH : HasMeanCurvature Ω ν H) :
    HasAnisotropicMeanCurvature n norm Ω ν H :=
  hasAnisotropicMeanCurvature_norm_iff.mpr hH

/-- An open Euclidean ball of radius `r > 0` in `ℝ^{n+1}` has constant Euclidean anisotropic mean
curvature `n / r`. -/
theorem hasAnisotropicMeanCurvature_norm_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    HasAnisotropicMeanCurvature n norm (Metric.ball c r)
      (fun x ↦ r⁻¹ • (x - c)) (fun _ ↦ (n : ℝ) / r) :=
  hasAnisotropicMeanCurvature_norm_iff.mpr (hasMeanCurvature_ball n c hr)

/-- The zero vector field never satisfies `HasAnisotropicMeanCurvature` on an open ball of positive
radius. -/
theorem not_hasAnisotropicMeanCurvature_zero_normal (n : ℕ) (F : Euc[n + 1] → ℝ)
    (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) (HF : Euc[n + 1] → ℝ) :
    ¬ HasAnisotropicMeanCurvature n F (Metric.ball c r) 0 HF :=
  fun h ↦ not_isOutwardUnitNormal_zero n c hr h.1

end AnisotropicPerimeterAndMeanCurvature

/-! ### Non-isotropic `2`D ellipsoid Wulff witness -/

section EllipsoidWitness

private noncomputable def diagOp (a b : ℝ) : Euc[2] →L[ℝ] Euc[2] :=
  (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
    (b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)

private lemma diagOp_apply_zero (a b : ℝ) (x : Euc[2]) : diagOp a b x 0 = a * x 0 := by
  simp [diagOp]

private lemma diagOp_apply_one (a b : ℝ) (x : Euc[2]) : diagOp a b x 1 = b * x 1 := by
  simp [diagOp]

private lemma euc2_ext {x y : Euc[2]} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma euc2_norm_sq (x : Euc[2]) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma euc2_inner (x y : Euc[2]) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma diagOp_comp_apply (a₁ b₁ a₂ b₂ : ℝ) (x : Euc[2]) :
    diagOp a₁ b₁ (diagOp a₂ b₂ x) = diagOp (a₁ * a₂) (b₁ * b₂) x :=
  euc2_ext (by rw [diagOp_apply_zero, diagOp_apply_zero, diagOp_apply_zero, mul_assoc])
    (by rw [diagOp_apply_one, diagOp_apply_one, diagOp_apply_one, mul_assoc])

private lemma diagOp_one_one (x : Euc[2]) : diagOp 1 1 x = x :=
  euc2_ext (by simp [diagOp_apply_zero]) (by simp [diagOp_apply_one])

private lemma diagOp_eq_zero_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : Euc[2]) :
    diagOp a b x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ euc2_ext ?_ ?_, fun h ↦ by simp [h]⟩
  · exact (mul_eq_zero.mp (by simpa [diagOp_apply_zero] using congrArg (· 0) h)).resolve_left ha
  · exact (mul_eq_zero.mp (by simpa [diagOp_apply_one] using congrArg (· 1) h)).resolve_left hb

/-- The genuinely non-isotropic ellipsoidal surface tension `F(x) = √(x₀² + 4 x₁²)` on `ℝ²`. -/
noncomputable def anisotropicEllipsoidNorm (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((x 0) ^ 2 + 4 * (x 1) ^ 2)

theorem anisotropicEllipsoidNorm_def (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicEllipsoidNorm x = Real.sqrt ((x 0) ^ 2 + 4 * (x 1) ^ 2) := rfl

@[simp] theorem anisotropicEllipsoidNorm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicEllipsoidNorm x ^ 2 = (x 0) ^ 2 + 4 * (x 1) ^ 2 := Real.sq_sqrt (by positivity)

private lemma anisotropicEllipsoidNorm_eq_norm_diagOp (x : Euc[2]) :
    anisotropicEllipsoidNorm x = ‖diagOp 1 2 x‖ := by
  rw [anisotropicEllipsoidNorm_def, ← Real.sqrt_sq (norm_nonneg (diagOp 1 2 x)), euc2_norm_sq,
    diagOp_apply_zero, diagOp_apply_one]
  congr 1; ring

/-- `anisotropicEllipsoidNorm` is an anisotropic norm on `ℝ²`. -/
theorem isAnisotropicNorm_anisotropicEllipsoidNorm :
    IsAnisotropicNorm anisotropicEllipsoidNorm := by
  refine ⟨fun x ↦ Real.sqrt_nonneg _, fun x hx ↦ ?_, fun t ht x ↦ ?_, fun x y ↦ ?_⟩
  · rwa [anisotropicEllipsoidNorm_eq_norm_diagOp, norm_eq_zero,
      diagOp_eq_zero_iff one_ne_zero two_ne_zero] at hx
  · simp_rw [anisotropicEllipsoidNorm_eq_norm_diagOp]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  · simp_rw [anisotropicEllipsoidNorm_eq_norm_diagOp, map_add]; exact norm_add_le _ _

/-- `anisotropicEllipsoidNorm` is `C^2` away from `0` and `1 / 2 * F²` is uniformly convex on `ℝ²`
with uniform convexity constant `λ = 1`. -/
theorem isUniformlyConvexSq_anisotropicEllipsoidNorm :
    IsUniformlyConvexSq anisotropicEllipsoidNorm := by
  refine ⟨?_, 1, one_pos, fun x _ v ↦ ?_⟩
  · have hnorm_cd : ContDiffOn ℝ 2 (norm : Euc[2] → ℝ) ({(0 : Euc[2])}ᶜ) :=
      fun z hz ↦ (contDiffAt_norm ℝ (by simpa using hz)).contDiffWithinAt
    have hmaps : MapsTo (diagOp 1 2) ({(0 : Euc[2])}ᶜ) ({(0 : Euc[2])}ᶜ) :=
      fun z hz h0 ↦ hz ((diagOp_eq_zero_iff one_ne_zero two_ne_zero z).mp h0)
    exact (hnorm_cd.comp (diagOp 1 2).contDiff.contDiffOn hmaps).congr
      fun z _ ↦ anisotropicEllipsoidNorm_eq_norm_diagOp z
  · let L : Euc[2] →L[ℝ] (Euc[2] →L[ℝ] ℝ) :=
      (innerSL ℝ : Euc[2] →L[ℝ] (Euc[2] →L[ℝ] ℝ)).comp (diagOp 1 4)
    have hfd₁ : fderiv ℝ (fun y : Euc[2] ↦ (1 / 2 : ℝ) * anisotropicEllipsoidNorm y ^ 2) = L := by
      ext y w
      have hfun : (fun z : Euc[2] ↦ (1 / 2 : ℝ) * anisotropicEllipsoidNorm z ^ 2) =
          fun z ↦ (1 / 2 : ℝ) * ‖diagOp 1 2 z‖ ^ 2 := by
        ext z; rw [anisotropicEllipsoidNorm_eq_norm_diagOp]
      have hd := (((diagOp 1 2).hasFDerivAt (x := y)).norm_sq).const_mul (1 / 2 : ℝ)
      change HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖diagOp 1 2 z‖ ^ 2) _ y at hd
      rw [hfun, hd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
        nsmul_eq_mul, L, euc2_inner, diagOp_apply_zero, diagOp_apply_one]
      norm_num; ring
    rw [hfd₁, L.hasFDerivAt.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, euc2_inner,
      diagOp_apply_zero, diagOp_apply_one, euc2_norm_sq, one_mul]
    nlinarith [sq_nonneg (v 1)]

/-- `anisotropicEllipsoidNorm` differs from the Euclidean norm on `ℝ²`. -/
theorem anisotropicEllipsoidNorm_ne_norm :
    anisotropicEllipsoidNorm ≠ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  intro h
  let e₁ : Euc[2] := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have heq : anisotropicEllipsoidNorm e₁ = ‖e₁‖ := congrFun h e₁
  have hnorm : ‖e₁‖ = 1 := by simp [e₁]
  have hsq : anisotropicEllipsoidNorm e₁ ^ 2 = 4 := by rw [anisotropicEllipsoidNorm_sq]; simp [e₁]
  rw [heq, hnorm] at hsq; norm_num at hsq

private lemma dualNorm_anisotropicEllipsoidNorm_eq_norm_diagOp (y : Euc[2]) :
    dualNorm anisotropicEllipsoidNorm y = ‖diagOp 1 (1 / 2) y‖ := by
  have himg : ((fun v ↦ inner ℝ y v) '' {v | anisotropicEllipsoidNorm v ≤ 1}) =
      ((fun w ↦ inner ℝ (diagOp 1 (1 / 2) y) w) '' {w | ‖w‖ ≤ 1}) := by
    ext r; simp only [mem_image, Set.mem_ofPred_eq, anisotropicEllipsoidNorm_eq_norm_diagOp]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨diagOp 1 2 v, hv, ?_⟩
      simp only [euc2_inner, diagOp_apply_zero, diagOp_apply_one]; ring
    · rintro ⟨w, hw, rfl⟩
      refine ⟨diagOp 1 (1 / 2) w, ?_, ?_⟩
      · rwa [diagOp_comp_apply, mul_one, mul_one_div_cancel two_ne_zero, diagOp_one_one]
      · simp only [euc2_inner, diagOp_apply_zero, diagOp_apply_one]; ring
  rw [dualNorm_def, himg, ← dualNorm_def, dualNorm_norm]

/-- The dual norm of `anisotropicEllipsoidNorm` on `ℝ²` is `F_*(y) = √(y₀² + y₁² / 4)`. -/
theorem dualNorm_anisotropicEllipsoidNorm (y : EuclideanSpace ℝ (Fin 2)) :
    dualNorm anisotropicEllipsoidNorm y = Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2 / 4) := by
  rw [dualNorm_anisotropicEllipsoidNorm_eq_norm_diagOp, ← Real.sqrt_sq (norm_nonneg _),
    euc2_norm_sq, diagOp_apply_zero, diagOp_apply_one]
  congr 1; ring

/-- The open Wulff ellipsoid `{y ∈ ℝ² | F_*(y - x₀) < t}` of `anisotropicEllipsoidNorm` centered at
`x₀` with radius `t`. -/
def openEllipsoidWulff (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | dualNorm anisotropicEllipsoidNorm (y - x₀) < t}

theorem openEllipsoidWulff_def (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    openEllipsoidWulff x₀ t = {y | dualNorm anisotropicEllipsoidNorm (y - x₀) < t} := rfl

@[simp, grind =] theorem mem_openEllipsoidWulff {x₀ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ openEllipsoidWulff x₀ t ↔ dualNorm anisotropicEllipsoidNorm (y - x₀) < t := Iff.rfl

private noncomputable def ellipsoidHomeomorph (x₀ : Euc[2]) : Euc[2] ≃ₜ Euc[2] where
  toFun y := diagOp 1 (1 / 2) (y - x₀)
  invFun w := x₀ + diagOp 1 2 w
  left_inv y := by
    dsimp only
    rw [diagOp_comp_apply, mul_one, mul_one_div_cancel two_ne_zero, diagOp_one_one, add_sub_cancel]
  right_inv w := by
    dsimp only
    rw [add_sub_cancel_left, diagOp_comp_apply, mul_one, one_div_mul_cancel two_ne_zero,
      diagOp_one_one]
  continuous_toFun := (diagOp 1 (1 / 2)).continuous.comp (continuous_id.sub continuous_const)
  continuous_invFun := continuous_const.add (diagOp 1 2).continuous

private lemma openEllipsoidWulff_eq_preimage (x₀ : Euc[2]) (t : ℝ) :
    openEllipsoidWulff x₀ t = ellipsoidHomeomorph x₀ ⁻¹' Metric.ball (0 : Euc[2]) t := by
  ext y; simp [ellipsoidHomeomorph, dualNorm_anisotropicEllipsoidNorm_eq_norm_diagOp]

private lemma wulffShape_anisotropicEllipsoidNorm_eq_preimage (x₀ : Euc[2]) (t : ℝ) :
    wulffShape anisotropicEllipsoidNorm x₀ t =
      ellipsoidHomeomorph x₀ ⁻¹' Metric.closedBall (0 : Euc[2]) t := by
  ext y; simp [ellipsoidHomeomorph, dualNorm_anisotropicEllipsoidNorm_eq_norm_diagOp]

private lemma frontier_openEllipsoidWulff (x₀ : Euc[2]) {t : ℝ} (ht : 0 < t) :
    frontier (openEllipsoidWulff x₀ t) = {y | ‖diagOp 1 (1 / 2) (y - x₀)‖ = t} := by
  rw [openEllipsoidWulff_eq_preimage, ← (ellipsoidHomeomorph x₀).preimage_frontier,
    frontier_ball 0 ht.ne']
  ext y; simp [ellipsoidHomeomorph]

/-- For every center `x₀ ∈ ℝ²` and `t > 0`, the closure of `openEllipsoidWulff x₀ t` equals
`wulffShape anisotropicEllipsoidNorm x₀ t`. -/
theorem closure_openEllipsoidWulff (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    closure (openEllipsoidWulff x₀ t) = wulffShape anisotropicEllipsoidNorm x₀ t := by
  rw [openEllipsoidWulff_eq_preimage, wulffShape_anisotropicEllipsoidNorm_eq_preimage,
    ← (ellipsoidHomeomorph x₀).preimage_closure, closure_ball 0 ht.ne']

/-- For every center `x₀ ∈ ℝ²` and `t > 0`, `closure (openEllipsoidWulff x₀ t)` is a Wulff shape of
`anisotropicEllipsoidNorm`. -/
theorem isWulffShape_closure_openEllipsoidWulff (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : 0 < t) :
    IsWulffShape anisotropicEllipsoidNorm (closure (openEllipsoidWulff x₀ t)) :=
  ⟨x₀, t, ht, closure_openEllipsoidWulff x₀ ht⟩

private lemma hasFDerivAt_ellipsoidDualSq (x₀ y : Euc[2]) :
    HasFDerivAt (fun z : Euc[2] ↦ ‖diagOp 1 (1 / 2) (z - x₀)‖ ^ 2)
      (InnerProductSpace.toDual ℝ Euc[2] ((2 : ℝ) • diagOp 1 (1 / 4) (y - x₀))) y := by
  have hlin : HasFDerivAt (fun z ↦ diagOp 1 (1 / 2) (z - x₀)) (diagOp 1 (1 / 2)) y :=
    ((diagOp 1 (1 / 2)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
  refine hlin.norm_sq.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, euc2_inner,
    PiLp.smul_apply, diagOp_apply_zero, diagOp_apply_one]
  norm_num; ring

private lemma openEllipsoidWulff_defining_fn (x₀ : Euc[2]) {t : ℝ} (ht : 0 < t)
    {x : Euc[2]} (hx : x ∈ frontier (openEllipsoidWulff x₀ t)) :
    let φ : Euc[2] → ℝ := fun y ↦ ‖diagOp 1 (1 / 2) (y - x₀)‖ ^ 2 - t ^ 2
    ContDiffOn ℝ 2 φ univ ∧
      (∀ y ∈ (univ : Set Euc[2]), y ∈ openEllipsoidWulff x₀ t ↔ φ y < 0) ∧
      (∀ y ∈ (univ : Set Euc[2]), y ∈ frontier (openEllipsoidWulff x₀ t) ↔ φ y = 0) ∧
      HasGradientAt φ ((2 : ℝ) • diagOp 1 (1 / 4) (x - x₀)) x ∧ gradient φ x ≠ 0 := by
  intro φ
  have hx_norm : ‖diagOp 1 (1 / 2) (x - x₀)‖ = t := by
    rwa [frontier_openEllipsoidWulff x₀ ht] at hx
  have hx_sub_ne : x - x₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero] at hx_norm; exact ht.ne hx_norm
  have hgrad : HasGradientAt φ ((2 : ℝ) • diagOp 1 (1 / 4) (x - x₀)) x :=
    hasGradientAt_iff_hasFDerivAt.mpr ((hasFDerivAt_ellipsoidDualSq x₀ x).sub_const (t ^ 2))
  refine ⟨((((diagOp 1 (1 / 2)).contDiff.comp
      (contDiff_id.sub contDiff_const)).norm_sq ℝ).sub contDiff_const).contDiffOn,
    fun y _ ↦ ?_, fun y _ ↦ ?_, hgrad, ?_⟩
  · rw [mem_openEllipsoidWulff, dualNorm_anisotropicEllipsoidNorm_eq_norm_diagOp]
    dsimp [φ]; rw [sub_lt_zero]
    exact ⟨fun _ ↦ by nlinarith [norm_nonneg (diagOp 1 (1 / 2) (y - x₀))],
      fun _ ↦ by nlinarith [norm_nonneg (diagOp 1 (1 / 2) (y - x₀))]⟩
  · rw [frontier_openEllipsoidWulff x₀ ht]; dsimp [φ]; rw [sub_eq_zero]
    exact ⟨fun hy ↦ by rw [hy], fun _ ↦ by nlinarith [norm_nonneg (diagOp 1 (1 / 2) (y - x₀))]⟩
  · rw [hgrad.gradient]
    exact smul_ne_zero two_ne_zero
      fun h0 ↦ hx_sub_ne ((diagOp_eq_zero_iff one_ne_zero (by norm_num) (x - x₀)).mp h0)

/-- For every center `x₀ ∈ ℝ²` and `t > 0`, `openEllipsoidWulff x₀ t` is a connected `C^2` bounded
domain (`IsC2BoundedDomain 1`). -/
theorem isC2BoundedDomain_openEllipsoidWulff (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : 0 < t) :
    IsC2BoundedDomain 1 (openEllipsoidWulff x₀ t) := by
  rw [isC2BoundedDomain_iff]
  refine ⟨?_, ?_, ⟨x₀, by simp [ht]⟩, ?_, fun x hx ↦ ?_⟩
  · rw [openEllipsoidWulff_eq_preimage]
    exact isOpen_ball.preimage (ellipsoidHomeomorph x₀).continuous
  · refine (isBounded_closedBall (x := x₀) (r := 2 * t)).subset fun y hy ↦ ?_
    rw [mem_openEllipsoidWulff, dualNorm_anisotropicEllipsoidNorm_eq_norm_diagOp] at hy
    rw [mem_closedBall, dist_eq_norm]
    have hle : ‖y - x₀‖ ^ 2 ≤ (2 * ‖diagOp 1 (1 / 2) (y - x₀)‖) ^ 2 := by
      rw [euc2_norm_sq, mul_pow, euc2_norm_sq, diagOp_apply_zero, diagOp_apply_one]
      nlinarith [sq_nonneg ((y - x₀) 0)]
    nlinarith [norm_nonneg (y - x₀), norm_nonneg (diagOp 1 (1 / 2) (y - x₀))]
  · rw [openEllipsoidWulff_eq_preimage, ← (ellipsoidHomeomorph x₀).image_symm]
    exact (convex_ball 0 t).isPreconnected.image _
      (ellipsoidHomeomorph x₀).symm.continuous.continuousOn
  · rcases openEllipsoidWulff_defining_fn x₀ ht hx with ⟨hcd, hΩ, hfr, _, hgrad_ne⟩
    exact ⟨univ, isOpen_univ, mem_univ x, _, hcd, hΩ, hfr, hgrad_ne⟩

private lemma gradient_anisotropicEllipsoidNorm_of_ne_zero {ξ : Euc[2]} (hξ : ξ ≠ 0) :
    gradient anisotropicEllipsoidNorm ξ =
      (anisotropicEllipsoidNorm ξ)⁻¹ • diagOp 1 4 ξ := by
  have hFpos : 0 < anisotropicEllipsoidNorm ξ :=
    isAnisotropicNorm_anisotropicEllipsoidNorm.pos_of_ne_zero hξ
  have hsq : HasFDerivAt (fun z : Euc[2] ↦ ‖diagOp 1 2 z‖ ^ 2)
      (InnerProductSpace.toDual ℝ Euc[2] ((2 : ℝ) • diagOp 1 4 ξ)) ξ := by
    refine ((diagOp 1 2).hasFDerivAt (x := ξ)).norm_sq.congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, euc2_inner,
      PiLp.smul_apply, diagOp_apply_zero, diagOp_apply_one]
    norm_num; ring
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr
      fun h0 ↦ hξ ((diagOp_eq_zero_iff one_ne_zero two_ne_zero ξ).mp h0)))).comp_hasFDerivAt ξ hsq
  change HasFDerivAt (fun z ↦ Real.sqrt (‖diagOp 1 2 z‖ ^ 2)) _ ξ at hcomp
  rw [show (fun z : Euc[2] ↦ Real.sqrt (‖diagOp 1 2 z‖ ^ 2)) = anisotropicEllipsoidNorm from
      funext fun z ↦ by rw [Real.sqrt_sq (norm_nonneg _), anisotropicEllipsoidNorm_eq_norm_diagOp],
    Real.sqrt_sq (norm_nonneg _), ← anisotropicEllipsoidNorm_eq_norm_diagOp] at hcomp
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hcomp using 1; ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  field_simp [hFpos.ne']

/-- For every center `x₀ ∈ ℝ²` and `t > 0`, `openEllipsoidWulff x₀ t` has constant anisotropic mean
curvature `1 / t` with respect to `anisotropicEllipsoidNorm`. -/
theorem exists_hasAnisotropicMeanCurvature_openEllipsoidWulff
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    ∃ ν, HasAnisotropicMeanCurvature 1 anisotropicEllipsoidNorm
      (openEllipsoidWulff x₀ t) ν (fun _ ↦ 1 / t) := by
  let g : Euc[2] → Euc[2] := fun y ↦ diagOp 1 (1 / 4) (y - x₀)
  let ν : Euc[2] → Euc[2] := fun y ↦ ‖g y‖⁻¹ • g y
  have hg_ne : ∀ {y : Euc[2]}, y ≠ x₀ → g y ≠ 0 := fun {y} hy h0 ↦
    hy (sub_eq_zero.mp ((diagOp_eq_zero_iff one_ne_zero (by norm_num) (y - x₀)).mp h0))
  have hν_unit : ∀ {y : Euc[2]}, y ≠ x₀ → ‖ν y‖ = 1 := fun {y} hy ↦ by
    have hp : 0 < ‖g y‖ := norm_pos_iff.mpr (hg_ne hy)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hfr_ne : ∀ {x : Euc[2]}, x ∈ frontier (openEllipsoidWulff x₀ t) → x ≠ x₀ :=
    fun {x} hx hEq ↦ by
      rw [frontier_openEllipsoidWulff x₀ ht, Set.mem_ofPred_eq, hEq, sub_self, map_zero,
        norm_zero] at hx
      exact ht.ne hx
  have hν_out : IsOutwardUnitNormal (openEllipsoidWulff x₀ t) ν := by
    rw [isOutwardUnitNormal_iff]; intro x hx
    have hx_ne : x ≠ x₀ := hfr_ne hx
    have hgn : 0 < ‖g x‖ := norm_pos_iff.mpr (hg_ne hx_ne)
    rcases openEllipsoidWulff_defining_fn x₀ ht hx with ⟨hcd, hΩ, hfr, hgrad, hgrad_ne⟩
    refine ⟨hν_unit hx_ne, univ, isOpen_univ, mem_univ x, _, hcd, hΩ, hfr, hgrad_ne, ?_⟩
    have hgx : diagOp 1 (1 / 4) (x - x₀) = g x := rfl
    rw [hgrad.gradient, hgx, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, smul_smul]
    dsimp [ν]; congr 1; field_simp [hgn.ne']
  refine ⟨ν, hν_out, fun x hx ↦ ?_⟩
  have hx_ne : x ≠ x₀ := hfr_ne hx
  have hx_t : ‖diagOp 1 (1 / 2) (x - x₀)‖ = t := by
    rwa [frontier_openEllipsoidWulff x₀ ht] at hx
  have hgn : 0 < ‖g x‖ := norm_pos_iff.mpr (hg_ne hx_ne)
  let U : Set Euc[2] := {x₀}ᶜ
  have hg_cd : ContDiffOn ℝ 1 g U :=
    ((diagOp 1 (1 / 4)).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hν_cd : ContDiffOn ℝ 1 ν U :=
    ((hg_cd.norm ℝ fun _ hy ↦ hg_ne hy).inv fun _ hy ↦ norm_ne_zero_iff.mpr (hg_ne hy)).smul hg_cd
  let Ψ : Euc[2] → Euc[2] := fun y ↦ ‖diagOp 1 (1 / 2) (y - x₀)‖⁻¹ • (y - x₀)
  have hCH_eq : ∀ y ∈ U, gradient anisotropicEllipsoidNorm (ν y) = Ψ y := fun y hy ↦ by
    have hν_ne : ν y ≠ 0 := fun h0 ↦ by have h1 := hν_unit hy; simp [h0] at h1
    have hgn_y : 0 < ‖g y‖ := norm_pos_iff.mpr (hg_ne hy)
    rw [gradient_anisotropicEllipsoidNorm_of_ne_zero hν_ne]
    have hFν : anisotropicEllipsoidNorm (ν y) = ‖g y‖⁻¹ * ‖diagOp 1 (1 / 2) (y - x₀)‖ := by
      dsimp [ν, g]
      rw [isAnisotropicNorm_anisotropicEllipsoidNorm.map_smul_of_nonneg (inv_nonneg.mpr hgn_y.le),
        anisotropicEllipsoidNorm_eq_norm_diagOp, diagOp_comp_apply, mul_one,
        show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    have hAν : diagOp 1 4 (ν y) = ‖g y‖⁻¹ • (y - x₀) := by
      dsimp [ν, g]
      rw [map_smul, diagOp_comp_apply, mul_one,
        show (4 : ℝ) * (1 / 4) = 1 by norm_num, diagOp_one_one]
    rw [hFν, hAν, smul_smul]; dsimp [Ψ]; congr 1; field_simp [hgn_y.ne']
  have hCH_ev : (fun y ↦ gradient anisotropicEllipsoidNorm (ν y)) =ᶠ[𝓝 x] Ψ :=
    Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hx_ne) hCH_eq
  have hd_norm : HasFDerivAt (fun z ↦ ‖diagOp 1 (1 / 2) (z - x₀)‖)
      (t⁻¹ • InnerProductSpace.toDual ℝ Euc[2] (g x)) x := by
    have hcomp := (Real.hasDerivAt_sqrt (by rw [hx_t]; exact pow_ne_zero 2 ht.ne')).comp_hasFDerivAt
      x (hasFDerivAt_ellipsoidDualSq x₀ x)
    change HasFDerivAt (fun z ↦ Real.sqrt (‖diagOp 1 (1 / 2) (z - x₀)‖ ^ 2)) _ x at hcomp
    rw [show (fun z : Euc[2] ↦ Real.sqrt (‖diagOp 1 (1 / 2) (z - x₀)‖ ^ 2)) =
        fun z ↦ ‖diagOp 1 (1 / 2) (z - x₀)‖ from funext fun _ ↦ Real.sqrt_sq (norm_nonneg _),
      hx_t, Real.sqrt_sq ht.le] at hcomp
    convert hcomp using 1; ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      smul_eq_mul, g]
    field_simp [ht.ne']
  have hd_inv : HasFDerivAt (fun z ↦ ‖diagOp 1 (1 / 2) (z - x₀)‖⁻¹)
      (-(t ^ 3)⁻¹ • InnerProductSpace.toDual ℝ Euc[2] (g x)) x := by
    have hcomp := (hasDerivAt_inv (by rw [hx_t]; exact ht.ne')).comp_hasFDerivAt x hd_norm
    change HasFDerivAt (fun z ↦ ‖diagOp 1 (1 / 2) (z - x₀)‖⁻¹) _ x at hcomp
    rw [hx_t] at hcomp; convert hcomp using 1; ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    field_simp [ht.ne']
  have hd_Ψ : HasFDerivAt Ψ
      ((-(t ^ 3)⁻¹ • InnerProductSpace.toDual ℝ Euc[2] (g x)).smulRight (x - x₀) +
        t⁻¹ • ContinuousLinearMap.id ℝ Euc[2]) x := by
    have hprod := hd_inv.smul ((hasFDerivAt_id x).sub_const x₀)
    change HasFDerivAt Ψ _ x at hprod; rw [hx_t] at hprod
    exact hprod.congr_fderiv (add_comm _ _)
  have hgz : inner ℝ (g x) (x - x₀) = t ^ 2 := by
    calc inner ℝ (g x) (x - x₀) = ‖diagOp 1 (1 / 2) (x - x₀)‖ ^ 2 := by
          simp only [g, euc2_inner, euc2_norm_sq, diagOp_apply_zero, diagOp_apply_one]; ring
      _ = t ^ 2 := by rw [hx_t]
  have hgν : inner ℝ (g x) (ν x) = ‖g x‖ := by
    dsimp [ν]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hgn.ne']
  have hzν : inner ℝ (x - x₀) (ν x) = ‖g x‖⁻¹ * t ^ 2 := by
    dsimp [ν]; rw [real_inner_smul_right, real_inner_comm, hgz]
  refine ⟨U, isOpen_compl_singleton, hx_ne, ν, hν_cd, fun _ _ ↦ rfl,
    fun y hy h0 ↦ by have h1 := hν_unit hy; simp [h0] at h1, ?_⟩
  rw [hCH_ev.fderiv_eq, hd_Ψ.fderiv, Fin.sum_univ_two]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, smul_eq_mul]
  have he₀_sq : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have he₁_sq : inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have hν_sq : inner ℝ (ν x) (ν x) = 1 := by rw [real_inner_self_eq_norm_sq, hν_unit hx_ne, one_pow]
  have hsum_gz : inner ℝ (g x) (EuclideanSpace.single (0 : Fin 2) 1) *
        inner ℝ (x - x₀) (EuclideanSpace.single (0 : Fin 2) 1) +
      inner ℝ (g x) (EuclideanSpace.single (1 : Fin 2) 1) *
        inner ℝ (x - x₀) (EuclideanSpace.single (1 : Fin 2) 1) = t ^ 2 := by
    rw [← hgz]; simp [euc2_inner]
  rw [he₀_sq, he₁_sq, hν_sq, hgν, hzν, ← mul_assoc (-(t ^ 3)⁻¹ * ‖g x‖),
    mul_inv_cancel_right₀ hgn.ne', one_div]
  linear_combination (t ^ 3)⁻¹ * hsum_gz

end EllipsoidWitness

end HypersurfaceRigidity
