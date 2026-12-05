module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.MeasureTheory.Function.Campanato

import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Upper Half-Space Geometry, Campanato Spaces, and Poisson / Heat Extensions

This module defines coordinate-free upper half-space geometry, harmonic and caloric operators,
square Campanato and `Q_β` seminorms, and Poisson and heat extensions on finite-dimensional real
inner product spaces.

## Main declarations

* `MeasureTheory.upperHalfSpaceSet`, `MeasureTheory.toUpperHalfSpace`,
  `MeasureTheory.IsHarmonicOnUpperHalfSpace`, `MeasureTheory.spatialGradNormSq`,
  `MeasureTheory.totalGradNormSq`, `MeasureTheory.IsCaloricOnUpperHalfSpace`,
  `MeasureTheory.totalGradNormSq_eq_spatial_add_time`.
* `MeasureTheory.squareCampanatoSeminorm`, `MeasureTheory.MemSquareCampanato`,
  `MeasureTheory.qSpaceSeminorm`, `MeasureTheory.MemQSpace`.
* `MeasureTheory.poissonKernel`, `MeasureTheory.integral_poissonKernel`,
  `MeasureTheory.poissonExtension`, `MeasureTheory.heatExtension`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped Convolution ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

private lemma ennrpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma norm_fderiv_const_mul_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (g : F → ℝ) (x : F) :
    ‖fderiv ℝ (fun y ↦ c * g y) x‖ ^ 2 = c ^ 2 * ‖fderiv ℝ g x‖ ^ 2 := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hg : DifferentiableAt ℝ g x
  · have h1 : fderiv ℝ (fun y ↦ c * g y) x = c • fderiv ℝ g x :=
      (hg.hasFDerivAt.const_smul c).fderiv
    rw [h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ c * g y) x := fun h ↦ hg <| by
      simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hg]; simp

private lemma toLp_pair_eq_add_fst {E : Type*} [AddCommGroup E] (y : E) (t : ℝ) :
    WithLp.toLp 2 (y, t) = WithLp.toLp 2 (y, (0 : ℝ)) + WithLp.toLp 2 ((0 : E), t) := by
  apply (WithLp.equiv 2 (E × ℝ)).injective; ext <;> simp

private lemma toLp_pair_eq_add_snd {E : Type*} [AddCommGroup E] (x : E) (s : ℝ) :
    WithLp.toLp 2 (x, s) = WithLp.toLp 2 (x, (0 : ℝ)) + WithLp.toLp 2 ((0 : E), s) := by
  apply (WithLp.equiv 2 (E × ℝ)).injective; ext <;> simp

/-! ### 1. Upper half-space geometry and differential operators (`sec:uhc-defs`) -/

section Geometry

/-- The open upper half-space `E × (0, ∞)` inside the `L²` product `WithLp 2 (E × ℝ)`. -/
def upperHalfSpaceSet (E : Type*) : Set (WithLp 2 (E × ℝ)) := {z | 0 < z.snd}

theorem upperHalfSpaceSet_def (E : Type*) :
    upperHalfSpaceSet E = {z : WithLp 2 (E × ℝ) | 0 < z.snd} := rfl

@[simp, grind =] theorem mem_upperHalfSpaceSet_iff {E : Type*} {z : WithLp 2 (E × ℝ)} :
    z ∈ upperHalfSpaceSet E ↔ 0 < z.snd := Iff.rfl

/-- The upper half-space is open in `WithLp 2 (E × ℝ)`. -/
theorem isOpen_upperHalfSpaceSet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsOpen (upperHalfSpaceSet E) :=
  isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous

/-- Uncurrying a function `u : E → ℝ → ℝ` onto `WithLp 2 (E × ℝ)`. -/
def toUpperHalfSpace {E : Type*} (u : E → ℝ → ℝ) (z : WithLp 2 (E × ℝ)) : ℝ := u z.fst z.snd

@[simp, grind =] theorem toUpperHalfSpace_apply {E : Type*} (u : E → ℝ → ℝ)
    (z : WithLp 2 (E × ℝ)) : toUpperHalfSpace u z = u z.fst z.snd := rfl

@[simp, grind =] theorem toUpperHalfSpace_zero {E : Type*} :
    toUpperHalfSpace (0 : E → ℝ → ℝ) = 0 := rfl

@[simp] theorem toUpperHalfSpace_const {E : Type*} (c : ℝ) :
    toUpperHalfSpace (fun (_ : E) (_ : ℝ) ↦ c) = fun _ ↦ c := rfl

@[simp, grind =] theorem toUpperHalfSpace_add {E : Type*} (u v : E → ℝ → ℝ) :
    toUpperHalfSpace (u + v) = toUpperHalfSpace u + toUpperHalfSpace v := rfl

@[simp, grind =] theorem toUpperHalfSpace_smul {E : Type*} (c : ℝ) (u : E → ℝ → ℝ) :
    toUpperHalfSpace (c • u) = c • toUpperHalfSpace u := rfl

@[simp, grind =] theorem toUpperHalfSpace_neg {E : Type*} (u : E → ℝ → ℝ) :
    toUpperHalfSpace (-u) = -toUpperHalfSpace u := rfl

@[simp, grind =] theorem toUpperHalfSpace_sub {E : Type*} (u v : E → ℝ → ℝ) :
    toUpperHalfSpace (u - v) = toUpperHalfSpace u - toUpperHalfSpace v := rfl

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared Euclidean norm of the spatial gradient `|∇_x u(x, t)|²`. -/
def spatialGradNormSq (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ := ‖fderiv ℝ (fun y ↦ u y t) x‖ ^ 2

theorem spatialGradNormSq_def (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    spatialGradNormSq u x t = ‖fderiv ℝ (fun y ↦ u y t) x‖ ^ 2 := rfl

theorem spatialGradNormSq_nonneg (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    0 ≤ spatialGradNormSq u x t := sq_nonneg _

theorem sqrt_spatialGradNormSq (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    Real.sqrt (spatialGradNormSq u x t) = ‖fderiv ℝ (fun y ↦ u y t) x‖ :=
  Real.sqrt_sq (norm_nonneg _)

@[simp] theorem spatialGradNormSq_zero (x : E) (t : ℝ) :
    spatialGradNormSq (0 : E → ℝ → ℝ) x t = 0 := by simp [spatialGradNormSq_def]

@[simp] theorem spatialGradNormSq_const (c : ℝ) (x : E) (t : ℝ) :
    spatialGradNormSq (fun (_ : E) (_ : ℝ) ↦ c) x t = 0 := by simp [spatialGradNormSq_def]

theorem spatialGradNormSq_const_mul (c : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    spatialGradNormSq (fun y s ↦ c * u y s) x t = c ^ 2 * spatialGradNormSq u x t :=
  norm_fderiv_const_mul_sq c (fun y ↦ u y t) x

theorem spatialGradNormSq_add_const (u : E → ℝ → ℝ) (c : ℝ) (x : E) (t : ℝ) :
    spatialGradNormSq (fun y s ↦ u y s + c) x t = spatialGradNormSq u x t := by
  simp only [spatialGradNormSq_def, fderiv_add_const]

/-- Squared Euclidean norm of the space-time gradient `|∇_{x, t} u(x, t)|²`. -/
def totalGradNormSq (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))‖ ^ 2

theorem totalGradNormSq_def (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    totalGradNormSq u x t = ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))‖ ^ 2 := rfl

theorem totalGradNormSq_nonneg (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    0 ≤ totalGradNormSq u x t := sq_nonneg _

theorem sqrt_totalGradNormSq (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    Real.sqrt (totalGradNormSq u x t) = ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))‖ :=
  Real.sqrt_sq (norm_nonneg _)

@[simp] theorem totalGradNormSq_zero (x : E) (t : ℝ) :
    totalGradNormSq (0 : E → ℝ → ℝ) x t = 0 := by simp [totalGradNormSq_def]

@[simp] theorem totalGradNormSq_const (c : ℝ) (x : E) (t : ℝ) :
    totalGradNormSq (fun (_ : E) (_ : ℝ) ↦ c) x t = 0 := by simp [totalGradNormSq_def]

theorem totalGradNormSq_const_mul (c : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    totalGradNormSq (fun y s ↦ c * u y s) x t = c ^ 2 * totalGradNormSq u x t :=
  norm_fderiv_const_mul_sq c (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))

theorem totalGradNormSq_add_const (u : E → ℝ → ℝ) (c : ℝ) (x : E) (t : ℝ) :
    totalGradNormSq (fun y s ↦ u y s + c) x t = totalGradNormSq u x t := by
  have hfun : toUpperHalfSpace (fun y s ↦ u y s + c) = fun z ↦ toUpperHalfSpace u z + c := rfl
  simp only [totalGradNormSq_def, hfun, fderiv_add_const]

private lemma contDiffAt_spatial_slice {u : E → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E)) (x : E) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun y ↦ u y t) x := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have h2 : ContDiffAt ℝ 2 (fun y : E ↦ WithLp.toLp 2 (y, t)) x := by
    rw [show (fun y : E ↦ WithLp.toLp 2 (y, t)) = fun y ↦ jx y + WithLp.toLp 2 ((0 : E), t) from
      funext fun y ↦ toLp_pair_eq_add_fst y t]
    exact jx.contDiff.contDiffAt.add contDiffAt_const
  exact (hu.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
    (show WithLp.toLp 2 (x, t) ∈ _ from ht))).comp x h2

private lemma differentiableAt_time_slice {u : E → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E)) (x : E) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ u x s) t := by
  let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E ℝ)
  have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) t := by
    rw [show (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) = fun s ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt s from
      funext fun s ↦ toLp_pair_eq_add_snd x s]
    exact (differentiableAt_const _).add jt.differentiableAt
  exact show DifferentiableAt ℝ (toUpperHalfSpace u ∘ fun s ↦ WithLp.toLp 2 (x, s)) t from
    ((hu.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (x, t) ∈ _ from ht))).differentiableAt (by norm_num)).comp t h2

variable [FiniteDimensional ℝ E]

/-- `totalGradNormSq u x t` is the squared norm of the Hilbert gradient at `(x, t)`. -/
theorem totalGradNormSq_eq_norm_gradient_sq (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    totalGradNormSq u x t = ‖gradient (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))‖ ^ 2 := by
  rw [totalGradNormSq_def, gradient, LinearIsometryEquiv.norm_map]

/-- **Pythagorean splitting**: `|∇_{x, t} u(x, t)|² = |∇_x u(x, t)|² + (∂_t u(x, t))²`. -/
theorem totalGradNormSq_eq_spatial_add_time {u : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hu : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))) :
    totalGradNormSq u x t = spatialGradNormSq u x t + (deriv (fun s ↦ u x s) t) ^ 2 := by
  set z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  set g : WithLp 2 (E × ℝ) := gradient (toUpperHalfSpace u) z
  have hg : ∀ v : WithLp 2 (E × ℝ), fderiv ℝ (toUpperHalfSpace u) z v = ⟪g, v⟫_ℝ := fun v ↦ by
    simp [g, gradient]
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hslice_x : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, t)) jx x := by
    have h1 := (jx.hasFDerivAt (x := x)).fun_add (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), t)) x)
    rw [show (fun y : E ↦ jx y + WithLp.toLp 2 ((0 : E), t)) = fun y ↦ WithLp.toLp 2 (y, t) from
      funext fun y ↦ (toLp_pair_eq_add_fst y t).symm] at h1; simpa using h1
  have hfx : fderiv ℝ (fun y ↦ u y t) x = InnerProductSpace.toDual ℝ E g.fst := by
    rw [show (fun y ↦ u y t) = toUpperHalfSpace u ∘ fun y ↦ WithLp.toLp 2 (y, t) from rfl,
      (hu.hasFDerivAt.comp x hslice_x).fderiv]
    ext v; simp [hg, jx]
  let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E ℝ)
  have hslice_t : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) (WithLp.toLp 2 ((0 : E), 1)) t := by
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) t).fun_add
      (jt.hasFDerivAt (x := t))).hasDerivAt
    rw [show (fun s : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt s) = fun s ↦ WithLp.toLp 2 (x, s) from
      funext fun s ↦ (toLp_pair_eq_add_snd x s).symm] at h1; simpa [jt] using h1
  have hft : deriv (fun s ↦ u x s) t = g.snd := by
    rw [show (fun s ↦ u x s) = toUpperHalfSpace u ∘ fun s ↦ WithLp.toLp 2 (x, s) from rfl,
      (hu.hasFDerivAt.comp_hasDerivAt t hslice_t).deriv, hg]; simp
  rw [totalGradNormSq_eq_norm_gradient_sq, show gradient (toUpperHalfSpace u) z = g from rfl,
    WithLp.prod_norm_sq_eq_of_L2, spatialGradNormSq_def, hfx, hft,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs]

/-- `u : E → ℝ → ℝ` is *harmonic on the upper half-space* if `toUpperHalfSpace u` is harmonic on
`upperHalfSpaceSet E`. -/
def IsHarmonicOnUpperHalfSpace (u : E → ℝ → ℝ) : Prop :=
  HarmonicOnNhd (toUpperHalfSpace u) (upperHalfSpaceSet E)

theorem isHarmonicOnUpperHalfSpace_def (u : E → ℝ → ℝ) :
    IsHarmonicOnUpperHalfSpace u = HarmonicOnNhd (toUpperHalfSpace u) (upperHalfSpaceSet E) := rfl

@[simp, grind =] theorem isHarmonicOnUpperHalfSpace_iff {u : E → ℝ → ℝ} :
    IsHarmonicOnUpperHalfSpace u ↔ HarmonicOnNhd (toUpperHalfSpace u) (upperHalfSpaceSet E) :=
  Iff.rfl

theorem isHarmonicOnUpperHalfSpace_zero : IsHarmonicOnUpperHalfSpace (0 : E → ℝ → ℝ) :=
  harmonicOnNhd_const (0 : ℝ)

theorem isHarmonicOnUpperHalfSpace_const (c : ℝ) :
    IsHarmonicOnUpperHalfSpace (fun (_ : E) (_ : ℝ) ↦ c) := harmonicOnNhd_const c

theorem IsHarmonicOnUpperHalfSpace.add {u v : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (hv : IsHarmonicOnUpperHalfSpace v) :
    IsHarmonicOnUpperHalfSpace (u + v) := HarmonicOnNhd.add hu hv

theorem IsHarmonicOnUpperHalfSpace.const_mul {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (c : ℝ) :
    IsHarmonicOnUpperHalfSpace (fun x t ↦ c * u x t) :=
  show HarmonicOnNhd (c • toUpperHalfSpace u) (upperHalfSpaceSet E) from HarmonicOnNhd.const_smul hu

theorem IsHarmonicOnUpperHalfSpace.neg {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u) :
    IsHarmonicOnUpperHalfSpace (-u) := HarmonicOnNhd.neg hu

theorem IsHarmonicOnUpperHalfSpace.sub {u v : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) (hv : IsHarmonicOnUpperHalfSpace v) :
    IsHarmonicOnUpperHalfSpace (u - v) := HarmonicOnNhd.sub hu hv

/-- `u : E → ℝ → ℝ` is *caloric on the upper half-space* if `toUpperHalfSpace u` is `C²` on
`upperHalfSpaceSet E` and satisfies `∂_t u(x, t) = Δ_x u(x, t)` for all `x : E` and `t > 0`. -/
def IsCaloricOnUpperHalfSpace (u : E → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E) ∧
    ∀ (x : E) {t : ℝ}, 0 < t → deriv (fun s ↦ u x s) t = Δ (fun y ↦ u y t) x

theorem isCaloricOnUpperHalfSpace_def (u : E → ℝ → ℝ) :
    IsCaloricOnUpperHalfSpace u =
      (ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E) ∧
        ∀ (x : E) {t : ℝ}, 0 < t → deriv (fun s ↦ u x s) t = Δ (fun y ↦ u y t) x) := rfl

@[simp, grind =] theorem isCaloricOnUpperHalfSpace_iff {u : E → ℝ → ℝ} :
    IsCaloricOnUpperHalfSpace u ↔
      ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E) ∧
        ∀ (x : E) {t : ℝ}, 0 < t → deriv (fun s ↦ u x s) t = Δ (fun y ↦ u y t) x := Iff.rfl

theorem isCaloricOnUpperHalfSpace_zero : IsCaloricOnUpperHalfSpace (0 : E → ℝ → ℝ) :=
  ⟨contDiffOn_const, fun _ _ _ ↦ by simp⟩

theorem isCaloricOnUpperHalfSpace_const (c : ℝ) :
    IsCaloricOnUpperHalfSpace (fun (_ : E) (_ : ℝ) ↦ c) :=
  ⟨contDiffOn_const, fun _ _ _ ↦ by simp⟩

theorem IsCaloricOnUpperHalfSpace.add {u v : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) (hv : IsCaloricOnUpperHalfSpace v) :
    IsCaloricOnUpperHalfSpace (u + v) := by
  refine ⟨hu.1.add hv.1, fun x {t} ht ↦ ?_⟩
  change deriv (fun s ↦ u x s + v x s) t = Δ ((fun y ↦ u y t) + (fun y ↦ v y t)) x
  rw [deriv_fun_add (differentiableAt_time_slice hu.1 x ht) (differentiableAt_time_slice hv.1 x ht),
    (contDiffAt_spatial_slice hu.1 x ht).laplacian_add (contDiffAt_spatial_slice hv.1 x ht),
    hu.2 x ht, hv.2 x ht]

theorem IsCaloricOnUpperHalfSpace.const_mul {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) (c : ℝ) :
    IsCaloricOnUpperHalfSpace (fun x t ↦ c * u x t) := by
  refine ⟨contDiffOn_const.mul hu.1, fun x {t} ht ↦ ?_⟩
  rw [deriv_const_mul c (differentiableAt_time_slice hu.1 x ht), hu.2 x ht]
  simpa [Pi.smul_def, smul_eq_mul] using
    (laplacian_smul c (contDiffAt_spatial_slice hu.1 x ht)).symm

theorem IsCaloricOnUpperHalfSpace.neg {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u) :
    IsCaloricOnUpperHalfSpace (-u) := by
  rw [show -u = fun x t ↦ (-1 : ℝ) * u x t by ext x t; simp]; exact hu.const_mul (-1)

theorem IsCaloricOnUpperHalfSpace.sub {u v : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) (hv : IsCaloricOnUpperHalfSpace v) :
    IsCaloricOnUpperHalfSpace (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

end Operators
end Geometry

/-! ### 2. Square Campanato, `Q_β`, and Poisson / Heat extensions
(`def:uhc-campanato-qspace`, `def:uhc-kernels-extensions`) -/

section PoissonKernelBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Poisson kernel** `P_t(x) = Γ((n + 1)/2) π^{-(n + 1)/2} t (‖x‖² + t²)^{-(n + 1)/2}`. -/
def poissonKernel (t : ℝ) (x : E) : ℝ :=
  Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) * Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) * t *
    (‖x‖ ^ 2 + t ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2))

theorem poissonKernel_def (t : ℝ) (x : E) :
    poissonKernel t x =
      Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) * Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) * t *
        (‖x‖ ^ 2 + t ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) := rfl

/-- Positivity of the Poisson kernel at positive height `t > 0`. -/
theorem poissonKernel_pos {t : ℝ} (ht : 0 < t) (x : E) : 0 < poissonKernel t x := by
  rw [poissonKernel_def]
  have hΓ : 0 < Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) := Real.rpow_pos_of_pos Real.pi_pos _
  have hden : 0 < (‖x‖ ^ 2 + t ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

@[simp] theorem poissonKernel_neg (t : ℝ) (x : E) : poissonKernel t (-x) = poissonKernel t x := by
  simp [poissonKernel_def]

/-- **Dilation scaling of the Poisson kernel**: `P_t(x) = t^{-n} P_1(t⁻¹ • x)` for `t > 0`. -/
theorem poissonKernel_scaling {t : ℝ} (ht : 0 < t) (x : E) :
    poissonKernel t x = t ^ (-(finrank ℝ E : ℝ)) * poissonKernel 1 (t⁻¹ • x) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hnorm : ‖t⁻¹ • x‖ ^ 2 + 1 ^ 2 = (t ^ 2)⁻¹ * (‖x‖ ^ 2 + t ^ 2) := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht, mul_pow, inv_pow]; field_simp
  have ht2 : (t ^ 2)⁻¹ ^ (-((n + 1) / 2)) = t ^ (n + 1) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; congr 1; ring
  have htpow : t ^ (-n) * t ^ (n + 1) = t := by
    rw [← Real.rpow_add ht]; ring_nf; exact Real.rpow_one t
  rw [poissonKernel_def, poissonKernel_def, hnorm,
    Real.mul_rpow (by positivity) (by positivity), ht2]
  calc Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2)) * t *
        (‖x‖ ^ 2 + t ^ 2) ^ (-((n + 1) / 2))
    _ = Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2)) *
          (t ^ (-n) * t ^ (n + 1)) * (‖x‖ ^ 2 + t ^ 2) ^ (-((n + 1) / 2)) := by rw [htpow]
    _ = t ^ (-n) * (Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2)) * 1 *
          (t ^ (n + 1) * (‖x‖ ^ 2 + t ^ 2) ^ (-((n + 1) / 2)))) := by ring

end PoissonKernelBasic

section CampanatoAndKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **square Campanato seminorm** `‖f‖_{ℒ_{2, n + 2α}}` on `E`: the square root of
`TauCeti.MeasureTheory.campanatoSeminormPow volume Set.univ 2 (finrank ℝ E + 2 * α) f`. -/
def squareCampanatoSeminorm (α : ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  (TauCeti.MeasureTheory.campanatoSeminormPow (volume : Measure E) Set.univ 2
    ((finrank ℝ E : ℝ) + 2 * α) f) ^ (1 / 2 : ℝ)

theorem squareCampanatoSeminorm_def (α : ℝ) (f : E → ℝ) :
    squareCampanatoSeminorm α f =
      (TauCeti.MeasureTheory.campanatoSeminormPow (volume : Measure E) Set.univ 2
        ((finrank ℝ E : ℝ) + 2 * α) f) ^ (1 / 2 : ℝ) := rfl

theorem squareCampanatoSeminorm_sq (α : ℝ) (f : E → ℝ) :
    squareCampanatoSeminorm α f ^ 2 =
      TauCeti.MeasureTheory.campanatoSeminormPow (volume : Measure E) Set.univ 2
        ((finrank ℝ E : ℝ) + 2 * α) f := ennrpow_half_sq _

theorem le_squareCampanatoSeminorm_sq {α : ℝ} {f : E → ℝ} (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-((finrank ℝ E : ℝ) + 2 * α))) *
      ∫⁻ y in closedBall x₀ r, ‖f y - ⨍ z in closedBall x₀ r, f z‖ₑ ^ (2 : ℝ) ≤
        squareCampanatoSeminorm α f ^ 2 := by
  rw [squareCampanatoSeminorm_sq]
  simpa using TauCeti.MeasureTheory.le_campanatoSeminormPow (μ := (volume : Measure E))
    (Ω := Set.univ) (p := 2) (lam := (finrank ℝ E : ℝ) + 2 * α) (f := f) (mem_univ x₀) hr

theorem squareCampanatoSeminorm_sq_le_iff {α : ℝ} {f : E → ℝ} {C : ℝ≥0∞} :
    squareCampanatoSeminorm α f ^ 2 ≤ C ↔
      ∀ (x₀ : E) (r : ℝ), 0 < r →
        ENNReal.ofReal (r ^ (-((finrank ℝ E : ℝ) + 2 * α))) *
          ∫⁻ y in closedBall x₀ r, ‖f y - ⨍ z in closedBall x₀ r, f z‖ₑ ^ (2 : ℝ) ≤ C := by
  rw [squareCampanatoSeminorm_sq, TauCeti.MeasureTheory.campanatoSeminormPow_le_iff]; simp

theorem squareCampanatoSeminorm_congr_ae {α : ℝ} {f g : E → ℝ} (h : f =ᵐ[volume] g) :
    squareCampanatoSeminorm α f = squareCampanatoSeminorm α g := by
  rw [squareCampanatoSeminorm_def, squareCampanatoSeminorm_def,
    TauCeti.MeasureTheory.campanatoSeminormPow_congr_ae (by simpa using h)]

@[simp] theorem squareCampanatoSeminorm_zero (α : ℝ) :
    squareCampanatoSeminorm α (0 : E → ℝ) = 0 := by
  rw [squareCampanatoSeminorm_def, TauCeti.MeasureTheory.campanatoSeminormPow_zero two_pos,
    ENNReal.zero_rpow_of_pos (by positivity)]

@[simp] theorem squareCampanatoSeminorm_const (α c : ℝ) :
    squareCampanatoSeminorm α (fun _ : E ↦ c) = 0 := by
  have hsq : squareCampanatoSeminorm α (fun _ : E ↦ c) ^ 2 ≤ 0 :=
    squareCampanatoSeminorm_sq_le_iff.mpr fun x₀ r hr ↦ by
      have havg : ⨍ _ in closedBall x₀ r, c = c :=
        setAverage_const (measure_closedBall_pos volume x₀ hr).ne' measure_closedBall_lt_top.ne c
      simp [havg, ENNReal.zero_rpow_of_pos two_pos]
  exact eq_zero_of_pow_eq_zero (le_antisymm hsq zero_le)

/-- Membership in the square Campanato space `ℒ_{2, n + 2α}(E)`. -/
def MemSquareCampanato (α : ℝ) (f : E → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ squareCampanatoSeminorm α f < ⊤

theorem memSquareCampanato_def (α : ℝ) (f : E → ℝ) :
    MemSquareCampanato α f = (LocallyIntegrable f volume ∧ squareCampanatoSeminorm α f < ⊤) := rfl

@[simp, grind =] theorem memSquareCampanato_iff {α : ℝ} {f : E → ℝ} :
    MemSquareCampanato α f ↔ LocallyIntegrable f volume ∧ squareCampanatoSeminorm α f < ⊤ := Iff.rfl

theorem memSquareCampanato_zero (α : ℝ) : MemSquareCampanato α (0 : E → ℝ) :=
  ⟨locallyIntegrable_zero, by simp⟩

theorem memSquareCampanato_const (α c : ℝ) : MemSquareCampanato α (fun _ : E ↦ c) :=
  ⟨locallyIntegrable_const c, by simp⟩

theorem MemSquareCampanato.congr_ae {α : ℝ} {f g : E → ℝ}
    (hf : MemSquareCampanato α f) (h : f =ᵐ[volume] g) : MemSquareCampanato α g :=
  ⟨hf.1.congr h, squareCampanatoSeminorm_congr_ae h ▸ hf.2⟩

/-- The **`Q_β` seminorm** of `f : E → ℝ`:
`(sup_{x₀, r > 0} r^{2β - n} ∫_{B(x₀, r)} ∫_{B(x₀, r)} |f(x) - f(y)|² ‖x - y‖^{-(n + 2β)} dy dx)`
raised to the power `1 / 2`. -/
def qSpaceSeminorm (β : ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (2 * β - (finrank ℝ E : ℝ))) *
    ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
      ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * β)))) ^ (1 / 2 : ℝ)

theorem qSpaceSeminorm_def (β : ℝ) (f : E → ℝ) :
    qSpaceSeminorm β f =
      (⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (2 * β - (finrank ℝ E : ℝ))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * β)))) ^
        (1 / 2 : ℝ) := rfl

theorem qSpaceSeminorm_sq (β : ℝ) (f : E → ℝ) :
    qSpaceSeminorm β f ^ 2 =
      ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (2 * β - (finrank ℝ E : ℝ))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * β))) :=
  ennrpow_half_sq _

theorem le_qSpaceSeminorm_sq {β : ℝ} {f : E → ℝ} (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (2 * β - (finrank ℝ E : ℝ))) *
      ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
        ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * β))) ≤
      qSpaceSeminorm β f ^ 2 := by
  rw [qSpaceSeminorm_sq]; exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)

theorem qSpaceSeminorm_sq_le_iff {β : ℝ} {f : E → ℝ} {C : ℝ≥0∞} :
    qSpaceSeminorm β f ^ 2 ≤ C ↔
      ∀ (x₀ : E) (r : ℝ), 0 < r → ENNReal.ofReal (r ^ (2 * β - (finrank ℝ E : ℝ))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-((finrank ℝ E : ℝ) + 2 * β))) ≤ C := by
  simp only [qSpaceSeminorm_sq, iSup_le_iff]

@[simp] theorem qSpaceSeminorm_zero (β : ℝ) : qSpaceSeminorm β (0 : E → ℝ) = 0 := by
  simp [qSpaceSeminorm_def]

@[simp] theorem qSpaceSeminorm_const (β c : ℝ) : qSpaceSeminorm β (fun _ : E ↦ c) = 0 := by
  simp [qSpaceSeminorm_def]

theorem qSpaceSeminorm_congr_ae {β : ℝ} {f g : E → ℝ} (h : f =ᵐ[volume] g) :
    qSpaceSeminorm β f = qSpaceSeminorm β g := by
  rw [qSpaceSeminorm_def, qSpaceSeminorm_def]; congr 1
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ congrArg _ ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h] with y hy
  rw [hx, hy]

/-- Membership in the `Q_β(E)` space: locally integrable with finite `Q_β` seminorm. -/
def MemQSpace (β : ℝ) (f : E → ℝ) : Prop := LocallyIntegrable f volume ∧ qSpaceSeminorm β f < ⊤

theorem memQSpace_def (β : ℝ) (f : E → ℝ) :
    MemQSpace β f = (LocallyIntegrable f volume ∧ qSpaceSeminorm β f < ⊤) := rfl

@[simp, grind =] theorem memQSpace_iff {β : ℝ} {f : E → ℝ} :
    MemQSpace β f ↔ LocallyIntegrable f volume ∧ qSpaceSeminorm β f < ⊤ := Iff.rfl

theorem memQSpace_zero (β : ℝ) : MemQSpace β (0 : E → ℝ) := ⟨locallyIntegrable_zero, by simp⟩

theorem memQSpace_const (β c : ℝ) : MemQSpace β (fun _ : E ↦ c) :=
  ⟨locallyIntegrable_const c, by simp⟩

theorem MemQSpace.congr_ae {β : ℝ} {f g : E → ℝ}
    (hf : MemQSpace β f) (h : f =ᵐ[volume] g) : MemQSpace β g :=
  ⟨hf.1.congr h, qSpaceSeminorm_congr_ae h ▸ hf.2⟩

/-- Integrability of the Poisson kernel at positive height `t > 0`. -/
theorem integrable_poissonKernel {t : ℝ} (ht : 0 < t) : Integrable (poissonKernel t : E → ℝ) := by
  have hint := (TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) ht.ne'
    (lt_add_one (finrank ℝ E : ℝ))).const_mul (Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) *
      Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) * t)
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only; rw [poissonKernel_def, add_comm (t ^ 2), neg_div]

/-- **Unit mass of the Poisson kernel**: `∫ x : E, poissonKernel t x = 1` for `t > 0`. -/
@[simp] theorem integral_poissonKernel {t : ℝ} (ht : 0 < t) : ∫ x : E, poissonKernel t x = 1 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have h1 : ∫ x : E, poissonKernel 1 x = 1 := by
    have hfun : (poissonKernel 1 : E → ℝ) = fun x ↦
        (Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2))) *
          (1 + ‖x‖ ^ 2) ^ (-(n + 1) / 2) := by
      ext x; rw [poissonKernel_def, mul_one, one_pow, add_comm (‖x‖ ^ 2), neg_div]
    rw [hfun, integral_const_mul,
      TauCeti.integral_rpow_neg_one_add_norm_sq (V := E) (r := n + 1) (lt_add_one n)]
    have hsub : (n + 1 - n) / 2 = 1 / 2 := by ring
    have hπ : Real.pi ^ (n / 2) * Real.Gamma (1 / 2) = Real.pi ^ ((n + 1) / 2) := by
      rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    have hΓpos : Real.Gamma ((n + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hπinv : Real.pi ^ (-((n + 1) / 2)) * Real.pi ^ ((n + 1) / 2) = 1 := by
      rw [← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]
    rw [hsub, hπ]
    calc Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2)) *
          (Real.pi ^ ((n + 1) / 2) / Real.Gamma ((n + 1) / 2))
      _ = (Real.Gamma ((n + 1) / 2) / Real.Gamma ((n + 1) / 2)) *
            (Real.pi ^ (-((n + 1) / 2)) * Real.pi ^ ((n + 1) / 2)) := by ring
      _ = 1 := by rw [div_self hΓpos, hπinv, mul_one]
  rw [show (poissonKernel t : E → ℝ) = fun x ↦ t ^ (-n) * poissonKernel 1 (t⁻¹ • x) from
      funext (poissonKernel_scaling ht),
    integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E))
      (fun y : E ↦ poissonKernel 1 y) ht.le,
    h1, smul_eq_mul, mul_one, ← Real.rpow_natCast t, ← Real.rpow_add ht,
    neg_add_cancel, Real.rpow_zero]

/-- The **Poisson extension** `e^{-t√(-Δ)} f(x) = ∫_E P_t(x - y) f(y) dy`. -/
def poissonExtension (f : E → ℝ) (x : E) (t : ℝ) : ℝ := ∫ y : E, poissonKernel t (x - y) * f y

theorem poissonExtension_def (f : E → ℝ) (x : E) (t : ℝ) :
    poissonExtension f x t = ∫ y : E, poissonKernel t (x - y) * f y := rfl

@[simp] theorem poissonExtension_zero (x : E) (t : ℝ) :
    poissonExtension (0 : E → ℝ) x t = 0 := by simp [poissonExtension_def]

theorem poissonExtension_const {t : ℝ} (ht : 0 < t) (c : ℝ) (x : E) :
    poissonExtension (fun _ : E ↦ c) x t = c := by
  rw [poissonExtension_def, integral_mul_const,
    integral_sub_left_eq_self (fun y : E ↦ poissonKernel t y) volume x,
    integral_poissonKernel ht, one_mul]

theorem poissonExtension_smul (c : ℝ) (f : E → ℝ) (x : E) (t : ℝ) :
    poissonExtension (c • f) x t = c * poissonExtension f x t := by
  simp only [poissonExtension_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

theorem poissonExtension_add {f g : E → ℝ} {x : E} {t : ℝ}
    (hf : Integrable (fun y : E ↦ poissonKernel t (x - y) * f y))
    (hg : Integrable (fun y : E ↦ poissonKernel t (x - y) * g y)) :
    poissonExtension (f + g) x t = poissonExtension f x t + poissonExtension g x t := by
  simp only [poissonExtension_def, Pi.add_apply, mul_add]; exact integral_add hf hg

/-- The **heat extension** `e^{tΔ} f(x) = ∫_E K_t(x - y) f(y) dy`. -/
def heatExtension (f : E → ℝ) (x : E) (t : ℝ) : ℝ := ∫ y : E, TauCeti.heatKernel t (x - y) * f y

theorem heatExtension_def (f : E → ℝ) (x : E) (t : ℝ) :
    heatExtension f x t = ∫ y : E, TauCeti.heatKernel t (x - y) * f y := rfl

theorem heatExtension_eq_convolution (f : E → ℝ) (x : E) (t : ℝ) :
    heatExtension f x t = (TauCeti.heatKernel t ⋆ f) x := by
  rw [heatExtension_def, convolution_lsmul_swap]; simp only [smul_eq_mul]

@[simp] theorem heatExtension_zero (x : E) (t : ℝ) :
    heatExtension (0 : E → ℝ) x t = 0 := by simp [heatExtension_def]

theorem heatExtension_const {t : ℝ} (ht : 0 < t) (c : ℝ) (x : E) :
    heatExtension (fun _ : E ↦ c) x t = c := by
  rw [heatExtension_def, integral_mul_const,
    integral_sub_left_eq_self (fun y : E ↦ TauCeti.heatKernel t y) volume x,
    TauCeti.integral_heatKernel ht, one_mul]

theorem heatExtension_smul (c : ℝ) (f : E → ℝ) (x : E) (t : ℝ) :
    heatExtension (c • f) x t = c * heatExtension f x t := by
  simp only [heatExtension_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem heatExtension_add {f g : E → ℝ} {x : E} {t : ℝ}
    (hf : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * f y))
    (hg : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * g y)) :
    heatExtension (f + g) x t = heatExtension f x t + heatExtension g x t := by
  simp only [heatExtension_def, Pi.add_apply, mul_add]; exact integral_add hf hg

end CampanatoAndKernels

end MeasureTheory
