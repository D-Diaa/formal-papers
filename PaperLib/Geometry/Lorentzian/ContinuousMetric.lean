module

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Continuous Lorentzian Metrics and `C¹` Time Orientations

Intrinsic differential-geometric foundations for continuous (`C^0`) Lorentzian metrics and `C¹`
time orientations on smooth manifolds modelled on real normed spaces, following P. T. Chruściel and
J. D. E. Grant (*On Lorentzian causality with continuous metrics*, Class. Quantum Grav. 29 (2012),
145001), C. Sämann (*Global hyperbolicity for spacetimes with continuous metrics*, Ann. Henri
Poincaré 17 (2016), 1429--1455), and B. O'Neill (*Semi-Riemannian Geometry*, Academic Press, 1983).

## Main declarations

* `Lorentzian.ContinuousNondegenerateMetric`, `Lorentzian.ContinuousNondegenerateMetric.ofSmooth`,
  `Lorentzian.ContinuousNondegenerateMetric.signature`,
  `Lorentzian.ContinuousNondegenerateMetric.isLocallyConstant_signature`,
  `Lorentzian.ContinuousNondegenerateMetric.signature_eq`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.signature_eq`,
  `Lorentzian.ContinuousNondegenerateMetric.isLorentzian_ofSmooth_iff`.
* `Lorentzian.IsC0TimelikeVector`, `Lorentzian.IsC0CausalVector`, `Lorentzian.IsC0NullVector`,
  `Lorentzian.IsC0SpacelikeVector`, `Lorentzian.C1TimeOrientation`,
  `Lorentzian.C1TimeOrientation.ofSmooth`, `Lorentzian.C1TimeOrientation.neg`,
  `Lorentzian.IsC0FutureCausalVector`, `Lorentzian.IsC0FutureTimelikeVector`,
  `Lorentzian.IsC0PastCausalVector`, `Lorentzian.IsC0PastTimelikeVector`.
* `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.nonneg_of_ortho_timelike`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.pos_of_ortho_timelike`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.isC0FutureCausalVector_or_neg`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.apply_nonpos_of_isC0FutureCausalVector`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.apply_neg_of_isC0FutureTimelikeVector`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.isC0FutureCausalVector_add`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.isC0FutureTimelikeVector_add_left`,
  `Lorentzian.ContinuousNondegenerateMetric.IsLorentzian.isC0FutureTimelikeVector_add_right`,
  `Lorentzian.continuousAt_chartTriv_bilin`,
  `Lorentzian.exists_nhds_c0Chart_cone_bounds`.
* `Lorentzian.c0MinkowskiMetric2`, `Lorentzian.c0MinkowskiTimeOrientation2`,
  `Lorentzian.isLorentzian_c0MinkowskiMetric2`,
  `Lorentzian.isC0FutureCausalVector_c0Minkowski2_iff`,
  `Lorentzian.isC0FutureTimelikeVector_c0Minkowski2_iff`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold NNReal

namespace Lorentzian

/-! ### 1. Continuous Nondegenerate and Lorentzian Metrics -/

section MetricDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A continuous (`C^0`) field of symmetric nondegenerate real bilinear forms on the tangent bundle
of a smooth manifold `M`. -/
@[ext]
structure ContinuousNondegenerateMetric (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying `C^0` section of the tangent bilinear-form bundle. -/
  toContMDiffSection :
    Cₛ^0⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯
  /-- Symmetry of the bilinear form on every tangent space. -/
  symm (x : M) : (toContMDiffSection x).toBilinForm.IsSymm
  /-- Nondegeneracy of the bilinear form on every tangent space. -/
  nondegenerate (x : M) : (toContMDiffSection x).toBilinForm.Nondegenerate

end MetricDef

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ContinuousNondegenerateMetric

instance : CoeFun (ContinuousNondegenerateMetric I M) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ where
  coe g := g.toContMDiffSection

/-- Evaluation of a continuous nondegenerate metric is symmetric in its tangent arguments. -/
theorem apply_comm (g : ContinuousNondegenerateMetric I M) (x : M) (v w : TangentSpace I x) :
    g x v w = g x w v := (g.symm x).eq v w

/-- The underlying section of bilinear forms is `C^0` manifold-differentiable. -/
theorem contMDiff (g : ContinuousNondegenerateMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) := g.toContMDiffSection.contMDiff

/-- The underlying section of bilinear forms is continuous into the total space. -/
theorem continuous (g : ContinuousNondegenerateMetric I M) :
    Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) := g.contMDiff.continuous

/-- Every smooth nondegenerate metric defines a continuous nondegenerate metric. -/
def ofSmooth (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContinuousNondegenerateMetric I M where
  toContMDiffSection := ⟨fun x ↦ g x, g.contMDiff.of_le (by simp)⟩
  symm := g.symm
  nondegenerate := g.nondegenerate

@[simp]
theorem ofSmooth_apply (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) : ofSmooth g x = g x := by rfl

/-- The inertia signature `(sigPos, sigNeg)` of a continuous nondegenerate metric at `x`. -/
def signature (g : ContinuousNondegenerateMetric I M) (x : M) : ℕ × ℕ :=
  (_root_.sigPos (g x).toBilinForm.toQuadraticMap, _root_.sigNeg (g x).toBilinForm.toQuadraticMap)

@[simp]
theorem signature_fst (g : ContinuousNondegenerateMetric I M) (x : M) :
    (g.signature x).1 = _root_.sigPos (g x).toBilinForm.toQuadraticMap := by rfl

@[simp]
theorem signature_snd (g : ContinuousNondegenerateMetric I M) (x : M) :
    (g.signature x).2 = _root_.sigNeg (g x).toBilinForm.toQuadraticMap := by rfl

/-- On a finite-dimensional smooth manifold, the signature of a continuous nondegenerate metric is
locally constant. -/
theorem isLocallyConstant_signature [FiniteDimensional ℝ E]
    (g : ContinuousNondegenerateMetric I M) : IsLocallyConstant g.signature :=
  TauCeti.Manifold.isLocallyConstant_sigPos_sigNeg_of_continuous
    (q := fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) g.continuous g.symm g.nondegenerate

/-- On a preconnected finite-dimensional manifold, a continuous nondegenerate metric has constant
signature. -/
theorem signature_eq [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (g : ContinuousNondegenerateMetric I M) (x y : M) : g.signature x = g.signature y :=
  g.isLocallyConstant_signature.apply_eq_of_preconnectedSpace x y

@[simp]
theorem signature_ofSmooth (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) : (ofSmooth g).signature x = g.signature x :=
  Prod.ext (by rw [signature_fst, TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
    ofSmooth_apply]) (by rw [signature_snd,
      TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, ofSmooth_apply])

/-- A continuous nondegenerate metric `g` is **Lorentzian** if its negative inertia index equals `1`
at every point of `M`. -/
def IsLorentzian (g : ContinuousNondegenerateMetric I M) : Prop :=
  ∀ x : M, (g.signature x).2 = 1

theorem isLorentzian_def (g : ContinuousNondegenerateMetric I M) :
    g.IsLorentzian ↔ ∀ x : M, (g.signature x).2 = 1 := Iff.rfl

@[simp, grind =]
theorem isLorentzian_iff (g : ContinuousNondegenerateMetric I M) :
    g.IsLorentzian ↔ ∀ x : M, (g.signature x).2 = 1 := Iff.rfl

/-- On a preconnected finite-dimensional manifold, negative inertia index `1` at a single point
implies that the continuous nondegenerate metric is Lorentzian everywhere. -/
theorem isLorentzian_of_signature_snd_eq_one [FiniteDimensional ℝ E] [PreconnectedSpace M]
    {g : ContinuousNondegenerateMetric I M} {x₀ : M} (hx₀ : (g.signature x₀).2 = 1) :
    g.IsLorentzian := fun x ↦ by rw [g.signature_eq x x₀, hx₀]

/-- For a continuous Lorentzian metric, the full pointwise signature is `(dim E - 1, 1)` and
`1 ≤ dim E`. -/
theorem IsLorentzian.signature_eq {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (x : M) :
    g.signature x = (Module.finrank ℝ E - 1, 1) ∧ 1 ≤ Module.finrank ℝ E := by
  have hndQ : (g x).toBilinForm.toQuadraticMap.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (g x).toBilinForm.toQuadraticMap hndQ
  have hneg : _root_.sigNeg (g x).toBilinForm.toQuadraticMap = 1 := hg x
  have hrank : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hneg, hrank] at hsum
  exact ⟨Prod.ext (by rw [signature_fst]; omega) hneg, by omega⟩

/-- A smooth metric on a manifold of dimension `n + 1` is Lorentzian of spatial dimension `n` if
and only if its underlying continuous metric is Lorentzian. -/
theorem isLorentzian_ofSmooth_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) :
    TauCeti.Manifold.IsLorentzianMetric n g ↔ (ofSmooth g).IsLorentzian := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff, isLorentzian_iff]
  refine ⟨fun hg x ↦ by rw [signature_ofSmooth, hg x], fun hg x ↦ ?_⟩
  have h := (ContinuousNondegenerateMetric.IsLorentzian.signature_eq hg x).1
  rwa [signature_ofSmooth, hn, Nat.add_sub_cancel] at h

end ContinuousNondegenerateMetric

/-! ### 2. Pointwise Causal Character and `C¹` Time Orientations -/

/-- A tangent vector `v` at `x` is **timelike** for `g` if `g x v v < 0`. -/
def IsC0TimelikeVector (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : Prop := g x v v < 0

/-- A tangent vector `v` at `x` is **causal** for `g` if `g x v v ≤ 0` and `v ≠ 0`. -/
def IsC0CausalVector (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : Prop := g x v v ≤ 0 ∧ v ≠ 0

/-- A tangent vector `v` at `x` is **null** (lightlike) for `g` if `g x v v = 0` and `v ≠ 0`. -/
def IsC0NullVector (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : Prop := g x v v = 0 ∧ v ≠ 0

/-- A tangent vector `v` at `x` is **spacelike** for `g` if `0 < g x v v`. -/
def IsC0SpacelikeVector (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : Prop := 0 < g x v v

theorem isC0TimelikeVector_def (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0TimelikeVector g x v ↔ g x v v < 0 := Iff.rfl

theorem isC0CausalVector_def (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0CausalVector g x v ↔ g x v v ≤ 0 ∧ v ≠ 0 := Iff.rfl

theorem isC0NullVector_def (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0NullVector g x v ↔ g x v v = 0 ∧ v ≠ 0 := Iff.rfl

theorem isC0SpacelikeVector_def (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0SpacelikeVector g x v ↔ 0 < g x v v := Iff.rfl

@[simp, grind =]
theorem isC0TimelikeVector_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0TimelikeVector g x v ↔ g x v v < 0 := Iff.rfl

@[simp, grind =]
theorem isC0CausalVector_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0CausalVector g x v ↔ g x v v ≤ 0 ∧ v ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isC0NullVector_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0NullVector g x v ↔ g x v v = 0 ∧ v ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isC0SpacelikeVector_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0SpacelikeVector g x v ↔ 0 < g x v v := Iff.rfl

theorem isC0TimelikeVector_ofSmooth_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    IsC0TimelikeVector (ContinuousNondegenerateMetric.ofSmooth g) x v ↔
      TauCeti.Manifold.IsTimelikeVector g x v := by
  rw [isC0TimelikeVector_iff, TauCeti.Manifold.isTimelikeVector_iff]; rfl

theorem isC0CausalVector_ofSmooth_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    IsC0CausalVector (ContinuousNondegenerateMetric.ofSmooth g) x v ↔
      TauCeti.Manifold.IsCausalVector g x v := by
  rw [isC0CausalVector_iff, TauCeti.Manifold.isCausalVector_iff]; rfl

theorem isC0NullVector_ofSmooth_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    IsC0NullVector (ContinuousNondegenerateMetric.ofSmooth g) x v ↔
      TauCeti.Manifold.IsLightlikeVector g x v := by
  rw [isC0NullVector_iff, TauCeti.Manifold.isLightlikeVector_iff]; rfl

theorem isC0SpacelikeVector_ofSmooth_iff
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    IsC0SpacelikeVector (ContinuousNondegenerateMetric.ofSmooth g) x v ↔
      TauCeti.Manifold.IsSpacelikeVector g x v := by
  rw [isC0SpacelikeVector_iff, TauCeti.Manifold.isSpacelikeVector_iff]; rfl

theorem IsC0TimelikeVector.ne_zero {g : ContinuousNondegenerateMetric I M} {x : M}
    {v : TangentSpace I x} (hv : IsC0TimelikeVector g x v) : v ≠ 0 := by
  rintro rfl; simp only [isC0TimelikeVector_iff, map_zero, lt_self_iff_false] at hv

theorem IsC0TimelikeVector.isC0CausalVector {g : ContinuousNondegenerateMetric I M} {x : M}
    {v : TangentSpace I x} (hv : IsC0TimelikeVector g x v) : IsC0CausalVector g x v :=
  ⟨hv.le, hv.ne_zero⟩

theorem IsC0NullVector.isC0CausalVector {g : ContinuousNondegenerateMetric I M} {x : M}
    {v : TangentSpace I x} (hv : IsC0NullVector g x v) : IsC0CausalVector g x v := ⟨hv.1.le, hv.2⟩

theorem IsC0SpacelikeVector.ne_zero {g : ContinuousNondegenerateMetric I M} {x : M}
    {v : TangentSpace I x} (hv : IsC0SpacelikeVector g x v) : v ≠ 0 := by
  rintro rfl; simp only [isC0SpacelikeVector_iff, map_zero, lt_self_iff_false] at hv

theorem isC0TimelikeVector_smul_iff {g : ContinuousNondegenerateMetric I M} {x : M} {c : ℝ}
    (hc : c ≠ 0) (v : TangentSpace I x) :
    IsC0TimelikeVector g x (c • v) ↔ IsC0TimelikeVector g x v := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isC0TimelikeVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc2 h⟩

theorem isC0CausalVector_smul_iff {g : ContinuousNondegenerateMetric I M} {x : M} {c : ℝ}
    (hc : c ≠ 0) (v : TangentSpace I x) :
    IsC0CausalVector g x (c • v) ↔ IsC0CausalVector g x v := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isC0CausalVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ne_eq,
    smul_eq_zero, hc, false_or]
  exact and_congr_left' ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc2.le h⟩

theorem isC0NullVector_smul_iff {g : ContinuousNondegenerateMetric I M} {x : M} {c : ℝ}
    (hc : c ≠ 0) (v : TangentSpace I x) : IsC0NullVector g x (c • v) ↔ IsC0NullVector g x v := by
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  simp only [isC0NullVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, mul_eq_zero,
    hc2, false_or, ne_eq, smul_eq_zero, hc]

theorem isC0SpacelikeVector_smul_iff {g : ContinuousNondegenerateMetric I M} {x : M} {c : ℝ}
    (hc : c ≠ 0) (v : TangentSpace I x) :
    IsC0SpacelikeVector g x (c • v) ↔ IsC0SpacelikeVector g x v := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isC0SpacelikeVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_pos_iff_of_pos_left hc2

theorem isC0TimelikeVector_neg_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0TimelikeVector g x (-v) ↔ IsC0TimelikeVector g x v := by simp

theorem isC0CausalVector_neg_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0CausalVector g x (-v) ↔ IsC0CausalVector g x v := by simp

theorem isC0NullVector_neg_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0NullVector g x (-v) ↔ IsC0NullVector g x v := by simp

theorem isC0SpacelikeVector_neg_iff (g : ContinuousNondegenerateMetric I M) (x : M)
    (v : TangentSpace I x) : IsC0SpacelikeVector g x (-v) ↔ IsC0SpacelikeVector g x v := by simp

/-- A **`C¹` time orientation** for a continuous symmetric nondegenerate metric `g` on `M` is a
globally `C¹` tangent vector field that is everywhere timelike for `g`. -/
@[ext]
structure C1TimeOrientation (g : ContinuousNondegenerateMetric I M) where
  /-- The underlying `C¹` tangent vector field. -/
  timeField : Cₛ^1⟮I; E, fun x : M ↦ TangentSpace I x⟯
  /-- The vector field is everywhere timelike for `g`. -/
  timelike (x : M) : g x (timeField x) (timeField x) < 0

namespace C1TimeOrientation

instance {g : ContinuousNondegenerateMetric I M} :
    CoeFun (C1TimeOrientation g) fun _ ↦ (x : M) → TangentSpace I x where
  coe τ := τ.timeField

/-- The underlying vector field of a `C¹` time orientation is `C¹` manifold-differentiable. -/
theorem contMDiff {g : ContinuousNondegenerateMetric I M} (τ : C1TimeOrientation g) :
    ContMDiff I I.tangent 1 (fun x : M ↦ TotalSpace.mk' E x (τ x)) := τ.timeField.contMDiff

/-- The underlying vector field of a `C¹` time orientation is continuous into `TM`. -/
theorem continuous {g : ContinuousNondegenerateMetric I M} (τ : C1TimeOrientation g) :
    Continuous (fun x : M ↦ TotalSpace.mk' E x (τ x)) := τ.contMDiff.continuous

/-- A `C¹` time orientation is everywhere nonvanishing. -/
theorem apply_ne_zero {g : ContinuousNondegenerateMetric I M} (τ : C1TimeOrientation g) (x : M) :
    τ x ≠ 0 := IsC0TimelikeVector.ne_zero (τ.timelike x)

/-- Every smooth time orientation induces a `C¹` time orientation on `ofSmooth g`. -/
def ofSmooth {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TauCeti.Manifold.TimeOrientation g) :
    C1TimeOrientation (ContinuousNondegenerateMetric.ofSmooth g) where
  timeField := ⟨fun x ↦ τ x, τ.contMDiff.of_le (by simp)⟩
  timelike := τ.timelike

@[simp]
theorem ofSmooth_apply {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TauCeti.Manifold.TimeOrientation g) (x : M) : ofSmooth τ x = τ x := by rfl

/-- Time-reversal of a `C¹` time orientation, negating the underlying vector field. -/
def neg {g : ContinuousNondegenerateMetric I M} (τ : C1TimeOrientation g) :
    C1TimeOrientation g where
  timeField := -τ.timeField
  timelike x := by
    change g x (-τ.timeField x) (-τ.timeField x) < 0
    simpa only [map_neg, neg_apply, neg_neg] using τ.timelike x

@[simp]
theorem neg_apply {g : ContinuousNondegenerateMetric I M} (τ : C1TimeOrientation g) (x : M) :
    τ.neg x = -τ x := by rfl

@[simp]
theorem neg_neg {g : ContinuousNondegenerateMetric I M} (τ : C1TimeOrientation g) :
    τ.neg.neg = τ := by ext x; simp [neg_apply]

end C1TimeOrientation

/-- A tangent vector `v` at `x` is **future-pointing causal** for `g` and `τ_or` if `g x v v ≤ 0`
and `g x v (τ_or x) < 0`. -/
def IsC0FutureCausalVector {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) : Prop :=
  g x v v ≤ 0 ∧ g x v (τ_or x) < 0

/-- A tangent vector `v` at `x` is **future-pointing timelike** for `g` and `τ_or` if
`g x v v < 0` and `g x v (τ_or x) < 0`. -/
def IsC0FutureTimelikeVector {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) : Prop :=
  g x v v < 0 ∧ g x v (τ_or x) < 0

/-- A tangent vector `v` at `x` is **past-pointing causal** for `g` and `τ_or` if `g x v v ≤ 0`
and `0 < g x v (τ_or x)`. -/
def IsC0PastCausalVector {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) : Prop :=
  g x v v ≤ 0 ∧ 0 < g x v (τ_or x)

/-- A tangent vector `v` at `x` is **past-pointing timelike** for `g` and `τ_or` if
`g x v v < 0` and `0 < g x v (τ_or x)`. -/
def IsC0PastTimelikeVector {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) : Prop :=
  g x v v < 0 ∧ 0 < g x v (τ_or x)

theorem isC0FutureCausalVector_def {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureCausalVector τ_or x v ↔ g x v v ≤ 0 ∧ g x v (τ_or x) < 0 := Iff.rfl

theorem isC0FutureTimelikeVector_def {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureTimelikeVector τ_or x v ↔ g x v v < 0 ∧ g x v (τ_or x) < 0 := Iff.rfl

theorem isC0PastCausalVector_def {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0PastCausalVector τ_or x v ↔ g x v v ≤ 0 ∧ 0 < g x v (τ_or x) := Iff.rfl

theorem isC0PastTimelikeVector_def {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0PastTimelikeVector τ_or x v ↔ g x v v < 0 ∧ 0 < g x v (τ_or x) := Iff.rfl

@[simp, grind =]
theorem isC0FutureCausalVector_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureCausalVector τ_or x v ↔ g x v v ≤ 0 ∧ g x v (τ_or x) < 0 := Iff.rfl

@[simp, grind =]
theorem isC0FutureTimelikeVector_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureTimelikeVector τ_or x v ↔ g x v v < 0 ∧ g x v (τ_or x) < 0 := Iff.rfl

@[simp, grind =]
theorem isC0PastCausalVector_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0PastCausalVector τ_or x v ↔ g x v v ≤ 0 ∧ 0 < g x v (τ_or x) := Iff.rfl

@[simp, grind =]
theorem isC0PastTimelikeVector_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0PastTimelikeVector τ_or x v ↔ g x v v < 0 ∧ 0 < g x v (τ_or x) := Iff.rfl

theorem isC0FutureCausalVector_iff_comm {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureCausalVector τ_or x v ↔ g x v v ≤ 0 ∧ g x (τ_or x) v < 0 := by
  rw [isC0FutureCausalVector_iff, g.apply_comm x v (τ_or x)]

theorem isC0FutureTimelikeVector_iff_comm {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureTimelikeVector τ_or x v ↔ g x v v < 0 ∧ g x (τ_or x) v < 0 := by
  rw [isC0FutureTimelikeVector_iff, g.apply_comm x v (τ_or x)]

theorem isC0FutureCausalVector_ofSmooth_iff
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TauCeti.Manifold.TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureCausalVector (C1TimeOrientation.ofSmooth τ) x v ↔
      TauCeti.Manifold.IsFutureCausalVector τ x v := by
  rw [isC0FutureCausalVector_iff_comm, TauCeti.Manifold.isFutureCausalVector_iff]; rfl

theorem isC0FutureTimelikeVector_ofSmooth_iff
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    (τ : TauCeti.Manifold.TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureTimelikeVector (C1TimeOrientation.ofSmooth τ) x v ↔
      TauCeti.Manifold.IsFutureTimelikeVector τ x v := by
  rw [isC0FutureTimelikeVector_iff_comm, TauCeti.Manifold.isFutureTimelikeVector_iff]; rfl

theorem IsC0FutureCausalVector.ne_zero {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0FutureCausalVector τ_or x v) : v ≠ 0 := by
  rintro rfl; have h := hv.2; simp only [map_zero, zero_apply, lt_self_iff_false] at h

theorem IsC0FutureCausalVector.isC0CausalVector {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0FutureCausalVector τ_or x v) : IsC0CausalVector g x v := ⟨hv.1, hv.ne_zero⟩

theorem IsC0FutureCausalVector.smul {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x} {c : ℝ}
    (hv : IsC0FutureCausalVector τ_or x v) (hc : 0 < c) : IsC0FutureCausalVector τ_or x (c • v) :=
  ⟨by simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) hv.1,
    by simp only [map_smul, smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg hc hv.2⟩

theorem IsC0FutureTimelikeVector.isC0FutureCausalVector {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0FutureTimelikeVector τ_or x v) : IsC0FutureCausalVector τ_or x v := ⟨hv.1.le, hv.2⟩

theorem IsC0FutureTimelikeVector.isC0TimelikeVector {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0FutureTimelikeVector τ_or x v) : IsC0TimelikeVector g x v := hv.1

theorem IsC0FutureTimelikeVector.smul {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x} {c : ℝ}
    (hv : IsC0FutureTimelikeVector τ_or x v) (hc : 0 < c) :
    IsC0FutureTimelikeVector τ_or x (c • v) :=
  ⟨by simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
      exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc.ne') hv.1,
    by simp only [map_smul, smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg hc hv.2⟩

theorem C1TimeOrientation.isC0FutureTimelikeVector_self {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) : IsC0FutureTimelikeVector τ_or x (τ_or x) :=
  ⟨τ_or.timelike x, τ_or.timelike x⟩

theorem IsC0FutureCausalVector.not_neg {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0FutureCausalVector τ_or x v) : ¬ IsC0FutureCausalVector τ_or x (-v) := fun hneg ↦ by
  have h1 := hv.2; have h2 := hneg.2; simp only [map_neg, neg_apply] at h2; linarith

theorem isC0PastCausalVector_iff_neg_orientation {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0PastCausalVector τ_or x v ↔ IsC0FutureCausalVector τ_or.neg x v := by
  simp [isC0PastCausalVector_iff, isC0FutureCausalVector_iff, C1TimeOrientation.neg_apply]

theorem isC0FutureCausalVector_neg_vec_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureCausalVector τ_or x (-v) ↔ IsC0PastCausalVector τ_or x v := by
  simp [isC0FutureCausalVector_iff, isC0PastCausalVector_iff]

theorem isC0PastTimelikeVector_iff_neg_orientation {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0PastTimelikeVector τ_or x v ↔ IsC0FutureTimelikeVector τ_or.neg x v := by
  simp [isC0PastTimelikeVector_iff, isC0FutureTimelikeVector_iff, C1TimeOrientation.neg_apply]

theorem isC0FutureTimelikeVector_neg_vec_iff {g : ContinuousNondegenerateMetric I M}
    (τ_or : C1TimeOrientation g) (x : M) (v : TangentSpace I x) :
    IsC0FutureTimelikeVector τ_or x (-v) ↔ IsC0PastTimelikeVector τ_or x v := by
  simp [isC0FutureTimelikeVector_iff, isC0PastTimelikeVector_iff]

theorem IsC0PastCausalVector.ne_zero {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0PastCausalVector τ_or x v) : v ≠ 0 :=
  ((isC0PastCausalVector_iff_neg_orientation τ_or x v).mp hv).ne_zero

theorem IsC0PastCausalVector.isC0CausalVector {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0PastCausalVector τ_or x v) : IsC0CausalVector g x v := ⟨hv.1, hv.ne_zero⟩

theorem IsC0PastTimelikeVector.isC0PastCausalVector {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0PastTimelikeVector τ_or x v) : IsC0PastCausalVector τ_or x v := ⟨hv.1.le, hv.2⟩

theorem IsC0PastTimelikeVector.isC0TimelikeVector {g : ContinuousNondegenerateMetric I M}
    {τ_or : C1TimeOrientation g} {x : M} {v : TangentSpace I x}
    (hv : IsC0PastTimelikeVector τ_or x v) : IsC0TimelikeVector g x v := hv.1

/-! ### 3. Lorentzian Cone Algebra and Local Chart Cone Comparison Bounds -/

section LorentzCone

variable [FiniteDimensional ℝ E]

namespace ContinuousNondegenerateMetric

/-- In a continuous Lorentzian metric, any vector `u` orthogonal to a timelike vector `T`
satisfies `0 ≤ g x u u`. -/
theorem IsLorentzian.nonneg_of_ortho_timelike {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) {x : M} {T u : TangentSpace I x} (hT : g x T T < 0) (hu : g x T u = 0) :
    0 ≤ g x u u := by
  by_contra hlt; push Not at hlt
  have hortho : (g x).toBilinForm.iIsOrtho (![T, u] : Fin 2 → TangentSpace I x) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij; fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hu
    · rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]; exact hu
    · exact (hij rfl).elim
  have hneg : ∀ i : Fin 2, (g x).toBilinForm (![T, u] i) (![T, u] i) < 0 := fun i ↦ by
    fin_cases i; exacts [hT, hlt]
  have hcard := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho
    (g x).toBilinForm hortho hneg
  have hsig : _root_.sigNeg (g x).toBilinForm.toQuadraticMap = 1 := hg x
  rw [Fintype.card_fin, hsig] at hcard; omega

/-- **Positive definiteness on `T^\perp`.** In a continuous Lorentzian metric, the metric is
strictly positive definite on the orthogonal complement of any timelike vector `T`. -/
theorem IsLorentzian.pos_of_ortho_timelike {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) {x : M} {T u : TangentSpace I x} (hT : g x T T < 0) (hu : g x T u = 0)
    (hu0 : u ≠ 0) : 0 < g x u u := by
  refine lt_of_le_of_ne (hg.nonneg_of_ortho_timelike hT hu) fun hzero ↦ ?_
  have huu : g x u u = 0 := hzero.symm
  have hortho_perp : ∀ w : TangentSpace I x, g x T w = 0 → g x u w = 0 := fun w hw ↦ by
    by_contra huw
    set t : ℝ := -(g x w w + 1) / (2 * g x u w)
    have hval := hg.nonneg_of_ortho_timelike hT (u := t • u + w) (by
      simp only [map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero])
    have hexpand : g x (t • u + w) (t • u + w) = 2 * t * g x u w + g x w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, huu, g.apply_comm x w u]
      ring
    have hcalc : 2 * t * g x u w + g x w w = -1 := by dsimp only [t]; field_simp [huw]; ring
    linarith
  refine hu0 ((g.nondegenerate x).1 u fun v ↦ ?_)
  set α : ℝ := g x T v / g x T T
  set w : TangentSpace I x := v - α • T
  have hw : g x T w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, α]; field_simp [hT.ne]; ring
  rw [ContinuousLinearMap.toBilinForm_apply, show v = α • T + w by simp [w], map_add, map_smul,
    smul_eq_mul, g.apply_comm x u T, hu, hortho_perp w hw, mul_zero, add_zero]

private theorem IsLorentzian.sq_apply_le_mul_of_ortho_timelike
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) {x : M}
    {T u z : TangentSpace I x} (hT : g x T T < 0) (hu : g x T u = 0) (hz : g x T z = 0) :
    g x u z ^ 2 ≤ g x u u * g x z z := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  have huu : 0 < g x u u := hg.pos_of_ortho_timelike hT hu hu0
  set t : ℝ := -g x u z / g x u u
  have hnn := hg.nonneg_of_ortho_timelike hT (u := t • u + z) (by
    simp only [map_add, map_smul, smul_eq_mul, hu, hz, mul_zero, add_zero])
  have hexpand : g x (t • u + z) (t • u + z) = t ^ 2 * g x u u + 2 * t * g x u z + g x z z := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.apply_comm x z u]; ring
  have hcalc : (t ^ 2 * g x u u + 2 * t * g x u z + g x z z) * g x u u =
      g x u u * g x z z - g x u z ^ 2 := by dsimp only [t]; field_simp [huu.ne']; ring
  nlinarith

/-- **Hemichotomy of causal vectors.** Every causal vector is either future-pointing or has
future-pointing negation, exclusively. -/
theorem IsLorentzian.isC0FutureCausalVector_or_neg {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g) {x : M} {v : TangentSpace I x}
    (hv : IsC0CausalVector g x v) :
    (IsC0FutureCausalVector τ_or x v ∧ ¬ IsC0FutureCausalVector τ_or x (-v)) ∨
      (IsC0FutureCausalVector τ_or x (-v) ∧ ¬ IsC0FutureCausalVector τ_or x v) := by
  rcases lt_trichotomy (g x v (τ_or x)) 0 with hlt | heq | hgt
  · have hf : IsC0FutureCausalVector τ_or x v := ⟨hv.1, hlt⟩; exact Or.inl ⟨hf, hf.not_neg⟩
  · exfalso
    have hpos := hg.pos_of_ortho_timelike (τ_or.timelike x) (g.apply_comm x (τ_or x) v ▸ heq) hv.2
    linarith [hv.1]
  · have hf : IsC0FutureCausalVector τ_or x (-v) :=
      ⟨by simpa using hv.1, by simp only [map_neg, neg_apply]; linarith⟩
    exact Or.inr ⟨hf, by simpa using hf.not_neg⟩

private theorem IsLorentzian.reverse_cs_decomp {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g} {x : M} {v w : TangentSpace I x}
    (hv2 : g x v (τ_or x) < 0) (hw2 : g x w (τ_or x) < 0) :
    ∃ (a α β p q r : ℝ), 0 < a ∧ 0 < α ∧ 0 < β ∧ 0 ≤ p ∧ 0 ≤ q ∧ r ^ 2 ≤ p * q ∧
      g x v v = -a * α ^ 2 + p ∧ g x w w = -a * β ^ 2 + q ∧ g x v w = -a * α * β + r := by
  set T := τ_or x; have hT : g x T T < 0 := τ_or.timelike x
  set a : ℝ := -g x T T; set α : ℝ := g x T v / g x T T; set β : ℝ := g x T w / g x T T
  set u : TangentSpace I x := v - α • T; set z : TangentSpace I x := w - β • T
  have hu : g x T u = 0 := by
    simp only [u, map_sub, map_smul, smul_eq_mul, α]; field_simp [hT.ne]; ring
  have hz : g x T z = 0 := by
    simp only [z, map_sub, map_smul, smul_eq_mul, β]; field_simp [hT.ne]; ring
  refine ⟨a, α, β, g x u u, g x z z, g x u z, neg_pos.mpr hT,
    div_pos_of_neg_of_neg (g.apply_comm x v T ▸ hv2) hT,
    div_pos_of_neg_of_neg (g.apply_comm x w T ▸ hw2) hT, hg.nonneg_of_ortho_timelike hT hu,
    hg.nonneg_of_ortho_timelike hT hz, hg.sq_apply_le_mul_of_ortho_timelike hT hu hz, ?_, ?_, ?_⟩
  · conv_lhs => rw [show v = α • T + u by simp [u]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu, g.apply_comm x u T, a]
    ring
  · conv_lhs => rw [show w = β • T + z by simp [z]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hz, g.apply_comm x z T, a]
    ring
  · conv_lhs => rw [show v = α • T + u by simp [u], show w = β • T + z by simp [z]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu, hz,
      g.apply_comm x u T, a]
    ring

/-- **Reverse Cauchy--Schwarz inequality (non-strict).** -/
theorem IsLorentzian.apply_nonpos_of_isC0FutureCausalVector
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g}
    {x : M} {v w : TangentSpace I x} (hv : IsC0FutureCausalVector τ_or x v)
    (hw : IsC0FutureCausalVector τ_or x w) : g x v w ≤ 0 := by
  obtain ⟨a, α, β, p, q, r, ha, hα, hβ, -, hq, hcs, hvv, hww, hvw⟩ := hg.reverse_cs_decomp hv.2 hw.2
  have hprod : r ^ 2 ≤ (a * α * β) ^ 2 := calc
    r ^ 2 ≤ p * q := hcs
    _ ≤ (a * α ^ 2) * (a * β ^ 2) :=
      mul_le_mul (by linarith [hv.1]) (by linarith [hw.1]) hq (by positivity)
    _ = (a * α * β) ^ 2 := by ring
  have hr : r ≤ a * α * β := by nlinarith [mul_pos (mul_pos ha hα) hβ]
  linarith

/-- **Strict reverse Cauchy--Schwarz inequality.** -/
theorem IsLorentzian.apply_neg_of_isC0FutureTimelikeVector
    {g : ContinuousNondegenerateMetric I M} (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g}
    {x : M} {v w : TangentSpace I x} (hv : IsC0FutureTimelikeVector τ_or x v)
    (hw : IsC0FutureCausalVector τ_or x w) : g x v w < 0 := by
  obtain ⟨a, α, β, p, q, r, ha, hα, hβ, hp, -, hcs, hvv, hww, hvw⟩ := hg.reverse_cs_decomp hv.2 hw.2
  have hprod : r ^ 2 < (a * α * β) ^ 2 := calc
    r ^ 2 ≤ p * q := hcs
    _ ≤ p * (a * β ^ 2) := mul_le_mul_of_nonneg_left (by linarith [hw.1]) hp
    _ < (a * α ^ 2) * (a * β ^ 2) := mul_lt_mul_of_pos_right (by linarith [hv.1]) (by positivity)
    _ = (a * α * β) ^ 2 := by ring
  have hr : r < a * α * β := by nlinarith [mul_pos (mul_pos ha hα) hβ]
  linarith

/-- **Convexity of the future causal cone.** -/
theorem IsLorentzian.isC0FutureCausalVector_add {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g} {x : M} {v w : TangentSpace I x}
    (hv : IsC0FutureCausalVector τ_or x v) (hw : IsC0FutureCausalVector τ_or x w) :
    IsC0FutureCausalVector τ_or x (v + w) := by
  have hvw := hg.apply_nonpos_of_isC0FutureCausalVector hv hw
  exact ⟨by simp only [map_add, add_apply, g.apply_comm x w v]; linarith [hv.1, hw.1],
    by simp only [map_add, add_apply]; linarith [hv.2, hw.2]⟩

/-- The sum of a future-pointing timelike vector and a future-pointing causal vector is
future-pointing timelike. -/
theorem IsLorentzian.isC0FutureTimelikeVector_add_left {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g} {x : M} {v w : TangentSpace I x}
    (hv : IsC0FutureTimelikeVector τ_or x v) (hw : IsC0FutureCausalVector τ_or x w) :
    IsC0FutureTimelikeVector τ_or x (v + w) := by
  have hvw := hg.apply_neg_of_isC0FutureTimelikeVector hv hw
  exact ⟨by simp only [map_add, add_apply, g.apply_comm x w v]; linarith [hv.1, hw.1],
    by simp only [map_add, add_apply]; linarith [hv.2, hw.2]⟩

/-- The sum of a future-pointing causal vector and a future-pointing timelike vector is
future-pointing timelike. -/
theorem IsLorentzian.isC0FutureTimelikeVector_add_right {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) {τ_or : C1TimeOrientation g} {x : M} {v w : TangentSpace I x}
    (hv : IsC0FutureCausalVector τ_or x v) (hw : IsC0FutureTimelikeVector τ_or x w) :
    IsC0FutureTimelikeVector τ_or x (v + w) := by
  rw [add_comm]; exact hg.isC0FutureTimelikeVector_add_left hw hv

end ContinuousNondegenerateMetric

omit [FiniteDimensional ℝ E] in
/-- Local trivialization of a continuous section of tangent bilinear forms at `x₀`: continuity at
`x₀`, identity at `x₀`, and pullback evaluation over `(chartAt H x₀).source`. -/
theorem continuousAt_chartTriv_bilin
    (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    (x₀ : M) :
    ContinuousAt (fun y : M ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, B y⟩).2) x₀ ∧
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨x₀, B x₀⟩).2 = B x₀ ∧
    ∀ y ∈ (chartAt H x₀).source, ∀ u v : E,
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, B y⟩).2 u v =
        B y ((trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y u)
          ((trivializationAt E (fun z : M ↦ TangentSpace I z) x₀).symmL ℝ y v) := by
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  let eHom := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
  have hcont : ContinuousAt (fun y : M ↦ (eHom ⟨y, B y⟩).2) x₀ :=
    (continuousAt_snd.comp (eHom.continuousAt (by
      rw [eHom.mem_source]; exact mem_baseSet_trivializationAt _ _ x₀))).comp hB.continuousAt
  have heval : ∀ y ∈ (chartAt H x₀).source, ∀ u v : E,
      (eHom ⟨y, B y⟩).2 u v = B y (e.symmL ℝ y u) (e.symmL ℝ y v) := fun y hy u v ↦ by
    have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy
    simp only [eHom, hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hy_base hy_base (mem_univ y)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hy_base,
      ← Trivialization.symmL_apply (R := ℝ) _ hy_base]
  have hG0 : (eHom ⟨x₀, B x₀⟩).2 = B x₀ := by
    ext u v; rw [heval x₀ (mem_chart_source H x₀) u v]
    have hx₀_base : x₀ ∈ e.baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
    have hsymm : ∀ w : E, e.symmL ℝ x₀ w = w := fun w ↦ by
      have h2 := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hx₀_base
        (w : TangentSpace I x₀)
      rwa [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x₀ w] at h2
    rw [hsymm u, hsymm v]; rfl
  exact ⟨hcont, hG0, heval⟩

/-- **Local chart cone comparison bounds for continuous Lorentzian metrics.** Near any point `x₀`,
every future-pointing `g`-causal tangent vector satisfies uniform chart-coordinate time-component
dominance over a background Riemannian norm and lies inside an `(1 + ε)`-widened coordinate cone of
`g x₀`. -/
theorem exists_nhds_c0Chart_cone_bounds {g : ContinuousNondegenerateMetric I M}
    (hg : g.IsLorentzian) (τ_or : C1TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set M) (c₁ : ℝ),
      U ∈ 𝓝 x₀ ∧ U ⊆ (chartAt H x₀).source ∧ 0 < c₁ ∧
      ∀ y ∈ U, ∀ v : TangentSpace I y, IsC0FutureCausalVector τ_or y v →
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
        let T₀ : E := τ_or x₀
        let a₀ : ℝ := -g x₀ T₀ T₀
        let α : ℝ := (-g x₀ T₀ w) / a₀
        let P : E := w - α • T₀
        c₁ * Real.sqrt (g_R.inner y v v) ≤ -g x₀ T₀ w ∧
        Real.sqrt (g x₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let gRE : E →L[ℝ] E →L[ℝ] ℝ := g_R.inner x₀
  let T₀ : E := τ_or x₀; let a₀ : ℝ := -gE T₀ T₀
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  let e := trivializationAt E (fun z : M ↦ TangentSpace I z) x₀
  let G : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2
  let G_R : M → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g_R.inner y⟩).2
  obtain ⟨hG_cont, hG0, hG_eval⟩ := continuousAt_chartTriv_bilin (fun y ↦ g y) g.continuous x₀
  obtain ⟨hGR_cont, hGR0, hGR_eval⟩ :=
    continuousAt_chartTriv_bilin (fun y ↦ g_R.inner y) g_R.contMDiff.continuous x₀
  let T_e : M → E := fun y ↦ (e ⟨y, τ_or.timeField y⟩).2
  have hTe_cont : ContinuousAt T_e x₀ := (continuousAt_snd.comp (e.continuousAt (by
    rw [e.mem_source, TangentBundle.trivializationAt_baseSet (I := I) x₀]
    exact mem_chart_source H x₀))).comp τ_or.continuous.continuousAt
  have hTe0 : T_e x₀ = T₀ := by
    change (e (TotalSpace.mk' E x₀ (τ_or.timeField x₀))).2 = T₀
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e
        (TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀),
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
  have hGT_cont : ContinuousAt (fun y ↦ G y (T_e y)) x₀ :=
    (hG_cont.clm_apply hTe_cont).congr (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨m_perp, hm_perp_pos, hm_perp⟩ :
      ∃ m_perp > 0, ∀ z : E, gE T₀ z = 0 → m_perp * ‖z‖ ^ 2 ≤ gE z z := by
    let K : Set E := Metric.sphere (0 : E) 1 ∩ {z : E | gE T₀ z = 0}
    have hz_unit : ∀ {z : E}, z ≠ 0 → gE T₀ z = 0 → (‖z‖⁻¹ • z) ∈ K := fun {z} hz0 hz ↦ ⟨by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)], by simp [hz]⟩
    by_cases hK : K.Nonempty
    · obtain ⟨z₀, hz₀, hz₀_min⟩ := ((isCompact_sphere (0 : E) 1).inter_right
        (isClosed_eq (gE T₀).continuous continuous_const)).exists_isMinOn hK
        (gE.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
        have hdist : dist z₀ 0 = 1 := Metric.mem_sphere.mp hz₀.1
        simp only [h0, dist_zero_left, norm_zero] at hdist; norm_num at hdist
      refine ⟨gE z₀ z₀, hg.pos_of_ortho_timelike (τ_or.timelike x₀) hz₀.2 hz₀_ne, fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0
      · subst hz0; simp
      · have hlin : gE (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = ‖z‖⁻¹ ^ 2 * gE z z := by
          simp only [map_smul, smul_apply, smul_eq_mul]; ring
        have h1 := (hz₀_min (hz_unit hz0 hz)).trans_eq hlin
        rwa [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz0))] at h1
    · refine ⟨1, one_pos, fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0
      · subst hz0; simp
      · exact absurd ⟨‖z‖⁻¹ • z, hz_unit hz0 hz⟩ hK
  set δ₀ : ℝ := min (1 / (2 * (‖T₀‖ + 1))) (Real.sqrt (m_perp / (8 * a₀)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ₀_T : δ₀ * ‖T₀‖ ≤ 1 / 2 := calc
    δ₀ * ‖T₀‖ ≤ (1 / (2 * (‖T₀‖ + 1))) * (‖T₀‖ + 1) := by
      gcongr; exacts [min_le_left _ _, by linarith]
    _ = 1 / 2 := by field_simp
  have hδ₀_sq : a₀ * δ₀ ^ 2 ≤ m_perp / 8 := calc
    a₀ * δ₀ ^ 2 ≤ a₀ * (Real.sqrt (m_perp / (8 * a₀))) ^ 2 := by gcongr; exact min_le_right _ _
    _ = m_perp / 8 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  set η₁ : ℝ := min (m_perp / 8) (a₀ * δ₀ / 2)
  set η₂ : ℝ := a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2); set η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hev_G : ∀ᶠ y in 𝓝 x₀, ‖G y - gE‖ < η :=
    (Metric.tendsto_nhds.mp (show Tendsto G (𝓝 x₀) (𝓝 gE) by
      convert hG_cont.tendsto; exact hG0.symm) η hη_pos).mono fun _ hy ↦ by
        simpa only [dist_eq_norm] using hy
  have hev_GT : ∀ᶠ y in 𝓝 x₀, ‖G y (T_e y) - gE T₀‖ < η := by
    have h0 : G x₀ (T_e x₀) = gE T₀ := by rw [show G x₀ = gE from hG0, hTe0]
    exact (Metric.tendsto_nhds.mp (h0 ▸ hGT_cont.tendsto) η hη_pos).mono fun _ hy ↦ by
      simpa only [dist_eq_norm] using hy
  have hev_GR : ∀ᶠ y in 𝓝 x₀, ‖G_R y‖ < ‖gRE‖ + 1 :=
    hGR_cont.norm.eventually (Iio_mem_nhds (by dsimp only; rw [hGR0]; linarith))
  let U : Set M := (chartAt H x₀).source ∩
    ({y | ‖G y - gE‖ < η} ∩ ({y | ‖G y (T_e y) - gE T₀‖ < η} ∩ {y | ‖G_R y‖ < ‖gRE‖ + 1}))
  have hMR_pos : 0 < ‖gRE‖ + 1 := by positivity
  refine ⟨U, (a₀ * δ₀) / Real.sqrt (‖gRE‖ + 1),
    inter_mem (chart_source_mem_nhds H x₀) (inter_mem hev_G (inter_mem hev_GT hev_GR)),
    inter_subset_left, by positivity, ?_⟩
  rintro y ⟨hy_src, hyG, hyGT, hyGR⟩ v hv
  have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy_src
  set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
  have hv_eq : e.symmL ℝ y w = v := by
    have hw : e.continuousLinearMapAt ℝ y v = w :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy_src ▸ rfl
    rw [← hw]; exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
  have hTe_eq : e.symmL ℝ y (T_e y) = τ_or.timeField y := by
    have h1 : e.continuousLinearMapAt ℝ y (τ_or.timeField y) = T_e y :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy_base (τ_or.timeField y)
    rw [← h1]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base (τ_or.timeField y)
  have hG_err : |G y w w - gE w w| ≤ η * ‖w‖ ^ 2 := by
    have h3 : ‖((G y - gE) w) w‖ ≤ ‖G y - gE‖ * ‖w‖ ^ 2 := by
      nlinarith only [((G y - gE) w).le_opNorm w, (G y - gE).le_opNorm w, norm_nonneg w]
    simpa [Real.norm_eq_abs] using h3.trans (mul_le_mul_of_nonneg_right hyG.le (sq_nonneg _))
  have hGT_err : |G y (T_e y) w - gE T₀ w| ≤ η * ‖w‖ := by
    simpa [Real.norm_eq_abs] using
      ((G y (T_e y) - gE T₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right hyGT.le (norm_nonneg w))
  have hgww : gE w w ≤ η * ‖w‖ ^ 2 := by
    have hle : G y w w ≤ 0 := by rw [hG_eval y hy_src w w, hv_eq]; exact hv.1
    linarith only [hle, abs_le.mp hG_err]
  have hgTw : -η * ‖w‖ ≤ -gE T₀ w := by
    have hlt : G y (T_e y) w < 0 := by
      rw [hG_eval y hy_src (T_e y) w, hTe_eq, hv_eq, g.apply_comm]; exact hv.2
    linarith only [hlt, abs_le.mp hGT_err]
  set α : ℝ := (-gE T₀ w) / a₀; set P : E := w - α • T₀
  have hP_perp : gE T₀ P = 0 := by
    simp only [P, map_sub, map_smul, smul_eq_mul, α, a₀]
    field_simp [show (gE T₀) T₀ ≠ 0 from (τ_or.timelike x₀).ne]; ring
  have hsplit : gE w w = -a₀ * α ^ 2 + gE P P := by
    have hcomm : gE T₀ P = gE P T₀ := g.apply_comm x₀ T₀ P
    conv_lhs => rw [show w = α • T₀ + P by simp [P]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP_perp, ← hcomm, a₀]; ring
  have hα_bound : δ₀ * ‖w‖ ≤ α := by
    by_cases hw0 : w = 0
    · simp [hw0, α]
    have hnorm_P : ‖w‖ ≤ ‖P‖ + |α| * ‖T₀‖ := by
      rw [add_comm]
      simpa [P, norm_smul, Real.norm_eq_abs] using norm_le_norm_add_norm_sub' w (α • T₀)
    by_contra! hlt
    have hlow : -η * ‖w‖ ≤ a₀ * α := by simpa only [α, mul_div_cancel₀ _ ha₀.ne'] using hgTw
    have hη_a₀ : η ≤ a₀ * δ₀ / 2 := (min_le_left η₁ η₂).trans (min_le_right _ _)
    have hlow' : -(δ₀ / 2 * ‖w‖) ≤ α := le_of_mul_le_mul_left
      (by linarith only [hlow, mul_le_mul_of_nonneg_right hη_a₀ (norm_nonneg w)]) ha₀
    have h_abs_α : |α| < δ₀ * ‖w‖ :=
      abs_lt.mpr ⟨by nlinarith only [hlow', hδ₀_pos, norm_pos_iff.mpr hw0], hlt⟩
    have hnorm_P' : (1 / 2) * ‖w‖ ≤ ‖P‖ := by
      nlinarith only [hnorm_P, h_abs_α, hδ₀_T, norm_nonneg w, norm_nonneg T₀]
    have hgPP : m_perp / 4 * ‖w‖ ^ 2 ≤ gE P P := by
      have h2 : (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ‖P‖ ^ 2 := by
        nlinarith only [hnorm_P', norm_nonneg w, norm_nonneg P]
      nlinarith only [hm_perp P hP_perp, h2, hm_perp_pos]
    have haα : a₀ * α ^ 2 < m_perp / 8 * ‖w‖ ^ 2 := by
      have h1 : α ^ 2 < δ₀ ^ 2 * ‖w‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_lt_pow_left₀ h_abs_α (abs_nonneg α) two_ne_zero
      nlinarith only [h1, hδ₀_sq, ha₀]
    have hη_m : η ≤ m_perp / 8 := (min_le_left η₁ η₂).trans (min_le_left _ _)
    nlinarith only [hgww, hsplit, hgPP, haα, hη_m, sq_pos_of_pos (norm_pos_iff.mpr hw0)]
  have hc₂_bound : (a₀ * δ₀) * ‖w‖ ≤ -gE T₀ w := by
    simpa only [α, mul_div_cancel₀ _ ha₀.ne', mul_assoc] using
      mul_le_mul_of_nonneg_left hα_bound ha₀.le
  refine ⟨?_, ?_⟩
  · have hgr_le : g_R.inner y v v ≤ (‖gRE‖ + 1) * ‖w‖ ^ 2 := by
      rw [← hv_eq, ← hGR_eval y hy_src w w]
      have h3' : ‖(G_R y w) w‖ ≤ ‖G_R y‖ * ‖w‖ ^ 2 := by
        nlinarith only [(G_R y w).le_opNorm w, (G_R y).le_opNorm w, norm_nonneg w]
      exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h3')).trans
        (mul_le_mul_of_nonneg_right hyGR.le (sq_nonneg _))
    have hsqrt_gr : Real.sqrt (g_R.inner y v v) ≤ Real.sqrt (‖gRE‖ + 1) * ‖w‖ :=
      (Real.sqrt_le_sqrt hgr_le).trans_eq
        (by rw [Real.sqrt_mul hMR_pos.le, Real.sqrt_sq (norm_nonneg w)])
    have hden : Real.sqrt (‖gRE‖ + 1) ≠ 0 := (Real.sqrt_pos.mpr hMR_pos).ne'
    exact ((mul_le_mul_of_nonneg_left hsqrt_gr (by positivity)).trans_eq (by field_simp)).trans
      hc₂_bound
  · have h4 : δ₀ ^ 2 * ‖w‖ ^ 2 ≤ α ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hδ₀_pos.le (norm_nonneg w)) hα_bound 2
    have h3 : η * ‖w‖ ^ 2 ≤ (2 * ε + ε ^ 2) * (a₀ * α ^ 2) := calc
      η * ‖w‖ ^ 2 ≤ a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2) * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right η₁ η₂) (sq_nonneg _)
      _ = (2 * ε + ε ^ 2) * a₀ * (δ₀ ^ 2 * ‖w‖ ^ 2) := by ring
      _ ≤ (2 * ε + ε ^ 2) * a₀ * α ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (2 * ε + ε ^ 2) * (a₀ * α ^ 2) := by ring
    have hP_sq : gE P P ≤ ((1 + ε) * Real.sqrt a₀ * α) ^ 2 :=
      (by nlinarith only [hsplit, hgww, h3] : gE P P ≤ (1 + ε) ^ 2 * (a₀ * α ^ 2)).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt ha₀.le]; ring)
    exact (Real.sqrt_le_sqrt hP_sq).trans_eq (Real.sqrt_sq (mul_nonneg
      (mul_nonneg (by linarith only [hε]) (Real.sqrt_nonneg _))
      (le_trans (mul_nonneg hδ₀_pos.le (norm_nonneg w)) hα_bound)))

end LorentzCone

end

/-! ### 4. Two-Dimensional Minkowski Witness -/

/-- The standard `2`-dimensional Minkowski metric `dx² - dt²` on `ℝ × ℝ` as a continuous
nondegenerate metric. -/
def c0MinkowskiMetric2 : ContinuousNondegenerateMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  ContinuousNondegenerateMetric.ofSmooth TauCeti.Manifold.minkowskiMetric2

/-- The standard future time orientation `∂_t = (0, 1)` on `2`-dimensional Minkowski space as a
`C¹` time orientation. -/
def c0MinkowskiTimeOrientation2 : C1TimeOrientation c0MinkowskiMetric2 :=
  C1TimeOrientation.ofSmooth TauCeti.Manifold.minkowskiTimeOrientation2

@[simp]
theorem c0MinkowskiMetric2_apply (x : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    c0MinkowskiMetric2 x v w = (v : ℝ × ℝ).1 * (w : ℝ × ℝ).1 - (v : ℝ × ℝ).2 * (w : ℝ × ℝ).2 :=
  TauCeti.Manifold.minkowskiMetric2_apply x v w

@[simp]
theorem c0MinkowskiTimeOrientation2_apply (x : ℝ × ℝ) :
    (c0MinkowskiTimeOrientation2 x : ℝ × ℝ) = (0, 1) := by
  rw [c0MinkowskiTimeOrientation2, C1TimeOrientation.ofSmooth_apply,
    TauCeti.Manifold.minkowskiTimeOrientation2_apply]

/-- `c0MinkowskiMetric2` is a continuous Lorentzian metric of signature `(1, 1)`. -/
theorem isLorentzian_c0MinkowskiMetric2 : c0MinkowskiMetric2.IsLorentzian := by
  intro x
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ) :=
    (QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))
  let e : (c0MinkowskiMetric2 x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
      map_app' := fun v ↦ by
        simp only [LinearEquiv.refl_toLinearMap, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply, c0MinkowskiMetric2_apply, Q₀,
          QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply]
        change (v : ℝ × ℝ).1 * (v : ℝ × ℝ).1 + -((v : ℝ × ℝ).2 * (v : ℝ × ℝ).2) = _
        ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : _root_.sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : _root_.sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  rw [ContinuousNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
    QuadraticForm.sigNeg_prod, _root_.sigNeg_neg, hpos1, hneg1]

theorem isC0FutureCausalVector_c0Minkowski2_iff (x : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    IsC0FutureCausalVector c0MinkowskiTimeOrientation2 x v ↔
      |(v : ℝ × ℝ).1| ≤ (v : ℝ × ℝ).2 ∧ 0 < (v : ℝ × ℝ).2 := by
  rw [isC0FutureCausalVector_iff, c0MinkowskiMetric2_apply, c0MinkowskiMetric2_apply,
    c0MinkowskiTimeOrientation2_apply]
  have h2 : (v : ℝ × ℝ).1 * 0 - (v : ℝ × ℝ).2 * 1 = -(v : ℝ × ℝ).2 := by ring
  rw [h2, neg_lt_zero]
  constructor
  · rintro ⟨h1, hpos⟩
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, hpos⟩
  · rintro ⟨hab, hpos⟩
    exact ⟨by nlinarith [abs_le.mp hab], hpos⟩

theorem isC0FutureTimelikeVector_c0Minkowski2_iff (x : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    IsC0FutureTimelikeVector c0MinkowskiTimeOrientation2 x v ↔ |(v : ℝ × ℝ).1| < (v : ℝ × ℝ).2 := by
  rw [isC0FutureTimelikeVector_iff, c0MinkowskiMetric2_apply, c0MinkowskiMetric2_apply,
    c0MinkowskiTimeOrientation2_apply]
  have h2 : (v : ℝ × ℝ).1 * 0 - (v : ℝ × ℝ).2 * 1 = -(v : ℝ × ℝ).2 := by ring
  rw [h2, neg_lt_zero]
  constructor
  · rintro ⟨h1, hpos⟩; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  · intro hab
    have hlt := abs_lt.mp hab
    have hpos : 0 < (v : ℝ × ℝ).2 := by linarith [abs_nonneg (v : ℝ × ℝ).1]
    exact ⟨by nlinarith, hpos⟩

end Lorentzian

end
