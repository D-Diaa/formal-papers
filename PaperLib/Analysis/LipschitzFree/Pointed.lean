module

public import PaperLib.Analysis.LipschitzFree.Basic
public import PaperLib.Analysis.LipschitzFree.LipZero
public import PaperLib.Analysis.LipschitzFree.Duality
public import PaperLib.Analysis.LipschitzFree.CompactMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Pointed Lipschitz Spaces and Lipschitz-Free Space Operations

This module specializes the pointed Lipschitz space `LipZeroMap M o ℝ` and the Lipschitz-free
Banach space `LipschitzFree M o` to metric spaces equipped with a distinguished basepoint `0 : M`
(`[Zero M]`), providing:

* `LipZero M` (`abbrev LipZeroMap M (0 : M) ℝ`), pointed distance functionals
  `LipZero.distSubPoint`, point evaluations `LipZero.eval`, and norm-preserving pointed
  McShane--Whitney extension `LipZero.exists_extension_of_isLipschitz`.
* Canonical Dirac evaluation `LipschitzFree.delta`, bilinear duality pairing
  `LipschitzFree.pairing`, closed subspaces `LipschitzFree.subspace`, universal linearization
  `LipschitzFree.linearize`, functorial lifts `LipschitzFree.pointedMap`, isometric subset
  embeddings `LipschitzFree.pointedMapInclusion`, and the barycenter quotient map
  `LipschitzFree.barycenter` on real Banach spaces.

## Main declarations

* `LipZero`, `LipZero.norm_def`, `LipZero.dist_le_norm_mul_dist`, `LipZero.abs_apply_le`,
  `LipZero.norm_le_iff`, `LipZero.lipschitzWith_norm`, `LipZero.distSubPoint`,
  `LipZero.distSubPoint_apply`, `LipZero.norm_distSubPoint_le_one`, `LipZero.eval`,
  `LipZero.eval_apply`, `LipZero.eval_zero`, `LipZero.norm_eval_sub`, `LipZero.norm_eval`,
  `LipZero.exists_extension_of_lipschitzOnWith`, `LipZero.exists_extension_of_isLipschitz`.
* `LipschitzFree.delta`, `LipschitzFree.delta_zero`, `LipschitzFree.norm_delta`,
  `LipschitzFree.dist_delta`, `LipschitzFree.norm_delta_sub`, `LipschitzFree.isometry_delta`,
  `LipschitzFree.closure_span_range_delta`.
* `LipschitzFree.pairing`, `LipschitzFree.pairing_def`, `LipschitzFree.abs_pairing_le`,
  `LipschitzFree.norm_le_iff`, `LipschitzFree.pairing_delta`, `LipschitzFree.pairing_molecule`,
  `LipschitzFree.smul_molecule_add_delta`.
* `LipschitzFree.subspace`, `LipschitzFree.subspace_def`, `LipschitzFree.isClosed_subspace`,
  `LipschitzFree.delta_mem_subspace`, `LipschitzFree.isSeparable_subspace_of_isSeparable`.
* `LipschitzFree.ext_delta`, `LipschitzFree.linearize`, `LipschitzFree.linearize_delta`,
  `LipschitzFree.norm_linearize`, `LipschitzFree.linearize_unique`.
* `LipschitzFree.pointedMap`, `LipschitzFree.pointedMap_delta`, `LipschitzFree.norm_pointedMap`,
  `LipschitzFree.pointedMap_id`, `LipschitzFree.pointedMap_comp`,
  `LipschitzFree.pointedMap_range_eq_subspace`, `LipschitzFree.pointedMapInclusion`,
  `LipschitzFree.pointedMapInclusion_delta`, `LipschitzFree.range_pointedMapInclusion`.
* `LipschitzFree.barycenter`, `LipschitzFree.barycenter_delta`, `LipschitzFree.norm_barycenter_le`,
  `LipschitzFree.barycenter_mem_of_mem_subspace`, `LipschitzFree.norm_delta_one_real`,
  `LipschitzFree.delta_one_ne_zero_real`.
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal

/-- Real-valued globally Lipschitz functions on a pointed pseudometric space `(M, 0)` vanishing at
the basepoint `0`. -/
abbrev LipZero (M : Type*) [PseudoMetricSpace M] [Zero M] : Type _ :=
  LipZeroMap M (0 : M) ℝ

namespace LipZero

section PseudoMetric

variable {M : Type*} [PseudoMetricSpace M] [Zero M]

/-- Equational definition of the norm on `LipZero M`. -/
lemma norm_def (f : LipZero M) : ‖f‖ = Metric.lipschitzSeminorm (f : M → ℝ) :=
  LipZeroMap.norm_def f

/-- Every element `f : LipZero M` is globally Lipschitz. -/
theorem isLipschitz (f : LipZero M) : Metric.IsLipschitz (f : M → ℝ) :=
  LipZeroMap.isLipschitz f

/-- Every element `f : LipZero M` vanishes at the basepoint `0 : M`. -/
theorem map_zero (f : LipZero M) : f 0 = 0 :=
  LipZeroMap.map_basepoint f

@[simp, grind =]
lemma zero_apply (x : M) : (0 : LipZero M) x = 0 :=
  rfl

@[simp, grind =]
lemma add_apply (f g : LipZero M) (x : M) : (f + g) x = f x + g x :=
  rfl

@[simp, grind =]
lemma neg_apply (f : LipZero M) (x : M) : (-f) x = -f x :=
  rfl

@[simp, grind =]
lemma sub_apply (f g : LipZero M) (x : M) : (f - g) x = f x - g x :=
  rfl

@[simp, grind =]
lemma smul_apply (c : ℝ) (f : LipZero M) (x : M) : (c • f) x = c * f x :=
  rfl

/-- Every `f : LipZero M` is `LipschitzWith` with its nonnegative norm `‖f‖₊`. -/
theorem lipschitzWith_norm (f : LipZero M) : LipschitzWith ‖f‖₊ (f : M → ℝ) :=
  LipZeroMap.lipschitzWith_nnnorm f

/-- Optimal Lipschitz increment bound for `f : LipZero M`. -/
theorem dist_le_norm_mul_dist (f : LipZero M) (x y : M) : |f x - f y| ≤ ‖f‖ * dist x y := by
  simpa only [Real.dist_eq] using LipZeroMap.dist_apply_le f x y

/-- Pointwise bound `|f x| ≤ ‖f‖ * dist x 0` from basepoint vanishing `f 0 = 0`. -/
theorem abs_apply_le (f : LipZero M) (x : M) : |f x| ≤ ‖f‖ * dist x 0 := by
  simpa only [Real.norm_eq_abs] using LipZeroMap.norm_apply_le f x

/-- Order characterization of the norm on `LipZero M`. -/
theorem norm_le_iff {f : LipZero M} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x y : M, |f x - f y| ≤ C * dist x y := by
  simpa only [Real.norm_eq_abs] using LipZeroMap.norm_le_iff (f := f) hC

/-- The pointed distance function `x ↦ dist x y - dist 0 y` in `LipZero M`. -/
noncomputable def distSubPoint (y : M) : LipZero M :=
  LipZeroMap.distSubSMul (o := (0 : M)) y (1 : ℝ)

@[simp, grind =]
lemma distSubPoint_apply (y x : M) : distSubPoint y x = dist x y - dist 0 y := by
  simp [distSubPoint, LipZeroMap.distSubSMul_apply]

/-- The pointed distance function `distSubPoint y` has Lipschitz norm at most `1`. -/
theorem norm_distSubPoint_le_one (y : M) : ‖distSubPoint y‖ ≤ 1 := by
  simpa [distSubPoint] using LipZeroMap.norm_distSubSMul_le (o := (0 : M)) y (1 : ℝ)

/-- Point evaluation functional `f ↦ f x` as an element of `StrongDual ℝ (LipZero M)`. -/
noncomputable def eval (x : M) : StrongDual ℝ (LipZero M) :=
  LipZeroMap.eval (o := (0 : M)) x

@[simp, grind =]
lemma eval_apply (x : M) (f : LipZero M) : eval x f = f x :=
  rfl

@[simp, grind =]
lemma eval_zero : eval (0 : M) = 0 :=
  LipZeroMap.eval_basepoint

/-- The dual norm of `eval x` equals `dist x 0`. -/
theorem norm_eval (x : M) : ‖eval x‖ = dist x 0 :=
  LipZeroMap.norm_eval_eq (o := (0 : M)) x

/-- Pointed McShane--Whitney extension from a subset `S` containing `0`: any `LipschitzOnWith K`
real function vanishing at `0` extends to `f : LipZero M` with `‖f‖ ≤ K`. -/
theorem exists_extension_of_lipschitzOnWith {S : Set M} (h0 : (0 : M) ∈ S) {g : M → ℝ} {K : ℝ≥0}
    (hg : LipschitzOnWith K g S) (hg0 : g 0 = 0) :
    ∃ f : LipZero M, ‖f‖ ≤ K ∧ Set.EqOn f g S := by
  obtain ⟨h, hhLip, hhNorm, hhEq⟩ := Metric.exists_isLipschitz_extension_of_lipschitzOnWith hg
  have hh0 : h 0 = 0 := (hhEq h0).symm.trans hg0
  exact ⟨LipZeroMap.mkOfIsLipschitz h hhLip hh0, hhNorm, fun x hx ↦ (hhEq hx).symm⟩

/-- Sharp norm-preserving pointed McShane--Whitney extension: any Lipschitz function `g : S → ℝ`
on a subset `S` containing `0` with `g ⟨0, h0⟩ = 0` extends to `f : LipZero M` with
`‖f‖ = Metric.lipschitzSeminorm g`. -/
theorem exists_extension_of_isLipschitz {S : Set M} (h0 : (0 : M) ∈ S) {g : S → ℝ}
    (hg : Metric.IsLipschitz g) (hg0 : g ⟨0, h0⟩ = 0) :
    ∃ f : LipZero M, ‖f‖ = Metric.lipschitzSeminorm g ∧ ∀ x : S, f x = g x := by
  obtain ⟨h, hhLip, hhNorm, hhEq⟩ := hg.exists_extension_lipschitzSeminorm_eq
  have hh0 : h 0 = 0 := (hhEq ⟨0, h0⟩).trans hg0
  exact ⟨LipZeroMap.mkOfIsLipschitz h hhLip hh0, hhNorm, hhEq⟩

end PseudoMetric

end LipZero

namespace LipschitzFree

section PointedBasic

variable {M : Type*} [PseudoMetricSpace M] [Zero M]

/-- Canonical Dirac evaluation `δ(x) = dirac 0 x` in `LipschitzFree M (0 : M)`. -/
noncomputable def delta (x : M) : LipschitzFree M (0 : M) :=
  dirac (0 : M) x

@[simp, grind =]
lemma delta_zero : delta (0 : M) = 0 :=
  dirac_basepoint (0 : M)

@[simp, grind =]
theorem dist_delta (x y : M) : dist (delta x) (delta y) = dist x y :=
  dist_dirac (0 : M) x y

theorem norm_delta_sub (x y : M) : ‖delta x - delta y‖ = dist x y := by
  rw [← dist_eq_norm, dist_delta]

theorem isometry_delta : Isometry (delta (M := M)) :=
  isometry_dirac (0 : M)

theorem norm_delta (x : M) : ‖delta x‖ = dist x 0 :=
  norm_dirac (0 : M) x

/-- The linear span of `Set.range delta` is norm-dense in `LipschitzFree M (0 : M)`. -/
theorem closure_span_range_delta :
    (Submodule.span ℝ (Set.range (delta (M := M)))).topologicalClosure = ⊤ := by
  ext μ
  simp only [Submodule.mem_top, iff_true]
  exact (dense_span_range_dirac (0 : M)) μ

/-- Canonical duality pairing between `f : LipZero M` and `μ : LipschitzFree M (0 : M)`. -/
def pairing (f : LipZero M) (μ : LipschitzFree M (0 : M)) : ℝ :=
  (μ : StrongDual ℝ (LipZero M)) f

lemma pairing_def (f : LipZero M) (μ : LipschitzFree M (0 : M)) :
    pairing f μ = (μ : StrongDual ℝ (LipZero M)) f :=
  rfl

@[simp, grind =]
lemma pairing_zero_left (μ : LipschitzFree M (0 : M)) : pairing 0 μ = 0 :=
  (μ : StrongDual ℝ (LipZero M)).map_zero

@[simp, grind =]
lemma pairing_zero_right (f : LipZero M) : pairing f 0 = 0 :=
  rfl

@[simp, grind =]
lemma pairing_add_left (f g : LipZero M) (μ : LipschitzFree M (0 : M)) :
    pairing (f + g) μ = pairing f μ + pairing g μ :=
  (μ : StrongDual ℝ (LipZero M)).map_add f g

@[simp, grind =]
lemma pairing_add_right (f : LipZero M) (μ ν : LipschitzFree M (0 : M)) :
    pairing f (μ + ν) = pairing f μ + pairing f ν :=
  rfl

@[simp, grind =]
lemma pairing_neg_left (f : LipZero M) (μ : LipschitzFree M (0 : M)) :
    pairing (-f) μ = -pairing f μ :=
  (μ : StrongDual ℝ (LipZero M)).map_neg f

@[simp, grind =]
lemma pairing_neg_right (f : LipZero M) (μ : LipschitzFree M (0 : M)) :
    pairing f (-μ) = -pairing f μ :=
  rfl

@[simp, grind =]
lemma pairing_sub_left (f g : LipZero M) (μ : LipschitzFree M (0 : M)) :
    pairing (f - g) μ = pairing f μ - pairing g μ :=
  (μ : StrongDual ℝ (LipZero M)).map_sub f g

@[simp, grind =]
lemma pairing_sub_right (f : LipZero M) (μ ν : LipschitzFree M (0 : M)) :
    pairing f (μ - ν) = pairing f μ - pairing f ν :=
  rfl

@[simp, grind =]
lemma pairing_smul_left (c : ℝ) (f : LipZero M) (μ : LipschitzFree M (0 : M)) :
    pairing (c • f) μ = c * pairing f μ :=
  (μ : StrongDual ℝ (LipZero M)).map_smul c f

@[simp, grind =]
lemma pairing_smul_right (c : ℝ) (f : LipZero M) (μ : LipschitzFree M (0 : M)) :
    pairing f (c • μ) = c * pairing f μ :=
  rfl

/-- Duality pairing bound `|pairing f μ| ≤ ‖f‖ * ‖μ‖`. -/
theorem abs_pairing_le (f : LipZero M) (μ : LipschitzFree M (0 : M)) :
    |pairing f μ| ≤ ‖f‖ * ‖μ‖ := by
  change |(μ : StrongDual ℝ (LipZero M)) f| ≤ ‖f‖ * ‖(μ : StrongDual ℝ (LipZero M))‖
  simpa only [Real.norm_eq_abs, mul_comm] using
    ContinuousLinearMap.le_opNorm (μ : StrongDual ℝ (LipZero M)) f

/-- The norm of `μ : LipschitzFree M (0 : M)` is bounded by `C ≥ 0` if and only if
`|pairing f μ| ≤ C * ‖f‖` for all `f : LipZero M`. -/
theorem norm_le_iff {μ : LipschitzFree M (0 : M)} {C : ℝ} (hC : 0 ≤ C) :
    ‖μ‖ ≤ C ↔ ∀ f : LipZero M, |pairing f μ| ≤ C * ‖f‖ := by
  constructor
  · intro hμ f
    exact (abs_pairing_le f μ).trans <| by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hμ (norm_nonneg f)
  · intro h
    change ‖(μ : StrongDual ℝ (LipZero M))‖ ≤ C
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
    simpa only [Real.norm_eq_abs, ← pairing_def] using h f

@[simp, grind =]
lemma pairing_delta (f : LipZero M) (x : M) : pairing f (delta x) = f x :=
  rfl

/-- Pairing a pointed Lipschitz function with an elementary molecule `molecule (0 : M) p q` yields
`(f p - f q) / dist p q`. -/
@[simp, grind =]
theorem pairing_molecule (f : LipZero M) (p q : M) :
    pairing f (molecule (0 : M) p q) = (f p - f q) / dist p q := by
  rw [pairing_def, coe_molecule_apply, div_eq_inv_mul]

/-- Reconstruction identity expressing `delta p` from `delta q` and `molecule (0 : M) p q`. -/
theorem smul_molecule_add_delta (p q : M) :
    dist p q • molecule (0 : M) p q + delta q = delta p := by
  have h := sub_dirac_eq_dist_smul_molecule (0 : M) p q
  change delta p - delta q = dist p q • molecule (0 : M) p q at h
  rw [← h, sub_add_cancel]

/-- Inverse evaluation formula for `LipschitzFree.dualEquiv M (0 : M)`. -/
@[simp, grind =]
lemma dualEquiv_zero_symm_apply (f : LipZero M) (μ : LipschitzFree M (0 : M)) :
    (dualEquiv M (0 : M)).symm f μ = pairing f μ :=
  dualEquiv_symm_eq_eval f μ

/-- The closed linear subspace of `LipschitzFree M (0 : M)` generated by `delta '' S`. -/
noncomputable def subspace (S : Set M) : Submodule ℝ (LipschitzFree M (0 : M)) :=
  (Submodule.span ℝ (delta '' S)).topologicalClosure

lemma subspace_def (S : Set M) :
    subspace S = (Submodule.span ℝ (delta '' S)).topologicalClosure :=
  rfl

theorem isClosed_subspace (S : Set M) :
    IsClosed (subspace S : Set (LipschitzFree M (0 : M))) :=
  Submodule.isClosed_topologicalClosure _

theorem delta_mem_subspace {S : Set M} {x : M} (hx : x ∈ S) : delta x ∈ subspace S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)

theorem isSeparable_subspace_of_isSeparable {S : Set M} (hS : TopologicalSpace.IsSeparable S) :
    TopologicalSpace.IsSeparable (subspace S : Set (LipschitzFree M (0 : M))) := by
  have himg : TopologicalSpace.IsSeparable (delta '' S) :=
    hS.image isometry_delta.continuous
  simpa only [subspace_def, Submodule.topologicalClosure_coe] using himg.span.closure

/-- Two continuous linear maps out of `LipschitzFree M (0 : M)` that agree on all Dirac elements
`delta x` are equal. -/
theorem ext_delta {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [T2Space Y]
    {T₁ T₂ : LipschitzFree M (0 : M) →L[ℝ] Y} (h : ∀ x : M, T₁ (delta x) = T₂ (delta x)) :
    T₁ = T₂ :=
  ext_dirac h

end PointedBasic

section LinearizeAndFunctor

variable {M : Type*} [PseudoMetricSpace M] [Zero M]
variable {N : Type*} [PseudoMetricSpace N] [Zero N]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Universal linearization of a pointed Lipschitz map `F : M → Y` (`F 0 = 0`) into a real Banach
space `Y`. -/
noncomputable def linearize (F : M → Y) (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0) :
    LipschitzFree M (0 : M) →L[ℝ] Y :=
  lift (LipZeroMap.mkOfIsLipschitz F hF hF0)

@[simp, grind =]
theorem linearize_delta (F : M → Y) (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0) (x : M) :
    linearize F hF hF0 (delta x) = F x :=
  lift_dirac _ x

@[simp]
theorem norm_linearize (F : M → Y) (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0) :
    ‖linearize F hF hF0‖ = Metric.lipschitzSeminorm F := by
  rw [linearize, norm_lift, LipZeroMap.norm_def, LipZeroMap.coe_mkOfIsLipschitz]

theorem linearize_unique {F : M → Y} (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0)
    (T : LipschitzFree M (0 : M) →L[ℝ] Y) (hT : ∀ x : M, T (delta x) = F x) :
    T = linearize F hF hF0 :=
  ext_delta fun x ↦ (hT x).trans (linearize_delta F hF hF0 x).symm

/-- Functorial lift of a pointed Lipschitz map `F : M → N` (`F 0 = 0`) to a continuous linear map
`LipschitzFree M (0 : M) →L[ℝ] LipschitzFree N (0 : N)`. -/
noncomputable def pointedMap (F : M → N) (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0) :
    LipschitzFree M (0 : M) →L[ℝ] LipschitzFree N (0 : N) :=
  map (o := (0 : N)) (o' := (0 : M)) F hF hF0

@[simp, grind =]
theorem pointedMap_delta (F : M → N) (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0) (x : M) :
    pointedMap F hF hF0 (delta x) = delta (F x) :=
  map_dirac F hF hF0 x

@[simp]
theorem norm_pointedMap (F : M → N) (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0) :
    ‖pointedMap F hF hF0‖ = Metric.lipschitzSeminorm F := by
  refine le_antisymm (norm_map_le F hF hF0) ?_
  refine Metric.lipschitzSeminorm_le_of_forall (norm_nonneg _) fun x y ↦ ?_
  calc dist (F x) (F y)
    _ = ‖pointedMap F hF hF0 (delta x - delta y)‖ := by
      rw [map_sub, pointedMap_delta, pointedMap_delta, ← dist_eq_norm, dist_delta]
    _ ≤ ‖pointedMap F hF hF0‖ * ‖delta x - delta y‖ := (pointedMap F hF hF0).le_opNorm _
    _ = ‖pointedMap F hF hF0‖ * dist x y := by rw [norm_delta_sub]

@[simp]
theorem pointedMap_id :
    pointedMap (id : M → M) Metric.isLipschitz_id rfl =
      ContinuousLinearMap.id ℝ (LipschitzFree M (0 : M)) :=
  ext_delta fun x ↦ by simp

theorem pointedMap_comp {P : Type*} [PseudoMetricSpace P] [Zero P]
    {G : N → P} (hG : Metric.IsLipschitz G) (hG0 : G 0 = 0)
    {F : M → N} (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0) :
    pointedMap (G ∘ F) (hG.comp hF) (by simp [hF0, hG0]) =
      (pointedMap G hG hG0).comp (pointedMap F hF hF0) :=
  ext_delta fun x ↦ by simp

/-- A pointed Lipschitz retraction `F : M → M` lifts to an idempotent bounded linear projection
onto `subspace (Set.range F)`. -/
theorem pointedMap_range_eq_subspace {F : M → M} (hF : Metric.IsLipschitz F) (hF0 : F 0 = 0)
    (hidem : ∀ x : M, F (F x) = F x) :
    (pointedMap F hF hF0).comp (pointedMap F hF hF0) = pointedMap F hF hF0 ∧
      Set.range (pointedMap F hF hF0) =
        (subspace (Set.range F) : Set (LipschitzFree M (0 : M))) := by
  have hproj : (pointedMap F hF hF0).comp (pointedMap F hF hF0) = pointedMap F hF hF0 :=
    ext_delta fun x ↦ by simp [hidem x]
  refine ⟨hproj, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨μ, rfl⟩
    have hpre : Submodule.span ℝ (Set.range (delta (M := M))) ≤
        (subspace (Set.range F)).comap (pointedMap F hF hF0).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      change pointedMap F hF hF0 (delta x) ∈ subspace (Set.range F)
      rw [pointedMap_delta]
      exact delta_mem_subspace ⟨x, rfl⟩
    have hclosed : IsClosed
        (((subspace (Set.range F)).comap (pointedMap F hF hF0).toLinearMap) :
          Set (LipschitzFree M (0 : M))) :=
      (isClosed_subspace (Set.range F)).preimage (pointedMap F hF hF0).continuous
    have htop : (⊤ : Submodule ℝ (LipschitzFree M (0 : M))) ≤
        (subspace (Set.range F)).comap (pointedMap F hF hF0).toLinearMap := by
      rw [← closure_span_range_delta]
      exact Submodule.topologicalClosure_minimal _ hpre hclosed
    exact htop Submodule.mem_top
  · intro μ hμ
    have hfix : subspace (Set.range F) ≤
        LinearMap.ker (pointedMap F hF hF0 -
          ContinuousLinearMap.id ℝ (LipschitzFree M (0 : M))).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (isClosed_eq (pointedMap F hF hF0 -
          ContinuousLinearMap.id ℝ (LipschitzFree M (0 : M))).continuous continuous_const)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      change (pointedMap F hF hF0 - ContinuousLinearMap.id ℝ (LipschitzFree M (0 : M)))
        (delta (F x)) = 0
      simp [hidem x]
    exact ⟨μ, sub_eq_zero.mp (hfix hμ)⟩

/-- Canonical isometric embedding `LipschitzFree S ⟨0, h0⟩ →ₗᵢ[ℝ] LipschitzFree M (0 : M)` for
any subset `S ⊆ M` containing `0`. -/
noncomputable def pointedMapInclusion (S : Set M) (h0 : (0 : M) ∈ S) :
    LipschitzFree S ⟨0, h0⟩ →ₗᵢ[ℝ] LipschitzFree M (0 : M) :=
  mapSubtype S h0

@[simp]
theorem pointedMapInclusion_delta (S : Set M) (h0 : (0 : M) ∈ S) (x : S) :
    pointedMapInclusion S h0 (dirac ⟨0, h0⟩ x) = delta (x : M) :=
  mapSubtype_dirac S h0 x

/-- The range of `LipschitzFree.pointedMapInclusion S h0` equals `LipschitzFree.subspace S`. -/
theorem range_pointedMapInclusion (S : Set M) (h0 : (0 : M) ∈ S) :
    Set.range (pointedMapInclusion S h0) =
      (subspace S : Set (LipschitzFree M (0 : M))) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨μ, rfl⟩
    have hpre : Submodule.span ℝ (Set.range (dirac (⟨0, h0⟩ : S))) ≤
        (subspace S).comap (pointedMapInclusion S h0).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      change pointedMapInclusion S h0 (dirac ⟨0, h0⟩ x) ∈ subspace S
      rw [pointedMapInclusion_delta]
      exact delta_mem_subspace x.2
    have hclosed : IsClosed
        (((subspace S).comap (pointedMapInclusion S h0).toLinearMap) :
          Set (LipschitzFree S ⟨0, h0⟩)) :=
      (isClosed_subspace S).preimage (pointedMapInclusion S h0).continuous
    have hcl_top : (Submodule.span ℝ (Set.range (dirac (⟨0, h0⟩ : S)))).topologicalClosure = ⊤ := by
      ext ν
      simp only [Submodule.mem_top, iff_true]
      exact (dense_span_range_dirac (⟨0, h0⟩ : S)) ν
    have hle : (⊤ : Submodule ℝ (LipschitzFree S ⟨0, h0⟩)) ≤
        (subspace S).comap (pointedMapInclusion S h0).toLinearMap := by
      rw [← hcl_top]
      exact Submodule.topologicalClosure_minimal _ hpre hclosed
    exact hle Submodule.mem_top
  · have hclosed_range : IsClosed (LinearMap.range (pointedMapInclusion S h0).toLinearMap :
        Set (LipschitzFree M (0 : M))) :=
      (pointedMapInclusion S h0).isometry.isUniformInducing.isComplete_range.isClosed
    refine Submodule.topologicalClosure_minimal _ ?_ hclosed_range
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨dirac (⟨0, h0⟩ : S) (⟨x, hx⟩ : S), pointedMapInclusion_delta S h0 ⟨x, hx⟩⟩

end LinearizeAndFunctor

section Barycenter

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The canonical barycenter map `β_X : LipschitzFree X (0 : X) →L[ℝ] X`, obtained by universally
linearizing the identity map on a real Banach space `X`. -/
noncomputable def barycenter : LipschitzFree X (0 : X) →L[ℝ] X :=
  linearize id Metric.isLipschitz_id rfl

@[simp, grind =]
theorem barycenter_delta (x : X) : barycenter X (delta x) = x :=
  linearize_delta id Metric.isLipschitz_id rfl x

theorem norm_barycenter_le : ‖barycenter X‖ ≤ 1 := by
  rw [barycenter, norm_linearize]
  exact Metric.lipschitzSeminorm_id_le_one

theorem barycenter_mem_of_mem_subspace {Y : Submodule ℝ X} (hY : IsClosed (Y : Set X))
    {μ : LipschitzFree X (0 : X)} (hμ : μ ∈ subspace (Y : Set X)) :
    barycenter X μ ∈ Y := by
  have hle : subspace (Y : Set X) ≤ Y.comap (barycenter X).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (hY.preimage (barycenter X).continuous)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    change barycenter X (delta x) ∈ Y
    rw [barycenter_delta]
    exact hx
  exact hle hμ

end Barycenter

section Witnesses

theorem norm_delta_one_real : ‖delta (1 : ℝ)‖ = 1 := by
  rw [norm_delta, dist_zero_right, Real.norm_eq_abs, abs_one]

theorem delta_one_ne_zero_real : delta (1 : ℝ) ≠ 0 := by
  intro h
  have hnorm : ‖delta (1 : ℝ)‖ = 0 := by rw [h, norm_zero]
  linarith [norm_delta_one_real]

end Witnesses

end LipschitzFree
