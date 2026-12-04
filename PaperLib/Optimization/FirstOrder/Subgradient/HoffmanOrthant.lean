module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Partially Nonnegative Cones, Coordinate Projections, and Hoffman's Error Bound

This module develops the Euclidean projection and polyhedral metric-regularity theory for partially
nonnegative cones `partialOrthant I = {x ∈ ℝ^ι | ∀ i ∈ I, 0 ≤ x_i}` in `EuclideanSpace ℝ ι`:

1. **Partially nonnegative cones (`PaperLib.Optimization.partialOrthant`)**: membership
   characterization, nonemptiness (`zero_mem_partialOrthant`, `nonempty_partialOrthant`), convex
   cone closure (`add_mem_partialOrthant`, `smul_mem_partialOrthant`, `convex_partialOrthant`),
   closedness (`isClosed_partialOrthant`), and full-space / standard-orthant specializations
   (`partialOrthant_empty`, `partialOrthant_univ`).
2. **Coordinatewise projection (`PaperLib.Optimization.orthantProj`)**: explicit `max 0` clipping
   on `I` and identity off `I` (`orthantProj_ofLp_of_mem`, `orthantProj_ofLp_of_notMem`),
   feasibility, fixed-point characterization, and idempotence (`orthantProj_mem`,
   `orthantProj_eq_self_iff`, `orthantProj_idem`), the Hilbert projection variational inequality
   (`inner_sub_orthantProj_le_zero`), and `1`-Lipschitz / Fejér non-expansiveness
   (`norm_orthantProj_sub_le`, `lipschitzWith_orthantProj`, `norm_orthantProj_sub_of_mem_le`,
   `norm_orthantProj_sub_sq_of_mem_le`).
3. **Hoffman's error bound and linear-image closedness**: uniform fiber error bound on
   `partialOrthant I` (`exists_hoffman_bound_partialOrthant`,
   `exists_infDist_fiber_le_partialOrthant`) proved via Hilbert fiber projection and finite
   active-face unit-sphere compactness, closedness of every linear image `T '' partialOrthant I`
   (`isClosed_image_partialOrthant`), and uniform constrained set-preimage metric regularity
   (`exists_infDist_preimage_le_partialOrthant`).
4. **Planar example and non-polyhedral sharpness**: an explicit planar map `planarDiffProj` on
   `EuclideanSpace ℝ (Fin 2)` (`image_planarDiffProj_partialOrthant`) and a rotated second-order
   cone `rotatedSecondOrderCone` in `EuclideanSpace ℝ (Fin 3)` that is a nonempty closed convex
   cone whose coordinate projection `coordProj32` onto `EuclideanSpace ℝ (Fin 2)` fails both image
   closedness (`not_isClosed_image_rotatedSecondOrderCone`) and uniform fiber error boundedness
   (`not_exists_hoffman_bound_rotatedSecondOrderCone`).

## Main definitions

* `PaperLib.Optimization.partialOrthant`: partially nonnegative cone
  `{x | ∀ i ∈ I, 0 ≤ x.ofLp i}`.
* `PaperLib.Optimization.orthantProj`: coordinatewise Euclidean projection onto `partialOrthant I`.
* `PaperLib.Optimization.planarDiffProj`: planar difference-onto-first-axis linear map on
  `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.Optimization.rotatedSecondOrderCone`: rotated second-order (Lorentz) cone in
  `EuclideanSpace ℝ (Fin 3)`.
* `PaperLib.Optimization.coordProj32`: coordinate projection from `EuclideanSpace ℝ (Fin 3)` to
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.Optimization.inner_sub_orthantProj_le_zero`,
  `PaperLib.Optimization.norm_orthantProj_sub_le`,
  `PaperLib.Optimization.lipschitzWith_orthantProj`,
  `PaperLib.Optimization.norm_orthantProj_sub_sq_of_mem_le`: Hilbert variational inequality and
  non-expansiveness of `orthantProj`.
* `PaperLib.Optimization.exists_hoffman_bound_partialOrthant`,
  `PaperLib.Optimization.exists_infDist_fiber_le_partialOrthant`: Hoffman's uniform fiber error
  bound on `partialOrthant I`.
* `PaperLib.Optimization.isClosed_image_partialOrthant`: closedness of `T '' partialOrthant I` for
  every linear map `T`.
* `PaperLib.Optimization.exists_infDist_preimage_le_partialOrthant`: uniform set-preimage distance
  bound `Metric.infDist x (partialOrthant I ∩ T ⁻¹' S) ≤ K * Metric.infDist (T x) S`.
* `PaperLib.Optimization.not_isClosed_image_rotatedSecondOrderCone`,
  `PaperLib.Optimization.not_exists_hoffman_bound_rotatedSecondOrderCone`: non-polyhedral
  second-order cone sharpness counterexample.

## References

* Alan J. Hoffman, *On approximate solutions of systems of linear inequalities*, Journal of
  Research of the National Bureau of Standards **49** (1952), no. 4, 263–265.
  DOI: `10.6028/jres.049.027`.
* Jong-Shi Pang, *Error bounds in mathematical programming*, Mathematical Programming **79**
  (1997), 299–332. DOI: `10.1007/bf02614322`.
* Francisco Facchinei and Jong-Shi Pang, *Finite-Dimensional Variational Inequalities and
  Complementarity Problems*, Springer, New York, 2004. DOI: `10.1007/b97544`.
* R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften **317**, Springer-Verlag, Berlin, 1998.
  DOI: `10.1007/978-3-642-02431-3`.
-/

public section

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Partially nonnegative cones and coordinatewise projection (algebraic & order structure) -/

section PartialOrthantAlgebraic

variable {ι : Type*}

/-- Partially nonnegative cone `{x ∈ ℝ^ι | ∀ i ∈ I, 0 ≤ x_i}` in `EuclideanSpace ℝ ι` constraining
the coordinates indexed by `I` to be nonnegative while leaving coordinates outside `I` free. -/
def partialOrthant (I : Set ι) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i ∈ I, 0 ≤ x.ofLp i}

theorem partialOrthant_def (I : Set ι) :
    partialOrthant I = {x | ∀ i ∈ I, 0 ≤ x.ofLp i} := by
  rw [partialOrthant]

@[grind =]
theorem mem_partialOrthant_iff {I : Set ι} {x : EuclideanSpace ℝ ι} :
    x ∈ partialOrthant I ↔ ∀ i ∈ I, 0 ≤ x.ofLp i :=
  Iff.rfl

/-- The zero vector belongs to `partialOrthant I` for every index subset `I`. -/
theorem zero_mem_partialOrthant (I : Set ι) : (0 : EuclideanSpace ℝ ι) ∈ partialOrthant I :=
  fun _ _ ↦ le_rfl

/-- Every partially nonnegative cone `partialOrthant I` is nonempty. -/
theorem nonempty_partialOrthant (I : Set ι) : (partialOrthant I).Nonempty :=
  ⟨0, zero_mem_partialOrthant I⟩

/-- `partialOrthant I` is closed under vector addition. -/
theorem add_mem_partialOrthant {I : Set ι} {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ partialOrthant I) (hy : y ∈ partialOrthant I) :
    x + y ∈ partialOrthant I :=
  fun i hi ↦ add_nonneg (hx i hi) (hy i hi)

/-- `partialOrthant I` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_partialOrthant {I : Set ι} {c : ℝ} {x : EuclideanSpace ℝ ι}
    (hc : 0 ≤ c) (hx : x ∈ partialOrthant I) :
    c • x ∈ partialOrthant I :=
  fun i hi ↦ mul_nonneg hc (hx i hi)

/-- Every partially nonnegative cone `partialOrthant I` is convex over `ℝ`. -/
theorem convex_partialOrthant (I : Set ι) : Convex ℝ (partialOrthant I) :=
  fun _ hx _ hy _ _ ha hb _ ↦ add_mem_partialOrthant
    (smul_mem_partialOrthant ha hx) (smul_mem_partialOrthant hb hy)

/-- When `I = ∅`, `partialOrthant ∅` is the entire space `EuclideanSpace ℝ ι`. -/
@[simp]
theorem partialOrthant_empty : partialOrthant (∅ : Set ι) = Set.univ := by
  ext x
  simp [mem_partialOrthant_iff]

/-- When `I = Set.univ`, `partialOrthant Set.univ` is the standard nonnegative orthant
`{x | ∀ i, 0 ≤ x.ofLp i}`. -/
theorem partialOrthant_univ :
    partialOrthant (Set.univ : Set ι) = {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x.ofLp i} := by
  ext x
  simp [mem_partialOrthant_iff]

/-- Coordinatewise Euclidean projection onto `partialOrthant I`, mapping `x_i` to `max 0 x_i` for
`i ∈ I` and leaving `x_i` unchanged for `i ∉ I`. -/
noncomputable def orthantProj (I : Set ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦
    have := Classical.propDecidable (i ∈ I)
    if i ∈ I then max 0 (x.ofLp i) else x.ofLp i)

theorem orthantProj_def (I : Set ι) (x : EuclideanSpace ℝ ι) :
    orthantProj I x = WithLp.toLp 2 (fun i ↦
      have := Classical.propDecidable (i ∈ I)
      if i ∈ I then max 0 (x.ofLp i) else x.ofLp i) := by
  rw [orthantProj]

@[simp, grind =]
theorem orthantProj_ofLp_of_mem {I : Set ι} (x : EuclideanSpace ℝ ι) {i : ι} (hi : i ∈ I) :
    (orthantProj I x).ofLp i = max 0 (x.ofLp i) := by
  classical
  simp [orthantProj_def, hi]

@[simp, grind =]
theorem orthantProj_ofLp_of_notMem {I : Set ι} (x : EuclideanSpace ℝ ι) {i : ι} (hi : i ∉ I) :
    (orthantProj I x).ofLp i = x.ofLp i := by
  classical
  simp [orthantProj_def, hi]

/-- The projection `orthantProj I x` always lies in `partialOrthant I`. -/
theorem orthantProj_mem (I : Set ι) (x : EuclideanSpace ℝ ι) :
    orthantProj I x ∈ partialOrthant I := by
  intro i hi
  rw [orthantProj_ofLp_of_mem x hi]
  exact le_max_left 0 _

/-- Fixed-point characterization of `orthantProj I`: `orthantProj I x = x` if and only if
`x ∈ partialOrthant I`. -/
@[simp]
theorem orthantProj_eq_self_iff {I : Set ι} {x : EuclideanSpace ℝ ι} :
    orthantProj I x = x ↔ x ∈ partialOrthant I := by
  constructor
  · rintro h i hi
    have hmem := orthantProj_mem I x
    rw [h] at hmem
    exact hmem i hi
  · intro hx
    ext i
    by_cases hi : i ∈ I
    · rw [orthantProj_ofLp_of_mem x hi, max_eq_right (hx i hi)]
    · exact orthantProj_ofLp_of_notMem x hi

/-- Projecting onto `partialOrthant I` is idempotent. -/
theorem orthantProj_idem (I : Set ι) (x : EuclideanSpace ℝ ι) :
    orthantProj I (orthantProj I x) = orthantProj I x :=
  orthantProj_eq_self_iff.mpr (orthantProj_mem I x)

/-- Projecting the zero vector onto `partialOrthant I` yields zero. -/
theorem orthantProj_zero (I : Set ι) :
    orthantProj I (0 : EuclideanSpace ℝ ι) = 0 :=
  orthantProj_eq_self_iff.mpr (zero_mem_partialOrthant I)

/-- When `I = ∅`, `orthantProj ∅` is the identity map. -/
theorem orthantProj_empty (x : EuclideanSpace ℝ ι) :
    orthantProj (∅ : Set ι) x = x :=
  orthantProj_eq_self_iff.mpr (by simp)

/-- Every partially nonnegative cone `partialOrthant I` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_partialOrthant (I : Set ι) : IsClosed (partialOrthant I) := by
  have heq : partialOrthant I = ⋂ i, ⋂ (_ : i ∈ I), {x : EuclideanSpace ℝ ι | 0 ≤ x.ofLp i} := by
    ext x
    simp [partialOrthant_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)

private lemma sq_orthantProj_sub_le (I : Set ι) (x y : EuclideanSpace ℝ ι) (i : ι) :
    ((orthantProj I x).ofLp i - (orthantProj I y).ofLp i) ^ 2 ≤
      (x.ofLp i - y.ofLp i) ^ 2 := by
  by_cases hi : i ∈ I
  · rw [orthantProj_ofLp_of_mem x hi, orthantProj_ofLp_of_mem y hi]
    rcases le_total 0 (x.ofLp i) with hx | hx <;> rcases le_total 0 (y.ofLp i) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy]
      nlinarith
    · rw [max_eq_left hx, max_eq_right hy]
      nlinarith
    · rw [max_eq_left hx, max_eq_left hy]
      nlinarith
  · rw [orthantProj_ofLp_of_notMem x hi, orthantProj_ofLp_of_notMem y hi]

end PartialOrthantAlgebraic

/-! ### Metric and Hilbert projection properties on `EuclideanSpace ℝ ι` -/

section PartialOrthantMetric

variable {ι : Type*} [Fintype ι]

/-- **Hilbert projection variational inequality for `orthantProj`**: for any `x` and any feasible
point `z ∈ partialOrthant I`, `⟪x - orthantProj I x, z - orthantProj I x⟫ ≤ 0`. -/
theorem inner_sub_orthantProj_le_zero {I : Set ι} (x : EuclideanSpace ℝ ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ partialOrthant I) :
    ⟪x - orthantProj I x, z - orthantProj I x⟫ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (z.ofLp i - (orthantProj I x).ofLp i) * (x.ofLp i - (orthantProj I x).ofLp i) ≤ 0
  by_cases hi : i ∈ I
  · rw [orthantProj_ofLp_of_mem x hi]
    rcases le_total 0 (x.ofLp i) with hxi | hxi
    · rw [max_eq_right hxi, sub_self, mul_zero]
    · rw [max_eq_left hxi, sub_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hz i hi) hxi
  · rw [orthantProj_ofLp_of_notMem x hi, sub_self, mul_zero]

/-- **Non-expansiveness of `orthantProj`**: projecting onto `partialOrthant I` never increases
Euclidean distance. -/
theorem norm_orthantProj_sub_le (I : Set ι) (x y : EuclideanSpace ℝ ι) :
    ‖orthantProj I x - orthantProj I y‖ ≤ ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ sq_orthantProj_sub_le I x y i

/-- `orthantProj I` is `1`-Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_orthantProj (I : Set ι) : LipschitzWith 1 (orthantProj I) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm] using norm_orthantProj_sub_le I x y

/-- Fejér norm contraction of `orthantProj I` toward any feasible point `z ∈ partialOrthant I`. -/
theorem norm_orthantProj_sub_of_mem_le {I : Set ι} (x : EuclideanSpace ℝ ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ partialOrthant I) :
    ‖orthantProj I x - z‖ ≤ ‖x - z‖ := by
  simpa [orthantProj_eq_self_iff.mpr hz] using norm_orthantProj_sub_le I x z

/-- Squared-norm Fejér contraction of `orthantProj I` toward any feasible point
`z ∈ partialOrthant I`. -/
theorem norm_orthantProj_sub_sq_of_mem_le {I : Set ι} (x : EuclideanSpace ℝ ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ partialOrthant I) :
    ‖orthantProj I x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
  sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (norm_orthantProj_sub_of_mem_le x hz)

end PartialOrthantMetric

/-! ### Hoffman's error bound, closedness of linear images, and preimage metric regularity -/

section HoffmanOrthant

private lemma exists_pos_perturbation_mem_partialOrthant {ι : Type*} [Finite ι] {I : Set ι}
    {z w : EuclideanSpace ℝ ι} (hz : z ∈ partialOrthant I)
    (hw : ∀ i ∈ I, z.ofLp i = 0 → 0 ≤ w.ofLp i) :
    ∃ ε : ℝ, 0 < ε ∧ z + ε • w ∈ partialOrthant I := by
  classical
  cases nonempty_fintype ι
  let P : Finset ι := Finset.univ.filter fun i : ι ↦ i ∈ I ∧ 0 < z.ofLp i
  let M : ℝ := 1 + ‖w‖
  have hM_pos : 0 < M := by positivity
  have hw_abs (i : ι) : |w.ofLp i| ≤ M := by
    have h1 : |w.ofLp i| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
    linarith
  by_cases hP : P.Nonempty
  · let m : ℝ := P.inf' hP fun i ↦ z.ofLp i
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hP).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2.2
    refine ⟨m / M, div_pos hm_pos hM_pos, fun i hiI ↦ ?_⟩
    change 0 ≤ z.ofLp i + (m / M) * w.ofLp i
    rcases (hz i hiI).eq_or_lt with hzi0 | hzi_pos
    · have hwi : 0 ≤ w.ofLp i := hw i hiI hzi0.symm
      have hdiv_nn : 0 ≤ m / M := (div_pos hm_pos hM_pos).le
      nlinarith
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiI, hzi_pos⟩
      have hm_le : m ≤ z.ofLp i := Finset.inf'_le (fun j ↦ z.ofLp j) hiP
      have hneg : -(m / M) * M ≤ (m / M) * w.ofLp i := by
        have h1 : -M ≤ w.ofLp i := neg_le_of_abs_le (hw_abs i)
        have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hm_pos hM_pos).le
        linarith
      have hcancel : -(m / M) * M = -m := by
        field_simp [hM_pos.ne']
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    refine ⟨1, zero_lt_one, fun i hiI ↦ ?_⟩
    change 0 ≤ z.ofLp i + 1 * w.ofLp i
    rcases (hz i hiI).eq_or_lt with hzi0 | hzi_pos
    · have hwi : 0 ≤ w.ofLp i := hw i hiI hzi0.symm
      linarith
    · exfalso
      have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiI, hzi_pos⟩
      rw [hP] at hiP
      exact Finset.notMem_empty i hiP

section HoffmanMetric

variable {ι κ : Type*} [Fintype ι]

/-- Active-face normal unit-sphere slice associated with an active index set `J : Finset ι` and
linear map `T`. -/
private def hoffmanSphereSlice (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
    (J : Finset ι) : Set (EuclideanSpace ℝ ι) :=
  {u | ‖u‖ = 1 ∧ (∀ i ∈ J, 0 ≤ u.ofLp i) ∧
    ∀ w : EuclideanSpace ℝ ι, T w = 0 → (∀ i ∈ J, 0 ≤ w.ofLp i) → ⟪u, w⟫ ≤ 0}

private lemma isCompact_hoffmanSphereSlice (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
    (J : Finset ι) : IsCompact (hoffmanSphereSlice T J) := by
  refine (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).of_isClosed_subset ?_ fun u hu ↦ by
    simpa [mem_sphere_zero_iff_norm] using hu.1
  have h1 : IsClosed {u : EuclideanSpace ℝ ι | ‖u‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed {u : EuclideanSpace ℝ ι | ∀ i ∈ J, 0 ≤ u.ofLp i} := by
    have heq : {u : EuclideanSpace ℝ ι | ∀ i ∈ J, 0 ≤ u.ofLp i} =
        ⋂ i, ⋂ (_ : i ∈ J), {u : EuclideanSpace ℝ ι | 0 ≤ u.ofLp i} := by
      ext u; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)
  have h3 : IsClosed {u : EuclideanSpace ℝ ι |
      ∀ w : EuclideanSpace ℝ ι, T w = 0 → (∀ i ∈ J, 0 ≤ w.ofLp i) → ⟪u, w⟫ ≤ 0} := by
    have heq : {u : EuclideanSpace ℝ ι |
        ∀ w : EuclideanSpace ℝ ι, T w = 0 → (∀ i ∈ J, 0 ≤ w.ofLp i) → ⟪u, w⟫ ≤ 0} =
        ⋂ w : EuclideanSpace ℝ ι, ⋂ (_ : T w = 0), ⋂ (_ : ∀ i ∈ J, 0 ≤ w.ofLp i),
          {u : EuclideanSpace ℝ ι | ⟪u, w⟫ ≤ 0} := by
      ext u; simp
    rw [heq]
    exact isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  exact h1.inter (h2.inter h3)

private lemma map_ne_zero_of_mem_hoffmanSphereSlice
    {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ} {J : Finset ι} {u : EuclideanSpace ℝ ι}
    (hu : u ∈ hoffmanSphereSlice T J) : T u ≠ 0 := by
  intro hTu
  have hle : ⟪u, u⟫ ≤ 0 := hu.2.2 u hTu hu.2.1
  rw [real_inner_self_eq_norm_sq, hu.1] at hle
  norm_num at hle

variable [Fintype κ]

private lemma exists_pos_norm_map_lower_bound_hoffmanSphereSlice
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (J : Finset ι) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ hoffmanSphereSlice T J, δ ≤ ‖T u‖ := by
  by_cases hne : (hoffmanSphereSlice T J).Nonempty
  · have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ ‖T u‖) :=
      continuous_norm.comp T.continuous_of_finiteDimensional
    obtain ⟨u₀, hu₀, hmin⟩ :=
      (isCompact_hoffmanSphereSlice T J).exists_isMinOn hne hcont.continuousOn
    refine ⟨‖T u₀‖, norm_pos_iff.mpr (map_ne_zero_of_mem_hoffmanSphereSlice hu₀), ?_⟩
    intro u hu
    exact hmin hu
  · refine ⟨1, zero_lt_one, fun u hu ↦ False.elim (hne ⟨u, hu⟩)⟩

/-- **Hoffman's uniform fiber error bound on `partialOrthant I`**: for every index subset
`I : Set ι` and linear map `T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ`, there exists a
constant `K > 0` such that for every `x ∈ partialOrthant I` and every `y ∈ T '' partialOrthant I`,
some `z ∈ partialOrthant I ∩ T ⁻¹' {y}` satisfies `‖x - z‖ ≤ K * ‖T x - y‖`. -/
theorem exists_hoffman_bound_partialOrthant (I : Set ι)
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ partialOrthant I, ∀ y ∈ T '' partialOrthant I,
      ∃ z ∈ partialOrthant I ∩ T ⁻¹' {y}, ‖x - z‖ ≤ K * ‖T x - y‖ := by
  classical
  choose δ hδ_pos hδ_bound using exists_pos_norm_map_lower_bound_hoffmanSphereSlice T
  let δMin : ℝ := (Finset.univ : Finset (Finset ι)).inf' Finset.univ_nonempty δ
  have hδMin_pos : 0 < δMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun J _ ↦ hδ_pos J
  refine ⟨δMin⁻¹, inv_pos.mpr hδMin_pos, fun x hx y hy ↦ ?_⟩
  let F : Set (EuclideanSpace ℝ ι) := partialOrthant I ∩ T ⁻¹' {y}
  have hF_ne : F.Nonempty := by
    rcases hy with ⟨z₀, hz₀, rfl⟩
    exact ⟨z₀, hz₀, rfl⟩
  have hF_closed : IsClosed F :=
    (isClosed_partialOrthant I).inter
      (isClosed_singleton.preimage T.continuous_of_finiteDimensional)
  have hF_conv : Convex ℝ F :=
    (convex_partialOrthant I).inter ((convex_singleton y).linear_preimage T)
  obtain ⟨z, hzF, hz_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hF_ne hF_closed.isComplete hF_conv x
  have hz_vi : ∀ z' ∈ F, ⟪x - z, z' - z⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hF_conv hzF).mp hz_min
  refine ⟨z, hzF, ?_⟩
  by_cases hxz : x = z
  · subst hxz
    rw [sub_self, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hδMin_pos.le) (norm_nonneg (T x - y))
  · have hnorm_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    let u : EuclideanSpace ℝ ι := ‖x - z‖⁻¹ • (x - z)
    let J : Finset ι := Finset.univ.filter fun i : ι ↦ i ∈ I ∧ z.ofLp i = 0
    have hu_mem : u ∈ hoffmanSphereSlice T J := by
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      · intro i hiJ
        obtain ⟨_, hiI, hzi⟩ := Finset.mem_filter.mp hiJ
        change 0 ≤ ‖x - z‖⁻¹ * (x.ofLp i - z.ofLp i)
        rw [hzi, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hx i hiI)
      · intro w hTw hwJ
        have hw_act : ∀ i ∈ I, z.ofLp i = 0 → 0 ≤ w.ofLp i := fun i hiI hzi ↦
          hwJ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiI, hzi⟩)
        obtain ⟨ε, hε_pos, hzε_orth⟩ := exists_pos_perturbation_mem_partialOrthant hzF.1 hw_act
        have hzε_F : z + ε • w ∈ F := by
          refine ⟨hzε_orth, ?_⟩
          simp only [mem_preimage, mem_singleton_iff, map_add, map_smul, hTw, smul_zero, add_zero]
          exact hzF.2
        have hvi := hz_vi (z + ε • w) hzε_F
        rw [add_sub_cancel_left, inner_smul_right] at hvi
        have hinner_le : ⟪x - z, w⟫ ≤ 0 :=
          nonpos_of_mul_nonpos_right hvi hε_pos
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) hinner_le
    have hδ_le : δMin ≤ ‖T u‖ :=
      (Finset.inf'_le δ (Finset.mem_univ J)).trans (hδ_bound J u hu_mem)
    have hTu_eq : ‖T u‖ = ‖x - z‖⁻¹ * ‖T x - y‖ := by
      have hTz : T z = y := hzF.2
      rw [show T u = ‖x - z‖⁻¹ • (T x - y) by rw [← hTz, ← map_sub, ← map_smul],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    rw [hTu_eq] at hδ_le
    have hmul : δMin * ‖x - z‖ ≤ ‖T x - y‖ := by
      have h1 := mul_le_mul_of_nonneg_right hδ_le hnorm_pos.le
      rwa [mul_comm (‖x - z‖⁻¹), mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one] at h1
    calc ‖x - z‖ = δMin⁻¹ * (δMin * ‖x - z‖) := (inv_mul_cancel_left₀ hδMin_pos.ne' _).symm
      _ ≤ δMin⁻¹ * ‖T x - y‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδMin_pos.le)

/-- Infimum-distance formulation of Hoffman's fiber error bound on `partialOrthant I`. -/
theorem exists_infDist_fiber_le_partialOrthant (I : Set ι)
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ partialOrthant I, ∀ y ∈ T '' partialOrthant I,
      Metric.infDist x (partialOrthant I ∩ T ⁻¹' {y}) ≤ K * ‖T x - y‖ := by
  obtain ⟨K, hK_pos, hK⟩ := exists_hoffman_bound_partialOrthant I T
  refine ⟨K, hK_pos, fun x hx y hy ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := hK x hx y hy
  exact (Metric.infDist_le_dist_of_mem hz).trans (by simpa [dist_eq_norm] using hxz)

end HoffmanMetric

/-- **Closedness of linear images of partially nonnegative cones**: for every index subset
`I : Set ι` and linear map `T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ`, the image
`T '' partialOrthant I` is closed in `EuclideanSpace ℝ κ`. -/
theorem isClosed_image_partialOrthant {ι κ : Type*} [Finite ι] [Finite κ] (I : Set ι)
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) :
    IsClosed (T '' partialOrthant I) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨K, hK_pos, hK⟩ := exists_hoffman_bound_partialOrthant I T
  refine IsSeqClosed.isClosed fun ySeq y hy_mem hy_lim ↦ ?_
  have hex : ∀ n : ℕ, ∃ z ∈ partialOrthant I, T z = ySeq n ∧ ‖z‖ ≤ K * ‖ySeq n‖ := fun n ↦ by
    obtain ⟨z, ⟨hz_orth, hz_eq⟩, hnorm⟩ := hK 0 (zero_mem_partialOrthant I) (ySeq n) (hy_mem n)
    refine ⟨z, hz_orth, hz_eq, ?_⟩
    simpa [zero_sub, norm_neg, map_zero] using hnorm
  choose zSeq hz_orth hz_eq hz_norm using hex
  have hev_ball : ∀ᶠ n in atTop, zSeq n ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι)
      (K * (‖y‖ + 1)) := by
    have hy_ev : ∀ᶠ n in atTop, ‖ySeq n‖ < ‖y‖ + 1 :=
      (hy_lim.norm).eventually (gt_mem_nhds (by linarith))
    refine hy_ev.mono fun n hn ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hz_norm n).trans (mul_le_mul_of_nonneg_left hn.le hK_pos.le)
  obtain ⟨z, _, φ, hφ, hz_lim⟩ := tendsto_subseq_of_frequently_bounded
    Metric.isBounded_closedBall hev_ball.frequently
  have hz_in : z ∈ partialOrthant I :=
    (isClosed_partialOrthant I).mem_of_tendsto hz_lim (Eventually.of_forall fun n ↦ hz_orth (φ n))
  have hTz_lim : Tendsto (fun n ↦ T (zSeq (φ n))) atTop (𝓝 (T z)) :=
    (T.continuous_of_finiteDimensional.tendsto z).comp hz_lim
  have hy_sub : Tendsto (fun n ↦ ySeq (φ n)) atTop (𝓝 y) :=
    hy_lim.comp hφ.tendsto_atTop
  have hTz_eq : T z = y := tendsto_nhds_unique
    (by simpa only [Function.comp_def, hz_eq] using hTz_lim) hy_sub
  exact ⟨z, hz_in, hTz_eq⟩

section HoffmanPreimage

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Uniform set-preimage metric regularity on `partialOrthant I`**: there exists `K > 0` such
that for every nonempty subset `S ⊆ T '' partialOrthant I`, `partialOrthant I ∩ T ⁻¹' S` is
nonempty and `Metric.infDist x (partialOrthant I ∩ T ⁻¹' S) ≤ K * Metric.infDist (T x) S` for all
`x ∈ partialOrthant I`. -/
theorem exists_infDist_preimage_le_partialOrthant (I : Set ι)
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Set (EuclideanSpace ℝ κ), S.Nonempty →
      S ⊆ T '' partialOrthant I →
        (partialOrthant I ∩ T ⁻¹' S).Nonempty ∧
          ∀ x ∈ partialOrthant I,
            Metric.infDist x (partialOrthant I ∩ T ⁻¹' S) ≤ K * Metric.infDist (T x) S := by
  obtain ⟨K, hK_pos, hK⟩ := exists_hoffman_bound_partialOrthant I T
  refine ⟨K, hK_pos, fun S hS_ne hS_sub ↦ ?_⟩
  have hpre_ne : (partialOrthant I ∩ T ⁻¹' S).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hS_ne
    obtain ⟨z₀, hz₀, rfl⟩ := hS_sub hy₀
    exact ⟨z₀, hz₀, hy₀⟩
  refine ⟨hpre_ne, fun x hx ↦ ?_⟩
  have hle_inv : K⁻¹ * Metric.infDist x (partialOrthant I ∩ T ⁻¹' S) ≤ Metric.infDist (T x) S := by
    refine (Metric.le_infDist hS_ne).mpr fun y hyS ↦ ?_
    obtain ⟨z, ⟨hz_orth, hz_eq⟩, hxz⟩ := hK x hx y (hS_sub hyS)
    have hz_mem : z ∈ partialOrthant I ∩ T ⁻¹' S := by
      refine ⟨hz_orth, ?_⟩
      simpa [mem_preimage, show T z = y from hz_eq] using hyS
    have hdist_le : Metric.infDist x (partialOrthant I ∩ T ⁻¹' S) ≤ K * dist (T x) y :=
      (Metric.infDist_le_dist_of_mem hz_mem).trans (by simpa [dist_eq_norm] using hxz)
    calc K⁻¹ * Metric.infDist x (partialOrthant I ∩ T ⁻¹' S)
        ≤ K⁻¹ * (K * dist (T x) y) :=
          mul_le_mul_of_nonneg_left hdist_le (inv_nonneg.mpr hK_pos.le)
      _ = dist (T x) y := inv_mul_cancel_left₀ hK_pos.ne' _
  calc Metric.infDist x (partialOrthant I ∩ T ⁻¹' S)
      = K * (K⁻¹ * Metric.infDist x (partialOrthant I ∩ T ⁻¹' S)) :=
        (mul_inv_cancel_left₀ hK_pos.ne' _).symm
    _ ≤ K * Metric.infDist (T x) S := mul_le_mul_of_nonneg_left hle_inv hK_pos.le

end HoffmanPreimage

end HoffmanOrthant

/-! ### Concrete planar witness and rotated second-order cone sharpness counterexample -/

section Witnesses

/-- Explicit `Fin 2` coordinate-projection evaluation: projecting `!₂[3, -4]` onto the upper
half-plane `partialOrthant {(1 : Fin 2)}` yields `!₂[3, 0]`. -/
private theorem orthantProj_fin2_witness :
    orthantProj {(1 : Fin 2)} !₂[(3 : ℝ), -4] = !₂[(3 : ℝ), 0] := by
  ext i
  fin_cases i
  · rw [orthantProj_ofLp_of_notMem _ (by decide)]
    rfl
  · rw [orthantProj_ofLp_of_mem _ (by simp)]
    norm_num

/-- Planar difference-onto-first-axis linear map `(x₀, x₁) ↦ (x₀ - x₁, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarDiffProj : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x.ofLp 0 - x.ofLp 1, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp; ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp; ring

theorem planarDiffProj_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiffProj x = !₂[x.ofLp 0 - x.ofLp 1, 0] := by
  rw [planarDiffProj]
  rfl

@[simp, grind =]
theorem planarDiffProj_ofLp_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (planarDiffProj x).ofLp 0 = x.ofLp 0 - x.ofLp 1 := by
  rw [planarDiffProj_def]
  rfl

@[simp, grind =]
theorem planarDiffProj_ofLp_one (x : EuclideanSpace ℝ (Fin 2)) :
    (planarDiffProj x).ofLp 1 = 0 := by
  rw [planarDiffProj_def]
  rfl

/-- The image of the upper half-plane `partialOrthant {(1 : Fin 2)}` under `planarDiffProj` is the
horizontal axis `{y | y.ofLp 1 = 0}`. -/
theorem image_planarDiffProj_partialOrthant :
    planarDiffProj '' partialOrthant {(1 : Fin 2)} =
      {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 1 = 0} := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    simp
  · intro hy
    refine ⟨!₂[y.ofLp 0, 0], ?_, ?_⟩
    · intro i hi
      rw [mem_singleton_iff] at hi
      subst hi
      norm_num
    · ext i
      fin_cases i
      · simp
      · simpa using hy.symm

/-- Explicit unit-constant (`K = 1`) Hoffman witness for `planarDiffProj` on
`partialOrthant {(1 : Fin 2)}`. -/
private theorem hoffman_bound_planarDiffProj_witness :
    ∀ x ∈ partialOrthant {(1 : Fin 2)},
      ∀ y ∈ planarDiffProj '' partialOrthant {(1 : Fin 2)},
        ∃ z ∈ partialOrthant {(1 : Fin 2)} ∩ planarDiffProj ⁻¹' {y},
          ‖x - z‖ = ‖planarDiffProj x - y‖ := by
  intro x hx y hy
  have hy1 : y.ofLp 1 = 0 := by
    rw [image_planarDiffProj_partialOrthant] at hy
    exact hy
  refine ⟨!₂[y.ofLp 0 + x.ofLp 1, x.ofLp 1], ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [mem_singleton_iff] at hi
    subst hi
    exact hx 1 (mem_singleton 1)
  · rw [mem_preimage, mem_singleton_iff]
    ext i
    fin_cases i
    · simp
    · simpa using hy1.symm
  · congr 1
    ext i
    fin_cases i
    · simp [sub_eq_add_neg, add_assoc, add_comm]
    · simp [hy1]

/-- Rotated second-order (Lorentz) cone `{(x₀, x₁, x₂) ∈ ℝ³ | 0 ≤ x₁, 0 ≤ x₂, x₀² ≤ x₁ x₂}` in
`EuclideanSpace ℝ (Fin 3)`. -/
def rotatedSecondOrderCone : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x.ofLp 1 ∧ 0 ≤ x.ofLp 2 ∧ (x.ofLp 0) ^ 2 ≤ x.ofLp 1 * x.ofLp 2}

theorem rotatedSecondOrderCone_def :
    rotatedSecondOrderCone =
      {x : EuclideanSpace ℝ (Fin 3) |
        0 ≤ x.ofLp 1 ∧ 0 ≤ x.ofLp 2 ∧ (x.ofLp 0) ^ 2 ≤ x.ofLp 1 * x.ofLp 2} := by
  rw [rotatedSecondOrderCone]

@[grind =]
theorem mem_rotatedSecondOrderCone_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ rotatedSecondOrderCone ↔
      0 ≤ x.ofLp 1 ∧ 0 ≤ x.ofLp 2 ∧ (x.ofLp 0) ^ 2 ≤ x.ofLp 1 * x.ofLp 2 :=
  Iff.rfl

/-- Coordinate projection `(x₀, x₁, x₂) ↦ (x₀, x₁)` from `EuclideanSpace ℝ (Fin 3)` to
`EuclideanSpace ℝ (Fin 2)`. -/
def coordProj32 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x.ofLp 0, x.ofLp 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

theorem coordProj32_def (x : EuclideanSpace ℝ (Fin 3)) :
    coordProj32 x = !₂[x.ofLp 0, x.ofLp 1] := by
  rw [coordProj32]
  rfl

@[simp, grind =]
theorem coordProj32_ofLp_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (coordProj32 x).ofLp 0 = x.ofLp 0 := by
  rw [coordProj32_def]
  rfl

@[simp, grind =]
theorem coordProj32_ofLp_one (x : EuclideanSpace ℝ (Fin 3)) :
    (coordProj32 x).ofLp 1 = x.ofLp 1 := by
  rw [coordProj32_def]
  rfl

/-- The origin belongs to `rotatedSecondOrderCone`. -/
theorem zero_mem_rotatedSecondOrderCone :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ rotatedSecondOrderCone := by
  simp [mem_rotatedSecondOrderCone_iff]

/-- `rotatedSecondOrderCone` is invariant under nonnegative scalar multiplication. -/
theorem smul_mem_rotatedSecondOrderCone {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 ≤ c) (hx : x ∈ rotatedSecondOrderCone) :
    c • x ∈ rotatedSecondOrderCone := by
  obtain ⟨hx1, hx2, hsq⟩ := hx
  refine ⟨mul_nonneg hc hx1, mul_nonneg hc hx2, ?_⟩
  change (c * x.ofLp 0) ^ 2 ≤ (c * x.ofLp 1) * (c * x.ofLp 2)
  nlinarith [sq_nonneg c]

/-- `rotatedSecondOrderCone` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_rotatedSecondOrderCone : IsClosed rotatedSecondOrderCone := by
  have c0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have c1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  have c2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  exact (isClosed_le continuous_const c1).inter
    ((isClosed_le continuous_const c2).inter (isClosed_le (c0.pow 2) (c1.mul c2)))

/-- `rotatedSecondOrderCone` is convex in `EuclideanSpace ℝ (Fin 3)`. -/
theorem convex_rotatedSecondOrderCone : Convex ℝ rotatedSecondOrderCone := by
  rintro u ⟨hu1, hu2, husq⟩ v ⟨hv1, hv2, hvsq⟩ a b ha hb -
  refine ⟨add_nonneg (mul_nonneg ha hu1) (mul_nonneg hb hv1),
    add_nonneg (mul_nonneg ha hu2) (mul_nonneg hb hv2), ?_⟩
  change (a * u.ofLp 0 + b * v.ofLp 0) ^ 2 ≤
    (a * u.ofLp 1 + b * v.ofLp 1) * (a * u.ofLp 2 + b * v.ofLp 2)
  have hcross : 2 * (u.ofLp 0 * v.ofLp 0) ≤ u.ofLp 1 * v.ofLp 2 + v.ofLp 1 * u.ofLp 2 := by
    have hprod : (u.ofLp 0 * v.ofLp 0) ^ 2 ≤
        (u.ofLp 1 * u.ofLp 2) * (v.ofLp 1 * v.ofLp 2) := by
      calc (u.ofLp 0 * v.ofLp 0) ^ 2 = (u.ofLp 0) ^ 2 * (v.ofLp 0) ^ 2 := by ring
        _ ≤ (u.ofLp 1 * u.ofLp 2) * (v.ofLp 1 * v.ofLp 2) :=
          mul_le_mul husq hvsq (sq_nonneg _) (mul_nonneg hu1 hu2)
    have hsum_nn : 0 ≤ u.ofLp 1 * v.ofLp 2 + v.ofLp 1 * u.ofLp 2 := by positivity
    nlinarith [sq_nonneg (u.ofLp 1 * v.ofLp 2 - v.ofLp 1 * u.ofLp 2)]
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- **Non-polyhedral sharpness of `isClosed_image_partialOrthant`**: although
`rotatedSecondOrderCone` is a nonempty closed convex cone in `EuclideanSpace ℝ (Fin 3)`, its
coordinate projection `coordProj32 '' rotatedSecondOrderCone` is *not* closed in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isClosed_image_rotatedSecondOrderCone :
    ¬ IsClosed (coordProj32 '' rotatedSecondOrderCone) := by
  intro hclosed
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[(1 : ℝ), ((n : ℝ) + 1)⁻¹]
  have hy_mem : ∀ n : ℕ, ySeq n ∈ coordProj32 '' rotatedSecondOrderCone := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨!₂[(1 : ℝ), ((n : ℝ) + 1)⁻¹, (n : ℝ) + 1], ⟨?_, ?_, ?_⟩, ?_⟩
    · exact inv_nonneg.mpr hn_pos.le
    · exact hn_pos.le
    · change (1 : ℝ) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)
      rw [inv_mul_cancel₀ hn_pos.ne']
      norm_num
    · ext i
      fin_cases i <;> rfl
  have hy_lim : Tendsto ySeq atTop (𝓝 !₂[(1 : ℝ), 0]) := by
    have hcont : Continuous (fun t : ℝ ↦ !₂[(1 : ℝ), t]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_id
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (hcont.tendsto 0).comp h0
  have hlim_mem : !₂[(1 : ℝ), 0] ∈ coordProj32 '' rotatedSecondOrderCone :=
    hclosed.mem_of_tendsto hy_lim (Eventually.of_forall hy_mem)
  rcases hlim_mem with ⟨x, ⟨_, _, hx_sq⟩, hx_proj⟩
  have hx0 : x.ofLp 0 = 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hx_proj
  have hx1 : x.ofLp 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hx_proj
  rw [hx0, hx1] at hx_sq
  norm_num at hx_sq

/-- **Non-polyhedral sharpness of `exists_hoffman_bound_partialOrthant`**: no global Hoffman
constant `K > 0` can bound fiber norms `‖z‖ ≤ K * ‖y‖` over
`y ∈ coordProj32 '' rotatedSecondOrderCone`. -/
theorem not_exists_hoffman_bound_rotatedSecondOrderCone :
    ¬ ∃ K : ℝ, 0 < K ∧ ∀ y ∈ coordProj32 '' rotatedSecondOrderCone,
      ∃ z ∈ rotatedSecondOrderCone ∩ coordProj32 ⁻¹' {y}, ‖z‖ ≤ K * ‖y‖ := by
  rintro ⟨K, hK_pos, hK⟩
  obtain ⟨n, hnK⟩ := exists_nat_gt (2 * K)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let y : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), ((n : ℝ) + 1)⁻¹]
  have hy_mem : y ∈ coordProj32 '' rotatedSecondOrderCone := by
    refine ⟨!₂[(1 : ℝ), ((n : ℝ) + 1)⁻¹, (n : ℝ) + 1], ⟨inv_nonneg.mpr hn_pos.le, hn_pos.le, ?_⟩,
      by ext i; fin_cases i <;> rfl⟩
    change (1 : ℝ) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)
    rw [inv_mul_cancel₀ hn_pos.ne']
    norm_num
  obtain ⟨z, ⟨⟨_, _, hz_sq⟩, hz_proj⟩, hz_norm⟩ := hK y hy_mem
  rw [mem_preimage, mem_singleton_iff] at hz_proj
  have hz0 : z.ofLp 0 = 1 := by
    simpa [y] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hz_proj
  have hz1 : z.ofLp 1 = ((n : ℝ) + 1)⁻¹ := by
    simpa [y] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hz_proj
  rw [hz0, hz1] at hz_sq
  have hz2_ge : (n : ℝ) + 1 ≤ z.ofLp 2 := by
    have hmul := mul_le_mul_of_nonneg_left hz_sq hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    linarith
  have hz_ge : (n : ℝ) + 1 ≤ ‖z‖ := by
    have hcoord : |z.ofLp 2| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2
    exact hz2_ge.trans ((le_abs_self _).trans hcoord)
  have hy_le : ‖y‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg y) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    change (1 : ℝ) ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 2 ^ 2
    nlinarith [inv_nonneg.mpr hn_pos.le]
  have hcontr : (n : ℝ) + 1 ≤ 2 * K :=
    hz_ge.trans (hz_norm.trans ((mul_le_mul_of_nonneg_left hy_le hK_pos.le).trans (by linarith)))
  linarith

end Witnesses

end PaperLib.Optimization
