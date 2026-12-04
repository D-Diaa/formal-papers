module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Measure-Zero Subspaces and Polynomial Zero Loci on the Unit Sphere

Under the uniform Borel probability measure `TauCeti.Probability.uniformSphereMeasure` on the unit
sphere `Metric.sphere (0 : E) 1` of a finite-dimensional real inner product space `E`, proper
linear subspaces, radial normalizations of suitable proper affine subspaces, and proper algebraic
hypersurfaces in dimension at least two all have measure zero.

Specifically:
1. For any proper linear subspace `W : Submodule ℝ E` (`Module.finrank ℝ W < Module.finrank ℝ E`),
   the spherical slice `{u | (u : E) ∈ W}` has `uniformSphereMeasure` equal to `0`, because its
   open radial cone `Set.Ioo (0 : ℝ) 1 • ...` lies inside `W`, which has Haar volume `0`.
2. For an affine subspace `M : AffineSubspace ℝ E`, the radial normalization image
   `{u | ∃ x ∈ (M : Set E), x ≠ 0 ∧ NormedSpace.normalize x = (u : E)}` (and the direct slice
   `{u | (u : E) ∈ (M : Set E)}`) has `uniformSphereMeasure` equal to `0` whenever either
   `(0 : E) ∈ M` and `Module.finrank ℝ M.direction < Module.finrank ℝ E`, or unconditionally
   whenever `Module.finrank ℝ M.direction + 1 < Module.finrank ℝ E` (since any nonempty `M` lies
   in `M.direction ⊔ Submodule.span ℝ {x₀}`).
3. On `EuclideanSpace ℝ (Fin d)` with `2 ≤ d`, every multivariate polynomial
   `p : MvPolynomial (Fin d) ℝ` satisfies a zero-locus dichotomy on `Metric.sphere 0 1`: either
   its spherical zero locus has `uniformSphereMeasure` equal to `0`, or `p` vanishes identically
   on `Metric.sphere 0 1`. This is proved via inverse stereographic projection from `ℝ^{d-1}`,
   which is globally `2`-Lipschitz, clears polynomial denominators of degree `p.totalDegree`, and
   pushes Lebesgue-null algebraic zero loci in `ℝ^{d-1}` to `(d - 1)`-Hausdorff-null sets on the
   unit sphere (with the omitted pole forming a singleton in a `1`-dimensional subspace).
4. An explicit counterexample on `Fin 1` (`d = 1`) demonstrates the sharpness of the dimension
   bound `2 ≤ d`: on the zero-dimensional sphere `S⁰ ⊂ ℝ¹`, the linear polynomial `X 0 - 1`
   vanishes at `+1` (mass `1 / 2 ≠ 0`) while taking value `-2 ≠ 0` at `-1`.

## Main declarations

* `ProbabilityTheory.uniformSphereMeasure_submodule_eq_zero`,
  `ProbabilityTheory.ae_notMem_submodule_uniformSphereMeasure`: proper linear subspaces have
  uniform sphere measure zero.
* `ProbabilityTheory.uniformSphereMeasure_affineSubspace_of_zero_mem`,
  `ProbabilityTheory.uniformSphereMeasure_image_normalize_affineSubspace_of_zero_mem`: affine
  subspaces containing `0` of strictly smaller dimension have uniform sphere measure zero both
  directly and under radial normalization.
* `ProbabilityTheory.uniformSphereMeasure_affineSubspace_of_finrank_add_one_lt`,
  `ProbabilityTheory.uniformSphereMeasure_image_normalize_affineSubspace_of_finrank_add_one_lt`:
  affine subspaces of codimension at least two have uniform sphere measure zero both directly and
  under radial normalization, without assuming `0 ∈ M` or `0 ∉ M`.
* `ProbabilityTheory.uniformSphereMeasure_mvPolynomial_zero_locus_eq_zero_or_forall`,
  `ProbabilityTheory.ae_mvPolynomial_eval_ne_zero_uniformSphereMeasure`: multivariate polynomial
  zero-locus dichotomy and almost-everywhere nonvanishing on `S^{d-1}` for `2 ≤ d`.
* `ProbabilityTheory.uniformSphereMeasure_fin_one_zero_locus_sharpness`: dimension-sharpness
  counterexample at `d = 1`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Proper Linear Subspaces -/

section Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The intersection of the unit sphere `Metric.sphere (0 : E) 1` with any proper linear subspace
`W` (`Module.finrank ℝ W < Module.finrank ℝ E`) has `uniformSphereMeasure` equal to `0`. -/
theorem uniformSphereMeasure_submodule_eq_zero (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W < Module.finrank ℝ E) :
    TauCeti.Probability.uniformSphereMeasure E
      {u : sphere (0 : E) 1 | (u : E) ∈ W} = 0 := by
  set S : Set (sphere (0 : E) 1) := {u | (u : E) ∈ W}
  have hS : MeasurableSet S :=
    W.isClosed_of_finiteDimensional.measurableSet.preimage measurable_subtype_coe
  have hW_ne_top : W ≠ ⊤ := by
    rintro rfl
    simp at hW
  have hvol_W : (volume : Measure E) (W : Set E) = 0 :=
    Measure.addHaar_submodule volume W hW_ne_top
  have hcone_sub : Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' S) ⊆ (W : Set E) := by
    rintro _ ⟨r, -, _, ⟨u, hu, rfl⟩, rfl⟩
    exact W.smul_mem r hu
  have htoSphere : (volume : Measure E).toSphere S = 0 := by
    rw [Measure.toSphere_apply' volume hS, measure_mono_null hcone_sub hvol_W, mul_zero]
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, htoSphere, smul_zero]

/-- Almost every unit vector under `uniformSphereMeasure E` lies outside any proper linear
subspace `W` (`Module.finrank ℝ W < Module.finrank ℝ E`). -/
theorem ae_notMem_submodule_uniformSphereMeasure (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W < Module.finrank ℝ E) :
    ∀ᵐ (u : sphere (0 : E) 1) ∂TauCeti.Probability.uniformSphereMeasure E, (u : E) ∉ W := by
  have heq : {u : sphere (0 : E) 1 | ¬ (u : E) ∉ W} = {u : sphere (0 : E) 1 | (u : E) ∈ W} := by
    ext u
    simp
  rw [ae_iff, heq]
  exact uniformSphereMeasure_submodule_eq_zero W hW

end Submodule

/-! ### Proper Affine Subspaces and Radial Normalization Images -/

section AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An affine subspace `M` containing `0` whose direction has strictly smaller dimension than `E`
intersects the unit sphere in a set of `uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_affineSubspace_of_zero_mem (M : AffineSubspace ℝ E)
    (h0 : (0 : E) ∈ M) (hM : Module.finrank ℝ M.direction < Module.finrank ℝ E) :
    TauCeti.Probability.uniformSphereMeasure E
      {u : sphere (0 : E) 1 | (u : E) ∈ (M : Set E)} = 0 := by
  refine measure_mono_null (fun u hu ↦ ?_) (uniformSphereMeasure_submodule_eq_zero M.direction hM)
  have hdir : (u : E) -ᵥ (0 : E) ∈ M.direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem h0 (u : E)).mpr hu
  simpa using hdir

/-- For an affine subspace `M` containing `0` with `Module.finrank ℝ M.direction <
Module.finrank ℝ E`, the radial normalization image of `M \ {0}` on the unit sphere has
`uniformSphereMeasure` equal to `0`. -/
theorem uniformSphereMeasure_image_normalize_affineSubspace_of_zero_mem (M : AffineSubspace ℝ E)
    (h0 : (0 : E) ∈ M) (hM : Module.finrank ℝ M.direction < Module.finrank ℝ E) :
    TauCeti.Probability.uniformSphereMeasure E
      {u : sphere (0 : E) 1 |
        ∃ x ∈ (M : Set E), x ≠ 0 ∧ NormedSpace.normalize x = (u : E)} = 0 := by
  refine measure_mono_null ?_ (uniformSphereMeasure_submodule_eq_zero M.direction hM)
  rintro u ⟨x, hx, -, hnorm⟩
  have hx_dir : x ∈ M.direction := by
    have h := (AffineSubspace.vsub_right_mem_direction_iff_mem h0 x).mpr hx
    simpa using h
  change (u : E) ∈ M.direction
  rw [← hnorm, NormedSpace.normalize]
  exact M.direction.smul_mem ‖x‖⁻¹ hx_dir

/-- For any affine subspace `M` of codimension at least two
(`Module.finrank ℝ M.direction + 1 < Module.finrank ℝ E`), the radial normalization image of
`M \ {0}` on the unit sphere has `uniformSphereMeasure` equal to `0`. -/
theorem uniformSphereMeasure_image_normalize_affineSubspace_of_finrank_add_one_lt
    (M : AffineSubspace ℝ E) (hM : Module.finrank ℝ M.direction + 1 < Module.finrank ℝ E) :
    TauCeti.Probability.uniformSphereMeasure E
      {u : sphere (0 : E) 1 |
        ∃ x ∈ (M : Set E), x ≠ 0 ∧ NormedSpace.normalize x = (u : E)} = 0 := by
  rcases (M : Set E).eq_empty_or_nonempty with h_empty | ⟨x₀, hx₀⟩
  · have hempty : {u : sphere (0 : E) 1 |
        ∃ x ∈ (M : Set E), x ≠ 0 ∧ NormedSpace.normalize x = (u : E)} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro u ⟨x, hx, -⟩
      rw [h_empty] at hx
      exact hx
    rw [hempty, measure_empty]
  · let W : Submodule ℝ E := M.direction ⊔ Submodule.span ℝ {x₀}
    have hW_lt : Module.finrank ℝ W < Module.finrank ℝ E := by
      by_cases hx₀_dir : x₀ ∈ M.direction
      · have hW_eq : W = M.direction :=
          le_antisymm (sup_le le_rfl (Submodule.span_le.mpr (singleton_subset_iff.mpr hx₀_dir)))
            le_sup_left
        rw [hW_eq]
        omega
      · rw [show Module.finrank ℝ W = Module.finrank ℝ M.direction + 1 from
          Submodule.finrank_sup_span_singleton hx₀_dir]
        exact hM
    refine measure_mono_null ?_ (uniformSphereMeasure_submodule_eq_zero W hW_lt)
    rintro u ⟨x, hx, -, hnorm⟩
    have hsub : x - x₀ ∈ M.direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x).mpr hx
    have hxW : x ∈ W := by
      have h1 : x - x₀ ∈ W := Submodule.mem_sup_left hsub
      have h2 : x₀ ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀)
      simpa only [sub_add_cancel] using W.add_mem h1 h2
    change (u : E) ∈ W
    rw [← hnorm, NormedSpace.normalize]
    exact W.smul_mem ‖x‖⁻¹ hxW

/-- Any affine subspace `M` of codimension at least two
(`Module.finrank ℝ M.direction + 1 < Module.finrank ℝ E`) intersects the unit sphere in a set of
`uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_affineSubspace_of_finrank_add_one_lt
    (M : AffineSubspace ℝ E) (hM : Module.finrank ℝ M.direction + 1 < Module.finrank ℝ E) :
    TauCeti.Probability.uniformSphereMeasure E
      {u : sphere (0 : E) 1 | (u : E) ∈ (M : Set E)} = 0 := by
  refine measure_mono_null (fun u hu ↦ ?_)
    (uniformSphereMeasure_image_normalize_affineSubspace_of_finrank_add_one_lt M hM)
  have hu_norm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : (u : E) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  exact ⟨(u : E), hu, hu_ne, NormedSpace.normalize_eq_self_of_norm_eq_one hu_norm⟩

end AffineSubspace

/-! ### Multivariate Polynomial Zero-Locus Dichotomy via Stereographic Projection -/

section MvPolynomialZeroLocus

private def stereoChart (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2))
    (fun j ↦ 2 * y j / (1 + ‖y‖ ^ 2)))

private lemma stereoChart_apply_zero (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoChart n y 0 = (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) := by
  rfl

private lemma stereoChart_apply_succ (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    stereoChart n y j.succ = 2 * y j / (1 + ‖y‖ ^ 2) := by
  rfl

private lemma euclideanSpace_norm_sq {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    ‖y‖ ^ 2 = ∑ j : ι, (y j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma stereoChart_mem_sphere (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    stereoChart n y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hden : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hsq : ‖stereoChart n y‖ ^ 2 = 1 := by
    rw [euclideanSpace_norm_sq, Fin.sum_univ_succ, stereoChart_apply_zero]
    simp_rw [stereoChart_apply_succ, div_pow, ← Finset.sum_div]
    have hsum : ∑ j : Fin n, (2 * y j) ^ 2 = 4 * ‖y‖ ^ 2 := by
      rw [euclideanSpace_norm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    field_simp
    ring
  nlinarith [norm_nonneg (stereoChart n y)]

private lemma stereoChart_surj_of_ne_neg_e0 (n : ℕ)
    {u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hu : (u : EuclideanSpace ℝ (Fin (n + 1))) ≠ -EuclideanSpace.single 0 1) :
    ∃ y : EuclideanSpace ℝ (Fin n), stereoChart n y = (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  have hunorm : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
  have hsum_u : (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 +
      ∑ j : Fin n, (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ ^ 2 = 1 := by
    rw [← Fin.sum_univ_succ (fun i ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) i ^ 2),
      ← euclideanSpace_norm_sq, hunorm]
  have hu0_ne : (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ -1 := by
    intro h0
    apply hu
    have hrest_zero : ∑ j : Fin n, (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ ^ 2 = 0 := by
      linarith [show (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 = 1 by rw [h0]; ring]
    have hj_zero : ∀ j : Fin n, (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ = 0 := by
      intro j
      have hsq0 : (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hrest_zero j
          (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq0
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [h0]
    · intro j
      simp [hj_zero j]
  have h1pu0_pos : 0 < 1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hsq_le : (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 ≤ 1 := by
      linarith
    have hge : -1 ≤ (u : EuclideanSpace ℝ (Fin (n + 1))) 0 := by nlinarith
    rcases lt_or_eq_of_le hge with hlt | heq
    · linarith
    · exact absurd heq.symm hu0_ne
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j ↦
      (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ / (1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0)
  have hy_norm : ‖y‖ ^ 2 =
      (1 - (u : EuclideanSpace ℝ (Fin (n + 1))) 0) /
        (1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0) := by
    rw [euclideanSpace_norm_sq]
    have hy_app : ∀ j : Fin n, y j =
        (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ /
          (1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0) := fun _ ↦ rfl
    simp_rw [hy_app, div_pow, ← Finset.sum_div]
    have hrest : ∑ j : Fin n, (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ ^ 2 =
        1 - (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ^ 2 := by linarith
    rw [hrest]
    have hne : 1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ 0 := h1pu0_pos.ne'
    field_simp
    ring
  refine ⟨y, ?_⟩
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [stereoChart_apply_zero, hy_norm]
    have hne : 1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ 0 := h1pu0_pos.ne'
    field_simp
    ring
  · intro j
    rw [stereoChart_apply_succ, hy_norm]
    change 2 * ((u : EuclideanSpace ℝ (Fin (n + 1))) j.succ /
        (1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0)) /
        (1 + (1 - (u : EuclideanSpace ℝ (Fin (n + 1))) 0) /
          (1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0)) =
      (u : EuclideanSpace ℝ (Fin (n + 1))) j.succ
    have hne : 1 + (u : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ 0 := h1pu0_pos.ne'
    field_simp
    ring

private lemma lipschitzWith_stereoChart (n : ℕ) : LipschitzWith 2 (stereoChart n) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  set a : ℝ := ‖y‖ ^ 2
  set b : ℝ := ‖z‖ ^ 2
  set c : ℝ := ∑ j : Fin n, y j * z j
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have h1a : 0 < 1 + a := by positivity
  have h1b : 0 < 1 + b := by positivity
  have hyz_sq : ‖y - z‖ ^ 2 = a - 2 * c + b := by
    rw [euclideanSpace_norm_sq]
    have hsub : ∀ j : Fin n, (y - z) j = y j - z j := fun _ ↦ rfl
    simp_rw [hsub]
    have hexp : ∑ j : Fin n, (y j - z j) ^ 2 =
        (∑ j : Fin n, y j ^ 2) - 2 * (∑ j : Fin n, y j * z j) + ∑ j : Fin n, z j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, ← euclideanSpace_norm_sq, ← euclideanSpace_norm_sq]
  have hchart_sq : ‖stereoChart n y - stereoChart n z‖ ^ 2 =
      4 * ‖y - z‖ ^ 2 / ((1 + a) * (1 + b)) := by
    rw [euclideanSpace_norm_sq, Fin.sum_univ_succ]
    have h0 : (stereoChart n y - stereoChart n z) 0 =
        (1 - a) / (1 + a) - (1 - b) / (1 + b) := rfl
    have hs : ∀ j : Fin n, (stereoChart n y - stereoChart n z) j.succ =
        2 * y j / (1 + a) - 2 * z j / (1 + b) := fun _ ↦ rfl
    rw [h0]
    simp_rw [hs]
    have hsum_num : ∑ j : Fin n, (2 * y j / (1 + a) - 2 * z j / (1 + b)) ^ 2 =
        4 * ((1 + b) ^ 2 * a - 2 * (1 + a) * (1 + b) * c + (1 + a) ^ 2 * b) /
          ((1 + a) ^ 2 * (1 + b) ^ 2) := by
      have hterm : ∀ j : Fin n,
          (2 * y j / (1 + a) - 2 * z j / (1 + b)) ^ 2 =
            (4 * (1 + b) ^ 2 * y j ^ 2 - 8 * (1 + a) * (1 + b) * (y j * z j) +
              4 * (1 + a) ^ 2 * z j ^ 2) / ((1 + a) ^ 2 * (1 + b) ^ 2) := by
        intro j
        field_simp
        ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← euclideanSpace_norm_sq]
      congr 1
      ring
    rw [hsum_num, hyz_sq]
    field_simp
    ring
  have hle_sq : ‖stereoChart n y - stereoChart n z‖ ^ 2 ≤ (2 * ‖y - z‖) ^ 2 := by
    rw [hchart_sq]
    have hden_ge : 1 ≤ (1 + a) * (1 + b) := by nlinarith
    have hdiv_le : 4 * ‖y - z‖ ^ 2 / ((1 + a) * (1 + b)) ≤ 4 * ‖y - z‖ ^ 2 :=
      div_le_self (by positivity) hden_ge
    linarith [show (2 * ‖y - z‖) ^ 2 = 4 * ‖y - z‖ ^ 2 by ring]
  nlinarith [norm_nonneg (stereoChart n y - stereoChart n z), norm_nonneg (y - z)]

private def stereoNumer (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  let S : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, MvPolynomial.X j ^ 2
  ∑ m ∈ p.support,
    MvPolynomial.C (p.coeff m) *
      (1 + S) ^ (p.totalDegree - ∑ i : Fin (n + 1), m i) *
      (1 - S) ^ (m 0) *
      ∏ j : Fin n, (2 * MvPolynomial.X j) ^ (m j.succ)

private lemma eval_stereoNumer (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun j ↦ y j) (stereoNumer n p) =
      (1 + ‖y‖ ^ 2) ^ p.totalDegree *
        MvPolynomial.eval (fun i ↦ stereoChart n y i) p := by
  classical
  rw [stereoNumer, map_sum, MvPolynomial.eval_eq (fun i ↦ stereoChart n y i) p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hprod_univ : (∏ i ∈ m.support, stereoChart n y i ^ m i) =
      ∏ i : Fin (n + 1), stereoChart n y i ^ m i :=
    Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod_univ]
  have hdeg : ∑ i : Fin (n + 1), m i ≤ p.totalDegree := by
    have h := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)] at h
  have hS_eval : MvPolynomial.eval (fun j ↦ y j)
      (∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ 2) = ‖y‖ ^ 2 := by
    rw [map_sum, euclideanSpace_norm_sq]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_pow, MvPolynomial.eval_X]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, map_ofNat, hS_eval]
  rw [Fin.prod_univ_succ, stereoChart_apply_zero]
  simp_rw [stereoChart_apply_succ, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hden_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hden_ne : 1 + ‖y‖ ^ 2 ≠ 0 := hden_pos.ne'
  have hpow_split : (1 + ‖y‖ ^ 2) ^ p.totalDegree =
      (1 + ‖y‖ ^ 2) ^ (p.totalDegree - ∑ i : Fin (n + 1), m i) *
        ((1 + ‖y‖ ^ 2) ^ m 0 * (1 + ‖y‖ ^ 2) ^ ∑ j : Fin n, m j.succ) := by
    rw [← pow_add, ← Fin.sum_univ_succ, ← pow_add, Nat.sub_add_cancel hdeg]
  rw [hpow_split]
  field_simp

private lemma continuous_mvPolynomial_eval {ι : Type*} (p : MvPolynomial ι ℝ) :
    Continuous fun x : ι → ℝ ↦ MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private lemma tendsto_stereoChart_ray_neg_e0 {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun k : ℕ ↦ fun i : Fin (n + 1) ↦
        stereoChart n (((k : ℝ) + 1) • EuclideanSpace.single ⟨0, hn⟩ 1) i)
      Filter.atTop
      (nhds fun i : Fin (n + 1) ↦ (-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) i) := by
  rw [tendsto_pi_nhds]
  intro i
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hnorm_k : ∀ k : ℕ, ‖((k : ℝ) + 1) • e₁‖ ^ 2 = ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_of_nonneg hk, he₁_norm, mul_one]
  have htend_bound : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine Fin.cases ?_ ?_ i
  · have htarget : (-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = -1 := by simp
    rw [htarget]
    have h0_eq : (fun k : ℕ ↦ stereoChart n (((k : ℝ) + 1) • e₁) 0) =
        fun k : ℕ ↦ -1 + 2 / (1 + ((k : ℝ) + 1) ^ 2) := by
      ext k
      rw [stereoChart_apply_zero, hnorm_k k]
      have hpos : 0 < 1 + ((k : ℝ) + 1) ^ 2 := by positivity
      field_simp
      ring
    rw [h0_eq]
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ 2 / (1 + ((k : ℝ) + 1) ^ 2))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) htend_bound
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hden : (k : ℝ) + 1 ≤ 1 + ((k : ℝ) + 1) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    simpa using tendsto_const_nhds.add hdiv
  · intro j
    have htarget : (-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) j.succ = 0 := by simp
    rw [htarget]
    refine squeeze_zero_norm (fun k ↦ ?_) htend_bound
    rw [stereoChart_apply_succ, hnorm_k k, Real.norm_eq_abs]
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have he₁_le : |e₁ j| ≤ 1 := by
      by_cases hj : j = ⟨0, hn⟩ <;> simp [e₁, hj]
    have hsmul : (((k : ℝ) + 1) • e₁) j = ((k : ℝ) + 1) * e₁ j := rfl
    rw [hsmul, abs_div, abs_of_pos (by positivity : 0 < 1 + ((k : ℝ) + 1) ^ 2), abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ)), abs_mul, abs_of_pos hk_pos]
    calc
      2 * (((k : ℝ) + 1) * |e₁ j|) / (1 + ((k : ℝ) + 1) ^ 2)
        ≤ 2 * ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := by
          refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
      _ = 2 / ((k : ℝ) + 1) := by
          field_simp

private lemma mvPolynomial_zero_locus_succ {n : ℕ} (hn : 1 ≤ n)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))
        {u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
          MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) i) p = 0} = 0 ∨
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) i) p = 0 := by
  let Q : MvPolynomial (Fin n) ℝ := stereoNumer n p
  by_cases hQ : Q = 0
  · right
    have hchart_zero : ∀ y : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun i ↦ stereoChart n y i) p = 0 := by
      intro y
      have heval := eval_stereoNumer n p y
      rw [show stereoNumer n p = 0 from hQ, map_zero] at heval
      have hpos : (1 + ‖y‖ ^ 2) ^ p.totalDegree ≠ 0 := by positivity
      exact (mul_eq_zero.mp heval.symm).resolve_left hpos
    intro u
    by_cases hu : (u : EuclideanSpace ℝ (Fin (n + 1))) = -EuclideanSpace.single 0 1
    · have htend : Filter.Tendsto
          (fun k : ℕ ↦ MvPolynomial.eval
            (fun i ↦ stereoChart n (((k : ℝ) + 1) • EuclideanSpace.single ⟨0, hn⟩ 1) i) p)
          Filter.atTop
          (nhds (MvPolynomial.eval
            (fun i ↦ (-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) i) p)) :=
        (continuous_mvPolynomial_eval p).continuousAt.tendsto.comp
          (tendsto_stereoChart_ray_neg_e0 hn)
      have hconst : (fun k : ℕ ↦ MvPolynomial.eval
            (fun i ↦ stereoChart n (((k : ℝ) + 1) • EuclideanSpace.single ⟨0, hn⟩ 1) i) p) =
          fun _ ↦ 0 := by
        ext k
        exact hchart_zero _
      rw [hu, tendsto_nhds_unique htend (hconst ▸ tendsto_const_nhds)]
    · obtain ⟨y, hy⟩ := stereoChart_surj_of_ne_neg_e0 n hu
      simpa only [← hy] using hchart_zero y
  · left
    set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
    let s₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      ⟨-e₀, by simp [e₀]⟩
    set Zc : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | MvPolynomial.eval (fun j ↦ y j) Q = 0}
    have hZc_pre : Zc = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
        {x : Fin n → ℝ | MvPolynomial.eval x Q = 0} := rfl
    have hZc_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))) Zc = 0 := by
      rw [hZc_pre, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
        (MvPolynomial.measurableSet_setOfPred_eval_eq_zero Q).nullMeasurableSet]
      exact MvPolynomial.volume_setOfPred_eval_eq_zero Q hQ
    have hZc_haus : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) Zc = 0 := by
      rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    have himg_haus :
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (stereoChart n '' Zc) = 0 := by
      refine le_antisymm ?_ zero_le
      calc
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (stereoChart n '' Zc)
          ≤ (2 : ℝ≥0∞) ^ n * (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) Zc :=
            (lipschitzWith_stereoChart n).lipschitzOnWith.euclideanHausdorffMeasure_image_le n
        _ = 0 := by rw [hZc_haus, mul_zero]
    set Zs : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      {u | MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) i) p = 0}
    have hs₀_null :
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))) {s₀} = 0 := by
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Submodule.span ℝ {e₀}
      have hW_lt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
        have he₀_ne : e₀ ≠ 0 := by
          intro h0
          have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) h0
          simp [e₀] at hc
        have h1 : Module.finrank ℝ W = 1 := finrank_span_singleton he₀_ne
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
        omega
      refine measure_mono_null (fun u hu ↦ ?_) (uniformSphereMeasure_submodule_eq_zero W hW_lt)
      rw [mem_singleton_iff.mp hu]
      exact W.neg_mem (Submodule.mem_span_singleton_self e₀)
    have hdiff_sub : (((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) '' (Zs \ {s₀})) ⊆ stereoChart n '' Zc := by
      rintro _ ⟨u, ⟨hu_zero, hu_ne⟩, rfl⟩
      have hu_val_ne : (u : EuclideanSpace ℝ (Fin (n + 1))) ≠ -e₀ := by
        intro hval
        exact hu_ne (Subtype.ext hval)
      obtain ⟨y, hy⟩ := stereoChart_surj_of_ne_neg_e0 n hu_val_ne
      refine ⟨y, ?_, hy⟩
      change MvPolynomial.eval (fun j ↦ y j) Q = 0
      rw [show Q = stereoNumer n p from rfl, eval_stereoNumer,
        show (fun i ↦ stereoChart n y i) = fun i ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) i by
          rw [hy],
        hu_zero, mul_zero]
    have hdiff_toSphere :
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere (Zs \ {s₀}) = 0 := by
      rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure]
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
      rw [hfin, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply]
      exact measure_mono_null hdiff_sub himg_haus
    have hdiff_null :
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))
          (Zs \ {s₀}) = 0 := by
      rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, hdiff_toSphere, smul_zero]
    refine measure_mono_null (fun u hu ↦ ?_) (measure_union_null hdiff_null hs₀_null)
    by_cases hus₀ : u = s₀
    · exact Or.inr hus₀
    · exact Or.inl ⟨hu, hus₀⟩

/-- **Multivariate polynomial zero-locus dichotomy on the unit sphere.** For `2 ≤ d` and any
multivariate polynomial `p : MvPolynomial (Fin d) ℝ`, either the zero locus of `p` on the unit
sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` has `uniformSphereMeasure` equal to `0`,
or `p` vanishes at every point of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem uniformSphereMeasure_mvPolynomial_zero_locus_eq_zero_or_forall {d : ℕ} (hd : 2 ≤ d)
    (p : MvPolynomial (Fin d) ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin d)) i) p = 0} = 0 ∨
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin d)) i) p = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact mvPolynomial_zero_locus_succ (by omega) p

/-- If `2 ≤ d` and a multivariate polynomial `p : MvPolynomial (Fin d) ℝ` is nonzero at at least
one point of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, then `p` is nonzero almost
everywhere with respect to `uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem ae_mvPolynomial_eval_ne_zero_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    (p : MvPolynomial (Fin d) ℝ)
    (hp : ∃ u₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      MvPolynomial.eval (fun i ↦ (u₀ : EuclideanSpace ℝ (Fin d)) i) p ≠ 0) :
    ∀ᵐ (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
      MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin d)) i) p ≠ 0 := by
  rcases uniformSphereMeasure_mvPolynomial_zero_locus_eq_zero_or_forall hd p with hnull | hall
  · have heq :
        {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ¬ MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin d)) i) p ≠ 0} =
        {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin d)) i) p = 0} := by
      ext u
      simp
    rw [ae_iff, heq]
    exact hnull
  · obtain ⟨u₀, hu₀⟩ := hp
    exact absurd (hall u₀) hu₀

end MvPolynomialZeroLocus

/-! ### Dimension Sharpness -/

section Sharpness

/-- Sharpness of the dimension hypothesis `2 ≤ d` in
`uniformSphereMeasure_mvPolynomial_zero_locus_eq_zero_or_forall`: at `d = 1`, the linear
polynomial `X 0 - 1 : MvPolynomial (Fin 1) ℝ` vanishes on the singleton
`{⟨EuclideanSpace.single 0 1, _⟩}` of `uniformSphereMeasure` equal to `1 / 2 ≠ 0`, yet evaluates
to `-2 ≠ 0` at the antipodal unit vector `-EuclideanSpace.single 0 1`. -/
theorem uniformSphereMeasure_fin_one_zero_locus_sharpness :
    let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 - 1
    let e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
        MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 1)) i) p = 0} = {e} ∧
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
        {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
          MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 1)) i) p = 0} = (1 / 2 : ℝ≥0∞) ∧
      MvPolynomial.eval
        (fun i ↦ ((-e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
          EuclideanSpace ℝ (Fin 1)) i) p = -2 := by
  dsimp only
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 - 1
  let e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hset : {u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
      MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 1)) i) p = 0} = {e} := by
    ext u
    simp only [mem_ofPred_eq, mem_singleton_iff, p, map_sub, MvPolynomial.eval_X, map_one,
      sub_eq_zero]
    constructor
    · intro hu0
      ext i
      rw [Subsingleton.elim i 0, hu0]
      simp [e]
    · rintro rfl
      simp [e]
  refine ⟨hset, ?_, ?_⟩
  · rw [hset]
    exact TauCeti.Probability.uniformSphereMeasure_singleton_of_finrank_eq_one (by simp) e
  · simp
    norm_num

end Sharpness

end ProbabilityTheory
