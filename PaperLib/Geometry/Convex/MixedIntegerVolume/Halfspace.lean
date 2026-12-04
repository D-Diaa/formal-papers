module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.IsotropicConvex.Isotropic

import PaperLib.Geometry.Convex.Grunbaum
import Mathlib.Analysis.Convex.Integral

/-!
# Closed Halfspaces, Halfspace Bisection, Product-Space Centroids, and Grünbaum's Inequality

This module develops closed halfspaces defined by nonzero continuous linear functionals, boundary
and complementary halfspace characterizations, the geometric halfspace bisection principle for
compact convex sets, Grünbaum's centroid halfspace volume lower bound in closed-halfspace form, and
the product-space centroid `PaperLib.Convex.prodCentroid` on `E₁ × E₂` bridged isometrically in
measure to `WithLp 2 (E₁ × E₂)`.

## Main declarations

- **Closed halfspaces and topological boundary structure**:
  `PaperLib.Convex.IsClosedHalfspace`, `PaperLib.Convex.isClosedHalfspace_def`,
  `PaperLib.Convex.isClosedHalfspace_iff`, `PaperLib.Convex.isClosedHalfspace_setOf_le`,
  `PaperLib.Convex.isClosedHalfspace_setOf_ge`, `PaperLib.Convex.IsClosedHalfspace.isClosed`,
  `PaperLib.Convex.IsClosedHalfspace.measurableSet`, `PaperLib.Convex.IsClosedHalfspace.convex`,
  `PaperLib.Convex.IsClosedHalfspace.preimage_continuousLinearEquiv`,
  `PaperLib.Convex.IsClosedHalfspace.image_continuousLinearEquiv`,
  `PaperLib.Convex.isClosedHalfspace_image_continuousLinearEquiv_iff`,
  `PaperLib.Convex.interior_setOf_le`, `PaperLib.Convex.frontier_setOf_le`,
  `PaperLib.Convex.frontier_setOf_ge`, `PaperLib.Convex.IsClosedHalfspace.nonempty`,
  `PaperLib.Convex.exists_isClosedHalfspace_mem`,
  `PaperLib.Convex.exists_eq_setOf_le_of_mem_frontier`,
  `PaperLib.Convex.eq_setOf_ge_of_isClosedHalfspace_compl`,
  `PaperLib.Convex.isClosedHalfspace_iff_exists_inner`.
- **Halfspace bisection**:
  `PaperLib.Convex.exists_vadd_half_smul_subset_inter_setOf`,
  `PaperLib.Convex.exists_vadd_half_smul_subset_inter`.
- **Closed-halfspace Grünbaum inequality and hyperplane additivity**:
  `PaperLib.Convex.grunbaum_closedHalfspace`,
  `PaperLib.Convex.volumeReal_inter_add_volumeReal_inter_compl`.
- **Product-space centroid and `WithLp 2` Grünbaum bridge**:
  `PaperLib.Convex.prodCentroid`, `PaperLib.Convex.prodCentroid_def`,
  `PaperLib.Convex.prodCentroid_empty`, `PaperLib.Convex.isConvexBody_toLp_image_prod_iff`,
  `PaperLib.Convex.volume_toLp_image_prod`, `PaperLib.Convex.volumeReal_toLp_image_prod`,
  `PaperLib.Convex.toLp_prodCentroid`, `PaperLib.Convex.prodCentroid_mem`,
  `PaperLib.Convex.prodCentroid_vadd`, `PaperLib.Convex.volumeReal_smul_prod`,
  `PaperLib.Convex.prodCentroid_smul_of_pos`, `PaperLib.Convex.prodCentroid_smul_add_singleton`,
  `PaperLib.Convex.grunbaum_closedHalfspace_prod`,
  `PaperLib.Convex.volumeReal_inter_add_volumeReal_inter_compl_prod`.
- **Concrete benchmarks and non-vacuity witnesses**:
  `PaperLib.Convex.isClosedHalfspace_Ici`, `PaperLib.Convex.not_isClosedHalfspace_Icc`,
  `PaperLib.Convex.isConvexBody_Icc_prod_Icc`,
  `PaperLib.Convex.prodCentroid_Icc_neg_one_one_prod`,
  `PaperLib.Convex.grunbaum_closedHalfspace_prod_Icc`,
  `PaperLib.Convex.grunbaum_closedHalfspace_prod_Icc_diag`.

## References

- B. Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*,
  Pacific J. Math. **10** (1960), 1257–1261, `doi:10.2140/pjm.1960.10.1257`.
- V. L. Klee, *Separation properties of convex cones*,
  Proc. Amer. Math. Soc. **6** (1955), no. 2, 313–318, `doi:10.1090/s0002-9939-1955-0068113-7`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, ISBN 0-691-08069-0,
  `doi:10.1515/9781400873173`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511526282`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.Convex

open _root_.Convex

/-! ### 1. Closed halfspaces and boundary characterizations -/

section TopologicalModule

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A subset `H` of a real topological vector space `E` is a **closed halfspace** if it is of the
form `{y : E | c ≤ f y}` for some nonzero continuous linear functional `f : StrongDual ℝ E` and
threshold `c : ℝ`. -/
@[expose]
def IsClosedHalfspace (H : Set E) : Prop :=
  ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∃ c : ℝ, H = {y | c ≤ f y}

/-- Definitional unfolding lemma for `PaperLib.Convex.IsClosedHalfspace`. -/
theorem isClosedHalfspace_def (H : Set E) :
    IsClosedHalfspace H = (∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∃ c : ℝ, H = {y | c ≤ f y}) := rfl

/-- Characterization of `PaperLib.Convex.IsClosedHalfspace` as a superlevel set of a nonzero
continuous linear functional. -/
@[grind =]
theorem isClosedHalfspace_iff {H : Set E} :
    IsClosedHalfspace H ↔ ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∃ c : ℝ, H = {y | c ≤ f y} := Iff.rfl

/-- Every superlevel set `{y : E | c ≤ f y}` of a nonzero continuous linear functional is a closed
halfspace. -/
theorem isClosedHalfspace_setOf_le {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    IsClosedHalfspace {y : E | c ≤ f y} :=
  ⟨f, hf, c, rfl⟩

/-- Every sublevel set `{y : E | f y ≤ c}` of a nonzero continuous linear functional is a closed
halfspace. -/
theorem isClosedHalfspace_setOf_ge {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    IsClosedHalfspace {y : E | f y ≤ c} :=
  ⟨-f, neg_ne_zero.mpr hf, -c, by ext y; simp⟩

/-- Every closed halfspace is a closed set. -/
theorem IsClosedHalfspace.isClosed {H : Set E} (hH : IsClosedHalfspace H) : IsClosed H := by
  rcases hH with ⟨f, _, c, rfl⟩
  exact isClosed_le continuous_const f.continuous

/-- Every closed halfspace in a space with measurable open sets is measurable. -/
theorem IsClosedHalfspace.measurableSet [MeasurableSpace E] [OpensMeasurableSpace E]
    {H : Set E} (hH : IsClosedHalfspace H) : MeasurableSet H :=
  hH.isClosed.measurableSet

/-- Every closed halfspace is convex over `ℝ`. -/
theorem IsClosedHalfspace.convex {H : Set E} (hH : IsClosedHalfspace H) : Convex ℝ H := by
  rcases hH with ⟨f, _, c, rfl⟩
  exact (convex_Ici c).linear_preimage f.toLinearMap

/-- Preimage of a closed halfspace under a continuous linear equivalence is a closed halfspace. -/
theorem IsClosedHalfspace.preimage_continuousLinearEquiv {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] {H : Set F} (hH : IsClosedHalfspace H) (e : E ≃L[ℝ] F) :
    IsClosedHalfspace (e ⁻¹' H) := by
  rcases hH with ⟨f, hf, c, rfl⟩
  refine ⟨f.comp e.toContinuousLinearMap, fun h0 ↦ hf ?_, c, rfl⟩
  ext z
  simpa using DFunLike.congr_fun h0 (e.symm z)

/-- Image of a closed halfspace under a continuous linear equivalence is a closed halfspace. -/
theorem IsClosedHalfspace.image_continuousLinearEquiv {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] {H : Set E} (hH : IsClosedHalfspace H) (e : E ≃L[ℝ] F) :
    IsClosedHalfspace (e '' H) := by
  have heq : e '' H = e.symm ⁻¹' H := by
    ext z
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz] using hy,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  rw [heq]
  exact hH.preimage_continuousLinearEquiv e.symm

/-- Equivalence invariance of `PaperLib.Convex.IsClosedHalfspace` under continuous linear
equivalences. -/
theorem isClosedHalfspace_image_continuousLinearEquiv_iff {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] (e : E ≃L[ℝ] F) {H : Set E} :
    IsClosedHalfspace (e '' H) ↔ IsClosedHalfspace H :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_continuousLinearEquiv e.symm,
    fun h ↦ h.image_continuousLinearEquiv e⟩

end TopologicalModule

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real seminormed space, the interior of `{y : E | c ≤ f y}` for a nonzero continuous linear
functional `f` is the open halfspace `{y : E | c < f y}`. -/
theorem interior_setOf_le {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    interior {y : E | c ≤ f y} = {y : E | c < f y} := by
  change interior (f ⁻¹' Ici c) = f ⁻¹' Ioi c
  rw [← (f.isOpenMap_of_ne_zero hf).preimage_interior_eq_interior_preimage f.continuous (Ici c),
    interior_Ici]

/-- In a real seminormed space, the topological frontier of `{y : E | c ≤ f y}` for a nonzero
continuous linear functional `f` is the bounding hyperplane `{y : E | f y = c}`. -/
theorem frontier_setOf_le {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    frontier {y : E | c ≤ f y} = {y : E | f y = c} := by
  change frontier (f ⁻¹' Ici c) = {y : E | f y = c}
  rw [← (f.isOpenMap_of_ne_zero hf).preimage_frontier_eq_frontier_preimage f.continuous (Ici c),
    frontier_Ici]
  rfl

/-- In a real seminormed space, the topological frontier of `{y : E | f y ≤ c}` for a nonzero
continuous linear functional `f` is the bounding hyperplane `{y : E | f y = c}`. -/
theorem frontier_setOf_ge {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    frontier {y : E | f y ≤ c} = {y : E | f y = c} := by
  change frontier (f ⁻¹' Iic c) = {y : E | f y = c}
  rw [← (f.isOpenMap_of_ne_zero hf).preimage_frontier_eq_frontier_preimage f.continuous (Iic c),
    frontier_Iic]
  rfl

/-- Every closed halfspace in a real seminormed space is nonempty. -/
theorem IsClosedHalfspace.nonempty {H : Set E} (hH : IsClosedHalfspace H) : H.Nonempty := by
  rcases hH with ⟨f, hf, c, rfl⟩
  obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hf
  exact ⟨(c * (f x)⁻¹) • x, by simp [hx]⟩

/-- A closed halfspace `H` containing `y` in its topological frontier admits a functional
representation `H = {u : E | f y ≤ f u}` with `f ≠ 0`. -/
theorem exists_eq_setOf_le_of_mem_frontier {H : Set E} (hH : IsClosedHalfspace H) {y : E}
    (hy : y ∈ frontier H) : ∃ f : StrongDual ℝ E, f ≠ 0 ∧ H = {u : E | f y ≤ f u} := by
  rcases hH with ⟨f, hf, c, rfl⟩
  rw [frontier_setOf_le hf c, mem_ofPred_eq] at hy
  exact ⟨f, hf, by rw [hy]⟩

/-- If `H'` is a closed halfspace covering `E` together with `{y : E | c ≤ f y}` (`f ≠ 0`) and
sharing the same topological frontier, then `H' = {y : E | f y ≤ c}`. -/
theorem eq_setOf_ge_of_isClosedHalfspace_compl {f : StrongDual ℝ E} (hf : f ≠ 0) {c : ℝ}
    {H' : Set E} (hH' : IsClosedHalfspace H') (hcov : {y : E | c ≤ f y} ∪ H' = Set.univ)
    (hfr : frontier {y : E | c ≤ f y} = frontier H') : H' = {y : E | f y ≤ c} := by
  rcases hH' with ⟨g, hg, c', rfl⟩
  have hsub_open : {v : E | f v < c} ⊆ {v : E | c' ≤ g v} := fun v hv ↦ by
    have hmem : v ∈ {y : E | c ≤ f y} ∪ {y : E | c' ≤ g y} := hcov.symm ▸ mem_univ v
    exact hmem.resolve_left fun hle : c ≤ f v ↦ (not_le.mpr hv) hle
  have hsub_int : {v : E | f v < c} ⊆ {v : E | c' < g v} := by
    rw [← interior_setOf_le hg c']
    exact interior_maximal hsub_open (isOpen_lt f.continuous continuous_const)
  ext y
  simp only [mem_ofPred_eq]
  constructor
  · intro hy
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hf
    let u : E := ((c - 1) * (f x)⁻¹) • x
    have hfu : f u = c - 1 := by simp [u, hx]
    have hfu_lt : f u < c := by linarith
    have hgu : c' < g u := hsub_int hfu_lt
    have hfy_sub : 0 < f y - f u := by linarith
    let t : ℝ := (c - f u) / (f y - f u)
    have ht0 : 0 < t := div_pos (by linarith) hfy_sub
    have ht1 : 0 < 1 - t := by
      have : t < 1 := (div_lt_one hfy_sub).mpr (by linarith)
      linarith
    let w : E := (1 - t) • u + t • y
    have hfw : f w = c := by
      simp only [w, map_add, map_smul, smul_eq_mul, t]
      field_simp [hfy_sub.ne']
      ring
    have hw_fr : w ∈ frontier {v : E | c' ≤ g v} := by
      rw [← hfr, frontier_setOf_le hf c]
      exact hfw
    rw [frontier_setOf_le hg c', mem_ofPred_eq] at hw_fr
    have hgw : g w = (1 - t) * g u + t * g y := by simp [w, smul_eq_mul]
    have hstrict : c' < (1 - t) * g u + t * g y := by
      have h1 : (1 - t) * c' < (1 - t) * g u := mul_lt_mul_of_pos_left hgu ht1
      have h2 : t * c' ≤ t * g y := mul_le_mul_of_nonneg_left hy ht0.le
      linarith
    linarith
  · intro hy
    rcases lt_or_eq_of_le hy with hlt | heq
    · exact hsub_open hlt
    · have hy_fr : y ∈ frontier {v : E | c' ≤ g v} := by
        rw [← hfr, frontier_setOf_le hf c]
        exact heq
      rw [frontier_setOf_le hg c', mem_ofPred_eq] at hy_fr
      exact hy_fr.ge

end Seminormed

/-- In any nontrivial real normed space, every point `y` lies on the frontier of some closed
halfspace containing `y`. -/
theorem exists_isClosedHalfspace_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (y : E) : ∃ H : Set E, IsClosedHalfspace H ∧ y ∈ frontier H ∧ y ∈ H := by
  obtain ⟨f, hf_norm, _⟩ := exists_dual_vector' ℝ y
  have hf : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_norm
  refine ⟨{u : E | f y ≤ f u}, isClosedHalfspace_setOf_le hf (f y), ?_, ?_⟩
  · rw [frontier_setOf_le hf (f y)]
    rfl
  · change f y ≤ f y
    exact le_rfl

/-- In a finite-dimensional real inner product space, closed halfspaces coincide with sets of the
form `{y : E | c ≤ inner ℝ a y}` for a nonzero normal vector `a : E`. -/
theorem isClosedHalfspace_iff_exists_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H : Set E} :
    IsClosedHalfspace H ↔ ∃ a : E, a ≠ 0 ∧ ∃ c : ℝ, H = {y : E | c ≤ inner ℝ a y} := by
  constructor
  · rintro ⟨f, hf, c, rfl⟩
    refine ⟨(InnerProductSpace.toDual ℝ E).symm f,
      fun h0 ↦ hf (by simpa using congrArg (InnerProductSpace.toDual ℝ E) h0), c, ?_⟩
    ext y
    simp
  · rintro ⟨a, ha, c, rfl⟩
    refine ⟨InnerProductSpace.toDual ℝ E a,
      fun h0 ↦ ha ((InnerProductSpace.toDual ℝ E).injective (by simpa using h0)), c, ?_⟩
    ext y
    simp

/-! ### 2. Halfspace bisection -/

/-- **Halfspace bisection (functional form)**: for any nonempty compact convex set `D`, continuous
linear functional `f`, and threshold `c`, a translate of `(1 / 2) • D` lies inside either
`D ∩ {y | c ≤ f y}` or `D ∩ {y | f y ≤ c}`. -/
theorem exists_vadd_half_smul_subset_inter_setOf {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {D : Set E} (hD_conv : Convex ℝ D)
    (hD_comp : IsCompact D) (hD_ne : D.Nonempty) (f : StrongDual ℝ E) (c : ℝ) :
    ∃ t : E, t +ᵥ (1 / 2 : ℝ) • D ⊆ D ∩ {y : E | c ≤ f y} ∨
      t +ᵥ (1 / 2 : ℝ) • D ⊆ D ∩ {y : E | f y ≤ c} := by
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := hD_comp.exists_isMaxOn hD_ne f.continuous.continuousOn
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := hD_comp.exists_isMinOn hD_ne f.continuous.continuousOn
  by_cases hc : c ≤ (f y_max + f y_min) / 2
  · refine ⟨(1 / 2 : ℝ) • y_max, Or.inl ?_⟩
    rintro _ ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
    refine ⟨hD_conv hy_max_mem hyD (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have hmin_le : f y_min ≤ f y := hy_min hyD
    simp only [vadd_eq_add, mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    linarith
  · refine ⟨(1 / 2 : ℝ) • y_min, Or.inr ?_⟩
    rintro _ ⟨_, ⟨y, hyD, rfl⟩, rfl⟩
    refine ⟨hD_conv hy_min_mem hyD (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have hle_max : f y ≤ f y_max := hy_max hyD
    simp only [vadd_eq_add, mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    linarith

/-- **Halfspace bisection**: for any nonempty compact convex set `D` in a real seminormed space and
any pair of complementary closed halfspaces `H, H'` covering `E` and sharing the same topological
frontier, a translate of `(1 / 2) • D` is contained in either `D ∩ H` or `D ∩ H'`. -/
theorem exists_vadd_half_smul_subset_inter {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D H H' : Set E} (hD_conv : Convex ℝ D) (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    (hH : IsClosedHalfspace H) (hH' : IsClosedHalfspace H') (hcov : H ∪ H' = Set.univ)
    (hfr : frontier H = frontier H') :
    ∃ t : E, t +ᵥ (1 / 2 : ℝ) • D ⊆ D ∩ H ∨ t +ᵥ (1 / 2 : ℝ) • D ⊆ D ∩ H' := by
  rcases hH with ⟨f, hf, c, rfl⟩
  rw [eq_setOf_ge_of_isClosedHalfspace_compl hf hH' hcov hfr]
  exact exists_vadd_half_smul_subset_inter_setOf hD_conv hD_comp hD_ne f c

/-! ### 3. Grünbaum's inequality and hyperplane additivity on inner product spaces -/

section InnerProductGrunbaum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Grünbaum's inequality for closed halfspaces**: if `D ⊆ E` is a full-dimensional convex body in
a finite-dimensional real inner product space of dimension `m ≥ 1` and `H` is any closed halfspace
containing `barycenter D`, then `D ∩ H` captures at least `(m / (m + 1)) ^ m` (and hence at least
`e⁻¹`) of the Lebesgue volume of `D`. -/
theorem grunbaum_closedHalfspace {D H : Set E} (hm : 1 ≤ Module.finrank ℝ E)
    (hD : IsConvexBody D) (hH : IsClosedHalfspace H) (hbar : barycenter D ∈ H) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ Module.finrank ℝ E *
        MeasureTheory.volume.real D ≤ MeasureTheory.volume.real (D ∩ H) ∧
      (Real.exp 1)⁻¹ * MeasureTheory.volume.real D ≤ MeasureTheory.volume.real (D ∩ H) := by
  obtain ⟨a, ha, c, rfl⟩ := isClosedHalfspace_iff_exists_inner.mp hH
  rw [mem_ofPred_eq] at hbar
  have hsub : {x ∈ D | 0 ≤ ⟪a, x - barycenter D⟫} ⊆ D ∩ {y : E | c ≤ inner ℝ a y} := by
    rintro x ⟨hxD, hinner⟩
    refine ⟨hxD, ?_⟩
    rw [inner_sub_right] at hinner
    change c ≤ ⟪a, x⟫
    linarith [hbar]
  have hfin : volume (D ∩ {y : E | c ≤ inner ℝ a y}) ≠ ⊤ :=
    ne_top_of_le_ne_top hD.volume_ne_top (measure_mono inter_subset_left)
  have hmono : volume.real {x ∈ D | 0 ≤ ⟪a, x - barycenter D⟫} ≤
      volume.real (D ∩ {y : E | c ≤ inner ℝ a y}) :=
    measureReal_mono hsub hfin
  exact ⟨(grunbaum_halfspace_volume hm hD.convex hD.isCompact hD.volumeReal_pos ha).trans hmono,
    (grunbaum_halfspace_volume_inv_exp hm hD.convex hD.isCompact hD.volumeReal_pos ha).trans hmono⟩

/-- Splitting a finite-volume measurable set `D` along the hyperplane `{y : E | f y = c}` of a
nonzero continuous linear functional `f` preserves total real Lebesgue volume. -/
theorem volumeReal_inter_add_volumeReal_inter_compl {D : Set E}
    (hD : MeasureTheory.volume D ≠ ⊤) (hD_meas : MeasurableSet D)
    {f : StrongDual ℝ E} (hf : f ≠ 0) (c : ℝ) :
    MeasureTheory.volume.real (D ∩ {y | c ≤ f y}) +
      MeasureTheory.volume.real (D ∩ {y | f y ≤ c}) = MeasureTheory.volume.real D := by
  let A : Set E := D ∩ {y | c ≤ f y}
  let B : Set E := D ∩ {y | f y ≤ c}
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hD (measure_mono inter_subset_left)
  have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hD (measure_mono inter_subset_left)
  have hB_meas : MeasurableSet B :=
    hD_meas.inter (isClosed_le f.continuous continuous_const).measurableSet
  have hunion : A ∪ B = D := by
    ext y
    simp only [A, B, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hy ↦ (le_total c (f y)).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩)⟩
  obtain ⟨x₀, hx₀⟩ := ContinuousLinearMap.exists_ne_zero hf
  let y₀ : E := (c * (f x₀)⁻¹) • x₀
  have hfy₀ : f y₀ = c := by simp [y₀, hx₀]
  have hker_ne : LinearMap.ker f.toLinearMap ≠ ⊤ := fun htop ↦
    hx₀ (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  have hinter_zero : volume (A ∩ B) = 0 := by
    have hsub : A ∩ B ⊆ y₀ +ᵥ (LinearMap.ker f.toLinearMap : Set E) := by
      rintro y ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      have h1' : c ≤ f y := h1
      have h2' : f y ≤ c := h2
      refine ⟨y - y₀, ?_, by simp [vadd_eq_add]⟩
      change f (y - y₀) = 0
      rw [map_sub, le_antisymm h2' h1', hfy₀, sub_self]
    refine measure_mono_null hsub ?_
    rw [measure_vadd]
    exact Measure.addHaar_submodule volume (LinearMap.ker f.toLinearMap) hker_ne
  have h := measure_union_add_inter (μ := volume) A hB_meas
  rw [hunion, hinter_zero, add_zero] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hA_fin hB_fin] at hreal
  exact hreal.symm

end InnerProductGrunbaum

/-! ### 4. Product-space centroid and `WithLp 2` Grünbaum bridge -/

/-- `WithLp.toLp 2` preserves `Convex.IsConvexBody` between `E₁ × E₂` and `WithLp 2 (E₁ × E₂)`. -/
theorem isConvexBody_toLp_image_prod_iff {E₁ E₂ : Type*} [TopologicalSpace E₁] [AddCommGroup E₁]
    [Module ℝ E₁] [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂] {D : Set (E₁ × E₂)} :
    IsConvexBody (WithLp.toLp 2 '' D) ↔ IsConvexBody D := by
  let e : (E₁ × E₂) ≃L[ℝ] WithLp 2 (E₁ × E₂) := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
  have h_img : ∀ s : Set (E₁ × E₂), (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂)) '' s = e '' s :=
    fun _ ↦ rfl
  rw [h_img]
  constructor
  · rintro ⟨hconv, hcomp, hint⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Set.image_image] using hconv.linear_image e.symm.toLinearMap
    · simpa [Set.image_image] using hcomp.image e.symm.continuous
    · obtain ⟨p, hp⟩ := hint
      exact ⟨e.symm p, by
        have hmem : e.symm p ∈ e.symm.toHomeomorph '' interior (e '' D) := ⟨p, hp, rfl⟩
        rwa [e.symm.toHomeomorph.image_interior, show (e.symm.toHomeomorph : _ → _) = e.symm from
          rfl, Set.image_image, show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply,
          Set.image_id] at hmem⟩
  · rintro ⟨hconv, hcomp, hint⟩
    refine ⟨hconv.linear_image e.toLinearMap, hcomp.image e.continuous, ?_⟩
    obtain ⟨p, hp⟩ := hint
    exact ⟨e p, e.toHomeomorph.image_interior D ▸ ⟨p, hp, rfl⟩⟩

private lemma image_toLp_smul {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (r : ℝ) (D : Set (E₁ × E₂)) :
    (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂)) '' (r • D) = r • (WithLp.toLp 2 '' D) := by
  ext z
  simp only [mem_image, mem_smul_set]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 u, ⟨u, hu, rfl⟩, (WithLp.toLp_smul 2 r u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨r • u, ⟨u, hu, rfl⟩, WithLp.toLp_smul 2 r u⟩

section ProductCentroid

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- The **centroid** (barycenter) of a subset `D ⊆ E₁ × E₂` with respect to product Lebesgue
measure: `(volume.real D)⁻¹ • ∫ u in D, u`. -/
@[expose]
noncomputable def prodCentroid (D : Set (E₁ × E₂)) : E₁ × E₂ :=
  (MeasureTheory.volume.real D)⁻¹ • ∫ u in D, u

/-- Definitional unfolding lemma for `PaperLib.Convex.prodCentroid`. -/
theorem prodCentroid_def (D : Set (E₁ × E₂)) :
    prodCentroid D = (MeasureTheory.volume.real D)⁻¹ • ∫ u in D, u := rfl

/-- The centroid of the empty subset of `E₁ × E₂` is `0`. -/
@[simp, grind =]
theorem prodCentroid_empty : prodCentroid (∅ : Set (E₁ × E₂)) = 0 := by
  simp [prodCentroid]

/-- `WithLp.toLp 2` preserves Lebesgue measure on `E₁ × E₂` for every set `D`. -/
theorem volume_toLp_image_prod (D : Set (E₁ × E₂)) :
    MeasureTheory.volume (WithLp.toLp 2 '' D) = MeasureTheory.volume D := by
  rw [← (WithLp.volume_preserving_toLp E₁ E₂).map_eq]
  change (Measure.map (MeasurableEquiv.toLp 2 (E₁ × E₂)) volume) (WithLp.toLp 2 '' D) = volume D
  rw [MeasurableEquiv.map_apply]
  change volume (WithLp.toLp 2 ⁻¹' (WithLp.toLp 2 '' D)) = volume D
  rw [preimage_image_eq _ (WithLp.toLp_injective 2)]

/-- `WithLp.toLp 2` preserves real Lebesgue volume on `E₁ × E₂` for every set `D`. -/
theorem volumeReal_toLp_image_prod (D : Set (E₁ × E₂)) :
    MeasureTheory.volume.real (WithLp.toLp 2 '' D) = MeasureTheory.volume.real D := by
  rw [measureReal_def, volume_toLp_image_prod, measureReal_def]

/-- `WithLp.toLp 2` intertwines `PaperLib.Convex.prodCentroid` on `E₁ × E₂` with
`Convex.barycenter` on `WithLp 2 (E₁ × E₂)`. -/
theorem toLp_prodCentroid (D : Set (E₁ × E₂)) :
    WithLp.toLp 2 (prodCentroid D) = barycenter (WithLp.toLp 2 '' D) := by
  let L : (E₁ × E₂) ≃L[ℝ] WithLp 2 (E₁ × E₂) := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
  let em : E₁ × E₂ ≃ᵐ WithLp 2 (E₁ × E₂) := MeasurableEquiv.toLp 2 (E₁ × E₂)
  have hmap_restrict :
      Measure.map em (volume.restrict D) = volume.restrict (WithLp.toLp 2 '' D) := by
    ext s hs
    rw [em.map_apply, Measure.restrict_apply (em.measurable hs),
      ← (WithLp.volume_preserving_toLp E₁ E₂).map_eq]
    change volume (em ⁻¹' s ∩ D) =
      (Measure.map em volume).restrict (em '' D) s
    rw [Measure.restrict_apply hs, em.map_apply,
      show em ⁻¹' s ∩ D = em ⁻¹' (s ∩ em '' D) by ext; simp [em]]
  have hint_eq : ∫ z in WithLp.toLp 2 '' D, z = L (∫ u in D, u) := by
    rw [← hmap_restrict, em.measurableEmbedding.integral_map]
    change ∫ u in D, L u = L (∫ u in D, u)
    by_cases hi : IntegrableOn (fun u : E₁ × E₂ ↦ u) D
    · exact L.toContinuousLinearMap.integral_comp_comm hi
    · have hLi : ¬ IntegrableOn (fun u : E₁ × E₂ ↦ L u) D := fun hL ↦ hi <| by
        simpa [IntegrableOn] using L.symm.toContinuousLinearMap.integrable_comp hL
      rw [integral_undef hLi, integral_undef hi, map_zero]
  change L (prodCentroid D) = barycenter (WithLp.toLp 2 '' D)
  rw [prodCentroid_def, barycenter_def, volumeReal_toLp_image_prod, hint_eq, map_smul]

/-- The centroid of a full-dimensional convex body in `E₁ × E₂` belongs to the body. -/
theorem prodCentroid_mem {D : Set (E₁ × E₂)} (hD : IsConvexBody D) : prodCentroid D ∈ D := by
  have hD_lp : IsConvexBody (WithLp.toLp 2 '' D) := isConvexBody_toLp_image_prod_iff.mpr hD
  have hvol0 : volume D ≠ 0 := volume_toLp_image_prod D ▸ hD_lp.volume_ne_zero
  have hvol_top : volume D ≠ ∞ := volume_toLp_image_prod D ▸ hD_lp.volume_ne_top
  have havg : (⨍ u in D, u) = prodCentroid D := setAverage_eq volume id D
  rw [← havg]
  exact hD.convex.set_average_mem hD.isClosed hvol0 hvol_top
    (ae_restrict_mem hD.measurableSet)
    (continuous_id.continuousOn.integrableOn_compact hD.isCompact)

/-- Translation equivariance of `PaperLib.Convex.prodCentroid` on full-dimensional convex bodies. -/
theorem prodCentroid_vadd {D : Set (E₁ × E₂)} (hD : IsConvexBody D) (a : E₁ × E₂) :
    prodCentroid (a +ᵥ D) = a + prodCentroid D := by
  apply WithLp.toLp_injective 2
  have hD_lp : IsConvexBody (WithLp.toLp 2 '' D) := isConvexBody_toLp_image_prod_iff.mpr hD
  have himg : WithLp.toLp 2 '' (a +ᵥ D) = WithLp.toLp 2 a +ᵥ (WithLp.toLp 2 '' D) := by
    ext z
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 u, ⟨u, hu, rfl⟩, (WithLp.toLp_add 2 a u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨a + u, ⟨u, hu, rfl⟩, WithLp.toLp_add 2 a u⟩
  rw [toLp_prodCentroid, himg, barycenter_vadd_of_isCompact hD_lp.isCompact hD_lp.nonempty_interior,
    ← toLp_prodCentroid, WithLp.toLp_add]

/-- Scaling a set `D ⊆ E₁ × E₂` by `r ≥ 0` scales its real Lebesgue volume by
`r ^ (finrank ℝ E₁ + finrank ℝ E₂)`. -/
theorem volumeReal_smul_prod {r : ℝ} (hr : 0 ≤ r) (D : Set (E₁ × E₂)) :
    MeasureTheory.volume.real (r • D) =
      r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂) * MeasureTheory.volume.real D := by
  have hfin :
      Module.finrank ℝ (WithLp 2 (E₁ × E₂)) = Module.finrank ℝ E₁ + Module.finrank ℝ E₂ := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toLinearEquiv.finrank_eq, Module.finrank_prod]
  rw [← volumeReal_toLp_image_prod (r • D), ← volumeReal_toLp_image_prod D, image_toLp_smul,
    volumeReal_smul_nonneg hr, hfin]

/-- Positive scalar dilation equivariance of `PaperLib.Convex.prodCentroid` on full-dimensional
convex bodies. -/
theorem prodCentroid_smul_of_pos {D : Set (E₁ × E₂)} (hD : IsConvexBody D) {r : ℝ} (hr : 0 < r) :
    prodCentroid (r • D) = r • prodCentroid D := by
  have hvolD : 0 < volume.real D :=
    volumeReal_toLp_image_prod D ▸ (isConvexBody_toLp_image_prod_iff.mpr hD).volumeReal_pos
  have himg := image_toLp_smul r D
  let T : WithLp 2 (E₁ × E₂) ≃ₗ[ℝ] WithLp 2 (E₁ × E₂) :=
    LinearEquiv.smulOfNeZero ℝ (WithLp 2 (E₁ × E₂)) r hr.ne'
  let em : WithLp 2 (E₁ × E₂) ≃ᵐ WithLp 2 (E₁ × E₂) :=
    T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet : |LinearMap.det T.toLinearMap| = r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂) := by
    have hfin : Module.finrank ℝ (WithLp 2 (E₁ × E₂)) =
        Module.finrank ℝ E₁ + Module.finrank ℝ E₂ := by
      rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toLinearEquiv.finrank_eq,
        Module.finrank_prod]
    have hTeq : T.toLinearMap = r • LinearMap.id := by ext x; rfl
    rw [hTeq, LinearMap.det_smul, LinearMap.det_id, mul_one, hfin, abs_of_pos (pow_pos hr _)]
  have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 := fun h0 ↦
    (pow_pos hr (Module.finrank ℝ E₁ + Module.finrank ℝ E₂)).ne' (by rw [← hdet, h0, abs_zero])
  have hmap : Measure.map em (volume.restrict (WithLp.toLp 2 '' D)) =
      ENNReal.ofReal ((r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂))⁻¹) •
        volume.restrict (r • (WithLp.toLp 2 '' D)) := by
    have hTimg : em '' (WithLp.toLp 2 '' D) = r • (WithLp.toLp 2 '' D) := by
      ext z; simp [em, T, mem_smul_set]
    rw [← hTimg]
    have h1 : Measure.map em (volume.restrict (WithLp.toLp 2 '' D)) =
        (Measure.map em volume).restrict (em '' (WithLp.toLp 2 '' D)) := by
      ext s hs
      rw [em.map_apply, Measure.restrict_apply (em.measurable hs), Measure.restrict_apply hs,
        show em ⁻¹' s ∩ WithLp.toLp 2 '' D = em ⁻¹' (s ∩ em '' (WithLp.toLp 2 '' D)) by ext; simp,
        ← em.map_apply]
    rw [h1, show (em : _ → _) = T.toLinearMap from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet_ne, abs_inv, hdet,
      Measure.restrict_smul]
  have hint_scale : ∫ z in r • (WithLp.toLp 2 '' D), z =
      (r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂)) • (r • ∫ z in WithLp.toLp 2 '' D, z) := by
    have h1 := em.measurableEmbedding.integral_map (μ := volume.restrict (WithLp.toLp 2 '' D)) id
    rw [hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le _))] at h1
    change ((r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂))⁻¹) •
        ∫ z in r • (WithLp.toLp 2 '' D), z =
      ∫ z in WithLp.toLp 2 '' D, r • z at h1
    rw [integral_smul] at h1
    have h2 := congrArg ((r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂)) • ·) h1
    simpa [smul_smul, mul_inv_cancel₀ (pow_pos hr _).ne'] using h2
  apply WithLp.toLp_injective 2
  rw [toLp_prodCentroid, himg, barycenter_def, WithLp.toLp_smul, toLp_prodCentroid, barycenter_def,
    ← himg, volumeReal_toLp_image_prod, volumeReal_toLp_image_prod, volumeReal_smul_prod hr.le,
    himg, hint_scale]
  have hpow_ne : r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ E₂) ≠ 0 := (pow_pos hr _).ne'
  rw [smul_smul, smul_smul, smul_smul, mul_inv]
  congr 1
  field_simp [hpow_ne, hvolD.ne']

/-- Affine shrinking formula for `PaperLib.Convex.prodCentroid`: for a convex body
`D ⊆ E₁ × E₂`, `ε < 1`, and anchor `w : E₁ × E₂`,
`prodCentroid ((1 - ε) • D + {ε • w}) = (1 - ε) • prodCentroid D + ε • w`. -/
theorem prodCentroid_smul_add_singleton {D : Set (E₁ × E₂)} (hD : IsConvexBody D) {ε : ℝ}
    (hε1 : ε < 1) (w : E₁ × E₂) :
    prodCentroid ((1 - ε) • D + {ε • w}) = (1 - ε) • prodCentroid D + ε • w := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hset : (1 - ε) • D + {ε • w} = (ε • w) +ᵥ ((1 - ε) • D) := by
    ext u
    simp only [mem_add, mem_singleton_iff, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, _, rfl, h⟩ ↦ ⟨x, hx, by rw [← h, add_comm]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ε • w, rfl, by rw [← h, add_comm]⟩⟩
  rw [hset, prodCentroid_vadd (hD.smul h1ε.ne'), prodCentroid_smul_of_pos hD h1ε, add_comm]

/-- **Grünbaum's inequality on `E₁ × E₂`**: for any full-dimensional convex body `D ⊆ E₁ × E₂` of
total dimension `m = finrank ℝ E₁ + finrank ℝ E₂ ≥ 1` and any closed halfspace `H ⊆ E₁ × E₂`
containing `prodCentroid D`, `D ∩ H` captures at least `(m / (m + 1)) ^ m` (and hence at least
`e⁻¹`) of the product Lebesgue volume of `D`. -/
theorem grunbaum_closedHalfspace_prod {D H : Set (E₁ × E₂)}
    (hm : 1 ≤ Module.finrank ℝ E₁ + Module.finrank ℝ E₂)
    (hD : IsConvexBody D) (hH : IsClosedHalfspace H) (hc : prodCentroid D ∈ H) :
    (((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) /
        (((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) + 1)) ^
        (Module.finrank ℝ E₁ + Module.finrank ℝ E₂) *
        MeasureTheory.volume.real D ≤ MeasureTheory.volume.real (D ∩ H) ∧
      (Real.exp 1)⁻¹ * MeasureTheory.volume.real D ≤ MeasureTheory.volume.real (D ∩ H) := by
  let e : (E₁ × E₂) ≃L[ℝ] WithLp 2 (E₁ × E₂) := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
  have hfin :
      Module.finrank ℝ (WithLp 2 (E₁ × E₂)) = Module.finrank ℝ E₁ + Module.finrank ℝ E₂ := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toLinearEquiv.finrank_eq, Module.finrank_prod]
  have hm' : 1 ≤ Module.finrank ℝ (WithLp 2 (E₁ × E₂)) := hfin ▸ hm
  have hD' : IsConvexBody (WithLp.toLp 2 '' D) := isConvexBody_toLp_image_prod_iff.mpr hD
  have hH' : IsClosedHalfspace (WithLp.toLp 2 '' H) := hH.image_continuousLinearEquiv e
  have hc' : barycenter (WithLp.toLp 2 '' D) ∈ WithLp.toLp 2 '' H := by
    rw [← toLp_prodCentroid]
    exact ⟨prodCentroid D, hc, rfl⟩
  have h := grunbaum_closedHalfspace hm' hD' hH' hc'
  rwa [hfin, ← Set.image_inter (WithLp.toLp_injective 2), volumeReal_toLp_image_prod,
    volumeReal_toLp_image_prod] at h

/-- Hyperplane nullity and complementary volume additivity on `E₁ × E₂` for any nonzero continuous
linear functional `f : StrongDual ℝ (E₁ × E₂)`. -/
theorem volumeReal_inter_add_volumeReal_inter_compl_prod {D : Set (E₁ × E₂)}
    (hD : MeasureTheory.volume D ≠ ⊤) (hD_meas : MeasurableSet D)
    {f : StrongDual ℝ (E₁ × E₂)} (hf : f ≠ 0) (c : ℝ) :
    MeasureTheory.volume.real (D ∩ {y | c ≤ f y}) +
      MeasureTheory.volume.real (D ∩ {y | f y ≤ c}) = MeasureTheory.volume.real D := by
  let L : WithLp 2 (E₁ × E₂) ≃L[ℝ] E₁ × E₂ := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  let g : StrongDual ℝ (WithLp 2 (E₁ × E₂)) := f.comp L.toContinuousLinearMap
  have hg : g ≠ 0 := fun h0 ↦ hf <| ContinuousLinearMap.ext fun y ↦ by
    simpa [g] using DFunLike.congr_fun h0 (L.symm y)
  have hK : volume (WithLp.toLp 2 '' D) ≠ ⊤ := by rwa [volume_toLp_image_prod]
  have hK_meas : MeasurableSet (WithLp.toLp 2 '' D) :=
    (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurableEmbedding.measurableSet_image.mpr hD_meas
  have himg_le : WithLp.toLp 2 '' (D ∩ {y | c ≤ f y}) =
      (WithLp.toLp 2 '' D) ∩ {z | c ≤ g z} := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq, g]
    constructor
    · rintro ⟨y, ⟨hyD, hy⟩, rfl⟩
      exact ⟨⟨y, hyD, rfl⟩, hy⟩
    · rintro ⟨⟨y, hyD, rfl⟩, hy⟩
      exact ⟨y, ⟨hyD, hy⟩, rfl⟩
  have himg_ge : WithLp.toLp 2 '' (D ∩ {y | f y ≤ c}) =
      (WithLp.toLp 2 '' D) ∩ {z | g z ≤ c} := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq, g]
    constructor
    · rintro ⟨y, ⟨hyD, hy⟩, rfl⟩
      exact ⟨⟨y, hyD, rfl⟩, hy⟩
    · rintro ⟨⟨y, hyD, rfl⟩, hy⟩
      exact ⟨y, ⟨hyD, hy⟩, rfl⟩
  rw [← volumeReal_toLp_image_prod (D ∩ {y | c ≤ f y}),
    ← volumeReal_toLp_image_prod (D ∩ {y | f y ≤ c}),
    ← volumeReal_toLp_image_prod D, himg_le, himg_ge]
  exact volumeReal_inter_add_volumeReal_inter_compl hK hK_meas hg c

end ProductCentroid

/-! ### 5. Concrete benchmarks and non-vacuity witnesses -/

section Benchmarks

/-- Every closed ray `[c, ∞)` in `ℝ` is a closed halfspace. -/
theorem isClosedHalfspace_Ici (c : ℝ) : IsClosedHalfspace (Ici c) :=
  ⟨ContinuousLinearMap.id ℝ ℝ,
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using DFunLike.congr_fun h 1), c, rfl⟩

/-- No compact interval `[a, b]` in `ℝ` is a closed halfspace. -/
theorem not_isClosedHalfspace_Icc (a b : ℝ) : ¬ IsClosedHalfspace (Icc a b) := by
  intro hH
  obtain ⟨y₀, hy₀⟩ := hH.nonempty
  rcases hH with ⟨f, hf, c, h_eq⟩
  obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hf
  let u : ℝ := (f x)⁻¹ * x
  have hfu : f u = 1 := by
    have : f (u • (1 : ℝ)) = u * f 1 := map_smul f u 1
    have hfx : f x = x * f 1 := by simpa using map_smul f x (1 : ℝ)
    have hf1 : f 1 ≠ 0 := fun h0 ↦ hx (by simp [hfx, h0])
    have hu_eq : u = (f 1)⁻¹ := by
      simp only [u, hfx]
      field_simp [hf1, show x ≠ 0 from fun hx0 ↦ hx (by simp [hx0])]
    simpa [hu_eq, hf1] using this
  have hu_ne : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hfu
  have hray : ∀ t : ℝ, 0 ≤ t → y₀ + t * u ∈ Icc a b := fun t ht ↦ by
    have hy₀_mem : c ≤ f y₀ := by
      have : y₀ ∈ {y : ℝ | c ≤ f y} := h_eq ▸ hy₀
      exact this
    rw [h_eq]
    change c ≤ f (y₀ + t • u)
    rw [map_add, map_smul, smul_eq_mul, hfu, mul_one]
    linarith
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · have hneg_pos : 0 < -u := neg_pos.mpr hu_neg
    let t : ℝ := (y₀ - a + 1) / (-u)
    have ht : 0 ≤ t := div_nonneg (by linarith [hy₀.1]) hneg_pos.le
    have hmem := (hray t ht).1
    have hval : y₀ + t * u = a - 1 := by
      simp only [t]
      field_simp [hneg_pos.ne']
      ring
    linarith
  · let t : ℝ := (b - y₀ + 1) / u
    have ht : 0 ≤ t := div_nonneg (by linarith [hy₀.2]) hu_pos.le
    have hmem := (hray t ht).2
    have hval : y₀ + t * u = b + 1 := by
      simp only [t]
      field_simp [hu_pos.ne']
      ring
    linarith

/-- The planar square `[-1, 1] × [-1, 1]` in `ℝ × ℝ` is a full-dimensional convex body. -/
theorem isConvexBody_Icc_prod_Icc :
    IsConvexBody (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  refine ⟨(convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1), isCompact_Icc.prod isCompact_Icc,
    ⟨(0, 0), ?_⟩⟩
  rw [interior_prod_eq, interior_Icc]
  exact ⟨by norm_num, by norm_num⟩

/-- The product-space centroid of `[-1, 1] × [-1, 1] ⊆ ℝ × ℝ` is the origin `(0, 0)`. -/
theorem prodCentroid_Icc_neg_one_one_prod :
    prodCentroid (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = (0, 0) := by
  change prodCentroid (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = (0 : ℝ × ℝ)
  apply WithLp.toLp_injective 2
  rw [toLp_prodCentroid, WithLp.toLp_zero]
  refine barycenter_eq_zero_of_neg_eq ?_
  ext z
  simp only [mem_neg, mem_image, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, h⟩
    refine ⟨-a, -b, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    have hz : WithLp.toLp 2 (a, b) = -z := h
    rw [← neg_neg z, ← hz]
    rfl
  · rintro ⟨a, b, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
    exact ⟨-a, -b, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩

/-- Every closed halfspace `H ⊆ ℝ × ℝ` containing `(0, 0)` captures at least `(2 / 3) ^ 2 * 4 =
16 / 9` (and at least `4 * e⁻¹`) of the area of `[-1, 1] × [-1, 1]`. -/
theorem grunbaum_closedHalfspace_prod_Icc {H : Set (ℝ × ℝ)}
    (hH : IsClosedHalfspace H) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ H) :
    ((2 : ℝ) / 3) ^ 2 * 4 ≤
        MeasureTheory.volume.real ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ H) ∧
      (Real.exp 1)⁻¹ * 4 ≤
        MeasureTheory.volume.real ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ H) := by
  have hm : 1 ≤ Module.finrank ℝ ℝ + Module.finrank ℝ ℝ := by simp
  have hc : prodCentroid (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈ H := by
    rwa [prodCentroid_Icc_neg_one_one_prod]
  have h := grunbaum_closedHalfspace_prod hm isConvexBody_Icc_prod_Icc hH hc
  have hvol : volume.real (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = 4 := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [Module.finrank_self, hvol] at h
  norm_num at h ⊢
  exact h

/-- Concrete diagonal closed-halfspace witness `{p : ℝ × ℝ | 0 ≤ p.1 + p.2}` instantiating
`PaperLib.Convex.grunbaum_closedHalfspace_prod_Icc`. -/
theorem grunbaum_closedHalfspace_prod_Icc_diag :
    ((2 : ℝ) / 3) ^ 2 * 4 ≤
      MeasureTheory.volume.real
        ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ {p : ℝ × ℝ | 0 ≤ p.1 + p.2}) := by
  let f : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : f ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [f] using DFunLike.congr_fun h0 (1, 0))
  exact (grunbaum_closedHalfspace_prod_Icc (isClosedHalfspace_setOf_le hf 0) (by simp [f])).1

end Benchmarks

end PaperLib.Convex
