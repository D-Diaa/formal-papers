module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Positive-Distance Interiors, Metric Projection Opening, and Half-Cylinder Separation

Euclidean geometry infrastructure for the asymptotic opening condition and affine half-space
separation: positive-distance interiors $U_\delta$, metric projection sets $\Pi_{\overline{U}}(x)$,
the exterior opening function $\mathcal{O}_U(x)$ and its shell supremum, monotonicity and
finite-Hausdorff-distance invariance of the asymptotically nonpositive opening condition, the
conical asymptotic upper bound along diverging normal rays, quantitative half-cylinder vs.
conical-ray disjointness, and strict separation of closed half-cylinders from disjoint lines.

## Main declarations
- `posDistInterior`: positive-distance interior $\{x \in U \mid \delta \le d(x, \partial U)\}$,
  open-ball characterizations, and isometry equivariance.
- `metricProjSet`: metric projection set $\{\xi \in \overline{U} \mid d(x, \xi) = d(x, U)\}$,
  frontier inclusion, proper-space nonemptiness, segment uniqueness, and isometry equivariance.
- `opening`, `openingShellSup`, `HasAsympNonposOpening`: exterior opening function in `EReal`,
  shell supremum antitonicity, large-radius limit, convex nonpositivity, isometry invariance, and
  invariance under finite extended Hausdorff distance
  (`hasAsympNonposOpening_iff_of_hausdorffEDist_lt_top`).
- `inner_le_mul_norm_orth_of_hasAsympNonposOpening`, `closedHalfCylinder`, `conicalRayFamily`,
  `exists_disjoint_closedHalfCylinder_conicalRayFamily`,
  `eventually_disjoint_closedHalfCylinder_conicalRayFamily`,
  `exists_unit_normal_sep_closedHalfCylinder_line`: asymptotic conical bound, half-cylinder vs.
  conical-ray disjointness, and strict separation from disjoint lines.
- `planarHalfSpace`, `planarVCone`: concrete non-vacuity and sharpness witnesses on
  `EuclideanSpace ℝ (Fin 2)` alongside the closed unit disk.
-/

public section

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Positive-distance interior -/

section PosDistInterior

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The positive-distance interior $U_\delta = \{x \in U \mid \delta \le d(x, \partial U)\}$
defined via extended distance so that $\partial U = \emptyset$ yields $U_\delta = U$. -/
def posDistInterior (U : Set X) (δ : ℝ) : Set X :=
  {x ∈ U | ENNReal.ofReal δ ≤ Metric.infEDist x (frontier U)}

/-- Definitional set-builder unfolding of `EuclideanGeometry.posDistInterior`. -/
theorem posDistInterior_def (U : Set X) (δ : ℝ) :
    posDistInterior U δ = {x ∈ U | ENNReal.ofReal δ ≤ Metric.infEDist x (frontier U)} := by rfl

/-- Membership characterization of `EuclideanGeometry.posDistInterior`. -/
@[simp, grind =]
theorem mem_posDistInterior_iff {U : Set X} {δ : ℝ} {x : X} :
    x ∈ posDistInterior U δ ↔ x ∈ U ∧ ENNReal.ofReal δ ≤ Metric.infEDist x (frontier U) := by rfl

/-- The positive-distance interior of the empty set is empty. -/
@[simp] theorem posDistInterior_empty (δ : ℝ) : posDistInterior (∅ : Set X) δ = ∅ := by ext; simp

/-- The positive-distance interior of `Set.univ` is `Set.univ` for every threshold `δ`. -/
@[simp] theorem posDistInterior_univ (δ : ℝ) : posDistInterior (Set.univ : Set X) δ = Set.univ := by
  ext; simp

/-- Every positive-distance interior `posDistInterior U δ` is a subset of `U`. -/
theorem posDistInterior_subset (U : Set X) (δ : ℝ) : posDistInterior U δ ⊆ U := fun _ hx ↦ hx.1

/-- Antitonicity of `posDistInterior U δ` in the radius parameter `δ`. -/
theorem posDistInterior_antitone {U : Set X} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    posDistInterior U δ₂ ⊆ posDistInterior U δ₁ :=
  fun _ hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hδ).trans hx.2⟩

/-- If `0 < δ` and `Metric.ball x δ ⊆ U`, then `x ∈ posDistInterior U δ`. -/
theorem mem_posDistInterior_of_ball_subset {U : Set X} {x : X} {δ : ℝ}
    (hδ : 0 < δ) (hball : Metric.ball x δ ⊆ U) : x ∈ posDistInterior U δ := by
  refine ⟨hball (Metric.mem_ball_self hδ), Metric.le_infEDist.mpr fun z hz ↦ ?_⟩
  have hz_not : z ∉ Metric.ball x δ := fun h ↦ hz.2 (interior_maximal hball Metric.isOpen_ball h)
  rw [Metric.mem_ball, dist_comm, not_lt] at hz_not
  exact edist_dist x z ▸ ENNReal.ofReal_le_ofReal hz_not

/-- Isometry equivariance of `posDistInterior` under surjective isometries `f : X ≃ᵢ Y`. -/
theorem posDistInterior_image_isometry (f : X ≃ᵢ Y) (U : Set X) (δ : ℝ) :
    posDistInterior (f '' U) δ = f '' posDistInterior U δ := by
  have hfr : frontier (f '' U) = f '' frontier U := by
    simpa using (f.toHomeomorph.image_frontier U).symm
  ext y; constructor
  · rintro ⟨⟨x, hxU, rfl⟩, hdist⟩
    exact ⟨x, ⟨hxU, by rwa [hfr, Metric.infEDist_image f.isometry] at hdist⟩, rfl⟩
  · rintro ⟨x, ⟨hxU, hdist⟩, rfl⟩
    exact ⟨⟨x, hxU, rfl⟩, by rwa [hfr, Metric.infEDist_image f.isometry]⟩

/-- Invariance of `Metric.hausdorffEDist U (posDistInterior U δ)` under isometries `f : X ≃ᵢ Y`. -/
theorem hausdorffEDist_posDistInterior_image_isometry (f : X ≃ᵢ Y) (U : Set X) (δ : ℝ) :
    Metric.hausdorffEDist (f '' U) (posDistInterior (f '' U) δ) =
      Metric.hausdorffEDist U (posDistInterior U δ) := by
  rw [posDistInterior_image_isometry, Metric.hausdorffEDist_image f.isometry]

end PseudoMetric

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In a real normed space, if `0 < δ` and `x ∈ posDistInterior U δ`, then `Metric.ball x δ ⊆ U`. -/
theorem ball_subset_of_mem_posDistInterior {U : Set V} {x : V} {δ : ℝ}
    (hδ : 0 < δ) (hx : x ∈ posDistInterior U δ) : Metric.ball x δ ⊆ U := fun y hy ↦ by
  by_contra hyU
  have hdisj : Disjoint (Metric.ball x δ) (frontier U) :=
    Set.disjoint_left.mpr fun z hz_ball hz_fr ↦ by
      rw [Metric.mem_ball, dist_comm] at hz_ball
      exact not_lt_of_ge (hx.2.trans (Metric.infEDist_le_edist_of_mem hz_fr))
        (edist_dist x z ▸ (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hz_ball)
  have hcover : Metric.ball x δ ⊆ interior U ∪ interior Uᶜ := fun z hz ↦ by
    by_cases hz_cl : z ∈ closure U
    · exact Or.inl (by_contra fun h ↦ Set.disjoint_left.mp hdisj hz ⟨hz_cl, h⟩)
    · exact Or.inr (by rwa [interior_compl])
  obtain ⟨z, _, hz_i, hz_ic⟩ :=
    (convex_ball x δ).isPreconnected (interior U) (interior Uᶜ) isOpen_interior isOpen_interior
      hcover
      ⟨x, Metric.mem_ball_self hδ,
        (hcover (Metric.mem_ball_self hδ)).resolve_right fun h ↦ interior_subset h hx.1⟩
      ⟨y, hy, (hcover hy).resolve_left fun h ↦ hyU (interior_subset h)⟩
  exact interior_subset hz_ic (interior_subset hz_i)

end NormedSpace

end PosDistInterior

/-! ### Metric projection set -/

section MetricProjSet

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The metric projection set
$\Pi_{\overline{U}}(x) = \{\xi \in \overline{U} \mid d(x, \xi) = d(x, U)\}$
of nearest points to `x` in `closure U`. -/
def metricProjSet (U : Set X) (x : X) : Set X :=
  {ξ ∈ closure U | edist x ξ = Metric.infEDist x U}

/-- Definitional set-builder unfolding of `EuclideanGeometry.metricProjSet`. -/
theorem metricProjSet_def (U : Set X) (x : X) :
    metricProjSet U x = {ξ ∈ closure U | edist x ξ = Metric.infEDist x U} := by rfl

/-- Membership characterization of `EuclideanGeometry.metricProjSet`. -/
@[simp, grind =]
theorem mem_metricProjSet_iff {U : Set X} {x ξ : X} :
    ξ ∈ metricProjSet U x ↔ ξ ∈ closure U ∧ edist x ξ = Metric.infEDist x U := by rfl

/-- The metric projection set onto the empty set is empty. -/
@[simp]
theorem metricProjSet_empty (x : X) : metricProjSet (∅ : Set X) x = ∅ := by ext; simp

/-- Every metric projection onto `closure U` lies in `closure U`. -/
theorem metricProjSet_subset_closure (U : Set X) (x : X) : metricProjSet U x ⊆ closure U :=
  fun _ hξ ↦ hξ.1

/-- Isometry equivariance of `metricProjSet` under surjective isometries `f : X ≃ᵢ Y`. -/
theorem metricProjSet_image_isometry (f : X ≃ᵢ Y) (U : Set X) (x : X) :
    metricProjSet (f '' U) (f x) = f '' metricProjSet U x := by
  have hcl : closure (f '' U) = f '' closure U := by
    simpa using (f.toHomeomorph.image_closure U).symm
  ext η; constructor
  · rintro ⟨hη_cl, hη_dist⟩
    rcases hcl ▸ hη_cl with ⟨ξ, hξ_cl, rfl⟩
    exact ⟨ξ, ⟨hξ_cl, by rwa [f.edist_eq, Metric.infEDist_image f.isometry] at hη_dist⟩, rfl⟩
  · rintro ⟨ξ, ⟨hξ_cl, hξ_dist⟩, rfl⟩
    exact ⟨hcl ▸ ⟨ξ, hξ_cl, rfl⟩, by rw [f.edist_eq, Metric.infEDist_image f.isometry, hξ_dist]⟩

end PseudoMetric

section ProperMetric

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space, every nonempty set `U` admits at least one metric projection in
`metricProjSet U x`. -/
theorem nonempty_metricProjSet {U : Set X} (hU : U.Nonempty) (x : X) :
    (metricProjSet U x).Nonempty := by
  obtain ⟨ξ, hξ_cl, hξ_dist⟩ := IsClosed.exists_infDist_eq_dist isClosed_closure hU.closure x
  exact ⟨ξ, hξ_cl, by
    rw [edist_dist, ← hξ_dist, Metric.infDist,
      ENNReal.ofReal_toReal (Metric.infEDist_ne_top hU.closure), Metric.infEDist_closure]⟩

end ProperMetric

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In a real normed space, if `x ∉ closure U`, then every metric projection of `x` onto
`closure U` belongs to `frontier U`. -/
theorem metricProjSet_subset_frontier {U : Set V} {x : V} (hx : x ∉ closure U) :
    metricProjSet U x ⊆ frontier U := fun ξ hξ ↦ ⟨hξ.1, fun hξ_int ↦ by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ξ hξ_int
  have hnorm_pos : 0 < ‖x - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ hξ.1))
  set t : ℝ := min (r / (2 * ‖x - ξ‖)) (1 / 2)
  have ht_pos : 0 < t := lt_min (div_pos hr_pos (mul_pos zero_lt_two hnorm_pos)) (by norm_num)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set z : V := ξ + t • (x - ξ)
  have hz_ball : z ∈ Metric.ball ξ r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - ξ = t • (x - ξ) by simp [z],
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle := mul_le_mul_of_nonneg_right (min_le_left (r / (2 * ‖x - ξ‖)) (1 / 2)) hnorm_pos.le
    linarith [show r / (2 * ‖x - ξ‖) * ‖x - ξ‖ = r / 2 by field_simp [hnorm_pos.ne']]
  have hxz_norm : ‖x - z‖ < ‖x - ξ‖ := by
    rw [show x - z = (1 - t) • (x - ξ) by simp only [z, sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt_one.le)]
    nlinarith only [hnorm_pos, ht_pos]
  have hlt : edist x z < edist x ξ := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hnorm_pos).mpr hxz_norm
  exact not_lt_of_ge (hξ.2 ▸ Metric.infEDist_le_edist_of_mem (interior_subset (hball hz_ball))) hlt⟩

end NormedSpace

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
private lemma norm_sub_le_of_mem_metricProjSet {U : Set V} {x ξ y : V}
    (hξ : ξ ∈ metricProjSet U x) (hy : y ∈ closure U) : ‖x - ξ‖ ≤ ‖x - y‖ := by
  have hed : edist x ξ ≤ edist x y :=
    hξ.2.trans_le (Metric.infEDist_closure (s := U) ▸ Metric.infEDist_le_edist_of_mem hy)
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hed

private lemma two_mul_inner_le_norm_sq_of_mem_metricProjSet {U : Set V} {x ξ y : V}
    (hξ : ξ ∈ metricProjSet U x) (hy : y ∈ closure U) :
    2 * ⟪x - ξ, y - ξ⟫_ℝ ≤ ‖y - ξ‖ ^ 2 := by
  have hsq : ‖x - ξ‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have := norm_sub_le_of_mem_metricProjSet hξ hy; gcongr
  have hexp : ‖x - y‖ ^ 2 = ‖x - ξ‖ ^ 2 - 2 * ⟪x - ξ, y - ξ⟫_ℝ + ‖y - ξ‖ ^ 2 := by
    rw [show x - y = (x - ξ) - (y - ξ) by abel, norm_sub_sq_real]
  linarith

/-- Interior-segment uniqueness of metric projections in a real inner product space: if
`ξ ∈ metricProjSet U x` and `t ∈ Set.Ioo 0 1`, then `ξ + t • (x - ξ)` has unique metric
projection `{ξ}` onto `closure U`. -/
theorem metricProjSet_eq_singleton_of_segment {U : Set V} {x ξ : V}
    (hξ : ξ ∈ metricProjSet U x) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    metricProjSet U (ξ + t • (x - ξ)) = {ξ} := by
  set x' : V := ξ + t • (x - ξ)
  have hx'ξ : x' - ξ = t • (x - ξ) := by simp [x']
  have hdiff : ∀ y ∈ closure U, (1 - t) * ‖y - ξ‖ ^ 2 ≤ ‖x' - y‖ ^ 2 - ‖x' - ξ‖ ^ 2 := fun y hy ↦ by
    have hsq : ‖x' - y‖ ^ 2 = ‖x' - ξ‖ ^ 2 - 2 * t * ⟪x - ξ, y - ξ⟫_ℝ + ‖y - ξ‖ ^ 2 := by
      rw [show x' - y = (x' - ξ) - (y - ξ) by abel, norm_sub_sq_real, hx'ξ, real_inner_smul_left]
      ring
    linarith [mul_le_mul_of_nonneg_left
      (two_mul_inner_le_norm_sq_of_mem_metricProjSet hξ hy) ht.1.le]
  have hξ_mem : ξ ∈ metricProjSet U x' := by
    refine ⟨hξ.1, le_antisymm ?_
      (Metric.infEDist_closure (s := U) ▸ Metric.infEDist_le_edist_of_mem hξ.1)⟩
    rw [← Metric.infEDist_closure]
    refine Metric.le_infEDist.mpr fun y hy ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 0 ≤ (1 - t) * ‖y - ξ‖ ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
    nlinarith only [h1, hdiff y hy, norm_nonneg (x' - ξ), norm_nonneg (x' - y)]
  ext η; simp only [Set.mem_singleton_iff]
  refine ⟨fun hη ↦ ?_, fun hη ↦ hη ▸ hξ_mem⟩
  have hsq : ‖x' - η‖ ^ 2 ≤ ‖x' - ξ‖ ^ 2 := by
    have := norm_sub_le_of_mem_metricProjSet hη hξ.1; gcongr
  have hzero : ‖η - ξ‖ ^ 2 ≤ 0 := by nlinarith only [hdiff η hη.1, hsq, sub_pos.mpr ht.2]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith only [hzero, norm_nonneg (η - ξ), sq_nonneg ‖η - ξ‖]))

end InnerProduct

end MetricProjSet

/-! ### Opening function, shell supremum, and Hausdorff stability -/

section Opening

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma inner_sub_eq_of_isometry (f : V ≃ᵢ V) (a b c : V) :
    ⟪f a - f c, f b - f c⟫_ℝ = ⟪a - c, b - c⟫_ℝ := by
  have h1 : ‖f a - f b‖ ^ 2 =
      ‖f a - f c‖ ^ 2 - 2 * ⟪f a - f c, f b - f c⟫_ℝ + ‖f b - f c‖ ^ 2 := by
    rw [show f a - f b = (f a - f c) - (f b - f c) by abel, norm_sub_sq_real]
  have h2 : ‖a - b‖ ^ 2 = ‖a - c‖ ^ 2 - 2 * ⟪a - c, b - c⟫_ℝ + ‖b - c‖ ^ 2 := by
    rw [show a - b = (a - c) - (b - c) by abel, norm_sub_sq_real]
  have hab : ‖f a - f b‖ = ‖a - b‖ := by simpa [dist_eq_norm] using f.dist_eq a b
  have hac : ‖f a - f c‖ = ‖a - c‖ := by simpa [dist_eq_norm] using f.dist_eq a c
  have hbc : ‖f b - f c‖ = ‖b - c‖ := by simpa [dist_eq_norm] using f.dist_eq b c
  rw [hab, hac, hbc] at h1; linarith

/-- The exterior opening function $\mathcal{O}_U(x) \in [-\infty, +\infty]$ of a subset `U ⊆ V`
at `x : V`, returning `⊥` when `x ∈ closure U` or `U.Subsingleton`, and otherwise the supremum
of the normalized inner products $\langle x - \xi, y - \xi \rangle / (\|x - \xi\| \|y - \xi\|)$
over $\xi \in \Pi_{\overline{U}}(x)$ and $y \in U \setminus \{\xi\}$. -/
noncomputable def opening (U : Set V) (x : V) : EReal := by
  classical
  exact if x ∈ closure U ∨ U.Subsingleton then ⊥
    else ⨆ (ξ ∈ metricProjSet U x) (y ∈ U \ {ξ}),
      ((⟪x - ξ, y - ξ⟫_ℝ / (‖x - ξ‖ * ‖y - ξ‖) : ℝ) : EReal)

/-- Definitional unfolding of `EuclideanGeometry.opening`. -/
theorem opening_def (U : Set V) (x : V) :
    opening U x = by
      classical
      exact if x ∈ closure U ∨ U.Subsingleton then ⊥
        else ⨆ (ξ ∈ metricProjSet U x) (y ∈ U \ {ξ}),
          ((⟪x - ξ, y - ξ⟫_ℝ / (‖x - ξ‖ * ‖y - ξ‖) : ℝ) : EReal) := by rfl

/-- The opening function of the empty set is identically `⊥`. -/
@[simp]
theorem opening_empty (x : V) : opening (∅ : Set V) x = ⊥ := by classical simp [opening_def]

/-- The opening function of a singleton `{a}` is identically `⊥`. -/
@[simp]
theorem opening_singleton (a x : V) : opening ({a} : Set V) x = ⊥ := by
  classical simp [opening_def]

/-- At any point `x ∈ closure U`, the opening function takes the sentinel value `⊥`. -/
theorem opening_of_mem_closure {U : Set V} {x : V} (hx : x ∈ closure U) : opening U x = ⊥ := by
  classical simp [opening_def, hx]

private lemma opening_eq_iSup {U : Set V} {x : V} (hx : x ∉ closure U) (hU : U.Nontrivial) :
    opening U x = ⨆ (ξ ∈ metricProjSet U x) (y ∈ U \ {ξ}),
      ((⟪x - ξ, y - ξ⟫_ℝ / (‖x - ξ‖ * ‖y - ξ‖) : ℝ) : EReal) := by
  classical simp [opening_def, hx, hU.not_subsingleton]

private lemma cosine_mem_Icc (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have habs := abs_le.mp (abs_real_inner_le_norm u v)
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- For every subset `U ⊆ V` and every `x : V`, `opening U x ≤ 1`. -/
theorem opening_le_one (U : Set V) (x : V) : opening U x ≤ 1 := by
  by_cases h : x ∈ closure U ∨ U.Subsingleton
  · classical simp [opening_def, h]
  · push Not at h
    rw [opening_eq_iSup h.1 h.2]
    refine iSup₂_le fun ξ hξ ↦ iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
    exact (cosine_mem_Icc (x - ξ) (y - ξ)
      (sub_ne_zero.mpr fun heq ↦ h.1 (heq ▸ hξ.1)) (sub_ne_zero.mpr hy.2)).2

/-- In a proper real inner product space, for `x ∉ closure U` and non-subsingleton `U`, the
opening satisfies `opening U x ∈ Set.Icc (-1 : EReal) 1`. -/
theorem opening_mem_Icc [ProperSpace V] {U : Set V} {x : V}
    (hx : x ∉ closure U) (hU : ¬ U.Subsingleton) :
    opening U x ∈ Set.Icc (-1 : EReal) 1 := by
  refine ⟨?_, opening_le_one U x⟩
  have hU_nt : U.Nontrivial := Set.not_subsingleton_iff.mp hU
  obtain ⟨ξ, hξ⟩ := nonempty_metricProjSet hU_nt.nonempty x
  obtain ⟨y, hyU, hyξ⟩ := hU_nt.exists_ne ξ
  have hcos := cosine_mem_Icc (x - ξ) (y - ξ)
    (sub_ne_zero.mpr fun heq ↦ hx (heq ▸ hξ.1)) (sub_ne_zero.mpr hyξ)
  rw [opening_eq_iSup hx hU_nt]
  exact (EReal.coe_le_coe_iff.mpr hcos.1).trans
    (le_iSup₂_of_le ξ hξ (le_iSup₂_of_le y ⟨hyU, hyξ⟩ le_rfl))

/-- Every convex subset `U ⊆ V` has nonpositive opening `opening U x ≤ 0` everywhere. -/
theorem opening_nonpos_of_convex {U : Set V} (hU : Convex ℝ U) (x : V) : opening U x ≤ 0 := by
  by_cases h : x ∈ closure U ∨ U.Subsingleton
  · classical simp [opening_def, h]
  · push Not at h
    rw [opening_eq_iSup h.1 h.2]
    refine iSup₂_le fun ξ hξ ↦ iSup₂_le fun y hy ↦ ?_
    have hinner_nonpos : ⟪x - ξ, y - ξ⟫_ℝ ≤ 0 := by
      by_contra! hpos
      have hyξ_pos : 0 < ‖y - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.2))
      set t : ℝ := min 1 (⟪x - ξ, y - ξ⟫_ℝ / ‖y - ξ‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hyξ_pos)
      have hz_cl : (1 - t) • ξ + t • y ∈ closure U :=
        hU.closure hξ.1 (subset_closure hy.1) (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le
          (sub_add_cancel 1 t)
      have h2 := two_mul_inner_le_norm_sq_of_mem_metricProjSet hξ hz_cl
      have hzξ : (1 - t) • ξ + t • y - ξ = t • (y - ξ) := by rw [sub_smul, one_smul, smul_sub]; abel
      rw [hzξ, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at h2
      have ht_mul : t * ‖y - ξ‖ ^ 2 ≤ ⟪x - ξ, y - ξ⟫_ℝ :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hyξ_pos.le).trans_eq
          (div_mul_cancel₀ _ hyξ_pos.ne')
      nlinarith only [h2, ht_pos, ht_mul, hpos]
    exact EReal.coe_le_coe_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg hinner_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Isometry invariance of the opening function `opening` under `f : V ≃ᵢ V`. -/
theorem opening_image_isometry (f : V ≃ᵢ V) (U : Set V) (x : V) :
    opening (f '' U) (f x) = opening U x := by
  have hcl : f x ∈ closure (f '' U) ↔ x ∈ closure U := by
    have h : closure (f '' U) = f '' closure U := by
      simpa using (f.toHomeomorph.image_closure U).symm
    rw [h]; exact f.injective.mem_set_image
  have hsub : (f '' U).Subsingleton ↔ U.Subsingleton :=
    ⟨fun h a ha b hb ↦ f.injective (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩), fun h ↦ h.image f⟩
  by_cases h : x ∈ closure U ∨ U.Subsingleton
  · have hf : f x ∈ closure (f '' U) ∨ (f '' U).Subsingleton := by rwa [hcl, hsub]
    classical rw [opening_def, opening_def, ite_eq_left hf, ite_eq_left h]
  · have hf : ¬ (f x ∈ closure (f '' U) ∨ (f '' U).Subsingleton) := by rwa [hcl, hsub]
    push Not at h hf
    rw [opening_eq_iSup hf.1 hf.2, opening_eq_iSup h.1 h.2, metricProjSet_image_isometry]
    have hcos_eq : ∀ ξ y : V,
        ⟪f x - f ξ, f y - f ξ⟫_ℝ / (‖f x - f ξ‖ * ‖f y - f ξ‖) =
          ⟪x - ξ, y - ξ⟫_ℝ / (‖x - ξ‖ * ‖y - ξ‖) := fun ξ y ↦ by
      rw [inner_sub_eq_of_isometry f x y ξ,
        show ‖f x - f ξ‖ = ‖x - ξ‖ by simpa [dist_eq_norm] using f.dist_eq x ξ,
        show ‖f y - f ξ‖ = ‖y - ξ‖ by simpa [dist_eq_norm] using f.dist_eq y ξ]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun η hη ↦ iSup₂_le fun z hz ↦ ?_
      rcases hη with ⟨ξ, hξ, rfl⟩; rcases hz.1 with ⟨y, hyU, rfl⟩
      rw [hcos_eq]
      exact le_iSup₂_of_le ξ hξ (le_iSup₂_of_le y ⟨hyU, fun heq ↦ hz.2 (congrArg f heq)⟩ le_rfl)
    · refine iSup₂_le fun ξ hξ ↦ iSup₂_le fun y hy ↦ ?_
      rw [← hcos_eq]
      exact le_iSup₂_of_le (f ξ) ⟨ξ, hξ, rfl⟩
        (le_iSup₂_of_le (f y) ⟨⟨y, hy.1, rfl⟩, fun heq ↦ hy.2 (f.injective heq)⟩ le_rfl)

/-- The shell supremum of the opening function at distance `R` from `U`:
$\sup \{ \mathcal{O}_U(x) \mid d(x, U) = R \}$ in `EReal`. -/
noncomputable def openingShellSup (U : Set V) (R : ℝ) : EReal :=
  ⨆ (x ∈ {x : V | Metric.infEDist x U = ENNReal.ofReal R}), opening U x

/-- Definitional unfolding of `EuclideanGeometry.openingShellSup`. -/
theorem openingShellSup_def (U : Set V) (R : ℝ) :
    openingShellSup U R =
      ⨆ (x ∈ {x : V | Metric.infEDist x U = ENNReal.ofReal R}), opening U x := by rfl

/-- When the distance-`R` shell around `U` is empty, `openingShellSup U R = ⊥`. -/
theorem openingShellSup_empty_shell {U : Set V} {R : ℝ}
    (hempty : {x : V | Metric.infEDist x U = ENNReal.ofReal R} = ∅) :
    openingShellSup U R = ⊥ := by rw [openingShellSup_def, hempty]; simp

/-- For every subset `U ⊆ V` and every `R : ℝ`, `openingShellSup U R ≤ 1`. -/
theorem openingShellSup_le_one (U : Set V) (R : ℝ) : openingShellSup U R ≤ 1 := by
  rw [openingShellSup_def]; exact iSup₂_le fun x _ ↦ opening_le_one U x

/-- Isometry invariance of `openingShellSup` under `f : V ≃ᵢ V`. -/
theorem openingShellSup_image_isometry (f : V ≃ᵢ V) (U : Set V) (R : ℝ) :
    openingShellSup (f '' U) R = openingShellSup U R := by
  rw [openingShellSup_def, openingShellSup_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [opening_image_isometry]
    exact le_iSup₂_of_le x (by simpa [Metric.infEDist_image f.isometry] using hy) le_rfl
  · refine iSup₂_le fun x hx ↦ ?_
    rw [← opening_image_isometry f U x]
    exact le_iSup₂_of_le (f x) (by simpa [Metric.infEDist_image f.isometry] using hx) le_rfl

omit [InnerProductSpace ℝ V] in
private lemma norm_sub_eq_of_mem_metricProjSet {U : Set V} {x ξ : V} {R : ℝ} (hR : 0 ≤ R)
    (hξ : ξ ∈ metricProjSet U x) (hinf : Metric.infEDist x U = ENNReal.ofReal R) :
    ‖x - ξ‖ = R := by
  have hed : edist x ξ = ENNReal.ofReal R := hξ.2.trans hinf
  rw [edist_dist, dist_eq_norm] at hed
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hR).mp hed

private lemma le_opening_of_mem {U : Set V} {x ξ y : V} (hx : x ∉ closure U) (hU : U.Nontrivial)
    (hξ : ξ ∈ metricProjSet U x) (hy : y ∈ U \ {ξ}) :
    ((⟪x - ξ, y - ξ⟫_ℝ / (‖x - ξ‖ * ‖y - ξ‖) : ℝ) : EReal) ≤ opening U x := by
  rw [opening_eq_iSup hx hU]
  exact le_iSup₂_of_le ξ hξ (le_iSup₂_of_le y hy le_rfl)

/-- Radial antitonicity of the opening shell supremum on $(0, +\infty)$: if $0 < R' \le R$, then
`openingShellSup U R ≤ openingShellSup U R'`. -/
theorem openingShellSup_antitoneOn (U : Set V) {R' R : ℝ} (hR' : 0 < R') (hle : R' ≤ R) :
    openingShellSup U R ≤ openingShellSup U R' := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hR : 0 < R := hR'.trans hlt
    rw [openingShellSup_def]
    refine iSup₂_le fun x hx ↦ ?_
    by_cases htriv : x ∈ closure U ∨ U.Subsingleton
    · classical simp [opening_def, htriv]
    · push Not at htriv
      rw [opening_eq_iSup htriv.1 htriv.2]
      refine iSup₂_le fun ξ hξ ↦ iSup₂_le fun y hy ↦ ?_
      set t : ℝ := R' / R
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hR' hR, (div_lt_one hR).mpr hlt⟩
      set x' : V := ξ + t • (x - ξ)
      have hξ_mem' : ξ ∈ metricProjSet U x' := by
        rw [metricProjSet_eq_singleton_of_segment hξ ht]; exact Set.mem_singleton ξ
      have hx'ξ : x' - ξ = t • (x - ξ) := by simp [x']
      have hinf' : Metric.infEDist x' U = ENNReal.ofReal R' := by
        rw [← hξ_mem'.2, edist_dist, dist_eq_norm, hx'ξ, norm_smul, Real.norm_of_nonneg ht.1.le,
          norm_sub_eq_of_mem_metricProjSet hR.le hξ hx, div_mul_cancel₀ R' hR.ne']
      have hx'_not_cl : x' ∉ closure U :=
        Metric.infEDist_pos_iff_notMem_closure.mp (hinf' ▸ ENNReal.ofReal_pos.mpr hR')
      rw [show ⟪x - ξ, y - ξ⟫_ℝ / (‖x - ξ‖ * ‖y - ξ‖) =
            ⟪x' - ξ, y - ξ⟫_ℝ / (‖x' - ξ‖ * ‖y - ξ‖) by
          rw [hx'ξ, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.1.le, mul_assoc]
          exact (mul_div_mul_left _ _ ht.1.ne').symm]
      exact (le_opening_of_mem hx'_not_cl htriv.2 hξ_mem' hy).trans (le_iSup₂_of_le x' hinf' le_rfl)

/-- A subset `U ⊆ V` has asymptotically nonpositive opening if
$\limsup_{R \to +\infty} \sup_{d(x, U) = R} \mathcal{O}_U(x) \le 0$. -/
def HasAsympNonposOpening (U : Set V) : Prop :=
  Filter.limsup (openingShellSup U) Filter.atTop ≤ 0

/-- Definitional unfolding of `EuclideanGeometry.HasAsympNonposOpening`. -/
theorem hasAsympNonposOpening_def (U : Set V) :
    HasAsympNonposOpening U = (Filter.limsup (openingShellSup U) Filter.atTop ≤ 0) := by rfl

/-- Because `openingShellSup U` is antitone on $(0, +\infty)$, its large-radius limit exists in
`EReal` and equals $\inf_{R > 0} \mathrm{openingShellSup}_U(R)$. -/
theorem tendsto_openingShellSup (U : Set V) :
    Filter.Tendsto (openingShellSup U) Filter.atTop
      (nhds (⨅ R ∈ Set.Ioi (0 : ℝ), openingShellSup U R)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact ha.trans_le (biInf_le (f := openingShellSup U) hR)
  · have hnot : ¬ ∀ R ∈ Set.Ioi (0 : ℝ), b ≤ openingShellSup U R :=
      fun hall ↦ not_le_of_gt hb (le_iInf₂ hall)
    push Not at hnot; obtain ⟨R₀, hR₀, hlt⟩ := hnot
    filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
    exact (openingShellSup_antitoneOn U hR₀ hR).trans_lt hlt

/-- Epsilon-threshold characterization of `HasAsympNonposOpening`. -/
theorem hasAsympNonposOpening_iff {U : Set V} :
    HasAsympNonposOpening U ↔
      ∀ ε : ℝ, 0 < ε → ∃ R₀ > 0, ∀ R ≥ R₀, openingShellSup U R ≤ (ε : EReal) := by
  rw [hasAsympNonposOpening_def, (tendsto_openingShellSup U).limsup_eq]
  constructor
  · intro hle ε hε
    have hnot : ¬ ∀ R ∈ Set.Ioi (0 : ℝ), (ε : EReal) ≤ openingShellSup U R :=
      fun hall ↦ not_le_of_gt (hle.trans_lt (EReal.coe_pos.mpr hε)) (le_iInf₂ hall)
    push Not at hnot; obtain ⟨R₀, hR₀, hlt₀⟩ := hnot
    exact ⟨R₀, hR₀, fun R hR ↦ (openingShellSup_antitoneOn U hR₀ hR).trans hlt₀.le⟩
  · intro hε_all
    by_contra! hpos
    cases hL : (⨅ R ∈ Set.Ioi (0 : ℝ), openingShellSup U R) with
    | bot => rw [hL] at hpos; exact not_lt_of_ge bot_le hpos
    | top =>
      have hle1 : (⨅ R ∈ Set.Ioi (0 : ℝ), openingShellSup U R) ≤ 1 :=
        (biInf_le (f := openingShellSup U) zero_lt_one).trans (openingShellSup_le_one U 1)
      rw [hL] at hle1; exact not_lt_of_ge hle1 (EReal.coe_lt_top 1)
    | coe r =>
      rw [hL] at hpos
      obtain ⟨R₀, hR₀, hbound⟩ := hε_all (r / 2) (half_pos (EReal.coe_pos.mp hpos))
      have hle : (r : EReal) ≤ ((r / 2 : ℝ) : EReal) :=
        hL ▸ (biInf_le (f := openingShellSup U) hR₀).trans (hbound R₀ le_rfl)
      linarith [EReal.coe_le_coe_iff.mp hle, EReal.coe_pos.mp hpos]

/-- Every convex subset `U ⊆ V` satisfies `HasAsympNonposOpening U`. -/
theorem hasAsympNonposOpening_of_convex {U : Set V} (hU : Convex ℝ U) :
    HasAsympNonposOpening U :=
  hasAsympNonposOpening_iff.mpr fun _ hε ↦ ⟨1, zero_lt_one, fun _ _ ↦
    (iSup₂_le fun x _ ↦ opening_nonpos_of_convex hU x).trans (EReal.coe_nonneg.mpr hε.le)⟩

/-- Isometry invariance of `HasAsympNonposOpening` under `f : V ≃ᵢ V`. -/
theorem hasAsympNonposOpening_image_isometry (f : V ≃ᵢ V) (U : Set V) :
    HasAsympNonposOpening (f '' U) ↔ HasAsympNonposOpening U := by
  simp only [hasAsympNonposOpening_iff, openingShellSup_image_isometry]

private lemma inner_le_of_opening_le {U : Set V} {x ξ z : V} {m : ℝ}
    (hξ : ξ ∈ metricProjSet U x) (hz : z ∈ closure U)
    (hopen : opening U x ≤ (m : EReal)) :
    ⟪x - ξ, z - ξ⟫_ℝ ≤ m * ‖x - ξ‖ * ‖z - ξ‖ := by
  have hcl_set : IsClosed {w : V | ⟪x - ξ, w - ξ⟫_ℝ ≤ m * ‖x - ξ‖ * ‖w - ξ‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hcl_set.closure_subset_iff.mpr (fun y hyU ↦ ?_) hz
  by_cases hyξ : y = ξ
  · simp [hyξ]
  · by_cases hxcl : x ∈ closure U
    · simp [edist_eq_zero.mp (hξ.2.trans (Metric.mem_closure_iff_infEDist_zero.mp hxcl))]
    · have hU_nt : U.Nontrivial := Set.not_subsingleton_iff.mp fun hsub ↦
        hyξ (by simpa [Set.Subsingleton.eq_singleton_of_mem hsub hyU] using hξ.1 : ξ = y).symm
      have hle := (le_opening_of_mem hxcl hU_nt hξ ⟨hyU, hyξ⟩).trans hopen
      have hxξ_pos : 0 < ‖x - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxcl (h ▸ hξ.1))
      have hyξ_pos : 0 < ‖y - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyξ)
      exact ((div_le_iff₀ (mul_pos hxξ_pos hyξ_pos)).mp (EReal.coe_le_coe_iff.mp hle)).trans_eq
        (mul_assoc _ _ _).symm

private lemma norm_inv_smul_eq_one {a : V} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ = r) :
    ‖r⁻¹ • a‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ha, inv_mul_cancel₀ hr.ne']

private lemma norm_unit_sub_unit_le {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [show ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b by
    rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), Real.norm_eq_abs,
    show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by field_simp [ha_pos.ne', hb_pos.ne'],
    abs_div, abs_of_pos (mul_pos ha_pos hb_pos), div_mul_eq_mul_div,
    mul_div_mul_right _ _ hb_pos.ne', inv_mul_eq_div]
  have h2 : |‖b‖ - ‖a‖| / ‖a‖ ≤ ‖a - b‖ / ‖a‖ :=
    div_le_div_of_nonneg_right (abs_sub_comm ‖b‖ ‖a‖ ▸ abs_norm_sub_norm_le a b) ha_pos.le
  linarith [show ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ = 2 * ‖a - b‖ / ‖a‖ by ring]

private lemma opening_hausdorff_inner_low {U : Set V} {d R R' m : ℝ}
    (hR_pos : 0 < R) (hR'_le : R' ≤ R + d) (hm_nonneg : 0 ≤ m) {x ξ ξ' z : V}
    (hξ : ξ ∈ metricProjSet U x) (hz_cl : z ∈ closure U) (hz_dist : ‖z - ξ'‖ ≤ d)
    (hnorm_xξ : ‖x - ξ‖ = R) (hnorm_xξ' : ‖x - ξ'‖ = R') (hopen : opening U x ≤ (m : EReal)) :
    R * (R - 2 * (R + d) * m - d) ≤ ⟪x - ξ, x - ξ'⟫_ℝ := by
  have hz_bd : ‖z - ξ‖ ≤ 2 * (R + d) := by
    have h1 : ‖z - ξ‖ ≤ ‖z - ξ'‖ + ‖ξ' - x‖ + ‖x - ξ‖ := by
      rw [show z - ξ = (z - ξ') + ((ξ' - x) + (x - ξ)) by abel]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _) |>.trans_eq (by ring)
    rw [norm_sub_rev ξ' x, hnorm_xξ', hnorm_xξ] at h1; linarith
  have hsplit : ⟪x - ξ, x - ξ'⟫_ℝ = ‖x - ξ‖ ^ 2 - ⟪x - ξ, z - ξ⟫_ℝ + ⟪x - ξ, z - ξ'⟫_ℝ := by
    rw [show x - ξ' = (x - ξ) - (z - ξ) + (z - ξ') by abel,
      inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
  have hmid : ⟪x - ξ, z - ξ⟫_ℝ ≤ m * R * (2 * (R + d)) := by
    have h1 := inner_le_of_opening_le hξ hz_cl hopen
    rw [hnorm_xξ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hz_bd (mul_nonneg hm_nonneg hR_pos.le))
  have htail : -(R * d) ≤ ⟪x - ξ, z - ξ'⟫_ℝ := by
    have h1 : |⟪x - ξ, z - ξ'⟫_ℝ| ≤ R * d :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [hnorm_xξ]; exact mul_le_mul_of_nonneg_left hz_dist hR_pos.le)
    linarith [(abs_le.mp h1).1]
  rw [hsplit, hnorm_xξ]; nlinarith only [hmid, htail]

private lemma opening_hausdorff_point_contra {U U' : Set V}
    {ε d R R' m : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) (hd : 0 ≤ d)
    (hR_pos : 0 < R) (hR'_pos : 0 < R') (hR_le : R - d ≤ R') (hR'_le : R' ≤ R + d)
    (hm_nonneg : 0 ≤ m) (hm_lt : m < ε ^ 4 / 4096) (hR'_B : 2048 * (d + 1) / ε ^ 4 + (d + 1) ≤ R')
    {x ξ ξ' z y y' : V} (hξ : ξ ∈ metricProjSet U x) (hξ' : ξ' ∈ metricProjSet U' x)
    (hz_cl : z ∈ closure U) (hz_dist : ‖z - ξ'‖ ≤ d)
    (hyU : y ∈ U) (hy'_mem : y' ∈ U' \ {ξ'}) (hy_dist : ‖y - y'‖ ≤ d + 1)
    (hnorm_xξ : ‖x - ξ‖ = R) (hnorm_xξ' : ‖x - ξ'‖ = R')
    (hopen : opening U x ≤ (m : EReal))
    (hcos : ε ≤ ⟪x - ξ', y' - ξ'⟫_ℝ / (‖x - ξ'‖ * ‖y' - ξ'‖)) : False := by
  have hε4_pos : 0 < ε ^ 4 := pow_pos hε_pos 4
  have hε2_le : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_lt]
  have hε4_le : ε ^ 4 ≤ ε ^ 2 := by
    nlinarith only [show ε ^ 4 = ε ^ 2 * ε ^ 2 by ring, hε_pos, hε_lt, hε2_le]
  have hR'_d1 : d + 1 ≤ R' := by linarith [show 0 ≤ 2048 * (d + 1) / ε ^ 4 by positivity]
  have hd1_div : (d + 1) / R' ≤ ε ^ 4 / 2048 := by
    rw [div_le_iff₀ hR'_pos]
    linarith [(div_le_iff₀ hε4_pos).mp (show 2048 * (d + 1) / ε ^ 4 ≤ R' by linarith)]
  have hd_div : d / R' ≤ ε ^ 4 / 2048 :=
    (div_le_div_of_nonneg_right (by linarith) hR'_pos.le).trans hd1_div
  have hR_2R' : R ≤ 2 * R' := by linarith
  have hRd_3R' : R + d ≤ 3 * R' := by linarith
  have hinner_low :=
    opening_hausdorff_inner_low hR_pos hR'_le hm_nonneg hξ hz_cl hz_dist hnorm_xξ hnorm_xξ' hopen
  set u : V := R⁻¹ • (x - ξ)
  set u' : V := R'⁻¹ • (x - ξ')
  have hu_norm : ‖u‖ = 1 := norm_inv_smul_eq_one hR_pos hnorm_xξ
  have hu'_norm : ‖u'‖ = 1 := norm_inv_smul_eq_one hR'_pos hnorm_xξ'
  have hI1_lt : ‖u' - u‖ < ε / 4 := by
    have hsq : ‖u' - u‖ ^ 2 ≤ 4 * ((R + d) * m + d) / R' := by
      have hexp : ‖u' - u‖ ^ 2 = 2 - 2 * ⟪u, u'⟫_ℝ := by
        rw [norm_sub_sq_real, hu_norm, hu'_norm, real_inner_comm]; ring
      have hlow : (R - 2 * (R + d) * m - d) / R' ≤ ⟪u, u'⟫_ℝ := by
        have hiu : ⟪u, u'⟫_ℝ = ⟪x - ξ, x - ξ'⟫_ℝ / (R * R') := by
          dsimp [u, u']; rw [real_inner_smul_left, real_inner_smul_right]; ring
        rw [hiu, div_le_div_iff₀ hR'_pos (mul_pos hR_pos hR'_pos)]
        nlinarith only [hinner_low, hR'_pos]
      have hcalc : 2 - 2 * ((R - 2 * (R + d) * m - d) / R') ≤ 4 * ((R + d) * m + d) / R' := by
        rw [show (2 : ℝ) - 2 * ((R - 2 * (R + d) * m - d) / R') =
            (2 * (R' - R) + 4 * (R + d) * m + 2 * d) / R' by field_simp [hR'_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) hR'_pos.le
      linarith
    have h1 : 4 * ((R + d) * m) / R' < 12 * (ε ^ 4 / 4096) := by
      rw [div_lt_iff₀ hR'_pos]
      have ha := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hRd_3R' hm_nonneg)
        (mul_lt_mul_of_pos_left hm_lt (show 0 < 3 * R' by linarith))
      linarith
    have hsq_lt : ‖u' - u‖ ^ 2 < (ε / 4) ^ 2 := by
      nlinarith only [hsq, show 4 * ((R + d) * m + d) / R' = 4 * ((R + d) * m) / R' + 4 * (d / R')
        by ring, h1, hd_div, hε4_le, hε_pos]
    nlinarith only [hsq_lt, norm_nonneg (u' - u), hε_pos]
  have hξ_ratio : ‖ξ - ξ'‖ / R' < ε ^ 2 / 8 := by
    have hξ_sq : ‖ξ - ξ'‖ ^ 2 ≤ 4 * R * d + d ^ 2 + 4 * R * (R + d) * m := by
      have hexp : ‖ξ - ξ'‖ ^ 2 = ‖x - ξ‖ ^ 2 + ‖x - ξ'‖ ^ 2 - 2 * ⟪x - ξ, x - ξ'⟫_ℝ := by
        rw [show ξ - ξ' = (x - ξ') - (x - ξ) by abel, norm_sub_sq_real, real_inner_comm]; ring
      rw [hexp, hnorm_xξ, hnorm_xξ']
      nlinarith only [hinner_low,
        show R' ^ 2 ≤ (R + d) ^ 2 by nlinarith only [hR'_le, hR'_pos, hR_pos, hd]]
    have h1 : 4 * R * d + d ^ 2 ≤ 9 * d * R' := by nlinarith only [hR_2R', hR'_d1, hd]
    have h2 : 4 * R * (R + d) * m ≤ 24 * R' ^ 2 * (ε ^ 4 / 4096) :=
      (mul_le_mul_of_nonneg_right
        (show 4 * R * (R + d) ≤ 24 * R' ^ 2 by nlinarith only [hR_2R', hRd_3R', hR_pos, hR'_pos])
        hm_nonneg).trans (mul_le_mul_of_nonneg_left hm_lt.le (by positivity))
    have h3 : 9 * d * R' ≤ 9 * (ε ^ 4 / 2048) * R' ^ 2 := by
      nlinarith only [(div_le_iff₀ hR'_pos).mp hd_div, hR'_pos]
    have hsq_lt : (‖ξ - ξ'‖ / R') ^ 2 < (ε ^ 2 / 8) ^ 2 := by
      rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hR'_pos)]
      have h4 : (9 * (ε ^ 4 / 2048) + 24 * (ε ^ 4 / 4096)) * R' ^ 2 < (ε ^ 2 / 8) ^ 2 * R' ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith [show (ε ^ 2 / 8) ^ 2 = ε ^ 4 / 64 by ring])
          (sq_pos_of_pos hR'_pos)
      linarith
    nlinarith only [hsq_lt, div_nonneg (norm_nonneg (ξ - ξ')) hR'_pos.le, hε_pos]
  have hy'_low : 2 * ε * R' ≤ ‖y' - ξ'‖ := by
    have hge : R' ≤ ‖y' - x‖ := by
      have h1 := norm_sub_le_of_mem_metricProjSet hξ' (subset_closure hy'_mem.1)
      rwa [hnorm_xξ', norm_sub_rev] at h1
    have hexp : ‖y' - x‖ ^ 2 = ‖y' - ξ'‖ ^ 2 + R' ^ 2 - 2 * ⟪x - ξ', y' - ξ'⟫_ℝ := by
      rw [show y' - x = (y' - ξ') - (x - ξ') by abel, norm_sub_sq_real, hnorm_xξ',
        real_inner_comm]; ring
    have hy'_pos : 0 < ‖y' - ξ'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy'_mem.2)
    have hinner_ge : ε * (R' * ‖y' - ξ'‖) ≤ ⟪x - ξ', y' - ξ'⟫_ℝ :=
      (le_div_iff₀ (mul_pos hR'_pos hy'_pos)).mp (hnorm_xξ' ▸ hcos)
    nlinarith only [show R' ^ 2 ≤ ‖y' - x‖ ^ 2 by nlinarith only [hge, hR'_pos],
      hexp, hinner_ge, hy'_pos]
  have hy_sub_ξ_pos : 0 < ‖y - ξ‖ := by
    have htri : ‖y' - ξ'‖ ≤ ‖y - y'‖ + ‖y - ξ‖ + ‖ξ - ξ'‖ := by
      rw [norm_sub_rev y y', show y' - ξ' = (y' - y) + ((y - ξ) + (ξ - ξ')) by abel]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _) |>.trans_eq (by ring)
    nlinarith only [hy'_low, hy_dist, htri, (div_lt_iff₀ hR'_pos).mp hξ_ratio,
      (div_le_iff₀ hR'_pos).mp hd1_div, hε4_le, hε2_le, hε_pos, hR'_pos]
  set v : V := ‖y - ξ‖⁻¹ • (y - ξ)
  set v' : V := ‖y' - ξ'‖⁻¹ • (y' - ξ')
  have hv'_norm : ‖v'‖ = 1 :=
    norm_inv_smul_eq_one (norm_pos_iff.mpr (sub_ne_zero.mpr hy'_mem.2)) rfl
  have hI2_lt : ‖v' - v‖ < ε / 4 := by
    have h1 := norm_unit_sub_unit_le (sub_ne_zero.mpr hy'_mem.2) (norm_pos_iff.mp hy_sub_ξ_pos)
    have hdiff : ‖(y' - ξ') - (y - ξ)‖ ≤ (d + 1) + ‖ξ - ξ'‖ := by
      rw [show (y' - ξ') - (y - ξ) = (y' - y) + (ξ - ξ') by abel]
      exact (norm_add_le _ _).trans (by rw [norm_sub_rev y' y]; linarith)
    have h2 : 2 * ‖(y' - ξ') - (y - ξ)‖ / ‖y' - ξ'‖ ≤ ((d + 1) / R' + ‖ξ - ξ'‖ / R') / ε := by
      calc 2 * ‖(y' - ξ') - (y - ξ)‖ / ‖y' - ξ'‖
          ≤ 2 * ((d + 1) + ‖ξ - ξ'‖) / (2 * ε * R') :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hy'_low
        _ = ((d + 1) / R' + ‖ξ - ξ'‖ / R') / ε := by field_simp [hε_pos.ne', hR'_pos.ne']
    have h3 : ((d + 1) / R' + ‖ξ - ξ'‖ / R') / ε < ε / 4 := by
      rw [div_lt_iff₀ hε_pos]; nlinarith only [hd1_div, hξ_ratio, hε4_le, hε_pos]
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hI3_le : ⟪u, v⟫_ℝ ≤ m := by
    have h1 := inner_le_of_opening_le hξ (subset_closure hyU) hopen
    rw [hnorm_xξ] at h1; dsimp [u, v]
    rw [real_inner_smul_left, real_inner_smul_right,
      show R⁻¹ * (‖y - ξ‖⁻¹ * ⟪x - ξ, y - ξ⟫_ℝ) = ⟪x - ξ, y - ξ⟫_ℝ / (R * ‖y - ξ‖) by ring,
      div_le_iff₀ (mul_pos hR_pos hy_sub_ξ_pos)]
    linarith
  have hcos_uv : ε ≤ ⟪u', v'⟫_ℝ := by
    dsimp [u', v']; rw [real_inner_smul_left, real_inner_smul_right]
    convert (hnorm_xξ' ▸ hcos) using 1; ring
  have hdecomp : ⟪u', v'⟫_ℝ = ⟪u' - u, v'⟫_ℝ + ⟪u, v' - v⟫_ℝ + ⟪u, v⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have ht1 : ⟪u' - u, v'⟫_ℝ ≤ ‖u' - u‖ := by
    simpa [hv'_norm] using (abs_le.mp (abs_real_inner_le_norm (u' - u) v')).2
  have ht2 : ⟪u, v' - v⟫_ℝ ≤ ‖v' - v‖ := by
    simpa [hu_norm] using (abs_le.mp (abs_real_inner_le_norm u (v' - v))).2
  nlinarith only [hcos_uv, hdecomp, ht1, ht2, hI1_lt, hI2_lt, hI3_le, hm_lt, hε4_le, hε2_le, hε_pos]

private lemma hasAsympNonposOpening_of_hausdorffEDist_lt_top [ProperSpace V] {U U' : Set V}
    (hdist : Metric.hausdorffEDist U U' < ⊤) (hU : HasAsympNonposOpening U) :
    HasAsympNonposOpening U' := by
  by_contra hU'
  rw [hasAsympNonposOpening_iff] at hU' hU; push Not at hU'
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hU'
  have hε₀_lt : ε₀ < 1 := by
    obtain ⟨R₁, _, hR₁⟩ := hε₀ 1 zero_lt_one
    exact EReal.coe_lt_coe_iff.mp (hR₁.trans_le (openingShellSup_le_one U' R₁))
  set ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_lt : ε < 1 := by dsimp [ε]; linarith
  set d : ℝ := (Metric.hausdorffEDist U U').toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hdist_eq : Metric.hausdorffEDist U U' = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal hdist.ne_top).symm
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hU (ε ^ 4 / 8192) (by positivity)
  set Rstar : ℝ := max (R₀ + d + 1) (2048 * (d + 1) / ε ^ 4 + (d + 1))
  have hRstar_pos : 0 < Rstar := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨R', hR'_ge, hshell_gt⟩ := hε₀ Rstar hRstar_pos
  have hR'_pos : 0 < R' := hRstar_pos.trans_le hR'_ge
  have hnot_x : ¬ ∀ x ∈ {x : V | Metric.infEDist x U' = ENNReal.ofReal R'},
      opening U' x ≤ (ε₀ : EReal) := fun hall ↦ not_le_of_gt hshell_gt (iSup₂_le hall)
  push Not at hnot_x; obtain ⟨x, hx_shell, hx_gt⟩ := hnot_x
  have hnot_triv : ¬ (x ∈ closure U' ∨ U'.Subsingleton) := fun htriv ↦
    not_lt_of_ge bot_le ((by classical simp [opening_def, htriv] : opening U' x = ⊥) ▸ hx_gt)
  push Not at hnot_triv
  have hx_gt_ε : (ε : EReal) < opening U' x :=
    (EReal.coe_lt_coe_iff.mpr (half_lt_self hε₀_pos)).trans hx_gt
  rw [opening_eq_iSup hnot_triv.1 hnot_triv.2] at hx_gt_ε
  have hnot_ξy : ¬ ∀ ξ' ∈ metricProjSet U' x, ∀ y' ∈ U' \ {ξ'},
      ((⟪x - ξ', y' - ξ'⟫_ℝ / (‖x - ξ'‖ * ‖y' - ξ'‖) : ℝ) : EReal) ≤ (ε : EReal) :=
    fun hall ↦ not_le_of_gt hx_gt_ε (iSup₂_le fun ξ' hξ' ↦ iSup₂_le (hall ξ' hξ'))
  push Not at hnot_ξy; obtain ⟨ξ', hξ', y', hy', hcos_gt⟩ := hnot_ξy
  have hU_ne : U.Nonempty := Metric.nonempty_of_hausdorffEDist_ne_top ⟨y', hy'.1⟩
    (Metric.hausdorffEDist_comm (s := U) (t := U') ▸ hdist.ne_top)
  set R : ℝ := Metric.infDist x U
  have hinf_U : Metric.infEDist x U = ENNReal.ofReal R := by
    dsimp [R]; rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hU_ne)]
  have h1 : Metric.infEDist x U' ≤ Metric.infEDist x U + Metric.hausdorffEDist U U' :=
    Metric.infEDist_le_infEDist_add_hausdorffEDist
  have h2 : Metric.infEDist x U ≤ Metric.infEDist x U' + Metric.hausdorffEDist U U' := by
    rw [Metric.hausdorffEDist_comm]; exact Metric.infEDist_le_infEDist_add_hausdorffEDist
  rw [hx_shell, hinf_U, hdist_eq, ← ENNReal.ofReal_add Metric.infDist_nonneg hd] at h1
  rw [hx_shell, hinf_U, hdist_eq, ← ENNReal.ofReal_add hR'_pos.le hd] at h2
  have hR'_le : R' ≤ R + d :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg Metric.infDist_nonneg hd)).mp h1
  have hR_le : R - d ≤ R' := by
    linarith [(ENNReal.ofReal_le_ofReal_iff (add_nonneg hR'_pos.le hd)).mp h2]
  have hR_ge_R0 : R₀ ≤ R := by linarith [(le_max_left _ _).trans hR'_ge]
  have hR_pos : 0 < R := hR₀_pos.trans_le hR_ge_R0
  obtain ⟨ξ, hξ⟩ := nonempty_metricProjSet hU_ne x
  obtain ⟨z, hz⟩ := nonempty_metricProjSet hU_ne ξ'
  have hz_dist : ‖z - ξ'‖ ≤ d := by
    have hed : edist ξ' z ≤ ENNReal.ofReal d := hz.2 ▸
      (Metric.infEDist_le_hausdorffEDist_of_mem hξ'.1).trans_eq
        (by rw [Metric.hausdorffEDist_closure_left, Metric.hausdorffEDist_comm, hdist_eq])
    rw [edist_dist, dist_comm, dist_eq_norm] at hed
    exact (ENNReal.ofReal_le_ofReal_iff hd).mp hed
  have hlt_d1 : Metric.hausdorffEDist U' U < ENNReal.ofReal (d + 1) := by
    rw [Metric.hausdorffEDist_comm, hdist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨y, hyU, hy_ed⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy'.1 hlt_d1
  have hy_dist : ‖y - y'‖ ≤ d + 1 := by
    rw [edist_dist, dist_comm, dist_eq_norm] at hy_ed
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy_ed).le
  exact opening_hausdorff_point_contra hε_pos hε_lt hd hR_pos hR'_pos hR_le hR'_le
    (by positivity) (by have : 0 < ε ^ 4 := pow_pos hε_pos 4; linarith)
    ((le_max_right _ _).trans hR'_ge) hξ hξ' hz.1 hz_dist hyU hy' hy_dist
    (norm_sub_eq_of_mem_metricProjSet hR_pos.le hξ hinf_U)
    (norm_sub_eq_of_mem_metricProjSet hR'_pos.le hξ' hx_shell)
    ((le_iSup₂_of_le x hinf_U le_rfl).trans (hR₀ R hR_ge_R0))
    (EReal.coe_lt_coe_iff.mp hcos_gt).le

/-- Invariance of `HasAsympNonposOpening` under finite extended Hausdorff distance in a proper
real inner product space: if `Metric.hausdorffEDist U U' < ⊤`, then
`HasAsympNonposOpening U ↔ HasAsympNonposOpening U'`. -/
theorem hasAsympNonposOpening_iff_of_hausdorffEDist_lt_top [ProperSpace V] {U U' : Set V}
    (hdist : Metric.hausdorffEDist U U' < ⊤) :
    HasAsympNonposOpening U ↔ HasAsympNonposOpening U' :=
  ⟨hasAsympNonposOpening_of_hausdorffEDist_lt_top hdist,
    hasAsympNonposOpening_of_hausdorffEDist_lt_top
      (Metric.hausdorffEDist_comm (s := U) (t := U') ▸ hdist)⟩

/-- In a proper real inner product space, any subset `U` at finite extended Hausdorff distance
from a convex set `U'` satisfies `HasAsympNonposOpening U`. -/
theorem hasAsympNonposOpening_of_hausdorffEDist_convex [ProperSpace V] {U U' : Set V}
    (hconv : Convex ℝ U') (hdist : Metric.hausdorffEDist U U' < ⊤) :
    HasAsympNonposOpening U :=
  (hasAsympNonposOpening_iff_of_hausdorffEDist_lt_top hdist).mpr
    (hasAsympNonposOpening_of_convex hconv)

end Opening

/-! ### Conical asymptotic upper bound and half-cylinder separation -/

section ConeBoundAndSeparation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma norm_sq_eq_inner_sq_add_norm_sub_inner_smul {e : V} (he : ‖e‖ = 1) (y : V) :
    ‖y‖ ^ 2 = ⟪y, e⟫_ℝ ^ 2 + ‖y - ⟪y, e⟫_ℝ • e‖ ^ 2 := by
  have h1 : ‖y - ⟪y, e⟫_ℝ • e‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * ⟪y, ⟪y, e⟫_ℝ • e⟫_ℝ + ‖⟪y, e⟫_ℝ • e‖ ^ 2 := norm_sub_sq_real y _
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs] at h1; linarith

private lemma inner_sub_inner_smul_eq_zero {e : V} (he : ‖e‖ = 1) (y : V) :
    ⟪y - ⟪y, e⟫_ℝ • e, e⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
    sub_self]

private lemma norm_sub_inner_smul_le {e : V} (he : ‖e‖ = 1) (y : V) :
    ‖y - ⟪y, e⟫_ℝ • e‖ ≤ ‖y‖ := by
  have hpyth := norm_sq_eq_inner_sq_add_norm_sub_inner_smul he y
  nlinarith only [hpyth, norm_nonneg y, norm_nonneg (y - ⟪y, e⟫_ℝ • e), sq_nonneg ⟪y, e⟫_ℝ]

/-- Conical asymptotic upper bound along diverging normal rays: if `U` satisfies
`HasAsympNonposOpening U`, `f n` are isometries of `V`, `‖e‖ = 1`, `k n → +∞`, and `0` is a
metric projection of `k n • e` onto `closure (f n '' U)` for all `n`, then for every slope
`α > 0` there exists `N₀` such that `⟪y, e⟫_ℝ ≤ α * ‖y - ⟪y, e⟫_ℝ • e‖` for all `n ≥ N₀` and
all `y ∈ f n '' U`. -/
theorem inner_le_mul_norm_orth_of_hasAsympNonposOpening
    {U : Set V} (hU : HasAsympNonposOpening U)
    (f : ℕ → (V ≃ᵢ V)) (k : ℕ → ℝ) {e : V} (he : ‖e‖ = 1)
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hproj : ∀ n, (0 : V) ∈ metricProjSet (f n '' U) (k n • e))
    {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y ∈ f n '' U, ⟪y, e⟫_ℝ ≤ α * ‖y - ⟪y, e⟫_ℝ • e‖ := by
  set ε : ℝ := α / Real.sqrt (1 + α ^ 2)
  have hε_pos : 0 < ε := div_pos hα (Real.sqrt_pos.mpr (by positivity))
  have hε_sq : ε ^ 2 = α ^ 2 / (1 + α ^ 2) := by
    dsimp [ε]; rw [div_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hasAsympNonposOpening_iff.mp hU ε hε_pos
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hk R₀
  refine ⟨N₀, fun n hn y hy ↦ ?_⟩
  by_cases hy_le : ⟪y, e⟫_ℝ ≤ 0
  · exact hy_le.trans (mul_nonneg hα.le (norm_nonneg _))
  · push Not at hy_le
    have hkn_pos : 0 < k n := hR₀_pos.trans_le (hN₀ n hn)
    have hinf : Metric.infEDist (k n • e) (f n '' U) = ENNReal.ofReal (k n) := by
      rw [← (hproj n).2, edist_dist, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hkn_pos.le, he, mul_one]
    have hopen_le : opening (f n '' U) (k n • e) ≤ (ε : EReal) :=
      (le_iSup₂_of_le (k n • e) hinf le_rfl).trans
        ((openingShellSup_image_isometry (f n) U (k n)).trans_le (hR₀ (k n) (hN₀ n hn)))
    have hinner := inner_le_of_opening_le (hproj n) (subset_closure hy) hopen_le
    simp only [sub_zero, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hkn_pos.le,
      he, mul_one] at hinner
    rw [real_inner_comm] at hinner
    have hye_le : ⟪y, e⟫_ℝ ≤ ε * ‖y‖ := by nlinarith only [hinner, hkn_pos]
    have hsq : ⟪y, e⟫_ℝ ^ 2 ≤ ε ^ 2 * ‖y‖ ^ 2 := by
      nlinarith only [mul_le_mul hye_le hye_le hy_le.le (mul_nonneg hε_pos.le (norm_nonneg _))]
    rw [norm_sq_eq_inner_sq_add_norm_sub_inner_smul he y, hε_sq] at hsq
    have h1a : 0 < 1 + α ^ 2 := by positivity
    have hmul : (1 + α ^ 2) * ⟪y, e⟫_ℝ ^ 2 ≤
        α ^ 2 * (⟪y, e⟫_ℝ ^ 2 + ‖y - ⟪y, e⟫_ℝ • e‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hsq h1a.le
      rw [show (1 + α ^ 2) * (α ^ 2 / (1 + α ^ 2) * (⟪y, e⟫_ℝ ^ 2 + ‖y - ⟪y, e⟫_ℝ • e‖ ^ 2)) =
          α ^ 2 * (⟪y, e⟫_ℝ ^ 2 + ‖y - ⟪y, e⟫_ℝ • e‖ ^ 2) by field_simp [h1a.ne']] at h
      exact h
    nlinarith only [hmul, hy_le, mul_nonneg hα.le (norm_nonneg (y - ⟪y, e⟫_ℝ • e))]

/-- The closed half-cylinder around axis `eN` with transverse radius `R` and axial cap `M`:
$\{y \in V \mid \|y - \langle y, e_N \rangle e_N\| \le R \;\wedge\; \langle y, e_N \rangle \le M\}$.
-/
def closedHalfCylinder (eN : V) (R M : ℝ) : Set V :=
  {y : V | ‖y - ⟪y, eN⟫_ℝ • eN‖ ≤ R ∧ ⟪y, eN⟫_ℝ ≤ M}

/-- Definitional set-builder unfolding of `EuclideanGeometry.closedHalfCylinder`. -/
theorem closedHalfCylinder_def (eN : V) (R M : ℝ) :
    closedHalfCylinder eN R M = {y : V | ‖y - ⟪y, eN⟫_ℝ • eN‖ ≤ R ∧ ⟪y, eN⟫_ℝ ≤ M} := by rfl

/-- Membership characterization of `EuclideanGeometry.closedHalfCylinder`. -/
@[simp, grind =]
theorem mem_closedHalfCylinder_iff {eN : V} {R M : ℝ} {y : V} :
    y ∈ closedHalfCylinder eN R M ↔ ‖y - ⟪y, eN⟫_ℝ • eN‖ ≤ R ∧ ⟪y, eN⟫_ℝ ≤ M := by rfl

/-- Every `closedHalfCylinder eN R M` is closed in `V`. -/
theorem isClosed_closedHalfCylinder (eN : V) (R M : ℝ) :
    IsClosed (closedHalfCylinder eN R M) := by
  rw [closedHalfCylinder_def]
  have h1 : IsClosed {y : V | ‖y - ⟪y, eN⟫_ℝ • eN‖ ≤ R} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {y : V | ⟪y, eN⟫_ℝ ≤ M} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

/-- Every `closedHalfCylinder eN R M` is convex in `V`. -/
theorem convex_closedHalfCylinder (eN : V) (R M : ℝ) :
    Convex ℝ (closedHalfCylinder eN R M) := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_closedHalfCylinder_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · have hlin : (a • x + b • y) - ⟪a • x + b • y, eN⟫_ℝ • eN =
        a • (x - ⟪x, eN⟫_ℝ • eN) + b • (y - ⟪y, eN⟫_ℝ • eN) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; module
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb,
      show a * R + b * R = R by rw [← add_mul, hab, one_mul]]
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
      show a * M + b * M = M by rw [← add_mul, hab, one_mul]]

/-- The conical ray family through `p` with central direction `β` and perturbation radius `ϑ`:
$\{p + s(\beta + \zeta) \mid s \in \mathbb{R},\; \|\zeta\| < \vartheta\}$. -/
def conicalRayFamily (p β : V) (ϑ : ℝ) : Set V :=
  {z : V | ∃ (s : ℝ) (ζ : V), ‖ζ‖ < ϑ ∧ z = p + s • (β + ζ)}

/-- Definitional set-builder unfolding of `EuclideanGeometry.conicalRayFamily`. -/
theorem conicalRayFamily_def (p β : V) (ϑ : ℝ) :
    conicalRayFamily p β ϑ = {z : V | ∃ (s : ℝ) (ζ : V), ‖ζ‖ < ϑ ∧ z = p + s • (β + ζ)} := by rfl

/-- Membership characterization of `EuclideanGeometry.conicalRayFamily`. -/
@[simp, grind =]
theorem mem_conicalRayFamily_iff {p β : V} {ϑ : ℝ} {z : V} :
    z ∈ conicalRayFamily p β ϑ ↔ ∃ (s : ℝ) (ζ : V), ‖ζ‖ < ϑ ∧ z = p + s • (β + ζ) := by rfl

/-- Quantitative disjointness of a growing closed half-cylinder and a conical ray family:
for a unit vector `eN`, a direction `β` with nonzero transverse component `β - ⟪β, eN⟫_ℝ • eN ≠ 0`,
speed `c > 0`, and base offset `xBar`, there exist `ϑ ∈ (0, c / 2)` and `T₀ > 0` such that
`closedHalfCylinder eN (ϑ * t) (ϑ * t)` is disjoint from
`conicalRayFamily (k • eN + xBar) β ϑ` whenever `t ≥ T₀` and `k ≥ (c / 2) * t`. -/
theorem exists_disjoint_closedHalfCylinder_conicalRayFamily
    {eN β : V} (heN : ‖eN‖ = 1) (hβ : β - ⟪β, eN⟫_ℝ • eN ≠ 0)
    {c : ℝ} (hc : 0 < c) (xBar : V) :
    ∃ ϑ > 0, ϑ < c / 2 ∧ ∃ T₀ > 0, ∀ t ≥ T₀, ∀ k ≥ (c / 2) * t,
      Disjoint (closedHalfCylinder eN (ϑ * t) (ϑ * t))
        (conicalRayFamily (k • eN + xBar) β ϑ) := by
  set β' : V := β - ⟪β, eN⟫_ℝ • eN
  set b : ℝ := ‖β'‖
  have hb_pos : 0 < b := norm_pos_iff.mpr hβ
  set a : ℝ := |⟪β, eN⟫_ℝ|
  have ha_nonneg : 0 ≤ a := abs_nonneg _
  set ϑ : ℝ := min (b / 2) (min (c / 4) (b * c / (16 * (a + b + 1))))
  have hϑ_pos : 0 < ϑ := lt_min (half_pos hb_pos) (lt_min (by linarith) (by positivity))
  have hϑ_le_b2 : ϑ ≤ b / 2 := min_le_left _ _
  have hϑ_le_c4 : ϑ ≤ c / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hϑ_le_frac : ϑ ≤ b * c / (16 * (a + b + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have haϑ_pos : 0 < a + ϑ := by linarith
  have hbϑ_pos : 0 < b - ϑ := by linarith
  have hcoef : 2 * ϑ ≤ (b - ϑ) / (a + ϑ) * (c / 2 - ϑ) := by
    have h1 : (b / 2) / (a + b + 1) ≤ (b - ϑ) / (a + ϑ) := by
      rw [div_le_div_iff₀ (by positivity) haϑ_pos]; nlinarith only [hϑ_le_b2, hb_pos, ha_nonneg]
    have h2 : (b / 2) / (a + b + 1) * (c / 4) ≤ (b - ϑ) / (a + ϑ) * (c / 2 - ϑ) :=
      mul_le_mul h1 (by linarith) (by positivity) (div_nonneg hbϑ_pos.le haϑ_pos.le)
    have h3 : 2 * (b * c / (16 * (a + b + 1))) = (b / 2) / (a + b + 1) * (c / 4) := by
      have hne : a + b + 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith [hϑ_le_frac, h2, h3]
  set C : ℝ := ((b - ϑ) / (a + ϑ) + 1) * ‖xBar‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (add_nonneg (div_nonneg hbϑ_pos.le haϑ_pos.le) zero_le_one)
    (norm_nonneg _)
  set T₀ : ℝ := C / ϑ + 1
  refine ⟨ϑ, hϑ_pos, by linarith, T₀, by positivity, fun t ht k hk ↦ Set.disjoint_left.mpr ?_⟩
  rintro P ⟨hP_orth, hP_ax⟩ ⟨s, ζ, hζ_lt, rfl⟩
  have hxBar_inner : |⟪xBar, eN⟫_ℝ| ≤ ‖xBar‖ := by
    simpa [heN, mul_one] using abs_real_inner_le_norm xBar eN
  have hζ_inner : |⟪ζ, eN⟫_ℝ| ≤ ‖ζ‖ := by
    simpa [heN, mul_one] using abs_real_inner_le_norm ζ eN
  have hax_eq : ⟪k • eN + xBar + s • (β + ζ), eN⟫_ℝ =
      k + ⟪xBar, eN⟫_ℝ + s * (⟪β, eN⟫_ℝ + ⟪ζ, eN⟫_ℝ) := by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, real_inner_self_eq_norm_sq, heN, one_pow, mul_one]
  rw [hax_eq] at hP_ax
  have hs_div : ((c / 2 - ϑ) * t - ‖xBar‖) / (a + ϑ) ≤ |s| := by
    rw [div_le_iff₀ haϑ_pos]
    have h1 : |s * (⟪β, eN⟫_ℝ + ⟪ζ, eN⟫_ℝ)| ≤ |s| * (a + ϑ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg s)
    linarith [(abs_le.mp h1).1, (abs_le.mp hxBar_inner).1, hP_ax, hk]
  set xBar' : V := xBar - ⟪xBar, eN⟫_ℝ • eN
  set ζ' : V := ζ - ⟪ζ, eN⟫_ℝ • eN
  rw [show (k • eN + xBar + s • (β + ζ)) - ⟪k • eN + xBar + s • (β + ζ), eN⟫_ℝ • eN =
      xBar' + s • (β' + ζ') by rw [hax_eq]; dsimp [xBar', β', ζ']; module] at hP_orth
  have hP'_low : (b - ϑ) * |s| - ‖xBar‖ ≤ ‖xBar' + s • (β' + ζ')‖ := by
    have hβζ : b - ϑ ≤ ‖β' + ζ'‖ := by
      have h1 : ‖β'‖ ≤ ‖β' + ζ'‖ + ‖ζ'‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (β' + ζ') ζ'
      linarith [norm_sub_inner_smul_le heN ζ, hζ_lt]
    have h1 : ‖s • (β' + ζ')‖ ≤ ‖xBar' + s • (β' + ζ')‖ + ‖xBar'‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (xBar' + s • (β' + ζ')) xBar'
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : (b - ϑ) * |s| ≤ |s| * ‖β' + ζ'‖ :=
      mul_comm |s| _ ▸ mul_le_mul_of_nonneg_left hβζ (abs_nonneg s)
    linarith [norm_sub_inner_smul_le heN xBar, h1, h2]
  have hCt : C < ϑ * t := by rw [mul_comm]; exact (div_lt_iff₀ hϑ_pos).mp (by linarith)
  nlinarith only [hP_orth, hP'_low, mul_le_mul_of_nonneg_left hs_div hbϑ_pos.le,
    show (b - ϑ) * (((c / 2 - ϑ) * t - ‖xBar‖) / (a + ϑ)) - ‖xBar‖ =
      ((b - ϑ) / (a + ϑ) * (c / 2 - ϑ)) * t - C by dsimp [C]; ring,
    hcoef, hCt, lt_of_lt_of_le (show 0 < T₀ by positivity) ht]

/-- Sequence version of `exists_disjoint_closedHalfCylinder_conicalRayFamily`. -/
theorem eventually_disjoint_closedHalfCylinder_conicalRayFamily
    {eN β : V} (heN : ‖eN‖ = 1) (hβ : β - ⟪β, eN⟫_ℝ • eN ≠ 0)
    {c : ℝ} (hc : 0 < c) (xBar : V)
    {k t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
    (hk : ∀ᶠ n in Filter.atTop, (c / 2) * t n ≤ k n) :
    ∃ ϑ > 0, ϑ < c / 2 ∧ ∀ᶠ n in Filter.atTop,
      Disjoint (closedHalfCylinder eN (ϑ * t n) (ϑ * t n))
        (conicalRayFamily (k n • eN + xBar) β ϑ) := by
  obtain ⟨ϑ, hϑ_pos, hϑ_lt, T₀, _, hdisj⟩ :=
    exists_disjoint_closedHalfCylinder_conicalRayFamily heN hβ hc xBar
  refine ⟨ϑ, hϑ_pos, hϑ_lt, ?_⟩
  filter_upwards [Filter.tendsto_atTop.mp ht T₀, hk] with n htn hkn
  exact hdisj (t n) htn (k n) hkn

private lemma exists_ellipse_sep_weights {a b R lam : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (haR : a ≤ R)
    (hb : lam * Real.sqrt (R ^ 2 - a ^ 2) < b) :
    ∃ c d : ℝ, 0 < c ∧ 0 ≤ d ∧ 0 < c * b + d * a ∧
      ((c * lam) ^ 2 + d ^ 2) * R ^ 2 < (c * b + d * a) ^ 2 := by
  by_cases hlam0 : lam = 0
  · rw [hlam0, zero_mul] at hb
    exact ⟨1, 0, zero_lt_one, le_rfl, by linarith, by
      simp only [hlam0, mul_zero, zero_pow two_ne_zero, add_zero, zero_mul, one_mul]
      exact sq_pos_of_pos hb⟩
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    rcases haR.eq_or_lt with rfl | ha_lt
    · rw [sub_self, Real.sqrt_zero, mul_zero] at hb
      by_cases ha0 : a = 0
      · exact ⟨1, 0, zero_lt_one, le_rfl, by linarith, by
          rw [ha0]; simp only [zero_pow two_ne_zero, mul_zero, add_zero, one_mul]
          exact sq_pos_of_pos hb⟩
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        set d : ℝ := (a * lam ^ 2) / (2 * b) + 1
        have hd_pos : 0 < d := by positivity
        refine ⟨1, d, zero_lt_one, hd_pos.le, by nlinarith only [hb, hd_pos, ha_pos], ?_⟩
        nlinarith only [sq_pos_of_pos hb, mul_pos hb ha_pos,
          show 2 * b * d * a = a ^ 2 * lam ^ 2 + 2 * b * a by dsimp [d]; field_simp [hb.ne']]
    · set q : ℝ := Real.sqrt (R ^ 2 - a ^ 2)
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (by nlinarith only [ha_lt, ha, hR])
      have hq_sq : q ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith only [ha_lt, ha, hR])
      set c : ℝ := q / lam
      have hc_pos : 0 < c := div_pos hq_pos hlam_pos
      have hclam : c * lam = q := div_mul_cancel₀ q hlam_pos.ne'
      have hcb : q ^ 2 < c * b := by
        have h1 := mul_lt_mul_of_pos_left hb hc_pos
        rwa [show c * (lam * q) = q ^ 2 by rw [← mul_assoc, hclam, sq]] at h1
      have hR2_lt : R ^ 2 < c * b + a * a := by linarith [hq_sq]
      refine ⟨c, a, hc_pos, ha, by nlinarith only [hR2_lt, sq_nonneg R], ?_⟩
      rw [hclam, hq_sq, show R ^ 2 - a ^ 2 + a ^ 2 = R ^ 2 by ring]
      nlinarith only [hR2_lt, sq_nonneg R]

private lemma exists_unit_normal_sep_of_nonneg_inner
    {eN p v : V} (heN : ‖eN‖ = 1) (hv' : v - ⟪v, eN⟫_ℝ • eN ≠ 0)
    (hvN : 0 ≤ ⟪v, eN⟫_ℝ) {R M : ℝ} (hR : 0 ≤ R)
    (hdisj : Disjoint (closedHalfCylinder eN R M) {z : V | ∃ s : ℝ, z = p + s • v}) :
    ∃ ν : V, ‖ν‖ = 1 ∧ ⟪ν, v⟫_ℝ = 0 ∧
      ∀ y ∈ closedHalfCylinder eN R M, ⟪y - p, ν⟫_ℝ < 0 := by
  set v' : V := v - ⟪v, eN⟫_ℝ • eN
  have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'
  set u' : V := ‖v'‖⁻¹ • v'
  have hu'_norm : ‖u'‖ = 1 := norm_inv_smul_eq_one hv'_pos rfl
  have hu'_eN : ⟪u', eN⟫_ℝ = 0 := by
    dsimp [u', v']; rw [real_inner_smul_left, inner_sub_inner_smul_eq_zero heN, mul_zero]
  have heN_u' : ⟪eN, u'⟫_ℝ = 0 := (real_inner_comm u' eN).trans hu'_eN
  have hv_decomp : v = ‖v'‖ • u' + ⟪v, eN⟫_ℝ • eN := by
    dsimp [u', v']; rw [smul_smul, mul_inv_cancel₀ hv'_pos.ne', one_smul, sub_add_cancel]
  set p' : V := p - ⟪p, eN⟫_ℝ • eN
  set p'' : V := p' - ⟪p', u'⟫_ℝ • u'
  have hp''_eN : ⟪p'', eN⟫_ℝ = 0 := by
    dsimp [p'', p']
    rw [inner_sub_left, inner_sub_inner_smul_eq_zero heN, real_inner_smul_left, hu'_eN, mul_zero,
      sub_zero]
  have hp''_u' : ⟪p'', u'⟫_ℝ = 0 := inner_sub_inner_smul_eq_zero hu'_norm p'
  have hp''_v : ⟪p'', v⟫_ℝ = 0 := by
    rw [hv_decomp, inner_add_right, real_inner_smul_right, hp''_u', real_inner_smul_right,
      hp''_eN, mul_zero, mul_zero, add_zero]
  have hp''_inner : ∀ y : V,
      ⟪y, p''⟫_ℝ = ⟪(y - ⟪y, eN⟫_ℝ • eN) - ⟪y - ⟪y, eN⟫_ℝ • eN, u'⟫_ℝ • u', p''⟫_ℝ := fun y ↦ by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      (real_inner_comm p'' u').trans hp''_u', (real_inner_comm p'' eN).trans hp''_eN,
      mul_zero, mul_zero, sub_zero, sub_zero]
  set a : ℝ := ‖p''‖
  have ha_nonneg : 0 ≤ a := norm_nonneg _
  set e'' : V := if a = 0 then 0 else a⁻¹ • p''
  have he''_eN : ⟪e'', eN⟫_ℝ = 0 := by
    dsimp [e'']; split_ifs <;> simp [real_inner_smul_left, hp''_eN]
  have he''_v : ⟪e'', v⟫_ℝ = 0 := by
    dsimp [e'']; split_ifs <;> simp [real_inner_smul_left, hp''_v]
  have he''_p : ⟪p, e''⟫_ℝ = a := by
    dsimp [e'']; split_ifs with ha0
    · simp [ha0]
    · rw [real_inner_smul_right, hp''_inner p]; change a⁻¹ * ⟪p'', p''⟫_ℝ = a
      rw [real_inner_self_eq_norm_sq]; dsimp [a]; field_simp [ha0]
  have he''_y : ∀ y : V,
      ⟪y, e''⟫_ℝ ≤ ‖(y - ⟪y, eN⟫_ℝ • eN) - ⟪y - ⟪y, eN⟫_ℝ • eN, u'⟫_ℝ • u'‖ := fun y ↦ by
    dsimp [e'']; split_ifs with ha0
    · simp [norm_nonneg]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
      set y'' : V := (y - ⟪y, eN⟫_ℝ • eN) - ⟪y - ⟪y, eN⟫_ℝ • eN, u'⟫_ℝ • u'
      rw [real_inner_smul_right, hp''_inner y]
      have habs : ⟪y'', p''⟫_ℝ ≤ ‖y''‖ * a := (abs_le.mp (abs_real_inner_le_norm y'' p'')).2
      exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr ha_pos.le)).trans_eq
        (by field_simp [ha_pos.ne'])
  by_cases ha_gt : R < a
  · have ha_pos : 0 < a := hR.trans_lt ha_gt
    refine ⟨e'', ?_, he''_v, fun y hy ↦ ?_⟩
    · simp only [e'', ha_pos.ne', ↓reduceIte]; exact norm_inv_smul_eq_one ha_pos rfl
    · have hy''_le : ‖(y - ⟪y, eN⟫_ℝ • eN) - ⟪y - ⟪y, eN⟫_ℝ • eN, u'⟫_ℝ • u'‖ ≤ R :=
        (norm_sub_inner_smul_le hu'_norm _).trans hy.1
      rw [inner_sub_left, he''_p]; linarith [he''_y y]
  · push Not at ha_gt
    set lam : ℝ := ⟪v, eN⟫_ℝ / ‖v'‖
    have hlam_nonneg : 0 ≤ lam := div_nonneg hvN hv'_pos.le
    set w₀ : V := eN - lam • u'
    have hw₀_eN : ⟪w₀, eN⟫_ℝ = 1 := by
      dsimp [w₀]; rw [inner_sub_left, real_inner_self_eq_norm_sq, heN, one_pow,
        real_inner_smul_left, hu'_eN, mul_zero, sub_zero]
    have hw₀_u' : ⟪w₀, u'⟫_ℝ = -lam := by
      dsimp [w₀]; rw [inner_sub_left, heN_u', real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu'_norm, one_pow, mul_one, zero_sub]
    have hw₀_v : ⟪w₀, v⟫_ℝ = 0 := by
      rw [hv_decomp, inner_add_right, real_inner_smul_right, hw₀_u', real_inner_smul_right,
        hw₀_eN, mul_one]; dsimp [lam]; field_simp [hv'_pos.ne']; ring
    have hw₀_apply : ∀ y : V, ⟪y, w₀⟫_ℝ = ⟪y, eN⟫_ℝ - lam * ⟪y - ⟪y, eN⟫_ℝ • eN, u'⟫_ℝ := fun y ↦ by
      dsimp [w₀]; rw [inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
        heN_u', mul_zero, sub_zero]
    set b : ℝ := ⟪p, w₀⟫_ℝ - M
    have hb_gt : lam * Real.sqrt (R ^ 2 - a ^ 2) < b := by
      by_contra! hle
      set q : ℝ := Real.sqrt (R ^ 2 - a ^ 2)
      have hq_sq : q ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith only [ha_gt, ha_nonneg, hR])
      set s : ℝ := -(⟪p', u'⟫_ℝ + q) / ‖v'‖
      set z : V := p + s • v
      have hz_ax : ⟪z, eN⟫_ℝ = ⟪p, w₀⟫_ℝ - lam * q := by
        rw [hw₀_apply p]; change ⟪p + s • v, eN⟫_ℝ = ⟪p, eN⟫_ℝ - lam * ⟪p', u'⟫_ℝ - lam * q
        rw [inner_add_left, real_inner_smul_left]; dsimp [s, lam]; field_simp [hv'_pos.ne']; ring
      have hz_orth : z - ⟪z, eN⟫_ℝ • eN = p'' - q • u' := by
        have h1 : z - ⟪z, eN⟫_ℝ • eN = p' + s • v' := by
          dsimp [z, p', v']; rw [inner_add_left, real_inner_smul_left]; module
        have h2 : s • v' = -(⟪p', u'⟫_ℝ + q) • u' := by
          dsimp [s, u']; rw [smul_smul, div_eq_mul_inv]
        rw [h1, h2]; dsimp [p'']; module
      have hz_norm : ‖z - ⟪z, eN⟫_ℝ • eN‖ ≤ R := by
        have hsq : ‖z - ⟪z, eN⟫_ℝ • eN‖ ^ 2 = R ^ 2 := by
          rw [hz_orth, norm_sub_sq_real, real_inner_smul_right, hp''_u', mul_zero, mul_zero,
            sub_zero, norm_smul, Real.norm_eq_abs, hu'_norm, mul_one, sq_abs]
          change a ^ 2 + q ^ 2 = R ^ 2; linarith [hq_sq]
        nlinarith only [hsq, norm_nonneg (z - ⟪z, eN⟫_ℝ • eN), hR]
      exact Set.disjoint_left.mp hdisj ⟨hz_norm, by linarith [hz_ax]⟩ ⟨s, rfl⟩
    obtain ⟨c, d, hc_pos, hd_nonneg, hcbda_pos, hquad⟩ :=
      exists_ellipse_sep_weights ha_nonneg hR hlam_nonneg ha_gt hb_gt
    set w : V := c • w₀ + d • e''
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h1 : ⟪w, eN⟫_ℝ = 0 := by rw [hw0, inner_zero_left]
      have h2 : ⟪w, eN⟫_ℝ = c := by
        dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw₀_eN,
          he''_eN, mul_one, mul_zero, add_zero]
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, norm_inv_smul_eq_one hw_pos rfl, ?_, fun y hy ↦ ?_⟩
    · dsimp [w]; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hw₀_v, he''_v, mul_zero, mul_zero, add_zero, mul_zero]
    · rw [real_inner_smul_right]
      refine mul_neg_of_pos_of_neg (inv_pos.mpr hw_pos) ?_
      set y' : V := y - ⟪y, eN⟫_ℝ • eN
      set α : ℝ := ⟪y', u'⟫_ℝ
      set r : ℝ := ‖y' - α • u'‖
      have hpyth : α ^ 2 + r ^ 2 ≤ R ^ 2 := by
        nlinarith only [norm_sq_eq_inner_sq_add_norm_sub_inner_smul hu'_norm y',
          hy.1, norm_nonneg y', hR]
      have hstrict : -c * lam * α + d * r < c * b + d * a := by
        have h1 : (-c * lam * α + d * r) ^ 2 ≤ ((c * lam) ^ 2 + d ^ 2) * (α ^ 2 + r ^ 2) := by
          nlinarith only [sq_nonneg (c * lam * r + d * α)]
        have h2 := mul_le_mul_of_nonneg_left hpyth (show 0 ≤ (c * lam) ^ 2 + d ^ 2 by positivity)
        nlinarith only [h1, h2, hquad, hcbda_pos]
      have hinner_w : ⟪y - p, w⟫_ℝ ≤ -(c * b + d * a) + (-c * lam * α + d * r) := by
        dsimp [w]
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hw₀_apply y, he''_p]
        have hye'' : d * ⟪y, e''⟫_ℝ ≤ d * r := mul_le_mul_of_nonneg_left (he''_y y) hd_nonneg
        nlinarith only [hy.2, hc_pos, hye'', show ⟪p, w₀⟫_ℝ = M + b by dsimp [b]; ring]
      linarith

/-- Strict affine half-space separation of a closed half-cylinder from a disjoint line:
for a unit vector `eN`, a nonzero direction `v`, `0 ≤ R`, `M : ℝ`, and `p : V`, if
`closedHalfCylinder eN R M` is disjoint from the affine line `{p + s • v | s ∈ ℝ}`, then there
exists a unit normal `ν` orthogonal to `v` such that `⟪y - p, ν⟫_ℝ < 0` for all
`y ∈ closedHalfCylinder eN R M`. -/
theorem exists_unit_normal_sep_closedHalfCylinder_line
    {eN p v : V} (heN : ‖eN‖ = 1) (hv : v ≠ 0) {R M : ℝ} (hR : 0 ≤ R)
    (hdisj : Disjoint (closedHalfCylinder eN R M) {z : V | ∃ s : ℝ, z = p + s • v}) :
    ∃ ν : V, ‖ν‖ = 1 ∧ ⟪ν, v⟫_ℝ = 0 ∧
      ∀ y ∈ closedHalfCylinder eN R M, ⟪y - p, ν⟫_ℝ < 0 := by
  by_cases hv' : v - ⟪v, eN⟫_ℝ • eN = 0
  · have hv_eq : v = ⟪v, eN⟫_ℝ • eN := sub_eq_zero.mp hv'
    have hvN_ne : ⟪v, eN⟫_ℝ ≠ 0 := fun h0 ↦ hv (by rw [hv_eq, h0, zero_smul])
    set p' : V := p - ⟪p, eN⟫_ℝ • eN
    have hp'_gt : R < ‖p'‖ := by
      by_contra! hle
      set s : ℝ := (M - ⟪p, eN⟫_ℝ) / ⟪v, eN⟫_ℝ
      set z : V := p + s • v
      have hz_ax : ⟪z, eN⟫_ℝ = M := by
        dsimp [z, s]
        rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hvN_ne, add_sub_cancel]
      have hz_orth : z - ⟪z, eN⟫_ℝ • eN = p' := by
        rw [hz_ax]; dsimp [z, p']
        rw [hv_eq, smul_smul, show s * ⟪v, eN⟫_ℝ = M - ⟪p, eN⟫_ℝ from div_mul_cancel₀ _ hvN_ne]
        module
      exact Set.disjoint_left.mp hdisj ⟨hz_orth ▸ hle, hz_ax.le⟩ ⟨s, rfl⟩
    have hp'_pos : 0 < ‖p'‖ := hR.trans_lt hp'_gt
    set ν : V := ‖p'‖⁻¹ • p'
    have hν_norm : ‖ν‖ = 1 := norm_inv_smul_eq_one hp'_pos rfl
    have hν_eN : ⟪ν, eN⟫_ℝ = 0 := by
      dsimp [ν]; rw [real_inner_smul_left, inner_sub_inner_smul_eq_zero heN, mul_zero]
    have heN_ν : ⟪eN, ν⟫_ℝ = 0 := (real_inner_comm ν eN).trans hν_eN
    refine ⟨ν, hν_norm, by rw [hv_eq, real_inner_smul_right, hν_eN, mul_zero], fun y hy ↦ ?_⟩
    have hy_inner : ⟪y, ν⟫_ℝ = ⟪y - ⟪y, eN⟫_ℝ • eN, ν⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, heN_ν, mul_zero, sub_zero]
    have hp_inner : ⟪p, ν⟫_ℝ = ‖p'‖ := by
      rw [show ⟪p, ν⟫_ℝ = ⟪p', ν⟫_ℝ by
        dsimp [p']; rw [inner_sub_left, real_inner_smul_left, heN_ν, mul_zero, sub_zero]]
      dsimp [ν]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hp'_pos.ne']
    have hy_le : ⟪y, ν⟫_ℝ ≤ R := by
      rw [hy_inner]
      have h1 := (abs_le.mp (abs_real_inner_le_norm (y - ⟪y, eN⟫_ℝ • eN) ν)).2
      rw [hν_norm, mul_one] at h1; exact h1.trans hy.1
    rw [inner_sub_left]; linarith
  · by_cases hvN : 0 ≤ ⟪v, eN⟫_ℝ
    · exact exists_unit_normal_sep_of_nonneg_inner heN hv' hvN hR hdisj
    · push Not at hvN
      have hnv' : (-v) - ⟪-v, eN⟫_ℝ • eN ≠ 0 := fun h0 ↦ hv' <| neg_eq_zero.mp <| by
        rw [inner_neg_left, neg_smul, sub_neg_eq_add] at h0
        simpa [sub_eq_add_neg, add_comm] using h0
      have hline : {z : V | ∃ s : ℝ, z = p + s • (-v)} = {z : V | ∃ s : ℝ, z = p + s • v} := by
        ext z; exact ⟨fun ⟨s, hs⟩ ↦ ⟨-s, by rwa [neg_smul, ← smul_neg]⟩,
          fun ⟨s, hs⟩ ↦ ⟨-s, by rwa [neg_smul, smul_neg, neg_neg]⟩⟩
      obtain ⟨ν, hν_norm, hν_nv, hsep⟩ := exists_unit_normal_sep_of_nonneg_inner heN hnv'
        (by rw [inner_neg_left]; linarith) hR (hline.symm ▸ hdisj)
      exact ⟨ν, hν_norm, by rwa [inner_neg_right, neg_eq_zero] at hν_nv, hsep⟩

end ConeBoundAndSeparation

/-! ### Planar non-vacuity and sharpness witnesses -/

section PlanarWitnesses

/-- The closed lower half-plane $\{(x_0, x_1) \in \mathbb{R}^2 \mid x_1 \le 0\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarHalfSpace : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}

/-- Definitional set-builder unfolding of `EuclideanGeometry.planarHalfSpace`. -/
theorem planarHalfSpace_def : planarHalfSpace = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ 0} := by rfl

/-- Membership characterization of `EuclideanGeometry.planarHalfSpace`. -/
@[simp, grind =]
theorem mem_planarHalfSpace_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarHalfSpace ↔ p 1 ≤ 0 := by rfl

/-- `planarHalfSpace` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_planarHalfSpace : Convex ℝ planarHalfSpace := fun x hx y hy a b ha hb _ ↦ by
  change a * x 1 + b * y 1 ≤ 0
  nlinarith only [mem_planarHalfSpace_iff.mp hx, mem_planarHalfSpace_iff.mp hy, ha, hb]

/-- `planarHalfSpace` satisfies `HasAsympNonposOpening`. -/
theorem hasAsympNonposOpening_planarHalfSpace : HasAsympNonposOpening planarHalfSpace :=
  hasAsympNonposOpening_of_convex convex_planarHalfSpace

/-- `planarHalfSpace` lies at finite extended Hausdorff distance from its `1`-interior
`posDistInterior planarHalfSpace 1`. -/
theorem hausdorffEDist_planarHalfSpace_posDistInterior_lt_top :
    Metric.hausdorffEDist planarHalfSpace (posDistInterior planarHalfSpace 1) < ⊤ := by
  refine lt_of_le_of_lt (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal 1) ?_ ?_)
    ENNReal.ofReal_lt_top
  · intro p hp
    set q : EuclideanSpace ℝ (Fin 2) := p - EuclideanSpace.single 1 1
    refine ⟨q, mem_posDistInterior_of_ball_subset zero_lt_one fun z hz ↦ ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hz
      have hcoord : |z 1 - q 1| ≤ ‖z - q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - q) 1
      have hq1 : q 1 = p 1 - 1 := by simp [q]
      rw [mem_planarHalfSpace_iff]
      linarith [(abs_le.mp hcoord).2, mem_planarHalfSpace_iff.mp hp, hq1, hz]
    · rw [edist_dist, dist_eq_norm, show p - q = EuclideanSpace.single 1 1 by simp [q],
        PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  · exact fun q hq ↦ ⟨q, posDistInterior_subset planarHalfSpace 1 hq, by simp⟩

/-- The planar V-shaped subgraph $\{(x_0, x_1) \in \mathbb{R}^2 \mid x_1 \le |x_0|\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarVCone : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ |p 0|}

/-- Definitional set-builder unfolding of `EuclideanGeometry.planarVCone`. -/
theorem planarVCone_def : planarVCone = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ |p 0|} := by rfl

/-- Membership characterization of `EuclideanGeometry.planarVCone`. -/
@[simp, grind =]
theorem mem_planarVCone_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarVCone ↔ p 1 ≤ |p 0| := by rfl

/-- `planarVCone` lies at finite extended Hausdorff distance from its `1`-interior
`posDistInterior planarVCone 1`. -/
theorem hausdorffEDist_planarVCone_posDistInterior_lt_top :
    Metric.hausdorffEDist planarVCone (posDistInterior planarVCone 1) < ⊤ := by
  refine lt_of_le_of_lt
    (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (Real.sqrt 2)) ?_ ?_)
    ENNReal.ofReal_lt_top
  · intro p hp
    set q : EuclideanSpace ℝ (Fin 2) := p - EuclideanSpace.single 1 (Real.sqrt 2)
    refine ⟨q, mem_posDistInterior_of_ball_subset zero_lt_one fun z hz ↦ ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hz
      have hsq : (z 0 - q 0) ^ 2 + (z 1 - q 1) ^ 2 < 1 := by
        have hnorm : ‖z - q‖ ^ 2 < 1 ^ 2 := by nlinarith only [norm_nonneg (z - q), hz]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hnorm
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, one_pow] at hnorm
        rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hnorm
      have hsum : |z 0 - q 0| + |z 1 - q 1| < Real.sqrt 2 := by
        have h1 : (|z 0 - q 0| + |z 1 - q 1|) ^ 2 < (Real.sqrt 2) ^ 2 := by
          rw [Real.sq_sqrt zero_le_two]
          nlinarith only [hsq, sq_abs (z 0 - q 0), sq_abs (z 1 - q 1),
            sq_nonneg (|z 0 - q 0| - |z 1 - q 1|)]
        nlinarith only [h1, abs_nonneg (z 0 - q 0), abs_nonneg (z 1 - q 1), Real.sqrt_nonneg 2]
      have hq0 : q 0 = p 0 := by simp [q]
      have hq1 : q 1 = p 1 - Real.sqrt 2 := by simp [q]
      have hp0_le : |p 0| ≤ |z 0| + |z 0 - q 0| := by
        rw [hq0, abs_sub_comm]; simpa [add_sub_cancel] using abs_add_le (z 0) (p 0 - z 0)
      rw [mem_planarVCone_iff]
      linarith [le_abs_self (z 1 - q 1), mem_planarVCone_iff.mp hp, hq1, hp0_le, hsum]
    · rw [edist_dist, dist_eq_norm,
        show p - q = EuclideanSpace.single 1 (Real.sqrt 2) by simp [q],
        PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  · exact fun q hq ↦ ⟨q, posDistInterior_subset planarVCone 1 hq, by simp⟩

/-- The planar V-shaped cone `planarVCone` fails `HasAsympNonposOpening`: every shell at radius
`R > 0` has opening at least `1 / Real.sqrt 2 > 0`. -/
theorem not_hasAsympNonposOpening_planarVCone : ¬ HasAsympNonposOpening planarVCone := by
  rw [hasAsympNonposOpening_iff]; push Not
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine ⟨1 / (2 * Real.sqrt 2), by positivity, fun R₀ hR₀ ↦ ⟨R₀, le_rfl, ?_⟩⟩
  set x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (Real.sqrt 2 * R₀)
  set ξ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (R₀ / Real.sqrt 2) + EuclideanSpace.single 1 (R₀ / Real.sqrt 2)
  set y : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (-(R₀ / Real.sqrt 2)) + EuclideanSpace.single 1 (R₀ / Real.sqrt 2)
  have hcoord : x 0 = 0 ∧ x 1 = Real.sqrt 2 * R₀ ∧ ξ 0 = R₀ / Real.sqrt 2 ∧
      ξ 1 = R₀ / Real.sqrt 2 ∧ y 0 = -(R₀ / Real.sqrt 2) ∧ y 1 = R₀ / Real.sqrt 2 := by
    simp [x, ξ, y]
  obtain ⟨hx0, hx1, hξ0, hξ1, hy0, hy1⟩ := hcoord
  have hξ_mem : ξ ∈ planarVCone := by
    rw [mem_planarVCone_iff, hξ0, hξ1, abs_of_pos (div_pos hR₀ hs2)]
  have hy_mem : y ∈ planarVCone := by
    rw [mem_planarVCone_iff, hy0, hy1, abs_neg, abs_of_pos (div_pos hR₀ hs2)]
  have hy_ne_ξ : y ≠ ξ := fun heq ↦ by
    have h0 : y 0 = ξ 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    rw [hy0, hξ0] at h0; linarith [div_pos hR₀ hs2]
  have hnorm_xξ : ‖x - ξ‖ = R₀ := by
    have hsq : ‖x - ξ‖ ^ 2 = R₀ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hx0, hx1, hξ0, hξ1]
      field_simp [hs2.ne']; rw [h2]; ring
    nlinarith only [hsq, norm_nonneg (x - ξ), hR₀]
  have hdist_ge : ∀ q ∈ planarVCone, R₀ ≤ ‖x - q‖ := fun q hq ↦ by
    have hsq : R₀ ^ 2 ≤ ‖x - q‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hx0, hx1]
      have hsum : Real.sqrt 2 * R₀ ≤ |q 0| + (Real.sqrt 2 * R₀ - q 1) := by
        linarith [mem_planarVCone_iff.mp hq]
      have hsq2 : (Real.sqrt 2 * R₀) ^ 2 = 2 * R₀ ^ 2 := by rw [mul_pow, h2]
      have h3 : (|q 0| + (Real.sqrt 2 * R₀ - q 1)) ^ 2 ≤
          2 * (q 0 ^ 2 + (Real.sqrt 2 * R₀ - q 1) ^ 2) := by
        nlinarith only [sq_abs (q 0), sq_nonneg (|q 0| - (Real.sqrt 2 * R₀ - q 1))]
      nlinarith only [hsum, hsq2, h3, show (0 - q 0) ^ 2 = q 0 ^ 2 by ring, mul_pos hs2 hR₀]
    nlinarith only [hsq, norm_nonneg (x - q), hR₀]
  have hinf : Metric.infEDist x planarVCone = ENNReal.ofReal R₀ := le_antisymm
    ((Metric.infEDist_le_edist_of_mem hξ_mem).trans_eq (by rw [edist_dist, dist_eq_norm, hnorm_xξ]))
    (Metric.le_infEDist.mpr fun q hq ↦
      edist_dist x q ▸ dist_eq_norm x q ▸ ENNReal.ofReal_le_ofReal (hdist_ge q hq))
  have hξ_proj : ξ ∈ metricProjSet planarVCone x :=
    ⟨subset_closure hξ_mem, by rw [edist_dist, dist_eq_norm, hnorm_xξ, hinf]⟩
  have hx_not_cl : x ∉ closure planarVCone :=
    Metric.infEDist_pos_iff_notMem_closure.mp (hinf ▸ ENNReal.ofReal_pos.mpr hR₀)
  have hnorm_yξ : ‖y - ξ‖ = Real.sqrt 2 * R₀ := by
    have hsq : ‖y - ξ‖ ^ 2 = (Real.sqrt 2 * R₀) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hy0, hy1, hξ0, hξ1]
      field_simp [hs2.ne']; rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, h2]; ring
    nlinarith only [hsq, norm_nonneg (y - ξ), mul_pos hs2 hR₀]
  have hinner_val : ⟪x - ξ, y - ξ⟫_ℝ = R₀ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
    simp only [PiLp.sub_apply, conj_trivial, hx0, hx1, hξ0, hξ1, hy0, hy1]
    field_simp [hs2.ne']; rw [h2]; ring
  have hcos_val : ⟪x - ξ, y - ξ⟫_ℝ / (‖x - ξ‖ * ‖y - ξ‖) = 1 / Real.sqrt 2 := by
    rw [hinner_val, hnorm_xξ, hnorm_yξ]; field_simp [hR₀.ne', hs2.ne']
  have hlt_cos : (1 / (2 * Real.sqrt 2) : ℝ) < 1 / Real.sqrt 2 := by
    linarith [show 0 < 1 / (2 * Real.sqrt 2) by positivity,
      show 1 / Real.sqrt 2 = 2 * (1 / (2 * Real.sqrt 2)) by field_simp [hs2.ne']]
  have hle_open := hcos_val ▸ le_opening_of_mem hx_not_cl ⟨y, hy_mem, ξ, hξ_mem, hy_ne_ξ⟩
    hξ_proj ⟨hy_mem, hy_ne_ξ⟩
  exact (EReal.coe_lt_coe_iff.mpr hlt_cos).trans_le (hle_open.trans (le_iSup₂_of_le x hinf le_rfl))

/-- The closed unit disk in `EuclideanSpace ℝ (Fin 2)` satisfies `HasAsympNonposOpening`. -/
theorem hasAsympNonposOpening_unitClosedBall_euclideanSpace_fin_two :
    HasAsympNonposOpening (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  hasAsympNonposOpening_of_convex (convex_closedBall 0 1)

/-- The closed unit disk in `EuclideanSpace ℝ (Fin 2)` lies at finite extended Hausdorff distance
from its `(1 / 2)`-interior. -/
theorem hausdorffEDist_unitClosedBall_posDistInterior_lt_top :
    Metric.hausdorffEDist (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (posDistInterior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2)) < ⊤ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      posDistInterior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) :=
    mem_posDistInterior_of_ball_subset (by norm_num) ((Metric.ball_subset_ball
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans Metric.ball_subset_closedBall)
  refine lt_of_le_of_lt (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal 1)
    (fun x hx ↦ ⟨0, h0_mem,
      edist_dist x 0 ▸ ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hx)⟩)
    (fun y hy ↦ ⟨y, posDistInterior_subset _ _ hy, by simp⟩)) ENNReal.ofReal_lt_top
end PlanarWitnesses
end EuclideanGeometry
