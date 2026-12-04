module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DualTubes
public import PaperLib.Analysis.TwoEndsFurstenberg.TubeGeometry

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Three-Dimensional Kakeya Tube Geometry, Spherical Packing, and Paraboloid Coverings

This module develops finite Euclidean tubes, projective chordal direction separation, spherical
packing bounds, $L^1$ tube multiplicity bounds, dilate coverings, and paraboloid normal
bi-Lipschitz and isometric sphere-covering estimates in $\mathbb{R}^3$.

## Main declarations

* Finite Euclidean tubes and volume bounds (`Metric.finiteTube`,
  `MeasureTheory.volume_finiteTube_le`, `MeasureTheory.volume_finiteTube_ge`,
  `MeasureTheory.exists_finiteTube_dilate_cover`).
* Projective chordal distance and 3D spherical packing (`Metric.projDist`,
  `Metric.IsProjSeparated`, `MeasureTheory.exists_sphere_finite_packing_bound_three`,
  `MeasureTheory.finite_of_subset_sphere_isProjSeparated`).
* Tube multiplicity sums and $L^1$ bound (`MeasureTheory.tubeSumFinite`,
  `MeasureTheory.kakeyaSquareFun`, `MeasureTheory.lintegral_tubeSumFinite_le`).
* Paraboloid normal bi-Lipschitz estimate and isometric sphere covering
  (`MeasureTheory.paraboloidNormal_biLipschitz_ball_half`,
  `MeasureTheory.exists_finite_isometry_cover_sphere_paraboloidNormal`).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace
open PaperLib.Analysis.NonlinearKineticDecoupling

namespace Metric

/-! ### Finite Euclidean tubes -/

section FiniteTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite Euclidean tube centered at `c` in direction `v` of transverse radius `r` and
half-length `L`: $\{x \in E : |\langle x - c, v \rangle_{\mathbb{R}}| \le L \text{ and }
\lVert \mathrm{orthReject}_v(x - c) \rVert \le r\}$. -/
def finiteTube (c v : E) (r L : ℝ) : Set E :=
  {x | |⟪x - c, v⟫_ℝ| ≤ L ∧ ‖orthReject v (x - c)‖ ≤ r}

/-- Definitional unfolding of `Metric.finiteTube`. -/
lemma finiteTube_def (c v : E) (r L : ℝ) :
    finiteTube c v r L = {x | |⟪x - c, v⟫_ℝ| ≤ L ∧ ‖orthReject v (x - c)‖ ≤ r} :=
  rfl

@[simp, grind =]
lemma mem_finiteTube_iff {c v : E} {r L : ℝ} {x : E} :
    x ∈ finiteTube c v r L ↔ |⟪x - c, v⟫_ℝ| ≤ L ∧ ‖orthReject v (x - c)‖ ≤ r :=
  Iff.rfl

/-- Negating the direction vector leaves `Metric.finiteTube` unchanged. -/
@[simp]
lemma finiteTube_neg_dir (c v : E) (r L : ℝ) :
    finiteTube c (-v) r L = finiteTube c v r L := by
  ext x
  rw [mem_finiteTube_iff, mem_finiteTube_iff, inner_neg_right, abs_neg, orthReject_neg_left]

/-- Every finite tube around a unit direction with nonnegative radius lies inside the
corresponding infinite closed tube. -/
lemma finiteTube_subset_closedTube {c v : E} (hv : ‖v‖ = 1) {r L : ℝ} (hr : 0 ≤ r) :
    finiteTube c v r L ⊆ closedTube r c v := fun _ hx ↦
  (mem_closedTube_iff_norm_orthReject_le hv hr).mpr hx.2

/-- Every `Metric.finiteTube` is closed. -/
lemma isClosed_finiteTube (c v : E) (r L : ℝ) : IsClosed (finiteTube c v r L) := by
  have h1 : IsClosed {x : E | |⟪x - c, v⟫_ℝ| ≤ L} :=
    isClosed_le ((continuous_id.sub continuous_const).inner continuous_const).abs continuous_const
  have h2 : IsClosed {x : E | ‖orthReject v (x - c)‖ ≤ r} := by
    have heq : (fun x : E ↦ ‖orthReject v (x - c)‖) =
        fun x ↦ ‖(x - c) - ⟪x - c, v⟫_ℝ • v‖ := by
      ext x; rw [orthReject_apply]
    exact isClosed_le (by rw [heq]; fun_prop) continuous_const
  exact h1.inter h2

/-- Every `Metric.finiteTube` is Borel measurable. -/
lemma measurableSet_finiteTube [MeasurableSpace E] [BorelSpace E] (c v : E) (r L : ℝ) :
    MeasurableSet (finiteTube c v r L) :=
  (isClosed_finiteTube c v r L).measurableSet

/-- Every `Metric.finiteTube` is bounded in norm. -/
lemma isBounded_finiteTube (c v : E) (r L : ℝ) : Bornology.IsBounded (finiteTube c v r L) := by
  rw [Metric.isBounded_iff_subset_closedBall c]
  refine ⟨max 0 r + max 0 L * ‖v‖, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hdecomp : x - c = orthReject v (x - c) + ⟪x - c, v⟫_ℝ • v := by
    rw [orthReject_apply]; abel
  calc ‖x - c‖
      = ‖orthReject v (x - c) + ⟪x - c, v⟫_ℝ • v‖ := congrArg norm hdecomp
    _ ≤ ‖orthReject v (x - c)‖ + ‖⟪x - c, v⟫_ℝ • v‖ := norm_add_le _ _
    _ = ‖orthReject v (x - c)‖ + |⟪x - c, v⟫_ℝ| * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ max 0 r + max 0 L * ‖v‖ :=
        add_le_add (hx.2.trans (le_max_right _ _))
          (mul_le_mul_of_nonneg_right (hx.1.trans (le_max_right _ _)) (norm_nonneg v))

/-- A finite tube with unit direction lies inside the closed ball centered at `c` of radius
`√(r ^ 2 + L ^ 2)`. -/
lemma finiteTube_subset_closedBall {c v : E} (hv : ‖v‖ = 1) (r L : ℝ) :
    finiteTube c v r L ⊆ Metric.closedBall c √(r ^ 2 + L ^ 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖x - c‖ ^ 2 ≤ √(r ^ 2 + L ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), norm_sq_eq_inner_sq_add_norm_orthReject_sq hv (x - c)]
    have h1 : ⟪x - c, v⟫_ℝ ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1 2
    have h2 : ‖orthReject v (x - c)‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
    linarith
  nlinarith [norm_nonneg (x - c), Real.sqrt_nonneg (r ^ 2 + L ^ 2)]

/-- Translating a `Metric.finiteTube` by `w` shifts its center to `c + w`. -/
lemma image_add_finiteTube (c v w : E) (r L : ℝ) :
    (fun x ↦ x + w) '' finiteTube c v r L = finiteTube (c + w) v r L := by
  ext y
  simp only [Set.mem_image, mem_finiteTube_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [add_sub_add_right_eq_sub] using hx
  · intro hy
    refine ⟨y - w, ?_, sub_add_cancel y w⟩
    simpa [sub_sub, add_comm c w] using hy

/-- Translating a `Metric.finiteTube` by `-w` shifts its center to `c - w`. -/
lemma image_sub_finiteTube (c v w : E) (r L : ℝ) :
    (fun x ↦ x - w) '' finiteTube c v r L = finiteTube (c - w) v r L := by
  simpa [sub_eq_add_neg] using image_add_finiteTube c v (-w) r L

/-- Scaling a `Metric.finiteTube` by `0 < s` scales its center, radius, and half-length by `s`. -/
lemma image_smul_finiteTube (c v : E) {r L s : ℝ} (hs : 0 < s) :
    (s • ·) '' finiteTube c v r L = finiteTube (s • c) v (s * r) (s * L) := by
  ext y
  simp only [Set.mem_image, mem_finiteTube_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← smul_sub, real_inner_smul_left, abs_mul, abs_of_pos hs, orthReject_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hs.le, mul_le_mul_of_nonneg_left hx.2 hs.le⟩
  · intro hy
    refine ⟨s⁻¹ • y, ?_, smul_inv_smul₀ hs.ne' y⟩
    have hsub : s⁻¹ • y - c = s⁻¹ • (y - s • c) := by rw [smul_sub, inv_smul_smul₀ hs.ne']
    rw [hsub, real_inner_smul_left, abs_mul, abs_inv, abs_of_pos hs, orthReject_smul, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    exact ⟨(inv_mul_le_iff₀ hs).mpr hy.1, (inv_mul_le_iff₀ hs).mpr hy.2⟩

/-- Any `LinearIsometryEquiv` maps `Metric.finiteTube c v r L` onto
`Metric.finiteTube (R c) (R v) r L`. -/
lemma linearIsometryEquiv_image_finiteTube {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (R : E ≃ₗᵢ[ℝ] E') (c v : E) (r L : ℝ) :
    R '' finiteTube c v r L = finiteTube (R c) (R v) r L := by
  have horth : ∀ z : E, orthReject (R v) (R z) = R (orthReject v z) := fun z ↦ by
    rw [orthReject_apply, orthReject_apply, map_sub, map_smul, R.inner_map_map]
  ext y
  simp only [Set.mem_image, mem_finiteTube_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← map_sub, R.inner_map_map, horth, R.norm_map]
    exact hx
  · intro hy
    refine ⟨R.symm y, ?_, R.apply_symm_apply y⟩
    have hsub : R (R.symm y - c) = y - R c := by rw [map_sub, R.apply_symm_apply]
    rwa [← R.inner_map_map (R.symm y - c) v, ← R.norm_map (orthReject v (R.symm y - c)),
      ← horth, hsub]

end FiniteTube

/-! ### Projective chordal distance and separation -/

section ProjDist

variable {E : Type*} [NormedAddCommGroup E]

/-- The projective chordal distance $\min(\lVert v_1 - v_2 \rVert, \lVert v_1 + v_2 \rVert)$
between two vectors in a normed additive commutative group. -/
def projDist (v₁ v₂ : E) : ℝ := min ‖v₁ - v₂‖ ‖v₁ + v₂‖

/-- Definitional unfolding of `Metric.projDist`. -/
lemma projDist_def (v₁ v₂ : E) : projDist v₁ v₂ = min ‖v₁ - v₂‖ ‖v₁ + v₂‖ := rfl

/-- `Metric.projDist` is always nonnegative. -/
@[simp, grind .]
lemma projDist_nonneg (v₁ v₂ : E) : 0 ≤ projDist v₁ v₂ :=
  le_min (norm_nonneg _) (norm_nonneg _)

/-- `Metric.projDist` is symmetric. -/
lemma projDist_comm (v₁ v₂ : E) : projDist v₁ v₂ = projDist v₂ v₁ := by
  simp only [projDist_def, norm_sub_rev, add_comm]

/-- `Metric.projDist` is invariant under negating the left vector. -/
@[simp]
lemma projDist_neg_left (v₁ v₂ : E) : projDist (-v₁) v₂ = projDist v₁ v₂ := by
  simp only [projDist_def]
  rw [show -v₁ - v₂ = -(v₁ + v₂) by abel, show -v₁ + v₂ = -(v₁ - v₂) by abel,
    norm_neg, norm_neg, min_comm]

/-- `Metric.projDist` is invariant under negating the right vector. -/
@[simp]
lemma projDist_neg_right (v₁ v₂ : E) : projDist v₁ (-v₂) = projDist v₁ v₂ := by
  rw [projDist_comm, projDist_neg_left, projDist_comm]

/-- `Metric.projDist v v = 0`. -/
@[simp]
lemma projDist_self (v : E) : projDist v v = 0 := by simp [projDist_def]

/-- `Metric.projDist v (-v) = 0`. -/
lemma projDist_self_neg (v : E) : projDist v (-v) = 0 := by simp

/-- `Metric.projDist v₁ v₂ = 0` iff `v₁ = v₂` or `v₁ = -v₂`. -/
lemma projDist_eq_zero_iff {v₁ v₂ : E} : projDist v₁ v₂ = 0 ↔ v₁ = v₂ ∨ v₁ = -v₂ := by
  rw [projDist_def]
  simp only [min_eq_iff, norm_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [Or.inl h, Or.inr h],
    by rintro (rfl | rfl) <;> simp⟩

/-- `Metric.projDist v₁ v₂` is bounded above by `dist v₁ v₂`. -/
lemma projDist_le_dist (v₁ v₂ : E) : projDist v₁ v₂ ≤ dist v₁ v₂ := by
  rw [projDist_def, dist_eq_norm]; exact min_le_left _ _

/-- Triangle inequality for `Metric.projDist`. -/
lemma projDist_triangle (v₁ v₂ v₃ : E) :
    projDist v₁ v₃ ≤ projDist v₁ v₂ + projDist v₂ v₃ := by
  simp only [projDist_def]
  rcases min_choice ‖v₁ - v₂‖ ‖v₁ + v₂‖ with h₁ | h₁ <;>
    rcases min_choice ‖v₂ - v₃‖ ‖v₂ + v₃‖ with h₂ | h₂ <;> rw [h₁, h₂]
  · refine (min_le_left _ _).trans ?_
    rw [show v₁ - v₃ = (v₁ - v₂) + (v₂ - v₃) by abel]; exact norm_add_le _ _
  · refine (min_le_right _ _).trans ?_
    rw [show v₁ + v₃ = (v₁ - v₂) + (v₂ + v₃) by abel]; exact norm_add_le _ _
  · refine (min_le_right _ _).trans ?_
    rw [show v₁ + v₃ = (v₁ + v₂) - (v₂ - v₃) by abel]; exact norm_sub_le _ _
  · refine (min_le_left _ _).trans ?_
    rw [show v₁ - v₃ = (v₁ + v₂) - (v₂ + v₃) by abel]; exact norm_sub_le _ _

/-- A set `S` is `δ`-projectively separated when distinct points satisfy `δ ≤ projDist u w`. -/
def IsProjSeparated (δ : ℝ) (S : Set E) : Prop :=
  S.Pairwise fun u w ↦ δ ≤ projDist u w

/-- Definitional unfolding of `Metric.IsProjSeparated`. -/
lemma isProjSeparated_def (δ : ℝ) (S : Set E) :
    IsProjSeparated δ S ↔ S.Pairwise fun u w ↦ δ ≤ projDist u w :=
  Iff.rfl

@[simp, grind =]
lemma isProjSeparated_iff {δ : ℝ} {S : Set E} :
    IsProjSeparated δ S ↔ S.Pairwise fun u w ↦ δ ≤ projDist u w :=
  Iff.rfl

/-- Decreasing the separation threshold preserves `Metric.IsProjSeparated`. -/
lemma IsProjSeparated.mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {S : Set E} (hS : IsProjSeparated δ₂ S) :
    IsProjSeparated δ₁ S :=
  fun _ hx _ hy hne ↦ hδ.trans (hS hx hy hne)

/-- Subsets inherit `Metric.IsProjSeparated`. -/
lemma IsProjSeparated.subset {δ : ℝ} {S T : Set E} (hTS : T ⊆ S) (hS : IsProjSeparated δ S) :
    IsProjSeparated δ T :=
  Set.Pairwise.mono hTS hS

/-- A `δ`-projectively separated set is `δ`-separated in the ambient norm metric. -/
lemma IsProjSeparated.pairwise_dist_le {δ : ℝ} {S : Set E} (hS : IsProjSeparated δ S) :
    S.Pairwise fun u w ↦ δ ≤ dist u w :=
  fun u hu w hw hne ↦ (hS hu hw hne).trans (projDist_le_dist u w)

/-- For `δ > 0`, pairwise `δ`-`projDist`-separation of an indexed family `v : ι → E` is
equivalent to injectivity of `v` together with `Metric.IsProjSeparated δ (Set.range v)`. -/
lemma pairwise_projDist_iff_injective_isProjSeparated {ι : Type*} {δ : ℝ} (hδ : 0 < δ)
    (v : ι → E) :
    Pairwise (fun i j ↦ δ ≤ projDist (v i) (v j)) ↔
      Function.Injective v ∧ IsProjSeparated δ (Set.range v) := by
  constructor
  · intro hpair
    have hinj : Function.Injective v := fun i j hij ↦ by
      by_contra hne
      have hle := (hpair hne).trans (projDist_le_dist (v i) (v j))
      rw [hij, dist_self] at hle; linarith
    refine ⟨hinj, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hpair fun hij ↦ hne (congrArg v hij)
  · rintro ⟨hinj, hsep⟩ i j hij
    exact hsep (Set.mem_range_self i) (Set.mem_range_self j) (hinj.ne hij)

end ProjDist

section ProjDistInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Comparison between `Metric.dirSine` and `Metric.projDist` on unit vectors:
`dirSine v₁ v₂ ≤ projDist v₁ v₂`. -/
theorem dirSine_le_projDist {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    dirSine v₁ v₂ ≤ projDist v₁ v₂ :=
  dirSine_le_min_norm_sub_norm_add hv₁ hv₂

/-- Comparison between `Metric.projDist` and `Metric.dirSine` on unit vectors:
`projDist v₁ v₂ ≤ √2 * dirSine v₁ v₂`. -/
theorem projDist_le_sqrt_two_mul_dirSine {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    projDist v₁ v₂ ≤ √2 * dirSine v₁ v₂ :=
  min_norm_sub_norm_add_le_sqrt_two_mul_dirSine hv₁ hv₂

/-- Any two unit vectors satisfy `Metric.projDist v₁ v₂ ≤ √2`. -/
theorem projDist_le_sqrt_two_of_norm_eq_one {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    projDist v₁ v₂ ≤ √2 :=
  (projDist_le_sqrt_two_mul_dirSine hv₁ hv₂).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg 2) (dirSine_le_one v₁ v₂))

end ProjDistInner

end Metric

namespace MeasureTheory

/-! ### Three-dimensional finite-tube volume bounds and dilate coverings -/

section VolumeAndDilates

private noncomputable def unitVectorReflection (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Submodule.reflection (ℝ ∙ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - v))ᗮ

private lemma unitVectorReflection_apply_e2 (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    unitVectorReflection v (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = v := by
  have he₂ : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 2
  exact Submodule.reflection_sub (he₂.trans hv.symm)

private lemma mem_finiteTube_e2_iff {r L : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ Metric.finiteTube (0 : EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) r L ↔
      |x 2| ≤ L ∧ (x 0) ^ 2 + (x 1) ^ 2 ≤ r ^ 2 ∧ 0 ≤ r := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he₂ : ‖e₂‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 2
  have hinn : ⟪x - 0, e₂⟫_ℝ = x 2 := by
    rw [sub_zero]; simp [e₂, EuclideanSpace.inner_single_right]
  have hrej_sq : ‖Metric.orthReject e₂ (x - 0)‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    have hpyth := Metric.norm_sq_eq_inner_sq_add_norm_orthReject_sq he₂ x
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hpyth
    have hinn₀ : ⟪x, e₂⟫_ℝ = x 2 := by simpa only [sub_zero] using hinn
    simp only [Real.norm_eq_abs, sq_abs] at hpyth
    rw [hinn₀] at hpyth
    rw [sub_zero]
    linarith
  rw [Metric.mem_finiteTube_iff, hinn]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hr
    have hsq : ‖Metric.orthReject e₂ (x - 0)‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr 2
    exact ⟨hrej_sq ▸ hsq, (norm_nonneg _).trans hr⟩
  · rintro ⟨hsq, hr0⟩
    have hsq' : ‖Metric.orthReject e₂ (x - 0)‖ ^ 2 ≤ r ^ 2 := hrej_sq.symm ▸ hsq
    nlinarith [norm_nonneg (Metric.orthReject e₂ (x - 0))]

private lemma volume_finiteTube_eq_e2 (c v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) (r L : ℝ) :
    volume (Metric.finiteTube c v r L) =
      volume (Metric.finiteTube (0 : EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) r L) := by
  let R := unitVectorReflection v
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have himg_add : (fun x ↦ x + c) '' Metric.finiteTube 0 v r L = Metric.finiteTube c v r L := by
    simpa only [zero_add] using Metric.image_add_finiteTube 0 v c r L
  have himg_R : R '' Metric.finiteTube 0 e₂ r L = Metric.finiteTube 0 v r L := by
    rw [Metric.linearIsometryEquiv_image_finiteTube, map_zero, unitVectorReflection_apply_e2 v hv]
  have hpre_add : Metric.finiteTube c v r L = (fun x ↦ x - c) ⁻¹' Metric.finiteTube 0 v r L := by
    rw [← himg_add]; ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨x - c, hx, sub_add_cancel x c⟩⟩
  have hpre_R : Metric.finiteTube 0 v r L = R.symm ⁻¹' Metric.finiteTube 0 e₂ r L := by
    rw [← himg_R]; ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨R.symm x, hx, R.apply_symm_apply x⟩⟩
  have hmp_sub : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - c) volume volume :=
    measurePreserving_sub_right volume c
  have hmp_R : MeasurePreserving R.symm volume volume := R.symm.measurePreserving
  have hm0 : MeasurableSet (Metric.finiteTube 0 v r L) := Metric.measurableSet_finiteTube 0 v r L
  have hme2 : MeasurableSet (Metric.finiteTube 0 e₂ r L) := Metric.measurableSet_finiteTube 0 e₂ r L
  rw [hpre_add, hmp_sub.measure_preimage hm0.nullMeasurableSet, hpre_R,
    hmp_R.measure_preimage hme2.nullMeasurableSet]

private lemma volume_coordBox_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume ((@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
        (Set.pi Set.univ fun i : Fin 3 ↦ if i = 2 then Set.Icc (-b) b else Set.Icc (-a) a)) =
      ENNReal.ofReal ((2 * a) ^ 2 * (2 * b)) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have hpi : MeasurableSet
      (Set.pi Set.univ fun i : Fin 3 ↦ if i = 2 then Set.Icc (-b) b else Set.Icc (-a) a) :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Icc
  rw [hmp.measure_preimage hpi.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Fin.reduceEq, ↓reduceIte, Real.volume_Icc, sub_neg_eq_add]
  rw [← two_mul a, ← two_mul b, ← sq, ← ENNReal.ofReal_pow (by positivity),
    mul_comm (ENNReal.ofReal ((2 * a) ^ 2)), ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * b),
    mul_comm (2 * b)]

/-- **Upper volume bound for 3D finite tubes:** for a unit vector `v` and `r, L ≥ 0`,
`volume (Metric.finiteTube c v r L) ≤ ENNReal.ofReal ((2 * r) ^ 2 * (2 * L))`. -/
theorem volume_finiteTube_le {c v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) {r L : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L) :
    volume (Metric.finiteTube c v r L) ≤ ENNReal.ofReal ((2 * r) ^ 2 * (2 * L)) := by
  rw [volume_finiteTube_eq_e2 c v hv r L]
  let box : Set (EuclideanSpace ℝ (Fin 3)) :=
    (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      (Set.pi Set.univ fun i : Fin 3 ↦ if i = 2 then Set.Icc (-L) L else Set.Icc (-r) r)
  have hsub : Metric.finiteTube (0 : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) r L ⊆ box := by
    intro x hx
    rw [mem_finiteTube_e2_iff] at hx
    intro i _
    fin_cases i
    · change x 0 ∈ Set.Icc (-r) r
      rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
      linarith [sq_nonneg (x 1)]
    · change x 1 ∈ Set.Icc (-r) r
      rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
      linarith [sq_nonneg (x 0)]
    · change x 2 ∈ Set.Icc (-L) L
      exact Set.mem_Icc.mpr (abs_le.mp hx.1)
  exact (measure_mono hsub).trans_eq (volume_coordBox_three hr hL)

/-- **Lower volume bound for 3D finite tubes:** for a unit vector `v` and `r, L ≥ 0`,
`ENNReal.ofReal ((√2 * r) ^ 2 * (2 * L)) ≤ volume (Metric.finiteTube c v r L)`. -/
theorem volume_finiteTube_ge {c v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) {r L : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L) :
    ENNReal.ofReal ((√2 * r) ^ 2 * (2 * L)) ≤ volume (Metric.finiteTube c v r L) := by
  rw [volume_finiteTube_eq_e2 c v hv r L]
  let a : ℝ := r / √2
  have ha : 0 ≤ a := div_nonneg hr (Real.sqrt_nonneg 2)
  let box : Set (EuclideanSpace ℝ (Fin 3)) :=
    (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      (Set.pi Set.univ fun i : Fin 3 ↦ if i = 2 then Set.Icc (-L) L else Set.Icc (-a) a)
  have hsub : box ⊆ Metric.finiteTube (0 : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) r L := by
    intro x hx
    have hx0 : |x 0| ≤ a := abs_le.mpr (by simpa [box] using hx 0 (Set.mem_univ 0))
    have hx1 : |x 1| ≤ a := abs_le.mpr (by simpa [box] using hx 1 (Set.mem_univ 1))
    have hx2 : |x 2| ≤ L := abs_le.mpr (by simpa [box] using hx 2 (Set.mem_univ 2))
    rw [mem_finiteTube_e2_iff]
    refine ⟨hx2, ?_, hr⟩
    have ha_sq : a ^ 2 = r ^ 2 / 2 := by dsimp only [a]; rw [div_pow, Real.sq_sqrt zero_le_two]
    have h0sq : (x 0) ^ 2 ≤ r ^ 2 / 2 := by
      rw [← ha_sq, ← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
    have h1sq : (x 1) ^ 2 ≤ r ^ 2 / 2 := by
      rw [← ha_sq, ← sq_abs (x 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
    linarith
  have h2a : 2 * a = √2 * r := by
    dsimp only [a]
    have hsqrt_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hmul : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp; nlinarith
  calc ENNReal.ofReal ((√2 * r) ^ 2 * (2 * L))
      = ENNReal.ofReal ((2 * a) ^ 2 * (2 * L)) := by rw [h2a]
    _ = volume box := (volume_coordBox_three ha hL).symm
    _ ≤ volume (Metric.finiteTube (0 : EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) r L) := measure_mono hsub

private lemma abs_sub_grid_center_le {t : ℝ} {n : ℕ} (hn : 0 < n) (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1) :
    let k : ℕ := min (n - 1) (Nat.floor ((t + 1) * (n : ℝ) / 2))
    k < n ∧ |t - (-1 + ((k : ℝ) + 1 / 2) * (2 / (n : ℝ)))| ≤ 1 / (n : ℝ) := by
  intro k
  have hk_lt : k < n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn zero_lt_one)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hk_lt, ?_⟩
  rcases eq_or_lt_of_le ht_hi with rfl | ht_lt
  · have hfl : Nat.floor (((1 : ℝ) + 1) * (n : ℝ) / 2) = n := by
      rw [show ((1 : ℝ) + 1) * (n : ℝ) / 2 = (n : ℝ) by ring, Nat.floor_natCast]
    have hk_eq : k = n - 1 := by dsimp only [k]; rw [hfl]; exact min_eq_left (Nat.sub_le n 1)
    rw [hk_eq, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
    have heq : (1 : ℝ) - (-1 + (((n : ℝ) - 1) + 1 / 2) * (2 / (n : ℝ))) = 1 / (n : ℝ) := by
      field_simp; ring
    rw [heq, abs_of_pos (one_div_pos.mpr hn_pos)]
  · have hnn : 0 ≤ (t + 1) * (n : ℝ) / 2 := by nlinarith
    have hfl_lt : Nat.floor ((t + 1) * (n : ℝ) / 2) < n :=
      (Nat.floor_lt hnn).mpr (by nlinarith)
    have hk_eq : k = Nat.floor ((t + 1) * (n : ℝ) / 2) :=
      min_eq_right (Nat.le_sub_one_of_lt hfl_lt)
    rw [hk_eq]
    set m : ℝ := (Nat.floor ((t + 1) * (n : ℝ) / 2) : ℝ)
    have hfl_le : m ≤ (t + 1) * (n : ℝ) / 2 := Nat.floor_le hnn
    have hlt_fl : (t + 1) * (n : ℝ) / 2 < m + 1 := Nat.lt_floor_add_one _
    have hm_lo : m * (2 / (n : ℝ)) ≤ t + 1 := by
      calc m * (2 / (n : ℝ)) ≤ ((t + 1) * (n : ℝ) / 2) * (2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hfl_le (by positivity)
        _ = t + 1 := by field_simp
    have hm_hi : t + 1 < (m + 1) * (2 / (n : ℝ)) := by
      calc t + 1 = ((t + 1) * (n : ℝ) / 2) * (2 / (n : ℝ)) := by field_simp
        _ < (m + 1) * (2 / (n : ℝ)) := mul_lt_mul_of_pos_right hlt_fl (by positivity)
    rw [abs_le]
    have h1 : t - (-1 + (m + 1 / 2) * (2 / (n : ℝ))) =
        (t + 1 - m * (2 / (n : ℝ))) - 1 / (n : ℝ) := by field_simp; ring
    have h2 : t - (-1 + (m + 1 / 2) * (2 / (n : ℝ))) =
        (t + 1 - (m + 1) * (2 / (n : ℝ))) + 1 / (n : ℝ) := by field_simp; ring
    exact ⟨by linarith, by linarith⟩

/-- **Dilate covering of 3D finite tubes:** for a unit direction `v`, positive `r, L`, and `m : ℕ`,
`Metric.finiteTube c v (2 ^ m * r) (2 ^ m * L)` is covered by at most `40 * 8 ^ m` translates of
`Metric.finiteTube 0 v r L`. -/
theorem exists_finiteTube_dilate_cover {c v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (m : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 3)),
      S.card ≤ 40 * 8 ^ m ∧
      Metric.finiteTube c v (2 ^ m * r) (2 ^ m * L) ⊆
        ⋃ p ∈ S, (fun x ↦ x + p) '' Metric.finiteTube 0 v r L := by
  classical
  let R := unitVectorReflection v
  let b₀ : EuclideanSpace ℝ (Fin 3) := R (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  let b₁ : EuclideanSpace ℝ (Fin 3) := R (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hRe₂ : R e₂ = v := unitVectorReflection_apply_e2 v hv
  let I := Fin (2 ^ (m + 1)) × Fin (2 ^ (m + 1)) × Fin (2 ^ m)
  let offset : I → EuclideanSpace ℝ (Fin 3) := fun ⟨k₀, k₁, k₂⟩ ↦
    c + ((-((2 ^ m : ℕ) : ℝ) + (k₀ : ℝ) + 1 / 2) * r) • b₀ +
        ((-((2 ^ m : ℕ) : ℝ) + (k₁ : ℝ) + 1 / 2) * r) • b₁ +
        ((-((2 ^ m : ℕ) : ℝ) + 2 * (k₂ : ℝ) + 1) * L) • v
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image offset
  refine ⟨S, ?_, fun x hx ↦ ?_⟩
  · calc S.card
        ≤ Fintype.card I := Finset.card_image_le.trans_eq (by simp)
      _ = 2 ^ (m + 1) * (2 ^ (m + 1) * 2 ^ m) := by simp [I]
      _ = 4 * 8 ^ m := by
          calc 2 ^ (m + 1) * (2 ^ (m + 1) * 2 ^ m)
              = 4 * (2 ^ m) ^ 3 := by ring
            _ = 4 * 8 ^ m := by rw [← pow_mul, mul_comm m 3, pow_mul]; norm_num
      _ ≤ 40 * 8 ^ m := Nat.mul_le_mul_right _ (by omega)
  · let y : EuclideanSpace ℝ (Fin 3) := R.symm (x - c)
    have hxy : x - c = R y := (R.apply_symm_apply (x - c)).symm
    have hR_img : Metric.finiteTube 0 v (2 ^ m * r) (2 ^ m * L) =
        R '' Metric.finiteTube 0 e₂ (2 ^ m * r) (2 ^ m * L) := by
      rw [Metric.linearIsometryEquiv_image_finiteTube, map_zero, hRe₂]
    have hy_tube : y ∈ Metric.finiteTube 0 e₂ (2 ^ m * r) (2 ^ m * L) := by
      have hxc : x - c ∈ Metric.finiteTube 0 v (2 ^ m * r) (2 ^ m * L) := by
        simpa [Metric.mem_finiteTube_iff] using hx
      rw [hR_img] at hxc
      rcases hxc with ⟨y', hy', hy'eq⟩
      exact (R.injective (hy'eq.trans hxy)) ▸ hy'
    rw [mem_finiteTube_e2_iff] at hy_tube
    have h2m_pos : 0 < 2 ^ m := pow_pos (by norm_num) m
    have h2m1_pos : 0 < 2 ^ (m + 1) := pow_pos (by norm_num) (m + 1)
    have hpow2 : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
    have hy01_bnd : ∀ t : ℝ, t ^ 2 ≤ (2 ^ m * r) ^ 2 →
        -(1 : ℝ) ≤ t / (2 ^ m * r) ∧ t / (2 ^ m * r) ≤ 1 := fun t hsq ↦ by
      have habs : |t| ≤ 2 ^ m * r := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]; exact hsq
      rw [← abs_le, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ m * r)]
      exact (div_le_one (by positivity)).mpr habs
    have hy0_bnd := hy01_bnd (y 0) (by linarith [hy_tube.2.1, sq_nonneg (y 1)])
    have hy1_bnd := hy01_bnd (y 1) (by linarith [hy_tube.2.1, sq_nonneg (y 0)])
    have hy2_bnd : -(1 : ℝ) ≤ y 2 / (2 ^ m * L) ∧ y 2 / (2 ^ m * L) ≤ 1 := by
      rw [← abs_le, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ m * L)]
      exact (div_le_one (by positivity)).mpr hy_tube.1
    have hg0 := abs_sub_grid_center_le h2m1_pos hy0_bnd.1 hy0_bnd.2
    have hg1 := abs_sub_grid_center_le h2m1_pos hy1_bnd.1 hy1_bnd.2
    have hg2 := abs_sub_grid_center_le h2m_pos hy2_bnd.1 hy2_bnd.2
    dsimp only at hg0 hg1 hg2
    let k₀ : Fin (2 ^ (m + 1)) := ⟨_, hg0.1⟩
    let k₁ : Fin (2 ^ (m + 1)) := ⟨_, hg1.1⟩
    let k₂ : Fin (2 ^ m) := ⟨_, hg2.1⟩
    let p : EuclideanSpace ℝ (Fin 3) := offset ⟨k₀, k₁, k₂⟩
    refine Set.mem_biUnion (Finset.mem_image.mpr ⟨⟨k₀, k₁, k₂⟩, Finset.mem_univ _, rfl⟩) ?_
    refine ⟨x - p, ?_, sub_add_cancel x p⟩
    have hy_decomp : y = y 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        y 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + y 2 • e₂ := by
      ext i; fin_cases i <;> simp [e₂]
    have hRy : x - c = y 0 • b₀ + y 1 • b₁ + y 2 • v := by
      conv_lhs => rw [hxy, hy_decomp]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hRe₂]
    have hxp : x - p = (y 0 - (-((2 ^ m : ℕ) : ℝ) + (k₀ : ℝ) + 1 / 2) * r) • b₀ +
        (y 1 - (-((2 ^ m : ℕ) : ℝ) + (k₁ : ℝ) + 1 / 2) * r) • b₁ +
        (y 2 - (-((2 ^ m : ℕ) : ℝ) + 2 * (k₂ : ℝ) + 1) * L) • v := by
      have hx_eq : x = c + (y 0 • b₀ + y 1 • b₁ + y 2 • v) := eq_add_of_sub_eq' hRy
      calc x - p
          = (c + (y 0 • b₀ + y 1 • b₁ + y 2 • v)) - offset ⟨k₀, k₁, k₂⟩ := by rw [hx_eq]
        _ = _ := by dsimp only [offset]; simp only [sub_smul]; abel
    let z : EuclideanSpace ℝ (Fin 3) := R.symm (x - p)
    have hRz : R z = x - p := R.apply_symm_apply (x - p)
    have hz_eq : z =
        (y 0 - (-((2 ^ m : ℕ) : ℝ) + (k₀ : ℝ) + 1 / 2) * r) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (y 1 - (-((2 ^ m : ℕ) : ℝ) + (k₁ : ℝ) + 1 / 2) * r) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (y 2 - (-((2 ^ m : ℕ) : ℝ) + 2 * (k₂ : ℝ) + 1) * L) • e₂ := by
      dsimp only [z]
      rw [hxp, map_add, map_add, map_smul, map_smul, map_smul]
      have hb0 : R.symm b₀ = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := R.symm_apply_apply _
      have hb1 : R.symm b₁ = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := R.symm_apply_apply _
      have hv2 : R.symm v = e₂ := by rw [← hRe₂]; exact R.symm_apply_apply _
      rw [hb0, hb1, hv2]
    have hz_half : ∀ (yi zi : ℝ) (ki : ℕ),
        zi = yi - (-((2 ^ m : ℕ) : ℝ) + (ki : ℝ) + 1 / 2) * r →
        |yi / (2 ^ m * r) - (-1 + ((ki : ℝ) + 1 / 2) * (2 / ((2 ^ (m + 1) : ℕ) : ℝ)))| ≤
          1 / ((2 ^ (m + 1) : ℕ) : ℝ) →
        |zi| ≤ r / 2 := fun yi zi ki hzi hgi ↦ by
      have hscale : (2 ^ m * r) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) = r / 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]; field_simp
      have hdiff : zi = (2 ^ m * r) *
          (yi / (2 ^ m * r) - (-1 + ((ki : ℝ) + 1 / 2) * (2 / ((2 ^ (m + 1) : ℕ) : ℝ)))) := by
        rw [hzi]; push_cast; rw [pow_succ]; field_simp; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ m * r)]
      exact (mul_le_mul_of_nonneg_left hgi (by positivity)).trans_eq hscale
    have hz0_abs : |z 0| ≤ r / 2 := hz_half (y 0) (z 0) k₀ (by simp [hz_eq, e₂]) hg0.2
    have hz1_abs : |z 1| ≤ r / 2 := hz_half (y 1) (z 1) k₁ (by simp [hz_eq, e₂]) hg1.2
    have hz2_abs : |z 2| ≤ L := by
      have hscale : (2 ^ m * L) * (1 / ((2 ^ m : ℕ) : ℝ)) = L := by rw [hpow2]; field_simp
      have hdiff : z 2 = (2 ^ m * L) *
          (y 2 / (2 ^ m * L) - (-1 + ((k₂ : ℝ) + 1 / 2) * (2 / ((2 ^ m : ℕ) : ℝ)))) := by
        have hz2 : z 2 = y 2 - (-((2 ^ m : ℕ) : ℝ) + 2 * (k₂ : ℝ) + 1) * L := by
          simp [hz_eq, e₂]
        rw [hz2]; push_cast; field_simp; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ m * L)]
      exact (mul_le_mul_of_nonneg_left hg2.2 (by positivity)).trans_eq hscale
    have hz_mem : z ∈ Metric.finiteTube 0 e₂ r L := by
      rw [mem_finiteTube_e2_iff]
      refine ⟨hz2_abs, ?_, hr.le⟩
      have h0sq : (z 0) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs (z 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hz0_abs 2
      have h1sq : (z 1) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs (z 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hz1_abs 2
      nlinarith
    have himg0 : R '' Metric.finiteTube 0 e₂ r L = Metric.finiteTube 0 v r L := by
      rw [Metric.linearIsometryEquiv_image_finiteTube, map_zero, hRe₂]
    rw [← himg0]
    exact ⟨z, hz_mem, hRz⟩

end VolumeAndDilates

/-! ### Three-dimensional spherical projective packing and tube multiplicity $L^1$ bounds -/

section SphericalPackingAndTubeSums

private lemma exists_grid_cap_cover_sphere_three (n : ℕ) (hn : 4 ≤ n) :
    ∃ u : (Fin 3 → Fin n) → EuclideanSpace ℝ (Fin 3),
      (∀ k, ‖u k‖ = 1) ∧
      ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ k, ‖v - u k‖ ≤ 2 * √3 / (n : ℝ) := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  let g : (Fin 3 → Fin n) → EuclideanSpace ℝ (Fin 3) := fun k ↦
    WithLp.toLp 2 fun i ↦ -1 + ((k i : ℝ) + 1 / 2) * (2 / (n : ℝ))
  let u : (Fin 3 → Fin n) → EuclideanSpace ℝ (Fin 3) := fun k ↦
    if g k = 0 then EuclideanSpace.single 0 1 else ‖g k‖⁻¹ • g k
  refine ⟨u, fun k ↦ ?_, fun v hv ↦ ?_⟩
  · dsimp only [u]
    split_ifs with h0
    · exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr h0),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  · rw [Metric.mem_sphere, dist_zero_right] at hv
    have hcoord : ∀ i : Fin 3, -1 ≤ v i ∧ v i ≤ 1 := fun i ↦
      abs_le.mp (by simpa [Real.norm_eq_abs, hv] using PiLp.norm_apply_le v i)
    have hstep : ∀ i : Fin 3,
        let m := min (n - 1) (Nat.floor ((v i + 1) * (n : ℝ) / 2))
        m < n ∧ |v i - (-1 + ((m : ℝ) + 1 / 2) * (2 / (n : ℝ)))| ≤ 1 / (n : ℝ) :=
      fun i ↦ abs_sub_grid_center_le hn_pos_nat (hcoord i).1 (hcoord i).2
    let k : Fin 3 → Fin n := fun i ↦ ⟨_, (hstep i).1⟩
    have hvg : ‖v - g k‖ ≤ √3 / (n : ℝ) := by
      have hsq : ‖v - g k‖ ^ 2 ≤ (√3 / (n : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (by norm_num)]
        calc ∑ i : Fin 3, ‖(v - g k) i‖ ^ 2
            ≤ ∑ _i : Fin 3, (1 / (n : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simp only [g, k, PiLp.sub_apply, Real.norm_eq_abs]
              rw [sq_abs, ← sq_abs (v i - _)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hstep i).2 2
          _ = 3 / (n : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      nlinarith [norm_nonneg (v - g k), div_nonneg (Real.sqrt_nonneg 3) hn_pos.le]
    have hlt_one : ‖v - g k‖ < 1 := by
      have h3 : √3 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc ‖v - g k‖ ≤ √3 / (n : ℝ) := hvg
        _ < 2 / (n : ℝ) := div_lt_div_of_pos_right h3 hn_pos
        _ < 1 := (div_lt_one hn_pos).mpr (by linarith)
    have hgk_ne : g k ≠ 0 := fun h0 ↦ by
      rw [h0, sub_zero, hv] at hlt_one; exact lt_irrefl (1 : ℝ) hlt_one
    have huk : u k = ‖g k‖⁻¹ • g k := by dsimp only [u]; simp [hgk_ne]
    have hnorm_uk : ‖u k‖ = 1 := by
      rw [huk, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hgk_ne),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgk_ne)]
    have hgu : ‖g k - u k‖ ≤ ‖v - g k‖ := by
      have hdiff : g k - u k = (‖g k‖ - 1) • u k := by
        rw [huk, sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgk_ne),
          one_smul]
      rw [hdiff, norm_smul, hnorm_uk, mul_one, Real.norm_eq_abs, ← hv, abs_sub_comm]
      exact abs_norm_sub_norm_le v (g k)
    refine ⟨k, ?_⟩
    calc ‖v - u k‖
        = ‖(v - g k) + (g k - u k)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - g k‖ + ‖g k - u k‖ := norm_add_le _ _
      _ ≤ ‖v - g k‖ + ‖v - g k‖ := add_le_add le_rfl hgu
      _ ≤ √3 / (n : ℝ) + √3 / (n : ℝ) := add_le_add hvg hvg
      _ = 2 * √3 / (n : ℝ) := by ring

/-- **Three-dimensional spherical projective packing bound:** there exists `C₀ > 0` such that
for all `δ ∈ (0, 1]` and every finite `δ`-`projDist`-separated subset `S` of `Metric.sphere 0 1`
in `EuclideanSpace ℝ (Fin 3)`, `S.card ≤ C₀ * δ ^ (-2 : ℝ)`. -/
theorem exists_sphere_finite_packing_bound_three :
    ∃ C₀ > (0 : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Metric.IsProjSeparated δ (S : Set (EuclideanSpace ℝ (Fin 3))) →
        (S.card : ℝ) ≤ C₀ * δ ^ (-2 : ℝ) := by
  classical
  obtain ⟨u, hu_norm, hu_cov⟩ := exists_grid_cap_cover_sphere_three 8 (by norm_num)
  have hrad : 2 * √3 / (8 : ℝ) ≤ 1 / 2 := by
    have h3 : √3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  let C₀ : ℝ := 512 * (1 + √2) ^ 2
  refine ⟨C₀, by positivity, fun δ ⟨hδ0, hδ1⟩ S hS hsep ↦ ?_⟩
  let S_cap : (Fin 3 → Fin 8) → Finset (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ S.filter (· ∈ Metric.closedBall (u k) (1 / 2))
  have hcov : S ⊆ Finset.univ.biUnion S_cap := fun v hv ↦ by
    obtain ⟨k, hk⟩ := hu_cov v (hS hv)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr
      ⟨hv, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hk.trans hrad)⟩⟩
  have hcard_sum : (S.card : ℝ) ≤ ∑ k : Fin 3 → Fin 8, ((S_cap k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcap_bound : ∀ k : Fin 3 → Fin 8, ((S_cap k).card : ℝ) ≤ (1 + √2) ^ 2 * δ ^ (-2 : ℝ) := by
    intro k
    have hsub : (S_cap k : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ Metric.closedBall (u k) (1 / 2) := by
      intro v hv
      simp only [S_cap, Finset.coe_filter, Set.mem_ofPred_eq] at hv
      exact ⟨hS hv.1, hv.2⟩
    have hsep_k : (S_cap k : Set (EuclideanSpace ℝ (Fin 3))).Pairwise fun x y ↦ δ ≤ dist x y :=
      (hsep.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))).pairwise_dist_le
    have hpack := Metric.card_le_of_pairwise_le_dist_sphere_inter_closedBall (hu_norm k)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hδ0 hsub hsep_k
    rw [finrank_euclideanSpace_fin] at hpack
    have harg : 1 + 2 * √2 * (1 / 2 : ℝ) / δ ≤ (1 + √2) / δ := by
      have h1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
      have h2 : 2 * √2 * (1 / 2 : ℝ) / δ = √2 / δ := by ring
      rw [h2, add_div]; linarith
    have hpow := pow_le_pow_left₀ (by positivity) harg 2
    have hpow_eq : ((1 + √2) / δ) ^ 2 = (1 + √2) ^ 2 * δ ^ (-2 : ℝ) := by
      rw [div_pow, Real.rpow_neg hδ0.le, Real.rpow_two, div_eq_mul_inv]
    exact hpack.trans (hpow.trans_eq hpow_eq)
  calc (S.card : ℝ)
      ≤ ∑ k : Fin 3 → Fin 8, ((S_cap k).card : ℝ) := hcard_sum
    _ ≤ ∑ _k : Fin 3 → Fin 8, (1 + √2) ^ 2 * δ ^ (-2 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hcap_bound k
    _ = C₀ * δ ^ (-2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, nsmul_eq_mul, C₀]
        norm_num; ring

/-- Any `δ`-`projDist`-separated subset of the unit sphere in `EuclideanSpace ℝ (Fin 3)` (`δ > 0`)
is finite. -/
theorem finite_of_subset_sphere_isProjSeparated {δ : ℝ} (hδ : 0 < δ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hsep : Metric.IsProjSeparated δ S) : S.Finite := by
  by_contra hinf
  obtain ⟨C₀, _, hpack⟩ := exists_sphere_finite_packing_bound_three
  let δ₁ : ℝ := min δ 1
  have hδ₁ : δ₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hδ zero_lt_one, min_le_right δ 1⟩
  let M : ℕ := Nat.floor (C₀ * δ₁ ^ (-2 : ℝ)) + 1
  obtain ⟨T, hTS, hTcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq M
  have hbound := hpack δ₁ hδ₁ T (hTS.trans hS) ((hsep.subset hTS).mono (min_le_left δ 1))
  rw [hTcard] at hbound
  have hM : C₀ * δ₁ ^ (-2 : ℝ) < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
  linarith

/-- Finite tube multiplicity sum $\sum_{i=1}^N \mathbf{1}_{T_{r, L}(a_i, v_i)}(x)$ in
`ℝ≥0∞`. -/
noncomputable def tubeSumFinite {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ∑ i : Fin N, (Metric.finiteTube (a i) (v i) r L).indicator 1 x

/-- Definitional unfolding of `MeasureTheory.tubeSumFinite`. -/
lemma tubeSumFinite_def {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ) :
    tubeSumFinite a v r L =
      fun x ↦ ∑ i : Fin N, (Metric.finiteTube (a i) (v i) r L).indicator 1 x :=
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.tubeSumFinite`. -/
@[simp]
lemma tubeSumFinite_apply {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tubeSumFinite a v r L x = ∑ i : Fin N, (Metric.finiteTube (a i) (v i) r L).indicator 1 x :=
  rfl

/-- `MeasureTheory.tubeSumFinite a v r L` is Borel measurable. -/
lemma measurable_tubeSumFinite {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ) :
    Measurable (tubeSumFinite a v r L) :=
  Finset.measurable_sum _ fun i _ ↦
    measurable_const.indicator (Metric.measurableSet_finiteTube (a i) (v i) r L)

/-- Kakeya square function $\mathcal{S}\mathbb{T}(x) =
\left(\sum_{i=1}^N \mathbf{1}_{T_{r, L}(a_i, v_i)}(x)\right)^{1/2}$ in `ℝ≥0∞`. -/
noncomputable def kakeyaSquareFun {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  (tubeSumFinite a v r L x) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `MeasureTheory.kakeyaSquareFun`. -/
lemma kakeyaSquareFun_def {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ) :
    kakeyaSquareFun a v r L = fun x ↦ (tubeSumFinite a v r L x) ^ (1 / 2 : ℝ) :=
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.kakeyaSquareFun`. -/
@[simp]
lemma kakeyaSquareFun_apply {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kakeyaSquareFun a v r L x = (tubeSumFinite a v r L x) ^ (1 / 2 : ℝ) :=
  rfl

/-- Squaring `MeasureTheory.kakeyaSquareFun` recovers `MeasureTheory.tubeSumFinite`. -/
lemma kakeyaSquareFun_sq {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (kakeyaSquareFun a v r L x) ^ (2 : ℝ) = tubeSumFinite a v r L x := by
  rw [kakeyaSquareFun_apply, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]

/-- `MeasureTheory.kakeyaSquareFun a v r L` is Borel measurable. -/
lemma measurable_kakeyaSquareFun {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)) (r L : ℝ) :
    Measurable (kakeyaSquareFun a v r L) :=
  (measurable_tubeSumFinite a v r L).pow_const (1 / 2)

/-- **Uniform $L^1$ bound for separated 3D tube sums:** there exists `C₁ > 0` such that for all
`0 < δ ≤ 1` and every `δ`-`projDist`-separated finite family of unit-length `δ`-tubes in
`EuclideanSpace ℝ (Fin 3)`, `∫⁻ x, tubeSumFinite a v (δ / 2) (1 / 2) x ≤ ENNReal.ofReal C₁`. -/
theorem lintegral_tubeSumFinite_le :
    ∃ C₁ > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {N : ℕ} (a v : Fin N → EuclideanSpace ℝ (Fin 3)),
        (∀ i, ‖v i‖ = 1) →
        Pairwise (fun i j ↦ δ ≤ Metric.projDist (v i) (v j)) →
        ∫⁻ x, tubeSumFinite a v (δ / 2) (1 / 2) x ≤ ENNReal.ofReal C₁ := by
  classical
  obtain ⟨C₀, hC₀_pos, hpack⟩ := exists_sphere_finite_packing_bound_three
  refine ⟨C₀, hC₀_pos, fun {δ} hδ0 hδ1 N a v hv hsep ↦ ?_⟩
  have hpair := (Metric.pairwise_projDist_iff_injective_isProjSeparated hδ0 v).mp hsep
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image v
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hpair.1, Finset.card_univ, Fintype.card_fin]
  have hS_sphere : (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨i, rfl⟩
    simpa [Metric.mem_sphere, dist_zero_right] using hv i
  have hS_sep : Metric.IsProjSeparated δ (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    simpa [S] using hpair.2
  have hN_le : (N : ℝ) ≤ C₀ * δ ^ (-2 : ℝ) := by
    rw [← hS_card]; exact hpack δ ⟨hδ0, hδ1⟩ S hS_sphere hS_sep
  have hvol_i : ∀ i : Fin N,
      volume (Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2)) ≤ ENNReal.ofReal (δ ^ 2) := by
    intro i
    have hle := volume_finiteTube_le (c := a i) (hv i) (by linarith : 0 ≤ δ / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hval : (2 * (δ / 2)) ^ 2 * (2 * (1 / 2 : ℝ)) = δ ^ 2 := by ring
    rwa [hval] at hle
  calc ∫⁻ x, tubeSumFinite a v (δ / 2) (1 / 2) x
      = ∑ i : Fin N, ∫⁻ x, (Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2)).indicator 1 x := by
        simp_rw [tubeSumFinite_def]
        exact lintegral_finsetSum _ fun i _ ↦
          measurable_const.indicator (Metric.measurableSet_finiteTube (a i) (v i) (δ / 2) (1 / 2))
    _ = ∑ i : Fin N, volume (Metric.finiteTube (a i) (v i) (δ / 2) (1 / 2)) :=
        Finset.sum_congr rfl fun i _ ↦
          lintegral_indicator_one (Metric.measurableSet_finiteTube (a i) (v i) (δ / 2) (1 / 2))
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (δ ^ 2) := Finset.sum_le_sum fun i _ ↦ hvol_i i
    _ = ENNReal.ofReal ((N : ℝ) * δ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal C₀ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (N : ℝ) * δ ^ 2
            ≤ (C₀ * δ ^ (-2 : ℝ)) * δ ^ 2 := mul_le_mul_of_nonneg_right hN_le (sq_nonneg δ)
          _ = C₀ := by
              rw [Real.rpow_neg hδ0.le, Real.rpow_two, mul_assoc,
                inv_mul_cancel₀ (sq_pos_of_pos hδ0).ne', mul_one]

end SphericalPackingAndTubeSums

/-! ### Paraboloid normal bi-Lipschitz estimate and isometric sphere covering -/

section ParaboloidCover

private lemma real_paraboloid_chord_sq_ge {sx sy nx ny xy dxy : ℝ}
    (hsx_nn : 0 < sx) (hsy_nn : 0 < sy) (hsx_lt : sx < √2) (hsy_lt : sy < √2)
    (hsx_sq : sx ^ 2 = 1 + 4 * nx ^ 2) (hsy_sq : sy ^ 2 = 1 + 4 * ny ^ 2)
    (h4xy_pos : 0 < 4 * xy + 1) (h4xy_lt : 4 * xy + 1 < 2)
    (hcs : 0 ≤ nx ^ 2 * ny ^ 2 - xy ^ 2) (hdxy : dxy ^ 2 = nx ^ 2 - 2 * xy + ny ^ 2) :
    dxy ^ 2 ≤ 2 - 2 * ((4 * xy + 1) / (sx * sy)) := by
  have hsxsy_lt : sx * sy < 2 := by
    have hmul := mul_lt_mul' hsx_lt.le hsy_lt hsy_nn.le (Real.sqrt_pos.mpr zero_lt_two)
    linarith [Real.mul_self_sqrt zero_le_two]
  have hid : (sx * sy) ^ 2 - (4 * xy + 1) ^ 2 = 4 * dxy ^ 2 + 16 * (nx ^ 2 * ny ^ 2 - xy ^ 2) := by
    rw [mul_pow, hsx_sq, hsy_sq, hdxy]; ring
  have hnum_ge : 4 * dxy ^ 2 ≤ (sx * sy - (4 * xy + 1)) * (sx * sy + (4 * xy + 1)) := by
    linarith
  have hden_pos : 0 < sx * sy * (sx * sy + (4 * xy + 1)) := by positivity
  have hden_lt : sx * sy * (sx * sy + (4 * xy + 1)) < 8 := by
    calc sx * sy * (sx * sy + (4 * xy + 1))
        < 2 * (2 + 2) := mul_lt_mul' hsxsy_lt.le (by linarith) (by positivity) (by positivity)
      _ = 8 := by norm_num
  have hrew : 2 - 2 * ((4 * xy + 1) / (sx * sy)) =
      2 * ((sx * sy - (4 * xy + 1)) * (sx * sy + (4 * xy + 1))) /
        (sx * sy * (sx * sy + (4 * xy + 1))) := by
    have hpos1 : 0 < sx * sy := by positivity
    have hpos2 : 0 < sx * sy + (4 * xy + 1) := by positivity
    field_simp
  rw [hrew, le_div_iff₀ hden_pos]
  calc dxy ^ 2 * (sx * sy * (sx * sy + (4 * xy + 1)))
      ≤ dxy ^ 2 * 8 := mul_le_mul_of_nonneg_left hden_lt.le (sq_nonneg dxy)
    _ = 2 * (4 * dxy ^ 2) := by ring
    _ ≤ 2 * ((sx * sy - (4 * xy + 1)) * (sx * sy + (4 * xy + 1))) := by linarith

private lemma real_paraboloid_sqrt_diff_le {sx sy nx ny dxy : ℝ}
    (hsx1 : 1 ≤ sx) (hsy1 : 1 ≤ sy) (hsx_sq : sx ^ 2 = 1 + 4 * nx ^ 2)
    (hsy_sq : sy ^ 2 = 1 + 4 * ny ^ 2) (hnx_nn : 0 ≤ nx) (hny_nn : 0 ≤ ny)
    (hsum_le : nx + ny ≤ 1) (hdxy_nn : 0 ≤ dxy) (habs : |ny - nx| ≤ dxy) :
    |sy - sx| ≤ 2 * dxy := by
  have hpos : 0 < sy + sx := by linarith
  have hmul_eq : |sy - sx| * (sy + sx) = 4 * |(ny - nx) * (ny + nx)| := by
    rw [← abs_of_pos hpos, ← abs_mul, ← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]
    congr 1
    calc (sy - sx) * (sy + sx) = sy ^ 2 - sx ^ 2 := by ring
      _ = 4 * ((ny - nx) * (ny + nx)) := by rw [hsy_sq, hsx_sq]; ring
  have hle_rhs : 4 * |(ny - nx) * (ny + nx)| ≤ 4 * dxy := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hny_nn hnx_nn)]
    calc 4 * (|ny - nx| * (ny + nx))
        ≤ 4 * (dxy * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul habs (by linarith) (by positivity) hdxy_nn) (by norm_num)
      _ = 4 * dxy := by ring
  have h2_le : 2 ≤ sy + sx := by linarith
  calc |sy - sx| = |sy - sx| * 2 / 2 := by ring
    _ ≤ |sy - sx| * (sy + sx) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2_le (abs_nonneg _)) (by norm_num)
    _ ≤ 4 * dxy / 2 := div_le_div_of_nonneg_right (hmul_eq ▸ hle_rhs) (by norm_num)
    _ = 2 * dxy := by ring

/-- **Bi-Lipschitz estimate for `paraboloidNormal` on `Metric.ball 0 (1 / 2)`:** for all
`x, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)`,
`‖x - y‖ ≤ Metric.projDist (paraboloidNormal (d := 3) x) (paraboloidNormal (d := 3) y)` and
`‖paraboloidNormal (d := 3) x - paraboloidNormal (d := 3) y‖ ≤ 8 * ‖x - y‖`. -/
theorem paraboloidNormal_biLipschitz_ball_half :
    ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) →
      y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) →
      ‖x - y‖ ≤
          Metric.projDist (paraboloidNormal (d := 3) x) (paraboloidNormal (d := 3) y) ∧
        ‖paraboloidNormal (d := 3) x - paraboloidNormal (d := 3) y‖ ≤ 8 * ‖x - y‖ := by
  intro x y hx hy
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  obtain ⟨sx, hsx_def⟩ : ∃ sx : ℝ, sx = √(1 + 4 * ‖x‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨sy, hsy_def⟩ : ∃ sy : ℝ, sy = √(1 + 4 * ‖y‖ ^ 2) := ⟨_, rfl⟩
  have hsx_ge : 1 ≤ sx := by
    rw [hsx_def]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖])
  have hsy_ge : 1 ≤ sy := by
    rw [hsy_def]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y‖])
  have hsx_lt : sx < √2 := by
    rw [hsx_def]; refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsq := pow_lt_pow_left₀ hx (norm_nonneg x) two_ne_zero
    linarith
  have hsy_lt : sy < √2 := by
    rw [hsy_def]; refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsq := pow_lt_pow_left₀ hy (norm_nonneg y) two_ne_zero
    linarith
  have hsx_sq : sx ^ 2 = 1 + 4 * ‖x‖ ^ 2 := by rw [hsx_def]; exact Real.sq_sqrt (by positivity)
  have hsy_sq : sy ^ 2 = 1 + 4 * ‖y‖ ^ 2 := by rw [hsy_def]; exact Real.sq_sqrt (by positivity)
  have hsx_pos : 0 < sx := lt_of_lt_of_le zero_lt_one hsx_ge
  have hsy_pos : 0 < sy := lt_of_lt_of_le zero_lt_one hsy_ge
  have hcs_xy : |⟪x, y⟫_ℝ| < 1 / 4 := by
    calc |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ < (1 / 2) * (1 / 2) := mul_lt_mul' hx.le hy (norm_nonneg y) (by positivity)
      _ = 1 / 4 := by norm_num
  have h4xy_pos : 0 < 4 * ⟪x, y⟫_ℝ + 1 := by linarith [(abs_lt.mp hcs_xy).1]
  have h4xy_lt : 4 * ⟪x, y⟫_ℝ + 1 < 2 := by linarith [(abs_lt.mp hcs_xy).2]
  have hu : ‖paraboloidNormal (d := 3) x‖ = 1 :=
    norm_paraboloidNormal (d := 3) (by decide) x
  have hw : ‖paraboloidNormal (d := 3) y‖ = 1 :=
    norm_paraboloidNormal (d := 3) (by decide) y
  have hu_eq : paraboloidNormal (d := 3) x = sx⁻¹ • euclidSnoc ((-2 : ℝ) • x) 1 := by
    rw [paraboloidNormal_eq_inv_sqrt_smul, ← hsx_def]
  have hw_eq : paraboloidNormal (d := 3) y = sy⁻¹ • euclidSnoc ((-2 : ℝ) • y) 1 := by
    rw [paraboloidNormal_eq_inv_sqrt_smul, ← hsy_def]
  have huw_inner :
      ⟪paraboloidNormal (d := 3) x, paraboloidNormal (d := 3) y⟫_ℝ =
        (4 * ⟪x, y⟫_ℝ + 1) / (sx * sy) := by
    rw [hu_eq, hw_eq, real_inner_smul_left, real_inner_smul_right,
      inner_euclidSnoc (d := 3) (by decide), real_inner_smul_left, real_inner_smul_right]
    field_simp; ring
  have hxy_lt1 : ‖x - y‖ < 1 := (norm_sub_le x y).trans_lt (by linarith)
  have huw_add : ‖x - y‖ ≤
      ‖paraboloidNormal (d := 3) x + paraboloidNormal (d := 3) y‖ := by
    have hsq : ‖x - y‖ ^ 2 ≤
        ‖paraboloidNormal (d := 3) x +
          paraboloidNormal (d := 3) y‖ ^ 2 := by
      rw [norm_add_sq_real, hu, hw, huw_inner]
      have hpos_term : 0 < 2 * ((4 * ⟪x, y⟫_ℝ + 1) / (sx * sy)) := by positivity
      have h1 : ‖x - y‖ ^ 2 < 1 := by
        simpa using pow_lt_pow_left₀ hxy_lt1 (norm_nonneg _) two_ne_zero
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have huw_sub : ‖x - y‖ ≤
      ‖paraboloidNormal (d := 3) x - paraboloidNormal (d := 3) y‖ := by
    have hcs_sq : 0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
      rw [sq_abs, mul_pow] at h2; linarith
    have hsq : ‖x - y‖ ^ 2 ≤
        ‖paraboloidNormal (d := 3) x -
          paraboloidNormal (d := 3) y‖ ^ 2 := by
      rw [norm_sub_sq_real (paraboloidNormal (d := 3) x), hu, hw, huw_inner,
        show (1 : ℝ) ^ 2 - 2 * ((4 * ⟪x, y⟫_ℝ + 1) / (sx * sy)) + 1 ^ 2 =
          2 - 2 * ((4 * ⟪x, y⟫_ℝ + 1) / (sx * sy)) by ring]
      exact real_paraboloid_chord_sq_ge hsx_pos hsy_pos hsx_lt hsy_lt hsx_sq hsy_sq
        h4xy_pos h4xy_lt hcs_sq (norm_sub_sq_real x y)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨le_min huw_sub huw_add, ?_⟩
  have hdecomp :
      paraboloidNormal (d := 3) x - paraboloidNormal (d := 3) y =
        sx⁻¹ • (euclidSnoc ((-2 : ℝ) • x) 1 - euclidSnoc ((-2 : ℝ) • y) 1) +
          (sx⁻¹ - sy⁻¹) • euclidSnoc ((-2 : ℝ) • y) 1 := by
    rw [hu_eq, hw_eq, smul_sub, sub_smul]; abel
  have h1 : ‖sx⁻¹ • (euclidSnoc (d := 3) ((-2 : ℝ) • x) 1 -
      euclidSnoc (d := 3) ((-2 : ℝ) • y) 1)‖ ≤ 2 * ‖x - y‖ := by
    have hsub : euclidSnoc (d := 3) ((-2 : ℝ) • x) 1 - euclidSnoc (d := 3) ((-2 : ℝ) • y) 1 =
        euclidSnoc ((-2 : ℝ) • (x - y)) 0 := by
      rw [← euclidSnoc_sub, smul_sub, sub_self]
    have hnorm_snoc : ‖euclidSnoc (d := 3) ((-2 : ℝ) • (x - y)) 0‖ = 2 * ‖x - y‖ := by
      have hsq : ‖euclidSnoc (d := 3) ((-2 : ℝ) • (x - y)) 0‖ ^ 2 = (2 * ‖x - y‖) ^ 2 := by
        rw [norm_sq_euclidSnoc (d := 3) (by decide), norm_smul, norm_neg, Real.norm_ofNat]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsx_pos, hnorm_snoc]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hsx_ge)
  have h2 : ‖(sx⁻¹ - sy⁻¹) • euclidSnoc (d := 3) ((-2 : ℝ) • y) 1‖ ≤ 2 * ‖x - y‖ := by
    have hnorm_snoc : ‖euclidSnoc (d := 3) ((-2 : ℝ) • y) 1‖ = sy := by
      have hsq : ‖euclidSnoc (d := 3) ((-2 : ℝ) • y) 1‖ ^ 2 = sy ^ 2 := by
        rw [norm_sq_euclidSnoc (d := 3) (by decide), norm_smul, norm_neg, Real.norm_ofNat, hsy_sq]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hsy_pos.le]
    have hdiff_s : |sy - sx| ≤ 2 * ‖x - y‖ :=
      real_paraboloid_sqrt_diff_le hsx_ge hsy_ge hsx_sq hsy_sq (norm_nonneg x) (norm_nonneg y)
        (by linarith) (norm_nonneg (x - y)) (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x)
    have hinv_eq : sx⁻¹ - sy⁻¹ = (sy - sx) / (sx * sy) := by
      have : sx ≠ 0 := hsx_pos.ne'
      have : sy ≠ 0 := hsy_pos.ne'
      field_simp
    have hdiv_simp : |sy - sx| * sy / (sx * sy) = |sy - sx| / sx := by
      have : sx ≠ 0 := hsx_pos.ne'
      have : sy ≠ 0 := hsy_pos.ne'
      field_simp
    rw [norm_smul, hnorm_snoc, Real.norm_eq_abs, hinv_eq, abs_div,
      abs_of_pos (mul_pos hsx_pos hsy_pos), div_mul_eq_mul_div, hdiv_simp]
    calc |sy - sx| / sx ≤ |sy - sx| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hsx_ge
      _ = |sy - sx| := div_one _
      _ ≤ 2 * ‖x - y‖ := hdiff_s
  calc ‖paraboloidNormal (d := 3) x - paraboloidNormal (d := 3) y‖
      ≤ ‖sx⁻¹ • (euclidSnoc (d := 3) ((-2 : ℝ) • x) 1 -
            euclidSnoc (d := 3) ((-2 : ℝ) • y) 1)‖ +
          ‖(sx⁻¹ - sy⁻¹) • euclidSnoc (d := 3) ((-2 : ℝ) • y) 1‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ ≤ 2 * ‖x - y‖ + 2 * ‖x - y‖ := add_le_add h1 h2
    _ ≤ 8 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]

/-- **Finite isometric covering of `S²` by paraboloid normal patches:** there exist `M₀ > 0`
and a family of linear isometry equivalences `R : Fin M₀ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin 3))` such that `Metric.sphere 0 1` is covered by the sets
`R m '' (paraboloidNormal (d := 3) '' Metric.ball 0 (1 / 4))`. -/
theorem exists_finite_isometry_cover_sphere_paraboloidNormal :
    ∃ (M₀ : ℕ) (R : Fin M₀ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))),
      0 < M₀ ∧
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
        ⋃ m : Fin M₀, (R m) '' (paraboloidNormal (d := 3) ''
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) := by
  classical
  obtain ⟨u, hu_norm, hu_cov⟩ := exists_grid_cap_cover_sphere_three 12 (by norm_num)
  let e := Fintype.equivFin (Fin 3 → Fin 12)
  refine ⟨Fintype.card (Fin 3 → Fin 12),
    fun m ↦ unitVectorReflection (u (e.symm m)), by simp, fun v hv ↦ ?_⟩
  obtain ⟨k, hk⟩ := hu_cov v hv
  let m : Fin (Fintype.card (Fin 3 → Fin 12)) := e k
  refine Set.mem_iUnion.mpr ⟨m, ?_⟩
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    unitVectorReflection (u k)
  have hRm : unitVectorReflection (u (e.symm m)) = R := by simp [m, R]
  dsimp only
  rw [hRm]
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hRe₂ : R e₂ = u k := unitVectorReflection_apply_e2 (u k) (hu_norm k)
  let w : EuclideanSpace ℝ (Fin 3) := R.symm v
  have hw_norm : ‖w‖ = 1 := by
    rw [R.symm.norm_map]; simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hvu_sq : ‖v - u k‖ ^ 2 ≤ 1 / 12 := by
    have h1 : 2 * √3 / (12 : ℝ) = √(1 / 12 : ℝ) := by
      have heq : (2 * √3 / (12 : ℝ)) ^ 2 = 1 / 12 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [← heq, Real.sqrt_sq (by positivity)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h1 ▸ hk) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hw2_eq : w 2 = ⟪v, u k⟫_ℝ := by
    have he₂_inner : w 2 = ⟪w, e₂⟫_ℝ := by simp [e₂, EuclideanSpace.inner_single_right]
    rw [he₂_inner, ← R.inner_map_map w e₂, R.apply_symm_apply v, hRe₂]
  have hw2_ge : 23 / 24 ≤ w 2 := by
    have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hsub_sq : ‖v - u k‖ ^ 2 = 2 - 2 * ⟪v, u k⟫_ℝ := by
      rw [norm_sub_sq_real, hv_norm, hu_norm k]; ring
    linarith
  have hw2_pos : 0 < w 2 := by linarith
  have hinit_sq : ‖euclidInit w‖ ^ 2 = 1 - w 2 ^ 2 := by
    have hpy := norm_sq_eq_euclidInit_add_last (by decide : 0 < 3) w
    rw [hw_norm, one_pow, euclidLast_of_pos (by decide)] at hpy
    have hidx : w ⟨3 - 1, Nat.sub_lt (by decide) Nat.one_pos⟩ = w 2 := rfl
    rw [hidx] at hpy
    linarith
  let x : EuclideanSpace ℝ (Fin 2) := (-(2 * w 2)⁻¹) • euclidInit w
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hx_sq : ‖x‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (by positivity),
        mul_pow, inv_pow, hinit_sq]
      have h23 : (23 / 24 : ℝ) ^ 2 ≤ w 2 ^ 2 := pow_le_pow_left₀ (by positivity) hw2_ge 2
      rw [inv_mul_lt_iff₀ (by positivity : 0 < (2 * w 2) ^ 2)]
      nlinarith
    nlinarith [norm_nonneg x]
  have hnorm_pn : paraboloidNormal (d := 3) x = w := by
    have hrad : 1 + 4 * ‖x‖ ^ 2 = (w 2 ^ 2)⁻¹ := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (by positivity),
        mul_pow, inv_pow, hinit_sq]
      field_simp; ring
    have hrad_sqrt : Real.sqrt (1 + 4 * ‖x‖ ^ 2) = (w 2)⁻¹ := by
      rw [hrad, Real.sqrt_inv, Real.sqrt_sq hw2_pos.le]
    have hneg2x : (-2 : ℝ) • x = (w 2)⁻¹ • euclidInit w := by
      dsimp only [x]; rw [smul_smul]; congr 1; field_simp
    have hlast : w 2 = euclidLast w := by rw [euclidLast_of_pos (by decide)]; rfl
    rw [paraboloidNormal_eq_inv_sqrt_smul, hrad_sqrt, inv_inv, hneg2x, ← euclidSnoc_smul,
      smul_inv_smul₀ hw2_pos.ne', mul_one, hlast, euclidSnoc_init_last (by decide) w]
  refine ⟨w, ⟨x, hx_ball, hnorm_pn⟩, R.apply_symm_apply v⟩

end ParaboloidCover

end MeasureTheory
