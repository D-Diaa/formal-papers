module

public import PaperLib.Geometry.Convex.Polytope.SimplexCriteria

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Polytope Simplicial/Simple Approximation and Local Parallelepiped Coverings

Reusable approximation and local covering theory for convex polytopes in finite-dimensional
real inner product spaces, building on `PaperLib.Geometry.Convex.Polytope.NormalCone`,
`PaperLib.Geometry.Convex.Polytope.SimplicialDuality`,
`PaperLib.Geometry.Convex.Polytope.SimplexCriteria`, and `PaperLib.Geometry.Convex.Polar`:

- **Support cones and strictly positive barycentric coordinates**: `PaperLib.Convex.supportCone`,
  `PaperLib.Convex.interiorSupportCone`, openness `PaperLib.Convex.isOpen_interiorSupportCone`,
  and strictly positive convex-combination weights
  (`PaperLib.Convex.exists_pos_weights_of_mem_interior_convexHull`,
  `PaperLib.Convex.IsPolytope.exists_pos_barycentric_extremePoints`).
- **General-position vertex perturbation and decreasing simplicial approximation**: strict
  containment `P ⊆ interior (convexHull ℝ (Set.range y))` via column-diagonally dominant matrices
  (`PaperLib.Convex.subset_interior_convexHull_of_perturbation`,
  `PaperLib.Convex.subset_interior_convexHull_of_mem_interiorSupportCone`), general-position
  perturbation into simplicial polytopes
  (`PaperLib.Convex.isSimplicialPolytope_convexHull_of_affineIndependent`,
  `PaperLib.Convex.exists_simplicial_perturbation`), and decreasing sequences of simplicial
  polytopes intersecting to `P` (`PaperLib.Convex.exists_antitone_isSimplicialPolytope_iInter_eq`).
- **Dual increasing simple polytope exhaustion and vertex bound**: polar dual increasing sequences
  of simple polytopes exhausting `interior P`
  (`PaperLib.Convex.exists_monotone_isSimplePolytope_iUnion_eq`) and the facet-combination vertex
  bound `PaperLib.Convex.IsSimplePolytope.ncard_extremePoints_le_choose_facets`.
- **Local and finite parallelepiped coverings of simple polytopes**: active-facet linear
  independence at arbitrary points of a simple polytope, local affine parallelepiped charts
  (`PaperLib.Convex.IsSimplePolytope.exists_face_local_parallelepiped`), and finite open
  parallelepiped coverings (`PaperLib.Convex.IsSimplePolytope.exists_finite_parallelepiped_cover`),
  together with concrete `[Nontrivial]` witnesses in $\mathbb{R}^2$ and $\mathbb{R}^3$.

## Main declarations

- `PaperLib.Convex.supportCone`, `PaperLib.Convex.interiorSupportCone`,
  `PaperLib.Convex.isOpen_interiorSupportCone`
- `PaperLib.Convex.exists_pos_weights_of_mem_interior_convexHull`,
  `PaperLib.Convex.IsPolytope.exists_pos_barycentric_extremePoints`
- `PaperLib.Convex.exists_pos_weights_of_column_diag_dominant`,
  `PaperLib.Convex.subset_interior_convexHull_of_perturbation`,
  `PaperLib.Convex.subset_interior_convexHull_of_mem_interiorSupportCone`
- `PaperLib.Convex.isSimplicialPolytope_convexHull_of_affineIndependent`,
  `PaperLib.Convex.exists_simplicial_perturbation`,
  `PaperLib.Convex.exists_antitone_isSimplicialPolytope_iInter_eq`
- `PaperLib.Convex.exists_monotone_isSimplePolytope_iUnion_eq`,
  `PaperLib.Convex.IsSimplePolytope.ncard_extremePoints_le_choose_facets`
- `PaperLib.Convex.IsSimplePolytope.exists_face_local_parallelepiped`,
  `PaperLib.Convex.IsSimplePolytope.exists_finite_parallelepiped_cover`
- `PaperLib.Convex.mem_interiorSupportCone_symmUnitCube_two`,
  `PaperLib.Convex.not_mem_supportCone_symmUnitCube_two`,
  `PaperLib.Convex.exists_simplicial_and_simple_approx_symmUnitCube_three`
-/

public section

open Set Filter Topology Convex
open scoped Pointwise RealInnerProductSpace

namespace PaperLib.Convex

/-! ### 1. Support cones and interior support cones -/

section SupportCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **support cone** of a set `P` at a point `x`: the cone of positive scalar multiples
`t • (y - x)` with `0 < t` and `y ∈ P`. -/
@[expose] def supportCone (P : Set E) (x : E) : Set E :=
  {v : E | ∃ t > (0 : ℝ), ∃ y ∈ P, v = t • (y - x)}

/-- Definitional unfolding of `PaperLib.Convex.supportCone`. -/
theorem supportCone_def (P : Set E) (x : E) :
    supportCone P x = {v : E | ∃ t > (0 : ℝ), ∃ y ∈ P, v = t • (y - x)} := rfl

/-- Membership characterization for `PaperLib.Convex.supportCone`. -/
@[grind =]
theorem mem_supportCone_iff {P : Set E} {x v : E} :
    v ∈ supportCone P x ↔ ∃ t > (0 : ℝ), ∃ y ∈ P, v = t • (y - x) := Iff.rfl

variable [TopologicalSpace E]

/-- The **interior support cone** of a set `P` at a point `x`: the cone of positive scalar multiples
`t • (y - x)` with `0 < t` and `y ∈ interior P`. -/
@[expose] def interiorSupportCone (P : Set E) (x : E) : Set E :=
  {v : E | ∃ t > (0 : ℝ), ∃ y ∈ interior P, v = t • (y - x)}

/-- Definitional unfolding of `PaperLib.Convex.interiorSupportCone`. -/
theorem interiorSupportCone_def (P : Set E) (x : E) :
    interiorSupportCone P x = {v : E | ∃ t > (0 : ℝ), ∃ y ∈ interior P, v = t • (y - x)} := rfl

/-- Membership characterization for `PaperLib.Convex.interiorSupportCone`. -/
@[grind =]
theorem mem_interiorSupportCone_iff {P : Set E} {x v : E} :
    v ∈ interiorSupportCone P x ↔ ∃ t > (0 : ℝ), ∃ y ∈ interior P, v = t • (y - x) := Iff.rfl

/-- Every element of `interiorSupportCone P x` belongs to `supportCone P x`. -/
theorem interiorSupportCone_subset_supportCone (P : Set E) (x : E) :
    interiorSupportCone P x ⊆ supportCone P x :=
  fun _ ⟨t, ht, y, hy, hEq⟩ ↦ ⟨t, ht, y, interior_subset hy, hEq⟩

/-- In a real topological vector space, `interiorSupportCone P x` is open for every set `P` and
point `x`. -/
theorem isOpen_interiorSupportCone [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (P : Set E) (x : E) : IsOpen (interiorSupportCone P x) := by
  have heq : interiorSupportCone P x = ⋃ (t : ℝ) (_ : 0 < t), t • ((-x) +ᵥ interior P) := by
    ext v
    simp only [mem_interiorSupportCone_iff, mem_iUnion, mem_smul_set, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨t, ht, y, hy, hv⟩ ↦ ⟨t, ht, -x + y, ⟨y, hy, rfl⟩, by rw [neg_add_eq_sub, hv]⟩,
      fun ⟨t, ht, _, ⟨y, hy, rfl⟩, hv⟩ ↦ ⟨t, ht, y, hy, by rw [← hv, neg_add_eq_sub]⟩⟩
  rw [heq]
  exact isOpen_iUnion fun t ↦
    isOpen_iUnion fun (ht : 0 < t) ↦ (isOpen_interior.vadd (-x)).smul₀ ht.ne'

end SupportCone

/-! ### 2. Strictly positive barycentric coordinates for interior points -/

section PositiveBarycentric

private lemma exists_nonneg_weights_of_mem_convexHull_range {E : Type*} [AddCommGroup E]
    [Module ℝ E] {ι : Type*} [Fintype ι] {x : ι → E} {z : E}
    (hz : z ∈ convexHull ℝ (Set.range x)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, w₀, hw₀_nn, hw₀_sum, hw₀_comb⟩ := hz
  rw [Finset.affineCombination_eq_linear_combination s x w₀ hw₀_sum] at hw₀_comb
  let w : ι → ℝ := fun i ↦ if i ∈ s then w₀ i else 0
  refine ⟨w, fun i ↦ by dsimp [w]; split_ifs with h; exacts [hw₀_nn i h, le_rfl], ?_, ?_⟩
  · dsimp [w]; rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · simp_rw [w, ite_smul, zero_smul]
    rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every point `y` in the interior of the convex hull of a finite family `x : ι → E` admits
strictly positive convex-combination weights `μ : ι → ℝ` (`0 < μ i`, `∑ i, μ i = 1`) representing
`y = ∑ i, μ i • x i`. -/
theorem exists_pos_weights_of_mem_interior_convexHull {ι : Type*} [Fintype ι] {x : ι → E} {y : E}
    (hy : y ∈ interior (convexHull ℝ (Set.range x))) :
    ∃ μ : ι → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • x i = y := by
  have hne_range : (Set.range x).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hy
  obtain ⟨_, ⟨i₀, -⟩⟩ := hne_range
  have : Nonempty ι := ⟨i₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let c : E := ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ • x i
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  let t : ℝ := r / (2 * (‖y - c‖ + 1))
  have ht_pos : 0 < t := div_pos hr (by positivity)
  have hz_mem : y + t • (y - c) ∈ convexHull ℝ (Set.range x) := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖y - c‖ + 1))]
    nlinarith [norm_nonneg (y - c)]
  obtain ⟨w', hw'_nn, hw'_sum, hw'_comb⟩ := exists_nonneg_weights_of_mem_convexHull_range hz_mem
  have h1pt : 0 < 1 + t := by linarith
  let μ : ι → ℝ := fun i ↦ (1 + t)⁻¹ * w' i + (t * (1 + t)⁻¹) * (Fintype.card ι : ℝ)⁻¹
  refine ⟨μ, fun i ↦ add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.mpr h1pt.le) (hw'_nn i))
      (mul_pos (mul_pos ht_pos (inv_pos.mpr h1pt)) (inv_pos.mpr hcard_pos)), ?_, ?_⟩
  · simp only [μ, Finset.sum_add_distrib, ← Finset.mul_sum, hw'_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    field_simp
  · have hsum_μ : ∑ i, μ i • x i = (1 + t)⁻¹ • (y + t • (y - c)) + (t * (1 + t)⁻¹) • c := by
      dsimp [μ]; simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hw'_comb]
      congr 1; dsimp [c]; simp_rw [Finset.smul_sum]
    have hc1 : (1 + t)⁻¹ + (1 + t)⁻¹ * t = 1 := by field_simp
    have hc2 : -((1 + t)⁻¹ * t) + t * (1 + t)⁻¹ = 0 := by ring
    rw [hsum_μ, show (1 + t)⁻¹ • (y + t • (y - c)) + (t * (1 + t)⁻¹) • c =
      ((1 + t)⁻¹ + (1 + t)⁻¹ * t) • y + (-((1 + t)⁻¹ * t) + t * (1 + t)⁻¹) • c by module,
      hc1, hc2, one_smul, zero_smul, add_zero]

/-- Every interior point `y ∈ interior P` of a convex polytope `P` is a convex combination of ALL
extreme points of `P` with strictly positive weights. -/
theorem IsPolytope.exists_pos_barycentric_extremePoints {P : Set E} (hP : IsPolytope P) {y : E}
    (hy : y ∈ interior P) :
    ∃ V : Finset E, (V : Set E) = P.extremePoints ℝ ∧
      ∃ μ : E → ℝ, (∀ v ∈ V, 0 < μ v) ∧ ∑ v ∈ V, μ v = 1 ∧ ∑ v ∈ V, μ v • v = y := by
  classical
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hVcoe : (V : Set E) = P.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
  have hy' : y ∈ interior (convexHull ℝ (Set.range (Subtype.val : V → E))) := by
    rwa [Subtype.range_coe, hVcoe, ← hP.convexHull_extremePoints]
  obtain ⟨μ₀, hμ₀_pos, hμ₀_sum, hμ₀_comb⟩ := exists_pos_weights_of_mem_interior_convexHull hy'
  let μ : E → ℝ := fun v ↦ if hv : v ∈ V then μ₀ ⟨v, hv⟩ else 0
  refine ⟨V, hVcoe, μ, fun v hv ↦ by simp [μ, hv, hμ₀_pos], ?_, ?_⟩
  · rw [← Finset.sum_coe_sort V μ]; simpa [μ] using hμ₀_sum
  · rw [← Finset.sum_coe_sort V (fun v ↦ μ v • v)]; simpa [μ] using hμ₀_comb

end PositiveBarycentric

/-! ### 3. Column-diagonally dominant vertex perturbation and strict containment -/

section StrictContainment

/-- For any positive multipliers `lam : Fin k → ℝ` (`0 < lam j`), any strictly positive
row-stochastic matrix `μ : Fin k → Fin k → ℝ` (`0 < μ j i`, `∑ i, μ j i = 1`), and any index
`m : Fin k`, the strictly column-diagonally dominant linear system
`(1 + lam i) * ρ i - ∑ j, lam j * μ j i * ρ j = δ_{i, m}` admits a strictly positive probability
solution `ρ : Fin k → ℝ`. -/
theorem exists_pos_weights_of_column_diag_dominant {k : ℕ} {lam : Fin k → ℝ}
    {μ : Fin k → Fin k → ℝ} (hlam : ∀ j, 0 < lam j) (hμ_pos : ∀ j i, 0 < μ j i)
    (hμ_sum : ∀ j, ∑ i, μ j i = 1) (m : Fin k) :
    ∃ ρ : Fin k → ℝ, (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1 ∧
      ∀ i, (1 + lam i) * ρ i - ∑ j, lam j * μ j i * ρ j = if i = m then 1 else 0 := by
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v i ↦ (1 + lam i) * v i - ∑ j, lam j * μ j i * v j
      map_add' := fun u v ↦ funext fun i ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show ∑ j, lam j * μ j i * (c * v j) = c * ∑ j, lam j * μ j i * v j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring }
  have hcol_sum (f : Fin k → ℝ) : ∑ i, ∑ j, lam j * μ j i * f j = ∑ j, lam j * f j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ∑ i, lam j * μ j i * f j = lam j * f j * ∑ i, μ j i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hμ_sum j, mul_one]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv_abs (i : Fin k) : |v i| + lam i * |v i| ≤ ∑ j, lam j * μ j i * |v j| := by
      rw [show |v i| + lam i * |v i| = |(1 + lam i) * v i| by
        rw [abs_mul, abs_of_pos (by linarith [hlam i] : 0 < 1 + lam i), add_mul, one_mul],
        sub_eq_zero.mp (congr_fun hv i)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (hlam j), abs_of_pos (hμ_pos j i)])
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hv_abs i
    rw [Finset.sum_add_distrib, hcol_sum] at hsum_le; ext i
    exact abs_eq_zero.mp (le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)).trans (by linarith))
      (abs_nonneg (v i)))
  obtain ⟨ρ, hρ⟩ := LinearMap.surjective_of_injective hinj (fun i ↦ if i = m then 1 else 0)
  have hρ_eq (i : Fin k) :
      (1 + lam i) * ρ i - ∑ j, lam j * μ j i * ρ j = if i = m then 1 else 0 := congr_fun hρ i
  have hρ_sum : ∑ i, ρ i = 1 := by
    have hsum : ∑ i : Fin k, ((1 + lam i) * ρ i - ∑ j, lam j * μ j i * ρ j) =
        ∑ i : Fin k, (if i = m then 1 else 0) := Finset.sum_congr rfl fun i _ ↦ hρ_eq i
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hcol_sum] at hsum
    have h1 : ∑ i, (1 + lam i) * ρ i = ∑ i, ρ i + ∑ i, lam i * ρ i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hρ_nn : ∀ i, 0 ≤ ρ i := fun i₀ ↦ by
    by_contra hneg_i₀; push Not at hneg_i₀
    let NegSet : Finset (Fin k) := Finset.univ.filter fun i ↦ ρ i < 0
    have hrhs_nn : 0 ≤ ∑ i ∈ NegSet, (if i = m then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hlhs_eq : ∑ i ∈ NegSet, ((1 + lam i) * ρ i - ∑ j, lam j * μ j i * ρ j) =
        ∑ i ∈ NegSet, (if i = m then (1 : ℝ) else 0) := Finset.sum_congr rfl fun i _ ↦ hρ_eq i
    have hterm1 : ∑ i ∈ NegSet, ρ i < 0 := Finset.sum_neg (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg_i₀⟩⟩
    have hswap : ∑ i ∈ NegSet, ∑ j, lam j * μ j i * ρ j =
        ∑ j, lam j * ρ j * (∑ i ∈ NegSet, μ j i) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ ρ j < 0)
      (fun j ↦ lam j * ρ j * (∑ i ∈ NegSet, μ j i))).symm
    change ∑ j, lam j * ρ j * (∑ i ∈ NegSet, μ j i) =
      (∑ j ∈ NegSet, lam j * ρ j * (∑ i ∈ NegSet, μ j i)) +
      ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ ρ j < 0), lam j * ρ j * (∑ i ∈ NegSet, μ j i) at hsplit
    have hpart_neg : ∑ j ∈ NegSet, lam j * ρ j ≤
        ∑ j ∈ NegSet, lam j * ρ j * (∑ i ∈ NegSet, μ j i) :=
      Finset.sum_le_sum fun j hj ↦ by
        have hsub_sum : ∑ i ∈ NegSet, μ j i ≤ 1 :=
          hμ_sum j ▸ Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hμ_pos j i).le
        nlinarith [mul_neg_of_pos_of_neg (hlam j) (Finset.mem_filter.mp hj).2]
    have hpart_pos : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ ρ j < 0),
        lam j * ρ j * (∑ i ∈ NegSet, μ j i) :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg
        (mul_nonneg (hlam j).le (not_lt.mp (Finset.mem_filter.mp hj).2))
        (Finset.sum_nonneg fun i _ ↦ (hμ_pos j i).le)
    have hexpand : ∑ i ∈ NegSet, ((1 + lam i) * ρ i - ∑ j, lam j * μ j i * ρ j) =
        (∑ i ∈ NegSet, ρ i) + (∑ i ∈ NegSet, lam i * ρ i) -
          ∑ j, lam j * ρ j * (∑ i ∈ NegSet, μ j i) := by
      rw [Finset.sum_sub_distrib, hswap]; congr 1
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hex_pos : ∃ j₀, 0 < ρ j₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ le_antisymm (hall j) (hρ_nn j)]
  obtain ⟨j₀, hj₀⟩ := hex_pos
  refine ⟨ρ, fun i ↦ lt_of_le_of_ne (hρ_nn i) fun h0 ↦ ?_, hρ_sum, hρ_eq⟩
  have heqi := hρ_eq i; rw [← h0, mul_zero, zero_sub] at heqi
  have hpos_sum : 0 < ∑ j, lam j * μ j i * ρ j :=
    lt_of_lt_of_le (mul_pos (mul_pos (hlam j₀) (hμ_pos j₀ i)) hj₀)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg (hlam j).le (hμ_pos j i).le)
        (hρ_nn j)) (Finset.mem_univ j₀))
  have hrhs_nn : (0 : ℝ) ≤ if i = m then 1 else 0 := by split_ifs <;> norm_num
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_interior_convexHull_of_pos_weights {k : ℕ} {y : Fin k → E} {ρ : Fin k → ℝ}
    (hρ_pos : ∀ i, 0 < ρ i) (hρ_sum : ∑ i, ρ i = 1)
    (hint : (interior (convexHull ℝ (Set.range y))).Nonempty) :
    ∑ i, ρ i • y i ∈ interior (convexHull ℝ (Set.range y)) := by
  have hk : Finset.univ.Nonempty (α := Fin k) := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; obtain ⟨q, hq⟩ := hint
    have hemp : Set.range y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦
      Finset.notMem_empty i (h ▸ Finset.mem_univ i)
    simp [hemp] at hq
  obtain ⟨q₀, hq₀⟩ := hint
  obtain ⟨w', hw'_nn, hw'_sum, hw'_comb⟩ :=
    exists_nonneg_weights_of_mem_convexHull_range (interior_subset hq₀)
  let rmin : ℝ := Finset.univ.inf' hk ρ
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hk).mpr fun i _ ↦ hρ_pos i
  let t : ℝ := rmin / 2
  have ht_pos : 0 < t := half_pos hrmin_pos
  have ht_lt1 : t < 1 := by
    obtain ⟨i₀, hi₀⟩ := hk
    have h1 : rmin ≤ ρ i₀ := Finset.inf'_le ρ hi₀
    have h2 : ρ i₀ ≤ 1 := hρ_sum ▸ Finset.single_le_sum (fun i _ ↦ (hρ_pos i).le) hi₀
    dsimp [t]; linarith
  let u : Fin k → ℝ := fun i ↦ (ρ i - t * w' i) / (1 - t)
  have hu_nn (i : Fin k) : 0 ≤ u i := div_nonneg (by
    have h1 : rmin ≤ ρ i := Finset.inf'_le ρ (Finset.mem_univ i)
    have h2 : w' i ≤ 1 := hw'_sum ▸ Finset.single_le_sum (fun j _ ↦ hw'_nn j) (Finset.mem_univ i)
    dsimp [t]; nlinarith) (by linarith)
  have hu_sum : ∑ i, u i = 1 := by
    dsimp [u]; simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hρ_sum, hw'_sum, mul_one]
    exact mul_inv_cancel₀ (by linarith)
  let q₁ : E := ∑ i, u i • y i
  have hq₁_mem : q₁ ∈ convexHull ℝ (Set.range y) :=
    (convex_convexHull ℝ (Set.range y)).sum_mem (fun i _ ↦ hu_nn i) hu_sum
      fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i)
  have hcombo : t • q₀ + (1 - t) • q₁ = ∑ i, ρ i • y i := by
    rw [← hw'_comb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]; congr 1
    dsimp [u]; have h1mt : 1 - t ≠ 0 := by linarith
    field_simp [h1mt]; ring
  rw [← hcombo]
  exact (convex_convexHull ℝ (Set.range y)).combo_interior_self_mem_interior hq₀ hq₁_mem ht_pos
    (by linarith) (by ring)

/-- **Strict containment under outward support-cone perturbation**: if `P = convexHull ℝ (range x)`
(`x : Fin k → E`) and each `y i = x i - lam i • (p i - x i)` with `0 < lam i` and
`p i ∈ interior P`, then `P ⊆ interior (convexHull ℝ (range y))`. -/
theorem subset_interior_convexHull_of_perturbation {k : ℕ} {x y p : Fin k → E} {lam : Fin k → ℝ}
    {P : Set E} (hP : P = convexHull ℝ (Set.range x)) (hlam : ∀ i, 0 < lam i)
    (hp : ∀ i, p i ∈ interior P) (hy : ∀ i, y i = x i - lam i • (p i - x i)) :
    P ⊆ interior (convexHull ℝ (Set.range y)) := by
  subst hP
  by_cases hk : k = 0
  · subst hk; simp [show Set.range x = ∅ by ext; simp]
  let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  choose μ hμ_pos hμ_sum hμ_comb using fun i : Fin k ↦
    exists_pos_weights_of_mem_interior_convexHull (hp i)
  have hx_eq : ∀ m : Fin k, ∃ ρ : Fin k → ℝ,
      (∀ i, 0 < ρ i) ∧ ∑ i, ρ i = 1 ∧ x m = ∑ i, ρ i • y i := fun m ↦ by
    obtain ⟨ρ, hρ_pos, hρ_sum, hρ_mat⟩ :=
      exists_pos_weights_of_column_diag_dominant hlam hμ_pos hμ_sum m
    refine ⟨ρ, hρ_pos, hρ_sum, ?_⟩
    have hy_exp (i : Fin k) : y i = (1 + lam i) • x i - lam i • ∑ j, μ i j • x j := by
      rw [hy i, ← hμ_comb i]; module
    have hswap : ∑ i, ∑ j, (ρ i * lam i * μ i j) • x j =
        ∑ i, (∑ j, lam j * μ j i * ρ j) • x i := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    have hcalc : ∑ i, ρ i • y i =
        ∑ i, ((1 + lam i) * ρ i - ∑ j, lam j * μ j i * ρ j) • x i := by
      simp_rw [hy_exp, smul_sub, smul_smul, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib,
        hswap, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul]; congr 1; ring
    rw [hcalc]; simp_rw [hρ_mat]
    rw [Finset.sum_eq_single m (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  have hsub : convexHull ℝ (Set.range x) ⊆ convexHull ℝ (Set.range y) :=
    convexHull_min (fun _ ⟨m, hm⟩ ↦ by
      obtain ⟨ρ, hρ_pos, hρ_sum, hxm⟩ := hx_eq m; rw [← hm, hxm]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hρ_pos i).le) hρ_sum
        fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i)) (convex_convexHull ℝ _)
  have hintQ : (interior (convexHull ℝ (Set.range y))).Nonempty :=
    ⟨p i₀, interior_mono hsub (hp i₀)⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _).interior
  rintro _ ⟨m, rfl⟩; obtain ⟨ρ, hρ_pos, hρ_sum, hxm⟩ := hx_eq m; rw [hxm]
  exact mem_interior_convexHull_of_pos_weights hρ_pos hρ_sum hintQ

/-- Cone-membership reformulation of `subset_interior_convexHull_of_perturbation`: if
`P = convexHull ℝ (range x)` and `y i ∈ x i +ᵥ -interiorSupportCone P (x i)` for each `i`, then
`P ⊆ interior (convexHull ℝ (range y))`. -/
theorem subset_interior_convexHull_of_mem_interiorSupportCone {k : ℕ} {x y : Fin k → E}
    {P : Set E} (hP : P = convexHull ℝ (Set.range x))
    (hy : ∀ i, y i ∈ x i +ᵥ -interiorSupportCone P (x i)) :
    P ⊆ interior (convexHull ℝ (Set.range y)) := by
  have hex (i : Fin k) : ∃ lam > (0 : ℝ), ∃ p ∈ interior P, y i = x i - lam • (p - x i) := by
    obtain ⟨w, hw, hxw⟩ := mem_vadd_set.mp (hy i)
    obtain ⟨lam, hlam, p, hp, hneg⟩ := mem_interiorSupportCone_iff.mp (mem_neg.mp hw)
    exact ⟨lam, hlam, p, hp, by rw [vadd_eq_add] at hxw; rw [← hxw, ← neg_neg w, hneg]; abel⟩
  choose lam hlam p hp hy_eq using hex
  exact subset_interior_convexHull_of_perturbation hP hlam hp hy_eq

end StrictContainment

/-! ### 4. General-position perturbation and decreasing simplicial approximation -/

section SimplicialApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isClosed_coe_affineSubspace (A : AffineSubspace ℝ E) : IsClosed (A : Set E) := by
  rcases (A : Set E).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · exact hemp ▸ isClosed_empty
  · rw [show (A : Set E) = (fun z : E ↦ z - p) ⁻¹' (A.direction : Set E) from Set.ext fun z ↦ by
      simp only [mem_preimage, SetLike.mem_coe, ← vsub_eq_sub]
      exact ⟨fun hz ↦ A.vsub_mem_direction hz hp,
        fun hv ↦ by simpa using A.vadd_mem_of_mem_direction hv hp⟩]
    exact A.direction.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

omit [FiniteDimensional ℝ E] in
private lemma interior_coe_affineSubspace_eq_empty {A : AffineSubspace ℝ E} (hA : A ≠ ⊤) :
    interior (A : Set E) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact hA <| top_unique <| (isOpen_interior.affineSpan_eq_top ⟨x, hx⟩) ▸
    (affineSpan_mono ℝ interior_subset).trans_eq (AffineSubspace.affineSpan_coe A)

private lemma sdiff_biUnion_proper_affineSubspace_open_and_nonempty {U : Set E} (hU : IsOpen U)
    (hUne : U.Nonempty) {ι : Type*} (s : Finset ι) (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i ∈ s, A i ≠ ⊤) :
    IsOpen (U \ ⋃ i ∈ s, (A i : Set E)) ∧ (U \ ⋃ i ∈ s, (A i : Set E)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hU, hUne⟩
  | insert a s _ ih =>
    obtain ⟨hW_open, hW_ne⟩ := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [show (U \ ⋃ i ∈ insert a s, (A i : Set E)) =
        (U \ ⋃ i ∈ s, (A i : Set E)) \ (A a : Set E) by
      ext z; simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_insert, exists_prop, or_and_right,
        exists_or, not_or, exists_eq_left]; tauto]
    refine ⟨hW_open.sdiff (isClosed_coe_affineSubspace (A a)), ?_⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hsub := interior_maximal hemp hW_open
    rw [interior_coe_affineSubspace_eq_empty (hA a (Finset.mem_insert_self a s)),
      Set.subset_empty_iff] at hsub
    exact hW_ne.ne_empty hsub

omit [FiniteDimensional ℝ E] in
private lemma affineSpan_ne_top_of_card_le_finrank {k : ℕ} (y : Fin k → E) (s : Finset (Fin k))
    (hs : s.card ≤ Module.finrank ℝ E) :
    affineSpan ℝ (y '' (s : Set (Fin k))) ≠ ⊤ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · rw [Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty]
    exact AffineSubspace.bot_ne_top ℝ E E
  · intro h
    have hdir : vectorSpan ℝ (y '' (s : Set (Fin k))) = ⊤ := by
      rw [← direction_affineSpan, h, AffineSubspace.direction_top]
    have hle := finrank_vectorSpan_image_finset_le ℝ y s (Nat.sub_add_cancel hs_ne.card_pos).symm
    rw [Finset.coe_image, hdir, finrank_top] at hle
    have hpos := hs_ne.card_pos; omega

private lemma exists_generalPosition_in_open {k : ℕ} {U : Fin k → Set E}
    (hU_open : ∀ i, IsOpen (U i)) (hU_ne : ∀ i, (U i).Nonempty) :
    ∃ y : Fin k → E, (∀ i, y i ∈ U i) ∧
      ∀ s : Finset (Fin k), s.card ≤ Module.finrank ℝ E + 1 →
        AffineIndependent ℝ (fun i : s ↦ y i.1) := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun s _ ↦ ?_⟩
    have : Subsingleton s := ⟨fun a _ ↦ Fin.elim0 a.1⟩
    exact affineIndependent_of_subsingleton ℝ _
  | succ k ih =>
    obtain ⟨y', hy'_mem, hy'_gp⟩ := ih (fun i ↦ hU_open i.castSucc) (fun i ↦ hU_ne i.castSucc)
    let Bad : Finset (Finset (Fin k)) :=
      Finset.univ.filter fun t : Finset (Fin k) ↦ t.card ≤ Module.finrank ℝ E
    obtain ⟨-, z, hzU, hz_not⟩ := sdiff_biUnion_proper_affineSubspace_open_and_nonempty
      (hU_open (Fin.last k)) (hU_ne (Fin.last k)) Bad
      (fun t ↦ affineSpan ℝ (y' '' (t : Set (Fin k))))
      (fun t ht ↦ affineSpan_ne_top_of_card_le_finrank y' t (Finset.mem_filter.mp ht).2)
    let y : Fin (k + 1) → E := Fin.snoc y' z
    refine ⟨y, fun i ↦ Fin.lastCases (by simpa [y] using hzU)
      (fun j ↦ by simpa [y] using hy'_mem j) i, fun s hs_card ↦ ?_⟩
    change AffineIndepOn ℝ y (s : Set (Fin (k + 1)))
    let t : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.castSucc ∈ s
    have hy_cast : y ∘ Fin.castSucc = y' := funext fun j ↦ by simp [y]
    by_cases hlast : Fin.last k ∈ s
    · have hs_set : (s : Set (Fin (k + 1))) =
          insert (Fin.last k) (Fin.castSucc '' (t : Set (Fin k))) := by
        ext i; refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [t]) i
      have ht_card : t.card ≤ Module.finrank ℝ E := by
        have hs_eq : s = insert (Fin.last k) (t.map Fin.castSuccEmb) := by
          ext i; refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [t]) i
        have h1 : s.card = t.card + 1 := by
          rw [hs_eq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
        omega
      have himg_ind : AffineIndepOn ℝ y (Fin.castSucc '' (t : Set (Fin k))) :=
        AffineIndepOn.image_of_comp Fin.castSucc y (by rw [hy_cast]; exact hy'_gp t (by omega))
      rw [hs_set]
      refine himg_ind.insert ?_
      rw [show y (Fin.last k) = z by simp [y], ← Set.image_comp, hy_cast]
      exact fun hz_in ↦ hz_not
        (mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_card⟩, hz_in⟩)
    · have hsub : (s : Set (Fin (k + 1))) ⊆ Fin.castSucc '' (t : Set (Fin k)) := fun i hi ↦
        Fin.lastCases (fun hi' ↦ False.elim (hlast hi'))
          (fun j hj ↦ ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), rfl⟩)
          i hi
      have ht_card : t.card ≤ Module.finrank ℝ E + 1 :=
        (Finset.card_le_card_of_injOn Fin.castSucc (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)).trans hs_card
      exact (AffineIndepOn.image_of_comp Fin.castSucc y
        (by rw [hy_cast]; exact hy'_gp t ht_card)).mono hsub

omit [FiniteDimensional ℝ E] in
private lemma finrank_vectorSpan_add_one_le_ncard_extremePoints {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ P) + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin := hP.extremePoints_finite
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, h, convexHull_empty])
  have hfin_ne : hfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  have hspan_ext : vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
    nth_rw 2 [hP.convexHull_extremePoints]
    rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
  have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) hfin.toFinset
    (Nat.sub_add_cancel hfin_ne.card_pos).symm
  rw [Finset.coe_image, Set.image_id, hfin.coe_toFinset, hspan_ext] at hle
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.le_of_pred_lt (Nat.lt_of_le_of_lt hle (Nat.pred_lt hfin_ne.card_pos.ne'))

/-- If every subfamily of `y : Fin k → E` of cardinality at most `Module.finrank ℝ E + 1` is
affinely independent, then `convexHull ℝ (Set.range y)` is a simplicial polytope. -/
theorem isSimplicialPolytope_convexHull_of_affineIndependent {k : ℕ} {y : Fin k → E}
    (hgp : ∀ s : Finset (Fin k), s.card ≤ Module.finrank ℝ E + 1 →
      AffineIndependent ℝ (fun i : s ↦ y i.1)) :
    IsSimplicialPolytope (convexHull ℝ (Set.range y)) := by
  classical
  let Q : Set E := convexHull ℝ (Set.range y)
  have hQ_poly : IsPolytope Q := ⟨Finset.univ.image y, by simp [Q]⟩
  rw [isSimplicialPolytope_iff_ncard_extremePoints]
  refine ⟨hQ_poly, fun F hF ↦ ?_⟩
  let d : ℕ := Module.finrank ℝ (vectorSpan ℝ F)
  have hge : d + 1 ≤ (F.extremePoints ℝ).ncard :=
    finrank_vectorSpan_add_one_le_ncard_extremePoints (hQ_poly.of_isFace hF.isFace) hF.nonempty
  refine le_antisymm ?_ hge
  by_contra hgt; push Not at hgt
  have hd_le : d + 2 ≤ Module.finrank ℝ E + 1 := by
    have h1 : d + 1 = Module.finrank ℝ (vectorSpan ℝ Q) := hF.finrank_vectorSpan
    have h2 := Submodule.finrank_le (vectorSpan ℝ Q); omega
  have hF_fin := (hQ_poly.of_isFace hF.isFace).extremePoints_finite
  obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq
    (show d + 2 ≤ hF_fin.toFinset.card by rwa [Set.ncard_eq_toFinset_card _ hF_fin] at hgt)
  have hV_in_range : ∀ v ∈ V, v ∈ Set.range y := fun v hv ↦
    extremePoints_convexHull_subset ((hF.isFace.extremePoints_eq ▸
      hF_fin.mem_toFinset.mp (hV_sub hv)).1)
  choose g hg using fun v : V ↦ hV_in_range v.1 v.2
  have hg_inj : Function.Injective g := fun v₁ v₂ heq ↦ Subtype.ext (by rw [← hg v₁, ← hg v₂, heq])
  let s : Finset (Fin k) := Finset.univ.image g
  have hs_card : s.card = d + 2 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe, hV_card]
  have hind : AffineIndependent ℝ (fun i : s ↦ y i.1) := hgp s (by omega)
  have hrange_s : Set.range (fun i : s ↦ y i.1) = (V : Set E) := by
    ext z; simp only [Set.mem_range, Subtype.exists, Finset.mem_image, Finset.mem_univ, true_and, s,
      Finset.mem_coe]
    refine ⟨?_, fun hz ↦ ⟨g ⟨z, hz⟩, ⟨z, hz, rfl⟩, hg ⟨z, hz⟩⟩⟩
    rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa [hg ⟨v, hv⟩] using hv
  have hdim_s := hind.finrank_vectorSpan
    (by rw [Fintype.card_coe, hs_card] : Fintype.card s = (d + 1) + 1)
  rw [hrange_s] at hdim_s
  have hV_sub_F : (V : Set E) ⊆ F := fun v hv ↦
    extremePoints_subset (hF_fin.mem_toFinset.mp (hV_sub hv))
  have hmono := Submodule.finrank_mono (vectorSpan_mono ℝ hV_sub_F)
  rw [hdim_s] at hmono; change d + 1 ≤ d at hmono; omega

/-- **General-position vertex perturbation**: for any `P = convexHull ℝ (range x)` (`x : Fin k → E`)
with nonempty interior and any `ε > 0`, there exist perturbed points `y : Fin k → E` with
`y i ∈ (x i +ᵥ -interiorSupportCone P (x i)) ∩ Metric.ball (x i) ε` such that every subfamily of
size at most `Module.finrank ℝ E + 1` (and in particular every `(Module.finrank ℝ E + 1)`-element
subfamily) is affinely independent, `P ⊆ interior (convexHull ℝ (range y))`, and
`convexHull ℝ (range y)` is a simplicial polytope. -/
theorem exists_simplicial_perturbation {k : ℕ} {x : Fin k → E} {P : Set E}
    (hP : P = convexHull ℝ (Set.range x)) (hPint : (interior P).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin k → E,
      (∀ i, y i ∈ (x i +ᵥ -interiorSupportCone P (x i)) ∩ Metric.ball (x i) ε) ∧
      (∀ s : Finset (Fin k), s.card ≤ Module.finrank ℝ E + 1 →
        AffineIndependent ℝ (fun i : s ↦ y i.1)) ∧
      (∀ f : Fin (Module.finrank ℝ E + 1) ↪ Fin k, AffineIndependent ℝ (y ∘ f)) ∧
      P ⊆ interior (convexHull ℝ (Set.range y)) ∧
      IsSimplicialPolytope (convexHull ℝ (Set.range y)) := by
  obtain ⟨p₀, hp₀⟩ := hPint
  let U : Fin k → Set E := fun i ↦ (x i +ᵥ -interiorSupportCone P (x i)) ∩ Metric.ball (x i) ε
  have hU_open (i : Fin k) : IsOpen (U i) :=
    (((isOpen_interiorSupportCone P (x i)).neg).vadd (x i)).inter Metric.isOpen_ball
  have hU_ne (i : Fin k) : (U i).Nonempty := by
    let t : ℝ := ε / (2 * (‖p₀ - x i‖ + 1))
    have ht : 0 < t := div_pos hε (by positivity)
    let v : E := t • (p₀ - x i)
    have hv : v ∈ interiorSupportCone P (x i) := ⟨t, ht, p₀, hp₀, rfl⟩
    refine ⟨x i - v, ⟨-v, mem_neg.mpr (by simpa using hv), by simp [vadd_eq_add, sub_eq_add_neg]⟩,
      ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖p₀ - x i‖ + 1))]
    nlinarith [norm_nonneg (p₀ - x i)]
  obtain ⟨y, hy_mem, hy_gp⟩ := exists_generalPosition_in_open hU_open hU_ne
  refine ⟨y, hy_mem, hy_gp, fun f ↦ ?_,
    subset_interior_convexHull_of_mem_interiorSupportCone hP (fun i ↦ (hy_mem i).1),
    isSimplicialPolytope_convexHull_of_affineIndependent hy_gp⟩
  let s : Finset (Fin k) := Finset.univ.map f
  exact (hy_gp s (by simp [s])).comp_embedding
    ⟨fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩,
     fun _ _ h ↦ f.injective (Subtype.mk.inj h)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_pos_add_ball_subset_of_isCompact_subset_isOpen {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > (0 : ℝ), K + Metric.ball (0 : E) δ ⊆ U := by
  classical
  have hex (x : E) : ∃ r > (0 : ℝ), x ∈ K → Metric.ball x r ⊆ U := by
    by_cases hxK : x ∈ K
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hxK); exact ⟨r, hr, fun _ ↦ hball⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hxK h)⟩
  choose r hr_pos hr_sub using hex
  obtain ⟨t, ht_cov⟩ := hK.elim_nhds_subcover' (fun x _ ↦ Metric.ball x (r x / 2))
    fun x _ ↦ Metric.ball_mem_nhds x (half_pos (hr_pos x))
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · exact ⟨1, zero_lt_one, fun _ ⟨x, hxK, _, _, h⟩ ↦ False.elim (by simpa using ht_cov hxK)⟩
  · let δ : ℝ := t.inf' ht_ne fun x ↦ r x.1 / 2
    refine ⟨δ, (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hr_pos x.1), ?_⟩
    rintro _ ⟨x, hxK, b, hb, rfl⟩
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hxK)
    have hδ_le : δ ≤ r z.1 / 2 := Finset.inf'_le _ hzt
    have hb_norm : ‖b‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hb
    have hxz_dist : ‖x - z.1‖ < r z.1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hxz
    refine hr_sub z.1 z.2 (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, show x + b - z.1 = (x - z.1) + b by abel]
    linarith [norm_add_le (x - z.1) b]

/-- **Decreasing simplicial polytope approximation**: every convex polytope `P` with nonempty
interior admits a decreasing sequence `Q : ℕ → Set E` of simplicial polytopes such that
`P ⊆ interior (Q j)`, `Q (j + 1) ⊆ interior (Q j)`, `⋂ j, Q j = P`, and
`((Q j).extremePoints ℝ).ncard ≤ (P.extremePoints ℝ).ncard` for every `j`. -/
theorem exists_antitone_isSimplicialPolytope_iInter_eq {P : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) :
    ∃ Q : ℕ → Set E,
      (∀ j, IsSimplicialPolytope (Q j)) ∧
      (∀ j, P ⊆ interior (Q j)) ∧
      (∀ j, Q (j + 1) ⊆ interior (Q j)) ∧
      (⋂ j, Q j) = P ∧
      ∀ j, ((Q j).extremePoints ℝ).ncard ≤ (P.extremePoints ℝ).ncard := by
  classical
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hVcoe : (V : Set E) = P.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
  let e : Fin V.card ≃ V := V.equivFin.symm
  let x : Fin V.card → E := fun i ↦ (e i).1
  have hrange_x : Set.range x = P.extremePoints ℝ := by
    rw [← hVcoe]; ext z; simp only [Set.mem_range, Finset.mem_coe, x]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
  have hP_eq : P = convexHull ℝ (Set.range x) := hrange_x ▸ hP.convexHull_extremePoints
  have hk_card : V.card = (P.extremePoints ℝ).ncard :=
    (Set.ncard_eq_toFinset_card _ hP.extremePoints_finite).symm
  have hex_pert (ε : ℝ) (hε : 0 < ε) :
      ∃ R : Set E, IsSimplicialPolytope R ∧ P ⊆ interior R ∧
        R ⊆ P + Metric.ball (0 : E) ε ∧ (R.extremePoints ℝ).ncard ≤ (P.extremePoints ℝ).ncard := by
    obtain ⟨y, hy_mem, -, -, hP_sub, hsimp⟩ := exists_simplicial_perturbation hP_eq hPint hε
    let R : Set E := convexHull ℝ (Set.range y)
    have hR_thick : R ⊆ P + Metric.ball (0 : E) ε := convexHull_min (fun _ ⟨i, hi⟩ ↦
      ⟨x i, hP_eq ▸ subset_convexHull ℝ _ (mem_range_self i), y i - x i,
        by simpa [Metric.mem_ball, dist_eq_norm] using (hy_mem i).2,
        (add_sub_cancel (x i) (y i)).trans hi⟩) (hP.convex.add (convex_ball 0 ε))
    have hsub_ext : R.extremePoints ℝ ⊆ ↑(Finset.univ.image y) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact extremePoints_convexHull_subset
    have hR_ext : (R.extremePoints ℝ).ncard ≤ (P.extremePoints ℝ).ncard :=
      (Set.ncard_le_ncard hsub_ext (Finset.finite_toSet _)).trans
        (((Set.ncard_coe_finset _).trans_le Finset.card_image_le).trans_eq
          (by rw [Finset.card_fin, hk_card]))
    exact ⟨R, hsimp, hP_sub, hR_thick, hR_ext⟩
  choose pert hpert_simp hpert_P hpert_thick hpert_card using hex_pert
  have hnext (R : Set E) :
      ∃ δ > (0 : ℝ), P ⊆ interior R → P + Metric.ball (0 : E) δ ⊆ interior R := by
    by_cases hsub : P ⊆ interior R
    · obtain ⟨δ, hδ, h⟩ :=
        exists_pos_add_ball_subset_of_isCompact_subset_isOpen hP.isCompact isOpen_interior hsub
      exact ⟨δ, hδ, fun _ ↦ h⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hsub h)⟩
  choose δ hδ_pos hδ_sub using hnext
  let step : ℕ → {ε : ℝ // 0 < ε} → {ε : ℝ // 0 < ε} := fun j prev ↦
    let R := pert prev.1 prev.2
    ⟨min (δ R) (1 / ((j : ℝ) + 1)), lt_min (hδ_pos R) (div_pos zero_lt_one (by positivity))⟩
  let εseq : ℕ → {ε : ℝ // 0 < ε} := fun j ↦ Nat.rec ⟨1, zero_lt_one⟩ (fun m prev ↦ step m prev) j
  let Q : ℕ → Set E := fun j ↦ pert (εseq j).1 (εseq j).2
  refine ⟨Q, fun j ↦ hpert_simp (εseq j).1 (εseq j).2, fun j ↦ hpert_P (εseq j).1 (εseq j).2,
    fun j ↦ (hpert_thick (εseq (j + 1)).1 (εseq (j + 1)).2).trans
      ((Set.add_subset_add_left (Metric.ball_subset_ball (min_le_left _ _))).trans
        (hδ_sub (Q j) (hpert_P (εseq j).1 (εseq j).2))),
    Subset.antisymm (fun z hz ↦ ?_)
      (subset_iInter fun j ↦ (hpert_P (εseq j).1 (εseq j).2).trans interior_subset),
    fun j ↦ hpert_card (εseq j).1 (εseq j).2⟩
  rw [← hP.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]; intro r hr
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  obtain ⟨p, hpP, b, hb, rfl⟩ :=
    hpert_thick (εseq (j + 1)).1 (εseq (j + 1)).2 (mem_iInter.mp hz (j + 1))
  have hle : (εseq (j + 1)).1 ≤ 1 / ((j : ℝ) + 1) := min_le_right _ _
  have hb_norm : ‖b‖ < (εseq (j + 1)).1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
  exact ⟨p, hpP, by rw [dist_eq_norm, add_sub_cancel_left]; linarith⟩

end SimplicialApprox

/-! ### 5. Dual increasing simple polytope exhaustion and facet-vertex bound -/

section SimpleExhaustion

private lemma ncard_facets_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (P : Set E) :
    {F : Set E | IsFacet (v +ᵥ P) F}.ncard = {F : Set E | IsFacet P F}.ncard := by
  rw [show {F : Set E | IsFacet (v +ᵥ P) F} = (fun F : Set E ↦ v +ᵥ F) '' {F : Set E | IsFacet P F}
    from Set.ext fun F ↦ ⟨fun hF ↦ ⟨(-v) +ᵥ F,
      by simpa [vadd_vadd] using (isFacet_vadd (-v) (v +ᵥ P) F).mpr hF, by simp [vadd_vadd]⟩,
      fun ⟨G, hG, hGF⟩ ↦ hGF ▸ (isFacet_vadd v P G).mpr hG⟩,
    Set.ncard_image_of_injective _ fun A B hAB ↦ by
      simpa [vadd_vadd] using congrArg ((-v) +ᵥ ·) hAB]

private lemma affineEquiv_image_extremePoints_aux {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    (e '' P).extremePoints ℝ = e '' P.extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg (a b : E) : e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private lemma ncard_extremePoints_vadd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (P : Set E) :
    ((v +ᵥ P).extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard := by
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ v
  have himg : e '' P = v +ᵥ P := Set.ext fun z ↦ by
    simp only [Set.mem_image, e, AffineEquiv.vaddConst_apply, vadd_eq_add, mem_vadd_set]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, (add_comm _ _).trans hyz⟩,
      fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, (add_comm _ _).trans hyz⟩⟩
  rw [← himg, affineEquiv_image_extremePoints_aux e P, Set.ncard_image_of_injective _ e.injective]

private lemma zero_mem_interior_vadd_neg {E : Type*} [NormedAddCommGroup E] {P : Set E} {p₀ : E}
    (hp₀ : p₀ ∈ interior P) : (0 : E) ∈ interior ((-p₀) +ᵥ P) := by
  have h : (-p₀) +ᵥ p₀ ∈ (-p₀) +ᵥ interior P := vadd_mem_vadd_set hp₀
  rw [vadd_eq_add, neg_add_cancel] at h; rwa [interior_vadd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma dual_vert_spec [Nontrivial E] {Q : Set E} (hQ : IsPolytope Q)
    (h0Q : (0 : E) ∈ interior Q) {w : E}
    (hw : w ∈ (InnerProductSpace.oneSidedPolar Q).extremePoints ℝ) :
    IsFacet Q (dualFace Q {w}) ∧
      dualFace (InnerProductSpace.oneSidedPolar Q) (dualFace Q {w}) = {w} := by
  obtain ⟨hQ'_poly, h0Q', hQ''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hQ h0Q
  have hw_face : IsFace (InnerProductSpace.oneSidedPolar Q) {w} := by
    rw [hQ'_poly.isFace_iff_isExtreme (convex_singleton w), isExtreme_singleton]; exact hw
  have h1 := isFacet_dualFace_singleton_of_mem_extremePoints hQ'_poly h0Q' hw
  have h2 := dualFace_dualFace_of_zero_mem_interior hQ'_poly h0Q' hw_face
  rw [hQ''] at h1 h2; exact ⟨h1, h2⟩

private lemma ncard_facets_eq_ncard_extremePoints_oneSidedPolar [Nontrivial E]
    {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    {F : Set E | IsFacet P F}.ncard =
      ((InnerProductSpace.oneSidedPolar P).extremePoints ℝ).ncard := by
  let P' := InnerProductSpace.oneSidedPolar P
  have hbij : {F : Set E | IsFacet P F} = (fun w : E ↦ dualFace P {w}) '' (P'.extremePoints ℝ) := by
    ext F; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hF ↦ ?_, fun ⟨w, hw, hwF⟩ ↦ hwF ▸ (dual_vert_spec hP h0 hw).1⟩
    obtain ⟨w, hw, hw_eq⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF
    exact ⟨w, hw, by rw [← dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace, hw_eq]⟩
  have hinj : Set.InjOn (fun w : E ↦ dualFace P {w}) (P'.extremePoints ℝ) :=
    fun _ hw₁ _ hw₂ heq ↦ singleton_eq_singleton_iff.mp
      (((dual_vert_spec hP h0 hw₁).2).symm.trans
        ((congrArg (dualFace P') heq).trans (dual_vert_spec hP h0 hw₂).2))
  rw [hbij, hinj.ncard_image]

omit [FiniteDimensional ℝ E] in
private lemma oneSidedPolar_subset_interior_oneSidedPolar {A B : Set E}
    (hA_cpt : IsCompact A) (hAB : A ⊆ interior B) :
    InnerProductSpace.oneSidedPolar B ⊆ interior (InnerProductSpace.oneSidedPolar A) := by
  obtain ⟨δ, hδ, hthick⟩ :=
    exists_pos_add_ball_subset_of_isCompact_subset_isOpen hA_cpt isOpen_interior hAB
  obtain ⟨R, hR_pos, hA_bd⟩ := hA_cpt.isBounded.exists_pos_norm_le
  let ε : ℝ := δ / (2 * R)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hc_pos : 0 < 1 + ε := by linarith
  have hsmul_sub : (1 + ε) • A ⊆ B := fun _ ⟨a, haA, haeq⟩ ↦ haeq ▸ interior_subset
    (hthick ⟨a, haA, ε • a, by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε_pos.le]
      dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * R)]
      nlinarith [hA_bd a haA], by dsimp only; rw [add_smul, one_smul]⟩)
  have hpol_sub : InnerProductSpace.oneSidedPolar B ⊆
      (1 + ε)⁻¹ • InnerProductSpace.oneSidedPolar A := by
    rw [← InnerProductSpace.oneSidedPolar_smul hc_pos A]
    exact InnerProductSpace.oneSidedPolar_antitone hsmul_sub
  have h0A' : (0 : E) ∈ interior (InnerProductSpace.oneSidedPolar A) := by
    have hball_pol : Metric.closedBall (0 : E) R⁻¹ ⊆ InnerProductSpace.oneSidedPolar A := by
      rw [← InnerProductSpace.oneSidedPolar_closedBall hR_pos]
      exact InnerProductSpace.oneSidedPolar_antitone fun a ha ↦
        mem_closedBall_zero_iff.mpr (hA_bd a ha)
    exact interior_mono hball_pol
      (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (inv_pos.mpr hR_pos)))
  refine hpol_sub.trans ?_; rintro _ ⟨y, hy, rfl⟩
  simpa using (InnerProductSpace.convex_oneSidedPolar A).combo_self_interior_mem_interior hy h0A'
    (inv_pos.mpr hc_pos).le (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))) (add_sub_cancel _ _)

private lemma exists_monotone_isSimplePolytope_iUnion_eq_of_zero_mem_interior [Nontrivial E]
    {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    ∃ P_seq : ℕ → Set E,
      (∀ j, IsSimplePolytope (P_seq j)) ∧
      (∀ j, P_seq j ⊆ interior P) ∧
      (∀ j, P_seq j ⊆ interior (P_seq (j + 1))) ∧
      (⋃ j, P_seq j) = interior P ∧
      ∀ j, {F : Set E | IsFacet (P_seq j) F}.ncard ≤ {F : Set E | IsFacet P F}.ncard := by
  obtain ⟨hP'_poly, h0', hP''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  obtain ⟨Q, hQ_simp, hP'_sub, hQ_step, hQ_inter, hQ_card⟩ :=
    exists_antitone_isSimplicialPolytope_iInter_eq hP'_poly ⟨0, h0'⟩
  let P_seq : ℕ → Set E := fun j ↦ InnerProductSpace.oneSidedPolar (Q j)
  have h0Q (j : ℕ) : (0 : E) ∈ interior (Q j) := hP'_sub j (interior_subset h0')
  refine ⟨P_seq,
    fun j ↦ (isSimplePolytope_oneSidedPolar_iff_isSimplicialPolytope (hQ_simp j).isPolytope
      (h0Q j)).mpr (hQ_simp j),
    fun j ↦ hP'' ▸ oneSidedPolar_subset_interior_oneSidedPolar hP'_poly.isCompact (hP'_sub j),
    fun j ↦ oneSidedPolar_subset_interior_oneSidedPolar (hQ_simp (j + 1)).isPolytope.isCompact
      (hQ_step j),
    ?_, fun j ↦ ?_⟩
  · refine Subset.antisymm
      (iUnion_subset fun j ↦ hP'' ▸
        oneSidedPolar_subset_interior_oneSidedPolar hP'_poly.isCompact (hP'_sub j))
      fun x hx ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let δ : ℝ := r / (2 * (‖x‖ + 1))
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hcx_mem : (1 + δ) • x ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show (1 + δ) • x - x = δ • x by module, norm_smul,
        Real.norm_of_nonneg hδ.le]
      dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖x‖ + 1))]
      nlinarith [norm_nonneg x]
    rw [← hP''] at hcx_mem
    have hlt_one : ∀ y ∈ InnerProductSpace.oneSidedPolar P, ⟪y, x⟫ < 1 := fun y hy ↦ by
      have h1 := InnerProductSpace.mem_oneSidedPolar.mp hcx_mem y hy
      rw [real_inner_smul_right] at h1
      exact lt_of_mul_lt_mul_left (by linarith : (1 + δ) * ⟪y, x⟫ < (1 + δ) * 1) (by linarith)
    let K : ℕ → Set E := fun j ↦ Q j ∩ {y : E | 1 ≤ ⟪y, x⟫}
    have hcl_half : IsClosed {y : E | 1 ≤ ⟪y, x⟫} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    have hK_inter : (⋂ j, K j) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have hge : 1 ≤ ⟪y, x⟫ := (mem_iInter.mp hy 0).2
      linarith [hlt_one y (hQ_inter ▸ mem_iInter.mpr fun j ↦ (mem_iInter.mp hy j).1)]
    have hex_emp : ∃ j, K j = ∅ := by
      by_contra hall; push Not at hall
      exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
        (fun j ↦ Set.inter_subset_inter_left _ ((hQ_step j).trans interior_subset)) hall
        ((hQ_simp 0).isPolytope.isCompact.inter_right hcl_half)
        (fun j ↦ (hQ_simp j).isPolytope.isCompact.isClosed.inter hcl_half)).ne_empty hK_inter
    obtain ⟨j, hj⟩ := hex_emp
    refine mem_iUnion.mpr ⟨j, InnerProductSpace.mem_oneSidedPolar.mpr fun y hy ↦ ?_⟩
    by_contra hgt; push Not at hgt; exact Set.eq_empty_iff_forall_notMem.mp hj y ⟨hy, hgt.le⟩
  · obtain ⟨hPj_poly, h0Pj, hPj''⟩ :=
      isPolytope_oneSidedPolar_of_zero_mem_interior (hQ_simp j).isPolytope (h0Q j)
    rw [ncard_facets_eq_ncard_extremePoints_oneSidedPolar hPj_poly h0Pj, hPj'',
      ncard_facets_eq_ncard_extremePoints_oneSidedPolar hP h0]
    exact hQ_card j

/-- **Dual increasing simple polytope exhaustion**: every convex polytope `P` with nonempty interior
admits an increasing sequence `P_seq : ℕ → Set E` of simple polytopes such that
`P_seq j ⊆ interior P`, `P_seq j ⊆ interior (P_seq (j + 1))`, `⋃ j, P_seq j = interior P`, and
`{F | IsFacet (P_seq j) F}.ncard ≤ {F | IsFacet P F}.ncard` for every `j`. -/
theorem exists_monotone_isSimplePolytope_iUnion_eq {P : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) :
    ∃ P_seq : ℕ → Set E,
      (∀ j, IsSimplePolytope (P_seq j)) ∧
      (∀ j, P_seq j ⊆ interior P) ∧
      (∀ j, P_seq j ⊆ interior (P_seq (j + 1))) ∧
      (⋃ j, P_seq j) = interior P ∧
      ∀ j, {F : Set E | IsFacet (P_seq j) F}.ncard ≤ {F : Set E | IsFacet P F}.ncard := by
  by_cases hN : Nontrivial E
  · obtain ⟨p₀, hp₀⟩ := hPint
    let P₀ : Set E := (-p₀) +ᵥ P
    have hP₀ : IsPolytope P₀ := by
      classical
      obtain ⟨S, rfl⟩ := hP; refine ⟨S.image (-p₀ + ·), ?_⟩
      rw [Finset.coe_image, show (fun x : E ↦ -p₀ + x) '' (S : Set E) = (-p₀) +ᵥ (S : Set E) by
        ext x; simp only [mem_image, mem_vadd_set, vadd_eq_add], convexHull_vadd]
    obtain ⟨S₀, hS₀_simp, hS₀_sub, hS₀_step, hS₀_union, hS₀_fac⟩ :=
      exists_monotone_isSimplePolytope_iUnion_eq_of_zero_mem_interior hP₀
        (zero_mem_interior_vadd_neg hp₀)
    refine ⟨fun j ↦ p₀ +ᵥ S₀ j, fun j ↦ (isSimplePolytope_vadd p₀ (S₀ j)).mpr (hS₀_simp j),
      fun j ↦ (Set.vadd_set_mono (hS₀_sub j)).trans_eq
        ((interior_vadd p₀ P₀).symm.trans (by simp [P₀, vadd_vadd])),
      fun j ↦ (Set.vadd_set_mono (hS₀_step j)).trans_eq (interior_vadd p₀ (S₀ (j + 1))).symm,
      ?_, fun j ↦ ?_⟩
    · rw [show (⋃ j, p₀ +ᵥ S₀ j) = p₀ +ᵥ ⋃ j, S₀ j from Set.ext fun z ↦ by
        simp only [mem_iUnion, mem_vadd_set]
        exact ⟨fun ⟨j, y, hy, hyz⟩ ↦ ⟨y, ⟨j, hy⟩, hyz⟩,
          fun ⟨y, ⟨j, hy⟩, hyz⟩ ↦ ⟨j, y, hy, hyz⟩⟩,
        hS₀_union, ← interior_vadd]; simp [P₀, vadd_vadd]
    · rw [ncard_facets_vadd p₀ (S₀ j), ← ncard_facets_vadd (-p₀) P]; exact hS₀_fac j
  · rw [not_nontrivial_iff_subsingleton] at hN; obtain ⟨p₀, hp₀⟩ := hPint
    have hint_eq : interior P = P :=
      Subset.antisymm interior_subset fun x _ ↦ Subsingleton.elim x p₀ ▸ hp₀
    have h0P : Module.finrank ℝ (vectorSpan ℝ P) = 0 := Submodule.finrank_eq_zero.mpr (by
      rw [eq_bot_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    have hsimpP : IsSimplePolytope P := ⟨hP, fun v _ ↦ by
      have hset : {F : Set E | IsFacet P F ∧ v ∈ F} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun F h ↦ by have := h.1.finrank_vectorSpan; omega
      rw [hset, h0P, Set.ncard_empty]⟩
    exact ⟨fun _ ↦ P, fun _ ↦ hsimpP, fun _ ↦ by rw [hint_eq],
      fun _ ↦ by rw [hint_eq], by rw [iUnion_const, hint_eq], fun _ ↦ le_rfl⟩

/-- **Facet-combination vertex bound for simple polytopes**: a simple polytope `P` with nonempty
interior has at most `Nat.choose {F | IsFacet P F}.ncard (Module.finrank ℝ E)` extreme points. -/
theorem IsSimplePolytope.ncard_extremePoints_le_choose_facets {P : Set E}
    (hP : IsSimplePolytope P) (hPint : (interior P).Nonempty) :
    (P.extremePoints ℝ).ncard ≤
      Nat.choose {F : Set E | IsFacet P F}.ncard (Module.finrank ℝ E) := by
  classical
  by_cases hN : Nontrivial E
  · obtain ⟨p₀, hp₀⟩ := hPint
    let Q : Set E := (-p₀) +ᵥ P
    have hQ_simp : IsSimplePolytope Q := (isSimplePolytope_vadd (-p₀) P).mpr hP
    have h0Q : (0 : E) ∈ interior Q := zero_mem_interior_vadd_neg hp₀
    obtain ⟨hQ'_poly, h0Q', hQ''⟩ :=
      isPolytope_oneSidedPolar_of_zero_mem_interior hQ_simp.isPolytope h0Q
    let Q' : Set E := InnerProductSpace.oneSidedPolar Q
    have hQ'_simplicial : IsSimplicialPolytope Q' :=
      (isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope hQ_simp.isPolytope h0Q).mpr hQ_simp
    have hcard_P_ext : (P.extremePoints ℝ).ncard = {F' : Set E | IsFacet Q' F'}.ncard := by
      rw [← ncard_extremePoints_vadd (-p₀) P,
        ncard_facets_eq_ncard_extremePoints_oneSidedPolar hQ'_poly h0Q', hQ'']
    let V' : Finset E := hQ'_poly.extremePoints_finite.toFinset
    have hV'coe : (V' : Set E) = Q'.extremePoints ℝ := hQ'_poly.extremePoints_finite.coe_toFinset
    have hcard_P_fac : {F : Set E | IsFacet P F}.ncard = V'.card := by
      rw [← ncard_facets_vadd (-p₀) P,
        ncard_facets_eq_ncard_extremePoints_oneSidedPolar hQ_simp.isPolytope h0Q,
        Set.ncard_eq_toFinset_card _ hQ'_poly.extremePoints_finite]
    let n : ℕ := Module.finrank ℝ E
    have hdimQ' : Module.finrank ℝ (vectorSpan ℝ Q') = n := by
      rw [← direction_affineSpan, eq_top_iff.mpr
        ((isOpen_interior.affineSpan_eq_top ⟨0, h0Q'⟩).symm.le.trans
          (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]
    let φ : Set E → Finset E := fun F' ↦ V'.filter (· ∈ F')
    have hφ_coe {F' : Set E} (hF' : IsFace Q' F') :
        ((φ F' : Finset E) : Set E) = F'.extremePoints ℝ := by
      rw [hF'.extremePoints_eq]; ext z; simp [φ, ← hV'coe]
    have hφ_mem {F' : Set E} (hF' : IsFacet Q' F') : φ F' ∈ V'.powersetCard n := by
      rw [Finset.mem_powersetCard]; refine ⟨Finset.filter_subset _ V', ?_⟩
      have hnc := hQ'_simplicial.ncard_extremePoints_of_isFacet hF'
      have hdim_fac := hF'.finrank_vectorSpan; rw [hdimQ'] at hdim_fac
      rw [← hφ_coe hF'.isFace, Set.ncard_coe_finset] at hnc; omega
    have hφ_inj : Set.InjOn φ {F' : Set E | IsFacet Q' F'} := fun F₁ hF₁ F₂ hF₂ heq ↦ by
      rw [(hQ'_poly.of_isFace hF₁.isFace).convexHull_extremePoints,
        (hQ'_poly.of_isFace hF₂.isFace).convexHull_extremePoints, ← hφ_coe hF₁.isFace,
        ← hφ_coe hF₂.isFace, heq]
    have hsub_img : φ '' {F' : Set E | IsFacet Q' F'} ⊆ (V'.powersetCard n : Set (Finset E)) := by
      rintro _ ⟨F', hF', rfl⟩; exact hφ_mem hF'
    rw [hcard_P_ext, hcard_P_fac, ← hφ_inj.ncard_image]
    exact (Set.ncard_le_ncard hsub_img (Finset.finite_toSet _)).trans_eq
      ((Set.ncard_coe_finset _).trans (Finset.card_powersetCard n V'))
  · rw [not_nontrivial_iff_subsingleton] at hN
    rw [Module.finrank_zero_iff.mpr hN, Nat.choose_zero_right]
    obtain ⟨p₀, -⟩ := hPint
    exact (Set.ncard_le_ncard (fun x _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x p₀))
      (finite_singleton p₀)).trans_eq (Set.ncard_singleton p₀)

end SimpleExhaustion

/-! ### 6. Local and finite parallelepiped coverings of simple polytopes -/

section ParallelepipedCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma interior_halfspace_eq {u : E} (hu : ‖u‖ = 1) (c : ℝ) :
    interior {z : E | ⟪z, u⟫ ≤ c} = {z : E | ⟪z, u⟫ < c} := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal (fun _ (h : _ < _) ↦ h.le)
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem : z + (r / 2) • u ∈ {w : E | ⟪w, u⟫ ≤ c} := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul (r / 2) u,
      Real.norm_of_nonneg (half_pos hr).le, hu, mul_one]
    exact half_lt_self hr
  change ⟪z + (r / 2) • u, u⟫ ≤ c at hmem
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
    mul_one] at hmem
  change ⟪z, u⟫ < c; linarith

omit [FiniteDimensional ℝ E] in
private lemma gap_pos_of_notMem_facet {P : Set E} {u : {F : Set E // IsFacet P F} → E}
    {c : {F : Set E // IsFacet P F} → ℝ}
    (hu_supp : ∀ F, F.1 = supportFaceSet P (u F))
    (hP_inter : P = ⋂ F : {F : Set E // IsFacet P F}, {z : E | ⟪z, u F⟫ ≤ c F})
    {p : E} (hp : p ∈ P) {F : {F : Set E // IsFacet P F}} (hnot : p ∉ F.1) :
    0 < c F - ⟪p, u F⟫ := by
  have hple : ⟪p, u F⟫ ≤ c F := by rw [hP_inter, mem_iInter] at hp; exact hp F
  refine sub_pos.mpr (lt_of_le_of_ne hple fun heq ↦ hnot ?_)
  rw [hu_supp F, mem_supportFaceSet_iff]
  exact ⟨hp, fun y hyP ↦ by rw [heq]; rw [hP_inter, mem_iInter] at hyP; exact hyP F⟩

omit [FiniteDimensional ℝ E] in
private lemma linearIndependent_active_facet_normals {P : Set E} (hP : IsSimplePolytope P)
    (hPint : (interior P).Nonempty) {u : {F : Set E // IsFacet P F} → E}
    {c : {F : Set E // IsFacet P F} → ℝ}
    (hu_spec : ∀ F, ‖u F‖ = 1 ∧ u F ∈ normalCone P F.1 ∧ F.1 = supportFaceSet P (u F) ∧
      ∀ y ∈ F.1, ⟪y, u F⟫ = c F)
    (hP_inter : P = ⋂ F : {F : Set E // IsFacet P F}, {z : E | ⟪z, u F⟫ ≤ c F})
    {x : E} (hx : x ∈ P) :
    LinearIndependent ℝ (fun a : {F : {F : Set E // IsFacet P F} // x ∈ F.1} ↦ u a.1) := by
  classical
  have hfin_sub : Finite {F : Set E // IsFacet P F} := hP.isPolytope.finite_facets.to_subtype
  let _ : Fintype {F : Set E // IsFacet P F} := Fintype.ofFinite _
  let M : Set E := minimalFace P x
  have hM_face : IsFace P M := isFace_minimalFace hP.isPolytope hx
  have hM_poly : IsPolytope M := hP.isPolytope.of_isFace hM_face
  have hM_ext_ne : (M.extremePoints ℝ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    refine (minimalFace_nonempty P x).ne_empty ?_
    change M = ∅; rw [hM_poly.convexHull_extremePoints, h, convexHull_empty]
  obtain ⟨v, hvM_ext⟩ := hM_ext_ne
  have hv_ext : v ∈ P.extremePoints ℝ := (hM_face.extremePoints_eq ▸ hvM_ext).1
  have hvM : v ∈ M := (hM_face.extremePoints_eq ▸ hvM_ext).2
  have hvP : v ∈ P := hM_face.subset hvM
  let ActV := {F : {F : Set E // IsFacet P F} // v ∈ F.1}
  have hcard_ActV : Fintype.card ActV = Module.finrank ℝ E := by
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [← direction_affineSpan, eq_top_iff.mpr
        ((isOpen_interior.affineSpan_eq_top hPint).symm.le.trans
          (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]
    have hbij : {F : Set E | IsFacet P F ∧ v ∈ F} = (fun a : ActV ↦ a.1.1) '' Set.univ := by
      ext F; simp only [mem_ofPred_eq, mem_image, mem_univ, true_and, Subtype.exists, ActV]
      exact ⟨fun ⟨hF, hvF⟩ ↦ ⟨F, hF, hvF, rfl⟩, fun ⟨_, hF, hvF, rfl⟩ ↦ ⟨hF, hvF⟩⟩
    have hinj : Set.InjOn (fun a : ActV ↦ a.1.1) Set.univ :=
      fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hdeg := hP.2 v hv_ext
    rwa [hdimP, hbij, hinj.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card] at hdeg
  let Φ : E →ₗ[ℝ] (ActV → ℝ) :=
    { toFun := fun w a ↦ ⟪w, u a.1⟫
      map_add' := fun w₁ w₂ ↦ funext fun a ↦ inner_add_left w₁ w₂ (u a.1)
      map_smul' := fun r w ↦ funext fun a ↦ real_inner_smul_left w (u a.1) r }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hw_act (a : ActV) : ⟪w, u a.1⟫ = 0 := congr_fun hw a
    let Inact : Finset {F : Set E // IsFacet P F} := Finset.univ.filter fun F ↦ v ∉ F.1
    have hgap (F : {F : Set E // IsFacet P F}) (hF : F ∈ Inact) : 0 < c F - ⟪v, u F⟫ :=
      gap_pos_of_notMem_facet (fun G ↦ (hu_spec G).2.2.1) hP_inter hvP (Finset.mem_filter.mp hF).2
    have hterm_nn : ∀ F ∈ Inact, 0 ≤ |⟪w, u F⟫| / (c F - ⟪v, u F⟫) := fun F hF ↦
      div_nonneg (abs_nonneg _) (hgap F hF).le
    let M_sum : ℝ := 1 + ∑ F ∈ Inact, |⟪w, u F⟫| / (c F - ⟪v, u F⟫)
    have hM_pos : 0 < M_sum := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
    let ε : ℝ := M_sum⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr hM_pos
    have hpm_mem (sgn : ℝ) (hsgn : |sgn| = 1) : v + (sgn * ε) • w ∈ P := by
      rw [hP_inter, mem_iInter]; intro F; change ⟪v + (sgn * ε) • w, u F⟫ ≤ c F
      rw [inner_add_left, real_inner_smul_left]
      by_cases hvF : v ∈ F.1
      · rw [(hu_spec F).2.2.2 v hvF, hw_act ⟨F, hvF⟩, mul_zero, add_zero]
      · have hFin : F ∈ Inact := Finset.mem_filter.mpr ⟨Finset.mem_univ F, hvF⟩
        have hsingle : |⟪w, u F⟫| / (c F - ⟪v, u F⟫) ≤ M_sum := by
          have := Finset.single_le_sum hterm_nn hFin; dsimp [M_sum]; linarith
        have hmul : ε * |⟪w, u F⟫| ≤ c F - ⟪v, u F⟫ := by
          rw [inv_mul_le_iff₀ hM_pos]; rwa [div_le_iff₀ (hgap F hFin)] at hsingle
        have habs : sgn * ε * ⟪w, u F⟫ ≤ ε * |⟪w, u F⟫| :=
          (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos])
        linarith
    have heq_v := hv_ext.2 (by simpa using hpm_mem 1 (by norm_num))
      (by simpa [sub_eq_add_neg, neg_smul] using hpm_mem (-1) (by norm_num))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    exact (smul_eq_zero.mp (add_eq_left.mp heq_v)).resolve_left hε_pos.ne'
  let Φ_equiv : E ≃ₗ[ℝ] (ActV → ℝ) :=
    LinearEquiv.ofInjective Φ hΦ_inj |>.trans <| LinearEquiv.ofTop (LinearMap.range Φ) <|
      Submodule.eq_top_of_finrank_eq <| by
        rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_fintype_fun_eq_card, hcard_ActV]
  have hind_v : LinearIndependent ℝ (fun a : ActV ↦ u a.1) := by
    rw [Fintype.linearIndependent_iff]; intro g hg a
    let e_a : ActV → ℝ := Pi.single a 1
    have h := congrArg (fun z : E ↦ ⟪Φ_equiv.symm e_a, z⟫) hg
    simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h
    have hval (b : ActV) : ⟪Φ_equiv.symm e_a, u b.1⟫ = e_a b :=
      congr_fun (Φ_equiv.apply_symm_apply e_a) b
    simp_rw [hval] at h
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [e_a, Pi.single_eq_of_ne hb]) (by simp)] at h
    simpa [e_a] using h
  exact hind_v.comp (fun (a : {F : {F : Set E // IsFacet P F} // x ∈ F.1}) ↦
    (⟨a.1, minimalFace_subset a.1.2.isFace a.2 hvM⟩ : ActV))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- **Local parallelepiped chart of a simple polytope**: for a simple polytope `P` with nonempty
interior and every point `x ∈ P`, there exist affine equivalences
`T S : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E` such that
`x ∈ T '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2) (1 / 2))` and
`interior P ∩ T '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1) 1) =
  S '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2) (1 / 2))`. -/
theorem IsSimplePolytope.exists_face_local_parallelepiped {P : Set E}
    (hP : IsSimplePolytope P) (hPint : (interior P).Nonempty) {x : E} (hx : x ∈ P) :
    ∃ T S : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E,
      x ∈ T '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
      interior P ∩ (T '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1)) =
        S '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨u, c, hu_spec, hP_inter⟩ := hP.isPolytope.eq_iInter_facet_halfspace hPint
  have hfin_sub : Finite {F : Set E // IsFacet P F} := hP.isPolytope.finite_facets.to_subtype
  let _ : Fintype {F : Set E // IsFacet P F} := Fintype.ofFinite _
  have hint_P_iff (z : E) : z ∈ interior P ↔ ∀ F, ⟪z, u F⟫ < c F := by
    conv_lhs => rw [hP_inter]
    rw [interior_iInter_of_finite, mem_iInter]
    exact forall_congr' fun F ↦ by rw [interior_halfspace_eq (hu_spec F).1 (c F)]; rfl
  let ActX := {F : {F : Set E // IsFacet P F} // x ∈ F.1}
  have hind_act : LinearIndependent ℝ (fun a : ActX ↦ u a.1) :=
    linearIndependent_active_facet_normals hP hPint hu_spec hP_inter hx
  let k : ℕ := Fintype.card ActX
  let e_act : Fin k ≃ ActX := (Fintype.equivFin ActX).symm
  let u_act : Fin k → E := fun j ↦ u (e_act j).1
  have hu_ind : LinearIndependent ℝ u_act := hind_act.comp e_act e_act.injective
  let U_sub : Submodule ℝ E := Submodule.span ℝ (Set.range u_act)
  have hdimU : Module.finrank ℝ U_sub = k := by rw [finrank_span_eq_card hu_ind, Fintype.card_fin]
  let W_sub : Submodule ℝ E := U_subᗮ
  have hsum_dim : k + Module.finrank ℝ W_sub = n :=
    hdimU ▸ Submodule.finrank_add_finrank_orthogonal U_sub
  have hk_le : k ≤ n := Nat.le.intro hsum_dim
  let bW : Module.Basis (Fin (n - k)) ℝ W_sub := Module.finBasisOfFinrankEq ℝ W_sub (by omega)
  let b : Fin n → E := fun i ↦
    if h : i.1 < k then u_act ⟨i.1, h⟩ else (bW ⟨i.1 - k, by omega⟩ : E)
  let ψ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun i ↦ ⟪w, b i⟫)
      map_add' := fun w₁ w₂ ↦ by ext i; exact inner_add_left w₁ w₂ (b i)
      map_smul' := fun r w ↦ by ext i; exact real_inner_smul_left w (b i) r }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hw_bi (i : Fin n) : ⟪w, b i⟫ = 0 := congrArg (fun f ↦ f.ofLp i) hw
    have hwW : w ∈ W_sub := by
      rw [Submodule.mem_orthogonal]; intro z hz
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a₁ a₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun r a₁ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hz
      obtain ⟨j, rfl⟩ := hy
      let i : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩
      have hbi : b i = u_act j := by simp only [b, i, j.2, ↓reduceDIte]
      rw [real_inner_comm, ← hbi]; exact hw_bi i
    have hw_bW (m : Fin (n - k)) : ⟪(⟨w, hwW⟩ : W_sub), bW m⟫ = 0 := by
      let i : Fin n := ⟨k + m.1, by omega⟩
      have hnot : ¬ i.1 < k := by dsimp [i]; omega
      have hbi : b i = (bW m : E) := by
        simp only [b, i, hnot, ↓reduceDIte]; congr 2; ext; dsimp; omega
      change ⟪w, (bW m : E)⟫ = 0; rw [← hbi]; exact hw_bi i
    have hself : ⟪(⟨w, hwW⟩ : W_sub), ⟨w, hwW⟩⟫ = 0 := by
      conv_lhs => rhs; rw [← bW.sum_repr ⟨w, hwW⟩]
      rw [inner_sum]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [real_inner_smul_right, hw_bW m, mul_zero]
    exact congrArg Subtype.val (inner_self_eq_zero.mp hself)
  let ψ_equiv : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofInjective ψ hψ_inj |>.trans <| LinearEquiv.ofTop (LinearMap.range ψ) <|
      Submodule.eq_top_of_finrank_eq <| by
        rw [LinearMap.finrank_range_of_inj hψ_inj, finrank_euclideanSpace_fin]
  have hψe_apply (w : E) (i : Fin n) : ψ_equiv w i = ⟪w, b i⟫ := rfl
  let e_std := EuclideanSpace.basisFun (Fin n) ℝ
  let M_norm : ℝ := 1 + ∑ i : Fin n, ‖ψ_equiv.symm (e_std i)‖
  have hM_pos : 0 < M_norm := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  have hnorm_symm (t : EuclideanSpace ℝ (Fin n)) (ht : ∀ i : Fin n, |t i| < 1) :
      ‖ψ_equiv.symm t‖ < M_norm := by
    conv_lhs => rw [← e_std.sum_repr t, map_sum]
    calc ‖∑ i : Fin n, ψ_equiv.symm (t i • e_std i)‖
        ≤ ∑ i : Fin n, ‖ψ_equiv.symm (t i • e_std i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |t i| * ‖ψ_equiv.symm (e_std i)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, 1 * ‖ψ_equiv.symm (e_std i)‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ht i).le (norm_nonneg _)
      _ < M_norm := by simp only [one_mul, M_norm]; linarith
  let InactX : Finset {F : Set E // IsFacet P F} := Finset.univ.filter fun F ↦ x ∉ F.1
  have hgap_x (F : {F : Set E // IsFacet P F}) (hF : F ∈ InactX) : 0 < c F - ⟪x, u F⟫ :=
    gap_pos_of_notMem_facet (fun G ↦ (hu_spec G).2.2.1) hP_inter hx (Finset.mem_filter.mp hF).2
  have hterm_nn : ∀ F ∈ InactX, 0 ≤ M_norm / (c F - ⟪x, u F⟫) := fun F hF ↦
    div_nonneg hM_pos.le (hgap_x F hF).le
  let R_inv : ℝ := 1 + ∑ F ∈ InactX, M_norm / (c F - ⟪x, u F⟫)
  have hR_pos : 0 < R_inv := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
  let r : ℝ := R_inv⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hR_pos
  let T_lin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) r hr_pos.ne').trans ψ_equiv.symm
  let T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] E :=
    T_lin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x)
  have hT_apply (t : EuclideanSpace ℝ (Fin n)) : T t = x + r • ψ_equiv.symm t := by
    change T_lin t +ᵥ x = x + r • ψ_equiv.symm t; simp [T_lin, vadd_eq_add, add_comm]
  let D_lin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun s ↦ WithLp.toLp 2 (fun i ↦ (if i.1 < k then (1 : ℝ) else 2) * s.ofLp i)
      map_add' := fun s₁ s₂ ↦ by ext i; exact mul_add _ _ _
      map_smul' := fun a s ↦ by ext i; exact mul_left_comm _ _ _
      invFun := fun t ↦ WithLp.toLp 2 (fun i ↦ (if i.1 < k then (1 : ℝ) else 1 / 2) * t.ofLp i)
      left_inv := fun s ↦ by ext i; dsimp; split_ifs <;> ring
      right_inv := fun t ↦ by ext i; dsimp; split_ifs <;> ring }
  let v_shift : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ if i.1 < k then (-1 / 2 : ℝ) else 0)
  let A_box : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    D_lin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v_shift)
  let S : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] E := A_box.trans T
  let In : Set (EuclideanSpace ℝ (Fin n)) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  refine ⟨T, S, ⟨0, fun _ _ ↦ by change (-1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2; norm_num,
    by rw [hT_apply, map_zero, smul_zero, add_zero]⟩, ?_⟩
  ext z; obtain ⟨t, rfl⟩ := T.surjective z
  have hS_img : S '' In = T '' (A_box '' In) := by rw [← Set.image_comp]; rfl
  rw [hS_img, mem_inter_iff, T.injective.mem_set_image, T.injective.mem_set_image, hint_P_iff]
  have hA_mem : t ∈ A_box '' In ↔
      ∀ i : Fin n, if i.1 < k then -1 < t i ∧ t i < 0 else -1 < t i ∧ t i < 1 := by
    rw [show t ∈ A_box '' In ↔ A_box.symm t ∈ In from
      ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ (A_box.symm_apply_apply s).symm ▸ hs,
       fun ht ↦ ⟨A_box.symm t, ht, A_box.apply_symm_apply t⟩⟩]
    have hsymm_i (i : Fin n) :
        (A_box.symm t).ofLp i = if i.1 < k then t i + 1 / 2 else (1 / 2) * t i := by
      have hi : (D_lin (A_box.symm t)).ofLp i + v_shift.ofLp i = t.ofLp i :=
        congrArg (fun f : EuclideanSpace ℝ (Fin n) ↦ f.ofLp i) (A_box.apply_symm_apply t)
      change (if i.1 < k then (1 : ℝ) else 2) * (A_box.symm t).ofLp i +
        (if i.1 < k then (-1 / 2 : ℝ) else 0) = t i at hi
      split_ifs at hi ⊢ <;> linarith
    change (∀ i : Fin n, i ∈ Set.univ →
        -1 / 2 < (A_box.symm t).ofLp i ∧ (A_box.symm t).ofLp i < 1 / 2) ↔ _
    simp only [mem_univ, forall_true_left, hsymm_i]
    exact forall_congr' fun i ↦ by
      split_ifs <;> exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hA_mem]
  change (∀ F, ⟪T t, u F⟫ < c F) ∧ (∀ i : Fin n, i ∈ Set.univ → -1 < t.ofLp i ∧ t.ofLp i < 1) ↔ _
  simp only [mem_univ, forall_true_left]
  constructor
  · rintro ⟨hfac, hbox⟩ i
    split_ifs with hik
    · refine ⟨(hbox i).1, ?_⟩
      let F := (e_act ⟨i.1, hik⟩).1
      have hbi : b i = u F := by simp only [b, hik, ↓reduceDIte, u_act, F]
      have hlt := hfac F
      rw [hT_apply, inner_add_left, (hu_spec F).2.2.2 x (e_act ⟨i.1, hik⟩).2,
        real_inner_smul_left, ← hbi, ← hψe_apply, ψ_equiv.apply_symm_apply] at hlt
      change c F + r * t.ofLp i < c F at hlt; nlinarith
    · exact hbox i
  · intro ht
    have hbox (i : Fin n) : -1 < t.ofLp i ∧ t.ofLp i < 1 := by
      have hti := ht i; split_ifs at hti; exacts [⟨hti.1, by linarith [hti.2]⟩, hti]
    refine ⟨fun F ↦ ?_, hbox⟩
    by_cases hxF : x ∈ F.1
    · let j : Fin k := e_act.symm ⟨F, hxF⟩
      let i : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩
      have hik : i.1 < k := j.2
      have hbi : b i = u F := by
        simp only [b, i, j.2, ↓reduceDIte, u_act, Fin.eta, j, Equiv.apply_symm_apply]
      have hti := ht i; simp only [hik, ↓reduceIte] at hti
      rw [hT_apply, inner_add_left, (hu_spec F).2.2.2 x hxF, real_inner_smul_left, ← hbi,
        ← hψe_apply, ψ_equiv.apply_symm_apply]
      nlinarith [hti.2]
    · have hFin : F ∈ InactX := Finset.mem_filter.mpr ⟨Finset.mem_univ F, hxF⟩
      have hsingle : M_norm / (c F - ⟪x, u F⟫) ≤ R_inv := by
        have := Finset.single_le_sum hterm_nn hFin; dsimp [R_inv]; linarith
      have hrm : r * M_norm ≤ c F - ⟪x, u F⟫ := by
        rw [inv_mul_le_iff₀ hR_pos]; rwa [div_le_iff₀ (hgap_x F hFin)] at hsingle
      have hnorm_t : ‖ψ_equiv.symm t‖ < M_norm := hnorm_symm t fun i ↦ abs_lt.mpr (hbox i)
      rw [hT_apply, inner_add_left]
      have hcs : ⟪r • ψ_equiv.symm t, u F⟫ ≤ r * ‖ψ_equiv.symm t‖ :=
        (real_inner_le_norm _ _).trans_eq <| by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, (hu_spec F).1, mul_one]
      nlinarith

/-- **Finite open parallelepiped cover of a simple polytope**: every simple polytope `P` with
nonempty interior admits a finite family of affine equivalences
`T, S : Fin m → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E` such that the open half-size
parallelepipeds `T j '' (WithLp.ofLp ⁻¹' (-1/2, 1/2)^n)` cover `P` and each enlarged intersection
`interior P ∩ T j '' (WithLp.ofLp ⁻¹' (-1, 1)^n)` equals the open parallelepiped
`S j '' (WithLp.ofLp ⁻¹' (-1/2, 1/2)^n)`. -/
theorem IsSimplePolytope.exists_finite_parallelepiped_cover {P : Set E}
    (hP : IsSimplePolytope P) (hPint : (interior P).Nonempty) :
    ∃ (m : ℕ) (T S : Fin m → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ᵃ[ℝ] E),
      P ⊆ ⋃ j : Fin m, T j ''
        (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
      ∀ j : Fin m,
        interior P ∩ (T j '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1)) =
          S j '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  let In : Set (EuclideanSpace ℝ (Fin n)) :=
    WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hIn_open : IsOpen In :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  have himg_open (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] E) : IsOpen (A '' In) := by
    rw [show A '' In = A.symm ⁻¹' In from Set.ext fun z ↦
      ⟨fun ⟨t, ht, htz⟩ ↦ by change A.symm z ∈ In; rw [← htz, A.symm_apply_apply]; exact ht,
       fun hz ↦ ⟨A.symm z, hz, A.apply_symm_apply z⟩⟩]
    exact hIn_open.preimage A.symm.toAffineMap.continuous_of_finiteDimensional
  choose Tx Sx hTx_mem hTSx_eq using fun x : P ↦
    IsSimplePolytope.exists_face_local_parallelepiped hP hPint x.2
  obtain ⟨s, hs_cov⟩ := hP.isPolytope.isCompact.elim_nhds_subcover'
    (fun x hx ↦ Tx ⟨x, hx⟩ '' In)
    (fun x hx ↦ (himg_open (Tx ⟨x, hx⟩)).mem_nhds (hTx_mem ⟨x, hx⟩))
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun j ↦ Tx (e j).1, fun j ↦ Sx (e j).1, fun x hx ↦ ?_, fun j ↦ hTSx_eq (e j).1⟩
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
  refine mem_iUnion.mpr ⟨e.symm ⟨y, hys⟩, ?_⟩
  dsimp only; rw [Equiv.apply_symm_apply]; exact hxy

end ParallelepipedCover

/-! ### 7. Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma zero_mem_interior_symmUnitCube' (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (symmUnitCube n) :=
  mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans
    (closedBall_subset_symmUnitCube n), Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: the vector `(-1, -1)` lies in the interior
support cone of `symmUnitCube 2` at the corner `(1, 1)`. -/
theorem mem_interiorSupportCone_symmUnitCube_two :
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈
      interiorSupportCone (symmUnitCube 2) (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) :=
  ⟨1, zero_lt_one, 0, zero_mem_interior_symmUnitCube' 2, by ext i; simp⟩

/-- Negative witness in `EuclideanSpace ℝ (Fin 2)`: the outward vector `(1, 1)` does not belong to
`supportCone (symmUnitCube 2)` at the corner `(1, 1)`. -/
theorem not_mem_supportCone_symmUnitCube_two :
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) ∉
      supportCone (symmUnitCube 2) (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) := by
  rintro ⟨t, ht, y, hy, heq⟩
  have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦ f.ofLp 0) heq
  change (1 : ℝ) = t * (y 0 - 1) at h0
  nlinarith [(abs_le.mp ((mem_symmUnitCube_iff.mp hy) 0)).2]

/-- Concrete `[Nontrivial]` witness in `EuclideanSpace ℝ (Fin 3)`: the non-simplicial simple cube
`symmUnitCube 3` contains `0` in its interior and admits a decreasing simplicial polytope
approximation, an increasing simple polytope interior exhaustion, and a finite local parallelepiped
covering. -/
theorem exists_simplicial_and_simple_approx_symmUnitCube_three :
    let P := symmUnitCube 3
    IsSimplePolytope P ∧ ¬ IsSimplicialPolytope P ∧
      (∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin 3)),
        (∀ j, IsSimplicialPolytope (Q j)) ∧ (∀ j, P ⊆ interior (Q j)) ∧ (⋂ j, Q j) = P) ∧
      (∃ P_seq : ℕ → Set (EuclideanSpace ℝ (Fin 3)),
        (∀ j, IsSimplePolytope (P_seq j)) ∧ (⋃ j, P_seq j) = interior P) ∧
      (∃ (m : ℕ) (T S : Fin m →
          EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ≃ᵃ[ℝ]
            EuclideanSpace ℝ (Fin 3)),
        P ⊆ ⋃ j : Fin m, T j ''
          (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
        ∀ j : Fin m,
          interior P ∩ (T j '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1)) =
            S j '' (WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2))) := by
  have hsimp := isSimplePolytope_symmUnitCube_three
  have hnot := not_isSimplicialPolytope_symmUnitCube_three
  have hint : (interior (symmUnitCube 3)).Nonempty := ⟨0, zero_mem_interior_symmUnitCube' 3⟩
  obtain ⟨Q, hQ1, hQ2, -, hQ4, -⟩ :=
    exists_antitone_isSimplicialPolytope_iInter_eq hsimp.isPolytope hint
  obtain ⟨P_seq, hP1, -, -, hP4, -⟩ :=
    exists_monotone_isSimplePolytope_iUnion_eq hsimp.isPolytope hint
  exact ⟨hsimp, hnot, ⟨Q, hQ1, hQ2, hQ4⟩, ⟨P_seq, hP1, hP4⟩,
    IsSimplePolytope.exists_finite_parallelepiped_cover hsimp hint⟩

end Witnesses

end PaperLib.Convex
