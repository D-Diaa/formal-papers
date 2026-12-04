module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cone Ray Thresholds, Approximate Zariski Decompositions, and Jordan Splitting

In higher-dimensional birational and analytic positivity theory, exact surface Zariski
decompositions are replaced by ray thresholds along interior directions to the topological frontier
of closed pointed cones and Fujita--BDPP approximate Zariski decompositions with asymptotically
vanishing volume defect.

Working on canonical `PointedCone` and `Finsupp` carriers over topological and algebraic
`ℝ`-vector spaces, this module establishes:
1. **Pointed-cone ray thresholds and frontier attainment**: for a closed pointed cone `K` in a
   topological `ℝ`-vector space `E` and `a ∈ interior K` with `-a ∉ K`, `K.rayThreshold x a` has a
   nonempty lower-bounded threshold set (`PointedCone.rayThresholdSet_nonempty`,
   `PointedCone.bddBelow_rayThresholdSet`), characterizes interior ray shifts by strict inequality
   (`PointedCone.mem_interior_add_smul_iff`), attains `frontier K = K \ interior K`
   (`PointedCone.add_rayThreshold_smul_mem_frontier`), satisfies the three sign equivalences
   (`PointedCone.rayThreshold_le_zero_iff`, `PointedCone.rayThreshold_lt_zero_iff`,
   `PointedCone.rayThreshold_eq_zero_iff`), and obeys shift covariance, positive homogeneity, and
   subadditivity (`PointedCone.rayThreshold_add_smul`, `PointedCone.rayThreshold_smul`,
   `PointedCone.rayThreshold_add_le`).
2. **Jordan difference coefficients and ample-ray linear cancellation**: pointwise and `Finsupp`
   positive and negative Jordan difference coefficients (`AlgebraicGeometry.jordanPosCoeff`,
   `AlgebraicGeometry.jordanNegCoeff`, `AlgebraicGeometry.jordanPosFinsupp`,
   `AlgebraicGeometry.jordanNegFinsupp`), nonnegativity, exact difference recovery, support
   disjointness, and ample-ray cancellation (`AlgebraicGeometry.ample_ray_linear_combination`).
3. **Approximate Zariski decompositions and Teissier/quadratic orthogonality**:
   `AlgebraicGeometry.HasApproxZariskiDecompAt` and `AlgebraicGeometry.AdmitsApproxZariskiDecomp`,
   nef self-decompositions, membership in `closure (P_nef + P_psef)`, supremum volume recovery,
   quadratic orthogonality bounds (`AlgebraicGeometry.sq_le_mul_sub_of_forall_nonneg_quad_le`,
   `AlgebraicGeometry.sq_le_mul_sub_of_forall_unitInterval_quad_le`, and square-root corollaries),
   and explicit examples on `Fin 2 → ℝ`.

## Main declarations

- `PointedCone.rayThresholdSet`, `PointedCone.rayThreshold`,
  `PointedCone.rayThresholdSet_nonempty`, `PointedCone.bddBelow_rayThresholdSet`,
  `PointedCone.mem_interior_add_smul_iff`, `PointedCone.add_rayThreshold_smul_mem_frontier`,
  `PointedCone.rayThreshold_le_zero_iff`, `PointedCone.rayThreshold_lt_zero_iff`,
  `PointedCone.rayThreshold_eq_zero_iff`, `PointedCone.rayThreshold_add_smul`,
  `PointedCone.rayThreshold_smul`, `PointedCone.rayThreshold_add_le`.
- `AlgebraicGeometry.jordanPosCoeff`, `AlgebraicGeometry.jordanNegCoeff`,
  `AlgebraicGeometry.jordanPosFinsupp`, `AlgebraicGeometry.jordanNegFinsupp`,
  `AlgebraicGeometry.ample_ray_linear_combination`.
- `AlgebraicGeometry.HasApproxZariskiDecompAt`, `AlgebraicGeometry.AdmitsApproxZariskiDecomp`,
  `AlgebraicGeometry.sq_le_mul_sub_of_forall_nonneg_quad_le`,
  `AlgebraicGeometry.sq_le_mul_sub_of_forall_unitInterval_quad_le`,
  `AlgebraicGeometry.finTwoNefRayCone`, `AlgebraicGeometry.finTwoNefSliceVol`,
  `AlgebraicGeometry.exists_admitsApproxZariskiDecomp_fin_two`,
  `AlgebraicGeometry.exists_not_admitsApproxZariskiDecomp_fin_two`.
-/

public section

open Filter Set
open scoped Topology

/-! ### Part 1: Pointed-Cone Ray Thresholds and Topological Frontier Attainment -/

namespace PointedCone

section RayThresholdDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Real shifts `t` placing `x + t • a` inside the topological interior of a pointed cone `K`. -/
@[expose] def rayThresholdSet (K : PointedCone ℝ E) (x a : E) : Set ℝ :=
  {t : ℝ | x + t • a ∈ _root_.interior (K : Set E)}

/-- Definitional unfolding of `PointedCone.rayThresholdSet`. -/
theorem rayThresholdSet_def (K : PointedCone ℝ E) (x a : E) :
    K.rayThresholdSet x a = {t : ℝ | x + t • a ∈ _root_.interior (K : Set E)} := rfl

/-- Membership characterization for `PointedCone.rayThresholdSet`. -/
@[simp, grind =] theorem mem_rayThresholdSet_iff {K : PointedCone ℝ E} {x a : E} {t : ℝ} :
    t ∈ K.rayThresholdSet x a ↔ x + t • a ∈ _root_.interior (K : Set E) := Iff.rfl

/-- The **cone ray threshold** `τ_K(x, a) = sInf {t : ℝ | x + t • a ∈ interior K}`. -/
@[expose] noncomputable def rayThreshold (K : PointedCone ℝ E) (x a : E) : ℝ :=
  sInf (K.rayThresholdSet x a)

/-- Definitional unfolding of `PointedCone.rayThreshold`. -/
theorem rayThreshold_def (K : PointedCone ℝ E) (x a : E) :
    K.rayThreshold x a = sInf (K.rayThresholdSet x a) := rfl

end RayThresholdDefs

section RayThresholdAddAbsorption

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

private lemma add_mem_interior_cone {K : PointedCone ℝ E} {x y : E}
    (hx : x ∈ _root_.interior (K : Set E)) (hy : y ∈ K) :
    x + y ∈ _root_.interior (K : Set E) := by
  refine mem_interior.mpr ⟨(Homeomorph.addRight y) '' _root_.interior (K : Set E), ?_,
    (Homeomorph.addRight y).isOpenMap _ isOpen_interior, ⟨x, hx, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact K.add_mem (interior_subset hz) hy

/-- Upward ray absorption: if `s ∈ K.rayThresholdSet x a` and `s ≤ t`, then
`t ∈ K.rayThresholdSet x a`. -/
theorem rayThresholdSet_mem_of_le {K : PointedCone ℝ E} {x a : E}
    (ha : a ∈ _root_.interior (K : Set E)) {s t : ℝ}
    (hs : s ∈ K.rayThresholdSet x a) (hst : s ≤ t) :
    t ∈ K.rayThresholdSet x a := by
  rw [mem_rayThresholdSet_iff] at hs ⊢
  rw [show x + t • a = (x + s • a) + (t - s) • a by rw [sub_smul]; abel]
  exact add_mem_interior_cone hs (K.smul_mem (sub_nonneg.mpr hst) (interior_subset ha))

end RayThresholdAddAbsorption

section RayThresholdSMulHelper

private lemma smul_mem_interior_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {K : PointedCone ℝ E} {c : ℝ} (hc : 0 < c) {x : E}
    (hx : x ∈ _root_.interior (K : Set E)) :
    c • x ∈ _root_.interior (K : Set E) := by
  refine mem_interior.mpr ⟨(Homeomorph.smulOfNeZero c hc.ne') '' _root_.interior (K : Set E), ?_,
    (Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior, ⟨x, hx, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact K.smul_mem hc.le (interior_subset hz)

end RayThresholdSMulHelper

section RayThresholdTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

private lemma exists_pos_smul_add_mem_interior {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (v : E) :
    ∃ δ : ℝ, 0 < δ ∧ a + δ • v ∈ _root_.interior (K : Set E) := by
  have hopen : IsOpen ((fun s : ℝ ↦ a + s • v) ⁻¹' _root_.interior (K : Set E)) :=
    isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using ha)
  refine ⟨r / 2, half_pos hr, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

/-- For any `x, a : E`, `K.rayThresholdSet x a` is open in `ℝ`. -/
theorem isOpen_rayThresholdSet (K : PointedCone ℝ E) (x a : E) :
    IsOpen (K.rayThresholdSet x a) :=
  isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))

/-- **Nonemptiness of the ray threshold set**: if `a ∈ interior K`, `(K.rayThresholdSet x a)` is
nonempty for every `x : E`. -/
theorem rayThresholdSet_nonempty {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (x : E) :
    (K.rayThresholdSet x a).Nonempty := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_smul_add_mem_interior ha x
  refine ⟨δ⁻¹, ?_⟩
  have hscaled := smul_mem_interior_cone (inv_pos.mpr hδ) hmem
  rwa [mem_rayThresholdSet_iff, add_comm, ← inv_smul_smul₀ hδ.ne' x, ← smul_add]

/-- **Lower boundedness of the ray threshold set**: if `a ∈ interior K` and `-a ∉ K`, then
`K.rayThresholdSet x a` is bounded below in `ℝ` for every `x : E`. -/
theorem bddBelow_rayThresholdSet {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    BddBelow (K.rayThresholdSet x a) := by
  obtain ⟨δ, hδ, hneg⟩ := exists_pos_smul_add_mem_interior ha (-x)
  refine ⟨-δ⁻¹, fun t ht ↦ by_contra fun hlt ↦ ?_⟩
  push Not at hlt
  have hsum_neg : 1 + δ * t < 0 := by
    have hmul : δ * t < δ * (-δ⁻¹) := mul_lt_mul_of_pos_left hlt hδ
    rw [mul_neg, mul_inv_cancel₀ hδ.ne'] at hmul; linarith
  have hcomb : δ • (x + t • a) + (a + δ • (-x)) ∈ K :=
    K.add_mem (K.smul_mem hδ.le (interior_subset (mem_rayThresholdSet_iff.mp ht)))
      (interior_subset hneg)
  rw [show δ • (x + t • a) + (a + δ • (-x)) = (-(1 + δ * t)) • (-a) by
    rw [smul_add, smul_smul, smul_neg, neg_smul, smul_neg, neg_neg, add_smul, one_smul]; abel]
    at hcomb
  have hc_pos : 0 < -(1 + δ * t) := by linarith
  have hna_mem := K.smul_mem (inv_pos.mpr hc_pos).le hcomb
  rw [inv_smul_smul₀ hc_pos.ne'] at hna_mem
  exact hna hna_mem

/-- **Strict-inequality characterization of the cone interior along a ray**: for `a ∈ interior K`
with `-a ∉ K`, `x + t • a ∈ interior K ↔ K.rayThreshold x a < t`. -/
theorem mem_interior_add_smul_iff {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) (t : ℝ) :
    x + t • a ∈ _root_.interior (K : Set E) ↔ K.rayThreshold x a < t := by
  constructor
  · intro ht
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (K.isOpen_rayThresholdSet x a) t ht
    have hmem : t - r / 2 ∈ K.rayThresholdSet x a := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, show t - r / 2 - t = -(r / 2) by ring, abs_neg,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hle : K.rayThreshold x a ≤ t - r / 2 := csInf_le (bddBelow_rayThresholdSet ha hna x) hmem
    linarith
  · intro hlt
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (rayThresholdSet_nonempty ha x) hlt
    exact mem_rayThresholdSet_iff.mp (rayThresholdSet_mem_of_le ha hs hst.le)

/-- When `K` is closed, `a ∈ interior K`, and `-a ∉ K`, `x + K.rayThreshold x a • a ∈ K`. -/
theorem add_rayThreshold_smul_mem_cone {K : PointedCone ℝ E} (hK : IsClosed (K : Set E))
    {a : E} (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    x + K.rayThreshold x a • a ∈ K := by
  let τ : ℝ := K.rayThreshold x a
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift : Tendsto (fun k : ℕ ↦ τ + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 τ) := by
    simpa using (tendsto_const_nhds (x := τ)).add h0
  have hlim :
      Tendsto (fun k : ℕ ↦ x + (τ + (1 : ℝ) / ((k : ℝ) + 1)) • a) atTop (𝓝 (x + τ • a)) :=
    (tendsto_const_nhds (x := x)).add (hshift.smul (tendsto_const_nhds (x := a)))
  refine hK.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ interior_subset ?_)
  rw [mem_interior_add_smul_iff ha hna]
  exact lt_add_of_pos_right τ (by positivity)

/-- For `a ∈ interior K` and `-a ∉ K`, `x + K.rayThreshold x a • a ∉ interior K`. -/
theorem add_rayThreshold_smul_notMem_interior {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    x + K.rayThreshold x a • a ∉ _root_.interior (K : Set E) := by
  rw [mem_interior_add_smul_iff ha hna]
  exact lt_irrefl _

/-- **Frontier attainment of the cone ray threshold**: if `K` is closed, `a ∈ interior K`, and
`-a ∉ K`, then `x + K.rayThreshold x a • a ∈ frontier K`. -/
theorem add_rayThreshold_smul_mem_frontier {K : PointedCone ℝ E} (hK : IsClosed (K : Set E))
    {a : E} (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    x + K.rayThreshold x a • a ∈ frontier (K : Set E) := by
  rw [hK.frontier_eq]
  exact ⟨add_rayThreshold_smul_mem_cone hK ha hna x,
    add_rayThreshold_smul_notMem_interior ha hna x⟩

/-- **Nonpositive threshold characterization**: `K.rayThreshold x a ≤ 0 ↔ x ∈ K`. -/
theorem rayThreshold_le_zero_iff {K : PointedCone ℝ E} (hK : IsClosed (K : Set E))
    {a : E} (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    K.rayThreshold x a ≤ 0 ↔ x ∈ K := by
  constructor
  · intro hle
    have hcomb : (x + K.rayThreshold x a • a) + (-K.rayThreshold x a) • a ∈ K :=
      K.add_mem (add_rayThreshold_smul_mem_cone hK ha hna x)
        (K.smul_mem (neg_nonneg.mpr hle) (interior_subset ha))
    rwa [neg_smul, add_neg_cancel_right] at hcomb
  · intro hx
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine csInf_le (bddBelow_rayThresholdSet ha hna x) ?_
    rw [mem_rayThresholdSet_iff, add_comm]
    exact add_mem_interior_cone (smul_mem_interior_cone hε ha) hx

/-- **Negative threshold characterization**: `K.rayThreshold x a < 0 ↔ x ∈ interior K`. -/
theorem rayThreshold_lt_zero_iff {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    K.rayThreshold x a < 0 ↔ x ∈ _root_.interior (K : Set E) := by
  simpa using (mem_interior_add_smul_iff ha hna x 0).symm

/-- **Zero threshold characterization**: `K.rayThreshold x a = 0 ↔ x ∈ frontier K`. -/
theorem rayThreshold_eq_zero_iff {K : PointedCone ℝ E} (hK : IsClosed (K : Set E))
    {a : E} (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    K.rayThreshold x a = 0 ↔ x ∈ frontier (K : Set E) := by
  rw [hK.frontier_eq, Set.mem_sdiff, SetLike.mem_coe,
    ← rayThreshold_le_zero_iff hK ha hna, ← rayThreshold_lt_zero_iff ha hna]
  exact ⟨fun h0 ↦ ⟨h0.le, h0.not_lt⟩, fun ⟨hle, hnlt⟩ ↦ le_antisymm hle (not_lt.mp hnlt)⟩

/-- **Positive threshold characterization**: `0 < K.rayThreshold x a ↔ x ∉ K`. -/
theorem rayThreshold_pos_iff {K : PointedCone ℝ E} (hK : IsClosed (K : Set E))
    {a : E} (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) :
    0 < K.rayThreshold x a ↔ x ∉ K := by
  rw [← not_le, rayThreshold_le_zero_iff hK ha hna]

/-- **Shift covariance**: `K.rayThreshold (x + s • a) a = K.rayThreshold x a - s`. -/
theorem rayThreshold_add_smul {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x : E) (s : ℝ) :
    K.rayThreshold (x + s • a) a = K.rayThreshold x a - s := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [← not_lt, ← not_lt]
  refine not_congr ?_
  rw [← mem_interior_add_smul_iff ha hna, sub_lt_iff_lt_add',
    ← mem_interior_add_smul_iff ha hna, add_assoc, ← add_smul, add_comm s c]

/-- At the origin `0 : E`, `K.rayThreshold 0 a = 0`. -/
@[simp] theorem rayThreshold_zero {K : PointedCone ℝ E} (hK : IsClosed (K : Set E))
    {a : E} (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) :
    K.rayThreshold 0 a = 0 := by
  rw [rayThreshold_eq_zero_iff hK ha hna, hK.frontier_eq]
  refine ⟨K.zero_mem, fun h0_int ↦ ?_⟩
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_smul_add_mem_interior h0_int (-a)
  rw [zero_add, smul_neg] at hmem
  have hna_mem := K.smul_mem (inv_pos.mpr hδ).le (interior_subset hmem)
  rw [smul_neg, inv_smul_smul₀ hδ.ne'] at hna_mem
  exact hna hna_mem

/-- Evaluating `K.rayThreshold` at the reference direction `a` itself gives `-1`. -/
theorem rayThreshold_self {K : PointedCone ℝ E} (hK : IsClosed (K : Set E))
    {a : E} (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) :
    K.rayThreshold a a = -1 := by
  have h := rayThreshold_add_smul ha hna 0 1
  rwa [zero_add, one_smul, rayThreshold_zero hK ha hna, zero_sub] at h

/-- **Positive homogeneity**: for `0 < r`, `K.rayThreshold (r • x) a = r * K.rayThreshold x a`. -/
theorem rayThreshold_smul {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) {r : ℝ} (hr : 0 < r) (x : E) :
    K.rayThreshold (r • x) a = r * K.rayThreshold x a := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [← not_lt, ← not_lt]
  refine not_congr ?_
  have hdiv : r * K.rayThreshold x a < c ↔ K.rayThreshold x a < r⁻¹ * c :=
    ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hr.ne'] using mul_lt_mul_of_pos_left h (inv_pos.mpr hr),
      fun h ↦ by simpa [mul_inv_cancel_left₀ hr.ne'] using mul_lt_mul_of_pos_left h hr⟩
  rw [← mem_interior_add_smul_iff ha hna, hdiv, ← mem_interior_add_smul_iff ha hna]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hscaled := smul_mem_interior_cone (inv_pos.mpr hr) h
    rwa [smul_add, inv_smul_smul₀ hr.ne', smul_smul] at hscaled
  · have hscaled := smul_mem_interior_cone hr h
    rwa [smul_add, smul_smul, mul_inv_cancel_left₀ hr.ne'] at hscaled

/-- Nonnegative homogeneity: for `0 ≤ r` and closed `K`,
`K.rayThreshold (r • x) a = r * K.rayThreshold x a`. -/
theorem rayThreshold_nonneg_smul {K : PointedCone ℝ E} (hK : IsClosed (K : Set E)) {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    K.rayThreshold (r • x) a = r * K.rayThreshold x a := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [rayThreshold_zero hK ha hna]
  · exact rayThreshold_smul ha hna hr_pos x

/-- **Subadditivity**: `K.rayThreshold (x + y) a ≤ K.rayThreshold x a + K.rayThreshold y a`. -/
theorem rayThreshold_add_le {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) (x y : E) :
    K.rayThreshold (x + y) a ≤ K.rayThreshold x a + K.rayThreshold y a := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hx_int : x + (K.rayThreshold x a + ε / 2) • a ∈ _root_.interior (K : Set E) :=
    (mem_interior_add_smul_iff ha hna x _).mpr (lt_add_of_pos_right _ (half_pos hε))
  have hy_int : y + (K.rayThreshold y a + ε / 2) • a ∈ _root_.interior (K : Set E) :=
    (mem_interior_add_smul_iff ha hna y _).mpr (lt_add_of_pos_right _ (half_pos hε))
  have hsum_int :
      (x + y) + (K.rayThreshold x a + K.rayThreshold y a + ε) • a ∈
        _root_.interior (K : Set E) := by
    rw [show (x + y) + (K.rayThreshold x a + K.rayThreshold y a + ε) • a =
      (x + (K.rayThreshold x a + ε / 2) • a) + (y + (K.rayThreshold y a + ε / 2) • a) by
        rw [show K.rayThreshold x a + K.rayThreshold y a + ε =
          (K.rayThreshold x a + ε / 2) + (K.rayThreshold y a + ε / 2) by ring, add_smul]; abel]
    exact add_mem_interior_cone hx_int (interior_subset hy_int)
  exact ((mem_interior_add_smul_iff ha hna (x + y) _).mp hsum_int).le

/-- Cone-antitone monotonicity: if `y - x ∈ K`, `K.rayThreshold y a ≤ K.rayThreshold x a`. -/
theorem rayThreshold_sub_le_of_sub_mem {K : PointedCone ℝ E} {a : E}
    (ha : a ∈ _root_.interior (K : Set E)) (hna : -a ∉ K) {x y : E} (hxy : y - x ∈ K) :
    K.rayThreshold y a ≤ K.rayThreshold x a := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hx_int : x + (K.rayThreshold x a + ε) • a ∈ _root_.interior (K : Set E) :=
    (mem_interior_add_smul_iff ha hna x _).mpr (lt_add_of_pos_right _ hε)
  have hy_int : y + (K.rayThreshold x a + ε) • a ∈ _root_.interior (K : Set E) := by
    rw [show y + (K.rayThreshold x a + ε) • a =
      (x + (K.rayThreshold x a + ε) • a) + (y - x) by abel]
    exact add_mem_interior_cone hx_int hxy
  exact ((mem_interior_add_smul_iff ha hna y _).mp hy_int).le

end RayThresholdTheory

end PointedCone

/-! ### Part 2: Jordan Difference Coefficients and Ample-Ray Linear Cancellation -/

namespace AlgebraicGeometry

section JordanDifference

variable {ι : Type*}

/-- Positive Jordan difference coefficient `e⁺(j) = max (w₁ * c₁ j - w₂ * c₂ j) 0`. -/
@[expose] def jordanPosCoeff (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) : ℝ :=
  max (w₁ * c₁ j - w₂ * c₂ j) 0

/-- Definitional unfolding of `AlgebraicGeometry.jordanPosCoeff`. -/
theorem jordanPosCoeff_def (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) :
    jordanPosCoeff w₁ w₂ c₁ c₂ = fun j ↦ max (w₁ * c₁ j - w₂ * c₂ j) 0 := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.jordanPosCoeff`. -/
@[simp, grind =] theorem jordanPosCoeff_apply (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) :
    jordanPosCoeff w₁ w₂ c₁ c₂ j = max (w₁ * c₁ j - w₂ * c₂ j) 0 := rfl

/-- Negative Jordan difference coefficient `e⁻(j) = max (w₂ * c₂ j - w₁ * c₁ j) 0`. -/
@[expose] def jordanNegCoeff (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) : ℝ :=
  max (w₂ * c₂ j - w₁ * c₁ j) 0

/-- Definitional unfolding of `AlgebraicGeometry.jordanNegCoeff`. -/
theorem jordanNegCoeff_def (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) :
    jordanNegCoeff w₁ w₂ c₁ c₂ = fun j ↦ max (w₂ * c₂ j - w₁ * c₁ j) 0 := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.jordanNegCoeff`. -/
@[simp, grind =] theorem jordanNegCoeff_apply (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) :
    jordanNegCoeff w₁ w₂ c₁ c₂ j = max (w₂ * c₂ j - w₁ * c₁ j) 0 := rfl

/-- Pointwise nonnegativity `0 ≤ e⁺(j)` of Jordan positive difference coefficients. -/
theorem jordanPosCoeff_nonneg (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) :
    0 ≤ jordanPosCoeff w₁ w₂ c₁ c₂ j :=
  le_max_right _ _

/-- Pointwise nonnegativity `0 ≤ e⁻(j)` of Jordan negative difference coefficients. -/
theorem jordanNegCoeff_nonneg (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) :
    0 ≤ jordanNegCoeff w₁ w₂ c₁ c₂ j :=
  le_max_right _ _

/-- Upper bound `e⁺(j) ≤ w₁ * c₁ j` whenever `0 ≤ w₁`, `0 ≤ c₁ j`, `0 ≤ w₂`, and `0 ≤ c₂ j`. -/
theorem jordanPosCoeff_le_mul {w₁ w₂ : ℝ} {c₁ c₂ : ι → ℝ} {j : ι}
    (hw₁ : 0 ≤ w₁) (hc₁ : 0 ≤ c₁ j) (hw₂ : 0 ≤ w₂) (hc₂ : 0 ≤ c₂ j) :
    jordanPosCoeff w₁ w₂ c₁ c₂ j ≤ w₁ * c₁ j :=
  max_le (sub_le_self _ (mul_nonneg hw₂ hc₂)) (mul_nonneg hw₁ hc₁)

/-- **Jordan difference recovery**: `e⁺(j) - e⁻(j) = w₁ * c₁ j - w₂ * c₂ j`. -/
theorem jordanPosCoeff_sub_jordanNegCoeff (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) :
    jordanPosCoeff w₁ w₂ c₁ c₂ j - jordanNegCoeff w₁ w₂ c₁ c₂ j =
      w₁ * c₁ j - w₂ * c₂ j := by
  rw [jordanPosCoeff_apply, jordanNegCoeff_apply]
  rcases le_total (w₁ * c₁ j - w₂ * c₂ j) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith : 0 ≤ w₂ * c₂ j - w₁ * c₁ j)]; ring
  · rw [max_eq_left hge, max_eq_right (by linarith : w₂ * c₂ j - w₁ * c₁ j ≤ 0)]; ring

/-- **Jordan support disjointness**: `e⁺(j) * e⁻(j) = 0`. -/
theorem jordanPosCoeff_mul_jordanNegCoeff (w₁ w₂ : ℝ) (c₁ c₂ : ι → ℝ) (j : ι) :
    jordanPosCoeff w₁ w₂ c₁ c₂ j * jordanNegCoeff w₁ w₂ c₁ c₂ j = 0 := by
  rw [jordanPosCoeff_apply, jordanNegCoeff_apply]
  rcases le_total (w₁ * c₁ j - w₂ * c₂ j) 0 with hle | hge
  · rw [max_eq_right hle, zero_mul]
  · rw [max_eq_right (by linarith : w₂ * c₂ j - w₁ * c₁ j ≤ 0), mul_zero]

/-- Finitely supported positive Jordan difference divisor `e⁺ : ι →₀ ℝ`. -/
@[expose] noncomputable def jordanPosFinsupp (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) : ι →₀ ℝ :=
  Finsupp.zipWith (fun x y ↦ max (w₁ * x - w₂ * y) 0) (by simp) c₁ c₂

/-- Definitional unfolding of `AlgebraicGeometry.jordanPosFinsupp`. -/
theorem jordanPosFinsupp_def (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) :
    jordanPosFinsupp w₁ w₂ c₁ c₂ =
      Finsupp.zipWith (fun x y ↦ max (w₁ * x - w₂ * y) 0) (by simp) c₁ c₂ := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.jordanPosFinsupp`. -/
@[simp, grind =] theorem jordanPosFinsupp_apply (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) (j : ι) :
    jordanPosFinsupp w₁ w₂ c₁ c₂ j = jordanPosCoeff w₁ w₂ c₁ c₂ j := Finsupp.zipWith_apply

/-- Finitely supported negative Jordan difference divisor `e⁻ : ι →₀ ℝ`. -/
@[expose] noncomputable def jordanNegFinsupp (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) : ι →₀ ℝ :=
  Finsupp.zipWith (fun x y ↦ max (w₂ * y - w₁ * x) 0) (by simp) c₁ c₂

/-- Definitional unfolding of `AlgebraicGeometry.jordanNegFinsupp`. -/
theorem jordanNegFinsupp_def (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) :
    jordanNegFinsupp w₁ w₂ c₁ c₂ =
      Finsupp.zipWith (fun x y ↦ max (w₂ * y - w₁ * x) 0) (by simp) c₁ c₂ := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.jordanNegFinsupp`. -/
@[simp, grind =] theorem jordanNegFinsupp_apply (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) (j : ι) :
    jordanNegFinsupp w₁ w₂ c₁ c₂ j = jordanNegCoeff w₁ w₂ c₁ c₂ j := Finsupp.zipWith_apply

/-- **Finitely supported Jordan difference identity**:
`jordanPosFinsupp w₁ w₂ c₁ c₂ - jordanNegFinsupp w₁ w₂ c₁ c₂ = w₁ • c₁ - w₂ • c₂`. -/
@[simp]
theorem jordanPosFinsupp_sub_jordanNegFinsupp (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) :
    jordanPosFinsupp w₁ w₂ c₁ c₂ - jordanNegFinsupp w₁ w₂ c₁ c₂ = w₁ • c₁ - w₂ • c₂ := by
  ext j
  rw [Finsupp.coe_sub, Pi.sub_apply, jordanPosFinsupp_apply, jordanNegFinsupp_apply,
    jordanPosCoeff_sub_jordanNegCoeff, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul,
    Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- **Support disjointness for finitely supported Jordan difference divisors**:
`(jordanPosFinsupp w₁ w₂ c₁ c₂).support` and `(jordanNegFinsupp w₁ w₂ c₁ c₂).support` are
disjoint. -/
theorem disjoint_support_jordanPosFinsupp_jordanNegFinsupp (w₁ w₂ : ℝ) (c₁ c₂ : ι →₀ ℝ) :
    Disjoint (jordanPosFinsupp w₁ w₂ c₁ c₂).support (jordanNegFinsupp w₁ w₂ c₁ c₂).support := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finsupp.mem_support_iff, jordanPosFinsupp_apply] at hj₁
  rw [Finsupp.mem_support_iff, jordanNegFinsupp_apply] at hj₂
  exact mul_ne_zero hj₁ hj₂ (jordanPosCoeff_mul_jordanNegCoeff w₁ w₂ c₁ c₂ j)

/-- **Exact ample-ray linear combination**: for `t₁ + t₂ ≠ 0`,
`(t₂ / (t₁ + t₂)) • (L + t₁ • A) - (t₁ / (t₁ + t₂)) • (-L + t₂ • A) = L`. -/
theorem ample_ray_linear_combination {N : Type*} [AddCommGroup N] [Module ℝ N] (L A : N)
    {t₁ t₂ : ℝ} (ht : t₁ + t₂ ≠ 0) :
    (t₂ / (t₁ + t₂)) • (L + t₁ • A) - (t₁ / (t₁ + t₂)) • (-L + t₂ • A) = L := by
  rw [smul_add, smul_add, smul_neg, smul_smul, smul_smul]
  have hA : (t₂ / (t₁ + t₂) * t₁) • A - (t₁ / (t₁ + t₂) * t₂) • A = 0 := by
    rw [← sub_smul, show t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂ = 0 by ring, zero_smul]
  have hL : (t₂ / (t₁ + t₂)) • L + (t₁ / (t₁ + t₂)) • L = L := by
    rw [← add_smul, ← add_div, add_comm t₂ t₁, div_self ht, one_smul]
  calc
    (t₂ / (t₁ + t₂)) • L + (t₂ / (t₁ + t₂) * t₁) • A -
        (-((t₁ / (t₁ + t₂)) • L) + (t₁ / (t₁ + t₂) * t₂) • A)
      = ((t₂ / (t₁ + t₂)) • L + (t₁ / (t₁ + t₂)) • L) +
          ((t₂ / (t₁ + t₂) * t₁) • A - (t₁ / (t₁ + t₂) * t₂) • A) := by abel
    _ = L := by rw [hL, hA, add_zero]

end JordanDifference

/-! ### Part 3: Approximate Zariski Decompositions and Quadratic/Teissier Orthogonality -/

section ApproximateZariski

variable {N : Type*} [AddCommMonoid N] [Module ℝ N]

/-- A class `α : N` **has an `ε`-approximate Zariski decomposition** with respect to `(P_nef,
P_psef, vol)` if `α = p + e` for some `p ∈ P_nef` and `e ∈ P_psef` with `vol α - ε ≤ vol p ≤ vol α`.
-/
@[expose] def HasApproxZariskiDecompAt (P_nef P_psef : PointedCone ℝ N) (vol : N → ℝ) (α : N)
    (ε : ℝ) : Prop :=
  ∃ p ∈ P_nef, ∃ e ∈ P_psef, α = p + e ∧ vol α - ε ≤ vol p ∧ vol p ≤ vol α

/-- Definitional unfolding of `AlgebraicGeometry.HasApproxZariskiDecompAt`. -/
theorem hasApproxZariskiDecompAt_def (P_nef P_psef : PointedCone ℝ N) (vol : N → ℝ) (α : N)
    (ε : ℝ) :
    HasApproxZariskiDecompAt P_nef P_psef vol α ε =
      (∃ p ∈ P_nef, ∃ e ∈ P_psef, α = p + e ∧ vol α - ε ≤ vol p ∧ vol p ≤ vol α) := rfl

/-- Equivalence characterization of `AlgebraicGeometry.HasApproxZariskiDecompAt`. -/
theorem hasApproxZariskiDecompAt_iff {P_nef P_psef : PointedCone ℝ N}
    {vol : N → ℝ} {α : N} {ε : ℝ} :
    HasApproxZariskiDecompAt P_nef P_psef vol α ε ↔
      ∃ p ∈ P_nef, ∃ e ∈ P_psef, α = p + e ∧ vol α - ε ≤ vol p ∧ vol p ≤ vol α := Iff.rfl

/-- A class `α : N` **admits approximate Zariski decompositions** if it has an `ε`-approximate
Zariski decomposition for every `ε > 0`. -/
@[expose] def AdmitsApproxZariskiDecomp (P_nef P_psef : PointedCone ℝ N) (vol : N → ℝ) (α : N) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → HasApproxZariskiDecompAt P_nef P_psef vol α ε

/-- Definitional unfolding of `AlgebraicGeometry.AdmitsApproxZariskiDecomp`. -/
theorem admitsApproxZariskiDecomp_def (P_nef P_psef : PointedCone ℝ N) (vol : N → ℝ) (α : N) :
    AdmitsApproxZariskiDecomp P_nef P_psef vol α =
      (∀ ε : ℝ, 0 < ε → HasApproxZariskiDecompAt P_nef P_psef vol α ε) := rfl

/-- Equivalence characterization of `AlgebraicGeometry.AdmitsApproxZariskiDecomp`. -/
theorem admitsApproxZariskiDecomp_iff {P_nef P_psef : PointedCone ℝ N}
    {vol : N → ℝ} {α : N} :
    AdmitsApproxZariskiDecomp P_nef P_psef vol α ↔
      ∀ ε : ℝ, 0 < ε → HasApproxZariskiDecompAt P_nef P_psef vol α ε := Iff.rfl

/-- Monotonicity in the defect tolerance `ε₁ ≤ ε₂`. -/
theorem HasApproxZariskiDecompAt.mono_eps {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ} {α : N}
    {ε₁ ε₂ : ℝ} (h : HasApproxZariskiDecompAt P_nef P_psef vol α ε₁) (hε : ε₁ ≤ ε₂) :
    HasApproxZariskiDecompAt P_nef P_psef vol α ε₂ := by
  obtain ⟨p, hp, e, he, hα, hlow, hup⟩ := h
  exact ⟨p, hp, e, he, hα, (sub_le_sub_left hε (vol α)).trans hlow, hup⟩

/-- Every nef class `α ∈ P_nef` admits `(α, 0)` as an `ε`-approximate Zariski decomposition for any
`ε ≥ 0`. -/
theorem hasApproxZariskiDecompAt_of_mem_nef {P_nef P_psef : PointedCone ℝ N} (vol : N → ℝ)
    {α : N} (hα : α ∈ P_nef) {ε : ℝ} (hε : 0 ≤ ε) :
    HasApproxZariskiDecompAt P_nef P_psef vol α ε :=
  ⟨α, hα, 0, P_psef.zero_mem, (add_zero α).symm, sub_le_self (vol α) hε, le_rfl⟩

/-- **Nef self-decomposition**: every nef class `α ∈ P_nef` admits approximate Zariski
decompositions. -/
theorem admitsApproxZariskiDecomp_of_mem_nef {P_nef P_psef : PointedCone ℝ N} (vol : N → ℝ)
    {α : N} (hα : α ∈ P_nef) :
    AdmitsApproxZariskiDecomp P_nef P_psef vol α :=
  fun _ hε ↦ hasApproxZariskiDecompAt_of_mem_nef vol hα hε.le

/-- Any class admitting an `ε`-approximate Zariski decomposition lies in `P_nef + P_psef`. -/
theorem HasApproxZariskiDecompAt.mem_add {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ} {α : N}
    {ε : ℝ} (h : HasApproxZariskiDecompAt P_nef P_psef vol α ε) :
    α ∈ (P_nef + P_psef : PointedCone ℝ N) := by
  obtain ⟨p, hp, e, he, rfl, _, _⟩ := h
  exact Submodule.add_mem_sup hp he

/-- If `P_nef ≤ P_psef`, any class admitting approximate Zariski decompositions lies in `P_psef`. -/
theorem AdmitsApproxZariskiDecomp.mem_psef {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ} {α : N}
    (hsub : P_nef ≤ P_psef) (h : AdmitsApproxZariskiDecomp P_nef P_psef vol α) :
    α ∈ P_psef := by
  have hmem := (h 1 zero_lt_one).mem_add
  rwa [Submodule.add_eq_sup, sup_eq_right.mpr hsub] at hmem

/-- In a topological space `N`, any class admitting approximate Zariski decompositions lies in
`closure ((P_nef + P_psef : PointedCone ℝ N) : Set N)`. -/
theorem AdmitsApproxZariskiDecomp.mem_closure_sup [TopologicalSpace N]
    {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ} {α : N}
    (h : AdmitsApproxZariskiDecomp P_nef P_psef vol α) :
    α ∈ closure ((P_nef + P_psef : PointedCone ℝ N) : Set N) :=
  subset_closure (h 1 zero_lt_one).mem_add

/-- Under `P_nef ≤ P_psef` and `IsClosed (P_psef : Set N)`, any class in
`closure ((P_nef + P_psef : PointedCone ℝ N) : Set N)` lies in `P_psef`. -/
theorem mem_psef_of_mem_closure_sup [TopologicalSpace N]
    {P_nef P_psef : PointedCone ℝ N} (hsub : P_nef ≤ P_psef)
    (hpsef_closed : IsClosed (P_psef : Set N)) {α : N}
    (hα : α ∈ closure ((P_nef + P_psef : PointedCone ℝ N) : Set N)) :
    α ∈ P_psef := by
  have hsup : (P_nef + P_psef : PointedCone ℝ N) = P_psef := by
    rw [Submodule.add_eq_sup, sup_eq_right.mpr hsub]
  rwa [hsup, hpsef_closed.closure_eq] at hα

/-- Under `P_nef ≤ P_psef` and `IsClosed (P_psef : Set N)`, any class admitting approximate Zariski
decompositions lies in `P_psef`. -/
theorem AdmitsApproxZariskiDecomp.mem_psef_of_isClosed [TopologicalSpace N]
    {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ} {α : N}
    (hsub : P_nef ≤ P_psef) (hpsef_closed : IsClosed (P_psef : Set N))
    (h : AdmitsApproxZariskiDecomp P_nef P_psef vol α) :
    α ∈ P_psef :=
  mem_psef_of_mem_closure_sup hsub hpsef_closed h.mem_closure_sup

/-- Set of nef-summand volumes `{vol p | p ∈ P_nef ∧ ∃ e ∈ P_psef, α = p + e ∧ vol p ≤ vol α}`. -/
@[expose] def approxZariskiVolSet (P_nef P_psef : PointedCone ℝ N) (vol : N → ℝ) (α : N) :
    Set ℝ :=
  vol '' {p : N | p ∈ P_nef ∧ ∃ e ∈ P_psef, α = p + e ∧ vol p ≤ vol α}

/-- Definitional unfolding of `AlgebraicGeometry.approxZariskiVolSet`. -/
theorem approxZariskiVolSet_def (P_nef P_psef : PointedCone ℝ N) (vol : N → ℝ) (α : N) :
    approxZariskiVolSet P_nef P_psef vol α =
      vol '' {p : N | p ∈ P_nef ∧ ∃ e ∈ P_psef, α = p + e ∧ vol p ≤ vol α} := rfl

/-- Membership characterization for `AlgebraicGeometry.approxZariskiVolSet`. -/
theorem mem_approxZariskiVolSet_iff {P_nef P_psef : PointedCone ℝ N}
    {vol : N → ℝ} {α : N} {v : ℝ} :
    v ∈ approxZariskiVolSet P_nef P_psef vol α ↔
      ∃ p, (p ∈ P_nef ∧ ∃ e ∈ P_psef, α = p + e ∧ vol p ≤ vol α) ∧ vol p = v := Iff.rfl

/-- Nonemptiness of `approxZariskiVolSet` under `AdmitsApproxZariskiDecomp`. -/
theorem AdmitsApproxZariskiDecomp.approxZariskiVolSet_nonempty
    {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ} {α : N}
    (h : AdmitsApproxZariskiDecomp P_nef P_psef vol α) :
    (approxZariskiVolSet P_nef P_psef vol α).Nonempty := by
  obtain ⟨p, hp, e, he, hα, _, hup⟩ := h 1 zero_lt_one
  exact ⟨vol p, ⟨p, ⟨hp, e, he, hα, hup⟩, rfl⟩⟩

/-- Upper boundedness of `approxZariskiVolSet` by `vol α`. -/
theorem bddAbove_approxZariskiVolSet (P_nef P_psef : PointedCone ℝ N) (vol : N → ℝ) (α : N) :
    BddAbove (approxZariskiVolSet P_nef P_psef vol α) := by
  refine ⟨vol α, ?_⟩
  rintro v ⟨p, ⟨_, _, _, _, hup⟩, rfl⟩
  exact hup

/-- **Least-upper-bound volume recovery**: `IsLUB (approxZariskiVolSet P_nef P_psef vol α) (vol α)`.
-/
theorem AdmitsApproxZariskiDecomp.isLUB_vol {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ}
    {α : N} (h : AdmitsApproxZariskiDecomp P_nef P_psef vol α) :
    IsLUB (approxZariskiVolSet P_nef P_psef vol α) (vol α) := by
  refine ⟨?_, fun b hb ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · rintro v ⟨p, ⟨_, _, _, _, hup⟩, rfl⟩; exact hup
  · obtain ⟨p, hp, e, he, hα, hlow, hup⟩ := h ε hε
    linarith [hb ⟨p, ⟨hp, e, he, hα, hup⟩, rfl⟩]

/-- **Supremum volume identity**: `sSup (approxZariskiVolSet P_nef P_psef vol α) = vol α`. -/
theorem AdmitsApproxZariskiDecomp.sSup_vol_eq {P_nef P_psef : PointedCone ℝ N} {vol : N → ℝ}
    {α : N} (h : AdmitsApproxZariskiDecomp P_nef P_psef vol α) :
    sSup (approxZariskiVolSet P_nef P_psef vol α) = vol α :=
  h.isLUB_vol.csSup_eq h.approxZariskiVolSet_nonempty

end ApproximateZariski

section QuadraticOrthogonality

/-- **Teissier/quadratic orthogonality bound on `[0, +∞)`**: if `0 ≤ I`, `0 < Q`, and
`P + 2 * t * I - t ^ 2 * Q ≤ V` for all `t ≥ 0`, then `I ^ 2 ≤ Q * (V - P)`. -/
theorem sq_le_mul_sub_of_forall_nonneg_quad_le {P V I Q : ℝ}
    (hI : 0 ≤ I) (hQ : 0 < Q)
    (hquad : ∀ t : ℝ, 0 ≤ t → P + 2 * t * I - t ^ 2 * Q ≤ V) :
    I ^ 2 ≤ Q * (V - P) := by
  have hmul : Q * (P + 2 * (I / Q) * I - (I / Q) ^ 2 * Q) ≤ Q * V :=
    mul_le_mul_of_nonneg_left (hquad (I / Q) (div_nonneg hI hQ.le)) hQ.le
  have hQne : Q ≠ 0 := hQ.ne'
  have hident : Q * (P + 2 * (I / Q) * I - (I / Q) ^ 2 * Q) = Q * P + I ^ 2 := by
    field_simp [hQne]; ring
  rw [hident] at hmul; linarith

/-- Square-root form on `[0, +∞)`: `I ≤ √Q * √(V - P)`. -/
theorem le_sqrt_mul_sqrt_sub_of_forall_nonneg_quad_le {P V I Q : ℝ}
    (hI : 0 ≤ I) (hQ : 0 < Q)
    (hquad : ∀ t : ℝ, 0 ≤ t → P + 2 * t * I - t ^ 2 * Q ≤ V) :
    I ≤ Real.sqrt Q * Real.sqrt (V - P) := by
  rw [← Real.sqrt_mul hQ.le, ← Real.sqrt_sq hI]
  exact Real.sqrt_le_sqrt (sq_le_mul_sub_of_forall_nonneg_quad_le hI hQ hquad)

/-- **Teissier/quadratic orthogonality bound on `[0, 1]`**: if `0 ≤ I`, `I ≤ Q`, `0 < Q`, and
`P + 2 * t * I - t ^ 2 * Q ≤ V` for all `t ∈ Set.Icc 0 1`, then `I ^ 2 ≤ Q * (V - P)`. -/
theorem sq_le_mul_sub_of_forall_unitInterval_quad_le {P V I Q : ℝ}
    (hI : 0 ≤ I) (hIQ : I ≤ Q) (hQ : 0 < Q)
    (hquad : ∀ t ∈ Set.Icc (0 : ℝ) 1, P + 2 * t * I - t ^ 2 * Q ≤ V) :
    I ^ 2 ≤ Q * (V - P) := by
  have hmul : Q * (P + 2 * (I / Q) * I - (I / Q) ^ 2 * Q) ≤ Q * V :=
    mul_le_mul_of_nonneg_left (hquad (I / Q) ⟨div_nonneg hI hQ.le, (div_le_one hQ).mpr hIQ⟩) hQ.le
  have hQne : Q ≠ 0 := hQ.ne'
  have hident : Q * (P + 2 * (I / Q) * I - (I / Q) ^ 2 * Q) = Q * P + I ^ 2 := by
    field_simp [hQne]; ring
  rw [hident] at hmul; linarith

/-- Square-root form on `[0, 1]`: `I ≤ √Q * √(V - P)`. -/
theorem le_sqrt_mul_sqrt_sub_of_forall_unitInterval_quad_le {P V I Q : ℝ}
    (hI : 0 ≤ I) (hIQ : I ≤ Q) (hQ : 0 < Q)
    (hquad : ∀ t ∈ Set.Icc (0 : ℝ) 1, P + 2 * t * I - t ^ 2 * Q ≤ V) :
    I ≤ Real.sqrt Q * Real.sqrt (V - P) := by
  rw [← Real.sqrt_mul hQ.le, ← Real.sqrt_sq hI]
  exact Real.sqrt_le_sqrt (sq_le_mul_sub_of_forall_unitInterval_quad_le hI hIQ hQ hquad)

end QuadraticOrthogonality

end AlgebraicGeometry

/-! ### Part 4: Explicit Examples on `Fin 2 → ℝ` -/

section QuadrantWitnesses

namespace PointedCone

/-- The positive quadrant `PointedCone.positive ℝ (Fin 2 → ℝ)` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_positive_fin_two :
    IsClosed (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) := by
  have heq : (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) =
      ⋂ i : Fin 2, (fun x : Fin 2 → ℝ ↦ x i) ⁻¹' Set.Ici (0 : ℝ) := by
    ext x; simp [Pi.le_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- `(1, 1)` lies in the topological interior of `PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem one_one_mem_interior_positive_fin_two :
    (![1, 1] : Fin 2 → ℝ) ∈
      _root_.interior (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) := by
  refine mem_interior.mpr ⟨{x | 0 < x 0 ∧ 0 < x 1}, ?_,
    (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Ioi.preimage (continuous_apply 1)),
    by change (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) 0 ∧ (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) 1; norm_num⟩
  intro x hx
  rw [SetLike.mem_coe, PointedCone.mem_positive]
  intro i; fin_cases i
  · exact hx.1.le
  · exact hx.2.le

/-- `-(1, 1) = (-1, -1)` does not belong to `PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem neg_one_one_notMem_positive_fin_two :
    -(![1, 1] : Fin 2 → ℝ) ∉ PointedCone.positive ℝ (Fin 2 → ℝ) := by
  intro hmem
  have h0 : 0 ≤ (-(![1, 1] : Fin 2 → ℝ)) 0 := hmem 0
  norm_num at h0

/-- Explicit ray-threshold evaluation on `Fin 2 → ℝ`: `rayThreshold (-1, 2) (1, 1) = 1`. -/
theorem rayThreshold_positive_fin_two_neg_one_two :
    (PointedCone.positive ℝ (Fin 2 → ℝ)).rayThreshold (![-1, 2] : Fin 2 → ℝ)
      (![1, 1] : Fin 2 → ℝ) = 1 := by
  have hshift := rayThreshold_add_smul
    (K := PointedCone.positive ℝ (Fin 2 → ℝ))
    one_one_mem_interior_positive_fin_two neg_one_one_notMem_positive_fin_two
    (![-1, 2] : Fin 2 → ℝ) 1
  have hsum : (![-1, 2] : Fin 2 → ℝ) + (1 : ℝ) • (![1, 1] : Fin 2 → ℝ) = (![0, 3] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num
  have hfront : (![0, 3] : Fin 2 → ℝ) ∈
      frontier (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) := by
    rw [isClosed_positive_fin_two.frontier_eq]
    refine ⟨?_, fun hint ↦ ?_⟩
    · rw [SetLike.mem_coe, PointedCone.mem_positive]; intro i; fin_cases i <;> norm_num
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hw : (![-(r / 2), 3] : Fin 2 → ℝ) ∈ Metric.ball (![0, 3] : Fin 2 → ℝ) r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Real.dist_eq, sub_zero,
            abs_neg, abs_of_pos (half_pos hr)]
          exact half_lt_self hr
        · simp [hr]
      have hw0 : 0 ≤ (![-(r / 2), 3] : Fin 2 → ℝ) 0 := hball hw 0
      norm_num at hw0; linarith
  have h0 : (PointedCone.positive ℝ (Fin 2 → ℝ)).rayThreshold (![0, 3] : Fin 2 → ℝ)
      (![1, 1] : Fin 2 → ℝ) = 0 :=
    (rayThreshold_eq_zero_iff isClosed_positive_fin_two one_one_mem_interior_positive_fin_two
      neg_one_one_notMem_positive_fin_two (![0, 3] : Fin 2 → ℝ)).mpr hfront
  rw [hsum, h0] at hshift; linarith

end PointedCone

namespace AlgebraicGeometry

/-- Diagonal nef ray cone `ℝ≥0 • (1, 1)` inside the positive quadrant of `Fin 2 → ℝ`. -/
@[expose] noncomputable def finTwoNefRayCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {![1, 1]}

/-- Definitional unfolding of `AlgebraicGeometry.finTwoNefRayCone`. -/
theorem finTwoNefRayCone_def : finTwoNefRayCone = PointedCone.hull ℝ {![1, 1]} := rfl

/-- Inclusion `finTwoNefRayCone ≤ PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem finTwoNefRayCone_le_positive :
    finTwoNefRayCone ≤ PointedCone.positive ℝ (Fin 2 → ℝ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ rfl
  rw [SetLike.mem_coe, PointedCone.mem_positive]
  intro i; fin_cases i <;> norm_num

/-- Nonnegative first-coordinate quadratic volume `(max (x 0) 0) ^ 2` on `Fin 2 → ℝ`. -/
@[expose] def finTwoNefSliceVol (x : Fin 2 → ℝ) : ℝ :=
  (max (x 0) 0) ^ 2

/-- Definitional unfolding of `AlgebraicGeometry.finTwoNefSliceVol`. -/
theorem finTwoNefSliceVol_def : finTwoNefSliceVol = fun x : Fin 2 → ℝ ↦ (max (x 0) 0) ^ 2 := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.finTwoNefSliceVol`. -/
@[simp, grind =] theorem finTwoNefSliceVol_apply (x : Fin 2 → ℝ) :
    finTwoNefSliceVol x = (max (x 0) 0) ^ 2 := rfl

/-- Non-nef positive witness on `Fin 2 → ℝ`: `(1, 2) = (1, 1) + (0, 1)` is not nef yet admits
approximate Zariski decompositions. -/
theorem admitsApproxZariskiDecomp_one_two_fin_two :
    AdmitsApproxZariskiDecomp finTwoNefRayCone (PointedCone.positive ℝ (Fin 2 → ℝ))
      finTwoNefSliceVol (![1, 2] : Fin 2 → ℝ) := by
  intro ε hε
  refine ⟨![1, 1], PointedCone.subset_hull (Set.mem_singleton _), ![0, 1], ?_, ?_, ?_, ?_⟩
  · rw [PointedCone.mem_positive]; intro i; fin_cases i <;> norm_num
  · ext i; fin_cases i <;> norm_num
  · norm_num [finTwoNefSliceVol_apply]; linarith
  · norm_num [finTwoNefSliceVol_apply]

/-- Negative witness on `Fin 2 → ℝ`: `(-1, 1)` does not admit approximate Zariski decompositions. -/
theorem not_admitsApproxZariskiDecomp_neg_one_one_fin_two :
    ¬ AdmitsApproxZariskiDecomp finTwoNefRayCone (PointedCone.positive ℝ (Fin 2 → ℝ))
      finTwoNefSliceVol (![-1, 1] : Fin 2 → ℝ) := by
  intro hadm
  have h0 : 0 ≤ (![-1, 1] : Fin 2 → ℝ) 0 := hadm.mem_psef finTwoNefRayCone_le_positive 0
  norm_num at h0

/-- Existence of a class on `Fin 2 → ℝ` admitting approximate Zariski decompositions. -/
theorem exists_admitsApproxZariskiDecomp_fin_two :
    ∃ α : Fin 2 → ℝ,
      AdmitsApproxZariskiDecomp finTwoNefRayCone (PointedCone.positive ℝ (Fin 2 → ℝ))
        finTwoNefSliceVol α :=
  ⟨![1, 2], admitsApproxZariskiDecomp_one_two_fin_two⟩

/-- Existence of a class on `Fin 2 → ℝ` not admitting approximate Zariski decompositions. -/
theorem exists_not_admitsApproxZariskiDecomp_fin_two :
    ∃ α : Fin 2 → ℝ,
      ¬ AdmitsApproxZariskiDecomp finTwoNefRayCone (PointedCone.positive ℝ (Fin 2 → ℝ))
        finTwoNefSliceVol α :=
  ⟨![-1, 1], not_admitsApproxZariskiDecomp_neg_one_one_fin_two⟩

end AlgebraicGeometry

end QuadrantWitnesses

end
