module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Smooth Unit Outer Normals of Convex Bodies

This module develops smooth unit outer normals `Convex.SmoothNormals` of a compact convex body
containing `0` in its interior via the Minkowski gauge `gauge K` and Rademacher's differentiability
theorem:

- `Convex.SmoothNormals`: unit vectors realized by normalized gradients of `gauge K` at nonzero
  points of differentiability, together with definitional unfolding, membership equivalence,
  unit-norm property, and non-membership of `0`.
- `Convex.gauge_hasGradientAt_unitLevel`: unit-level rescaling of any nonzero differentiability
  point of `gauge K`, yielding `p₀ = (gauge K z)⁻¹ • z ∈ K` with `gauge K p₀ = 1`,
  `HasGradientAt (gauge K) w p₀`, `⟪w, p₀⟫ = 1`, supporting-hyperplane bound `⟪w, x⟫ ≤ 1`,
  `w ≠ 0`, and Lipschitz gradient norm bound `‖w‖ ≤ r⁻¹`.
- `Convex.eq_iInter_smoothNormals_halfspace`: Rademacher half-space representation of a compact
  convex body `K` with `0 ∈ interior K` as the intersection of its supporting half-spaces along
  `Convex.SmoothNormals K`.
- `Convex.exists_mem_smoothNormals_closedBall_two`: positive witness showing that the unit closed
  ball in `ℝ²` has a smooth unit normal.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Convex

/-! ### Smooth unit outer normals -/

section SmoothNormalDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The set of smooth unit outer normals of a set `K ⊆ E`, realized as normalized gradients of
the Minkowski gauge `gauge K` at nonzero points where `gauge K` is differentiable and has nonzero
gradient. -/
@[expose] def SmoothNormals (K : Set E) : Set E :=
  {u : E | ∃ z : E, z ≠ 0 ∧ DifferentiableAt ℝ (gauge K) z ∧ gradient (gauge K) z ≠ 0 ∧
    u = ‖gradient (gauge K) z‖⁻¹ • gradient (gauge K) z}

/-- Definitional unfolding of `Convex.SmoothNormals`. -/
theorem smoothNormals_def (K : Set E) :
    SmoothNormals K =
      {u : E | ∃ z : E, z ≠ 0 ∧ DifferentiableAt ℝ (gauge K) z ∧ gradient (gauge K) z ≠ 0 ∧
        u = ‖gradient (gauge K) z‖⁻¹ • gradient (gauge K) z} :=
  rfl

/-- Membership criterion for `Convex.SmoothNormals`. -/
@[simp, grind =]
theorem mem_smoothNormals_iff {K : Set E} {u : E} :
    u ∈ SmoothNormals K ↔
      ∃ z : E, z ≠ 0 ∧ DifferentiableAt ℝ (gauge K) z ∧ gradient (gauge K) z ≠ 0 ∧
        u = ‖gradient (gauge K) z‖⁻¹ • gradient (gauge K) z :=
  Iff.rfl

/-- Every vector in `Convex.SmoothNormals K` has unit norm. -/
theorem norm_eq_one_of_mem_smoothNormals {K : Set E} {u : E} (hu : u ∈ SmoothNormals K) :
    ‖u‖ = 1 := by
  obtain ⟨_, _, _, hw_ne, rfl⟩ := mem_smoothNormals_iff.mp hu
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]

/-- The zero vector never belongs to `Convex.SmoothNormals K`. -/
theorem zero_notMem_smoothNormals (K : Set E) : (0 : E) ∉ SmoothNormals K := by
  intro h0
  have hnorm := norm_eq_one_of_mem_smoothNormals h0
  simp at hnorm

end SmoothNormalDefs

/-! ### Gauge differentiability, Rademacher, and half-space representation -/

section SmoothNormalsStep2

private lemma convexOn_gauge_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) :
    ConvexOn ℝ Set.univ (gauge K) := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc gauge K (a • x + b • y)
      ≤ gauge K (a • x) + gauge K (b • y) := gauge_add_le hK_conv habs (a • x) (b • y)
    _ = a * gauge K x + b * gauge K y := by
      rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]

private lemma gauge_le_inv_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall (0 : E) r ⊆ K) (y : E) :
    gauge K y ≤ r⁻¹ * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hmem : (r / ‖y‖) • y ∈ K := hball <| by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hyn.le), div_mul_cancel₀ _ hyn.ne']
    have hle := gauge_le_one_of_mem hmem
    rw [gauge_smul_of_nonneg (div_nonneg hr.le hyn.le), smul_eq_mul] at hle
    have hc : 0 < r / ‖y‖ := div_pos hr hyn
    calc gauge K y = (r / ‖y‖)⁻¹ * ((r / ‖y‖) * gauge K y) := by field_simp
      _ ≤ (r / ‖y‖)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc).le
      _ = r⁻¹ * ‖y‖ := by field_simp

private lemma gauge_abs_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ K) (x y : E) :
    |gauge K x - gauge K y| ≤ r⁻¹ * ‖x - y‖ := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  have hdiff_le (a b : E) : gauge K a - gauge K b ≤ r⁻¹ * ‖a - b‖ := by
    have htri := gauge_add_le hK_conv habs b (a - b)
    rw [add_sub_cancel] at htri
    linarith [gauge_le_inv_mul_norm hr hball (a - b)]
  refine abs_sub_le_iff.mpr ⟨hdiff_le x y, ?_⟩
  simpa only [norm_sub_rev] using hdiff_le y x

private lemma gauge_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_cpt : IsCompact K) (h0 : (0 : E) ∈ interior K) {z : E} (hz : z ≠ 0) :
    0 < gauge K z :=
  gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
    ((NormedSpace.isVonNBounded_iff ℝ).2 hK_cpt.isBounded) |>.mpr hz

/-- **Unit-level gradient of the Minkowski gauge**: if `K ⊆ E` is a compact convex set with
`0 ∈ interior K` and `gauge K` is differentiable at `z ≠ 0` with gradient
`w = gradient (gauge K) z`, then the boundary rescaling `p₀ = (gauge K z)⁻¹ • z` belongs to `K`
and satisfies `gauge K p₀ = 1`, `HasGradientAt (gauge K) w p₀`, `⟪w, p₀⟫ = 1`, `⟪w, x⟫ ≤ 1` for
all `x ∈ K`, `w ≠ 0`, and `‖w‖ ≤ r⁻¹` whenever `Metric.closedBall 0 r ⊆ K` with `0 < r`. -/
theorem gauge_hasGradientAt_unitLevel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) {z : E} (hz : z ≠ 0)
    (hd : DifferentiableAt ℝ (gauge K) z) :
    let w := gradient (gauge K) z
    let p₀ := (gauge K z)⁻¹ • z
    0 < gauge K z ∧ gauge K p₀ = 1 ∧ p₀ ∈ K ∧ HasGradientAt (gauge K) w p₀ ∧
      ⟪w, p₀⟫ = 1 ∧ (∀ x ∈ K, ⟪w, x⟫ ≤ 1) ∧ w ≠ 0 ∧
      ∀ r : ℝ, 0 < r → Metric.closedBall (0 : E) r ⊆ K → ‖w‖ ≤ r⁻¹ := by
  intro w p₀
  have hgz_pos : 0 < gauge K z := gauge_pos_of_ne_zero hK_cpt h0 hz
  have hgp₀ : gauge K p₀ = 1 := by
    dsimp [p₀]
    rw [gauge_smul_of_nonneg (inv_pos.mpr hgz_pos).le, smul_eq_mul, inv_mul_cancel₀ hgz_pos.ne']
  have hp₀_mem : p₀ ∈ K := hK_cpt.isClosed.closure_eq ▸
    (gauge_le_one_iff_mem_closure hK_conv (mem_interior_iff_mem_nhds.mp h0)).mp hgp₀.le
  have hconv : ConvexOn ℝ Set.univ (gauge K) := convexOn_gauge_of_zero_mem_interior hK_conv h0
  have hsubg (y : E) : ⟪w, y - z⟫ ≤ gauge K y - gauge K z := hconv.inner_gradient_sub_le hd y
  have hge_z : gauge K z ≤ ⟪w, z⟫ := by
    have h := hsubg 0
    simp only [zero_sub, inner_neg_right, gauge_zero] at h
    linarith
  have hle_z : ⟪w, z⟫ ≤ gauge K z := by
    have h := hsubg ((2 : ℝ) • z)
    rw [gauge_smul_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), smul_eq_mul, two_smul,
      add_sub_cancel_right] at h
    linarith
  have hwz : ⟪w, z⟫ = gauge K z := le_antisymm hle_z hge_z
  have hw_le (y : E) : ⟪w, y⟫ ≤ gauge K y := by
    have h := hsubg y
    rw [inner_sub_right, hwz] at h
    linarith
  have hwp₀ : ⟪w, p₀⟫ = 1 := by
    dsimp [p₀]
    rw [real_inner_smul_right, hwz, inv_mul_cancel₀ hgz_pos.ne']
  have hw_ne : w ≠ 0 := fun hw0 ↦ by rw [hw0, inner_zero_left] at hwp₀; linarith
  have hw_K (x : E) (hx : x ∈ K) : ⟪w, x⟫ ≤ 1 := (hw_le x).trans (gauge_le_one_of_mem hx)
  have hgrad_p₀ : HasGradientAt (gauge K) w p₀ := by
    set lam : ℝ := gauge K z
    have hf1 : HasFDerivAt (fun x : E ↦ lam • x) (lam • ContinuousLinearMap.id ℝ E) p₀ :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul lam
    have hf2 : HasFDerivAt (gauge K) (InnerProductSpace.toDual ℝ E w) (lam • p₀) := by
      rw [show lam • p₀ = z from smul_inv_smul₀ hgz_pos.ne' z]
      exact hd.hasGradientAt.hasFDerivAt
    have hcomp := (hf2.comp p₀ hf1).const_mul lam⁻¹
    have hfun : (fun y : E ↦ lam⁻¹ * (gauge K ∘ (lam • ·)) y) = gauge K := by
      ext x
      simp only [Function.comp_apply]
      rw [gauge_smul_of_nonneg hgz_pos.le, smul_eq_mul, inv_mul_cancel_left₀ hgz_pos.ne']
    have hderiv :
        lam⁻¹ • ((InnerProductSpace.toDual ℝ E w).comp (lam • ContinuousLinearMap.id ℝ E)) =
          InnerProductSpace.toDual ℝ E w := by
      ext v
      simp [inv_mul_cancel_left₀ hgz_pos.ne']
    rw [hfun, hderiv] at hcomp
    simpa using hcomp.hasGradientAt
  have hnorm_w (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall (0 : E) r ⊆ K) : ‖w‖ ≤ r⁻¹ := by
    have h1 : ‖w‖ ^ 2 ≤ r⁻¹ * ‖w‖ := by
      rw [← real_inner_self_eq_norm_sq]
      exact (hw_le w).trans (gauge_le_inv_mul_norm hr hball w)
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    nlinarith
  exact ⟨hgz_pos, hgp₀, hp₀_mem, hgrad_p₀, hwp₀, hw_K, hw_ne, hnorm_w⟩

private lemma exists_differentiableAt_in_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : ConvexOn ℝ Set.univ u) {x₀ : E} {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ Metric.ball x₀ δ, DifferentiableAt ℝ u z := by
  let ms : MeasurableSpace E := borel E
  have hb : BorelSpace E := ⟨rfl⟩
  have hae : ∀ᵐ z ∂(volume : Measure E), DifferentiableAt ℝ u z := by
    filter_upwards [hu.ae_differentiableAt_of_mem (μ := (volume : Measure E))] with z hz
    exact hz (Set.mem_univ z)
  have hpos : (volume : Measure E) (Metric.ball x₀ δ) ≠ 0 :=
    (Metric.measure_ball_pos (volume : Measure E) x₀ hδ).ne'
  by_contra! hnone
  exact hpos <| measure_mono_null (fun z hz ↦ hnone z hz) (ae_iff.mp hae)

/-- **Half-space representation by smooth unit normals**: a compact convex body `K ⊆ E` containing
`0` in its interior equals the intersection of the supporting half-spaces indexed by
`Convex.SmoothNormals K`. -/
theorem eq_iInter_smoothNormals_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K) :
    K = ⋂ u ∈ SmoothNormals K, {x : E | ⟪x, u⟫ ≤ sSup ((fun y : E ↦ ⟪y, u⟫) '' K)} := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro u _
    have hbdd : BddAbove ((fun y : E ↦ ⟪y, u⟫) '' K) :=
      (hK_cpt.image (continuous_id.inner continuous_const)).bddAbove
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  · intro x₀ hx₀
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx₀
    by_contra hx₀K
    have hgx₀ : 1 < gauge K x₀ := by
      by_contra! hle
      exact hx₀K <| hK_cpt.isClosed.closure_eq ▸
        (gauge_le_one_iff_mem_closure hK_conv (mem_interior_iff_mem_nhds.mp h0)).mp hle
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let r : ℝ := ε₀ / 2
    have hr : 0 < r := half_pos hε₀
    have hball_K : Metric.closedBall (0 : E) r ⊆ K :=
      (Metric.closedBall_subset_ball (half_lt_self hε₀)).trans hball₀
    let ε : ℝ := gauge K x₀ - 1
    have hε : 0 < ε := sub_pos.mpr hgx₀
    let δ : ℝ := r * ε / 4
    have hδ : 0 < δ := by positivity
    have hconv : ConvexOn ℝ Set.univ (gauge K) := convexOn_gauge_of_zero_mem_interior hK_conv h0
    obtain ⟨z, hz_ball, hz_diff⟩ := exists_differentiableAt_in_ball hconv (x₀ := x₀) hδ
    have hz_dist : ‖z - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    have hgz_gt : 1 + 3 * ε / 4 < gauge K z := by
      have hdiff := gauge_abs_sub_le hK_conv h0 hr hball_K z x₀
      have h1 : gauge K x₀ - gauge K z ≤ r⁻¹ * ‖z - x₀‖ := by linarith [(abs_le.mp hdiff).1]
      have h2 : r⁻¹ * ‖z - x₀‖ < r⁻¹ * δ := mul_lt_mul_of_pos_left hz_dist (inv_pos.mpr hr)
      have h3 : r⁻¹ * δ = ε / 4 := by dsimp [δ]; field_simp
      dsimp [ε] at h1 h3 ⊢
      linarith
    have hz_ne : z ≠ 0 := fun hz0 ↦ by rw [hz0, gauge_zero] at hgz_gt; linarith
    obtain ⟨_, _, _, _, _, hw_K, hw_ne, hnorm_w⟩ :=
      gauge_hasGradientAt_unitLevel hK_cpt hK_conv h0 hz_ne hz_diff
    set w := gradient (gauge K) z
    have hnorm_le : ‖w‖ ≤ r⁻¹ := hnorm_w r hr hball_K
    let u : E := ‖w‖⁻¹ • w
    have hu_mem : u ∈ SmoothNormals K := mem_smoothNormals_iff.mpr ⟨z, hz_ne, hz_diff, hw_ne, rfl⟩
    have hH_le : sSup ((fun y : E ↦ ⟪y, u⟫) '' K) ≤ ‖w‖⁻¹ := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, interior_subset h0⟩) ?_
      rintro _ ⟨y, hyK, rfl⟩
      dsimp only
      rw [real_inner_smul_right, real_inner_comm w y]
      simpa using mul_le_mul_of_nonneg_left (hw_K y hyK) (inv_nonneg.mpr (norm_nonneg w))
    have hxw : 1 + ε / 2 < ⟪x₀, w⟫ := by
      have hzw : ⟪w, z⟫ = gauge K z := by
        have h0' := hconv.inner_gradient_sub_le hz_diff 0
        have h2' := hconv.inner_gradient_sub_le hz_diff ((2 : ℝ) • z)
        simp only [zero_sub, inner_neg_right, gauge_zero] at h0'
        rw [gauge_smul_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), smul_eq_mul, two_smul,
          add_sub_cancel_right] at h2'
        linarith
      have hinner_diff : ⟪x₀, w⟫ = gauge K z - ⟪z - x₀, w⟫ := by
        rw [real_inner_comm w x₀, real_inner_comm w (z - x₀), inner_sub_right, hzw]
        ring
      have hcs : ⟪z - x₀, w⟫ ≤ ‖z - x₀‖ * ‖w‖ := real_inner_le_norm (z - x₀) w
      have hprod : ‖z - x₀‖ * ‖w‖ < ε / 4 := by
        calc ‖z - x₀‖ * ‖w‖ ≤ ‖z - x₀‖ * r⁻¹ :=
              mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
          _ < δ * r⁻¹ := mul_lt_mul_of_pos_right hz_dist (inv_pos.mpr hr)
          _ = ε / 4 := by dsimp [δ]; field_simp
      linarith
    have hxu : ‖w‖⁻¹ < ⟪x₀, u⟫ := by
      dsimp [u]
      rw [real_inner_smul_right]
      simpa using mul_lt_mul_of_pos_left (show 1 < ⟪x₀, w⟫ by linarith)
        (inv_pos.mpr (norm_pos_iff.mpr hw_ne))
    linarith [hx₀ u hu_mem]

end SmoothNormalsStep2

/-! ### Positive witness -/

section SmoothNormalWitnesses

/-- Positive witness for `Convex.SmoothNormals`: the unit closed ball in `ℝ²` has at least one
smooth unit normal. -/
theorem exists_mem_smoothNormals_closedBall_two :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      u ∈ SmoothNormals (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  by_contra! hemp
  have hball :=
    eq_iInter_smoothNormals_halfspace
      (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (isCompact_closedBall 0 1) (convex_closedBall 0 1)
      (by rw [interior_closedBall 0 one_ne_zero]; exact Metric.mem_ball_self zero_lt_one)
  have huniv : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = Set.univ := by
    rw [hball]
    ext x
    simp only [Set.mem_iInter, Set.mem_univ, iff_true]
    intro u hu
    exact absurd hu (hemp u)
  have h2 : EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [huniv]; exact Set.mem_univ _
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single,
    Real.norm_of_nonneg (by norm_num)] at h2
  linarith

end SmoothNormalWitnesses

end Convex
